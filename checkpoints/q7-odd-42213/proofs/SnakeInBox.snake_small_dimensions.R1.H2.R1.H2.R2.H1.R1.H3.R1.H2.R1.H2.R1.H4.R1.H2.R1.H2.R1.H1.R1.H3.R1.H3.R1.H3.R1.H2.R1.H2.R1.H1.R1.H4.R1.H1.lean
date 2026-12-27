import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 16913006716) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497927) (lf 108203214782563847118798886)) (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243471) (lf 136354877866086) (lf 4228243471) (lf 4228243471)) (lf 14027448519) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (lf 12953510057) (lf 12617969311018801217558) (lf 2007157)) (node (node (lf 85837127663781805736280084) (lf 1925283) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575611) (lf 53332555817045) (lf 139105000128748))) (node (node (node (lf 1409359877) (lf 3162431) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 16107724912) (lf 127005875298439) (lf 127005875298439)) (lf 99135754527527676485877768) (lf 66528037642343)) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 62128917192777) (lf 16175194319)) (node (node (lf 17044108140551) (lf 126454307012636) (lf 17044108140551) (lf 17044108140551)) (lf 1116992775226982552) (lf 48934106505241) (lf 16980549813)) (node (node (lf 10551816850933027127318) (lf 15302197348) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12953559201) (lf 15101288607) (lf 211114555015264))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 8560081976655523119240) (lf 123159530176596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 132506252353681) (lf 1085498367919587504)) (node (node (lf 6715326495144419672198) (lf 117658348077086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845856923) (lf 123709622509769) (lf 2023639)) (node (node (lf 106113677910173) (lf 126455917625396) (lf 106113677910173) (lf 106113677910173)) (lf 46734143692805) (lf 15101272225) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 125359358771296) (lf 7315234829) (lf 7315234829)) (lf 5436448781) (lf 876643)) (node (node (lf 29138736029715) (lf 10939990040) (lf 29138736029715) (lf 29138736029715)) (lf 12685058213) (lf 1744981) (lf 2023669)) (node (node (lf 17044376608787) (lf 1335363) (lf 17044376608787) (lf 17044376608787)) (lf 106115557138589) (lf 9150593986187843240136) (lf 16980599003)) (node (node (lf 303139) (lf 15772074038) (lf 303139) (lf 303139)) (lf 7822338331541218279556) (lf 130307497681061) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 14228676692) (lf 1368103) (lf 1368103)) (lf 8486466157489772093634) (lf 128108608413863)) (node (node (lf 7379454317793767399558) (lf 3244399) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243183) (lf 16643981419) (lf 12819243183) (lf 12819243183)) (lf 1695943) (lf 130307497500845)) (node (node (lf 117110136316053) (lf 10940022812) (lf 117110136316053) (lf 117110136316053)) (lf 16711606441) (lf 14564384967) (lf 8121131061)) (node (node (lf 103914654638229) (lf 16644333688) (lf 103914654638229) (lf 103914654638229)) (lf 12953575599) (lf 53332555767885) (lf 1139548161054703804))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 16913031292) (lf 97318121824421) (lf 97318121824421)) (lf 119311039013063) (lf 62129454227529)) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (lf 106114751733905) (lf 132505178595529) (lf 16040911023)) (node (node (lf 47830433718279) (lf 136349911810076) (lf 47830433718279) (lf 47830433718279)) (lf 4094124059) (lf 53332287332377) (lf 9298276040562678857908)) (node (node (lf 1318945) (lf 16107503728) (lf 1318945) (lf 1318945)) (lf 565315) (lf 15101190303) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3473749) (lf 2617434119) (lf 2617434119)) (node (lf 1433773) (lf 15772319828) (lf 1433773) (lf 1433773)) (lf 12175328519692063703106) (lf 136904835899593)) (node (node (lf 7674638256168252833928) (lf 12886081552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 5839167571) (lf 974965)) (node (node (lf 18143619751945) (lf 131951999451166) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860085) (lf 119311441666201) (lf 16577650871)) (node (node (lf 106113677910161) (lf 136351522422836) (lf 106113677910161) (lf 106113677910161)) (lf 97926090784102505085681668) (lf 6913040483) (lf 3522835))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 13745036271621) (lf 13745036271621)) (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (lf 7315496973) (lf 1925347)) (node (node (lf 29139004497941) (lf 12886147096) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 102762974708232082422267924) (lf 2007219)) (node (node (lf 87421711769747) (lf 14227767331) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472861) (lf 9150593986187843141784) (lf 16846119099)) (node (node (lf 1351843) (lf 1572931) (lf 1351843) (lf 1351843)) (lf 1630279) (lf 130307497435301) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 15033983072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226767) (lf 136355548954736) (lf 12819226767) (lf 12819226767)) (lf 1695887) (lf 9298226494919463764140)) (node (node (lf 6641530511650192507012) (lf 12886179868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688373) (lf 53332287348821) (lf 7852564565)) (node (node (lf 846764701413228692) (lf 12215189558) (lf 846764701413228692) (lf 846764701413228692)) (lf 12819292335) (lf 53332555702301) (lf 2023663))) (node (node (node (lf 11074084997) (lf 3375433) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 125357748158536) (lf 11342766217) (lf 11342766217)) (lf 114912455598217) (lf 136904835916005)) (node (node (lf 113810124972175) (lf 3391869) (lf 113810124972175) (lf 113810124972175)) (lf 7084346957107568115856) (lf 123709085556937) (lf 7584211053)) (node (node (lf 30238650327047) (lf 11275583518) (lf 30238650327047) (lf 30238650327047)) (lf 8254873627) (lf 66526963769417) (lf 7986798679)) (node (node (lf 53328528793625) (lf 12886376500) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 1761487) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 1433763) (lf 123159664394326) (lf 1433763) (lf 1433763)) (lf 1925325) (lf 136905372803241)) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 5839151123) (lf 974931)) (node (node (lf 10330573011789929414664) (lf 1376419) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11658900734477227884572) (lf 123709622493337) (lf 13872496543863466164312)) (node (node (lf 106113677893777) (lf 13087719478) (lf 106113677893777) (lf 106113677893777)) (lf 125907840344261) (lf 1876069) (lf 3473689))) (node (node (node (lf 92918464454791) (lf 3457381) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906218125) (lf 15301697636) (lf 15906218125) (lf 15906218125)) (lf 15906480325) (lf 62129722662989)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 11437512784544503480342) (lf 1098997070630109380) (lf 2023603)) (node (node (lf 981886983952629915) (lf 15033172003) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 8255152219) (lf 8389615677)) (node (node (lf 1351717) (lf 14362869846) (lf 1351717) (lf 1351717)) (lf 47833655336967) (lf 9003056068993060733092) (lf 3326245)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 15436636262) (lf 127005875314855) (lf 127005875314855)) (lf 57729259970569) (lf 1908841)) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 62127843434569) (lf 13503521126143666798638)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 16711688361) (lf 53332287348809) (lf 16712114405)) (node (node (lf 1302559) (lf 13423149128) (lf 1302559) (lf 1302559)) (lf 12953575613) (lf 68725718556701) (lf 8389599329))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 15637749925) (lf 131954818023496) (lf 15637749925) (lf 15637749925)) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 100615582834823) (lf 10603749406) (lf 100615582834823) (lf 100615582834823)) (lf 16845873339) (lf 123709622509781) (lf 16712130791)) (node (node (lf 53328528777233) (lf 116560312827956) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 1843297) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3178845) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 15772336214) (lf 1417261) (lf 1417261)) (lf 1794243) (lf 8855486620552901755048)) (node (node (lf 14161207443) (lf 138548129792016) (lf 14161207443) (lf 14161207443)) (lf 11363716799950764785684) (lf 14698602707) (lf 811091)) (node (node (lf 14563877013) (lf 12215148598) (lf 14563877013) (lf 14563877013)) (lf 103916399665309) (lf 136904298930377) (lf 2056315)) (node (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (lf 125907571875973) (lf 107598678076773038304280612) (lf 3391773))) (node (node (node (lf 92918464454789) (lf 3424615) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 1695823) (lf 139104396091621)) (node (node (lf 83418980732527781374738436) (lf 126454038577176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9076653868811560468630) (lf 1098995421161226388) (lf 1859795)) (node (node (lf 51129505521691) (lf 15435874339) (lf 51129505521691) (lf 51129505521691)) (lf 34638307647519) (lf 2056411) (lf 8389369917)) (node (node (lf 10773348923200854310916) (lf 1572971) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 118211393167559) (lf 57731273482311) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3326251) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 13422362691) (lf 125906229436549) (lf 125906229436549)) (lf 127007083520135) (lf 108203214755541699262988326)) (node (node (lf 110512261243017) (lf 3244397) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 1712335) (lf 132507057627309)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (lf 12953510041) (lf 12618104419557713788950) (lf 8389599349)) (node (node (lf 85837127663781805736230924) (lf 16107044899) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691372703) (lf 68725987057755) (lf 1139548161054703804))) (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 16643981379) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 99135754527527676485861384) (lf 62129454243913)) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 53331750363153) (lf 16175194287)) (node (node (lf 30238650343447) (lf 10469859356) (lf 30238650343447) (lf 30238650343447)) (lf 1116998272785121432) (lf 66526426882073) (lf 16443547861)) (node (node (lf 10551816850933027094542) (lf 15436415078) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 12953460897) (lf 15101255887) (lf 211114554949728))) (node (node (node (lf 2617319431) (lf 3375445) (lf 2617319431) (lf 2617319431)) (node (lf 483373) (lf 125358553464916) (lf 483373) (lf 483373)) (lf 745549) (lf 136905372803301)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 8265082710607389065360) (lf 1085498367919390896)) (node (node (lf 7895918115861830975622) (lf 123155906297886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150620029082) (lf 136904298930391) (lf 2023607)) (node (node (lf 123705863954589) (lf 12080472116) (lf 123705863954589) (lf 123705863954589)) (lf 55530236715013) (lf 15101206689) (lf 3178765))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 6241755205) (lf 1007723)) (node (node (lf 46730922074131) (lf 11275534360) (lf 46730922074131) (lf 46730922074131)) (lf 12685058197) (lf 102762974726248130400632900) (lf 2056437)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472885) (lf 8265118743802991411352) (lf 16980598971)) (node (node (lf 319523) (lf 131953610063926) (lf 319523) (lf 319523)) (lf 8412634141899923931268) (lf 134706081112293) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 14362001475) (lf 56628540203047) (lf 56628540203047)) (lf 7896134315035445444742) (lf 127008828350631)) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040468655) (lf 16644923512) (lf 16040468655) (lf 16040468655)) (lf 16040714439) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 11275567132) (lf 117108525670533) (lf 117108525670533)) (lf 16711606425) (lf 16577667287) (lf 8389566565)) (node (node (lf 103914386137229) (lf 16912449571) (lf 103914386137229) (lf 103914386137229)) (lf 12953575583) (lf 68725987057749) (lf 139104597409980))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 11342766245) (lf 116561655005256) (lf 11342766245) (lf 11342766245)) (lf 114912455614601) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 3277179) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607913) (lf 132506252353743) (lf 131407143362735)) (node (node (lf 47832447000599) (lf 138548935098396) (lf 47832447000599) (lf 47832447000599)) (lf 8254890043) (lf 66526426865737) (lf 8121147495)) (node (node (lf 18144022470681) (lf 16644374648) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 1843359) (lf 3227907))) (node (node (node (lf 4764917767) (lf 3490133) (lf 4764917767) (lf 4764917767)) (node (lf 1417379) (lf 131955623329876) (lf 1417379) (lf 1417379)) (lf 1695949) (lf 136904835899561)) (node (node (lf 5570207763) (lf 9664225296) (lf 5570207763) (lf 5570207763)) (lf 6863008549520194945170) (lf 6107603027) (lf 958563)) (node (node (lf 10330320810210796666888) (lf 136350046027806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661785629) (lf 136903762043033) (lf 2039929)) (node (node (lf 123708011454623) (lf 138550545711156) (lf 123708011454623) (lf 123708011454623)) (lf 97926681079912863791333380) (lf 106993846205060452603936802) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3309923) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185293) (lf 136354475212896) (lf 11611185293) (lf 11611185293)) (lf 14027432133) (lf 2056427)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 11437512784544503578662) (lf 102762974726248130400518164) (lf 2056439)) (node (node (lf 102815008792731) (lf 14228414548) (lf 102815008792731) (lf 102815008792731)) (lf 103915996946589) (lf 9150593986187708924056) (lf 2072701)) (node (node (lf 1368227) (lf 1597632) (lf 1368227) (lf 1368227)) (lf 47834058006599) (lf 9003074085041039229124) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 15301640259) (lf 100617059377319) (lf 100617059377319)) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 16040714383) (lf 1957999)) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148088985) (lf 48934106603593) (lf 7852564533)) (node (node (lf 846764701413228684) (lf 1573032) (lf 846764701413228684) (lf 846764701413228684)) (lf 12819292319) (lf 68725987057693) (lf 1958079))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (node (lf 11879653541) (lf 126457259802696) (lf 11879653541) (lf 11879653541)) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 132505178579145) (lf 7584211025)) (node (node (lf 47832447049751) (lf 98966650126366) (lf 47832447049751) (lf 47832447049751)) (lf 12819341499) (lf 53332287234073) (lf 7986798647)) (node (node (lf 53328528793617) (lf 12080144436) (lf 53328528793617) (lf 53328528793617)) (lf 1630403) (lf 1761439) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 1532079) (lf 125358687682646) (lf 1532079) (lf 1532079)) (lf 1695939) (lf 132506789159081)) (node (node (lf 12013707411) (lf 126453501706256) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 14430150867) (lf 974899)) (node (node (lf 10330573015638421454856) (lf 12080021539) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 106115557187765) (lf 136903762026697) (lf 16712130777)) (node (node (lf 123705863938193) (lf 109963377180726) (lf 123705863938193) (lf 123705863938193)) (lf 112713432342661) (lf 55531981545509) (lf 3490073))) (node (node (node (lf 110510650499207) (lf 3539301) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488437388) (lf 15772450916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 13758931085) (lf 68726792429645)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 12819292339) (lf 972894631594852500) (lf 2056419)) (node (node (lf 981886983818403986) (lf 15033720928) (lf 981886983818403986) (lf 981886983818403986)) (lf 7084401006900703232156) (lf 6241869851) (lf 68727732019293)) (node (node (lf 55528894341157) (lf 15033958496) (lf 55528894341157) (lf 55528894341157)) (lf 56629748359175) (lf 9003074083391570215076) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774343) (lf 1925187) (lf 127004935774343) (lf 127004935774343)) (lf 99135754527527676485877828) (lf 62129454243941)) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 62128917192783) (lf 16175194343)) (node (node (lf 17044108140563) (lf 117658213859356) (lf 17044108140563) (lf 17044108140563)) (lf 16711688345) (lf 66526963769431) (lf 16712114389)) (node (node (lf 18144022454295) (lf 14228455508) (lf 18144022454295) (lf 18144022454295)) (lf 12953575601) (lf 105180088500219139439820828) (lf 8389533793))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 11879653513) (lf 136352864600136) (lf 11879653513) (lf 11879653513)) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 1187857) (lf 3178881) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 132506252353737) (lf 132507192074449)) (node (node (lf 118209782145171) (lf 13087522846) (lf 118209782145171) (lf 118209782145171)) (lf 12819325107) (lf 119311441764553) (lf 16712130775)) (node (node (lf 53328528744465) (lf 117659824472116) (lf 53328528744465) (lf 53328528744465)) (lf 46734412161093) (lf 6510321697) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 131955757547606) (lf 4094009381) (lf 4094009381)) (lf 1925339) (lf 9150634525732254580904)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 11363716796102272647188) (lf 14430134419) (lf 811059)) (node (node (lf 14563877001) (lf 1572899) (lf 14563877001) (lf 14563877001)) (lf 139100906021045) (lf 123709622395033) (lf 8389615707)) (node (node (lf 123708011454609) (lf 125356540198966) (lf 123708011454609) (lf 123708011454609)) (lf 125908377247941) (lf 107598678058756990325784612) (lf 3440925))) (node (node (node (lf 110510650499205) (lf 3457383) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 15435915366) (lf 4228243495) (lf 4228243495)) (lf 5436465223) (lf 132507057823949)) (node (node (lf 86321931657363) (lf 10201423896) (lf 86321931657363) (lf 86321931657363)) (lf 12953510069) (lf 1098997070629994644) (lf 1859763)) (node (node (lf 51129237069845) (lf 15436374118) (lf 51129237069845) (lf 51129237069845)) (lf 1432179320012783646) (lf 1794203) (lf 68726792364093)) (node (node (lf 125905692598437) (lf 1925312) (lf 125905692598437) (lf 125905692598437)) (lf 127007486189767) (lf 57731273252903) (lf 3195179))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 13423370312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023109831) (lf 108203214782563297027211302)) (node (node (lf 6198790635083801870468) (lf 3162479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 91277957943850287122137102) (lf 16107044971) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16040730831) (lf 139104127590605)) (node (node (lf 117108525703317) (lf 86871887822876) (lf 117108525703317) (lf 117108525703317)) (lf 16711688375) (lf 103367511405016791359471638) (lf 8121131109)) (node (node (lf 88521223397525) (lf 16107462768) (lf 88521223397525) (lf 88521223397525)) (lf 12953575607) (lf 68725718605909) (lf 139105000128700))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 114912455614661) (lf 66527500755017)) (node (node (lf 918828892453707908) (lf 3162491) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 62127843385361) (lf 132507191861423)) (node (node (lf 47830836387863) (lf 15771861020) (lf 47830836387863) (lf 47830836387863)) (lf 4228358203) (lf 53332287332425) (lf 16443547829)) (node (node (lf 10671579287) (lf 1376363) (lf 10671579287) (lf 10671579287)) (lf 869299194305052832) (lf 1843415) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 483363) (lf 126458065109076) (lf 483363) (lf 483363)) (lf 745551) (lf 132506789388489)) (node (node (lf 7674638256168252850316) (lf 10939924496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 8855446076609906966672) (lf 1085498367650955440)) (node (node (lf 7896026205551422750854) (lf 125354929586206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548349) (lf 123709622509721) (lf 16577781975)) (node (node (lf 106113677910169) (lf 15772057652) (lf 106113677910169) (lf 106113677910169)) (lf 55531042086981) (lf 123709555343520) (lf 3391763))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 15033262176) (lf 12685025453) (lf 12685025453)) (lf 7315497029) (lf 1941739)) (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 9002857884217955877012) (lf 102762089264516544363790356) (lf 2007267)) (node (node (lf 10404369013426501156891) (lf 13422362659) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115557073053) (lf 9150593986187843240088) (lf 2056411)) (node (node (lf 417827) (lf 136351656640566) (lf 417827) (lf 417827)) (lf 8412670170696942895236) (lf 130307766132933) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 14362894422) (lf 56628540137479) (lf 56628540137479)) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 16912449643) (lf 12819226791) (lf 12819226791)) (lf 13893165199) (lf 8855504637150434525356)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 12953493673) (lf 9076770979996205891734) (lf 8389566549)) (node (node (lf 6936696433977169445004) (lf 16912769148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819325111) (lf 53332555767837) (lf 2056431))) (node (node (node (lf 4630814725) (lf 3260741) (lf 4630814725) (lf 4630814725)) (node (lf 11879653543) (lf 117661166649416) (lf 11879653543) (lf 11879653543)) (lf 119311039013061) (lf 66528037642313)) (node (node (lf 113809185431687) (lf 3309947) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 123709085573265) (lf 8855513644349823500462)) (node (node (lf 47830836371475) (lf 10603487262) (lf 47830836371475) (lf 47830836371475)) (lf 4228341787) (lf 48933972287513) (lf 8121147479)) (node (node (lf 53328528793629) (lf 16912810108) (lf 53328528793629) (lf 53328528793629)) (lf 680003) (lf 1794263) (lf 3252619))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 1532077) (lf 136353669906516) (lf 1532077) (lf 1532077)) (lf 1679555) (lf 128108474212521)) (node (node (lf 82814444134824463330082835) (lf 13087408144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 5704933395) (lf 958547)) (node (node (lf 84628054144109948558278664) (lf 138549069316126) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810925) (lf 123709622493385) (lf 8121147497)) (node (node (lf 106113677893785) (lf 12886392886) (lf 106113677893785) (lf 106113677893785)) (lf 97926681115943859833552900) (lf 15504023779) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 15906513101) (lf 1941613)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 11437512784544503578646) (lf 119311307530389) (lf 2023651)) (node (node (lf 120409073885339) (lf 14362001443) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 1794139) (lf 8389615725)) (node (node (lf 1466531) (lf 13423345736) (lf 1466531) (lf 1466531)) (lf 56630151028807) (lf 9003074085041039229092) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 15302418532) (lf 96218610196615) (lf 96218610196615)) (lf 44535120453641) (lf 9076870068535266164902)) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040452239) (lf 138555109113976) (lf 16040452239) (lf 16040452239)) (lf 1712209) (lf 62129856897103)) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711590057) (lf 66526426882133) (lf 7852433461)) (node (node (lf 846763051944411276) (lf 1376323) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819226783) (lf 68725718556749) (lf 137455464202430))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 13422649416) (lf 97318121808009) (lf 97318121808009)) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 927837190414786694) (lf 3441021) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691421747) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 47832446984199) (lf 100066161770526) (lf 47832446984199) (lf 47832446984199)) (lf 12685107379) (lf 66526963769369) (lf 7986667575)) (node (node (lf 18143888220177) (lf 13087703092) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 1695903) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 1925295) (lf 126458199326806) (lf 1925295) (lf 1925295)) (lf 1794255) (lf 136904835670185)) (node (node (lf 14161191059) (lf 15771762704) (lf 14161191059) (lf 14161191059)) (lf 11363464594523139899412) (lf 14698586323) (lf 1007699)) (node (node (lf 10330573015638421438472) (lf 12080930868) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115557187741) (lf 119311307448473) (lf 16712016089)) (node (node (lf 123708011454621) (lf 116560447045686) (lf 123708011454621) (lf 123708011454621)) (lf 125908377215173) (lf 57731139018789) (lf 3522841))) (node (node (node (lf 110511187370119) (lf 3359079) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 15906480269) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 12282388631) (lf 1098997070630109332) (lf 2056403)) (node (node (lf 981886983952621714) (lf 15301640227) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 8255135771) (lf 68727731888189)) (node (node (lf 55528894275589) (lf 15302393956) (lf 55528894275589) (lf 55528894275589)) (lf 56630687948871) (lf 9003074085041038983332) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1597547) (lf 127005875364007) (lf 127005875364007)) (lf 99135164195684672269221896) (lf 66527500755045)) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 53331750412305) (lf 132507192058063)) (node (node (lf 30238247673875) (lf 123155772080156) (lf 30238247673875) (lf 30238247673875)) (lf 16711491737) (lf 53332287348761) (lf 16980549861)) (node (node (lf 34636831121435) (lf 14362673238) (lf 34636831121435) (lf 34636831121435)) (lf 12953575585) (lf 15101288663) (lf 8121098337))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 15637815465) (lf 138551887888456) (lf 15637815465) (lf 15637815465)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 97317584773257) (lf 3211649) (lf 97317584773257) (lf 97317584773257)) (lf 3691405331) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 100615985488007) (lf 109961766567966) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 136903762043093) (lf 16712130743)) (node (node (lf 88521357631641) (lf 123157382692916) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 12986944727638820388896) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3277149) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 136353804124246) (lf 7315234853) (lf 7315234853)) (lf 1053962173398220994) (lf 893035)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363716799950764670996) (lf 14698569875) (lf 679987)) (node (node (lf 7969714099905612644488) (lf 1573027) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 136904298930329) (lf 13946297033705294348346)) (node (node (lf 7084274890716363292816) (lf 126456051843126) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125907840311429) (lf 107598678076771388835266596) (lf 3490077))) (node (node (node (lf 110511187370117) (lf 3506535) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 15772467302) (lf 3154436111) (lf 3154436111)) (lf 7449747535) (lf 132507057823917)) (node (node (lf 117108257235091) (lf 15771828248) (lf 117108257235091) (lf 117108257235091)) (lf 12282405033) (lf 1761367) (lf 1728691)) (node (node (lf 51131384602653) (lf 1925155) (lf 51131384602653) (lf 51131384602653)) (lf 106115691405495) (lf 14698569883) (lf 114852565098911132447113276)) (node (node (lf 125906229469349) (lf 16107700336) (lf 125906229469349) (lf 125906229469349)) (lf 113812943986823) (lf 56631493189671) (lf 3244331))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 14227767363) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023044231) (lf 131407277777095)) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702695) (lf 16108052592) (lf 11879702695) (lf 11879702695)) (lf 14027448463) (lf 139104127590573)) (node (node (lf 117108257235077) (lf 10469269532) (lf 117108257235077) (lf 117108257235077)) (lf 12282306713) (lf 12618104419557713690646) (lf 8121131093)) (node (node (lf 103914386186389) (lf 16643981347) (lf 103914386186389) (lf 103914386186389)) (lf 106115691307167) (lf 51133398294557) (lf 139105000063164))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (lf 132504104607917) (lf 123709085573321) (lf 16040911055)) (node (node (lf 30238247673863) (lf 131951865233436) (lf 30238247673863) (lf 30238247673863)) (lf 4094124083) (lf 66526963769429) (lf 16443416757)) (node (node (lf 7010483411371519295630) (lf 1925288) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1597507) (lf 1843407) (lf 3187075))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380318609442) (lf 14227955796) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 745539) (lf 132506789388457)) (node (node (lf 7674638256168252850312) (lf 11275468816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 1728595) (lf 1085497268139327664)) (node (node (lf 1253401) (lf 126454441230366) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 136903762043081) (lf 16577781943)) (node (node (lf 123705863954585) (lf 131953475846196) (lf 123705863954585) (lf 123705863954585)) (lf 55531042021381) (lf 1859683) (lf 3490067))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 40133852209159) (lf 40133852209159)) (node (lf 15906250925) (lf 15772418144) (lf 15906250925) (lf 15906250925)) (lf 7315628109) (lf 1958123)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 102762974726248130400632852) (lf 2007251)) (node (node (lf 10404369013426501148690) (lf 13423108168) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472877) (lf 9150562459341049888920) (lf 2056379)) (node (node (lf 811043) (lf 138550679928886) (lf 811043) (lf 811043)) (lf 8412670172895966150788) (lf 134706081079493) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 15033172035) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 15944059559941) (lf 3342703) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452263) (lf 16913358972) (lf 16040452263) (lf 16040452263)) (lf 1958095) (lf 9298240007368015970476)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 12953493657) (lf 1777753) (lf 8389566517)) (node (node (lf 720662262378037388) (lf 12080971828) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819325087) (lf 68725987057741) (lf 16846282943))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 123158724870216) (lf 97318121824393) (lf 97318121824393)) (lf 128107132035269) (lf 132506789404901)) (node (node (lf 96217938927759) (lf 3342715) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607889) (lf 132505178595473) (lf 1974385)) (node (node (lf 47832446984211) (lf 10940039198) (lf 47832446984211) (lf 47832446984211)) (lf 8254906427) (lf 66526426865689) (lf 8121147447)) (node (node (lf 18144022437905) (lf 100067638165556) (lf 18144022437905) (lf 18144022437905)) (lf 811075) (lf 1794207) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 1925293) (lf 138552693194836) (lf 1925293) (lf 1925293)) (lf 1794253) (lf 136905372803273)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (lf 33538661834789) (lf 6107619411) (lf 958515)) (node (node (lf 10330573015638421454868) (lf 1376291) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723570810909) (lf 136904298930389) (lf 8121032793)) (node (node (lf 123705863938201) (lf 12214362166) (lf 123705863938201) (lf 123705863938201)) (lf 117111747322053) (lf 8634112179769926238370) (lf 3408153))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906349229) (lf 126459138850916) (lf 15906349229) (lf 15906349229)) (lf 14027432077) (lf 68727060930661)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 11437512780695877238806) (lf 117112149942421) (lf 2023635)) (node (node (lf 981871590655615122) (lf 14362632278) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 6241869907) (lf 8389615709)) (node (node (lf 1859747) (lf 14228652116) (lf 1859747) (lf 1859747)) (lf 56630687899719) (lf 8707908163813707907236) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 15435874371) (lf 127005338443943) (lf 127005338443943)) (lf 57729259986953) (lf 9076870067985174806694)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 53331750412361) (lf 62129856897071)) (node (node (lf 7822230220957885309060) (lf 109961632350236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953395353) (lf 48934106603545) (lf 16980582645)) (node (node (lf 846764701413179532) (lf 1597608) (lf 846764701413179532) (lf 846764701413179532)) (lf 7084410014100092207262) (lf 51132995575837) (lf 8389599345))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (node (lf 11342749833) (lf 15772221512) (lf 11342749833) (lf 11342749833)) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 927837191354318991) (lf 3539325) (lf 927837191354318991) (lf 927837191354318991)) (lf 3959857203) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 118207768879251) (lf 12886196254) (lf 118207768879251) (lf 118207768879251)) (lf 12685107355) (lf 66526426767385) (lf 2040055)) (node (node (lf 53328528777241) (lf 109963242962996) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 1008926177661403294) (lf 3416479))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 1053944579064430754) (lf 14362173526) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1925327) (lf 9150666052579048063176)) (node (node (lf 10403111059) (lf 136349106503696) (lf 10403111059) (lf 10403111059)) (lf 11363716799950764785700) (lf 14295916691) (lf 1007667)) (node (node (lf 10805780629) (lf 12214255651) (lf 10805780629) (lf 10805780629)) (lf 139101174472891) (lf 136903762026649) (lf 1121531563521933528)) (node (node (lf 106113677861009) (lf 117659958689846) (lf 106113677861009) (lf 106113677861009)) (lf 117111478853765) (lf 107598678076773038304280644) (lf 3277083))) (node (node (node (lf 110512261111943) (lf 3408231) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719399) (lf 136354743648356) (lf 3288719399) (lf 3288719399)) (lf 1062963875027648652) (lf 110016824881924623630434348)) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (lf 12819292327) (lf 9002984002601856041108) (lf 2056371)) (node (node (lf 1286173) (lf 15302156388) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 1794259) (lf 8389501021)) (node (node (lf 10773132750418740527108) (lf 15436611686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630687883271) (lf 1892455) (lf 3309863)))) (node (node (node (node (lf 872488965) (lf 3277117) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 16107044931) (lf 127005338427527) (lf 127005338427527)) (lf 99135754527523827993837576) (lf 57731273498697)) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607919) (lf 53331750395921) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 125354795368476) (lf 47830433718291) (lf 47830433718291)) (lf 864791196094234776) (lf 66526426882121) (lf 16980549845)) (node (node (lf 10551681742394114621454) (lf 15033761888) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 12953559217) (lf 1843419) (lf 211114555015280))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (node (lf 15637749897) (lf 117661971955796) (lf 15637749897) (lf 15637749897)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 3342721) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 132505178546321) (lf 1085498367919587536)) (node (node (lf 118209782145159) (lf 116558836432926) (lf 118209782145159) (lf 118209782145159)) (lf 16845889723) (lf 119311441764505) (lf 2023655)) (node (node (lf 88521357631633) (lf 125356405981236) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 15101272273) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (lf 1679437) (lf 909419)) (node (node (lf 1220629) (lf 10200834072) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 8043744303020015894674) (lf 111830139851395718072385586)) (node (node (lf 1269787) (lf 1597475) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 136903761928345) (lf 2072827)) (node (node (lf 1335331) (lf 12214689846) (lf 1335331) (lf 1335331)) (lf 125908377182341) (lf 130307497681093) (lf 3522845))) (node (node (node (lf 110512261111941) (lf 3539303) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 131951596797976) (lf 117108525670547) (lf 117108525670547)) (lf 12282405017) (lf 12618104419557713788998) (lf 9224480056518695862450)) (node (node (lf 85835946946058649289785356) (lf 1335403) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 106115691405471) (lf 16846119067) (lf 139105067180221)) (node (node (lf 125905424130181) (lf 16644571256) (lf 125905424130181) (lf 125905424130181)) (lf 127008023060679) (lf 108203214782563847118798918) (lf 3260715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28aa3aec6630eb9 0x13fa54bc5310a4e 0x18844f14a9987ea 0x146c5204a9b93ba) (w 0x14545284a9d947e 0x140a54eca9d0a4e 0x9ac0c64a9f8992 0xe2412b4aa184d2)) (q (w 0x22cc4374aa38702 0x141c3688500954b 0x1f343de884f0a03 0x1474553c1530a0f) (w 0x28e23980a29553 0x1e1e3c586e30f0d 0xb623c5c51d0a01 0x2aae15a871501e2))) (q (q (w 0x20c4556c8b9109d 0x2ac645c8812955f 0xad40a782ed0f9a 0x22c255ac0f11567) (w 0xa3c17c48b19166 0xdc412b83910f2a 0x17d255bc78706ba 0x7e22f7c5ef0dca)) (q (w 0x1c3d287a70fce 0x1bc437d86108beb 0x4ac28b814e9573 0x19e401d83e29577) (w 0x1d843c084f109ea 0x5d255ec4d50e3e 0x2afe0c78197066e 0x140c560caad0f99)))) (q (q (q (w 0x1484562c1531587 0x1b742814ac780da 0x1b9c2794ac98da6 0x1bd427a44f389f6) (w 0xbb227dc71f0f02 0x2b360998acb856a 0x1c7c567c75f0f01 0x132428984e695a3)) (q (w 0x2b56099850495a7 0x2b5e08783d709ed 0x1e2a56cc0e905b1 0xc744c9478b824a) (w 0x1c5c5674adb93fe 0x272c33c89be95bb 0x19e45214adf938e 0x2532570ca4b149e))) (q (q (w 0x2b8e5368a010396 0x2b96189830f1325 0xdfe1bf838704ad 0x27ba1c3c5c90bfd) (w 0x2b9e4ff89ed0aa6 0x2ba62ab855f1455 0x2ba451d85551499 0x23bc2a988f095d3)) (q (w 0x28ba574cae91202 0x28ea2aec55f0aba 0x15762ae8a6b0ab6 0x2404477855911e9) (w 0x22cc3ec455d8aba 0x26dc2aa89b88fb3 0x2bb63af878495d7 0x210a577c10909e9))))) (q (q (q (q (w 0x27fa578c84f1172 0x2bce535894b0396 0xa5a57ac31b15b5 0x19e45684af78d46) (w 0x266c4d489ad1342 0x2bee18b89aa95f3 0x69a56dcadb15ea 0x15444cf41a78716)) (q (w 0x1c845764af59336 0x13a257fc36315fb 0x145427f8b0195e2 0x1b7a581c4c90e0e) (w 0x1d5a449c7bd1126 0x1c6c3ab4b058e2e 0x1ce431e8756960f 0x202e44e880a9613))) (q (q (w 0x2c2e517854914a1 0x2c2c2a2855b1459 0x21ec44888529617 0x2c3e5588806961b) (w 0x1d7c1c2869b0f29 0x25344a48b118e8e 0x176a589c935128e 0x22cc4224b158db2)) (q (w 0x27d258cc863162f 0x2c6e4c989ff0c96 0x264c4f6864d13e9 0x2c7e33c85ea963b) (w 0x2c864f6855513dd 0x2732591c64d0bd5 0x2642592c993060e 0x2c94593c303062e)))) (q (q (q (w 0x2ca618088e8964b 0x2cae59288e711c6 0x59a432c86710c9 0xb6a0b3c5750662) (w 0x1432198c7b71012 0xc64480457587fe 0x2cb656d88e311d2 0x1f6c423c89d108d)) (q (w 0x69e0e281a68fb7 0x149c2758b190b79 0xc344744b198e0e 0x13c2597cae511c6) (w 0x1d7c3c14b31879e 0x2bbe3938aee9667 0x2982581c72d1605 0x7344824b358c3a))) (q (q (w 0x2ce62b985bc966f 0x242a150c2a104ad 0x2cf64888b3b862e 0x2a8a59fc3171261) (w 0xbaa5a0c96b1492 0x13ca140c28104fa 0x12ec2e24b43879e 0x2d1e15a82da968b)) (q (w 0xb5616e86cf05a9 0x1f7216ec6790f0d 0x1c7c52647dd8f72 0xc5c4c74b498e2e) (w 0x26e25a5cae51362 0x20fa5a6c7210e3e 0x91c224880110be 0x199c3518256969f)))))) (q (q (q (q (q (w 0x1e0c360835706ce 0x2d4e200801a96a3 0x1e125aac71f0f09 0x13aa5abc72106c6) (w 0x1e12272c4e50d9a 0x1ed440144eb868a 0x22cc44d4803848e 0x1b6c2ed4b599012)) (q (w 0x2d76390878496b7 0x1d8c12b4b5f86de 0x2d8e38f84f496c3 0x2d9621e846b087d) (w 0x6a5b3c8b31011 0x1e1a512c989144a 0x219c4074b698cfe 0xb6c5b6c84b16d7))) (q (q (w 0x22444244b6f89d2 0x176c2748b7190e2 0xf3c07f84f296e7 0x23fc31388f696eb) (w 0xe361c6825696ef 0x212a582c7371609 0x1c545b74b7990ce 0x26f40ec89b096df)) (q (w 0x2d4e1d98b5296f7 0x2df652881d913e1 0x1e1a5bfc6fd0a19 0x2c5c44d4b818cda) (w 0x21d645c88749707 0x13a25c2c6790d81 0x20041234b878dba 0x2e2638f8aec9003)))) (q (q (q (w 0x1e025c5c4710d7d 0x2ade55b8b8d8dd2 0x2e3e34082a30d8d 0x24ee497893b0035) (w 0x14025c8c5930305 0x202c45a4b938a36 0x1ce45838a2a9017 0x1ce45834b958c12)) (q (w 0x14a45ca83ff147e 0x2e5628786090a66 0xffc479831d1339 0x14944784b97972a) (w 0x14944f64b9991de 0x1c6c5cc831b13de 0x1ce45ca8b970eae 0x27ba5cac50f0c12))) (q (q (w 0x144428e88f10636 0x182439c8b07172a 0xf542f84b958a1e 0x2e6e3b486fe972f) (w 0x1d5a5cec6dd05b1 0x4cc46e4b9f8aa6 0x2e8e44b87aa9743 0x1a3a5d2c0070ffa)) (q (w 0x2e9e2f585f104da 0x2ea61ad836d04ad 0x11240038ba31079 0x2eae15a82d69747) (w 0x20ca5d6c4890815 0x17aa419c8451166 0x1a142f64baf8d0a 0x2ece15a82ea9763))))) (q (q (q (q (w 0x2ed61ae837104ad 0x175a3d9c7b50f65 0x21bc27187b58db2 0x1bfa437c7b7108a) (w 0x219c42a4bb7858a 0x1bfa5ddc8191773 0x3d42734bbd8ec2 0x2cb25dfc7150b1a)) (q (w 0xc644d84bc18e96 0x88c5e2c3151787 0x2f1e03081eb051a 0x2f264fa83bf13d9) (w 0x204c3de884309ca 0x1b7436880f105d6 0xba409189369797 0x139c42187bd1026))) (q (q (w 0xc644e682b51796 0x2e5410483ff0b66 0x88c1ba858b0e1a 0x3c403081eb051a) (w 0xe2c4a04bcb978e 0xba439a812313e2 0x204c1ba82b505d6 0x2732175c8430f7a)) (q (w 0x275c3c589350716 0x210c3de884f05d6 0x132418c89f085d7 0x1c341f482eb09ce) (w 0x1d5a175c0f10b16 0x14245e58bcd8e32 0xa341118bc705d6 0x18410481eb0e72)))) (q (q (q (w 0x275a175cb950c12 0x2f1e36982b509fe 0x2f2e4e683191321 0x6a40e08abb1235) (w 0x88c18f8287074a 0x2f3e07882cd03d6 0x27c45e8c73509fd 0xd3c5e58bcf0632)) (q (w 0x203c5e382d9068a 0x1edc3dc884f0f9e 0x210c422884b0f7a 0x212e078870d09ce) (w 0x27c45e3c3191339 0x162c42584c9179f 0x2f4e1a283a49097 0x2f56188879b138d))) (q (q (w 0x2f425ebc79b13f9 0x2f545eb4bd18992 0x2f1411182870d8a 0x158c21485b71096) (w 0x1b8c3b287570a12 0xfa424482eb0f2a 0x1840f585b90e72 0x2f045ca860d0c12)) (q (w 0x1a0c22e42eb89c2 0xecc36286c10902 0x2f5626484e69097 0x1e6c4fe86830d7d) (w 0x95c28485630852 0x1d943b3845d0eae 0x1e54244866b0dc6 0x16e41d982f7060a))))))) (q (q (q (q (q (q (w 0x1afa5ecc4e103d6 0x26a25edc6c504ce 0x8745ec4bdd8f36 0x1834304873905d6) (w 0x2f6618c839685d7 0x1e5428486e30ead 0x1c6c29e875697bf 0x2b3639a8acc97c3)) (q (w 0x12245f1c7650b6d 0x1a443604be58f2a 0x1bfc38d87191496 0x8b41cb824d0676) (w 0x1a4219dc28d0632 0xcea5f3c6bf17b6 0x16dc227845b0aee 0x7ac14682230912))) (q (q (w 0x1d9c5ec433b80c2 0x7ac14682230676 0x1b14525433b80c2 0x95a5ecc5530852) (w 0x1c6c5248a4b1096 0x8b45f4cbd90eae 0xe3c24485af0816 0xecc14682230676)) (q (w 0x1dac03081eb0b72 0x8b4111433b89fa 0x102c3ab8bd9050e 0xcec3ca84890dc6) (w 0x13f403081eb0766 0x10a435f8a4a8677 0x1d5c5f482670aa6 0x1b8c3b3840b04ae)))) (q (q (q (w 0x2f9424485af0cd6 0x87417b83b30f2a 0x16e439c84fd0676 0x1834304806103d6) (w 0xcee175879b0c16 0x88c305c31913dd 0x1c6c3ca828d05ee 0x2f6603081eb0dc6)) (q (w 0x2eb25f2c76704ad 0x1d5c2848a3f0aa6 0xecc175833b17b2 0x183430480610e72) (w 0xcee5dd82ee85d7 0x2eee09582b50a02 0x20da554c1251551 0x37c0ca483790ce))) (q (q (w 0x1f563dd87d497b3 0x24325f4c3bf09c5 0x211c45a4beb81d6 0x1eb43d58006908f) (w 0x1eb638c85ea8f57 0x139a45ac28d0445 0x1a425f6c2db0dba 0x2fbe36086c508da)) (q (w 0x206a5cdc4d91735 0x85c12b481b8f76 0x2fce0b5819297e3 0x20425fac0f1168d) (w 0xaa406447bb8f76 0x2e965d282469023 0x91a5fbc319131d 0x20f422447fd8ffa))))) (q (q (q (q (w 0xd4e1a98256907b 0xd661b5835904ad 0x1d5a1b5c9fb1222 0x182439c87170a12) (w 0x2fee18c8a0097f3 0x2f7c14682f70446 0x1840f5873917f2 0x1f3a5fcc60d0c12)) (q (w 0xb6a404c8091166 0x20d25fec71501e2 0x2ffe3e888359122 0x231a5f5c0f117d5) (w 0x1a1c2f64c0180da 0x30160db89109807 0x1f3a5fcc2eb17f1 0x1e940034c07962e))) (q (q (w 0xc644d647a58f4e 0x211427347a79402 0x2ab440347b78f6e 0x2aec5608504908b) (w 0x302626487350256 0xad4605c33b0a09 0x1e52606c7350256 0x19ac5f24c0f870a)) (q (w 0x139c603814e97cb 0x304e60384e69823 0x30560f081e517f9 0x264a60bc2eb0f4d) (w 0x6c45544c198432 0x306e16283429553 0xbdc60ec75f0f29 0xbc436982e8983f)))) (q (q (q (w 0xba41ba8c1c85d3 0x141442a87b91032 0xbc6264812b0e6a 0xc643dcc8b51839) (w 0x7ac17382f113e2 0xc143dc42f18412 0x21560f587b98632 0xbc442a8c1f1399)) (q (w 0x2156092893485e3 0x305a45ac3151325 0x1ce41f48bf905e2 0x2f045ca860d00c2) (w 0x2e562a9840a85e3 0x13f45d6c3b31759 0x305e2088ae697f3 0xbc4030874b17f2))) (q (q (w 0x1c5c30487390eae 0x307e17889ee97f3 0x2fe460f853d13e1 0x1c5c30487390eae) (w 0x1840f587390f72 0x1cd45dd47b98c1a 0x141436e82ee9777 0x307e1ef85f097f3)) (q (w 0x293a610c6dd0a09 0x3b40aa42eb85d6 0x1ef440982ee9847 0x1ee417882ea8f7b) (w 0x1f4c5b582d885d7 0x54a364c6c905e3 0xf7c27947b997fe 0x135c16386fe9027)))))) (q (q (q (q (q (w 0x306660c89cc96d7 0xecc3ab8be11729 0xbac2448b958e36 0xbae30480610e72) (w 0x1cd46054c258616 0x309e18e82229817 0xd4a2afc55f0815 0x13244ce435386be)) (q (w 0x1840f58c269853 0x155c5834c2b85d6 0x12242af8756985b 0xecc5ef87950dc6) (w 0x3094615828d0abf 0x1824030873905d6 0xc2c61342eb8c1a 0x1840f5855f051a))) (q (q (w 0x30962ac899e8abf 0x1b8c24487570816 0xa345efcbdf0f2a 0x1841d981eb0446) (w 0x27342648c0c984f 0x23a44f889ef1362 0x30ae58782d8981b 0x27c4596851713dd)) (q (w 0xfa43a58209181a 0xc5418c8489172a 0x1ce430482eb184e 0x27ca606c0610c1a) (w 0xc646068c2f8b4a 0x18343048739184e 0xbdc5ef4c0d85d6 0xecc39c8c0d0432)))) (q (q (q (w 0xbac306860900c2 0x183430487390abe 0x182623885ec8abf 0x22e44364bdf8be2) (w 0x303636d85d890db 0x309e362846d0d81 0x50a604c5171811 0x17fa618c0170026)) (q (w 0x1082619c5050db2 0x16642734c35894a 0x18c42e68612986f 0x1aa412b4c398e72) (w 0x30f641984229877 0x1d2409d84db0a19 0x2a7c57884e68277 0xd8c5478352987f))) (q (q (w 0xd541b282569883 0x304e609814c9887 0x2f24622c71109d1 0x22a44154c4793ea) (w 0x10845ff814c9057 0x312636c860297ff 0x1842557caaf083d 0x8243004c4b8b9a)) (q (w 0x2b4c5788504989b 0x132439883ef0a26 0x313e25885c495a7 0x175a423c8470ef9) (w 0x224443d4b7196e2 0x21c6448887090f7 0x224610483e90c25 0x2262624cc490a09))))) (q (q (q (q (w 0x314e2808c51955a 0x64262ac16b0685 0x2e0c2734c5782d6 0x316633c87829707) (w 0x14142ed886d109d 0x213e2e483ef077e 0x1e52436c0550c25 0x1cfc30b8c5b8de6)) (q (w 0x317e39f861298bb 0x1b12630c46d0b89 0x1a631c6450976 0x1cfc30847b38f66) (w 0x1b8c3708c0e98cb 0x31a605580c698cf 0x18021c6c3910719 0xce437f43918b92))) (q (q (w 0x31ae2e486028673 0x1e52636c73107de 0x18e421f4c6f97ca 0x16405f4c718976) (w 0x148451d405980a6 0x21e644e887898e7 0x1c0c28a84c9186d 0xd9c1ab8256913b)) (q (w 0x1c5407a8c3698eb 0x30fe2648c3e986f 0x1f9263bc3ef09fd 0x17943c047e5904e) (w 0x31c62018c7098f3 0x29e263dc6f30be5 0x28a63eca3d077e 0x7b416540a3806e)))) (q (q (q (w 0x103e1d9840e8597 0x1022356c6670d59 0xecc20644098766 0x173e1db85ce881b) (w 0x137a205c3b30815 0xec41f344df876a 0xf861d883e087cf 0xf921f1c3b107c5)) (q (w 0x7ac11143e58762 0x89e0f582268447 0x1a32112c1eb0449 0x1994347468d8cca) (w 0x1a4633286908d1f 0x812103c1e9040d 0x1cec5f0420583d2 0x19de32e867697c3))) (q (q (w 0x842107c1e3041d 0xea41e6421183c6 0xf2e1d483ca879b 0x1a620fbc1e103ed) (w 0xea41e446998cbe 0x172e33085ca8793 0x2d1a0fcc1e103f1 0x1c545fa4b478e12)) (q (w 0x2ec638e8bb097eb 0x2e5a1b5c95d06d5 0x1c746014b978e46 0x307e3918c1e9807) (w 0x2a62636c61f18d9 0x93c4254a998e62 0x212e22c8abc849f 0x213a55bc75f156d)))))))) (q (q (q (q (q (q (q (w 0x7842fa484f8e62 0x1ec63d880068beb 0x1a3d4c7a9000d 0x1f1406640078f5e) (w 0x1f163e380cc8f5f 0x91a066c7c90199 0x1fec12347c78ff2 0x91e3ff82468f93)) (q (w 0x1122142c8050509 0x20ec22447f99072 0x1ffe41f84488ff7 0x172a224c8410891) (w 0x225436f45cb90d6 0x2016455875c8dbf 0x1d7241cc8af0eb9 0x22943ae483b915a))) (q (q (w 0x1f8645c87e08ebb 0x1b7a3d7c8b30f5d 0x219c3e946df9166 0x1f8e43387e28fa7) (w 0x1f7a3e2c8670f89 0x209c06647df904e 0x20864538820819b 0x1f1a413c8a71109)) (q (w 0x229c3fc47c7914e 0x1d76453875c8ff3 0x1ea23f4c8a90fd1 0x22a43e447a99152) (w 0x1fee45487fa8f93 0x1fd23f5c8970fd5 0x222c3f647f5912e 0x20b6445882c8fdb)))) (q (q (q (w 0x91a003c88b000d 0x217c3d842479116 0x1ffe42f87fe8f63 0x1f023f8c8250fe1) (w 0x114c00d47c1904a 0xed61da801a88a7 0x6a1d8c3b10035 0x287400d482592be)) (q (w 0xe9e1d3801a907f 0x6a1d9c3b30035 0x113400d43b7876e 0x116622c801a889b) (w 0x6a420c9970035 0x281400d485f942a 0x21ae504801a90cf 0x6a442c9eb0035))) (q (q (w 0x288400d488b9452 0x225e506801a912b 0x6a452c9d10035 0x23b400d48a79432) (w 0x22ae508801a9153 0x6a456c9b50035 0x245400d48af919a 0x6600c845c8037)) (q (w 0x1172459c96308b9 0x5422e400f801e 0x11764c088b2802b 0x20922e7c1ef0b9d) (w 0x25fc41f482583be 0xe9e4b083a6907f 0x172a1dbc1ef076d 0x254442045cb83ce))))) (q (q (q (q (w 0x217e4bb885e9083 0x21aa433c96710cd 0x2574442486b92d6 0x222e4c6888a910b) (w 0x225a44ac9851129 0x2564452489792de 0x229e4bd88a6914b 0x22aa454c8e11151)) (q (w 0x255445648ab92e6 0x22be46288ae915b 0x212a00dc9090035 0x1d0c55b484b889e) (w 0x213e30f884e9167 0xed245cc07518e1 0x13d427984d707ae 0xadc5d248c58e3e))) (q (q (w 0x6451242b78572 0x2336545800f002a 0x191425d83d90881 0x24563a3861291db) (w 0x206c176495f8432 0x1d8c151837292c7 0x19e43c387810d8e 0x1afa4c0c6470e3a)) (q (w 0x524cbc67b096a 0x1e124dac59f0b4e 0x27ae34689d184de 0x13d427984710dea) (w 0xb62502c4fb0e3e 0x194c21f4a0996b2 0x147c5154a0d8976 0x1c145214a118a2a)))) (q (q (q (w 0xfbc4e04a158e0e 0x1a6c3604a19936e 0xfc43d54a1d8c76 0x2886281850109a2) (w 0x28a64e38627137d 0x2ade4ed862713c5 0x2af6313862d1461 0x2e9653c86271525)) (q (w 0x31c63968515153d 0x31fe52186271495 0x320630e862714fd 0x29e24f5c9eb0f01) (w 0x26fa641c7030e0a 0x27aa642c7050e12 0x1d7c643c4f108e2 0x26fa644c71f15a2))) (q (q (w 0x2f92645c9b70c56 0x1e54308867d042e 0x173439f869b143a 0x8643084c8d8c8e) (w 0x191c2e68c8f8d36 0x14a45264c918e86 0x13342658ba29927 0x325e60384e4992b)) (q (w 0x2e1c16c4c9982aa 0x2d825c3cb67162e 0x2d863c3878504ce 0xa96152829d04ad) (w 0x315264dc11d0f55 0xaf41764c558582 0x138a64fc11d193b 0x19b45994ca18b02)))))) (q (q (q (q (q (w 0xea41d78a130bae 0x32962e986de9947 0x329e1c2838b1269 0x123c654c5ad1199) (w 0xbb2655c741183a 0x2ac427386dd0da2 0x53c3e787cd162e 0x1b741764cad8246)) (q (w 0x32c63b18784995f 0x2212052c4730149 0x32ce00780150032 0x1ee04b807b0191) (w 0xe92039c07318d1 0x17644ba4c698716 0x326a65ac1e103ce 0x48c1764c9b824e))) (q (q (w 0xdec1238822996f 0x37c27a4823864a 0x32ee1ba83a49973 0x289265ec53b09e9) (w 0x2b5a039c07b00e6 0xea4271407b8e4e 0x1a045994ad7875a 0x31a2660caa3197f)) (q (w 0x220433b4cc38382 0x20ba440c65d0ff2 0xea401583c90f66 0x199c1478ba8998b) (w 0x7246344cc783d6 0x332e2d989369993 0xe42025c04b0c05 0x227a13bc27904ee)))) (q (q (q (w 0x1d442ec827990e2 0x3336382872b0b92 0x139c27283c51929 0x1240254ccf95ae) (w 0x12e36887508093 0x54c368c7d51145 0x16cc4a64cd18ea2 0x335634d86c499a7)) (q (w 0x32f266bc5c90bad 0x1bdc3c24cbd89a6 0x2bfc4fc4cd985ca 0x119c2eb4cdb951a) (w 0x33663908cd888cf 0x1a6c31c83ff0c1d 0x337e26984f899bb 0xec2635c72b18d5))) (q (q (w 0x128c2114ce1807a 0x6400a885e99c7 0x1cac1c84ce5801e 0xd8c4c68c408723) (w 0x339e0e081749883 0x32ca670c1e919c1 0x1e645004cb393f6 0x197433085d699d3)) (q (w 0x33ae09182ee8cbb 0x32fa44fc87b113d 0xeca1b6c72106da 0x125421f4cbf8032) (w 0x1a7c10e861099db 0x3c00a889699df 0x1ca678ca590032 0xf3c21c4073837e))))) (q (q (q (q (w 0x16b402888cd0966 0x134c3a085b10a1a 0x132c2714cf38802 0x1f4441a842299eb) (w 0x31ba3e8c1530946 0x31be153829f1546 0xe9220fc3c3083d 0x309a67bc2af0392)) (q (w 0x1a6c63786390d36 0x183c147825699f3 0x1a0437987630c26 0x10fa67dc7870f0a) (w 0x233267ec63907fe 0x1e0a67fc4a90966 0x1a7c30a4d018ec6 0x2ea434087829a07))) (q (q (w 0x546704d0584ae 0x342600783e29a0f 0x3282685c81b10fd 0x14f427a4ca18996) (w 0x16cc49c4d0d89a6 0x34463e9814a9a1f 0x344e153829f04ad 0x16f268ac36d1545)) (q (w 0x2a942eb4d1790c6 0xfe42008cbe9a33 0x6400a88948803 0x134c03d4cbf950e) (w 0x2d941f3843c9a37 0x183c14782229a3b 0x19a42e74d1f8c26 0x10fc01984368b9f)))) (q (q (q (w 0x34861f384368cd3 0x2802691c10109ed 0x1a845f34bd797ae 0x349e04d81969a4b) (w 0x2b42694c6a30f29 0xe543ca4d2b8cfe 0x1cdc3ab4d2d8d46 0x1e1417184f49a5f)) (q (w 0x34ce09189409a63 0x175a671c06d19c5 0x34d638583bd0ce6 0x34de29a85331475) (w 0xf8a56bcad7140d 0x8341774d3988e2 0x1ff43d88c9b1a77 0x11ec2ff4c9b9002))) (q (q (w 0x221c34c447d88fa 0xea420d8a02910f 0x9740fb4d3d8756 0x33763a08cdc83ef) (w 0x1392647c63b191d 0x326a69fc3c701de 0x1c1c61f4c9b8e66 0x157e2af86109a83)) (q (w 0x103a6a1c7370c1e 0x1c6c27b4d458912 0x35263cb89a89a8f 0x1e026a5c7431839) (w 0x19f45514d4d8cf2 0x1cfc34d8c6e9a9f 0x21b6029886c9aa3 0x26b26a9c67b0d8d))))))) (q (q (q (q (q (q (w 0x189c4d44d558f32 0x1d41da4d579342 0x35663cc89aa80eb 0x17fa6adc4890819) (w 0x31c234ac69507da 0x18944d14d5d8266 0x20a41e54d5f9332 0x18844d448298f4a)) (q (w 0x13e26b1c9a31ac3 0x1e6c4d64d6589aa 0x19f410085ec9acf 0x35ae31689a89ad3) (w 0xbae30782eb0c21 0x17b25f4c71117d1 0x17343d64d6d8b9a 0x134c2864d6f8c62))) (q (q (w 0x35ce3988a9e9ae3 0x14026bac5471331 0xda45764d7787de 0x18c42e682ea9af3) (w 0x9744404d7b8e72 0x47c09487b29afb 0x35fe41e84491442 0x36062808b0d0bfd)) (q (w 0x13c2586cb0d0c05 0x134c2784d838772 0x361e3cb89ac9b0b 0x36262a683d509e1) (w 0x30ce55688751865 0x13a26c5c4bb0d8d 0xefc2724b7196e2 0x4ac28245258a4a)))) (q (q (q (w 0x107403688ca9b1b 0xea41d584950982 0x363e55888989197 0x364638c85cd0dfd) (w 0x13d26c9c785144d 0x1c6c6cac4f10076 0x27a418c89949b2f 0x325e64b814e9b33)) (q (w 0x3ac0db858d0a52 0x36763ea814e9b37 0x13926cfc0e9029d 0x36326d0c0eb0b1a) (w 0x1cd41d683ab0a2e 0x36965b682d89b47 0x1c2429380f5177e 0x36a618b89949b4f))) (q (q (w 0x280a6d5c30d1329 0x1d426d6c6250a9a 0x36c65568daf9132 0x13ca6d9cd8d1415) (w 0x244a6dac10b07ae 0xd141b482d901d2 0x175a6dbca270f0a 0x19e450987050c56)) (q (w 0x36e61d783a90cda 0x9e63a882790bad 0x2b526ddc4bb1405 0x183a56ac3ad0756) (w 0x1cfc3538dbd87f6 0x3c04f8abe9b7f 0x6450d83a702de 0x17142d385ab096a))))) (q (q (q (q (w 0x1c743c0409f9436 0x6400783a69b83 0xb626e2c4ab1b87 0xaac4ca4dc781ea) (w 0x372e3cc8a269b93 0x8126e6c6791665 0x36a44f44dcf84da 0x374e1b487869ba3)) (q (w 0x1e122bac7450ae9 0x12d46e24dd586d2 0x1e746e68a1e9b8b 0x375e2f484f89b9b) (w 0x13da6eccdb11b19 0x16ac50744f787aa 0x44c38f8a270f32 0x20726edc0d102de))) (q (q (w 0x7cc19583510eba 0x224c43885dd05b2 0x210c424866d0f76 0x13a43b58787109a) (w 0x42c50387290a5e 0xea41d68ddb02ee 0x1cbc3a58447075e 0x26cc38482b511d6)) (q (w 0x376c0c380df1426 0x1d643b88d928bbb 0x210c3dd889305b2 0x281c29784e9109a) (w 0xea41d681870216 0x61e06f8709075e 0x72c63482ab0641 0x1e5c3cc8a1f141e)))) (q (q (q (w 0xcdc1a08d930e96 0x1cbc0c3817302de 0x3444d982b511d6 0x3441d389cf0bba) (w 0x3466d58dd10af6 0x15d406b81a50281 0x18745018a170a76 0x61e2698dd10c56)) (q (w 0x37620d2c71f0f11 0x14e45018a0b0c56 0x27c2eec50f0a9a 0x1e6450f8a0f03aa) (w 0x1cbc1d683ab0f2e 0x364e38f8d788e53 0x284c3948dd9944e 0xeb41d585dc8e53))) (q (q (w 0x1eec6db45dd8e5e 0x280c6dc86f510e6 0x177446284fb09ea 0x1dac38482b512c2) (w 0x328a462ca1f0e3e 0x1eec55282d9068a 0x1c243a888a31136 0x1a045518c1c9947)) (q (w 0x354439f8a1d0d36 0x328c30e8a17132a 0x287c4628a0f0a6a 0xad43978a1b12c2) (w 0x2812462c71f1426 0x1abc3ce8a0f0bba 0x17765098709118a 0x175c3a781871b65)))))) (q (q (q (q (q (w 0x2ab444988710eda 0xd3c16c8807101a 0x244c07485dd144e 0xea41d683ab0e52) (w 0x23ac397857b075e 0x1c244e782b51ba2 0x3445098dab1366 0x19fc3348d2081a3)) (q (w 0x61e6c584bb0a82 0xd422eec1231a1d 0x1d7440e85dd1b36 0xffc0c38a0f0e53) (w 0x287c5018a170556 0x189c315861d144e 0x1dc450589950c32 0x368c3a881f30656))) (q (q (w 0x224c44d8bf51556 0x210c58b87bb155a 0x14bc07884e9109a 0xeb450980d1140e) (w 0x1cbc22383af0752 0x273c15a8dd111d6 0x3466d589b30e12 0xda463a8d2d02e1)) (q (w 0x1d7c3a08dcd066e 0x1e745138a1f0e3a 0x5c650d89610f32 0x1d7c0c3c3670f05) (w 0x1694507474f8e3a 0x15ec06881710ebb 0x1d3e343874e82e3 0x323404f8dad142d)))) (q (q (q (w 0x244c4ca81d50556 0x2b5c16c80df01d2 0x1dbc3b88a1f141e 0x1c244b087970f32) (w 0x3a46bc8912813f 0x13ac3b6c2b505b2 0xdd404f8a270e3a 0x226417687590ea2)) (q (w 0x206c3dd8b170dbe 0x4ac42b8851155a 0x5c450585231b1a 0x15ec1d783ad0756) (w 0xad46e888eb0e5e 0x36ac4d98709139e 0xcdc3c2409f81a2 0x5c64658dba81a3))) (q (q (w 0x215a40ec75f16bd 0x19fc3c048c592c6 0x27e04f89e89197 0x2bb2068c0d102e5) (w 0x1c5c5764961868a 0x2b5e6cc8a2292c7 0x1eec439409f813e 0x3634560814e9947)) (q (w 0x3486244850c9a1f 0x2b32696c2b5196d 0x1ce43ab4dad9036 0x36de2948da09b67) (w 0xeac0db851d1a1d 0x343e0958735075a 0x36ee38b854f09e9 0x1d5a6e2ca1b1b89))))) (q (q (q (q (w 0x36ca6e6c7390c6e 0x16945054ddb8c62 0x343638d8d0c9bbb 0x20626efc4710d19) (w 0x1cec3ab47e38fc6 0x136400a4de18e2e 0x10fc5b2850d0906 0x14c02e873b0a8e)) (q (w 0x37961f085f09bc7 0x27a202ec05d0a19 0x21b468e4de783aa 0x1d5c372871b0e32) (w 0x1ce4004863d0806 0x1c5407884e89bd3 0x17b26f5c3a9075a 0x17943ab4ded85c2))) (q (q (w 0x13ee27d84f30dde 0x15ec24184b50029 0x1b40a94def8b8a 0xeac28e8d8c9be3) (w 0x1b126f9c735075a 0x1c3c16c4df5855a 0x1c8c27b4df7856a 0x37e638f8b3089ef)) (q (w 0x5ca6fdc4d30a76 0x13d20b9c7630afe 0x11026fec71f020a 0x15ec0684dff8952) (w 0x1d7c700c01101a3 0x380e3cc8a271af2 0x372e701871f1b95 0x380e3cc8d79144d)))) (q (q (q (w 0x21343ef84eb0301 0x36840db858d01d6 0xea4701891302e6 0x289c29a801102be) (w 0x285a6d0ca070f32 0x18ac30e8a0319ba 0x226c6f987511416 0x210c58b8a1f155a)) (q (w 0x26cc5098deb0f3a 0x368437287210e3a 0x281c3838799144e 0x23ac29a872f1b96) (w 0x288c04f8dd113d2 0x3426d0c9cf1b32 0x27c008871f02e6 0x3ac5808da281a3))) (q (q (w 0x35326d1c3a9075a 0x1c847004d4d8e3a 0x440b980f51366 0x281c5818a071226) (w 0x27c1d483ab01a2 0x317a068cd991446 0x5ce20185cd0436 0x26cc38f8deb140d)) (q (w 0x27a41b48aff15da 0x148c6c68851162e 0xeac0688dd111d6 0x3664511872f075a) (w 0x36843ae40d1939e 0xbb2068c0d11416 0x1e1a3aec1a10fc6 0xad436f47e398c2))))))))) (q (q (q (q (q (q (q (q (w 0x34f43168a1e98bf 0x5c6501849502e2 0x287a630c2b505b1 0x34f650d87971bde) (w 0x442bd816f0396 0x283c0688a2713d2 0x27c6cc8a231b42 0xe946e48a1e82df)) (q (w 0x5d419e83370f2e 0x5bc0ea8d3c866f 0x283c0688a2713d2 0x27c6cc8a231b42) (w 0x15ec2e0833682df 0x442d58a23144e 0x283c06889e902de 0x27e04f8d991b42))) (q (q (w 0x3460ea83610321 0x37ac06f89b313d2 0x21444898b1709d2 0x281c6c687071b46) (w 0xeac2a0854d1416 0x1cbc04f83a9075a 0x244a0b7c50f139e 0x37c07589b301a2)) (q (w 0xea41d684e91bd6 0xaac3634337940e 0x287c4ca8db91a7b 0x5c43a886190c5a) (w 0x20d4438889b1b43 0x368e5018849162e 0x2a9441a88991b41 0x36344288853155a)))) (q (q (q (w 0x368c19b85391416 0x1cbc04f83ad0756 0x5bc50189cf0a1e 0xaac66a4da193d2) (w 0x36e64ca8a171b47 0x5c43a886190c4a 0x214c55688351132 0x282c3cb8d8d143e)) (q (w 0x1cbc1d683ab0a72 0x287a6e4ca030a1e 0x186431686251b72 0x20d444d81710ea2) (w 0x372419b8849162e 0x1cbc04f8da1144e 0x5bc50189cf0a1e 0x2bfc4d9416f93d2))) (q (q (w 0x5bc3818709144e 0x19e4567416f93d2 0x374447541718e3a 0x27a20b7c16f066f) (w 0x3712567c995061a 0xf542794da1802a 0xed2084c1091b73 0x71c49c4dc589ae)) (q (w 0xeac6c68ad511d6 0x1cbc3a841c7875a 0x372626b84f495ab 0x34026e1c0151b85) (w 0x286c6d04d018cf2 0x286c6e14da18956 0x370e14486c29437 0x1a3a476c07d11d9))))) (q (q (q (q (w 0x14543a84dcb84e2 0x135c27b4dd18e0e 0x38062e685f09bdf 0x3162701c797144d) (w 0x287c5098c598e3a 0x1712702c62d0c56 0x20c67e8a0b038e 0x284c30e8995142e)) (q (w 0x280c3978c590976 0x1fb44024e079c0a 0x111c001862703f2 0x10dc5b483e68007) (w 0x282c67e83ff005e 0x23ac30e8d8d142e 0x316425d8e071426 0x38145018003143e))) (q (q (w 0x96c30c8771144e 0x1d643a883450656 0x224c44d8b4705b2 0x210c58b87bb155a) (w 0xeac06f84e9109a 0x1cbc1d783a9075a 0x281c4d98709056a 0xf9c0d48c4e8fdb)) (q (w 0x19403f843702aa 0x36345058cfd07fe 0x21343ea8e0711d6 0xea41d683ab09d2) (w 0x186450387090e5e 0x284c4ca861d142e 0x381450184bb18b2 0x244c0e781909427)))) (q (q (q (w 0x73e07880f511d6 0x226c3a8875f1425 0x13a44218b17155a 0x27c1d483ad039e) (w 0x281c4d987090e5e 0x273c0b78acf0fda 0xeb46d284e8839f 0xda44f44a138752)) (q (w 0xd1450980f51226 0x1c244e782b5039e 0x73e5038acf1366 0x368250bc4b50b89) (w 0x33f650b85c50b3e 0x368607888eb03b2 0x284c42187711125 0x289c4f48da109d2))) (q (q (w 0xebc1d483ad039e 0x273c15a816f0e5e 0x281c56789b30e12 0x6441b48e02839f) (w 0x5bc56787ed013e 0x27a40e78a1f139e 0x2d1c0018750813f 0xd2c3dd88931136)) (q (w 0x210c58b834f068e 0x3d42748a13109a 0x1cbc1d783a9075a 0x27a001c709056a) (w 0x27a4001891303aa 0x273c50381cf143e 0x3762001cacf1366 0x27e00189e90f2e)))))) (q (q (q (q (q (w 0x27c50f8de719f9 0x3a46ce409f82de 0x71c09988eb10ae 0x27a4505893903b2) (w 0x17140d485a50b56 0x167c2d38a1b096a 0x2b3c4d9816f0e5e 0x27e04f8913139e)) (q (w 0x282c3b68845038d 0x17140ec85a511d6 0x286a0c8caed068a 0x64423684830b3e) (w 0x27a4513871f15a2 0x1cbc04f8a1f0f2e 0x26cc38489cf02de 0x2052001c003159e))) (q (q (w 0x764627409f8dbe 0x23ac2cf89e91436 0x169c28f85231406 0xe6ee816f0006) (w 0x5be27886f50f01 0x64638f846b08da 0x184a001c00315ad 0xffc39d8d1f1bc6)) (q (w 0x26c06441c78c7a 0x5423b6c4b9039f 0x1ca450547ed980e 0x2fd46f9832b04b6) (w 0x284c3dd8aad1126 0x37ac078884d1086 0xebc1d483ad056a 0x1e643838535088e)))) (q (q (q (w 0xc50789cf0e5e 0x26ca223cd991446 0x111e4f484471b56 0x281a394c4a90d89) (w 0x53a223c4471712 0x203c50587d30bba 0x3a40db82d91a1e 0x26cc48982b50e12)) (q (w 0x111c1a2836306d2 0x283c29a89cf144e 0x27a46cc8a230006 0x288c0018a0f0f32) (w 0x36a447540039b32 0x422001c9e90006 0x18742eb41098aaa 0x36121d4c3af0752))) (q (q (w 0x1be42f5444787aa 0x17c46e785ea8bbb 0x1102475c6e70df2 0x3f46f749138976) (w 0x273e13f86989273 0x13c2168c2d10dbd 0xa8c6c54a038e3e 0x1a4c60e4a138cfa)) (q (w 0x287e13582049437 0x2aea567c36f05c9 0x12ac6924ad781e2 0xa7c63a4cfd8896) (w 0x343e33c8c590d82 0x21aa692cac905dd 0x292400a800f0032 0xe3e1c78c549b0b))))) (q (q (q (q (w 0x1b02150c2990541 0x1e1c5da869f0536 0x122c02a840e98ab 0x183a6ccc4370882) (w 0x1d1c5db4d9d8e7e 0x185639f8614976f 0x153c5834da18d36 0x36a601e8204960f)) (q (w 0x1bcc2f687ad04d2 0x1eb633c82dd0f02 0x83a6d5c36f1221 0x37662ff860304fe) (w 0x1a526eec5cd12bd 0x3dc3d946958c46 0x644544de381ce 0x379e47e800f002a))) (q (q (w 0x37be25384b10029 0x37ce312862d14fd 0x1d426a5c38d1a95 0x2b241764e038e12) (w 0x2ac409587351c0b 0xccc12b4e07955a 0x38263c2878104de 0x32fe543800f197d)) (q (w 0xb7e06982df0595 0xb626cfc1ab1b3d 0x1c8c22342b7856e 0x377631a8ddc888f) (w 0x382e37c86e51661 0x383614a84930d59 0x2ab4177804d0a09 0x4d445188991036)))) (q (q (q (w 0x384618e894e9c1f 0x384e0a786d10ea1 0x346a427c4c9109d 0x1b440aa4d1b8a76) (w 0x312e10e8c4a8da3 0x26d400c800f1049 0x385e33f8b329c2b 0x205e40b887b0c01)) (q (w 0x78c3a88d8f05dd 0x644124e1983ca 0x25b2412c00f002a 0xc344a74e1b8b4a) (w 0x4ac1774e1d92b6 0x38861008c029c3f 0x78c67585b31259 0x1b342814e2383ca))) (q (q (w 0x389e39f8c1c9c4b 0x4ac70c4e298d36 0x38ae23883e09c33 0x79438684c90dbd) (w 0x78c70f4e2d83ce 0x162c5ea4e2f83ca 0x340e10b8d0297ab 0x2fba70cc5231c31)) (q (w 0xc5c4a74e318d36 0x122c2054e3392b6 0x13e271ac6110917 0x257a71bc72307aa) (w 0xc044a74e399c6a 0xc644a74e3b92b6 0x254c3878e19130e 0x353c50e4e199c3a))))))) (q (q (q (q (q (q (w 0x260c4ba82ab191a 0x1894316862b12f2 0x25f40ef8319130e 0x7542e24d4f929e) (w 0x260c71ec4bb0a9a 0x261c3cc879712e2 0x353c4b2894f0632 0xb6c07489071c32)) (q (w 0x237c4ad8e3b12ae 0x1c3c0f081e51c66 0x2d9c4b48e1d12a6 0x1ca635087289a9f) (w 0x386638d85531a5d 0x253a3b8c77105ad 0x39064c38e3f8612 0x78c71d8e1f12ad))) (q (q (w 0x353e6a7881503ca 0x237a70fc5ab12e1 0x353e6a78e3b9c66 0x350a721c307129d) (w 0x1e6470f4e458d36 0x261c1778133125a 0x24b60f281e31c22 0x20545b387711c59)) (q (w 0x1c3c0f081e5125a 0x1dc66a78e1d12a6 0x1dc63b88e4312ad 0x7845fa8b0f1c5d) (w 0x1d5a496ce1d12a6 0x38fc4ab4e1f8ab2 0x2de43b784e69c5b 0x3054403880f1126)))) (q (q (q (w 0x1dc446f80f10a2e 0x7943878d4f0992 0x1dc670e895303ce 0x2012588cb1112b5) (w 0x260c31683cb105a 0x25d438e87810cf2 0x1d644c582450002 0x187458889788003)) (q (w 0x262c5588e2f12ae 0x1d4431389830ee2 0x1c5460a8b671136 0x428a8e1d12a6) (w 0x15c45b3889b0ea2 0x139c2748c1508c6 0x224c28a877101e2 0x254c38a81e703ca))) (q (q (w 0x2d12000c4c91c3a 0x471d42458ab6 0x11d4138868c8003 0x11cc62c83e6900b) (w 0x353e2708197006e 0x38ea000c001130d 0x44038e3f982a 0x254a000ce1d12a6)) (q (w 0x21343dd8e1d1c7e 0x13ac16b40018002 0x24b470888de89d7 0x60008e2d0002) (w 0x1e141a28e2505ad 0x20645b38bb90ebe 0x794717812b102a 0x1c7c70e895303c2))))) (q (q (q (q (w 0x1dc44c5800112d2 0x1d5c46f850f1c5a 0x25a438f8737185a 0x24b63b8898b0002) (w 0x694708c6f509f1 0x37c1a2866d0772 0xb6c16b8cb50bb6 0x21fc43b87bb154a)) (q (w 0x25d44bc871318da 0x1954325863f12ca 0x79c0f081e503c6 0x25a438f8e1d12a6) (w 0x18643b8898b0002 0x31d20d2c94f125a 0x343c62c81e38d46 0x77c3ce89830ebe))) (q (q (w 0x120c2e241e792fa 0x3852496c1d910ef 0x260a4b2c59f12fa 0x19fc4ba8cb50c4e) (w 0x352c24789650d0a 0x2bb4568866d04de 0x1c2438f897d03be 0x17124b2ce1d12a6)) (q (w 0x343e25d8cb58a9a 0x255a625c7471895 0x2ac44388e2f12ca 0xd1416b8807101a) (w 0x1c7c0f081e515da 0x1dc44c5800112d2 0x254c0d289870e12 0x25e270ace3b1c3a)))) (q (q (q (w 0x79c34d89750c3a 0x1d0c1c28c1d1306 0x255c4ad879d0c32 0x2ac444d8e2f0ea2) (w 0x1dc44c5880716ce 0x148c70e89530e12 0x25c40d289871c76 0x7943af84eb1c2a)) (q (w 0x44b4871f03c2 0x261c38487711316 0x670e8953034a 0x6963a183851839) (w 0x1cd43968e4112ad 0x18dc72240018002 0x1dc60008e1a89d7 0x256a70ac65117c1))) (q (q (w 0x25c24a7c94f0632 0x25f44124e1b8b4a 0x253c3ce8986904b 0x25964b289689c5b) (w 0x44b68e2d1c35 0x2092717c9831c5b 0x1a842d68c751c2e 0x25f40ef8c1d0d46)) (q (w 0x1d04660800112da 0x25b44be81df12b6 0xf41f04cc18002 0xd145aa89689c2f) (w 0x7840f282d7182a 0x254c4a789870e12 0x25944b84c159c3a 0x253c4c385350a5e)))))) (q (q (q (q (q (w 0x25d430e8e0292cb 0x256c4bc81e70e56 0x260c3b889711622 0x30545b3889b1c5a) (w 0x38744a9875f12ca 0x38cc46f894f130e 0x388c5878c1483cf 0x79c4ab872f0ebe)) (q (w 0x38cc46f800112da 0x30520f3c94f130e 0x79c43987bb0ebe 0x1b1a0f3ce3311be) (w 0x15d23b8c67f096a 0x12c5df45758a92 0x203c5b38b791136 0x7840f280f505b6))) (q (q (w 0x254c4a789870e12 0xda45b4404b9c3a 0x2a8c3518c1c83c3 0x25f40ef836718ea) (w 0x44b687411c5e 0x25a4293804a83bf 0x241c0ef8cc10e3e 0x16b42d8882503c2)) (q (w 0x261c000896d12b6 0x38bc0f38619129e 0x44b68e1b1316 0x261c3cc8e1a8097) (w 0x44b6804b129e 0x12e1d785ca8003 0x2cca0efc4751b95 0x37ac19b41e58e2e)))) (q (q (q (w 0xebe29d844683cf 0x382a223c5551271 0x156c45c45cb8a9a 0x22e630e8c6a904b) (w 0x33221c8c61d0721 0x1ce417548df855e 0x241e39f8c8e85d7 0x362249cc72d1ba1)) (q (w 0x1c74680494f8e46 0x255e39c8d9092a7 0xea2476c55b11d9 0x18ec68143a98e0a) (w 0x259630e8ccc92b7 0x36324b4c53319c5 0x115c67e496d8e6a 0x213e289884e92e3))) (q (q (w 0x33e24bac715170d 0x1c4443749798e7e 0x25f629d8cf290df 0x30ca4c1c72d1a81) (w 0x1c643d649878e62 0x262e39a8e0e8f5b 0x3492588c7211a09 0x18ec62a4b878e6a)) (q (w 0x224004808a982b 0x44c00581168113 0x44e388884e8117 0x260a08bc45112f1) (w 0x190c3d6484f8a2a 0x10f401d8d1c8f5b 0x26ac04088d692f3 0x26ac03b8a249307))))) (q (q (q (q (w 0x16042c484489867 0x336437a8dd698ab 0x4341b787850f0e 0x323e00c8d0698d7) (w 0x8cc21686c50d4a 0x81c34683e30472 0x13e412b803d08e2 0x1d840f4826d09ea)) (q (w 0x1e1c33586f50ec6 0x4341b78b5f19b2 0xb44274410d8e3e 0x1e1c4028196840f) (w 0x380c4ba889a85a3 0x1c245048e0286df 0x2d7e0fa82da9413 0x144c1df8c3d09c5))) (q (q (w 0x44144c3d8992 0x330623887869053 0x2e1e5588aad170d 0x2fa42748de318a9) (w 0x1412664c0010e2a 0xfbc29084d1023e 0x328c2ed4ccd8e62 0x2a7a651c71305b6)) (q (w 0x2b4a560c14f1582 0x1cc45404cd98256 0xfbc2ff4ce38e5a 0x54267cc5c919e7) (w 0x29cc6724cfd8256 0x1d7c3a186fe99cb 0x340e08f85029a03 0x48c3a88d8f05d9)))) (q (q (q (w 0x47c1fa8ba29a0b 0x2e8e0008d7309fe 0x341e39883ef0a09 0x1b341de86710bad) (w 0x161427143bd8db2 0x43d988290892 0x4bc15e82ee9a4b 0x31c462889389a83)) (q (w 0x36263ce8a9298a3 0x2a446c6c79b1529 0x29d43158a389b23 0x1e646c44abd957a) (w 0x372e35486149b13 0x3746396872f13ad 0x37444f2873514b9 0x37ae3cd8a909baf))) (q (q (w 0x230e46181b91209 0x230c0d681b31181 0x185c3338c3a9187 0x167c6784c3b8e7e) (w 0x2c2c0ec8c4f1c17 0x140a707ca2d14a2 0x1be427c4e1b824a 0x43d24e1d8dca)) (q (w 0x1e00080068f4b 0x32523d4c0010f51 0x43d94c958002 0x1eae00087aa8f67) (w 0x20023d8c0010f61 0x440148018002 0x1ff600087fc9007 0x1f223e3c0010f8d)))))))) (q (q (q (q (q (q (q (w 0x412347c98002 0x28860008a20848f 0x2d3a667c001199d 0x46624b4f8002) (w 0x208e0008822998b 0x35fa64dc0011935 0x415b4d7f8002 0x60008de2856f)) (q (w 0x378e3d887f70421 0x388e4ed861d13b9 0x1842716c7b11001 0x38be2e682190c6a) (w 0x1efe03787a50f7d 0x38ce39a812b1581 0x6400780151155 0x12cc35f4e3b94ce))) (q (q (w 0x1ecc2244e3f8cfe 0x390e3ce88fe9c83 0x1802722c1d10749 0x206c43a82ef0db6) (w 0x1d42723c8a31132 0x2b3446e4e499b1e 0xdd41c2838b11ce 0x78e0f18c1c9c97)) (q (w 0x1e025c6c6f71719 0x39363af8c1d0dc2 0x393e4cd852d1331 0x394629b852d1499) (w 0x65a729c0e91231 0x2fc272ac27104de 0x395e30a8bf183d6 0x166a72cc517153d)))) (q (q (q (w 0xdca3fcc7f910b2 0x184a72dc24904a6 0x39763a2821b080e 0x28fa72fc7971401) (w 0x28465088a2d0a56 0x10e2730c55509e5 0xf5e1eb84f3005e 0xad439a812b05d9)) (q (w 0x1eec58b8bec9cc7 0x17b25f6c8a31136 0x1d1c7174e179c2e 0x11443cc8e3a9c5f) (w 0x102a22dc45b08ae 0x1e5c5474e6580aa 0x39a631786109ccf 0x199433587210f05))) (q (q (w 0x39b63ce8e3a9cd7 0x54a737c123029d 0x3c40a84e71835e 0x39d63ea81509ce7) (w 0x367a73bc7370f29 0x1e0c7334e798fa6 0xc6454587950dc2 0x1994333866b073e)) (q (w 0x269c1558a870736 0x282407489248737 0x2a3c6208e6a924b 0x76c2e2425584aa) (w 0x399e39f87949883 0x17aa735c12b170d 0x1b7a73dc5ed1b52 0x4bc2814e7d89a2))))) (q (q (q (q (w 0x19ac38f87809cff 0x32bc4b64e818cca 0x2ab4451881b0256 0xe6c4fd4caf9132) (w 0x3a0e16984e48737 0x97e12d825f0bb1 0x31261fb81351891 0x1723f5c7eb0ff9)) (q (w 0xc644d3405d80c2 0x1ec43fb4e8593f6 0x28744d347f79bb2 0x24926ecc39b0cca) (w 0x3a14545834506d2 0xc044f082b50f0e 0x19945478255138a 0x3a145458a370a6e))) (q (q (w 0x19ac3a18c0e84ab 0xfbc52c49258cce 0x130c03685a50842 0x125422b845111aa) (w 0x3a145458a370a6e 0x1144260845a88a3 0x271470188a1106e 0x28dc29b8255061a)) (q (w 0x1b0c36086190ca6 0x1cac1cd86650cce 0x3a145458dd914fa 0xdd47314255934e) (w 0x11460708c9a8737 0x956543825513f5 0x23f222bc34505b1 0x7dc2eb425584aa)))) (q (q (q (w 0xefc4ba41f78bb6 0x1c7c65e445b81e2 0xdbe078836e8ccf 0x235608f81290f65) (w 0x31443138dc114e5 0x16944f08a590256 0x3a044fd8a49124a 0x2a2c332866b151e)) (q (w 0x299c12a88fd1d0a 0x9547428a8b0f2e 0x9547428a8b0f3a 0x8443e487f284ab) (w 0x19ae08588128ccb 0x1eaa3e4c4c10d85 0xc5c4fd4813826a 0x312212ac9a704aa))) (q (q (w 0xa0c30048fd841a 0xefc58a492584f6 0x271607b87aa934f 0x23543d983f70a09) (w 0x1234055840e93c3 0x3962246c43b018e 0x2ab44fdc72d0256 0x292649c8899146f)) (q (w 0x24da52cc3631b55 0x29ce4f98a678b56 0x250a53ec2fb1321 0x224a543c1c103aa) (w 0x16ac498483b9076 0x9420988289517 0x29f60958a7c8827 0x2a3e49885ab133d)))))) (q (q (q (q (q (w 0x347a53eca7d1325 0x80c4204b158e7e 0x2ab453e8e58981f 0x29f639689391132) (w 0xd461a88247103d 0x235441483eb0891 0x207e1d58129023e 0x20a66288125151d)) (q (w 0x38a446ac79d1351 0x2e8c4d189930706 0x16042748463078e 0x26b444c8aad0e5a) (w 0x145438384e70b16 0x24e444d8b170992 0x24c409589910252 0x3c44148c51024a))) (q (q (w 0x29f44ca89a5131e 0x104c2dd8154951f 0x13fc08f8129151e 0x13a4231882918a2) (w 0x263c4ca80f109ce 0x22643ea8b17155a 0x29f449c88a31136 0x1454264872d0e0e)) (q (w 0x29f62d588dc9053 0x379a547c4bb086d 0x5c44e34c498b3e 0x390265ec9cb137e) (w 0x224a6d5c3c107d6 0x2cbc4724dd98656 0x3a1611086129d03 0x3a1e33186611125)))) (q (q (q (w 0x3672744c6391b41 0x3676317869b0b9a 0x3a2e53085ab1289 0xfac1f787ff0095) (w 0x12c3ff883a8097 0x1d0c17c483b87d6 0x243c1b489cc9d1b 0x352c1c2895c9d1f)) (q (w 0x3a4612a8743183a 0x9541c2895d0719 0x17ba74ace8d1d27 0x20e274bc6790c8a) (w 0x2bb2195c5710656 0x240c63a85718e3a 0x29b241cc25511c2 0x270a74cc9bd15fe))) (q (q (w 0x5c44fe4cdb99b6 0xb6274dca0113ea 0x36ac15c883b1bb2 0x427484c90096) (w 0x13242c0858918aa 0x315c689404b87d6 0x25144fa8369074a 0x9544bb8a75123e)) (q (w 0x2f2474489f69077 0xfc46d54c5793fa 0xd450f43bb8776 0x224a50fc5f3006b) (w 0x1a6c73342cf859e 0x173434d8e689b57 0x4b43e24dd98e7e 0x1bcc2f5412d82c2))))) (q (q (q (q (w 0x39a631785ea8f8b 0x81264ec12f1939 0x17347344e9d8d0e 0x2a8e12a8aa29cd3) (w 0x22ca12bc25504ad 0x9541bf48b384aa 0x2fbe12a8bee86ff 0xd625dac2551769)) (q (w 0x9545d3435984aa 0xd4e12a8352974f 0x2f9a621c2551885 0x9541c64be784aa) (w 0x31d612a8c74871b 0x3a5d4c2551751 0x9545b0400f84aa 0xa9612a82a496c3))) (q (q (w 0x6200ac2550029 0x9544da401984aa 0x33ee12a8cfa936b 0x2c42637c25518dd) (w 0x9546844b1184aa 0x344e12a8d129a13 0x354268ac2551a29 0x9542004d5184aa)) (q (w 0x382612a8e088803 0x352a0e3c255038d 0x9541504d4b84aa 0x305612a8c148543) (w 0x323a6f7c2551bdd 0x9547184c8f84aa 0x395e12a8e569c63 0x78a5f8c25517e1)))) (q (q (q (w 0x37644bd41e384aa 0x9560f58977130a 0x3a7e2e68633174d 0x7360e681d91239) (w 0x2292456c00f1159 0x3a644f94ea18606 0x3c00c88a49d33 0x3a9600c888a9d47)) (q (w 0x3c00c8015114d 0x20a641488e29d4f 0x278a754c7991205 0x306462b4eab8602) (w 0x315e3cc894c9833 0x29b2756c79711fd 0x1e644e54eaf8f2e 0x3c45c18e029d63))) (q (q (w 0x262e15a898a9707 0x2bc46834eb38002 0x20c329891295e3 0x6400a88ac9227) (w 0x73607a81cc9d6b 0x222a75bc7971395 0x5c00680130f2e 0x7ec33e85ee9d73)) (q (w 0x36b44514ebb8c8e 0x340098ea09b5b 0x644204ea1802e 0x71459b4ebd801e) (w 0x14542648eb2966f 0xbfc17e88289d67 0x380631a8e0085ff 0x3a9600780151d49))))))) (q (q (q (q (q (q (w 0x3afe47a80f11379 0x28362ad80831419 0x3b0632386790bdd 0x176a489c55b1225) (w 0x3c44e34ec38b92 0x3d44724ec591fe 0x23da763cbeb11b6 0x2442764c9bf01e2)) (q (w 0x273240ecaff103a 0xc4c4d64ecb861a 0x1c940fe8e009d9b 0x3b4605780be9d9f) (w 0x3b4e14d82a304ad 0x367a76ac6530482 0x6f449b4ed7824a 0xc5c4f941bd966e))) (q (q (w 0x70c0ea8936966f 0x2ca659488e68387 0x3b6609281ab1c25 0xc0c4c94edb8e5a) (w 0xbfc7654edd860e 0x3b7e18089b09d97 0x3b2e4148ecb135e 0x132459587071705)) (q (w 0x243a5c1c5150e5a 0xe841d18b131986 0x30644fb43a38602 0x17445d1879d0746) (w 0x6a40aa8413004a 0x2cac08f8129024a 0x1cb428a84ff07d2 0x25e416843a38992)))) (q (q (q (w 0x1c74155823d0476 0x274c1b48aed074a 0x329c180890f13ce 0xf1c5d189f68827) (w 0x27b42648b1d0c82 0x5540dd88c892f3 0x25e421e80650102 0xfa41d1841313da)) (q (w 0x13a427f83b90776 0x1f5458b8aad03ce 0x22640928129023e 0x314407888a31136) (w 0x16342c48b2b1272 0x13245c185810b16 0x20a428a872d0e0e 0x13843a584fd0aca))) (q (q (w 0x12a0f3cecb0b72 0x14543968707077e 0xe941558e428747 0x20a43cc890306d2) (w 0x2efc46d88dd0382 0x392c47484c90a2a 0x314440d8b170266 0x3a0456a88a31136)) (q (w 0x292428a870711d2 0x123c2db41e783ce 0x194c21e43bb983a 0x124400a80b48827) (w 0x5ac41e81a70ada 0x20ec14f8d13078a 0x78446f83a518b2 0x2efc54c890b06d2))))) (q (q (q (q (w 0x2b94714898f1346 0x1e744d689a90ebe 0x37c01587ab0f32 0x1c1c26484e709c6) (w 0x25440a383370a2a 0x24c40e2838b155a 0x1ae446a40b59326 0xe9457686e1183a)) (q (w 0x26b448583691ba6 0x71405a858b0b1a 0x4d458b89310716 0x226408c8133025e) (w 0x264c49c8c511136 0x224a05ac1e7164a 0x5ae3d985d30656 0x12c1f583a31991))) (q (q (w 0x2d418b81e68097 0x1b1c1458ba8834f 0x19fc2598e3f0f06 0x16d465941c58e42) (w 0x1d7c465432b8b5e 0x10ec259832a8747 0x3b022b6c0830ca6 0x15845e4815d046e)) (q (w 0x24441f481bd0ada 0x2efc27f80df0772 0x2c5c55684e709c6 0x2d2c49c889b1132) (w 0x314408c8133126e 0x13843ce8ce913fa 0x1c1c3a584c909fa 0x2c942dc85150e5a)))) (q (q (q (w 0x16060d380b503ce 0x1cb438384c90095 0x5aa025c58b0a2a 0x13a416d82d916be) (w 0x27dc3518e5682d7 0x2a645c7835d176a 0x15b462a842d1a9e 0x5ac06f8eb302ba)) (q (w 0x1e7474d89fd0ca6 0xfa402589ed0106 0x4bc27f8937037a 0x2c5c55681190266) (w 0x226c44c8c510f76 0x2b544c582b51146 0x24443af881d1362 0x16042c5858d1402))) (q (q (w 0x2c9405a81a712ba 0x145439687070992 0x12e0f38147066e 0x3c00c80150035) (w 0x1cfc3548c1c816b 0x69e2d5893482d7 0x6f6628813314f9 0x79e2d785b51c75)) (q (w 0x15b625d86530d89 0x27644cf830113e5 0x12c47a8a490b03 0x10e432984c48b13) (w 0x2cdc4cf44c5887a 0x12e02585890d73 0x4940d3830114cd 0x12c4148c511652)))))) (q (q (q (q (q (w 0x69c52481bc834f 0xc5c53341a78096 0x2c9462881331516 0x1b02025c1a70096) (w 0x69e31d869b0546 0x3a8a0dec0151d79 0x3ac44e4589802a 0x84613d82108f07)) (q (w 0x15b240ecd41193a 0x20a615586531b32 0x13fa41dc34304ad 0x1f12449c3ef155e) (w 0x353432386790e3a 0x227612d81f88f8b 0x12c4e182ff13bd 0x292418988fa85ff))) (q (q (w 0x12c4d289c305fe 0x2b54743889885ff 0xd3c4234313856a 0x27e2423cc370b32) (w 0xbfc18989df0602 0x1cb428a804b134a 0x184a025c4c90e0e 0xc4e31f82ff9c6a)) (q (w 0x1842465c1fb1805 0x12dc46649398d3e 0x2f941c74979895a 0x13042e2438f84ae) (w 0x301c55d498b83a6 0x25b2524c4c909d2 0x4ac0a74a7d961a 0x2aee2d788cc9533)))) (q (q (q (w 0x2b962648af117d1 0x17ba578c1bb11ad 0x2ee472c4b0d8d1e 0x17b258ec8191627) (w 0x89a594c6790c8e 0x1c445b84b3780c2 0x2e0e73a885696e3 0x17c42f6803b1c55)) (q (w 0x1c342c58c109747 0x1a5c105860097d3 0x13a401187ec8d2f 0x301e2d5894a8fdb) (w 0x2e9a557caaf12d9 0x1ddc68c4c1987c2 0x1a8c14d8c628eef 0x19ec1e885ee98a3))) (q (q (w 0x167c2d388cc98ab 0x332618689fe993b 0x332255dc5b51575 0x1ddc4284cc98096) (w 0x332618a8cc88eef 0xd9468cc6a317dd 0x1ddc6834d4f9886 0x27223bbc5c915ca)) (q (w 0x2f0e0258cc91786 0x1d8c12b8bf11271 0x15646974cc98de6 0x214458b82069c57) (w 0x1c542648d070226 0x44e2e483bf0a26 0x81e094806702a1 0x13a45b982cf1085))))) (q (q (q (q (w 0x2ab472c42cf8e2a 0x38d65558b73900e 0x1bb42f84e438256 0x174c2744e758dc2) (w 0x7e401687ec8ba7 0x208a3f6c7c70fce 0x1dcc2eb4ea384f6 0x17241df811315ca)) (q (w 0x341c4288aa50e2a 0x16ac53541138992 0x27fa572c94b0ee7 0x12c5964eb38096) (w 0x3b2e3cd8a6a9d7b 0x262c46b81af1c65 0x16640d58c109317 0x27944c58ee19252))) (q (q (w 0x3c438a84c90602 0x12c2d5894b024a 0x51c27e84110ace 0xd14555498b89c2) (w 0xc0463489e51dc7 0x207c2104ee58556 0x23c59c814d187a 0x1b425189690126)) (q (w 0x235c1a781830302 0x6a40e081c91252 0x1f7c3dd87d51dca 0x218c4248835109a) (w 0x132407884e7162e 0x1c544c58a6b0b16 0x16f2047c04b1786 0x6c43c58c13082a)))) (q (q (q (w 0x218c047894b024a 0x139c4218b17155a 0x13244c58a6b0b16 0x2f0c07887150096) (w 0x24e18089e4811f 0x262462187930749 0x1c542648ee10d46 0x72609282ab01e2)) (q (w 0x75449485991821 0x4940e484158352 0x13242b685ab1296 0x72615580f10e2a) (w 0x24a40fc4b30d8d 0x1f5477281a915ae 0x3c4273884d0f76 0x724535858b0992))) (q (q (w 0x33b2049c715152a 0x304c2de83e900ca 0x252c09281b10f16 0x2c5c55688630126) (w 0x15942c584e71086 0x28ec32981c914d6 0x132427e84e1011e 0x3acc0258a950e2a)) (q (w 0x2f0c75e80f1028e 0x6bc25b88d6811f 0x21dc2cf8ac1119a 0x30fa049c1250b8a) (w 0x72609280f10e2a 0x26c424c59f1199 0x260c15484bd0192 0x169c56081af11ae)))))))))) (q (q (q (q (w 0xc046eb80930ace 0x3c40a384fd09c2 0x1c542648ee1024a 0x105454a812501e2) (w 0x13242d5894b024a 0x3acc0258a950e2a 0x3b2c5e18ebd01e2 0x12c54a808f1522)) (q (w 0x240418b8eb2811f 0x23e025808f0a2e 0x15645a240938612 0x1cd471a441593da) (w 0xc7447444bd8256 0x171c2754863811e 0x2f2408982cf13ee 0xb3e20884c913ea))) (q (q (w 0x7e403583c11125 0x1f1c6ec87e713ee 0x398c17783790412 0x17445b98b1d17ea) (w 0xd241a68775059e 0xad407884c9097a 0x2f0c39a81c90256 0x24c4e68937082a)) (q (w 0xb3e04785ab10c6 0x273225ec3091399 0x218c07883091c66 0x23c5e182cf0352) (w 0x1941f4843a859f 0xb3e1678a009127 0x25a6398873513b9 0x2ab4177889112d9)))) (q (q (q (w 0x210c2e3863f1036 0x311c5b889f7109a 0x132420883bf0226 0x4ac15a873501e2) (w 0x1cd45b941138ba2 0x12c4659498b8256 0x1f3a59cc5c50b3e 0x6a456b8a49194a)) (q (w 0x24dc0e487751672 0x2aac5fa85a70b56 0x44c4f685591316 0x1c54264866f0e6e) (w 0x1cd44fe80f1011e 0xb3c43189cd056a 0x1fb2089cbc30126 0x2fd473182ef04f6))) (q (w 0x2dcc58e8349069a 0xad409581131c86 0x132404989cd0e6a 0x2f0c43180f10e2a) (w 0x1139402 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1491011),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(26,98967322140813),(36,108203214755541699262603271),(37,66527433515093),(44,6494006103054195196039),(46,9076770979996205637767),(57,5030552625516973389041000359534712),(58,63778253305456582278062212),(61,7969952822025367494789),(68,900812294652559497),(69,954862087519273109),(71,76171476981948816066011221),(73,76169078905219233824301141),(79,93998484012079937745469490),(81,108313439240333),(82,887303695062114436),(90,981897982155915292),(102,130869245464505973024653331),(104,8301904127413720400020),(132,1031441426146566297),(134,1139536064345972893),(137,5111724351172574186396267156529237),(139,8892371087755358773410),(150,1062178850868924119162109984787),(157,972895730301067411),(179,1270082716897075218),(181,139103724617903),(183,9335151509362980856004),(184,16980517093),(185,8560329707622726180999),(195,9335178535360133603501),(200,1139529467276435661),(210,139104194404535),(211,1085497268071932073),(222,119860593524904),(225,123705863938078),(226,626473226634503924777362038946),(227,75264155684704446714396840),(230,58336611337101117405700117),(231,62871706577752443885592712),(239,138554573168781),(240,1139543210634780829),(241,76473634974183186220163234),(242,139104932954300),(243,123158993821792),(251,7221260810945623479514783197593604),(252,1315106069726666756),(258,810742502202318980),(259,84628054391834316544049159),(263,1324087980348203014),(264,1324114369768120326),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(290,1085491218744606873),(291,1806001728584532012),(295,72846562326915467196104877),(298,89617714692196),(299,102266259734690),(303,107598678058756990325727277),(315,108203214755541699464142895),(316,2454463750953957205016554089676868),(320,11437512780695877312527),(322,126941269622481847775969294),(336,869296994543542434),(338,869296994543485073),(347,419247152002633912475140212974032112369668),(357,837769598330101906),(360,76473413554704755757129876),(362,1387141674136010772),(366,139104396026044),(367,102266796662933),(372,1396149973036613654),(373,9187550532977523703905),(376,10367592619970448998420),(383,609136625549358436973267959942),(393,5050929127632399317604550258770054),(405,13691781279),(408,15385107004170954899476),(411,548888),(412,74357940935336641697374386),(413,12654997889560707645462),(424,37480611392548597035008028),(425,869298644079460514),(428,851279847053607069),(437,864795044452089884),(438,139104395632813),(439,2454463747326441790823180771172377),(447,869299742987010207),(451,108203214782563847118823494),(454,105015642783906),(455,56826192026963158104268957),(456,13208413752811003355174),(461,11437841561061196996633),(465,139104597450957),(467,80273342496835),(468,13134626775416653520963),(471,125908511531209),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(477,76473634897635738060832926),(478,107598567378292547061915721),(484,11953868503918762827780),(485,11953940561512800755716),(486,11953940565911115702276),(491,7969952820925856006277),(496,954875284611965060),(497,1026932878649892996),(498,1026937276696404100),(499,1026937276964839556),(512,65894390187793823386845316),(516,1035945575865450695),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(521,72845750530553640209686664),(522,9187564039925497331784),(527,812120101569158100485777981445),(547,1031441426146336915),(548,15053020595190753755202),(550,923326993851793540),(552,28317776302989068642130713966038496449290116964356),(553,932334193106534532),(555,11364045593509888409620),(556,986377388634980484),(557,1032472521387962221729939890201),(558,119860593524899),(563,881448370657337264750505599044),(574,108203214755541699263078479),(581,1076477972109123718),(582,315820256148460409418912161102249963167880),(606,136902083944502),(610,37222765392544992020978127761417830536),(623,981902380739747986),(626,12544200349672429617172),(629,136905372786914),(633,118761551593620),(635,8449581680390569533588),(637,626472924513715980811563065492),(640,1540279456911376406),(643,1265559879641776150),(658,102762421346446116274118676),(686,977347096280104984),(687,75264709141079201391853767),(694,8892402623947866505385),(696,16980418748),(698,8523364151435908554902),(704,15033172022),(708,981897982156128310),(741,1022440824767094985),(743,15436906723),(745,6896306497859711949325325142630420),(750,9003074085041039106244),(759,1062977070777794724),(762,30225580658762184805892100),(772,73753035317191154129739940),(773,136903426121812),(778,1071984270166769830),(814,13134604256868827963460),(818,32040297616812779986280454),(819,1139528917520556180),(820,8560262142083443769477),(821,1031443076219117701),(827,13429788193594314162220),(838,1080994217999302828),(839,1135039063399170220),(840,1135037413527748780),(842,108203214796074095909396553),(843,886400735609443500039457923119),(844,1648379043718479918),(854,1080995317645164718),(860,15033639008),(868,10367606130769331109908),(872,13909241365938074451976),(879,126035018231867610875183154),(916,1085495067438293168),(935,139103590424749),(942,292172589650920817312087097366),(950,72845344589573134576918664),(952,9335137996365679403184),(953,136350113136736),(955,1393954483208468545276599381456186535232176150),(961,102763306898245296610058265),(963,16980476092),(965,12618009843414641926169),(978,1751936540138848260),(979,16913473660),(980,1769950938648330244),(981,1787965337157812228),(982,9335174030110768922792),(983,126033542186047456325828627),(984,1823994134176776196),(985,1842008532686258180),(986,107598678076773038304157764),(987,126034796753829742013726740),(988,12138353934861957513224),(989,3547445),(990,15237542059880044871702),(991,21763099804354644795244548),(992,3350793),(994,1139543212245418153),(995,1751958533056086060),(996,8892402629996791070865),(1000,17281931556834972879116832989650231304),(1001,3514649),(1002,3547417),(1004,3416349),(1005,2793757),(1006,3514653),(1007,3547421),(1008,3383583),(1009,9335065929974206136480),(1010,3547423),(1012,3219749),(1013,1319612968828518444),(1016,3350821),(1018,3252519),(1019,487303957653347351237809703419572113162244),(1020,2150173130585465956269840052797468),(1021,14499618272979467206722),(1022,1783483730447679532),(1023,14942340130748496445506),(1024,1819512527466643500),(1025,1842030525603495980),(1026,131957302001805),(1028,2531609),(1029,3121461),(1032,62871263824369476659413128),(1033,119989097627488584571437060),(1035,93998336402091954316001318),(1037,3547447),(1038,767611684758568462071690846214),(1039,8892393620597171101872),(1040,3187007),(1041,3910993503941141299230),(1042,8892371098750474723463),(1043,3187055),(1044,40047658884367738124248332023035863209),(1045,3219781),(1046,3285317),(1049,2793801),(1050,3481929),(1051,3514697),(1052,8449478076154770325528),(1053,619027450555899340452879679642),(1054,14610298737421724516418),(1055,80273342496875),(1056,92368775725188),(1058,2810165),(1059,2535603292888878097688151082835997),(1060,1117016416472105080),(1061,9335137989218249908424),(1063,4464526444837889818644),(1066,6715326459403781218327),(1071,1026900988382969956),(1074,3514721),(1075,900800198816596040),(1077,954843394345042004),(1078,9076843046387410083975),(1079,1032474637598514425730978979908),(1080,3481957),(1082,3383655),(1083,123709555335328),(1084,3449191),(1085,3481959),(1088,307042983687519092713074475052),(1090,105562915258500),(1091,1765472634030112814),(1093,1134987379439861884),(1096,9076843046387409543207),(1097,8560226109437797523465),(1098,1080944183911415920),(1099,963850593599782998),(1102,1315106070867517444),(1103,3088743),(1106,819735405523927094),(1107,1035908187637710950),(1108,684627416702812184),(1109,1008886589873487968),(1110,65894058146388948185825332),(1111,657604719426961424),(1112,3416445),(1113,9335115451425279418518),(1114,16711680181),(1116,13208413748962578186278),(1121,711654512695975969),(1122,12654997893409333985302),(1125,9335097462319832473769),(1126,1117012568181407864),(1130,131952670613601),(1135,1085473625686139025),(1141,70126147096801536703266948),(1142,8892362091551219982469),(1150,7261949424761318277199185171636231),(1155,1085494518957400233),(1161,8892344063958235553945),(1162,8560329705973257527462),(1170,108203214755541699262930991),(1174,1013428677307277465),(1180,74357830281905344559308966),(1181,711649014467035166),(1191,1031448024021876937),(1193,1139543212245352635),(1195,9224493560170953719986),(1197,9076883578782177681577),(1199,8560329705973257527465),(1200,16980541501),(1201,16980582588),(1202,4464598511229095051300),(1204,126456051982423),(1206,103366404595866019574505497),(1208,9298244508218461790415),(1210,126033763704625420093005844),(1212,9150598490336890331256),(1214,74962293115141568198664312),(1216,626470506108579840553397854364),(1217,1117003217701371920),(1219,1022571721747150195846537592854),(1227,8892402627798036652237),(1235,881448370657337257603008897060),(1242,15101165703),(1250,119989023840511190087385094),(1255,1648379043718479911),(1256,1139548161054711981),(1264,556758779173054506858215528194726961496068),(1269,9335178535360402325708),(1277,12618117929806705647641),(1281,1139529467276443844),(1282,9335133490566424862868),(1284,299617156656059775173943246868),(1286,8892344063958369771673),(1288,963886881912594521),(1289,72846340952479632224264361),(1290,125358553636981),(1291,1085491219751608480),(1292,8486403092793753395252),(1293,139104731250799),(1294,1085497268071956649),(1295,604186074244249544311061151885),(1296,8052963399303143055856927481446404),(1298,1116972980930379896),(1300,8855464075059792781364),(1307,15237555588273461977113),(1324,139100905971740),(1331,15101067294),(1337,12885688350),(1342,160630559239959010684460686724348699263001),(1347,869283249305419806),(1349,15100870686),(1351,72846340934460285912662212),(1355,954873080286290009),(1356,84628054391824421409202196),(1357,8855473083358559150134),(1358,1008923978503233625),(1359,12618104419557713813526),(1360,6383316631413488566420),(1361,106115691282594),(1362,3416421),(1363,26599578080260235085398024),(1364,3579060201952221798408),(1365,11363577188362450542617),(1366,3383639),(1367,17281749012675380203244990994883747848),(1368,3383607),(1369,2393542229418190921537392270819348),(1370,2393542236369772647757286555721750),(1371,8855464076159304409142),(1372,1071984270166614182),(1373,136353133355128),(1374,1080989268317249641),(1375,65892360838755939798630540),(1376,292180448849497559105689272340),(1377,10367601642565148491798),(1378,292180448849484048306807160840),(1379,292180146433521171515771633681),(1380,1540279456911220758),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,76473560916982665657426068),(1384,16980476117),(1385,287233222348656069942127542292),(1386,13872496542763149099063),(1388,93091568025196665124397081),(1389,1253496),(1390,16980582636),(1391,8744567407048492089396),(1392,8744711522236567945300),(1393,1134995625105686558),(1394,136347495694366),(1395,977386680309416008),(1396,977347095474798616),(1397,8006697660041149349940),(1398,16980541628),(1399,972894631594729625),(1400,9150233644883486449689),(1401,1116981226327769118),(1402,977373488384573524),(1403,8892186424225972928654),(1404,756672914636177492),(1405,136352395108472),(1406,16980082869),(1407,16980123829),(1408,103669669072943054303297556),(1409,4464503925739235082260),(1410,139104932921560),(1411,1121531562716569813),(1412,1121530463137759433),(1413,977365238222078024),(1414,623994323909329222978881552548),(1415,2548021),(1416,76473782548131927001776290),(1417,15827837887833285271574),(1418,70126220951332925597876358),(1419,3416405),(1420,299610809352771440798987452436),(1421,128105990520932),(1422,11474406286437831090198),(1423,76473561187228334476247236),(1424,977386682524008520),(1425,73753182891143743537709225),(1426,1253430),(1427,12953264182),(1428,76473561187226685007012004),(1429,442392),(1430,983064),(1431,1482776),(1432,9002984002601856114889),(1433,139104597409980),(1434,8412724170455587283040),(1435,1035937327917416615),(1437,106113342316572),(1438,10470236188),(1439,106113476534302),(1440,954869236693827668),(1441,972894631259349140),(1442,1085491219751575712),(1443,11363739315200122454036),(1444,139104663568468),(1445,1253428),(1446,139104663273524),(1447,262470492037476332793191841836),(1448,5132068673496882697509080160141474),(1449,7933005284632488460420),(1450,139104999874748),(1451,139104999710901),(1452,3088693),(1453,107598678058756988312379428),(1454,139104999669941),(1455,93091568209844249846513669),(1456,9335151482972084224162),(1457,1139529467276443796),(1458,8560262140434176327816),(1459,3416373),(1460,139104395829436),(1461,75566940623001156706558099),(1462,2793781),(1463,217903139613466041255649902612),(1466,7969952819276588228755),(1467,8855464059666629992472),(1468,3514709),(1469,810736453881167924),(1470,963858841211764822),(1471,9076770979995400429718),(1472,16980082797),(1473,12654862765077332918280),(1474,9335137999664684245168),(1475,15237406969483745345558),(1476,16980287676),(1477,8892402627796627202245),(1478,16980476083),(1479,9335137996364538290345),(1480,703187724824897537175839735820),(1481,12618117935304398127126),(1482,75264709114047156589224070),(1483,8560320698775009566884),(1484,7822320290747717984280),(1485,74357940935341591244529842),(1486,11363716812595618291732),(1487,9187586568371679437001),(1488,5829855722268025618455),(1489,604184865318429938479321612437),(1490,9298240002412830990441),(1491,623995533130310267332200071364),(1492,1139514621721690274),(1493,11363716799950899028004),(1494,117661167575174),(1495,76473561146694288360972484),(1496,9335097462319832735908),(1497,11437512784544503603238),(1498,1139514621251829917),(1499,75566866777478066511241399),(1500,3514711),(1501,26599578080272881348296729),(1502,76473634987712128990462130),(1503,102762273731957281459183645),(1504,2039832),(1505,761165517469425716),(1506,16711491636),(1507,136903560536150),(1508,1026930679088848965),(1509,16711598134),(1510,1121531562716602584),(1511,16711860310),(1512,12617969311019002544183),(1513,869299193499615293),(1514,841837009926003066741935742996),(1515,138554572800097),(1516,846763051944345621),(1517,1085498367650955437),(1518,131952670646369),(1519,9003056068993060806820),(1520,136904768676053),(1521,1130526666135290014),(1522,138000387637410),(1523,76171219038349435975893196),(1524,2535541387423584514093872616488980),(1525,810733700538114069),(1526,933441851864542824582573490196),(1527,76171219038349435975631020),(1528,1040433780048076967),(1529,6936818032816711508108),(1530,11363577185613537116185),(1531,136902151143476),(1532,6937351642939786918200585111257110),(1533,138555176591484),(1534,11363577184513824161817),(1535,17281748995341499459303909360840900616),(1536,756683907134595081),(1537,9335097462319832473764),(1538,864776896871931929),(1539,136354542321694),(1540,26297272838392927807021076),(1541,217903744076384856869003640854),(1542,107598678076773038303895588),(1543,8449424029661579591814),(1544,2352987321590326626475598363672596),(1546,76473450484245340299215005),(1547,977391632943874132),(1548,41875631369449486008200261808541991044),(1549,9224227824150620070042),(1550,139104731644094),(1551,8560320698775009263749),(1552,103367511405016790554009622),(1553,84628054238689389224984581),(1554,1121515617717125216),(1555,1085498367650930864),(1556,117659019157587),(1557,11474397264393022095380),(1558,1121531562716471449),(1559,14429978720),(1560,963859941059395735),(1561,9150490364358582894712),(1562,812122821762932697843678453768),(1563,102763306749625409194074141),(1564,1121523316177813670),(1565,69823804902881143901438114),(1567,292188911514715843286486138900),(1568,1013428677374386321),(1569,869298643609600157),(1570,102762421305909871135719444),(1572,1013423179547475992),(1573,8781695141208258961583),(1574,108205022599515166275854434),(1575,1013428677173125280),(1576,8892362091551220162729),(1577,1697905443869343766),(1578,8892375604549394178212),(1579,1134993975636926494),(1580,1139548160853319868),(1581,135255903985854),(1582,1071983718196297894),(1583,1032478869355459468289500438581),(1584,11363716799950899027988),(1585,8892402626148500578480),(1586,1071984270166999206),(1587,134706147893431),(1588,869298093987987615),(1589,9335151505514488570013),(1590,13208332683068834390054),(1591,9076883582630132850850),(1592,1540297598853357590),(1593,9150485846462082768921),(1594,1139516821281816738),(1595,103367511472571335861485641),(1596,9335178535359932571845),(1597,9261364533069014925476),(1598,9298185943824139460677),(1599,8855464092651978825812),(1600,1080990362527146085),(1601,138553766912117),(1602,125356406153333),(1603,5132068673496845808522334888960210),(1604,9335133490566424862930),(1605,8412616116501197168692),(1606,72846304058972241673920674),(1607,981897982156251301),(1608,1085494519158726825),(1609,9150539889658148102169),(1610,262468981064678267941168398340),(1611,227807566732794247322431307796),(1612,227807566732794247322431291400),(1613,3456759802610970293228846808983953707041439748),(1614,136354543009912),(1615,11437512784544503373843),(1616,102762974748767778006278212),(1617,257522057164172478927826354196),(1619,106115690315806),(1620,1117010918913966200),(1621,9335169512215812751480),(1622,19275672138467954986321925487148081172),(1623,933442456179874167462123986969),(1624,139104597016763),(1625,119860593524928),(1626,1013427028107010208),(1627,93696104730988573316341785),(1628,1098997070630109205),(1629,869298093987987519),(1630,810716110164623412),(1631,1080983771162443888),(1632,139101979844796),(1633,869298093987979421),(1634,25390246441303524251942918),(1635,1139542110049312935),(1636,5132071149981424160061994871103650),(1637,14429978654),(1638,12618036865012607426579),(1639,462803294968600701273900144005811613515780),(1640,2454463750953809558968432324689928),(1641,138552894521374),(1642,1085495069048963248),(1643,107598678076773038438522948),(1644,2353014557480190524965911041089556),(1645,8322375732),(1646,1085494518957662409),(1647,1098996520874180756),(1648,108312969494662),(1649,136354877857879),(1650,1026940575633997924),(1651,65893578449967793822720146),(1652,138551350992993),(1653,93696104699460626340372505),(1655,74357830281905344559374511),(1656,981902380337037398),(1657,886400735498763035597200875593),(1658,102762974726249779869425732),(1659,8892199942722308792465),(1660,886400735498763035597402202185),(1661,5132058769976568396451933037494434),(1662,84628054391824420939399176),(1663,9150670547930928717944),(1664,9335151503865019818162),(1665,103367511405016791359102995),(1666,20106967047813607907204522087234658329),(1667,103366958002694580072947734),(1668,8412697195593711812805),(1669,2941239),(1670,136903627808916),(1671,1085491219550249120),(1672,15827450544176243048456),(1673,1085473625552068770),(1674,9335137974922920763554),(1675,15348127969073642995744),(1676,76171219011325635698483372),(1677,968391031363379333),(1678,574473094970082794893887996036),(1679,609136625549358428175966994566),(1680,9076770979996205965462),(1681,73752444949314404689027219),(1682,2084287482279466971426255273293812275740530572418982395908),(1683,7564011834922329342097),(1684,1126035162947633327),(1685,139104395894989),(1686,93696104730988573517668377),(1687,136905574121688),(1688,76473782561659220706082997),(1689,7895918079571503816727),(1690,107599010100150317097787465),(1691,1117002665260949529),(1692,1067478469435760772),(1693,93696104915636158038458375),(1694,8892393620597372362921),(1695,102762421323925919113617413),(1696,11437512798288398827539),(1697,1121527164670107874),(1698,126458200121478),(1699,9187451443338951557268),(1700,131952670646393),(1701,1139541559890772130),(1702,139105000104165),(1703,5111763977345266622371956134264989),(1704,1085494516742758562),(1705,8892375604549595537584),(1706,138549740380257),(1707,1080989266169765993),(1708,136350717157473),(1709,126457260597382),(1710,12618117929806705647647),(1711,1035937876733272169),(1712,1080956277666685031),(1713,1080990365681393769),(1714,1098998719897436308),(1715,138549740314721),(1716,73753367372096930460377261),(1717,1080956277666685001),(1718,9003074085041173471396),(1719,1121526065091354820),(1720,9076770979996407218326),(1721,12618036865563303256086),(1722,1121515618656649288),(1723,12618036865563303157782),(1724,139104597057693),(1725,1121527164602982497),(1726,307042983687519092713074475045),(1727,3813588059840019819075570432589112187218501636),(1728,2393596711475411674346944002048022),(1729,1098997070630109253),(1730,981901280825409620),(1731,138549740380273),(1732,138554572218465),(1733,8892393620598513279152),(1734,1135043453593198689),(1735,3088695),(1736,1135043461646319713),(1737,139102516682909),(1738,1098997070630109317),(1739,1121515068766961797),(1740,591805464962424588981524570308),(1741,3579051193653321211926),(1742,132506655170758),(1743,84628054238688839737745430),(1744,1085495069048881318),(1745,8892375605649107067049),(1746,12581201908815595192340),(1747,299610809094503501972048855069),(1748,887308094182588581),(1749,137455128600766),(1750,13909236878833135034399),(1751,15200662117170553880664),(1752,12655011434998635757656),(1753,1121530463204991192),(1754,972894630990553221),(1755,12544222866020157857817),(1756,1031443076219478164),(1757,9335174021313602404500),(1758,74357719601440902302261449),(1759,1044962122311262409),(1760,139105000063205),(1761,8892402629995650343087),(1762,959382729979379844),(1763,93091568137790504300855325),(1764,1098997070629601427),(1765,1044962120431952038),(1766,1121530463808970968),(1767,1067452079008948356),(1768,117659958976631),(1769,139104060186781),(1770,1139548161054351517),(1771,136353804632183),(1772,132506655170726),(1773,1121530463137865944),(1774,1040457421293019305),(1775,1080994217999245484),(1776,1139547610493419735),(1777,30830043577577798159613956),(1778,4949482416688578056024804088381572),(1779,981897982155882520),(1780,1121523315305422983),(1781,1117024657372807265),(1782,73753182904656193364926645),(1783,1013429776953188487),(1784,84628054328761381772509201),(1785,1080990362527146057),(1786,8892402627796626907281),(1787,11363757332347545362452),(1788,9335025395928628043977),(1789,1139528917520589001),(1790,9335025395928627650713),(1791,72846340893922941463986312),(1792,9003051565391419875492),(1793,13872496543862660726837),(1794,846844682976048207787620491286),(1795,15237406969484215246873),(1796,9335178535357113548962),(1797,1013427577728630870),(1798,131957436235919),(1799,64685132277219876347232328),(1800,1130537661184376980),(1801,2454463750953809558968432324689940),(1802,1121528812796551337),(1803,4949492321115697447297210518143173),(1804,136904768659657),(1805,103367511405016791359152153),(1806,124808865546388),(1807,9187586568371679535305),(1808,9335097462319832539309),(1809,8486529194685113376822),(1810,12618104435500699541526),(1811,139104194715838),(1812,139104396042430),(1813,1121530463204942025),(1814,262463237744553761983627837444),(1815,1071983720276615337),(1816,76171219011327288455594156),(1817,26599578147826874349461524),(1819,1031441426750709908),(1820,40878466961410820634091620507504132230),(1821,1008926177124515936),(1822,8892344070555641061533),(1823,9335137999664684048585),(1824,262470492037476332790507159556),(1825,35666521794939343482560537),(1826,7121298999746992775313),(1827,933442456991607486040481513494),(1828,11474419814281224454232),(1829,93698872323617310477033496),(1830,139104194756798),(1831,954873083440341017),(1832,1117009261793714201),(1833,7822122094977765023765),(1834,1067448230181314708),(1835,71939646596761015184359593),(1836,12618104419007823290390),(1837,864795044384989340),(1838,8560329705974398263431),(1839,138551350993009),(1840,959377234703098004),(1841,11437373172956055117849),(1842,963883583378350217),(1843,137454927274174),(1844,9003096605238333579460),(1845,15237406969483745345561),(1846,8265123243004034752625),(1847,84628054247696588882518036),(1848,84628054139606348930883592),(1849,84628054382816122173046792),(1850,1112516666678870180),(1851,137455665529022),(1852,129660541019333776495550486),(1853,604186074354943536044875022504),(1854,1032478869355459468289835941907),(1855,103367511405016791359348755),(1856,10200973336),(1857,841827035254919523731119710245),(1858,74357498236005667501957255),(1859,15237542093418975084594),(1860,1085494517279801510),(1861,125351037239326),(1862,855784546461073558),(1863,1139514621787815964),(1864,139104194322604),(1865,12819292332),(1866,824256599887757462),(1867,9335137994714801275044),(1868,123153624596532),(1869,105561438683236),(1870,76473302878739515617616004),(1871,623995533130305763731096281284),(1872,106113812078646),(1873,3910993503941007040542),(1874,1135026966690889852),(1875,1035947774888738918),(1876,1134990677102043160),(1877,1080970024783314998),(1878,1080947481842229272),(1879,1135030259520774240),(1880,1135006070264832052),(1882,981897982156111924),(1883,1135006070264963124),(1884,138549404835953),(1885,1085493417432424617),(1886,57180443811864),(1887,8264952076524132671509),(1888,9335137994714465509540),(1889,107598678058758090038738980),(1890,8855247886883912065045),(1891,810733705034899477),(1892,8412526029114077519893),(1893,1117015861279785073),(1894,138550613057660),(1895,1040457421158785193),(1896,53199193144132843315757192),(1897,1085469776657326242),(1898,596747854320938922644857962632),(1899,84628054391823321830498329),(1900,20106967047813607907317098882370052116),(1901,2454458795566284658288937383698452),(1902,1499289),(1903,100617394921524),(1905,11364045576467592421401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5a0e4c7191a5d 0xd3475142cf89d6 0x3c40958c3e8fdb 0x27cc39a858b1d7a) (w 0x2f0c38a8093139a 0xc4a049ca010226 0xc6404941138e72 0xfd4720408f811e)) (q (w 0x145c75e409387ee 0x218e1068e2c8627 0x5ca047c313011d 0x231454f41738c9a) (w 0x8341fb8c0a8627 0x28ec2ae8c4e918b 0xe5460e455d94d6 0x2d824c5c73f0d52))) (q (q (w 0x1b9457642998532 0x12c18089fe9493 0x2ce61ba8bd295af 0xc945b0c25b06a1) (w 0x2fd413d817d16e3 0x206c3dd82ef1556 0x396461f831310ae 0x375c15a812b1c66)) (q (w 0x1c5427e8ad713ca 0x3af4078808f0ed6 0x3042047c04b1786 0x12320bec58d036e) (w 0x2ed467d40818102 0xc742b1448d92b6 0x2b5e3e6814e92b7 0x2dce2d785b50b11)))) (q (q (q (w 0x38225e1cbb50f09 0x2ca44c24395872a 0x1eec7714c1383d2 0x132428188570f0a) (w 0x1c5c3af8c3d8e6a 0xcee19d8502988f 0x2a8a462c1351189 0x1af46374ca58e9e)) (q (w 0x33b635487948d7b 0x24844848c751546 0x33ee3af836706d2 0x123e3af848f0f29) (w 0x2a7a245c48b1a3d 0x18f470f4b839706 0x311e0958c469c5b 0x311c71ac3051321))) (q (q (w 0x387e3248e1e9d67 0x317a679c73119e5 0xc644714c5f8e2a 0x3b863408aa29d7b) (w 0xc6418d8eb311c5 0x3ace1888319131e 0x2c5c5fa85d509d1 0x2a7c42b88510f76)) (q (w 0x3c438a84c90256 0x12f625e8992953f 0x12f2772c8b51361 0x3acc5e08ee5188e) (w 0x3ace0e58930988f 0x2cca134c2690409 0x1b12772ce291dc2 0x31d45764ee78d3a))))) (q (q (q (q (w 0x1d3c5518e270d52 0x3302774c71d1312 0xf46d483e106ce 0x19e431785eb0bda) (w 0x26aa6d4c5cd0e3a 0x3bae623804b011e 0x1c742f58e9d0be1 0x38a477086c09d3b)) (q (w 0x17c2770cd510d36 0xf82776c3d90406 0x3bc61018eef9982 0x26aa779c4a30b79) (w 0xa641d24ef5861a 0x1aa441c42998e3a 0x23dc3a78aa31c4e 0x23e477088ff0c4e))) (q (q (w 0x3bac30c876b11c2 0x12a4363474f965a 0x1d8468983d1191e 0x254c37985ed0bd6) (w 0x20e633c871d18b2 0x3b824a9c3171345 0x355a647c61912a2 0x31d2713cc8f0ae2)) (q (w 0x355c4a88ca502d6 0x2982647ce27191e 0xc4a713ca690c4e 0x184277bc2b50266) (w 0xc5c6474ef98d52 0x2cb4775874f12a6 0x3bae18b88e08e9f 0x3bc277dc6191dc1)))) (q (q (q (w 0x36a42f685eb06c6 0x268438e85cd0cf2 0x36a630c8d5f1352 0x19e40ff8eef0bd5) (w 0x3bbe38e85cd1652 0x3802778c30d138d 0x26921ecc3d903fe 0x1d3e3a788fb062e)) (q (w 0x23bc47f883911ed 0x20e44d048fb91c2 0x3bf64cc89511352 0x251649e88391289) (w 0x186447d83171df9 0x12c310861d0096 0x236a47dc74f165a 0xfd45e84b3d967a))) (q (q (w 0x161c3d188bd0ff6 0x3a1c5bc84e70b2e 0xb64403880f155a 0x2cf415a80f51b4e) (w 0xcdc3b584c91656 0x23ec1b483450e62 0x2cb402586210e0e 0x2d2c47245878e9e)) (q (w 0x161e47d83630b0e 0x161c59686250095 0x18e477045878e9e 0x27946eb8a9e8b2f) (w 0x23c774830114ee 0x2a242c384fd1356 0x252a3a7cc471502 0x3bd44e448fb824a)))))) (q (q (q (q (q (w 0x1d3e623874f167b 0x31d41b38aa302d5 0x2f4638e8a7682d7 0xbba41cc6451071) (w 0x1b2e36786cb102e 0x2f42367c30d1391 0x23c0958c3d153e 0xc044f286cf1512)) (q (w 0x311c2c389ab0ebe 0x276a047c74f0e62 0x25644e989e31072 0x1d3e64789a28d9f) (w 0x64007801510cd 0x323e18689a8902f 0x3bec6d3c61d1345 0x3a1e30c89511dfa))) (q (q (w 0x2772774cee11381 0xc0477dc9d30b2e 0x1cb430e8ee9153e 0x32ea77ec04b0c32) (w 0x38cc1898cbb8352 0x26fc764812b056a 0x1d7c1808c590d9e 0xaac39681471dfa)) (q (w 0x2a7c4bb4313861a 0xc0462c895512b2 0x3a1c189875f061a 0x29d2189c04b0e5a) (w 0x1cb454f8c3d0e3a 0x278c778812b0096 0xc4c4d4875f0602 0x32940ea82988627)))) (q (q (q (w 0x51c5f58ec91d7e 0x2fd444e8aaa8533 0x22742b88a28913b 0x118c1e5882f0fe2) (w 0x2e0c42784e9004a 0x21443dd8b170532 0x4ac638879d10ae 0x1abc383872d0992)) (q (w 0xc4c310874f0c4e 0x15c455b42998096 0x1d3c14c84638602 0x12c18986210d5e) (w 0x1c743c2429995fe 0xa642b889768fe3 0xa6602583130c4e 0x270a189c7e71139))) (q (q (w 0xc044ac4c3d98be 0x1b3e18086ce98e3 0x23a743c30d12a1 0x276a14cc5870532) (w 0x390c4df4ebf8602 0x3b2640482d49c87 0x174430c8ee91451 0x28dc4034a298c3a)) (q (w 0x3bec55b4a379556 0x1d3c1808a29146e 0x28a602585d10c3a 0x26f43108c51138d) (w 0x24340b5817d1382 0x390c51b898f136e 0x12c39684c90256 0x2fac63a8a290e0e))))) (q (q (q (q (w 0x5f61a2836306d2 0x188474886a31351 0x1b023a7c74f1322 0x2a6a55bc6790d46) (w 0x3afc55b830102d6 0x28a40be874f0542 0xd14025861918ea 0xa641b1835706ce)) (q (w 0x31c20bec587011e 0x5f44a88955146e 0x161c14c834506c6 0x1884537417d811e) (w 0x105c581429994ea 0x4ac0258b830832 0x1b0434f8c748543 0x2b7c15584179dde))) (q (q (w 0x255464589c71382 0x105a20cc6190ed6 0xaac4ed89dd0cf2 0x1d3e75584178602) (w 0x1064078872d0541 0x18b43158da90c4a 0x5f4208808f0096 0x105a150c58709c2)) (q (w 0x95415084630c32 0x18b43158da90c4a 0x23c025817d0822 0x28dc3a742a189c2) (w 0x161c20c82a1068a 0x36a431282550c32 0x5f4208862d0c56 0xc34270808f0096)))) (q (q (q (w 0x12c316862b1b52 0x13840be8411011e 0x11ac60a8980811f 0x2ca42f581ff07c2) (w 0x27dc33c871d0b9a 0x18ac31289fd13ea 0x18644ae84110c5a 0x1cb477b417d9326)) (q (w 0xdd419589371656 0x186434d8e291c7e 0x12c0be89ed1362 0x23c2708c4713fe) (w 0x105e30e8e9a8543 0x12c3b582a113ee 0x1abc0478c4713fe 0x69e34081a68543))) (q (q (w 0x1a6c54f89cd1d22 0x26c4396861d13ee 0x311c4ff804b1326 0x1abc74d82a1011e) (w 0x3be2150c08f0ed6 0x106639f825717e2 0x32cc231c3d1175d 0x106416486ff09ba)) (q (w 0xf6444288cb1b7e 0x1c740b9873f0b9a 0x189c31089f513ee 0x27b43af82a113fa) (w 0x2574270899302fa 0x23c4ff804b0c32 0x12a47734173988e 0x12cc33f86c682fb))))))) (q (q (q (q (q (q (w 0x1d8c769817d1966 0x2d74150c95d0ec2 0xf6602586191326 0x12542c681ad0b79) (w 0xa6c2b686c513e6 0x21841ec8ba914b2 0x24dc4e68d5d155a 0xdb434d832b1d22)) (q (w 0x27b44fb82a1038a 0x2574315861d1326 0x23c4ff804b0c32 0x3b520e2c173188e) (w 0x1b043638cc70862 0xd6c312829b13da 0x173462c89f71752 0x7f476085ed0de6))) (q (q (w 0x7144fa86791326 0x27fc025861912ba 0x5cc3908c47011e 0x2fc43558610838b) (w 0x1d843b18cb304ae 0x300c5ae895d0dd6 0xa862e681fd1762 0x300c150835b0831)) (q (w 0x27d44fb81fd0b9a 0x27f431386211326 0x18644ae8173038a 0x311c04789ff0096) (w 0x1a7422e8256811f 0x1d843b182eb0d3e 0x5ce33f86810de6 0x28ea0e2c68104ad)))) (q (q (q (w 0x36f2150c6370c72 0x1a8c6a543d98d3a 0x1b1a218cbb506e2 0x98c2f6456d84c6) (w 0x1c5c71545879cf6 0x26063178d6c8e9f 0xdc46a586a91769 0x29663568c1c9453)) (q (w 0x1e0253ac7391c59 0x242454a9b8d0a 0x2a7e23689ea8917 0x31da52cc48f14b1) (w 0xccc1b94ab78e62 0x2a7e54f87809607 0x312a5aec3e11d39 0x15f426f4b838d52))) (q (q (w 0x2edc1a180db81b6 0xdc052457d858a 0x2963228c54806f 0xef25d7c7191bb5) (w 0x1c9463543bd8c52 0x300e39a8d409763 0x387a56ac70915a9 0x1c745944c478e32)) (q (w 0x304e0f78c129653 0x318262ac7251dd9 0x1d1c6774c618e12 0xf6631c83d898d7) (w 0x325263bc71d1535 0x133c70d43ad875a 0x2d7e3898b5e992b 0x33f2663c73119f1))))) (q (q (q (q (w 0x13440964cef8a46 0xd661ac838e825b 0x5ca1c7c7330d2d 0x16ac0f341738c6e) (w 0xdbe297836e83cf 0x2fb234bc5171c65 0x1cd46574bed8e2a 0x23f639a88fc995f)) (q (w 0x211a22dc52d08b5 0xeac04948478e1e 0xeae39986ca8127 0x2b02365c7311b01) (w 0x3a476d4ac18a2e 0x16002881c99f3 0xcea40ec52917d1 0x1c44667433b8e6a))) (q (q (w 0x278639889e097d3 0x35fa246c63b0919 0xeb46924ccf8a42 0x4365d8810c99fb) (w 0x331a5d8c71d1825 0x148c67c4c138c3e 0x1639a8004998f 0x33f267cc3691a9d)) (q (w 0x1c5c53a4cfd8e1a 0x31161df8c449a4b 0x17146a0c1a90d2d 0x16d42d78de69a9f) (w 0x1e1c3b181c49adb 0x35fe5da81c58f0a 0x360625486a50d89 0x1afa6d4c51711c5)))) (q (q (q (w 0x36a40474dbd9b32 0x376e18d89929b53 0x19546974da99b52 0x143c38b88ef1c37) (w 0x36a404785170a26 0xbe26d4cda9063a 0x2c7a70fc6eb0dee 0x129c0074b1f8c8a)) (q (w 0x342c3014e2b8962 0x38b63de87cc8c07 0x2122719c59f1bdd 0x1576535855d10ee) (w 0x144c2ae81d913fd 0x29ac28b89010a1e 0x14466d4808f0a22 0x302a2aec0eb1215))) (q (q (w 0x4ac39a8a7d0db6 0x2384075890894fb 0x38a41468dd89b53 0x18c43538d429c7f) (w 0x157447146a78b9a 0x390e19983968abb 0x22b274ece5b14b2 0x169c2cf89b50032)) (q (w 0x369e6d389a0915b 0x3aae4cc862b1341 0x6f26b5cd6b1331 0x11ac1f04ec18b3e) (w 0x167c65f4ed5884a 0x38a40d3838c9db7 0x69c0f78906834f 0x26fc30e89c0834f)))))) (q (q (q (q (q (w 0x2cd659a8a62920f 0x26046ec82291439 0x23e2773c6790e3a 0x95a774c8f70c3a) (w 0x32c63908ba91962 0x3bb64bb861d12f5 0x3bbe315861d1465 0x3bbc518862514dd)) (q (w 0x7bc34d8c649463 0x3c1db4a6f83d6 0xa62632c0150032 0x189c4bb42999902) (w 0x18845194eef930a 0x14540474ef19472 0x14464cd808f8a22 0x47c561cac3029d))) (q (q (w 0x141c0a7411f89a2 0x3bde3b089ea8a0f 0x2d8a77cc7610f01 0x123a77dc0ff09ae) (w 0x5ac5764efd870a 0x307c01c84f29dff 0x27445684f0187be 0x3bfa4e8c71f0ebe)) (q (w 0x3c167148f03930a 0x2e5a783c2b305f1 0x17ca784c5cd0c66 0x3c2e38f868507b6) (w 0x1e12786c28904ad 0x37e4466417382e6 0x38e2787c6f50ec2 0x257a71cc2190e8e)))) (q (q (q (w 0x20024afc3b70766 0x2d6a788c3470696 0x2d6e0fa8b5f0786 0x288426783bd1079) (w 0x256477f43bd8a06 0xb1417c483d8e3e 0x3fc5124a21871a 0x115e22b89629e27)) (q (w 0x3c5639c863d173d 0x4d4177804d1725 0x1c7c5e14f178e6a 0x70e0e189109787) (w 0x31ca6dcc54d1b71 0x641d84c738a46 0xf7c1ed845d002a 0x641da84f89e33))) (q (q (w 0x117400a800f1a12 0x19c1f88aa69a13 0x3c7626385029e37 0x2e5278dc1291e35) (w 0x387424083e30012 0x24e433f86790d8a 0x305424682170536 0x37342a986370e72)) (q (w 0x123638b8d7f0d3e 0x1c5c1b481731ba5 0x1c7c4848efe82e7 0x15346dc8a04972b) (w 0x2f0a60ac91d122e 0x2da24c5c75f1316 0x4ac42a4f1f8862 0x5cc246831e90ab))))) (q (q (q (q (w 0x112c22785b682e7 0x2fc40098112891b 0x35ec354831f1786 0x27446c98f150b9a) (w 0x1d7c38b878506ba 0x1e943e580f89af7 0x134473f40f9866e 0xed41d88a02866f)) (q (w 0x54007801908ba 0x171443b884b096a 0x280a3e5c551048a 0x1c744c04e7f87c6) (w 0x3c8610b8e089303 0x2cb2791c4d51a01 0xeea792c51b0a3a 0x1d0c77e4f278dde))) (q (q (w 0x19142ee84f69e53 0x13de38f867907aa 0x27aa2eec0f316bd 0x3cae3af871f091a) (w 0x27f4796c3171351 0x13542784f2f8f3a 0x1a145684f318e3e 0x3cc479384f09e67)) (q (w 0x214c41a841b0772 0x2aea793c5b90e3e 0x3cbc56d4abb9e66 0x3cae27e8f2a9e5f) (w 0x23342418489086d 0x3cc41dd86ed08c6 0x3cac65283d50c9a 0x26242dc871f09fa)))) (q (q (q (w 0xe3c1a5882288c7 0x2ac443a82d91cc6 0x53c3e787cd16ce 0x1c4c074812b056a) (w 0x29da411c5c90c36 0xc044f288231576 0x2a2423188238332 0x364c49481b71522)) (q (w 0x3c9a231ca8113fe 0x252c3c58f2b194a 0x12844c485b909fa 0x2a041f78a910c46) (w 0x2a042318a3b1046 0x24a40db8a911512 0x2e22231c9ff1b26 0x2624231882382d6))) (q (q (w 0x3c944d5890113fe 0xd1436744639e5e 0x2b242fd82d919d6 0x2d9c5588aad0f16) (w 0x1f346b08c810c4a 0x49476b8cc70f9e 0x23fc07487090e5a 0xd2c7514abb94fe)) (q (w 0x2ac46308e6305de 0x53c3e787cd16ce 0x3a4396812b056a 0x278c18089a89903) (w 0x2a1455d8c811ac3 0x27f46c98927036e 0x27f477f8a8591fe 0x3cbc231879d130a)))))))) (q (q (q (q (q (q (q (w 0xb62231cf250e3e 0xddc36688030696 0x2ab4703850306f2 0x3b5c3e787cd16ce) (w 0x200e09280e9056a 0x1d0c576838503c5 0x7e2751c9891577 0xb540bf8713004e)) (q (w 0x90c192832d05b2 0xbbc13d880306f6 0x1f645b38ab11cc6 0xad40a787cf0f9a) (w 0x6dc75189e50256 0x208457d890101d2 0x22f445d88bf0fd2 0x1dac6c9879f1252))) (q (q (w 0x118c3578f250e3e 0x3b92013cce31512 0x1c7c013817f82d6 0x3822013c98908c6) (w 0x9c4ff42438ebe 0x17ec3c58944804f 0x2ab463082ef068a 0x18743128b671562)) (q (w 0x384c3e787cd0c32 0x1cb407481b7029e 0xb9c42a82b50e12 0x25941698e12865b) (w 0x2ccc48f866d0c3a 0x1c243af834518b2 0x53c4048c6086f7 0x1fa60f98c9a8fb3)))) (q (q (q (w 0x381c16b892506ee 0x226440d87bb10ea 0x18742e48e031146 0x3b40708171123e) (w 0x24140d8837b0fb2 0x1cb438f832d1246 0x364c00182b50e12 0x1992196c2e710aa)) (q (w 0xd2c1a38f1706f2 0x2ac45568e07170e 0x3b5c07487cd0fb2 0x29ec4a38921035a) (w 0xcb41738855056a 0x17ec56a432d9b26 0x2ab45c3889b0a02 0x3182410c80716ce))) (q (q (w 0x2a8c0f186ef1972 0x1c7c5c4834506ce 0x237409988f91042 0x2ec47764905865a) (w 0x24bc4848cc712a2 0x1c24357890511c2 0x187453849059b26 0x32041a28a7b18b2)) (q (w 0x3a40db8e130fb2 0x248e09587090e5a 0x2d460984790d31 0x2234329884b122e) (w 0x1940f887b10482 0x54c16b80ed01c2 0x1abc38f837b1c26 0xb9c00187091a56))))) (q (q (q (q (w 0x2ab447e87bb0faa 0x398c44c8875124a 0x206c17782090b92 0x247c30e8e031146) (w 0x1cb46c982ab02e2 0x2bda1bdc2b50256 0xe944608c75015e 0x8241bd81a90376)) (q (w 0x380c451881b05de 0xaac0b8891f0c3a 0xe2c6c982b50e5a 0x2484484890b0256) (w 0x6646c9875f1246 0xdee69589051ada 0x26640f984f71341 0x1ec41f789a51002))) (q (q (w 0x23f4280820b06ee 0x2ab443a8b87159a 0x1d4445188991036 0xb9c00187090e5a) (w 0x13dc6d344798266 0x39407984791abe 0x258463082d701be 0x1c7c0998821062e)) (q (w 0x254c59f82b50e12 0x6f2079cd931676 0x16d469584798b5e 0x3ce0798317111b) (w 0xdea460ceeb12a1 0x3c745b140f381e6 0x384c44c80df155a 0xdee384872d1c06)))) (q (q (q (w 0x24161a280df0fb1 0x27d44f68c5909ee 0x6c41bd861d0c4a 0x16446be49178266) (w 0x27d42de85d70bb6 0x6b41dc83d5092a 0x194c488843d087e 0x133c4f68dfd0106)) (q (w 0xfd41f785fd098e 0x2194280850307d2 0x22845528aad170e 0x1dac3a8889b1132) (w 0xb9c001872d0d5e 0x37c63045918266 0x27b462c84f7068a 0x13de30e862513ea))) (q (q (w 0x23a427b85911325 0x1c240998821122e 0x1646695832a89ef 0x27dc27b832b126d) (w 0x3ce695875f01e6 0x1d0c47380e9121d 0x13de1a281e305b2 0xc045958cc7121d)) (q (w 0x2e1475f45db8e12 0x18943678c750d46 0xaac35786190c3a 0x30c474a45db8bb6) (w 0x92c0f681eb12b2 0x2b2442a88e68bfb 0x2a8c35184f71a96 0x228c3dd836718ea)))))) (q (q (q (q (q (w 0x2bb427bc899155a 0x1c24396871f0ea2 0x187457c46cf9b26 0x23c3b585db0d9e) (w 0x13f42fe8d930d5e 0x1d0c0f18aec8bb7 0x17f42ed8ca7126a 0x2c9c2edc71f09fa)) (q (w 0x27744bd8aba8d9f 0x1b3e079871f0d9e 0xe2c0f1874316e5 0x34ac38f8aed122f) (w 0x2564791845c926b 0x16d449a81ed03de 0x3cc695871f0d9e 0x1abc3b584168d9f))) (q (q (w 0x4940d8837a882f 0x1d7c70483ba86f7 0x264a49ac74312ba 0x105c1bd88e9060e) (w 0x1b3c4e689f7126e 0x3ce367859101e6 0x29bc30b86391759 0xdee00981eb03de)) (q (w 0x186430a8f211325 0x22642808ad507d2 0x4cc40c8ab11772 0x24dc7148375159a) (w 0xdec0bf8d2b0656 0x13f439f869b0ebe 0x3a4a20bc0f30e3e 0x5fc20b89cd13a2)))) (q (q (q (w 0x1cfc714869b06f6 0x1c7c27e802701e6 0xb62013c4631e4a 0x1f345b38aad1c4a) (w 0x6dc074814f0f9e 0xb62079c2b50256 0x2ab42818ac90d9a 0x105e3e787cd16ce)) (q (w 0x53a231c3011355 0x118c4f24417882e 0x494074841688c7 0x25166d68ad48d9f) (w 0x4cc7318e791031 0xc0407989e492a7 0x364c4948b2d068a 0x3c945c4816b19c6))) (q (q (w 0x20824b0c9ab1312 0x318447c88dd0266 0x176c4ee4821865a 0x10b427c80df1042) (w 0x78c6a586c50dde 0x1c7c63a8aa30d46 0x1b3a538c367068a 0x29c449788e1035a)) (q (w 0x2a142b482ab0ca6 0xd1439685b909fa 0x2aee38f8aed062e 0x248446d832d0bb5) (w 0x249c18b8d931212 0x2082196cd931576 0x1d4427c84f701be 0x29c437786190866))))) (q (q (q (q (w 0xd5c5518d1303c6 0x364c38f834506ce 0x1c7c57687090e5a 0x25442dc84fd0ad2) (w 0x67a219c32d150a 0x6b409985bd02f6 0x228443288a30fca 0x3e445187bb18c2)) (q (w 0xad46308f17066e 0x740538931164a 0x13e401b8d39017e 0x130c0eb815b02b2) (w 0x196c36284950906 0x78c72686ef02e2 0x31d45518d130d46 0x23c1a2836706ae))) (q (q (w 0x206c0a38d930b72 0x226455688a30f76 0x1cb42aa8d5f0ea2 0xde38f8d2b0e12) (w 0x4cc28083ef1331 0xdc57640a7955a 0x29c75040378e3e 0x26a401b897b125e)) (q (w 0x15546af87511132 0x1c24396832d0866 0x5fc34d837a806f 0xdc78180a78e7e) (w 0x379a01bc71f09fa 0x245c2d780b51246 0x2bb42da81990ebe 0x34ac6c9871f062e)))) (q (q (q (w 0x25644918eea81f3 0x242422e84d51a02 0x223407c81ed03de 0x1d7c38f8d2b0b6a) (w 0x2a1207cc1991b26 0xe2c78280f91e5a 0x1c7c4b0879d006e 0x2b5201bc0271e4a)) (q (w 0x340207cc13318a6 0x27442e78373066a 0x24d40acc4d502e2 0x3e44e684311cb6) (w 0x13f44fb83ef0c4a 0x24dc4ae82cd0e3e 0x2734315894482b7 0x3b9c0d3837513ea))) (q (q (w 0x56e49b815b1c52 0x1b14659842d1ac9 0x35fc14d86a31b02 0x1b3c20b891101be) (w 0x23a432981250362 0x264c0ad8b2113da 0x16e438f808f068a 0x27f4695895d0e5a)) (q (w 0x1d7c38f8785126e 0x1e744fe8d2b0656 0x27fc01b80271e4a 0x36c42804027806e) (w 0xde099872d07de 0x13e40adc42d0d89 0x384c4c780df0ca6 0xdc57589b711ca))))))) (q (q (q (q (q (q (w 0x5c40998c85120e 0x1a8c3778743135e 0x344c12b81ad03c6 0x24cc48689c11546) (w 0xd8c1b3835712aa 0x29c6c9872d011e 0x1c7c57684fd0e3e 0x19b41dc827883af)) (q (w 0x13c464289070b92 0x1bbc0b88cbd15a2 0x25544e08aa303c6 0x29c3b5836306ce) (w 0x37c70942798e3e 0x75c13c8aec865b 0x75e396871f09fa 0x1e7413ccc8f138d))) (q (q (w 0x1e740138f2503ae 0x23a419684f883af 0xdee4f68b21085a 0x2bbc27a832d11d1) (w 0x27b432986c506f6 0x23c60e80370dde 0x1a8c099872d0e3e 0x264c14d861d0e0a)) (q (w 0xde4ae8ba9126e 0x226440d8aad1c09 0xdee39687511146 0xdea1e1c3c30f51) (w 0x1c1430e803706ea 0x4cc0868911035a 0x3a6c4fe89b1126e 0x2c8457740378ed6)))) (q (q (q (w 0x1d440a7862b1d02 0x16f40bd87051362 0x1f9443088990342 0x140442b8aad0faa) (w 0x1b141f486f9092a 0x264c31d8e570c22 0xdd4144828d13ea 0x27dc39f8e291c7e)) (q (w 0xd6c5d486a3006e 0xdb44ae872d011e 0x43448881ad13fa 0x2bf449b81331362) (w 0x1a8c65840379362 0xdb401b89cd1a96 0x75c4d889fd12ba 0xde3ce80271e4a))) (q (q (w 0x16d41b185af1d69 0x5ee38f8d2b15da 0x75e1d58e470ea1 0x1e74013817b04f1) (w 0x16444fe417b806e 0xde3ce803702f6 0x13d42b4865302b5 0x1b451d415b89f2)) (q (w 0x3bd44ff417b91ae 0x9e01b80271392 0xde1b38aa303c5 0x7bc22e84d50dfd) (w 0xdc57641e383da 0x1d7c38f81e306db 0x23821d5cd2b0e6e 0x24bc48485fd1006))))) (q (q (q (q (w 0x792216c4fd12fe 0x1cdc01b8aa30d02 0x794216895483cb 0xeac77e848f12d2) (w 0x364c3cf88bf0636 0x1c7c27e876b014e 0x9c39b874b1e4a 0x19446ed41e58d5e)) (q (w 0x34021d5c737185a 0x5641dd442d858a 0x396c704871f1c52 0x16e427e831f0862) (w 0x1cdc69581e30756 0x1bfa0acc71f0ebe 0x27442e78373066a 0x38a41dd84d502e2))) (q (q (w 0x396c721875f0e3e 0x13de0058d388867 0xb7e16f82cb09f2 0x39940c58189017d) (w 0x1bfc2e78e5702e6 0xa4426184d505be 0xa6c60e86c50b6e 0xd740b88ad10d46)) (q (w 0x2e7c2198d7f06e2 0x13f40ac86510612 0x34ac0f183ab0b72 0x1e1438f875f0e6e) (w 0x1b0a0acc75f0e3e 0x264a0b9c68104ca 0xe5c14486c50ca2 0xc244a884308513)))) (q (q (q (w 0xccc0b983730512 0x1a842418737091e 0x1d7c38f878502b2 0x238a0acc1e5004e) (w 0x25a44c8890b01e6 0xd14182831902e7 0x12340f18eff15da 0x16e438f84fd091e)) (q (w 0x1cdc18d8d930ebe 0x17f44a988e083cb 0xa2627e892f1212 0xe24144871f0485) (w 0x364c18d81e506ea 0x4cc09588dc83cb 0x7960f28bf68487 0x155c61685e51e61))) (q (q (w 0xb144ab8a588513 0x1cdc3af83731cb6 0xb7e1f789ec8523 0x18c1b8c0651552) (w 0x2dac680845905ea 0x37c27c83df0bbe 0x13547928731082e 0x1c7c3af8785068a)) (q (w 0xa2447481b1024a 0x1024013873715a2 0x6c420b80df1c6e 0x135479284fd024a) (w 0x1c7c3af8785068a 0x1cdc568828911d2 0xa3c4fb8731004e 0xa445148bc31c1a)))))) (q (q (q (q (q (w 0x135460e8937063e 0x1e144e8848f03c6 0x1d7c24689eb0512 0x16e41dd8ad10e3e) (w 0x9c0f2873709fa 0x902148c1591e4a 0x37c27c85e906e2 0x27dc147828b082e)) (q (w 0x30747928a5912d2 0x1d7c3c2834515a2 0x2e7c18481b1024a 0x1c7c01387370c96) (w 0x255c19a837285eb 0xa4418482f51af6 0x27ac3c2828911d2 0x123426a89d115a2))) (q (q (w 0x16e438f84fd0776 0x79449b87370ebe 0xa260ac8f25004e 0x4144f585e509e5) (w 0x1e141998373091a 0x1d7c38f89d115a2 0x9241268396820b 0x155c0828c2c8523)) (q (w 0x79439b85b909fa 0xa240ac8f25004e 0xbd62dc848c820b 0x3c940f28105063d) (w 0xa244e88e93004e 0xdce074891086e3 0x105c0a786d30d91 0xdce1a28373072f)))) (q (q (q (w 0x20645dc82df0a01 0x27346bd8e6313ee 0x27ac3258309173e 0x27443c28b0305ea) (w 0x1cdc3af871f09fa 0x23a4092828906ea 0x9c0f28937020a 0x26c41b881591e4a)) (q (w 0x4160138f2503ca 0x33ec470873501e5 0x5cc2fb8eff107a 0x1c7c57683451b26) (w 0x3ce39b831b060a 0x541da811109f1 0x3c6422e8019001e 0xb2a0acc71f0d0a))) (q (q (w 0x5ce37f84f901a6 0x3ce5fb831901e5 0xe520f2cc0506e5 0x3cc4c942898ebe) (w 0x79216fcf25004e 0x26c418489cd0256 0x38407687e883cb 0xb6416b8663065e)) (q (w 0x206c3dd86df1cc6 0x131c281885710a2 0x27340b982b50256 0x1cc44d887130006) (w 0x173c13a83090b92 0x262c1ae8bc313ee 0xb7c18e88e903ca 0x32cc238868513ea))))) (q (q (q (q (w 0xd14144848f0b5e 0x1d7c38f8ad10f0a 0x414079895d0e6e 0x13c2079cf25004e) (w 0x1c7c3c08d971a72 0x7963278b9e820b 0x3752144cec902a9 0x2e1c56b42d78e3e)) (q (w 0x1bbc3a9810485bf 0x1ee421041058dd6 0x1f143b08f1885eb 0x1b64301435d9a9a) (w 0x22d21b8cc0b05de 0x13ac4bd43738622 0x1b741b8439583de 0xdcc079437194fa))) (q (q (w 0x343c69c4027804e 0x1e145018d950742 0x1c7c37586ef0f02 0xeae00c811081e7) (w 0x267a1ddc1d90f95 0x81c15b43df804e 0xade00783aa840f 0x21dc42584b51a12)) (q (w 0xda41d08d0f0b8a 0x24ba1d5c3bb0e3e 0x169c0de4409998e 0x2b4433f859f082f) (w 0x6a419643df87be 0x10ce2918ed8865b 0x56a0e2cc750389 0x2bb435180370dde)))) (q (q (q (w 0x56e38f81c50556 0x56a246c2b513b1 0x56e18b897309fa 0xd14748848d1411) (w 0x29c57686a3166a 0x12364b981c50492 0x12322c8c30113b1 0x23d4291815b01be)) (q (w 0x1cb427e89bd062e 0x56e186871f14d6 0x4ac7318cbb1c25 0x148c70188a31036) (w 0x56c1ef448d8e5a 0x56e01389f3004e 0xd7435084830d7d 0x56c1aec6790c8e))) (q (q (w 0x148c401415b87be 0x2d42c4893b107e 0x379c75a800f0032 0x1d0c2cf85ab136a) (w 0xc346c98aed006e 0x1c7c39683bb1a56 0x1dac3d188bf0b4e 0x318205ac6af004e)) (q (w 0x2d6c10345b781d2 0x56a103c2d503e6 0x23ba05ac3df016a 0x25622edc5230a3e) (w 0x1d0c0748a09056a 0x255448483451dda 0x364c57680a703c6 0x1c7c3af8d2b061a))))))))) (q (q (q (q (q (q (q (q (w 0x238429183bb11c2 0x78e27e872d0776 0x16d44848eed0811 0x1c7c27e8d93014e) (w 0x25540f189770e0a 0xf7c05a88e1061a 0x212205ac15b0776 0x56c05a85a71a56)) (q (w 0x78e2cf845c816b 0x34ac1ddc59f1965 0x1c7c6ca8e7e8813 0x56c2d384088bd3) (w 0x2d61ef835d016a 0x3a40adc2b51411 0xc0447a89d90a46 0x23d21aec72d062e))) (q (q (w 0x4ac1b843df862e 0xd14310835c86e3 0x3a6477f8aed14c6 0x29a44b9871f0ed6) (w 0x267c4f98d93123a 0xd7605a802714d6 0x1544204c1d90b89 0x242c6638a8a8bfb)) (q (w 0x355c6c988e30c07 0x2bfc4c78aff190a 0x1c7c3af8a9f0bfa 0x1b2605a835d1326) (w 0x3c00c83b51405 0x167c4da8f1908ba 0x1b3e56886850aa2 0x364c47187090c05)))) (q (q (q (w 0x13544a78d6b131e 0x364c56886cf02b2 0x2d4364899315fe 0x1544496460386ba) (w 0x180c2d3835c8d93 0x17f43678a9e8c07 0x304a367c75f0e3e 0x13e466286ef1436)) (q (w 0x318447e80df01ca 0x21d42eb871f011e 0x22643dd8aa5155a 0x172456a88a31136) (w 0x1b4e1d085c481cb 0x23e459580e50a1e 0x236c5bb8eff1546 0x274447b88e11d02))) (q (q (w 0x2bb41a2866d1b26 0x117c57f8c85153e 0x1c7c3af89eb08e2 0x16dc4e340e595a2) (w 0x131c6834753924e 0x13e460a8b951242 0x1c7c63080df01d2 0x39023cfc12b0a46)) (q (w 0x341c6668695099e 0x313c1968a048d2b 0xb434a89b70a9a 0x17244b288fd0bae) (w 0x336c4aa8eff1382 0x21d43a9879f137e 0x22643dd8aa5155a 0xc3a888a31136))))) (q (q (q (q (w 0x1cb43b582e70256 0x2bb41a2866d1b26 0x11c422f8aff190a 0x2b4438f875f13d6) (w 0x197c103432d8a46 0x278441783c91826 0xae40fa83a90bae 0xb5474586db0dba)) (q (w 0x23c0748cc71412 0x2a9445187bb0faa 0x226443a8aad1136 0x243c39685231c06) (w 0x31d413a830113ba 0x2b443368d931dfe 0x2bfc6428aed068a 0x1c7c3af89eb08be))) (q (q (w 0xc044d780e5065a 0x39457f832d18e2 0x3bbc77f829881cb 0x3bc2072c71f01ca) (w 0x167c0ac42079be6 0x2bfc36780e5065b 0x2d40138ad11b26 0xd742d3860306ba)) (q (w 0x28140ab85c481cb 0x1c7c3af8a9f0aa2 0x1a5678e84f88753 0x1cb438f8c6101be) (w 0x228c3dd812b0a46 0x1d444d88899155a 0x2bb41a2872d190a 0x1c7c3af89eb08e2)))) (q (q (q (w 0xea4474852315a2 0x1d4e05a80e506ba 0x1d7c4f584710d29 0x299a34acad10e3e) (w 0x2ab434a80df0866 0x244438287511132 0x434291872d13ea 0xea4474812b0ea6)) (q (w 0x1a5605a80e506ba 0x13e406f8a091361 0x4942818ac9098e 0x148c396871f14e6) (w 0x32143a88899155a 0x2bb41a2872d004e 0x1c7c3af89eb08e2 0xea4474852315a2))) (q (q (w 0xea605a80e506ba 0x1a541d482fd1399 0xeea1d4c0e50c06 0x39456883a90d0a) (w 0xea61ae85a706ba 0x322403b807f1b89 0x3bbc238854d0882 0x1c7c4f58abd153e)) (q (w 0x1a5630c8ad10ebe 0x1a141ddc5a70775 0x39456883a90d2a 0x3961ae80b50c06) (w 0x7d43d48ccd0791 0xbbc2ec85d7041a 0x20345588aad10e2 0x4ac15a82d9100e)))))) (q (q (q (q (q (w 0x118c38985c91056 0x23c4f58a7708be 0x2b44336875f1446 0x3bfc5408ce3068a) (w 0x169c367890101d2 0x272438f8aed1312 0xcb46c9892915fe 0x2bfc2d386cf15a2)) (q (w 0x13544a7432d9b26 0x29dc51d81590753 0x1b3c196861b0c46 0x1e8454085a7117a) (w 0x1dac77f8d9315fe 0x3945488989004e 0xd7438f8ad1016a 0x44205ac0e513fe))) (q (q (w 0x30ac73140e5819e 0xd7618c899e865b 0x652301c027016a 0x9c4f9469599ce) (w 0xd744f940278c06 0x1eb43798dec8c07 0x190c33c8d4d05ba 0x1d4e38f8d308d9f)) (q (w 0x19fc3cfc6f50bd1 0x1c7c1d587870f0a 0x1e1454f86d28757 0x6443698cc08f43) (w 0x1e8437a85e909e2 0x153c4c9871f0756 0x280a1d5c0b5004e 0xdcc1d545e98dea)))) (q (q (q (w 0x6443cf43ab816a 0x3a72369c71f153e 0x171457685ab0312 0x194431f8a050da6) (w 0xeac1848319062a 0x153c38f81050eae 0x2c1a082c0b5004e 0x13ec6dd43ab8dd6)) (q (w 0x210227dc54f0e3e 0x55c2e28191136a 0x13ec2a7810701fa 0x1b4e05a8027020a) (w 0x1e7e38f854f1a5d 0x1c7c3b08c791e61 0x1e142f285e88f5b 0xada2f2c71f0f0e))) (q (q (w 0xe842e288770322 0x1e7c3d685e506d2 0x5ba15bc4fb0a9e 0x56638f8f1902b2) (w 0xed20b7c2b71325 0x31dc00a82b788ba 0x280c77d866b0dea 0x5ba0accf1902b2)) (q (w 0x2d401381050da6 0x1e142f283aa82df 0x34ba1d5c54f0e3e 0xeac171816f0c96) (w 0x153c38f810509f6 0x27da082c0b5004e 0x5be4fe89ed0c46 0x343c0798157063d))))) (q (q (q (q (w 0x36ec6fc875313d6 0x1c7c37586ef0e7a 0x10bc2f440f38a9e 0x1c7c62785c513d6) (w 0x7943af87a08757 0x13ee2a7871f01e6 0x6245818e5b14b1 0x349438f8aed13a2)) (q (w 0x7945028b9f0756 0x13ec2a7871f01e6 0x62605a8027020a 0x16a424880c303b9) (w 0x99c13883b1002a 0x1a3421784350496 0x1bd43b08df909e2 0xb8c08787870f0a))) (q (q (w 0x13ec0c4810d0202 0x28145cf83ab02ae 0x1c7c08280f303ca 0x386c05a80270a9e) (w 0x2d4013854f0e3e 0x1bbc62340c3820a 0x9c08280c3129e 0x2d62888027816a)) (q (w 0xc5c478812b1725 0x18ac56a8899155a 0x146405a830d1372 0x292c0538a4507de) (w 0x23c27e89ef0f3a 0xc044ea40a7804e 0x27bc05a80a70187 0x24fa053c027011e)))) (q (q (q (w 0x1a4c60e838b01f2 0x2b5444c88751826 0xfbc3158027011e 0x291431d8ee081e7) (w 0xc044ea80f3020b 0xc344dc80a70dc2 0x1e744f78a4b016a 0x1464047802712d6)) (q (w 0x4364ad8b04814f 0x43e526860b0169 0x290c5158a41014e 0x3612053c08f004e) (w 0xf0c20d41578b3e 0x9fc34c847d066e 0x17246098c6d11fa 0x21d441b810507de))) (q (q (w 0x209c44c88a1155a 0x26e445e88bb15aa 0x281c3b5830d0f46 0x1cb4047802712d6) (w 0x23c4f786af0c56 0x3612082c5b9004e 0xa8c2cf86c3096a 0x304c3498d4b0d02)) (q (w 0x29143a8889910ea 0x1cb44b581a70b4e 0x23c08289d50c56 0xe7c5764105804e) (w 0x259403281f10482 0x1acc35882090842 0x21d441b8c1318da 0x3cc44c88a10dc2))))))) (q (q (q (q (q (q (w 0x292c4f7862b15aa 0x23c5218a15020a 0x17dc32b83ef004e 0x4144f7830d1372) (w 0x285405a84fd1422 0x29c5268a431456 0x1762079c08f004e 0xfac36c83bd03ea)) (q (w 0x4cc33680f90a06 0x5ac2d5893f0f0e 0x2a9455680f3148a 0x26e456a889b1132) (w 0x25ac5238a07061a 0x292c4f7862b0e5a 0x284450a80b5020a 0x28ac52180a709fa))) (q (q (w 0x30c013808f149a 0x23c01380b513de 0x23c013860a814f 0x2d42053c0a7016a) (w 0x2b84155875f0c8e 0x1dac3ce89ef1496 0x3ce38e85d112d6 0x41607983191499)) (q (w 0x3cc526864b0219 0x23c27e8a41016a 0x3bfa079c0a7004e 0x3be46c2410d92d6) (w 0xaac3b886c70956 0x62638e86790c8e 0x30c0d3c12b18a5 0x23c418689b91c06)))) (q (q (q (w 0x43452283ef062e 0x28ac0c48a4b0c5a 0x3cc053871d011e 0x13f4508872d016a) (w 0x9c04789ef004e 0x29e013808f021e 0x2822079c3170169 0x43e1a283691ca6)) (q (w 0x904262803d1a39 0x54c0f081d100ca 0xe9407481a91232 0xdd4104810f091a) (w 0x69c73182ef07d2 0x3cc47885650256 0x2b54451881b0faa 0x1ca452282b50c3a))) (q (q (w 0xaac2cb89b913aa 0x292c18683010ca6 0x1cb428d879d142a 0x29c4b584fd149a) (w 0x9c52180b51482 0x41405a8319011e 0x2d4013808f1482 0xf6047802713de)) (q (w 0xaac3b8872902ad 0x167c00740f38ca6 0x27ba0abc5a7020b 0x29c01e80b501e6) (w 0x326a079c027011e 0x7cc0fa8377066e 0x19b42d58965127e 0x1cb45238a070f0e))))) (q (q (q (q (w 0x23c473182b50a46 0x9c01e80b5062e 0xad41c7810f011e 0x2ab4451881b0b92) (w 0x148c701889910ea 0x2d44f7831711e2 0x30c396808f004e 0x23c01380b513de)) (q (w 0x99e18680b483bb 0x82430983e901f1 0x275449f82b519d6 0x43418085ab0dca) (w 0x291440d86410e7e 0x26e470181dd1146 0xc5c478852304ce 0x3cc5258c7f13de))) (q (q (w 0x290c05a803d014e 0x3ce013872d011e 0x1d3a0eec1d90489 0x23c0798a4d0caa) (w 0x2d401e80a7004e 0x99e3a78a4c81e7 0x2bb20c4c18913dd 0x291431082b5021e)) (q (w 0x26e4291871d021a 0x27bc18b88f1061a 0x2d407981891496 0x1cb40478027007a) (w 0x23c05a89ef0186 0x3cc3268267004e 0x9c053803d016a 0x18e40be4027811e)))) (q (q (q (w 0x29e1e78e3a807b 0x1bcc1b383631cf5 0x2d633c8d4d05ba 0x13c2061c1b71531) (w 0x3982079c3d50aaa 0x1934220410d87aa 0x43e1ea85550106 0x29ea097c12f1025)) (q (w 0x221a0bec65f1826 0x304c63687fb04fe 0xfbc0d3417d82fa 0x3b407087b28313) (w 0x19341ea843a84cf 0xd8e3268b9685c7 0xeae4f1862d13a5 0xef6236846b0bd5))) (q (q (w 0x2ab45c385fb0a01 0x27dc30e89f48787 0x27d431589ec885f 0x123600783b4886b) (w 0x12464e08625136d 0x1bec376822b05f1 0x13ee09e83b6898b 0x23aa288ceb31325)) (q (w 0x15421b4597820e 0x4f417c45e58882 0x17a650c81a6827b 0x384a305c5231531) (w 0x12cc007465781d2 0x1ac20f465f8952 0x4a41fb8500883f 0x1a362688d028253)))))) (q (q (q (q (q (w 0x1ac61f78ccd0fed 0x54a359c5a71db5 0x306a369c1250356 0x184205437d86fa) (w 0x4f239ec60f0c22 0x18ac4b3413d8442 0xa2c120474f92ee 0x2fc412b886d1572)) (q (w 0x1bc416182c10762 0x2ab443a86b08587 0x183c12782568d63 0x1bcc3b2876718d6) (w 0xe1434d8d511cce 0x1bc638d8f14849f 0x277c4fc83011349 0x1b4636887508ea7))) (q (q (w 0x53a3b8cb9d09cd 0x13c23cfc52901e2 0x2522cbc4f30b2e 0x1b6427f409588d2) (w 0x184111446988fa 0x1df227fc6110c1e 0x3d42cc82d91016 0x30da3d0c34f0e1e)) (q (w 0x1eb638680f51b4a 0x195a3dcc1231c25 0x2464092872d0c5a 0x28fc5158a111496) (w 0x1f2e384893f11e2 0x294a3f4c3011339 0x1fa44eb47f79a9a 0x1cbc09186568ff7)))) (q (q (q (w 0x7b40f786fe9007 0x24dc0d788c89017 0x208603082f89027 0x1a041b3c3670f0d) (w 0x20ae013899c904f 0x25ba41ec709198d 0xc044154849804e 0x2a9466b484b8b4a)) (q (w 0x221e1df8cd690db 0x9ae2f6826b1cf5 0x2672446c67914a5 0x30044cc48b5811e) (w 0xc0417d898e9177 0x237645a899a917f 0x23de678808f1b09 0x26e248bcd8f1765))) (q (q (w 0x384a491c7070e12 0x14bc3a8492d8a5e 0x16de1a785b6926b 0x25160a98021029d) (w 0x1cd410683f706e1 0x256e29a8c9292a7 0x183a4b0c1db018d 0x25a639c85cd0c62)) (q (w 0x1866ce80611bb1 0x33224bbcf1909e1 0xc64420497f8c76 0x281631885f09317) (w 0x281e1f78521154d 0xcb250ac0cf0285 0x7bc309432d856a 0x1d141ff8a1b83d6))))) (q (q (q (q (w 0x16b475a474592de 0x9c4dd4a298b62 0x260633c89809487 0x202e269871f1015) (w 0x7bc0f5801305fd 0x202e3af880a948b 0x2102523c5a512e5 0x5c4424a678ca6)) (q (w 0x106a538c013001a 0x202a20dc47d07da 0x16c422e480b8e82 0x19e42f94a738b5a) (w 0x29ee0f781e90e3a 0x3bb44b380a51129 0x3400b86250c42 0x29f62fb81e90026))) (q (q (w 0x139a073c0e71389 0x19145cb49c5899a 0x1172542c1ef03d2 0x7642d3859f189e) (w 0x23064608a709533 0x2a7e0f781e917bd 0x254255cc3eb0a01 0x262455dc95d0632)) (q (w 0x202c4244ad78f3a 0x36a456789549093 0x7a40f680df01e2 0x1c844aa4acf828e) (w 0x2d7a567c0f1159e 0x1c4c5b38aa5181a 0x21144b64ae183ea 0x28940138eb8908b)))) (q (q (q (w 0x5c00680131576 0x225c56b8a469577 0x4c00b800d1576 0x1b645c085d69577) (w 0x38c07787b095af 0x2bbe29c84f095d7 0x1e7a57bc72709e1 0x16947364af98362)) (q (w 0x2aec22c844d08a6 0x2c0e3cd888a95f7 0x50468f87550a19 0xe0473b85b30d5a) (w 0xc6418282cb04a6 0x1abc37f87410622 0x32cc1da83b3076e 0x2aec226845908a6))) (q (q (w 0x2c0a356c1470e82 0x2c0a356c6ad0ebe 0x379a356c6ad0e2e 0x169471d86ad0636) (w 0x113422c84531966 0x2bec51246ad9576 0x262c65946ad8d5a 0x222c3cb898b919a)) (q (w 0x114c3568cf1004e 0x1ab655d8459089a 0x2a5257dc71b09e1 0x2a52581c08f0e1a) (w 0x3c45264b21804e 0x3102593c9011392 0x39d43094b2b8982 0x297a59dc62f0b9a)))))))) (q (q (q (q (q (q (w 0xefc51f4b3f8f2e 0x2c2e2dc85511616 0xa125a8c0e10f51 0x1ab2142c60110f2) (w 0x6443cccbf001e 0x167c5adc4b11bde 0x2d8e2ac88770b8a 0x145c26488451555)) (q (w 0x1eb61a787ac908b 0x2c5c55289a709c5 0x1cc435844e38e22 0x2fa358c06b00ce) (w 0x54a05fc0c9090e 0x121e0958bab1012 0x54a4d3c67b0bd5 0x2dae033820d1c5a))) (q (q (w 0x378a061c51d0185 0x1c8c66f4b7386f2 0x2e0629b8e0296ef 0xb52393c7271a45) (w 0x1c9a5c2c0e9069e 0x1734502472789ae 0x1b744234a058e32 0x1b543d046d78dae)) (q (w 0x1b5e29786d70f5a 0x1e862a3864f1bc1 0x25a2423c71717a1 0x157e2e687370abe) (w 0x25a601c80d30765 0x207a550caa10409 0x191c363481f8d06 0x4dc2864b938cf6)))) (q (q (q (w 0x10041fc800e972b 0x39ac448850087f3 0x13ca200c12b155a 0xa5405c489187b6) (w 0x300c268809e8173 0xa4c12b409f857a 0xaf65fb89b0852b 0x8241f48b7f05f1)) (q (w 0x4422ffc6010bfe 0x12d475a46018012 0x1b942754b7f8956 0x9bc14a4b9d9b9a) (w 0xa5619986c70d8a 0xbaa5d8cbf71391 0xe92175c73718b6 0x1c6c0f24bb39886))) (q (q (w 0x2f0e321875683cb 0x310c1b2869f17dd 0x2f7e2598d5297a3 0x1cb44e587030ea1) (w 0x1bfa5fbc9bb1486 0x39a2069c0d30af2 0x300e78c85798cf6 0x2e2602c79d1379)) (q (w 0x19c3d540b98926 0x7fc1b1449380d6 0x3674030840a981b 0x12462488c8b1827) (w 0x20e2024c0491a75 0x1e744e34c1598ea 0x30ae652848e9837 0x1f403a4c2d8e82))))) (q (q (q (q (w 0x30142d28a4280eb 0x26c2602c2bd1392 0x19fc25986531a7a 0x28a44c78c05138e) (w 0x194c6fa4c059486 0xabc7224c37897e 0x314e5218eb09883 0x316e2e686351cb9)) (q (w 0x1712521ca431d6d 0x13f46294c6d9c66 0x1dc1fe82e298a7 0x135c07f84f885c7) (w 0x1f2263cc72307aa 0x76c40847c9855e 0x180600886009023 0x65a63fc1bb1be1))) (q (q (w 0x312640c09906ca 0x310c5f940ab8156 0x306a152c29d054a 0x1b417a4bf3806e) (w 0x322629a8d049837 0x232e2e686351195 0xefc33787b51889 0x2d42337caa5162e)) (q (w 0x11ec23447b581da 0xccc1328f0c88d3 0xd3c0da839684cb 0x29745d8890101d2) (w 0x11ee46b8a951252 0x54250fca1f08ed 0x3a448d48bb9176 0x238a5a8c9bb11e6)))) (q (q (q (w 0x17dc0be4c8f8aa2 0xf2601283c882fb 0x324e3a384031d09 0xbe2653c38d0af9) (w 0x1d1c10e8c4b0526 0xbe41998ca68527 0x1c9415f85cd0e8e 0x135c37a824d002e)) (q (w 0x6206cc0d909b6 0x11c41f0868f07b2 0xd6c17085f10bda 0x1c942e687470afa) (w 0x135c37a824d0016 0x362170c4dd09b6 0x1bfa06cc2e105ee 0x173415f80d917ca))) (q (q (w 0x94c00b87250e8e 0x1d9400c40d9849a 0x3545d186ff1b7e 0x11c413782e50202) (w 0x95c10085f10bda 0xafc2e68747043a 0x94e06c80170e4a 0xb8617c878f0dfd)) (q (w 0x1c9415f80cf01aa 0x1d1c2e682530c22 0x17b413782e484a7 0x95a17bc7250402) (w 0x36412982f71706 0x36615f85cd002e 0xce2129c799133d 0x1154172825709be)))))) (q (q (q (q (q (w 0x17b42058ba30cfa 0x1c94004820318aa 0x2aec4c089848667 0xd6c12b433983d2) (w 0xf7417b82e50d1e 0xccc2f885ed1746 0x8841d9820318aa 0x18443078c4b03d6)) (q (w 0x1c9415f85cd0e8e 0x2ea441d433381b2 0x1d7c354838d01b6 0xafc2e68e211a02) (w 0xf8206dc3330e4a 0x17b41018ce11926 0x137c227868f174e 0x17343a38be50dfe))) (q (q (w 0x36c06c8725057e 0xec206dc3330d36 0x17c401d8ba31926 0xafc2e6820105ee) (w 0x210222ac0d90e4a 0x115406d44dd92be 0xecc62a840a81b7 0x1aac149891500be)) (q (w 0xafc2e680db043a 0x95206dc33301b2 0x17dc2e880db1576 0x26145428a4481b7) (w 0x1c946b442939576 0x3c644d380148667 0xbe419f86ff09aa 0xafc306840b00be)))) (q (q (q (w 0x31ac19982570e4a 0x1d1c06d82930b9a 0x307c1d8433f8d3a 0x3774420457d8be2) (w 0x184c110857d0406 0x173439280d9067e 0xcfe3a380db0526 0x8841d982030af9)) (q (w 0x1c942e686110c1e 0x1d1c06d829301b2 0x1aae35688948c1b 0x20ee392857d0406) (w 0x80417b84ef0be1 0xbe43c7838d0dfe 0x20ec110891500be 0x36439282bf0b9a))) (q (q (w 0x18343a380db0526 0x324c62a84dc8403 0xa4c3068201067e 0x3642e6874701b6) (w 0x15f40fe8c0e81b7 0x80639285cd01b2 0x80400682fd1081 0x101c742420181b2)) (q (w 0x1a7434742938e8e 0xb942f6800f06b6 0xec401d8ce107ba 0x17c201dc7250b9a) (w 0x95c5cd803b181e 0x183c50d821d08aa 0xafc3a386131bba 0xa4c10080d90e4a))))) (q (q (q (w 0x1a3a01dc5cd01b6 0x1bfc10e89390efe 0x3c5cd84d904ae 0x17b45d183dd05ca) (w 0x11541d982030be2 0x36439282bf0e8e 0xffc2e682930402 0x36606d803b080a)) (q (w 0x340f48a9f1bc9 0x80401d83ff01b2 0x1c942e680db0526 0x36655d89848077) (w 0x264a06dc4d91779 0xec31a820185f6 0x176c29b8a2c8077 0x30ea10ecc7314ba))) (q (q (w 0x1d1c09e42938ece 0x27fc72f89fc827b 0x3c2c1348788857f 0x1e4c30b840709be) (w 0x340417c838d1196 0x88401d85cd0e8e 0xbde342875f0e3a 0x54342875f1b81)) (q (w 0xd42df847685fb 0x15a43918f190be6 0xec09c813f0ace 0x18cc61c8ddd002a) (w 0x8842e687470c26 0x67f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1491011),(2,11438305440071300866067),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,2072663),(26,98967322140813),(27,9335160519309470965922),(29,127008962437301),(30,1085494517682479280),(36,7261870196598804012867087038300167),(37,66527433515093),(44,6494006103054195196039),(46,9076770979996205637767),(48,132506655170695),(57,5030552625516973389041000359534712),(58,7785431311701242953865),(61,7969952822025367494789),(64,315820256148460409418912161107197832716433),(68,900812294652559497),(69,954862087519273109),(71,16979255381),(73,262474421489161483201370275844),(74,9887945740058032709636),(79,302093037177397444332585533459),(81,108313439240333),(82,1085493418036633764),(83,67707889638215354966122592),(85,62870636594538024132509831),(90,76473561187228334475976872),(92,131402243891334),(95,7637744768020833730696),(97,84628386433217747979804692),(102,130869245464505973024653331),(104,8301904127413720400020),(105,74357940935341590908674195),(108,1966243),(109,76473634987712128990503090),(114,6641530511650326749316),(115,14647097636781151133702),(121,9003042549397011898521),(124,299612924825390815511191134239),(130,123708884222085),(132,1031441426146566297),(134,1031441426146336916),(135,8449568166842304110745),(137,616563963369094323334083297414),(139,8892371087755358773410),(143,35666558697419294980079635),(148,12618036865563302764551),(150,129660504112334830194294803),(151,14647106643980540108804),(157,972895730301067411),(158,8523251546600273862791),(171,15101165701),(172,626466878925328667387899576472),(173,299617156656059775174077489172),(179,1270082716897075218),(181,1139537712271302818),(183,1080990367829459049),(184,16980517093),(185,41543364945224170678500901443360702644),(189,9150485859658302169097),(190,59485224696296771090072243376925253698),(191,9335151512112766394530),(195,9335178535360133603501),(196,113945058924322584747499545),(200,1139529467276435661),(210,139104194404535),(211,13909241396177664401433),(222,119860593524904),(225,1013415480079400988),(226,9335151512110216102050),(227,75264155684704446714396840),(228,136904768790744),(230,58336611337101117405700117),(231,62871706577752443885592712),(235,2454463749140420897131271312162838),(238,1085491218744877209),(239,138554573168781),(240,1139543210634780829),(241,123708884222115),(242,1121531563320451273),(243,13691510880),(251,7221260810945623479514783197593604),(252,1315106069726666756),(256,12282405032),(258,810742502202318980),(259,1080990367828877417),(263,1324087980348203014),(264,1324114369768120326),(270,9150548940841558941721),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(289,711652309847171095),(290,1085491218744606873),(291,1806001728584532012),(295,74357830281905342344781986),(297,123156577624185),(298,89617714692196),(299,102266259734690),(303,107598678058756990325727277),(306,105016045478050),(307,15089733919008555704326),(308,851279296895164548),(309,604186074354943536044874989709),(315,108203214755541699464142895),(316,131954348261428),(320,11437512780695877312527),(322,19608344260406572436133050232445648910),(324,217895582757038166813528195080),(328,864796144030818462),(329,75868618594502413506625698),(330,72846340857885347546529954),(332,1080990369707925609),(336,1085495618804056136),(338,477898356109140476696028389516),(347,65894242622850078675615876),(350,16711581748),(351,138555110064320),(353,315820422545321557051095735418349363150980),(357,837769598330101906),(359,9298280536465590452321),(360,76473413554704755757129876),(362,1387141674136010772),(363,1139548158973976733),(366,139104396026044),(367,217903743080116549054550425620),(368,4990076949479138786017123503489174),(369,69218862422775455957721223),(372,1396149973036613654),(373,9187550532977523408993),(376,10367592619970448998420),(378,2109588500407897883215809248149512),(379,2821358726574732226792052476675020132428341380),(382,1139536614437535879),(383,609136625549358436973267959942),(393,960734561463297070718536327172),(405,13691781279),(406,287228385538451353318900047892),(408,15385107004170954899476),(409,8892375604550803300525),(411,12618104419557713567763),(412,139103724937379),(413,26599578134316076675416086),(415,39216911679315894243218181664254648455),(424,37480611392548597035008028),(425,869298644079460514),(428,6678505075586893078685),(430,136904231624800),(433,8449626716386238996644),(435,139104060186797),(437,864795044452089884),(438,9335160520961959665826),(439,299617156656046268773577433113),(440,2393581855892155343008282978861081),(441,2039989),(445,299616552193149982703366889494),(446,9224241334949502181530),(447,869299742987010207),(451,108203214782563847118823494),(454,105015642783906),(455,108203030288100962167349295),(456,13208413752811003355174),(458,136905372229734),(459,217903743264651543786056499220),(461,11437841561061196996633),(465,139104597450957),(467,80273342496835),(468,1031448024424554697),(469,8855337975369738035254),(470,32039670540121858879045636),(471,125908511531209),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(477,15101165760),(478,9003056068993060839629),(481,124825465155385087263957014),(484,11953868503918762827785),(485,11953940561512800755716),(486,11953940565911115702276),(491,7969952820925856006277),(492,9076883578784056991945),(495,1008912430745255960),(496,954875284611965060),(497,1026932878649892996),(498,1026937276696404100),(499,1026937276964839556),(508,8043748802220925706402),(512,8377244302933689243457911232323609),(516,1013428677374386329),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(521,72845750530553640209686664),(522,9187564039925497331784),(523,123709689528488),(524,70126220951326327857029282),(525,59489605733910268203474826212166672452),(527,812120101569158100485778120709),(534,9335151503865019850935),(535,1035953271506673769),(536,9335137972723360481437),(537,2454463750953809554464283209965588),(538,1026930679089143913),(547,1031441426146336915),(548,15053020595190753755202),(550,923326993851793540),(552,28317776302989068642130713966038496449290116964356),(553,932334193106534532),(555,93096623284287825932337172),(556,986377388634980484),(557,126034243319974085320417305),(558,119860593524899),(561,136352394838070),(563,881448370657337264750505599044),(564,7261949424761318277199185171849295),(572,113263389245599),(573,343045836265088858007181201256540378169366),(574,108203214755541699263078479),(579,19275591006346104256433455683904675848),(581,40878608940755437874414784485063458949),(582,65894242622850079749456006),(583,139104731390142),(584,596751784067862052420201553972),(585,14647043593583743614985),(606,16711680054),(610,8375677594009993519254),(623,981902380739747986),(625,8458022326779689468425633375223844),(626,12544200349672429617172),(629,136905372786914),(633,118761551593620),(635,1067478469435760787),(637,8375646055617254277252),(639,609138438975003871658447847592),(640,1540279456911376406),(643,26599578080260235085398036),(648,123706333732894),(658,102762421346446116274118676),(686,756690509506453525),(687,1121527164670107877),(694,8892393620597372199077),(696,16980418748),(698,8523364151435908554902),(700,9003096602489420095684),(704,15033172022),(707,604186074354943536044875063464),(708,981897982156128310),(712,1008912430745255990),(715,4949482416688209125642530136064153),(731,93091900341310668878880793),(741,1022440824767094985),(743,15436906723),(745,6896306497859711949325325142630420),(749,900803496478711895),(750,11363649242107862032389),(754,8560262142083443753095),(756,7647037933447683229717161161687065),(759,1062977070777794724),(762,30225580658762184805892100),(766,1013427028106944665),(767,3992168264279548820512984028208289951511273570),(768,810733705035423879),(769,16711942240),(772,73753035317191154129739940),(773,84629271876933286239608852),(778,1071984270166769830),(811,20106967047813607907163977044795269142),(814,13134604256868827963460),(815,1085487370991116421),(818,32040297616812779986280454),(819,1139528917520556180),(820,8560262142083443769477),(821,1031443076219117701),(823,69288544868725441439903952752473612308),(827,13429788193594314162220),(838,12618104419557713322003),(839,1135039063399170220),(840,1135037413527748780),(842,4422043195277604745055464609431692),(843,3210116305032505925652),(844,1648379043718479918),(851,136904701681871),(853,131951194325124),(854,80273342496881),(856,68623504908040331697814292930874253321),(857,131956496498800),(860,15033639008),(862,9076883579881353781410),(868,1013427028039835801),(869,272378244514564321168350298134),(871,9335174031760842072232),(872,2454463750953809558968432324673544),(873,84628054391811227068342280),(875,37783396461458491978260505),(879,126035018231867610875183154),(888,136904701550793),(915,972894630655205523),(916,1085495067438293168),(926,609138438975003871660595593416),(930,1044962120633180246),(935,1026930677142986857),(937,876598),(942,292172589650920817312087097366),(950,72845344589573134576918664),(952,6896781871368011104488712401494036),(953,136350113136736),(955,1393954483208468545276599381456186535232176150),(961,102763306898245296610058265),(963,16980476092),(965,12618009843414641926169),(975,84628386424209449414762518),(976,1139547611097391305),(978,1751936540138848260),(979,16913473660),(980,1769950938648330244),(981,1787965337157812228),(982,37782178872765186451062813),(983,126033542186047456325828627),(984,1823994134176776196),(985,1842008532686258180),(986,14499438108649850052614),(987,126034796753829742013726740),(988,20106967047813607907172984244184227860),(989,3547445),(990,15237542059880044871702),(991,21763099804354644795244548),(992,3350793),(994,1139543212245418153),(995,1751958533056086060),(996,8892402629996791210129),(997,326706633393354231172634025502656136912928),(1000,17281931556834972879116832989650231304),(1001,3514649),(1002,3547417),(1004,2454389457624683023001919437324308),(1005,2793757),(1006,3514653),(1007,3547421),(1008,3383583),(1009,9335065929974206136480),(1010,3547423),(1012,117660697682006),(1013,1319612968828518444),(1014,37782842856461103320588318),(1016,139105000005820),(1018,3252519),(1019,9335178533709389004886),(1020,2150173130585465956269840052797468),(1021,117660696887350),(1022,1783483730447679532),(1023,14942340130748496445506),(1024,1819512527466643500),(1025,20106926453279002740210435171318734873),(1026,131957302001805),(1028,2531609),(1029,139102651064483),(1032,68009752068145200797679752),(1033,864777999537676313),(1035,981897982156275784),(1037,3547447),(1038,309514329408786528776199782420),(1039,8892375591354986004653),(1040,74356280566225577106915463),(1041,1139537713613512866),(1042,8892371098750474723463),(1043,139104395731117),(1044,40047658884367738124248332023035863209),(1045,16980295848),(1046,3285317),(1049,2793801),(1050,3481929),(1051,3514697),(1052,76473450452703651844030626),(1054,36573843357952170841579545),(1055,80273342496875),(1058,26297272838395678129823769),(1059,139104663568484),(1060,16980287651),(1061,139103321989303),(1063,4464526444837889818644),(1066,819741999438700567),(1071,1026900988382969956),(1073,17614360195764928077432756408097587204),(1074,3514721),(1075,900800198816596040),(1077,954843394345042004),(1078,126034796825896133352792132),(1079,1032474637598514425730978979908),(1080,3481957),(1082,3383655),(1083,123709555335328),(1084,8855419053362740609158),(1085,3481959),(1088,307042983687519092713074475052),(1090,105562915258500),(1091,881448370804924730888380129353),(1093,1134987379439861884),(1094,9335137999113719414870),(1096,1031443076219510932),(1097,8560226109437797523465),(1099,963850593599782998),(1102,762659319474357768217977626628),(1103,3088743),(1106,819735405523927094),(1107,1035908187637710950),(1108,684627416702812184),(1109,1008886589873487968),(1110,123708749807668),(1111,657604719426961424),(1112,3416445),(1113,9335115451425279418518),(1114,139102583586901),(1116,13208413748962578186278),(1117,693306874489548260895185092628),(1119,12953509940),(1120,1335320),(1121,711654512695975969),(1122,31133086873891925379137543),(1125,1139537714687090857),(1126,1117012568181407864),(1130,131952670613601),(1134,139102583947432),(1135,1085473625686139025),(1141,70126147096801536703266948),(1142,8892362091551219982469),(1147,9335034403677772824780),(1149,9150296695277598482455),(1150,886468435123296014099766763527),(1154,3833744357795125671474574559223830),(1155,8486529193585601749044),(1161,8892344063958235553945),(1163,13909376490421583519782),(1169,116560313131125),(1170,108203214755541699262930991),(1174,2454463750953809545457633442578452),(1178,113643491687329514818019353),(1181,711649014467035166),(1186,10330573015638421454853),(1191,1031448024021876937),(1193,31435871735624142365597703),(1195,9224493560170953719986),(1197,1117009262330716185),(1200,68009752068149049088393352),(1201,16980582588),(1202,4464598511229095051300),(1204,7342610376390283010182),(1206,103366404595866019574505497),(1208,9298244508218461790415),(1210,126033763704625420093005844),(1211,73752924587181618950193358),(1212,9150598490336890331256),(1214,74962293115141568198664312),(1215,626473529050466815860102471842),(1217,1117003217701371920),(1219,1022571721747150195846537592854),(1221,65894058146370255682830456),(1227,8892402627798036652237),(1242,15101165703),(1250,102762974726248130400124947),(1255,1648379043718479911),(1256,16980287661),(1264,67963718123630520544414784668303507460),(1269,9335178535360402325708),(1277,12618117929806705647641),(1281,1139529467276443844),(1282,1121523316177797284),(1283,31133049917325893372657672),(1284,299617156656059775173943246868),(1286,8892344063958369771673),(1288,963886881912594521),(1289,72846340952479632224264361),(1290,7895918115861831000198),(1291,1085491219751608480),(1292,8486403092793753395252),(1294,1085497268071956649),(1295,4949492320208892321053154259402920),(1296,74355837812836562566922390),(1298,1116972980930379896),(1300,118211191668788),(1304,1035953272043544681),(1307,36573216159650315363590169),(1313,963869284424884276),(1315,14429741152),(1316,16980402364),(1324,9335160518762198188206),(1331,8892380092751898787972),(1335,132506722295971),(1336,1573027),(1337,14430077091),(1338,1121530463137833161),(1341,1139543212245418147),(1342,923327541929648231),(1346,1085493418573504675),(1347,869283249305419806),(1349,15100870686),(1351,72846340934460285912662212),(1355,954873080286290009),(1356,8302007721202682192025),(1357,1139548161054646477),(1358,1008923978503233625),(1359,1099005867796832419),(1360,445709195115306919975552450692),(1361,106115691282594),(1362,3416421),(1363,26599578080260235085398024),(1364,3579060201952221798408),(1365,11363577188362450542617),(1366,3383639),(1367,17281749012675380203244990994883747848),(1368,3383607),(1369,2393542229418190921537392270819348),(1370,2393542236369772647757286555721750),(1371,12618036865563303231561),(1372,12617969311018599915542),(1373,1335409),(1374,1080989268317249641),(1375,65892360838755939798630540),(1376,35666521794923948306251796),(1377,292180448849484048306807160852),(1378,292180448849484048306807160840),(1379,292180146433521171515771633681),(1380,1540279456911220758),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,1139500321626857493),(1384,16980476117),(1385,287233222348656069942127542292),(1386,13872496536165005320245),(1387,881489779465779627476426317892),(1388,93091568025196665124397081),(1389,1253496),(1390,16980582636),(1391,8744567407048492089396),(1392,126034501659974902866935813),(1393,1134995625105686558),(1394,136347495694366),(1395,977386680309416008),(1396,977347095474798616),(1397,14942245541958624911366),(1398,16980541628),(1399,9003024536098215444676),(1400,9150233644883486449689),(1401,1116981226327769118),(1402,977373488384573524),(1403,972894631594852533),(1404,84628386424209449347653654),(1405,1121515068766961860),(1406,16980082869),(1407,16980123829),(1408,103669669072943054303297556),(1409,1116958686137999445),(1410,139104932921560),(1411,1121531562716569813),(1412,1121530463137759433),(1413,68010084204105320698134597),(1414,623994323909329222978881552548),(1415,2548021),(1416,76473782548131927001776290),(1417,15827837887833285271574),(1418,70126220951332925597876358),(1419,3416405),(1420,299610809352771440798987452436),(1421,128105990520932),(1422,11474406286437831090198),(1423,76473561187226685007274180),(1424,136347764326487),(1425,73753182891143743537709225),(1426,1253430),(1427,9150539922647188176917),(1428,9335137994716478775460),(1429,1085491219751510161),(1430,983064),(1431,1482776),(1432,9002984002601856114889),(1433,139104597409980),(1434,8486529217774857560160),(1435,1035937327917416615),(1436,869291495843684413),(1437,72846304058976641062584484),(1438,136352394838068),(1439,1135024761962635350),(1440,954869236693827668),(1441,972894631259349140),(1442,1085491219751575712),(1443,11363739315200122454036),(1444,139104663568468),(1445,1253428),(1446,139104663273524),(1447,262470492037476332793191841836),(1448,7896017197252722999317),(1449,7933005284632488460420),(1450,139104999874748),(1451,139104999710901),(1452,3088693),(1453,8855450585157538005193),(1454,42041541452770861791971978035911262340),(1455,11363649242107861958661),(1456,37480611392548597034950684),(1457,1121528263711727776),(1458,8560262140434176327816),(1459,3416373),(1460,139104395829436),(1461,19608202243916197087186761753984942087),(1462,2793781),(1463,217903139613466041255649902612),(1464,37480611401557445557133340),(1465,2068969206700267029874852973559812),(1466,7969952819276588228755),(1467,1031442526463623316),(1468,3514709),(1469,810736453881167924),(1470,963858841211764822),(1471,8892344073304956895284),(1472,113643491687322915667615769),(1473,1044962122512392367),(1474,11363757328497979400217),(1475,15237406969483745345558),(1476,16980287676),(1477,8892402627796627202245),(1478,16980476083),(1479,9335137996364538290345),(1480,703187724824897537175839735820),(1481,8892362082205639770281),(1482,74356907868128918665109651),(1483,8560320698775009566884),(1484,7822320290747717984280),(1486,136905372786904),(1487,9187586568371679437001),(1488,5829855722268025618455),(1490,9298240002412830990441),(1491,623995533130310267332200071364),(1493,11363716799950899028004),(1494,117661167575174),(1495,136904701681880),(1496,106114952658996),(1497,58337681351883070110957725),(1498,1139514621251829917),(1499,75566866777478066511241399),(1500,3514711),(1501,26599578080272881348296729),(1503,102762273731957281459183645),(1504,2039832),(1505,9187586568372283547864),(1506,16711491636),(1507,136903560536150),(1508,1026930679088848965),(1509,16711598134),(1510,1121531562716602584),(1511,16711860310),(1512,41875570502413332156125882329723060381),(1513,869299193499615293),(1514,841837009926003066741935742996),(1515,138554572800097),(1516,846763051944345621),(1517,1085498367650955437),(1518,131952670646369),(1519,8892375604549394178224),(1520,136904768676053),(1521,1130526666135290014),(1522,138000387637410),(1523,76171219038349435975893196),(1524,56494340006368608151984496294695583748),(1525,810733700538114069),(1526,113944653095951862283403284),(1527,76171219038349435975631020),(1528,1040433780048076967),(1529,5132058754560845500756626324070452),(1530,11363577185613537116185),(1531,113646923060953150470684724),(1532,6937351642939786918200585111257110),(1533,138555176591484),(1534,11363577184513824161817),(1535,17281748995341499459303909360840900616),(1536,756683907134595081),(1537,604187585475324561788092661965),(1538,139101711269940),(1539,136354542321694),(1540,26297272838392927807021076),(1541,217903744076384856869003640854),(1542,8449626716386238996613),(1544,2352987321590326626475598363672596),(1545,8892371100950370828488),(1546,76473450452703651843915938),(1547,977391632943874132),(1548,41875631369449486008200261808541991044),(1549,2109588500407897883215809248149521),(1550,139104731644094),(1552,103367511405016790554009622),(1553,84628054238689389224984581),(1554,1121515617717125216),(1555,1085498367650930864),(1556,117659019157587),(1557,9335160512713340756130),(1558,9335083943823094063266),(1559,14429978720),(1560,963859941059395735),(1561,9150490364358582894712),(1562,812122821762932697843678453768),(1563,1085498365570261137),(1564,1121523316177813670),(1566,8458210500013480715471594657038391),(1567,292188911514715843286486138900),(1568,8892199942722308776081),(1569,869298643609600157),(1570,102762421305909871135760404),(1571,1121531562515243209),(1572,1013423179547475992),(1574,108205022599515166275854434),(1575,1013428677173125280),(1576,8892362091551220162729),(1577,810714459890442292),(1578,8560320698774204096645),(1579,1134993975636926494),(1580,1139548160853319868),(1581,1040457422433755271),(1582,1071983718196297894),(1583,1032478869355378396349382189109),(1584,11363739317949035880468),(1585,8892402626148500578480),(1586,124809201172684),(1587,134706147893431),(1588,869298093987987615),(1590,1013428676904353927),(1591,9076883582630132850850),(1592,106114214813750),(1593,1117002664724062233),(1594,1139516821281816738),(1595,139105000005837),(1596,1031441426146369683),(1597,9261364533069014925476),(1598,9298185943824139460677),(1599,84628386437731242943365137),(1600,7121222423158889545873),(1601,138553766912117),(1602,125356406153333),(1603,5132068673496845808522334888960210),(1604,20106967047813608239245915414006587417),(1605,8412616116501197168692),(1606,72846304058972241673920674),(1607,1013429227465539608),(1608,1085494519158726825),(1610,103367511418528140332621849),(1611,227807566732794247322431307796),(1612,227807566732794247322431291400),(1613,3456759802610970293228846808983953707041439748),(1614,136354543009912),(1615,11437512784544503373843),(1616,102762974748767778006278212),(1617,257522057164172478927826354196),(1618,1139536612759691426),(1620,1117010918913966200),(1621,9335169512215812751480),(1622,19275672138467954986321925487148081172),(1623,113944505517487427246546969),(1625,119860593524928),(1626,1013427028107010208),(1627,93696104730988573316341785),(1629,869298093987192865),(1631,1080983771162443888),(1632,139101979844796),(1633,869298093987979421),(1634,25390246441303524251942918),(1637,14429978654),(1638,12618036865012607426579),(1639,465525886210939919018184838516080050905092),(1640,2454463750953809558968432324689928),(1641,138552894521374),(1642,1085495069048963248),(1643,107598678076773038438522948),(1644,2353014557480190524965911041089556),(1646,1085494518957662409),(1648,108312969494662),(1649,136354877857879),(1650,1026940575633997924),(1652,138551350992993),(1653,93696104699460626340372505),(1654,1126035162276544687),(1655,84629271876933285769805832),(1656,981902380337037398),(1657,108202919607636519910301769),(1658,102762974726249779869425732),(1659,8892199942722308792465),(1660,596757225045675537248810188957),(1662,31058303734152935885262387139378409663627901583364),(1663,9150670547930928717944),(1667,103366958002694580072947734),(1669,2941239),(1670,136903627808916),(1671,1085491219550249120),(1672,15827450544176243048456),(1673,1085473625552068770),(1674,9335137974922920763554),(1675,15348127969073642995744),(1676,76171219011325635698483372),(1677,968391031363379333),(1678,574473094970082794893887996036),(1679,609136625549358428175966994566),(1680,9076770979996205965462),(1683,7564011834922329342097),(1684,1126035162947633327),(1685,139104395894989),(1686,93696104730988573517668377),(1687,136905574121688),(1689,7895918079571503816727),(1690,107599010100150317097787465),(1691,1117002665260949529),(1694,8892393620597372362921),(1695,102762421323925919113617413),(1696,5940243451634992226324),(1697,1121527164670107874),(1698,126458200121478),(1699,9187451443338951557268),(1700,131952670646393),(1701,1139541559890772130),(1702,139105000104165),(1703,557138307346917708243730112532),(1704,1085494516742758562),(1706,138549740380257),(1707,1080989266169765993),(1708,136350717157473),(1709,126457260597382),(1710,12618117929806705647647),(1711,1035937876733272169),(1712,131954348261430),(1713,1080990365681393769),(1715,138549740314721),(1717,1080973873006977129),(1719,1121526065091354820),(1720,9076770979996407218326),(1721,12618036865563303256086),(1722,1121515618656649288),(1723,12618036865563303157782),(1724,139104597057693),(1726,307042983687519092713074475045),(1727,9335151512108940935325),(1728,8892375592454497632431),(1729,1098997070630109253),(1730,981901280825409620),(1731,138549740380273),(1732,138554572218465),(1733,8892393620598513279152),(1734,1135043453593198689),(1736,1135043461646319713),(1737,139102516682909),(1739,1121515068766961797),(1740,591805464962424588981524570308),(1741,3579051193653321211926),(1742,132506655170758),(1743,84628054238688839737745430),(1744,1085495069048881318),(1745,8892375605649107067049),(1747,1035953269896061033),(1749,137455128600766),(1751,15200662117170553880664),(1752,12655011434998635757656),(1753,1121530463204991192),(1754,972894630990553221),(1755,12544222866020157857817),(1756,1031448024021803156),(1758,4888645092304779284478619689754820),(1759,1044962122311262409),(1761,8892402629995650343087),(1763,93091568137790504300855325),(1764,1098997070629601427),(1765,1044962120431952038),(1766,1121530463808970968),(1767,1067452079008948356),(1768,117659958976631),(1769,139104060186781),(1771,136353804632183),(1772,132506655170726),(1774,1040457421293019305),(1775,1080994217999245484),(1777,30830043577577798159613956),(1779,981897982155882520),(1780,1121523315305422983),(1781,1117024657372807265),(1783,1013429776953188487),(1787,11363757332347545362452),(1789,1139528917520589001),(1791,72846340893922941463986312),(1792,9003051565391419875492),(1793,13872496543862660726837),(1795,15237406969484215246873),(1797,1013427577728630870),(1799,64685132277219876347232328),(1800,1130537661184376980),(1801,2454463750953809558968432324689940),(1802,1121528812796551337),(1803,4949492321115697447297210518143173),(1804,136904768659657),(1806,124808865546388),(1807,1130507972356915350),(1809,8486529194685113376822),(1811,8855464099249048592480),(1812,139104396042430),(1813,1013429776953188485),(1814,10367601624420723245078),(1815,1071983720276615337),(1816,76171219011327288455594156),(1818,136902151045174),(1819,1031441426750709908),(1820,574474002033391393988452622470),(1821,1008926177124515936),(1822,8892344070555641061533),(1824,262470492037476332790507159556),(1828,11474419814281224454232),(1829,93698872323617310477033496),(1831,954873083440341017),(1832,1117009261793714201),(1833,7822122094977765023765),(1834,1067448230181314708),(1836,12618104419007823290390),(1841,11437373172956055117849),(1843,137454927274174),(1847,84628054247696588882518036),(1848,84628054139606348930883592),(1849,84628054382816122173046792),(1851,137455665529022),(1853,604186074354943536044875022504),(1854,1032478869355459468289835941907),(1857,841827035254919523731119710245),(1859,12953493667),(1860,1085494517279801510),(1862,855784546461073558),(1863,1139514621787815964),(1866,824256599887757462),(1867,9335137994714801275044),(1871,623995533130305763731096281284),(1874,1135026966690889852),(1875,1035947774888738918),(1876,1134990677102043160),(1877,1026930677478531177),(1878,1080947481842229272),(1879,1135030259520774240),(1882,981897982156111924),(1885,1085493417432424617),(1886,136902150914072),(1888,123708884222120),(1889,107598678058758090038738980),(1890,8855247886883912065045),(1891,810733705034899477),(1893,1117015861279785073),(1894,138550613057660),(1895,1040457421158785193),(1896,53199193144132843315757192),(1897,1085469776657326242),(1898,954878033323925636),(1899,84628054391823321830498329),(1902,1499289),(1903,100617394921524),(1904,9335137996366081958050),(1905,11364045576467592421401),(1908,8486529178192438960152),(1909,106114214813720),(1910,1035953269560516713),(1913,106389051208817216156074001),(1915,9335151511562809467084),(1919,1139544861647052962),(1920,8560320698775210991749),(1923,9076653868810755031091),(1924,1040457422299799716),(1927,626473529124141192270933729400),(1928,14905446626656480772125),(1929,74961259836229473207877752),(1932,1031444175731146949),(1933,3247018810274784419847),(1935,9335137981519453503645),(1940,139102114029751),(1942,131954348597360),(1944,1139531116745236676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22403185ab016d 0x29a2031c477096e 0x2a52044cd891d5e 0x18c0448a911d96) (w 0x1aa430986331872 0xd411087470c2e 0xec39185cd0be6 0xc0c15f40639bba)) (q (w 0x5478c80630113 0xbf419f82211872 0x16942b540638d56 0x18cc15f83030ace) (w 0x30e42e687470c26 0xbf403186ab0442 0x1cb428140638d56 0x1f5455688bb16a2))) (q (q (w 0x296a05bc8a31132 0x380c396833f967e 0x323c23d80b717ee 0x13b42e08abf0182) (w 0x15c191856909be 0x46409c813f00a2 0x4f45db82f9098e 0x95c1c68293058a)) (q (w 0x178c0ef868908da 0x186431986a900c6 0x184c6ee8c390c2e 0x88401d85cd0e8e) (w 0x1aac17e850f002a 0x3c642f5405781b2 0x95c2b3868900c7 0xb1418286070d52)))) (q (q (q (w 0x387c17c87950dd2 0x2de2e68747070a 0x7ec060ca2104ad 0x1d1c31a8e011706) (w 0x1c8c78c83230273 0x17c05b803b0ace 0x88400a84070806 0xd6e26487ac827f)) (q (w 0x292c549892714b6 0x3b1c6148b6e87bb 0xee40f889b113de 0x17ac2f6826b157e) (w 0x16ac12b86890b82 0x2e0c17082b3058a 0x18c46a184df022a 0x4fc38c854f0612))) (q (q (w 0xec2e68747016e 0x36428780150442 0x15c02f8403080e 0x373c6b740b78d56) (w 0x158c1848f19140a 0x101c01d80b70ad2 0x2de35580570806 0x1aac17e85570111)) (q (w 0x387c3ca4089816e 0x9ae6b589aa827f 0x26ac4ce804b1335 0x101c04482fd84d6) (w 0x15c05b830b0806 0x15e05b83070d56 0x26e44e4804b1375 0x18e39180628113))))) (q (q (q (q (w 0x101c185840305f9 0x1a242e68063060e 0x2e0c06086ab002a 0x17c11080d90e8e) (w 0xd423b40b78d56 0x17c3a3813e806b 0x1aac05b86070442 0x36417b82be816f)) (q (w 0x1aac02f83030616 0x1aac00a80b705e6 0xec5d78322816f 0x287a060c0b700ae) (w 0x4fe23a847308de 0x161c179c6071ccd 0x12c59f42f78b9a 0xbf650887cb07ba))) (q (q (w 0x29742648e5116dd 0x293451d8b271202 0x6643cb8ae2860f 0x28440d482fd07ba) (w 0xe9418386951b12 0x181c2f681f104d2 0xacc08a85cd1cce 0x100c1358089058a)) (q (w 0x387c17b8407060a 0x1ba406c8eff0076 0x1d1c110838505f2 0x287c1dc86ab00be) (w 0x173401d86e9027e 0x387c67682570d12 0x8841c282f9058a 0x364355805f0e8e)))) (q (q (q (w 0x456078899a8113 0x22476a82f30bd5 0xb1467682570d12 0xe1470f82f90dd2) (w 0x3642e687470182 0x1aac02f80150442 0x1bf42784089816e 0xc8c3448d6e8183)) (q (w 0x30417c8385071a 0x1d1c04487231e32 0x5411080d90076 0x2dc355805f00ae) (w 0x1c8c78c813880af 0x17b40fd84188113 0x4e41708471058a 0x38bc31a85cd0e8e))) (q (q (w 0x2dc38e82be816f 0xc24180808909be 0x364203805f00ae 0x15e35580150442) (w 0x22607e810708a5 0xec435586390879 0x12cc22040b78766 0x10c5fc40c1879e)) (q (w 0x228c40d8735008a 0xd9a022c899155a 0x1d9c20c40fd8d16 0x18c42af41078de6) (w 0x230429a8a468273 0x29bc31d8950827f 0x2612134c97b0443 0x2552110cabb0442)))))) (q (q (q (q (q (w 0x206c159cacb1d0e 0xb8631287511146 0x1c1c397822112f6 0x48c15942218246) (w 0x24d453e8a728567 0x25ec1598ab11132 0x2304110886719ba 0x3400b83750e0e)) (q (w 0xe2c49781ef0026 0x25643978abb130a 0xaca110c13f070a 0x2a14179ceed1c92) (w 0x2aec4c281ef19ba 0x202c4c687030e5e 0x48c39782e085ef 0x259c381826905c3))) (q (q (w 0x261440582f7131a 0xfa465742699576 0x1a6c31586170ea2 0xb844bd82550e7e) (w 0x2aec4c281ef03d6 0x9c4c687030e5e 0x261431c8a6e83df 0x2a1417982e19576)) (q (w 0x263438181ef10ce 0x5c134896f004e 0x2aec4c28013001a 0xdd45a088c10e5e) (w 0x2a8c4ac838b125e 0x2c7415941ef870a 0x8844b781331182 0xe2c497837503de)))) (q (q (q (w 0xe1455189590e5e 0x25cc54c88a883df 0x147c28d852310ce 0x7bc287813f12de) (w 0x2a8c00b800d0026 0x18ac3128254827f 0x273c1c341ef9576 0xbba110c72b1172)) (q (w 0x36212ac2ed0422 0x29ec06c4269872a 0xbce54280d88567 0x29c217bc7071605) (w 0x1c5c6e642fd9dd6 0x2561308094860f 0x872130c1e912d1 0x1c6c5cf421d828e))) (q (q (w 0xc8e39a83368617 0x2cc2079c72301e5 0x1c645e143378a9a 0xe562a78afa86cf) (w 0x2c2a1eec64517bd 0x136c5ca44198a8a 0x11ce38c86ce88ab 0x93a23dc711110d)) (q (w 0x1c1c49a424f8e86 0x1376375897e89b3 0x31fa14ac2650529 0x1bcc14944ef8a66) (w 0x146e2978e728527 0x138a234c73108d1 0x1cd404f44e3877e 0xa960e882a4813f))))) (q (q (q (q (w 0x75a219c72d0865 0x1cc41b841d78e66 0x1516384865686e3 0x165a16fc12b05bd) (w 0x148455745578e46 0x158e383892c8abf 0xb0a024c7330091 0x49c5b542c383da)) (q (w 0x15f63a485fe8ad3 0x161e51e86251505 0x165e541861d14f1 0x17ba2e0c4bb19a9) (w 0x63c0ef85c5084a 0x186404780d71542 0x358c20186ab1aae 0x10ac2e240d78096))) (q (q (w 0x1aac07d80d702ba 0x358c0ec855b0806 0x264415a87ad1216 0x23c4d684c90606) (w 0xc5c0258515131e 0x18640088b1481af 0x12c6b18d570b9a 0x109463686aa884b)) (q (w 0xc0c0ec855b01ae 0x16ac0a240d7862e 0x2403e810302ba 0x1eb448580d70016) (w 0x26b41818991056a 0x23c27e8317131e 0x7642ad85150992 0x3ab4481407d861e)))) (q (q (q (w 0x198461e89de81af 0x31844e341458cc6 0x5763cb877913c6 0x7e413d83250fd5) (w 0x96c176802d05de 0x28dc15a8bf5163a 0x5744e589e70256 0x2c5c0a284e909ce)) (q (w 0xbdc047872d16ce 0x51628a84c90e96 0x214404789fb13cd 0x1e5c4fd89e283f3) (w 0x5120fcc85103f2 0x5744818ba50ba2 0x139c5b3808f0096 0x1d2c17b84c9162e))) (q (q (w 0xc3403e81458a2a 0x240c07889ca82bb 0x574762879704b7 0xc04186807d011e) (w 0xc040fc80d682bb 0x1f603e808f02ba 0x1f40478d491359 0x146c449850480fb)) (q (w 0x186428a84c90e5a 0x57642887cf0096 0x1d2c047807d057d 0xc34628836a80fb) (w 0xb0c06f80eb05ca 0x173462a807d0666 0x7f4767804b0c32 0xfa46ce41f98e4a))))))) (q (q (q (q (q (q (w 0x210c55689cd12da 0x1d2c17b81f909d2 0xee401d85150992 0x2cbc03e830d1d9e) (w 0x7e66df8c488077 0x2dc1fd859f0031 0x20c50688ed104a 0x173405281f90ab6)) (q (w 0x12c30c82fd00fa 0x33541148dd8816f 0x12ec30c80b703f3 0x7e205bc04b00fa) (w 0x1f425d804b0c32 0x16245dd8eb483f3 0x36fc2cf83e90412 0x14546488d9d1bb2))) (q (q (w 0xec2e6804b0c32 0x1f40fc80a5016e 0x19ec01a80a48077 0x310c0b6837c806b) (w 0xf442bc40b78ed2 0x3c1d98d9c82db 0x36fc0fcc019002a 0x173403e804b0c32)) (q (w 0x1c9401a422985c2 0x12ec11483d102da 0xee2cf803b00fa 0x30420b6c30d1359) (w 0xd143bc83a50352 0xc34763890d146e 0xaac363867d1546 0x1d2c17b89091216)))) (q (q (q (w 0x12c30c85150992 0x4ac0a3807d0976 0x1664075884e8453 0xf72114c12b0452) (w 0x3a94119c0a50466 0x26b42cf807d0b4e 0x2fd44d842c3811e 0x13244b688570f76)) (q (w 0xfa44e688e90a2a 0x186415582350876 0x7f40f883d10096 0x1ca46f34235814a) (w 0x5743bc87b685cb 0xc3475a8a3701e2 0x54659812b0762 0x11742c48019001e))) (q (q (w 0x13243a582f70e52 0x18641ee859f0a2a 0xb0c03e84bb0096 0x12c30c83dd05ca) (w 0xeea0aec59f00fa 0x1f425d82350556 0x117c20b415d82ba 0x269407780e30126)) (q (w 0x24c40d782de846b 0xa9c1578359118e 0x263c1b083a5053e 0xba41778375056a) (w 0x25442fd8235163a 0x1ba11ac1d50256 0x24c401f87c1035e 0xf2c2d58d45105e))))) (q (q (q (q (w 0x16541dc80250876 0x33bc27384e900ca 0x1d2c17b84fd1812 0x12ec208804b0c32) (w 0xb0c01d85d100fa 0x214458b88570faa 0x1cb428a84c90a0a 0x2a467e40258256)) (q (w 0x18140d7819f041a 0x171c34988c702be 0x17ac35f82af01a2 0x117c1e8867b07ba) (w 0x16ac2d38931037a 0x26942e884bb0822 0x3c4071898f0e4a 0x9406f80ef00df))) (q (q (w 0x214c3f28b1710f6 0x8d4282885710a2 0x1454264872d0452 0x4ac2cf804b0c32) (w 0x1f401d89a31326 0x37c03740258586 0x33d4273890b0056 0x1f9458b887b0f06)) (q (w 0x141442b885110a6 0x13243a582f70e5a 0x167c02586190a2a 0xec4d189930256) (w 0xb0c012858500fa 0x33f41e188428057 0x238c09589a501de 0x27c4278443088a)))) (q (q (q (w 0xac2fd85f907ee 0x4ac01285850eb6 0x5744c888e31346 0x12c28a874b05ee) (w 0xb0c01d85d10822 0x2940de40258006 0x362c35082a304c6 0xae25d867d17b6)) (q (w 0x10ec16282311d19 0x35141d882570286 0x26d422e8019001e 0x12ec11985a70b56) (w 0x1be62886190056 0x27e09f895d0719 0x6f41e882010069 0xac2d3809f00de))) (q (q (w 0x1f425d861909fa 0x12c012859f0076 0xf4433d8dbc804b 0x28342448cb28057) (w 0x13f4015841703ba 0x1f425d804b0c32 0x942ad859f0076 0x18640478970804b)) (q (w 0xae03e80250096 0xee0ea8cf90749 0x248436b830d1381 0x3bb43418aa30076) (w 0x774774808f0b2e 0x369c15586c70cda 0x12ec0258619004a 0x167c753403b80fa)))))) (q (q (q (q (q (w 0x241a015c02b0076 0x23c2cb86d7061a 0x1b1c33681dd1dd2 0x18640128da70556) (w 0xee025807d0976 0x28dc58e8b3905d9 0x388c4df812b056a 0x247c0ea8301061a)) (q (w 0x3ba4015861d0076 0x1f439681dd0556 0x10bc012804b1b4e 0x264a015c0250096) (w 0xee30c8cd51aa2 0x1a6c037cb8b17cd 0x1864170803b1226 0x354466a409f8976))) (q (q (w 0x27c47088e90153 0x12ec0258619011e 0x27e015802500fa 0x12ec02586191b45) (w 0x2442068c02b00fa 0x2b0406f80eb032a 0xe3414a833d10aa 0x11d440981071cce)) (q (w 0x1afc5ed8ed30b56 0x1a6c66a8be7186e 0x1cb4170803b01a2 0x12ec0258619011e) (w 0x27c015802500fa 0x2f941438610804b 0x3392015c73f0de6 0x12d440b81f90c56)))) (q (q (q (w 0x1a6c2cf8bdb0956 0xf8201dc24b0c32 0x1b1c25584b5020a 0x28c4151867d1d76) (w 0xee30c803b1abe 0x27da03ec1ef12cd 0x3a9c25a8b930556 0x2e4c15589ec81c7)) (q (w 0x12c3128817096a 0x357c51880e3004a 0x10d2071c0250096 0x1a6c6098bef1aa2) (w 0x13f42d3859f01c6 0xec03e8619011e 0xee270804b004a 0x38e4008800900ad))) (q (q (w 0x113c22585cd1bba 0x28f43168a9280af 0x3be3cb8a3881c7 0x3b140a288511ab9) (w 0x1e5c18b830d1292 0x416047874b057e 0x41e49e862d1291 0x15c1d585ab0209)) (q (w 0x1d2c135861909fa 0xec0718207157a 0x15e025808f004a 0xec07187970d65) (w 0x15c025808f004a 0xee1c1813c804b 0x15e0058011010d 0x27fc4f7802513e1))))) (q (q (q (q (w 0x1c3c1a78ad8820b 0xc9c19282ec827b 0x1c1c29587508287 0x57607f8dc8828b) (w 0x28f40128799145d 0xc644f6419f811e 0x28ec0f7c99903bb 0x9c4d6419f833e)) (q (w 0x806688880e83f3 0x8a62648b011a0d 0x1b7a119c0f11889 0xaec0658c9f065e) (w 0x7dc3f387c70f4a 0x3b0c66b802904ba 0x2362014caa50b92 0x6dc2a240cb8376))) (q (q (w 0x1e9c0128a9483ef 0x51c0b6825a846b 0x279c18089ac82db 0x5b4560812b04bb) (w 0x1cb411a8a6d19d2 0x16bc752416d952a 0x310c3518c2704c7 0x263467b82af0b6a)) (q (w 0x236430c8d890716 0x6dc4958a010376 0x29b40b681b1129a 0x5b654a804b046a) (w 0x8d4536831719d1 0x5b60b68903152a 0x2874646867d027d 0x5b44d642358556)))) (q (q (q (w 0x9ae2058d1e82db 0x2b02143c69b05d5 0x5b215dc0f1024a 0x1d420b6c9ad17f6) (w 0x2ab445085030d9a 0x10602080448587 0x11613884750d21 0x271a170c7991761)) (q (w 0x272c5a6879d06da 0x2554270874105c2 0x2fcc3c242e19762 0x1d043af8bb112aa) (w 0xbde50b88ac85d7 0x2ac45568c2105d9 0x16944dd42fd8e6a 0xc963538c128607))) (q (q (w 0xc9e12b8be5176d 0x49434689450125 0x263a197c1b10f16 0x49428043339dbe) (w 0x26ec4998a1906b3 0x26dc29b85a50b56 0x158a1b5c2bd1392 0x1c74175436d8232)) (q (w 0x272462989bc85d7 0x784763437d857a 0x48c0d88a290ac6 0xbac2d98c8b1266) (w 0x1e744e589c7180a 0x23944d7872f0f32 0x26e419982bd1392 0xdf44dd89bd05c2)))))))) (q (q (q (q (q (q (q (w 0x3352170c9b11696 0xbda175c2ab0c76 0xc0a17bc2e10aa2 0xbdc1bec9b9004a) (w 0xbde17082bd1392 0x26bc2d28e071375 0xb821c1c2e10666 0x17a44d743bb8b4a)) (q (w 0x1ac21143cb8666 0x272c56f8ad087ef 0x272438187051246 0x148c18143fb857a) (w 0xc0e17082bd1392 0x84220bc5a705c1 0x133c22f87f30126 0x14042818eb50f52))) (q (q (w 0x167c1c18323170e 0x270c66889450082 0x4ac20b82e11366 0x228c3ea83bb1376) (w 0xc0c3a88899155a 0x26bc39786af07f6 0x10615e89c90666 0x167c5bf82eb0641)) (q (w 0x1040d48d0f0796 0x51c170872f0ea2 0x26ec15e89c90606 0x26c435783fb0776) (w 0x2722020c333135e 0x265a108c2bd0922 0x45c1e789071b32 0x12ec2a6859f1d6a)))) (q (q (q (w 0x105c02086190422 0x26c41dd82e112aa 0xb841be82bd1392 0x2e4a020c2bd1392) (w 0x2dec17b4211896a 0xb842dc804111ca 0x1b40d78cd08083 0xaf452189c885c3)) (q (w 0x1061dd8041138e 0x33c425a8191067d 0x26720c8c5c50d92 0x169c47b42bd862e) (w 0xaf44f842f78b3e 0x313c43b8cf08607 0x14d410e8a510b3e 0x1d2c287830311e6))) (q (q (w 0x21dc2368e0a8607 0xcce568854d0b8a 0xdd41c58cb71281 0xdf62d38e0a867f) (w 0x233a17bc33305ed 0x8ec4088e13035e 0x294c40283210c4e 0x5ac38e8787074a)) (q (w 0x296c3a5896f1dfe 0x25040918aff1ba2 0x212c4eb88f30b56 0xe9415488ce8477) (w 0x384c4ce8345035e 0x8ec52a86211412 0xad407889410246 0x2a8c47980410b56))))) (q (q (q (q (w 0x12c407e8e0f15fe 0x28fc38382f70896 0x296c4b784110666 0x29444258dd113ae) (w 0xd14555836a81fb 0x2ab447b87e315fe 0x228c44c859f0f76 0x1d2c27081450ace)) (q (w 0x56a0a2c84b1ba2 0x2bb45a88041068a 0x28fc38f8d9315fe 0x212c6e889d7028a) (w 0x5162d388f3145a 0x246c1a280f518c1 0x17dc15e814482b7 0x3f4516862d028b))) (q (q (w 0x1e5c52f89f10606 0x8ee52d879d14a2 0x159c2cf87e311ed 0x169c5c4899d062e) (w 0x3f411d8a5502d6 0x1e743cb8a5114be 0x1d2c4b78a5b13e2 0x18ec4ce40fd8606)) (q (w 0x8ee4b78a551dc2 0x2a8c5e94145828a 0x2e3c15a80f11412 0x194c155804111e6) (w 0x28fc4ce830d062e 0x25bc0a283330976 0x5164258dd113ae 0x26745168c511829)))) (q (q (q (w 0x51430e862514a6 0x3f4181896f0476 0x1d7c30e87f6828b 0x5160a289f085ef) (w 0x2672187c30f0081 0xcce25a832185d6 0x24941b5c37708a1 0xd146968c61056a)) (q (w 0x1041d289d703e6 0x295c18682ab0602 0x18742e4872b1416 0x106401688f3133a) (w 0x1eec55288750bae 0x228c44d88991036 0x1a0c551875112ca 0x1724395896f0cda))) (q (q (w 0x246a1c1ca530c3a 0x23cc62187bb0b6e 0x2b5418b83a51146 0x1b0c4eb86a30f26) (w 0xc3415583010082 0x295430e8383133a 0x17142d589410666 0x3f4181896f096a)) (q (w 0x51452f89f10e06 0x246a199c37d14a6 0x19b41d286d71886 0x284c0208d8b1546) (w 0x267418682ab18a2 0xe921bec96f0c8a 0x228c1a2881b067e 0x3c415a84d91412)))))) (q (q (q (q (q (w 0xaac52a80410c4a 0x1cbc4b78235061a 0xcfe1be8a2d133a 0x36740308c631759) (w 0x13fa1bec69b1aa2 0x1cfc34d85cd0c5e 0xcfc15e88f28707 0x167c0c842bd8ff6)) (q (w 0xccc15e8a3f0aa2 0x3f40a28a5f13e2 0xd4c02041918606 0x28b43128a08867f) (w 0xd1462183a916a2 0xe944eb82b519e2 0xaac18080410422 0x1a8c350899d061a))) (q (q (w 0x295439582bd147e 0x2672108c96f06fa 0x169c67889970c8e 0x233a108c2110b3e) (w 0x28b4260862505c2 0x191c5098a550d8e 0x19f4091899d046a 0x275c6e889411a26)) (q (w 0xe141c583811546 0xccc0c888f30422 0x51452f870313e2 0x51607e830312de) (w 0x23cc52a861d1911 0x37441ba8317143a 0xe04689838b1282 0x1a046528a53190a)))) (q (q (q (w 0x345402082b51546 0x26741c289d712de 0x84648b8ad48323 0x186430e888d0d81) (w 0xda43518b511412 0xe9415a834518ea 0xc04155804113ae 0x1cac4ce8317061a)) (q (w 0x297c0c88e2914aa 0x514528879913e2 0x3f607e830312de 0x51638f8e1105ad) (w 0x646020830d1339 0x3ac2b182f70475 0x37440ea891b0352 0x23cc0e589410246))) (q (q (w 0x212c4eb80fd03b2 0x169c6958e0a8477 0x13d211dc23b147e 0x31843a880df0a1e) (w 0x21cc55287bb1136 0x37c2878a08857b 0x335c1dc84f909e2 0x1bbc4eb82b5057a)) (q (w 0xdc6a5872b0c3a 0x19b43518a55068a 0x2b440e2817f15da 0x1044b7871f13a2) (w 0x2bfc0b88c8514a6 0x35e40ad8aec857b 0x36620adcaff0082 0xee418b86530aca))))) (q (q (q (q (w 0x267423d8cd7145a 0x295217bca3f0bee 0x1e5435b82f71c52 0x1e1c33686811546) (w 0x2a940ad86e1006e 0x2b54451889b0f76 0x1043af874b12de 0x2bfc0b88c8514a6)) (q (w 0x29520adca9d147e 0x56c30c861d1dc2 0x294c15e87e913ae 0x56e11d896f02e2) (w 0x384c31387f114a5 0x28fc383852f01d6 0x1d7c07e81a91712 0x8ec1d080fc8477))) (q (q (w 0x25044eb8dd10246 0x72c42588f31236 0x1e745288b7d03aa 0x56e07e815b14b6) (w 0x1f3c5b385b70321 0x18e40544191829e 0xf3c678423b8976 0xaf62cf85a709e6)) (q (w 0xaf217bc50f043a 0x189417042bd8a9a 0xbdc15e8a2d0607 0x1d2c06f80eb147e) (w 0x233c0ea891b0e06 0x2504091872b03b6 0x2df44798a510396 0x3f40ad8a5f0f32)))) (q (q (q (w 0x28b410e830281d7 0xaf6091872b0e96 0x64217bc30d0081 0x48c0ea891b0352) (w 0x29440e5894101d6 0x3f43cc8b7d11e6 0x20a2075c15b14be 0xf3c4ce81918976)) (q (w 0x28fc2cf85a719e2 0xaf4075850f0a5e 0x23cc3cb8a5b0e06 0x233c0e5894116fa) (w 0x297c3cc8a5103b6 0x1fec2fb80fd02b6 0x29542e1832081d7 0x1e5c5288a5b01d6))) (q (q (w 0x3f40ad8a5f0f32 0x168c00a40eb93e2 0x163452740fd8b3a 0x310c1528ed0857b) (w 0x398c0958b1c8607 0xc862d88ca8861b 0xcce3918c031965 0x26a21a9c6511331)) (q (w 0x5b452743bb8632 0xc4402043cb94be 0x1b941828d1e87f7 0x18f46f48a7507fe) (w 0x105e39d85590632 0x132409587350a05 0x3c45ea8843155a 0x26744c884198e2a))))))) (q (q (q (q (q (q (w 0xf2a211c3050632 0x266c18c842311ba 0x127c2de44238632 0x10d63278e18884b) (w 0x108e1fd83bb0846 0x2ac4555834d1935 0xf1c3e787cd16ce 0x1e7c1bc8377099a)) (q (w 0x48c6568c11192e 0x162c07882b50362 0x110c2d989308887 0x26844d189ad088b) (w 0x71c4d289911336 0x1d5c1b386e50e02 0x1cec2a387a117c2 0xc6418280030846))) (q (q (w 0xd9e1dd83fb0c9e 0x2f42211c3191331 0xd9c4cc439f873e 0xd4c5f043678632) (w 0xd4e1dd8a2b145a 0x11464cd8be11339 0x1226294851d0c9e 0x14a428e83530632)) (q (w 0xc6c75e83bb06ce 0xc645a2899e86a7 0xd4c2118319184a 0x1e8445a43538776) (w 0xe84375878486cf 0x1c5c1b3899b03ca 0x264420c899a86cf 0xf2c1d0c99f133a)))) (q (q (q (w 0x311c3ab850f0a8e 0xc1438c864f03ca 0xd4c21183670e6e 0x2694244844483cb) (w 0x111638989ad1336 0x111622285a5133d 0xe843d681d51215 0x266c4ce84c90a2e)) (q (w 0x71a244c991056a 0x11143ab89a30dca 0x26b4244873b0a8e 0x193c00189911342) (w 0x7941a9842306ce 0x1f3c36e833083cb 0xcc6078879f103a 0x193c70c830503c9))) (q (q (w 0xc6c75e83190846 0xd4e1dd81e587f6 0x16746fd85a3197d 0xd142b8829886cf) (w 0x29a40d887d91c26 0x48c384872f0b4a 0x9c52d85b31292 0x3c43338a4a8533)) (q (w 0xd9c525442381be 0xa6429a852f14d2 0xa660138a5b0846 0x296c1b3c5a514d1) (w 0xd9a222c5230a6a 0x28221b3c2991b12 0x16dc1a788070786 0x4ac15a872f01d2))))) (q (q (q (q (w 0x171425886b28923 0x1534248892703aa 0x362453480d11496 0x2a4c222836714b6) (w 0x28e453f89a90532 0x184a068c3531522 0x2ac467582091492 0x53c70987cd0c32)) (q (w 0xffc4a481230362 0x5ac52d85b30846 0x36429a8d89004e 0x2a44384872f1472) (w 0x34439f82b506a6 0x9c2d28a5a81a3 0x1f641a789268533 0x171406f81a903aa))) (q (q (w 0x1acc25883cf09e6 0x148c0128a4b0a9a 0x2a4c2d28a5b0256 0x2a440688a690532) (w 0x2d82068ca3906a6 0xbbc176814304f6 0xbbc13d88628287 0xa6615a872f1596)) (q (w 0x3460688f2d11fd 0xf3c27980df1585 0x108e1fe843686cf 0xd0a068c0d104f1) (w 0x9e612b813f17ca 0x35820c2c1850685 0xae473e40d181a2 0x1045f58e528573)))) (q (q (q (w 0x1cb43958a548687 0xa9e153881e888b 0x12464ce80251335 0x27e478809f11e5) (w 0x1694248c3010921 0xf5c08b840e89b3 0x12ec22584d90a9a 0x55c2d28009001a)) (q (w 0x946c2415781a2 0x13662cf85a719e2 0x8ec1d881910379 0x169c22e80150032) (w 0x34426c854d0b3e 0xec421b419182ae 0x16741fc80150032 0x254422ec5410b46))) (q (q (w 0xfe226cc4bb0602 0x299c2a0813b0b3a 0x3f607e84bb08ba 0x3f426c865312a1) (w 0x3f60ab80d10322 0x2d0a09dc6390e89 0xbec07241918a9a 0x38f4627819103b2)) (q (w 0xabc4b0445d8a9a 0x117622e849089b3 0xcdc112828f18cd 0x135c18081171d1a) (w 0x4443008017058e 0x6440ec838505f6 0x12442a68e3d189e 0x55c07e85a508ba)))))) (q (q (q (q (q (w 0xc044cc40fd81a2 0x2c4402040fd81fa 0x13e427b869482af 0x1b8c37a857f0682) (w 0x3b344814195832a 0x162c2c98918858f 0x56e013815a85f7 0xf221a0c02714a1)) (q (w 0xf264b28ec308ca 0x28b222ec4651989 0x35320cfc629033e 0x39ea248c8cb09ba) (w 0x1a3c1f085ed0406 0x87c205844b174e 0x13fc308860f0492 0x20cc27242038b9a))) (q (q (w 0xb3e3b582ce89bb 0x139e18283091325 0x2e0c19344e99796 0x1c3c0788bd4864f) (w 0x85c6e544f78a3a 0x278c3cd89e689ff 0x146e33885d88a2b 0x2372295c4b70b89)) (q (w 0x16944ce45418b4a 0x1a6c3798e668a8b 0x8b4613456389d6 0x101430a45798c2a) (w 0x9bc34844058d3a 0x134c29e84f08aff 0x309c19545858e36 0x333a2c4c69b055a)))) (q (q (q (w 0x18fc2c445959572 0x16240138bd68b13 0xa445f745899192 0xc9434d8287055a) (w 0x23242c4802717ae 0x13f431f84e905ce 0x1041cd82868b13 0x13a4013831517ae)) (q (w 0x13bc3e68ab10c7e 0x13a409589ed0b12 0x5b420c8bc48737 0xe6c2088ae7011e) (w 0xe6e28e84e90e96 0x398c17787ed05b1 0x4ac39a8819101e 0x2f5a2c4c70f056a))) (q (q (w 0x18fc1cd8b9d160a 0xfc4280439b8632 0x13fc5da4135826a 0x1d7c58287850a12) (w 0x255a1f8c7170c7e 0x240a27fc7630592 0x37344d445a38f36 0x175e3048a048b87)) (q (w 0x266a2f1c1f11755 0x19a22f4c999077e 0x4ac69945ed9c56 0x129c6f7848c8bf3) (w 0x3c15b448d8962 0x17140d48ac4856f 0xdce1b980408bf7 0x250a2ffc01510f1))))) (q (q (q (q (w 0x642ff46058b66 0x14ae0e9852a8bff 0x1734101848b1831 0x26a431489a08407) (w 0x14a42998a2a8917 0x18c42e685d68c0f 0x296c3cd8a5e8baf 0xade00a82b68c13)) (q (w 0x28f2306cd751339 0x28f2307c3cb0a8e 0x1832307c60f0aa6 0x9c4f8460d804e) (w 0x189c2a389ec8c4f 0x2f1a306c60d0632 0x189e01389f1004e 0x18c42e68e171add))) (q (q (w 0x1a1c5f88c388c53 0x113c3148b5d0a12 0x14f430684110e2e 0x2c31885cd0c4e) (w 0xb9c1b982cd0596 0x2a6c2ff462989d2 0x18a638b86f70c52 0x36c2ff868515b9)) (q (w 0x173438b87390c52 0x124423940db8c4e 0x36e06d84738672 0x39ec34285ad0bfd) (w 0x173438b8373059a 0x189a248c24d0c62 0x136c27f46298b5a 0x175c6b781ff0762)))) (q (q (q (w 0x316c31485ff0d0a 0x189c38b80db0922 0x36e35384730672 0x2d7a19cc3191335) (w 0x11ce0358c231012 0x189c248c5430c05 0x36dc1f8891089ff 0x2aac4c9880f16f2)) (q (w 0xefc4b1834502d6 0x9a4313860d09d2 0x13fc1b98bc10bee 0xfc477f89f487e3) (w 0x17dc13480db0e2e 0x36c77f89ee81b7 0x17dc313853d04d2 0x3b423940db8e2e))) (q (q (w 0x36cc31f831e87e3 0x2f040a384e905ce 0x36c38b8373059a 0x13fe06c8efe88e7) (w 0x258a1ddc3bb13f9 0xc1c06c847302d6 0x37a468f40d981b6 0x1ce427482e70632)) (q (w 0x8c430940db8c7a 0x11ce5eb89f2860f 0x36e5ce80db01b2 0x150e06c8b9d08e5) (w 0x54413d80430cc9 0x215c40d87d51596 0x1414605834d0692 0x3c42648517108a))))))))) (q (q (q (q (q (q (q (q (w 0x299452087350256 0xe82021c2b514a2 0x10644f783a18632 0xf2c02182e70a3a) (w 0xdcc1f483ff01b2 0x14162fb84e91782 0x28fc29483a113e1 0xffc1e580430a0a)) (q (w 0x2c2438d80db07d2 0x13a41b982e70bee 0x2c22021c0d91782 0xd4a021c0430dca) (w 0x100440340db8f36 0x30fa1d0c5171556 0x1cd409583a10ef2 0x27bc4f880f10a2e))) (q (q (w 0x13a439c8b090dca 0x1e9c387863d1782 0x1416378837301b2 0x71a306c71b1611) (w 0x347458486e5060e 0x2ebc2ce85ed0c1a 0xb9c39c850507fe 0x71e021863d09d2)) (q (w 0xd4c35781d516c5 0x21144ce43078822 0x2f041a785059336 0x105c06c87a706e6) (w 0x37a468f83e90de2 0x1ce418c84e905ce 0x10c0e38b090dca 0xc64183890b0c7a)))) (q (q (q (w 0x266a021c043038e 0x36c4f841c78736 0x183c2a3855914a2 0xc1e20880d90086) (w 0x154c2ac81c71481 0x180a0e3cbc10086 0x2f0427481c70832 0x10c30785590a1e)) (q (w 0xc1c1b9841101b2 0x71e1a989ec8087 0x1df43cd809500da 0x1e943eb87c302ce) (w 0x474093801f000e 0x53c5c881810246 0x1f4c3ee88b702aa 0xd3c2c9880f0f76))) (q (q (w 0xb9c001870f027a 0x3a402184e9056a 0x1e5e081b706e6 0x280204ac33913dd) (w 0x3644d6831901b2 0x16b42bc8c64823b 0xb3c34d85090b62 0x2f5c31f85b90a86)) (q (w 0x55608e80d91326 0x1c6c29e83190b85 0x59c3cd811c82cf 0x3c42c58c9682cf) (w 0xb3e303899b0bd2 0x325a183c3191341 0x16cc49881230362 0x3c42c583bf0632))))) (q (q (q (q (w 0x181c08e84e906e6 0xc1c5e0804302ce 0x47406d81670672 0x47418c8bdc81b7) (w 0x55406d85cd09d6 0x30bc2d2835c81b7 0x2f1c06dc0db02ab 0x1ef206dc0db13e2)) (q (w 0x54c17a87cd009a 0x37da093c12700ce 0x44a0b3c14f1012 0xde41048665007e) (w 0x1624177834d0692 0x2c4c58e83a1061a 0x17dc58389ef01e2 0x13f402182b50e72))) (q (q (w 0x2f0406d812b0e6a 0x44e4c9837309d2 0x21dc183c59f0bfd 0x11ac2ff43398a56) (w 0x7be02181ee86bb 0xd34558866505dd 0x59c3e6837706f2 0x6bc45d81271566)) (q (w 0x269415a80bb094a 0x171425b8306824f 0x49c463430783b6 0x4ac29087351262) (w 0x13541ae85fa824f 0x37c27984f5098e 0x1cd41838c01024e 0x16ac29086af0256)))) (q (q (q (w 0xb9c18f85f70b4e 0x186431f8147059a 0x1ce438d854f160e 0x7bc02184e906e6) (w 0x3962093cbc101b6 0x2684183c66f10a2 0x1c3c09587351336 0x1abc24581150a42)) (q (w 0xb2c3c68956822b 0x2410284df049a 0x9ac22785d70022 0x18c409c86a70406) (w 0x1ce408a87190b9a 0x2f0427482cd05ce 0x36c27e804301b2 0x49c0f783730d5e))) (q (q (w 0xc644fc8112822b 0xc1a089c63f0b9a 0x27bc4fa80f1033e 0x1c3c095873509fa) (w 0x6ac0b341398a42 0x246449f834f033f 0x4e2101c2cd0686 0x49c08a81130632)) (q (w 0x7bc274804306e6 0x1e6c3018bc101b6 0x26a2089c0d90f4e 0x45608986370c7e) (w 0x36c5e0839b1351 0x64c48541278226 0x120c63280450af6 0xe743628c270d82)))))) (q (q (q (q (q (w 0xa1c18f8c6f0732 0x49c19284eb0d36 0xb9c39c80070736 0x13a41b982cd028e) (w 0x47427e804301b2 0x36c29085f704d2 0xa42003c1151782 0x8b42bc8bef03ce)) (q (w 0x1c06c82e70632 0x1a6c02184fd064a 0x2ee428083e91b42 0x158c1ba8e631032) (w 0x1484274812b06e6 0x1e08a8bc101b6 0x120c261804500b1 0x1b1461386c10b7e))) (q (q (w 0xc7c1118d51073a 0xfa46d0828d000e 0x398c40c8bb90a02 0x2e7434d856306ea) (w 0xb340a382e7064a 0x13f402180d906e6 0x17dc13484e90256 0x4545e080db0a42)) (q (w 0x44c0e381130776 0x2c1c4f740078086 0x1abc1a980438e6e 0x17140d48ac080b3) (w 0x3c44f685590976 0xd4c39a812b00b2 0x16618a80410d5e 0x1abc1a985a513e1)))) (q (q (q (w 0x1abc1a989cd00b2 0x1663a58b2d0612 0x27bc0788d4116c5 0x2c1c18e89f111d2) (w 0x1cdc18c83150082 0x27340ee80590b4a 0x77202cc3190612 0x123202cc0590caa)) (q (w 0xea44a7844109ae 0x30043e840d987aa 0x2ad402040db918e 0x36c620831106ea) (w 0x366c0d8890b06ca 0x14b400389a30e66 0x231a089c6af03ca 0x242c0e887791de6))) (q (q (w 0xd141a78869074a 0x53c1ba81670faa 0x34ac06f8ab3135a 0x13d402085330362) (w 0xc44498899f037a 0x16cc2d285ad0b62 0x1abc0f284d30a7a 0x1cdc4a886bd0e36)) (q (w 0x45600389a30e66 0x1ecc2248d830835 0x1d6436f82b9099e 0x398c1ba8e770dea) (w 0x26541888041056a 0x254c399871b134a 0x1d5400389a30a42 0x20d443d8d35083e))))) (q (q (q (q (w 0x2144429881b154a 0x1404385869310ae 0x14841f789ad0d96 0x186408a899d004e) (w 0x26842e486af03ca 0x38d400389a30c86 0x1ec41a68800822b 0xb41bc8377099a)) (q (w 0x20742b48167192e 0x48c0d88331156a 0x26542c585b31262 0x1c4d18733134a) (w 0x7942088be11c9e 0x3c438a82b50d5e 0x13f422883110082 0x254401b8962823b))) (q (q (w 0x47471a41278e6e 0xc6c4718127135a 0x2a8c1b08c40823b 0x44c06d80411216) (w 0x266c2f482cf1b36 0x26844c88123022a 0x47430c8643060a 0xc6c47185330362)) (q (w 0x1abc0f2841112a2 0x16944cf8127135a 0xc4a06dc5b31262 0x17a41e0880f0f8e) (w 0x302c1148b130416 0x1c340788349069a 0x237428284c902da 0x1ccc20889a51336)))) (q (q (q (w 0x26741f7812b056a 0x2bc0598be28227 0x310c35182971cee 0xbbc1ba82091882) (w 0xabc09582b51cc6 0x1f5427788c707f6 0x254428088571036 0x1c4d183ef0e62)) (q (w 0x4ac35781e50a42 0x141a057c99f133a 0x6dc188804101d2 0xfbc4cf80af1216) (w 0x79429080071346 0x2be4ce812b0d5e 0x268c0898115160d 0x7942908737000e))) (q (q (w 0x2bc4ce812b0d5e 0x1d2c5968e3507f6 0x16a40de40af81b6 0x24c428885a1142e) (w 0x18046a283d68167 0x7640ea83110222 0x313c0c884d301aa 0x1c0de84b1066e)) (q (w 0x3bda06dc54f0e36 0x167c06d4115889e 0x30ac0ac40db8b4e 0x59c2908544823b) (w 0x26640d580e9069e 0x131c56341278246 0x231c4bb899d035e 0x75419c88770b4a))))))) (q (q (q (q (q (q (w 0x4744d681271216 0xc4432c81230082 0x34bc2cf831b165a 0x1ccc06d89990e6e) (w 0x1c6c182854f1322 0x1c4d1874b12a2 0x36e2d58931015e 0x393c02085a50225)) (q (w 0xc1459683111322 0x36c00389a30e96 0x12245b141139332 0x169406d80af0226) (w 0xc1459683110082 0x15044d641138e96 0x20aa06dc0db0226 0x26a44cd8d670a7a))) (q (q (w 0x44e06d899f015e 0x2bc4d4808f1acd 0x47608980db133e 0x2bc06d8bdd133d) (w 0x1f3c5b38456824f 0x24c40d881230f3e 0x1c5406d899f0b66 0x26742a588e301e2)) (q (w 0x10415a8113023a 0x44e18289910622 0x4763d887ef1139 0x2bc4d481131acd) (w 0x33aa089c0db133e 0x1ccc105838f1a16 0x2d9c77189628273 0x6c4091879f0f9e)))) (q (q (q (w 0xc144c885b31262 0xc4402080db133e 0x49c4d6831b11c6 0xf1c0fa8ca281b7) (w 0x4542d881bc82b3 0x196406d899b1bf6 0x1cec3ab80af000e 0x49c4d687170226)) (q (w 0x266c78c8584815f 0x25442d680db185a 0x20ac0578127135a 0x377a057c127135a) (w 0x13c401b85ad1e32 0x16c45aa8ad113a2 0x1c7c4ce874109a6 0x36e4a8875f004e))) (q (q (w 0x44e05789ab1aaa 0x2bc4d5808f1aa9 0x49e0578d58822b 0x268c23e80490759) (w 0x1b642ea85e9022e 0x7d45df84e50b7a 0x206c58b887510ca 0x226c44c88a117da)) (q (w 0x1cbc4a889a51146 0x163405789ab0a4e 0x117c4cd80f5056a 0x18647708da68327) (w 0x16b40de81930ea2 0x16c401b8c591342 0x2bfc020879d1352 0x1d7c2d98931035a))))) (q (q (q (q (w 0x26743a08127135a 0x266c3838527022a 0x26ac39789510226 0xdc41c4113815e) (w 0x23746af8da70a16 0x1e644d489ad1dc2 0x25443a886190f3a 0x26ac38384e10a1e)) (q (w 0x6b47374115815e 0x152449888e30aba 0x49e28781770b66 0x357c09388dd1aa9) (w 0x45445187d509c2 0x71e05789ab0e5e 0x3164157865b0d8d 0x1d7c01b867f118e))) (q (q (w 0x16f44d684950946 0x6f44cc81ad0f32 0x16c42d681271262 0x12c4ce850b0b66) (w 0x16342878951038e 0x228443288a30faa 0x2bc4d5872f022a 0x6b40c98b4a838f)) (q (w 0x24c40de856b1342 0x16c42d681271b3a 0x13842dc85090b66 0x1cbc08a88a30faa) (w 0x49e0e380af1356 0x45c01e84791261 0x49c4ce85611aba 0x16e44a881c71aa2)))) (q (q (q (w 0x45444c8aad09c2 0x235405789ab0e5e 0x2d5208ac0af1356 0x26a44d6875f006e) (w 0x26ac4a8879d0f32 0x7e2093c741015e 0x26ac093899d0f32 0x44c08a899b015e)) (q (w 0x2da42d681bc8227 0x1e744d485b1022b 0x26ac6c9836911ba 0xabc0e74127815e) (w 0x14ec5ba419383a2 0x242c0938d54838f 0x44e05789ab0226 0xdc794811502b5))) (q (q (w 0x1e743cc89a9135a 0x1d0c05789ab12a2 0x542089c1131322 0x7e208ac06b01da) (w 0x1ee2093c99d0f2e 0x942a241cf8e5e 0x267c05789ab03bb 0x14e409341e58226)) (q (w 0x44c4cf80af1356 0x361a093c1e51336 0x7944cd812701b6 0xb82093c0af1356) (w 0x2a2c0f7c72d024a 0x26740fc87030a1e 0x2bc4d5899f0a72 0x44c57a88e3118e)))))) (q (q (q (q (q (w 0xdf4755422389c2 0x1b4c485422d9abe 0x9bc0ba8931031a 0x254455183810716) (w 0x399c3718e10831b 0x21c0178033031a 0x3140328057009e 0x1f2431780450192)) (q (w 0x238c2cf869b0152 0x76c260802715ea 0x1f544cc8223055e 0x26a411687511146) (w 0x1c0c3968951024e 0x267c29c899d03f2 0x2bc4d584e10226 0xd6449840338a1e))) (q (q (w 0xcc4d183ef0b56 0x8b43a88899155a 0x238c39681f90e06 0x143c29c8af5133a) (w 0x267c05789ab12a2 0x266409389a90226 0x2cac4cf403389c2 0x15e09389a90226)) (q (w 0x285c2e284ab1d81 0x1cbc09182e0810f 0x267411681ee8153 0x26b438180b312a2) (w 0x14dc02b88c701b6 0xcc04381d911c6 0x44c4cf81271352 0x169405789ab1332)))) (q (q (q (w 0x266a019c113133e 0x26ac019805783ba 0xce089899f015e 0xcc0ec855b010d) (w 0x44c4cf81271352 0x12ec65a8056810f 0x10cc4a78da680af 0x6441b380df098e)) (q (w 0x148c2d3859f037a 0x26b438185a5133a 0x7944cd854d01b6 0x14440ea81231216) (w 0x21c47180570352 0x3f44d189910e56 0x26a401984110476 0x2544089899f024e))) (q (q (w 0x16da019c0af1356 0x2ff202bcd2d161e 0x1eec36d86d90ba6 0x3c444d8b171146) (w 0x15541ea8556810f 0x2ce31c85c0815f 0x1e52019c0331325 0x31ea06dc6a31b86)) (q (w 0x1c8c60141138dc6 0x63632689aa824f 0x4420dec35f0081 0x4040204111859a) (w 0x77639080408203 0x1020f2c7250081 0x7f402041ef8582 0x7f6166820483f3))))) (q (q (q (q (w 0x102102cafd0081 0x2bfc020407b80f6 0x42608480408447 0x23aa116cb570081) (w 0x346c020424d859a 0x22e166808a84d3 0x102135c2cd1d8d 0xb340b9426f98aa)) (q (w 0x39616680e482e7 0x102143caf70081 0xb3412d428d8e4e 0xd6166803484b7) (w 0x1802148c2cd143d 0xb1c02042b9859a 0x2be16680ae8083 0x3192160c2b51b8d))) (q (q (w 0x1bfa163c611184e 0x17fa0f7c76703de 0x6460c8859f0b4e 0xca165c4a716b5) (w 0xcba166c41100b2 0x36d478942cf8a3a 0xae401783b2860f 0x36e426b848d086e)) (q (w 0xea44a783d501b2 0x34606889fc81b3 0x5b2184c2b505dd 0xccc4fe408f811e) (w 0x27fc315862d13ea 0x1e64047416d800e 0xbc6178814e8623 0x1c545b38b170ee1)))) (q (q (q (w 0x66c0ce82ec8627 0x19ec32285ea8337 0x3ec22642ed87a2 0x99436040fb8206) (w 0xa0c1084103983a 0x8ca108c72f04fe 0x38422e4233875a 0x2ff42ec8b471d86)) (q (w 0xad42e4861d0e0a 0xa0e5e38a5c84ff 0x43218ac9f101d6 0x155421c83fd0112) (w 0xf5422382f300ea 0x1e5c2048a6c8113 0x3442aa8d89057e 0xa4434289ab0822))) (q (q (w 0x191404482b70212 0x1c8c08784410c92 0x135437c855507aa 0x22622382f300ea) (w 0x2be05786491355 0x7ec67f846d0d1d 0x1c8c1b1831d1646 0x22426a86f907aa)) (q (w 0x94c4d640af815e 0x111c26a82f3091a 0xada057c0af0112 0x2c8c21e846d0902) (w 0x15541ea87230c9a 0xbcc03a84d50df2 0x20aa03ac089088e 0x42403a80af09a6)))))))) (q (q (q (q (q (w 0x3c04088407581e6 0x13c427986f909ae 0x191403a83d50e46 0x1dc6ff80148113) (w 0x135412683b505da 0x13c4335815d0df2 0x19141ea872305e6 0x12a417140898112)) (q (w 0x135c15b824d076a 0x2be32283d505e6 0x3ce00a84a90845 0xa3417983b5050d) (w 0x1792084c3d50112 0x1ea079c0f30966 0x42203dc26f0df2 0x22403d83d501e6))) (q (q (w 0x224143407b8c8a 0x1ee03d84d507aa 0x22642a85f913ad 0x42603d84291b39) (w 0x233a065c0cb1205 0x32c01388f30376 0x182c1e187cc821b 0x253406f810f839e)) (q (w 0x279c2d7812b1c6e 0x2a0c17b83010e12 0x9c50089031d4a 0x12a4259850f01d6) (w 0x1e6408681090066 0x1d403d853b097e 0x43601380ea8213 0x57626b84d5056d)))) (q (q (q (w 0x2762126c0df1c6d 0x384c3e683010786 0x250c0d78125029e 0x27cc531824d03ce) (w 0x23d4214850f1b3a 0x1cb425f88d100ea 0xd04536870314a2 0x12a40ae81090a76)) (q (w 0x94e03d854d0966 0x12a40ae8109133d 0x94c03d854d0966 0x94e09581668213) (w 0x9be4f982f70b22 0x6ac46880811285 0xd3c13781a9036a 0x294403a88f50a1e))) (q (q (w 0xaac17b82eb0a76 0x15344f983d50c8a 0x6a4087408180f6 0x250c04483a513b2) (w 0x24742d78c43016e 0x1a8c12b824d0102 0x4fc17586c514c6 0x191417989f30556)) (q (w 0x1d447a81090a1e 0xd04536870314a2 0x3aec03d854d0a76 0xaac394408187aa) (w 0x1ec2a6864513e6 0x1ca463789f2816f 0x34f44f9410f8d42 0x20405b8e3b0cf6))))) (q (q (q (q (w 0x1ec2a681090c8a 0x303405781f88103 0x1be426a8b9705da 0x20632287230102) (w 0x10ec029805105f1 0x1534040899e80a3 0x17c410405380f6 0x1ec29d80ea80bf)) (q (w 0x1bcc37687948103 0x4fc67440b78d42 0xf540198ebb049b 0x2dc040802700a6) (w 0x9be2fc8ba0816f 0xbda126c0270499 0x6c470e8279120a 0x1e5448186a30af6))) (q (q (w 0x1bec013879919d2 0x3aec12685af04de 0xbcc28780530066 0x31941ea86ed0de6) (w 0x14ec04080a5016e 0x16bc62b807500f6 0x9c05280b718ca 0x33a205bc0530102)) (q (w 0x191405b85e11a7a 0x9c01980530212 0x135405740b78102 0x226c1e18750815f) (w 0x37c5a3880716ce 0x33a41758a831c6e 0x1ec287812b0f32 0x9c39780530212)))) (q (w 0x2bc38481f10102 0x30343228b9703f2 0x1c8c05b82ed0066 0x1d404080271d52) (w 0x14ec086408180a6 0x5bcce900f6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1491011),(2,11438305440071300866067),(3,2040039),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,123703179010133),(19,2072663),(20,20942311772029320720276107721106515498678455814477548494168070),(21,75868876875959185482023074),(25,168),(26,596756317613495113122487533621),(27,9335160519309470965922),(29,8523265057399155974279),(30,1085494517682479280),(32,138546787024920),(33,1121523865665142868),(34,138554371768461),(36,886458763716739102561779728391),(37,66527433515093),(40,40878466904458022450277715521817690247),(41,8892362084954149953632),(43,2535600817611565187643751281172505),(44,136904298537032),(46,9076770979996205637767),(47,9076694405056833142919),(48,132506655170695),(49,71335183677961896652873934),(55,76171219038349435975893189),(57,5030552625516973389041000359534712),(58,125908377215129),(61,1085493418774929609),(62,109962102513769),(64,8892362084954149953591),(67,933441852196633759156661559321),(68,963870386418819095),(69,954848893111279669),(71,8322211925),(73,262474421489161483201370275844),(74,16711843924),(79,68009973514660070887989272),(81,108313439240333),(82,1085493418036633764),(83,67707889638215354966122592),(84,2454458795566284595251736874262545),(85,62870636594538024132509831),(87,596756317797989577106949963829),(89,1085494518890438832),(90,76473561187228334475976872),(91,72846230199944401185087585),(92,131402243891334),(95,7637744768020833730696),(96,72846340893926240267346056),(97,84628386433217747979804692),(101,9297843639466133823521),(102,130869245464505973024653331),(104,16107044936),(105,74357940935341590908674195),(107,1135039057694236696),(108,38552257106700104078636090344997060661),(109,9224480054870099493039),(113,9298239987019668201577),(114,5756068781163868618805),(115,14647097636781151133702),(117,14362288214),(119,1080973870121295944),(121,72846340902935088521052295),(124,299612924825390815511191134239),(125,7563894739682481840262),(126,8301904128510815764552),(128,117107988783156),(129,626472017708711348790462226594),(130,1117016417009041600),(131,8855337962175598501918),(132,8892362084954687479929),(135,609139345669337046988851789920),(136,5756068780064155664437),(137,1130533264211607716),(138,84628054328772926644600837),(139,8892371087755358773410),(142,51177306289149382257757807293560307716),(143,35666558697419294980079635),(147,72846304058987637320040653),(148,12618036865563302764551),(150,129660504112334830194294803),(151,14647106643980540108804),(154,12617969311018197114887),(156,2292169807874265781643837184401433),(157,1085494517279514710),(158,11363757328498918924313),(159,106115691282553),(161,51510100147642230938475128056690475030),(162,9335011875782755852436),(170,16711868512),(171,76473782548131926531915828),(172,257522057164249040121491521541),(173,139102583791737),(174,117112150016204),(179,2535519096039289704697708442468372),(181,1139537712271302818),(182,69823509822540955417124937),(183,1080990367829459049),(184,16980517093),(185,41543364945224170678500901443360702517),(189,9150485859658302169097),(190,59485224696296771090072243376925253698),(191,9335151512112766394530),(194,619027450555939875047811031189),(195,9335178535360133603501),(196,113945058924322584747499545),(198,1117020816062095480),(200,1080987619922878612),(201,72845455400660107969831048),(202,341682879392914157992691580511898200866956),(205,93696104699460626004828187),(207,20770972434753861260879126160298131476),(210,139104194404535),(211,13909241396177664401433),(222,106115557072948),(225,1013415480079400988),(226,9335151512110216102050),(227,7933059331129169125523),(228,136904768790744),(230,58336611337101117405700117),(231,2454458795566284514174299197874196),(235,299614738804488115303301300246),(238,16980549684),(239,138554573168781),(240,1139543210634780829),(241,123708884222115),(242,16443547700),(243,13691510880),(247,9076897086833086128180),(251,2454463747326773845719058007400470),(252,125905424130100),(254,774711505958502453),(256,11400231966485950660616),(257,35227746895292722031784763275075592214),(258,16980082740),(259,1080990367828877417),(263,1324087980348203014),(264,36574101688949639504896047),(270,1117010368754556953),(272,7424248316578778289887558092046406),(273,16980123700),(274,1035923583082487942),(275,1035927981531652230),(276,2353014556271264705351282738774036),(278,139104999710772),(281,3791270980257068921272648355822667137034534916),(282,72846304058973890471542905),(285,8892371098750475051170),(289,711652309847171095),(290,1085491218744606873),(291,1806001728584532012),(295,8892375605648100352162),(297,2535519104199723463555937063870484),(298,767611684758568444479169282054),(299,102266259734690),(301,9297843628468399939605),(302,138551418126390),(303,107598678058756990325727277),(304,896314743211597958),(305,1135020369486536828),(306,105016045478050),(307,15089733919008555704326),(308,968391031362986036),(309,702645110458195989),(315,108203214755541699464142895),(319,484613268227680699450930671332025167978502),(320,11437512780695877312527),(321,117660697165910),(322,19608344260406572436133050232445648910),(324,217895582757038166813528195080),(326,972894630654926900),(329,9261305965379312730274),(330,8892375593003582464162),(332,3456780220052196516919280683034774613589639172),(336,1085495618804056136),(338,58337201673478512206553228),(339,8892375591354986143917),(345,139103590449315),(348,702645114753835061),(349,35666521794935493648179225),(350,9298113844446847803421),(351,138555110064320),(352,93091568137790504435097629),(353,1059801499683804273550190895126),(355,4990069521536893074355536837083302),(357,1080987620258488521),(358,16711950537),(359,465552803321283097726092635656624212795417),(360,76473413554704755757129876),(362,1387141674136010772),(363,1139548158973976733),(366,139104396026044),(367,26599578012709539679510548),(368,20106967047813607907254048487318405137),(370,596757224676790201967589916696),(372,1396149973036613654),(373,1085494517749522601),(374,9003096601389707141321),(376,2352977409606350870395089460576276),(377,125908377215139),(378,2109588500407897883215809248149512),(379,12953395252),(381,954848891298914397),(382,124824837894019089818902550),(383,609136625549358436973267959942),(385,3914973043807021634220462145896584),(387,614083549339026091572433305720),(388,11437512780696078565398),(389,1121531562716471497),(390,35666521794940442994188313),(391,12953264180),(392,66526963753045),(393,126033911292098154500366356),(394,1753174),(400,136353871921272),(401,1540279456911253523),(403,4949482417293151709350253110329506),(405,13691781279),(406,287228385538451353318900047892),(408,2535588431865160322075044725596182),(409,72846304058987637320040640),(411,9003024534998502449353),(412,8855450584054737641617),(413,26599578134316076675416086),(415,869298643609600052),(416,139103255052384),(424,37480611392548597035008028),(425,136902150586440),(428,12617969311017995591705),(429,37782178881774034973245469),(437,231979223474086451147102306175359783477467349650677764),(438,373894466224128208040162959380),(439,299617156656046268773577433113),(440,257522661258232982507327111193),(441,2039860),(445,299616552193149982703366889494),(447,869299742987010207),(449,8892371100948223082664),(451,108203214782563847118823494),(454,105015642783906),(456,13208413752811003355174),(458,1121520016569286852),(459,217903743264651543786056499220),(463,5111763977345377460464585245212829),(465,139104597450957),(467,80273342496835),(468,1031448024424554697),(469,8855337975369738035254),(471,125908511531209),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(477,16712073328),(478,9003056068993060839629),(481,124825465155385087263957014),(484,3969973671392906908725544295314739308681003017),(485,138552828133500),(486,11953940565911115702276),(492,9076883578784056991945),(494,1085493418036633776),(495,1008912430745255960),(496,954875284611965060),(497,1026932878649892996),(498,1026937276696404100),(499,1026937276964839556),(504,250090486997141690403250184197),(507,812120101089506725772176596997),(508,8043748802220925706402),(512,8377244302933689243457911232323609),(514,8892375605649576943782),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(521,72845750530553640209686664),(522,9187564039925497331784),(524,309514329519489540355665600537),(525,59489605733910268203474826212166672452),(527,812120101569158100485778120709),(530,106389051208817216424509457),(534,9335151503865019850935),(535,1035953271506673769),(536,9335137972723360481437),(538,136905372639433),(545,11419275129166033258295693063534596637190961487897),(546,126458199482487),(548,15053020595190753755202),(550,923326993851793540),(553,932334193106534532),(554,9076770979995400216723),(556,986377388634980484),(557,126034243319974085320417305),(561,136352394838070),(563,881448370657337264750505599044),(564,886468435123296014099766976591),(569,138554573062336),(573,107598382910852910686052425),(579,19275591006346104256433455683904675848),(583,139104731390142),(584,136903762042976),(585,14647043593583743614985),(606,16711680054),(610,8375677594009993519254),(620,72846082603469412171366536),(622,12138371980050819481620),(625,1032473428561973812063675949092),(626,12544200349672429617172),(627,2039991),(631,10330613570575056158737),(633,118761551593620),(635,102763306790158905553362969),(637,8375646055617254277252),(639,1139544862251344065),(640,1540279456911376406),(643,26599578080260235085398036),(650,1135039059707306038),(653,881448370989392170525762625572),(658,102762421346446116274118676),(661,1013428677172764817),(687,2109586025132282222282367259844616),(692,2393579375478051402244477753171975),(694,8892393620597372199077),(696,16980418748),(698,8523364151435908554902),(702,487320242947858609722049228362674099511394),(703,1135037413527748797),(704,15033172022),(706,136903627808964),(707,9298194951023394496617),(708,8681180827412480487501765500149780),(714,3813588059840019819075570358788621242455998468),(715,9298194966416557285481),(721,1134990676565172248),(731,93091900341310668878880793),(741,1022440824767094985),(743,15436906723),(749,900803496478711895),(750,11363649242107862032389),(753,11363937507119301320757),(759,1062977070777794724),(762,30225580658762184805892100),(766,1013427028106944665),(767,131956026753228),(769,16711942240),(770,123159731503134),(771,954873078675611673),(772,1135039061854789718),(778,1071984270166769830),(787,16980582614),(814,13134604256868827963460),(815,1085487370991116421),(818,32040297616812779986280454),(819,1139528917520556180),(827,13429788193594314162220),(838,12618104419557713322003),(840,1135037413527748780),(843,3210116305032505925652),(844,1648379043718479918),(853,131951194325124),(854,80273342496881),(856,68623504908040331697814292930874253321),(860,15033639008),(872,2454463750953809558968432324673544),(875,37783396461458491978260505),(879,126035018231867610875183154),(916,1085495067438293168),(926,609138438975003871660595593416),(930,1044962120633180246),(935,1026930677142986857),(937,876598),(942,292172589650920817312087097366),(950,72845344589573134576918664),(953,136350113136736),(955,1393954483208468545276599381456186535232176150),(963,16980476092),(965,12618009843414641926169),(975,84628386424209449414762518),(976,1139547611097391305),(979,16913473660),(980,1769950938648330244),(981,1787965337157812228),(982,37782178872765186451062813),(983,126033542186047456325828627),(984,1823994134176776196),(985,1842008532686258180),(986,14499438108649850052614),(989,3547445),(991,21763099804354644795244548),(994,1139543212245418153),(995,1751958533056086060),(1001,3514649),(1002,3547417),(1005,2793757),(1006,3514653),(1007,3547421),(1008,3383583),(1018,3252519),(1020,2150173130585465956269840052797468),(1022,1783483730447679532),(1023,14942340130748496445506),(1024,1819512527466643500),(1025,20106926453279002740210435171318734873),(1029,139102651064483),(1033,864777999537676313),(1035,981897982156275784),(1037,3547447),(1041,1139537713613512866),(1043,139104395731117),(1046,3285317),(1050,3481929),(1051,3514697),(1054,36573843357952170841579545),(1055,80273342496875),(1058,26297272838395678129823769),(1059,139104663568484),(1060,16980287651),(1066,819741999438700567),(1071,1026900988382969956),(1074,3514721),(1075,900800198816596040),(1077,954843394345042004),(1078,126034796825896133352792132),(1079,1032474637598514425730978979908),(1080,3481957),(1082,3383655),(1083,123709555335328),(1088,307042983687519092713074475052),(1090,105562915258500),(1093,1134987379439861884),(1096,1031443076219510932),(1099,963850593599782998),(1103,3088743),(1106,819735405523927094),(1107,1035908187637710950),(1108,684627416702812184),(1109,1008886589873487968),(1111,657604719426961424),(1112,3416445),(1113,9335115451425279418518),(1116,13208413748962578186278),(1119,12953509940),(1120,1335320),(1121,711654512695975969),(1122,31133086873891925379137543),(1126,1117012568181407864),(1135,1085473625686139025),(1147,9335034403677772824780),(1149,9150296695277598482455),(1150,886468435123296014099766763527),(1170,108203214755541699262930991),(1181,711649014467035166),(1186,10330573015638421454853),(1193,31435871735624142365597703),(1197,1117009262330716185),(1201,16980582588),(1208,9298244508218461790415),(1210,126033763704625420093005844),(1212,9150598490336890331256),(1214,74962293115141568198664312),(1217,1117003217701371920),(1219,1022571721747150195846537592854),(1221,65894058146370255682830456),(1250,102762974726248130400124947),(1264,67963718123630520544414784668303507460),(1269,9335178535360402325708),(1281,1139529467276443844),(1283,31133049917325893372657672),(1284,299617156656059775173943246868),(1290,7895918115861831000198),(1291,1085491219751608480),(1294,1085497268071956649),(1298,1116972980930379896),(1304,1035953272043544681),(1324,9335160518762198188206),(1347,869283249305419806),(1351,72846340934460285912662212),(1355,954873080286290009),(1359,1099005867796832419),(1361,106115691282594),(1362,3416421),(1363,26599578080260235085398024),(1364,3579060201952221798408),(1365,11363577188362450542617),(1366,3383639),(1368,3383607),(1369,2393542229418190921537392270819348),(1371,12618036865563303231561),(1374,1080989268317249641),(1375,65892360838755939798630540),(1379,292180146433521171515771633681),(1380,1540279456911220758),(1381,11437512784544503603222),(1382,11437373172956055117855),(1383,1139500321626857493),(1384,16980476117),(1385,287233222348656069942127542292),(1386,13872496536165005320245),(1387,881489779465779627476426317892),(1389,1253496),(1390,16980582636),(1392,126034501659974902866935813),(1394,136347495694366),(1395,977386680309416008),(1396,977347095474798616),(1397,14942245541958624911366),(1398,16980541628),(1399,9003024536098215444676),(1400,9150233644883486449689),(1401,1116981226327769118),(1404,84628386424209449347653654),(1410,139104932921560),(1414,623994323909329222978881552548),(1417,15827837887833285271574),(1419,3416405),(1420,299610809352771440798987452436),(1421,128105990520932),(1423,76473561187226685007274180),(1424,136347764326487),(1426,1253430),(1428,9335137994716478775460),(1429,1085491219751510161),(1430,983064),(1433,139104597409980),(1434,8486529217774857560160),(1435,1035937327917416615),(1436,869291495843684413),(1437,72846304058976641062584484),(1438,136352394838068),(1441,972894631259349140),(1443,11363739315200122454036),(1444,139104663568468),(1445,1253428),(1447,262470492037476332793191841836),(1449,7933005284632488460420),(1452,3088693),(1456,37480611392548597034950684),(1458,8560262140434176327816),(1459,3416373),(1460,139104395829436),(1462,2793781),(1464,37480611401557445557133340),(1465,2068969206700267029874852973559812),(1467,1031442526463623316),(1472,113643491687322915667615769),(1474,11363757328497979400217),(1475,15237406969483745345558),(1476,16980287676),(1478,16980476083),(1481,8892362082205639770281),(1483,8560320698775009566884),(1484,7822320290747717984280),(1490,9298240002412830990441),(1493,11363716799950899028004),(1494,117661167575174),(1497,58337681351883070110957725),(1498,1139514621251829917),(1500,3514711),(1501,26599578080272881348296729),(1508,1026930679088848965),(1509,16711598134),(1510,1121531562716602584),(1511,16711860310),(1515,138554572800097),(1516,846763051944345621),(1517,1085498367650955437),(1520,136904768676053),(1522,138000387637410),(1524,56494340006368608151984496294695583748),(1530,11363577185613537116185),(1535,17281748995341499459303909360840900616),(1539,136354542321694),(1540,26297272838392927807021076),(1541,217903744076384856869003640854),(1544,2352987321590326626475598363672596),(1545,8892371100950370828488),(1547,977391632943874132),(1549,2109588500407897883215809248149521),(1550,139104731644094),(1555,1085498367650930864),(1558,9335083943823094063266),(1560,963859941059395735),(1561,9150490364358582894712),(1562,812122821762932697843678453768),(1567,292188911514715843286486138900),(1568,8892199942722308776081),(1569,869298643609600157),(1570,102762421305909871135760404),(1574,108205022599515166275854434),(1575,1013428677173125280),(1580,1139548160853319868),(1582,1071983718196297894),(1583,1032478869355378396349382189109),(1584,11363739317949035880468),(1588,869298093987987615),(1592,106114214813750),(1593,1117002664724062233),(1595,139105000005837),(1596,1031441426146369683),(1598,9298185943824139460677),(1600,7121222423158889545873),(1601,138553766912117),(1603,5132068673496845808522334888960210),(1604,20106967047813608239245915414006587417),(1610,103367511418528140332621849),(1611,227807566732794247322431307796),(1612,227807566732794247322431291400),(1613,3456759802610970293228846808983953707041439748),(1614,136354543009912),(1616,102762974748767778006278212),(1621,9335169512215812751480),(1622,19275672138467954986321925487148081172),(1625,119860593524928),(1629,869298093987192865),(1632,139101979844796),(1633,869298093987979421),(1637,14429978654),(1638,12618036865012607426579),(1639,465525886210939919018184838516080050905092),(1640,2454463750953809558968432324689928),(1641,138552894521374),(1642,1085495069048963248),(1643,107598678076773038438522948),(1644,2353014557480190524965911041089556),(1646,1085494518957662409),(1648,108312969494662),(1649,136354877857879),(1652,138551350992993),(1653,93696104699460626340372505),(1657,108202919607636519910301769),(1660,596757225045675537248810188957),(1667,103366958002694580072947734),(1670,136903627808916),(1671,1085491219550249120),(1675,15348127969073642995744),(1676,76171219011325635698483372),(1680,9076770979996205965462),(1683,7564011834922329342097),(1684,1126035162947633327),(1685,139104395894989),(1686,93696104730988573517668377),(1687,136905574121688),(1690,107599010100150317097787465),(1691,1117002665260949529),(1695,102762421323925919113617413),(1698,126458200121478),(1699,9187451443338951557268),(1702,139105000104165),(1703,557138307346917708243730112532),(1704,1085494516742758562),(1709,126457260597382),(1712,131954348261430),(1720,9076770979996407218326),(1721,12618036865563303256086),(1723,12618036865563303157782),(1724,139104597057693),(1726,307042983687519092713074475045),(1727,9335151512108940935325),(1728,8892375592454497632431),(1732,138554572218465),(1733,8892393620598513279152),(1734,1135043453593198689),(1736,1135043461646319713),(1737,139102516682909),(1739,1121515068766961797),(1740,591805464962424588981524570308),(1742,132506655170758),(1743,84628054238688839737745430),(1744,1085495069048881318),(1749,137455128600766),(1751,15200662117170553880664),(1752,12655011434998635757656),(1754,972894630990553221),(1769,139104060186781),(1771,136353804632183),(1777,30830043577577798159613956),(1779,981897982155882520),(1781,1117024657372807265),(1787,11363757332347545362452),(1789,1139528917520589001),(1793,13872496543862660726837),(1801,2454463750953809558968432324689940),(1802,1121528812796551337),(1806,124808865546388),(1811,8855464099249048592480),(1812,139104396042430),(1814,10367601624420723245078),(1816,76171219011327288455594156),(1819,1031441426750709908),(1821,1008926177124515936),(1822,8892344070555641061533),(1824,262470492037476332790507159556),(1829,93698872323617310477033496),(1834,1067448230181314708),(1841,11437373172956055117849),(1843,137454927274174),(1848,84628054139606348930883592),(1857,841827035254919523731119710245),(1860,1085494517279801510),(1863,1139514621787815964),(1866,824256599887757462),(1867,9335137994714801275044),(1871,623995533130305763731096281284),(1874,1135026966690889852),(1889,107598678058758090038738980),(1899,84628054391823321830498329),(1902,1499289),(1910,1035953269560516713),(1913,106389051208817216156074001),(1919,1139544861647052962),(1923,9076653868810755031091),(1924,1040457422299799716),(1927,626473529124141192270933729400),(1928,14905446626656480772125),(1932,1031444175731146949),(1933,3247018810274784419847),(1935,9335137981519453503645),(1940,139102114029751),(1944,1139531116745236676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c013879913cd 0x204029807b0a76 0x4363cc80528103 0x5c408685b504c5) (w 0x131406784fa821b 0x43417680a5006a 0xe4c08483d50e46 0x351421d40358102)) (q (w 0xe40178f09014b 0x19141ea80350012 0xd603d81090a76 0xf5433e856d0bdd) (w 0x14201cc1090c8a 0x16c21d405180be 0xa6c1098077052e 0x2e5c12b81fd0d46))) (q (q (w 0xf5402886fb058a 0xe343a181090c8a 0x14604082f30072 0x8ac21d826105f1) (w 0x19141ea81fd046e 0xe41c687430212 0x14450a808105e6 0x1d403d853b006a)) (q (w 0x8c4694822480b7 0x1bec17c8d450876 0x285402d8b970de6 0x191403a83d500a2) (w 0x1d0c084807b0a76 0xbcc01c838d006a 0xbc05240358102 0x19141ea80350012)))) (q (q (q (w 0xd6084807b0a76 0xe401a85cd064d 0x204322872305e6 0x29201ac07b09da) (w 0x2bc1ec80090062 0x2e5c17686ef02ba 0x1c8c01a8e1d1c6e 0x1ec29d864507aa)) (q (w 0x22fc05b40318212 0xc602980810062 0xc403d85531679 0xc4270841115ce) (w 0x138460b403580f6 0x1e5201cc07b0062 0x9c52e4051871a 0xd3c074825280a7))) (q (q (w 0x1f1405a405b836e 0x252c0c5830280bf 0x24a403283a511ae 0x6a40dd81b106ea) (w 0x94c19680c302a2 0x1c3c16a880f0fa6 0x53a040c12b01be 0x2ac43e98e631976)) (q (w 0xb6c1a28807101e 0x279409582b50102 0x38dc06f870f0602 0x143c17983dd015e) (w 0x29ac270841115d2 0x7c429d8a5d0a9a 0x1c8c322805f152a 0xd403d85530062))))) (q (q (q (q (w 0xe415581ff07aa 0x1ec2a980311356 0xabc63c807280bf 0x235c4a58929097e) (w 0x2ba40dd81b1036e 0xc453584e10822 0x1ce03d854d0aa6 0x26aa040caa30f29)) (q (w 0x29603d85530062 0x82471640af8602 0x42c6198241029e 0x94c1a7892918f2) (w 0x2bc4f2812b056a 0x2ba428780390556 0x338c01a84e10822 0x2a5429d8a5d1e12))) (q (q (w 0x1ec2a980311d2e 0x17c5cb8e1d01be 0xd605283d50c8a 0xc401a807313fd) (w 0x2c82018c07b0aa6 0xe652e80358f36 0xc402fc0351521 0x1cc1d78a5c80e7)) (q (w 0x13cc0178c3280e7 0x1cc535854d07aa 0x19346a28436805f 0xea416580bb010a) (w 0x4400585a50062 0x15341ea802f00ea 0x260c2fb807314d6 0x2c74f8a808017)))) (q (q (q (w 0xbc26b83371406 0x1c8c0398a6b0a9a 0x1102005c03107aa 0x15341d482cb031a) (w 0x2c01883d514d6 0x147464a82ce8017 0x2c0188dea805f 0xebc01c4073952a)) (q (w 0x2e0188a910016 0xe658b8e8309c5 0x1d656a8b59168d 0x1ee51d8d7714b9) (w 0x56a042c3170065 0xc6401940a58b4a 0x2d602c8998815f 0xe432e84670465))) (q (q (w 0x2c5c1df808703ea 0xa0a01cc89b154a 0x21e05285a5004e 0x17fa052c2f70065) (w 0x4ac28340b78d0a 0x2fd420d80388177 0x1eec44d83bf08b6 0x206c02488a1106e)) (q (w 0x21d415a85c91146 0xddc56640399132 0x4260fd80328187 0xca085c6470065) (w 0x187c23d410d8432 0x6362c688da8317 0x7ee38e8eff13f9 0x7f617d82bd1255)))))) (q (q (q (q (q (w 0x27644ea802513ad 0x1c5407882f08427 0x896189889a8433 0xca115c63b0065) (w 0x192c01942318ca6 0x86e10d80328467 0xca0fcc1f90065 0x1e6c0684217842e)) (q (w 0x2e0058a76846f 0x22aa126c31d0065 0x321c3c042618f32 0x9be32a803284c7) (w 0x9e601982ab1725 0x1aac1d883b30825 0x354424086c48507 0x18bc6ce869b1826))) (q (q (w 0x11b42d88e3a850f 0x25cc6a88a1d05d6 0xdea148c0330b5a 0x29b4381851f0c56) (w 0xdd40038a6b0682 0x29441c589430266 0xa5e1c289d90522 0x6bc16f8bd91239)) (q (w 0x29b4528872d00ae 0x3a2410483df0682 0x20645dc850107d2 0x1cb401982f71596) (w 0x29444a1813306ea 0x15fc022838513b2 0x1a6c36085d10682 0x12fc468800714d6)))) (q (q (q (w 0xa441c5863919aa 0x354401e8e3b0af6 0x25cc14b8a2f022e 0x15e04288f4808b) (w 0x1c53580450a46 0xe0a022c29114a2 0xe140228a61046a 0x1c53589730712)) (q (w 0x33542418e3a808b 0x1d944b98d51184e 0x1a6c39f80450f2a 0x4ce0998b86808b) (w 0xca022c22b0089 0x1b6c12f42358602 0x97e5b0835105b6 0x1e1214bcaa30749))) (q (q (w 0x1a040c342af9e1e 0x5742168256830f 0x38a433f86a30b9e 0x18b454042b78e3e) (w 0x16c42ff42bd8c46 0x152414142c58b5a 0x1c7458f42838106 0xb56078836c859f)) (q (w 0x36ba171c95d0761 0x19443498a25130e 0x1b1c361861f07de 0x4ac17582ab114e) (w 0x1aac38585210066 0xbae2d288970e6a 0x256474a85ab1861 0xb8c2fe88a905d6))))) (q (q (q (q (w 0x219c42f80271116 0xf3c235847107b6 0xec40f581ed0496 0xca0f6c5a5112e) (w 0x169c0f142418482 0xf820f1c1ed0762 0x190c38c8a9f059a 0x21ac01289890d56)) (q (w 0xec42d2889703c6 0xac405e843e83db 0x164363840f0b8a 0x193c225847106a6) (w 0xf9c20884bb0ab2 0x262400381ed07ca 0x225c0f1886b004a 0x92c35686ab0b4a))) (q (q (w 0x257202cc3b104a2 0xec4356841106a6 0xc4445540bd87ca 0x2f4512886b00b2) (w 0x88c1a2836e83c7 0x1cac442898d1982 0x23044538eed0f32 0x2f451281e30276)) (q (w 0x1aac43583e507ce 0x16445583b10772 0x263444b880b017b 0x1d14776413b8762) (w 0x4ea0f1c6190e9e 0x4ee02c88ab0f32 0x2f40198e150d55 0xec444b813b1312)))) (q (q (q (w 0x4ee3288032817b 0x22ac01387991115 0x281a05ec0bd00b2 0xc6444241ed8256) (w 0xec401980bd1312 0x92e0578884817b 0x1aac4c68b290065 0xec405e8ce1076e)) (q (w 0x289402c88ab0f32 0x31c401940598496 0x217c38881e3039e 0x14a456780590566) (w 0x24ec04388ab0362 0x262205ec8970b66 0x230404780bd015e 0x25aa05ec88b12ba))) (q (q (w 0x2f644580bd1092 0x1c1430e88031149 0x95c42f82b703de 0x34a460e82dd1666) (w 0x16cc3a0893b006e 0x28940138535112e 0x6c55181b7015e 0x1d7c6c988a7030e)) (q (w 0x114c1da83b702fe 0x22ac355871f017a 0x379a0bfc88b010e 0x1164229817f010a) (w 0x5fe44280bd089a 0x5fc47b82830065 0x2f4229844d08b2 0x6c40e741879116))))))) (q (q (q (q (q (q (w 0x16cc180893b114a 0x22ac07888850066 0xb3c42f861d0b4a 0x61c454852f00b2) (w 0x28941db8cdd114e 0x23dc35588170f42 0x2f4229844d08b2 0x5fc43587151116)) (q (w 0x143411a8140830f 0xecc44287410b66 0x222c22c88f7076a 0x15ac05e8453089a) (w 0x61c208817f028e 0x22120a0c74b0b72 0x5046f38187810a 0x2f4229844d08b2))) (q (q (w 0x11642d288f68283 0x5fc05e8453089a 0x262c44581411156 0x2f4229844d08b2) (w 0x78e25d82ca8283 0x2e6205ec0170179 0x1e7401a42518c0e 0x7360e6830e806b)) (q (w 0x1362141c4f7011d 0x112c09342b18982 0xace2a68c4e824f 0xc220c9c4b90325) (w 0xe2469442b78e5e 0xb3e2908f1a8597 0x142160c7150581 0x35406940518e86)))) (q (q (q (w 0x356289822881a7 0x10620fbc53503ed 0x74c19c42298a2e 0x3de07b815885bb) (w 0x15a20acc73f05fd 0x187411042e38e66 0xbae38683308443 0x2a2176c71f09fd)) (q (w 0x1c7c13140a98a6e 0xbce3978c8884c7 0xba170c53705c1 0x153406c402f8e62) (w 0x6560ca819681b3 0x187c26485130eed 0xbde1df808f0e1a 0xca151c2a30065))) (q (q (w 0xaac01942a98552 0xbee31a80328557 0xca17fc64d0065 0xab401943018c82) (w 0xa6e14d8032855b 0xca11ec23d0065 0x20c019422f845e 0x1e603c80328107)) (q (w 0xca038c0710065 0x8fc019407780ee 0x8e611c8032847f 0xca10ac2150065) (w 0x1fc01941ff83fe 0x1fe38584428067 0x2212014c7330051 0x1d7c0f781570596))))) (q (q (q (q (w 0x77435583b70e82 0x116447b83b50282 0x2f4226817f08a6 0x169445541419116) (w 0x7940fc85f082af 0x7963cc814082ff 0x22aa086c10d0c25 0x1d1c08641e583ca)) (q (w 0x5043cc8156821b 0x92e1258a2482af 0x16ac49d415782ae 0x18ac36881af0607) (w 0x2894391872d10be 0x1484036839509e2 0x219c45780df02ba 0x2cac2798a1710ee))) (q (q (w 0x22a402c81d51c7a 0x225c0a0870f030e 0xe5a0aec6ab02ae 0x16ac49d81250356) (w 0x3a40ab88970a46 0x5041a781871152 0x1bbc09d87568613 0x1aac02c871b1a8e)) (q (w 0xc3c1848a24861f 0x61c0ae81110036 0xa1c42f415d910a 0x189403e862b114e) (w 0x1cb443386ab1c06 0x1a4203ec157112e 0x26436286c30216 0x130415880c90172)))) (q (q (q (w 0x19445781930556 0x54400d81a9035e 0x228c3ea8ed7029e 0x16ac49d812500fa) (w 0x5043b586ab110a 0x15342878157112e 0x22a40ae854f144a 0x34d4667401b830e)) (q (w 0x140c1ac86d907d6 0x20fc1d38125192a 0x1cb40c388a90282 0xc0c3158157112e) (w 0x6c076886710be 0x226c55281871152 0x289403e8899155a 0x574287854d0a9e))) (q (q (w 0x2cec55b88a68173 0x131c1da81e903d6 0x2ab405c872309f2 0x1aac03e8899175a) (w 0x143c0ab889700b2 0x153c512854d10ce 0x221400d80df02ba 0x16639185f28037)) (q (w 0x289200dc01b03c9 0x6e442801b015e 0x225c0a0802504c1 0x92c00d886b02ae) (w 0x6c05288848037 0x133c4f0888e80fb 0x21d4291817d0442 0x2e65568ccd07de)))))) (q (q (q (q (q (w 0x25c4207854d151d 0x55e38389c48283 0x29e43a8889f0721 0x4ca0aec72b1906) (w 0x8d412089e70412 0xf240f882ab0462 0x1a343d9882f19d2 0x384c03280210252)) (q (w 0x23c51381b119a2 0x226c5528a79024a 0x148c3a88899155a 0xc464185f70b2e) (w 0x1cc427e83cb147a 0x1f343e982c28043 0x4546f1417d8e5a 0xb6a026c04d07de))) (q (q (w 0x8e07681510046 0x24c22f85b51d49 0x8c52f8a8d1bc6 0xddc4a685af144e) (w 0x8c3d88a8d1002 0x380c45187bb0e12 0x289c52f85230e5a 0xf5417f8b0c830f)) (q (w 0x24c51e803108be 0x7cc6f1804d14f2 0x297c5468a2704b2 0xdea0f2c1f10796) (w 0x2b2401181e5030e 0x133c45187bb0e12 0x2ab4280868d0a06 0x5f43968e031132)))) (q (q (q (w 0x1fcc1078a5f0a46 0x8c3468a270f52 0x1c2444c8aad1592 0x1cb470188a30f76) (w 0x61e52f852302fa 0x2a4c71b851b14f1 0x3b0c23285d883cb 0x28f40f2803114f2)) (q (w 0x297c54683ef0126 0xb6c06f8de30796 0x131c280889b154a 0x289c28184cf0db2) (w 0x2ab456480230d1a 0x228c3dd87091132 0x148c0be872d1c06 0x9020bec18714be))) (q (q (w 0x1ec20c3c2a30212 0x252a0f2caeb138a 0x2bc4fb41e98b66 0xd4c4fc41eb800e) (w 0x1e844f6420f9512 0x3441a98a0113e2 0x17745b68d3e8443 0xa6c12b4259856a)) (q (w 0xfbc1ac42618546 0x28ec52e821d0537 0x19ec1ed85ee8563 0xbfe2698aee8587) (w 0x10041f4810d0755 0x1cfc2d5810706b2 0x41e55682070c32 0x9c077c0ef1479))))) (q (q (q (q (w 0xf6c39182ff145a 0xaac4f6410d8a9a 0x43425a867b0d8e 0x1b1a086c6190a9a) (w 0x19ec4fb83038556 0x186422784b5024e 0x201a184c10d0c4a 0x8d41d54107820e)) (q (w 0xec1d5430f968e 0x135c5d58175076a 0x13e41a283550dfa 0xc3c06f818f032e) (w 0x41c5c2892703aa 0x77c0f881ff02da 0x17ac2f8817f0e06 0x23fc01385cd1526))) (q (q (w 0x18b41848a5b14fe 0x113c225810d0c4a 0x154428783db05fe 0x1c8c30c8a9f0a9a) (w 0x1cf43548c428077 0x24a437781d5032e 0x112c06f80e909f2 0x154448082ff153e)) (q (w 0x7e42f5868503be 0xf6c39185cd0be2 0xec22781270c32 0x322086c54f0a9a) (w 0x1940bd81758552 0x1f4c0a781510352 0xad409582db101e 0x8d44f2810d0613)))) (q (q (q (w 0x240417f8a5d0a1e 0x7c40ef83bd0aa2 0x49c2f881f90e1e 0x1a1454a854d089e) (w 0x1c8c30c85cd0bd6 0xafc01d854f07b6 0x49c2e685eb0d0a 0xf6c3918619089e)) (q (w 0xc0c4ff410d8a9e 0xaf454884b50cf6 0x186401d8a3b021a 0x1b1a01dc54f0a9a) (w 0x202086c2ab0216 0x2064c48cf30d26 0x37c16d82b508c5 0x20443f87bb0e1e))) (q (q (w 0x1bb452e8781152a 0x30d20fcc5c70de6 0x7e2181c8d702f6 0x18c2f78e1d0212) (w 0x2a0401d844f0896 0x28ec1ed872305fe 0xc462a784750a9a 0x5ec1a781b50511)) (q (w 0x28404e892911ae 0x1e0406f8a9503f2 0xec28786f31c3a 0x1c8c17f85511202) (w 0x11d42a68a3b07b6 0x8e402c41f98a9e 0x11d41ed8a8103f2 0x118a02cc3110a9e)))))))) (q (q (q (q (q (q (q (w 0x12945ff81f98256 0x24a446b817b036a 0x28ec48080a1013a 0xc0c51d409d81be) (w 0x2ee41588c068143 0x387404e808110fa 0x17cc08986ed0b8e 0x434548805903e2)) (q (w 0xec287847508de 0x2a041f785511202 0xf6c39182ff14ba 0x1662a7854d1476) (w 0x4940d5816708c5 0x24a41a785ab1296 0x135c27c80df01fe 0x1c4342807d152a))) (q (q (w 0x12dc064847700f2 0x297428781db0552 0x24041ed872305fe 0xa6a040c54f0aa2) (w 0x143c04ecc07155a 0x143c05088311502 0x43651d8a8107de 0x292089c4b504f1)) (q (w 0x1661ed847700b2 0x113c02c89790219 0x29742a889010076 0x15341ed872305fe) (w 0x1662a781131522 0xfbc050809d1061 0x13e204eca3b1502 0x1c403e84d70202)))) (q (q (q (w 0xaa404080c900f2 0x1a140ef809d03b6 0x44c548805908da 0x297401d854d0a1e) (w 0x24041ed872305fe 0x2aa02cc54f0aa2 0x23ec5534081854a 0x153c4ff409d8b56)) (q (w 0x13c062405980b2 0x5ec243404f8192 0x2afc0cb8081068a 0x24a426b83b503aa) (w 0xc2406f80e909f2 0x2a5411a870f13ca 0x1a140ef81f103fe 0x18c1de817f0be2))) (q (q (w 0x143c22589ff05f6 0xbfc52e89890a9a 0x154448083db0e46 0x173422781270a9e) (w 0xf342af408180b2 0x1ecc309882f07d2 0x135c1da803f0436 0x38427c86ef098e)) (q (w 0x138406f814901da 0x2ac18489fe8157 0x28ec5118a5d1312 0x8d44ff40ab8e1e) (w 0x2ac080c9e5018b 0x77c0f881ff152a 0xef40bf85f10d0a 0x117c22582fb00c6))))) (q (q (q (q (w 0x49c39183db0ba2 0x16404085cd089e 0xf6c39182ff1202 0x153c2a685510a1e) (w 0x35dc4e940598076 0x2762040c9d713ba 0x33c27940ab846a 0x10f403b80331156)) (q (w 0x43629a8580819f 0x49e134828d1155 0xfe471d84a9086d 0x5264b98dfb1e62) (w 0x38ec534823116c9 0x2d4c03b85ad0f2e 0x16c46da89731156 0x14dc517852314a2))) (q (q (w 0x143c29785351482 0x28bc2918a51038e 0x5fe2978a410a6e 0x38ec0bf8dfb14d9) (w 0x294451785b10b5a 0x14bc29185371482 0x29a402289f282ff 0x1ae447a41b58f2e)) (q (w 0x180c535417f82fe 0xc2a0bfc17f038f 0x29b20efc73704de 0x7fe1a2834f1712) (w 0x8e6201821b0c29 0x35c202ec05d044d 0x16b471d42699ab6 0x1e5c5368dfb04f3)))) (q (q (q (w 0x2bc53582898b62 0x9e2146ca2f13e6 0xa3453482310182 0x432060ca2f0b62) (w 0xe1c43f87bb1bee 0x5243628a6d0d26 0x8c41f484270856 0x14dc517803114c2)) (q (w 0x24740ff80e90e56 0x1ae447a850f02fe 0x35c405380ce821b 0x8c42d887410b5a) (w 0x109c0868126814f 0xc45318b35014e 0x143c53480450556 0x29ac29b8a2f00ee))) (q (q (w 0xa2435c88f5015e 0x29ac29b8a2f0182 0x1ae447a850f015e 0x9bc3ab40a793e6) (w 0x28bc060c71b0e6e 0x2944291852114d6 0x1ae447a850f014e 0x290429781c6814f)) (q (w 0x29e35c88f5014e 0x902067c4cd1935 0x7cc2ec410d83e2 0x1df2093c70f0cea) (w 0x2a9445885d905a6 0x52636c86d50d9a 0x29a44f9829114c5 0x29a40188a2e82ff)))))) (q (q (q (q (q (w 0x298c59a86210c4a 0x19fc0818786838f 0x1a6c2d68e3b03ff 0xa262d8873f12e6) (w 0x389c38e8eff13e5 0x6d453683410512 0x10ea144c61912e6 0x9e2146c4410a12)) (q (w 0x43c4f982ab07ba 0x2cd430c89730e82 0x1894517862114d2 0xa5a087c28914c6) (w 0x1bfc15d83350352 0x15dc3c881ef1286 0x29043b2825703ce 0x38ec2f3867d0bbe))) (q (q (w 0x1ca43518b35038e 0x1ae453688f5036a 0x1d3430c8973004e 0x43c07541b588e2) (w 0x1b1c36289f3036a 0x6d64f982ab0c32 0x71c6cc86b90ac9 0x6d43628289021e)) (q (w 0x27cc30c874b0556 0x6bc15d80a4836b 0x1ae40f388f51286 0x43c0e38a511482) (w 0x12cc4f9874d0512 0x43e0da84bf11a2 0x18940dac28914c5 0x6d2087c10f145e)))) (q (q (q (w 0x43e0878a690c42 0x6d64b9816b0ae1 0xadc10483010c25 0x71e1a083ff0e82) (w 0x464091857511e9 0x2b54451881b038e 0x88c2d98943014e 0xd0457686e70dca)) (q (w 0x43c055897302d6 0x27cc534879714da 0x734168891c838f 0x31120e6c0df01ea) (w 0x29c1df81cd15ae 0xbb452041cd94c2 0x6d44b9816b039a 0x74415483a4839b))) (q (q (w 0x367c4688375123a 0x23d409180a91596 0x1f5458b8aa5039a 0x2b54451889b1036) (w 0x5ac2d98943014e 0x6d4530870512e6 0x8d44ec872f0682 0x43c0e38a2f045a)) (q (w 0x1e5c53689f30ebe 0x34b402b416b94d2 0x276456a88a31036 0x29c2478f2906ea) (w 0x1cac2d989430e82 0x5ac5318341014a 0x27cc534879714da 0x46478341b5821e))))) (q (q (q (q (w 0x24740748d9f1412 0x228c3ea834506d2 0x290208cc0a71c06 0x1c7c0d482f905aa) (w 0x46457683a50dd2 0x69452c828b051e 0x16cc4a18741070a 0x298c1a080a50e56)) (q (w 0x3c412f8aaa8233 0x364c63b8a4114c2 0x367c1bb8379123a 0x4644ec81231a5a) (w 0x206c3ea87bb154a 0x23d470188a31136 0x1c240da8e3b0d72 0x298c2d6872b014a))) (q (q (w 0x1d7c2d9894302d6 0x1e5c4f98a6d0682 0x43c0538a6514d2 0x1ed412f8a088233) (w 0x367c024837706f2 0x172409182b51596 0x228c3dd87d51036 0x226443a889b154a)) (q (w 0x29439787050ea2 0xdc45e8c5914c2 0x1d040bf87a31286 0x2994507875f0b66) (w 0x1abc08780a712e6 0x2ac1a0876b0232 0x1d0401b404980ae 0x326c0f98a6082d7)))) (q (q (q (w 0x34b461383770216 0x1d942d889431c76 0xa7c16586a30b66 0x3b448e8c4304ea) (w 0xad42db8bab01c2 0x206c3dd80a51bee 0x8d44ec87511146 0x283c1a2808511ea)) (q (w 0x1c0c053897314ca 0x114531872b14da 0x178c120417f8e82 0x19464d8231069a) (w 0x33441bb8a2f01c2 0x6a454382e1039e 0x9ec62083a511a2 0x8c1ba82ab0412))) (q (q (w 0x29945078acb056e 0x1f5440d872b0e06 0x228c3dd813d123a 0x69615a80a715aa) (w 0x298c0d281230c09 0x2ac0528057008a 0x29202bca6d02fe 0x8d44ec812b034a)) (q (w 0x1ae447a804514c6 0x6f468c833e8157 0x8c467c891d0b6e 0xfbc51780310556) (w 0x1d4445181a70f76 0x1cac38180a712e6 0x12c520804514c6 0x29b405586b911ea))))))) (q (q (q (q (q (q (w 0x46402b8a510b02 0xe8a022c049021e 0x1144f9404983ba 0x12e2d68cb2808b) (w 0x15e0b585b10092 0x29e00680130179 0x115420680830881 0x2f242518b188107)) (q (w 0x20e041854913da 0xcf443a8c4d05f1 0xdb406e8899139a 0x23a40458e03039e) (w 0x232449b88c30106 0xab434985b30592 0x1d0436386bf04c2 0x18742fb870509b6))) (q (q (w 0x3d44fa85c90e56 0x20e4f785271222 0x8ac2d681ff1965 0x22e2d887410d36) (w 0x1524630857d1399 0x23a43dd8875026e 0x13941b7884d1086 0x20c14a83b907ca)) (q (w 0x1724395861d00fa 0x3d41a2852713ea 0x20e4f789110b1a 0x2f2446481b91631) (w 0x20c24a84b30972 0x2ed448880f50b1a 0x16c408186930d46 0x1d04024867f13ee)))) (q (q (q (w 0x1492041cd2b13de 0x16340d681830fb6 0x11dc488808d01ea 0x19fc35186bb176a) (w 0x2361a28d2b13de 0x2ae07a858d1631 0x3284000841b0891 0x25d443a88370262)) (q (w 0x2264450875d162e 0x2b5415a815f1136 0x22cc07d8e8f01ba 0x23240d980ab1222) (w 0x99436184950972 0x24dc0468c1d06ea 0xdbc47485b3026e 0x8c44f683e51792))) (q (q (w 0x2e3429383450106 0x19fc02489ef0f0e 0x136c3a0845f1a56 0x1c144fc89e900fa) (w 0x27dc2e4872b0c3a 0x16c402589f50116 0x2202000c0a702e2 0x20dc65081f30836)) (q (w 0x2c5c271886f10ea 0x172444d88991142 0x5ac5b4404b877e 0x600080a70107) (w 0x1f400085ad0031 0xcc14640018b62 0x3c32f83d30462 0x35f2019c5b10b5a))))) (q (q (q (q (w 0x17240c58ec30836 0x27b45e48ca113ee 0x20dc04189f513de 0x228458b8aa510ea) (w 0x2a5c3a8889b1132 0x117c69580331462 0x16c439785ad001e 0x3ac00080a702e2)) (q (w 0x1143ce8799004e 0x3a019c0030e12 0x2734041808d8b5a 0x405385b10066) (w 0x1143cc802701d6 0x2ae1128e028067 0x2fa43df849d0b79 0x48408d8b1710ca))) (q (q (w 0x1b4444d88a10096 0x3b744748e0303ee 0x149c07a858d035a 0x332c4f789110e56) (w 0x27a44fa89f7085e 0x34ac22f8709003a 0x16c42d6800f1e3e 0x16b40078083014e)) (q (w 0x16c401982e70ea6 0x3ac00080a702e2 0x1143ce8799004e 0x74024808c803b) (w 0x9c07580010b62 0x1e1a00ec0450f32 0xce33f808b02d6 0x400e85ad001e)))) (q (q (q (w 0x29c01380eb0b62 0x52000c0450f32 0x762d885ad0066 0x20c019c5ad0029) (w 0x9c07580010b62 0x1260228799014e 0x2444135858d0155 0x149c4e684311dba)) (q (w 0x2f2466b404b868a 0x36c22f84b30cee 0x220c2d68bb5002a 0xb040f980e71222) (w 0x1eec5528bab18c2 0x12c56a88a31136 0x1d043af8787068a 0x1cac38289e9007e))) (q (q (w 0x27d400e89f7085e 0x7629380a70b62 0x16c400e867f0065 0x82c4928284803b) (w 0x1ff4140821104ee 0x21d40ab83470f56 0x7cc40d8b170626 0x3dc451889b1132)) (q (w 0x1cac15a8ad500ea 0x72025c0f50b92 0x34ac019401d82e2 0x15c10240838b62) (w 0x12404189ef003a 0x1e7401380eb0002 0x60228799014e 0x2d843e78b67168d)))))) (q (q (q (q (q (w 0xbc43cf837706f2 0x96c0d88123195a 0x279c15a80851206 0x1c1c2938a8d046a) (w 0xf2c2d9894d02ee 0x73c12e401d89c2 0x149c481825b0093 0xf2c2d9894d0e0e)) (q (w 0x742dd808509c2 0xa200ec79919d2 0x82c40d8a7918fa 0x228c44d810b0462) (w 0x48c0e7875103ae 0x10445f81b113ce 0x1a6c541872b003a 0x1b1c36186190d26))) (q (q (w 0x149c01f8a8d144e 0xf2c2d9894d0e0e 0xa63cc8ce909c2 0x10445f80a913cd) (w 0x25343838587003a 0x33a427083cb0b66 0x1b02020c799147a 0x2364020869b0456)) (q (w 0x1e6401484b30972 0x16b42d880148053 0x427083cb0052 0x10ea014c0450f32) (w 0x1adc019847100ee 0xf2c0048b530d6a 0x2600880a709c2 0x16b400a8231184d)))) (q (q (q (w 0x13841e580090023 0x45c01940098f32 0x161c00e80a48083 0x399a00ec79919d2) (w 0x54341813f17ca 0x2400e869b0b5a 0x13841e58ce9014e 0x101c14940578f32)) (q (w 0x7412482cb043e 0xa42d8800900ae 0x13841e58741014e 0x1143cc800119d2) (w 0x40228ce90556 0xd2c1e085f48013 0x2c5c18984e502ae 0x12c56a80751136))) (q (q (w 0x2a0c2c380a501ea 0x149c01f8a8d144e 0x279c51e892b03fa 0xb1a00ec4e1046a) (w 0x8ac10d85ad080a 0x1d04155801d0d36 0xca00ec4e10796 0x12c53c802987ba)) (q (w 0xf2c01f8a8d144e 0xce118872909c2 0x29401980290b2d 0x1ca44f380411506) (w 0x741558231046a 0xf2c00481fd1256 0x1e6405384e10a4e 0x26022800119d2))))) (q (q (q (q (w 0x7c4042827f1205 0x4bc444401d8482 0x11fc0088699062a 0xadc45c86930422) (w 0x177400e820902ba 0x206c3dd8aa510ea 0x2b54451889b1132 0x104401f8a27056a)) (q (w 0xaac118872900ee 0x240a008ca790c3a 0x1e6429a8029810a 0x824675403399d2) (w 0x240c661801d129a 0x33e440d87bb154a 0x24ac451889b010a 0x29c30e801115aa))) (q (q (w 0x8c420882ab007e 0xad43978a7900ee 0x8e2008c23513ce 0x29200ec2310d36) (w 0xc400e8a830022 0x334c09189028023 0x85402e82b70a7e 0x279c26987410412)) (q (w 0x23640548cd2803b 0x23641ba8c408083 0x330c4a680a91a5a 0x2eac07483451256) (w 0x228c3dd881b00ea 0x1c24312872b0ea2 0x90403880408097 0x3ac00e804b03e2)))) (q (q (q (w 0x279c451881b0312 0x21411a87511206 0x17dc15580a50e12 0x4451e86250e56) (w 0x1e746748a4f0066 0xde41b5401d8f32 0x334c0d881cf1a5a 0x206c07581f503e6)) (q (w 0x228c15a81890096 0x8d43a8890313ce 0x2a3451380a5010a 0x28f4312872b0556) (w 0x1e7467480330022 0x7cc14c40118f32 0x34b402580e106ee 0x48c3958a8d144e))) (q (q (w 0x29e464180108067 0x1e64527801d0216 0x9b402a82408023 0x86c71886c11b42) (w 0x2a0c34d80610456 0x33a43cc82ab0022 0x2602280010012 0x16b461385b11d49)) (q (w 0xf2c155869b0456 0x226c70180a48023 0x19ec53c818b154a 0x28f439585350cda) (w 0x29407886d0803b 0x12e446c80cb00da 0x16c4752801d0d8e 0xaac51e85870b5a))))))))) (q (q (q (q (q (q (q (q (w 0x1cac1e587070a6a 0x51c27080111506 0x25340d88048803b 0xaac1ee85970b66) (w 0x16b41e540418a6a 0x104752404989c2 0xf2c38380f10092 0x294155872909c2)) (q (w 0x762708011003a 0x294701803904b9 0x42c1188a79147a 0x2a0c395801d0c32) (w 0x14d427087070022 0x6c401981ce8023 0x2e04451881b0e12 0x14d402581f50e56))) (q (q (w 0x33a40c480eb19a6 0x1e6451e8b810a6a 0x29e4541825d0e56 0x1864085822b0462) (w 0x7667482ab0f32 0xce2cb80310b0d 0x4ac0918cd301d5 0x395436040398f32)) (q (w 0x89c0c385968083 0x54c03280410d36 0x3a417987d31256 0x2acc4a6881901be) (w 0xe2c1c4839d1596 0x14d41558375027e 0x279c15a872f0e12 0x9fc53c4041846a)))) (q (q (q (w 0x7c40368a3d0062 0x310c620824111b2 0x19410687bb154a 0x75c451889b1256) (w 0xcc70181f719a2 0x1a8c34d8a83044e 0x14d415580a70d26 0x8d44f3872f0e12)) (q (w 0x840c48e028093 0xc547338a830066 0x16bc2d68765129a 0x1b1461384831d4a) (w 0x14d415580410092 0x8611a89e70e5e 0x3a9462186a3184d 0x25342da85af11be))) (q (q (w 0x6dc06581b11256 0x8d44f380390042 0x51c15580a7003a 0x33a40048011149e) (w 0x29402287990002 0xa4022800119d2 0x40228ce90f32 0x260e78d608003)) (q (w 0x1e6405381fb157a 0x1c1c06885310822 0x56c2d989490362 0x43ce89fd1b12) (w 0x22008c0f1008a 0x10440788011040e 0x6c438380d10a62 0x36240ad85b31292))))) (q (q (q (q (w 0x114000879d13fa 0x1e744fe88ff014a 0x27f40428001008a 0x26022879d0002) (w 0x30b42d680b715a1 0x11c41ab81728023 0x88c4f58ad10f0a 0x1d0400ec71f0ebe)) (q (w 0x208c2e7823509a6 0x56c0048a4b0022 0x29c00089fd1b12 0x6022879d0f32) (w 0x401385a501d5 0x5400c807c8013 0x16940004021801e 0x19f415186c68053))) (q (q (w 0xa408240338216 0x2c9201cc0010e96 0x3ac1f7851f01f2 0x27b44fb86250052) (w 0x2d2c00085ab126e 0x108423480b88083 0x1ac441b8d35083e 0x22845528aad10ea)) (q (w 0x18941f7889b1132 0x36c41ac40458b92 0x1c0c31285ab126e 0x28044fb88e907de) (w 0x402085db13da 0xa422280eb0012 0x153407981408083 0x32cc1e782310062)))) (q (q (q (w 0xa402085a70b3e 0x1d2c15f80010072 0x2f6c01540418012 0x23a2015c69b19aa) (w 0x27342a8824305c2 0x1be402888c909e2 0x1cf401582ad0dca 0x8ac6138bdb00de)) (q (w 0x1c0c4ae873f0d36 0x16ac49b8c131402 0x1cb401c89ed02da 0x32cc25a85a501d6) (w 0x4020859f0b4e 0xae004874b057e 0x172c220822f0c21 0xccc659854d00de))) (q (q (w 0x2cc2d285a7020a 0x1cfc01584bb0c72 0xafc020859f0d36 0xae00480010e96) (w 0x292a01cc00901dd 0x3ac1e580250f2e 0x1694020c0090002 0x2406b40498002)) (q (w 0x146042802a8097 0x156541818913cd 0x1e5c53f818913c5 0x3ac2228e0300aa) (w 0x14402585370052 0x29410380390012 0x8d401540558056 0x4d40be405580aa)))))) (q (q (q (q (q (w 0x398c13d8899155a 0x228c40d812b056e 0x214025851f15aa 0x2401580e313ce) (w 0x15e01c802901d6 0x9ec346804d0a01 0x1f545568e63056e 0x147c45188991036)) (q (w 0x41c187404d8256 0x17c444881f101be 0xec39185cd1e32 0x1347018619157a) (w 0x167c2ff80510096 0x12401580010b4e 0x1d2c6eb800300aa 0xe401480eb0a3e))) (q (q (w 0x29402b879713c6 0xe601582350056 0x3c00c80150035 0x23e42db8920801f) (w 0x167c00740159506 0x276c00cc113001f 0x239c4e989dd008a 0x169c00186af13ce)) (q (w 0x21407585db0ea2 0x4004802b0072 0xee01484450e12 0x3a022c1d51765) (w 0x24a026c0010b4e 0x133c51a88ef0046 0xc8c280850307de 0x2ab445187bb0faa)))) (q (q (q (w 0x1c242ed87511132 0x1db202ac45f056a 0xe944698cf9047e 0x544a381d50152) (w 0x154519897b11f2 0x13408985ab0486 0x1d4445187bb0076 0x3ac2ed82ab088a)) (q (w 0xe404287090052 0x5600080090056 0x169c00a80191461 0x56000802b0072) (w 0x392c73188550101 0x228c44c881b155a 0x3ac2ed84450ea2 0xe2c1ba87090052))) (q (q (w 0x12ac00740198056 0x6451881130066 0xe40428015027e 0xac05280010056) (w 0x309c2558020801f 0x167c11582ab19aa 0xe400780158d36 0xac11a80010056)) (q (w 0x34009801a801f 0x9144784019802e 0x169407580250082 0xb92014c001001e) (w 0x12c11882ab0b3e 0xac01482b300a2 0x112014c00f0002 0x1b14351802b0f26))))) (q (q (q (q (w 0x42d280410976 0x16ac1014039801e 0x3f4109812b0072 0x293c35782310556) (w 0xac00485b90082 0x148c01280190822 0x42d280eb0052 0x167c0104029801e)) (q (w 0xee15985a70073 0xa600780010052 0x239c4ea86d7121d 0x148c101404193ce) (w 0xf2c04f8089004a 0x19b402085a501d6 0x8c415580fd1b16 0x104400480490d5e))) (q (q (w 0x7640e581d5001e 0x96000802b0052 0x20f430c80d91749 0x12c3cb894d1256) (w 0x64208800901a2 0xa40ec81cb03aa 0x3c2d280eb0056 0xf3c01c40098002)) (q (w 0xaac39486c51b32 0x2425d823b0462 0x401285a50a9a 0x29400c800f0056) (w 0xde41a840018056 0x2b42ff400986ee 0x3e02780c70136 0x3c25b84ad0bfd)))) (q (q (q (w 0x16b433f8020801f 0x9605880208033 0x5c006801300f9 0x4e0918af8801b) (w 0x8200bc1271935 0x8ac61385ad0b62 0x1eaa014c2ab0d36 0x23a2002c7f5000a)) (q (w 0x1aaa015cccb0362 0x6a01cc07100f2 0x1c403c818f02d2 0x6e156876d0136) (w 0x23fa020c00d1045 0x72024c8f50b46 0x34ac02080110b9e 0x7600684d30e82))) (q (q (w 0x72025cf1916ed 0x634478401d846a 0x14604d8174809b 0x6fc3b68025018d) (w 0x942578020804b 0xb6a012c2ad0eda 0x2b7202ac2d916e2 0x9200cc5b10032)) (q (w 0x15e0328025837e 0x8202ec10b14ed 0x1b0437986a5077a 0x34ac19040618d8e) (w 0x186c0058a3a80df 0x34a005ca81057a 0x2332038c0210b9e 0x16c42d683071686))))))) (q (q (q (q (q (q (w 0xb1203ac53b12fa 0x1d7c131875f18ee 0x1c203bc53d09a6 0x9a469083af079e) (w 0x1c6c15c80e50222 0x161429e8d0d1b2e 0x1c639d800709a6 0x2fc00780970495)) (q (w 0x82007c03903a6 0x25e400780c90136 0x2802007c03903a6 0xe64f789f30b16) (w 0x1866a6867900c1 0x273415a81230431 0xd144f7852909ce 0x258c03b802b1996))) (q (q (w 0x13203bc0af0032 0x1dc4748d7900e2 0x21b43e7404d8e2e 0x48c0b3814f0ef6) (w 0x14cc30f84e7139a 0x844fa83cf13da 0x16c41dc80df1e32 0x34340158ccb0b5a)) (q (w 0x27dc01c870f0b0a 0x152010c0071402 0x2bc010403996ce 0x15605788e88043) (w 0x86301804d0042 0x3534085876100c1 0x13600681c50556 0x27aa030c02d0799)))) (q (q (q (w 0x1bc008c011003a 0x844ff871f0ebe 0x9f4332401d801a 0x68417480470652) (w 0x7cc39980090346 0x1f845588bf50286 0x8643e787cd16ce 0x6c415a81230026)) (q (w 0x1dac544823513ca 0x16344948d79108e 0x256c2d9894b13fe 0x2404535801d149a) (w 0x29ac6c880098042 0x264261401d8042 0x1b0413982c3090a 0xd9433e81090066))) (q (q (w 0xa5a019c10b0556 0x1bec6218257030a 0x12c03186a30f1a 0x16b42d8867b184e) (w 0x42c0198aa30642 0xce00682ab00ea 0x2acc1a48379169d 0x48c224826702ce)) (q (w 0x99c1a68166808f 0x11e0918449008e 0x12e032819302f5 0x11c1f6849705e9) (w 0xad4091873305c6 0xc8402584630362 0x160c2c78a231512 0x16cc4a589011a6e))))) (q (q (q (q (w 0x28ec0198a770c3e 0x29342c9892900ea 0x29ac0048a950b16 0x27fc00e80291502) (w 0xf041fb40098042 0x2b6c2d28008803b 0x1ffc24d85bc8013 0x3c4426583c510d2)) (q (w 0x304464b82190faa 0x32b4091801306f2 0x29344ad8701108e 0x16cc0208eff1296) (w 0x2a445118a890012 0x3415a80e9036e 0x36344808a6b1252 0x862318a6b1522))) (q (q (w 0x29345a4875f0021 0xb45fa4011801a 0xd2c5b38ab11936 0x325c3e787cd099a) (w 0xde41bb8c110432 0x252c65681231b3e 0x4438a85290b66 0x288c5448009056a)) (q (w 0x118c54080e9036e 0x844948a6b1202 0x465358a911b1a 0x32b43e783790071) (w 0x16cc4a581b10026 0x5dc5448009056a 0x1c54535895b0ed6 0x446c98a4d01e2)))) (q (q (q (w 0x2a446c684631202 0x1c7c026401194d6 0x2ac40678c108043 0x9641bc83770696) (w 0x2acc10c87cd0e26 0x48c6cf8a77149a 0xdc4a58c591712 0x243a085b30ebe)) (q (w 0x3a40db8a231512 0x3439982b51252 0xbc409181e88067 0xcc54a870f069e) (w 0xad449480e9036e 0xde6fd83208067 0x7c64d80910f7d 0x8341bb81610296))) (q (q (w 0x6040c181230416 0x1f744a58ceb1a5a 0x203c2d98ab10fa6 0x2a541a7813d100e) (w 0x34dc299895b006e 0x2415a87330066 0x3a40db8a231512 0x29ac54084631252)) (q (w 0x4401480111202 0x2acc1ba8caa803f 0x28a019c1230362 0x199c0ca83e3012e) (w 0x374c0108145104e 0x37c0788a4d05ae 0x2a02010c1e106d2 0xce01987330052)))))) (q (q (q (q (q (w 0x8c41578d811afd 0x14a469b895b1692 0x252a01bc00d0a1e 0x840f085b30066) (w 0xaac00f8369006e 0x118c4808a6b0022 0x64c11f8c268043 0xd241a687fc8067)) (q (w 0x6c47798a3a806f 0xb40f2403991ae 0x1d40328a4d1932 0x83401c82310482) (w 0xb6c67581f10412 0x2ac44348c411002 0xdd41bc8b67162e 0xd343e787cd0faa))) (q (q (w 0x53c55983450692 0x288c544800902ce 0x6c415a870f0556 0xa454087330246) (w 0x1f5443480388053 0x28ec09188d709de 0x1a8c01983208073 0x341558c411886)) (q (w 0xcc6408aa28067 0x293403a803903a2 0x2401480df01e2 0x256a014c00d1296) (w 0x16cc0148d3700ea 0x7c0088a6b1202 0x27fc2318021152a 0x3a41008df68023)))) (q (q (q (w 0x1694008401f869e 0xf0426e801c8023 0x860068aa2803b 0x310a014c00d06fd) (w 0x3408b4033801a 0x1060068d508073 0x93a026c00d19f1 0x3411d4063801a)) (q (w 0x1c6006839e80df 0x11203ac00d050d 0x48c00f400d801a 0x4656d8010808b) (w 0xfcc090806717fd 0xae057802a80ef 0x2d9c1df84cd0239 0x48c3e78c971822))) (q (q (w 0x12f4009c7150026 0x27dc00e8ccb00ee 0x1c05789e902de 0x12840088009012a) (w 0x143c015801d8776 0x2f5a03bc0110a7a 0x25203cc011015e 0x14f403b807d81e2)) (q (w 0x15400840778022 0x4203bc07700ab 0x1dc040c9ed015e 0x20e3cd8a3c80ef) (w 0x1de00880770921 0x98a042c2331799 0x72044c75f09a6 0xac042808900fa))))) (q (q (q (q (w 0x14cc03b80110e76 0x76040805500f2 0x7600e81550021 0x42015c31b17ad) (w 0x11ca00ec01d049a 0x151c1378b050b4a 0x76008801d015e 0x6605780191401)) (q (w 0xbac64b802d0025 0x3c40d8812305c6 0x27a44f68ccb056a 0x23a44fb84bd13de) (w 0x1c1288019015e 0x240aa813b17c2 0x12f2004c01d0022 0x27d449b852900fe))) (q (q (w 0x8844f489f713de 0xd4c00384fd041e 0x7245f086af0822 0x242d9864f0a8e) (w 0xd4c4f98011003a 0x242d286af0822 0xd4c4748011003a 0x1abc00880090822)) (q (w 0x26008824d003a 0x460048b2114b9 0x26446b817b1ce1 0x206406f81970fa6) (w 0x398c196894b06ca 0x4e1ba838b0042 0x1f4c5dc80230b29 0x6640a881916ce)))) (q (q (q (w 0x2974095821d0025 0x3a40cf40138012 0x184033841c803b 0x4545d5800503e6) (w 0x214c3ea87bb106a 0x14043e3882d10ae 0x126442c885d10b6 0x9ec3fc859b07d6)) (q (w 0x641778e630186 0x4ac00e82b50e1e 0x8f4354800c800b 0xfc20581590c2e) (w 0x37dc1bc80e11bc6 0x8242e38e63022a 0x1b7c40d87d50f76 0x15bc42b88510676))) (q (q (w 0x7540028c950026 0x252c22f801d1252 0x4ac2d585a7193a 0x288c4f28dd7056a) (w 0x28ec5488a5d1512 0x1cfc3878009043a 0x162708a6b1502 0x1200cc0591121)) (q (w 0x1de43b78901046a 0x2a440048a5d006a 0x6bc1298462800b 0x24a44a582dd11ae) (w 0x159c07885990b56 0x1de45358005149a 0x27fc5488a5d006a 0x444808009043a)))))))) (q (q (q (q (w 0x133c1f58046800b 0x6bc56382cf013a 0x2a2451188d702f6 0x4ac6eb821d1476) (w 0x252c0048a5d13ca 0x8664e845f0b56 0x349c07f82a9001d 0x24042cf8c9d0042)) (q (w 0x102c62e400f83aa 0x1aa414e8217009e 0x3c04d80130066 0x76c4bc801d1252) (w 0x167c64e80211296 0x1c3c10e85ab0b4e 0x297448089e50256 0x3c49440138012))) (q (q (w 0x27fc0098345069e 0xd45358a810022 0x3e0048a5d1522 0x3c52680f1187d) (w 0x29744f28dd70256 0x1c3c4808009043a 0x27fc11a80050022 0x297401a8ae4800b)) (q (w 0x29da007ca910012 0x32743fe801903e6 0x3843d5800f0186 0xd146fb8bab01be) (w 0x24a415481d1074a 0x45409e80a106ea 0x1f543dd88351cc6 0x1ec42b88531036)))) (q (w 0x2a24511803514d6 0xad4008870f13fe 0xdc410589530256 0x2452e83ef043a) (w 0x28ec54886231202 0x7c9e5000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,1491011),(2,74962256154065885828268085),(3,2040039),(4,14429388853),(5,9150621005580275163241),(6,8301904132362797957277),(7,614090802893939289491950731317),(8,136347764326453),(10,132506655137985),(11,146465473580218195270801490466677927120467666850549134453364637700),(13,596749062287482804495986073653),(14,2535519096039289704697158955114518),(15,309501634506863772821818097672),(17,6247675439408809938029185572454405),(18,8892312515668482334856),(19,2072663),(20,106115691282591),(21,1135044011402403937),(23,6937277362911205783907758458003481),(24,132506520821961),(26,136347025940567),(27,14610384314609596538926),(28,1085494517548261569),(29,123709353959584),(30,1085494517682479280),(32,132506654875825),(33,1121523865665142868),(34,309501634506863773921598185480),(35,93546884545815113971362315587717988171233438927626246),(36,1135039062526328856),(37,5030634330769377640591696519700489),(38,72846340947958439605567645),(40,62871706654313637550891144),(41,139104865665144),(43,8892312515668482334729),(44,8449622214986440482936),(45,309514329519489523862856769561),(46,1117025214376378468),(47,1117024657037074519),(49,1085495069048840375),(55,1085494518890438849),(56,623994626140793147029368316061),(57,9298276031765579112568),(58,8892371100950370779329),(65,1135017064844238920),(67,16980385985),(71,8322211925),(78,5030594690994314293510123682996232),(82,1581108),(87,2040001),(90,136904298790984),(93,26599578080272879938904084),(96,136903694917833),(97,11437373171306787676191),(98,16644497528),(102,130869245464505973024653331),(106,287233222164179615408371974164),(128,16643981366),(134,1044931881714384933),(138,84628054328772926644600837),(142,51177306289149382257757807293560307716),(143,35666558697419294980079635),(147,107599010100150317097590829),(148,12618036865563302764551),(150,129660504112334830194294803),(153,15237406969483745345567),(156,2292169807874265781643837184401433),(157,16712081641),(158,11363757328498918924313),(164,8458074322377402419131193340895253),(200,1080987619922878612),(205,93696104699460626004828187),(225,1013415480079400988),(239,16711852233),(241,123709689569481),(245,2039910),(246,31133049917338538226163720),(252,9150454321264556449815),(270,1117010368754556953),(276,37782510923167361879416857),(277,16175145191),(280,16175145161),(282,1581239),(283,131949784735816),(288,1044931881714614408),(291,1806001728584532012),(297,2535519104199723463555937063870484),(298,767611684758568444479169282054),(321,12544222867120810532889),(336,1085495618804056136),(339,8892375591354986143917),(341,16174817457),(342,16174686353),(344,846825948168123464490605076505),(358,16711950537),(359,391853301903335431),(366,1080987620123844753),(367,26599578012709539679510548),(379,3800484190580992712726),(382,124824837894019089818902550),(384,15638257865),(390,35666521794940442994188313),(405,13691781279),(406,287228385538451353318900047892),(425,136902150586440),(429,37782178881774034973245469),(441,2039860),(477,16712073328),(481,124825465155385087263957014),(485,138552828133500),(504,250090486997141690403250184197),(522,9187564039925497331784),(530,106389051208817216424509457),(538,136905372639433),(561,136352394838070),(585,14647043593583743614985),(606,16711680054),(627,2039991),(631,10330613570575056158737),(650,1135039059707306038),(661,1013428677172764817),(708,8681180827412480487501765500149780),(721,1134990676565172248),(769,16711942240),(772,1135039061854789718),(787,16980582614),(838,12618104419557713322003),(840,1135037413527748780),(843,3210116305032505925652),(916,1085495067438293168),(953,136350113136736),(965,12618009843414641926169),(979,16913473660),(982,37782178872765186451062813),(983,126033542186047456325828627),(984,1823994134176776196),(986,14499438108649850052614),(989,3547445),(991,21763099804354644795244548),(1001,3514649),(1002,3547417),(1007,3547421),(1024,1819512527466643500),(1033,864777999537676313),(1037,3547447),(1058,26297272838395678129823769),(1074,3514721),(1080,3481957),(1082,3383655),(1122,31133086873891925379137543),(1126,1117012568181407864),(1150,886468435123296014099766763527),(1186,10330573015638421454853),(1217,1117003217701371920),(1362,3416421),(1363,26599578080260235085398024),(1364,3579060201952221798408),(1365,11363577188362450542617),(1366,3383639),(1368,3383607),(1369,2393542229418190921537392270819348),(1385,287233222348656069942127542292),(1389,1253496),(1392,126034501659974902866935813),(1400,9150233644883486449689),(1401,1116981226327769118),(1417,15827837887833285271574),(1419,3416405),(1421,128105990520932),(1424,136347764326487),(1429,1085491219751510161),(1430,983064),(1435,1035937327917416615),(1436,869291495843684413),(1459,3416373),(1465,2068969206700267029874852973559812),(1493,11363716799950899028004),(1500,3514711),(1501,26599578080272881348296729),(1509,16711598134),(1511,16711860310),(1515,138554572800097),(1516,846763051944345621),(1540,26297272838392927807021076),(1541,217903744076384856869003640854),(1549,2109588500407897883215809248149521),(1567,292188911514715843286486138900),(1583,1032478869355378396349382189109),(1588,869298093987987615),(1593,1117002664724062233),(1610,103367511418528140332621849),(1613,3456759802610970293228846808983953707041439748),(1614,136354543009912),(1633,869298093987979421),(1642,1085495069048963248),(1644,2353014557480190524965911041089556),(1649,136354877857879),(1667,103366958002694580072947734),(1671,1085491219550249120),(1675,15348127969073642995744),(1687,136905574121688),(1703,557138307346917708243730112532),(1721,12618036865563303256086),(1723,12618036865563303157782),(1733,8892393620598513279152),(1737,139102516682909),(1740,591805464962424588981524570308),(1749,137455128600766),(1771,136353804632183),(1787,11363757332347545362452),(1816,76171219011327288455594156),(1822,8892344070555641061533),(1824,262470492037476332790507159556),(1841,11437373172956055117849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c4422877915a5 0x2794095800f149a 0xfbc008870f1202 0x28ec002800914ba) (w 0x17c52e4005818a 0xc04220400f8012 0x754494801f00ca 0xec2a683cf0352)) (q (w 0x4e0048a5d0256 0x6bc46b898300a1 0x1eb434b89290352 0x293407884c90a2e) (w 0x32744a581e30026 0x3c53585ab0b3e 0x27fc48089e5056a 0x2a040138a95000a))) (q (q (w 0x3e062800914ba 0x2ac4438812d002d 0x201c406880f06ee 0x7c09e832d00d2) (w 0x4e449488d7069e 0x2bcc0ea81db01be 0x29ac01d81910352 0x2c53b85c9006a)) (q (w 0x2a445448a2300e6 0x4ac15a85f713fe 0x3c008870f0ed6 0x2404002800914ba) (w 0x1eec011811c800b 0x67442b80cd0faa 0x16ac4a586971ae6 0x4ac3988a23061a)))) (q (q (q (w 0x8a453580f10e1e 0x145c15a84c9118a 0x2aaa005c00914ba 0x21443dd8c5f0eea) (w 0x2c2e48d7310ae 0x1452684c90a2e 0x3c39880110256 0x2e480800914ba)) (q (w 0x29340788517187d 0x44387800b000a 0x3c39889010256 0x16080800914ba) (w 0x37da005c00900a5 0x1f345b382fd1672 0x1dca007c1510f9e 0x3a41a78253036e))) (q (q (w 0x2404004821d14ba 0x2a9c00d8af08027 0x3c2d580df14d6 0x7042d788cd0096) (w 0x87415580131252 0x2452e83ef1202 0x118c00285b51476 0x27fc540800b152a)) (q (w 0x330c115804c8017 0x16c49480750082 0x240410e800513ca 0x2452e8027152a) (w 0x4c11580628027 0x4e00589ff000a 0x4c53580150009 0x24040fc89ff0016))))) (q (q (q (q (w 0x2e0048a5d13fe 0x14744f2805b1641 0xe92009c00914ba 0x7041c58005009a) (w 0x240401880131252 0x27fc155800b0462 0x8a40474013800a 0x5c0098a4c802f)) (q (w 0x2452e890113ca 0x201c5568d728027 0x4ac1d283451556 0x343c52685170556) (w 0x24040048a5d000a 0x2bcc4f2838b0033 0x27fc540801314d6 0x31a2009c00b0332))) (q (q (w 0xa8415581c100e2 0x5c52680310822 0x279402d8929000a 0x240428e8027152a) (w 0xa200fc00914ba 0x1a7c466800d054e 0x168415586c5007a 0x293428b835b1252)) (q (w 0x29ac57984bb1a1e 0x9c1508a95003e 0x29744f282b50026 0x27fc00289010012) (w 0x31400584110332 0x118424b8e408017 0x60c2de816302c2 0x2a541a785930302)))) (q (q (q (w 0x534033806b004e 0x4945448a2301d2 0x252c48081b10a3a 0x360048a5d0016) (w 0x7c40f9805d0481 0x2a541a6870f1756 0x1940708d931936 0x53c08a82090416)) (q (w 0xad40618bbb1552 0x14740928a891446 0x2c4a589010362 0xaac0048a5d07de) (w 0x24a4231800513fe 0xa0c52689ff001a 0x1eec3ef8b1710c2 0x2144556881b0faa))) (q (q (w 0x240454082b110ae 0x28ec52e800b1296 0x47c5b9400d8012 0x14740928ab305be) (w 0x163c02340138362 0x1e2c64a85bd07d6 0x95440c8bb910ca 0xfc400987b50fe6)) (q (w 0x1d466a8a77092a 0x27946eb82b5059e 0x14740928a891446 0x2c4a589010362) (w 0x9c54a85f71476 0x27fc155800914ba 0x8d400680050456 0x3b4570400d93fe)))))) (q (q (q (q (q (w 0xfd40238c9b0ce6 0x3254346820b024e 0xf0c061878b11fa 0x2ac455688750266) (w 0x4943e787cd154a 0x172415a81b10a3a 0x52424f8d168027 0x140c2c786730f7e)) (q (w 0x21d41e1802f11fa 0x3844a28153155a 0x49428e8013029e 0x10943df401f8362) (w 0x54c01781290b1e 0x6c428e8125128a 0xd340f98baa8043 0x30c73183791936))) (q (q (w 0x218401088571036 0x2514070801f100e 0x1c4c0088013029e 0x5c526803114ee) (w 0x145448a23056a 0x24040d8851d024a 0x34208800b1296 0x2452e8ce31502)) (q (w 0x2f6455940118202 0x1d946d583750af6 0x13446686c104e2 0xe434d87291c62) (w 0x16c52689290062 0x4944f28dd7002e 0x252c48081b10a3a 0xaac00682310016)))) (q (q (q (w 0x9c54a800513fe 0x18c0048a5d0022 0x27fc00282310022 0xd3c00e400d801a) (w 0x3274025809c8023 0x24a451d83ef000a 0x2452e81250022 0x21c54a800b1296)) (q (w 0x24044ff800d14d6 0x49c0618c9a8027 0x206c55280ed01c2 0x82c00785c90c3e) (w 0x12c53b885710a2 0x327402c82b11776 0xad45448a231656 0x24a40ea8a3b07de))) (q (q (w 0x2452e81250022 0x235c4ff8087152a 0x252c4808013035e 0x140068a6b0016) (w 0x159c2958c9c801f 0x4c0d788d7001e 0x252c09280111252 0x21c54a89010016)) (q (w 0x29744ff800d14d6 0xaac54084630012 0x1400a800513fe 0x3e4ff800d14d6) (w 0xaac00c87930d89 0x75400284bb0462 0x24a40068a6b13fe 0x2c4a581250022))))) (q (q (q (q (w 0x2a54480800914ba 0x27fc0068a6b010e 0x1bc5408101001e 0x34535800513fe) (w 0x2cdc21f400f801e 0x279402280650482 0x92413682350356 0x252c6cc83cf0d22)) (q (w 0x143c0438a950016 0x293471e89290062 0xaac3628d8b0a2e 0x27fc0068a6b0976) (w 0x3c63980050462 0x1bc480800914ba 0x29740078c73000a 0x3453589010012))) (q (q (w 0x15cc0b2400593fe 0x1ec426887af02f2 0x2e12388010fae 0x189a002cadb0009) (w 0x3e002800d8012 0x2a0a008c0090c11 0x2ea009c8f900b6 0x4c1f7804901d2)) (q (w 0x2802009c0070a32 0x4a00ac51900b6 0x168a009c0050056 0x4400981b70056) (w 0x23fa009c005001e 0x4c549805b0056 0x1400780110a32 0x2f5a008c00f0a2a)))) (q (q (q (w 0x3c0088005060a 0x249c3cd892a8023 0x20a008c00f0022 0x3e0088a39001e) (w 0x3e00786030009 0x460028009179d 0x2401381df0795 0x4e008800f000a)) (q (w 0x4c0078411046d 0x1e9a007c0050c06 0x35da006c005001a 0x4ac4f689f70a42) (w 0x3a46fb8807155a 0x2f2c00380af069e 0x4e0088005001a 0x4a00cc4e70009))) (q (q (w 0xb34596800509ce 0x2112007c00f000a 0xfbc3878cd90ef2 0x7605780048027) (w 0x32007c00f1222 0x7e00286030f36 0x7e00f83bb0009 0x1c6c0578b1b1a5d)) (q (w 0x86002801f0a9e 0x232440984a51835 0x27b41f785ab05ba 0x7ac010861b015e) (w 0x3c00f80050a9e 0x644e680110256 0x27b400489f10a42 0x265968005015e))))))) (q (q (q (q (w 0x1400f854f0181 0x2600283bb0012 0x26004801d13dd 0x7ac5e580f10025) (w 0x340048011000a 0x2d40028b2d09ce 0x7c166801f000a 0x15c4644009800a)) (q (w 0x16243e984ef02a2 0x27e429081990b5e 0x6c405d400f8256 0x3e290800f126e) (w 0x19403680251191 0x660f680108027 0x6ec464801b0655 0x4c00c80090352))) (q (q (w 0x244400780df0b5e 0x27dc1f7876b002a 0x240088005000e 0x2eac156810c8027) (w 0x82c3dd88c9006e 0x19403684930412 0x1e2c5548bbb10ae 0x3c0708013126e)) (q (w 0x27341f780151222 0x744f989f713f2 0x1c29084e70006 0x14004813b0022) (w 0xe006870f0ed6 0xd4c4f6843513dd 0x2435780050006 0xc00e80428007)))) (q (q (q (w 0xe00280090276 0x444f980170979 0x360028003003a 0xd241a6820b0015) (w 0x302460588510782 0x336468380d5108a 0x3c4047871507de 0xad428b88c50256)) (q (w 0x240e184150992 0x1400389f713d2 0x273415a835b13f2 0x2e0088517011e) (w 0xf040cd87af0239 0x30244288819101e 0x341c58982f701aa 0x1cc4078871507de))) (q (q (w 0xad428b88c50256 0x12ec6a7400f8992 0x2c00789ed0ab2 0x440788009139a) (w 0x1400389f713d2 0x139c0068003003a 0xe0008b2d000a 0xc1b94005814a)) (w 0x400289fe8007 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  intro h20 h32 h64 h92 h110 h111 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,(R Z4077 u32 32),Z927,Z927⟩,Z1800,Z2616⟩,⟨⟨Z186,Z3810,Z186,Z186⟩,⟨(R u21 Z1143 21),Z4151,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1985 101),Z2794⟩,⟨⟨Z495,Z3937,Z495,Z495⟩,(R u92 Z1425 92),(R Z2192 u47 47),Z2946⟩,⟨⟨Z694,Z4008,Z694,Z694⟩,(R u127 Z1583 127),Z2330,(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z4096,Z982,Z982⟩,Z1843,Z2652⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,Z1219,Z2028,(R u127 Z2840 127)⟩,⟨⟨Z517,Z3954,Z517,Z517⟩,(R u92 Z1444 92),Z2232,(R u121 Z2979 121)⟩,⟨⟨(R Z747 u47 47),(R Z4026 u20 20),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u92 Z1644 92),(R u111 Z2412 111),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1038,Z4115,Z1038,Z1038⟩,Z1870,Z2683⟩,⟨⟨Z401,Z3896,Z401,Z401⟩,(R u121 Z1268 121),Z2057,(R Z2907 u128 128)⟩,⟨⟨Z559,Z3971,Z559,Z559⟩,(R u85 Z1493 85),Z2254,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z806,Z4043,Z806,Z806⟩,Z1727,(R u111 Z2468 111),Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1086 21),Z4133,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1909 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z462,Z3921,Z462,Z462⟩,(R u92 Z1325 92),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z619,Z3991,Z619,Z619⟩,Z1538,Z2270,(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4060,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1760,Z2574,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4082,Z936,Z936⟩,Z1812,Z2630⟩,⟨⟨Z192,Z3821,Z192,Z192⟩,⟨(R u85 Z1157 85),Z4156,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u111 (R u101 Z1995 101) 111),Z2798⟩,⟨⟨Z501,Z3942,Z501,Z501⟩,(R u92 Z1429 92),(R u111 Z2201 111),(R u57 Z2950 57)⟩,⟨⟨Z709,Z4012,Z709,Z709⟩,(R u127 Z1588 127),Z2340,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,Z4100,Z1016,Z1016⟩,Z1849,Z2659⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,Z1225,Z2043,(R u127 Z2850 127)⟩,⟨⟨Z521,Z3958,Z521,Z521⟩,(R u21 Z1455 21),Z2236,Z2998⟩,⟨⟨Z777,(R Z4030 u20 20),Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),(R u111 Z2417 111),Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3712,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1060 85),Z4119,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2687⟩,⟨⟨Z405,(R Z3903 u32 32),Z405,Z405⟩,(R u121 Z1280 121),(R u57 Z2067 57),(R u57 Z2914 57)⟩,⟨⟨Z576,Z3977,Z576,Z576⟩,Z1507,Z2258,(R u121 Z3041 121)⟩,⟨⟨Z811,Z4047,Z811,Z811⟩,Z1734,(R u57 Z2490 57),Z3410⟩⟩,⟨⟨⟨Z152,Z3764,Z152,Z152⟩,⟨(R u85 Z1107 85),Z4137,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1915 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z471,(R Z3925 u32 32),Z471,Z471⟩,(R Z1362 u28 28),Z2141,(R u121 Z2934 121)⟩,⟨⟨Z645,Z3995,Z645,Z645⟩,Z1542,Z2274,(R u121 Z3150 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4065 u32 32),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1765,Z2586,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4086,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1818,Z2642⟩,⟨⟨Z261,Z3830,Z261,Z261⟩,⟨(R u85 Z1169 85),Z4162,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u111 (R u101 Z1999 101) 111),Z2804⟩,⟨⟨Z506,(R Z3946 u32 32),Z506,Z506⟩,(R u92 Z1433 92),Z2224,(R u57 Z2954 57)⟩,⟨⟨(R Z720 u110 110),(R Z4018 u20 20),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u127 Z1597 127),Z2344,(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1023 92),Z4106,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1857,Z2675⟩,⟨⟨Z335,Z3874,Z335,Z335⟩,Z1229,Z2048,(R u64 Z2861 64)⟩,⟨⟨Z529,(R Z3963 u20 20),Z529,Z529⟩,(R u21 Z1467 21),Z2240,(R u57 Z3013 57)⟩,⟨⟨Z784,(R Z4035 u32 32),Z784,Z784⟩,(R u101 (R u65 Z1692 65) 101),(R u127 (R u111 Z2425 111) 127),Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1065 85),Z4124,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1892 101),Z2691⟩,⟨⟨(R u65 Z437 65),Z3909,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨(R Z589 u28 28),(R Z3982 u20 20),(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1524 u32 32),Z2262,(R Z3076 u28 28)⟩,⟨⟨Z817,Z4052,Z817,Z817⟩,Z1750,Z2541,Z3436⟩⟩,⟨⟨⟨Z173,Z3780,Z173,Z173⟩,⟨(R u85 Z1112 85),Z4142,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1937 101),Z2765⟩,⟨⟨Z475,Z3929,Z475,Z475⟩,(R Z1366 u28 28),(R Z2164 u110 110),(R u121 Z2938 121)⟩,⟨⟨(R Z668 u69 69),Z3999,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,(R u37 Z2284 37),(R u64 Z3162 64)⟩,⟨⟨Z883,(R Z4069 u32 32),Z883,Z883⟩,Z1774,Z2591,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z4090,Z971,Z971⟩,Z1834,Z2647⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,Z1213,Z2017,(R Z2830 u63 63)⟩,⟨⟨Z512,Z3950,Z512,Z512⟩,(R u92 Z1438 92),Z2228,(R u121 Z2974 121)⟩,⟨⟨Z724,(R Z4022 u20 20),Z724,Z724⟩,(R u92 Z1633 92),Z2348,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1030 92),Z4110,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1866,Z2679⟩,⟨⟨(R Z352 u69 69),Z3881,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),Z2053,Z2889⟩,⟨⟨Z546,Z3967,Z546,Z546⟩,(R u85 Z1482 85),Z2250,(R u121 Z3027 121)⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,Z1712,Z2435,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,Z4128,Z1076,Z1076⟩,(R u101 Z1898 101),Z2696⟩,⟨⟨(R u65 Z447 65),Z3916,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1311 u28 28),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R u92 Z607 92),Z3986,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1532,Z2266,Z3105⟩,⟨⟨Z822,Z4056,Z822,Z822⟩,Z1754,Z2563,Z3452⟩⟩,⟨⟨⟨Z179,Z3787,Z179,Z179⟩,⟨(R u21 Z1133 21),Z4146,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z1958,Z2790⟩,⟨⟨Z481,Z3933,Z481,Z481⟩,Z1393,(R Z2168 u110 110),(R u121 Z2942 121)⟩,⟨⟨Z675,Z4003,Z675,Z675⟩,Z1570,(R u111 (R u101 Z2316 101) 111),(R u64 Z3174 64)⟩,⟨⟨(R Z906 u20 20),(R Z4073 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1796,Z2597,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,Z4079,Z929,Z929⟩,Z1801,Z2618⟩,⟨⟨Z187,Z3813,Z187,Z187⟩,⟨(R u21 Z1144 21),Z4152,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u111 (R u101 Z1986 101) 111),Z2795⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,(R u92 Z1426 92),(R Z2193 u47 47),(R u57 Z2947 57)⟩,⟨⟨Z697,Z4009,Z697,Z697⟩,Z1585,Z2332,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z4097,Z983,Z983⟩,Z1844,Z2653⟩,⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,Z2029,(R u127 Z2841 127)⟩,⟨⟨Z518,Z3955,Z518,Z518⟩,(R u92 Z1446 92),Z2233,(R u121 Z2980 121)⟩,⟨⟨(R Z749 u47 47),(R Z4027 u20 20),(R Z749 u47 47),(R Z749 u47 47)⟩,(R u92 Z1649 92),(R u111 Z2413 111),(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1046 21),Z4116,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1875 37),Z2684⟩,⟨⟨Z402,Z3897,Z402,Z402⟩,(R u121 Z1271 121),Z2059,(R Z2909 u128 128)⟩,⟨⟨Z560,Z3972,Z560,Z560⟩,Z1496,Z2255,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z807,Z4044,Z807,Z807⟩,Z1728,(R u111 Z2470 111),Z3372⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨(R u85 Z1103 85),Z4134,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z463,(R Z3922 u20 20),Z463,Z463⟩,(R u92 Z1326 92),Z2138,(R u121 Z2931 121)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,Z1539,Z2271,(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4061,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1761,Z2578,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4083,Z954,Z954⟩,Z1813,Z2636⟩,⟨⟨Z193,Z3823,Z193,Z193⟩,⟨(R u85 Z1159 85),Z4157,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1996 101),Z2799⟩,⟨⟨Z503,(R Z3943 u20 20),Z503,Z503⟩,(R u92 Z1430 92),(R u111 Z2202 111),(R u57 Z2951 57)⟩,⟨⟨Z714,Z4013,Z714,Z714⟩,(R u127 Z1589 127),Z2341,(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1017 92),Z4103,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1851,Z2661⟩,⟨⟨Z331,Z3870,Z331,Z331⟩,Z1226,Z2045,Z2851⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,(R u21 Z1456 21),Z2237,(R u57 Z3001 57)⟩,⟨⟨Z778,(R Z4031 u20 20),Z778,Z778⟩,(R u37 (R u1 Z1672 1) 37),(R u127 (R u111 Z2418 111) 127),Z3321⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3713,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1061 85),Z4120,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1889 101),Z2688⟩,⟨⟨(R u1 Z415 1),Z3904,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1282,(R u57 Z2070 57),(R u57 Z2916 57)⟩,⟨⟨(R Z586 u28 28),Z3978,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1517,Z2259,Z3052⟩,⟨⟨Z813,Z4048,Z813,Z813⟩,Z1735,Z2511,Z3412⟩⟩,⟨⟨⟨Z156,Z3773,Z156,Z156⟩,⟨(R u85 Z1108 85),Z4138,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R Z1363 u28 28),Z2143,(R u121 Z2935 121)⟩,⟨⟨Z647,Z3996,Z647,Z647⟩,Z1543,Z2275,Z3158⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4066 u32 32),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1770,Z2588,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,Z4087,Z967,Z967⟩,Z1822,Z2644⟩,⟨⟨Z262,Z3833,Z262,Z262⟩,⟨(R u85 Z1170 85),Z4163,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z2000 101),Z2806⟩,⟨⟨Z508,Z3947,Z508,Z508⟩,(R u92 Z1434 92),Z2225,(R u57 Z2955 57)⟩,⟨⟨(R Z721 u110 110),(R (R Z4019 u20 20) u32 32),(R Z721 u110 110),(R Z721 u110 110)⟩,(R u127 Z1598 127),Z2345,(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1026 92),Z4107,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1858,Z2676⟩,⟨⟨Z336,Z3875,Z336,Z336⟩,Z1235,Z2049,(R u64 Z2867 64)⟩,⟨⟨Z531,Z3964,Z531,Z531⟩,(R u85 Z1475 85),Z2241,(R u57 Z3014 57)⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,(R u101 (R u65 Z1698 65) 101),(R u127 (R u111 Z2427 111) 127),Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1066 85),Z4125,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1894 101),Z2692⟩,⟨⟨(R u65 Z440 65),Z3911,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1305,(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨⟨(R Z590 u28 28),Z3983,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1527,Z2263,(R u92 Z3088 92)⟩,⟨⟨Z818,Z4053,Z818,Z818⟩,Z1751,Z2551,Z3437⟩⟩,⟨⟨⟨Z174,Z3783,Z174,Z174⟩,⟨Z1128,Z4143,Z1128,Z1128⟩,(R u101 Z1938 101),Z2770⟩,⟨⟨Z476,Z3930,Z476,Z476⟩,(R u92 Z1368 92),(R Z2165 u110 110),(R u121 Z2939 121)⟩,⟨⟨(R Z669 u69 69),Z4000,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1547,(R u37 Z2285 37),Z3166⟩,⟨⟨Z901,(R Z4070 u32 32),Z901,Z901⟩,Z1775,Z2592,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z4092,Z972,Z972⟩,Z1839,Z2648⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,Z1215,Z2019,(R u127 Z2837 127)⟩,⟨⟨Z513,Z3951,Z513,Z513⟩,(R u92 Z1439 92),Z2229,(R u121 Z2975 121)⟩,⟨⟨Z725,(R Z4023 u20 20),Z725,Z725⟩,(R u92 Z1637 92),Z2351,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1032 92),Z4111,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1867,Z2680⟩,⟨⟨Z353,Z3887,Z353,Z353⟩,(R u57 Z1248 57),Z2054,Z2891⟩,⟨⟨Z554,Z3968,Z554,Z554⟩,(R u85 Z1484 85),Z2251,(R u121 Z3028 121)⟩,⟨⟨Z795,Z4040,Z795,Z795⟩,Z1723,(R u64 Z2451 64),Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1081 21),Z4129,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1901 101),Z2697⟩,⟨⟨(R u65 Z450 65),Z3918,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1312 u28 28),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R u92 Z611 92),(R Z3987 u32 32),(R u92 Z611 92),(R u92 Z611 92)⟩,Z1533,Z2267,(R u57 Z3111 57)⟩,⟨⟨Z823,Z4057,Z823,Z823⟩,Z1755,Z2565,Z3454⟩⟩,⟨⟨⟨Z180,Z3789,Z180,Z180⟩,⟨(R u21 Z1140 21),Z4148,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1959 37),Z2791⟩,⟨⟨Z486,Z3934,Z486,Z486⟩,(R u92 Z1421 92),(R Z2169 u110 110),(R u121 Z2943 121)⟩,⟨⟨Z678,Z4004,Z678,Z678⟩,(R (R Z1577 u32 32) u63 63),(R u111 (R u101 Z2317 101) 111),Z3178⟩,⟨⟨Z922,(R Z4074 u32 32),Z922,Z922⟩,Z1797,Z2604,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z4080,Z930,Z930⟩,Z1808,Z2620⟩,⟨⟨Z188,Z3818,Z188,Z188⟩,⟨Z1154,Z4154,Z1154,Z1154⟩,(R u101 Z1987 101),Z2796⟩,⟨⟨Z498,Z3940,Z498,Z498⟩,(R u92 Z1427 92),Z2194,(R u57 Z2948 57)⟩,⟨⟨Z698,Z4010,Z698,Z698⟩,(R u127 Z1586 127),Z2335,(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z4098,Z985,Z985⟩,Z1845,Z2655⟩,⟨⟨(R Z298 u69 69),Z3865,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,Z2030,Z2842⟩,⟨⟨Z519,Z3956,Z519,Z519⟩,(R u21 Z1449 21),Z2234,(R u121 Z2981 121)⟩,⟨⟨(R u111 Z763 111),(R Z4028 u20 20),(R u111 Z763 111),(R u111 Z763 111)⟩,(R Z1656 u128 128),(R u127 (R u111 Z2414 111) 127),Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1053 21),Z4117,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u37 Z1879 37),Z2685⟩,⟨⟨Z403,Z3899,Z403,Z403⟩,(R u121 Z1274 121),Z2061,(R Z2910 u128 128)⟩,⟨⟨Z564,Z3973,Z564,Z564⟩,Z1500,Z2256,(R u121 Z3039 121)⟩,⟨⟨Z809,Z4045,Z809,Z809⟩,Z1729,(R (R Z2487 u110 110) u128 128),Z3403⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u85 Z1104 85),Z4135,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z465,Z3923,Z465,Z465⟩,Z1339,Z2139,(R u121 Z2932 121)⟩,⟨⟨(R Z642 u5 5),Z3993,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1540,Z2272,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4062,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1762,Z2579,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4084,Z956,Z956⟩,Z1814,Z2639⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u85 Z1166 85),Z4158,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1997 101),Z2802⟩,⟨⟨Z504,Z3944,Z504,Z504⟩,(R u92 Z1431 92),Z2220,(R u57 Z2952 57)⟩,⟨⟨Z718,Z4014,Z718,Z718⟩,(R u127 Z1592 127),Z2342,(R u127 (R u111 Z3251 111) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1020 92),Z4104,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1855,Z2664⟩,⟨⟨Z333,Z3871,Z333,Z333⟩,Z1227,Z2046,Z2855⟩,⟨⟨Z525,Z3961,Z525,Z525⟩,(R u21 Z1461 21),Z2238,(R u57 Z3002 57)⟩,⟨⟨Z781,(R Z4032 u20 20),Z781,Z781⟩,(R u37 (R u1 Z1677 1) 37),(R u127 (R u111 Z2420 111) 127),Z3322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1062 85),Z4121,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1890 101),Z2689⟩,⟨⟨Z429,Z3905,Z429,Z429⟩,Z1288,(R u57 Z2074 57),(R u57 Z2917 57)⟩,⟨⟨Z587,Z3979,Z587,Z587⟩,Z1518,Z2260,(R u64 Z3057 64)⟩,⟨⟨Z815,(R Z4050 u32 32),Z815,Z815⟩,Z1737,(R u121 Z2516 121),Z3432⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,⟨(R u85 Z1109 85),Z4139,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1934 101),Z2753⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,(R Z1364 u28 28),Z2147,(R u121 Z2936 121)⟩,⟨⟨Z654,Z3997,Z654,Z654⟩,Z1544,Z2276,(R u64 Z3160 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4067 u32 32),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1771,Z2589,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,Z4088,Z968,Z968⟩,Z1825,Z2645⟩,⟨⟨(R Z270 u5 5),Z3835,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1171 85),Z4165,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2011,Z2812⟩,⟨⟨Z509,Z3948,Z509,Z509⟩,(R u92 Z1435 92),Z2226,(R u57 Z2956 57)⟩,⟨⟨(R Z722 u110 110),(R Z4020 u20 20),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u127 Z1599 127),Z2346,(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z4108,Z1027,Z1027⟩,Z1860,Z2677⟩,⟨⟨(R Z349 u69 69),Z3876,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1239 57),Z2051,Z2886⟩,⟨⟨Z532,Z3965,Z532,Z532⟩,(R u85 Z1478 85),Z2242,(R u57 Z3015 57)⟩,⟨⟨Z788,Z4037,Z788,Z788⟩,(R u101 (R u65 Z1703 65) 101),(R u127 (R u111 Z2428 111) 127),Z3328⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1068 85),Z4126,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1895 101),Z2693⟩,⟨⟨(R u65 Z441 65),Z3913,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1309 u28 28),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R Z591 u28 28),Z3984,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1529,Z2264,(R u92 Z3098 92)⟩,⟨⟨Z819,Z4054,Z819,Z819⟩,Z1752,Z2557,Z3439⟩⟩,⟨⟨⟨Z176,Z3784,Z176,Z176⟩,⟨Z1129,Z4144,Z1129,Z1129⟩,(R u101 Z1941 101),Z2771⟩,⟨⟨Z478,Z3931,Z478,Z478⟩,(R u92 Z1370 92),(R Z2166 u110 110),(R u121 Z2940 121)⟩,⟨⟨(R Z670 u69 69),Z4001,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1553,(R u37 Z2296 37),Z3168⟩,⟨⟨Z903,(R Z4071 u32 32),Z903,Z903⟩,Z1782,Z2593,Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,⟨Z980,Z4093,Z980,Z980⟩,Z1840,Z2649⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,Z1216,Z2020,Z2838⟩,⟨⟨Z515,Z3952,Z515,Z515⟩,(R u92 Z1440 92),Z2230,(R u121 Z2977 121)⟩,⟨⟨Z727,(R Z4024 u20 20),Z727,Z727⟩,(R u92 Z1638 92),(R u111 Z2409 111),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1033 92),Z4112,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1868,Z2681⟩,⟨⟨Z396,Z3888,Z396,Z396⟩,(R u57 Z1251 57),Z2055,Z2892⟩,⟨⟨Z555,Z3969,Z555,Z555⟩,(R u85 Z1487 85),Z2252,(R u121 Z3029 121)⟩,⟨⟨Z804,Z4041,Z804,Z804⟩,Z1724,(R Z2457 u47 47),Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1083 21),Z4130,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z455,Z3919,Z455,Z455⟩,(R Z1314 u28 28),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z613,(R Z3988 u32 32),Z613,Z613⟩,Z1536,Z2268,(R Z3129 u63 63)⟩,⟨⟨Z824,Z4058,Z824,Z824⟩,Z1757,Z2566,Z3456⟩⟩,⟨⟨⟨Z182,Z3791,Z182,Z182⟩,⟨(R u21 Z1141 21),Z4149,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1961 37),Z2792⟩,⟨⟨Z489,Z3935,Z489,Z489⟩,(R u92 Z1422 92),Z2170,(R u121 Z2944 121)⟩,⟨⟨Z687,Z4006,Z687,Z687⟩,Z1580,(R u101 Z2320 101),Z3183⟩,⟨⟨Z924,(R Z4075 u32 32),Z924,Z924⟩,Z1798,Z2610,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z932,Z4081,Z932,Z932⟩,Z1811,Z2626⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨(R u85 Z1156 85),Z4155,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1988 101),Z2797⟩,⟨⟨Z500,Z3941,Z500,Z500⟩,(R u92 Z1428 92),(R Z2195 u47 47),(R u57 Z2949 57)⟩,⟨⟨Z703,Z4011,Z703,Z703⟩,Z1587,Z2336,(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z4099,Z988,Z988⟩,Z1848,Z2658⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,Z1223,Z2042,(R u127 Z2849 127)⟩,⟨⟨Z520,Z3957,Z520,Z520⟩,(R u21 Z1452 21),Z2235,(R u121 Z2982 121)⟩,⟨⟨Z771,(R Z4029 u20 20),Z771,Z771⟩,Z1659,(R u127 (R u111 Z2416 111) 127),Z3318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4118,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1882 37),Z2686⟩,⟨⟨Z404,(R Z3900 u20 20),Z404,Z404⟩,(R u121 Z1277 121),Z2064,(R Z2911 u128 128)⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,Z1506,Z2257,(R u121 Z3040 121)⟩,⟨⟨Z810,Z4046,Z810,Z810⟩,Z1732,Z2488,Z3408⟩⟩,⟨⟨⟨Z150,Z3763,Z150,Z150⟩,⟨(R u85 Z1106 85),Z4136,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z469,Z3924,Z469,Z469⟩,Z1341,Z2140,(R u121 Z2933 121)⟩,⟨⟨(R Z644 u5 5),Z3994,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1541,Z2273,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4063,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1763,Z2584,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4085,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1817,Z2641⟩,⟨⟨Z258,Z3825,Z258,Z258⟩,⟨(R u85 Z1168 85),Z4159,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u111 (R u101 Z1998 101) 111),Z2803⟩,⟨⟨Z505,Z3945,Z505,Z505⟩,(R u92 Z1432 92),Z2223,(R u57 Z2953 57)⟩,⟨⟨(R Z719 u110 110),(R Z4017 u20 20),(R Z719 u110 110),(R Z719 u110 110)⟩,(R u127 Z1595 127),Z2343,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1021,Z4105,Z1021,Z1021⟩,Z1856,Z2674⟩,⟨⟨Z334,Z3872,Z334,Z334⟩,Z1228,Z2047,Z2859⟩,⟨⟨Z528,Z3962,Z528,Z528⟩,(R u21 Z1462 21),Z2239,(R u57 Z3003 57)⟩,⟨⟨Z782,Z4034,Z782,Z782⟩,(R u37 (R u1 Z1678 1) 37),(R u127 (R u111 Z2424 111) 127),Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1064 85),Z4122,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1891 101),Z2690⟩,⟨⟨(R u65 Z434 65),Z3908,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1293,(R u57 Z2076 57),(R u57 Z2918 57)⟩,⟨⟨(R Z588 u28 28),(R Z3981 u20 20),(R Z588 u28 28),(R Z588 u28 28)⟩,Z1519,Z2261,(R u64 Z3069 64)⟩,⟨⟨Z816,Z4051,Z816,Z816⟩,Z1749,Z2537,Z3433⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3776,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 Z1111 85),Z4141,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1935 101),Z2764⟩,⟨⟨Z474,Z3928,Z474,Z474⟩,(R Z1365 u28 28),Z2152,(R u121 Z2937 121)⟩,⟨⟨(R Z666 u69 69),Z3998,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1545,(R u37 Z2281 37),(R u64 Z3161 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4068 u32 32),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1773,Z2590,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z4089,Z969,Z969⟩,Z1828,Z2646⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,Z1180,Z2016,Z2813⟩,⟨⟨Z511,Z3949,Z511,Z511⟩,(R u92 Z1437 92),Z2227,(R u121 Z2973 121)⟩,⟨⟨(R Z723 u110 110),(R Z4021 u20 20),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1600,Z2347,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1029 92),Z4109,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1865,Z2678⟩,⟨⟨(R Z350 u69 69),Z3879,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 Z1242 57),Z2052,Z2888⟩,⟨⟨Z542,(R Z3966 u32 32),Z542,Z542⟩,(R u85 Z1481 85),Z2243,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z790,Z4038,Z790,Z790⟩,(R u101 (R u65 Z1704 65) 101),(R u111 Z2430 111),Z3331⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4127,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1896 101),Z2694⟩,⟨⟨(R u65 Z443 65),Z3915,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1310 u28 28),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨⟨(R u92 Z603 92),Z3985,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1530,Z2265,(R Z3099 u128 128)⟩,⟨⟨Z820,Z4055,Z820,Z820⟩,Z1753,Z2562,Z3446⟩⟩,⟨⟨⟨Z177,Z3786,Z177,Z177⟩,⟨(R u21 Z1130 21),Z4145,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R Z1957 u110 110),Z2777⟩,⟨⟨Z479,Z3932,Z479,Z479⟩,(R u92 Z1372 92),Z2167,(R u121 Z2941 121)⟩,⟨⟨Z671,Z4002,Z671,Z671⟩,Z1565,(R u111 (R u101 Z2313 101) 111),(R u64 Z3172 64)⟩,⟨⟨(R Z904 u20 20),(R Z4072 u32 32),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1785,Z2594,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,Z4095,Z981,Z981⟩,Z1842,Z2650⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,Z1217,Z2026,Z2839⟩,⟨⟨Z516,Z3953,Z516,Z516⟩,(R u92 Z1441 92),Z2231,(R u121 Z2978 121)⟩,⟨⟨(R Z746 u47 47),(R Z4025 u20 20),(R Z746 u47 47),(R Z746 u47 47)⟩,(R u92 Z1643 92),(R u127 (R u111 Z2411 111) 127),(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,⟨(R u92 Z1035 92),Z4114,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1869,Z2682⟩,⟨⟨Z400,Z3892,Z400,Z400⟩,(R u121 Z1265 121),Z2056,(R Z2906 u128 128)⟩,⟨⟨Z558,Z3970,Z558,Z558⟩,(R u85 Z1488 85),Z2253,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z805,Z4042,Z805,Z805⟩,Z1726,(R u111 Z2466 111),Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1085 21),Z4131,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1905,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,(R u92 Z1317 92),Z2112,(R u57 Z2929 57)⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,Z1537,Z2269,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z830,Z4059,Z830,Z830⟩,Z1758,Z2573,Z3458⟩⟩,⟨⟨⟨Z183,Z3792,Z183,Z183⟩,⟨(R u21 Z1142 21),Z4150,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1970 37),Z2793⟩,⟨⟨Z492,Z3936,Z492,Z492⟩,(R u92 Z1423 92),(R Z2191 u47 47),(R u121 Z2945 121)⟩,⟨⟨Z692,Z4007,Z692,Z692⟩,Z1582,(R u101 Z2322 101),Z3193⟩,⟨⟨Z925,(R Z4076 u32 32),Z925,Z925⟩,Z1799,Z2615,Z3522⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
