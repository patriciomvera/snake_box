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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9664225296) (lf 286725) (lf 286725)) (lf 483363) (lf 16040714383) (lf 1974385)) (node (node (lf 25840603766799) (lf 1376419) (lf 25840603766799) (lf 25840603766799)) (lf 93091568025196665124454420) (lf 66526426882133) (lf 16712130791)) (node (node (lf 30238650343447) (lf 125356540198966) (lf 30238650343447) (lf 30238650343447)) (lf 851282596235411612) (lf 15101255839) (lf 3383707)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (lf 127008023109831) (lf 66528037642341) (lf 3342673))) (node (node (node (lf 4630585349) (lf 10201096216) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 123709085524113) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 15033720928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819292327) (lf 66526426767385) (lf 8389615675)) (node (node (lf 7896026205551422750854) (lf 15302418532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228358177) (lf 15101272273) (lf 3244315)) (node (lf 1008894837821472912) (lf 110514274869385) (lf 132506789388457) (lf 3375457))) (node (node (node (lf 4765048839) (lf 11275567132) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 46730922074131) (lf 1597608) (lf 46730922074131) (lf 46730922074131)) (lf 136351657033880) (lf 136903762026649) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 13422649416) (lf 102815008792731) (lf 102815008792731)) (lf 46734143692805) (lf 130307766132963) (lf 3211569)) (node (lf 125905692598437) (lf 1695949) (lf 1925347) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 98966650126366) (lf 110511187370119) (lf 110511187370119)) (lf 3959857203) (lf 9002984002601856041108) (lf 16712114405)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 8389107771) (lf 53332555817045) (lf 1024097)) (node (node (lf 86440483642843358226989070) (lf 126458199326806) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 8412670172895966150788) (lf 128108608643271) (lf 3522881)) (node (lf 127004935774343) (lf 15906513101) (lf 139104127393965) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 44535388905489) (lf 132507057856721)) (node (node (lf 927837191354310790) (lf 12215148598) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685058197) (lf 53332287348761) (lf 2023639)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 1564735) (lf 1794263) (lf 3178765)) (node (node (lf 6509830161) (lf 131956831289446) (lf 6509830161) (lf 6509830161)) (lf 8486430125394151096454) (lf 132506789404901) (lf 3473749))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 1728595) (lf 679987)) (node (node (lf 1812127763) (lf 15436374118) (lf 1812127763) (lf 1812127763)) (lf 12282405017) (lf 119311441764505) (lf 16980599003)) (node (node (lf 10330573015638421454856) (lf 1925187) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 565315) (lf 1859683) (lf 3490079)) (node (lf 417827) (lf 128106595131529) (lf 136905372803273) (lf 3514795))) (node (node (node (lf 11208417415) (lf 109961632350236) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 51132995510293) (lf 2007157)) (node (node (lf 29139004497941) (lf 15033761888) (lf 29139004497941) (lf 29139004497941)) (lf 8254906427) (lf 136903761928345) (lf 139105000063164)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 117111747322053) (lf 9003074085041039229124) (lf 3424565)) (node (lf 125906229436549) (lf 1794255) (lf 68726792429645) (lf 3211631))) (node (node (node (lf 110512261111941) (lf 109961766567966) (lf 110512261111941) (lf 110512261111941)) (lf 12282405043) (lf 12618104419557713788998) (lf 16980549845)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 8389107765) (lf 68725987057749) (lf 1729450434685173856)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 9076870068535266394310) (lf 3342663)) (node (lf 97318121824421) (lf 1062963875027648652) (lf 1957999) (lf 3309947)))) (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 44531361882121) (lf 1597603) (lf 44531361882121) (lf 44531361882121)) (lf 11437512784544503578662) (lf 53332287332425) (lf 2039929)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (lf 4228309023) (lf 1695903) (lf 3391763)) (node (node (lf 123705863954585) (lf 16643981419) (lf 123705863954585) (lf 123705863954585)) (lf 44535120453641) (lf 136905372803303) (lf 3408215))) (node (node (node (lf 13221666949) (lf 10201423896) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 6107619411) (lf 2007267)) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (lf 16711606425) (lf 136903762043081) (lf 16846119099)) (node (node (lf 10805780629) (lf 16644595832) (lf 10805780629) (lf 10805780629)) (lf 1614019) (lf 8634112179769926238370) (lf 3211559)) (node (lf 1466531) (lf 8560226109437932765320) (lf 8855486620552901755048) (lf 3391845))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 102762974708232082422267924) (lf 8121131061)) (node (node (lf 46732801155093) (lf 1925288) (lf 46732801155093) (lf 46732801155093)) (lf 12685107355) (lf 9150562459341049888920) (lf 16846282943)) (node (node (lf 103914386137229) (lf 126458065109076) (lf 103914386137229) (lf 103914386137229)) (lf 117111478853765) (lf 9003074083391570215076) (lf 3359031)) (node (lf 1368103) (lf 1679437) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 125354929586206) (lf 110512261243017) (lf 110512261243017)) (lf 12550824083) (lf 12618104419557713690646) (lf 16443416757)) (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 68723570810909) (lf 68725718556701) (lf 3227907)) (node (node (lf 53328528793629) (lf 15033262176) (lf 53328528793629) (lf 53328528793629)) (lf 56630687883271) (lf 9076870067985174806694) (lf 3490121)) (node (lf 11342766217) (lf 5302181903) (lf 132507192058031) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 10939990040) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288702989) (lf 132506252353741) (lf 974965)) (node (node (lf 7674566190327676371080) (lf 14228414548) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93696104730988573316399126) (lf 48933972287513) (lf 16712114393)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 12819292335) (lf 6510321745) (lf 3375385)) (node (node (lf 123705863905425) (lf 136355548954736) (lf 123705863905425) (lf 123705863905425)) (lf 99135754527523827993837576) (lf 136904835915945) (lf 3178845))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 11879702695) (lf 14295916691) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711491737) (lf 136904298930389) (lf 8389615677)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 107598678076773038304280644) (lf 3195179)) (node (lf 55528357404677) (lf 647245) (lf 876643) (lf 3359079))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 797232803100295312) (lf 117112149942421) (lf 7852564565)) (node (node (lf 46732801122309) (lf 100067638165556) (lf 46732801122309) (lf 46732801122309)) (lf 12550824091) (lf 6241869851) (lf 8389599329)) (node (node (lf 846763051944411276) (lf 136353669906516) (lf 846763051944411276) (lf 846763051944411276)) (lf 125908377182341) (lf 108203214782563847118798918) (lf 3522871)) (node (lf 10847144907794593103878) (lf 5167947789) (lf 132507057627309) (lf 3375481))) (node (node (node (lf 112710479126669) (lf 131951999451166) (lf 112710479126669) (lf 112710479126669)) (lf 11363464594523139899412) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 103915996946589) (lf 1843419) (lf 3326211)) (node (node (lf 2214846481) (lf 138553498501216) (lf 2214846481) (lf 2214846481)) (lf 113812943986823) (lf 57731273498697) (lf 3244363)) (node (lf 11879653513) (lf 1695943) (lf 16040911055) (lf 86871082516496))))) (node (node (node (node (node (lf 548869) (lf 13087408144) (lf 548869) (lf 548869)) (lf 10994736881380318609442) (lf 1712209) (lf 62129856946257)) (node (node (lf 43432789811215) (lf 12080021539) (lf 43432789811215) (lf 43432789811215)) (lf 11363716799950764670996) (lf 48934106603545) (lf 16712130775)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 1135011022429913260) (lf 1843407) (lf 3178761)) (node (node (lf 6509830173) (lf 138553766936676) (lf 6509830173) (lf 6509830173)) (lf 127008023044231) (lf 62129454227529) (lf 3375445))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 132505178546321) (lf 1007667)) (node (node (lf 1543675923) (lf 15301640227) (lf 1543675923) (lf 1543675923)) (lf 12819292311) (lf 123709622509781) (lf 8255135803)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 516157) (lf 15101272225) (lf 3440925)) (node (lf 1335331) (lf 119311039013063) (lf 136904835899593) (lf 3408225))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 1744981) (lf 1859795)) (node (node (lf 46731190509587) (lf 13423149128) (lf 46731190509587) (lf 46731190509587)) (lf 136351522816152) (lf 136904298930377) (lf 139105000128748)) (node (node (lf 120407194837147) (lf 15772221512) (lf 120407194837147) (lf 120407194837147)) (lf 55531042086981) (lf 130307497681093) (lf 3309873)) (node (lf 125906229469349) (lf 1679555) (lf 2056427) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 100066161770526) (lf 110512261111943) (lf 110512261111943)) (lf 3557187603) (lf 1098995421161226388) (lf 16712114389)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 68723570860085) (lf 68725718605909) (lf 991345)) (node (node (lf 10551816850933027127318) (lf 14362173526) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1630279) (lf 131407277777095) (lf 3547567)) (node (lf 127005875364007) (lf 15906480325) (lf 8855504637150434525356) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 15771762704) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 101553901283135817486237712) (lf 132507057856689)) (node (node (lf 26939175854089) (lf 548899) (lf 26939175854089) (lf 26939175854089)) (lf 9002857884217955877012) (lf 66526426882121) (lf 2023607)) (node (node (lf 47830836371475) (lf 136351656640566) (lf 47830836371475) (lf 47830836371475)) (lf 4228341815) (lf 1794207) (lf 3326221)) (node (node (lf 88521357631641) (lf 136354877866086) (lf 88521357631641) (lf 88521357631641)) (lf 8486466157489704943750) (lf 136904835916005) (lf 3490133))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 5839167571) (lf 111830139851395718072385586)) (node (node (lf 82814444134824463330082835) (lf 1925155) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711606453) (lf 123709622509769) (lf 16980598971)) (node (node (lf 10330573015638421438472) (lf 16107044931) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 581699) (lf 6913040483) (lf 3522847)) (node (lf 811043) (lf 119311039013001) (lf 136905372803241) (lf 3539297))) (node (node (node (lf 13355901063) (lf 116558702215196) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 102762974726248130400632900) (lf 8389599349)) (node (node (lf 46731190542357) (lf 15302197348) (lf 46731190542357) (lf 46731190542357)) (lf 8254873627) (lf 9150593986187843240136) (lf 1139548161054703804)) (node (node (lf 85837127663781805736280084) (lf 117661971955796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125907840344261) (lf 9003074085041039229092) (lf 3473717)) (node (lf 6641602578041397330052) (lf 1925327) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 116558836432926) (lf 92919001391241) (lf 92919001391241)) (lf 12550840499) (lf 12617969311018801217558) (lf 16980549813)) (node (node (lf 117108257235077) (lf 12080472116) (lf 117108257235077) (lf 117108257235077)) (lf 8389107757) (lf 53332555767837) (lf 3162371)) (node (node (lf 18144022470681) (lf 138552827412566) (lf 18144022470681) (lf 18144022470681)) (lf 47833655336967) (lf 9076870068535266394278) (lf 3375433)) (node (lf 11342766245) (lf 1695823) (lf 13503521126143666798638) (lf 3342715)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 132505178595473) (lf 1085498367919390896)) (node (node (lf 82209907429036952849072136) (lf 13422362659) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11437512784544503578646) (lf 66526963769429) (lf 13872496543863466164312)) (node (node (lf 47832446984199) (lf 14227767363) (lf 47832446984199) (lf 47832446984199)) (lf 4228243487) (lf 1008926177661403294) (lf 3178773)) (node (node (lf 123705863954577) (lf 16644923512) (lf 123705863954577) (lf 123705863954577)) (lf 57729259986953) (lf 132506789404873) (lf 3473751))) (node (node (node (lf 13221798021) (lf 15771828248) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 5839151123) (lf 2007251)) (node (node (lf 14161207443) (lf 16643981347) (lf 14161207443) (lf 14161207443)) (lf 12148088985) (lf 119311441666201) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 16912449603) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1630403) (lf 1876069) (lf 3227943)) (node (lf 1859747) (lf 8560262138234951729288) (lf 9150666052578913616040) (lf 3457381))) (node (node (node (lf 40133852209159) (lf 126454307012636) (lf 40133852209159) (lf 40133852209159)) (lf 132503030849705) (lf 102762974726246480931749908) (lf 8389566565)) (node (node (lf 29139004465157) (lf 16107503728) (lf 29139004465157) (lf 29139004465157)) (lf 16845873339) (lf 9150593986187843141784) (lf 1958079)) (node (node (lf 720662262378037388) (lf 14227955796) (lf 720662262378037388) (lf 720662262378037388)) (lf 125907571875973) (lf 9003074085041038983332) (lf 3408183)) (node (lf 56628540203047) (lf 5436448837) (lf 132507057823917) (lf 3359091))) (node (node (node (lf 15944059559941) (lf 126454441230366) (lf 15944059559941) (lf 15944059559941)) (lf 6863008549520194945170) (lf 12618104419007622332438) (lf 8121147495)) (node (node (lf 117110136283269) (lf 138550545711156) (lf 117110136283269) (lf 117110136283269)) (lf 103916399665309) (lf 68725718491165) (lf 3252619)) (node (node (lf 18144022437905) (lf 15772418144) (lf 18144022437905) (lf 18144022437905)) (lf 98531217785703672605851654) (lf 1908841) (lf 3539273)) (node (lf 15637749927) (lf 14027448519) (lf 16175194319) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 11275534360) (lf 872488965) (lf 872488965)) (lf 7315267629) (lf 123709085556881) (lf 958547)) (node (node (lf 7674638247921714299016) (lf 14362001443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819292339) (lf 66526426865689) (lf 1121531563521933528)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819292319) (lf 6510321697) (lf 3408153)) (node (node (lf 725166411895472272) (lf 138554572243056) (lf 725166411895472272) (lf 725166411895472272)) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3277149))) (node (node (node (lf 4764803079) (lf 86871887822876) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 14698602707) (lf 2023603)) (node (node (lf 1220629) (lf 12080971828) (lf 1220629) (lf 1220629)) (lf 100067639099544) (lf 123709622493337) (lf 8389501021)) (node (node (lf 50029859676187) (lf 123158724870216) (lf 50029859676187) (lf 50029859676187)) (lf 46734412161093) (lf 107598678076773038304280612) (lf 3244331)) (node (lf 55528894275589) (lf 630851) (lf 1007723) (lf 3408231))) (node (node (node (lf 9740205138888510980100) (lf 10603487262) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1080961229026328744) (lf 1098997070630109380) (lf 7852564533)) (node (node (lf 83417800140907063963435012) (lf 12080144436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9224227824150620029082) (lf 1794259) (lf 1024121)) (node (node (lf 846764701413179532) (lf 138552693194836) (lf 846764701413179532) (lf 846764701413179532)) (lf 7822338331541218279556) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 96218610196615) (lf 7315628109) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 918828892453707908) (lf 136350046027806) (lf 918828892453707908) (lf 918828892453707908)) (lf 11363716799950764785700) (lf 1777753) (lf 7986798647)) (node (node (lf 17044108140563) (lf 116560447045686) (lf 17044108140563) (lf 17044108140563)) (lf 139100905971885) (lf 15101288607) (lf 3350935)) (node (node (lf 6509830175) (lf 126459138850916) (lf 6509830175) (lf 6509830175)) (lf 127008023060679) (lf 66528037642343) (lf 3293515)) (node (lf 15637815465) (lf 16040714439) (lf 16040911023) (lf 10939924496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109960827043856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 53331750412361) (lf 7584210993)) (node (node (lf 9961593105863934074886) (lf 12080930868) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148170901) (lf 53332287348809) (lf 16712130743)) (node (node (lf 30238247673863) (lf 12214689846) (lf 30238247673863) (lf 30238247673863)) (lf 1135011022429913244) (lf 15101190303) (lf 3211529)) (node (node (lf 2214797329) (lf 15435915366) (lf 2214797329) (lf 2214797329)) (lf 8486466157489772093634) (lf 66527500738633) (lf 3391829))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 132506252353681) (lf 811091)) (node (node (lf 1812111379) (lf 15302156388) (lf 1812111379) (lf 1812111379)) (lf 9076653868811560468630) (lf 119311441764553) (lf 13946297033705294348346)) (node (node (lf 10330573015638421454868) (lf 15436636262) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1441185969645944864) (lf 15101206689) (lf 3490077)) (node (lf 303139) (lf 119311039013061) (lf 136904835899561) (lf 3440993))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 51132995624981) (lf 1859763)) (node (node (lf 46732801122323) (lf 14228455508) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 123709622395033) (lf 1139548161054703804)) (node (node (lf 102814874558611) (lf 131954818023496) (lf 102814874558611) (lf 102814874558611)) (lf 55531042021381) (lf 130307766132933) (lf 3375413)) (node (lf 125905424130181) (lf 1794253) (lf 1941613) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 10603749406) (lf 92918464454789) (lf 92918464454789)) (lf 3959873587) (lf 1098997070629994644) (lf 16712114357)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 4094074925) (lf 51133398294557) (lf 991329)) (node (node (lf 10551816850933027127310) (lf 15772336214) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 47834058006599) (lf 128108608413863) (lf 3178821)) (node (lf 127005875298439) (lf 13758931085) (lf 9298240007368015970476) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 131951059927056) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 123709085573321) (lf 1085498367919587536)) (node (node (lf 44531361898505) (lf 1597475) (lf 44531361898505) (lf 44531361898505)) (lf 1499191) (lf 48934106505241) (lf 16577781975)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 4228341791) (lf 1761487) (lf 3244303)) (node (node (lf 88521357631633) (lf 138553901154406) (lf 88521357631633) (lf 88521357631633)) (lf 1646665) (lf 128108608659657) (lf 3539285))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 6107603027) (lf 2023669)) (node (node (lf 10134659219) (lf 1925283) (lf 10134659219) (lf 10134659219)) (lf 12282306713) (lf 136904298930391) (lf 2056411)) (node (node (lf 10805780631) (lf 16107724912) (lf 10805780631) (lf 10805780631)) (lf 680003) (lf 106993846205060452603936802) (lf 3178789)) (node (lf 1351843) (lf 8560262142083443769540) (lf 132506789159081) (lf 3342691))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 102762089264516544363790356) (lf 8121131109)) (node (node (lf 29138736029701) (lf 15436415078) (lf 29138736029701) (lf 29138736029701)) (lf 12819341499) (lf 8265118743802991411352) (lf 139104597409980)) (node (node (lf 85837127663781805736230924) (lf 123159530176596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 112713432342661) (lf 8707908163813707907236) (lf 3506485)) (node (lf 8412490009117514285188) (lf 1794243) (lf 110016824881924623630434348) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (lf 12550856883) (lf 12618104419557713788950) (lf 16443547861)) (node (node (lf 117110136316053) (lf 15772057652) (lf 117110136316053) (lf 117110136316053)) (lf 8389107741) (lf 68725718556749) (lf 3187075)) (node (node (lf 18144022470673) (lf 125359358771296) (lf 18144022470673) (lf 18144022470673)) (lf 56629748359175) (lf 9076843046387410583718) (lf 3408201)) (node (lf 11879653543) (lf 5436465223) (lf 16175194343) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 123709085556937) (lf 1085498367650955440)) (node (node (lf 97317584773257) (lf 13423108168) (lf 97317584773257) (lf 97317584773257)) (lf 11437512780695877238806) (lf 53332287332377) (lf 16712130777)) (node (node (lf 84022336846697872777953286) (lf 14228676692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819325111) (lf 1843297) (lf 3277077)) (node (node (lf 123705863938201) (lf 16912449643) (lf 123705863938201) (lf 123705863938201)) (lf 99135754527527676485877828) (lf 132506789404841) (lf 3490135))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 14430150867) (lf 2007219)) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (lf 16711590057) (lf 136903762043033) (lf 8389615725)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 55531981545509) (lf 3309863)) (node (lf 1351717) (lf 8560262142083443769480) (lf 893035) (lf 3506533))) (node (node (node (lf 13745036271621) (lf 131951865233436) (lf 13745036271621) (lf 13745036271621)) (lf 132503030833321) (lf 102762974726248130400518164) (lf 8389566549)) (node (node (lf 46731190509573) (lf 16644374648) (lf 46731190509573) (lf 46731190509573)) (lf 12819325083) (lf 1794139) (lf 137455464202430)) (node (node (lf 846764701413228692) (lf 15772319828) (lf 846764701413228692) (lf 846764701413228692)) (lf 125908377247941) (lf 1892455) (lf 3473719)) (node (lf 56628540137479) (lf 5436448781) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 42333143965709) (lf 10604077086) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 14564384967) (lf 8121147479)) (node (node (lf 6641530511650192507012) (lf 12214362166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100906021045) (lf 105181121531399715726917660) (lf 3260675)) (node (node (lf 2214846489) (lf 131956428636256) (lf 2214846489) (lf 2214846489)) (lf 118211393167559) (lf 62129454243941) (lf 3162443)) (node (lf 11879653541) (lf 1712335) (lf 16175194287) (lf 3244417)))) (node (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 132505178579089) (lf 958515)) (node (node (lf 7674638256168252850316) (lf 14362632278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388647) (lf 53332287234073) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226783) (lf 6510288929) (lf 3490073)) (node (node (lf 1008894837821505688) (lf 138555109113976) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 99135754527527676485861384) (lf 136905372803301) (lf 3342685))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 14430134419) (lf 2056419)) (node (node (lf 15944596496403) (lf 12215189558) (lf 15944596496403) (lf 15944596496403)) (lf 136351657132200) (lf 136903762026697) (lf 8389369917)) (node (node (lf 10404369013426366930962) (lf 125357748158536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 55530505183301) (lf 107598678058756990325784612) (lf 3309867)) (node (lf 10773132750418740527108) (lf 745551) (lf 1941739) (lf 3457383))) (node (node (node (lf 9740205143286557491204) (lf 10940039198) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1466419) (lf 972894631594852500) (lf 7852433461)) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1548349) (lf 1794203) (lf 8389533793)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 8412634141899923931268) (lf 108203214755541699262988326) (lf 3375425)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (lf 11363716799950764785684) (lf 53332287348821) (lf 7986667575)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 139100905971869) (lf 15101255887) (lf 3514795)) (node (node (lf 18143888220177) (lf 15772450916) (lf 18143888220177) (lf 18143888220177)) (lf 118210990497927) (lf 62129454243913) (lf 3342667)) (node (lf 15637749897) (lf 1958095) (lf 131407143362735) (lf 11275468816))))) (node (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 53331750412305) (lf 132507192107241)) (node (node (lf 113810124972175) (lf 12214255651) (lf 113810124972175) (lf 113810124972175)) (lf 12685058213) (lf 66526963769431) (lf 2023655)) (node (node (lf 47830433718279) (lf 15772074038) (lf 47830433718279) (lf 47830433718279)) (lf 1135011022027194524) (lf 1843359) (lf 3227913)) (node (node (lf 6509830169) (lf 15772467302) (lf 6509830169) (lf 6509830169)) (lf 7896134315035445444742) (lf 66528037642313) (lf 3424597))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 8265082710607389065360) (lf 811059)) (node (node (lf 5570207763) (lf 15435874339) (lf 5570207763) (lf 5570207763)) (lf 12282405033) (lf 136903762043093) (lf 2072827)) (node (node (lf 10330573011789929414664) (lf 876611) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1597507) (lf 123709555343520) (lf 3522845)) (node (lf 319523) (lf 128107132035269) (lf 128108474212521) (lf 3490145))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 48933972254741) (lf 9224480056518695862450)) (node (node (lf 15944596496389) (lf 14362673238) (lf 15944596496389) (lf 15944596496389)) (lf 8254890043) (lf 136904298930329) (lf 139105000128700)) (node (node (lf 981886983952621714) (lf 136352864600136) (lf 981886983952621714) (lf 981886983952621714)) (lf 97926681079912863791333380) (lf 130307497435301) (lf 3391797)) (node (lf 125906229502117) (lf 1695939) (lf 68727060930661) (lf 3342701))) (node (node (node (lf 110511187370117) (lf 13087522846) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 1761367) (lf 16980549861)) (node (node (lf 86321931657349) (lf 125356405981236) (lf 86321931657349) (lf 86321931657349)) (lf 4094074909) (lf 53332555767885) (lf 925793)) (node (node (lf 10551816850933027094542) (lf 131955757547606) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 56630151028807) (lf 131407143297191) (lf 3260741)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 9298226494919463764140) (lf 3277179)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 132505178595529) (lf 1085498367919587504)) (node (node (lf 26939175837705) (lf 1335363) (lf 26939175837705) (lf 26939175837705)) (lf 11437260579116744491030) (lf 66526426882073) (lf 16577781943)) (node (node (lf 47830836371463) (lf 13422362691) (lf 47830836371463) (lf 47830836371463)) (lf 4228309039) (lf 1761439) (lf 3522833)) (node (node (lf 123705863954589) (lf 16108052592) (lf 123705863954589) (lf 123705863954589)) (lf 40136939708425) (lf 128108608659625) (lf 3359063))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 5704933395) (lf 2056437)) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (lf 16711606441) (lf 123709622509721) (lf 2056379)) (node (node (lf 88520954912905) (lf 16643981379) (lf 88520954912905) (lf 88520954912905)) (lf 811075) (lf 15504023779) (lf 3326245)) (node (lf 1368227) (lf 7969930299079227113608) (lf 136904835670185) (lf 3375461))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914795126800) (lf 102762974726248130400632852) (lf 8121131093)) (node (node (lf 46730922074117) (lf 1376363) (lf 46730922074117) (lf 46730922074117)) (lf 12685107379) (lf 9150593986187843240088) (lf 2056431)) (node (node (lf 103914654638229) (lf 125358553464916) (lf 103914654638229) (lf 103914654638229)) (lf 125908377215173) (lf 9003056068993060733092) (lf 3522869)) (node (lf 8412526040113556504708) (lf 1053962173398220994) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 103367511405016791359471638) (lf 16443547829)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 68723570810925) (lf 51132995575837) (lf 3195139)) (node (node (lf 2214846493) (lf 126458870415456) (lf 2214846493) (lf 2214846493)) (lf 56630687948871) (lf 9076870068535266164902) (lf 3424585)) (node (lf 128104984289447) (lf 7449747535) (lf 132507192058063) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 132505178579145) (lf 1085497268139327664)) (node (node (lf 6493974569610265067656) (lf 14227767331) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11437512784544503480342) (lf 66526426865737) (lf 16712114409)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 12819325087) (lf 6510321753) (lf 3277079)) (node (node (lf 123705863938193) (lf 16913358972) (lf 123705863938193) (lf 123705863938193)) (lf 99135164195684672269221896) (lf 136904835915977) (lf 3539287))) (node (node (node (lf 1543577607) (lf 136349643374616) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 14698586323) (lf 2056439)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 16711590041) (lf 123709622493385) (lf 8389615709)) (node (node (lf 17044376608787) (lf 116561655005256) (lf 17044376608787) (lf 17044376608787)) (lf 1859779) (lf 57731139018789) (lf 3162411)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 909419) (lf 3539301))) (node (node (node (lf 40133852209157) (lf 136349911810076) (lf 40133852209157) (lf 40133852209157)) (lf 132503030800529) (lf 119311307530437) (lf 8389566517)) (node (node (lf 46732801187861) (lf 16912810108) (lf 46732801187861) (lf 46732801187861)) (lf 16845889723) (lf 8255152219) (lf 8389599345)) (node (node (lf 846764701413228684) (lf 131955623329876) (lf 846764701413228684) (lf 846764701413228684)) (lf 125907840311429) (lf 57731273252903) (lf 3506487)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 15771877406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 29140480991253) (lf 14430036119) (lf 8121147447)) (node (node (lf 7822230218758660702340) (lf 13087719478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 139100906021021) (lf 15101288663) (lf 3293443)) (node (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (lf 127007486189767) (lf 66527500755045) (lf 3195211)) (node (lf 15637749925) (lf 16040730831) (lf 132507191861423) (lf 83572547584016)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 132506252353737) (lf 974931)) (node (node (lf 7674638256168252850312) (lf 15033172003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388631) (lf 66526963769369) (lf 8389615707)) (node (node (lf 7896026205551489900678) (lf 15301640259) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 860289795624386718) (lf 12986944727638820388896) (lf 3522841)) (node (lf 1008894837821505680) (lf 119310502125765) (lf 132506789388489) (lf 3318163))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 14698569875) (lf 2056403)) (node (node (lf 29138736029715) (lf 1376323) (lf 29138736029715) (lf 29138736029715)) (lf 136351657132184) (lf 119311307448473) (lf 114852565098911132447113276)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 55531042054213) (lf 107598678076771388835266596) (lf 3326251)) (node (lf 10773348923200854310916) (lf 12175328519692063703106) (lf 1958123) (lf 3506535))) (node (node (node (lf 92918464454791) (lf 11275583518) (lf 92918464454791) (lf 92918464454791)) (lf 3691421747) (lf 1098997070630109332) (lf 16980582645)) (node (node (lf 86321931657363) (lf 109963242962996) (lf 86321931657363) (lf 86321931657363)) (lf 4094124085) (lf 14698569883) (lf 1024113)) (node (node (lf 34636696870935) (lf 125358687682646) (lf 34636696870935) (lf 34636696870935)) (lf 8412670170696942895236) (lf 108203214782563847118569510) (lf 3408193)) (node (lf 127005875314855) (lf 14027432133) (lf 130307497500845) (lf 3506553))) (node (node (node (lf 17043571204103) (lf 1376291) (lf 17043571204103) (lf 17043571204103)) (lf 11363716796102272647188) (lf 48934106603593) (lf 2040055)) (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 139100905906333) (lf 1843415) (lf 3547567)) (node (node (lf 2214830105) (lf 131956697071716) (lf 2214830105) (lf 2214830105)) (lf 127007083520135) (lf 66527500755017) (lf 3391821)) (node (lf 8560081976655523119240) (lf 1695887) (lf 8855513644349823500462) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2352c5bb0d49 0x11a24cfc369090a 0x15ec48449a186de 0x121c4a649a39206) (w 0x12044ae49a59296 0x11b2249c9a50926 0x1fc43d849a58856 0x11c430f846a8f63)) (q (w 0x1c64380878f08d7 0x12244d3c12908e3 0x1b3431786c89353 0x1b36244846a8d93) (w 0x97c32e80d104f9 0x26b63f9878e9357 0x1fcc3a849af8ed6 0xa4c4d9c7191363))) (q (q (w 0x26d6068825f024a 0xa924dbc7f10fdd 0x85418c86d50482 0x26e636482f705fe) (w 0x15362a686310aa5 0x1bac376872d037d 0x19142b541bf800a 0x120c09245538c76)) (q (w 0xc41ae463b8212 0x1b0c22d845f0b9e 0x26ee21b86690d52 0x54c0ad82d1028d) (w 0x26f64d6871885a3 0x123409489bf88da 0x18a423649c180b2 0x13e41e749c38c42)))) (q (q (q (w 0x18cc22e49c58a06 0x18fc22f445d88ca 0xa4a232c6690d86 0x272608889c784be) (w 0x19a44e5c6a70d85 0x10ac23f844e939b 0x2746088846e939f 0x274e215867d08fe)) (q (w 0x2756079835108c1 0x186c17380c904f9 0x40c36649d78c52 0x276632f89ca8d9b) (w 0x239a4edc8f111e6 0x277647788f30b9e 0x277e332866b1339 0x15624f0c6370d85))) (q (q (w 0x12f447049e38a56 0x24da4f2c8f111be 0x25624f3c4c10992 0x279e4f38947097e) (w 0x20dc41284bd104d 0x131c49d49e793ce 0x13144a349e98992 0x20aa4f4c9e912ee)) (q (w 0x27a441b88250986 0x27ae35386c693d3 0x23c44f6c2b91175 0x1e3c3f9878293df) (w 0x1d243ee872293e3 0x27ce3f8875e8e93 0x11424fac66b13d5 0x27e623489f793e2))))) (q (q (q (q (w 0x1f4e38087d30c55 0x1a6a4fdc65f0d35 0xadc46a49fd8cc6 0x165c34d49ff8566) (w 0x24ec4bb8a018d02 0x1f443c94a0392de 0x26c43a24a058f7a 0x1e163f88784940f)) (q (w 0x168c41b4a098f46 0xeca505c825105a 0x169c2a44a0d869e 0x5343a48280941f) (w 0x1d263d487a68503 0x1e9e19289f30e8d 0x1e1a508c37b08f1 0x114c391c7230fba))) (q (q (w 0x282428f4453829a 0x28261a4845a8f0f 0x1b124f7c9ff13dd 0x15dc4b64a138d4e) (w 0x285e4d8875c942b 0x117250cc4d90a3d 0x107c2934a1b8692 0x287e12f827e943b)) (q (w 0x9e6141861d04f1 0xa0e332865f11e5 0x1c92510c5cf0d91 0x19a44ac47258dfa) (w 0x19a44704a238cbe 0x1e7c3bd4a258cd6 0x289e10183bf0e7a 0x1152514c37d0031)))) (q (q (q (w 0x1b1a226c44d0c36 0x1bec39f445585ba 0x1fc43ed473f8406 0x19ac3634a2b8e8e) (w 0x19a422f4a2d85fa 0x22ec15688d8945f 0xacc15488bc9463 0xab44224a319462)) (q (w 0xf7c1da4a339082 0x1fc43a34a358766 0x22d44988018946f 0x233c15689049263) (w 0xab415c890a9473 0x28f62ea86c89477 0x28fe46182b9128d 0x1e2c520c7a90e99))) (q (q (w 0x1144522c27f1487 0x292632e825f148f 0x292e3d987d10f11 0x1172526c53d08a2) (w 0x20b2527c34901c6 0x852528c8350b02 0x19fc4fd4315862a 0x1e2e3d4878a93f7)) (q (w 0x28a2523c65d148d 0x62c4374a298666 0x17143644a53832a 0x295e3c287da94ab) (w 0x11423dcc7f30f71 0x1cf41014a598c52 0x296e33489ea8e7b 0x297646482b912ed)))))) (q (q (q (q (q (w 0x1b0a52fc3e30c19 0x20d24dcc9b90c6a 0x95430b4a618dc6 0x219c00c4a638bae) (w 0x27f449b486790ba 0x27f2532c5650d02 0xdec4a58a678d02 0x159424e849514ca)) (q (w 0xae44634a6588f6 0x29ae0ef88c694d3 0x29941bd8a691051 0x2524248895a94cb) (w 0x209c15b88e094db 0x2094248882694df 0x1fbe4f987ee94e3 0x197c33186e114d9))) (q (q (w 0x15943408a650d36 0x1b844ad49f388f6 0x11ec34d865f14cb 0x1a042b289f308fa) (w 0x11cc37f879693e7 0x27f44f94a6d8eb2 0x27ce23d85650d02 0x191a539c34f0a9d)) (q (w 0xabc40d46b18d62 0x18a413e4a75903e 0x29e625e869a94ef 0x29ee33185650d02) (w 0x299a53ec17b1029 0x1f743b74a678aca 0x1f763eb86f08edf 0x179253fc0050e76)))) (q (q (q (w 0x2a062a4854f044e 0x2a0e17a82fb0429 0xefc00287dd0ef1 0x2a1612f827a8fbb) (w 0x129c543c3f9070d 0x1341998a7b14ce 0x29ee2ed854894cf 0x852544c25f0521)) (q (w 0x1be2545c2f705fe 0x9b432346f98df6 0x2a363d487948df7 0x1aa43234a8f8eae) (w 0x13ac06b844e9523 0x178410a4a938cba 0x1b1c35486ab079e 0x2a2254aca8b0d92))) (q (q (w 0x11a43ca86fd0eae 0x207237ec3090cfa 0x79c21586fd056a 0xa8411f8829103e) (w 0x1a9c34d86d508ea 0x7440d783630cbe 0x1b8441c4a97809a 0x299c4138a971533)) (q (w 0x27cc2b385650d02 0x2a5e17489aa94cf 0x198434d4a9b8e9a 0x10ac33e8468953b) (w 0xfcc2ec83ce953f 0x176619986150c1e 0x1832550c42b089d 0x234a551c6150442))))) (q (q (q (q (w 0x18bc34d46dd8dba 0x1a6a552c6d508ea 0x11aa553c663094e 0x19f44e44aa9951e) (w 0x183455185e69393 0xe8c30a89569557 0x7b40f34aad897a 0x1abc10a4aaf8472)) (q (w 0x2ace54782949563 0x2ad6084825f08d6 0x211a4d4c1031351 0x1dc255bc801031a) (w 0x1bfc38f4ab98f52 0x2aee19f844a8e3f 0x1255ec0cb1085 0x1522378c6f30de2))) (q (q (w 0xcfc42446f38cc2 0xf842f34abf90a2 0x1ac2560c60f0c2a 0xcfc4734ac38876) (w 0xcfc47c4ac591be 0x1bfc3ac4ac79202 0x2b260ee82148eb3 0x1d3a565c0d1143d)) (q (w 0x29fc10146ff8dfe 0x1cee39d82028e9f 0x8523bcc779077d 0xe5217cc2f905e6) (w 0x1a6a53fc33f0b06 0x2b3e32f8acd88ea 0x2b3a568c2b511ad 0xc7a569c5650d02)))) (q (q (q (w 0x2b0410485d90a16 0x79c0f686e71336 0x265c552823f0542 0x1340d7868115a6) (w 0x2b32569c5670aca 0x2b362b286810cc2 0x1d1e3a387f10e35 0x1db2566cacd15a5)) (q (w 0x34413f4ad38f62 0x2a5442a4ad58cba 0x2af60688abc952b 0x1ff205ac0b504e5) (w 0x17742a54ad780b2 0x2b363708acc95b3 0x114456dc7850e35 0x1bb4375800495bb))) (q (q (w 0x24340ef88d68dd7 0x2b7e4d687448ddb 0x18ec570c9bd08dd 0x2b8e215867d0212) (w 0x27cc1b181870dda 0x25ac56888f301a2 0x11ba376ca67159a 0x42412f8ad19566)) (q (w 0x170c5584ae58cfa 0x2b9e56d81249563 0x6a456a4ae9889e 0x1b843764aeb834a) (w 0x26a60bb89a88ddb 0x2bb633e8311052d 0x2aba577c6a70da9 0x4244844aaf835e))))))) (q (q (q (q (q (q (w 0x1b9c557861512ce 0xe8c5338567009a 0x1bb432f869b099a 0x110c56685650d02) (w 0xa845774af18a2a 0x1bb42b38af115e7 0x18841474af18d02 0x23f4184828f852e)) (q (w 0x7443408a6b15de 0x1d443c78af108d6 0x1bb44f9856706c6 0x1a045794297959a) (w 0x29ae373890893e7 0x1344f98aaf0c2a 0x1a6c26683a30ace 0x159434086ed0cbe))) (q (q (w 0x27ce28a8443159a 0x2bbc065823f1529 0x1b9c4b3898f0c76 0x27cc1468aaf0c2a) (w 0x61c14b87010e32 0x159c02681af0666 0x13341bb83a314ce 0x1a04376865f0d36)) (q (w 0x14542218acd0aca 0x1bb611f8aee852f 0xe1a4f9c10310c5 0x159c3764a67897a) (w 0x8a418046ed8d02 0x2b360648854952b 0x1340d78af303cd 0x1bb634085670dda)))) (q (q (q (w 0x185455683f3070d 0x2a1a578c3330c02 0x1a6c2338333155a 0x1bb40f686e70cbe) (w 0x1a0414b8567009a 0x2bc44b346ed8aca 0x1340f686e7159e 0x1a0434d82970ace)) (q (w 0x2a1e376865f0aca 0x2a1c46284a7118d 0x1a0434d82970dda 0x2ad2376c65f0aca) (w 0xd642a74a878cfa 0x2ad6314846e955b 0x1c0638087510529 0xa5e376829714c9))) (q (q (w 0x1bb638e8a4104f9 0xd6422e46198c32 0x10e413786468ea3 0x1a6c5538a6684df) (w 0xfe4520c6630666 0x15940268681052e 0x299e37388ee852f 0x1a6a567c2b1052d)) (q (w 0x19f45684af18992 0x2bce15c81e695a3 0x11ba57ac4c9070d 0x19f414c8af7951e) (w 0x2be621588c68533 0xc161828209060d 0xa5c02681af15e5 0x2bee26089fc860f))))) (q (q (q (q (w 0x18bc1fc8af50d35 0x2bd61998aa50daa 0xa5c5678307047e 0x159c2b2804d0d02) (w 0x8fc1588af2852f 0xc1e02681af15ea 0x1a6c1c384c31191 0x2a9436a862f07f2)) (q (w 0x6bc0f3823f159f 0x255a579c04d0666 0x259c25c8ae50856 0x20d44ba88ef1212) (w 0x10ac4ad4af588f6 0x24344b584b915ca 0x1b7c41c897911e6 0x1a6c2ec847b15ea))) (q (q (w 0x18bc35686a71562 0xd8c0d781d10b86 0x2434543896a8bb3 0x18be32f88390506) (w 0x1bf2572c6df1211 0x2b9454388270856 0x2bd636f89668dfb 0x2b8c47146fd8dfa)) (q (w 0x1bf440e88e111b2 0x120c471462f8c5e 0x9f237ec81d11c2 0x2bfe5768afd940e) (w 0x21ac12f810905d2 0x2bfa580c48311f6 0x205412f82e90222 0x2bfe57a8b01103e)))) (q (q (q (w 0x20e44b5848312b5 0x2ec31786fd15fe 0xd340b480190172 0x271420a83b70a4e) (w 0x82410982d51582 0x18d4324865f0cc2 0x1a6c08f831f0c66 0x6bc0e884c30a0e)) (q (w 0xe1c52086d506c6 0x7740f885d907f2 0xa5c5578af3056a 0xccc2b386810aca) (w 0x120c543411f809a 0x23fc4ae88e5129a 0xfe4520811f1056 0xad4026836303a2))) (q (q (w 0x15942b3829715e6 0x126449d411f8d02 0x2a9c27f882b129a 0xa3c4d981248bb3) (w 0x2534080817501a2 0x13fc43788ff11ca 0xc2455381d10a1e 0x13fc415462f954a)) (q (w 0xdec2ec862f0c6b 0x1a0457982b5023e 0x47e14b85670aca 0x47c0ef82a1159d) (w 0x159402683330d02 0x1a0418382970ace 0x152a08fc5670aca 0x15962a7830787c6)))))) (q (q (q (q (q (w 0x183a2ecc7f30f5d 0x2b8a317c61507c2 0x13c422747f38906 0x4e409d8a26938b) (w 0x162c297856c8277 0x1c08e4a878d02 0x27c4227411d8012 0x1ea43df4aa5934a)) (q (w 0x2b3e32c8450955f 0x15723b8caaf0ee1 0x26bc1cc4aaf8c4a 0x26be297856a8733) (w 0x11fc4e789f108dd 0x273e215867906d2 0x189c3d487bf0ab9 0x19e423782990f2a))) (q (q (w 0x1efe20a85268f2b 0x1ef2525ca4b0a71 0x11fc22847bd8fa2 0x2b8e1c6842b158a) (w 0x2bce49b85a912ad 0x1d3a09dc0810275 0x4e409b807f0102 0x1fe0b6816302ce)) (q (w 0x15b2040c7d10f65 0x11ba3d9c1d106c6 0x26b43ec47d1955e 0xb6a57fc46b155f) (w 0xce429e41418282 0x295e52b844e9603 0x2512581c5cf0d89 0x1e3a582c96706d2)))) (q (q (q (w 0xcfc237853d0bb2 0x15b22ecc52b06d2 0x18f436a478f808a 0x2c261f08526960f) (w 0x15aa37cc6f90009 0xc6418a4b0b8d0e 0x2c36295855a862b 0x482587c37f0769)) (q (w 0x191a090c009000e 0x1d8c3b04b1185a6 0x2c4e21280a08ec3 0x19e41b4852b0ab9) (w 0x2c5e55886d4962b 0x2c6620f85930769 0x269258dc48d128d 0x35c4e24b1d88fe))) (q (q (w 0x10ac5524b1f8cba 0x2c861b48468954b 0x1b0a395c7630e55 0xdfc58c4b238a8a) (w 0x1b6c371899a9633 0x21f4088890c964b 0x1b0c31e8550964f 0x252419f89829653)) (q (w 0xac11281cc9657 0x6c41394b2d835a 0xe2e199838a84e7 0xe122ffc5bf0bfd) (w 0xccc1c443858666 0x14c619b85308713 0x11021c3c333070d 0xcc41b04441866a))))) (q (q (q (q (w 0xd6e198835a86c3 0xd7a1aec33106b9 0x6bc0f3435f8662 0x178e2de85e283cf) (w 0x179a2f2c5bd0bc9 0x6b40e645e78b7a 0x72e0d681ca839b 0x2a9a0e7c1ad039d)) (q (w 0xb6405a4aa78d06 0xb662da85cc816b 0x7620ebc1a703ad 0xca41a341d9834e) (w 0xdce1958372868f 0x17aa0dec1a50379 0x16e429645cd8b6e 0x17ae3288a1e8a5b))) (q (q (w 0x29ca50fc65d1595 0x199c56c4a738cda 0x2ab63368aac9597 0x267a56cc5791629) (w 0x19e44d0499f8cf2 0x2bb60888aec9343 0x271258ac6671651 0xf344dd49c58caa)) (q (w 0x26e635389b89377 0x6fa2ecc6790bb1 0x1bdc00241bf834a 0x1bbe37780048def) (w 0x2aa002c6f50009 0x1cdc10140ab8e22 0x80e39c82028deb 0xefa388c775077d)))) (q (q (q (w 0x1dec1df47378eee 0xefe3be83be8e73 0x14b21eec77f07b9 0x1f54315452d8f5a) (w 0x1dd63f386a48c57 0x1a923bbc7eb0d49 0x1fc405546a58fd2 0xf763f883dc8157)) (q (w 0x1c72315c7f10c55 0x1ea4394471d8f52 0x1c9e3b187268e53 0x1bd2387c7630e1d) (w 0x1f8c38846f58fc6 0x1bbe3f286ee8e23 0x1cda101c7e50405 0x1f5c38347378fca))) (q (q (w 0x1cce3eb87328e0f 0x123b1c7cb0ecd 0x1e7c37b40058f96 0x1ce63cf87388def) (w 0x1c2a397c75b0e5d 0xf1c00c470b8eb6 0xcd619a8018878f 0x62198c3310031)) (q (w 0xc9c00c475b911a 0xcce1998018864f 0x6219bc3370031 0xf3400c43c38786) (w 0x1d9e4608018879b 0x623bdc9210031 0x245400c477d9222 0x1e7e49a80188eff)))))))) (q (q (q (q (q (q (q (w 0x623d4c92d0031 0x23dc00c47ad9232 0x1f5649280188f97 0x623ebc8230031) (w 0x237400c47e3923a 0x6640180188fcb 0xf3a00bc017079d 0x341e747e79122)) (q (w 0x4e00983ce801b 0x14c21e7c8ad0fcd 0x6c405a45318366 0x1d6e0d1875a816b) (w 0xcda193c88f064d 0x6ac29643378366 0x1d9e44087668a5b 0x1df23bdc8a50ef5))) (q (q (w 0x22643bf477d912a 0x1e7e45c879e8eff 0x1eb23d4c8b10f51 0x22243e547ad913a) (w 0x1f5645487d48f97 0x1f8a3ebc8190fad 0x22143f247e39142 0x663fd80188fcb)) (q (w 0x26e23f3c3c51375 0x15e42ec47e98d16 0x4c00683348bb3 0x272450b83248fd7) (w 0x140c3f547f18622 0x10e421b85bd0baa 0x1fae334845f08ca 0x1fee13182610e9d)))) (q (q (q (w 0x3400980171261 0x44414948039326 0x1a3c2b648238622 0xa4a448c1df111b) (w 0x106430648ad8eb2 0x140c00948c18ba2 0x8a436348dd89f2 0x18fc488c5e311ef)) (q (w 0x19a422f845d07c6 0x28ac13e491588ca 0x107c2d683b49233 0x12042458936923b) (w 0x193c326894e9243 0x237c1b488e8924b 0x16542f6860e925b 0x10cc1b586f0926b))) (q (q (w 0xf724dcc46d08d6 0x13cc19e80750812 0x160447340758b92 0x1604484433d91de) (w 0x161c49e43dd9202 0x12044d244098b02 0x244436144f38cea 0x192c32689828b93)) (q (w 0x21a418888f89223 0x193432888e69377 0x116c1f185c8942f 0x19a44e686a71457) (w 0x260c2c289489653 0x17b42ca8552965f 0x2cc619c85388aa7 0x20c0b1813b02cd))))) (q (q (q (q (w 0xb9c3f8413b82ce 0x97c57e89c88fe3 0x15aa59ac3111667 0x256259bc5ed03be) (w 0x10b43ee4b39892a 0x2b6c2264b3b885e 0x1e1452c827c967b 0x3f43784b3f946e)) (q (w 0x50613581409683 0xa4a5a1c2650e9d 0x112a07ec0fd04ce 0x14d43154b4589c2) (w 0x30407d8124968f 0x2d26284880281f7 0x113c314861f0525 0x1c6c38c87851362))) (q (q (w 0xa4a5a5c101024a 0x1aac3634b4d8c52 0x1c560028714969f 0xc9a5a8c3e500f5) (w 0x1bda5a9c0e501e6 0x14ec4514b55817a 0x2d025abc1a50356 0x19c44ea4b41820a)) (q (w 0xcb4194844a93ab 0x2d6e2eb8a1296b3 0x16d438887c305b1 0x2d7610d82d88f87) (w 0x157206ec71501b9 0x8bc5864715807e 0xd0c59d422f8462 0x8c65ac844f089a)))) (q (q (q (w 0x1f8201ec03d0e29 0x1a4c09487158e3e 0x2d86287887c96bf 0x14e25b1c5ed0c29) (w 0x19043634b658a56 0x1cfc3e34b678516 0x14e25aec5b516ba 0x19ac5b34b6987b6)) (q (w 0x19cc295803c96cf 0x2db62e286c296d7 0x1dea5b7c0330661 0x2dc600680170026) (w 0x4925b9c6731619 0x3cc3cf4b758e3a 0x2dbe0d68b6e96ef 0x1dc205870b0f01))) (q (q (w 0x16e429c440b87aa 0x40414a45b58b6a 0x19ac17d8b5a8e17 0x1e060e882a485f7) (w 0x118a5adc0170665 0x78c2b54b319662 0x4c3d64b798be2 0x2dee4b28017001a)) (q (w 0x200a5bec42d0895 0x90410a4b7f8d52 0x18f4355856d0ad2 0x2e0636486c70bae) (w 0x2e0e2c9837b0769 0x2e1620784171005 0x15ba5c3c6ab0d89 0x175c3624b898be2)))))) (q (q (q (q (q (w 0x2dba5c5c2151506 0x341ae4b8d8026 0x2e463ac87c0971f 0x26ce09489b3051d) (w 0x26ca5a2c42d1689 0x143c4354b938202 0x2e4e1888b92972b 0x24325cbc2fd1479)) (q (w 0x1ec429c4b9989d2 0xdd41be8b5a9737 0x5c00987a896b7 0x3941994b9d931e) (w 0x2e8621a89d4973f 0xa2a5d1c34d076d 0xd841d94ba584d6 0x9040f34ba7946a))) (q (q (w 0x14c25d4c56d0ad2 0xa41d645318b82 0xd841d64bab876a 0x2ebe0728460975b) (w 0x2ec637386e11335 0x27325d9c5f31555 0xc7436a4bb58baa 0x19fc34d4bb78bea)) (q (w 0x1b1c144845e9773 0x2ef6080886c9777 0x2d2a5dfc63908bd 0x32c4e24bc18cb2) (w 0x40418882929787 0x2f1e1f1835c978b 0x112a5e4c1b503fd 0x59a3dac7b50f16)))) (q (q (q (w 0xa420b3c1010622 0x2f2e33d830f03a6 0x2d045e6c1d50529 0x2d0639e873b0dee) (w 0xfbe1f783ed0ab1 0x243a3e4c7c90b99 0x2f3e1958329072a 0x15a25e8c21d0379)) (q (w 0x2cda5e9c5ed0b26 0xc441474b378b2a 0x19ec5a04bd58202 0x15a408f856a9683) (w 0x11dc1c3411f8cfe 0x110223bc04b07f2 0x1c5c08a4bd78166 0x9c03d4115800a))) (q (q (w 0x232a013c09d013e 0x1b7c469407b8b46 0x1c5e1fc838a813b 0x235a5ecc68b15dd) (w 0x11043234bdb8dbe 0x2f7e2e786c297bb 0x185a3c7c0430f1d 0x171429c4be18ba2)) (q (w 0x232c2c088d297c7 0x186030833497cb 0xd1a5f3c11109e5 0x234a3b2c6eb0eca) (w 0x71c2a54be98af6 0x161c4694beb8ba6 0x2fbe37388d297db 0xa5e2b482970ad5))))) (q (q (q (q (w 0x232255dc6591575 0x14bc2a54bf18dce 0x162c29786f297e7 0x2fde37088d697eb) (w 0x26925fcc43508f1 0x14bc14b4bfb8cf2 0x1f0a5fec6810b16 0x28142ac4bff843a)) (q (w 0x28142ae4c0188d6 0x301621a845a9807 0x116a603c33f1499 0x185a604c4b7069e) (w 0x292c2284c0b883e 0x303619f844c9497 0x74c5a14c0f8922 0x2d0e147829301fa))) (q (q (w 0x2002608c10908dd 0x100c212839700b2 0x191a1cbc3290656 0x30563308c138a5e) (w 0x117a60bc2b9117d 0x198c60cc45b0062 0x236c15a88be9837 0x125459e8124983b)) (q (w 0x2cf6065818109d6 0x2d66274865516b1 0x49260fc2b511b5 0x61c0924c218192) (w 0x32c275844c9847 0x309e60b8820984b 0xcb419584831821 0x290c13e4c298cfa)))) (q (q (q (w 0x26b43ec86929857 0x3bc1a8845c985b 0x19342c28538985f 0xca42e285cf123e) (w 0x1b8c4954c31865e 0x30d620f890e9867 0x274261bc2b3117d 0x15a24e8c32d0656)) (q (w 0x1a1c2fc8c3986ee 0x30f6372891a9877 0x1b0a61fc6db1265 0x7a42b54c418cce) (w 0x1a1c2f689350a96 0x22fc49186670a5e 0x15cc2c2857f123e 0x2043ed8c310d26))) (q (q (w 0x5c00683269863 0x311606b827c9887 0x2842623c2270395 0x151c2314a118d1a) (w 0x312e6168c109893 0x102a230c34f08c1 0x19a4365440b8122 0x245c2c28c4a989b)) (q (w 0x11ec25b84a3121e 0x312e33b832d0656 0x30d25d6cbab1759 0x1a9c5164397872e) (w 0x22b64568796986b 0x313e0e1852f14e5 0x247c36185cf1255 0x312e3348c4b0dc6))))))) (q (q (q (q (q (q (w 0x246a628c5d50d85 0xb744f54c538dce 0x1e3437f89ab18ab 0xcb424a80d108a2) (w 0x315e32e865f0652 0x27aa62cc6a7176d 0x1bfc3db4c5b8cbe 0x317606887f28f6f)) (q (w 0x2ee262fc65f0d8d 0x1a0434d4c618b52 0x309624a8c2498c7 0x319632f84b908bd) (w 0x319e1bd85971469 0x1e0c4d68c29184d 0x29b2613c47d16b2 0xc4408889c90cfa))) (q (q (w 0x141c27f8865122e 0x1a6a536c32d0656 0x318a634c6810b22 0x13fc48b4c6b8b16) (w 0x58c394875698db 0x31be0808bc50622 0x197c638c6830d35 0xfd421d801298e7)) (q (w 0x12c41da8a3508f2 0x10e02180490d06 0x31d634184ad0d35 0x153a63bc5cf0a95) (w 0x12423c4c7986b6 0x1974068845098f7 0x152a63ec329065a 0x151434d4c7f850e)))) (q (q (q (w 0x3206232845d0c72 0x244a641c0590251 0x309e5dc8663184e 0xcb419584891821) (w 0x95c30a4c858cfa 0x97c32b827c990f 0x322e173827c9913 0x2822230c66d08c1)) (q (w 0x10d42528c8d8cd2 0x19a4074845e991f 0x324e21a84a91923 0x30a264ac40f076d) (w 0xca419680cb13ee 0x2f7e3338bde9853 0x1a9c5168a6d11b5 0x326631f86c6992f))) (q (q (w 0x24aa64dc25f0c55 0x100c1cb8bcf0b0e 0x97c13e4397921e 0x1b6c64b8932979f) (w 0x193c6148847192f 0x12ac25b89171226 0x23d2255c47b11ea 0x141c4324c29992e)) (q (w 0x1e5c3ac861d178a 0x19dc195832d1822 0x24cc3538c4a992f 0x128c48b8c970db6) (w 0x30c44954c4b88f6 0x1b8c3c487851266 0x193c06584510db6 0x30a44238c4b1226))))) (q (q (q (q (w 0x11ec33b8329065a 0x12ae255890f11ea 0x1a4c3ec89ad153d 0x245c23d86770656) (w 0x12ec489864f095e 0x30a647a84ab1042 0x272e33385cf1395 0x247c2c3892b187e)) (q (w 0x13144878c290b0a 0x492255c4ab1042 0x2b76194832d15ba 0x70c2a585cf187d) (w 0x3022614c66f117e 0x244c4878917086a 0x30c624d84a1091e 0x312e4d68c1118d9))) (q (q (w 0x149c20f83970ed6 0x19dc196832b1862 0x31b61a7845c872f 0x312c3ec4c9781da) (w 0x23d433b832d0656 0x211c17e8c3e9897 0x327605d80cb0516 0x245c080850110c9)) (q (w 0x70c64e87f315ba 0x1914195864f117e 0xe5c0b48c311852 0x12ac3378c371042) (w 0x1b0c61f439791ea 0xe5c489845b0a86 0x12ac614863d0c86 0x168445f43978cde)))) (q (q (q (w 0x10e419a4397872e 0x13f427b80128c8b 0x117c22d8b530692 0x244c48b8671086a) (w 0x128424d848f121e 0x12ac4948c371042 0x20840c888649853 0xcb41958c1113a2)) (q (w 0xdf448b8c2d13a3 0x248c2bb88bf123a 0x30b632686771632 0x1b6c4998a8313e9) (w 0x27d6494888f04a6 0x17142b38bc90a7d 0xcbc1948c0b0c2a 0x27d438b85ad083e))) (q (q (w 0x1ec42338c2d123a 0x107c29389d10f22 0x14fe45f864d0cee 0x8524e8c6770d25) (w 0x95412986f5058a 0x8d40de86110e5a 0x15742e2821d0bd2 0x1ee429e85390ab2)) (q (w 0x27443ed87d90f62 0x248c2bb88bf0b5a 0xcac29f89171706 0x249c4458929111e) (w 0x19dc19783290006 0x14fe20f864d04ea 0x2d4c445c43908bd 0x27d430b488f8ce2)))))) (q (q (q (q (q (w 0xc9c447836107c6 0xea4014841f00c6 0xe5c48f8c290a7e 0xc9e45f88f50956) (w 0xdec48b8109134d 0x312c34985771246 0xeb402880711042 0xc9c45f85ad076e)) (q (w 0xcac20f852702d2 0x193425588f50cee 0xc9e6148397123e 0x1cbc3e386db05b1) (w 0x14e410e81bd0776 0x27443ed87b10a7a 0x30a4193890f0b0a 0xc1cb891f0c9a))) (q (q (w 0x9d447a832f0652 0x4c62140038c02 0xc9e2e78b86837b 0x184a0dec9290379) (w 0x120434943978476 0x10e423043bb8c9e 0xe0018c3288c3 0x2c0a255c52f0a9d)) (q (w 0x5a43df453f8cce 0x223e61584508e5f 0x236c48fca6d11e9 0x106429340038006) (w 0x249e51b827c9247 0x1b0a494c62b0ea5 0xf844fac45b0c7e 0x3072536c66907be)))) (q (q (q (w 0xe001892f123e 0x61c62e491f98a6 0x236c25e88211226 0xcac15a869b0572) (w 0x2c0e001891b11ea 0x32125a9c2e904f5 0x244c4108b5913e2 0x2e0e51b827a96b3)) (q (w 0x15b2508c43d1421 0xdec3418ba90086 0x1b8448d40438b2e 0x1a6c32f89330006) (w 0x247c49585a90d06 0x12f45ac4b878962 0x246c47a847b0992 0x309c5c389170006))) (q (q (w 0x24ac2d480031236 0x23d45c38917123e 0x24ac2d489fa96b3 0x2c0c45f4bc9923e) (w 0x24cc32f8bc90d2a 0x247c49585a916b2 0x307a581cb87122e 0x1e40504b5998fa)) (q (w 0x142c0de8b87883a 0x200455b82570a22 0x21940288059108e 0x308c5e281290192) (w 0xad446d825f030e 0x1d64084891f1256 0x19f464287970e3e 0x243c60b8821093a))))) (q (q (q (q (w 0x23d4001891b1606 0x2b6c09341bd917e 0x1a9c17e853e9003 0x6f45538916908f) (w 0x247c49588bf0b56 0xba462b8932837b 0x1bfc15a88db1356 0x6f44898b590f1a)) (q (w 0x305c410849d117e 0x246c47a8b03121e 0x103c30a41bd8006 0x185c1fb860e90cb) (w 0x243e3448c5891eb 0x185248fc5f70c1d 0xc61e492b8be6 0x325a001c1bd125e))) (q (q (w 0xd3c60241bd897e 0x2ade15688be9267 0x190c2a78c470a91 0x107c1db46338c66) (w 0x118607084609607 0x18aa5accb6d0a71 0x19a422d4b6d84ee 0x30162f48aee9793)) (q (w 0xa60bc2250395 0x11fc4ad4ab7956e 0x256a60ec94912d6 0x1b7c4ce4c1f8dbe) (w 0xf8c1b04c279332 0x18ea614c3ad1756 0x10445d94c2b81a2 0x270c14a4bb38782)))) (q (q (q (w 0x3400b877e985b 0x502618c9550026 0xc5458b4141862e 0x1d3a58bc68b04aa) (w 0x2f2c14a830b0146 0x94c30740a38522 0x1d3e3648a8b0be2 0xedc1fd80450715)) (q (w 0x1a1c2b44c33875a 0x1bee34786fa986f 0x17b42b7c6870add 0x27f625c89fc987b) (w 0x88c61fc0330395 0x1b0c31e854b0de6 0x75a379c5cf1442 0x310e2ac855d046a))) (q (q (w 0x1fe2625c52f1121 0x29f2629c18902f6 0x36437c4a7d830e 0x5c3eb4c57818a) (w 0x3176419800d0026 0x321620684150025 0x325e2bf85871311 0x1a4a5ecc31517b1)) (q (w 0x270c1494c9d8ca2 0x26c4084867d193f 0xb3410a4ca1935a 0x328e36386c30452) (w 0x2a0c5458acd11dd 0x2e72566c98f1162 0x9ca5cec98f001a 0x3082142c0af050a))))))))) (q (q (q (q (q (q (q (q (w 0x1fec13e4c2182d6 0x24ce33689328ff7 0x97c13180250229 0x456224827d04f2) (w 0x2822625c58f1895 0x17fa504c6430c62 0xc0a652c2470802 0x21fa653c205041e)) (q (w 0x6a45a94ca9856a 0x2a3458e4b53834a 0x19f44e481110eae 0x1a9639c86a4963b) (w 0x2d4a655c2b910fd 0x1c543494b538cae 0x10ac2ec4715824a 0x2b64502846a8bb3))) (q (q (w 0xd8c2354cad86d2 0x2e862528ba0995f 0x14f2658c6db1165 0x6ac0d28cb3867e) (w 0x32de2c28892996b 0x26ba308c41f0c21 0xa9c43f49af83c6 0x22dc2e788a29973)) (q (w 0x1d6a325c64b0c9a 0x32ee46e8017001a 0x2fca65ec2b310fd 0x228c45381c30b9e) (w 0x15cc33585850afe 0x226a65fc587115e 0x69c27f82950212 0x226a660c6770352)))) (q (q (q (w 0x5fc065863b09fe 0x1c743538a2d107a 0x32f440b8cc10eae 0x2c62661ccb9110e) (w 0x229c457875b00c6 0x15dc2c080e510fe 0x10d45d088a308be 0x1d6e25b866b1266)) (q (w 0x11b405d842908bd 0x2e862938169024a 0x21fc4538c4f1145 0x107c457857b0b02) (w 0x226c24781091742 0x19dc33584b70eb6 0x33043ab8a8d0e3a 0x32e44438cbd102e))) (q (q (w 0x1d6e2b98cc3112e 0x1d6c4498cbf10fd 0x22bc32589cc8eb7 0x2c02325c6930dc6) (w 0x10d44518bc90c9a 0x128444d88931266 0x1d6c325847b091e 0x1ec43ec8cc3112e)) (q (w 0x69466087531362 0x32f440b86770356 0x22ca325ccb9110e 0xa52325c64b1952) (w 0x71c565475b8212 0x2c06372889e9267 0x192e65488b30c96 0x1c2c5d0c50f10b5))))) (q (q (q (q (w 0x11b2385c1a9034e 0x1a1c5774c4f8c36 0x1c2c44d4cb98bda 0x6a40d382950212) (w 0x32f61f1835a8e17 0x32fe0d481a70eb5 0x32c2274c4e91541 0x192e32588b71952)) (q (w 0x220a550c1dd1711 0x9ea5c4c64b05d2 0x69432588830cae 0x2e265c481a9146e) (w 0x32a62b583fb070d 0x228c5ab85c7115d 0x195c2b985a50b56 0x220a2e3c64b1106))) (q (q (w 0x118a5a9c64b16a6 0x2192658c66d069e 0x12f45dc48658be6 0x12f46304cc18cc6) (w 0x3316157887e9987 0x332636d8cc79166 0x69c664875b110d 0x1d6e5c487530352)) (q (w 0x1b84664c507113d 0x221c14a811110b6 0x6a40d38b890ea6 0x2e24156887e9713) (w 0x47a3adc75b102e 0x281c65f4b898bda 0x192c44181a5143e 0x287e261869a940f)))) (q (q (q (w 0x1852662ccc5110d 0x32e42f68319162e 0x1dd258bc8ab0346 0x22bc2c383470ec6) (w 0x228c33386c30b9e 0x1a7445b82010002 0x107c2b98b168003 0x15dc45386e5113e)) (q (w 0x22dc4d88cbf110e 0x22bc2c288930eb6 0x28dc3ed86930b02 0x192c441865d15d6) (w 0x1a4c000887f0902 0xf5c26b8a370fb6 0x344227845115d6 0x6a43e984810eb6))) (q (q (w 0x192c441865d0356 0xc8c54442018856 0x220c0d382ad110e 0x1bfc13d83238c96) (w 0x6940d483bb0fc2 0x161e32588830cba 0x2c0a58bc4c51439 0x16144498071098a)) (q (w 0xf5c26b83390002 0x220c32e844f08a2 0x1d3a000c5730c96 0x161445388a30b9e) (w 0x65458b88930afe 0x227c00080d7107a 0x15cc37186e5115e 0x22ac0d1887f0b0e)))))) (q (q (q (q (q (w 0x26c4240875b116e 0x19740d581a90fa6 0x205c215864b1106 0x8ac2f140018402) (w 0x4459420187ce 0x228c58b8cb68003 0x227c353853f032a 0x20f437186e5115e)) (q (w 0x1a4c40b80d705ba 0x1f64575827f04f6 0x6940d480010e8a 0x220c32e875b116e) (w 0x645984810c96 0x9ec40b832310fd 0x19740d281a915d6 0x1d6437f864b1106))) (q (q (w 0x228a000c0010f1a 0x205a191c893196a 0x450385879956 0x27f2000c001198a) (w 0x313c13d4a078cfe 0x2a3435386c705ba 0x4243a98757146e 0x220c0d281a9197e)) (q (w 0x444b86690c96 0x11ec662875b116e 0x19fc57d869b102e 0x22dc00088970cd2) (w 0x18fc2314c4f8eb6 0xb742e28339189a 0x9ec5ab853d0176 0x1eec37f87b104fe)))) (q (q (q (w 0x229c32d8ad90f82 0x16942cc88931146 0x6940d481a70b5e 0x19a432588830356) (w 0x1d6c45b8001112e 0x205a0d5cc4f0ae6 0x6ac43f48938572 0x313633484548357)) (q (w 0x6ac45986e51991 0x69c14a811110b6 0x1c4099485b8352 0x12ec64c845e989f) (w 0xb745808c998cd2 0x28dc2f5827b0176 0x6940d4885b0ea6 0x1d6c45b8001112e))) (q (q (w 0x220c0d588b30ca2 0x22ca42dc8170c96 0x149a580c1ab0dca 0xb9c41e4cab87ea) (w 0x220c16e8c9901d2 0x22ac65d483d8c96 0x16044574c9989f2 0x176c2ea88a316ae)) (q (w 0x8a45ec83fd1932 0x68c4f589cd0b8a 0x220c32886691156 0x1d2c04081a38c96) (w 0x2c0444f883d04f6 0x1d6c45b81a50352 0x22cc3288001112e 0x205c32588830356))))) (q (q (q (q (w 0x149a41ec85b110e 0x26ba42dc41f096e 0x68c44348ab8d1e 0x1d2c4d88081197e) (w 0x27ac16e827b0e8a 0x225c33481a50352 0x19443ad88b70002 0x192c44181ab1166)) (q (w 0x2c0444f4001907a 0x1b7c45b40018002 0x331c44341a38cbe 0x6000867d0cea) (w 0x2e820d5c5911711 0x221c3a289b117aa 0xae440b82af15d6 0x226c3258883034e))) (q (q (w 0x2a9a0d3c87f0002 0x225c43f875b8b56 0x69e000889b034e 0x205e0008aa71135) (w 0x171e5a987b70b8d 0x1a9c3a98c4d1705 0x19ec2e388b70e16 0x6940d482af110e)) (q (w 0x228c32d8599114e 0x220c43f88170b4a 0x69643f88930c96 0x68c0008c711135) (w 0xc8a0d1c1a7115e 0x19742b985a50b5e 0x192c44181a5112e 0x12b4373889e8353)))) (q (q (q (w 0x22bc000889b0346 0x20443f81a9034e 0x2bac44141a38e96 0x68c0d288970c96) (w 0x13fc44f41a38b0e 0x22cc000889b0dca 0x45c50840018346 0x696019835a8347)) (q (w 0x69e2ea84190c2d 0x14b20d4cab71041 0x197c5094323865e 0x14b663e81a8865f) (w 0x2822230c4bf08c1 0x12cc0d14587896e 0x171e2bb8b728347 0xa5a325c57716d5))) (q (q (w 0x1a1c59b42978d02 0xeee33a83ba8e17 0x319a3dbc66d1811 0x199c19348178962) (w 0x20863408c14864f 0x208a41ec5951541 0x5bc3f848238cfa 0x59e0ba81668fe3)) (q (w 0x2eca43fc67d1821 0x11fc2ec48838796 0x221e32e8b3e8bb3 0x31ba449cadd0351) (w 0x1984379489782ea 0x226e3358b8a8de7 0x1d3a44fc67d1859 0x19642ec474f8b2a))))))) (q (q (q (q (q (q (w 0x1bce2ce86f28bb3 0x228e46a806f101d 0x229e46a80631261 0xefa1f2c3e502ad) (w 0x2d52457c4e109ce 0x3122459c001018e 0x1b1c3648b670c7e 0x2e3245bc0f105fa)) (q (w 0xe9430a85f7002e 0x178c1ae81f703ea 0x85401983e3039a 0x6b4113845f08c6) (w 0x170c31f86ab0d52 0xbf45168b670d92 0x11420fbc66901e2 0x1e4459049af96da))) (q (q (w 0x1b24100815a9413 0x284644387da8403 0x246632889191939 0x9fa191c3230fa5) (w 0x43b24aa18376 0x2ade52182788ecb 0x56c004818f028d 0x51e59681cd02b2)) (q (w 0x18320adc6a91459 0x26b444f4add874a 0x26f44d2489f9362 0x19e44c549bd824a) (w 0xda42ac4aeb8cea 0x2dc2580c52b0ab3 0x1a2c3234b2192fa 0xdbc3ee4b2d8d4e)))) (q (q (q (w 0x45fd846901fe 0x19e41b4846e8fbb 0x2cfe0798b9e966f 0x2cfc231839f08bd) (w 0x4341338294873f 0x1bac38980da967f 0x2abc1dd40db8002 0x16144a244f389e6)) (q (w 0x15ba204c40912fe 0x19dc47e47138bf6 0x19f44b446778cea 0x36a33bc6771216) (w 0x36e084810d0226 0x2dea251c4a31791 0x1da41b94aaf89f2 0x17242ee86c286e7))) (q (q (w 0x18c432184628ed3 0x40c0ba812896a7 0x1fe000807e96ab 0x12375c0010dd5) (w 0x437740058002 0x2cee0008b3a8ddf 0x1bc237cc0010df1 0x437b46f18002)) (q (w 0x1cf6000873c8def 0x1cfa09dc0010275 0x439d473f8002 0x1bd600086f48e77) (w 0x26e2101c0010405 0x411849b98002 0x289e0008a268463 0x2d7206ec00101b9))))) (q (q (q (q (w 0x45a04b578002 0x2d0e0008b429683 0x452051c0010145 0x43fd41158002) (w 0x60008c568ff7 0x2d7641b84a912d1 0x2d7425384c11051 0x1bdc39a81d896bb)) (q (w 0x24042bb890296d7 0x77c2c7856a96db 0x1bac3814b718a5e 0x1ccc0eb4b7380b6) (w 0x135c35241d78e76 0x8c63c2862b0462 0x26f2352c52b180d 0x32c399c67d0212))) (q (q (w 0x3400987e29707 0x18325c4c973002e 0xefa5c5c5d5082e 0x12644614b8d8df2) (w 0x6bc5644b9f918a 0x26925d0c56f1593 0x8c0df4bb38906 0x26f25eac27b04fa)) (q (w 0xc025fdc1750206 0x15b2603c205041e 0x302634681e10706 0x304632e82e71889) (w 0x248449c84971295 0x305619d8b8c9243 0x3ac616c4bf08b9 0x4241494c4986a2)))) (q (q (q (w 0x15c262bc25f0cfa 0x107c3064c6783be 0x152a637c5bd0b7e 0x1a3c5b84c71834a) (w 0x31f6022838696e3 0x15a264cc5890ad5 0x17042df856b009a 0x32de5f38876996b)) (q (w 0x241a65dc2730c8d 0x1a2c2838965196e 0x16fc2e186d50d12 0x15663138558996f) (w 0x227a65fc6870da9 0x1be41b9489f8212 0xa54314887e86e7 0x170c32f86c2998b))) (q (q (w 0x30fc2a44cc78b7a 0x3841994c3f8a96 0x164c2cd825a9993 0x265a105c2110416) (w 0x1b944c9425b8db6 0x170c33486c29997 0x2d3443f4ccd8b7a 0x12b42618386969b)) (q (w 0x33460f6856a999f 0x263a251c4350945 0x16544c98cd38dc6 0x2c2c66ac8d10b32) (w 0x335e2e085bf009a 0x334266cc6e512e5 0x23442e085bf19aa 0xf2c66b83870d1a)))))) (q (q (q (q (q (w 0x16fc3478c6699a3 0x33542b74c678b82 0x7bc61b4cd58b7e 0x23442e085bf19aa) (w 0x2c2c0f688d083df 0x16fc0f78cd10416 0x26b423441ef8b82 0x1a4c4aa842b0fb2)) (q (w 0x170c3618ccd0c92 0x13fc4b2848b0b7a 0x25941b48c6f1286 0x31bc4a1857f09fe) (w 0x1b8c4cb8973131e 0x261c33986db0dca 0x1b844cb41ef83de 0x82e0f78993198e))) (q (q (w 0x1b5428382af063d 0x16fc2e1820b12e6 0x264c33f82130422 0x331c4cb41ef83de) (w 0xdc408987d08417 0x7be0f788d08fa3 0x7be0f781fb11a1 0x250a0fdc04d18f5)) (q (w 0x12bc262896506d2 0x1b8c637898e98f7 0x331e0da827a98df 0x263c105c6df0415) (w 0x16f42df81ef0c1e 0x33560da827899a3 0x33444c785ab11a1 0x1264068888699a3)))) (q (q (q (w 0x14e4569839499af 0x82e1058cd095a7 0x9f2668c30918ad 0x2f4429c4cdb85ba) (w 0xcfc4434bd18a7a 0x107c4a14cdd81a2 0x264c24f84a112e6 0x1b6c4c94cdf8416)) (q (w 0x128c4b24ce18416 0xce419f836912aa 0x202c02c839d0736 0x336466f8403084a) (w 0x193434987df1572 0x250c4c3897d0ce6 0x16b42ca85a119be 0x234430786130ae6))) (q (q (w 0x16fc4c78ce1132e 0x82c4c981ef0b7a 0x1b8c4c9439b9066 0x33121cdc39b0416) (w 0x202e084803b0072 0x1cc2419cc67130d 0x1d424bec1d90406 0x31ec419475181de)) (q (w 0x2342419c39b06c6 0x30da4cbc39b0566 0x20cc33389870b66 0x184c361836318f6) (w 0x16fc2e1852108d2 0x19d40f785c10b7a 0x131423d820b1326 0xe6c25d89550856))))) (q (q (q (q (w 0x16cc283831e8b67 0x25541098211196e 0x82c4c9839b0976 0x1a4c3ec89ad04b6) (w 0x265c47686510cea 0x25cc23d820b1326 0x1c448e8cd28423 0x319c4c383691286)) (q (w 0x26b4234836311a2 0x10ac24083bb0fb2 0x19d41cd8ccd12aa 0x264c12d820b1326) (w 0x141c43b42138416 0xeec3f087591046 0x82c4c98ccd12aa 0x84c483825b04be))) (q (q (w 0x264c4cb88ed12e6 0x2592108c2110416 0x25cc108821389fe 0x263c30889428423) (w 0x16f42df857b0afe 0x25cc105899303de 0xe1a0f7c2110ae6 0x25cc1e5846718de)) (q (w 0x30dc65a820b1326 0x7bc4c385c10d0e 0x84c10885730b7e 0x270c41141ef92e6) (w 0x82c66542118222 0x7543e841ef83de 0x8cc11b855a8417 0xc240e88a888427)))) (q (q (q (w 0x96e0e781fe846f 0x1c521cdc0d90de1 0xf2e33a81750206 0x26322d9c2fd0d8d) (w 0x112a2dec853186a 0x2c922dfc34316d2 0x16a2e0c855186a 0x107c26745c3830a)) (q (w 0x13d2308c3b30762 0x1b8c2e047d1877a 0x20ce28388788b83 0x2eca43bc6e312ea) (w 0x1f644d686750212 0x141c42f48d18776 0x841c7876491db 0x217c28388c8920f))) (q (q (w 0x1d9a4a1c1030dca 0x250c5d949558392 0x19d41dd87d9135a 0x218428388e49287) (w 0xb940db827892cb 0x261e2c9861092e7 0x20522e1c03b0b85 0x264e085898f8a0e)) (q (w 0x23ba4cbc4f918b9 0x2da647988e71396 0x319e1a083651719 0x2e32637c1e50ad9) (w 0x35606a84e509de 0x13be2dd85b90fa5 0x30da63dc5931879 0x32d62c485ed0a5e)))))))) (q (q (q (q (q (q (q (w 0x32de4b6850710e1 0x1c443b18365068d 0xf5c27a87990f36 0x13d60ca8b16868f) (w 0x1de2388c68b0549 0x1cea3b1c4ed09c6 0x1f42186c30d0626 0xf5c3b243138772)) (q (w 0x1dda1dcc44f08a2 0x27aa163c4d7058e 0x335458a47778cce 0x1e662e78a2105ba) (w 0xcee19d836b18cd 0x305a3cdc1911075 0x32fa3e8c5510056 0x17b464c4b158bda))) (q (q (w 0x152260bc6870a5e 0x30c06a4c678c7a 0x3562ee81ca8187 0x1fa210ac1ef0429) (w 0x7bc56047e983de 0x2a2e0f78a8a9583 0x2a0217cc1ef05f1 0x7bc5554a8183de)) (q (w 0xc560f783149557 0x32541c1ef1505 0x7bc009400d83de 0x5e0f780168027) (w 0x2e0246ec1ef11b9 0x7bc44d4b8183de 0x2e3e0f78b8e9137 0x328a5adc1ef16b5)))) (q (q (q (w 0x7bc0214c9983de 0x2f660f78bd88087 0x32123a7c1ef0e9d 0x7bc5d04c8583de) (w 0x7be0f78ac89743 0x22944588c171151 0x343f24ac9835e 0x3316187873c9947)) (q (w 0x1f2a061c0c308a1 0x1e7a665c00d002e 0x32140068ccd802e 0x1f52669c415081a) (w 0x335600680170026 0x30f24a1c9431035 0x295c64e4cd98b2a 0x27c459b4a5781a2))) (q (q (w 0x1c42d68b0293e3 0x5c0098ca299bf 0x3400b876699c3 0x339618e821499c7) (w 0x339e46c80d1103d 0x33a640a80d110c1 0x250a621c03d1885 0x2aaa154c2a9054e)) (q (w 0x163c2554ceb8bda 0x340098ccc8957 0x313e2628c4e999b 0x2392676c2ed1081) (w 0x2472677c82b01a2 0x2a0a678c4c500e2 0x173c2a64cf38bea 0x1b8c4844cf58b42))))) (q (q (q (q (w 0x337e2628cde99ef 0x23ba67cc52b0a79 0x207267dc83501a2 0x33f655e881301ae) (w 0x33fe47380d11059 0x1e6e529879b109d 0x302a529c6e311a5 0x6545194d018b5a)) (q (w 0x5400588669467 0x341615988d69a07 0x25d2683c2b31191 0x70c2554d098dc6) (w 0x1e145044d0b8cde 0x94c12a82149a1b 0x34462d681ff1a1f 0x23fa610c1031841))) (q (q (w 0x1c52689c8c9055a 0x345633a810302d6 0x144a52bc64f14ad 0x1fa268bcaef07fa) (w 0xb1c3e94d198bae 0x2a0a29ac6f90a6a 0x2e2c3628617047a 0x346e33585d5082e)) (q (w 0x19ac68ec6a718a1 0x9f455085349a3f 0x1e0229ac45104fe 0x233410a8b0d04da) (w 0x2f6465c85e90bea 0x272c68c88cb062a 0x32e23c0c68b1102 0x1b2211bcc7b046e)))) (q (q (q (w 0x141c4314b0d8446 0x348e40f81031a43 0x23fa4b2c10312c9 0xaa627982a91a46) (w 0x13cc15489651039 0x4444c742a98dca 0xaa4468882b09e6 0x14445c442a98dca)) (q (w 0xacc47649658a16 0x341c2798a310222 0x1852683c6e50552 0xaa2692c41f0b5a) (w 0xcec06142a99462 0x1204327842b06ca 0x1b8c47740c389ca 0x34a628388609a4f))) (q (q (w 0x239427982a90222 0xee2154c6e51a0e 0x97429a4d07804a 0x7cc2d3871112da) (w 0x6144044d2b9236 0xecc028806f0256 0x34ae22883391a56 0xcfc4b78c4b12d9)) (q (w 0x1b6c695893b06d2 0x11a443783630636 0x40c08380ff08a2 0x1bfc3c289ad01f2) (w 0x1f6427988ff0e3e 0x295c46887e10fb6 0x133c4158cef193a 0x1a4421584670886)))))) (q (q (q (q (q (w 0x9d424086750c9e 0x295e37288c90552 0x113c13f85351a0d 0x344c52b4d0788a2) (w 0x1a8c39e4d138dca 0x14ac5e583bf0c56 0x6dc13d46a386de 0x8dc6844d2b85ca)) (q (w 0xd0c69586a312de 0x1f6c33a864f0856 0xeec3f086ff0eb2 0x1bdc000825f06c6) (w 0x2e2211bc91b01b2 0x21bc4ba840f0a16 0x169c1e883b10dc6 0xce411b896d0eca))) (q (q (w 0x25e41b188c91236 0x1a8a11bc38d01b2 0x10ac695852b0b7e 0x1d6424086750c9e) (w 0x1ec43c287e10dfe 0x1a8e12f83bb0fb6 0x1d963538bdf12e9 0x18aa696c2df0e79)) (q (w 0x1b8c3b24d2f89ae 0xc4c1b986a312da 0xe3403882370896 0x2324240864f0856) (w 0x30444bc87db0f0a 0xeec3f086ff04be 0x43ce80d90dee 0x30f468442379236)))) (q (q (q (w 0xda40fe81f112de 0x8dc265893b0266 0x1a4423384430176 0x30443cd83631192) (w 0xeec3f086ff04be 0x135c37c8322846f 0x341c19d802506d2 0x113c22885eb0a6a)) (q (w 0x97c088810d046e 0x11a401f86db1a26 0x3e437f8785135a 0x13cc3f087db0fb2) (w 0x10ac48d8a570776 0x1b9424086750c9e 0x175453042378552 0xc4e28184f918ba))) (q (q (w 0x1fa2191cd1914c1 0x33f440c88390626 0x8dc13a80d119ce 0xaa427986db01f2) (w 0x77c2ad882e8627 0x2f6415285e903a2 0x9743458819062a 0xc8e40c83230c4e)) (q (w 0x14d416e87771059 0x20e4227852d04fa 0x77c2cd8c3c86e7 0xdbc371882f106a) (w 0x209401286f10ef2 0xb9c27280c304f2 0x264c1b983231026 0x250c11b881f1072))))) (q (q (q (q (w 0x1ee43f086ff01f2 0x1b6c01f83630a5a 0x19d43ec89ad08d2 0x114422783d709e6) (w 0x1f6c3c2842b0626 0x193c24082a90776 0xdce69184f28647 0x135e5958c4b1319)) (q (w 0x21ca351c50710f9 0x17a40e881df0ab6 0x1a2c18a8bd9054a 0x21da2adc62704ba) (w 0x1ee4683855b0bae 0x156e42e864f0a5a 0xcfc4398c4b196d 0x21743f4855b06d2))) (q (q (w 0x250c35185071076 0xd8c3f086ff01f2 0x26b423486db007e 0x193c22886750fb2) (w 0x1f6c3c2842b0902 0x13cc07f81030776 0x8dc189832306e6 0x24fa2adc6e50552)) (q (w 0xa940f981df0c22 0x92c19288770612 0x25cc382873d00b6 0x241c37786f70fba) (w 0x9e4095802500a2 0x30c0bf825d04c2 0x156c60882e709ca 0x40c07f83730d16)))) (q (q (q (w 0x11441eb83390646 0x119c2218313089e 0x8dc372864f0d22 0x1c7c3b080f91286) (w 0x1e1429687e10dfe 0x11a401f83630fb6 0x12041dd87d9135a 0xaa4279842b0cea)) (q (w 0x2054283823683e7 0x7cc46884f30222 0x21043c08a5283e7 0x19d445e88d70627) (w 0x15b40ee8a8a8647 0x199c2c7852f13d6 0x18c464c43738d0e 0x16542f6883d186e))) (q (q (w 0x1a1c37189091972 0x23e435383691206 0xab41b18889121a 0x3e41918a33189e) (w 0x1b6c1dd87d90f72 0x183a191c0d70176 0x14b62ca85ed04aa 0x156e1468507164d)) (q (w 0x32e2308c50710d1 0x8540aa820105aa 0xc2c54447779516 0x8023c0c1d90e7a) (w 0x2a2c3bb86c90bae 0x21c46958781045a 0x97c283887306e6 0x442838d028eef))))))) (q (q (q (q (q (q (w 0x156c30883690eee 0x1f8437f87590c9e 0x1bbc39886f706c6 0x48c0d4803f01b2) (w 0x1b6c4768c4f018a 0x4443cd80bb01f2 0x1f644d684690646 0x10ac33a84810776)) (q (w 0xaa406b84f3046e 0x20ea2adc1f30dca 0xc8c088855b0a0e 0x1f644d6846901ae) (w 0x10ac33a84810776 0xaa411b81f309e6 0x1cf412580928647 0x25cc02e83ed07e2))) (q (q (w 0x1bc41dc87050ef2 0x9e401286ef0dee 0xb9c27280c304c2 0x21043fe810b1822) (w 0xf5c01f81a911da 0x12042158451089e 0x337c55f405d8c9e 0x216437188550f32)) (q (w 0x114419c87e10dfe 0xeec3ed87850856 0x24e0ca864f0902 0x92c4068cdf1009) (w 0x1cf418683250dc6 0x1bdc37883b912e6 0x9e408a833b004a 0xb9c272826304c2)))) (q (q (q (w 0x66402e80931822 0x48c0d48169032a 0x1f8438786ff0ec2 0xce422786db007e) (w 0x1f6c3c2842b08a2 0x24e32784810776 0xc4a08ac01319c5 0x1b6c46b87b901f2)) (q (w 0x13cc33a83bb0fb2 0x108426283ae861b 0x30c02e88c300da 0x42c186814902de) (w 0x48c0d488bd11da 0xd8c3f0870f0dfe 0x114419c844f007e 0xc8c32787db0f0a))) (q (q (w 0xeec3ec89ad08d2 0x13cc21586750902 0x176154823703e6 0xab4036c0131995) (w 0x140c3df84f90187 0xab447c410b898a 0x135c486410b8216 0x2b1c1b98902861b)) (q (w 0xc3415688451112 0xd8c085838d06d2 0x42a186c42b08a2 0x304427282630676) (w 0x6a4049805d061a 0x1b6c3f086ff0246 0x19d43ec89ad08d2 0x113c11b81f309e6))))) (q (q (q (q (w 0x1e14215832308a2 0x120415483bb0fb6 0xb940df405d8c9e 0x9f429a8093804a) (w 0x17412f810d0bd6 0x1b6c191844f08a2 0x1e144d68469007e 0x1f843ed87d90dfe)) (q (w 0x48c0d483bb09e6 0x193c21582a903e6 0x76201fc4810cea 0xb6c10a405d8466) (w 0x27742d0860e8217 0x30520dfc8ef11ce 0x33c37c41d98682 0x14ac2df41f38182))) (q (q (w 0x11a211bc7b10f0a 0x319a131c3690732 0x2f7c2d085cf0cce 0xc4e0ca8c4e861b) (w 0x97c4e884ef0fb1 0x21d428389708647 0x20c406883cb0dca 0xfc15483231472)) (q (w 0x10ac32786750902 0xaa6654856c807f 0x32c41b43238b32 0x281459b433b90ae) (w 0x23a4496867913c6 0xce41d84373871a 0xf5e6868aba8777 0x15aa1f8c1c11595)))) (q (q (q (w 0x200422844d78be2 0x854558814089cb 0x42421589c08283 0x109429344ef82ea) (w 0x2b6c31d44f3832e 0x21fa29ac42b08a2 0x2b9c4e2455b9806 0x42409245bf82fe)) (q (w 0x27140bf878d0e3e 0x215c215833b106e 0xcec0bf8ae88bd7 0x200a31dc83710ae) (w 0x28b442b47058a16 0x27c455d470f89d6 0x2a345d947778856 0x173c2d0854a8ef3))) (q (q (w 0x1e6e2ee82148f03 0x18ee42b84eb0c75 0x16643cec5fb023d 0xefc10586f88fbb) (w 0x36a105c67d1342 0x114429e8b370046 0x1dac3c287b1135a 0x14ac1b483950eda)) (q (w 0x1ed429e40db8856 0x1964525476b8cb2 0x49c2e1887e8f6b 0x42438e8a8d024a) (w 0x32c0bf85348b87 0x152c0188cbc8a6b 0x7543ca48058a9e 0x1d5c07e479586e2)))))) (q (q (q (q (q (w 0x82a2e1c6f90b86 0xc8a105c9ad0f72 0xe6459b485d8f1e 0xe6646f88e9125a) (w 0x2002434c65916b1 0xd145268451003e 0xefc38381f30b86 0x14ac32c84ed0ec6)) (q (w 0x10ac24181090f2a 0x170e283887a83e7 0x1344279880f09de 0x25dc2338443128e) (w 0xfc41b84830bd6 0xa2c05d873289df 0xbe44078631030a 0x94c12b85530ad6))) (q (q (w 0x17b469281ed03ea 0x120c15a88b50d0e 0x172c5a145538b5a 0x1ec42288539019e) (w 0x1e5c3c887590f0a 0x1e540f9836f10fe 0x196408484830856 0x1fca383c52b09c6)) (q (w 0x7cc383836f0892 0x141c43d81750622 0x13bc1c685531316 0x20dc24185eb09c6) (w 0xfc15a89771302 0x349419f894683e7 0x215c68785f50a6a 0x27ac2d982f51506)))) (q (q (q (w 0x7cc4ef899d0d4e 0x196441b8483116a 0xfc15a89771302 0x3f401c8b7283e7) (w 0x6143ac8127051e 0x328439987970e32 0x13be08484831766 0x13cc40781851381)) (q (w 0x20dc233838d09a2 0x1d8e1ad8a808b67 0x242a1ebc42b07ad 0x25d2400c03f054e) (w 0x1b7c41a48d18dbe 0x200615a8800920f 0x28244a1c6bb1735 0x1954215852b07ae))) (q (q (w 0x112427743d7867e 0xc33e8707068a 0x2e0a277c311051a 0x16cc4a3470782fe) (w 0x25dc33e842b0886 0x20dc24185eb0212 0x172c35f45b3807e 0x2f145a1862305d6)) (q (w 0x32843cb87ed0eb2 0xa34001867d134a 0x5d457480cf0622 0x10ac24186550212) (w 0x21ec18887ed8f2a 0x10ac4c081f30a0e 0x42414680030cfa 0x120c2f585531316))))) (q (q (q (q (w 0x7ce01f883712ee 0x154e2e8834b0a99 0x17ae27c85031005 0x16b40f981c30aa6) (w 0x25dc3598c270b66 0x5fc39941f3807e 0x1a9c51688570676 0x7cc4ce88370906)) (q (w 0x7ce01f880113de 0x2aec3c189ad1349 0x144438245b38856 0x215c19c8b3c8e0b) (w 0x264e0e1884719ea 0x2e1440183f91851 0xbf40ad85ad1426 0x19642d9863b128e))) (q (q (w 0x133c08489931302 0x1a9c38782b3106e 0x110c37389991a3e 0x145433e842b08ce) (w 0x1b844ce89df08fa 0x7ce01f880103e6 0x7ca400c9430f21 0x13bc3f641f3856a)) (q (w 0x149c0c788610622 0x16fa277c1090856 0x13ba2dfc843157a 0x23a41eb88df083e) (w 0x23c431886990356 0x23bc37088e50cfa 0x1bf408485bf0dbe 0x27bc40e84670886)))) (q (q (q (w 0x2cda1ebc42b007e 0x13be29587771002 0x2f8a34cc6550856 0x1484650860d0f5e) (w 0x18f42948cbf0612 0x1a6447481ab0bda 0x2ee426188df158a 0x23c432a88e707ae)) (q (w 0x42423384430dfa 0x239401f89ef103a 0x23cc36f88ef0dc2 0x1bc4390813c87af) (w 0x1e540b180cf04ca 0xc445fd8bc501f6 0x138c283886102ea 0x16fc0a4867d11b6))) (q (w 0x1e5c395871f0eb2 0x1a662158109166e 0x17a45e286271801 0xb3428386d510c2) (w 0x19f444283031562 0x181cca70212 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(19,515044718053547161499015979150),(30,108203214755541699262603271),(31,66527433515093),(33,75264155684704446714396840),(46,1324114369768120326),(48,63778253305456582278062212),(54,981897982156128310),(58,126035128835749417312296977),(61,1121524413810147428),(63,47522050948155554692703369871835144196),(64,3481957),(73,247608864262709373779560251398),(78,16107503741),(81,3456776136663793465656812243666798028146130948),(85,126033542186047456325828627),(90,100067639189659),(97,8043708269822131511350),(106,76473302878739515617616004),(109,86811006153625503410757458208007017032442175191154716),(110,207993875794555023565875363844),(125,84628054382804577703632915),(126,11437512784544503373843),(133,619027450555899340452879679642),(138,119860593524904),(142,963857191877664901),(143,1121527164670107874),(144,963870386419851397),(157,389300641570124309040102810399240431517713),(160,56826192026963158104268957),(163,37887561961829607508515083702670434452),(173,139102919237789),(179,1288059732078305294),(209,1040449724912705683),(210,954875284611965093),(211,9335137996365679403184),(212,548888),(213,136905372786914),(222,1031441426146566297),(223,589313866855738759624870625332),(229,810742502202318980),(230,1026915284316102788),(231,1026919682631049348),(235,32038674285319895036256262),(236,2150158272886700121074969509773318),(243,819750800968704134),(247,1040433780048076967),(249,54710128814497624928985140),(251,1139536064345972893),(253,9076770979996205637767),(256,76473413554704755757129876),(257,1769972931565568044),(261,37726193094674033974350015802911729055312294068228),(264,12618969110686168703007),(265,108203214755541699262930991),(266,102266259734690),(279,108203214755541699464142895),(280,1405338236592799252148157062111543762546679678021262318162602360881156),(283,8458052038247732569181269674049613),(301,4706083583113257583045430704406660),(305,2393581855892155343014881256833032),(311,75566940623001156706558099),(313,837769598330101906),(316,1387141674136010772),(320,19275672069133640936976286897315938316),(321,136905640345652),(322,102266796662933),(327,1396149973036613654),(331,9187550532977523703905),(332,1785067471473744778998824801976342),(340,609136625549358436973267959942),(355,1837536825943236669),(360,65892360838755939798630540),(364,13429788193594314162220),(380,851279847053607069),(381,139104395632813),(385,1900483061934053931863316199349930319503173745135101313049),(386,138551150149788),(387,73753035317191154129739940),(390,1139543212245418153),(393,68009493705635181274251412),(394,105015642783906),(401,5050929127632399317604550258770054),(403,1139543212245352635),(407,139104932954300),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(413,9150287705672744869909),(414,8855464075059792781364),(419,1382790498649770401601173323471359296974061572),(429,954875284611965060),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(441,313089687428491125451924044312071721353238),(450,1035945575865450695),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(459,8892402629995650343087),(460,313093011918249256068177403744641647558664),(461,119989023840511190087385094),(463,604179122219697897050993868934),(476,3791284591385592259339281184908107224923029508),(477,8560226109437932273733),(479,15053020595190753755202),(481,923326993851793540),(483,932334193106534532),(485,299616552193149982701286268948),(486,986377388634980484),(487,119860593524899),(491,41875387950807960671202507650123620404),(494,8855464076159304409142),(498,7564052382712339865754),(503,108203214755541699263078479),(504,9335097462319832473769),(516,1080989268317249641),(517,277323052425788736680180654084),(544,981902380739747986),(550,12544200349672429617172),(553,19275672131039408277628379748389519372),(554,139105000128573),(558,118761551593620),(560,1031441426146336915),(562,1139540462594072724),(565,1540279456911376406),(568,1265559879641776150),(571,13423403159),(585,1008923978503233625),(593,1139534415213011140),(597,9003051565391419875492),(619,74357830281905344559308966),(626,2352977417163207235203741757112328),(628,841837009926003066741935742996),(631,1393954483208468545276599381456186535232176150),(633,1085491219751215249),(634,1085491218744582297),(662,1085497268071932073),(664,15436906723),(666,287228688692356057799315398681),(671,1139548160853319868),(678,1062977070777794724),(681,8892375604549394178212),(684,886400735498763035596462563379),(685,160630559239959010684460686724348699263001),(690,9003056068993060806820),(695,1071984270166769830),(707,1022440824767094985),(729,292184378042892288427081408534),(730,13134604256868827963460),(734,1035927428419862556),(735,3651220003731736587721460141989910),(736,131953543028764),(737,136354542321694),(739,13208413752811003355174),(740,9335178535360402325708),(742,1648379043718479918),(748,31133566489239492302766102),(753,1080994217999302828),(754,1135039063399170220),(755,1135037413527748780),(757,136354543009912),(767,1080995317645164718),(776,123708480487454),(780,10367606130769331109908),(789,126035018231867610875183154),(791,1085498367650930864),(793,70126147096801536703266948),(794,118207701319704),(797,41209232301600605718029719733153710102),(802,959382729979379844),(805,13208413748962577801223),(827,136353804632183),(844,20554374012192155557054964435759603758584457232409),(849,138553565610014),(850,19275915564526236647572706930163220500),(856,74357940935341590908985522),(868,16980476092),(870,12618009843414641926169),(878,131952670646369),(885,1751936540138848260),(886,10367592619970448998420),(887,1769950938648330244),(888,1787965337157812228),(889,9335174030110768922792),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(893,75566866777478066511241399),(894,7896161325634938413108),(895,3547445),(896,15237542059880044871702),(898,136353133355128),(899,3247018816873397723161),(901,1085494518957400233),(903,626473226892528611492075642965),(904,855784546461073558),(905,1044962120431952038),(906,2454463750953809558968432324689940),(907,126458200121478),(910,3514649),(911,3547417),(913,2793757),(914,3514653),(915,3547421),(916,3514655),(917,3547423),(919,1013428677173125153),(921,26599578147826874349461524),(923,14499618272979467206722),(924,14942340130748496445506),(925,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(931,2531609),(932,3514721),(935,76473450484245340299215005),(936,1031443076219117701),(940,3547447),(941,1121528812796551337),(944,3547457),(945,41875631369449486008200261808541991044),(946,1139536614839418976),(947,92368775725188),(948,9335178535360402129069),(949,2109620692289786548737523050905636),(951,3449161),(952,2941257),(954,1801508028924248122),(956,15827837887833285271574),(957,1026900988382969956),(958,900800198816596040),(959,954843394345042004),(960,76473561187226685007012004),(962,3416405),(963,12581116358017210253344),(965,3514709),(967,9076843046387410083975),(972,93096623248321160916934676),(973,9335119980315284979874),(974,1121523866068074671),(975,1134987379439861884),(979,1391646373744869408),(980,1080944183911415920),(982,963850593599782998),(984,3416421),(985,9076843046387409543207),(986,2190757759251544668354817846444052),(987,1031448024021876937),(988,3383655),(990,3481959),(991,1013428677173125280),(993,307042983687519092713074475052),(996,1765472634030112814),(997,819735405523927094),(1000,604186074244249544311061151885),(1001,124826092412252981700476978),(1002,1035908187637710950),(1003,684627416702812184),(1006,1121523315976298665),(1009,1008886589873487968),(1010,810728206269186100),(1011,9335137989218249908424),(1012,9335115451425279418518),(1013,76473450434697501013721236),(1015,3121473),(1016,3209981195945246973981),(1017,26297272838392927807021076),(1021,419247152002633912475140212974032112369668),(1025,1117012568181407864),(1026,604184865318429938479321612437),(1029,6937351642939786918192336760545287),(1035,9187518998432538239112),(1040,9224493560170953719986),(1041,1396163716932059167),(1049,131956495745054),(1054,9076883578782177681577),(1059,1139543212245295261),(1069,1085491219550249120),(1070,41377211416042006888446679762555158665),(1074,1085495067438293168),(1075,711649014467035166),(1076,7221164292126739278796507256102980),(1083,131949516292126),(1087,103366404595866019574505497),(1089,9298244508218461790415),(1091,126033763704625420093005844),(1093,1098997070629601427),(1094,8560329705973257527462),(1095,2352977417163207235222985291218964),(1096,8560329705973257527465),(1097,35062095778624023061250068),(1099,4353679326864830840857),(1101,76473782548131927001776290),(1103,15237406969483745345561),(1105,1117003217701371920),(1107,9150490364358582894712),(1109,8781695141208258961583),(1110,12654997893409333985302),(1111,123314344747336099095494722),(1113,14942159953224739758086),(1115,9335151505514488570013),(1120,8892402627798036652237),(1128,131956428742752),(1134,15101165703),(1142,15100870686),(1146,1085497268139319472),(1147,1139548161054711981),(1155,131951596904472),(1159,1139543211305722015),(1160,138553766912117),(1162,9335133490566424862868),(1164,299617156656059775173943246868),(1166,72846082639502610793832584),(1167,8892393620597305114799),(1168,963886881912594521),(1169,1085491219751608480),(1170,125358553636981),(1171,15385107008019447037972),(1172,93998484012079937745469490),(1173,1085495067505451184),(1174,8486403092793753395252),(1176,1116972980930379896),(1177,9335097462319832539309),(1178,1085497268071956649),(1194,8449424029661579591814),(1202,123158993821792),(1209,1387164214124453908),(1214,32040297616812779986280454),(1219,41210956502039855616110079463249870984),(1223,123705258917912),(1227,1013423179547475992),(1231,12618036870511105556553),(1232,12618036865563303231567),(1233,8855473083358559150134),(1234,12618104419557713813526),(1235,26599578080260235085398024),(1236,3579060201952221798408),(1237,11363577188362450542617),(1238,3383639),(1239,4650168178185767948605416452004964240816775205),(1240,3383607),(1241,217896187293743957622208512008),(1242,2393542236369772647757286555721750),(1243,3416445),(1244,8052963399303143055856927481446404),(1245,900819991636017215),(1246,292180448849497559105689272340),(1247,10367601642565148491798),(1248,292180146433521171515771633681),(1249,1540279456911220758),(1251,11437512784544503603222),(1252,11437373172956055117855),(1253,16980517093),(1254,16980476117),(1255,287233222348656069942127542292),(1257,103366367693365725098336287),(1258,7969952822025367494789),(1259,1387154318519672857),(1260,16980582636),(1261,1062948476428419124),(1263,134702322122872),(1264,139104798802156),(1265,108203214782563847118823494),(1266,8006697641899207491636),(1267,977347095474798616),(1268,977347096280104984),(1269,16980541628),(1270,136901278507060),(1271,10268639284),(1273,6715326459403781218327),(1274,9335151509362980856004),(1275,103669669072943054303297556),(1276,2393611561919589466091272555495444),(1277,139104932921560),(1278,1121531562716569813),(1279,12147957880),(1280,1121530463137759433),(1281,73752740110680898591785032),(1283,136904768757973),(1285,8596867351469420511256),(1286,70126147119328882098487432),(1287,73753182891143743537709225),(1288,113944505508479128345944084),(1290,8412724170455587283040),(1291,125356406153333),(1292,106389051204313616998465563),(1293,972894631259349140),(1294,1085491219751575712),(1295,9187586568371679535305),(1296,139104396026044),(1297,139104663568468),(1298,139104663273524),(1299,262470492037476332793191841836),(1300,7933005284632488460420),(1301,5132068673496845808522334888960210),(1302,139104999612573),(1303,1139529467276443796),(1304,10268098612),(1306,8560262140434176327816),(1307,3416373),(1309,92919001186358),(1310,139104395829436),(1311,109961431416904),(1312,75264709114047156589224070),(1313,2793781),(1314,12581201904967103053844),(1315,217903139613466041255649902612),(1316,217903139613466042355362856980),(1319,7969952819276588228755),(1320,8855464059666629992472),(1322,16980082797),(1324,102762974708232081482604564),(1325,16980287676),(1326,123155570950240),(1327,8892402627796627202245),(1328,131951596871704),(1329,9335137996364538290345),(1330,138552692973652),(1331,131953475723316),(1332,136903560208470),(1333,131953609941046),(1334,1139529467276435661),(1335,1121512861085368344),(1336,7822320290747717984280),(1337,8560320698775009566884),(1338,136899398647832),(1339,11363716812595618291732),(1340,9187586568371679437001),(1341,76473561146694288360972484),(1342,86871619936289),(1343,812122821652252239999162458182),(1344,623995533130310267332200071364),(1345,1139514621721690274),(1346,11363716799950899028004),(1347,1121523316177813670),(1348,11437512784544503603238),(1349,1139514621251829917),(1350,3514711),(1351,2810167),(1352,76473634987712128990462130),(1353,102762273731957281459183645),(1354,1067457028019355804),(1355,11363757346091440709657),(1356,138548666441752),(1357,15790975923781733097497),(1358,1121531562716602584),(1359,12617969311019002544183),(1360,93091568209844249846513669),(1361,1085498367650955437),(1362,292188911514715843286486138900),(1363,136904768676053),(1364,1400667868462891030),(1365,76171219038349435975893196),(1366,8560320698775009263749),(1367,1013427577728630870),(1368,138000387637410),(1369,12654997889560707645462),(1370,103367511405016790554009622),(1371,1535760461839237140),(1372,3514697),(1374,810733700538114069),(1376,76171219038349435975631020),(1377,74357940935341591244529842),(1378,8412616116498780954676),(1380,89617714692196),(1381,9335097462319832473764),(1382,76473413379056670485979157),(1383,102762421305909871135719444),(1384,217903744076384856869003640854),(1385,19275996696640531701773554442528407620),(1386,11363577184513824161817),(1387,756683907134595081),(1388,13208332683068834390054),(1390,72846562344937563495145669),(1391,2810165),(1392,84931392655893696445202454),(1393,6896583820305423996690734640431124),(1394,131953610170422),(1396,2352987321590326626475598363672596),(1397,136354877857879),(1398,1396163716931960863),(1399,139104731644094),(1400,9187586568371679338649),(1401,9187528003976283455560),(1402,131955757654102),(1403,93998336303003415255498774),(1404,117659019157587),(1405,1121531562716471449),(1406,11474397264393022095380),(1407,1697905443869343766),(1408,886400735498763035597402202185),(1409,72846340934460285912645768),(1410,8855401035659521876039),(1411,135255903985854),(1412,1067476821242126496),(1413,1071984270166999206),(1414,139104060022949),(1415,70126220906302428157116551),(1416,74357940935336641697374386),(1417,72846082459336082153635976),(1418,137455128600766),(1419,1085491218744606873),(1420,72846304040972138493051015),(1421,9150485846462082768921),(1422,26297272851907576523563039),(1423,102763306749625409194074141),(1424,1026940575633997924),(1425,9335178535359932571845),(1426,16913399929),(1428,9335133490566424862930),(1430,9335151503865019818162),(1431,9298185943824139755625),(1432,59155595247797978153663345205898420322),(1433,287228385538451353318900097044),(1434,35062058772539289297477652),(1435,103366958002694580072947734),(1436,9150539889658148102169),(1437,262468981064678267941168398340),(1438,3579051193653321211926),(1439,11437512798288398827539),(1440,3456759802610970293228846808983953707041439748),(1442,102762974748767778006278212),(1443,8458066897759923977738387414466597),(1444,1117010918913966200),(1445,19275672138467954986321925487148081172),(1446,56830784658962734433899197080849817622),(1447,139104597016763),(1448,887303695062114436),(1449,124808865546388),(1450,10330573045875393896456),(1451,307042983687456031321362907180),(1453,65894390187793823386845316),(1454,977398225181523992),(1455,2454463750953809558968432324689928),(1456,138552894521374),(1457,1085495069048963248),(1458,107598678076773038438522948),(1459,1139514071965794452),(1460,810716110164623412),(1461,30830043577577798159613956),(1462,8486529194685113376822),(1463,108312969494662),(1464,1071983720276615337),(1465,21763099804354644795244548),(1466,15827702749603867836436),(1467,76170185763930494244798588),(1468,74357830281905344559374511),(1469,981902380337037398),(1470,102762974726249779869425732),(1471,9335183041156771053688),(1472,5132058769976568396451933037494434),(1473,26599578147826874349494297),(1474,9150670547930928717944),(1475,72845344589573134576918664),(1476,1008926177124515936),(1477,9335137999664684048585),(1478,262470492037476332790507159556),(1479,8412697195593711812805),(1480,2941239),(1481,26598397344524330000916488),(1482,118211727753246),(1483,1139543210634682525),(1484,9297978721614351212598),(1486,1080983771162443888),(1487,954873083440341017),(1488,71939646596761015184359593),(1489,70125667467949770584162437),(1490,9002857887516692086932),(1491,574473094970082794893887996036),(1492,609136625549358428175966994566),(1493,8560262142083443769477),(1494,574473094970082798742581878982),(1495,73752444949314404689027219),(1496,16913399905),(1497,12618104419007823290390),(1498,139104395894989),(1499,1126035162947510431),(1500,136905574121688),(1501,76473782561659220706082997),(1502,7895918079571503816727),(1503,1112523262876360852),(1504,16783369646371237724627287249122435092),(1505,102763306749625409193877529),(1506,11437512780695877181465),(1507,1067478469435760772),(1508,1139529467276443844),(1509,1396172513025081391),(1510,93696104915636158038458375),(1511,11363716799950899027988),(1512,7221260810945623479514783197593604),(1513,9076883578784056942790),(1514,51177630844841242047513453179290402822),(1515,981902380739747991),(1516,1139541559890772130),(1517,16912810097),(1518,5071211541165059919798140304507026),(1519,139105000104165),(1520,8892375604549595537584),(1522,1080989266169765993),(1523,12618117929806705647647),(1524,1080956277666685031),(1525,73753367372096930460377261),(1526,1080956277666685001),(1527,16107503713),(1528,15033761905),(1529,9003074085041173471396),(1530,1121526065091354820),(1531,16912810081),(1532,9076770979996407218326),(1533,35666558697448432440909844),(1534,1121527164602982497),(1535,307042983687519092713074475045),(1536,2393596711475411674346944002048022),(1538,139104731250799),(1539,103915929854108),(1540,8560329705974398263431),(1541,8892393620598513279152),(1542,102762421323925919114010644),(1543,102762421346446116274118676),(1544,1387155418031472669),(1545,75566940623003906559590578),(1547,132506655170726),(1548,1098997070630109317),(1549,1121515068766961797),(1550,9298122900031526633561),(1551,138552693104724),(1552,84628054391823321830498329),(1553,10330613578821393367060),(1554,12544222866020157857817),(1555,138555110064248),(1556,586853704731496090487578239174),(1557,84628017489329076144701465),(1558,959377234703098004),(1559,972894630990553221),(1560,981901280825409620),(1561,591805464962424588981524570308),(1562,16980025501),(1563,1071984270166999238),(1564,74357719601440902302261449),(1565,1044962122311262409),(1566,1085495069048881318),(1567,604186074354943536044875022504),(1568,139105000063205),(1569,7261830582517546880698291272990743),(1570,93091568137790504300855325),(1571,1067452079008948356),(1572,117111478493317),(1573,1040457421293019305),(1574,139104999874621),(1576,1139548161054744781),(1577,86871083065377),(1578,16980541501),(1579,11437373172956055117849),(1580,1139545961829621919),(1581,16980582588),(1582,981897982155882520),(1583,139105000169660),(1584,1121530463808848073),(1585,1121530463204991192),(1586,9335174021313602404500),(1587,9261364533069216522436),(1588,1121530463808970968),(1589,1121530463137865944),(1590,1031443076219478164),(1591,74357498236005667501957255),(1592,4949492321115697447297210518143173),(1593,1139547610493419735),(1594,1121530463204942039),(1595,76473561187228334476247204),(1596,4949482416688578056024804088381572),(1597,1085494517279801510),(1598,963883583378350217),(1599,73753182904656193364926645),(1600,626472924513715980811563065492),(1601,84628054328761381772509201),(1602,1013429776953188487),(1603,8892402627796626907281),(1604,11363757332347545362452),(1605,11363716796102272589844),(1606,9335025395928628043977),(1607,1139528917520589001),(1608,9335025395928627650713),(1609,1139528917520195737),(1610,72846340893922941463986312),(1611,1080990362527146057),(1612,9335178535357113548962),(1613,1032478869355459468289500438581),(1614,13872496543862660726837),(1615,846844682976048207787620491286),(1616,15237406969484215246873),(1617,65894058146388948185825332),(1618,131957436235919),(1621,123709555335328),(1622,31133566493744191441780758),(1623,1540340479873966102),(1624,1031441426750709908),(1625,881448370657337264749968695332),(1626,132506655170758),(1627,125351037239326),(1628,139104396042430),(1629,5071211541165059883753948109504658),(1631,137454927274174),(1632,136904768659657),(1633,1121530463808823497),(1634,14905446627756328017964),(1635,11363937507119301304370),(1636,64382642428287602228510852),(1638,1135026966690889852),(1639,9187491977934352736390),(1640,11437841561061196996633),(1641,9298172442926567202940),(1642,1035947774888738918),(1643,126033652970117782307250201),(1644,1085494517078237350),(1645,11364045593509888409620),(1646,1032472521387962221729939890201),(1647,8892344063958235553945),(1648,981897982156111924),(1650,860289794953199775),(1651,6715425574331791884309),(1652,6641539518845151330325),(1653,76171219011327288455856332),(1654,92369446740029),(1655,8264952076524132671509),(1656,8892344063958369771673),(1657,9335138000211553984674),(1659,131953610137654),(1660,107598678058758090038738980),(1661,8855247886883912065045),(1662,810733705034899477),(1663,8412526029114077519893),(1664,8892393616748611764393),(1666,138550613057660),(1669,1040457421158785193),(1671,1085469776657326242),(1672,596747854320938922644857962632),(1674,2454458795566284658288937383698452),(1675,76473634897635738060832926),(1677,626473226634503924777362038946),(1678,139104597450957),(1679,139104395829429),(1680,123707272380446),(1682,8892402623947866505385),(1683,131953475919924),(1684,123707138146334),(1685,11363716822490753155117),(1686,14905446626656480772140),(1687,1032477660355771809824019988530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95411485210c2d 0x2cdc3cb87590606 0x1643ff43038212 0x1dde0b481970252) (w 0x5d4188813502c5 0x2ec283886102aa 0xc0c3bb8699139e 0x2cdc3cb871f0e56)) (q (w 0x19fc32a88e9125a 0x110c37e81090b7e 0x10ac4f7881d08ce 0x19845dc84c311be) (w 0x16ac15788d907ae 0x1b8447286df11de 0x7cc01f88f111e6 0xc0e29781aa82ab))) (q (q (w 0x23bc2d583d702aa 0x23cc15788d90dbe 0x55601f81f311e2 0x100c30a82570ffd) (w 0xe6406d85e900b2 0x236c21588e906e6 0x1bf401f88f10b56 0x207408484670886)) (q (w 0x2b4a06dc65911be 0x135c1b184030a52 0x7bc2f8883d0c2a 0x16ac17b8a8b1a1e) (w 0x7bc26b43738d02 0xe6631e86ab042a 0x17142eb83730d8e 0x210c06d86810e9e)))) (q (q (q (w 0x239c56286590a6a 0x23642d5865f110a 0x207401f88f1055e 0x237c23384430dfa) (w 0x1ef42ac829281b7 0x2cdc3cb87930eb2 0x14cc06d43738cfa 0x1acc5dc8b690986)) (q (w 0x23c42d586010cbe 0xfc0f9815513de 0x54c01581ce81b7 0x13740ff81a10176) (w 0xeac211823f137a 0x219430a8aef0a26 0x2a2c68785f518b2 0x133433f82ff05ee))) (q (q (w 0x119c2d5865f1772 0x19f444286c70886 0x236440e81090dfa 0x23c432f86a7055e) (w 0xae2218467007e 0x210c55e84eb15d1 0x10ac47386590056 0x236440e81090dfa)) (q (w 0xfc47888e5055e 0x6fa015c44308ce 0xbdc5458d0f0bea 0x68630086b3110a) (w 0x14fc0d08b831085 0x61c353802b0a66 0x207437e80db11ca 0x2364233844313de))))) (q (q (q (q (w 0xfc4788155055e 0x1445aa402b83e6 0x1c640cb82510142 0xc444e08ca10ffe) (w 0xf841f3886102ea 0x2a2c2e486c30a0e 0x42429a88430d8e 0x27bc46c881d0cfa)) (q (w 0x237c562847f055e 0x196432f88850856 0xfc47888e511ce 0x130c5dc40db8d4e) (w 0x36c0dfc5af0343 0x23c432f86e711ca 0xc9206dc8ef007e 0xc4416e83730c0a))) (q (q (w 0x141c43089eb02ea 0x197c59b87970ec2 0x239426188df08f6 0x210a128c1090dce) (w 0x1f744f58a8b0e0e 0x207412888e90a5e 0x10ac5dc89ef08f6 0x169415788d9110a)) (q (w 0x36c01f88f10cbe 0x7cc0aa802b11de 0x1e443c289ae8057 0x19742158b370bb2) (w 0x36e295833f08fe 0x18ac22882770a79 0x55632e87850f62 0x49a0f9c1bb1491)))) (q (q (q (w 0x1054401425180a2 0x26b45d94373881a 0x4241ebc9ab0e8a 0x35c189885689bb) (w 0x16bc49f43138176 0x290c608453d8b32 0x16fe12f8a930ab3 0x289a2ecc3111639)) (q (w 0x20da302c4ed09c6 0x2c7a34cc03f055a 0x1c1e12f85598ab2 0x1dde48585d90b85) (w 0x1e5601f89770056 0x251c3f6ca1d184d 0x215c0ca879513d2 0x267434c890b0e0e))) (q (q (w 0x20dc4bb842b0056 0x19744474699807e 0x1e5628389768e0f 0x1a62400c1ed0c29) (w 0x1a6601f899d0dc2 0x9f2447c1030b85 0x28dc4d689439386 0x264e092871b0e32)) (q (w 0x1974283887b02ea 0x223c4bb80d105d2 0x267401f89770056 0x2674370803f0d32) (w 0x13e44014699807e 0x11ec0c887ec911f 0x11f44bb8483106e 0x28ea3f6c47f128e)))))) (q (q (q (q (q (w 0x215c06b89af966a 0x25dc32e8a1d032a 0x21ec613899d05d2 0x11f423d802b0fda) (w 0x120c41b847f128e 0xabc34cc03f0d32 0x42433e83d68fdb 0x1d5c54689a487af)) (q (w 0x271641181111383 0x207c4e8c67d04be 0xae401588150fda 0x4924eec5070d32) (w 0xcfc38349f182ea 0x13745fd8862940b 0x5d45ba4a0981a2 0x9f4431874d0206))) (q (q (w 0xba450486210cfa 0x27743f680d10cba 0x2ba24eec02b0a0e 0x97c4114a098212) (w 0x26c4157890d1427 0x40c0ba81250e32 0x20e4068850710fa 0x1a6401582b913ba)) (q (w 0x19e433e890293bb 0x274c5478822944f 0x28ce15c883893a7 0x21fa419cb351065) (w 0x28e64d682950f66 0x26d60ba83111369 0x20aa521c6e11275 0x1a643708a498572)))) (q (q (q (w 0x16943308bb89497 0x23fa526c82d099a 0x292c529c6e107ae 0x1fb44ee802b05d2) (w 0x292c51986989497 0x2a3e157890c94af 0x3443f687331219 0x25e452b81870056)) (q (w 0xc8a3f6c9dd1496 0xae441643238d02 0xdc41b78b8c93bb 0x18c40d589069497) (w 0x295e241847b1772 0x1ec431586b50a71 0x141c40a88230ea6 0x111c52b882f0a56))) (q (q (w 0x11f4415865d0856 0x111e241825f0cfa 0x19742238b35131d 0x120c23e882b05d2) (w 0x111c33089dc888f 0x209440f85af1772 0x120c23d82b9055e 0x1fb434c802b08fe)) (q (w 0x1a643f684831466 0xd8c19c89f8888f 0xee401284508d33 0x197451b878504fe) (w 0xee64e08822804b 0x43418781d30531 0x8c437c873f06de 0x2a8422782df058e))))) (q (q (q (q (w 0x18ac11b8d2b04fa 0x19742158a370f0a 0xac12f84470d66 0xd140f942318a56) (w 0x8de45689a483e7 0x197413e809315a9 0x26b4657409381a2 0x242c57587191896)) (q (w 0x61c39989bd024a 0x4442e1429981a2 0x2b421a2c2ad1216 0x80235ac1d506e2) (w 0x1b9c4cc42019516 0x278c5e585cc8fdb 0x19dc12f83b8915b 0x141c43d82ad1216))) (q (q (w 0x25dc41b802b08ce 0x27a43df43b9807e 0x170a4c7c977128e 0x44451d49c18622) (w 0xd1441b49dd90f6 0xd161dc803f12ee 0xee628284fb1005 0x32fc65c85fb0401)) (q (w 0x36437b86b51316 0x24bc21580bb018a 0x80612f86a7116a 0x9fc22882c7168d) (w 0x1cfc1008aa504fa 0x1e140c58d2b0e7a 0xc2c187887b0dfe 0x215c3cb87910612)))) (q (q (q (w 0x16fc4d28237138a 0xab4485867704be 0x197401f842b08ce 0x14cc22386b30056) (w 0x8061a2803f106e 0x1ebc69582d90a71 0x97c295820b0e8a 0x1cfe5c58704858f)) (q (w 0x112416349f98bda 0x197421584e709c2 0x36406284470d66 0xc2c66242c78056) (w 0x17ec18e8aee94af 0x18bc3824aa18d0e 0x7e4131898b0bda 0xcfc099805103fa))) (q (q (w 0xfc21589470996 0x119c22182ad0cee 0x7441628d1083fb 0x1d645e580a30e7a) (w 0x1dac3c681b5036e 0x1bdc12f865d0896 0x98e29580d9018a 0x74416281b51a21)) (q (w 0xb6405187750a76 0x1e4469587590c56 0x26843a287af0f2e 0x1412f83bf0416) (w 0x22b2002c52b0f8e 0x1e5c3c987590f7a 0x2e141d88363153e 0xd0c00283bd09aa))))))) (q (q (q (q (q (q (w 0x262c16382630672 0x7f403885ad13f2 0x1f1c3e786e71332 0x444089887b0002) (w 0xab451d867704be 0x1acc32e842b08ce 0x145401f88b5125e 0x31405d844701f2)) (q (w 0x2772002c02b01b2 0x35c42b80050316 0x1c12002c03f0056 0x7f616e80a3947a) (w 0x82e215833f0e0e 0x34b2131c03f1475 0x1e3437f827d12e6 0x2f2c4d088af089e))) (q (q (w 0x262c11887530f22 0x82c4a385ad13f2 0x7cc43d86f70df2 0x97c0888113021a) (w 0x197421582630cfa 0xfc49784470056 0x80401f87ed000a 0x1601f8837068a)) (q (w 0x80601f8a3b106d 0x2dfa118ca8b13d5 0x98e2828bdf0832 0x199c5ef863d0f01) (w 0x185c3558d0e858b 0x16842e7826317be 0x263c1dc4263916a 0xb1e4bb88370322)))) (q (q (q (w 0xbdc5458d0f123d 0xc9c68788f48687 0xc9e2d085cf0686 0x199c36185db0e09) (w 0x97c4e2887b0d4e 0x111c01582010cfa 0x1601f80051302 0x27aa100c03f0f29)) (q (w 0x224416e83438c62 0x2bac1b1827d0b36 0x251c5fd846b1386 0x1e144d68451067e) (w 0x49438d8719146e 0x80443d810302ea 0x344223865d0856 0xd1601f802b000a))) (q (q (w 0x26621d8c5d70e9d 0x26f43738aeb1972 0x17543f643bd830e 0x1c141de80f90fd2) (w 0x34445a84470636 0x242c1a2802b000a 0xe4420540f9807e 0x11a428f86e707da)) (q (w 0x30440a6801b0c42 0x26b43d1812b12e6 0x1e1438f86ff0e4e 0x2a4c275878d0f06) (w 0x10ac07c885705ce 0xd140c3802b01a2 0x3e6002803f1216 0xef44cc83b10629))))) (q (q (q (q (w 0x2fec31d8aeb0dce 0xd1407c887b0206 0x22d4223865d0856 0xac00280d10246) (w 0x250a07cc03f1216 0x27ac51b89ad05ba 0x5d4092871b0e32 0x1974100887b0206)) (q (w 0x199c015800501a2 0xfc22380f91302 0xd2c63386c28403 0xa621a2c6670bb6) (w 0x272c4cc42998206 0x8041dec6e70763 0x111c01f80f91302 0x1e5c37f89aa81f3))) (q (q (w 0x1ccc5d982370642 0x42412f867d01a2 0x30443a38c2a8403 0x3e2190c25f02fe) (w 0x1601580050402 0x3e6275818115d1 0xb9416f8bcb0e79 0xb7e15c881e8303)) (q (w 0xb9641e8a8b1701 0xb7a1f6c2b90999 0x1ec443442df855e 0x2cdc06d87910d3a) (w 0x14ac19f86790856 0x55434e886881b7 0x180c4f141558f62 0x5543b687bb14fe)))) (q (q (q (w 0x102e19f852b0f6a 0x1bdc3dd87351885 0x6ec0aa80ff020e 0x1a9419f852b01b6) (w 0x19e4068865d0856 0x40c4f840db86d2 0xabc69088fe81ff 0x24c26c80aa8997)) (q (w 0xd0419f836b068e 0x26b4608845108d6 0x1c6c38c8a370f0a 0x3fc4498ae90c42) (w 0x10ac081817517f6 0x132c049c0d10cba 0x1acc01582df0157 0x240a1a0c447000a))) (q (q (w 0x133434d82af0b32 0x110c33f82df0246 0x14541c6865f08ce 0x24042d2869a868f) (w 0xabc00180db0cfe 0xd1c16f8123099a 0x110c1c683410a2a 0x1432f802b08ce)) (q (w 0xb7c00240db888e 0x23fc0df88f88683 0x1b20dfc65f055e 0x1b321a3c50b0a22) (w 0x21144d682e506c6 0x40c07f80f90e32 0x17b45c5834710c6 0x222433f842b1212)))))) (q (q (q (q (q (w 0x3e632f82af1206 0x3e2265ca8b0d8d 0xabc47c80f98dce 0x36c06881bf0a7a) (w 0xac32e8447000a 0x31441a344d58682 0x1a9c5fd886309b3 0x34426a8679055e)) (q (w 0x1432f802b0682 0xabc0df8a6b088e 0x36e223800501b6 0x205218ec31d1931) (w 0x9d467785070bb2 0x205416e8b348683 0xd0441585070d8e 0x20bc2cc869b13d2))) (q (q (w 0x197433f86a70572 0x1e4454f43418cbe 0x10ac295833f02aa 0x13561b4867d0cbe) (w 0x1a6c15c85af1049 0x141c415453d93d2 0xda44e982b9102a 0xfc1a0867f0a7a)) (q (w 0x132a301c25f0cbe 0x18ee40988151542 0x20643538bb70995 0x1a9637388348d3b) (w 0x1b3632f867f0d3a 0x2d605a813f17b9 0x142c288834518b9 0x204c36688148e6b)))) (q (q (q (w 0x180c2df89c50572 0x19f400284470856 0x80401580db04be 0x55206dc02b01b6) (w 0x267a0aac52b067e 0x22c2223c1550f22 0x11b2301c1ad0f02 0x44c35a46cd9566)) (q (w 0x1ad6522844e8227 0x1dae340859715e1 0x22f2264c4c91185 0x1e4e40d87758562) (w 0x1ed635383fd0da9 0x1f1e08181771379 0x7623e7c597143d 0x168c50f41d98652))) (q (q (w 0x1fa654189ea8653 0x15ba422c65d1935 0x14dc22848698bde 0x23fc26188f89127) (w 0x1326264881a915b 0x153a111c2230395 0x356333854901aa 0xd4e1a981c90a9d)) (q (w 0x25b247ac66718ed 0x8da48fc9750b02 0x15aa4a1c25f0222 0xb1c43d499f8bf6) (w 0x34009877c93bb 0x15dc4664a1f802e 0x29fe42288ea948b 0x183a26ec4dd11cd))))) (q (q (q (q (w 0xddc4344a9f8bea 0x221c29b827890d3 0x2a963cb87910dfe 0x250a559c2570c2d) (w 0x175c29649438cea 0x8540f7899e8a5b 0xd2c53d499f8d0e 0x105c2ea861694f7)) (q (w 0x2afe2eb82149577 0x2a842eb83170429 0x251a563c32f1972 0x185256dc5910b26) (w 0xe8c63d4ae78746 0x32e45ec8aa30542 0x87c3074af18bda 0x17bc61c4b1d8bae))) (q (q (w 0xbfc2fa8bd8963f 0x181c5ec4b279516 0x2cae0bf884e8c0f 0x4525a1c0070395) (w 0x217c285851118a2 0x2bc446686790f8e 0x132406888810d4e 0x16a432f86850d36)) (q (w 0x13245dc47c79186 0x22ec3e388bd0402 0x1f1e46185a90cbe 0x16a40d0c65f0341) (w 0x2bc43e388c895e3 0x13323e3c8d51186 0x2bc6342869b0562 0x3392303c5d70c0d)))) (q (q (q (w 0xd8c5694b47862e 0xaea5acc4030b8a 0x2dd62c88c63098e 0x16444668679088d) (w 0x110c28a8af10ae6 0x197c1c6842b08ce 0x2bc607f88ec888f 0x11443c68b7f8e3e)) (q (w 0x10ac19f865d01a2 0x111c46482b11036 0x2e063548114888f 0x176442f8881158d) (w 0x2a2a563c447117a 0x22043408ac718b2 0x217c21585bf1082 0x2b1e22388bd0bb2))) (q (q (w 0x233226ac57909a9 0x111c45e84d5158e 0x5543c8846889ab 0x2dd4466857906d2) (w 0x22f433e84d51192 0x22ec32f842b088e 0x55437988ca82ab 0x16245f941558f8e)) (q (w 0x5560aa88d4888f 0x13564a2876b1069 0x1f1e5ec85fb1515 0x1f1a563c5fb17b1) (w 0x17fc57747c785fe 0x1b0c58485c88bff 0x19e45fd881a9613 0x217c3df88cd032a)))))))) (q (q (q (q (q (q (q (w 0x19fc28385c90f9e 0x2dd6261865f0d4e 0x23b23e7c6810f9d 0x23b25c1c67917f6) (w 0x206c15888bd166a 0x233432e8b83171b 0x2104173865f0f9e 0x230c5f788c916ea)) (q (w 0x32ac5c085c896eb 0x2fbc46481950f7e 0x35c40d84c91082 0x5544618b7501a2) (w 0x1aac3cd44c98cbe 0x2dd62ed86c28f37 0x234c33f832917e1 0x132432f81551186))) (q (q (w 0x2e060c387328993 0x22ea5c1c3111a51 0x188449344c98992 0xf842e449278e36) (w 0x131c0ca85269737 0x1b1c3cd86c897bb 0x249c07f479b9516 0x32ea493c65d17f6)) (q (w 0x150427c80170882 0xac40ca8bb91956 0xbdc361867f098e 0x197c3538b750d8e) (w 0x17fe3da85fe8a83 0x22f25f1c2cd0601 0xb7442f8bd9166a 0x1b1c10285070bf6)))) (q (q (q (w 0x1a9c440865f0462 0x1acc04988ec97e3 0x28125f9c8c9119e 0x31ac45e88cb04be) (w 0x2fcc40d84c70562 0x10ac5f8884105ce 0x2816464865d0cbe 0x141c40d809310bd)) (q (w 0x1acc23384430a82 0x2e32049c8c9119e 0x24c42082e717e6 0xda42be840b1196) (w 0x10ac50288cd0cf2 0x2324469865d0cbe 0x2e6c361409397de 0x6542a08b088817))) (q (q (w 0x35c40d8841098e 0x2324353809301a2 0x197c233844317de 0x3561ad80d48127) (w 0x28162ee8b0d1595 0x22ea586c25f1821 0x24e0aa84c90126 0x23520aac5fb1155)) (q (w 0x1ed444744c98126 0x1b0c60385db1932 0x1a9c33388b513d6 0x2dc26f8440971b) (w 0x9b437d82db016f 0xb60168b5085b7 0x21a226fc59f0aa5 0x198463545538b26))))) (q (q (q (q (w 0x22de33788b690d3 0x21da59fc67d167d 0x198419448778dca 0x1e0633387808653) (w 0xd4a301c1b30c05 0x19445e743538cde 0x2de63478b7896a3 0x2dd258fc593163d)) (q (w 0xcb459d4bcf8cce 0x2cee10d8b56865b 0x34aa580c6791601 0xbe40a04b578cb6) (w 0xbe628389648283 0xe7a3cdc6670f35 0x120c399439f8ce2 0x2fc624c8cdc8e67))) (q (q (w 0x14f21e5c48f0795 0xcac525453d8d22 0x26d608089b48657 0x26f2525c6791801) (w 0x120c5fd49bd8906 0x202e33e880a97e7 0x2712600c0c91a29 0x19f436649c588fa)) (q (w 0x8de33e82368d9b 0x4ea39ac5a30e69 0x1654172413b82da 0x7de45b81f682db) (w 0x2c02172c6670c05 0x123c60046038af2 0x271633e89c4916f 0x1f3a580c2ab0125)))) (q (q (q (w 0x2b9c61e4c018cbe 0x316c541823f0476 0x6ac65c84cd0366 0x197c2c88bb90bda) (w 0x2e0440d4ae7856e 0x22f460082b71192 0xcfc5674c039186 0xc24650881a959f)) (q (w 0x210260accb9056e 0x30e629a8c2b945a 0x30e4621c2b71035 0x30e6353833f0cb2) (w 0x14bc08f85fb0fd1 0x220461c88cb0b16 0x197c5808c03117a 0x1cbc39947e98126))) (q (q (w 0x130c5dc85a90b92 0x232419486a70cbe 0x230c45e881b1702 0x226a397cb010cfe) (w 0xadc3974317862e 0x5fc615472f8126 0xda462186a70fe6 0x2c0439788cd117a)) (q (w 0x22f2397c0930fd2 0x197407c47e98556 0x236447c881f11fe 0x16642aa82b9055e) (w 0x1a9c32f84d881f3 0xae440f8bfb10c6 0x36c2ba8909055e 0xd1a26cc2af120a)))))) (q (q (q (q (q (w 0x218c26c8901068a 0x207c4818bfb0b5e 0xae41578a2711f2 0x250406d40f981f2) (w 0x3e428a81be868f 0x6fe5c080f98e5e 0x6fc26cc20111c9 0x271431d41bf81f2)) (q (w 0x20ac12f85bf0d4e 0x10ac0df881d1032 0x1cbc15c80f90cbe 0x13665c084d8837f) (w 0x1cd441a85751059 0x271440988150d3a 0x97c2df867f01b6 0x2094418882b105e))) (q (q (w 0xae40df84d9103a 0x3e4397865f0856 0x15cc2d78346837f 0x237c4da8610868f) (w 0xd1c32f8bb90986 0x19fc29e43478cfa 0x197c0df8515068e 0x2afa07cc0f90e5e)) (q (w 0x2a2c36386c90d56 0x94449827e837f 0x1e5c3c886ff0f0a 0xf145eb40258cba) (w 0x1cbc15a80f88a7b 0x133428a80aa81f3 0x19fc06d85730d36 0x110c35988d9120a)))) (q (q (q (w 0x48c1c6865f08ce 0x166463140ab855e 0x16d62da80da8c23 0x26b4040887f0726) (w 0x2b3c27287830f12 0x424215833f0cb2 0x19f462a84dc89cb 0x18ee16e8c5e89bb)) (q (w 0x5fc39943d787ae 0x1f7411888430e6b 0x2da42be88e90a5e 0x1acc06d83d7110a) (w 0x139432f84dd0d4e 0x141c43a43d78156 0x13641eb88eb136a 0x16d2055c0ab0cfa))) (q (q (w 0x14541a043d78ae6 0x36c34d8579099a 0x110c40e88310cfe 0x13661c6865f08ce) (w 0x3e405582df0572 0x1e2404083d70e5e 0x10ac19f8659159e 0x20d21ebc0f90e5e)) (q (w 0x14541a0857d1396 0xae440e882d149a 0xd061c684670886 0x3e405582df01b6) (w 0x20c216fc3d70e5e 0x3e405582df0572 0x16409540ab8e5e 0x109455940f9830a))))) (q (q (q (q (w 0x1cbc15a80aa85bf 0xf5e241881a8157 0x196442f8c551669 0x1dd432f85071176) (w 0x282c5dc44dd87ae 0x27ec03d88c289cb 0x11fc23d88c909ba 0x2d203dc0ab08fa)) (q (w 0xf5c05540b58286 0x2ee203dc07b056e 0xf5e41281438b5e 0x120c23f847b0cbe) (w 0x1ec15c807b0156 0x21ec628870480f7 0x1a9c4f582dd124e 0x1ec3f6807b0906))) (q (q (w 0x7f603d81fc8157 0xd8c30b81f90769 0x1c1423484170baa 0x7f4552870b15d6) (w 0x242c00285730856 0x18c424189910402 0x1ec05586671302 0x26620fec07b0fda)) (q (w 0x2bac37384dd8e16 0x18c40fe887b17f6 0x133c100890b0156 0x120c233844312ee) (w 0x249a055c07b106e 0x1e544f5887b05ba 0x120c26480ab0a2a 0x7f603d88f1106e)))) (q (q (q (w 0x120c100870b1215 0x21ea267c07b106e 0x133c575879517e6 0x2ac28a81fd0c62) (w 0x23c441b84830992 0x190415244cf80f6 0x1ec3ca45b58c6e 0xd8c310846e8e5f)) (q (w 0x242c29b889115aa 0x1e144d6820108a2 0x3fc38d8719146e 0x262c397887b0206) (w 0x18c433389810aea 0x1454267899903fa 0x23c432e842b0156 0x120c26480050ae6))) (q (q (w 0x2ae03d8991106e 0x7f618d8cb90fd9 0x15e42be83b11301 0x120c00281fd1316) (w 0x13244bb8991106e 0x2ac4a388370906 0x8020fec50700f6 0x8c45c642018906)) (q (w 0x262c14c815512ee 0x26b45678b371302 0x1c6c38c868b0f0a 0x7f443d810301fe) (w 0x142b988b50856 0x251c4c884830992 0x20dc100890b0156 0x262a0fec07b11e2))))))) (q (q (q (q (q (q (w 0x26042bc858309ba 0x242c0fe86310cce 0x1405589470402 0x264441b84830992) (w 0xab4055c07b11e2 0x27e43f641fd8992 0x264426480050ae6 0x266214cc07b12ee)) (q (w 0xa644a385830416 0x97c4c884c9000a 0x1ec47881fd1216 0x1d640c087068417) (w 0x113c35a878d0a6e 0x1bdc01289a1115e 0x15e40f9865d0df2 0x96215825f0226))) (q (q (w 0x10ac23684551549 0x1a9c03d8991000a 0x28e54580a28227 0x434089862d18b2) (w 0x262c2ba8999004a 0x1445a892f0416 0x119c33b89910992 0x242c4bb85bf10ae)) (q (w 0x1ec21588f103fa 0x176c1f28548804b 0x267c17b87050cce 0x14bc34383f1016a) (w 0x1a9c333818b116a 0x941de8980816b 0x1cba012c07b12ee 0x337a012c0250a2a)))) (q (q (q (w 0x4362158cf10d32 0x27442648a3b0155 0x1ec478802510f6 0x2ae03d88d4804b) (w 0x44e20a840d0019 0x2f620c0cb910ab9 0x19ac45a89eb19e6 0x164c4fc418b85f6)) (q (w 0x44408489dc83e7 0x2a8418b8cb883fb 0x27fc41b420b8d4e 0xc5e68f87048533) (w 0x242c08482b3106d 0x2fcc14c431b8316 0x21ec233818b0cee 0x1ec0128999062e))) (q (q (w 0xec64e58980862f 0x7f21dec17f0249 0x94153890b0dce 0x1c0438c41fd80f6) (w 0x1c7c1de829887cb 0x19dc215846d0f2e 0x2ac0fe8467054e 0x1a9c5168857062e)) (q (w 0x2e920fec07b004a 0x2b2c402899f05ea 0x26044c581c30a5e 0x142b985830afa) (w 0xc5c0fe838d0156 0x1ec45a89910886 0x267a012c0250cd6 0x32ac44741fd84d6))))) (q (q (q (q (w 0xa664bb898f04d7 0x23c432e82e7135d 0x215c163887b0156 0x11ec23f8299032a) (w 0x11f44bb8483106e 0x20dc4ff807b004a 0x9603d80250906 0x204a03dc0cb1081)) (q (w 0x2d9a055c183030e 0xce22183610066 0x19f42ad862715a1 0x11f441542c78212) (w 0x14441e743178906 0xbec33f8c590282 0x11020a0cb9702b6 0xa2c32381cd0012))) (q (q (w 0x345c184823704ba 0x119c17e815b0282 0x19ac23e86a70886 0x20fa0a0c2fb0cfe) (w 0x2b720e6c8190196 0x226c2a684cd0bea 0xbd4143869b039a 0x173c29f859d108e)) (q (w 0x19fc33586a70886 0x5045738530839b 0x22f45f7844308ce 0x5040e68bee8283) (w 0x22f406581091082 0x2ec23382ab1036 0xadc23e84c9004a 0x15c20a0c47d0992)))) (q (q (q (w 0x17ec2c682a508ee 0xb6c10a815503c6 0x73618a868b0a5e 0x47a0a0c14111a9) (w 0x8de297858b0bf2 0x51a0a0c1411191 0x1b245b386ab044e 0x51e51682fd02b6)) (q (w 0x1ee15b807b1035 0x28b403d4147828e 0x1ee01280930d4e 0x24e32f87cf1185) (w 0x89e42480d711bd 0x11de47480d710a5 0x132647380d710a1 0x206c5ee86091735))) (q (q (w 0x197c5dc86a70d86 0x1376166831e899f 0x316c29bcc070bfe 0xac43b585a90a0e) (w 0x2ee42678cfd044e 0x11ec32f81410cfe 0x9403d847f0906 0x940a080bb028e)) (q (w 0xca42a08226828f 0x110c233867f09ca 0x11ec32f8141004a 0x14cc03d847f0906) (w 0x1ec2418c43028e 0x22140df407b91aa 0x197c5db869d01a2 0x19fc353802519fa)))))) (q (q (q (q (q (w 0x5043738cfa8283 0x23a20a0c02519de 0x160c2bc8cfb18d2 0x1ec01288eb0056) (w 0x23450c41478cbe 0x1c84381813d00b6 0x58c01c86f10dd6 0x1cac5aa8aed02ce)) (q (w 0x1e5c38c87a10eb2 0x27142368ca104ca 0xabc673867d0622 0x29f467e81490856) (w 0x40c06080cf19de 0x1ec46d814119d2 0x339a02dc02501a2 0x1ec40e89d1055e))) (q (q (w 0x236012814119d2 0x16e046838d00b5 0x15cc02d84cd13f5 0x23406888eb0056) (w 0x1ec012844308ce 0x339c1c6834680b7 0x16c03d8025055e 0x17c42908614811b)) (q (w 0x33ec47481bf04a6 0x33fc0a385830af2 0xac2b9888519fa 0x197c02d807b11d6) (w 0x94068808d11be 0x237400b8ca2811b 0x176c281814189f2 0x34404686b313b6)))) (q (q (q (w 0x2092046c02500b6 0xabc67381a109b2 0x1ec41880db0ae6 0x51e046802500b6) (w 0x339c0d083411049 0x20c406d8573055e 0x234012805b00f6 0x11fc1eb405b828e)) (q (w 0x1ec02d847b0906 0xad403d82b90cbe 0x17d439f405b80f6 0x142b988b50146) (w 0x271443d89471322 0x215c03d8a3b04be 0x94068883701ae 0x23c44bb87ed00b6))) (q (q (w 0x30d419d408d80b6 0x51e02d802513fe 0x2a84051408d811a 0x272c4c085791316) (w 0x22d451d85d910f6 0x2344c8807b000a 0x34441b80d710ae 0xec2051c05b004a)) (q (w 0xc6c38786770b66 0x28c47886a7054e 0x16c4bb807b08ce 0x9b40e640a3811a) (w 0x2d42ec887a82c7 0x267c17b81631216 0x34442b88370d4e 0x110c23388f101ae))))) (q (q (q (q (w 0xfc433388b5004a 0x26042be898b0a5e 0x23405189990b06 0x264403d80050ae6) (w 0x7f414540b580b6 0x70c4ff833b05fa 0x199c29783f1016a 0x160c2be89811316)) (q (w 0x2ec04680a31332 0x142b988b5004a 0x23602d899100f6 0x65428a89e90531) (w 0x20dc04680d710ae 0x28e02d802501a2 0xee44c585d50e9d 0x22d413189810af2))) (q (q (w 0x2d44e8887a816b 0x35c42b8991000a 0x20dc03d8a3b011a 0x16c051802501a2) (w 0x1da4107899e811b 0x199c5e7879b0a5e 0x160c2be89811316 0x28c353808d1332)) (q (w 0x1ec0028573116a 0x9406b88571322 0x51c02d88f100b6 0xc4c0968298800b) (w 0x25dc23d802513de 0x20dc23f894708fa 0x1ec02d80050906 0x9652288ca800b)))) (q (q (q (w 0xbec18a8cb91396 0xb0c160803f1102 0x73202dc0050d22 0x1a9c44081551506) (w 0x14bc49982690cd6 0x15cc5f28be9119a 0xfc221846700b6 0x1434882c10586)) (q (w 0x1ee2c288ca80b7 0x1b12046cbed1185 0x175c58e856b0c62 0x32e42f683150542) (w 0x15cc051c68f0d4e 0x1401f80251102 0x51e27c8114816b 0x1b940e888c90aa6))) (q (q (w 0x2f9c3cb875915da 0x82c68d885f1462 0x16c44085730d4e 0xfc03d88c3004a) (w 0x1a4405a82bd04ea 0x2e72012c9cb000a 0x51c464405b89f2 0x14bc53d8c3b0dca)) (q (w 0x2f943338573011a 0x1401f8be9119a 0x1b940024025804a 0x32e4296831480f7) (w 0x58e4b2886e816b 0x24ec47f8b8b13a2 0x25b42c285ed016a 0xfc2b988e51142))))))))) (q (q (q (q (q (q (q (q (w 0x1424080250dca 0x2d40d9870a839b 0x219c4a187e4816b 0x1b446e800d002e) (w 0x7f627c85070902 0x7f420c85d50c19 0x17b42818309016a 0xfc2b981cd1972)) (q (w 0x23a20e6c025000a 0x25ba0fec8e70aee 0x98e3728227942a 0xa660e68005007e) (w 0x11b408182ad105d 0x1204215857710e6 0x94002803f0cea 0x40c156882c857b))) (q (q (w 0x10ac15e8cb708da 0x1401286750902 0x141c14c42bd8a2a 0x2a2c23b8aa48583) (w 0x33542ea86c905ba 0x298c5ec85f509f2 0x15dc454893f083e 0xc4e28185730b0a)) (q (w 0x13240868bf31059 0x2c842ea86c91516 0x298c5ec85f509f2 0x21c42bf893d083e) (w 0x140c189897b114a 0x15cc3278675057a 0xfc0e681fd004a 0xb0414c80050902)))) (q (q (q (w 0x28dc6088852821b 0x2724417875309ea 0x21cc188825f136a 0x16142bb8903127e) (w 0x14240803f0cea 0x21c44e88900857b 0xa64160810d057a 0x120401f81cd03fa)) (q (w 0x7a449a410d800a 0x173c3338447182e 0x4364e5810c839b 0x2f641fe84db19a9) (w 0x7a617d88a91a3e 0x2f641fe84db1641 0x7a42bb88a51a3e 0x2d42988b2d05f6))) (q (q (w 0x218a0f4c66b04d2 0x21ba0fec8890416 0x7f45c088a10416 0x14240867517e6) (w 0x1b9441541fd821a 0xacc00281fd0533 0x15aa0fec10d004a 0x7f215ec1af0366)) (q (w 0xfc012810d03d2 0xddc4c341fd800a 0x4a4019851300a2 0xbf40ad893b0e32) (w 0x1614650810902ea 0x25b447f886f109e 0x110c23380cb0dca 0x2ec086803f0d22))))) (q (q (q (q (w 0x1414c80050902 0x9468f820b0566 0xaf465c8309021a 0x15cc0fe85ed0d0e) (w 0xfc012810d03d2 0x15dc4174033800a 0xcc131415b905a 0x2142019c005007e)) (q (w 0x15cc54f41e98aee 0x343c54185cf007e 0x1e0431e853f05ea 0xb9408680050386) (w 0xce01286010066 0x7f601282a70219 0x19ac5418b4f0429 0x16142bb893e8417))) (q (q (w 0x24f42bf897a84c7 0x17b4585426384c6 0x30da14cc1af0366 0x5c00683370666) (w 0x347c27c850311ba 0xfc2b982990bda 0xce0028033021a 0x1cd40f4c1e90b79)) (q (w 0x43435986a7145a 0xcc0ad81fd16da 0x7a20fec005007e 0x7f406586b3186a) (w 0x1401f803302b6 0x43401282b3021a 0xcc0e182c48067 0x21e2019c025021a)))) (q (q (q (w 0xfc33a858117e6 0x434371897e821b 0x294403d891f0a0e 0x1ee0028033007e) (w 0x34406585c10679 0xfc0198a5100f6 0xab4012407b800a 0x274443c410d80f6)) (q (w 0x247c371850702b7 0x4341ee833d0dca 0x14240803f0066 0x1ee012807b0566) (w 0x43645885811149 0x7a637186e512e9 0x1c420fec033000a 0x9b437d805b0a7a))) (q (q (w 0xfc44cf83fb062a 0x14bc6258b7103be 0xaf645886a70cce 0x16c3da83191931) (w 0x1a2c3538667068a 0xaf464b89451162 0x110c2b9802500f6 0xcc002803f08ce)) (q (w 0x16e0fe80050dc6 0x215406b82e71065 0xfc44cf820f0f36 0xfc2b9864f0a5e) (w 0x22c40fe807b004a 0x14371890911de 0x2e72160c05b0066 0xd140ad850509f6)))))) (q (q (q (q (q (w 0x23bc0fe807b0ae6 0x325c4a2805b1212 0x1204371803f0582 0x20d20adc033000a) (w 0xce448485350566 0x110c2338d0b057a 0x9401f85730c9e 0x7a40ad85c100f6)) (q (w 0xcc00284810dc6 0x16c39989a280f7 0xacc41a80cb02fe 0x56c37185c100f6) (w 0x1401f80250066 0x3fc08189be800b 0x24dc4fe893a804b 0x16e00288c48067))) (q (q (w 0x1fea03dc4710249 0x196c4b982790376 0x29b427d811482b7 0x5d42938cab10be) (w 0x24c46441bb82d2 0x10e4517409391aa 0xbc22e41fd81c6 0x2732017c359155a)) (q (w 0x9e633486a711ee 0x19a42ed83550aa1 0xb0611d8214857b 0xdca162cc991971) (w 0x1a460c83b7086e 0x71455642e586a2 0x13ec61843138a5e 0xcdc19988908637)))) (q (q (q (w 0x8c413c8ac6867b 0xc5413682a48683 0xd1e21083b6868b 0x24c21b9c68113f9) (w 0x16642e1437781c6 0xee6283886a8763 0xdce1d885c306e6 0xdca1d8c00501fe)) (q (w 0xec438c89b11046 0x316a1b9c25f000a 0x26b4236861b19b6 0x19f438d8719146e) (w 0x29e21d8c25f0212 0x132a1ebc6810b2e 0x12dc63643dd8cd2 0x10862478b1a87fb))) (q (q (w 0xf3c00980170661 0x118a238c35906aa 0x345c78017066a 0x269a23bc3cf0026) (w 0x11b21b5c05306d6 0x41c1b5447d8852 0xd740038a40820f 0x173c30a8b5307e6)) (q (w 0x77412984d70baa 0x1644340874f02da 0x6fc2f88c69097a 0x614641416d8cbe) (w 0x19a445a83408903 0x12dc1fe89148683 0x1a9c55083dc87fb 0x132e12f8bc48993))))) (q (q (q (q (w 0x27ca267cb271479 0x5b415d44d98212 0x213c45084c882db 0xf041e2851289b7) (w 0x7bc008832289cb 0x2ff42fd82bb07ba 0xbdc13c83d70a5e 0x14b6353865f0d8e)) (q (w 0x43e378810f1371 0x1b1c361826d1529 0x213a29ec5b5054a 0x2ec0748b5105ce) (w 0xcd41988bc88a7f 0x4c0068017079e 0x149c65587e70832 0x11722a0c4bb162e))) (q (q (w 0xd745e445518176 0x111e333844686bb 0x326226acc6909a9 0x6d412481ff03ba) (w 0xc24353827b064a 0x28c485825f1972 0x260432d88b50cd2 0x23540388455039a)) (q (w 0x1d4c4d88a370eba 0x242c088825f0526 0xc24051887b0cee 0x119c65c8adb03e6) (w 0x1a9c4a388b50cd2 0x122441b87ed039b 0x7ce28e8485090e 0x19a40f986e709a9)))) (q (q (q (w 0x7ce242848908f6 0x7fc024888b1261 0xc9409081b50492 0x28dc3ae813304f6) (w 0x2cd43a989b10176 0x119c0ae83111392 0x97c03885ad0cd2 0x175438240499216)) (q (w 0xd8c5064121939a 0x196c54684731302 0x272402487570c36 0x48443d83110222) (w 0x12648580710b5a 0x200c098843708bd 0x19a443289cd0baa 0x4840cf44d58b5a))) (q (q (w 0x135412b825307ba 0x313402486a7116a 0x11ec024c8d50d4e 0x135615688d4833f) (w 0x20dc28e8515033e 0x121c24289470912 0x121c3f681f315d6 0x20d415c88d2833f)) (q (w 0x67c24486e703e7 0x67c23d866918c2 0x67c51f8824833f 0x67e24284870912) (w 0x121c24489ef106d 0xadc533451d833e 0x19a463045538d4a 0x156c15b88de8ab7))))))) (q (q (q (q (q (q (w 0x156c63088248ab7 0x12140cf851d0aa6 0x67e334847b0912 0x1476334843708b5) (w 0x28ba2a9c6e50fd9 0x3fc23680bb0852 0x32843ab8719151a 0x97c0848311178a)) (q (w 0x156c090887a8ab7 0x1c6c51b89d68b03 0x960648c21004a 0x1c14593887b10ae) (w 0x19a42c0890b13d6 0x160657588b5176a 0x11ac1b48049128d 0x4444118757151a))) (q (q (w 0x97c146851502f6 0x124382887a8093 0x20dc575898b176a 0x1260cf85530b02) (w 0x19a445a86a71931 0x135626a890a8b1b 0x67c2c088370092 0x165446a40498aa6)) (q (w 0x92440183f50c2a 0x1d741c683250fce 0x272441b89b1039a 0x17b4626867d0ab6) (w 0x21ec0bd8cb90612 0x7365da86a70e0a 0x156e48583190b19 0x67c0248cb9039a)))) (q (q (q (w 0x1d1c5a840498aa6 0x6dc5a041cd824a 0x12637280488b03 0x11b44e1861b04f9) (w 0x1c6c38c8a37135a 0xb3c59645b3824a 0x9e429883010b7b 0x208a2dfc4371396)) (q (w 0x170612f81111552 0x9e429885bd0429 0x163468b84371396 0x242c3458b27180e) (w 0x119c4c583690b82 0x21ec45a82750cd2 0xd8c41e88d48b1b 0x21ec14685c1063e))) (q (q (w 0xb342ad8cb90d0e 0x22c127455b9972 0x2d545ab874102ce 0x1d143778729064a) (w 0xdc43ab875d0e32 0xc442e089c91942 0x242c116898104be 0x215c59381bf1396)) (q (w 0x16cc01280bf019a 0x2bac2c689e70206 0x19a4002855b1316 0x1a9c62688b5125e) (w 0x21ec0bd86c710f6 0x48435385150cd2 0x12437286e70aa6 0xe9430a4049833e))))) (q (q (q (q (w 0x1d644d68c9e8117 0x19d434987e10fb2 0x26c44d68210874b 0x134c2d6808a8423) (w 0x2ec045c46308be 0x20dc650871901fe 0x119c577863913de 0x242c43d83110cd2)) (q (w 0x17d417a8d0f0316 0x156e45a88f11506 0x16364078059128d 0xfd430a80270b5a) (w 0x2ec04584371006 0x328438c80ff0252 0x119c4f78837033a 0x7dc42b81710cd2))) (q (q (w 0xc4408882fb176a 0xbd4687818b1216 0x23542ad82430bea 0x23c4541851510f6) (w 0x1240cf8a5b116a 0x154a013c5530dca 0x9e01386e50242 0xf3c024c4370c8d)) (q (w 0x1702090c1b10366 0x233442f88c306d2 0x22f42d481718b56 0xac42d588bb0b56) (w 0x19a42608afb18d2 0x16fc68b418b8cfe 0x301c64c86691972 0x145423382bb164e)))) (q (q (q (w 0x19fc5da81210316 0x191a0cec6690d4e 0x14c4180855b859e 0x345c21b89cb04f2) (w 0x16f635386691972 0x2f1a26ecc0709ba 0xa1413984630012 0x5440a78096850b)) (q (w 0x14c45d0816d18fa 0x109c21b82850c8e 0x2bbc30a85130486 0x272c4e685f504a6) (w 0x13740df82ff05ee 0x6742d582af14f2 0x4840c5851508ce 0x19a4353867f176a))) (q (q (w 0x25e35386690d8e 0x5462eb821f0c25 0x22f42d4859102e1 0xc7c11d86150b56) (w 0xabc4408b2682db 0xb340a8830102da 0x17cc1fa867f0f6a 0x67c33486c7012e)) (q (w 0x16f204bc0270d4e 0x2bbc2fa86c707ba 0x32620a8c6a70cd2 0x22143538669180e) (w 0xc642eb83dd065e 0x5b644286a7062a 0x29613380a5112d 0x3740a484dd0d8d)))))) (q (q (q (q (q (w 0x279400e8053014a 0x1c645dc80ff16aa 0x22ec33e82110b56 0x20740a8816d11b2) (w 0x25c44288db10c2 0x19a400284670316 0x1a9c348819f0a2a 0x147204bc0270cfe)) (q (w 0x5b62608afb0a8a 0x301c13688210bfd 0x5c633f86a70602 0x26a40c5c6e71609) (w 0xa7c027819d80a2 0x150c1378b2d079a 0x16cc05d846306b2 0x10dc0cf84670cf2))) (q (q (w 0x19a435386c705ba 0x5b435281770206 0x13e013867f139a 0x13a121c6e71311) (w 0x16cc05d8cb1070a 0x67c233810302ee 0x1a9c36382dd086e 0x27340b686a50cd2)) (q (w 0x90c33c80270cfe 0x9be3738878809f 0xf746528241009d 0x9bc15d81710f8e) (w 0x1ed4090843715de 0x17240b686c704f2 0x273433486a709ca 0x19fc23385151a2e)))) (q (q (q (w 0x7fa027c097004e 0x2ec2318547033a 0x90c120823d0b66 0x67c23385ff144e) (w 0x1b1c16e89cd15de 0xabc0bb81030d4e 0x9c33f85a514f2 0xb3c18041718cd2)) (q (w 0xabc0b8852d1042 0x1b1c0b686a5009e 0x10dc13c89cd0b92 0x19a42338d1709ca) (w 0x9bc33f86a70a2a 0x1172027c097004e 0x139407485c90a8a 0x273436382cd0602))) (q (q (w 0x5b6353866904f2 0x5c61028209063d 0x119c260816d15f5 0x25c013867f0a2a) (w 0x1454272416d809e 0x6760b682ba82ef 0xc54120c6e71161 0x13c04b8279033a)) (q (w 0xa165f18c5a833b 0x186214fc6e71599 0xc062d981250c42 0x2e7214fc2dd053e) (w 0x62c23543198dce 0x315c1218757151a 0xabc53c8a6b0a5a 0x2f8c0bb85c90b4a))))) (q (q (q (q (w 0x19a423382790d8e 0x13c184867f0d4e 0x9bc0b686a50206 0x67404b819f004e) (w 0x156a027c09714ce 0x340098215066a 0x142c29883cf002e 0x31643538cb90a22)) (q (w 0x144409040978cfe 0x9e436380971932 0x2ed435386691396 0x9c04bc67f18b2) (w 0x3d42314121809e 0x5c0068013066a 0x19a42ed8471079e 0x118c057827282db))) (q (q (w 0x1b9c4bf40af8c8e 0x62e0c3829e82ef 0x2fba0cec6a70639 0x4240c5426f8242) (w 0x299c60382af14d6 0x2fc06685808317 0x9f413d85bb0592 0x1d6437f862b18ae)) (q (w 0x10a423687970f22 0x29ac057825f0212 0x19e4533865b0006 0x14c411682af0a56) (w 0x132417b83dd0486 0x9bc15c86a50316 0xc641f185db02ee 0xb740ce87b50a16)))) (q (q (q (w 0x1a9c33489cd0d8e 0x9c02782410cfe 0x116a027c121033e 0x19a43618c1b178e) (w 0x5de2d48a788243 0x4820c5c7471845 0x90631b86390d2a 0xb9c06486ed1845)) (q (w 0x1aa4238424384be 0xc9c137cbdf061a 0xa543128180853f 0x8fc105418195a2) (w 0x9740248114861b 0xc242e6829307d6 0x22cc3ac8aef0f9a 0x32b43cb85e9046a))) (q (q (w 0xdac2358a4b00f6 0x42433e86a70cd2 0x14c41b4828d0006 0x232c29585790aaa) (w 0x19fc30088411396 0x310c0fb8187176a 0x19a433f81771186 0x118c0038bc680f7)) (q (w 0x2ec1fc8387139a 0x1c641868c23187a 0x6ac65c8c150c86 0xbec23388cd0b22) (w 0x424334867f02ee 0x6cc0d588a8861b 0x310c03d830d063b 0x60203dc7e91396)))))))) (q (q (q (q (q (q (w 0x1ea0c0c2c70c52 0x2fbc013804f033e 0x292c0ce8c0480f7 0x13c15a807a833f) (w 0x5c07a4027804e 0x1ee245893a809f 0x13a163c0271191 0xc540a8404f801a)) (q (w 0x2ed4450868b05f2 0x13e4281811482a3 0xc3616389cd0baa 0x2e2429584371661) (w 0x67465c851112de 0x1ec4411853f10de 0x1f843ed87590dfe 0x19d445086690d26))) (q (q (w 0x27342e28bb50c9a 0x8fc688419d84be 0x312464c82cd039e 0x89c49d8cb900e2) (w 0x9e44b688a10b0a 0xc7e33486a70d8e 0x32440fe81db0669 0x1c41078c071a22)) (q (w 0x16f405d8bbe83b7 0xb74233815d166a 0x58c33486a70d8e 0x73c0ed8a8b1932) (w 0x11ec245893b1892 0x54447f831f033a 0x1934450846711ca 0x1b1c13c8bb512da)))) (q (q (q (w 0x58e15986690d4e 0x54613c8151057d 0x2ec4d6847d0115 0x119c34987150fb2) (w 0xe7a045c48f0cea 0x24ec4cf837f0c86 0x15cc2c282271742 0x2f6447f81090116)) (q (w 0x213c12985f502fe 0x5440fb820b05ea 0x19a423382790d8e 0x1a9c4b6864d1142) (w 0xc340b189771056 0x1832045c02712ee 0x168413785f307ea 0xc3404581518b9e))) (q (q (w 0x58e0be8c828117 0x5f6247848b1049 0x96a0cecbb5111d 0x73e1c38c7d000e) (w 0x19a423285d508ed 0x1a9c16241db8fce 0x28dc3ed869304c6 0x301c0ed80bb16a2)) (q (w 0x15040ca8a5b05ba 0x96e50b86690976 0x96c131cbb5132d 0x2374664425b8cea) (w 0x337c62483490fd6 0x98c25b826f99e2 0x2ed40a0425b84b6 0x1f9c5da8a1e857f))))) (q (q (q (q (w 0xb141378262858b 0xafc12d847b0916 0x1f9c5da80c284b7 0x98c25d826f0976) (w 0x161448c40c384b6 0x11dc5908a1f0176 0x123c33a825f09f2 0x2ed44f5814105ba)) (q (w 0x202c37b425b8cd2 0x3382131c0bf019a 0x13e416e80bb039a 0x19a45da89eb0fd6) (w 0x96c25b885b02d2 0x3d20e6c48f0212 0x3423b8017164e 0x27ac27c866900da))) (q (q (w 0x30c0918669176a 0x13e40a7804e84b7 0x19a45da89eb0fd6 0x9be0818300809f) (w 0x96c25b804f10b5 0x13e0618123039a 0x2ed4061c4f9079d 0x1f5a027c04f039b)) (q (w 0x161405d88670796 0x4c00b80ed0c9a 0x2c8450f800d08ee 0x19a45da850709f2) (w 0x14ac5b5829484b7 0x118c19c85390c4e 0x2ec06380bd1016 0x1d6408487150252)))) (q (q (q (w 0x1f6c3d887e10e3e 0x19d434987d9135a 0x17d469240bd8c9a 0xbec105825304b6) (w 0x1cf2027c04f039a 0x4a4187830b04c6 0x42462b8b570e2a 0x1bfc38f875904be)) (q (w 0x1a4c3ec89ad0fc2 0x30641ae40c78cea 0x140c02741cd8cd2 0x82e1b48a4a809f) (w 0xc34045804f0339 0xc340a8808b0a06 0x22e0848180809f 0x13c01381e912ed))) (q (q (w 0x67602788d28303 0x3b625d80ed1229 0x2e720cec6e30339 0x4c4293425b8dc6) (w 0x1a9c20584bb122a 0x11f423142638cd2 0x19a45a882bf8176 0x1bfc084848f0cea)) (q (w 0x349c3ec89ad0fc2 0xb7433a8a170d26 0x1a9c2e483e313d6 0x298424789cd0cd2) (w 0xb16027818104c6 0x1f6421489ad08d9 0x19340bf8693017a 0x19d4334897f10aa)))))) (q (w 0x42424789cd0b8a 0x2a0c116828d0006 0xb140fb86e31162 0x98c530866913d6) (w 0x5ec04f0302 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1491011),(2,16979255381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,35666558697430840254898201),(19,139102515896407),(21,6235476935654773530676),(22,108313439338637),(23,8560320698775210991749),(25,75264709114040002380726344),(30,108203214755541699262603271),(31,66527433515093),(33,75264155684704446714396840),(36,75566940623001157109457074),(39,1139547061341560919),(45,139102449369175),(46,1324114369768120326),(48,63778253305456582278062212),(54,981897982156128310),(58,126035128835749417312296977),(61,8265042131474249883735),(63,47522050948155554692703369871835144196),(64,3481957),(69,2393581855892155343008282978861081),(70,1080973873006977129),(73,9335092925177986285640),(75,1139547611097374879),(78,16107503741),(81,9335137996366081876130),(82,4353679316419067682835),(85,85772108308513),(87,41543364945224170678500901443360702644),(90,1139543212379529385),(91,117661972979867),(94,626472621691893156967407607863),(97,123708884222115),(99,1349352993143734580349360564721682286872100889),(106,42041541452770861791971978035911262340),(109,6235476935654840655957),(110,207993875794555023565875363844),(118,76473413554725100279210137),(124,10330573038178409807889),(125,84628054382804577703632915),(126,11437512784544503373843),(127,10330573045875393896468),(131,3247018810274784419847),(133,619027450555899340452879679642),(134,1080989265834221673),(135,65969876167091347913579949928613036036),(137,1013429776953188485),(138,119860593524904),(142,963857191877664901),(143,1121527164670107874),(144,626473226929633821606324879560),(157,47522050972915565068371924547673440273),(160,1013423179547705396),(161,1121530462131003561),(163,123708884222120),(168,1139543212245557417),(170,1044962122512392367),(173,6247244631740855176926266120110086),(177,84628054328759732505067537),(179,1288059732078305294),(182,5132036482521540800242596785127576),(184,105015575683230),(187,9187586568372283416777),(190,900803496478711895),(192,1139547060200710231),(197,11400524735096547360788),(206,9335169511113884639319),(207,2821379146007914046344410380810113492149911574),(208,1139547610493493449),(209,1040449724912705683),(210,954875284611965093),(211,9335137996365679403184),(212,548888),(213,136905372786914),(221,76472860098353093373337625),(222,1031441426146566297),(223,9335151512108940935325),(229,810742502202318980),(230,76472970778817538450620616),(231,315819923841456511127666037213365735334054),(235,32038674285319895036256262),(236,262470492295739760873408970758),(237,626470506071722392749614891156),(243,819750800968704134),(244,16107962489),(247,1040433780048076967),(249,136905304703000),(251,139102516584605),(253,9076770979996205637767),(254,1139529467276009619),(256,391859900516835353),(257,1769972931565568044),(261,272378244514564321168350322710),(264,1860035030454558751),(265,108203214755541699262930991),(266,102266259734690),(273,851279296895164548),(275,8486529217774857560160),(279,108203214755541699464142895),(280,1139544857821593757),(283,136904701681871),(288,9335174033409236967624),(289,287231408812208562625474404374),(296,10330793722806488186900),(301,1080983771162443897),(305,9335133490567028842649),(309,9150598489237043282040),(311,217903743264651543786459176980),(313,837769598330101906),(316,16980287661),(320,19275672069133640936976286897315938316),(321,136905640345652),(322,9335174002619689828508),(327,1396149973036613654),(331,9187550532977523703905),(332,132506722295971),(335,76473450452710247302971549),(340,609136625549358436973267959942),(350,9335083949870810767524),(351,6937188263570574100193148789768213),(352,860289795288826018),(355,1139533865322610775),(360,65892360838755939798630540),(364,13429788193594314162220),(365,41543324348218522390642658449754120375),(367,8892393620598513016977),(370,41211017351747871343324049517692625016),(380,13691510880),(381,139104395632813),(384,217903743264651543786056499220),(385,136905372786917),(386,138551150149788),(387,73753035317191154129739940),(393,8560329707623531487365),(394,105015642783906),(395,1008889885388103765),(396,1080983771162443873),(397,8301989709553689944148),(398,136905372229734),(400,3210116305033915244569),(401,616563963369094323334083297414),(404,1121531562515243209),(405,262474421489161483201370275844),(406,32039670540121858879045636),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(413,9150287705672744869909),(414,574474000446768720772995268740),(416,76473708716134479430918264),(417,16980402364),(418,74355837812836562566922390),(419,70125999545369695016329352),(425,8560320698774204096645),(429,954875284611965060),(431,1026937276696404100),(432,1026937276964839556),(437,26599578093771033967509511),(441,344404141346328635296691111310118298525716),(443,74961259836229473207877752),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(459,8892402629995650343087),(460,5132071149981424160061994871103650),(461,119989023840511190087385094),(466,299616552193149982703366889494),(472,5699983571544877081359323282743316),(476,123709285892126),(477,8560226109437932273733),(478,10330573013989154013204),(479,15053020595190753755202),(481,923326993851793540),(483,932334193106534532),(485,36574286156389825233756180),(486,986377388634980484),(487,119860593524899),(491,1121530463137734857),(494,9335178518313542369437),(498,10367601624420723245078),(502,75263897389754469116870825),(503,108203214755541699263078479),(504,9335097462319832473769),(510,9335133488916955996308),(516,1080989268317249641),(517,9335178535360402325713),(528,1117002664724062233),(544,981902380739747986),(547,9335137998565105508516),(550,12544200349672429617172),(553,19275672131039408277628379748389519372),(554,139105000128573),(558,118761551593620),(560,1031441426146336915),(562,1139540462594072724),(565,1540279456911376406),(568,1031444175731146949),(576,10330573038178409824273),(585,1008923978503233625),(593,1139534415213011140),(597,9003051565391419875492),(612,9335092949919816999069),(613,11437512780696078508057),(615,9335137981519453503645),(618,136349710483510),(619,74357830281905344559308966),(620,819741999438700567),(621,76473081495310774303457308),(623,1085493418036633764),(626,123159665287326),(628,841837009926003066741935742996),(631,1393954483208468545276599381456186535232176150),(633,1085491219751215249),(634,1085491218744582297),(654,1139531116745236676),(664,15436906723),(666,287228688692356057799315398681),(667,5132058768767236554785959032635548),(670,5132058769974686607851993227821206),(672,9335137992516583030937),(678,1062977070777794724),(680,118761551593493),(681,16644964449),(684,37782178872765186451062813),(690,9003056068993060806820),(695,1071984270166769830),(707,1022440824767094985),(710,9150485859658302169097),(730,1130507972356915350),(736,3247018808627060711455),(737,136354542321694),(739,13208413752811003355174),(740,9335178535360402325708),(742,1648379043718479918),(753,1080994217999302828),(754,1135039063399170220),(755,1135037413527748780),(757,136354543009912),(767,9335160518762198188206),(769,13208364209366677250121),(770,2535563671855448907461402672087084),(771,9335137999114995163298),(776,1121530463137759401),(789,126035018231867610875183154),(791,1085498367650930864),(793,70126147096801536703266948),(794,118207701319704),(797,139105000169533),(802,959382729979379844),(805,13208413748962577801223),(827,136353804632183),(849,138553565610014),(850,131951596675096),(856,74357940935341590908985522),(868,16980476092),(870,26599578134316076675416086),(878,131952670646369),(885,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,9335174030110768922792),(890,1751958533056086060),(891,1823994134176776196),(892,1842008532686258180),(894,7896161325634938413108),(895,3547445),(905,1044962120431952038),(907,126458200121478),(910,3514649),(911,3547417),(913,2793757),(914,3514653),(915,3547421),(916,3514655),(917,3547423),(921,3210116305032505925652),(923,14499618272979467206722),(924,14942340130748496445506),(925,1783483730447679532),(926,1819512527466643500),(931,2531609),(932,3514721),(936,1031443076219117701),(940,3547447),(941,1121528812796551337),(944,3547457),(945,41875631369449486008200261808541991044),(946,1139536614839418976),(947,92368775725188),(951,3449161),(952,2941257),(954,136900473200694),(955,614086268278057261861064745013),(956,15827837887833285271574),(957,1026900988382969956),(958,900800198816596040),(959,954843394345042004),(960,9335137994716478775460),(962,3416405),(963,12581116358017210253344),(965,3514709),(967,9076843046387410083975),(969,136900472389656),(970,136350113136736),(972,93096623248321160916934676),(973,1139536611484385437),(974,1121523866068074671),(975,1134987379439861884),(979,1391646373744869408),(980,1080944183911415920),(982,963850593599782998),(984,3416421),(985,9076843046387409543207),(986,139104731390142),(987,1031448024021876937),(988,3383655),(990,3481959),(991,1013428677173125280),(993,307042983687519092713074475052),(996,1765472634030112814),(997,819735405523927094),(999,1121530463137833161),(1000,604186074244249544311061151885),(1001,124826092412252981700476978),(1002,1035908187637710950),(1003,684627416702812184),(1006,1121523315976298665),(1009,1008886589873487968),(1011,9335137989218249908424),(1015,3121473),(1016,3209981195945246973981),(1017,26297272838392927807021076),(1024,8892402627796626907303),(1025,1117012568181407864),(1026,604184865318429938479321612437),(1035,9187518998432538239112),(1040,9224493560170953719986),(1041,1396163716932059167),(1049,4868335412957060554213958542073876),(1054,9076883578782177681577),(1058,1032478869355378396349382189109),(1069,1085491219550249120),(1070,41377211416042006888446679762555158665),(1074,1085495067438293168),(1075,711649014467035166),(1076,136904701681880),(1083,16107118622),(1087,103366404595866019574505497),(1089,9298244508218461790415),(1091,126033763704625420093005844),(1093,1098997070629601427),(1094,8560329705973257527462),(1099,4353679326864830840857),(1103,15237406969483745345561),(1105,1117003217701371920),(1107,9150490364358582894712),(1109,8781695141208258961583),(1110,9187455929888497270838),(1111,123314344747336099095494722),(1113,14942159953224739758086),(1115,299616552193145460409961259033),(1120,8892402627798036652237),(1128,131956428742752),(1134,15101165703),(1142,15100870686),(1146,9335137996365948010660),(1155,131951596904472),(1159,1139543211305722015),(1160,138553766912117),(1162,9335133490566424862868),(1166,72846082639502610793832584),(1168,963886881912594521),(1169,1085491219751608480),(1170,125358553636981),(1172,93998484012079937745469490),(1173,1085495067505451184),(1174,8486403092793753395252),(1176,1116972980930379896),(1177,9335097462319832539309),(1194,8449424029661579591814),(1202,123158993821792),(1209,1387164214124453908),(1214,32040297616812779986280454),(1225,2352977417766858420721667205677076),(1231,70126220951326327857029282),(1234,12618104419557713813526),(1235,26599578080260235085398024),(1237,11363577188362450542617),(1238,3383639),(1240,3383607),(1241,217896187293743957622208512008),(1242,35666558688424741988196377),(1243,3416445),(1244,8052963399303143055856927481446404),(1245,900819991636017215),(1246,35666521794923948306251796),(1248,1117016410699587639),(1251,11437512784544503603222),(1252,11437373172956055117855),(1253,16980517093),(1254,16980476117),(1255,287233222348656069942127542292),(1256,3247018816873397919775),(1257,26297272851911974570049567),(1258,7969952822025367494789),(1259,1387154318519672857),(1260,16980582636),(1261,1062948476428419124),(1263,134702322122872),(1264,139104798802156),(1265,108203214782563847118823494),(1266,8006697641899207491636),(1267,977347095474798616),(1268,977347096280104984),(1269,16980541628),(1270,136901278507060),(1271,10268639284),(1272,10330573015088665640980),(1274,9335151509362980856004),(1275,103669669072943054303297556),(1277,139104932921560),(1278,1121531562716569813),(1280,1121530463137759433),(1281,73752740110680898591785032),(1282,1139538264443338925),(1283,136904768757973),(1284,19275672138468560297903570026764640276),(1287,73753182891143743537709225),(1288,113944505508479128345944084),(1289,1396163716932083743),(1291,125356406153333),(1293,972894631259349140),(1294,1085491219751575712),(1295,981897982156275784),(1296,139104396026044),(1297,139104663568468),(1298,139104663273524),(1299,126456051982423),(1300,7933005284632488460420),(1301,5132068673496845808522334888960210),(1303,1139529467276443796),(1305,1135044006637436952),(1306,8560262140434176327816),(1307,3416373),(1308,309071609560974173557530348723795536456617748890591254),(1310,139104395829436),(1313,123158725107784),(1315,217903139613466041255649902612),(1316,1121519463859748888),(1317,272378244514564321168350298134),(1319,7969952819276588228755),(1321,554652148336720707110497067033),(1322,16980082797),(1323,1819512527802261548),(1324,102762974708232081482604564),(1325,16980287676),(1326,123155570950240),(1327,8892402627796627202245),(1328,131951596871704),(1330,138552692973652),(1331,131953475723316),(1332,136903560208470),(1333,131953609941046),(1334,1139529467276435661),(1335,1121512861085368344),(1336,7822320290747717984280),(1337,8560320698775009566884),(1338,136899398647832),(1339,11363716812595618291732),(1340,9187586568371679437001),(1342,86871619936289),(1343,8458210500013480715471594657038391),(1344,623995533130310267332200071364),(1345,1139514621721690274),(1346,11363716799950899028004),(1347,1121523316177813670),(1348,11437512784544503603238),(1349,1139514621251829917),(1350,3514711),(1351,1135044006637436982),(1352,76473634987712128990462130),(1353,102762273731957281459183645),(1355,11363757346091440709657),(1356,138548666441752),(1357,15790975923781733097497),(1358,1121531562716602584),(1360,139103724495007),(1361,1085498367650955437),(1362,849258604979174418986444431380),(1363,136904768676053),(1365,76171219038349435975893196),(1366,8560320698775009263749),(1367,1013427577728630870),(1368,138000387637410),(1370,103367511405016790554009622),(1371,1535760461839237140),(1372,3514697),(1373,9335137996364337193136),(1374,810733700538114069),(1376,76171219038349435975631020),(1377,74357940935341591244529842),(1378,8412616116498780954676),(1380,89617714692196),(1381,9335097462319832473764),(1383,102762421305909871135760404),(1384,217903744076384856869003640854),(1385,19275996696640531701773554442528407620),(1387,756683907134595081),(1388,13208332683068834390054),(1391,2810165),(1392,84931392655893696445202454),(1393,6896583820305423996690734640431124),(1394,131953610170422),(1396,2352987321590326626475598363672596),(1397,136354877857879),(1398,1396163716931960863),(1399,139104731644094),(1400,84633109164510333276200980),(1401,9187528003976283455560),(1402,131955757654102),(1403,93998336303003415255498774),(1404,117659019157587),(1405,1121531562716471449),(1406,11474397264393022095380),(1407,1697905443869343766),(1409,72846340934460285912645768),(1410,8855401035659521876039),(1411,135255903985854),(1412,626473226745220430662632931488),(1414,1387155418165714973),(1415,70126220906302428157116551),(1416,74357940935336641697374386),(1417,72846082459336082153635976),(1418,137455128600766),(1419,1085491218744606873),(1420,72846304040972138493051015),(1423,9076883578784056991945),(1425,9335178535359932571845),(1426,16913399929),(1427,9335137972723360481437),(1428,9335133490566424862930),(1429,1008892084880678937),(1430,9335151503865019818162),(1431,9298185943824139755625),(1433,287228385538451353318900097044),(1434,35062058772539289297477652),(1435,103366958002694580072947734),(1436,9150539889658148102169),(1437,37480832969660160073408558),(1438,3579051193653321211926),(1439,1396163716931960851),(1441,810742502202318983),(1442,102762974748767778006278212),(1443,105014904504479),(1444,1117010918913966200),(1445,19275672138467954986321925487148081172),(1446,56830784658962734433899197080849817622),(1448,11363739317949035880468),(1449,124808865546388),(1450,10330573045875393896456),(1451,1387164214124494893),(1452,39382618891470494255621747568169001028),(1453,65894390187793823386845316),(1454,977398225181523992),(1455,2454463750953809558968432324689928),(1456,138552894521374),(1457,1085495069048963248),(1458,107598678076773038438522948),(1463,108312969494662),(1464,1071983720276615337),(1465,21763099804354644795244548),(1466,1139548161054646477),(1467,76170185763930494244798588),(1468,8892375605650314944687),(1469,981902380337037398),(1470,102762974726249779869425732),(1471,130874521764769899208712212),(1473,1013408876433170484),(1474,9150670547930928717944),(1475,72845344589573134576918664),(1476,1008926177124515936),(1477,9335137999664684048585),(1481,26598397344524330000916488),(1482,118211727753246),(1484,9297978721614351212598),(1486,1080983771162443888),(1487,954873083440341017),(1489,70125667467949770584162437),(1491,574473094970082794893887996036),(1492,609136625549358428175966994566),(1493,8560262142083443769477),(1494,574473094970082798742581878982),(1495,73752444949314404689027219),(1496,16913399905),(1497,12618104419007823290390),(1498,139104395894989),(1500,136905574121688),(1501,76473782561659220706082997),(1502,7895918079571503816727),(1504,16783369646371237724627287249122435092),(1505,102763306749625409193877529),(1506,11437512780695877181465),(1507,1067478469435760772),(1508,1139529467276443844),(1509,1396172513025081391),(1510,93696104915636158038458375),(1511,139105000005837),(1512,7221260810945623479514783197593604),(1513,9076883578784056942790),(1514,51177630844841242047513453179290402822),(1516,1139541559890772130),(1517,16912810097),(1519,139105000104165),(1520,8892375604549595537584),(1521,860291444757594268),(1525,73753367372096930460377261),(1527,16107503713),(1528,126034243319974085320417305),(1530,1121526065091354820),(1531,16912810081),(1532,9076770979996407218326),(1534,1121527164602982497),(1535,307042983687519092713074475045),(1536,1139547610426384585),(1539,103915929854108),(1540,8560329705974398263431),(1541,8892393620598513279152),(1542,102762421323925919114010644),(1543,102762421346446116274118676),(1544,1387155418031472669),(1545,75566940623003906559590578),(1547,132506655170726),(1550,9298122900031526633561),(1551,138552693104724),(1553,10330613578821393367060),(1554,12544222866020157857817),(1555,138555110064248),(1556,586853704731496090487578239174),(1558,959377234703098004),(1559,972894630990553221),(1560,981901280825409620),(1561,591805464962424588981524570308),(1565,1044962122311262409),(1566,1085495069048881318),(1567,604186074354943536044875022504),(1568,139105000063205),(1570,93091568137790504300855325),(1571,1067452079008948356),(1573,1040457421293019305),(1576,1139548161054744781),(1577,86871083065377),(1579,11437373172956055117849),(1580,1139545961829621919),(1581,16980582588),(1582,981897982155882520),(1584,1121530463808848073),(1585,1121530463204991192),(1586,9335174021313602404500),(1588,1121530463808970968),(1591,74357498236005667501957255),(1592,4949492321115697447297210518143173),(1593,1139547610493419735),(1594,1121530463204942039),(1596,4949482416688578056024804088381572),(1597,1085494517279801510),(1598,963883583378350217),(1599,73753182904656193364926645),(1600,626472924513715980811563065492),(1602,1013429776953188487),(1603,8892402627796626907281),(1604,11363757332347545362452),(1605,11363716796102272589844),(1606,9335025395928628043977),(1607,1139528917520589001),(1609,1139528917520195737),(1610,72846340893922941463986312),(1612,9335178535357113548962),(1614,13872496543862660726837),(1616,15237406969484215246873),(1621,123709555335328),(1625,881448370657337264749968695332),(1626,132506655170758),(1628,139104396042430),(1631,137454927274174),(1632,136904768659657),(1633,1121530463808823497),(1635,11363937507119301304370),(1638,1135026966690889852),(1639,9187491977934352736390),(1640,11437841561061196996633),(1641,9298172442926567202940),(1642,1035947774888738918),(1643,126033652970117782307250201),(1644,1085494517078237350),(1647,8892344063958235553945),(1648,981897982156111924),(1651,6715425574331791884309),(1653,76171219011327288455856332),(1654,92369446740029),(1655,8264952076524132671509),(1656,8892344063958369771673),(1659,131953610137654),(1660,107598678058758090038738980),(1661,8855247886883912065045),(1662,810733705034899477),(1664,8892393616748611764393),(1666,138550613057660),(1671,1085469776657326242),(1678,139104597450957),(1679,139104395829429),(1680,123707272380446),(1682,8892402623947866505385),(1684,123707138146334),(1687,1032477660355771809824019988530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21dc08182bf0795 0x19a435385c907c6 0x1a4c3ec89ad139a 0x29842478675142e) (w 0xafe027818104c6 0x2f415f82a719ed 0x96a05ec04f033a 0x2f42ed825b89f2)) (q (w 0x140c0c0804f139a 0x1a432240bd8302 0x12dc1db8b2900c6 0x1024205810d07c6) (w 0x273435386690b92 0x140c12d410d8ae6 0x273405e810d0bb6 0x2f60c0804f033a))) (q (q (w 0x245442b852302a5 0x225c05d80c9026a 0xb74283887b166a 0x1a9c2e483e713d6) (w 0x196c33e89cd0cd2 0x98c41b825f1302 0x60402780bd11e2 0x12dc1448914821b)) (q (w 0x28209ac66913d6 0x203c02889150a46 0x58c09482490176 0x1d7438c8325077a) (w 0x4d44a384211942 0xb74283887b0622 0x1a9c2e483e70816 0x5fc33489eb139a)))) (q (q (q (w 0x20dc08481f710ae 0x13c05e810d01da 0x2b407a40a18302 0x14f448a811d01db) (w 0x17fc18081df08f6 0x119c42b8c070192 0x22d418a82dd0cd2 0x5d4081868b04f2)) (q (w 0x436478883710f6 0x4764a384210415 0x12dc3df814f07f9 0xd044c5852b023a) (w 0x2f642f4866913d6 0x21ec0818279116a 0x43446a41358a0e 0x98c283866913d6))) (q (q (w 0x14ac25b811c821b 0x17ec144898b122a 0x40c09a810d1506 0x21ec2f48263106e) (w 0x284485850717b2 0x22d402785c91302 0x19a44f586a7017a 0x17aa050c18104f2)) (q (w 0x2f4050810d8bb6 0x229a050c181139a 0x32341db82e50872 0x160c46a8947096e) (w 0x1724205898107c6 0x4342b989990cd2 0x60435389cd0142 0x315a027c04f017a))))) (q (q (q (q (w 0x2a3408740a195fa 0x2cd43ab80bf019a 0xb7418889c90cb6 0x1fd4363886f11ca) (w 0x1ba43538097056a 0x246c34886690d66 0x180424680270cfa 0x20ac4b68097809e)) (q (w 0x24ec02782c70572 0x1a9c2e440bd804e 0x23fc15788c8821b 0x19a408680bd021f) (w 0x139205ec027009e 0x119c2958369033e 0xec4092410d8cfe 0x476084817f0192))) (q (q (w 0x239209ac4db09c9 0x4d40b1c2b5023a 0x119c084810d12de 0x43624688a10cd2) (w 0x20ac08682af11fd 0x13c05e88c90572 0x2f6013896d1276 0x2884379863d18fd)) (q (w 0x4362ce85cf17be 0x26e402c870d0109 0xd940668b5502ce 0xc0438e8729151a) (w 0x2f143ab85c106d6 0xb744b2886f02ea 0x2f3c3cd86c7045a 0x42412f811d109e)))) (q (q (q (w 0x20ac472847b0cfa 0xae415a89fb11fe 0x1a9c16385a5055e 0x13c334893b017a) (w 0x21601388a11236 0x27ea05ec6691775 0x12f4163811d8b5e 0x20aa042c04f010a)) (q (w 0xabc15c88ff012e 0x9c2c189751192 0xa7a04bc085009e 0x14bc3ce41359142) (w 0x4d44ba857d12de 0x23242b988a10f36 0x4d40b1884e826b 0x23fc15c882b091a))) (q (q (w 0x25c4b688c9055e 0x25e042804f004e 0x25c49d84bd13f5 0x13c01380850ae6) (w 0x4c43538b08810b 0x25e25c89150cd2 0x2f2209ac63f0399 0x1b1c5e381638c7e)) (q (w 0x59e14480f30d92 0x1504098850303b5 0x60625c828d0576 0x1e4a0cec6071399) (w 0x60602780850302 0x2140c080971035 0x22040ce4097809e 0x48c15d82410d36)))))) (q (q (q (q (q (w 0x21404b86690972 0x18ec1374181809e 0x6ec24686a711da 0x12e434880270126) (w 0x2ec45d804f010a 0x25c0c085b1122a 0x12e433482410d36 0x26a013c04f010a)) (q (w 0xb40cd802907fe 0x32ac282860b178e 0x76c232845d0822 0xb633481668053) (w 0xb448a82fb0051 0x1a6c01381f7056e 0x21425c86690482 0x29b409a4027809e))) (q (q (w 0x14da014c6690816 0x149c4f58507029e 0x16ac2cc89150052 0x1a6c01382af056a) (w 0x21425c86690482 0x18dc4fe4027809e 0x19a46408c648127 0x23743b340978972)) (q (w 0x384098852714da 0x9c04b84b901d6 0x147209ac04f010a 0x59e33486a91646) (w 0x1b24363854502c5 0x5b44fa41818cd2 0xcd20b6c66908e2 0x2f3c009819d879e)))) (q (q (q (w 0x2f240fe87510c7e 0x59c281847102da 0x4d415d86850d36 0x21401384b90cd2) (w 0x6040494135809e 0x24e25c86690d8e 0xa2409a85a51771 0x19a401380970126)) (q (w 0x9e02780850972 0x172442d81310575 0x1a146328c8d017a 0x12e433486370c72) (w 0x17241d381628127 0x2f633487bf0a4e 0x53c5f18c070bfd 0x300433489eb04f2))) (q (q (w 0x5dc48a8a79017a 0x9c25c86690126 0x66a09ac04f010a 0x4c28283ff0136) (w 0x81c110822b0662 0x116c2f183a70752 0x1b1c31f86a9191a 0x39414480f30d92)) (q (w 0x2f4098813503ee 0x24c0bb891514f2 0x21425c8669004e 0x12e43348143009e) (w 0x24e013804f010a 0x24c3db86390651 0x9e0278085004e 0xfb44fd404f80b6))))) (q (q (q (q (w 0x1b944ac84670b56 0x13c0028027129a 0x216373895680b7 0x14013894d00b6) (w 0x21ac08883a480b7 0x13e461840938612 0x140c35386c30baa 0x208c3148b36817b)) (q (w 0x14283886b0222 0x141c04940f3804e 0x26b407989511972 0x1a4c3f087d90eb2) (w 0x161433a8027000a 0x184c20c8c308127 0x2f642eb825509f2 0x1f643dc86030bd2))) (q (q (w 0x2d428189510d26 0x23ec2c286751132 0x24e01380050126 0x24c05ac6e312ad) (w 0x25644908925009e 0x9c4a7893708ce 0x2d32049c05b000a 0x15bc4d889ad06c6)) (q (w 0x26cc09481d10e32 0x2f2079c1090cfa 0x4d600280270cbe 0x50e1b485c10771) (w 0x58e013800512a2 0x292a012c6790049 0x27ac17f8bd90bd2 0x21ac08180251096)))) (q (q (q (w 0x14ac0b188fb0a0e 0x197c44c895106d2 0x144ab894f0b06 0xd8c2e04025804e) (w 0x212c11881dd0e26 0xdcc28380c910d6 0x942cc82af11f6 0x226409a82b9104e)) (q (w 0x197c3488005004e 0x123415c8826804b 0x960028027004a 0x9c01282b511c1) (w 0x16c049804f000a 0x960028027126e 0x255a049c10915fd 0x1409ac6e31396))) (q (q (w 0x50a0b1c025004e 0x23ec15c8827091a 0x13c15a88e1055e 0x16c0b18959126e) (w 0x212a0a1c027000a 0xdcc3ee80c90f36 0x22640a189510a5e 0x23ec15c8827091a)) (q (w 0x256415a88e1055e 0x9402d804f02c6 0x960138005126e 0x8440ff8745198d) (w 0x1854435823f0756 0x343c2fa8c5915de 0x226416e82f71516 0x212c12f867f12ae))))))) (q (q (q (q (q (q (w 0x4244fd847b0486 0xabc47d82b9104e 0x1b9c57982b511c2 0x1b944ac8025071a) (w 0x9c002894d009e 0x1a9c4a7865b0d8e 0x13c4ac82b511c2 0x144a686e51446)) (q (w 0x1b9c4ab89cb004e 0x16e0028027129a 0xd8428184f90019 0xc6c435414399be) (w 0x123c06381750a06 0x254c4898143104e 0x21aa063c925129e 0x2a2c283884b0fe2))) (q (q (w 0x69c36485f50492 0x226406385d51716 0x9402d804f0b5a 0x209a063c027000a) (w 0x2c9c42588b7055a 0x13e461885d50d92 0x23ec283850310d6 0x24940028899018e)) (q (w 0x31e027805b004e 0x17b427c8b8b1861 0x289405e41438a06 0x50c4a88577018e) (w 0x13c02d80250b5a 0x2d40138005129e 0x68205ac027000a 0x1405a89590b5e)))) (q (q (q (w 0x13c02d8025004e 0x2f60d08958816b 0x9c00281350169 0x13c05a85a7017a) (w 0x14013802500b6 0x9e243807a804b 0x13e1a784bf08b5 0xeda02dc34f1859)) (q (w 0xd3c25f80710b4e 0x16dc301898480f7 0x1cdc11a87c8816b 0x2d605a860315b2) (w 0xcaa05ec3690125 0x169c539405580aa 0x4d60068334818f 0xeb20a1c0eb0c65))) (q (q (w 0x32022c3b7008a 0xe1a0b1c40f082e 0x59e2b4856b009a 0x15b20b6c23d03fd) (w 0xf5a0c0c37b0b36 0x2eac198419f8cc6 0x6ee53b844e8343 0x73624a80d10249)) (q (w 0x116a0edc5970ad1 0x259a0a1c45d0286 0x29a44b441f78dc6 0x82e5ef895e83fb) (w 0x8460d881b30c8d 0x8860c281750ff1 0x8c6470800511c5 0x227211ac025118d))))) (q (q (q (q (w 0x1584298423d804a 0x98e19f8b6484b7 0x8962a58225187d 0x230a14fc005118d) (w 0xa7c46242b795ae 0x2dec0028c30853f 0xb1631689e0857f 0x46a163c49b0d25)) (q (w 0x74092411b800e 0xdc404542e58252 0x14ea17bc67d03aa 0x127c59c41b98372) (w 0x32d40268c1685f7 0xc2e2ca839885ff 0x113c01b80210659 0xc36092812b089a))) (q (q (w 0x4a401c803b0ab9 0xae43b3430f8c96 0x23f400288fa8637 0xc9e2c5854e863f) (w 0x269a196c2af1189 0x282197c369091a 0x275c59b40a184be 0x1c6c38c8a37135a)) (q (w 0xd0624680c9077a 0xd660d781b30ad9 0xd76286850919c1 0x12cc1d681fb0341) (w 0x6861bd868d0346 0xc6a0d1c02511c5 0x2064008800b002a 0x173c22341fb916a)))) (q (q (q (w 0x10d433482108637 0x6bc00882a88423 0x1b6c45c42a98366 0x1a9c108436b804a) (w 0xdc627f88a08423 0xe521b5c36b03f5 0x8421b9c3ef06ce 0x1b941b842118d12)) (q (w 0x7ec1b583858f5a 0x7ee00a80110016 0x157a1b5c0c50735 0xdb633d81d506da) (w 0x6cc0d6859f14e5 0x6cc0d685648733 0xe6e01288b88367 0xe6a1cfcadf10fd))) (q (q (w 0x1a340c0439b8dbe 0x1eb437383708303 0x4400a800b0736 0x189452a853886e3) (w 0xc645c4439b85ba 0x476258811c8633 0xf0c1e384ff0631 0xc663008371079a)) (q (w 0xe9606080cf0ded 0x1e7a1d3c67108b5 0xc645bd80250dbe 0xdc41e683c3078e) (w 0xea6331845a8633 0xeae241857501b5 0x1221d8c4bb08b9 0x944ce40498d5a)))))) (q (q (q (q (q (w 0xf5e0128c26877b 0x28dc60880d714b1 0x2fc37743eb8f0a 0x84c117832487db) (w 0x1ee43f087610a56 0x3418c42138fb2 0xe7c4d5422f973a 0x24521cfc4830856)) (q (w 0x152204bc4b9012e 0xf9409443ef8ba2 0x117a1f2c05303aa 0x19c45d743fd8952) (w 0xe6c22843ff8872 0x19743c287b119ae 0x114419c87988737 0x14bc19344098cba))) (q (q (w 0x3a41d843278cc2 0x12c42d48c728763 0x111e15788ba884f 0x118e2e885a10c2d) (w 0x32232c11708f1 0x11aa1bacb5b06ea 0x4244d6889f0f66 0x11f62d288ba88ef)) (q (w 0x23ba044c2470111 0x10cc49442478dbe 0x29e2219c267167e 0x11f455344878b5e) (w 0x324c0b8828488fb 0xa1647982b10a1e 0x1a9c15d811d0241 0x11f421a84a711e6)))) (q (q (q (w 0x96c23c411d850a 0x47414d82a30c8e 0x2a9c353867f0506 0x11f421a84a711e6) (w 0x33846478120823b 0x11f408e87b50a12 0x1a9c33f84a7086a 0x47647981a311e6)) (q (w 0xaea090c44711b1 0xd7212dc69b096a 0x23cc08e82310bb6 0xa8e1228214850b) (w 0xa16348828513b5 0x23cc08e84ff0461 0x23942d58a66888f 0x18bc533447d888e))) (q (q (w 0x2394122823b06ba 0x11f408e8231088e 0xa0c4428c9911e6 0xd7645d88f30d4e) (w 0x482223c5f514cd 0x239c19f8b3d0202 0x23942878861050a 0x2384479823109fe)) (q (w 0x165c2ff4121823a 0x19fc258842713f6 0x210c090881c850b 0x237c4428c5b1516) (w 0x474118835d050a 0x111c34889ef11e6 0xd7457784ff11ca 0x23cc33f811d0462))))) (q (q (q (q (w 0x48600380f4823b 0x3382076c0ed08bd 0x6aa118c4110832 0xd7663482858c62) (w 0xa8a223c59d1771 0xb3430b86150452 0x19fc58382968547 0x5de3318176852f)) (q (w 0x238c24686fd11be 0x105c5f0447d903a 0x2e613880b88953 0x1bc2044c4010111) (w 0x2392029c05700a6 0xbfc1c340578dca 0xf45e642ff996a 0xeee1dd844a807b))) (q (q (w 0x1820ebc04103ad 0x13fc0d1406180ce 0x108c2d68c8680cf 0x23c403380568347) (w 0x302202bc6b3023a 0x2392200c52f0b1e 0x3c09044238dc2 0x35c53b8a928243)) (q (w 0x1e8c3c287ab0dfe 0x12ce16a82c08897 0xfc6297858f07e1 0xfb226dca3311ad) (w 0x87c16043ed819a 0x1f441f4421f859a 0xade15b81268583 0xfa641480c91099)))) (q (q (q (w 0x31ba05ac5550169 0x1ac226ec68f06fe 0xc5416d4505887e 0x22ac12282a48a27) (w 0x144a122c68f03c6 0x14bc34782a5059a 0x82400a866f04d2 0x2cc21e84390c7e)) (q (w 0x179458f80168167 0x153c2a583e306b6 0x1a3c16d82f5050e 0x824004866f0a5e) (w 0x10fc21e84390c7e 0xa1c15080b2850f 0x2cc55886468167 0x19bc347852f04d2))) (q (q (w 0x2ce104820f002a 0x191c61d86ad002d 0xa2c07280b1100a 0x153c2a583e30452) (w 0x1a3c0f18215038e 0x5433782690a5e 0x1b4432342878166 0x2b405882a1854a)) (q (w 0xa1c2b5866f04d2 0xa2a056c68f0a5e 0x19bc0e3854b0452 0x2c40aa82148163) (w 0x14bc00a80b3015a 0x1b6446440ad84d2 0x8542208b108167 0x20142e983c90516)))))))) (q (q (q (q (q (q (q (w 0x7241a9854b070e 0x22c2114c66f000e 0xa1e0d683710636 0xa2c2f282f50429) (w 0x152c40283570162 0x7241a982290a9e 0x22ac0d781e50666 0x14bc347856b0ad2)) (q (w 0x8a6056866f04d2 0xc5405b8a830215 0x24cc59686a70bf6 0x8a433782690a5e) (w 0x2dbc26e835a816f 0x1794540854b0392 0x2ac43238441078a 0x19bc134852f0d1e))) (q (q (w 0x8a42f680b7015a 0x201426e8330816f 0x71c058854f0062 0x2b433782690a5e) (w 0xb3619e87668217 0xe1a05bc10b016d 0x2234025833306a6 0x2dc0f185fd048a)) (q (w 0x8a405682690a5e 0x2dc1b88ac8816f 0xaa205bc5550a66 0x8a61b888b10732) (w 0x4a122c66f17d5 0x191c21b847107de 0xe1c02582a505ae 0x85433782690ace)))) (q (q (q (w 0x8a42978b79048a 0x9162f7868f016e 0xaa62a78aad0661 0xaa40e48c4b0ecd) (w 0x2b4122856d03ca 0x2dc114852f0cde 0x72415442458d1e 0x15ac2b481e50666)) (q (w 0x8a4056866f0a5e 0x1ea216bc68f016e 0xaa40e482db8632 0x11642a743198cde) (w 0xc5432381c70162 0x223402582a50da2 0x9a4297831903ca 0x2dc11480ad0cde))) (q (q (w 0xb32058c2d70d1e 0x2c412284dd06a6 0x1a3c05b822905ae 0x2552058c0ad0a5e) (w 0x14bc05682a90386 0xa9c3b340b78cde 0x2de05680b70016 0x71e347838318dd)) (q (w 0x3417a85ef0bc9 0x2dbc1ab828b0a96 0x19bc29783310062 0xc44aa854e8063) (w 0x78c08582151586 0x15b4625856906b2 0x2b433782690d1e 0x14bc05881c7016e))))) (q (q (q (q (w 0x135c36085e48063 0x10ec10a864703c6 0xd5c145800d1586 0x7242a7854b100a) (w 0x9a4347810b0666 0x71c05b80ad0cde 0xc41c0837b0a5e 0x6cc63c40ad8162)) (q (w 0xdec056800b035a 0x2c40e380b70062 0x22c2018c66f0a5e 0x163c46940ad86e2) (w 0x2a42058c0310b12 0x1b8c46a40b78876 0x2c4018858f0b16 0x5f425089388063))) (q (q (w 0x25a2058c42112d2 0x124009410b87ae 0x7dc4b440498bf2 0x71e5928c26835b) (w 0x72641380051051 0x110415e82230d95 0xfc436985710706 0x1a3c59682a5062a)) (q (w 0x199c0f280310a5e 0x31020f1c5db0d4e 0x88e00985db0d4e 0x5e6404817910dd) (w 0x88c0f28a87038d 0x11c42a4422985b6 0x9a61a28214848b 0x163c25581550382)))) (q (q (q (w 0x11c4161828b8d1e 0x12c01884d10cda 0xa960f2838306fe 0x21544b3842b0ab1) (w 0x291a154c9571336 0xaa460f8cfd15f2 0xaa412388f28553 0x8941688339036a)) (q (w 0x177c29185490a96 0x9741368507042a 0x110407b81550542 0x12e4157858b023e) (w 0x14bc34782a50cc2 0x11ec00981e50062 0x12c1c180ad0446 0x2fd207bc2db0452))) (q (q (w 0xabc2388327188e 0xc407b84d3099a 0xb6c114837f0706 0x88c26081c681ef) (w 0x1b52111c0f705b6 0x23446a42258b6a 0x231c01f88c4811b 0x88c046c08d11aa)) (q (w 0x3dc158837f0706 0x3dc15682db0452 0x88e336824481ef 0xe0c158837f0119) (w 0x177c2978223055a 0x55413482db0026 0x12c0f280ad0d1e 0x144b4408d85b6)))))) (q (q (q (q (q (w 0x1a3c112415592b2 0x2342b181e50096 0x78c0e3408d85b6 0xb6c02582b1015a) (w 0xb6c009808d0536 0xc443482c2811b 0xa2a046c08d01ee 0x267a07bc66d08e2)) (q (w 0xf8c136854b0382 0x14bc347828b0542 0x71a0f1cb710b1e 0x3dc22081e30cce) (w 0xe0c025808d055e 0xb6c00981e5015a 0x38407583c68097 0xd2420b83b6811b))) (q (q (w 0x18f4357899e81c3 0x22c42c9829881d7 0x31441e740f786e2 0x54012838483c7) (w 0x304a0f2c0110016 0x17414a42258cda 0xe2423c405d8526 0x91655b84508453)) (q (w 0x4242418af7051d 0xc7405642478856 0x9a614c80ac84bb 0x31a2056c3990159) (w 0x163c189426d8cbe 0x2c609180b08517 0x13a14cc66314f1 0x1a040ed404f8cda)))) (q (q (q (w 0xa6e25c83a883b7 0x1192150c59f0951 0x198c24342a5887a 0x436330810c8553) (w 0xb1a131c65904c5 0x196465942bd8c9e 0xb1e31b830a8587 0x14d2151c21f0545)) (q (w 0x6bc0d042cd8906 0xb4633e84328343 0x50a045c6790115 0x19ec01e41438cda) (w 0x91632e8244807b 0xc12082c10507c9 0x15dc18742d78a6e 0xc16068839a85eb))) (q (q (w 0xc2e4a4857f1319 0xc3e4c685771305 0x2412189c41f16c5 0xc662dd85b914fe) (w 0xc6e41c80d111e5 0xc763488005038d 0x333426f81f50541 0x235c27c831d0a06)) (q (w 0xc3a0fac6db000a 0x7d4002803f0db6 0xcce36d88d68543 0x17b419eca5f1555) (w 0x107c2b9833319be 0xd1436d8838868b 0x7d418e803f000a 0x1b6c42c43458542))))) (q (q (q (q (w 0x26f405d80cb02b2 0xc5415182d509b2 0xf9c11080eb197e 0x18345518d0f0a0e) (w 0x17b45b18aab0346 0x1433a80f70666 0xc7420f803f0ae6 0x3ae1a282a103ea)) (q (w 0x3de15184b302b1 0x18f455882390ad5 0x1b6c4c641598d0e 0x15fc36d89488347) (w 0x68c0758005007e 0x1b6c59741a3800a 0x119c28181a305fe 0xc7401f80eb000a))) (q (q (w 0x3ae10b853a807f 0x45e08b81190fc5 0x46632784970d25 0x31d20d1c0e31115) (w 0x141c4dd41f58b3a 0xa8601289608473 0x235a16ac02510b1 0x13ec669431d804a)) (q (w 0x10ac4fb8b368667 0x10ac23f8ace868b 0xd664da86a286af 0x136c1578483121a) (w 0x198c4ad828311ae 0xdc627f896b0cf2 0xd5c3ab8a390f05 0xae441c831b0ef2)))) (q (q (q (w 0x18c43168949183a 0x19844c1869113be 0x198c4ad842b0d2e 0x25ac33e828304be) (w 0x63c19985268637 0x120c42c89b510fa 0xc6c26184db0642 0x2634157890d0cfa)) (q (w 0x235c27f896b06e2 0xa0e331895b0506 0x4044b5850110f9 0x136c157890d0212) (w 0xd62141c28311ae 0x136c15a88f30906 0x243427f896b0cfa 0x21f218dc8d7055e))) (q (q (w 0xda428383218b82 0x25242cc848d131a 0xc6c4ad82a913fa 0x136c15a88f30cfe) (w 0xabc48684ff12d6 0x120c07f431b91ae 0x3f4164862a8667 0x1bd43758265014e)) (q (w 0x8c10e8bd10e5a 0x1ec42958cf916ca 0xc6c01f899c8047 0x29c3728978814f) (w 0xe1c5d440fd933a 0xa5e2f68296843b 0x1cca164c4db01f9 0x25e4547818701a2))))))) (q (q (q (q (q (q (w 0xb2446b80fd014e 0x29c15a811c814f 0x962053c0fd11ae 0x10bc0ec40fd8476) (w 0x766226844f085a 0x23c44f2866318c1 0x179a164c8e111be 0x34a2115c22b07ce)) (q (w 0xd8c66c435782ea 0x3da1acc79108de 0x183455183e70176 0x2b8c55e8cbf0c2a) (w 0x238431e852119c2 0xd742f6888309f2 0x1b8447289fd0356 0x22140e883590f0a))) (q (q (w 0x19f408486b3091a 0x239c329868111b2 0x12cc0ab40f7823a 0x2a8c1f388430546) (w 0xb3465f86150c1a 0x18f4291823119c2 0x17b427c8883158a 0x221418181ab06ba)) (q (w 0x238432a88d90d66 0x1b7c47785ab13fa 0x47433f86e111ca 0x2e0c1234231871a) (w 0x19f41c68231125a 0x16ac4fe88e111b2 0x1b8447286df11de 0x2472118c11d0cfe)))) (q (q (q (w 0x91c4d9836300a2 0x237c26183571706 0x16ac4fe88e10462 0x239446c867d0212) (w 0x23bc33f847d0dc2 0x119c091811d0dbe 0x1b7c08e42319176 0x26b455a8292859b)) (q (w 0xb221acc67d1362 0x20743488483091a 0xb2616688ef13da 0x23bc1b8c5ab140d) (w 0x3dc5764381859a 0x130c297886111be 0x16ac1ae81ab0a0e 0x238421582cd11de))) (q (q (w 0x27b440e88d90702 0x30a40fc8d0081ef 0x130c194841f123a 0x23bc2d58555125a) (w 0x7e61b18381059a 0x17b466c85211001 0xd8c0fc88e906ba 0x19fc16688ef0b56)) (q (w 0x118c2f9814083f3 0x1ffc12b84250c2a 0x16ac2bc88e70902 0x23ac01582cd11de) (w 0x3dc474871f0212 0x7e443f87970eb2 0xe04470842b0592 0xae46c89ed103a))))) (q (q (q (q (w 0x1cf4175824d0649 0x3045b9829304ca 0x4a41728b83074a 0x74c01583570fe6) (w 0x1c7c07b88e903aa 0x1e5c11887610eb2 0x42433e81f910fe 0x47446d88eb11b2)) (q (w 0x10ac16489ed103a 0xae157838111c2 0x3de0818ae116a9 0x238a015c02b1175) (w 0x7d2015c02b09fe 0xe9439e41418cc2 0x58c0348ba283eb 0xac21141f9801a))) (q (q (w 0x1984223402b823a 0x8c611b82fe823b 0x1b94479806711c9 0xae01588f10db6) (w 0x2d7a033c10308d5 0xafa0b9c05902e6 0x13e449087bf0a06 0x1b944b5895d0a82)) (q (w 0x11ec34881ad0db6 0x1efc6558b7a8593 0x127c058895d09f2 0x1a4423d82c91052) (w 0x32ac1f08aae8593 0xb364e684b70a4e 0x82a1abc503155d 0x56a105c6a70aee)))) (q (q (q (w 0xb74015821301a2 0x1b0c36482f50cd6 0xafc43685d502ea 0x140c41484f90a0e) (w 0x272c4af852b162e 0x1f6438f86ff0f72 0x252c32786930fc2 0x1a9c48b8963059a)) (q (w 0x2df20adc20b0ce6 0x9dc3e1842d1a5e 0x15c4438373036e 0xb7419f82630586) (w 0x1b0c364894b0cd6 0x2dec1e885d5176a 0x1a9c3598601122e 0x1e144af852b1272))) (q (q (w 0x56c28184f90f62 0x2ae43ec87b90fb6 0x257c32686930fbe 0x184a02bc20b0ce6) (w 0x56e2ea86c9043e 0x17b42818b7b0832 0x15c4b08cb909f2 0x7dc164889d1396)) (q (w 0x15c36d896a80af 0x15c372895c80af 0x2c42bf817280af 0x40433986911272) (w 0x2dec292815a82e7 0x32e427c85ed0a06 0x1bfc5a8415b913a 0x278c15687c111fa)))))) (q (q (q (q (q (w 0x19cc4e5895f06c6 0x15c0ad89610416 0x1b944ae86db12d6 0x1f6a0fbc691035a) (w 0x248419f811907d6 0x66c0fb8cf11272 0x213406b88c704ae 0xac2f485f51516)) (q (w 0x87c3358aef0a0e 0x1b0c162894b05ba 0x22742ea8bb50d92 0x272c4af864d0d4e) (w 0x56c4b0820b0ce6 0x257436d896b00ae 0x7de34881ad0dca 0x97c17387a704f9))) (q (q (w 0xd5a161c0d704ef 0x7de372895d03ee 0x1b944ae8d1f06ad 0x1a440d686db12d6) (w 0x31445bd42c98056 0xb3628186a709f2 0x24e44908a110231 0x56c4b0820b0ce6)) (q (w 0x257436d896b00ae 0xb2434881ad0dca 0x340446341199296 0x24e419f811885eb) (w 0x1b6c4b589cb12be 0x4664a58691035a 0x2a2c42680d705ea 0x2dec2ea86c905ba)))) (q (q (q (w 0xb34334894b09f2 0x1b6c4b5889d0a06 0x1a440d686e512ba 0xd82166c2c903ee) (w 0x337c2ea886503f2 0x13e44638d010b5a 0x1a4c15e847b1052 0x304408c8a370fb6)) (q (w 0x257c32682e701ae 0x258410586731396 0x1b6c4b5805702b6 0x1a440d686e512ba) (w 0x110c164825f03ee 0x21b424d89b48233 0x21340ca818f1052 0x56c4b086730232))) (q (q (w 0x1b6c4b586e512ba 0xb2402b8691035a 0x21b40b988068233 0x63c0cb8d251052) (w 0x296c60388c7032a 0x2f6447e81191296 0x9d416682050bea 0x56c4b081f70592)) (q (w 0x25744e5895f0c9a 0x6b436d86e512d6 0x15e348889d00ae 0x24e2072c0e516ed) (w 0x14345a44119804a 0x25ac053895a82b7 0x19842d1869a82e7 0x42433e846c831f))))) (q (q (q (q (w 0x13a43c189ad0856 0x5ca0d6c65d01a2 0x13fc4ba41f7853e 0x74c3ac802283f3) (w 0x8161bc83ac8047 0x82e33a867312c1 0x286a15ec03f1189 0x944ae42c9896e)) (q (w 0xbd615a88bc859b 0x21a4253802511f9 0xfc41638bde8703 0x1a0412d8a6b058f) (w 0xc7c444858b0cc2 0xc7a12dc2f50702 0x96c47f84b9095a 0x2b94486425b90d2))) (q (q (w 0x96e29781ab04b6 0x43437382af11a5 0x6ac5d84381855e 0xe0612d852f0702) (w 0x23221c1c505002d 0xe044348385895a 0xe6e18d89788733 0x12a1d2c3fb199d)) (q (w 0x3c0038763078a 0x47c11b8661074a 0x130c25c858b0a5e 0xe9600687628097) (w 0x33ec174842b0489 0x6d436f802b12ae 0x18cc19c83e30a96 0x1b3c32384410012)))) (q (q (q (w 0x15b414e84f9074a 0x232425c84c30096 0x19843408237023e 0x21a423d858b0a5e) (w 0xc41c0839b0732 0xc61cc88c704b6 0x21a401884c71191 0xc0c1cc82350702)) (q (w 0x1c4a018c25b055e 0x29ac47f404b83ba 0x160c06d411f855e 0x12b445688fb11fa) (w 0x11ec08f85150972 0x24240188901120a 0x1b7c1414245855e 0x91408f8c630cbe))) (q (q (w 0x47e2cc82af1212 0x2132122c41b0a4d 0x231a12dc84b000a 0xa76012828389fe) (w 0x234c08f86df0636 0x47c4694381823e 0x12c450143998dce 0x25e432f86911276)) (q (w 0xe041cc88c8874b 0x18f465f411f823e 0x2bc21c0c1ab0bda 0x230c5cf8bf10e36) (w 0xba406888c71196 0xc4196829f0636 0xaac015868113fa 0xabc08f8591021e))))))))) (q (q (q (q (q (q (q (q (w 0xa1614287ce8063 0x13fc08f810f0062 0x31d40e44031821e 0xc440d432d8cbe) (w 0x47a018c2af0562 0xc02142c10f050a 0x136418d817505d2 0x141c47e831f10c6)) (q (w 0x339c24c835d095a 0x27f447d802b0246 0x1a04087811f0b22 0xbd4018828511f2) (w 0xae445e42858062 0x1b840188285103e 0xc4012890c8063 0xa1428488fc850b))) (q (q (w 0xc7e0f6862e85eb 0x143423a856f00da 0xa1447e88bd0bda 0x1644018890d04da) (w 0x15ba036c2f5023e 0xabc0364285863e 0xbd444080a285eb 0x235c08f859100da)) (q (w 0x4644a4406d85ea 0xc6018806c8147 0x318a036c2b50055 0x1b7c18d41198cbe) (w 0xbd60ee84d6823f 0x198c21a84a708b5 0xac6688296863f 0xc401282b51762)))) (q (q (q (w 0x1c644d883998b32 0x14e41ed851e8753 0xe4c1c78391077e 0x3cc37c843106ca) (w 0x41c32d846d08d6 0xc243d88a8d0e92 0x1d5c4a489830a52 0x6ac2f682970ea6)) (q (w 0x2ec41cc819f0462 0x334370899502e6 0x16641468003017e 0xc4084867d08ce) (w 0x41e01281870912 0x42408383a91845 0x41e03684890062 0x136c136802516b9))) (q (q (w 0x1a9441386910dc2 0x27f441543658572 0x1a0415c882706ca 0xae441443658b32) (w 0x141c4e88814871f 0xad401582b90723 0x20d21c9c3650062 0xe4c15c847b06ba)) (q (w 0xe3e36f8a49071e 0xe3c1cd82b90391 0x2a621c7c3650886 0x110c1c782b90392) (w 0x12c54541c986ca 0x1a9c4fd86c708ea 0x20e2025c65f0b32 0x18c432f81ab120e))))) (q (q (q (q (w 0x1664370882b18ea 0x9c441043658392 0x5b42b542718d56 0x4620b6c1ef042a) (w 0x1b9c4154119895a 0x7241b288390232 0xa1462e41198b32 0x17b428684750a12)) (q (w 0x20e408c883504da 0xae40e4859906ca 0x206a0e4c8c90233 0xb415d43658232) (w 0xa34600809710d2 0x198c25c8c690062 0xa60148526805b 0x149c0988097053d))) (q (q (w 0x9b432f840b09fe 0x4c626386a710d2 0x724263835d11a5 0xe6c36f811906ca) (w 0x4641b281c90262 0x72620986148263 0x2c3a183c307064d 0x1b8409843658f1e)) (q (w 0x2a8c5a384e4871f 0x13040fb43939556 0xe3c08c88d683ef 0x4645f781308733) (w 0x7da098c39904da 0xe3c08c8131096a 0x2eaa08cc1191036 0x4245de41138226)))) (q (q (q (w 0x103464281348263 0x1e3c1d94135882a 0x340ce41f786fe 0x9b615a88c8833b) (w 0x235a1bfcced11ad 0x316c464838f8dba 0x164415a845f0512 0x8d41c742898cca)) (q (w 0xad4144843504da 0xa263328c630b22 0x199463488d3023e 0xad408c8123005a) (w 0x8ba016c02b0512 0x143c437411f8026 0xad45f788c8845f 0x5c08f42898056))) (q (q (w 0x9160cb8244823f 0x2f6a144c4ff0511 0xb44698289053e 0x1994634802b056a) (w 0x127449b402d8056 0x14bc1834289892a 0xc241c043078b16 0xac15a88c4871f)) (q (w 0x3f411580988733 0x11c5b1860d1546 0x31f41c385210a46 0x11e1fc85ed099a) (w 0x11c26183a30725 0x1d6414781d10ade 0x17b41c089a50f2e 0x48c1c782690606)))))) (q (q (q (q (q (w 0x119c359859108f6 0xc408c81090cfa 0xe6401582b5005a 0x2661c288c6808f) (w 0xac15a802d008e 0xe6c0128098808f 0xb401582b5008e 0x266136802a808f)) (q (w 0xb404c84ad118d 0xe6a07ec02b056a 0xe6407e8005013a 0x11e023802b056a) (w 0xb402384b90131 0x235c17e8c5a808f 0xad4023802b0dc2 0x4c0ce40998056))) (q (q (w 0xc720cec38301fb 0x9a646380470dc2 0x143c4658bc110bd 0x235c469810d071e) (w 0x13ac06586e10dce 0x9a42538841118a 0x61c016847b0062 0xad402381190132)) (q (w 0x129c051402d8056 0x12c44b34047897a 0x12c44a44099928a 0x129c49c426982e6) (w 0x12c44a5426d897a 0x2522136c26d126e 0x287a134c269097a 0x143423a8509050a)))) (q (q (q (w 0xa3e2f685910962 0x326415183a31079 0xa3c05186a713d6 0x2642c882970576) (w 0xc414686810dce 0x9d4012865f0d66 0x97401681190246 0x130c4ae40998aaa)) (q (w 0x28e01286b30146 0x26405184ad0749 0x6fa04cc6b30aaa 0xc142c1896705ea) (w 0xb744eb834304b6 0xcfc5f88599159e 0x12e44a5829f01a2 0x11ec32f868112ba))) (q (q (w 0x944af889d0132 0x1e1451b8119005a 0x6fe37389668147 0x231c2cc8c99052e) (w 0x213412181311542 0x227423d865f0062 0x2574353895f0cb6 0x46401680250972)) (q (w 0xaec1fc81ce84b7 0x8ec11f8591187a 0x17ec2728aef0b92 0x96c26483dd04f2) (w 0xc414686810972 0x227404c838d0cbe 0x48c0168275004a 0x27c20e7c6a70232))))) (q (q (q (q (w 0x1c6c283886d0262 0x133406885150146 0x11ec01881cf1296 0xb40128099071a) (w 0xd5a051c1190246 0x94098c9d90bb6 0xe3408c8123099a 0x2fd20e7c0a30132)) (q (w 0x8ee2c5852f18e2 0x2a1c0f58b4303cd 0xc414683fb0bfa 0x8720f3c02d04ea) (w 0x87629780070516 0x316c2ed82cf0091 0x197c340821513b2 0x1262c5852f140a))) (q (q (w 0x89621b86a90449 0x89411185db16f5 0x3c024820f04e6 0x8740e581eb0646) (w 0xa343408a0503ce 0x9d4012889d0062 0xe342c5852f005a 0x12e44ae8bfd0132)) (q (w 0x3e01281cf0146 0x9c419881e1118d 0xfec2fe8a87042a 0x12e44ae8bfd113a) (w 0x162c5658aad004a 0x3c19384570a5e 0x316a024c1cf0146 0x21740b641cb859e)))) (q (q (q (w 0x89411a81cb03de 0xc1c565804916f6 0x14bc2c581cf001e 0x197c340889d0146) (w 0x3e04c838d004a 0x11d42ee81ef150d 0x197c1e2823b01aa 0x3c2538099071a)) (q (w 0x9cc004858b0a5e 0xc4146802d04ea 0x1245ba811e8093 0x2762024c65f0c82) (w 0x12405b811f0bb6 0x3c297865f0d02 0xa1c163810c8093 0x47a024c0490147))) (q (q (w 0x9d461f85db0a12 0x162c297865f005a 0x142400740d58412 0xcc421e8270821b) (w 0x176c1838bf5038a 0x354200810d023e 0xa1c007865f0092 0x18ea024c2370146)) (q (w 0x26d411740a38d4e 0x1d343c58acf0c3e 0xc44b680a31356 0x124256809908f6) (w 0xb408c80d1001e 0x217c025883a81ab 0x1e2c0808c250a1e 0x26ac38d874d1846))))))) (q (q (q (q (q (q (w 0x974007847b17e2 0xb406a80d10aaa 0x26419f81190062 0x266353865f08aa) (w 0x21c44d581010315 0x1a9c363850f05ba 0xb406a809901a2 0x11ec32f81190062)) (q (w 0x231204cc00f0092 0x404121884b0096 0x25344a7865b172a 0x129c024825d0132) (w 0x155423d800f095a 0x3e08c8031005a 0xa3463185990575 0x9d408c81230062))) (q (q (w 0x3e007865f005a 0x126003836103ed 0x2ea4025c1f10ad9 0x21a450086630092) (w 0x165c3408031051a 0x2ec446881728093 0x341ae800f0a12 0x2eb41fb8049174e)) (q (w 0x21a4500866303b6 0x2ec446840498b2e 0x5cc04cc00f06ba 0xe44be40d5801e) (w 0x1c7c4e381270466 0xbbc17187970eb2 0x120c1cf846f15a2 0x19f408480d10856)))) (q (q (q (w 0x97c4ae8971129a 0xdec0b986e10073 0x2804331804906c6 0x464018802d0aaa) (w 0x18c45004049801e 0x7c440b40498092 0x18c433180d50302 0xaea024ca010092)) (q (w 0xb413a8031051a 0x12608c81230092 0x255c4b380d11065 0xc417486df06ba) (w 0x3c18d86570232 0x11dc3a240d5805a 0x122086c4831356 0x280206ac19f01aa))) (q (q (w 0x12c02141278cc6 0x49c5d38a010c62 0xdec43484f70226 0xc4146868101aa) (w 0x11b2021c0490b2e 0x42433e804308f6 0x25f2024c0310232 0x9fc64481b705c6)) (q (w 0x174119873107da 0x1e5c3ac86ff18ae 0xa3400185550092 0x10c134865704be) (w 0x19f4016838d001e 0x12e01881190212 0x6b402ec1071189 0x11ec08c85550072))))) (q (q (q (q (w 0x9a425884bd0986 0xb41c6800f0086 0xc644a940398062 0x104024804b0f22) (w 0xc4146867d0072 0x10c25e802d04ea 0x106370895c8073 0x10c13484b10986)) (q (w 0x2532024c38d001e 0xe4366404b80ba 0xb412f80490212 0x10c23d81190062) (w 0x124215804a8073 0x12f426181190072 0x130c02540398086 0x12e08c8043097a))) (q (q (w 0x25b429782e90219 0xc4340804b035a 0x130c23d85970232 0xe34007804304d2) (w 0xe60248039005a 0x235a021c10116c1 0x129c331800f0c22 0x1c7c02181248093)) (q (w 0x260c0688acf0f1a 0xc401680391292 0x2d82021c00f0232 0x10c30f804b936a) (w 0xe44a4849d030e 0xc408c802d001e 0x10e024800f12b6 0x3c02183031761)))) (q (q (q (w 0x129c04c40438dc2 0x17625688688093 0x2a2423a81d11879 0xd74567838f0c3e) (w 0x16644ba87530f16 0x1b7c24c8bf10e9a 0xc406889ab1192 0x25b401c893b0232)) (q (w 0x3c1cd802d05d2 0x264024894c8133 0x126007839b09fe 0x12429781ab11a1) (w 0x12402e800f0736 0x10945b140438086 0x231c4b3859904ae 0x1c7407c88070dbe))) (q (q (w 0x34424c89ab0e9a 0x24e408c80311296 0x25ac01682e90072 0x2bd2024c00f0086) (w 0x12433184b918d2 0x126007804312d6 0x257400786e112d5 0x3222021c0430092)) (q (w 0x47a024c1250e8e 0x1761228cab09f2 0x464021810711ad 0x3c36f80998736) (w 0x266007809881ab 0x3542c8859911a5 0xa3408382ba8203 0xc401682750246)))))) (q (q (q (q (q (w 0x5c2086c1190086 0x7b41428ac105f2 0x8c4086800f051a 0x30f42f6803908ce) (w 0x1d5c546846b06c6 0xb41c0830918ae 0x10c24680310212 0xa3415d81010232)) (q (w 0xc401682750246 0x1de454d400f8232 0x3c4ba89fd12ae 0x19f43408101021a) (w 0xc408c80430212 0x3e016809901aa 0x28408380d10065 0x1644174838f0576))) (q (q (w 0x26432b800f128a 0x9d401c804301aa 0xa3408c8123005a 0x7fa007c6810062) (w 0x30a41d08717009a 0x9246928c0b1866 0x1d7413d8325036a 0xc443a989b1146e)) (q (w 0x119c12f81751426 0x192417483b9083e 0xca44fd8bb90636 0x27f400789370986) (w 0x80433f82b50056 0x2f12016c2b50056 0x141c4b0886d0cf6 0x26ac3a289b109fe)))) (q (q (q (w 0xb412f800f05d2 0x24e2018c2b50056 0x197c4fd8c750986 0xc427f894a8067) (w 0x27f401680330636 0x13645d9402d8cfe 0x120c06d8aa50a0e 0xba427f88fd144e)) (q (w 0x27ec0688901121a 0x22b447d89050652 0x1454007802d11f2 0x19fc15a802b13fa) (w 0xcac239402d855e 0x1d5c4228a8d0d3e 0xf4406280d90ea6 0x31740888b351426))) (q (q (w 0x10ac28384f9102a 0xba429584ff1052 0x197441c882d1106 0x209c196867b031e) (w 0x207c4f488251062 0x1a44157802d105e 0x27f415c8515001e 0xb633f82b50056)) (q (w 0x804018c4ff1271 0x209449b82af11f2 0xad401589fd0572 0x80448340338cfe) (w 0xae401684ff15ea 0x27ec18d82b50056 0x255a01cc0330986 0x130c4fd8039183e))))) (q (q (q (q (w 0xcc33f89fd005a 0x24041d588fc8073 0x207c47d89051212 0x13fc15780391206) (w 0x27f401680330652 0xb633f800f0572 0x36c00286df1839 0x25144a085730886)) (q (w 0xce23385ab0b5e 0x2454014814f14b5 0x251428a86df0736 0x8e405040398972) (w 0xe442480c905ce 0x209415a802b0cb6 0x16ac01989370572 0xabc47c85a5127a))) (q (q (w 0x16bc018802d0b5e 0x5a4293402d805a 0x141c4e9885e8063 0x97c00788cd06d2) (w 0xce34889ef0eea 0x273c01cc10311d9 0x141cd865509e2 0x34400788cd0a2a)) (q (w 0x1c7c27982b68087 0x210401c846f0f2e 0xe3421586790086 0x11fc00788cd06d2) (w 0x2dfc3cb404381a2 0x11fc33c803908de 0x3c46683690856 0x344155802a8073)))) (q (q (q (w 0xc7a01cc81b0072 0x142408a409988e2 0x3562528a4e8143 0x248c2938411028d) (w 0x74c0ea81f481b3 0x12dc15e88d481b7 0xd3c0a141018986 0x164c1894107897e)) (q (w 0x3c6078802a821b 0x40c33c81751379 0x13fc28388c710be 0x1994462802b01a2) (w 0x3c4668c6102ee 0xaa089c81b0cfe 0x13fc33288c70086 0x44c461881b1772))) (q (q (w 0x10c40d41159192 0x1e4401183448087 0x42417b808b0f2e 0xac15588bd10fe) (w 0xda421586790086 0x3c46688cf117e 0x232c141833f1036 0x195408a85730b3a)) (q (w 0x230c40d88c5173e 0x27437088c90226 0x8e463802511ae 0x1d0c12785cb01d5) (w 0x1ebc19280ff1166 0xc441ac875d0e32 0x64c420837f10be 0x74c02c8ad7032e)))))))) (q (q (q (q (q (q (w 0x42417b808b065e 0x5a41b4848d117e 0x233429588d70ca6 0x65c56b4043801e) (w 0x40c1a0832f1082 0xaac015850710be 0x5a44658043117a 0x27f406c85730b3a)) (q (w 0x206c08988c30046 0x27436f800f119a 0x231c01288d70cfe 0x1d4394813a8047) (w 0x1fc43a98757049a 0x210450983110222 0x654465885f0ffa 0x167446181910332))) (q (q (w 0x22fc4fe817701b2 0x1a444f7867f119e 0x2102021c2b1117a 0x217c59a80d709ea) (w 0x231401988c30a0e 0x22f432b82e90086 0x1a4401182b113de 0x231c01288d7013a)) (q (w 0x138c09e81608047 0x86c04f86bf00fa 0x1c8417583250492 0x994028805301b6) (w 0x2bb419980fb0c46 0x5d44e9831101ee 0x1d8408486550cf2 0x1e5c395871f0eb2)))) (q (q (q (w 0x1e443c28bc3136e 0x23b4215836910fe 0x1ff44208425032e 0x1c7c3c284811786) (w 0x42443f87970f22 0x23341b488cf117e 0x231c462842b001e 0xcc01c88bc8067)) (q (w 0x131c46188c51036 0x8c23d81010972 0x231c01288d7013a 0xa7446b402389fe) (w 0x8e01188d50db6 0xce01186e51191 0xe62fa83970da9 0x1b9c46985d513b1))) (q (q (w 0xcc46a80231192 0x231c28680a08067 0x23245fb8033004a 0x9d413940238046) (w 0x10e13a80f48067 0xaa029c66b0055 0x19bc01540758ce2 0x276159802a80fb)) (q (w 0xaa050c2a70055 0x70c01540d985e6 0x3de17e802a81eb 0xaa07fc9d50055) (w 0x9d43194101837a 0x45613a8c068227 0x33f208cc27519dd 0xd4c015412784ea))))) (q (q (q (q (w 0x4f613a82d68277 0x2f8a057c275015d 0xe9c015414384ea 0x5861ff802a828f) (w 0xb02076c27501d9 0x9d4090416d84ea 0x5c6682802a8243 0x41a015c0e50055)) (q (w 0x15c4b440e584ea 0x25640078950820f 0x62e12f8c448303 0x174430b83df0a99) (w 0x197c120869a831f 0x60400289608323 0x67e16485ea8327 0x6ae1c6802d0045))) (q (q (w 0x195406b82f11665 0x6de6178376835b 0x38e61780e30785 0x29a075c21b01d5) (w 0x1e140dd40a7800a 0x2a220ddc65d146e 0x6f612f829502be 0xd2c2e8859f0a91)) (q (w 0x39c06f83c28387 0xe341368c6081bf 0x25aa073c94b0cc6 0x71616e82e90d92) (w 0x183a0e5c2b912d1 0x16a0e7caef043e 0x12fc1d78379011a 0xd3c23080ad00c2)))) (q (q (q (w 0x5b42ed81c680b7 0x167c02d80fd0202 0x19b403d83b70b46 0x10dc32184bf069e) (w 0x16e23080ad00c2 0x1ee07285a311a9 0x7045c283e10bc9 0x19b406382b9141e)) (q (w 0x16c21b8643069e 0x2cc46b407b80f6 0x118421b80ad026a 0x3f203dc07b00b6) (w 0x283c1d983e107e6 0x12fc1a7866d0b4e 0x2b403084370c86 0x8d202dc05b08c2))) (q (q (w 0x40402d807b086a 0xbc021404f809e 0x116c22e86430872 0x167c027834f0cda) (w 0x18c64a8012805f 0x10dc08983350386 0x116c3a881a30c86 0x167c1a7866d015a)) (q (w 0x103c102402f805e 0xcd40a340438026 0xd3c0178161015a 0x10c20b8044809f) (w 0x4ec32180fe8087 0xd3c021804e80b7 0x10e2cf802f00b6 0x10dc1a7802f028d)))))) (q (q (q (w 0x10dc07e402f8086 0x1b6c4bc40438872 0x129402dc2cd009f 0x18601784b70dca) (w 0x25da03dc1090091 0x12f403084b70dc2 0xc5436a408d805e 0x2ce0128968815b)) (q (w 0x1844b4808d0779 0xbe01784a5097a 0x322a01dc03b0df1 0x143404c40618ca2) (w 0x26606880f8811b 0x1022063c2171509 0x39606b8c110c52 0xc3207cc24d16e5))) (q (q (w 0x2a2a07ec44d07a6 0x105c2ea8a3d0072 0x32c0bf8a0881ff 0x29c278842b0906) (w 0x406004811a8197 0x44e401800f19a9 0x8a208dc4f71005 0x41a003c0070202)) (q (w 0x4f2080c06d004a 0xa452d8507029e 0x9040c885ab012e 0x25a400784b90053) (w 0xa34080838d004a 0x12f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1491011),(2,16979255381),(3,334876068736615116461166612403047525187717),(6,119860593524869),(7,2040039),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(17,168),(18,2072663),(19,1008916275814670423),(20,344407132210877308039324870768340063559733),(21,9298118361792853803060),(22,136904298537032),(23,132506520821961),(24,123709555343393),(25,837769598262722613),(28,9224480054870099493039),(29,15089756444153048276996),(30,886458763716739102561779728391),(31,123703179010133),(32,123159664631894),(33,117112150016204),(34,8560262142083443753095),(35,1121515618522071112),(36,2535519096039289704697708442468372),(37,5111699571818167896371313961771033),(39,138553498476640),(41,16980549684),(42,17614360255194815450199046304487841801),(43,14362288214),(45,123159664599136),(46,8855450584054737641617),(48,11363739314100409442324),(51,12617969311017995591705),(54,16711491636),(58,16443416628),(61,2535519104199723463555937063870484),(62,16443547700),(63,47522050948155554692703369871835144196),(64,3481957),(66,131955623206996),(68,131402243891334),(69,257522661258232982507327111193),(70,1121522215928127701),(73,13909241396177664401433),(75,5132014198391760269810084757446711),(76,84628054382827119168397329),(78,11342651444),(80,12282306612),(81,16980582461),(82,4353679316419067682835),(83,8322211925),(85,85772108308513),(86,9224480053217274986658),(87,41543364945224170678500901443360702517),(88,1117010368754556953),(89,139104865665144),(90,59485224696296771090072243376925253698),(91,76473634987712128990503090),(92,7748474768760792842387),(94,113945058924322584747499545),(97,123708884222115),(99,93091568025197764837515309),(101,4280036485001132613657),(106,7933059331129169125523),(108,103916399468596),(109,17614360242809067532637432951517421589),(110,207993875794555023565875363844),(111,7563894739682481840262),(112,72846340893926240267346056),(113,534854479835249140576971563142),(114,6896781912779218191032925485965341),(115,9187564033878786752596),(117,107598678058756990325628973),(118,4949442797771027097356962188263477),(120,117108525670452),(121,39549238965584192134316546891953938440),(122,125905424130100),(123,139100905775156),(124,178283314741101992069832949764),(125,84628054382804577703632915),(126,3791507819277113487246985052933505225939165204),(127,626473226819011897911103733917),(128,139102583595060),(130,2393579375478051402244477753171975),(133,136355549724792),(134,1085494518890438832),(135,136904230830134),(137,981897982155620454),(138,103915594154037),(139,8265109703064537825376),(140,8264825944947502260245),(141,9150598488687422046328),(142,136905372770520),(143,131956026753228),(144,702645114753835061),(147,702645110458195989),(152,9335174023513430999126),(160,1121528813736173783),(161,860291444220592181),(168,1139543212245557417),(170,1139547059529613432),(172,75868876875959185482023074),(173,136353871921272),(177,1085487370991116421),(179,609138438975003871660595593416),(184,138548733771828),(185,138552828133500),(187,1121531563320451273),(188,1008893187614048289),(190,900803496478711895),(192,116556286443604),(197,93091568137790504435097629),(199,8892375604549393973412),(200,76473745614134475029651656),(201,9335088446873300566118),(206,4990076945549834728880645088960690),(207,9150598487587574415480),(208,574474001627545014367587459225),(209,1098997070629675155),(210,954875284611965093),(211,9335137996365679403184),(212,548888),(213,16711950537),(214,309511307094147432856978448413),(217,1099005867796832419),(219,614083549339026091572433305720),(220,881448370804924729788666847237),(221,126033911292098154500366356),(222,93696104699462275607814171),(223,131955757424726),(226,1062967165575471157),(227,16913465584),(228,8892402627796559855761),(229,963863239258472534),(230,84628386424209449414762518),(231,626472017708711348790462226594),(235,32039153918684608174850087),(236,56494542842844045061542538519756570630),(241,76473782561672964936941731),(242,16979878009),(244,16107962489),(249,136905304703000),(252,131955824656480),(253,1335320),(254,117658012811350),(256,391859900516835353),(257,1769972931565568044),(261,126458199482487),(264,139102651064483),(265,933442456770242052457163513888),(266,102266259734690),(271,105016045478050),(272,86871082541081),(275,8486529217774857560160),(277,138554371768461),(279,123159731503134),(286,16980295843),(291,292180146544188141653834645529),(296,10330793722806488186900),(305,107598382910852910686052425),(309,9150598489237043282040),(311,217903743264651543786459176980),(315,287220829493792815807532867604),(320,19275672069133640936976286897315938316),(324,954873078675611673),(332,1121531562716471497),(333,1121520016569286852),(336,139103657705574),(338,9076770979995400216723),(340,1121531561441304745),(351,9335034403677772824780),(353,287227781075519026906328727581),(354,16980566252),(356,1013427027905683604),(358,139103255052384),(360,36876517584271886373928979),(362,85770229178396),(364,13429788193594314162220),(365,131951194325124),(367,8892393620598513016977),(370,10330573015638421454853),(379,31435871735624142365597703),(381,1117009262330716185),(383,8892371100950370828488),(384,217903743264651543786056499220),(389,9298194951023394496617),(391,9298194966416557285481),(395,1008889885388103765),(399,136903627808964),(400,623969536944895331282190786613),(405,262474421489161483201370275844),(407,31133049917325893372657672),(408,887298196832829572),(411,124804368744580),(413,9150287705672744869909),(414,76171219038349435975893189),(416,31133049917337438513209366),(419,70125999545369695016329352),(428,124824837894019089818902550),(429,954875284611965060),(431,1026937276696404100),(432,1026937276964839556),(434,609136625549358438073316745351),(437,14647097636781151133702),(438,108202919607636518232317959),(440,1121528813467639977),(441,59489605733910268203474826212166672452),(442,8043748802220925706402),(451,963883583378350214),(452,1035941177416278150),(453,1035945575865442438),(456,557118960106585296486642655256),(461,138555176222816),(463,26297272838395678129823769),(472,1013427027301343385),(476,123709285892126),(477,462822570843592982172689955343823975129170),(478,136347764326487),(481,923326993851793540),(483,932334193106534532),(485,36574286156389825233756180),(486,986377388634980484),(491,136355548954711),(500,7895909108658213396501),(501,126034796735813693095714845),(502,14499438108649850052614),(510,9002979499002228318356),(528,1117002664724062233),(531,1139547611097391305),(549,874020730163312012124980944925),(553,19275672131039408277628379748389519372),(568,1031444175731146949),(576,10330573038178409824273),(585,1008923978503233625),(593,1139534415213011140),(601,860284847150874779),(613,11437512780696078508057),(615,9335137981519453503645),(618,136349710483510),(619,74357830281905344559308966),(620,819741999438700567),(621,138555176222744),(623,1085493418036633764),(631,1393954483208468545276599381456186535232176150),(664,15436906723),(678,1062977070777794724),(680,118761551593493),(681,16644964449),(695,1071984270166769830),(707,1022440824767094985),(710,9150485859658302169097),(736,3247018808627060711455),(737,136354542321694),(739,13208413752811003355174),(742,1648379043718479918),(757,136354543009912),(767,9335160518762198188206),(770,2535563671855448907461402672087084),(789,126035018231867610875183154),(791,1085498367650930864),(794,118207701319704),(827,136353804632183),(849,138553565610014),(868,16980476092),(885,1751936540138848260),(888,1787965337157812228),(891,1823994134176776196),(895,3547445),(907,126458200121478),(910,3514649),(911,3547417),(913,2793757),(914,3514653),(915,3547421),(916,3514655),(917,3547423),(924,14942340130748496445506),(925,1783483730447679532),(940,3547447),(941,1121528812796551337),(944,3547457),(946,1139536614839418976),(951,3449161),(952,2941257),(955,614086268278057261861064745013),(957,1026900988382969956),(958,900800198816596040),(959,954843394345042004),(960,9335137994716478775460),(962,3416405),(963,12581116358017210253344),(965,3514709),(970,136350113136736),(975,1134987379439861884),(982,963850593599782998),(984,3416421),(988,3383655),(990,3481959),(991,1013428677173125280),(997,819735405523927094),(1001,124826092412252981700476978),(1002,1035908187637710950),(1003,684627416702812184),(1009,1008886589873487968),(1011,9335137989218249908424),(1015,3121473),(1016,3209981195945246973981),(1017,26297272838392927807021076),(1025,1117012568181407864),(1041,1396163716932059167),(1058,1032478869355378396349382189109),(1075,711649014467035166),(1089,9298244508218461790415),(1091,126033763704625420093005844),(1105,1117003217701371920),(1111,123314344747336099095494722),(1113,14942159953224739758086),(1120,8892402627798036652237),(1134,15101165703),(1146,9335137996365948010660),(1159,1139543211305722015),(1160,138553766912117),(1169,1085491219751608480),(1172,93998484012079937745469490),(1173,1085495067505451184),(1176,1116972980930379896),(1209,1387164214124453908),(1225,2352977417766858420721667205677076),(1235,26599578080260235085398024),(1237,11363577188362450542617),(1238,3383639),(1240,3383607),(1242,35666558688424741988196377),(1248,1117016410699587639),(1253,16980517093),(1260,16980582636),(1265,108203214782563847118823494),(1267,977347095474798616),(1277,139104932921560),(1278,1121531562716569813),(1283,136904768757973),(1289,1396163716932083743),(1293,972894631259349140),(1294,1085491219751575712),(1295,981897982156275784),(1296,139104396026044),(1299,126456051982423),(1300,7933005284632488460420),(1301,5132068673496845808522334888960210),(1303,1139529467276443796),(1306,8560262140434176327816),(1307,3416373),(1310,139104395829436),(1313,123158725107784),(1319,7969952819276588228755),(1321,554652148336720707110497067033),(1323,1819512527802261548),(1326,123155570950240),(1330,138552692973652),(1335,1121512861085368344),(1336,7822320290747717984280),(1338,136899398647832),(1342,86871619936289),(1346,11363716799950899028004),(1349,1139514621251829917),(1355,11363757346091440709657),(1356,138548666441752),(1358,1121531562716602584),(1361,1085498367650955437),(1363,136904768676053),(1372,3514697),(1373,9335137996364337193136),(1385,19275996696640531701773554442528407620),(1388,13208332683068834390054),(1396,2352987321590326626475598363672596),(1397,136354877857879),(1398,1396163716931960863),(1405,1121531562716471449),(1409,72846340934460285912645768),(1410,8855401035659521876039),(1414,1387155418165714973),(1417,72846082459336082153635976),(1418,137455128600766),(1420,72846304040972138493051015),(1427,9335137972723360481437),(1429,1008892084880678937),(1431,9298185943824139755625),(1434,35062058772539289297477652),(1435,103366958002694580072947734),(1437,37480832969660160073408558),(1442,102762974748767778006278212),(1445,19275672138467954986321925487148081172),(1448,11363739317949035880468),(1449,124808865546388),(1450,10330573045875393896456),(1451,1387164214124494893),(1452,39382618891470494255621747568169001028),(1457,1085495069048963248),(1463,108312969494662),(1465,21763099804354644795244548),(1469,981902380337037398),(1474,9150670547930928717944),(1475,72845344589573134576918664),(1476,1008926177124515936),(1477,9335137999664684048585),(1481,26598397344524330000916488),(1484,9297978721614351212598),(1496,16913399905),(1498,139104395894989),(1500,136905574121688),(1506,11437512780695877181465),(1507,1067478469435760772),(1509,1396172513025081391),(1511,139105000005837),(1513,9076883578784056942790),(1514,51177630844841242047513453179290402822),(1519,139105000104165),(1532,9076770979996407218326),(1535,307042983687519092713074475045),(1541,8892393620598513279152),(1542,102762421323925919114010644),(1543,102762421346446116274118676),(1544,1387155418031472669),(1554,12544222866020157857817),(1556,586853704731496090487578239174),(1559,972894630990553221),(1561,591805464962424588981524570308),(1566,1085495069048881318),(1577,86871083065377),(1579,11437373172956055117849),(1581,16980582588),(1594,1121530463204942039),(1597,1085494517279801510),(1604,11363757332347545362452),(1607,1139528917520589001),(1609,1139528917520195737),(1614,13872496543862660726837),(1628,139104396042430),(1632,136904768659657),(1633,1121530463808823497),(1638,1135026966690889852),(1644,1085494517078237350),(1653,76171219011327288455856332),(1660,107598678058758090038738980),(1678,139104597450957),(1680,123707272380446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d4083c50710d9 0x19ec0e5894b1052 0x940aa800f0326 0x9402b8101012e) (w 0x125c0e58828812f 0x1b2002c0050932 0xa344b4800f0052 0x144a5847b071a)) (q (w 0xa60128057012e 0x45436340978046 0x8a080c6a70bfe 0x28401141158b42) (w 0x4d60ef80228143 0xea09dc57904c5 0x761ce8395003a 0xee12f80c900c1))) (q (q (w 0x23f209ecb9911f5 0x51e47f88fb007e 0x24e2035c06b0045 0x53e2ce85a9012e) (w 0x1c7404c82df100d 0x140e289ab0e9a 0x173c0a8894b00da 0x53c011802d0052)) (q (w 0x1634881fd1052 0x23f4014c2af0045 0x1b40114005800a 0x2f14288886c8133) (w 0x258433d87451362 0x8c15788fd001e 0x53e34881fd1052 0x1a545ef80e70321)))) (q (q (q (w 0x8c22185ab0c6e 0x17dc1fa861481cf 0x94c05780438086 0x16ac0078531041e) (w 0x2f1c2ea806d055e 0x1b0c01180e70552 0x10dc0ce40af8cbe 0xb3c13e8647029e)) (q (w 0x2274545821507d2 0x23f412f869103fa 0x3c29880e7055e 0x8c036895f0cb6) (w 0x1b0c2eb85d50d8e 0x10c32341618cbe 0x94c05780090066 0x1b0c2ea8161041e))) (q (q (w 0x16ac073800f0a62 0x8c03682af0cbe 0x8c0a880a30d4e 0x53c2858b7a8013) (w 0x26d44d585d510da 0x19ec03689d904be 0x258401182af11fa 0x244a58495001e)) (q (w 0x257434881fd1052 0x2572002c0a3000a 0x259c1c6802d0dce 0x25a004c023000a) (w 0x23f4373895d0262 0x8c0028967055e 0x8a002c0091272 0x16b401140098b2a))))) (q (q (q (q (w 0x10e2d280228067 0x8a036c0f50045 0xae401140a383ba 0x39e36c87e2815f) (w 0x8a07aca2b0d85 0x14345c441318b5e 0x19dc0078960829f 0x30ba0a8c28d0cf6)) (q (w 0x12dc0d14161896e 0x21bc0ba882a82db 0x2cac415417f94fa 0x314c0bc40ab8156) (w 0x1fdc0c3880882f3 0x6140c4882a8323 0x21ec0ba8836830b 0x1424286811e8313))) (q (q (w 0x1b6c01488b4823f 0x13fc3d680250f3e 0xdc445a41938662 0x15e41b480930d26) (w 0x19f40118cd90faa 0x7ec24681930f96 0x194c1e08387035e 0xd243be80250f3e)) (q (w 0xd543bd84ff0f5a 0x8a049c2db0662 0x140c061419383fe 0xd6a049c0930662) (w 0x167433081b30356 0x1dfc01f88b505b6 0xcc427f87ad0126 0x96404a83b48187)))) (q (q (q (w 0xb430b838b0a4e 0x130c2d483c107c6 0xd7c1b0838d083e 0xfc45a800f0186) (w 0x13fc3d680930efe 0xcc4106820705b6 0x2764370879e805b 0xd841f1802d0fc6)) (q (w 0x25637289308127 0x24e01687e30126 0xcc445c87ad0422 0x30e01687e30db2) (w 0x24c011875b05b5 0xcc43d680c3116a 0x6762d580228187 0x1e7a0d1c1fb0661))) (q (q (w 0xb43f180250db2 0x330c44a41b38186 0x7fc12b801900b2 0x68c0d78b6f00a2) (w 0xb6c2d580930cc6 0xcc40d988b50046 0x1f2c084832e8033 0x19fc0bb82af0efa)) (q (w 0xb6c04981a30186 0x22d400787d50046 0x61c00c83310366 0x660d1802d0fc6) (w 0x1e7c01686e10fc5 0x2dbc00c859d11ea 0x8a049c2db066e 0xcdc16d88b90f02)))))) (q (q (q (q (q (w 0x1b64198801916de 0x24c498802d0fc6 0xb60f2879e8033 0x2dc353850d03c5) (w 0xb445a865f0d06 0x1e7c0d8833705b6 0x1e7a016c79f047a 0x6745534093804a)) (q (w 0x1f8c16d8095016f 0x1eb43cf80190946 0x1b943f140938126 0x109c49880c389fe) (w 0xf3415f82db143e 0x1e7c01683c70786 0x13fc15f41a38126 0xb41e383c3079a))) (q (q (w 0x1e7c37287e30126 0x6bc0578802835f 0xb41e383c3079a 0x26d428788668363) (w 0x8c15787cb0cf6 0x6bc40181130367 0xf0c3cf83cd057e 0x68c24c802d078e)) (q (w 0x6c43eb80930efe 0x19f40a841138132 0x68e012800482a3 0x29c2016c0150059) (w 0x6140c841af8512 0x64625b87be830b 0x2b20c5c65d0315 0x19741f540ad8d16)))) (q (q (q (w 0x70632e844a8363 0x1720e1c67d048d 0x6b4053405d832e 0x41633d8104835b) (w 0x13ba07ac66901e9 0x19542bc842b08fe 0x8a0e2c33f014e 0x95c01141cb84aa)) (q (w 0x76e129802283a3 0x8a037c06f0045 0x194011407180e2 0x17e02f802280cb) (w 0x8a031c0630045 0x1a401141dd855a 0x8e04e802280d3 0x1f8a04ec1130129))) (q (q (w 0xafc04e811389fe 0xb41e183c7079a 0x1b84049c0930f3e 0x77e36d8930813b) (w 0x24a0f0c68717a5 0x2bc49841e38db6 0x6cc3eb41e583c6 0x24c400787d503ca)) (q (w 0x125408940c38186 0x30e0f287d70186 0xb6c06180b70efd 0x219a04ac113012a) (w 0x67434d40c38a0e 0xb6c331829b0c72 0x6604981df0032 0x6425c81e31261))))) (q (q (q (q (w 0x6404e87e28033 0x120c4da80c28033 0x1eb400787d50cf2 0x1dfc37087e3012a) (w 0x24c0f287d70032 0x27401487ca813b 0x24c01f80e6813b 0x643bf80950f5a)) (q (w 0x6404e89308033 0x78c49880990033 0x7440cb8b128127 0x242c5938552812b) (w 0x22d416e80f71356 0x1e1c612409d8dfe 0x139c0a683d507b2 0x21ea061c49505ba))) (q (q (w 0x39e22181550a1e 0xb7403b808f0649 0x86419240778036 0x39c0af80c300ee) (w 0x6c05486eb0e12 0xdc275814d0296 0x215c19d812b024a 0x1d8438f8727013a)) (q (w 0x1de24a82dd0246 0x6c140862908a5 0x6e32e801f0042 0x7e0e581db0429) (w 0xed2010c2e91911 0x46a047c0710066 0x13fc4bb409d89fa 0x17441aa854c8153)))) (q (q (q (w 0x39e01288388187 0x2e244ba80331469 0x28a403185090dae 0x143461788a10fc6) (w 0x128449d848f12ba 0x11ec24d849f129a 0x24ec247895d01aa 0x35624d894d0942)) (q (w 0x2e2406a8c8f12f1 0x257449d850d0a12 0x126c24784a1129a 0x3de284814e81ab) (w 0x11ec0748a1b00b6 0x2e2074c0d51056 0x7c30b40b9828a 0x45c049843d0172))) (q (q (w 0xedc06f834d07c6 0x228451a841706fa 0xa92038c03300e2 0x2284049850906ea) (w 0x58c04740b98d12 0x228405c850906ea 0x3a424981e900e2 0x2e623d80d51056)) (q (w 0x1424047840f1711 0x11ec03880b906fa 0x3a424980d51056 0x324c027407183d2) (w 0x125c4a6882b12ba 0x35403880271276 0x23e0ce8bb880e3 0x8ba05cc07114b9))))))) (q (q (q (q (q (q (w 0x2a5c3a289b10996 0x23fc33d8aa7129a 0x27ec4bc80290132 0x3c4b7847b0262) (w 0x2e4415807112ee 0x1b7c047897481ab 0x2f1a047c9770cc6 0x2764077845b0a8a)) (q (w 0x23c1cd89fb145e 0x12644a68663086a 0x2e441580d51276 0x2e6038897708f6) (w 0x35633f81310531 0x20ac2468cc11275 0x2e44ae8317129a 0x24ec098807112ee))) (q (q (w 0x2e44ae882b091a 0x25dc057807112ee 0x2ed45c4407180e2 0x1b6c4bc81e90a1a) (w 0x37e33f8afa8173 0x944bc86db14b9 0x21bc28780e992ba 0x16c28480b881df)) (q (w 0x25dc09880de80b7 0x1f9c4bc405b80b6 0x11ec36d81e90172 0x16c52e802712ba) (w 0x25e40198aba804f 0x3dc12486db03d2 0x23fc49d831104ee 0x35c52e81dd092e)))) (q (q (q (w 0x213c077816f0cba 0x8c013894d00e2 0x16c2498a5c80b7 0x14245c44027804e) (w 0x143c00380ec80b7 0x10d43448bf90a1a 0xe22003c00f0cc6 0x53c1e0845f0242)) (q (w 0x3c2848663086a 0x2e401480068173 0x24ec25089770132 0x9c415807108f6) (w 0x1c0988aa6800f 0x2e436d89768173 0x25e464780f68173 0x1a6a003c0070172))) (q (q (w 0x2e6331867f0262 0x123c24689771276 0x20ac23d800712ba 0x2644bb4007804e) (w 0x20ac003894d0936 0x2f1411740df804e 0x97c33d87451362 0x213c01488ff161a)) (q (w 0x2534007896f1056 0xc5c4bb895d01be 0x20ac003894d0936 0x25e2003c071004e) (w 0x73c36440278346 0x17b42848b890baa 0x1c628686871142 0x1b6c4bc82cd03d2))))) (q (q (q (q (w 0x1d9402740df8ae6 0x37c4b7857b044e 0x10d433483fc809f 0x14e0298d1c81bf) (w 0x16a038c00900e1 0x213c28688a1099e 0xb6409d893a81db 0xe41b587c5082e)) (q (w 0x253416e8a8b16a2 0xf445da85d5147a 0xf45ab85091712 0x213c07688ff04be) (w 0x1a9c30088a11236 0x1bfc3ac86890a1a 0x1ee43ed87b10fc2 0x194433986930fb2))) (q (q (w 0x1c44b7852b000e 0x37a01ec979059a 0x2d444a6882b0176 0xb9c1668b0d0076) (w 0x14345da805a8077 0x5e410981d681bf 0x7442e389e30a1e 0x105c5c586170bd2)) (q (w 0x1f643dc86730baa 0x25cc49d805b0066 0x304406b833f04c2 0xf4173803b0362) (w 0x2534286897112da 0x1f6c3f086ff01be 0x1c44b786730d26 0x1c3288979059a)))) (q (q (q (w 0x213c2fa8a8a8077 0x28840728115039e 0x1bfc3c2803b0b9e 0x194434987e10fb6) (w 0x19cc34480071142 0x37c4a6807112de 0x16a01dc979059a 0xb34286803b00a6)) (q (w 0x13c0f486db12f2 0x2c008802c8077 0x33e41b98bfe805b 0xc2a01ec52b0276) (w 0x135a027c30f005e 0xea02dc0090146 0x13fc02b403b8dca 0x24a038c03b004a))) (q (q (w 0x360068013002e 0x692009c4ff0075 0x7c2a488f5034e 0x28845ef82d30c7a) (w 0x199c2e786b3005a 0x2d6430a4017822a 0x76c2b785290c1e 0x2405185f100b6)) (q (w 0x28e0ea81d880b7 0x1c400986db02e5 0x11c4214845a81bf 0x19b428184f908d2) (w 0xda406f803b0976 0x32743ec89ad131a 0x1b6c0b880570916 0x39603880130416)))))) (q (q (q (q (q (w 0xb5419c855100c1 0x248c05a819506e6 0x3334314843107a2 0x14ac28184f908d2) (w 0x1ee455c80e51306 0x1f643ef86ff135a 0x122c1b48c9d0fc2 0x26344a4830b02e2)) (q (w 0x1b8c34881c70db6 0x4c105805700e2 0x6a406f803b0976 0x208c35140618246) (w 0x186c23787970eb2 0x42405e86930c3a 0x15c1b4820b0076 0x1c436d898d0026))) (q (q (w 0x1f6464e80a0816b 0x141c43e8067135a 0x39c1b480b5121a 0x1b6c4c689490616) (w 0x5f410580710076 0x186009805700c2 0x20e4097803301c1 0xb240c880bb0796)) (q (w 0x140c27c887d199a 0x15c36d804f0a0e 0x244401d84b70026 0x1a440e38061005e) (w 0x20e2009c07101be 0x116c05d84bb0796 0xcf4318864316a6 0x15c34385ed02ce)))) (q (q (q (w 0x2cbc488850710fa 0x106406f84ff05fe 0x13e436d8503199a 0x1a440e3803b0026) (w 0x71c009800900e2 0x2162027c0710d22 0x38c0b4802b04ee 0x6441b289110176)) (q (w 0x12dc01782c90b0e 0x140c4868173199a 0x2c54056830909fe 0x434551824902b2) (w 0xb4027841f0b26 0x17b401d84f90db6 0x4c3438691038e 0x1624460401380e2))) (q (q (w 0x2d8c55181588057 0x1044006402d8bda 0x140c27c800c8077 0x112400e404f8322) (w 0x2d1401e401d818a 0x14242ea800c80af 0x19e043800c80c3 0x63c00684111255)) (q (w 0x24a038c11500da 0x2e00a800b0022 0x143428480ff0019 0x32008c6890d4e) (w 0x143426780158a12 0x2b6074882a810f 0x5205ac6e111fd 0x1f4a00ac50d00a6))))) (q (q (q (q (w 0x32029c267085e 0xac00640bd8a16 0x62015c5ed09f2 0x17c0328153027e) (w 0x660e88b8700f2 0x27a02fc1351879 0x1960c68b8700ce 0x2e1c03284130019)) (q (w 0x26d40f9406583a2 0x262433d850f10f2 0xa44844067801e 0x145c373806700f3) (w 0x1844ec409f8aa6 0x63403240618a1a 0x1eec040803c80cb 0x9f4443874b0eda))) (q (q (w 0xdb201ec33f0cba 0x1734000801d0ee2 0x138445787390f9a 0xb2c59d400189ce) (w 0x1cac315832502ca 0x2b4c3b9876d0ec2 0x41b38083072a 0xc44407803d088a)) (q (w 0x21ec20e867b0a56 0x16c48780391316 0x28f416e8a8b045a 0x251c12f833f0baa) (w 0x142448589811006 0x21c4e5850d0022 0x264449786890d4e 0x145c28d851900c2)))) (q (q (q (w 0x1974359809f0c02 0x600584e709c2 0x2a2c0e785f11315 0x762ea8a3d0af2) (w 0x14244c08803128e 0x1a244e5850d0022 0x200a01ec00b0ae6 0x14342848981003a)) (q (w 0x2c2b986891396 0x154c01e8000803b 0x145c3738066807b 0x23e42be890280b7) (w 0xa4007805b1212 0x16e000803d00c2 0x15cc02d84b113f5 0x56a000c001007a))) (q (q (w 0x44ac803d976a 0x19e030805b8aa6 0x255c08f83e3063d 0x16c03386e713b2) (w 0xf42a940018002 0x442b84eb12b2 0x4042f0814280b7 0x3c4ec8c5b023e)) (q (w 0x4030865f0d06 0x1b844ce400180b6 0x2ec2033c00100b7 0x19ec02540818002) (w 0x3c4c68029027a 0x136c05b895b092a 0x403380810dc2 0x4600580108003)))))))) (q (q (q (q (q (q (q (w 0x3d43538bcf023d 0x12e25384350d4e 0x6745538c751299 0x13fc4a640678cbe) (w 0x4033804b0103 0x129c047839a8097 0x4025808109fe 0x19e33d89b48097)) (q (w 0x143c040c86f021e 0x19ec24c89b48107 0x20d443c8909128a 0x25bc0038082811f) (w 0x4025882b001e 0x2a2025c4ff015e 0x272000c04b0002 0x65425785270832))) (q (q (w 0x27e12482c28097 0x2672062c55312ed 0x303a06fc6e1007a 0x3444c080770f1a) (w 0x200c4ac89cb147a 0x2674286803d0a12 0x61c49780010dc2 0x31441b894712ee)) (q (w 0x3f4391814c80ef 0x2dcc28f84070122 0x6c287887b01f6 0x1c6c0e6812b006e) (w 0x256432e81c10376 0x324370899d007a 0x24bc4c8800105ce 0x267200dc38d030e)))) (q (q (q (w 0x215c008c6e10022 0x20dc06280770036 0x37c2a9401b92ee 0x20dc00d82fb006f) (w 0x2a2a00dc4ff12ee 0x2c10f40778016 0x38600584b28123 0x7a043c00b010d)) (q (w 0x2c016401f8016 0xb627f80c48017 0x10143c580a30521 0x6ec28f874d0ea6) (w 0x19ec12f81c10316 0xc4424880d70cba 0x60c4c8850f10f6 0x2564000894705ce))) (q (q (w 0x262c0548857006e 0x18ba051c01b09aa 0x56c184865d013e 0xf42f68cb912b2) (w 0x25dc0c180a3005a 0x13544bb805b10ae 0x28c016801b0012 0x1cc127403d89fe)) (q (w 0x80c39d87410de2 0x4dc0ea83250432 0xb9c0de83110272 0x53412f8bcb0cf6) (w 0x26c4392875f0296 0x2c343a2874d146e 0x401b895901ae 0xb43008991125e))))) (q (q (q (q (w 0x135442b818305ce 0x262c00d850f10f6 0x2e140d0403792ee 0x78463d85090c86) (w 0xb401b859306f6 0xde27f801b007a 0x1ec43dc876f00ad 0x1e8c3d087a50f0a)) (q (w 0x1dc01c84030a3e 0xf4451e85d5067e 0x272c401867b1302 0x21c284890b003a) (w 0x24bc4ce86a70a1a 0x7637086890c02 0x7201cc0df12b1 0x5ec01c865d0922))) (q (q (w 0xdc000850f10f6 0x25dc06289471316 0x25dc0088036803b 0x4627f801d018a) (w 0x6e01b804b0035 0x56c51e80910c5d 0x2402d85ed1972 0x4600880c512ee)) (q (w 0x46008801b0059 0x2624146850f011d 0x1b9c0428079001e 0x7600884a70037) (w 0x2532016c067045d 0x11ec007896f0106 0x7425684a71056 0x10c54e401d8022)))) (q (q (q (w 0x1a9c21a80f4806f 0x1a0c01b801b0073 0xda00dc01d0022 0x6c5d8403d8d06) (w 0x142404680388037 0x253408c8c0c8073 0xb44a64043800e 0x25bc47f882b000e)) (q (w 0x3c01c802909fe 0x7600d801d0022 0x6c00e86df0735 0x6e00d81f90022) (w 0x6e00d80af0021 0x1b7c00ecbb10735 0xe60378346805b 0x12c409889fb0059))) (q (q (w 0x25d2016c0110036 0x13fc4fd802d1762 0x4400d84b10262 0xb605a890c8037) (w 0x21f2025c6e11319 0x299402bc6e100ce 0x184016804b0a1e 0x6bc28a800f0052)) (q (w 0x19e008801b016e 0x253408e847b0105 0x2dc007814112de 0x1bfc54b810e80e7) (w 0x25b449d80430f1a 0x1841cd84ff129a 0x40338073016e 0x2a62000c0110036)))))) (q (q (q (q (q (w 0x44000863500c2 0x125402b40018036 0xa4016404394ca 0x3c28a804b0086) (w 0x143c2d48aa7084e 0xb6008801b0002 0x25bc00380811299 0x16a4553800f005a)) (q (w 0x6c00084ff0a1e 0x2a64415402d8022 0x421384ff005a 0x44057801b0022) (w 0x461de89688003 0xbc4180401b8002 0x10e000810a805b 0xb2025c0010165))) (q (q (w 0xb608180c902d6 0x4202bc04b00b5 0x4600089770dc2 0x170a02dc6e10779) (w 0x25a442b802d805a 0x4441b80010162 0x141c00840618036 0x2402f890a80cf)) (q (w 0xda44d8898b1426 0x2d544d3871906c6 0x19c43d81890206 0x2c44a3804312d2) (w 0x17aa02fc8370002 0x7440308197170e 0x4402f80510b1a 0x25a2008c043106e)))) (q (q (q (w 0x215c41b8001005a 0x12c4ce805712ee 0xe60198038805b 0x141c2f5819b0692) (w 0x11ec2418959009e 0x25a402b8977005a 0x4441b80430002 0x21ec0c4826e805b)) (q (w 0x20dc00089690a0e 0x15c4bb801b05d2 0x6dc01980448037 0x25642f583490592) (w 0x107c00d847b0906 0x44b4805712ee 0xb40088043106e 0x15c0cf89768037))) (q (q (w 0x6c05d80d112b2 0x17aa008c8370022 0x203a00dc52707be 0x4cc0cc802d80fe) (w 0x25dc0088991125e 0x1ca4088831100ae 0x8406980bb0eae 0x1d4c51b8a85042e)) (q (w 0x944ce86571426 0x25a448587f105ce 0x1ac016404b8002 0xc440088991125e) (w 0x34c3ab87290222 0x28dc54282170042 0x267432b8a130ea6 0x21ec3f882e7004a))))) (q (q (q (q (w 0x44b4890b00ce 0x17e0968010805b 0x12c02f892304d5 0x10c033887b005a) (w 0x4402b89770976 0x65400d83b0805b 0x4425d802d10ae 0x256200dc05712ee)) (q (w 0x15c4bb801b0eee 0xb64a3800112d2 0x6b442b81951439 0x21ec188801b12b2) (w 0x10c01684c500ce 0x4400089691216 0x440ee805712ee 0x6e00081a28023))) (q (q (w 0x4241a0402d8022 0x12e0168bb08087 0x43c007804312dd 0x2b449d895d109e) (w 0x15e02580110002 0x5ca02fc001037d 0x44000802501aa 0x15e370805f00ae)) (q (w 0x1b7c0088001004d 0xe6a013c05712ea 0x4401385150036 0x15e01480108037) (w 0xe6a02fc1fd1051 0x1b7c00d40618346 0x251402189088037 0x400d898912ce)))) (q (q (q (w 0x10e02b8011001e 0x428a80610021 0x20d4057801080af 0x440d580430036) (w 0x6c42a4027804e 0x144b5401b804e 0x44016801c800b 0x1a40318092803b)) (q (w 0x10e36f801c804f 0x12e021804b12e9 0xcba030c4b90171 0x174110880d00b2) (w 0x262425c81090a0e 0x2bc41a8945001e 0x10c000896700f2 0x184008801b0096))) (q (q (w 0x1e200dc0110096 0x3c4c48b05073e 0x259c00d895705d2 0x44021801d0002) (w 0x7cc02580110356 0x10200dc0110086 0x6c0ce867f13fa 0x44000894b000a)) (q (w 0x26c42658106803b 0x23f40a88a970e8a 0x4400280410052 0x2632002c01d0002) (w 0x4400780010542 0x40d1890c803b 0x19440840418022 0x142c4d3805100b2))))))) (q (q (q (q (q (q (w 0x61c19083690212 0x6c016839b10b2 0x4400e834106d2 0x2ee200ec0050212) (w 0x6c0ce8663008e 0x68c4ad402d8022 0x44000801d005a 0x142c1288064803b)) (q (w 0x2ac0bf81850e3a 0x48c010807b0e9a 0x93a010c2e90212 0x12045ea8ad903a6) (w 0x1c643a287bd064a 0x315c1ac87550eba 0x4141b4810914ae 0x194404402d84be))) (q (q (w 0x142c4d3805100b2 0x9ec10b83248087 0x1d4c4d88a370eba 0x10c4378bc50622) (w 0xfb437b8741005a 0x42412f8601020a 0x213c4b880bf019a 0x722021c3690192)) (q (w 0x74400c800d0be6 0x5a40bf81850a16 0x1b844b7884f0086 0x48c01080bb0192) (w 0x289c001801b033a 0x195c008800f000a 0x5dc521401985d2 0x4400d80190cfe)))) (q (q (q (w 0x64532894c8033 0x1a00cc01d0d66 0x6402040078912 0x23fc3708005000e) (w 0x6600280070032 0x173c00b82c513f9 0x6c0ce8001012e 0x281a00bc38d0022)) (q (w 0x4400d801d833a 0x1d1406383248043 0xee2020c3590eba 0x1d0401680410622) (w 0x33405f83ed0dee 0x97c30081050092 0x254c17486570212 0x5d41dc402d86d2))) (q (q (w 0xe6c0108951005a 0x3c001801b002e 0x1400c85150022 0xb602b8018802f) (w 0x1060c9804d0e2d 0x6d40288249076a 0x1d745428b55064a 0x1d5c4d88a370e3a)) (q (w 0x21ac5e283110ea6 0x289c0ce80010a0e 0x195c002825f001e 0x107c00884c305d2) (w 0x5c0168021126e 0x107c018801b0032 0x5c01089370986 0x5e00c80110036))))) (q (q (q (q (w 0x6c0ce86631771 0x10e00b847b0022 0x30a461983a10081 0x6d41248c0b0c2a) (w 0x28dc3ae8a85064a 0x2f1418887531362 0x408e850710d6 0x440078a27033a)) (q (w 0xba432b847b04be 0x10c49b841f005a 0x640028017091a 0x24dc20f80310036) (w 0x5c23d848d0086 0x5e00c80050036 0x6400b802111f5 0x294a00bc0110052))) (q (q (w 0x6600280a705d2 0x197428384d91325 0x29c174848301a2 0x8600280170032) (w 0x80401081751a41 0xa400b80050032 0x2bc53a40058022 0x3c057882e802f)) (q (w 0x205428880bc8033 0x1402f8bb50b82 0x5c54c801b0002 0x4400c8369015e) (w 0x5e000800500be 0x5c00cc0af104d 0x209a00bc011000a 0x6740578bb90cc6)))) (q (q (q (w 0x5c4f3801b0022 0x740564017800a 0x6c0008005002e 0x1400880190022) (w 0x17c37080a6802f 0x6600b8001000a 0x6405680af0721 0x1402f80170022)) (q (w 0x140578a750002 0x6744fe40178022 0x121423f80ad104e 0x4433f800100be) (w 0x66002801b002e 0xa644138507062d 0x17c008867f0b52 0x6441280170002))) (q (q (w 0xe2a00ec01b000a 0x1cec614836b006a 0x1fdc124824b1816 0x1a840b48197064a) (w 0x21143ae852716ae 0x1d4c4d88127146e 0x20545098311166a 0x20c40d4825f003a)) (q (w 0x20b4295865b0cf2 0xba4215800f105e 0xc5c441841f1072 0x17c33f8299104e) (w 0x16a44fd811d0002 0x11ec0028019104a 0x29d400d8011002e 0x440578011000a)))))) (q (q (q (q (q (w 0x106401d40018026 0x2c641a88092800b 0x12dc01980271606 0x744527819a801f) (w 0x3c441800d009e 0x13e4283810d096e 0xaa006c02f0066 0x4011400f8a06)) (q (w 0x5e00080a08023 0x267400cc4a70079 0x544cc401b8026 0x6c37380010032) (w 0x4c00c80a90026 0x66009899d0166 0x6400dc0010131 0x7600988368033))) (q (q (w 0x4c4bb86e10031 0x454061809c8043 0x25a4010806d1332 0x62011c0010026) (w 0x17aa00cc0230dbe 0x8408a806d0186 0x119c08580010026 0x404c80130032)) (q (w 0x267400a89688033 0x644ac86e1014e 0x1b9c00980011332 0x29ba010c0010132) (w 0x2562011c0010032 0x6401180278026 0xa600080f08047 0x1f2015c00100e9)))) (q (q (q (w 0x406c402d8002 0xc600080dc805f 0x1c201ac00100d9 0x400a403b8002) (w 0x5600989768003 0x20ac0168c750039 0x7600881150042 0x20a401f801b106d)) (q (w 0x84008882b003a 0x4441a401d8046 0x6c4bb401d803a 0x13fc011c0210026) (w 0x21ec0c48b92805b 0x1814574403d8246 0x1060e9865501b6 0x1d7409480f90649))) (q (q (w 0x26c406780c10e3a 0xa4c5a580db0eae 0x188c35c86b70d42 0x10e0ea83110caa) (w 0xd400d84df0bd5 0x74427c803a806b 0x1e5c38f8481101e 0x10ac007898b166e)) (q (w 0x25a44a380b10212 0x6401a801b12b2 0x8c00e802d0026 0x1a0c2568036801f) (w 0x3c01180131332 0xfc00d8998803b 0x3c4ab801d12ce 0x242a007c0190046))))) (q (q (q (q (w 0x23fc48481410026 0x242a00ec00f0042 0x6400e81470036 0x20da007c021001e) (w 0xdbc3f940118022 0x10ac05380db0082 0x3a00ec4830212 0x13fc4b4400f8dbe)) (q (w 0x8601080150026 0x64013800f014d 0x3e00b801b0042 0x260200cc0eb049d) (w 0x6c00840218026 0x8600780208023 0x52008c0130021 0x42a9801589fe))) (q (q (w 0x94009899d12d2 0x1b84000c013133a 0x4c4b480150047 0x224115809a802b) (w 0xe40e8833d0c2e 0x107c019819b00de 0x1acc0e3402d801e 0x24c16488dc806b)) (q (w 0xac0b0816d0052 0x17ac1a480448053 0x107c019804f005a 0xa63598029006a) (w 0x1c24180270a0e 0x44091800108f6 0xa2003c0150026 0x48c3708977096e)))) (q (q (q (w 0xa437087948053 0xa600980110002 0xf40e182d100a9 0xae188815d1322) (w 0x1ec42ab81b90655 0x1d743af835900a6 0xb6295824d064a 0x7413289291045)) (q (w 0x1aec015802d006b 0x1af427186b709da 0x10ac08486530a56 0x2bac4c8831102ea) (w 0x1e141dd402b8aaa 0x70c3a9805106c6 0x5742158aed007a 0xbac00e402d8622))) (q (q (w 0x1fbc192401d85c2 0x194c2e5824d0d7e 0xb4021801d006a 0x424329852b0056) (w 0xc440ba842b071a 0xcc0118977083e 0x1c014802707ae 0x2bac4c8890b0022)) (q (w 0xc01080010aaa 0x302a003c0150026 0x228c0e880950456 0xf5c0198007101e) (w 0x9c06588570d66 0x194c48580150052 0x25dc00880210002 0x170c00780130046))))))))) (q (q (q (q (w 0x1e009802312ee 0x760a480a50061 0x22cc19287430031 0x1b7c00e885705da) (w 0x1ebc1728481024a 0xc441ac875d0e32 0x194c295800302ea 0xbdc2aa8aeb0002)) (q (w 0x22c0e98109038a 0x54008842106d2 0x8400389470af2 0x1e52000c0131216) (w 0x4c000887b00b6 0x33aa000c017002a 0x17b427c80050c5e 0x3ca001c00f0012))) (q (q (w 0x21ec0c4858d0622 0x17b4283842103a2 0xf5c00680030012 0x242c0088123004a) (w 0x25dc00a80011316 0x55a003c0130046 0x16340708b030a46 0x3cc36a802f00a2)) (q (w 0x2c00f81d10456 0x2a8c306833d0312 0x13e400280031382 0xf5c00485ed0a0e) (w 0x48c065848310ae 0x6040aa86590022 0x119c0118977000e 0x242c4c58687002a)))) (q (w 0x3c00080131302 0x1b002e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1053 21),(R u101 Z2000 101),Z2859⟩,⟨⟨Z308,(R Z3982 u20 20),Z308,Z308⟩,Z1313,Z2226,(R u121 Z3027 121)⟩,⟨⟨Z518,Z4057,Z518,Z518⟩,(R Z1547 u96 96),(R u111 Z2415 111),Z3341⟩,⟨⟨Z790,Z4145,Z790,Z790⟩,Z1808,Z2658,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2055,(R u57 Z2922 57)⟩,⟨⟨Z405,Z4000,Z405,Z405⟩,(R u92 Z1372 92),Z2243,(R u57 Z3112 57)⟩,⟨⟨Z564,Z4088,Z564,Z564⟩,(R u32 Z1609 32),(R u111 Z2466 111),Z3445⟩,⟨(R Z828 u96 96),Z1848,Z2686,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3943 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2112,(R u121 Z2941 121)⟩,⟨⟨Z463,(R Z4021 u20 20),Z463,Z463⟩,(R (R u92 Z1445 92) u96 96),Z2265,Z3193⟩,⟨⟨Z647,Z4108,Z647,Z647⟩,Z1727,Z2568,Z3546⟩,⟨Z922,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3792⟩⟩,⟨⟨⟨Z176,Z3964,Z176,Z176⟩,(R u57 Z1242 57),Z2167,(R u121 Z2974 121)⟩,⟨⟨Z489,Z4039,Z489,Z489⟩,(R u32 Z1504 32),Z2330,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z745,Z4126,Z745,Z745⟩,Z1763,Z2623,Z3619⟩,⟨Z972,(R u101 Z1934 101),Z2799,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),Z2024,Z2897⟩,⟨⟨(R Z352 u69 69),Z3986,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1326 92),Z2230,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z522,Z4061,Z522,Z522⟩,Z1553,(R u127 (R u111 Z2420 111) 127),Z3372⟩,⟨⟨(R u32 Z797 32),Z4150,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1814,Z2674,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z417 1),Z4004,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1423 92),Z2253,(R u121 Z3137 121)⟩,⟨⟨(R Z590 u28 28),Z4092,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3465⟩,⟨(R u21 (R u1 Z847 1) 21),Z1860,Z2690,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2135,Z2946⟩,⟨⟨Z471,(R Z4025 u20 20),Z471,Z471⟩,(R u21 Z1462 21),Z2269,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,Z1749,Z2588,Z3566⟩,⟨Z929,(R u101 Z1895 101),Z2770,Z3820⟩⟩,⟨⟨⟨Z183,Z3969,Z183,Z183⟩,(R u121 Z1265 121),(R Z2191 u47 47),(R u121 Z2978 121)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,(R u32 Z1513 32),Z2341,(R u64 (R Z3285 u63 63) 64)⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,Z1773,Z2641,Z3651⟩,⟨Z1016,(R Z1957 u110 110),Z2806,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),Z2045,Z2908⟩,⟨⟨Z366,Z3992,Z366,Z366⟩,(R Z1363 u28 28),Z2234,Z3052⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,(R u32 Z1559 32),(R u127 (R u111 Z2428 111) 127),Z3403⟩,⟨⟨Z810,Z4156,Z810,Z810⟩,Z1825,Z2678,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3934,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z441 65),Z4010,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1430 92),Z2257,(R u121 Z3150 121)⟩,⟨⟨(R u92 Z603 92),Z4098,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u101 (R u65 Z1692 65) 101),Z2537,Z3500⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,Z2696,Z3776⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,Z1214,Z2141,(R u57 Z2950 57)⟩,⟨⟨Z475,(R Z4029 u20 20),Z475,Z475⟩,(R u85 Z1481 85),Z2273,(R u127 Z3252 127)⟩,⟨⟨Z714,Z4117,Z714,Z714⟩,Z1753,Z2592,Z3572⟩,⟨Z936,Z1905,Z2791,Z3830⟩⟩,⟨⟨⟨Z187,Z3973,Z187,Z187⟩,(R u121 Z1280 121),(R Z2195 u47 47),(R u121 Z2982 121)⟩,⟨⟨Z504,Z4047,Z504,Z504⟩,Z1519,Z2348,Z3321⟩,⟨⟨Z781,Z4135,Z781,Z781⟩,Z1785,Z2646,Z3658⟩,⟨(R u92 Z1023 92),(R u37 Z1971 37),Z2839,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1079 21),Z2051,(R u57 Z2914 57)⟩,⟨⟨Z401,Z3996,Z401,Z401⟩,Z1367,Z2238,(R u92 Z3094 92)⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,(R u127 Z1597 127),(R u64 Z2449 64),Z3432⟩,⟨⟨Z821,Z4162,Z821,Z821⟩,Z1842,Z2682,Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1156 85),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,(R u92 Z1440 92),Z2261,(R u64 Z3162 64)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,Z1712,Z2562,Z3519⟩,⟨Z902,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3784⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R Z1229 u96 96),Z2152,(R u57 Z2954 57)⟩,⟨⟨Z479,Z4034,Z479,Z479⟩,(R u85 Z1490 85),(R u37 Z2285 37),(R u64 Z3276 64)⟩,⟨⟨(R Z722 u110 110),Z4121,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1758,Z2615,Z3579⟩,⟨(R Z959 u20 20),(R u37 Z1912 37),Z2795,Z3858⟩⟩,⟨⟨⟨Z288,Z3977,Z288,Z288⟩,(R Z1309 u28 28),Z2220,(R u57 Z3013 57)⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,Z1543,(R u127 (R u111 Z2411 111) 127),Z3327⟩,⟨⟨(R u32 Z785 32),Z4139,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1798,Z2650,Z3665⟩,⟨(R u92 Z1032 92),(R u111 (R u101 Z1995 101) 111),(R u127 Z2849 127),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3905,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z2862⟩,⟨⟨Z309,Z3983,Z309,Z309⟩,(R Z1314 u28 28),Z2227,(R u121 Z3028 121)⟩,⟨⟨Z519,Z4058,Z519,Z519⟩,(R Z1548 u96 96),(R u127 (R u111 Z2416 111) 127),Z3351⟩,⟨⟨(R u32 Z793 32),Z4146,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1811,Z2659,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),Z2056,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z4001,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1373 92),Z2250,(R u57 Z3124 57)⟩,⟨⟨Z565,Z4089,Z565,Z565⟩,(R u64 (R u32 Z1610 32) 64),(R u111 Z2468 111),Z3454⟩,⟨Z830,Z1849,Z2687,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),Z2117,(R u121 Z2942 121)⟩,⟨⟨Z466,(R Z4022 u20 20),Z466,Z466⟩,(R (R u92 Z1446 92) u96 96),Z2266,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z648,Z4109,Z648,Z648⟩,Z1729,Z2573,Z3550⟩,⟨Z924,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3810⟩⟩,⟨⟨⟨Z177,Z3965,Z177,Z177⟩,(R u57 Z1245 57),(R Z2168 u110 110),(R u121 Z2975 121)⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,Z1507,Z2335,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R Z747 u47 47),Z4127,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1765,Z2626,Z3620⟩,⟨Z980,(R u101 Z1937 101),Z2802,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),Z2034,Z2898⟩,⟨⟨Z359,Z3989,Z359,Z359⟩,Z1339,Z2231,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z525,Z4062,Z525,Z525⟩,(R u32 Z1554 32),(R u127 (R u111 Z2424 111) 127),Z3380⟩,⟨⟨Z804,Z4151,Z804,Z804⟩,Z1817,Z2675,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3931,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R u57 Z2929 57)⟩,⟨⟨Z429,Z4006,Z429,Z429⟩,(R u92 Z1424 92),Z2254,(R u121 Z3138 121)⟩,⟨⟨(R Z591 u28 28),Z4095,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3467⟩,⟨(R u21 (R u1 Z849 1) 21),Z1862,Z2691,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1190 32),Z2138,(R u57 Z2947 57)⟩,⟨⟨Z472,(R Z4026 u20 20),Z472,Z472⟩,(R u21 Z1467 21),Z2270,(R Z3209 u110 110)⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,Z1750,Z2589,Z3568⟩,⟨Z930,(R u101 Z1896 101),Z2771,Z3823⟩⟩,⟨⟨⟨Z184,Z3970,Z184,Z184⟩,(R u121 Z1268 121),(R Z2192 u47 47),(R u121 Z2979 121)⟩,⟨⟨Z500,Z4044,Z500,Z500⟩,(R u32 Z1515 32),Z2342,Z3317⟩,⟨⟨Z778,Z4131,Z778,Z778⟩,Z1774,Z2642,Z3652⟩,⟨(R u92 Z1017 92),Z1958,(R Z2830 u63 63),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),Z2047,(R Z2909 u128 128)⟩,⟨⟨Z378,Z3993,Z378,Z378⟩,(R Z1364 u28 28),Z2235,(R Z3076 u28 28)⟩,⟨⟨Z532,Z4081,Z532,Z532⟩,(R u32 Z1561 32),(R u111 Z2430 111),Z3412⟩,⟨⟨Z812,Z4157,Z812,Z812⟩,Z1828,Z2679,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z447 65),Z4011,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1434 92),Z2258,Z3158⟩,⟨⟨Z613,Z4099,Z613,Z613⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3501⟩,⟨(R u85 (R u65 Z875 65) 85),Z1868,Z2699,Z3780⟩⟩,⟨⟨⟨Z150,Z3954,Z150,Z150⟩,Z1215,Z2142,(R u57 Z2951 57)⟩,⟨⟨Z476,(R Z4030 u20 20),Z476,Z476⟩,(R u85 Z1482 85),Z2274,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R Z719 u110 110),Z4118,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1754,Z2593,Z3574⟩,⟨Z954,(R u37 Z1906 37),Z2792,Z3833⟩⟩,⟨⟨⟨Z258,Z3974,Z258,Z258⟩,Z1282,(R Z2196 u47 47),(R u57 Z3001 57)⟩,⟨⟨Z505,Z4048,Z505,Z505⟩,Z1532,Z2349,Z3322⟩,⟨⟨Z782,Z4136,Z782,Z782⟩,Z1788,Z2647,Z3660⟩,⟨(R u92 Z1024 92),(R u101 Z1985 101),(R u127 Z2840 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3922 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1080 21),Z2052,(R u57 Z2917 57)⟩,⟨⟨Z402,Z3997,Z402,Z402⟩,(R u92 Z1368 92),Z2239,(R Z3099 u128 128)⟩,⟨⟨Z559,Z4085,Z559,Z559⟩,(R u127 Z1598 127),(R u64 Z2451 64),Z3433⟩,⟨⟨(R Z824 u96 96),Z4163,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1843,Z2683,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3940,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z459,(R Z4017 u20 20),Z459,Z459⟩,(R (R u92 Z1441 92) u96 96),Z2262,(R u64 Z3172 64)⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,Z1723,Z2563,Z3521⟩,⟨Z903,(R u37 Z1874 37),(R u37 (R u21 Z2720 21) 37),Z3786⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3961,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1230 u96 96),(R Z2164 u110 110),(R u57 Z2955 57)⟩,⟨⟨Z480,Z4036,Z480,Z480⟩,Z1496,(R u111 (R u101 Z2313 101) 111),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R Z723 u110 110),Z4122,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1760,Z2616,Z3613⟩,⟨Z968,(R u37 Z1913 37),Z2796,Z3859⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3978,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1310 u28 28),Z2223,(R u57 Z3014 57)⟩,⟨⟨Z513,Z4054,Z513,Z513⟩,Z1544,(R u111 Z2412 111),Z3328⟩,⟨⟨(R u32 Z787 32),Z4141,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1799,Z2652,Z3668⟩,⟨(R u92 Z1033 92),(R u101 Z1996 101),(R u127 Z2850 127),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),Z2016,(R u64 Z2868 64)⟩,⟨⟨(R Z323 u5 5),Z3984,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 Z1317 92),Z2228,(R u121 Z3029 121)⟩,⟨⟨Z520,Z4059,Z520,Z520⟩,(R Z1549 u96 96),(R u111 Z2417 111),Z3352⟩,⟨⟨(R u32 Z794 32),Z4148,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1812,Z2661,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),Z2057,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z411 1),Z4002,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1393,Z2251,(R Z3129 u63 63)⟩,⟨⟨(R Z588 u28 28),Z4090,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u32 (R Z1627 u28 28) 32),(R u111 Z2470 111),Z3456⟩,⟨(R u21 (R u1 Z836 1) 21),Z1855,Z2688,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2124,(R u121 Z2943 121)⟩,⟨⟨Z469,(R Z4023 u20 20),Z469,Z469⟩,Z1447,Z2267,(R Z3206 u128 128)⟩,⟨⟨Z650,Z4110,Z650,Z650⟩,Z1732,Z2579,Z3563⟩,⟨Z925,(R u101 Z1891 101),Z2753,Z3813⟩⟩,⟨⟨⟨Z179,Z3967,Z179,Z179⟩,(R u57 Z1248 57),(R Z2169 u110 110),(R u121 Z2976 121)⟩,⟨⟨Z495,Z4041,Z495,Z495⟩,(R u32 Z1511 32),Z2336,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R Z748 u47 47),Z4128,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1770,Z2630,Z3632⟩,⟨Z982,(R u101 Z1938 101),Z2803,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),Z2042,(R Z2906 u128 128)⟩,⟨⟨Z360,Z3990,Z360,Z360⟩,Z1341,Z2232,(R u121 Z3039 121)⟩,⟨⟨Z528,Z4063,Z528,Z528⟩,(R u32 Z1556 32),(R u127 (R u111 Z2425 111) 127),Z3385⟩,⟨⟨Z805,Z4152,Z805,Z805⟩,Z1818,Z2676,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u57 Z2070 57),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1428 92),Z2255,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u92 Z597 92),Z4096,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u37 (R u1 Z1677 1) 37),Z2511,Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),Z1865,Z2692,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1196 32),Z2139,(R u57 Z2948 57)⟩,⟨⟨Z473,(R Z4027 u20 20),Z473,Z473⟩,(R u85 Z1475 85),Z2271,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z697,Z4115,Z697,Z697⟩,Z1751,Z2590,Z3569⟩,⟨Z932,(R u101 Z1898 101),Z2777,Z3824⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u121 Z1274 121),(R Z2193 u47 47),(R u121 Z2980 121)⟩,⟨⟨Z501,Z4045,Z501,Z501⟩,(R u32 Z1516 32),Z2346,Z3318⟩,⟨⟨Z779,Z4133,Z779,Z779⟩,Z1775,Z2644,Z3653⟩,⟨(R u92 Z1020 92),(R u37 Z1959 37),(R u127 Z2837 127),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2048,(R Z2910 u128 128)⟩,⟨⟨Z396,Z3994,Z396,Z396⟩,(R Z1365 u28 28),Z2236,(R u92 Z3088 92)⟩,⟨⟨Z533,Z4082,Z533,Z533⟩,(R u127 Z1592 127),Z2435,Z3417⟩,⟨⟨Z816,Z4158,Z816,Z816⟩,Z1839,Z2680,Z3722⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u21 Z1142 21),(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z449 65),Z4012,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1435 92),Z2259,(R u64 Z3160 64)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,(R u101 (R u65 Z1703 65) 101),Z2551,Z3505⟩,⟨Z883,Z1869,(R u37 (R u21 Z2710 21) 37),Z3782⟩⟩,⟨⟨⟨Z152,Z3957,Z152,Z152⟩,Z1221,Z2143,(R u57 Z2952 57)⟩,⟨⟨Z477,(R Z4031 u20 20),Z477,Z477⟩,(R u85 Z1487 85),Z2276,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R Z720 u110 110),Z4119,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1755,Z2594,Z3577⟩,⟨Z956,(R u37 Z1909 37),Z2793,Z3835⟩⟩,⟨⟨⟨Z262,Z3975,Z262,Z262⟩,Z1288,(R u111 Z2201 111),(R u57 Z3002 57)⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,Z1533,Z2353,Z3323⟩,⟨⟨(R u32 Z783 32),Z4137,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1796,Z2648,Z3661⟩,⟨(R u92 Z1026 92),(R u111 (R u101 Z1986 101) 111),(R u127 Z2841 127),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z2053,(R u57 Z2918 57)⟩,⟨⟨Z403,Z3998,Z403,Z403⟩,(R u92 Z1369 92),Z2241,Z3105⟩,⟨⟨Z560,Z4086,Z560,Z560⟩,(R u127 Z1599 127),(R u64 Z2454 64),Z3437⟩,⟨⟨(R Z826 u96 96),Z4165,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1844,Z2684,Z3749⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z460,(R Z4018 u20 20),Z460,Z460⟩,(R (R u92 Z1442 92) u96 96),Z2263,(R u64 Z3174 64)⟩,⟨⟨(R Z643 u5 5),Z4106,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1724,Z2565,Z3524⟩,⟨(R Z904 u20 20),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3789⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3962,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1235,(R Z2165 u110 110),(R u57 Z2956 57)⟩,⟨⟨Z484,Z4037,Z484,Z484⟩,Z1500,(R u111 (R u101 Z2317 101) 111),(R u64 Z3278 64)⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1761,Z2618,Z3614⟩,⟨Z969,Z1931,Z2797,Z3861⟩⟩,⟨⟨⟨Z300,Z3979,Z300,Z300⟩,(R Z1311 u28 28),Z2224,(R u57 Z3015 57)⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,Z1545,(R u111 Z2413 111),Z3337⟩,⟨⟨Z788,Z4143,Z788,Z788⟩,Z1800,Z2653,Z3670⟩,⟨(R u92 Z1035 92),(R u111 (R u101 Z1998 101) 111),Z2851,(R Z3900 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),Z2020,Z2886⟩,⟨⟨Z335,Z3985,Z335,Z335⟩,(R u92 Z1325 92),Z2229,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z521,Z4060,Z521,Z521⟩,(R Z1552 u96 96),(R u127 (R u111 Z2418 111) 127),Z3353⟩,⟨⟨(R u32 Z796 32),Z4149,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1813,Z2664,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3929,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),Z2059,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),Z4003,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 Z1422 92),Z2252,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z589 u28 28),Z4091,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1659,(R (R Z2487 u110 110) u128 128),Z3458⟩,⟨(R u21 (R u1 Z842 1) 21),Z1856,Z2689,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),Z2132,(R u121 Z2945 121)⟩,⟨⟨Z470,(R Z4024 u20 20),Z470,Z470⟩,(R u21 Z1456 21),Z2268,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4111,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1735,Z2586,Z3564⟩,⟨Z927,(R u101 Z1894 101),Z2764,Z3817⟩⟩,⟨⟨⟨Z182,Z3968,Z182,Z182⟩,(R u57 Z1251 57),Z2170,(R u121 Z2977 121)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R u32 Z1512 32),Z2340,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R Z749 u47 47),Z4129,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1771,Z2639,Z3637⟩,⟨Z983,(R u101 Z1941 101),Z2804,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),Z2043,(R Z2907 u128 128)⟩,⟨⟨Z365,Z3991,Z365,Z365⟩,(R Z1362 u28 28),Z2233,(R u121 Z3040 121)⟩,⟨⟨Z530,Z4079,Z530,Z530⟩,(R u32 Z1558 32),(R u127 (R u111 Z2427 111) 127),Z3399⟩,⟨⟨Z807,Z4155,Z807,Z807⟩,Z1822,Z2677,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3933,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z440 65),Z4009,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1429 92),Z2256,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z602,Z4097,Z602,Z602⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3496⟩,⟨(R u85 (R u65 Z868 65) 85),Z1866,Z2693,Z3775⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R Z1205 u20 20),Z2140,(R u57 Z2949 57)⟩,⟨⟨Z474,(R Z4028 u20 20),Z474,Z474⟩,(R u85 Z1478 85),Z2272,(R u127 (R u111 Z3251 111) 127)⟩,⟨⟨Z709,Z4116,Z709,Z709⟩,Z1752,Z2591,Z3570⟩,⟨Z934,(R u101 (R Z1904 u69 69) 101),Z2790,Z3825⟩⟩,⟨⟨⟨Z186,Z3972,Z186,Z186⟩,(R u121 Z1277 121),Z2194,(R u121 Z2981 121)⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,Z1518,Z2347,Z3319⟩,⟨⟨(R u32 Z780 32),Z4134,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1782,Z2645,Z3654⟩,⟨Z1022,(R u37 Z1961 37),Z2838,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2049,(R Z2911 u128 128)⟩,⟨⟨Z400,Z3995,Z400,Z400⟩,(R Z1366 u28 28),Z2237,(R u92 Z3093 92)⟩,⟨⟨Z542,Z4083,Z542,Z542⟩,(R u127 Z1595 127),(R u64 Z2447 64),Z3427⟩,⟨⟨Z818,Z4159,Z818,Z818⟩,Z1840,Z2681,Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3937,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4013,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1436 92),Z2260,(R u64 Z3161 64)⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,(R u101 (R u65 Z1704 65) 101),Z2557,Z3517⟩,⟨Z901,Z1870,(R u37 (R u21 Z2716 21) 37),Z3783⟩⟩,⟨⟨⟨Z156,Z3958,Z156,Z156⟩,Z1227,Z2145,(R u57 Z2953 57)⟩,⟨⟨Z478,(R Z4032 u20 20),Z478,Z478⟩,(R u85 Z1488 85),(R u37 Z2284 37),(R u64 Z3275 64)⟩,⟨⟨(R Z721 u110 110),Z4120,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1757,Z2604,Z3578⟩,⟨(R Z957 u20 20),(R u37 Z1910 37),Z2794,Z3854⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1296,(R u111 Z2214 111),(R u57 Z3003 57)⟩,⟨⟨Z509,Z4052,Z509,Z509⟩,Z1536,(R u111 Z2409 111),Z3325⟩,⟨⟨Z784,Z4138,Z784,Z784⟩,Z1797,Z2649,Z3663⟩,⟨(R u92 Z1030 92),(R u101 Z1987 101),Z2842,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),Z2054,(R u57 Z2921 57)⟩,⟨⟨Z404,Z3999,Z404,Z404⟩,(R u92 Z1370 92),Z2242,(R u57 Z3111 57)⟩,⟨⟨Z563,Z4087,Z563,Z563⟩,(R Z1600 u96 96),(R Z2457 u47 47),Z3439⟩,⟨(R Z827 u96 96),Z1846,Z2685,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z462,(R Z4020 u20 20),Z462,Z462⟩,(R (R u92 Z1443 92) u96 96),Z2264,Z3183⟩,⟨⟨Z645,Z4107,Z645,Z645⟩,Z1726,Z2566,Z3525⟩,⟨(R Z906 u20 20),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3791⟩⟩,⟨⟨⟨Z173,(R Z3963 u20 20),Z173,Z173⟩,(R u57 Z1239 57),(R Z2166 u110 110),(R u121 Z2973 121)⟩,⟨⟨Z486,Z4038,Z486,Z486⟩,(R u32 Z1501 32),(R u101 Z2320 101),(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z736,Z4125,Z736,Z736⟩,Z1762,Z2619,Z3615⟩,⟨Z971,(R u101 Z1932 101),Z2798,Z3863⟩⟩,⟨⟨⟨Z305,(R Z3981 u20 20),Z305,Z305⟩,(R Z1312 u28 28),Z2225,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z516,Z4056,Z516,Z516⟩,Z1546,(R u127 (R u111 Z2414 111) 127),Z3339⟩,⟨⟨(R u32 Z789 32),Z4144,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1801,Z2655,Z3672⟩,⟨Z1038,(R u111 (R u101 Z1999 101) 111),Z2855,Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
