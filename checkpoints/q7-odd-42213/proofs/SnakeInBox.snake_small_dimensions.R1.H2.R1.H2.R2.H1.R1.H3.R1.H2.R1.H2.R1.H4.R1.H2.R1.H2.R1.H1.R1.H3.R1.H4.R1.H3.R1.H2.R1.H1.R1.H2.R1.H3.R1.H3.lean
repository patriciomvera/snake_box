import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2748735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 18143888220177) (lf 15301656676) (lf 18143888220177) (lf 18143888220177)) (lf 55531042054213) (lf 107598678076773038304280612)) (node (node (lf 92919001391241) (lf 3342715) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 1053962173398220994) (lf 15638077617)) (node (node (lf 99516339626131) (lf 98966650126366) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 102762974726248130400632900) (lf 3482023)) (node (node (lf 17044376608787) (lf 15772057652) (lf 17044376608787) (lf 17044376608787)) (lf 3959840795) (lf 53332555767837) (lf 3457325))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 1008894837821505680) (lf 8412634141899923931268) (lf 1908841)) (node (node (lf 9961593105863934074886) (lf 9664380944) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560118009301034107016) (lf 14832738445) (lf 679987)) (node (node (lf 17044108140563) (lf 12080930868) (lf 17044108140563) (lf 17044108140563)) (lf 11879702697) (lf 52232641372183) (lf 3522835)) (node (node (lf 981886983952621714) (lf 13423370312) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094009373) (lf 139103322218701) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3408231) (lf 2617434119) (lf 2617434119)) (lf 55528894275589) (lf 99135164195684672269221896) (lf 1925227)) (node (node (lf 7674638247921714299016) (lf 13087473688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1053944579064430754) (lf 16040714439) (lf 13946297033705294348346)) (node (node (lf 84022336846697872777953286) (lf 835619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464594523139899412) (lf 66526426882073) (lf 3391773)) (node (node (lf 121508719730843) (lf 16912449603) (lf 121508719730843) (lf 121508719730843)) (lf 1564735) (lf 12913153249393756454942) (lf 3227973))) (node (node (node (lf 13745036271621) (lf 3506547) (lf 13745036271621) (lf 13745036271621)) (lf 56628003282983) (lf 647245) (lf 16980484301)) (node (node (lf 46732801122323) (lf 10469425180) (lf 46732801122323) (lf 46732801122323)) (lf 12684992653) (lf 123709085556937) (lf 15973728446)) (node (node (lf 101715631349911) (lf 125355600674856) (lf 101715631349911) (lf 101715631349911)) (lf 1396149973036711974) (lf 6376104027) (lf 3260711)) (node (node (lf 105014166282391) (lf 15772319828) (lf 105014166282391) (lf 105014166282391)) (lf 516129) (lf 123710025212065) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6509830173) (lf 138553766936676) (lf 6509830173) (lf 6509830173)) (lf 55531042021381) (lf 129757943210180)) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (lf 10920940892388331913224) (lf 7315529805) (lf 130857723101360)) (node (node (lf 99516339658901) (lf 109961766567966) (lf 99516339658901) (lf 99516339658901)) (lf 16040452239) (lf 102762974726246480931749908) (lf 3457287)) (node (node (lf 10404369013426501148690) (lf 1597494) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 68725718491165) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (lf 417827) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 113810124972175) (lf 9664552976) (lf 113810124972175) (lf 113810124972175)) (lf 483375) (lf 6376005711) (lf 8121131093)) (node (node (lf 30238650343447) (lf 1335363) (lf 30238650343447) (lf 30238650343447)) (lf 11879653521) (lf 12617996333166656798742) (lf 3211543)) (node (node (lf 51131384569883) (lf 1597526) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810909) (lf 121510330736797) (lf 3309885))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (lf 99517413531813) (lf 128106595147973) (lf 1007723)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 3288702989) (lf 8781650092566125265038) (lf 8389615677)) (node (node (lf 86871620378758) (lf 983075) (lf 86871620378758) (lf 86871620378758)) (lf 93091568025196665124454420) (lf 66526426865689) (lf 3440927)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309023) (lf 123710025097375) (lf 3162439))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 745551) (lf 9298226494919463764140)) (node (node (lf 29138736029701) (lf 116558702215196) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 15101206729) (lf 991329)) (node (node (lf 101715631349909) (lf 11275272232) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579116744491030) (lf 8255135771) (lf 3408169)) (node (node (lf 8191075032088930599054) (lf 15301640278) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 401441) (lf 1013431976714764496) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 16912449638) (lf 123705863954589) (lf 123705863954589)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 9887797112474236461060) (lf 9663963152) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101716168319113) (lf 7315628109) (lf 958563)) (node (node (lf 117110136316053) (lf 125354929586206) (lf 117110136316053) (lf 117110136316053)) (lf 26941189333009) (lf 120960776315076) (lf 3326217)) (node (node (lf 120407060603027) (lf 15033172022) (lf 120407060603027) (lf 120407060603027)) (lf 4094124085) (lf 139103322218715) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 56630687883271) (lf 66527500738601)) (node (node (lf 927837191354310790) (lf 85772107743256) (lf 927837191354310790) (lf 927837191354310790)) (lf 1417379) (lf 7449731143) (lf 8389566517)) (node (node (lf 47832447000599) (lf 14227767331) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 48934106603593) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 15302418532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (lf 125905424130181) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 10403094675) (lf 15771828248) (lf 10403094675) (lf 10403094675)) (lf 7315234853) (lf 12396644407632502292552) (lf 68726792364093)) (node (node (lf 13745439023113) (lf 98967321215016) (lf 13745439023113) (lf 13745439023113)) (lf 103366442524836) (lf 123709622493337) (lf 3195173)) (node (node (lf 52231030448159) (lf 15772221512) (lf 52231030448159) (lf 52231030448159)) (lf 11732412989545260630046) (lf 1843297) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811120682653817520134) (lf 1695949) (lf 1958095)) (node (node (lf 46731190509573) (lf 10469818396) (lf 46731190509573) (lf 46731190509573)) (lf 7449468967) (lf 5839167571) (lf 3227907)) (node (node (lf 101715631349897) (lf 13087703092) (lf 101715631349897) (lf 101715631349897)) (lf 12416516248) (lf 14967070875) (lf 3522857)) (node (node (lf 18144022470681) (lf 983126) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 1013431976446263456) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 16913358972) (lf 123705863938201) (lf 123705863938201)) (lf 125907571875973) (lf 13208364209916567371846)) (node (node (lf 112710479093893) (lf 9664225296) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034123428) (lf 15906513101) (lf 1007699)) (node (node (lf 117110136283269) (lf 138549069316126) (lf 117110136283269) (lf 117110136283269)) (lf 3288702993) (lf 990910679573102740) (lf 3326223)) (node (node (lf 837756402579759250) (lf 1925174) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 139103053766813) (lf 3522869))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 55528894308389) (lf 113263053914246) (lf 15638241449)) (node (node (lf 82209907429036952849072140) (lf 92369177608216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532079) (lf 14027448519) (lf 1693419988130267224)) (node (node (lf 30238650327047) (lf 15033172003) (lf 30238650327047) (lf 30238650327047)) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3522841)) (node (node (lf 103914654638235) (lf 1925187) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 53332690001999) (lf 3506497))) (node (node (node (lf 40133315338247) (lf 3342703) (lf 40133315338247) (lf 40133315338247)) (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 29138736029715) (lf 10469269532) (lf 29138736029715) (lf 29138736029715)) (lf 12685025453) (lf 14027448521) (lf 16980476092)) (node (node (lf 10330573011789929414664) (lf 109962437656616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 846777897163456660) (lf 123159866671256) (lf 3326245)) (node (node (lf 86441664369572614550798358) (lf 123159530176596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228358177) (lf 6510338129) (lf 3457353))) (node (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (lf 1384489) (lf 1695939) (lf 16040960209)) (node (node (lf 83418980840616371454885892) (lf 138548935098396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 91277957943850287122137102) (lf 5839151123) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 123157382692916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8254890043) (lf 68725718605909) (lf 3260715)) (node (node (lf 18144022437905) (lf 15033262176) (lf 18144022437905) (lf 18144022437905)) (lf 1630403) (lf 1876069) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 15301697636) (lf 2214830105) (lf 2214830105)) (lf 46734143692805) (lf 107598678058756990325784612)) (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331929636) (lf 1679437) (lf 130857723298000)) (node (node (lf 117108525670547) (lf 10603642910) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 102762089264516544363790356) (lf 3514795)) (node (node (lf 32437673631771) (lf 12080578612) (lf 32437673631771) (lf 32437673631771)) (lf 8254873627) (lf 68725718556749) (lf 3522861))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 8412670172895966150788) (lf 66527500755045)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (lf 385069) (lf 15906480269) (lf 13651140117477859147826)) (node (node (lf 30238247673875) (lf 442403) (lf 30238247673875) (lf 30238247673875)) (lf 11879702673) (lf 12617996333166656897094) (lf 3178773)) (node (node (lf 1286173) (lf 14227767363) (lf 1286173) (lf 1286173)) (lf 8389107757) (lf 123709890863261) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3457383) (lf 4764917767) (lf 4764917767)) (lf 88253503491431971867082756) (lf 99135754527523827993837576) (lf 893035)) (node (node (lf 7674638256168252850312) (lf 109961363914776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 16040845519) (lf 2072701)) (node (node (lf 87421443301523) (lf 1335398) (lf 87421443301523) (lf 87421443301523)) (lf 11363716799950764785700) (lf 53332287332377) (lf 3440925)) (node (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (lf 4228341815) (lf 15101321435) (lf 3260741))) (node (node (node (lf 40133315338245) (lf 3539315) (lf 40133315338245) (lf 40133315338245)) (lf 30239321546759) (lf 630851) (lf 16980484269)) (node (node (lf 15944596496389) (lf 10469531676) (lf 15944596496389) (lf 15944596496389)) (lf 15906349229) (lf 14027432137) (lf 8389599329)) (node (node (lf 119307280507017) (lf 11275124776) (lf 119307280507017) (lf 119307280507017)) (lf 1396149973036711958) (lf 8255152219) (lf 3309863)) (node (node (lf 105014166282383) (lf 14228062292) (lf 105014166282383) (lf 105014166282383)) (lf 4094042145) (lf 123709890961617) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 876646) (lf 2214797329) (lf 2214797329)) (lf 97926090784102505085681668) (lf 129757943210148)) (node (node (lf 24740957921293) (lf 83572547584016) (lf 24740957921293) (lf 24740957921293)) (lf 101716705222821) (lf 6241755205) (lf 130857454665904)) (node (node (lf 117108525703317) (lf 116558836432926) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715618958) (lf 102762974726248130400518164) (lf 3178761)) (node (node (lf 87421711769747) (lf 13422362678) (lf 87421711769747) (lf 87421711769747)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 811043) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 96217938911367) (lf 15771762704) (lf 96217938911367) (lf 96217938911367)) (lf 876603) (lf 7449747535) (lf 8121131061)) (node (node (lf 47830836387863) (lf 1597603) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 12617996332616565440534) (lf 3227927)) (node (node (lf 51129505521685) (lf 15033172035) (lf 51129505521685) (lf 51129505521685)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3162431))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (lf 125905692598437) (lf 114912455614601) (lf 1941739)) (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (lf 7315267629) (lf 1712209) (lf 68727732019293)) (node (node (lf 86871553228934) (lf 1335416) (lf 86871553228934) (lf 86871553228934)) (lf 11363716799950764670996) (lf 66526963769369) (lf 3490079)) (node (node (lf 8117414157133615890572) (lf 125357748158536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228243487) (lf 15101321375) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137479) (lf 876623) (lf 1957999)) (node (node (lf 46730922074117) (lf 10469687324) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 123709085524113) (lf 3162371)) (node (node (lf 119307817394325) (lf 138549740404776) (lf 119307817394325) (lf 119307817394325)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 3424553)) (node (node (lf 8191210140627843104918) (lf 835670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 8302034753247350751392) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 983147) (lf 88521357598865) (lf 88521357598865)) (lf 112713432342661) (lf 57731273252903)) (node (node (lf 9887797121270329483268) (lf 10939924496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447385737) (lf 100344827939109294114897932) (lf 958547)) (node (node (lf 99516339626117) (lf 10604036126) (lf 99516339626117) (lf 99516339626117)) (lf 3288719377) (lf 120960776315028) (lf 3178765)) (node (node (lf 102815008776339) (lf 15301640246) (lf 102815008776339) (lf 102815008776339)) (lf 4094124061) (lf 123709890977949) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 26939175854089) (lf 86871619387416) (lf 26939175854089) (lf 26939175854089)) (lf 1532077) (lf 5302181903) (lf 7852564565)) (node (node (lf 30238650327059) (lf 14228414548) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 66526426882133) (lf 3408153)) (node (node (lf 85837127663781805736280076) (lf 835651) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103915996946589) (lf 9298154428528259072156) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3260783) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 119310502109321) (lf 68726792429613)) (node (node (lf 84672462880915) (lf 10201530392) (lf 84672462880915) (lf 84672462880915)) (lf 7315365933) (lf 12396576851988690042896) (lf 114852565098911132447113276)) (node (node (lf 18143619751945) (lf 11274731560) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524820) (lf 119311307448473) (lf 3227941)) (node (node (lf 34636696870935) (lf 13422755912) (lf 34636696870935) (lf 34636696870935)) (lf 12819325087) (lf 6510338141) (lf 3375433))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811120685952352403462) (lf 1679555) (lf 1958063)) (node (node (lf 46732801187861) (lf 10469859356) (lf 46732801187861) (lf 46732801187861)) (lf 4228243471) (lf 6107603027) (lf 3252619)) (node (node (lf 6789122479188201341064) (lf 109963242962996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 122060556427418) (lf 3162411)) (node (node (lf 18144022470673) (lf 16912449622) (lf 18144022470673) (lf 18144022470673)) (lf 680003) (lf 1013430876934635680) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 16912449656) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 13208364209916567371814)) (node (node (lf 918828892453707908) (lf 13087408144) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 14832738501) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 11274616867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288670225) (lf 52232775721031) (lf 3457297)) (node (node (lf 981871590655615122) (lf 983094) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074925) (lf 123709890928845) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3506533) (lf 2617319431) (lf 2617319431)) (lf 55528088969221) (lf 1646665) (lf 128108474212521)) (node (node (lf 82209907429036952849055752) (lf 98966247473176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1925295) (lf 14966989007) (lf 8389615707)) (node (node (lf 47830836371463) (lf 15033720928) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 53332287348761) (lf 3244315)) (node (node (lf 103914386186389) (lf 1925315) (lf 103914386186389) (lf 103914386186389)) (lf 851282596235411612) (lf 53332690001951) (lf 3522881))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (lf 8412526040113556504708) (lf 8560262138234951729288) (lf 16980484325)) (node (node (lf 46730922074131) (lf 10940022812) (lf 46730922074131) (lf 46730922074131)) (lf 15906250925) (lf 114912858284177) (lf 16980345020)) (node (node (lf 10330573015638421454856) (lf 116559507521576) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307680279) (lf 119311240331416) (lf 3162407)) (node (node (lf 86441664369572614550798350) (lf 125358553464916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 516157) (lf 6510321753) (lf 3490121))) (node (node (node (lf 92919001325701) (lf 3244411) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 1794255) (lf 16040960177)) (node (node (lf 86321931657363) (lf 10603487262) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 6107586579) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 125356405981236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228341811) (lf 51133398294557) (lf 3309867)) (node (node (lf 2214846489) (lf 15772418144) (lf 2214846489) (lf 2214846489)) (lf 1613893) (lf 55531981545509) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 15772450916) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 107598678076773038304034852)) (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (lf 10920940888539839889416) (lf 5436448837) (lf 130857723297968)) (node (node (lf 117110136283283) (lf 10603749406) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 102762974726248130400632852) (lf 3547567)) (node (node (lf 50029859676187) (lf 138550545711156) (lf 50029859676187) (lf 50029859676187)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 3522863))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (lf 303139) (lf 1630279) (lf 57731273498697)) (node (node (lf 113809185431687) (lf 125353990062096) (lf 113809185431687) (lf 113809185431687)) (lf 483373) (lf 1695823) (lf 8389599349)) (node (node (lf 47830433718291) (lf 1335350) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 12617996333166656897046) (lf 3195157)) (node (node (lf 33537051025429) (lf 14228676692) (lf 33537051025429) (lf 33537051025429)) (lf 8389107741) (lf 139103322218653) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3506535) (lf 4765048839) (lf 4765048839)) (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 909419)) (node (node (lf 7674638256168252833928) (lf 116558433779736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 14966972559) (lf 8389615725)) (node (node (lf 87421443301511) (lf 1925155) (lf 87421443301511) (lf 87421443301511)) (lf 11363716799950764785684) (lf 66526426865737) (lf 3490077)) (node (node (lf 121508719730837) (lf 116561655005256) (lf 121508719730837) (lf 121508719730837)) (lf 4228341791) (lf 123710025195679) (lf 3293509))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 745549) (lf 139104127590605)) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (lf 15906218125) (lf 15101206733) (lf 1024121)) (node (node (lf 119309428007063) (lf 11275165736) (lf 119309428007063) (lf 119309428007063)) (lf 1396146124410372118) (lf 6376087635) (lf 3326247)) (node (node (lf 105014032031887) (lf 138552693194836) (lf 105014032031887) (lf 105014032031887)) (lf 499761) (lf 123709890961569) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 1925222) (lf 6509830169) (lf 6509830169)) (lf 97926681079912863791333380) (lf 127558718357668)) (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (lf 97318121808009) (lf 7315497029) (lf 129757943038128)) (node (node (lf 99516071190661) (lf 10603905054) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 121510599237829) (lf 3211529)) (node (node (lf 102815008792731) (lf 14227767350) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 105181121517887267174711324) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 1351843) (lf 47833655336967) (lf 57731273269289)) (node (node (lf 113810124955783) (lf 9664659472) (lf 113810124955783) (lf 113810124955783)) (lf 10994736881380318609442) (lf 5436465167) (lf 8389566565)) (node (node (lf 30238247673863) (lf 13422362659) (lf 30238247673863) (lf 30238247673863)) (lf 3691421747) (lf 1777753) (lf 3277079)) (node (node (lf 51129237020685) (lf 15033983072) (lf 51129237020685) (lf 51129237020685)) (lf 103916399665309) (lf 139103053652125) (lf 3211583))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (lf 99517145063557) (lf 119311039013061) (lf 1958123)) (node (node (lf 3422740499) (lf 10201382936) (lf 3422740499) (lf 3422740499)) (lf 4094009381) (lf 53331750412361) (lf 8389501021)) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 66526426767385) (lf 3522847)) (node (node (lf 1302559) (lf 13422608456) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 14967070879) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (lf 88858040197222780681601030) (lf 876635) (lf 1648378493627318350)) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 14027399313) (lf 3187075)) (node (node (lf 119307280490633) (lf 12080037940) (lf 119307280490633) (lf 119307280490633)) (lf 12416614568) (lf 14967087323) (lf 3457321)) (node (node (lf 8191210140627843072142) (lf 876630) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1597507) (lf 1013431976714764448) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3293533) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 1925240) (lf 123705863954585) (lf 123705863954585)) (lf 125908377215173) (lf 56631493189671)) (node (node (lf 9887797121271134789636) (lf 98965710602256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716705222793) (lf 14027432133) (lf 958515)) (node (node (lf 117108525670533) (lf 15771877406) (lf 117108525670533) (lf 117108525670533)) (lf 3288703017) (lf 118761551593620) (lf 3244301)) (node (node (lf 120407194820755) (lf 835638) (lf 120407194820755) (lf 120407194820755)) (lf 8389107771) (lf 139103053766869) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 113812943986823) (lf 66527500509225)) (node (node (lf 44531361882121) (lf 10200834072) (lf 44531361882121) (lf 44531361882121)) (lf 1925293) (lf 7449862223) (lf 7852564533)) (node (node (lf 47830836371475) (lf 704547) (lf 47830836371475) (lf 47830836371475)) (lf 3691405331) (lf 48934106603545) (lf 3473689)) (node (node (lf 85837127663781805736230924) (lf 1597542) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 1826911) (lf 3440961))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 8560262142083443769540) (lf 59930162339885)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 90673421238059478307602444) (lf 12396644407632502292496) (lf 139104127525053)) (node (node (lf 10330320810210796666888) (lf 11274838056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101167217803412) (lf 123709622395033) (lf 3260709)) (node (node (lf 34636696838159) (lf 138551887888456) (lf 34636696838159) (lf 34636696838159)) (lf 12819226783) (lf 53332690051105) (lf 3408201))) (node (node (node (lf 92919001325703) (lf 3162491) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 1794253) (lf 16040714415)) (node (node (lf 46732801122309) (lf 15771861020) (lf 46732801122309) (lf 46732801122309)) (lf 7449600047) (lf 5704933395) (lf 3260675)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228358203) (lf 1810525) (lf 3195179)) (node (node (lf 2214846493) (lf 125359358771296) (lf 2214846493) (lf 2214846493)) (lf 811075) (lf 6913040483) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 125908377182341) (lf 13208337187768711561254)) (node (node (lf 17043571204103) (lf 109960827043856) (lf 17043571204103) (lf 17043571204103)) (lf 8560118005452542083208) (lf 15906480325) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 11275624488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11215841098488869093392) (lf 48934106488855) (lf 3522833)) (node (node (lf 981886983952629915) (lf 16912449590) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094074909) (lf 139103322218709) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 40136939708425) (lf 15638012073)) (node (node (lf 6493974569610265067656) (lf 10200989720) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532067) (lf 16040730831) (lf 8389615675)) (node (node (lf 47832447049751) (lf 15301640227) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834773) (lf 66526426882121) (lf 3277083)) (node (node (lf 121506572230805) (lf 983107) (lf 121506572230805) (lf 121506572230805)) (lf 1135011022429913260) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 40133852209159) (lf 3359091) (lf 40133852209159) (lf 40133852209159)) (lf 1368103) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 29139004465171) (lf 92369446043676) (lf 29139004465171) (lf 29139004465171)) (lf 12684992677) (lf 15101206735) (lf 139104060407996)) (node (node (lf 10330573015638421438472) (lf 11274993704) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 30239992635415) (lf 123159866572952) (lf 3211559)) (node (node (lf 86441664369572614550765582) (lf 14227914836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228259873) (lf 6510288929) (lf 3539273))) (node (node (node (lf 110511187370117) (lf 3277179) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 1925327) (lf 15906709713)) (node (node (lf 99516071190675) (lf 10940039198) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 1744981) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 12080431156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228341787) (lf 53332555767885) (lf 3326251)) (node (node (lf 2214846481) (lf 15033368672) (lf 2214846481) (lf 2214846481)) (lf 46734412161093) (lf 57731139018789) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 15301804132) (lf 2214830097) (lf 2214830097)) (lf 55531042086981) (lf 130307766132933)) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331929608) (lf 6241787981) (lf 1071986469257216176)) (node (node (lf 86321931657349) (lf 13087522846) (lf 86321931657349) (lf 86321931657349)) (lf 12819226767) (lf 102762974708232082422267924) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 548918) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819341499) (lf 68725718556701) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (lf 319523) (lf 47834058006599) (lf 57731273498665)) (node (node (lf 96217938927759) (lf 9664512016) (lf 96217938927759) (lf 96217938927759)) (lf 876589) (lf 5436465223) (lf 8121131109)) (node (node (lf 17044108140551) (lf 1597475) (lf 17044108140551) (lf 17044108140551)) (lf 11879686313) (lf 12617969311018801217558) (lf 3277077)) (node (node (lf 51129237069845) (lf 704579) (lf 51129237069845) (lf 51129237069845)) (lf 33538661785629) (lf 139103053717709) (lf 3522875))) (node (node (node (lf 79187223900077411688054791) (lf 3539303) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88255274414894044026257412) (lf 99135754527527676485861384) (lf 876643)) (node (node (lf 1543675923) (lf 10201251864) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 16040714383) (lf 8389615709)) (node (node (lf 86871620378770) (lf 1925283) (lf 86871620378770) (lf 86871620378770)) (lf 11363716796102272647188) (lf 48933972287513) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 13422477384) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228309039) (lf 15101321423) (lf 3342661))) (node (node (node (lf 40134925950981) (lf 3375481) (lf 40134925950981) (lf 40134925950981)) (lf 56627600613383) (lf 876621) (lf 139104127590573)) (node (node (lf 46731190542357) (lf 109961632350236) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 14027432081) (lf 1024097)) (node (node (lf 88520954912905) (lf 15771959336) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973036613654) (lf 8255168603) (lf 3375401)) (node (node (lf 105014031999119) (lf 15033172054) (lf 105014031999119) (lf 105014031999119)) (lf 499745) (lf 123709890896033) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 983142) (lf 88521357631641) (lf 88521357631641)) (lf 117111747322053) (lf 129757741613220)) (node (node (lf 42333143932933) (lf 86871082516496) (lf 42333143932933) (lf 42333143932933)) (lf 128104984289445) (lf 5167947789) (lf 1007733)) (node (node (lf 117108257235077) (lf 123155906297886) (lf 117108257235077) (lf 117108257235077)) (lf 3288719401) (lf 121510330671253) (lf 3227913)) (node (node (lf 120407194837147) (lf 704566) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 123709890978005) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (lf 1368227) (lf 56630687948871) (lf 66527500738633)) (node (node (lf 927837190414786694) (lf 138548129792016) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433773) (lf 6375989319) (lf 8389566549)) (node (node (lf 47830433718279) (lf 13423108168) (lf 47830433718279) (lf 47830433718279)) (lf 3959857203) (lf 53332287348821) (lf 3293463)) (node (node (lf 51131384569877) (lf 15301640259) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3211631) (lf 13355901063) (lf 13355901063)) (lf 125906229469349) (lf 128107132035269) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 10201423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3020201997) (lf 44535388905489) (lf 8389369917)) (node (node (lf 18143619768341) (lf 16912769148) (lf 18143619768341) (lf 18143619768341)) (lf 103915996881045) (lf 123709622493385) (lf 3178789)) (node (node (lf 52229017165847) (lf 13422649416) (lf 52229017165847) (lf 52229017165847)) (lf 34638307647519) (lf 14966972575) (lf 3260743))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 1648378493627121710)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (lf 3154436111) (lf 15101206673) (lf 3195139)) (node (node (lf 119309428007061) (lf 12080144436) (lf 119309428007061) (lf 119309428007061)) (lf 12416614552) (lf 14832853147) (lf 3506473)) (node (node (lf 1318945) (lf 1925206) (lf 1318945) (lf 1318945)) (lf 565315) (lf 1013431976714698912) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3342685) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 16912449643) (lf 123705863954577) (lf 123705863954577)) (lf 117111478853765) (lf 61029808136231)) (node (node (lf 112710479126669) (lf 9664118800) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 14832771277) (lf 1007715)) (node (node (lf 117110136348821) (lf 10604183582) (lf 117110136348821) (lf 117110136348821)) (lf 26941055115281) (lf 120960574849172) (lf 3293455)) (node (node (lf 120409073901723) (lf 876598) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 121510733455517) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 109964519030918) (lf 15638241481)) (node (node (lf 82209907356971112272592904) (lf 10939990040) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1433763) (lf 6375989263) (lf 7852433461)) (node (node (lf 47832446984211) (lf 1335382) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 53332287348809) (lf 3490073)) (node (node (lf 88521223397525) (lf 876611) (lf 88521223397525) (lf 88521223397525)) (lf 139100905971869) (lf 53332690034775) (lf 3473729))) (node (node (node (lf 22541129293831) (lf 3309935) (lf 22541129293831) (lf 22541129293831)) (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 15944596496403) (lf 86871887822876) (lf 15944596496403) (lf 15944596496403)) (lf 11879686309) (lf 123709085573321) (lf 16980476124)) (node (node (lf 10330573015638421454868) (lf 13087604776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103366241058964) (lf 123159866671304) (lf 3309861)) (node (node (lf 52231030431767) (lf 14227783764) (lf 52231030431767) (lf 52231030431767)) (lf 105015844126878) (lf 6510338137) (lf 3424585))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (lf 95668720124038) (lf 1925325) (lf 16040714415)) (node (node (lf 83417800140907063963435012) (lf 10469965852) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468943) (lf 6107619411) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 12080300084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124083) (lf 53332555817045) (lf 3244331)) (node (node (lf 53328528793629) (lf 15033221216) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 106993846205060452603936802) (lf 3473749)))) (node (node (node (node (lf 1409359877) (lf 3293535) (lf 1409359877) (lf 1409359877)) (lf 725166411895472272) (lf 7822338331541218279556) (lf 13208364209916567142438)) (node (node (lf 25840603766799) (lf 116557896908816) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 15906611405) (lf 811059)) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (lf 97318524493969) (lf 52232641470487) (lf 3490067)) (node (node (lf 981886983818403986) (lf 13422362691) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107765) (lf 123709890928797) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (lf 55528357404677) (lf 99135754527527676485877828) (lf 128108407095464)) (node (node (lf 7674566190327676371080) (lf 10201096216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925307) (lf 14966972615) (lf 8255135803)) (node (node (lf 47832446984199) (lf 15302156388) (lf 47832446984199) (lf 47832446984199)) (lf 29140480991253) (lf 48934106505241) (lf 3326235)) (node (node (lf 103914386186381) (lf 1597560) (lf 103914386186381) (lf 103914386186381)) (lf 1135011022429847708) (lf 52232641437727) (lf 3178821))) (node (node (node (lf 40134925950983) (lf 3391859) (lf 40134925950983) (lf 40134925950983)) (lf 30239724216359) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 46731190509587) (lf 98966515908636) (lf 46731190509587) (lf 46731190509587)) (lf 15906218149) (lf 14027448465) (lf 16040845503)) (node (node (lf 88520954929301) (lf 123156577386536) (lf 88520954929301) (lf 88520954929301)) (lf 34638307581975) (lf 1794139) (lf 3227943)) (node (node (lf 105014166282395) (lf 14227955796) (lf 105014166282395) (lf 105014166282395)) (lf 516145) (lf 106389051217826615441096736) (lf 3162443))) (node (node (node (lf 110512261111941) (lf 3309947) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663433) (lf 1794243) (lf 15906513073)) (node (node (lf 117108257235091) (lf 92369580261406) (lf 117108257235091) (lf 117108257235091)) (lf 11879702671) (lf 51132995510293) (lf 3416479)) (node (node (lf 1269787) (lf 12080472116) (lf 1269787) (lf 1269787)) (lf 8254906427) (lf 68725987057749) (lf 3391789)) (node (node (lf 6509830175) (lf 138553498501216) (lf 6509830175) (lf 6509830175)) (lf 55530505183301) (lf 107598678076773038304280644) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148a360c6490d81 0x148a50ec42b0a6e 0x23da50fc42f0b72 0x9341ac4a218b56) (w 0x13c42924a238226 0x289e4438836944b 0x1cc438387fd0a51 0x3b41a24a2982b6)) (q (w 0x1ff2515c32d0d6e 0x28be3e98a2d9112 0x1e8430e869f06c9 0x201438087031086) (w 0x18b413285291006 0x22243cd47018856 0xd8c519c7311463 0x28d6076832d02ae))) (q (q (w 0x2ba51bc8871109 0x14d40ab4a398612 0x2940604a3b8262 0x1b8204dc4810136) (w 0xd421040a587ae 0x1b5c28885130cb6 0x6dc0688198947b 0x72c1c481a0836f)) (q (w 0x28b439841a1838e 0x56c51fc5250397 0x1492520c06b0a7e 0xcb41b14a438d42) (w 0x14c42824a45827a 0xa441a94a4789e2 0x4f4293429186ae 0x292e27885311493)))) (q (q (q (w 0x293608c84170a29 0x1a4c1ce80e50689 0x21543b04a4f8d42 0x261432d897a8ec3) (w 0x279432d89da94a3 0x295610a817a94a7 0x278a52bc5f50c31 0x296646989d30aa6)) (q (w 0x296e4fe855513a5 0x221c3a04a5d91a6 0x297e08885128e83 0x29863fe88890fe1) (w 0x1b5a531c8870f65 0x13a42f44a658cb6 0x29a6530850694cf 0x1aa42998a6b8a46))) (q (q (w 0x21743514a6d89e2 0xdac4b4485d8e0e 0x29c61da86da94df 0x29ce4e4855313b1) (w 0x29cc2aa85511389 0x1e4e436879294e7 0x29d6421885b1005 0x1fca53bca310f1d)) (q (w 0x105422d4a79910e 0xfac531879094f7 0x62253fc34114fb 0x1fd22b4c5690706) (w 0x6d4284874310da 0x1fd653789828e87 0x502540c62313e9 0x28c43d847298e52))))) (q (q (q (q (w 0x1ed43c9834a9507 0x1e4e53f83eb0d2a 0xbce17982ef06c1 0x7a253fc40f0a31) (w 0x1e6c1b04a85841e 0x2a2627485f2950f 0x2a2e473855511d9 0xd02546c32d068d)) (q (w 0x278a1a0c34b0d2a 0x1b721a5c9830222 0x1be43974a8f8cb6 0x1c0e38187448df3) (w 0x1cbe4f281111309 0x11bc3bd88210fcd 0x4141a94745855a 0x140c349850a9523))) (q (q (w 0x142e1c786da8a07 0x1df615686fd0ef9 0x2a4e3c8888710d1 0x180a54ac0510539) (w 0xedc36d4a978d3e 0x25741b589769533 0x2a7609e88fe9537 0x144a395c8650e55)) (q (w 0xdac4a94a9f8b56 0x125422e4aa192da 0x221c3c84aa388b6 0x252c4df801c954b) (w 0x2a9e33086dc937f 0x20ac3cb4aa98b5a 0xd1c556c7f91557 0xcb4558c507155f)))) (q (q (q (w 0x216c3fb4ab38d6e 0x180c2838ab59072 0x1fe641587f8956f 0x2ae610c820f121d) (w 0x2aee116822f0539 0x21aa55ec64f0db9 0x29e4434486b90da 0x16742f64abf8a0e)) (q (w 0x222441f4ac1842a 0x2b1632d86829587 0xab2563c6a10a0d 0x167436d477b8ef6) (w 0x8542e585f09593 0x2b362d28a989597 0x1202567c49d0d05 0x17cc25f856d0936))) (q (q (w 0x6442b94ad18be2 0x23f4483801c8323 0x241e041817491fb 0x1da2442ca631109) (w 0x298e1418791110e 0x2b4e3b5886d0f69 0x1e8c2958705100d 0x2b5e20a860c95ab)) (q (w 0x1bc23ebc86d0fad 0x243bb8ad990ca 0x2b761da82c095b7 0x2b723b5c86d0ed5) (w 0x2b643f14add875e 0xd0a56cc46f0012 0x21943f14adf865a 0x2b8e196836095c3)))))) (q (q (q (q (q (w 0x2b961d883b90581 0x17fa37dc6fd0df5 0x1fcc41b85010d3a 0x20ac40246fd8dfe) (w 0xd4a41bc7a10dff 0x8e41414ae78202 0x1604079850495d3 0x13c42914aeb8d6e)) (q (w 0x1a2c16d868295db 0x2bbe41b852885b7 0x2bc634182db0cd1 0x1f6a579c83706c9) (w 0x11143b787db9056 0x1c1439c476f850e 0x2bd620085008e73 0x2257bc0e711bd))) (q (q (w 0x2a1a378c6f30de2 0x100447346f38e0e 0x132c3414a8791de 0x1a2c24c866895f3) (w 0x6340f54afb8d0a 0x25cc200897a95fb 0x264c200898a95ff 0x1dc638287709603)) (q (w 0x2a323d1c7050f45 0x1c143cc4b0381da 0x102420189ca8e0b 0x2b6e56d82ac8f33) (w 0x11ba3bbc7770559 0xeb416047e38fc6 0x63c2b94b058766 0x1cca584c5cd160f)))) (q (q (q (w 0x1f523c8c791110e 0xb741a947d5944e 0x1adc07683469617 0x1f6642d87d8961b) (w 0x3b457b4b0f8e6a 0x2c4653c873295ef 0x1bae37686eb0011 0x1cd4376c85b0ed9)) (q (w 0x28ec0e585268edb 0x149a589c4f10262 0x2c440ab4af395e6 0x2c3258bc505162b) (w 0x56a586c2250452 0x3540ab412d825a 0x2c6e1e483669633 0xeea58ec12b1205))) (q (q (w 0x149a58fc38905c6 0x1e6c1b24b218d42 0x2aac1a247078e0e 0x2c3c0ad4aab8e6e) (w 0x2c8e4448766961f 0x204061479b8f36 0x2c9e06a8504964b 0x149a594c08702f9)) (q (w 0x20dc2934b2b823e 0xefa1b4c369165b 0xca45924b2f85ba 0x2cc653b8344964b) (w 0x20d2599c7710505 0x1a7c3004b359112 0x14d45894b37868e 0x149c34e86189627))))) (q (q (q (q (w 0x291e2c38a469673 0x115a59dc5870a09 0x6143a24b3d89d6 0x29842824b3f8306) (w 0x1a444e4b41944a 0x1acc2834b4380de 0xacc12c8350968b 0x2d264438840968f)) (q (w 0x18723eac7d50885 0x28bc2214b4b8d3a 0x2d3e5308526969b 0x1a7c41588450c39) (w 0x20162938369100a 0x1684422c4e10be5 0x2ad655a85fe96a3 0x1fca421c85b1085))) (q (q (w 0x17d430e87f39692 0x13742f84b498a0a 0x20fe591883e96a7 0x60404e809f15b5) (w 0x7cc0ec81dd0306 0x2d563f885009647 0x2cba41cc85b1071 0x2cbe1aa8353070e)) (q (w 0x219a5abcb4b0a4d 0x6341c64b59945a 0x2d6e1fd8602831b 0x2d7631a862b1399) (w 0x1ff25afc65b0db1 0x10042938603166a 0x23da59ac5f50856 0x1abc06a81091676)))) (q (q (q (w 0x2d8e088851496c3 0x2d9631b84e90d15 0x2cfa37dc6fb0011 0x7cc0d881b50116) (w 0x2d9e036844683e7 0xefa5b4c42b1009 0x69c0ec4b6b8572 0x1fc43a485070a02)) (q (w 0x1ff4400888910da 0x13c429884010a4a 0x17d430d47498d66 0x200658583548ffb) (w 0x52e006800b0295 0x3123ddc7bd0f75 0x17d430e486d89de 0x1a225b6c42b1617))) (q (q (w 0x13225b7c6d70bc6 0x14fc4e94b718152 0x524009814696e7 0x5262988a24828f) (w 0x1a9429984f11675 0x2dde2ce851296eb 0x2cea5bcc5b50bd9 0x2d025bdc6b701e6)) (q (w 0xc428a4b4189e2 0x2dfe215852296fb 0x12023a6c7bd0e99 0x2b843e04b81936a) (w 0x297a570c40d08de 0x2e162a88b838b3a 0x2e1e48c813d1339 0x2e26489813d1329))))))) (q (q (q (q (q (q (w 0x2e2e4ea84011411 0x10e251cc4c71471 0xfdc211443987f2 0x107e1fb841e8847) (w 0x9da210c3f70841 0xfe421b4277845e 0x19a63258668886f 0x95a12cc22d04b1)) (q (w 0x8b412d4257845a 0x1966321865884b7 0x9c232bc6430cad 0x89c1364271844e) (w 0x9ce113827284db 0xce2137c22704dd 0xfbc20643398452 0x10ce1f88432881b))) (q (q (w 0x19ba121c2250485 0xfbc205466f8c8a 0x19b6322866c8817 0x9122fbc6470bed) (w 0x8941234245844a 0x2a363558a8c848f 0x2db2581c6b71605 0x4f458d4b6d8c4a)) (q (w 0x2cee3578b3a971b 0x2d1a568c3f715a1 0x11fc51e4b47857a 0x26e00b809a947b) (w 0x2237bc6f70011 0x1bd400446ef8dde 0x11e38480468013 0x33a37ac71f019d)))) (q (q (q (w 0x1dcc15640cf8e42 0x1c7e3ba82ac8e13 0xb52156c7790559 0x1e0416a47218efe) (w 0xb563c182d48ee7 0xce217cc78505f1 0x1e3419c47758f16 0x1de63d283848673)) (q (w 0x11ba1c2c7a70709 0x1f84237477f8fbe 0x1e0e3f2846e8f03 0x11ba3c2c7e708dd) (w 0x1fac249446f8fd2 0x1e2e404856a8927 0x17da2b5c80b0ad5 0x20c42fb478d9066))) (q (q (w 0x17de41785f68f4b 0x1a8a3d3c85f0d45 0x218435147df90c6 0x1f8643e86c08d47) (w 0x1b023f2c8810d81 0x21ec36047e790fe 0x1b0643a86c08fd3 0x1c823c5c8890f15)) (q (w 0x221c3bc4721910e 0x124e44384928ef3 0x1e9a2b5c8870ad5 0x216c38d47a7910e) (w 0x11e42d80468e37 0x1cda3b9c85b0ee5 0x20ac3a547379056 0x1bd641586f48e97))))) (q (q (q (q (w 0x1c723a3c7bd0e8d 0x1ef4067471d8f7a 0xb563de82d4819f 0xe1217cc7bd05f1) (w 0x21dc3d543858f7a 0x1d6e43b875a8f57 0x20623dec8770f91 0x21dc38447c990ee)) (q (w 0x1dfe43b877e8e13 0x1b022fbc8770bed 0x21e439246c190ee 0x1d4643c87508e4b) (w 0x1bba3f5c879101d 0x21e438f46ef90f2 0x1e0643c87808e3f 0x1d4a387c8650e1d))) (q (q (w 0x21943af475390ca 0x1f0643287c08ebf 0x1d523e6c8650f99 0x2154429475590aa) (w 0x1f0e42a87c29013 0x223e7c8550f9d 0x2154156400990aa 0x1e0e42a8782855b)) (q (w 0x1f1238bc8210e2d 0x208440a47c59042 0x203e410881e9017 0x1e1237bc8210ded) (w 0x1ebc38c47859042 0x1d663d787588e33 0x1d9239fc7af0e7d 0x1ebc38847658f5e)))) (q (q (q (w 0x1ebe4dd801c8e23 0x7223cc4790039 0x249c00e43f787ee 0xfb61f6801c902b) (w 0x721fcc3f90039 0x11fc00e447388e6 0x20664ab801c88ff 0x7240fc9b10039)) (q (w 0x269400e48219342 0x20be4e1801c9057 0x72418c9a90039 0x26d400e48339312) (w 0x2156460801c90a7 0x7242dc9ad0039 0x226c00e485f92e2 0x76472801c90c3))) (q (q (w 0x120200dc01b0901 0x4424048639256 0x5e00b84808023 0x1eba240c94710c5) (w 0x88c40a47af928e 0xfb649483ec8447 0x1e923c6c22b0f19 0x8ac2fb47a58456)) (q (w 0x205648e88188bef 0x208240cc93f103d 0x24cc415481f925e 0x20ae4a7882e9043) (w 0x20ca417c9371061 0x250c4294831924a 0x214e45b88549067 0x217a42ac93b10b5)))))) (q (q (q (q (q (w 0x224c430485b9242 0x7646d801c90bf 0x26a430c4751479 0x189459a409b8016) (w 0x219611c8b3690c7 0x291443aca8307d5 0x8e430248778792 0x8e454b834290f3)) (q (w 0xe741cf88f890f7 0x18dc20a845e90fb 0x289c43d487f89d2 0x26fa43dc6b5154a) (w 0x285400880170036 0x13a420c845e9103 0x4f41b148878c6e 0x1e8c1b148898792))) (q (q (w 0x226e12783549127 0x23062e185c7002d 0x1452472ca930689 0x2afc35c492787f6) (w 0x18f422e492b81e6 0x14f44e2494789d2 0x1a9c4ed49578a66 0x12343a249718d52)) (q (w 0x180430186430596 0x2686215897c9313 0x10b437849a592e6 0x26a6292852909f2) (w 0xffc04684cf0925 0x1e12249c6510b12 0xd52267c5bf0b7a 0x14cc5124589849a)))) (q (q (q (w 0x1a943538a08935b 0x171c26e85e89363 0x1a9c355897a936b 0x25cc317897a9377) (w 0x282431789d49387 0x10240448742947b 0xfec2ff40898d66 0x21de1ce88769507)) (q (w 0x2a4e1968b311489 0xfec28b4a978792 0xce0198350957f 0x1efc2054b35968e) (w 0x13d42798ad8966f 0x2e3e5888502968f 0x2a9453c8ac70689 0x9841338ada958f))) (q (q (w 0x2cd659a835284c3 0x108a5c8c2650ff9 0xccc56d4b938936 0x89c1128282972b) (w 0x2e660738504972f 0x48c5cdc33506c5 0x2e7613982828247 0x1b625cfc5751579)) (q (w 0xfd44d785ff0c9e 0x17ec3d34ba187de 0x36c09081569747 0x2e9635083628243) (w 0x1cc453c8a310a0a 0x2e9e09481570e66 0x1c9a593c575164d 0xdc21047278012))))) (q (q (q (q (w 0x99430e4ba9893a 0xfb25d6c5f51757 0x144a5d7c1050232 0x16544404bb1822e) (w 0x2ece36c86db093e 0x111a5dac0d70ded 0xd925dbc06f0802 0x49c0ad4bb984c6)) (q (w 0x180449e412780b6 0x14025ddc2250456 0x19625dec3f307de 0x2efe321877f1092) (w 0x1dfc3f64bc18596 0x1962269c4d31787 0x1bec3e34bc58596 0x2f1e1f780290816))) (q (q (w 0x2b725e4c6470c01 0x8be117864d060a 0xa125e5c69f0c39 0x1bf25e6c227044a) (w 0x3e25e7c651080e 0x10c30e40f98e4e 0xbb417487fc8e4f 0x194075815c85db)) (q (w 0x2f4e41c886e97a3 0x1a9c2fa86b90c02 0x140c2038b4697ab 0x18625ebcbbd0a0a) (w 0x1043934bd9896a 0x2f6e39c88728e4f 0xd825eec6b902b6 0x17d42ff4bdf8782)))) (q (q (q (w 0x122c248860497c3 0x36c06b858c97c7 0x1f8c3c186f11026 0x2f143be884c8b1b) (w 0x13fc5e34be58c86 0x124624885fe978f 0x11125f3c64f0dad 0x190c5e44be980de)) (q (w 0x2fae33182589793 0xa12096c05b0259 0x5c40c4bed804e 0xa2240cc0110036) (w 0x6ca5f7c15d0eda 0x122437e4bf18126 0x191c2ff4bf3890a 0x210c4374bf58c86))) (q (q (w 0x198c36c4bf78d72 0x145a1dac3b517f3 0xc543bd4a839506 0x5c4174bfb861e) (w 0x2ff64f7801b0022 0x22025ffc4f30a01 0xa1a600c5ad0b32 0x12c430e483f907e)) (q (w 0x9942fa86271722 0x301626585de9807 0x301e26c84e31101 0x144c28a849b0841) (w 0x302e00681051813 0x30361608add17f1 0x49c0908bd10de1 0x303e0088420824f)))))))) (q (q (q (q (q (q (q (w 0x304628985150936 0xd9a423c7a3108d 0x1d9a519c15b1466 0x2b4c1f546f38de6) (w 0x28ca609c28715a7 0x192c36c4c158252 0x30561e48c14982f 0x17d4132883f0c39)) (q (w 0x1db40ad483f8c4e 0x289c2ff476d850e 0x104e209845e9833 0x2a8e551842308b5) (w 0xd4a60dc1050a29 0x19c457840338066 0x19842d386d6983b 0xcc5f58350983f))) (q (q (w 0x19442ff40338db2 0x268a5f5c6ad07fe 0xf241b14c21977a 0x12742104c238252) (w 0x20ec3fc8500984b 0x4a41e481dc984f 0xf1c13483609853 0x30b613583649857)) (q (w 0x12ae25584a70c31 0xd52617c84f0cdd 0x10fc4cf4c318462 0x90a619c3f107de) (w 0x4a458d4c3585a2 0x102407585029637 0x243968140986f 0x30ee08483529873)))) (q (q (q (w 0x172461ec4d70be1 0x7a418380ae987f 0x2be23d85c503d6 0x5f2620c4bf0871) (w 0x25aa621c07d021a 0xb7c36c4c458dca 0x31262ba85ec988f 0x312e21584010885)) (q (w 0x26b2626c65d0d19 0x18a44b14c4f827a 0x1efc2064c5192b2 0x2d2c50e4c538dd6) (w 0x197c129860a9697 0x2bd63598af498ab 0x14a262bc4cb0d11 0x4bc37d4c598856))) (q (q (w 0x1f8c23789a9024a 0x14a453a86189353 0x317653a861c98b7 0x2ada62fc3fb0a21) (w 0x10542884c618802 0x2ce2632c54f18c7 0x1a3259cca2d1586 0x2ad42834c6789d2)) (q (w 0x48c1348b9498d3 0x17c25cac36706c6 0x15942824c6b89d2 0x4c42934c6d8ac2) (w 0x31c6035889898df 0xfc426584ef0882 0x31c40ad444187de 0x31ce518886698e3))))) (q (q (q (q (w 0x31d628880350a25 0x16042a18b8f02ad 0x55a2a1c0e7040a 0x8340ab4b8f81ca) (w 0x31e626585ee98ef 0x31ba63dc0d107d9 0x31f61f983f10a6a 0x1b8263fcaad0689)) (q (w 0xc240f64c818ce6 0x43c63d4c838dc2 0x32162a88a5e98f7 0x321e51688670d71) (w 0x1462644cc6f134d 0x238a645c115082e 0xcb43558345073a 0x2ebc1f6896f022a))) (q (q (w 0x17fa08ac0d501a2 0x196c4d786a70c5e 0x32361fa83ef0c9e 0x188c35c8bd30bfd) (w 0x1a9c1fa83ef1366 0x21842a289a2991f 0x14b42f484e9133e 0x193c32d89af191e)) (q (w 0x32462b785710dae 0x324e37489ab1382 0x267a64ac4ef0bdd 0x324c4de4c9789d2) (w 0xfcc1f88a489927 0x26f43728c929493 0x24a46408c0c9927 0x1ba44d54c999372)))) (q (q (q (w 0x327637289c09937 0x66c00880990341 0x270204cc9b907da 0x6741c486e50db6) (w 0x2620d0c219042a 0x6c1f640998036 0x146427084d7082e 0x268c4cf85eb18f6)) (q (w 0x14b4299853d0b6a 0x26e41f885270a56 0x2de45364c9f87e6 0x5d406a810f1346) (w 0xfbc1f8855500fa 0x139426e801096f3 0x148c2da89b90bde 0xfc45bc899f0a7a))) (q (q (w 0x68464f811f07e6 0x2de66498c9b134e 0x17bc27284dd0035 0x268c29985230b6a) (w 0x327e1f989b907e2 0x34464f85510a25 0x6844d38b7907da 0x27025bccc931936)) (q (w 0x31ec2a886e516ee 0x139404c4c7b9936 0x17b42f989b50b96 0x323436b40999372) (w 0x270404c8555133e 0x14cc28380d50dca 0x289c63d89a30d52 0x6845bc87ff14f2)))))) (q (q (q (q (q (w 0x324c1f783f3134e 0x18a44d940999936 0x2ef453c88690d72 0x268c4cf86a90343) (w 0x15d429685510aaa 0x1aa42a281a096f3 0x19c42e386e08343 0x67400d838b18f7)) (q (w 0x13a45658c9f8336 0x16844d181a1133e 0x1b944e0859d0b4a 0x327a650c5751372) (w 0xfb264fc5a50b42 0x1374651c01b0022 0x32865bc8ca0994b 0x2666498c9b0132))) (q (q (w 0x1aa44e0859d1345 0x3cc1a24ca78d4a 0xfc431a84429953 0xfc45d54cab87de) (w 0x13946524cad87ea 0x32be6438c6e994b 0x1b82658c4150a29 0x173c3704cb38b96)) (q (w 0x18bc6574cb58ce2 0x14b42a7899f134e 0x325a657c3f307e2 0x2b344d544418882) (w 0xe2436d4cb78dd2 0x32620cec19d193e 0x64c2e58c0d07aa 0x24a437489ab033a)))) (q (q (q (w 0x224c40341939372 0x324c65b8192833b 0x1bfc6444193993a 0x62c4828c230f42) (w 0x224e19683f307e2 0xd143c78a2d1911 0x224c471839d01ca 0x224e19683f307e2)) (q (w 0x14b42a48b771345 0x1aac37489ab1126 0x22fc068819312de 0x34664e89870132) (w 0x32ba0c9c541134d 0x145c20e89af0d4e 0x31bc4038705022a 0xfcc1f88c75134e))) (q (q (w 0x32bc53289ae822b 0x167408a48938b3a 0x1b5a08ac3ed0326 0x2b3447143ed8cc2) (w 0x141c07680e712de 0x269c63787ff14f2 0x64c1f783f307e2 0x22fc08a89a30d52)) (q (w 0x34464e89870132 0x2ccc41e40999936 0x4562d286da81a3 0x241a63ac7051079) (w 0x39c58949078426 0x324e4dc8ca49913 0x291264fc7d90885 0x269c1e4813d15aa))))) (q (q (q (q (w 0xfcc1f885cb120a 0x166c28c4ad58b6a 0x26604c89bc994b 0x1e82657c2170be1) (w 0x308c1e481d90e96 0x196c3054cb78252 0x32ee10885ec9973 0xfcc35b80ed0a0d)) (q (w 0xd343054cbd87de 0x16d42f4434d8db2 0x3306035815a997f 0x31c60f7821718e1) (w 0xd12661c5cb0bd9 0xd12662c32d0d62 0x42c54f4cc7873a 0x332e37489bc9993))) (q (q (w 0x193c32d8c8f135d 0xe24648819e991f 0x264009859d0db6 0x333666589ab137a) (w 0xfcc0738a6918f9 0x15bc6504a6987de 0x5141ea81ec98fb 0x6640558571042a)) (q (w 0x24a41c48add033e 0x3cc4b780131372 0x31f436d88e31346 0x238c3548a69117e) (w 0x15c64d589a30a66 0x13742728c91002d 0x292448282150bde 0x29b43f885b5145a)))) (q (q (q (w 0x22fc63e85710a0e 0x268c354853314d2 0x26e41f888e3199a 0x26f404c83ef07e6) (w 0x26666589ab130e 0x2642d28c8f0dad 0x26f42998ccb1356 0x154408585128ae3)) (q (w 0x2642d285711346 0x17a22b8cccb1356 0x32f456a89a31126 0x1104566896f0d56) (w 0x1f643ff8a790b4a 0xfc41f98c6f1006 0x15c445f8a6d8a82 0x26ac4c389bd0132))) (q (q (w 0xd1204cc9a71996 0x26464e4571865a 0x29b44e04099937a 0x29a44718a6d8dca) (w 0x153c4d389a30d52 0x269a534c52d130e 0x17ba536c98714da 0x308c4828c710b96)) (q (w 0x1e8c0988695194e 0xfcc63788070e72 0x224c4e04c7187e2 0x1f642208c710dca) (w 0xfc44d38c6f1006 0x11064cf852d07e6 0x68464685750dad 0x1b943fb89c11072))))))) (q (q (q (q (q (q (w 0x268c35480e70a0e 0xfcc53688e30882 0x267c4c3852d07de 0x8542f741a194d2) (w 0x30cc48285b50996 0x28b43ed8a4b15da 0xfc435c886710e2 0x15544cf89a70a5a)) (q (w 0x2de42a889a30d52 0x11064c381a1117e 0x2de4449ca651939 0x267c220862f135e) (w 0x6860d088bf0aaa 0x269a220c0171925 0x8742f94a698a7a 0x1b426588bf1132))) (q (q (w 0x267c6558c3300de 0xa7419082769133 0x14cc4d34a6d8542 0x297c619c9a316f3) (w 0x188c4d94c718342 0x31c40c988be98fb 0x31c65fb8cac8327 0x292445f82151209)) (q (w 0x321c1f983f118de 0x1a9c4d98623134e 0x1ae2524c4e90be6 0x64c5244c878c62) (w 0x261c0d08893135e 0x213437286589493 0x90a231c4630eb2 0x17fc16884631132)))) (q (q (q (w 0x21c451387db0c06 0x267c31786b910d2 0x26bc35381931492 0xfd41f780051126) (w 0x3272002c33b0342 0x29e461081938b3a 0x15d435c82d190d2 0x1463e8463994e)) (q (w 0xc0456e86d89127 0x24a432d868d0d06 0x26bc23186211372 0x327400285e71126) (w 0x224e00b8ca288c7 0x1a34345849f0986 0x255244cc56d1372 0x188431c89b318e2))) (q (q (w 0x24a456e8c9c9493 0x2d7c4e04c219372 0x30861908c210dca 0x110244cc8990be1) (w 0x3272220c4dd1372 0x125c2204c718b22 0x6846108898991b 0x32346538a4908c6)) (q (w 0x2266002898718e2 0xb46653857505a1 0xb4435c862b1365 0x14653889912aa) (w 0x171c4608ca29133 0x1b944cf89c116a2 0x17c416886b90c5e 0x329c4dc8c71191a))))) (q (q (q (q (w 0x6842318899135e 0x4f429542d1800a 0xfc42e489a7120a 0x224a231c5b507e6) (w 0x118c2f848939372 0x325a231cc8d1126 0x15b44d185f10a8a 0x32b44d948998b1e)) (q (w 0x118c4018843120b 0x1a22231c8990c62 0xebc3388c9905fa 0x16445d0889315ba) (w 0x17fc32786e51382 0x26e44948841144e 0x26bc65383f507de 0x18c448285e10bce))) (q (q (w 0x255423189af12aa 0x168464e4463935e 0x140d0898708c6 0x310c5c9446385a2) (w 0x22fc043836b08be 0x5f22f0c9a30a92 0x22fc043811106d6 0x18f42f089a70a82)) (q (w 0x29a44cf45e189d2 0x19c444945e18bc2 0x16742c7859b15e2 0x2de416848999372) (w 0x241444c89a2920b 0x118c2f085e70c7a 0x118e0d0800505a2 0x267c2a281931345)))) (q (q (q (w 0x16168800508c6 0x11540248baf1961 0x18dc274887f082a 0x1f603e888688c7) (w 0x29a44cf84631865 0x160d082d1000a 0x1ae2168c0d502e9 0x178635484638a66)) (q (w 0x1ae2443c20302ad 0x31f44d7489990d2 0x1b244e0890596be 0x21a41a286b9071e) (w 0x1fc453c870510ba 0xfcc06a85070ff6 0x1aac19683f507de 0x7224cfc9a312de))) (q (q (w 0x22fc47182190b4a 0x1ae24d7c0ed01e6 0x141c53c8869120a 0x2641f783f3135e) (w 0x267c4d1896f0d56 0x141a482c987000a 0xfbc1f9899f98fe 0x169456a85ec935f)) (q (w 0x3cc45f88e30432 0x24141c789af01da 0x1aac4c3832d0342 0x32744d1800512de) (w 0x24162e18572917f 0x2b542f449af8132 0x26bc4da889309ca 0x261c002896f0342)))))) (q (q (q (q (q (w 0x1b82449c8bf0326 0x1e7225ec4bb097a 0x64c61948bf8f4e 0x1456a896e8327) (w 0x24142204005930e 0x26400285e909ca 0x160d088930326 0x26f204cc5cb195d)) (q (w 0x15d45324005800a 0x139c04b80c48327 0x6865888158812f 0x326a220c3b716bd) (w 0x1a2a002c9bd000a 0x19d434244e789b2 0x261e13c863e9127 0x5d24d7c6710d15))) (q (q (w 0x188c2ff49b380ee 0x117a524c3f507de 0x13a422f4a6989c6 0x2de607f8cb095ab) (w 0x149a5c9c21902ed 0xfcc1f886b916b2 0x2e862da8c7887e7 0x1e9a5d7c2f10cdd)) (q (w 0x16742884c21867e 0x31c62ce86d69867 0x5e263cc11106a9 0xd52018c031006a) (w 0x226263ec24f01fa 0xedc1ab4899944e 0x32360768a3a98ff 0x307623884dd1839)))) (q (q (q (w 0x2082647ca4306c9 0x278400b80110036 0x6361e9818c9043 0xd941e180c715b5) (w 0xd42648c3611856 0x143c2114c93849e 0x9f4221450f806a 0x95a64bcb6d0856)) (q (w 0xbc41364c99806e 0x2dc2136c6190c3a 0x1a541b144db89b6 0x38407a86fa96e3) (w 0x5c00d88529937 0x34a64ec8d10022 0xe2c0cf4ca1820a 0x135c2708016833f))) (q (q (w 0x328e35586b88717 0x4c4653ca4306c5 0xb02655ca2d1462 0x1b5c1718cad870e) (w 0x7c45c74caf8db6 0x67e0cf81e8971f 0xcb4198802b1871 0x30e627f83450682)) (q (w 0x1d4c09f8bb90489 0x1d4e3bd87770dee 0x28b41b280450a4d 0x4fc43988670f46) (w 0x32f625384329773 0x4f43d086ff0291 0x1e143f34149948a 0x55c5ed86b89997))))) (q (q (q (q (w 0x218e2788862999b 0x10ac5b68a750a51 0x89c215861c999f 0x4642c4422b8456) (w 0x16260fa8ccc8233 0x180a668c6e51291 0x1ba44a44cd38802 0x3f4086822299ab)) (q (w 0x2f6e5ed815c99af 0x293266cc62f1259 0x13a43434cdb8aa6 0x13bc10e80c299bb) (w 0x253432d893c99bf 0x2502670c6a50d4e 0x210c30d4ce38c52 0x295447d4ce58f3e))) (q (q (w 0xd92673c11f027a 0x89c35c8c7398e6 0x2fdc1154ce98452 0x24f44a0853d0d4e) (w 0x188431e8639125a 0x1dc402a8bcc97ef 0x1784674887319ce 0x2e1449885330d52)) (q (w 0x18845fb8ce99236 0x2fde4a48923126a 0x25244918ce91269 0x85466b817699d3) (w 0x4f467388fb00ea 0x24c266bc923023e 0x28c443385e11706 0x248c114822706ca)))) (q (q (q (w 0x24d46748cd71292 0x252431189409707 0x93c65c4cd79706 0x2fde5fb8cd7127a) (w 0x246c66bc62b1281 0x2e0e4a48b8317ee 0x24c4560c5cb1581 0x21bc5c685e111f6)) (q (w 0x89c3b386ed1462 0x5c00d822290df 0x1314250856d0022 0x337c06285f10be6) (w 0xc6c448821d09de 0x2f345cb8055061a 0x246c66b894510de 0x24d45c1836b1292))) (q (q (w 0x8ac4a042239246 0x338c2f088671586 0x24c42aa892d1292 0x88e11189350aa2) (w 0x89c1b281311269 0x28ec49a422b8452 0x2b3446c820301ce 0x22d411587a10e6e)) (q (w 0x2dda437c9230446 0x17cc0f7815701aa 0x150409884e90b3a 0x1e8439b854f126a) (w 0x248c11188b50456 0x24b2448c86f1262 0x2246448894199c6 0x251635c8ce10dad))))))))) (q (q (q (q (q (q (q (q (w 0x22444a285411269 0x219c43789310b3a 0x88c45a822b1462 0x4c41b242239246) (w 0x88e11189488457 0x24e2437c27906e1 0x252411188918dd2 0x251600584208447)) (q (w 0x2e0e33585b50dc1 0x25325e6c49d083d 0x139a111c22319a2 0x8ac49144e78ce2) (w 0x2b2a115c229044e 0x8aa5fbc55509d2 0x299449e422b9462 0xf941a14cdf929a))) (q (q (w 0x21cc3b88705172e 0x8a41128cd70bc2 0x2e5e111891f0d6e 0x89c49183db15c5) (w 0x2eea66bc223123e 0x24e45af85a5157a 0xe3c07988d90dd2 0x1c145138343068e)) (q (w 0x8a42f0887310d2 0x1adc668894d044a 0x2a225ddc223123e 0x155456a4a898aaa) (w 0x337c317892d010e 0x1414283857507f6 0x1884111891f0d6e 0x16945448940925b)))) (q (q (q (w 0x24b407988d90432 0x246c5dd86e91272 0x14cc668894d172e 0x22d42788223123e) (w 0x3cc46c491b8456 0x1adc2ba85a50a0a 0x2af2496c223123e 0x15545944941871e)) (q (w 0x5cc0438556957b 0x246c4a44b2982ee 0x24f45448cd89237 0x24e45af892d0432) (w 0x3cc1c788d90dd2 0xd1c1a186b9116a 0x246c3c78867161a 0x33444a682250452))) (q (q (w 0x88c48f86b709e2 0xd0a46cc9490a66 0x1adc112822919ae 0x1e8c3828223123e) (w 0x2b0246cc8d90ff6 0x253437489390aa2 0x252446c893119a2 0x89c1b2813d11f6)) (q (w 0x21c0ba42278452 0x89e11388b491f7 0x354448855116ed 0x89c3ce8aa5151a) (w 0x253446c8931044a 0x88c48f894919a2 0x12ec2f94227916a 0x89e11389228977))))) (q (q (q (q (w 0x2246274854f0be5 0xe3c1a1822b0f1d 0x894114859d0db6 0x33444a688d91262) (w 0x88c48f89490d56 0x335449c4223844e 0x2ab428242238446 0x89e06a8926844b)) (q (w 0x107a114c38f173d 0x13943464037806e 0x13bc2f8422b8cc2 0x88c49a48b5843a) (w 0x1e961fa87a48447 0x17da3c6c3f50f19 0x126c28743f587ea 0x17de2a98b788a1f))) (q (q (w 0x2c2a43fc54f10fd 0x1a9c64348d98c46 0x1f62aa807c9237 0x31f248fc6a71491) (w 0x1654430492386d6 0x21e635a887890c3 0x2f5243bc1f510ed 0x7ec614492d8c46)) (q (w 0x11f623e8c1c9263 0x2b1a431c53110c5 0x18cc5db49358d6e 0x1bf635986fc9273) (w 0x2fca49ec6af179d 0x7ec65b49498d66 0x219635a8864929b 0x24aa044c0f10111)))) (q (q (q (w 0x189c5c8492b8d52 0x218e35988629493 0x24f22a3c5471271 0x121c4a449398b06) (w 0x116c01a8aa2927b 0x18ac3188a009293 0x25a404288ac9583 0x25a403c89be958f)) (q (w 0x15dc2be846e80f3 0x8e435a86029617 0x38c5da4b0d8bea 0x16ac36d4b798446) (w 0x2d746284b91876e 0x2e5e610850696bb 0x328a5cfc93510d1 0x2b6a472c6ab11ca))) (q (q (w 0xbac1ba80c70e4e 0xd9414183470686 0x1e8c3b8870515c6 0xbae1118265065a) (w 0xbac14182c70685 0x99419687710e0a 0xbd43798282858f 0x2924132862705da)) (q (w 0x1c9c06386f685d7 0xd1c30183650052 0x1d9c5528a271462 0x1419686b50ed2) (w 0x99431382390bea 0x7c1a342f58446 0x141968705058e 0x1aec27a87de858f)))))) (q (q (q (q (q (w 0x12345e286f70816 0x18044c48023087a 0xf4163883d0c06 0x212417a82850506) (w 0x1ad43bd87090f8a 0x189c30e8c03000a 0xcb417585f504ca 0x88c52486450472)) (q (w 0x1afc27d87de85d7 0x102c5a387de85eb 0x1f8c5df87c10d7a 0x2cda1bac223091a) (w 0xbd43ef86eb09e6 0xb2c17583750d7e 0x180c300843d091a 0x1435a82c7107a))) (q (q (w 0xa0c52486451806 0x189c30e8285007a 0xbae11185f504ca 0x217217ac8510cdd) (w 0x9041a343758f1a 0x13ce1118c528817 0xe3c2828aad0681 0x13ee36b86d90aea)) (q (w 0x2db2379c5991531 0x325c30147698fe6 0x1fdc56187d91072 0x14c42788af50fe2) (w 0x323a3e0c6b30bea 0x17ca3f9ca31145a 0x326c5854adb89d6 0x88c35b8af50a0e)))) (q (q (q (w 0x17bc274855a966f 0x72c5124b478bda 0x10ac30c41cb82ae 0x27dc524895e976b) (w 0x17d45da4bb79322 0x2f3e09881589777 0x17a240cca051031 0xd1a5eac4e90a9e)) (q (w 0x30ea5f9c6910d3e 0x2c08e4c1d86d6 0x10bc56c411d8026 0x88c5128523024a) (w 0x308640d85c095b3 0x10ac2934c298f02 0x2db442383649877 0x4dc19a836498a3))) (q (q (w 0x1bac39180f698a7 0xdac59447238446 0x2bb425484449653 0xb141234c7d884e) (w 0x246c3f98866990f 0x1782647c5410262 0x325e4d68b5996b2 0xa5a210c4210a2d)) (q (w 0x6c42f4cb784ea 0x217e45580170022 0x1c8a25dc4bb0bd9 0x33460988137027e) (w 0x335627285a30bdd 0x335e26b85c70bdd 0x21a43828a2710c9 0x15240768ca310e6))))) (q (q (q (q (w 0xc1c1708cac99b3 0x7ac54281c70392 0x41444d8c0a838f 0x4ac2de852485c3) (w 0x302e3e88432950b 0x32b609581fb02b5 0x2c8a37ec6fd10d1 0x88c59f4b238446)) (q (w 0x7ce11181f2967f 0x2622130c22304c1 0x88c37549898446 0x2611180088dd7) (w 0x1bea377c2230ddd 0x88c37846fb8446 0x1bde11186f68de3 0x1df23bdc2230ef5))) (q (q (w 0x88c3bb477d8446 0x1c2611187088eef 0xab238fc2230e3d 0x88c5eb42ad8446) (w 0x1d16111874497af 0x49a5fdc22317f5 0x88c5e341278446 0x1636111858c978f)) (q (w 0x2f9207cc22301f1 0x88c5ca4be58446 0x26a611189a8972b 0x30e2648c2231921) (w 0x88c64d4c398446 0x88e11187529937 0x1d4e07d8107137d 0x337e37b876304dd)))) (q (q (q (w 0x33864c986231329 0x2142671c6f70ef5 0x326c23748518de2 0x1804246865899cf) (w 0x8e435a85f5161a 0xb7c16b868699d3 0x1a1e375870a85af 0x1bdc3ab470b80e6)) (q (w 0x158c6654ceb848a 0x332e53c87a717ae 0x72a630c5f518c1 0x33be0738ced8262) (w 0x6c008801710a9 0x138c3414cf193f6 0x1bec2374cf38cc2 0x1334213843e99eb))) (q (q (w 0xd9434f861a899b 0xd1a67bc7a31586 0xbc14c4cf98472 0x14f42914cfb853e) (w 0x1f563ea85fe99fb 0x33aa67fc5351449 0x34061a18345004e 0x10ac2168c9b0f19)) (q (w 0x1ca637787289a07 0x72e0fd812b0395 0x341615782b90775 0x1f8a683c0c70e45) (w 0x32a2684c5b90b6e 0x275a654c6b7073a 0x255e4ab89c70a8a 0x37c685c3fd19e9))))))) (q (q (q (q (q (q (w 0x14f45ba850101e2 0x10b421384f10d4a 0x18d631a85e09a1b 0x105c08785530a31) (w 0xcb409883629a1f 0x193427486829a23 0xdc3054d138c96 0xde32584770c12)) (q (w 0x10ca23bc5410d71 0x21ca68ac7e30f9a 0x2452599c91b1666 0x4f44024d17989e) (w 0x1e6e3cd82869a33 0xd9a68dc26515c5 0x56a68ec2650252 0xfec2814d1f83f2))) (q (q (w 0x348e53c85009a43 0x172c4f78d171331 0x345e32686e10b6a 0xa1a647c265191d) (w 0x3443004d2584ca 0x302e37d8c0a81a3 0x349e1b286a118dd 0x1822694c64b0dad)) (q (w 0x5ca64cc60b1932 0x4343d74107820e 0x3fc1fc47af81fa 0x34ae3728a1881ff) (w 0x27ea696c38f06ad 0x12a467a4d2f8dd2 0x10fc06384870ac2 0x141c28085230a4e)))) (q (q (q (w 0x26e432084f10802 0x15ec2c287e28c83 0x17ba4dcc6f10e46 0x1ba450a4d318b3e) (w 0x4c45d28c6e9a67 0x219c51688730f46 0xa2e1458356974b 0xd9a69ac3c70e89)) (q (w 0x281269bc8d90a42 0x1f6c21f8401006e 0x17844f089d110e2 0x14f4694859d13c2) (w 0x132c31489ef0856 0x27ec689868313a2 0x193437286e91432 0xde50a8a0d0c96))) (q (q (w 0x2d2a586c4011619 0x1a1c0384b4b8856 0x10c409f8b568d0f 0x344e31c803696af) (w 0xc340378d251331 0x245269cc771141a 0x1b842e589990792 0x1c0269dc64d0782)) (q (w 0x172c4cc8915027a 0x27bc32686e10b6a 0x2f2e5e583608e03 0x219c69ec7a31586) (w 0x15444f085e110e6 0x26641eb82651596 0x28344f782bf0576 0x14f4380842b1a76))))) (q (q (q (q (w 0x2992380ca0d13de 0x1b9450c8d3f8b3a 0x34e4439863513c2 0x18dc4e8870111a2) (w 0x188468989670d02 0x34cc4fd89ef006e 0x1a066388d2a8c6b 0x34dc64747018c96)) (q (w 0x2b0c43987a304ca 0x28344cc8d1390ce 0xb4269ccd3b13de 0x13c44d68505023e) (w 0x1a0634089e085a3 0x22d42ba85b505a2 0x8742aa80831512 0x29e45168d3911a2))) (q (q (w 0x192c35c886910ce 0x1a02168c6a713de 0xcac31f82d10a66 0x192c15d82b512ce) (w 0xad650289ef0c42 0x27bc29e863d13a1 0x110c031864085a3 0x2db42008c3b0082)) (q (w 0xca44e888ab0856 0x1c044f084f10c7a 0x29e45168ac30fb6 0x1ae4434886710e2) (w 0xdc31082b505a2 0x283469989fb13de 0x285431a8a050d4e 0x18e1308282806f)))) (q (q (q (w 0xad65168ac31695 0xd0a168c77d10b1 0x18b43e046358462 0x192c2d286d68c83) (w 0x1c0653b83428d03 0x1f0611c86b50685 0x1c0611c86b50e01 0x17fa4d6c3c11a21)) (q (w 0x2ffa53bc603186a 0x18725a5c4010af2 0x1bdc5fd4c3584c2 0x8d418a82889a67) (w 0x2f0e5e184d49a73 0x350609280db02b1 0x350e11d84090c05 0x99e133843111b1))) (q (q (w 0x82c4fd84ef1155 0x13a44e84d45841a 0x28542a5854d13f6 0x35263728a149a8f) (w 0x21cc1c787bb07d5 0x27bc4f085e1182e 0x22ac18d8d3b18e2 0x352450c8a1509de)) (q (w 0x3514342862112ce 0xdc325864d0d12 0x286650a8d2f11a2 0x1ac222842b13dd) (w 0x351c26584ef1156 0x1ae443887db1a5e 0x27445068a050d4e 0x188431e86391a8e)))))) (q (q (q (q (q (w 0x193450c86850d12 0x234450a80370c96 0x234603784469157 0x28163bb82630de1) (w 0x2866092812f0df5 0x34a260bc3c10dc1 0xe3c36e4d298b3a 0x34be28283450aea)) (q (w 0x4c401e803b1a4d 0x17b4275855a9a4f 0x11437d4d458bde 0xdf61be81869a8f) (w 0x21a43828a791a5d 0x118c278853310e6 0xcb450a86ab0c96 0x192c3268b6e88c7))) (q (q (w 0x1d43d74b6f806e 0x5ee455817702f6 0x283421582651795 0x2b0c43987a31a76) (w 0x266450a85e110ce 0x28545b78d2a8f5f 0x47c1b5817a96df 0x27443d78c3b12ce)) (q (w 0x8545658a0d09d2 0x219c5168d1707ae 0x278427885330bc2 0x22ac15f82bb1a52) (w 0x27ec5b78d2b142a 0x1a0447a417b942a 0x27844cc832d1952 0x1c1469588ab0aa2)))) (q (q (q (w 0x260435586b910e6 0x27ec2968a1502f6 0xafe04389468577 0x8642d28cc31229) (w 0x3cc3d188f51112 0x27842f0846310e6 0xcb450a88ab1a52 0x26044fd89991a56)) (q (w 0x27bc15d8a1502f6 0x18a466e89d082f7 0x285401b864b0c9a 0x28340bd862113f6) (w 0x5ee34b861a806f 0x41a15dc06d0889 0x1ba401b410780f6 0xf0c3bb4037942a))) (q (q (w 0x192e1358b5688c7 0x193612e8231052d 0x8e42fa82c70509 0x1a0612d829a858f) (w 0x5623d7c2350ef5 0xa1a455c05b025e 0x10c68348f5808a 0x14cc2788c970a46)) (q (w 0x142f08867145a 0x7ec0958ccc922b 0x2606279850092cf 0x286437d84310a4d) (w 0x10342b08bfe9333 0x28424e8c7c708de 0x27dc4f0c8f1159a 0x2f1c1c0878a93df))))) (q (q (q (q (w 0x196435f85ff10ba 0x266442685f515b2 0x13c451680db01d6 0x101c24885008703) (w 0xa1c1c082608923 0x28b451281511a72 0x26721c0c0db01d6 0x169447049fb8dca)) (q (w 0xfac0f785ef13f6 0x1eec19c837b06ee 0x12d40a78b38941b 0xde43f183eb085e) (w 0x1fa62b387e906fe 0x185c5db84e91419 0x54c0a782870a4e 0xce41bd837707d6))) (q (q (w 0xe042da87e910ba 0x21cc3b887bb0876 0x17d4248833b145a 0x14cc4348a79144e) (w 0x1bc437b86a909e2 0x219c561826701d6 0x39c37289ef0bc2 0x1dd442e415381b6)) (q (w 0x54c155c6490556 0xcec27886a90012 0x99c2fa80db01d6 0x27bc2f088671586) (w 0x19ba0a9c0e70dca 0x9ec3fe88d90962 0x213442c8bc5125a 0xedc36e42ed85da)))) (q (q (q (w 0x238c4e085750c9e 0x185e3548bbd123e 0x185c36ec99905d9 0x39c4338ac3145a) (w 0x17d424880db01d6 0x17844348a79144e 0x1dd635484f10a66 0x24623f4c66f0c35)) (q (w 0x13a42f78a990b96 0x19bc0f788e1176e 0xdec1bb82a907d6 0x11a42b1885d0672) (w 0x1bdc40b88590b16 0xcec5618a2d1332 0x2032471c5f50aea 0x12bc2c585c10f92))) (q (q (w 0x49467f852718da 0x28b443987bb11c6 0x122c1f7896710ce 0x13c428384090a0a) (w 0x14cc2f0886914f2 0x158c42e47c98d52 0x2f2413e87fc91c7 0x99c3e4491f8c8a)) (q (w 0x1f262f088671586 0x283656c842f17b1 0x286400482ab08de 0x80c2bd8ccd024a) (w 0x17d413386e50f92 0xcec4338ac3145a 0x1024282848b07de 0x21a453c84f10a0e)))))))) (q (q (q (q (q (q (q (w 0x1f2635485330bc2 0x2d1c55485c91701 0xdc10883b70de6 0x2d5e3728a10942b) (w 0x28562ba84fd142a 0x85c5b7c5cb1929 0x57403488a7177b 0x244c50a88f10406)) (q (w 0x21cc39c87c913ee 0x13c4282857512ce 0x14cc2f0886914f2 0x82c03947c98d52) (w 0x1f263e48952942b 0x31b42578bc11259 0x350467f85270502 0x21cc39c86dd024a))) (q (q (w 0xfbc4338ac3145a 0x141c20485050916 0x17844348a7909e2 0x1f8a36ec6a90a66) (w 0x2437882ab141a 0x28365618a2d09e2 0x2624365833710b9 0x149c14084af125a)) (q (w 0x28340928d4119fe 0x17d413386dd0af2 0x28b451388730e72 0x122c1f788671586) (w 0x13c428384090a0a 0x14cc2f0886914f2 0x162a140c30f0d52 0x1f2219bc7831026)))) (q (q (q (w 0x172c5a346dd829a 0x229c4fb8913042e 0x13f436e831b0502 0x15d44b3833b029a) (w 0x21a453c84f10a0a 0xa0635485330bc2 0x286463688170b15 0x219c51685270a46)) (q (w 0x1414283848b07de 0x1b764348a7909e2 0x116c22c84e90ab1 0x229e234858a8f93) (w 0x5741018a9911cd 0x14142ba88730e72 0x29e427885330d52 0x17ca5e0c5e110d2))) (q (q (w 0x2f045a184ef042e 0x15d42fc86e51716 0x13f40a6855b0a0a 0x10044e489671212) (w 0x21a453c84f10a0e 0xa042f086a90a66 0x2d0e372858a8503 0x1ca140c6e90501)) (q (w 0x254a5e0c46f0e22 0x2b345c542818502 0x17e40a988e11392 0x54e372828101ce) (w 0x23843728acd1339 0x54c2804bc59322 0x21cc3b883810ac2 0x1b9430b8a0d08da))))) (q (q (q (q (w 0x2b0c13380db01ce 0x289c248828101d6 0xcec2fa886914f2 0x178443385330d52) (w 0x1bc625415389e2 0x54c37287748703 0x21c43ed83810502 0x23d20a9c5330bc2)) (q (w 0x286437d852700b6 0x39c4f089908703 0x1dd632382aa8c2f 0x163230bc6e50c2d) (w 0x10b449e8bf50ac2 0x13c42a3840115ea 0x1f6c4348a2714f2 0x23d625780eb10e2))) (q (q (w 0x1ba414081530c2d 0x11bc5a5843282a7 0x311230bc6fb0fa2 0x23744f0c95f159a) (w 0x1ba40a9828101ce 0x314c3228cf482a7 0x1e02140c2651492 0x314c3e5827d1792)) (q (w 0x349c1408c0b0866 0x31b424584010812 0x1aa42828507179e 0x29e443987390f46) (w 0x145618869144e 0x14cc2788c6f095e 0x219c516813119fe 0xf1c17a47cb8bc2)))) (q (q (q (w 0x99c6898a490de2 0x185a506c8671586 0x100447a893d17ea 0x289c53c8c0b0a8e) (w 0x12bc43887db10d2 0xa1a2a3c0db01d6 0x98c02d836707ba 0x36c5068547025a)) (q (w 0x1e8c35487cb01d6 0x1443987710e72 0x14cc2788c6f095e 0x219c516813119fe) (w 0x349c5e043dd8bc2 0x122c20084090416 0x141c51d8bcf18da 0x12bc00286a90a0a))) (q (q (w 0x33fc29984f118de 0x34244f045478262 0x17d421884910de2 0x31bc0028a270d52) (w 0x4c467f853309e2 0x39c46e80db01d6 0x219c51689650a8e 0x1e8c39c886914f2)) (q (w 0x54c1ee85e110e6 0x24e4566896a8c2f 0x1584585846f12be 0x1437d8c0b15ea) (w 0x14cc2788c6f095e 0x36c075813119fe 0x25942a380e711ba 0x21a453c8867145a)))))) (q (q (q (q (q (w 0x178443987a30e72 0x151e30b815307ba 0x1140ad83e106cd 0x4c463785471a4e) (w 0x1e8c39c8a2d02a6 0x13c42f0887310ce 0xdec19c41538a66 0xa24174827286f7)) (q (w 0x12bc3bf4547850a 0x31b42c586dd101a 0x13c428285070916 0x2c2a30bc86914f2) (w 0x17542dc8ccd1432 0x13c429986a90a0a 0x23d62f0886914f2 0x286437d805b02b1))) (q (q (w 0x27860228284927b 0x2836097805b0a4e 0x8040fc837d0de9 0x1bec0398123066a) (w 0x349c237873f0e22 0x31b424584010812 0x14142838a3b179e 0x13c463784af0d52)) (q (w 0x1ce0988cff0a66 0x217412382a50671 0x1d743ab85630a8e 0x1e3403784271352) (w 0x286427986ef0dee 0xfc409781250262 0x26a62458a2d0a46 0x2d2e4c9844111c1)))) (q (q (q (w 0x2f445e0c3e90511 0x13cc5e3c0230056 0x26a25e5c3f10856 0x49409880090eea) (w 0x28b429183f1025e 0x2f2e2458bca9353 0x141c5e58bc71351 0x1ce419d86a90a0a)) (q (w 0x21a453c88730ee2 0x28b427885330a46 0x4bc09285e110ce 0xa8c13949a9992e) (w 0x151c6438247050e 0xb341e883ea9797 0x321c12382a50546 0x39c5a589fa87a3))) (q (q (w 0x325c09881531352 0x2fa4254846e9353 0x286400484f30eea 0x1484092813107de) (w 0x1dc40158bc097b3 0x122c5ec8bd10046 0x1f6c2838c6d1156 0xcec0a9886710e2)) (q (w 0x1aa428288730e72 0x21a453c84f10a66 0x2f425e0c9a90bc2 0x13ac2f74bff87d2) (w 0x2b844e789f91152 0x19403481ef0baa 0x56466684af00de 0xfbc2458bc10a4e))))) (q (q (q (q (w 0x14142838c6d0aea 0x54c29984f10d52 0x21a453c88730e72 0x16d42f08867145a) (w 0x34245a148a99352 0x1bac40686f101ce 0x13c443380090eea 0x4bc07580db0d52)) (q (w 0x17842b0833b0262 0x11842be85c09687 0x4ac4d485611686 0x3ac06d86ef1036) (w 0x13525a1c12f1152 0x2fa41e882890636 0x2f6468484f308d2 0x1eb437885210256))) (q (q (w 0x1d5c00487750fde 0x4c409786ef0dee 0x4ac2e044d58676 0x1ba409786ef1036) (w 0x140426a846108ca 0x14cc27886a91686 0x1dc43dd886702a6 0x1f6c4348a7910e6)) (q (w 0x3ac4d485e110e2 0x22a40a8814f01b6 0x321c506414f800a 0x5463ac83810df6) (w 0x1d5400482471419 0xe0651682a70eea 0xfcc0a888230b81 0x1dc407580db0d52)))) (q (q (q (w 0x12bc19d815310e6 0x219c516814f0a4e 0x22a44d4856109e2 0x26a42e985330bc2) (w 0x22bc10d8b4689ab 0x264c53288f913fe 0x1eb63f3885c8eab 0x160c65680690ea9)) (q (w 0x53427e838108de 0xfcc0a880e70e72 0x28b407580db0d52 0x1784439877110ce) (w 0x15d427885330676 0x1bc68e8c0a8eab 0x7ec65683c9025a 0x158426a85bb0eaa))) (q (q (w 0x12bc2da87390f46 0x53c1f989a90a4e 0x22a407580db0d52 0x17844398867145a) (w 0x1356278853302a6 0x1bdc3ae87571795 0x10ac21687558dde 0x170423289d100de)) (q (w 0x12bc4348a790702 0xfcc0a888230a4e 0x28b407580db0d52 0x1784439877110ce) (w 0xa221c0c4f10a66 0x21741998bfb1862 0x10ac216878d0dee 0x11942b389d100de))))))) (q (q (q (q (q (q (w 0xe041b885c108da 0x149c25780d5029a 0xfcc0a888231352 0x22a407580db029e) (w 0x21cc3b88867145a 0x21a453c833b02a6 0x14cc35484f10bc2 0x3494643828482a3)) (q (w 0x1bdc605875704ca 0x54637481508703 0x264c4c586370f91 0xfec212814d09fa) (w 0x21a453c850100aa 0x13c44338a2d0a4e 0x1ce4656806f0d52 0x283629985e110e6))) (q (q (w 0x302c50682651719 0x544656806f00b6 0x1ce43d1815309aa 0x22a406d80eb10e6) (w 0x149c25786a907e6 0x219c5168533029e 0x16e4d484f10bc2 0xa1a0a7c5eb13f1)) (q (w 0x254a0a8c285190e 0x16c64b83f38262 0x8c21e84f289ab 0x8c21e8ae09153) (w 0x26a62938159095e 0x23d42ea802302b9 0x141c28288730e72 0x17844348a7909e2)))) (q (q (q (w 0x26a247ac6a90a66 0x54c26a8c6d07e6 0x21cc39c896512aa 0x141c2458867145a) (w 0x13c429986a90a0a 0x16c2f0886914f2 0x33fc63689a882a7 0x13c428285070916)) (q (w 0x118423285c089ab 0xd4c1db8c44941b 0x1bbc6104b4386e2 0x5345a14bc1895e) (w 0x54c07388dd01aa 0x2a644b5405b80b6 0xd041cd8ce882a7 0x11a4605896d0472))) (q (q (w 0xd025a1c3f10b16 0x1b4666c82390da2 0x1c1420086e51685 0x122c0978131144e) (w 0x29e435485050a0e 0x24f4426881710d2 0x28b4278852307e2 0x1ce464b812510ce)) (q (w 0x68c29985e110e6 0x264c532899c9843 0x14140988c318aea 0x325c2f0886914f2) (w 0x1b9435484f10a66 0x247c2374c219842 0x2b0c4348a271816 0xd0248fc3f110ce))))) (q (q (q (q (w 0x25b4622c239073a 0x4c451387051686 0x205c09785050916 0x148c1f8893d109a) (w 0x325c0928867145a 0x141c20088730e72 0x17844348a7909e2 0x237a49ec6a90a66)) (q (w 0x1c1449e8b750da2 0x14cc354850510e6 0x17844348a7909e2 0x80c470493d9842) (w 0x308449e88a902ba 0x49409888730e72 0x148c1f88c97025e 0x141c2458867145a))) (q (q (w 0x13c429986a90a0a 0x2f1c2f0886914f2 0x14cc27886a90a0e 0x29e443987710e72) (w 0x25b2097c5e110d2 0x4c4097893d81da 0x216a097c05b192e 0x1f2c4b64b438036)) (q (w 0x190c1ce86168f97 0x1c1466c82390682 0x1aa428383ef10e6 0x21a453c84f10a66) (w 0x26a25bac7cb0bc2 0x22ac516897f17b2 0x80c0ae49a987de 0x148427986dd00de)))) (q (q (q (w 0x21cc39c88ab024a 0x1414283848b07de 0x1b764348a7909e2 0x1924323833110b9) (w 0x149c0ac84d51152 0x2dd44d486dd1153 0x21c43ed8867145a 0x31b443987391156)) (q (w 0x1414283848b07de 0x29e427885330d52 0x1f2a36ec5e110d2 0x141443987050da2) (w 0x1b7427885330d52 0x17844348a79025e 0x53c23746d180b6 0x57426584a903de))) (q (q (w 0x10ec0378be90ab6 0x4942908a1909e6 0xfbc45585b5029a 0x28b427e89a91152) (w 0xfbc2ba8c6d1156 0x13c428285070916 0x1ce429986a90da2 0x219c4348a7910e6)) (q (w 0x16c2f088710fb6 0xf7449e4125825e 0x53e52886d6825f 0x25e457b89850b4a) (w 0x16c37280ed025e 0x5c5a14125824a 0x1ce45ff412f8022 0x3ac283802b0512)))))) (q (q (q (q (w 0x14cc4348a7909e2 0x178443987710d52 0x196374812500ca 0x4961cd823d0681) (w 0x254a1eec03d1429 0x1ce43d1887100e6 0x25544338a2d10e6 0x17844348a7912ca)) (q (w 0x19402d895101da 0xfbc1f984d487df 0x219c51688730e72 0x2544076896512aa) (w 0x17844348a7900ca 0x16e354853300b6 0x23244588acd11a9 0x2b344ea43ef9176))) (q (q (w 0x7bc1f9ca8911ce 0xce4176837707d6 0x33437b86fb06f6 0x27bc56185f510ba) (w 0x10c2458575000a 0xce61f78a2d0a46 0x23b41bbca9913fd 0xce62ba833906f7)) (q (w 0xfac0f783f306f5 0x2fec14182350756 0x99442e835b0666 0x1bdc60587a90bea) (w 0x15d40028339026e 0xfbc51685230086 0xe2c0088b428673 0x86425d85f316a2)))) (q (q (q (w 0x2bfc4c288df0aaa 0x15e41f7833912f2 0x11a42af85630af6 0x16c29984f10d52) (w 0x1dc43dd8867192e 0x17e42ba85e110e6 0xce601b84010812 0x23321bdc1371179)) (q (w 0xdec37d846f085e 0x14cc2918043000a 0x325c02d837b89e2 0x10244338a2d0916) (w 0x29e428285070672 0x14cc35485e110d2 0x9ec1f543ab89e2 0x2a243fe892d03de))) (q (q (w 0x26444c5866f0cb2 0xa94154839306fe 0x162c2fa885d1996 0x213c09b80cd0866) (w 0x1bec3e6880d1092 0x11bc3f1877f0f02 0x2b0c43987bb000a 0x1414245857510ce)) (w 0x141c20084090086 0x13c42f0886914f2 0x23821f9c6a90a66 0x6d1959a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(24,7969880750134456926341),(25,9335079425378516115624),(27,235),(35,128450951049373550557331463),(45,6198651001501764984857),(49,3300654586388159899674493626128887334977028100),(50,50779349004302458756079641),(57,2630018293968935261291329570106953346507667367636290969620),(60,7416248718502241697832),(62,1031448023216103557),(68,2048751176628746425861783922286597),(75,7563957791726800871560),(76,1013428677374107793),(77,38884340957047103400135936313234882695),(82,1071978769588535454),(87,557139212270719285252192338054),(103,130869245464505973024653331),(104,2353026940507877404979661744947236),(124,207993875794555023565875363844),(127,64382642428287602228510852),(131,55616823422432118175875205),(138,139103321948317),(140,959367887847760005),(142,954862087519248519),(144,84628054382804577703632915),(145,1396149973036507155),(146,1387164214124453908),(147,8052809885671217246535492279984153),(150,84628054247701536751951879),(151,8634058124478226268212),(163,10604445847),(164,232759024658503399257558917151),(165,10604437637),(167,9335043392179423445044),(168,6004316231099598000573751083728900),(169,8117382636334270611496),(189,13208422760010325221414),(198,103366643671197),(200,999920078253432979),(201,16980418653),(206,1544768760739938326),(207,4503234731599910820776388678795406),(208,12581075788782494711816),(219,837758051981418645),(227,318541185977412686956187226029941211709588),(229,28413003779760657392672788),(249,3166850113202627131669033295454382120826470417),(273,28317776298909169624835092882556359134184931999748),(274,93393799624234754296659988),(275,118761550553109),(276,139095536541757),(277,1139538264174731440),(279,1139542110049312935),(289,10773132750418941878276),(290,10773348923201055662084),(291,10773348927599370608644),(299,810742502202318980),(300,1026915284316102788),(301,1026919682631049348),(304,2150190453584585897409895756611588),(307,108203325431501441642864647),(310,7261830578286269596025549368918022),(311,10847144907794660253702),(312,10847144912192706764806),(313,10847144912193109417990),(315,11678310534),(320,32704555890997843541900107150508521062232009785348),(325,6936809037163536916628),(328,846776247090577545),(341,8377625553402365002764001074380818),(342,1806001728584532012),(346,1022569908321500267456127115302),(349,812120101089506725772310945809),(351,8302007721203017785497),(355,4828598669015099560052797649971023293461110822),(360,1652879341253935148),(362,130870204740245898366582796),(363,1071984268623061157),(365,130857454665901),(368,65289853472986468395065491),(373,59488956659663841706005026728650768388),(374,555400308283101351135725793462066700754985),(377,1396146124410445839),(378,217710752022574),(380,130870278536229392593764366),(411,2515281263158786803703400460992540),(412,125723578624868330135739997707016773824191815104233513),(416,1387141674136010772),(421,689132664657707060),(422,9335115478367810822325),(436,1785067471473744778998824801976342),(442,1022661787384852826866206785586),(443,8265132236456240054368),(445,3813634340734548092213164637828345942279118852),(446,10404369016175280226331),(448,221502997016559089918075834167429225614762821153767428),(450,130870721258093759498174490),(453,8634089656273023344775),(469,15347462213323848938796505595096399825287936024596),(474,16980025517),(488,53175570360637804227982111391946620932),(494,653654104027051669067353104388),(502,16980345037),(503,5608368697541545656344),(505,937980069879663059064502827991879470800211792620563914772),(506,213861857525859),(507,887298196832829572),(508,896305396087570564),(517,93091568209844249846513669),(518,11953940561512800755716),(521,70125667467949770584162437),(527,954875284611965060),(528,68916889244805179399897220),(529,1026937276964839556),(537,12027736546106405347334),(539,13423403142),(540,13826056326),(544,139103590326429),(561,14610298722576773791788),(567,15053020595190753755202),(569,923326993851793540),(571,13872496542763149090841),(572,932334193106534532),(574,1135034664748851407),(575,986377388634980484),(576,119860593524899),(584,59157542118927522824365464420080042061),(585,126035128835749417312296977),(597,13208337187768711651407),(605,1013430876934627488),(606,14027448510),(614,812120101421584155593287475268),(615,122407650373614628820762655),(617,262470492148165809933201719312),(618,31243389005767326990110817325065854118865691394068),(621,71939277553794800009076881),(627,127557242003632),(633,247610980104290664207699984388),(637,5132033972484511095380677769854996),(641,12544200349672429617172),(645,16980344893),(647,125359158239381),(673,3579051193653321211926),(675,6004321182859828938078344638955526),(692,1270082716897075218),(693,126035018123768025208995866),(696,11363716799950899027988),(708,2454458795566284406086258470862868),(710,168797668150216573936684183442075429158916),(752,1693419987324821589),(763,1031441426146336915),(779,282116219975437036571977756060343066009876873624059908),(794,11363937507119301304370),(800,255046176864326375480163336233),(805,886468435123296014099766763527),(806,6789194545577391874085),(811,1639370194458083372),(812,1639378441399271468),(820,1135037413527748780),(822,201218077802574),(823,201218077605934),(832,4706083583113257583045430704406660),(835,178283313818643190094904737796),(849,15790962430028167135282),(864,1751968433023172666),(872,1139534412930007068),(885,1751936540138848260),(886,3481897),(887,1769950938648330244),(888,1787965337157812228),(889,139102919237789),(890,129660319644891343849947155),(891,1823994134176776196),(892,3318039),(893,1842008532686258180),(894,933439434455684003739049041988),(895,3514711),(896,11474329710398611537961),(897,3514653),(898,3547445),(899,1860016886029533206),(900,1751958533056086060),(901,178283314408939000453610389508),(903,3252489),(904,3350793),(907,3318031),(908,3350799),(909,3481873),(910,3547409),(911,1769972931565568044),(912,126034501461787381667758092),(913,163423802254450952530827460612),(914,3219733),(915,13208337187768711176199),(916,163424406791147737239764647940),(917,3252503),(919,9297848145814540156980),(923,3514649),(924,3547417),(927,3350811),(928,3416349),(929,19275672131039408277628379748389519372),(930,262470492037476332793191841836),(931,3547421),(932,16783410208714565355257269412828520470),(933,3514655),(934,3547423),(936,3219749),(937,707149264137011320),(938,3300651863796856685990537217635618789364121604),(940,3350821),(941,3186983),(943,3252519),(944,3285287),(946,3350823),(948,12581143384562709635110),(949,3449129),(950,2109588490735310590562870363340808),(951,2109588500407897883224606415044616),(952,3547433),(953,128452353101016640017170444),(954,1022659369311812125328492888082),(955,1783483730447679532),(956,126035017979635242799349786),(957,1819512527466643500),(958,1842030525603495980),(959,14352044320389790793794),(960,14499618272979467206722),(961,14794766178158820032578),(962,14942340130748496445506),(965,124826092304153396034289690),(966,224307217989731),(968,2531609),(969,18740564052032768300023828),(972,1026930671908069381),(973,11474343214599618478088),(977,3547447),(978,222108194734179),(979,15385134060406556999730),(981,3187007),(982,8377635459340862966433185314324530),(983,122105418945716624359235621),(989,3547457),(990,3187015),(992,11363649245956354228265),(993,3285317),(994,3318085),(996,70125519862468134890045576),(999,3285319),(1002,19275996696640531701773550594036367368),(1003,3449161),(1004,3481929),(1005,3514697),(1007,15938536382617843548210),(1008,1801508028924248122),(1009,14610298737421724516418),(1010,1837536825943212090),(1011,1819522427433730106),(1012,906280311455140562511805661222),(1013,3219805),(1017,124825059259460919339827222),(1018,833250051756556328),(1020,3514709),(1024,101167217877140),(1026,17282053251296826546188019068156821526),(1028,3285359),(1029,3318109),(1031,3318111),(1034,756685010740740136),(1036,1026940575633997924),(1039,900800198816596040),(1040,981901280825409620),(1045,1134987379439861884),(1047,80273342496854),(1048,80273342496822),(1049,80273342496870),(1051,2810167),(1052,3481957),(1055,31133566412661804285370376),(1057,3481959),(1058,8302025743848334500000),(1059,2941239),(1064,1652857348336697348),(1065,684627416702812184),(1066,1008886589873487968),(1069,810728206269186100),(1070,15237560107816880586802),(1071,981897982155816976),(1072,1139531116745236680),(1073,31133566489239492302766102),(1074,881506399244266231986032812052),(1077,3449209),(1078,8301827554674377588872),(1079,12416385065),(1082,1400653572999610400),(1083,3209981195945246973981),(1084,107598382910851808959569961),(1085,126034354072493372836585513),(1086,138548934582325),(1087,1031448024021803144),(1088,119860593524856),(1090,3121473),(1091,10330573013989154013204),(1092,1396163716932059167),(1096,1013430876733251744),(1097,1062977069301235887),(1100,1607851595210227800),(1101,1031425481885687956),(1107,105181121531399714988720156),(1114,1013431976445812881),(1119,11474424316780132057138),(1120,1053966022829768839),(1128,812120101089506725772176728089),(1132,13208413748962578186278),(1137,124825870961239459784966194),(1138,36573843362459620236214292),(1146,20106723629185687782493006037950603284),(1149,65289410611503914898604180),(1150,711649014467035166),(1154,123709823869082),(1155,65289410566464070132859025),(1162,20106683039604657009802977272479784964),(1165,1693419987123503145),(1167,2501314838182221423934107078978386986882153402236246474756),(1169,1031423831812808851),(1171,118761551200325),(1173,299612924825381814909878575133),(1174,4464598511229095051300),(1176,10551960978765486694414),(1178,126033763704625420093005844),(1180,126035128849273411341033549),(1184,139102985756733),(1186,1026932878649892999),(1187,8302007721203017785480),(1188,574473094970082794893888102536),(1190,3468235611326772363289),(1195,116561655308377),(1203,299616552193149982701286268948),(1208,125358553636981),(1216,31058203372631436463359943398578107975207581958148),(1219,128108407095337),(1220,3969690553638714945877731433676775144420655140),(1228,67963718123630520544414784668303507460),(1231,2352977417163207235222985291218964),(1232,810695766582026292),(1234,900818887359651892),(1238,11437841561061196996633),(1239,127557309161648),(1240,138553766912117),(1241,65289410570967669760229511),(1242,123709823844559),(1244,144295177574126863061208438789530416365572),(1245,125356406153333),(1247,80273342496888),(1249,8412616116501197168692),(1256,37272083036530407170863817060828954498457099845636),(1264,89464347894028006462652423),(1271,815219709120872476),(1277,16912425014),(1282,17613609726801645310645872814238875652),(1286,1576312652513779742),(1294,103366958043230825345597513),(1295,103366958043227526810714191),(1296,1139532216054775836),(1297,6936804533563372576901),(1298,12617996333166656921622),(1299,3416421),(1300,232759326963731751916120752136),(1301,11363577188362450542617),(1302,3383639),(1303,2810185),(1304,3383607),(1305,217896187293743957622208512008),(1306,217903138875537731510903971862),(1307,3416445),(1308,131401304367238),(1309,84628017489329074735357972),(1310,9298185943824139755625),(1311,10367493556174091599894),(1312,232759024547822918320613670929),(1313,12617996333166656643094),(1314,11437373172956055117855),(1315,841837009925958029095454613524),(1316,13208364209366676987945),(1317,103366367693365725098336287),(1318,972894630990749829),(1319,1387154318519672857),(1320,1067452076055625780),(1321,1067469668241670228),(1322,68010047175512486482985096),(1323,13208364209916567396422),(1324,977347095474798616),(1325,977365239832772680),(1326,977347096280104984),(1327,990910679572979865),(1328,2810197),(1329,11400556238304780271652),(1330,16980418780),(1331,1013431976714764489),(1332,8560262140434176311432),(1333,2352992273350557568511282491457556),(1334,8560118005452407636102),(1335,833265447134494760),(1336,139102986346669),(1337,977365238222061640),(1338,2941271),(1339,59156568563266547544185103954687098884),(1340,3416405),(1341,70126147119328882098487432),(1342,1391646373744869408),(1343,8117540287063462060180),(1344,8412724170455587283040),(1345,7221082576898040891447936035889250),(1346,103366515280836811043364889),(1347,8412616103304641421340),(1348,1013430875927609497),(1349,8006589573650897764380),(1350,11363739315200122454036),(1351,139103590645948),(1352,959370087072440467),(1353,287228385538451353318900097044),(1354,70125040170545079710187655),(1355,35062058772539289297477652),(1356,139102986346653),(1357,833250049474854952),(1358,6198817625339981004823),(1359,1139529467276009620),(1360,833250047327371304),(1361,574473094970082794893887996036),(1362,3416373),(1363,139102986543292),(1364,139101979771037),(1365,10367592619970448998420),(1366,2793781),(1367,12581201904967103053844),(1368,2352977417163207235219136799080468),(1369,217903139613466042355362856980),(1370,103065206253218178899132484),(1371,19275915559573569796066474858350149652),(1372,725165861937872926),(1373,1044936279962443912),(1374,68009493773195773224362132),(1375,120960574455877),(1376,125352446599209),(1377,3383655),(1378,1139541563179573456),(1379,905298849701363728),(1380,139103322153148),(1381,1013428677374107801),(1382,139103321890973),(1383,1071984268623323333),(1384,70730462455180858096132256),(1385,1337603178216423456),(1386,8560302678878136598664),(1387,1044961021927170212),(1388,255924466300154080670860513064004939239076029249142788),(1389,8302025743848065728657),(1390,9335106447525834768546),(1391,11363716799950899028004),(1392,2150183033198643116711202311913476),(1393,1396149973036736550),(1394,9335106447525364908189),(1395,846777897163399315),(1396,89464348029142593159110694),(1397,102762273731957281459183645),(1398,12617996333166656921670),(1399,11474298200596664598550),(1400,76171108339870595209101516),(1401,217903744076384856869003640854),(1402,102762421323925919114084425),(1403,810733700538114069),(1404,130857723297873),(1405,76171108339870595208839340),(1406,67102393593621030745907350),(1407,8412616116498780954676),(1408,1026930671908069430),(1409,11363577185613537116185),(1410,8633927506343123763357),(1411,999920078253449373),(1412,120960977199261),(1413,123314344747336099095494722),(1414,881444743842984925567394422825),(1415,12138353934861957513224),(1416,2793753),(1417,26297272838392927807021076),(1418,12581075792630986752020),(1419,2352987321590326626475598363672596),(1420,10330847766002486419478),(1421,1396146123605008409),(1422,711616573504430103),(1423,1067457027616506011),(1424,12617969311017995755542),(1425,389300641935207681905832873525591345864708),(1426,7674606730971398152334),(1427,102766848799224181530730578),(1428,554661217346772489492149485716),(1429,12618253038345417015366),(1430,11474271178448809017366),(1431,9298019301845659517076),(1432,11474397264393022095380),(1433,299612925305010652931699294244),(1434,8412562077158187901096),(1435,31058091870267404045425355146334599523536998932486),(1436,1022571721747150195846537592854),(1437,102763306749625409193877524),(1438,68010047252095123510665352),(1439,2150128559605231334346751075393563),(1440,287230502265566441726428758036),(1442,102762421305909871135719444),(1443,8302034753247081922712),(1444,157908300304598931825952128766717500637204),(1445,1139510218238378012),(1446,103669226351078687398985736),(1447,12581075822871382114326),(1448,9335065929974206242976),(1449,1013431976446255264),(1450,124523639479311455545344068),(1451,16912425062),(1452,1544801199621595221),(1453,107601666485341776270606372),(1454,109962438058089),(1455,16980418748),(1456,6896467445782699544811040324362322),(1457,972894630655205529),(1458,1071982620496699568),(1459,812120101089506725772176728081),(1460,17282053251296826546201529867038933014),(1461,1135011021691650204),(1462,13208332683068834390054),(1463,1013430873176137873),(1464,1396180210076278806),(1465,900785902145167385),(1467,1139534415280119956),(1468,14942159953224739758086),(1469,102763306749625409194074141),(1470,972894627433619589),(1471,103366958029716727928602697),(1472,1053962173398220902),(1473,12751593567),(1474,1139534415078531225),(1475,1134993975838171159),(1476,86868264411159),(1477,9298185943824139460677),(1478,1396163716931960863),(1479,84628054238688839737745430),(1480,139102516584605),(1481,68010047175511386971357332),(1482,421967749342159460831587756568784098344964),(1483,567647482688687419338054847308033073520677),(1484,841834288957424684241984397337),(1485,1396149973036482579),(1486,49187399129987718660769329979488239622),(1487,113944505508479128345944084),(1488,1013430873175613521),(1489,1032478869281604929203286196261),(1490,113944505517487427246546969),(1491,19275672138467954986321925487148081172),(1492,1067478469435760805),(1493,108202698242201285109932073),(1494,108202698242202934377373737),(1495,201218077605927),(1496,990910679572979869),(1497,1139527817539059832),(1498,108202919607636519910301769),(1499,13208877655458929483872),(1500,113944505517494023846510599),(1501,108202919607636520111628361),(1502,123709823377553),(1503,37480722203628425615786028),(1504,1947346557761475259192859433156612),(1505,262472305868950137102397882384),(1506,815218059450433564),(1508,13134604256868827963428),(1509,3300910509964962717898521519793856967237222404),(1510,1067469673342738564),(1511,84628054391824420939399176),(1512,84628054382809525573066757),(1513,3088741),(1514,1013431976714739913),(1515,462803294968600701273900144005811613515780),(1517,13909241365938074451976),(1518,299616552193149952464313827336),(1519,1396220891536703526),(1520,107598678076773038438522948),(1521,107598678058756989990314020),(1522,37480722140567033904218156),(1523,16980344941),(1525,107599010100150317097787465),(1526,89464347758918367367462917),(1527,2109588490735310581555671108583432),(1528,386605299826214757733571640212996665507844),(1529,1387163114612752404),(1530,13134604256868827963460),(1531,123708548309145),(1532,16980082861),(1533,1819512527466668073),(1534,119860593524822),(1536,1139532215585316984),(1537,13208332683068297371689),(1538,106393183302011025042898976),(1539,119860794826872),(1540,8412688192242478907524),(1541,252563344724350999821138575364),(1542,9335106445876567326882),(1543,70730573144651400432124101),(1544,579424855201029313284439343252),(1545,257510268735388608101024530440),(1546,26598397344524330000916488),(1547,15973728319),(1548,126034796825896133218549828),(1549,972894630655205523),(1550,846776247090651289),(1551,16980287693),(1553,1396146124410314777),(1554,1067478469435760772),(1555,107900909459610304393134148),(1556,262472306053458110236139733022),(1557,1396172513025081391),(1558,11437445226701466550279),(1559,215511728767022),(1560,68176432570422),(1561,1139534415280120004),(1562,3991977687542609296293890848450006720660520964),(1563,102762421323925919113617413),(1564,3434472667045966905915179945552604041633259526),(1565,103366958002694580072947734),(1566,8302034751047723458720),(1567,8302007724501753921695),(1568,14966907014),(1569,65289410679069454651039877),(1570,11363649242107258052628),(1571,139100838797477),(1572,1013431976445870173),(1574,1044961021591658672),(1575,103367622112502831582208031),(1576,255046176679795867854066466838),(1577,1396163716931960851),(1578,127558718234797),(1579,130857722839121),(1580,103366958029716727928528918),(1581,2231322579063310946033274303594518),(1582,12654934865557425012774),(1583,120960776314949),(1584,19275915564526236647572706930163220500),(1585,1031445275444158665),(1586,1031448024491663561),(1587,1062977070509400240),(1588,19275996696640531701773557191911440404),(1589,1013431976446206112),(1590,102762974739760578751537172),(1591,103366404595866019574505497),(1592,139104060448981),(1593,1697887299444195350),(1594,2924853),(1595,10330613578821393367060),(1596,959367887847719065),(1597,15101190334),(1598,6937396204549960823247527316365320),(1599,1139510222534189204),(1600,14899724463),(1601,8191210148874247463062),(1602,1013430876733087897),(1603,10773348927599706152964),(1604,26297272838392927807053849),(1605,8117540287063193264261),(1606,84628017489329076144701465),(1607,299612623073582792313586130969),(1608,421967749342159458715783104809592705564676),(1609,1031427681110368425),(1610,1013431976714305681),(1611,4464580491881843695638),(1612,8707908163810620702888),(1613,15089819494550180372486),(1614,981897982155882520),(1615,128452205653178585480462344),(1616,959366236768223379),(1617,1693419987324829749),(1618,8302007727800557535380),(1619,846844682090604492249562013718),(1620,1387155418031472669),(1621,124825059259460919809728537),(1622,10330573045875393896456),(1623,9335106464568936087714),(1624,1031443076219478164),(1625,130856984756383),(1626,13893091487),(1627,55617081744409742328004743),(1628,139103792046244),(1629,8302034753247350349981),(1630,12027736547755672788998),(1631,1013430876934635615),(1632,84628054328761381772509201),(1634,11363757332347545362452),(1635,11363716796102272589844),(1636,1139529467276009625),(1637,171550077696814492287428857385731921801498371405698644340618870788),(1638,299616552193149952464313827348),(1639,255046176938117856474140295190),(1640,215421516141055859897210675204),(1641,881448370657337264749968695332),(1642,1013431975707672733),(1643,1013430876330598560),(1645,959377233696465029),(1647,252559716987521837668862312452),(1648,125352446599222),(1649,262463237744553761983627837444),(1650,11474370266987869519910),(1651,2150158272886700134584118252052486),(1652,7383678546517717019819654160678953),(1653,247607956756593339174915981316),(1654,232759326963799318555384815636),(1655,232759326963799318555384848409),(1656,1008926177124515936),(1657,1139541563179376841),(1658,262470492037476332790507159556),(1659,1072180899670766655730818007062),(1660,93091568209844249846685716),(1661,8560118009301034123397),(1662,103367622112502831381028934),(1663,12617996332616766398486),(1664,419247151880939454853230208444748456411142),(1665,2028486098790218399601680219283477),(1666,103915929854108),(1667,163423802254450953630540414980),(1668,119687567288493311217205314),(1669,17614096571487847391846150224063021060),(1670,3791296845040390002765814717956572204096831517),(1671,990909029500002437),(1672,11437373172956055117849),(1674,2150187984958800258232302042628102),(1676,17282053251296826546188019068156821535),(1677,11437445230550093045801),(1678,93695551328666361425813529),(1679,84628054139606348930883592),(1680,12544673229832528240660),(1681,126034796753829742013726788),(1682,89464348038150891925479432),(1683,846844681869239042170750574599),(1686,99516809379901),(1688,8302034749398522790045),(1689,262463237744567271133242507268),(1690,2150158270771006118244577152786476),(1691,59489240657964740403864085509127462950),(1692,10920940921525658525704),(1694,1072180899449401205105204060198),(1695,139103590686933),(1697,881448370657337264749968433157),(1698,68010268698600095110856849),(1699,15089756444154457636868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748735,get4 s2748735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273454482151225 0x265462784010dbb 0xeac1f9842f0aea 0x29e428285070672) (w 0x148c64b86a910d2 0x14cc2f08867145a 0xfcc21789f709e2 0x219c5168523192e)) (q (w 0x29e428285070672 0x14cc35485e110d2 0x25f219cc3ab09e2 0x1b9419c43ab885e) (w 0xaac1408c0a8673 0x191c42e80cd0012 0xce4324846b08da 0x1e8c00284090802))) (q (q (w 0x141c2458ac310e6 0x1aa44348a790a0a 0x219c51685230086 0x325c27885330bc2) (w 0x1d3c3af8bca8557 0x235219cc77f0fc6 0xfce465857514ca 0xfca3afc5c31939)) (q (w 0x21a453c85050dca 0x13c429986a90bc2 0x21741ae815087e7 0x1d3c3b28bca8f53) (w 0x23821fac3f50f1a 0x2b842bd86db076e 0x1f2e2458575085e 0x1b041e882a91739)))) (q (q (q (w 0x2174368831b040e 0x2f2c3d2846900e2 0x33427887cb0866 0x4d44ce896d0f8a) (w 0x1402184f3026e 0x1efc3de875b0f56 0x10343e387110eb2 0x13cc09b89910916)) (q (w 0xf46021848b000a 0xfd442e85630671 0x1ea2066c755019a 0x11bc3c687570ac6) (w 0x33409b86fb0dee 0xf44213843d0856 0x10c245800509e2 0xce65a5899c819b))) (q (q (w 0xf464c28a6512f5 0x76a19cc57b0671 0x2840fa8b3f078a 0x1cac38c858b0282) (w 0x1f8c2378745101a 0x76a1fac0050efe 0x5040fa83c50306 0x1fac38f86f90b16)) (q (w 0x10bc2a3875d0ec6 0x10c19c83f50966 0xc5418d828505d2 0x1b744fb43398512) (w 0xf4419c8c4f04ca 0x100c011802b050a 0x325c35480cd0006 0x21cc3a687710f76))))) (q (q (q (q (w 0x28b4291848b0aea 0x13c429985e110ce 0x100c2138cf48007 0xce62aa8906819b) (w 0x141428386e50005 0x1784354886914f2 0xaac1f984f10a66 0x1b9450b400380b6)) (q (w 0x14142ba83f394ca 0x1aa4299886914f2 0xc50184f10bc2 0xde442e40038556) (w 0x299454c88ee8557 0xe374800287eb 0x3c42bd858519e9 0x1b7600f8bec8d83))) (q (q (w 0x1be600f80270511 0x111a368c6d11321 0x1c238cc4271786 0x9cc5fd82870172) (w 0x10bc0ed83cb078a 0x1b0425384b3084e 0x24386875d0eea 0x69c39486ef0dee)) (q (w 0x2f1407881ab035a 0x1dc406380050d52 0x10c439871d0e9a 0x17844338a2d0a46) (w 0x1c664b84f10a66 0x22340d3c21516dd 0x2a640d6c8ed11ae 0x2dba253c6c307de)))) (q (q (q (w 0x22c444588b30436 0x69c457470d9192 0x2272395c91913fe 0x21723d4c90916de) (w 0x1ea23d5c6490c8e 0x27dc10c87a99512 0x160c2bc87ab0e32 0x129c38681ad0e56)) (q (w 0xa1418d835d04ca 0x245400f80270df2 0x13fc2ba80050d52 0x1f6c4398771192e) (w 0x13c4299852310e2 0x219c5168071189e 0x233c1bd41ad8bc2 0x85410e888e8e33))) (q (q (w 0x1b045fa8a028f97 0x15d453287a9084e 0x31c18d87cb09fe 0x10bc3c647cd8086) (w 0x21743608777046a 0xd7c3f387ab0506 0xfac1e183c706b6 0x15ec0d781ab09e2)) (q (w 0x1bdc37886fb0b0e 0x6ae02180c701e2 0x27e4360842f13ed 0x21a451387190f9a) (w 0x3c42c2857b189e 0x148c0d58043018e 0x1dc42788533145a 0x178443388730f76)))))) (q (q (q (q (q (w 0x6be3548005192e 0xc6c0d7872b11a9 0x313c0d685870356 0x16c00286a900e2) (w 0x1eec64b85750006 0x28b429188730ee2 0x13c429985e110ce 0x6be2aa89d480e3)) (q (w 0xd02188c3110eed 0x1d5238cc2330736 0x11523aac0290802 0x1f362aa84e90c6e) (w 0xd04169c2d30cb1 0x21ea3f5c23910ca 0x8a628088790452 0x1ff621e842b0a8d))) (q (q (w 0x2844424ca651601 0x10ec21580cd0af2 0x122c2ba823909e6 0x1b3c3f584f29117) (w 0x1d7444583410ffa 0x1437d86ef109a 0x289c43987050ee2 0x29e428285070916)) (q (w 0x148c02186a910d2 0x14cc2f08867145a 0x264a3f5cc9709e2 0xe3c367899d151e) (w 0xcc41a383450472 0xf94144488b8aea 0x1fac11b80230682 0x29e428285071116)))) (q (q (q (w 0x1c14278853310d2 0x1aa42f088730ee2 0x21941f98a028fd7 0x21cc38287eb0c86) (w 0x29e42828575144e 0x14cc35485e110d2 0x109c20643f389e2 0x2034409877f0f86)) (q (w 0x1e923e1c48b0b16 0x1fae213842b0f0a 0x109c3f587850f59 0x204e3d2885c8f5b) (w 0xfaa1f9c3f30005 0xa1c1e5868703fa 0x1bdc3788bfb0eee 0x29944c9488b800a))) (q (q (w 0x1b942158a111153 0x14130888a9157 0x232c54489ca9117 0x232c477821913ea) (w 0x2a22483ca6513ea 0x23e44ea893d8432 0x22ac48389ff11aa 0x1b942ba80f30472)) (q (w 0x22ae2ba88aa92ab 0x22ac37289071339 0x21ea455c57501e6 0x22ac5f1860505a6) (w 0x21a451386a912aa 0x10c64d884d0bc2 0xb4e37284ff000a 0x18162c185790fc5))))) (q (q (q (q (w 0x23ba188c3170621 0x183a18bc9f50b4a 0x212418b88ab8cb6 0x3cc21d89fb07f6) (w 0x169447349558462 0x18dc30849a99392 0xc5c4d48a158cb6 0x2752483c231120e)) (q (w 0x27fc46a8a090f9a 0x10940798955120e 0x29e4169850107f6 0x1aa427885e110d2) (w 0x222a483c6e50a66 0xcbc19e8bfb0e42 0x18a445c0050dee 0xd0c1f2839b0722))) (q (q (w 0x12342478c0b1116 0x241c3fe84f308c2 0x21cc38287710f76 0x10c377875d0e52) (w 0x140400280e101ea 0x17844348a7905a6 0x18e29986a909e2 0x285c445c5a514c9)) (q (w 0x18c4fc88f31406 0x15aa031c6e501e6 0x10bc1f5891f03a6 0xa8c343827303fa) (w 0x2fec32c82890506 0x1a7c197833d0c02 0x21cc3b887bb0d36 0x1d7442686f70e52)))) (q (q (q (w 0x2f2400280430dde 0x9ce4348a270472 0x1a1c65e82ef0171 0xa0c67480950eee) (w 0xf9c1cd83910512 0x2f24139834307ca 0x18c11c8401080e 0x1c143b880f30dca)) (q (w 0x1f4451388730e3a 0x1bc438a8c9b109a 0x1407a80e10086 0x28b429182d30a02) (w 0x21a453c8c9710ce 0x14cc35484f10bc2 0xba4343828480c7 0x1437887770622))) (q (q (w 0xb4e343854684e7 0x18e1f9805b00c5 0xcf62ba807107a1 0x74e1f581d30365) (w 0x91c64383a1059e 0xe4c130454783ea 0x2e40ea83eb0742 0x1414482830d0e)) (q (w 0x60c0d940b983ea 0x302c05c83e517f6 0x13cc2308485091e 0x1d5c3ba85470ffa) (w 0x1bdc00481f50eba 0xa468387290dde 0x14354833d0a02 0x31c372806300b6))))))) (q (q (q (q (q (q (w 0x1d1c3b887bb07e6 0x21a453c88730e3a 0x219c51685230086 0x325c27885330bc2) (w 0x1c41d586c08173 0x148c02180c7000a 0x14cc2f08867145a 0x1dda0eacc9709e2)) (q (w 0xa1a130c3c50796 0x76c04f82ef0d0e 0xfac1c981a50eee 0x14378826103ea) (w 0xc6c0c18bf0813f 0x101c04f83e517f6 0x1dd40ea850115ea 0x1bdc00481f50e2a))) (q (q (w 0x8d468387290de2 0x16c00286a9004e 0x1eec1f980c700c6 0x21cc3a3874d0ee2) (w 0x148c021886914f2 0x14cc2f08867145a 0x75605c8c9709e2 0x1c6031807112d9)) (q (w 0x1a1c1d0808b03a5 0x31c0028289013e 0xbb4169409f83ea 0x1bbc3ae809f0636) (w 0x101c68387290df6 0x1c42808af50052 0x10c05c81d51792 0x289c5168ac30a46)))) (q (q (q (w 0x1dc43a6874714f2 0x21a443380c70f76 0x1b942f08c9710e6 0x1429984f10d52) (w 0x18e03183f300b6 0x1c6215843d0ea9 0x27e35e83990da5 0x238a05cc461114d)) (q (w 0x8e424580cd0f4a 0x14cc54685050a0e 0x1aa4278832d0f56 0x9f422341d38856) (w 0x162c1e1848715c6 0x340c42e85630fca 0x205c19684f10472 0x97c3bb41d589fe))) (q (q (w 0xe6c1c881db8506 0xb4e196834307ca 0xf1c12f82f305f1 0x33435f822317f6) (w 0x340c280885d07fa 0x10ac33681d303aa 0x29e43d18533084e 0x1eac43887db10d2)) (q (w 0x1bdc35484f110ce 0x1c1465486fb10b2 0x8e419685e110e6 0x122c27941d58466) (w 0x3242176c5050a0e 0x2e44c042ef84ca 0xbbc60582f388c2 0x8e411981d505da))))) (q (q (q (q (w 0x14cc3728ca905a6 0x21cc38287710f46 0xcb43d5886914f2 0x1aa427885e110ce) (w 0x75637d88170de2 0xb4e2b183790fc9 0x7521ccc6d50c1d 0x75609f8137000a)) (q (w 0xeae07a82371519 0xe6c1c88bfb03b5 0x2b8a0edc32d0686 0x205c179427d84fa) (w 0xeac0ea42f38df6 0x7562f088730e0a 0x27d21e2ca651231 0x22ac50843f394ca))) (q (q (w 0x1b0428083fb1402 0x1aa41188247054e 0x21a453c853309e2 0x1bdc21387570bc2) (w 0xa9e215813f026e 0xd7428087ab0d81 0x123e1448283087a 0xd740d9856910b9)) (q (w 0x10f41fe82850126 0xc6c1f4833d0a02 0x1c543a3813d07ca 0x1bdc3d286f10e76) (w 0x109c153848f0856 0x148c0ea8003122a 0x1dc44348a79145a 0x219c09b813f10e6)))) (q (q (q (w 0x140318c970bc2 0x1aa4278853300b6 0x1aa4153848f062a 0x21a453c88730ee2) (w 0x4fc0ea8003122a 0x325c09b805b000a 0x219c5168523084e 0x13c429980630bc2)) (q (w 0x217435d8d0c8127 0x10f40a8835d0f56 0x1e9404985870a02 0x29e443987710d52) (w 0x754001891510d2 0x1409b86f70eae 0x10ac64b813f00b6 0x17844338a2d0a46))) (q (q (w 0x24e278853300c6 0x100457a8bf50d81 0x1aa42138093054f 0x29e409f8137000a) (w 0x16c48a8869144e 0x28b429181d50006 0x13c429985e110ce 0x1402049c063192e)) (q (w 0x302c23084f30356 0x13c4123828304ca 0x4fc09b86f70eae 0x1a1c10381b287cb) (w 0x118423283810312 0x1aa40d5850109e6 0x4f4433853309e2 0x21cc3a387710f76)))))) (q (q (q (q (q (w 0x1cec2f0886914f2 0x1409f81370de2 0xf9415282cd059e 0x13c45168523122a) (w 0x1eec3b8886914f2 0x325c2f0886710e6 0x6263548533000a 0x1e9423487e510b9)) (q (w 0xa0c132835d1816 0x1aa41f282a50312 0x29e443987710f76 0x219c516852310d2) (w 0x245427885330bc2 0x1409b86f70df6 0xcf20c4cc97027e 0x219c516852303aa))) (q (q (w 0x325c27885330bc2 0x1184279850100c6 0x62418d86870702 0x29e443987710d52) (w 0x148c0ea800310d2 0x14cc2f08867145a 0x16c002813709e2 0x24c0318c97027e)) (q (w 0x1b4c337817a8313 0xa0c12382cd0546 0x27c13286870622 0x119c2468c0b0702) (w 0x161c28084f308c2 0x21cc3b886a90312 0x2b0c4348a3714f2 0x148c0ea8003122a)))) (q (q (q (w 0x14cc2f08867145a 0x1bec42c86f109e2 0x1409b86f70eae 0x18c64b813f00b6) (w 0x6941f5417b8126 0x1a6c1ad878b0313 0x1b0423782ef040e 0x19142488687046a)) (q (w 0x29242fa8d251666 0x2b0c3548c0b04ca 0x1dda0d2c0050df6 0xccc1ad835d05f2) (w 0x11843d4837a8367 0xc2a151c46b08d2 0xf5433980a70646 0x5c4be8c0d11fa))) (q (q (w 0x1204008801b10be 0xa9601b85910b42 0x275446a8339115d 0xa8a166c11f170e) (w 0x148c21784a5054a 0x2edc16684f10a66 0xfac12e81ef040e 0xdfc1bc837306c2)) (q (w 0x4fc37d813d0fca 0x12c42348137000a 0xb3e27885330a46 0x81c3bb839307d5) (w 0xa0c343825f06be 0xb3c42e85fb0512 0x1bc406a8ac30366 0x69425984b108d6))))) (q (q (q (q (w 0x1e8c513809302f6 0x6ac2808137027e 0x245443987bb0ee2 0x28b429181d50006) (w 0x16c0028c9710ce 0x18c2f0886914f2 0x69629986a909e2 0x1a1c1af820707d5)) (q (w 0x8d41d08d390506 0x4fc09b8005034a 0x245443987710f76 0x148c0ea800300b6) (w 0x14cc2f08867145a 0x24c0318c9709e2 0x19bc52441a582f6 0x6ae37d88591816))) (q (q (w 0x118415187cb06f5 0xb34152846b08d2 0x14cc291842f094a 0xd8412e8bb709e2) (w 0x12c45fd83730666 0xf7c18781ab08d6 0x2b0c43987a3027a 0x148c0ea800301aa)) (q (w 0x14cc2f08867145a 0x5ec04986f709e2 0x1409f81a50636 0x18c64b813700b6) (w 0xd841bf885c8127 0x24e372809282f7 0x6962788427054d 0x24020d9c2350eed)))) (q (q (q (w 0x6b444a8979034e 0xc6c38685750636 0x1be407885010aea 0x75400180930052) (w 0x1dc453c8a2d0a46 0x21cc4348867027a 0x1aa403185e1192e 0xe02d853309e2)) (q (w 0xcc43d682ab0689 0x18e27887eb019a 0x22a2001c6e90005 0x132c15d40938aea) (w 0x2a242f788af13aa 0x10b403141a7992a 0x13c4618850480c7 0x14cc2f0886914f2))) (q (q (w 0x169447941ad8d52 0x8c450a41d593f2 0xcbc1fe83431352 0x1bec37b8bfb08de) (w 0x73c0eb813b07d6 0x7541fd80e101ea 0x73e2de85bf01e6 0x75e1fe842d0199)) (q (w 0xa8e32d86370c11 0x16f40e781d70a4d 0x3cc0ea80e109e2 0xa14118860e839f) (w 0x1439480410072 0xcfc3fe42a58cb6 0x159c377885d0eba 0x149c0eb8d03085a)))))))) (q (q (q (q (q (q (q (w 0xa8c4d481cf054a 0x142788b5f071e 0xfec07080f5145a 0x264c53280f303aa) (w 0x30ec50581d6839f 0xa8c4c582a50a4e 0x264c1fd800509e2 0x14040e785bb0b6e)) (q (w 0x3d451684f10126 0x4ec64d41cf81c2 0xff40eb846f0a4e 0x31aa0eac0e109e2) (w 0x1ba44ff42a58aaa 0x1aa40e7899c854f 0x1c143b887bb0a66 0x219c4348a7910e6))) (q (q (w 0x16c00181ad0bc2 0x16e440580b8839f 0x19645df839d1096 0x31b438c834117c6) (w 0x8e4278850510ca 0xaee2d2893c8557 0xaec166c21511ad 0xb3e4c58991054a)) (q (w 0x149c185c03d13c1 0x16f42378c9b0276 0x22f2188c4f10b7e 0x10042038311059e) (w 0x3cc11c85b5000a 0x289c53c8228859f 0x2f2427882cf0453 0x2652167ca270472)))) (q (q (q (w 0x3424188c6f104ce 0x14cc2788229080e 0x8e45e488671586 0x1aa42f08869144e) (w 0x1429986a9059e 0x28b4439877110d2 0x38407a85e110ce 0xb3e01c82848453)) (q (w 0x289c15582291339 0x21cc382886914f2 0x16c00280030bc2 0xb3a114c6a90a66) (w 0xaae18585270082 0x2d1a0e7c229039d 0x16942f642298422 0xc2e19886fa859f))) (q (q (w 0x203429381370dd5 0xce6245858b0f86 0x1e9219ec1370de9 0x97c42e84b50c3e) (w 0x88c3f081d308de 0x2437b82ed0df6 0x21c41cb81a9067a 0x1eac1d58ac30f46)) (q (w 0xd146368bb910ce 0x1414283848b065a 0x29e427885330d52 0x1c14546823310d2) (w 0x149a0e9c5e110e6 0x2b843788063026e 0x74c19c85b91a12 0x14142838c6d0916))))) (q (q (q (q (w 0xeac516886914f2 0x219c3d588730e0a 0x17841968bb90d52 0x1112031c4f10a66) (w 0x12a417983c304fa 0x208c2e087e5095e 0xbbc3c6885d0ace 0x1e8c44481db0466)) (q (w 0x1f6c4348a790ee2 0x1aa443387ab10e2 0x1bc437b8c9b01e6 0xcb45dc806301c2) (w 0xeac00284f10a66 0xc2f088730e0a 0x27da031c6e9039e 0x74e36d88f10b4a))) (q (q (w 0x38437b86f103b5 0x2ee40318239151a 0x73c19683ab0f56 0x1429984f10d52) (w 0x21cc382877110ce 0x149a031c6e50bc2 0x1cb425785bf0282 0x13c464d800908de)) (q (w 0x50607080f5000a 0x73e216805f0885 0x2f2a0edc2650c3d 0x88e2938c3b087a) (w 0x54420687c50ead 0x149c01c8041088a 0x9f600084af0952 0x17c0a880410a4d)))) (q (q (q (w 0x1e145708757085a 0xf42020c00104fa 0x10467a42ef8aea 0x88a179c5bd0b7e) (w 0x2b8406387570ec6 0xa417984cf0082 0x262a020c5bd0b7e 0x1a0a111c9930546)) (q (w 0xff411142f38982 0x1427889970082 0x21cc3b883fb133a 0x21c43ed8867145a) (w 0x29e44ce80930a02 0x1aa427885e110d2 0x1c429340418a66 0xa400284f10e52))) (q (q (w 0xaac118839880e3 0x13c41118b5f00e2 0x2d2c06f899307f6 0x1044ce896d1152) (w 0x13c435480930a02 0x29e443987710a66 0x17844338a2d10d2 0x8541524041933a)) (q (w 0x24e46b88e700e3 0x102111c0df0d81 0x6b4031800300b6 0xcd40668d148083) (w 0x2e34444852704ca 0x6b6278813d0b7e 0x2e3413182651416 0x219c51688730f46)))))) (q (q (q (q (q (w 0x1414283848b18da 0x29e427885330d52 0x2802155c5e110d2 0x12d40ed833994ca) (w 0x280a1adc4af067f 0xde61ad8c2914ca 0xde21bdc1371735 0xa121bcc8671586)) (q (w 0x314c37d802b0046 0x15d4636837886ff 0x1aa428285070916 0x21a453c84f10a66) (w 0xde600282ab0bc2 0x16d461484af034d 0x85450b88710fb6 0x23540d3c9ff1232))) (q (q (w 0x15d424582ab06f2 0x1aa4282850718da 0x29e4002853309e2 0x302a155c5e110d2) (w 0xfd21bcc02903ae 0xde428085750446 0x98c132897d1416 0x1aa41e48b8d06f6)) (q (w 0x29e443987a3000a 0x14cc09e852710d2 0x13c42f08867145a 0xde62de85bf0556) (w 0xde45c682651421 0xde62f088730f46 0x98c1c0c03d02a1 0x274427987590757)))) (q (q (q (w 0x1429986a91342 0x21a453c88730ee2 0x237c06f802912fe 0x25e42f083d10b4a) (w 0xd7440943e58556 0x1543a7815104ca 0x4fc0b986eb0dee 0x159c1f28527023e)) (q (w 0x14cc27886a908ca 0x28b44398771000a 0x37c01480d510ce 0x8541e885a511be) (w 0x178445d83791202 0x149a1f2c2ab12f2 0x1bbc09f82630702 0xf942e043818ea2))) (q (q (w 0x237c06f83811036 0x25e41bc83d10b4a 0x219c51682ab0052 0x142f088730ee2) (w 0x4ba1f2c4f10a66 0x16842c883e5094a 0x4be01b897907a2 0x4ba1f2c66704ad)) (q (w 0x16c001804106da 0xbbc280412f80c6 0x14cc27886a9025e 0x18c2f0886914f2) (w 0x1ef41328432825f 0x1d643df83ab06fe 0x119423689d1081a 0x280411888aa85df))))) (q (q (q (q (w 0x21741998bfb0512 0x1437d86f70f1a 0x23c21d5c02907f6 0x1aa456683ab01be) (w 0x30ec21688730ee2 0x14cc2f08867145a 0x30ec4fb843d09e2 0x13c4354852105de)) (q (w 0x1dc43d180050a66 0x28b44348a7910e6 0x11b401485e110ce 0x2f7c37043ab8ace) (w 0x76c30e866b0d3e 0x183c50043e984ca 0xa0c11883570daa 0x2174199835d17f6))) (q (q (w 0x2b0c1f4878d0672 0x1bdc37d83fb01aa 0x1aa40148005018e 0x1dc43d180030b6a) (w 0x14cc293813f10e6 0x13c42f08867145a 0xc23685670756 0xff421943ab80c6)) (q (w 0x149c3d582651852 0x1c09b80cb18a6 0x206c40e83810f9e 0x13c435483ab0b82) (w 0x18c00180050a66 0x28b443987710f46 0xeae01485e110ce 0xdc2d085911701)))) (q (q (q (w 0x228c10981748867 0x10cc464890f0aae 0x10ec63e805500da 0x76c08f80c709e6) (w 0x12d413e835b0a4e 0xeac2528461095e 0x14cc27884fd0052 0x28b44398771000a)) (q (w 0x21c43ed88671586 0xde415580d50bc2 0x16c00180630082 0xf1c3f44213825e) (w 0x9941b283670d3e 0x170440e88090672 0x21cc3d184af0a42 0x15d42f088671586))) (q (q (w 0xc6c253427d8ac2 0x206c1c080f10df2 0x15d443987710b82 0x9f429380c70ac2) (w 0x1aa44348a790a02 0x28b4299800506f2 0xaac27885e110ce 0x14042ba827d067e)) (q (w 0x14cc27886a90426 0x219c561886914f2 0x18c02083790bc2 0x31e097805b0006) (w 0x30ec62982ef1781 0x148450882650862 0x1e8c29984f10d52 0x21a453c88730ee2))))))) (q (q (q (q (q (q (w 0x4be2f08867145a 0x1409783e91421 0x2b0c43987a30b6a 0x31c1bc85e110ce) (w 0x18c02082ab0052 0x2842097c05b0006 0x4bc25784b503b6 0x31c2f088671586)) (q (w 0x2752097c0030082 0x121c3958a8916ce 0x14042ba8561034e 0x27fc48c8215025e) (w 0x13c435480c711aa 0x21a453c80050a66 0xde42f088710fb6 0x16c00180630082))) (q (q (w 0x31e01b82c08083 0x2b4204dc0370135 0xdc57d412f806e 0x84e01b8ae483b7) (w 0x2bc213ec0371609 0xdc56e42ab806e 0x4601b80108583 0x6a00bc037002d)) (q (w 0xdc460401b806e 0xce601b8c0c85df 0x303a19fc0371821 0xdc657435b806e) (w 0xe0601b838a86f3 0x217201bc037038d 0xccc0bd41c78666 0xe2e0a1882a82f7)))) (q (q (q (w 0xa0a0e3c6bd038d 0x216a1d5c231061a 0xf1c3bd443d8022 0x1b94374804088d7) (w 0x88c283404184f2 0x12446a18280891b 0x13c42fa8c0304ce 0x21cc3d180050d52)) (q (w 0x2b0c4348a2714f2 0x104299891b10ce 0x4400d88308503 0x2b2c61f8381091f) (w 0x16842aa8903042a 0x22f42aa8a670b22 0xc42253c9911316 0x219c56186d101be))) (q (q (w 0x1f8c20485050dd2 0x29e428084070b7e 0x1aa427885e110d2 0xc2de80410a66) (w 0x1942538279000a 0x2bd437480030b6a 0x9e42f0886914f2 0x27ec020853309e2)) (q (w 0xc4613c806312da 0x2c04253c55514cd 0x193c4ca85f50bfe 0x17e42da86a90dae) (w 0x1044fd89910aea 0x22f42f08869144e 0x19400186e90622 0x325444b431184f2))))) (q (q (q (q (w 0x34541318b8c8963 0x1e8c00282811852 0x2bd418886e910e6 0x21a453c8501080e) (w 0x14cc35484f10bc2 0x9e400184af0082 0x15a600d882a8a8f 0x138426b83810022)) (q (w 0x157c2de89191596 0x27542aa80030a8e 0x21a453c853315ea 0x235402084f10bc2) (w 0x1b944ff827900ca 0x1c45c3456b8dd2 0x2bd44ea856b0a4e 0xc2da853309e2))) (q (q (w 0x28b44348a790082 0x19446a85e110ce 0x1ba437289ff04f2 0xf0c156881c80e3) (w 0x22241b185c1078e 0x8d4283869f19a2 0x2f8c20384910476 0x14cc35484f1066e)) (q (w 0x1b94020800500c6 0x289c53c88730f46 0xc4437485e110d2 0x15ae13c80030ac2) (w 0x118623085bf034d 0x98c34f8d430de1 0xf245c6888906f6 0x15ac2c281a70fc6)))) (q (q (q (w 0x1c42ba856108c2 0xc29986a911aa 0x1b940208065000a 0x21a451388730f46) (w 0xc4437482790bc2 0xc4414088cc80e3 0x23320d3c27900ca 0x1186370866b1492)) (q (w 0xb040638c4706ad 0x22cc23083d507a6 0x22dc45d81a70b7a 0xc2da806300ca) (w 0xc444338ac30082 0x1aa428280d500e2 0x21a453c84f10a66 0x27da0d3c2790bc2))) (q (q (w 0x118637483110502 0x9941338c530e45 0xfa2333c9f7000a 0x27dc17382670356) (w 0x1436d81ab8582 0x1bdc3d743e99276 0x127c0d586d88cdb 0x68c06f83e90b5e)) (q (w 0x1184234855f0cce 0x18c27e893b12f2 0xc2da8065000a 0x219c56188730f46) (w 0x141403883110dd2 0x29e4280840915ea 0x13c413c85e110d2 0x6ae02085330d52)))))) (q (q (q (q (q (w 0x20ca167c555059d 0xfa6008801b002e 0x9943358c171a6d 0x2732230c5b51492) (w 0x11844898215054a 0x21cc3d180030b6a 0x2bd418888671586 0x14cc0d581a70082)) (q (w 0x17844348a7909e2 0x151c29341a784f2 0x13c40d3813d0b7a 0x219c51680030a66) (w 0x69e18882790bc2 0x161436081ad0a0d 0x2e342b5837b04c6 0x1aa427885bf0792))) (q (q (w 0x21cc3d180050a66 0x219c516886914f2 0x69c2b083110bc2 0xb020d5c2790006) (w 0x19e437083d51286 0x1b5c36d82150bde 0x2334230c913035b 0xa040d586e913ee)) (q (w 0x1c40d385750ac2 0x19400185b50622 0x1584140897d04f2 0x9e40018063034e) (w 0x29244cb40038622 0x17844338ac31416 0xe00186450082 0x106001805b1171)))) (q (q (q (w 0x10fa02dc32d1771 0x326a031c4af0952 0x298461d406580b6 0x21c31e8ad480e3) (w 0x5e42128b2a834f 0x6ae2aa8087128e 0x13a456a850f0bd1 0x18e430642818c7a)) (q (w 0x19cc5b24311849e 0x6c00b843c8a8f 0x92c32f86108ad7 0x1e8c52246678c72) (w 0x1ec150467990e6 0x6c40a46bb883e 0xe061c086c18022 0xb0437ac3d51901))) (q (q (w 0x1802386c3530df3 0xf5406347198bea 0x2b40cf81ec8e3b 0x3b445e419f828a) (w 0x2402394c96d03db 0x192395c8b301da 0x9b2032c53309e2 0xf4293426d8e4e)) (q (w 0x36c0958cad0df6 0x149a396c53309e2 0x4f45c6837b1a8e 0x1cee614846f0792) (w 0x2af402a8c7d13a9 0x246408f821502e6 0x13c425785bf0a4e 0x1d46001896b0a66))))) (q (q (q (q (w 0x15a600880170ad1 0x18f4415807f0f91 0x79c0f2855b01a6 0x132437085f1015a) (w 0x33542b4867109ba 0x157c2de89190422 0x23e421284af0e76 0x13f446a80e718de)) (q (w 0x27fc2da853309e2 0x6ac5c541e581aa 0x14cc278836b0622 0xc4450441e787f6) (w 0xa40f381e5080e 0x141428080d507f6 0x219c3d18a79145a 0x27fc2f0887310d2))) (q (q (w 0x13c4372896b133a 0x1ba400185330d52 0x155447d41e5800a 0x1d5630a826e83cf) (w 0x14841b18365078e 0x7ac1e983bc8eb3 0x47c2c9818f0392 0x33425285270ad2)) (q (w 0x16d429984f10e76 0xcb4444891913fe 0x253c06341c9930a 0x19c437083d507a6) (w 0x199c0e4855f0ad2 0x33541528b8b13aa 0x222410c8919141a 0xcb446a88f91046)))) (q (q (q (w 0x3cc070806500b6 0x26744c289ff01da 0xfec01486e512d6 0x28b4282850101aa) (w 0x21a443387a314f2 0x140f286b910e6 0xc29986a909e2 0x11ba0e4c6e90b6a)) (q (w 0x2af20f2cc290e5a 0x3b44bc43bd8432 0x155415f472d9192 0x29e443485e0857f) (w 0xb023c6c5050eeb 0xa54148868b0ce6 0x12d452b88cc852b 0xd7446c47a5895e))) (q (q (w 0xa543e484250a4e 0x233438685f50f4e 0x1cec2de85671166 0x232431e84e90f4a) (w 0xfec20388c30dd2 0x140457a80d50052 0x29e45168ac30a0a 0x21cc43488670f46)) (q (w 0x13f445e88b70bc2 0x16d429986a909e2 0x1e9600280410392 0x18f41db82910f91) (w 0x2232148c9c911da 0x154042815b0416 0x239c31e84e908b2 0x4c42128291159a))))))))) (q (q (q (q (q (q (q (w 0x10427e86d118de 0x219c51688730e72 0x141407380d515ea 0x21a453c850107f6) (w 0x14cc35484f10bc2 0xa460e487a50dd2 0x1e9631c865b0c21 0x21a453c850107f6)) (q (w 0x13c4465824f0bc2 0x1040e485330d52 0x93c63f47a98522 0x23c23d6c9f511da) (w 0x1aa44e887af9332 0x23c23dec53309e2 0x2b343de87bf8856 0x31bc53c84650f5a))) (q (q (w 0x26a2232c53309e2 0x75c1fa83170546 0x7243688c6f08ca 0x219c51686e9000a) (w 0x36c073802901aa 0x29e428083fb0a0a 0x1aa427885e110d2 0x12bc63744658a66)) (q (w 0x141407386d108ca 0x21a44338a79145a 0xa443d486e90bc2 0x72429986a909e2) (w 0x1f9c3d342918082 0xdec29387590786 0x3dc66880070196 0x10b42934007800a)))) (q (q (q (w 0x2b2c61f83808197 0x1cea07bc555042a 0x23fc1c0c5bf0b7a 0x28b42c885a101ee) (w 0x21cc4338a670f46 0x254c4ac85e10aaa 0xc29984f112be 0xa4400281c90b6a)) (q (w 0x18f422f44658dd2 0x21c55e8a670bce 0xfec4c88b010aaa 0x85455e47a986d6) (w 0x6c40f88fd0f5b 0x16442d080170022 0x243a230c36b08c2 0x11843dec93b0e1a))) (q (q (w 0x12bc25a85bf14ae 0x2b0c1b58401094a 0x11862da85e110ce 0x1eb646b87ad11cd) (w 0x1c343e2c22d06a9 0x6ac48447cb86d6 0x1cec2de87bd0f96 0x219c3d18a2d08c2)) (q (w 0x3543d485e110e6 0x7242da853309e2 0x11941b586e9000a 0x17e420084070812) (w 0x15540d344618522 0x13c4230878c834f 0x180a230c5330d52 0xd5411889950bea))))) (q (q (q (q (w 0x1e362aa828088cb 0x13c423087750a01 0xa72230c5330d52 0x2d7c31c82c104ea) (w 0x434418801500ea 0x264c12789231136 0xcec00189531542 0x1f2e1ea8c828eeb)) (q (w 0x226a3e7c3d50dc1 0x30ec50047d186d6 0x30ec1ea8a9c8fd3 0x256433989630dc2) (w 0x25845af82a30582 0x4f461d47eb923a 0x1c344e589111402 0x1f143e889f50356))) (q (q (w 0x3541fd87eb06d6 0x29e451685050a02 0x1dd42f0886910ce 0x1aa427886e908c2) (w 0x7242da80030a66 0x3cc45d41ab8522 0x232a148caf71162 0xe02230c97b01da)) (q (w 0x844230872b080e 0xa442d28b4714ca 0x13f439486e90e5a 0x1e8c00281c90b6a) (w 0xa44338a2d10e6 0x21a453c85050a02 0x14cc35481ab0bc2 0x1554424446189e2)))) (q (q (q (w 0x8642d287298bda 0x25b44c880f311c2 0x29e428285010b6a 0x1aa40d585e110d2) (w 0x72423084f10a66 0x864167472b8dd2 0x1cb64bc8aff059f 0xb3e4af82cf12b1)) (q (w 0x1dd608f81e713ed 0x12bc25a852714ae 0x17d43ba85268fd7 0x30a42b387a70eb2) (w 0x9ba3acc8890fd6 0x5ec25784b514ae 0x159c3f38c290552 0x9be3b18ac310ba))) (q (q (w 0xe3c3ac89a90db5 0xb3c13785fb0686 0x1b0c2da800315ea 0x2b0c51687050392) (w 0x28340d180d510ce 0x1bdc3b180651046 0x14280802900b6 0x21a453c850501c2)) (q (w 0x2ae427885330d52 0x1e8c395832d1112 0x118437485e110e6 0x1f2c08f87e884df) (w 0x244420686db0426 0x2ae4137893f062e 0x1f1c4118889141a 0x68c3968065065a)))))) (q (q (q (q (q (w 0x21cc3d180050b6a 0x14040148867145a 0x17844348a790a0a 0x13c429986a90356) (w 0x1cac37481c908c2 0x50c0a2843c84df 0x17b40f38b510b22 0xe044808215187e)) (q (w 0x2bfc4bd8555080e 0x16d4278895112f2 0x23b457a80928553 0xcb4079888911de) (w 0x16d4001826f0552 0x21cc3d180050392 0xa406a8867145a 0x21a453c85050a02))) (q (q (w 0x14cc35481ab0bc2 0x1cac374846109e2 0x9be31c86088127 0xaa62fc86c314a2) (w 0x32a18bc66b0dc1 0xaa44a8440d827e 0x14041fd81c90006 0x6ac2f0886914f2)) (q (w 0x24c27885330d52 0x2ae416688ec8357 0x257c44588dc8553 0x196c13742cd8006) (w 0x1e941c7863484df 0xcb407982cd16be 0x1ba439580930356 0xfec43987050392)))) (q (q (q (w 0x21a453c85050a02 0x13c429986a90bc2 0x6ae31e8c668127 0x16320e4c2cf11b9) (w 0xb36075815b1a4e 0x24a167c6f90db5 0x2d64637443d8ba6 0x792230c53309e2)) (q (w 0x219c0758739145a 0x1aa42f0896710e6 0x1404985610a66 0x349c37d41e58b7e) (w 0x28ec0ad812101d6 0x1352090c13d0a66 0x11437880eb00e6 0x4840e8837b06ce))) (q (q (w 0x1e8c39c8a79145a 0x21cc434886710e2 0x14cc35484610bc2 0x2462090c13d0006) (w 0x27fc2ba85b50452 0x93c69641d191f2 0x124418c8a0907d6 0x2224605869f172a)) (q (w 0x22bc693806b0792 0x13c40f7821b02b6 0x4c423085330d52 0x21cc39c87a30f76) (w 0x28b44348a2714f2 0x7445a385e110ce 0x141c06a80eb01b6 0xcdc434848b14f2))))) (q (q (q (q (w 0x23e423084af0bc2 0x1b944ce88d513fe 0x14cc35484f109fa 0x24c2b085750b6a) (w 0x30a20e8c041000a 0x4c466684af03e2 0x267446a80e708c2 0x1aa40e885870b0a)) (q (w 0x1404985610a66 0x240c49282ce83a3 0x24c2ba81d10b6a 0x24c2ba8a9883e3) (w 0x3ac06d87ae8acf 0x208c53c8a2d0a0e 0x170443488670916 0x118425785e1066e))) (q (q (w 0x14cc35484f107de 0xfbe36180930ac2 0x118445b82cf1165 0xfbc2c28c29095e) (w 0x15d42da81f10ace 0x74400280930ac2 0x16140f241f1887a 0x24c0e888bd0da2)) (q (w 0x1a7c24883f483cb 0x1e8c53c8a271112 0xfbe2f0887310d2 0x14cc35484f1066e) (w 0x15d4361843d0ac2 0x141a1fac5bf0126 0x299407888cb0812 0x1e8c53c8a2d0702)))) (q (q (q (w 0x1784439886910ce 0x16143f1846f0242 0x7c42df81e507ea 0x14cc35484f103a2) (w 0x10f404985610aea 0x10f45e241d1800a 0x161c167899c83cb 0x16d4481892503ca)) (q (w 0x2af20f2c0930aea 0x25ac4ff89d506d6 0xdac3d688ec83e3 0x111c0f881c91532) (w 0x141c06a8007003e 0x1e8c53c8a2d0fb6 0x21cc434886710e2 0x203c39287610bc2))) (q (q (w 0x121c245881b103a 0x13c461485c10b06 0x16d400185330d52 0x1404985610aea) (w 0x10f415481e5029a 0x2ca44af400783a2 0xa8433f86108393 0x1d420f8c6390bde)) (q (w 0x7240a9836b1532 0x47c00184fd0212 0x13c425785330a4e 0x2a2c201843e82a7) (w 0x1bac0a988ed0bda 0x1f6c293813f026e 0x17844338871145a 0x12a437280b9101a))))))) (q (q (q (q (q (q (w 0x13c41548007095e 0x24c2ba85b50a66 0x7940e88005087a 0x27fc167890e800f) (w 0x24420a9c5b51276 0x2b0c4898a57078a 0x72610a85e110ce 0x24744b582cf11fd)) (q (w 0xb043e5890883cb 0x15436d87c518fa 0xdac55e875102e6 0x14cc293811f03ca) (w 0xc2da84f1095e 0x2e2c12781f0878b 0x20ac03a8a550aaa 0x47c0f2836b1232))) (q (q (w 0xc2da84af0a4e 0x141c1fd810d01fa 0x21c43ed83c501aa 0x29e42788867145a) (w 0x1aa429985e110d2 0xfd633e8aba83e3 0x23f40cc8905002d 0x5b41fa82c10f96)) (q (w 0x17bc2f68499075e 0x4340f886d70db6 0x7941b583c501fa 0x28b43ed8527023e) (w 0x7242f0886710e2 0x129425784b502a6 0x68c2c385851852 0xc29984f1000e)))) (q (q (q (w 0x24c2b085750b6a 0x1e0e88005087a 0x27fa0a9c6e506ed 0x54c476416d8dca) (w 0x18ec14e41538aea 0x27244fa8087049e 0x3c428381d70812 0xe041bd852704ba)) (q (w 0x1e8c53c8a2d171a 0x1784439886910ce 0x4f40a985850792 0x13c44af899106d6) (w 0x158400185330d52 0x744002843d0126 0x129c4c54153800e 0xd544c9823110c6))) (q (q (w 0xbf425e41c99136 0x9d424c8297002e 0x20c42f481f1920a 0x59c0b5834f036e) (w 0x2ada0b3c0fd021a 0x8c409d85f50446 0xd540e489930f52 0x14cc35484f11136)) (q (w 0xc4a985bf000a 0x24c2ba89950da2 0x1d40f841b78b6a 0x59c41881990bde) (w 0x6dc07e810d069e 0x68c36b83af0582 0x24944ce86d10db6 0x16d400189531542))))) (q (q (q (q (w 0x74421e80930aea 0x1b940a98007039a 0x2994204896082cf 0x1141c082230a0e) (w 0x23745c685270b0a 0x2a643d18a79145a 0x1784439886910ce 0x14cc35484f112d6)) (q (w 0x16fc04985750006 0xfbc47c41b7827a 0x14cc35484f1066e 0x299445241c98aea) (w 0xe841f58319115e 0x102468a82690e8a 0xccc078850703ae 0xdec1c08527008a))) (q (q (w 0x29e45168b8d1112 0x21a443387bb0f46 0x16141e485e110e6 0x7bc10c821d0392) (w 0x15d429986a909e2 0x4f42df80930ac2 0x1f444e541c9800a 0x7c2488abd088e)) (q (w 0x11434f872301aa 0x22241bd85070a4e 0x289c51687db171a 0x219c43887a314f2) (w 0xf242f0887310d2 0x13c419b84870916 0x53400285330d52 0x22720f8c36b027a)))) (q (q (q (w 0xc642f68555192a 0x9a43a283a107d6 0x3c428381d71a2a 0xdec29380450666) (w 0x28b45c688890702 0x219c3dd87a314f2 0x7d42f0887310d2 0x7240f885850792)) (q (w 0x1b940b3813d036e 0x74400385bf02a6 0x14cc35484f1000a 0x24c2b085750b6a) (w 0x15540bc4007887a 0x4846144153810e 0x15fc2c1860508de 0x118425780930ac2))) (q (q (w 0x15f416688f48243 0x4c42b085330baa 0x1ce43d18461095e 0x17844338a2d10e6) (w 0x1a7c24883d082cf 0xcdc10889011846 0x7bc51d80e70522 0x15d429986a909e2)) (q (w 0x1e8c23084af0ac2 0x289c53c88730e72 0x59c4bc85e110d2 0x24c4b788bb0242) (w 0x4840b38979168e 0x15d42da84fd1176 0x486003896f0126 0x1c04985d312f1)))))) (q (q (q (q (q (w 0x269421282be82cf 0x17844338a2d0a4e 0x13c410a8901027a 0x6de00189510a66) (w 0x292c08f87cb1201 0x13c44be89a51876 0x84c36d41c992e6 0x88c201850683a3)) (q (w 0x10342b086a90e76 0x7c62c284f10a66 0x7c40318401029d 0x21cc3d1896f11be) (w 0x21c43ed886914f2 0x17442f08867145a 0x6dc2f6855512e6 0x15d42da86e5130a))) (q (q (w 0x1c0b381210126 0x28b40e481d10a66 0x17b42aa85e110ce 0x1b944c28167036e) (w 0x15d42da85330242 0x25b400389210126 0xc9c0634007800e 0x18f414d81218642)) (q (w 0xdec1be833c829f 0xd1c283802b0de2 0x13c402d832d00ca 0x1e8c43885330d52) (w 0x21a453c88730e0a 0x4c426a41678e7e 0x1ce29986a900e6 0x26420dbc12b171d)))) (q (q (q (w 0x326c28341c9887a 0x30a42e0848b1046 0x59c40841f18ac2 0x1aa40f880b9102e) (w 0x13c4299805b0ac2 0x22240b3c86914f2 0x21cc3d1832d000a 0xcb443987051952)) (q (w 0x1b9421e81c90d72 0x1c04985330d52 0x1c2413882f88393 0xf8c1ec839b0eb6) (w 0x12d4406832f0c32 0x2fcc1a084af096e 0xcdc2c5815d068e 0x122c011802b0002))) (q (q (w 0x2b0c00285070c2e 0x219c39c870514f2 0x3b4651887310d2 0x1aa427886e5117a) (w 0x24c2b080030a66 0x60e485d1000e 0x32a434f86191329 0x1461484af096a)) (q (w 0x21cc43387051586 0x17442b085331946 0x42c280070392 0x4ac2c442718126) (w 0x40798271117a 0x600385330d52 0x2122138c21911c1 0x2652166c99d0aea))))) (q (q (q (q (w 0xb3421f82f98856 0x17bc2aa84cb1316 0x16d429986e50bda 0x178443887db0aea) (w 0x24c0e4800104e2 0x32e09d80ca859b 0x141c1a284030615 0x1aa427880cb0282)) (q (w 0x142df846f0a66 0xc2e10a89028283 0xf2c1f58313112d 0x50457081250e8a) (w 0xcbc015830b0b7e 0x29e45168ca90682 0x21a443387bb0e0a 0xe7449585e110e6))) (q (q (w 0x14cc27881ef043a 0x53400281c90ac2 0x161400380f30002 0x254a0a0c093059a) (w 0x1ca44ce430b8006 0xb342c381411256 0x16d429984f10002 0x72400380930aea)) (q (w 0x1d743aa885c8003 0x38403286ef0fca 0xf34245850701ea 0xcdc1b28527079e) (w 0x59c2df813d148a 0x24c2b080030dca 0x13c402d81c90ba2 0x21cc3d18005065a)))) (q (q (w 0x219c516886914f2 0x1aa429980010d72 0x17ec1224065800e 0x1bac3f2874f10ba) (w 0x6a41d3833d0df6 0xd14283802b072e 0x1940798587151a 0x219c438870514f2)) (q (w 0xcb4002887310d2 0x1c00086b900b6 0xc29986a909e2 0xfaa000c0930ac2) (w 0xcb44444007861a 0x1960988c9680b7 0x10e2049c6630dad 0x14180a2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4464589504579193462869),(1,544992735355641897),(2,67),(3,1441249191698858016),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(24,7969880750134456926341),(25,9335079425378516115624),(27,36890539414285154468593473806165786772),(32,6198790622437203173461),(35,128450951049373550557331463),(45,1396163716932083743),(49,99135754559057272326660164),(50,36573843389496063554936857),(56,103064726547790922779271190),(57,321047155025504792638101754159215139189909801022988308),(60,7416248718502241697832),(62,1031448023216103557),(68,2048751176628746425861783922286597),(73,16980345005),(75,7563957791726800871560),(76,1013428677374107793),(77,4422080338314117699579800034803847),(79,114852565071885135562367005),(82,1071978769588535454),(87,557139212270719285252192338054),(92,12839492374438441771036),(99,102266259734690),(101,103366404595866019775635463),(102,144294679154210597108698960016868626284550),(103,130869245464505973024653331),(104,2353026940507877404979661744947236),(123,557138911662767018962874212392),(124,207993875794555023565875363844),(127,64382642428287602228510852),(131,55616823422432118175875205),(138,139103321948317),(140,959367887847760005),(142,954862087519248519),(144,102266461036706),(145,1396149973036507155),(146,1387164214124453908),(147,8052809885671217246535492279984153),(150,84628054247701536751951879),(151,8302007725051375820960),(160,13826056359),(163,10604445847),(164,232759024658503399257558917151),(165,10604437637),(167,60755385385630143480086664),(168,6004316231099598000573751083728900),(169,68009493773195772754575508),(182,138553498476640),(189,1022632168480830263775751233574),(196,96716353181625850207100949),(198,103366643671197),(200,999920078253432979),(201,16980418653),(206,1544768760739938326),(207,4503234736435614099234905578946695),(208,12581075788782494711816),(210,2182528078995098944770356322290675126259443511240436105222),(211,1013420430231675033),(213,1062973220607885481),(214,626465670147101002151570382950),(215,9298172442373052661832),(217,119687567306487366009823269),(219,84628054391823321830498329),(227,124826203083700328024465463),(229,28413003779760657392672788),(231,812120101089538250969568321543),(232,1139531663682060445),(233,1139514066663637020),(234,31240779559959847363901854514916659896240958595093),(235,2150158273491421285300415744196626),(237,9298230997419579277484),(242,67103500371248251251523614),(243,68009493705636830541693076),(246,684593876228808725),(248,254428802095504408784544031207805955006434535551516678),(249,3166850113202627131669033295454382120826470417),(265,1139514621251829917),(273,262471398990104467994314973190),(274,93393799624234754296659988),(275,118761550553109),(276,68010268698600095043788952),(277,1139538264174731440),(279,1139542110049312935),(289,10773132750418941878276),(291,10773348927599370608644),(299,810742502202318980),(300,1026915284316102788),(301,1026919682631049348),(304,1783483730783207455),(307,108203325431501441642864647),(310,7261830578286269596025549368918039),(311,139103590449321),(312,1013398437112496156),(313,27038962371686654977368224277283319955580394717188),(315,11678310534),(318,851279847053607069),(320,564568668182813985003892023432),(325,6936809037163536916628),(328,810733705034899477),(330,5132024096773069764218649547276425),(337,139103590490308),(338,1013431975439237273),(339,138553498501241),(340,725163659088871452),(341,9298230997419579539660),(342,1806001728584532012),(346,1022569908321500267456127115302),(349,1139534414273028249),(351,1013420430365892761),(352,1139514621721690274),(355,4828598669015099560052797649971023293461110822),(359,9335052421372736454815),(360,1652879341253935148),(361,1837536825943236669),(362,130870204740245898366582796),(363,1071984268623061157),(365,130857454665901),(368,65289853472986468395065491),(373,59488956659663841706005026728650768388),(374,3791284591385592259339281184908107224923029508),(375,123710025072775),(377,1062977069368598727),(378,217710752022574),(380,47833655337014),(389,6198651001501764984886),(392,125907236200617),(395,14899724399),(411,2515281263158786803703400460992540),(412,1139512972454248610),(415,68916815471344631649206420),(416,1387141674136010772),(421,689132664657707060),(422,9335115478367810822325),(429,8412697195593711812805),(436,1785067471473744778998824801976342),(442,1022661787384852826866206785586),(444,1139531664823009442),(445,1396163717401862163),(447,556753465871342752221904209435695251767302),(448,31243054257749498360664844925573591436475360337924),(450,130870721258093759498174490),(453,76168193389470842753155196),(460,9335083947120890716324),(469,10921269719486788083750),(474,16980025517),(478,68009493773195773023035540),(494,653654104027051669067353104388),(498,76473302878739515617616004),(500,119860593524838),(502,16980345037),(505,1139533865791815776),(507,887298196832829572),(508,896305396087570564),(517,93091568209844249846513669),(518,103366404595866019775832071),(521,70125667467949770584162437),(527,954875284611965060),(528,68916889244805179399897220),(529,1026937276964839556),(537,1139534415615606886),(539,13423403142),(540,13826056326),(544,139103590326429),(560,36573843357969765645082649),(561,14610298722576773791788),(562,7220993435543805787148910676443190),(565,14905446627756328017964),(567,15053020595190753755202),(569,923326993851793540),(571,13872496542763149090841),(572,932334193106534532),(574,1135034664748851407),(575,986377388634980484),(576,119860593524899),(582,3791284592382614675654533647004025938885451782),(583,981897982155735094),(584,59157542118927522824365464420080042061),(585,126035128835749417312296977),(597,13208337187768711651407),(600,8302034753243591393296),(605,1013430876934627488),(606,14027448510),(614,812120101421584155593287475268),(615,122407650373614628820762655),(617,262470492148165809933201719312),(618,31243389005767326990110817325065854118865691394068),(621,71939277553794800009076881),(627,127557242003632),(633,247610980104290664207699984388),(637,5132033972484511095380677769854996),(641,12544200349672429617172),(645,16980344893),(647,125359158239381),(673,3579051193653321211926),(675,1031448023216292015),(692,1135026966690889852),(693,981897982156111924),(696,11363716799950899027988),(752,1693419987324821589),(763,1031441426146336915),(770,119688268305299409180672066),(800,255046176864326375480163336233),(805,886468435123296014099766763527),(806,6789194545577391874085),(811,1639370194458083372),(812,1639378441399271468),(819,125907236135081),(820,1135037413527748780),(822,17614319630945720442027993338986151940),(823,201218077605934),(828,13909236878833135034399),(832,4706083583113257583045430704406660),(835,178283313818643190094904737796),(849,15790962430028167135282),(861,38551912253738524056602089324346114201),(864,8043708269822064246824),(872,1139510217969942556),(878,10920940888539839766533),(885,1751936540138848260),(886,3481897),(887,1769950938648330244),(888,1787965337157812228),(889,139102919237789),(890,14899601567),(891,1823994134176776196),(892,9335052404330306224287),(893,1842008532686258180),(894,933439434455684003739049041988),(895,3514711),(896,11474329710398611537961),(897,3514653),(898,3547445),(899,1860016886029533206),(900,1751958533056086060),(901,178283314408939000453610389508),(902,76472749273755870452506772),(903,3252489),(904,3350793),(907,3318031),(908,107598678076773038438522916),(909,3481873),(910,860289794953199775),(911,1769972931565568044),(912,126034501461787381667758092),(915,13208337187768711176199),(919,9297848145814540156980),(923,3514649),(924,3547417),(925,255943100479483890570606976926897621648716509921861636),(928,3416349),(929,19275672131039408277628379748389519372),(930,262470492037476332793191841836),(931,3547421),(932,16783410208714565355257269412828520470),(933,3514655),(934,3547423),(937,707149264137011320),(943,8302039249149590962200),(946,3350823),(948,12581143384562709635110),(949,3449129),(950,2109588490735310590562870363340808),(951,2109588500407897883224606415044616),(952,3547433),(953,128452353101016640017170444),(955,1783483730447679532),(956,126035017979635242799349786),(957,1819512527466643500),(958,1842030525603495980),(959,14352044320389790793794),(960,14499618272979467206722),(961,14794766178158820032578),(962,14942340130748496445506),(965,124826092304153396034289690),(966,564568668182746413416221679752),(968,2531609),(969,18740564052032768300023828),(972,1026930671908069381),(973,11474343214599618478088),(977,3547447),(978,1139536612960837796),(979,15385134060406556999730),(981,1860050424959746098),(989,3547457),(990,626465367915483968906952704030),(991,702609375525134364),(992,11363649245956354228265),(993,1382790498649770401601173323471359296974061572),(994,101167217795220),(996,70125519862468134890045576),(997,999895335282401430),(998,8449622206189340754073),(999,130856783306911),(1002,19275996696640531701773550594036367368),(1003,3449161),(1004,3481929),(1005,3514697),(1007,15938536382617843548210),(1008,1801508028924248122),(1009,14610298737421724516418),(1011,1819522427433730106),(1017,124825059259460919339827222),(1018,833250051756556328),(1020,3514709),(1024,101167217877140),(1026,17282053251296826546188019068156821526),(1036,1026940575633997924),(1039,900800198816596040),(1040,981901280825409620),(1045,1134987379439861884),(1047,80273342496854),(1048,80273342496822),(1051,2810167),(1052,3481957),(1055,31133566412661804285370376),(1057,3481959),(1058,8302025743848334500000),(1059,2941239),(1064,1652857348336697348),(1065,684627416702812184),(1066,1008886589873487968),(1070,15237560107816880586802),(1072,1139531116745236680),(1073,31133566489239492302766102),(1074,881506399244266231986032812052),(1077,3449209),(1078,8301827554674377588872),(1079,12416385065),(1082,1400653572999610400),(1083,3209981195945246973981),(1084,107598382910851808959569961),(1085,126034354072493372836585513),(1086,138548934582325),(1087,1031448024021803144),(1088,119860593524856),(1090,3121473),(1091,10330573013989154013204),(1092,1396163716932059167),(1093,139103590686877),(1096,1013430876733251744),(1097,1062977069301235887),(1100,1607851595210227800),(1101,1031425481885687956),(1114,1013431976445812881),(1119,11474424316780132057138),(1128,812120101089506725772176728089),(1132,13208413748962578186278),(1138,36573843362459620236214292),(1150,711649014467035166),(1154,123709823869082),(1165,1693419987123503145),(1169,1031423831812808851),(1171,118761551200325),(1174,4464598511229095051300),(1176,10551960978765486694414),(1178,126033763704625420093005844),(1180,126035128849273411341033549),(1182,1013430875927584921),(1184,139102985756733),(1186,1026932878649892999),(1187,8302007721203017785480),(1188,574473094970082794893888102536),(1190,3468235611326772363289),(1195,116561655308377),(1203,299616552193149982701286268948),(1208,125358553636981),(1219,128108407095337),(1220,3969690553638714945877731433676775144420655140),(1231,2352977417163207235222985291218964),(1234,900818887359651892),(1238,11437841561061196996633),(1239,127557309161648),(1240,138553766912117),(1241,65289410570967669760229511),(1242,123709823844559),(1244,144295177574126863061208438789530416365572),(1245,125356406153333),(1247,80273342496888),(1249,8412616116501197168692),(1271,815219709120872476),(1277,16912425014),(1282,17613609726801645310645872814238875652),(1294,103366958043230825345597513),(1295,103366958043227526810714191),(1296,1139532216054775836),(1297,6936804533563372576901),(1298,12617996333166656921622),(1299,3416421),(1300,232759326963731751916120752136),(1301,11363577188362450542617),(1302,3383639),(1303,2810185),(1304,3383607),(1305,217896187293743957622208512008),(1306,217903138875537731510903971862),(1308,131401304367238),(1309,84628017489329074735357972),(1310,9298185943824139755625),(1311,10367493556174091599894),(1312,232759024547822918320613670929),(1313,12617996333166656643094),(1314,11437373172956055117855),(1315,841837009925958029095454613524),(1316,13208364209366676987945),(1317,103366367693365725098336287),(1318,972894630990749829),(1319,1387154318519672857),(1321,1067469668241670228),(1322,68010047175512486482985096),(1323,13208364209916567396422),(1324,977347095474798616),(1325,977365239832772680),(1326,977347096280104984),(1327,990910679572979865),(1328,2810197),(1329,11400556238304780271652),(1330,16980418780),(1331,1013431976714764489),(1332,8560262140434176311432),(1333,2352992273350557568511282491457556),(1334,8560118005452407636102),(1335,833265447134494760),(1336,139102986346669),(1337,977365238222061640),(1338,2941271),(1339,59156568563266547544185103954687098884),(1340,3416405),(1341,70126147119328882098487432),(1342,1391646373744869408),(1343,8117540287063462060180),(1344,8412724170455587283040),(1345,7221082576898040891447936035889250),(1346,103366515280836811043364889),(1347,8412616103304641421340),(1348,1013430875927609497),(1349,8006589573650897764380),(1350,11363739315200122454036),(1352,959370087072440467),(1353,287228385538451353318900097044),(1354,70125040170545079710187655),(1355,35062058772539289297477652),(1356,139102986346653),(1357,833250049474854952),(1359,1139529467276009620),(1360,833250047327371304),(1361,574473094970082794893887996036),(1362,3416373),(1363,139102986543292),(1364,139101979771037),(1365,10367592619970448998420),(1366,2793781),(1367,12581201904967103053844),(1368,2352977417163207235219136799080468),(1369,217903139613466042355362856980),(1370,103065206253218178899132484),(1371,19275915559573569796066474858350149652),(1373,1044936279962443912),(1374,68009493773195773224362132),(1375,120960574455877),(1376,125352446599209),(1377,3383655),(1378,1139541563179573456),(1379,905298849701363728),(1380,139103322153148),(1381,1013428677374107801),(1382,139103321890973),(1383,1071984268623323333),(1385,1337603178216423456),(1386,8560302678878136598664),(1387,1044961021927170212),(1388,255924466300154080670860513064004939239076029249142788),(1389,8302025743848065728657),(1391,11363716799950899028004),(1392,2150183033198643116711202311913476),(1393,1396149973036736550),(1395,846777897163399315),(1396,89464348029142593159110694),(1397,102762273731957281459183645),(1398,12617996333166656921670),(1399,11474298200596664598550),(1401,217903744076384856869003640854),(1402,102762421323925919114084425),(1404,130857723297873),(1406,67102393593621030745907350),(1408,1026930671908069430),(1409,11363577185613537116185),(1411,999920078253449373),(1412,120960977199261),(1413,123314344747336099095494722),(1414,881444743842984925567394422825),(1415,12138353934861957513224),(1416,2793753),(1417,26297272838392927807021076),(1418,12581075792630986752020),(1419,2352987321590326626475598363672596),(1420,10330847766002486419478),(1421,1396146123605008409),(1422,711616573504430103),(1423,1067457027616506011),(1424,12617969311017995755542),(1425,389300641935207681905832873525591345864708),(1426,7674606730971398152334),(1427,102766848799224181530730578),(1430,11474271178448809017366),(1431,9298019301845659517076),(1432,11474397264393022095380),(1434,8412562077158187901096),(1435,31058091870267404045425355146334599523536998932486),(1436,1022571721747150195846537592854),(1437,102763306749625409193877524),(1438,68010047252095123510665352),(1439,2150128559605231334346751075393563),(1440,287230502265566441726428758036),(1442,102762421305909871135719444),(1443,8302034753247081922712),(1444,157908300304598931825952128766717500637204),(1446,103669226351078687398985736),(1447,12581075822871382114326),(1448,9335065929974206242976),(1449,1013431976446255264),(1450,124523639479311455545344068),(1451,16912425062),(1453,107601666485341776270606372),(1454,109962438058089),(1455,16980418748),(1456,6896467445782699544811040324362322),(1457,972894630655205529),(1458,1071982620496699568),(1460,17282053251296826546201529867038933014),(1461,1135011021691650204),(1462,13208332683068834390054),(1464,1396180210076278806),(1465,900785902145167385),(1467,1139534415280119956),(1468,14942159953224739758086),(1469,102763306749625409194074141),(1470,972894627433619589),(1471,103366958029716727928602697),(1473,12751593567),(1474,1139534415078531225),(1475,1134993975838171159),(1476,86868264411159),(1478,1396163716931960863),(1480,139102516584605),(1481,68010047175511386971357332),(1482,421967749342159460831587756568784098344964),(1483,567647482688687419338054847308033073520677),(1484,841834288957424684241984397337),(1487,113944505508479128345944084),(1488,1013430873175613521),(1489,1032478869281604929203286196261),(1490,113944505517487427246546969),(1491,19275672138467954986321925487148081172),(1492,1067478469435760805),(1493,108202698242201285109932073),(1494,108202698242202934377373737),(1495,201218077605927),(1496,990910679572979869),(1497,1139527817539059832),(1498,108202919607636519910301769),(1501,108202919607636520111628361),(1502,123709823377553),(1504,1947346557761475259192859433156612),(1508,13134604256868827963428),(1510,1067469673342738564),(1511,84628054391824420939399176),(1512,84628054382809525573066757),(1513,3088741),(1514,1013431976714739913),(1515,462803294968600701273900144005811613515780),(1517,13909241365938074451976),(1518,299616552193149952464313827336),(1520,107598678076773038438522948),(1522,37480722140567033904218156),(1523,16980344941),(1525,107599010100150317097787465),(1527,2109588490735310581555671108583432),(1530,13134604256868827963460),(1531,123708548309145),(1532,16980082861),(1533,1819512527466668073),(1534,119860593524822),(1536,1139532215585316984),(1537,13208332683068297371689),(1538,106393183302011025042898976),(1539,119860794826872),(1540,8412688192242478907524),(1541,252563344724350999821138575364),(1545,257510268735388608101024530440),(1546,26598397344524330000916488),(1548,126034796825896133218549828),(1549,972894630655205523),(1550,846776247090651289),(1551,16980287693),(1553,1396146124410314777),(1554,1067478469435760772),(1555,107900909459610304393134148),(1557,1396172513025081391),(1558,11437445226701466550279),(1559,215511728767022),(1561,1139534415280120004),(1562,3991977687542609296293890848450006720660520964),(1563,102762421323925919113617413),(1564,3434472667045966905915179945552604041633259526),(1565,103366958002694580072947734),(1566,8302034751047723458720),(1567,8302007724501753921695),(1568,14966907014),(1569,65289410679069454651039877),(1570,11363649242107258052628),(1572,1013431976445870173),(1574,1044961021591658672),(1576,255046176679795867854066466838),(1577,1396163716931960851),(1578,127558718234797),(1579,130857722839121),(1580,103366958029716727928528918),(1581,2231322579063310946033274303594518),(1582,12654934865557425012774),(1583,120960776314949),(1584,19275915564526236647572706930163220500),(1585,1031445275444158665),(1586,1031448024491663561),(1587,1062977070509400240),(1588,19275996696640531701773557191911440404),(1589,1013431976446206112),(1591,103366404595866019574505497),(1592,139104060448981),(1593,1697887299444195350),(1594,2924853),(1595,10330613578821393367060),(1596,959367887847719065),(1597,15101190334),(1602,1013430876733087897),(1604,26297272838392927807053849),(1605,8117540287063193264261),(1606,84628017489329076144701465),(1607,299612623073582792313586130969),(1608,421967749342159458715783104809592705564676),(1609,1031427681110368425),(1610,1013431976714305681),(1611,4464580491881843695638),(1612,8707908163810620702888),(1613,15089819494550180372486),(1614,981897982155882520),(1615,128452205653178585480462344),(1616,959366236768223379),(1617,1693419987324829749),(1618,8302007727800557535380),(1619,846844682090604492249562013718),(1620,1387155418031472669),(1621,124825059259460919809728537),(1622,10330573045875393896456),(1624,1031443076219478164),(1625,130856984756383),(1626,13893091487),(1627,55617081744409742328004743),(1628,139103792046244),(1629,8302034753247350349981),(1631,1013430876934635615),(1632,84628054328761381772509201),(1634,11363757332347545362452),(1635,11363716796102272589844),(1636,1139529467276009625),(1637,171550077696814492287428857385731921801498371405698644340618870788),(1638,299616552193149952464313827348),(1639,255046176938117856474140295190),(1641,881448370657337264749968695332),(1642,1013431975707672733),(1643,1013430876330598560),(1645,959377233696465029),(1647,252559716987521837668862312452),(1648,125352446599222),(1649,262463237744553761983627837444),(1650,11474370266987869519910),(1651,2150158272886700134584118252052486),(1653,247607956756593339174915981316),(1654,232759326963799318555384815636),(1655,232759326963799318555384848409),(1656,1008926177124515936),(1657,1139541563179376841),(1658,262470492037476332790507159556),(1659,1072180899670766655730818007062),(1660,93091568209844249846685716),(1661,8560118009301034123397),(1662,103367622112502831381028934),(1663,12617996332616766398486),(1664,419247151880939454853230208444748456411142),(1666,103915929854108),(1668,119687567288493311217205314),(1669,17614096571487847391846150224063021060),(1671,990909029500002437),(1672,11437373172956055117849),(1676,17282053251296826546188019068156821535),(1677,11437445230550093045801),(1678,93695551328666361425813529),(1679,84628054139606348930883592),(1680,12544673229832528240660),(1681,126034796753829742013726788),(1683,846844681869239042170750574599),(1688,8302034749398522790045),(1689,262463237744567271133242507268),(1690,2150158270771006118244577152786476),(1694,1072180899449401205105204060198),(1695,139103590686933),(1697,881448370657337264749968433157),(1698,68010268698600095110856849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec2fd82d310b9 0x6a609084e682cf 0x1b6434683010581 0x72633084e319e6) (w 0xb0409086730d11 0x1b5c36c8497075e 0xf4c1c642458cc2 0xd142058166859b)) (q (w 0x14a0b3c507068e 0x72029c2750156 0x76008801b002e 0x91416785cd0b9e) (w 0x8c430040ab91b6 0xcf60c580368603 0x1c321bbc2c10db5 0x172c114437d8b96))) (q (q (w 0x238409589030453 0x2b644ca4397917a 0x141c0ae8023074f 0x16142bd80e70406) (w 0x1aa445e899d0da2 0x14cc291804307e2 0x2e6436843c589e2 0x1aa4278899d078a)) (q (w 0x325c37288bd0a66 0x21a453c88730e72 0x25b42f08867145a 0x1c321e2c6e90002) (w 0x1b9446a82cf164e 0x22dc29986a909e2 0x17844348a791176 0x325c09e88b30b96)))) (q (q (q (w 0x41e280651192 0xa5422c43cb8dd2 0x327446184dd0c7a 0xb3c46685910856) (w 0x22cc2e588b7048a 0x140406a83fb084a 0x235416785750a0a 0x148c2e583cb0dca)) (q (w 0x4f453c8a2d1166 0x178464b886910ce 0x19446488b71176 0x1aa42788041078a) (w 0x10637480010a66 0x33c214ac55514a9 0x1ef412285cd0b9e 0x3541e2c90f1276))) (q (q (w 0x17844348a790a0a 0xdac64b8991027a 0x1aa4278895f13fe 0x2c021e5c0030a66) (w 0x123a1e8c3fb0622 0x262a1f1c5c305de 0x28b429183ef85f2 0x13c41e885010fe2)) (q (w 0x2a840a985330d52 0xfba1fac11f0006 0x148c21ec425057e 0x35428287f1145a) (w 0x1aa4278830b07ea 0x25821facc970a66 0x3dc4ac8af50cb6 0xb042c885a10db2))))) (q (q (q (q (w 0x172c10a87cb03ca 0x3de48e896b11fe 0x7964ea842b1421 0xdf4484842b1711) (w 0xdac0a981e50f8a 0x141429180d501ee 0x21a44338a79145a 0x47c1fa813d0bc2)) (q (w 0x1aa427883cb192e 0x10437280030a66 0x269207bc0010dd2 0x148c10a80d503ce) (w 0x29e451689010a0a 0x21a4433811f027a 0x25e44b685e1192e 0x1aa427880f712a2))) (q (q (w 0x1ba402080030a66 0xdac1e240f78002 0xdda1e5c00312be 0x43442a807500a6) (w 0x148c21283cb01fa 0x47c09e8a2d121e 0x26442f08c9710ce 0x13c44af893b13fe)) (q (w 0xf2e2ba80030a66 0xfd6274863d0d15 0x289c23244878ce6 0x33f453287ff1326) (w 0x1aa427883d1087a 0x54c4ce830b1316 0x325c08f85750616 0x1ba437280f70796)))) (q (q (q (w 0xc0208aa10002 0x9d4190829687a3 0xd3c160883100ea 0x3f4086899d0db6) (w 0x2a84185892507a2 0x1b9407b85750006 0x172c167430b8082 0x24744b588ff07a3)) (q (w 0xdac0a981e4887b 0xc2ba811f087a 0x3340d78a5488cb 0x20ac245857b00ea) (w 0x3f4086850711f2 0x2e1c23280d50212 0x1429986a909e2 0x15d408f843d06d6))) (q (q (w 0x1f141be40cd8006 0x10040d28506835f 0x6bc46b89091222 0x14cc35484f114ca) (w 0x15d40028153159a 0x10bc3f141a586d6 0x172c05581ad0af6 0x2ae2ba8acd000a)) (q (w 0x235c484857b03ad 0x69c3cc86f10156 0x2b342ba800514ca 0x354283848b07f6) (w 0x148c21e80cd034a 0x4fc53c8a27145a 0x219c08f813d026e 0xc2c2f08c9710d2)))))) (q (q (q (q (q (w 0x14cc35484f10796 0x1ba402086e50006 0x2ae07b85750002 0x13c421381d70919) (w 0x3362bd85330d52 0x237a0d2c0ab12d9 0x15544b980cd03a2 0x28b42f687cb0a46)) (q (w 0x219c2e5821514f2 0x4fc2f0890110d2 0x47c0d2813d026e 0x24844bc8985192e) (w 0x1b9407b85750156 0x14cc2788041000a 0xbb2020c6e90002 0x18f427340ab8056))) (q (q (w 0x59c05540cd9392 0x2ae2838505068e 0x1dea07bc6e91321 0x30ac23787a70d7e) (w 0xd0a0d2c42f0bea 0x27da0d6c39b047a 0x13c420381ad034a 0x1c143d188690d52)) (q (w 0x326c19685e110e6 0xc2e4d580f50dee 0xfec185826f13e9 0x9be4ff800312be) (w 0x6b42fa84910349 0x1e8c29986a909e2 0x289c53c88730e0a 0x69619685e110d2)))) (q (q (q (w 0xfca185c3910ef5 0x15d405c8c0b034a 0x13c421d826f0a02 0x21a453c85330d52) (w 0x1c141968ca913fe 0x3d437b85e110e6 0x6964d58c9b102e 0x6944e4842b13ed)) (q (w 0x158c37d8374834b 0x2ac0eb802b0856 0x14142838a8d02ce 0x3dc1968137034a) (w 0x28b429180430dca 0x21a4433870514f2 0x26ac2f08c9710e6 0x429986a909e2))) (q (q (w 0x102055c0410dd2 0xac1d340f783da 0xe5c1ce857b0682 0x14439870509fa) (w 0x219c51685230086 0x141c282848b0aea 0x17844348a7909e2 0x22f464b86a90a66)) (q (w 0x402080ab01ee 0x16943e581d081ef 0x47c37288d5034b 0x22c410885cb116e) (w 0x21cc382832d1952 0x4f445980ab0bc2 0x3dc0328041192e 0x79c1f740f78002))))) (q (q (q (q (w 0x47c001895304e2 0x6920f6c0f301aa 0x23fc46e81a58b96 0x792137c91d12d6) (w 0x7420f2c11f03ce 0x24242e587cb125e 0x69448942718b4a 0x794138842b1286)) (q (w 0xc372826f03ce 0x4f415480d5023e 0x219c516852303da 0x2ac27885330bc2) (w 0x1040798001192e 0x239a0f2c0f70dd2 0x9bc0f381e50f7e 0x3cc0f6813d0552))) (q (q (w 0x1b9408f800301aa 0x17844338a2d0a46 0x464b84f10a66 0x1ba402080ab01ee) (w 0x29940d38a8683cb 0xfec282857511f2 0x21a453c84f10a0e 0x86435485330bc2)) (q (w 0xc4c0d3889c83db 0x4943bd826107d6 0xac37b86f105da 0xcbc1a08c3903ae) (w 0x32a41ce857b0662 0x7bc10e895303da 0x1eec0a680050006 0x1b9402188730e0a)))) (q (q (q (w 0x13c428383fb0a0a 0x14cc2f0886914f2 0x5c36041d78d52 0x98600b848e83db) (w 0x335c2f68b5107c5 0x15d44ce898b0aaa 0x75c17c84f10a0a 0x219c51685230dca)) (q (w 0x2ac07b8001192e 0x21a453c84f103ca 0x1aa429980410bc2 0xac1cd8cea8157) (w 0x4dc546834502ce 0x141428380ab065a 0x148c02186e503ca 0x219c3828a79145a))) (q (q (w 0x178464b887310d2 0x1aa42788041000a 0x600080030a66 0x10603a814502e5) (w 0x26ca021c1430679 0x100c68540ab8aaa 0x36c07586fa81ef 0x75e00c804282cf)) (q (w 0x12420f2c0870529 0x9c65138a790bea 0x35407982a902e5 0xbe626e85ee852b) (w 0x38407a86f10c09 0x148a19ec5070a02 0x79a1bac42b169a 0x265c00041e78432))))))) (q (q (q (q (q (q (w 0xe5e08483bc86fb 0x141c50180d51135 0xc0427943a797ea 0xa606a802906aa) (w 0x1f244678055179d 0xfec31e81a70052 0xe9c4e784250862 0x282c19a8bb50c32)) (q (w 0x29e451387a71586 0x21cc43488670e72 0x13f437485e113f2 0x190c29986a909e2) (w 0x191c32284670c92 0xdf40018965136e 0x2f02014c00112fe 0x5644b38d270046))) (q (q (w 0x2f2450143018a0e 0x23ca1d3c231049e 0x3540738357076e 0x1b943748a170602) (w 0x1e9c5168335074e 0x1e8c39c8a79144e 0x21a4433813108c2 0xdac2f088cf10e6)) (q (w 0x14cc35484f10052 0x26dc323846d0c92 0x44bf800312ca 0xdac014430186fa) (w 0x233c4bf800312ca 0x41be830100ca 0x1ae43d588668007 0x14cc0018997065a)))) (q (q (q (w 0x600084f10d52 0xe61d8a7516d9 0xa647b80e711a5 0x1162032ca751875) (w 0x122c19b430187f6 0x101c046874286fb 0x17d43ea43a78b0a 0x50c0a289be877b)) (q (w 0xf8e2c988808797 0x17c42f68cd509ba 0x19cc19081da87df 0xf8a1f9c63d03b7) (w 0x100e5a38cd508fa 0x63406344278c7a 0x141c0758380831b 0x29e449c8a31145a))) (q (q (w 0x290465687330e62 0x4c420084f100d6 0x168c440438183f6 0x17cc21ec5c70b86) (w 0x118610d84ef07de 0x13c42838b111475 0x119e1fd87c888cb 0x31ba1f9c2af07e5)) (q (w 0x9d414f446d98ba 0x310c1e542758642 0x17444698a5d042a 0x2c5459d448b93a6) (w 0x4c40ab448d8406 0x2cec10187fb0e72 0x23dc278802911a6 0x124627785f2891f))))) (q (q (q (q (w 0x29c44082c1154d 0x13bc59285c90b8a 0x792053c94b192a 0x22020f2c9d30916) (w 0x1934001448b8b92 0xc842788a0f10c6 0x8c44318a0e8007 0x1d44df80fd06aa)) (q (w 0x252c160800300f6 0x172417c400393a6 0xd3c65b89be894f 0x12d60b980fd021a) (w 0x8aa057c195015d 0x2bc1aa88810526 0x1ec03a89bf01fa 0x252c1608321096a))) (q (q (w 0x129c36d8a1b042a 0x283a057c2151436 0x7920caca2d1876 0x29c05741e5829a) (w 0x1a22053c2151436 0xb0436a83210cea 0x4340cf89be815f 0x80c58b419f81fa)) (q (w 0x234c47b80290457 0x129e2e688808527 0x15d42c08a9911ed 0xfd4117829e896b) (w 0xc19080870c7a 0x2bd2001c94b0582 0x1aea117c4f100e2 0x9f4305849d0642)))) (q (q (q (w 0xe5c08483590622 0x274a188c639049e 0x2014105842b158e 0x245a25bc0551466) (w 0x283c25b83c91966 0xa6412e83050606 0x9e413e83210542 0xc444698c931296)) (q (w 0xc46127894b0c72 0x29e439b86ff09a9 0x26fa25bc79d0f42 0x106020817300f6) (w 0x13ce32d86390c15 0x158e47b85810525 0x10e20cfc19f1101 0x18f423e8567809e))) (q (q (w 0x17e43618153057e 0xafc31e8a948aff 0x14aa2c4c9bf010e 0x10942da850914c2) (w 0x69c15f828107f6 0xa0606a808709e2 0x14260d382450845 0xa8417d82c11925)) (q (w 0x93c043863b053a 0x3de09b80f68b17 0x287c237864b0df5 0x1ec03a882a8b1b) (w 0x175613e8c1c8b83 0xd66084827d06b1 0x117a2f0c6f11a11 0x2a8c23884b90846)))))) (q (q (q (q (q (w 0x10fc2db80f68bf7 0x10ac50e8a1f1876 0x26e207bc4f1081a 0x110c57a8063003e) (w 0x28b43ed87f915da 0x4dc09f88351076 0x10ac63088630c06 0x100435984f10bea)) (q (w 0x1acc613860280c7 0x18663598c688c2f 0x2eec21f866b15f1 0x11460546358856) (w 0x191e3ce83628c87 0x55c0ac83dd18dd 0x56609887370dfe 0xf76073820308c9))) (q (q (w 0x192637b884b0cb1 0x183430580351799 0x9ac402403586aa 0x9f41a9464d8862) (w 0x5643d081228cff 0x2b0c2c641238df6 0x2ad4280458d945a 0x2bd42668b0a8d77)) (q (w 0x200c37d8a790fb2 0x28741ba80210ffe 0x68235fc4f100c6 0x102455b85070042) (w 0x11bc38781670246 0x17d435985830c0a 0x13c429a81310c9a 0x1143d083668343)))) (q (q (q (w 0x80c64481590246 0x13fc23783370e22 0x14d427884070812 0x8441f740458262) (w 0x22b41c089170b96 0x13f44e9855b08c2 0x14d424789fd0d66 0x2e520acc00111a6)) (q (w 0x141c2ff80eb0ca6 0x1ffc3d18a79144e 0x6842178c6f100e 0x4c429a84f10c9a) (w 0xcde2fa85790d66 0xe062e58211084d 0xcdc21784ff1625 0x245c0fd83c90342))) (q (q (w 0x56421d8a0f0702 0x13f4361848f0af2 0x281c469853504f2 0x274a0d0c00113fa) (w 0x19cc1ee83f50802 0xebc16088f70242 0x68450d86db159a 0x234c29a894b0aea)) (q (w 0x44fe8a070d66 0x2bd4530840c8343 0x2c24440433789e2 0x164c3388880884f) (w 0x1b065a38cd50dc2 0x2d32368c7a316e1 0x32ea388c40d085a 0x44cd47238b4a))))) (q (q (q (q (w 0x1ca63668c188e4b 0x4f4395cb4f0a01 0xfec21289170b0e 0x69c15f81e511ee) (w 0x10ec35784f1072e 0x1cfe08483548e5b 0x2b0c351835d16d9 0x1aec3f887f90d8a)) (q (w 0x23dc2c38af5045e 0x17d403182310e7e 0x18e45038a0f0802 0x4357800509e2) (w 0x76a031c14d0e4a 0x42439f867f0492 0x1aea0edc0011296 0x10042fa86350c9e))) (q (q (w 0x1fdc3ec87f11586 0x161c50784f115ea 0x450381db11ee 0xd20edc6af0d86) (w 0x13f403181db049e 0x281a031c00113a6 0x123c0ac81310622 0x13c427e806311a6)) (q (w 0x44fe8725000a 0x1e4212846680c7 0x4040898b1308ca 0x7ec1f9867f01aa) (w 0x4c41888381122e 0x18f439688d3091e 0x9e427884fd00c6 0x1abc4fe894b0e4a)))) (q (q (q (w 0x15fa031c0010d86 0x14b43578a070502 0x234c1cb88f70b0e 0x40629889d30a6a) (w 0x93c491807d0b11 0x79448b813d0202 0x14d429888d313a6 0x44fe872500c6)) (q (w 0x1f612784f280c7 0x15d4080c22f141d 0x1f450380030db6 0x6bc2c8819e8227) (w 0x245c10a85cb014e 0x2b34089811f027a 0x450d894b048a 0x12ec0f78464814f))) (q (q (w 0x2aa41a9888101aa 0x23dc1db86f30b4a 0x4359840107ba 0x44c03e8a068227) (w 0x274c05388d30ab6 0x29e0008a1b09fa 0xc36d850f06a5 0x7945038917027a)) (q (w 0x10ec00081a700fa 0x44e5668a1a8007 0x15ec2c284090e75 0x13c4359829307ba) (w 0x32242578131000a 0x1cc45168a3119de 0x23dc10180291476 0x484633415991a6)))))))) (q (q (q (q (q (q (q (w 0x281c649865b075e 0x18f4001811302b2 0x286c4fe894b014e 0x52c01840038002) (w 0x1f40f285090063 0x14c446989d3034e 0x13f4001852d0a6a 0x450d89fd1296)) (q (w 0x1cc2001c72500c6 0x82c035815b032a 0x274c2ad8461115a 0x4c44fe84f109fa) (w 0x44698535091e 0xe8c32986d280c7 0x1e8c6118b950d36 0x289465588071106))) (q (q (w 0x2c5c07583c9000a 0x14d4357813103f6 0x168c1f140a789e2 0x101c32886ba8227) (w 0x29c2df85bd08de 0xf2458b864d02ce 0xe042fa891703f6 0x13c427e8a070342)) (q (w 0x1abc3618131000a 0x27f429a848f141e 0x6a2053c00111a6 0x2d1c360811307a6) (w 0x18f44a585cb0422 0x2ec18c877a832b 0x9413483330e36 0x2c6c61187350046)))) (q (q (q (w 0x119425b8a3b0246 0x1c3c3f7816709a2 0x133c302878108de 0x14d400284f10b7e) (w 0xf240fd86af0262 0x2e52011c5790b06 0x3ac3d183eb0632 0x32ac0e588070f62)) (q (w 0x143678023144a 0xf240fd81310a6a 0x19cc1908b648047 0x2c5c06a8356804b) (w 0x86c45680230177 0x27f427884fd168e 0x245c0fd86af0262 0x234c29a848f04fa))) (q (q (w 0x104430840239296 0x15d405d41238cba 0x170c2e388808177 0x48c05d802302cf) (w 0xf24326802504fa 0x93c0ca891703f6 0x18f450780a70bf2 0x1abc24780630876)) (q (w 0x252c13c84f109fa 0x234c098853513fa 0x10ac50740238002 0xa41018b13014f) (w 0x27f44e98acd11ee 0x2d7a05dca1b11a6 0x281c0cfc0250582 0x286c05d8acd02b2))))) (q (q (q (q (w 0x1fd446985350046 0x1c9413c89fd0006 0x129a001c0011296 0x176407b40238b9e) (w 0x40409b8a0f0d7e 0x1fc43fb8a2d0fb2 0x13c42008af5066e 0x2ee2978001000a)) (q (w 0x301c33983210d15 0x18f44a586f30baa 0xa7c18186e081ef 0xebc16081210ce6) (w 0x1bea0acc36b06a6 0x101c269846f013a 0x14042ef8185095a 0x29e441281d903ba))) (q (q (w 0x1ffc51683c90e9a 0x8c5128917100e 0x37c07881590b6a 0x14bc00284f101aa) (w 0x1acc25a894b048a 0x8244e9863d010e 0xce41e981ea8343 0x15bc4a4805302d6)) (q (w 0xf2c4df85af084a 0x43407e82cf0a4e 0x1fc40ac8917145a 0x2d0428285b50b76) (w 0x174427884fd0342 0x12d44a582450a5e 0x18f40438a070d66 0x482029c8f713a6)))) (q (q (q (w 0x1b8414f816b87a6 0x295c30e866b04ba 0x301422c41a18bea 0x209c0d084250a42) (w 0x14143f88a791586 0xb3c06a8a0f0a1e 0x4f448b80230e1a 0x3dc47b820900a6)) (q (w 0x2ec4e980870c7a 0xdac03e8a070d66 0x91429784f1029a 0x1b9c50d84b51296) (w 0x2ee00087250006 0x1e9447b83fb0a85 0xd4a0d0c24f0882 0x220427381a98516))) (q (q (w 0xedc37980d50c7a 0x4042b18b1713a6 0x8340d08a070d66 0x12d405d88d30262) (w 0x14bc4a584f1048a 0x1c9400186e71436 0x1e422f40038002 0x1bcc5118ae7180e)) (q (w 0x1ffa03cc63d04f2 0x100435d40bb8e52 0x8bc05d8c3a8343 0x1ac22240bb8bea) (w 0x17bc64a84cb112a 0x76e21a8016835f 0xa0600180011305 0xc462c885a10ad5)))))) (q (q (q (q (q (w 0x218c3ff8a79172d 0x14c435b84f11876 0x2aca19bc5f50802 0x5141c5435d8482) (w 0x117c25c84388703 0x10c020438b88b6 0x82c45640419296 0x1cdc3fc84d48087)) (q (w 0x28ac3c78797145a 0x79c47b43978262 0x190a0f3c0d501e6 0x149c5128365095e) (w 0x2bca1f1c32d09e2 0xfce21687110076 0x34242668a2f1449 0x3d464d86f11616))) (q (q (w 0x34d2230c57d01c2 0x1f641b184cd0786 0x1fec3fb823d0f46 0x15dc23085071566) (w 0x10041f986b70afa 0x32a2230c4f1065a 0xcb45758467955a 0xbee17d8276891f)) (q (w 0x129e2dd83c90291 0x12e62c185790e89 0xcdc11786cb0bfd 0x289c35b85f50802) (w 0x283c2788c3b0ffe 0x29b2117c0011436 0x8bc503863904a2 0x41e5814500f6)))) (q (q (q (w 0x32c19e422f823e 0x16f453c86ff03aa 0x5243ce87a10b7e 0x13c454b83c9148a) (w 0x245a065c39f0d6e 0x26f414080cb045e 0x526000899b1436 0xcb40eac46716f5)) (q (w 0x5942e583ee845f 0x26f40658149122e 0x266c11788f70432 0x27f427882811436) (w 0x4bc0d341498002 0x274c19bc4e9057e 0x8640a4833d94ba 0x286c4cd822f11ee))) (q (q (w 0x234c4fe84f10502 0x1adc4cf41498002 0x133e1e98afc88cf 0x283c3fb842b193d) (w 0x10402a857515ea 0x100423380d5052a 0x41c20f8667140e 0x245c21d84f109fa)) (q (w 0x44fe821919aa 0x41e26e88808083 0x252c01b85ef031e 0x283a14ac21919aa) (w 0x2bd43fb883917c2 0x197c50344d38802 0x19c4344864f09a6 0xa542ba81130bc6))))) (q (q (q (q (w 0xfbc090804102de 0x133c06386b709e2 0x27f410c85cb0f96 0x32c000894b122e) (w 0x23dc196839f137a 0xa0450d899b045e 0x52400088d309e2 0x8bc47b8219067a)) (q (w 0x286c27889fd1336 0x1b9c00088d30502 0x266a020c0011436 0x40a6843b00c6) (w 0x25426880b680c7 0x494456803f007a 0x86c37887130fda 0x2d1c302877f15c2))) (q (q (w 0xcc42da85bf0a4e 0xd041a2802b1486 0x2a9449a8a2d0e36 0x1cd42ba85830af2) (w 0x55c58b87330e62 0x23dc0ca891703f6 0x1adc27884fd091a 0x3b40a6839f137a)) (q (w 0x266a01ec9d313fa 0xa04031803d0262 0x40208a1b0002 0xf60008a1b0dce) (w 0x2202020c4e50be5 0x85419b40638b86 0x27f429a88d30a5a 0x25629889d30a5e)))) (q (q (q (w 0x3cc05bca971335 0x1adc19b821911ee 0x245c50d839f13fa 0x14bc2968281012a) (w 0x14d4469853113a6 0x55a01ec001007a 0x20dc444409583f6 0x172c65d40cb9496)) (q (w 0x3b435b83968293 0x7ec1e48a3482df 0x10c42178cf4832b 0xee01d8444845f) (w 0xa5621283fb14d5 0xd1c176802b0a0d 0xbb635b8aa514f2 0xe443268c9b0689))) (q (q (w 0x11bc3c187e10786 0x13c455282710f4e 0xcb401e86c30d6e 0x289219ec5f50502) (w 0x16ec1cbc889106e 0xcb419e864687df 0x9a41b4433d8502 0x1df42178137078e)) (q (w 0xe441698ccb0df6 0x6b41a2840b0a0a 0x2a9453c87a704e2 0xf436186b709e2) (w 0x9c62fa8281065a 0x30a1b4c13d07dd 0x1f6401d40a98152 0x1034216880315e6))))))) (q (q (q (q (q (q (w 0x149c01587c28077 0x32a41a385070a0a 0x1e845528a790dfe 0x1adc27883630f3a) (w 0x10241ae43ef865a 0x102e64d86fb06bb 0xc7e192831f018d 0xcf20cec19d1449)) (q (w 0x158405c81f10792 0xa0435b84f115ea 0x283c038803d0d86 0x1c600089bd09e2) (w 0x1adc55b869f0691 0x28b461d81d28173 0x141c23387f1071e 0x8642f68a5d0802))) (q (q (w 0x1adc27881a30b4a 0x312428241d3865a 0x8540f8c7f914ba 0x119c48b87970802) (w 0x326c40b8070864b 0x132c52e832d0076 0x8642f785ed1336 0x13c407988f70b4a)) (q (w 0x234c4de803d0502 0xee00089fd0b6a 0x1c62c885a11101 0xe746548a970649) (w 0x266c19681d311ee 0xa0435b84f10076 0x27f42da88d3007a 0x69448b403b8002)))) (q (q (q (w 0x8640d2c99b027a 0x44a580f311ee 0x2ab405c4325823e 0x1bec20482410a0e) (w 0x16fc09d813508de 0x245c1ce83a70b7a 0x87410a88f7115a 0x1adc27881ef0432)) (q (w 0x10fa05cc001137a 0x1c8c2f78a5d0996 0xe743ec88f70b4a 0x1adc28384670fee) (w 0x1644440413593fa 0x29745a885ed187e 0x4d4200813b93a6 0x266c196813d122e))) (q (q (w 0xec29083250172 0xf414084f113fa 0xee2da800111a6 0x2e6135843115e5) (w 0x2c2c64d8135941e 0x266c19689bd09e2 0xf0c1e38ce28483 0xd8c0d683e30c96)) (q (w 0x1e8c3828a2d1586 0x90428087fb0fe2 0x266c19689bd0d6e 0x3d4070800109e2) (w 0x118408042418502 0x44cd89bd0502 0x342409a86f0864b 0x3d41928241080e))))) (q (q (q (q (w 0xcb42dc89bd01c2 0x427882811336 0xc961ed83628483 0x141c23387fb0f46) (w 0x266c19686b709e2 0x1f7a1a4c0010502 0x1bc43f38187019e 0x17d419e80b90786)) (q (w 0xf436186b709e2 0x1cf45078281065a 0x102468487850f06 0x123c1208349080e) (w 0x16dc2dc89bd09e2 0xa0400085bb1336 0x295c615866e819f 0x2b0c120ca0f030f))) (q (q (w 0x14043fd87f10f46 0x2164585846f080e 0x102c19689bd0d6e 0x33c290813f026e) (w 0xec2dc85b71336 0x44de828109e2 0x1bc411e84628077 0xcb41f98863033a)) (q (w 0x7444cd82e7141e 0x13c42f68a5d0802 0x38401d894b137a 0x86401e85a501ea) (w 0x27f414080f311ee 0xe5a067c00111a6 0x172c48b899b065a 0x27f401d8281019e)))) (q (q (q (w 0x29745a840cf8002 0x23da19ec9fd13a6 0x32a42e581d383a6 0x201c1e48705122e) (w 0x266c1968a25033a 0x234c01e8281019e 0x33e00089fd0076 0xd2648b813d1335)) (q (w 0x86408f894b0349 0xf414080f311ee 0x33c00089fd11a6 0x30fc2e28880834b) (w 0x252c2d281d0872f 0x85408f85cb0f96 0x1e5c20081f0874f 0x23dc1ce8ca908ce))) (q (q (w 0x245c10a85cb074e 0x13c44cd832d027a 0x234c01e82810d6e 0x694067800113fa) (w 0x3d409a86f6819f 0xcb44de84f101c2 0x141c1698ba2826b 0x4d45a08345068e)) (q (w 0x29e40d6877b0efa 0x1ffc1e183c70e0a 0xcb4512819d100e 0x1adc00084f11336) (w 0xec01e86c30502 0x6b432c85fe826b 0x17d42c6878f106a 0x33cc01141a5865a)))))) (q (q (q (q (q (w 0x15dc27f81a483e3 0x1b0c35b84f10afa 0xa0407a80e1007a 0xb4e1e1846a834b) (w 0x5d402a8375141d 0x13c44e985570802 0x53a1bac4fd0002 0x32443bd825d06e6)) (q (w 0x8c411e87a31856 0x1adc28086170ff6 0x3d407086f7065a 0x8c40a7423d8bea) (w 0x1f84300825d06e6 0x1e8c3d386591922 0x20d440387ff035a 0x11bc2c68a1f0f1e))) (q (q (w 0x17d44268009065a 0x1e8c42181868013 0x109457688071006 0x11a42af8c0708b2) (w 0x8f41fd84070012 0x21c31e8a0f034a 0x326c426885906ea 0x13c44cd832d027e)) (q (w 0x252c4de86c30d6e 0xf408f85d10002 0xa0407a80e101aa 0x2410783488013) (w 0x414080f311ee 0xd14092830a8013 0x2c2c28287fb0e0a 0x1e743ff8c2b143e)))) (q (q (q (w 0x1bdc37d8a0f04e2 0xcb409f813706ba 0xa0435b84f10e4a 0x4d40048001137a) (w 0x4469803b019e 0x16f41e483ee8013 0x234c10a813a8077 0x64c28240cf93fa)) (q (w 0x33c19e839681c3 0x234c10a89d314ba 0x89465440cf93fa 0x15d42d288f701e6) (w 0xcb453281258d6e 0x281c14084f10e4a 0x44fe803d0012 0x1b8433b8426826b))) (q (q (w 0x1b6c332821307aa 0x224a09dc94b0dae 0x2d7c1d882130242 0x8a0a7c6390cb6) (w 0x4ee09d86d70cca 0x16b42cc814f1101 0x23dc48b813b029f 0x1c94196848f06d2)) (q (w 0x252c01e828109e2 0x4d40008009140e 0x157c257837c8013 0x22042328b13162e) (w 0x22b427084d70416 0x1c8c6a285ef0ab6 0x1b0c27884fd0b6a 0x68c098814d137a))))) (q (q (q (q (w 0x28aa09ac9fd0422 0x6741ec88070e0a 0xcb40768ced19fe 0x1e4464641878262) (w 0x64e19682031952 0x13c44fe81250269 0x245c19680ed0d6e 0x23dc0c38131032a)) (q (w 0xe6c51541358326 0xf0c1e38aa50efa 0x28d458b87331616 0x6961068c770b72) (w 0x1c940988187026a 0x26f401e86b709e2 0xa0400480ed0002 0xe44615877a8013))) (q (q (w 0x4ac04a403d8736 0x8962c88378812b 0x1435b84f10349 0x61e098818701da) (w 0xbaa0d2c00b083d 0x4fc05c423d9586 0x8e42008ab08173 0x2abc28242718d6e)) (q (w 0x20d43b8823c8503 0x17d411c8601107a 0x28c40bd423d865a 0x9c434f8ab682f7) (w 0x2a9411c8b0284e3 0x9c2185c79d096e 0x9c635b82390802 0xd921a4c6b31681)))) (q (q (q (w 0x4c435b832d0616 0xd044a088648617 0xc2e076830a86e7 0x18321bac5fd0a0d) (w 0x18321bec60907ca 0x27d212ac41904aa 0x24fa1c8c95f0c62 0x8b448e86311972)) (q (w 0x21c55d43978c42 0x18c44a8439b925e 0x350c17543a792f6 0x1e7c51386ed1086) (w 0x8e42fa86b30f3a 0x33c48b43b1865a 0x6d404681f287b3 0x7ce132830a811b))) (q (q (w 0x1a543488ce506c9 0x1fec67b87f08617 0x207a185c30b0a0a 0xf8e00d8011002e) (w 0x25ea1f2c6231285 0xfbe0028a0302de 0x1ca1f9c7910681 0x28b43d587370ff2)) (q (w 0x28ac3c787971462 0x1ce35484f1065a 0x283a138c63304e1 0x14039440b8c5a) (w 0x17f41a0407381da 0x201c3ff8705126a 0x198c1e980c6881b 0x107e191868a8833))))))))) (q (q (q (q (q (q (q (q (w 0x109e33182d90d09 0x1c62230c3b11a35 0x119641c84638c4e 0x1632003c0070d11) (w 0xa04203878f0aee 0x13c41ae8ab3068e 0x6b2234c32d0d6e 0x3d4648831514c6)) (q (w 0x222448b80cf08d2 0x9941d880b918a6 0x189c4cd81f3065a 0x281c50786b70472) (w 0x13c450989bd1306 0x2d7c1dc8c9881eb 0x245a0f9c6370cb6 0x3cc1ce80cf152e))) (q (q (w 0x7cc47b848f0326 0x274c07a84f11336 0x3d64b489830d6e 0x2cda0f9c3d30e39) (w 0x1f6c3fc84cd039e 0x73e200863309e2 0x20ec3198b0d141d 0x73e50989bd039e)) (q (w 0x1f6c2918ba1087d 0x2c3441a883b145a 0x169410c8a0f0856 0x234c47b81cf13fa) (w 0x100413880ed01e6 0x281a0e7c4f10c66 0x5da138c1cf16be 0x47c107813b038a)))) (q (q (q (w 0x2bcc469891711ee 0x5bc2538265091e 0xe3c4cd836d065a 0x13c4507842b04e2) (w 0x73c50389bd1426 0x155c4fe898312d2 0x4ee07a843b09fa 0x4ec0e7888b140d)) (q (w 0x5be07a898312d2 0x283c316842b1869 0x1fc411982371586 0x1a7c198832f09f6) (w 0x13c42ba81250a0a 0x196c35b89bd1426 0x281c53281cf140e 0x260c47b80f3039e))) (q (q (w 0x3d44b4813b02de 0x135c2e485e881eb 0x1a41058bee8277 0x7161068cec82df) (w 0x266a0e7c3870775 0x8ce50980cf026a 0x2b6a11bc0630bd9 0x297447b88ad0b4a)) (q (w 0x7bc0fd81f503fa 0x18a0fec9fd13a6 0x16942f684bb067a 0x18dc09142718432) (w 0xcc635585708247 0x2a121d8c2cb17c9 0x1434343b989ee 0x11ae1f88c0a88d3))))) (q (q (q (q (w 0x6b2246c6b31a85 0x9f40c641ad8d6a 0x129e1b5858a831b 0x33b219bc555066d) (w 0x15044b344af8a6a 0x7961b581e4899b 0x652117c3f1045d 0x83c01b41958252)) (q (w 0x13463598ab6806f 0x1e320e5c5350395 0x1acc35d44d3810e 0x8f6313823c89ab) (w 0x2f5a1b4c52f06d1 0x8e417544d78d66 0x13fe1b5835285d7 0x2f0227dc6b709f5))) (q (q (w 0x18945dd43f187e2 0x150e20086408a1f 0x8f207dc0fb03ad 0x1acc58b41d78d6a) (w 0x155e2008b44847b 0x8f22b0c6951681 0x15d42a1423d8aea 0x13c43b485568ae3)) (q (w 0x15ee1e48d188aef 0x1a2a1a6c65b0699 0xd1a2bec4d90cea 0x1c1453c82ed06ea) (w 0xbb635b88070ffe 0xfaa1a3c4650f29 0x147430e43758f62 0x11963ce884106ce)))) (q (q (q (w 0x122a28ec8751719 0x61c09a448b8b8a 0x234c4cd85351426 0xf423341359306) (w 0xa043fd85fd0f46 0xbb450f8b0b0a0a 0xd7435b86fb0dee 0x13c419680b90c4a)) (q (w 0x15d4285840c807b 0x1adc2788b410a4a 0x31c1098bf88173 0x1b820c3c4cf0f96) (w 0xa0633884e702d6 0x3004176c6f503a1 0x252c05c85b50502 0x4dc50980090c42))) (q (q (w 0x283c31289d3007a 0x284c07a8009137a 0x266c4fe848f11ee 0x299201ec4f11306) (w 0x3d405cc94b029e 0x123c47b803d140e 0x260c4cd89fd09e2 0x8cc3128a0e807b)) (q (w 0x284c07a80091306 0x281a0a7c03d0ba2 0xf4092814f14ca 0x260c278899b065a) (w 0xafc14a81a6807b 0x4f40ce412589e2 0x266c0a7c32d0792 0xf448b89fd0b76)))))) (q (q (q (q (q (w 0x74c01d419d9306 0x4f40a7839d0b6a 0x6742e8899b152e 0xf435b814d122e) (w 0x284c3618983026a 0x34f43f8403d937a 0x211c30e41358ff6 0x182c1a7870c833b)) (q (w 0x281c32d8b5f069a 0x7240118a0f0c4e 0xda20e9c94b0c42 0x266c09e84b50ac2) (w 0x15d46904233807a 0x1e7453282a314f2 0x9943138b8d140e 0x266c0e98917141e))) (q (q (w 0x61a0e9c9d3007a 0x23dc1db8aa90046 0x61e4a581ef0412 0xa5616082cd0671) (w 0x19bc3c582e702fe 0x12141bf885908de 0x8d424486488547 0xb362688619091a)) (q (w 0xb3450386371589 0x1a7c30d866b0546 0x26f450986c30d36 0x4dc13281d31296) (w 0x1dc43d1899b027e 0x1fdc41c8ac30ff6 0x13c43f88a2d143e 0x177c26589d3141e)))) (q (q (q (w 0x61c25a8a79104e 0xf41198917023e 0x281c22088f68547 0x1ddc05a8235036a) (w 0xa1c01086f108d2 0xf6c1e183df0506 0x177c15183611856 0x1e8c3b88747104e)) (q (w 0x13c428287fb14f2 0x12d40e989bd1426 0x4dc5078265038a 0x47c0c3899b027e) (w 0x2d601e8233122e 0x72416080230de9 0x61e4a5863716be 0x281c35980b51681))) (q (q (w 0x12d41198917030e 0xf6205ac9d3007a 0x9ca0e2c13d0262 0x98c199831504f6) (w 0x2e3444483eb06f6 0x245c0e583c903fa 0xe3c503840907a2 0x141c2ba86db14ca)) (q (w 0x74c4a58a131682 0x1dc43d187bb13fa 0x14943ff8a79100e 0x13c401e899b038a) (w 0x281c0c3891684e7 0x9cc34a86b31112 0x71429288070f46 0xf44cd84f1016a))))) (q (q (q (q (w 0x1acc5a440b593a6 0x245c25a8187140e 0x13c409e81c50a42 0x283c4e9803d1336) (w 0x19ac0f986e084e7 0x12d42dd830b122e 0x266c1da894b09e2 0x9ee2da8a0f007a)) (q (w 0xb3c101823d140d 0x274c4a580cf030e 0x8f64fe8acd11ee 0xfec35987cd140d) (w 0x17a42ba85030a0a 0x1cdc51d88d314ba 0x1e743d0842514f2 0x245c0fe8b8d0af6))) (q (q (w 0x9ec4fe84e9047a 0x16d4507826504e6 0x13c44e981d3016a 0x281a05ac03d1336) (w 0x1a445b68a7901c2 0x1ffc40188430c3a 0x283c215826516fe 0x3864cd84f10816)) (q (w 0x281c48b86f916bd 0x18b413285770af6 0x3842da8a0f0856 0x266c4a584f1016a) (w 0x9d414a40b5807a 0x43444089bf0ade 0x56414082cf01fa 0x234c0118a6f010e)))) (q (q (q (w 0x266c09e8131122e 0x3864a58969048a 0x8f450384b50691 0x91427881870046) (w 0x18844e980e11296 0x2d450989690012 0x4944fe410d807a 0xf2411988d316e2)) (q (w 0x1e8c08689170396 0x266c2788525100e 0x2431089d301c2 0xf405a8a1312d2) (w 0x1acc0298562821b 0xa041678a071802 0x252c2788187047a 0x18844e980e11336))) (q (q (w 0x2d450989690012 0x49608685b5007a 0x67c04384d302b1 0xa4c02283dc82b3) (w 0x281c359815911a6 0x27f4566819f11ee 0x16f42df83c90b76 0x4342da8125122e)) (q (w 0x13c436189d301c2 0xf44cd894b137a 0x2d44b480090c42 0x189450340459426) (w 0x49603e810d941e 0x25a45098009008a 0x1cc201ec03d016a 0xc40d340458e0e))))))) (q (q (q (q (q (q (w 0x131403840b58a12 0x87445a84910186 0xc3418d88ad0106 0x12ec11b40c389d2) (w 0x61e2e38c3c82b3 0x274c19e815900e2 0x21dc4cd415993fa 0x33c48b8983033f)) (q (w 0x22b418d821911ee 0x14b42988159043a 0x14bc4fe853511a6 0xd5a0e5c969007a) (w 0x344118835102d2 0x283c13285f50c4e 0x22b418d86d90c9e 0x99450741d3843a))) (q (q (w 0x1ec45188b8d03fb 0x8de1c7823387d6 0x1acc4cd83c903a6 0xc6c0f780cf122e) (w 0x14c40ac821d115a 0x27f429a88d30a5a 0x72c4b4803d0a5e 0xf2411b8b5e8397)) (q (w 0xc6c0e58a071336 0x5640f7821d115a 0x14b44b480cf122e 0x14bc4fe853511a6) (w 0x10e20e5c03d0a62 0x251c274865b05e6 0xe7405b42378c76 0x33c48b89830d6e)))) (q (q (q (w 0x14c40ac821911ee 0x27f429a88d30a5a 0x2d211ec03d0a5e 0x8f405ac36b094e) (w 0x27f44e981cb019e 0x14d4297853111a6 0x13f44a5803d0a5a 0x11b434f8af2807b)) (q (w 0x15422c41cb8262 0x9ce1d78b34847b 0x252c0c680230f9d 0x289c2318a0e84eb) (w 0x290c1ab87ff0462 0x245c1b485bb027a 0x3004327867104ea 0xed455486db0db2))) (q (q (w 0x281c359803d01aa 0x3d41db89691336 0x8c41ab42758a5e 0x101c2c688350c02) (w 0x283c31385f509aa 0x193c24f85af0abe 0x13c427e86db0db2 0x26f4509852f01aa)) (q (w 0xf406f80f10d66 0x292213dc8f70b02 0x28b45618a1f05ea 0x189c13282830ece) (w 0x5ec1e18374850f 0x6ce0d9828682f7 0x1bc42188057107d 0xc8c456817b0366))))) (q (q (q (q (w 0x138c3308689061a 0x17d42a1802313a6 0xf5450786e104ca 0x26f4509852f09e2) (w 0x15e33982e70d66 0xc5420384ad167d 0x7640ee85010bbe 0x1d3453c882507d6)) (q (w 0x201c3ff8a2d0f76 0x16ec1e4813d1486 0xb9c02b891706d2 0x13c413d838f0582) (w 0x1acc4a589bd1426 0x82401e80df01e2 0x9d447b85810a5e 0x14bc07a8a071336))) (q (q (w 0x15b4370405792d2 0x274c17e8c0702f7 0x188431686850d06 0xbf40bd41b38ce6) (w 0x18dc0e486850b5e 0x19cc2208a650cb6 0x1a220bdcb5f0582 0x125c3b383990756)) (q (w 0x16d401182b50936 0x15ec48b83d50dc2 0x6cc0bd89d30856 0xb043398a0f04ca) (w 0x196c5af8a651336 0x252c29784f109fa 0x14bc07a896900ae 0x17c388405793fa)))) (q (q (q (w 0x9943168b6880bf 0xde417e868a82f7 0x239c07989728367 0x25ec07988ee8393) (w 0x174413888d284eb 0x23dc07a852d0a62 0xf44c180f301da 0x2b3402b40f580ae)) (q (w 0x15c4507427181ea 0x252c02b83d104f7 0xa1e07a8a0712d2 0x4043a485bf0445) (w 0x245c0fa813d0792 0x18cc200805f050e 0x25a44de8a1309e2 0x9c44cd88f7140e))) (q (q (w 0x16fc235405f807a 0x1494293826304ca 0x1ec45188a2d171a 0x74c1e4838f07d6) (w 0x30c0ac891703de 0x274c52d80cf038a 0x15c2e884f100be 0x39c50386b312d2)) (q (w 0x266c47b80df01e2 0xf4138802901ea 0x17b4272848a80bf 0xf2411940c38be6) (w 0x74c456838f0636 0x5644cd81ef043a 0x33c48b8a0712d2 0x6240ec40cf8ba2)))))) (q (q (q (q (q (w 0x1e84518874b0f62 0x14c406740df83ea 0x1acc02b805f0a5a 0x39c01480f5140e) (w 0x17e01e827111ee 0x19c434482fd0dc1 0x1c416085c709ba 0x196c4a58a650db2)) (q (w 0x15e07a805f00ae 0x300402fc0230501 0x252c10981d11552 0xf540f886e080e3) (w 0x245c03880cf8ce6 0x18844cd832d06d2 0x27f450980570012 0x274c01e80f311ee))) (q (q (w 0xa2c27340719306 0xa41db86db1802 0x9e401e80d514de 0x284c02b80090c42) (w 0x108a07ac07113a6 0x15641db80791446 0x252c12284fd0052 0x1e407b805280f3)) (q (w 0x27f413c80e11336 0x2431080f51136 0x15c03889d31426 0xd4a029c03d01aa) (w 0x2e408640718582 0x2401e80f311ee 0x14c03cca1300ae 0x2e409289828173)))) (q (q (q (w 0x14c50980570012 0x2e652e815880a7 0x3cc47b82190ba2 0xf407688d300a6) (w 0x14a03cc98300f2 0x2d2070c079159a 0x252c4e981e514ba 0x2427e81250ba2)) (q (w 0x1e40298a1300ae 0x38447b80e70052 0x5840ac4009807a 0x9e401e87f503ce) (w 0x274c29789fd0a5a 0x2429a88d30a62 0x159c551402980ae 0xd54310824d0bf6))) (q (q (w 0x3cc4c18003094e 0x2af40a9821911ee 0x27f44e980870052 0x14d4297853111a6) (w 0x284c4a580090a5a 0x13f401e80d500ae 0x258431189628007 0x18ac4fb40099582)) (q (w 0x1ba4001402992be 0xc0048000807b 0x4374802880a7 0x18ac0f640578006) (w 0x16442d0867107d2 0x2d742748a650d06 0xc000865b0c42 0x25f2029c05700a6))))) (q (q (q (q (w 0x27da02bc97b0c46 0x437480799502 0x64c47840e18006 0x17bc10a8211119a) (w 0x273427482810866 0x18bc31183e5132a 0x14c00180010c42 0x12dc19240f58b96)) (q (w 0x280c076813107de 0x85419b40f7865a 0x272c07b88cb0203 0x3d450089930c52) (w 0x15c02986a9000a 0x38400185330002 0x2a9465488f081eb 0x2914466879d0576))) (q (q (w 0x244c1e4832d032a 0x18bc3118995139a 0x3de00185330002 0x232c01d82bb04e9) (w 0x4f40ca814f1396 0x280c48889930c52 0x3d400280f71402 0x1b0c02b80e10ba2)) (q (w 0xee00185330002 0xfec1a18aad0a01 0x196c27986090462 0x1b641968575071e) (w 0xf44c8805794ca 0x431086a909e2 0x14cc029803b0cb6 0x1ba44bc403d8006)))) (q (q (q (w 0x265201ec003007a 0x13ca02bc65b00ae 0x3d632d84fb0462 0xafc04381db046d) (w 0x3cc14881c91516 0x16442d085a501ea 0x13c402b862914ca 0x14c00086210d52)) (q (w 0x14cc01e85d10076 0x19c418840578006 0x25cc274868314ca 0xf402b897d0c52) (w 0x4310803b0cb6 0x188c466403b8006 0x188c477403d9196 0x38403e803a80af))) (q (q (w 0xf9449f40e180a6 0x18bc31189cc81eb 0x272c3148a0081ef 0x15c4f740f781ee) (w 0xb3c042821e80af 0x10942ba8b470f92 0x2c4c58b83fb0b6a 0x15c10183dd095e)) (q (w 0x13c427e86c3159a 0xec02986210d52 0x3d429980e10ba2 0xf4670813101ee) (w 0x15a086c0030002 0x39c2e886c3159a 0xc000803d021a 0xe6a01ec0e10076)))))))) (q (q (q (q (q (w 0x15e310893f0c5e 0x2d62aa81010169 0xf41b5805701ee 0x14c001800109fa) (w 0xec03e80e10076 0x4ac51f400380a6 0x289c1b9403b812a 0x208201ec239154a)) (q (w 0x96a029c5910b42 0x15e14c8cfb05be 0x3862ca85a71101 0x23a2086c2fd018d) (w 0x2d1a092c59d0b4a 0x1dea0a9c8210b8a 0x117a0acc3930742 0x1ad467c418989d6))) (q (q (w 0x7162d581d08327 0x32520e4c54116e5 0x6c1fb41d38436 0x107420d8481002e) (w 0x7961ad851683b7 0x17602e842d1451 0x33020f3c5ab160d 0x4c458e41f18416)) (q (w 0x28e05180bc8447 0x42c198839d11d9 0xfdc61940bd81aa 0x5c008801b0902) (w 0x17cc25d886109ca 0x8ce2a8859d1512 0xf443d80d5157d 0x8de06a8518807b)))) (q (q (q (w 0x1b6a126c7011489 0x98e1c7839d1442 0x139c138c0e10a25 0x3543d883eb061a) (w 0xf245228a971462 0x7aa13ac99b0c7a 0x31c33083890046 0x1b5c36d83790796)) (q (w 0xa1e4a58d0f0126 0x17e2d3805f01c1 0x18f44a580cf050e 0x281c2128a7a850f) (w 0x1a4c35a86ff0a56 0x4f452282750f42 0x18f414389170792 0x144a13ac99b010e))) (q (q (w 0x24c12d82a102d2 0x139c0708a651a1e 0x1b8212dc0870c7a 0x198433d82878046) (w 0xa2c02f86d68517 0x4840e2822107a6 0x252c12d83290642 0x98c19d82750c7a)) (q (w 0x8e41a387c080bf 0x1b5c503864f0d6a 0x8e4068422194ca 0x281c35a86270bea) (w 0x1a0c186864f0cb6 0xa0a12dc67109ce 0x2a94376846507be 0x17d411c87c10f2a))))) (q (w 0x96c3108637140e 0x8842ca80e1180e 0xcb402f896904ca 0x1744131852d1336) (w 0x14ec46985d70bba 0x14e4507853713a6 0x4b7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,67),(3,96722847282313285153030176),(4,125355600846953),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(17,122609238007928),(18,1031448023216283817),(20,1008898683628757088),(24,7969880750134792495237),(25,9335079425378516115624),(26,70126147101307335622434980),(27,4503239674595318867594980774559892),(29,28413003779759008125231124),(30,8458391268881403829414998231654441),(32,1013430876934611104),(33,79172890533913),(34,1265541735216627734),(35,128450951049373550557331463),(41,9335065932723455115348),(43,586853704731351957705168593062),(45,1396163716932083743),(46,232759326963745262715002863623),(47,2821349196508361525408816473187126772289151008),(49,1013432525530955896),(50,108504892736056754065448982),(56,9334881263145949872276),(57,299607786779855383458530787353),(60,1026943868463816800),(62,139103590326441),(68,2048751176628746425861783922286597),(70,3166850113202627106908418604445470220431294481),(73,16980345005),(74,10330573045875393896468),(75,7563957791726800871560),(76,1013428677374107793),(77,4422080338314117699579800034803847),(79,114852565071885135562367005),(81,53199193144125146398785671),(82,1071978769588535454),(83,65976536735815),(84,62871780364728738858016904),(85,68009493665100585403318407),(87,626464460704714011062895452322),(90,626465669778080552285130473625),(91,36272054624910132344250388),(92,9334773143214553104408),(93,1393954483208468545276599381456186535232176150),(94,6247536819443259610207338254229557),(97,8302025743845314257016),(99,102266259734690),(101,26297272851911974570049567),(102,8265073686913110245448),(103,9335097446923247018104),(104,2353026940507877404979661744947236),(111,770027116479879929739335614485),(112,1139532216055480440),(122,125355265302633),(123,125357748330601),(124,207993875794555023565875363844),(125,67103500276667713489936531),(127,64382642428287602228510852),(128,1013420428419653785),(131,1013429776953213048),(134,860289795288826018),(137,1013431426018943096),(138,139103321948317),(140,959367887847760005),(142,954862087519248519),(144,102266461036706),(145,125907840344228),(146,1139534415614607388),(147,8052809885671217246535492279984153),(150,84628054247701536751951879),(151,8302007725051375820960),(154,103064763508823717417771046),(157,8302025743848468717727),(160,13826056359),(163,10604445847),(164,1013430876934234269),(165,10604437637),(167,28413003779760659003514911),(168,6004316231099598000573751083728900),(169,4564086918519580829665097334063188),(172,1819512527667970077),(179,123710025072760),(181,860284846949548191),(182,138553498476640),(183,257518126310462717474587705361),(189,2089306092920198452038083394478102),(195,1013428677307343008),(196,70125999545369695016329352),(198,6678505075586893078685),(200,999920078253432979),(201,11363649242107862130708),(202,3247009793181334364185),(206,11474343244840013709350),(207,4427610419998153236509),(208,19275996696640531701791573239889805385),(210,954875284611965063),(211,1013420430231675033),(212,846776247627620500),(213,1062973220607885481),(214,1387164214124494893),(215,3657628503579790498679968687275542562774351897),(217,76473339785760454835953826),(219,84628054391823321830498329),(226,1139527815391363229),(227,124826203083700328024465463),(228,109957136179225),(229,2109625641027444646751466701504537),(231,860291444757594268),(232,1139531663682060445),(233,1013431976714281105),(234,37782178872765186451062813),(235,32644797613767974375989252),(237,1031444175731146949),(242,564567156877952006079993413780),(243,9335052420825128099997),(246,981897982156013608),(248,10330573038178409824273),(249,105014904504479),(254,65974388989991),(265,1139514621251829917),(272,626464155226163705144383258665),(273,86867257270295),(274,9335065931622533939362),(275,118761550553109),(276,8302025741646223876248),(277,2352987321590326626473949096230932),(279,262474421489161483201370275844),(281,1139534415078359193),(283,990910679573102613),(286,8560226109437932765193),(288,60819442677357104452262829216087072818),(289,10773132750418941878276),(290,1139523417814671522),(291,10773348927599370608644),(294,2048738790276218430029222100934687),(298,1044961021121699973),(299,810742502202318980),(300,1026915284316102788),(301,9335011821349950382133),(304,119860593524790),(305,1139527811766657077),(307,108203325431501441642864647),(310,7261830578286269596025549368918039),(311,557123798466478649833511174172),(312,9335025395928359141496),(313,9335079424828760301736),(315,11678310534),(317,66797579207197349019983913),(318,851279847053607069),(320,70125888824372854300885151),(323,1071968874252198008),(338,1013431975439237273),(339,138553498501241),(340,725163659088871452),(341,9298230997419579539660),(342,1806001728584532012),(349,1139534414273028249),(351,1013420430365892761),(352,1139514621721690274),(355,4828598669015099560052797649971023293461110822),(359,9335052421372736454815),(360,1652879341253935148),(361,1819512527802261548),(362,130870204740245898366582796),(363,1071984268623061157),(365,130857454665901),(368,65289853472986468395065491),(373,7261835529744121302002566739337220),(374,9335052421371461361821),(375,123710025072775),(380,1013431976714690720),(381,11879637126),(384,8560226109437932273733),(395,14899724399),(399,837766848812695697),(408,11363739317949035880468),(412,1139512972454248610),(415,68916815471344631649206420),(416,1387141674136010772),(421,689132664657707060),(428,55617266207344130883035289),(443,1139531664151920802),(444,1139531664823009442),(445,1396163717401862163),(446,76473118411307575420452996),(448,9297875169613139968124),(450,130870721258093759498174490),(453,8560262138234817020038),(456,8412724196295184293984),(459,1139503075641204841),(467,8412526037911579992116),(472,4575283464424686755886),(474,16980025517),(476,12617982822367774367769),(478,19275996696641136275363822350881030152),(482,626465366513517901909074903070),(485,716156463525953656),(488,9335065932171618566303),(497,981897982156275784),(502,16980345037),(504,237713202851742565558676144132),(505,1265544484197007380),(506,1071980419862626473),(507,887298196832829572),(508,896305396087570564),(513,41875387950821565366804226225718100088),(521,70125667467949770584162437),(524,9335119959423758647455),(527,1071984268623077521),(528,68916889244805179399897220),(529,1026937276964839556),(531,1139541563179245741),(539,13423403142),(540,13826056326),(542,1013432526537203832),(560,257522661737839316826474324009),(561,107598678076772488547999780),(562,8437739917780722073242583626604582),(569,923326993851793540),(571,13872496542763149090841),(572,932334193106534532),(574,1135034664748851407),(575,986377388634980484),(576,119860593524899),(579,1013420428889546921),(581,1013432525396369528),(582,107598235323386772274356229),(585,126035128835749417312296977),(597,13208337187768711651407),(599,28412966877248818111520788),(600,8302034753243591393296),(603,423330540405769362423107405673803374837780),(604,2535563671855448907461402672087084),(605,1013430876934627488),(606,14027448510),(614,36574286156389825233756180),(615,8191196629828961018006),(617,68917073752776661793972373),(619,56494340006368608151984496294695583748),(621,71939277553794800009076881),(627,127557242003632),(639,846776247090618516),(645,16980344893),(647,13208364209366677250121),(654,215420307399717207800136597535),(673,31133566511758590756855849),(675,1031448023216292015),(683,102762421305909871135760404),(692,1135026966690889852),(693,981897982156111924),(702,1044948926493753519),(736,9297920205609078169724),(752,2150175607069896720337864199553028),(763,1031441426146336915),(770,119688268305299409180672066),(805,886468435123296014099766763527),(811,1639370194458083372),(820,1135037413527748780),(822,17614319630945720442027993338986151940),(823,201218077605934),(828,13909236878833135034399),(832,4706083583113257583045430704406660),(872,1950122964242849814),(878,10920940888539839766533),(885,1751936540138848260),(886,3481897),(887,1769950938648330244),(888,1787965337157812228),(890,14899601567),(891,1823994134176776196),(892,9335052404330306224287),(894,933439434455684003739049041988),(895,3514711),(897,3514653),(898,3547445),(900,1751958533056086060),(901,178283314408939000453610389508),(907,3318031),(911,1769972931565568044),(912,126034501461787381667758092),(915,13208337187768711176199),(917,2352987321590400426990182894960662),(919,9297848145814540156980),(923,3514649),(924,3547417),(928,3416349),(930,262470492037476332793191841836),(933,3514655),(937,707149264137011320),(943,8302039249149590962200),(946,3350823),(949,3449129),(950,2109588490735310590562870363340808),(951,2109588500407897883224606415044616),(952,3547433),(953,128452353101016640017170444),(955,1783483730447679532),(956,126035017979635242799349786),(957,1819512527466643500),(958,1842030525603495980),(960,14499618272979467206722),(968,2531609),(969,18740564052032768300023828),(973,11474343214599618478088),(977,3547447),(978,1139536612960837796),(989,3547457),(992,11363649245956354228265),(997,999895335282401430),(1003,3449161),(1004,3481929),(1005,3514697),(1008,1801508028924248122),(1009,14610298737421724516418),(1017,124825059259460919339827222),(1018,833250051756556328),(1024,101167217877140),(1036,1026940575633997924),(1040,981901280825409620),(1045,1134987379439861884),(1047,80273342496854),(1052,3481957),(1057,3481959),(1058,8302025743848334500000),(1064,1652857348336697348),(1065,684627416702812184),(1066,1008886589873487968),(1070,15237560107816880586802),(1072,1139531116745236680),(1077,3449209),(1078,8301827554674377588872),(1079,12416385065),(1083,3209981195945246973981),(1084,107598382910851808959569961),(1085,126034354072493372836585513),(1086,138548934582325),(1087,1031448024021803144),(1088,119860593524856),(1090,3121473),(1091,10330573013989154013204),(1092,1396163716932059167),(1096,1013430876733251744),(1100,1607851595210227800),(1101,1031425481885687956),(1114,1013431976445812881),(1119,11474424316780132057138),(1128,812120101089506725772176728089),(1132,13208413748962578186278),(1138,36573843362459620236214292),(1150,711649014467035166),(1154,123709823869082),(1165,1693419987123503145),(1169,1031423831812808851),(1171,118761551200325),(1174,4464598511229095051300),(1176,10551960978765486694414),(1180,126035128849273411341033549),(1182,1013430875927584921),(1186,1026932878649892999),(1187,8302007721203017785480),(1190,3468235611326772363289),(1195,116561655308377),(1208,125358553636981),(1219,128108407095337),(1220,3969690553638714945877731433676775144420655140),(1234,900818887359651892),(1238,11437841561061196996633),(1239,127557309161648),(1240,138553766912117),(1242,123709823844559),(1245,125356406153333),(1247,80273342496888),(1249,8412616116501197168692),(1277,16912425014),(1282,17613609726801645310645872814238875652),(1299,3416421),(1300,232759326963731751916120752136),(1302,3383639),(1304,3383607),(1308,131401304367238),(1309,84628017489329074735357972),(1310,9298185943824139755625),(1313,12617996333166656643094),(1314,11437373172956055117855),(1315,841837009925958029095454613524),(1316,13208364209366676987945),(1318,972894630990749829),(1319,1387154318519672857),(1321,1067469668241670228),(1323,13208364209916567396422),(1324,977347095474798616),(1325,977365239832772680),(1327,990910679572979865),(1330,16980418780),(1331,1013431976714764489),(1332,8560262140434176311432),(1336,139102986346669),(1337,977365238222061640),(1339,59156568563266547544185103954687098884),(1340,3416405),(1342,1391646373744869408),(1343,8117540287063462060180),(1345,7221082576898040891447936035889250),(1348,1013430875927609497),(1352,959370087072440467),(1353,287228385538451353318900097044),(1355,35062058772539289297477652),(1356,139102986346653),(1357,833250049474854952),(1359,1139529467276009620),(1362,3416373),(1365,10367592619970448998420),(1366,2793781),(1377,3383655),(1378,1139541563179573456),(1379,905298849701363728),(1380,139103322153148),(1381,1013428677374107801),(1382,139103321890973),(1383,1071984268623323333),(1385,1337603178216423456),(1386,8560302678878136598664),(1387,1044961021927170212),(1391,11363716799950899028004),(1393,1396149973036736550),(1396,89464348029142593159110694),(1399,11474298200596664598550),(1401,217903744076384856869003640854),(1402,102762421323925919114084425),(1412,120960977199261),(1415,12138353934861957513224),(1417,26297272838392927807021076),(1419,2352987321590326626475598363672596),(1420,10330847766002486419478),(1421,1396146123605008409),(1423,1067457027616506011),(1424,12617969311017995755542),(1425,389300641935207681905832873525591345864708),(1430,11474271178448809017366),(1431,9298019301845659517076),(1432,11474397264393022095380),(1436,1022571721747150195846537592854),(1438,68010047252095123510665352),(1439,2150128559605231334346751075393563),(1440,287230502265566441726428758036),(1448,9335065929974206242976),(1449,1013431976446255264),(1450,124523639479311455545344068),(1451,16912425062),(1453,107601666485341776270606372),(1455,16980418748),(1456,6896467445782699544811040324362322),(1457,972894630655205529),(1461,1135011021691650204),(1462,13208332683068834390054),(1464,1396180210076278806),(1467,1139534415280119956),(1468,14942159953224739758086),(1470,972894627433619589),(1473,12751593567),(1474,1139534415078531225),(1475,1134993975838171159),(1478,1396163716931960863),(1480,139102516584605),(1481,68010047175511386971357332),(1487,113944505508479128345944084),(1490,113944505517487427246546969),(1491,19275672138467954986321925487148081172),(1492,1067478469435760805),(1493,108202698242201285109932073),(1494,108202698242202934377373737),(1495,201218077605927),(1496,990910679572979869),(1497,1139527817539059832),(1502,123709823377553),(1512,84628054382809525573066757),(1513,3088741),(1514,1013431976714739913),(1517,13909241365938074451976),(1518,299616552193149952464313827336),(1520,107598678076773038438522948),(1523,16980344941),(1525,107599010100150317097787465),(1531,123708548309145),(1532,16980082861),(1533,1819512527466668073),(1534,119860593524822),(1537,13208332683068297371689),(1539,119860794826872),(1540,8412688192242478907524),(1545,257510268735388608101024530440),(1546,26598397344524330000916488),(1549,972894630655205523),(1551,16980287693),(1553,1396146124410314777),(1554,1067478469435760772),(1557,1396172513025081391),(1558,11437445226701466550279),(1559,215511728767022),(1561,1139534415280120004),(1563,102762421323925919113617413),(1565,103366958002694580072947734),(1568,14966907014),(1570,11363649242107258052628),(1574,1044961021591658672),(1576,255046176679795867854066466838),(1577,1396163716931960851),(1578,127558718234797),(1579,130857722839121),(1580,103366958029716727928528918),(1581,2231322579063310946033274303594518),(1583,120960776314949),(1585,1031445275444158665),(1586,1031448024491663561),(1587,1062977070509400240),(1589,1013431976446206112),(1591,103366404595866019574505497),(1592,139104060448981),(1593,1697887299444195350),(1594,2924853),(1595,10330613578821393367060),(1596,959367887847719065),(1597,15101190334),(1602,1013430876733087897),(1605,8117540287063193264261),(1607,299612623073582792313586130969),(1610,1013431976714305681),(1614,981897982155882520),(1616,959366236768223379),(1617,1693419987324829749),(1618,8302007727800557535380),(1619,846844682090604492249562013718),(1620,1387155418031472669),(1621,124825059259460919809728537),(1622,10330573045875393896456),(1624,1031443076219478164),(1625,130856984756383),(1626,13893091487),(1631,1013430876934635615),(1634,11363757332347545362452),(1635,11363716796102272589844),(1636,1139529467276009625),(1638,299616552193149952464313827348),(1639,255046176938117856474140295190),(1641,881448370657337264749968695332),(1642,1013431975707672733),(1643,1013430876330598560),(1645,959377233696465029),(1647,252559716987521837668862312452),(1651,2150158272886700134584118252052486),(1656,1008926177124515936),(1663,12617996332616766398486),(1664,419247151880939454853230208444748456411142),(1666,103915929854108),(1671,990909029500002437),(1672,11437373172956055117849),(1677,11437445230550093045801),(1678,93695551328666361425813529),(1679,84628054139606348930883592),(1681,126034796753829742013726788),(1683,846844681869239042170750574599),(1688,8302034749398522790045),(1689,262463237744567271133242507268),(1695,139103590686933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2748735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c13b857d01c1 0x2ba2026c179009a 0x2a94376846507be 0x9d62fa82650f2a) (w 0x21c190804d053d 0x1fd44b480710c7a 0x232026c9831296 0x2e3406f84650e82)) (q (w 0x173c48b813d0792 0xbfc19184c9115a 0x11242528689061a 0x2d8c07086d5089e) (w 0x23dc509852d14be 0x19cc173899b1722 0x266c132894b0582 0x32c450385f50c4e))) (q (q (w 0x9641ab408d8a5a 0xc5416840df99b6 0x37a12cc66f0306 0x32c413c83b5011a) (w 0xe3c06f408d8a5a 0x9e41da89d311a6 0x76412c83ea8517 0x1d2c3d88a491806)) (q (w 0x1e7c3d08a311086 0x245c09e83c9171a 0x99450982e7019e 0x33c16080de819f) (w 0x23dc002828b011a 0xed4469894b1722 0x32c450382791336 0x134507852d13a6)))) (q (q (q (w 0x234c4c189d30696 0x176c29d852d0006 0x175c2ee85370a72 0x1654288404d84b6) (w 0x33e13287f2811b 0xcb4132804502ad 0x2a7c47b40458262 0x1cc404a81b701aa)) (q (w 0x9662dd83c91956 0x281c3d2841513a5 0x293c35a82311876 0x2a9451683450682) (w 0x114399873112d2 0xcb409880e5110e 0xf543308286808b 0x16ac0e886d70ce6))) (q (q (w 0x96448b804511ee 0x96610682631296 0xec3998aa5149d 0x266a01dc0e5036e) (w 0x281a0dbca0f04b2 0x9c4b48cb105d6 0xd141a1805f01aa 0x1494215869313a6)) (q (w 0x1bb442186ff0a52 0x1e743cf87a1154a 0x16ec0ff813d1112 0x9e19682630ba2) (w 0x1f5c1a28227087d 0x1ad441688290e0a 0x18e42658a070bbe 0x198c34286890c42))))) (q (q (q (q (w 0xde409080c70aea 0x19c437083d507a6 0x21844e988810856 0x98c4a585d100be) (w 0x9c48b8023065a 0x5ac342405f983e 0x18e407086710dc2 0x8c4a58a650cb6)) (q (w 0x15cc440416b983e 0x307c370867101c2 0xe0c15687e0844f 0xfac28f82c910ba) (w 0x5fc11383c106c6 0x1ecc61581b50362 0x1e5c5528a310e06 0x284c36183450f1e))) (q (q (w 0x5fe1968a0f04c6 0x6c6370867104e1 0x2b0c32588510481 0x1f4c3d181b5945a) (w 0xfec215843f0fba 0x301c28a862113a6 0x198c33886890d0a 0x484063859501c2)) (q (w 0x6c41ea83d306f2 0x5fc06a80dd01de 0x5ac50386b50bea 0x17642dc85b70ba6) (w 0xcb44a589bd00be 0x234c01389170046 0x307c0268a0f036e 0x137c456405f8412)))) (q (q (q (w 0xfac16c831b0d12 0x28c433187b10db2 0xf541e98d1b018e 0x38433886e10782) (w 0x82402f89690442 0x8c19682631296 0x6dc4698027122e 0x9e60f804d141e)) (q (w 0x234c0138cc911ed 0x9e4cd804d036e 0x17e0ab87910661 0x18ac1328c731945) (w 0x315c2ef416b865a 0x9a0d8c5750daa 0x1a4c1a240278dd2 0x2a9451685251486))) (q (q (w 0x6de0ab87330e62 0x33a110c6791945 0x4c40b540cf827a 0x4f4577888882d7) (w 0x10ac4cd8259865a 0xc7212dc917141e 0x6b43c389310166 0x1bbc3a583eb195a)) (q (w 0x1e843d887310f1e 0x29140eb8cab0862 0x193c19683c904b2 0x1b5c4cd82e7140e) (w 0x23dc2d581d114ca 0x6dc01d80d901d2 0x283c12d8a590256 0x98c4a589bd0006)))))) (q (q (q (q (q (w 0x245c2dd81ff122e 0x31c1c482268077 0x2ce4a5809306f2 0xdec325840510a1) (w 0x2b0c3eb843f0482 0x209441487a3145a 0x7fe21589bd105a 0x6d64de8a310369)) (q (w 0x10fc02c83ff0bc1 0x3bc0da87d3088a 0x6c42db817f01ba 0x22b435a85f503fe) (w 0x188426584df140e 0xb7421386890c1e 0xf041e980c705b2 0x1b542528671196a))) (q (q (w 0x2cc2ba80e10a1a 0x10ac1968a13137a 0x98c4cd804514b2 0x1bd40e288f70412) (w 0x8c50780031296 0x106465a4045983e 0x1bd40228bb30db2 0x252c60f803b0046)) (q (w 0x9e02680270dd2 0x333201dc44d0d15 0x28b465340458d4e 0x1ae443988670f46) (w 0x6d61e98cb482ff 0xfc050871717f5 0x77429481830966 0x1d2c37f831b03b2)))) (q (q (q (w 0x2e343d887a107d6 0xf2409e8265019e 0xb041738a0f007f 0x16ec4a58a13071e) (w 0x25a45c888f703ee 0xb42050c9171336 0xbdc01f866f0742 0x29240ec81dd0306)) (q (w 0x1e7c3d088430e96 0xf2409e8265171a 0x2d7c2528a07141e 0x284c4b480a11766) (w 0x23dc48b81f70b76 0xfe4c1899b1722 0x46428b85531849 0x9e43fa811114be))) (q (q (w 0x157431e803a8143 0x35401dc5170a26 0x32ac3988095019f 0x28436b41ff91a6) (w 0x274a03ec98300fa 0x209426c8a2d18b2 0x16ec07081b1015e 0x4845c888f703ee)) (q (w 0x274a050c94b075e 0x7fa057c8ad00d6 0xf2409e80a100fa 0x19cc1d781211336) (w 0x174448b85bb007e 0x283c4a589830582 0x286088835280fb 0x6c64c182790fea))))) (q (q (q (q (w 0x9a45bc88570cdd 0x10ac667805d18b6 0x26f4310863d13a6 0x6a4345405d8bea) (w 0x177c06a84cb00ba 0x32ac3988825012a 0x7dc2dd81b111a6 0xf2409e8b9111ee)) (q (w 0x2ecc33884a51336 0x281c4c186db0aea 0xfc03e8a0f16be 0x1ba40138917009a) (w 0x136024809a807f 0x1bd407081b5018d 0x307c1da8023059e 0x1ba44c180239296))) (q (q (w 0x145a013c03f004e 0xb64344403f984a 0x3244a6405d8cc6 0xacc1eb407d866a) (w 0xf541bc409b855e 0x1c1436e81928193 0x75c231883d0ee2 0xcb435a86270472)) (q (w 0x1c143e040e184ca 0x6a61f9815c8327 0x31da0d8cb0f0889 0xcb41ce80e51556) (w 0xd9434e819c83af 0x72c350819d95e6 0x7de24e85188397 0x27220ffc01b0235)))) (q (q (q (w 0xf2104c6b90a7a 0xf62ce850b0b3a 0x21a20ffc01103fd 0x31d41a0403d807a) (w 0xfec32780d510f2 0x167404686d716ee 0xf423b42278472 0x9061cb893f116e)) (q (w 0x193c4c880e113ed 0x1ae413a89f684b3 0xcb41a18aa510d2 0x8e4355838f1322) (w 0x1b6212dc02712f2 0x27d41c8825b04b2 0x966013897912be 0x1a24487830d10ed))) (q (q (w 0x96e33884bd196a 0x28c431b88670411 0xf040e78ae3084e 0x19c44c8826504b6) (w 0x23b467889f70052 0x29945af85ab0b2a 0x1aac60f82590cb6 0x9c4bc89fd12be)) (q (w 0x254c1e482208413 0x79c0dc814704de 0xeec29685510346 0x24145ea838910c2) (w 0x51e2ce86c30b86 0x89c0f3c52d0d71 0x5ac4654227807a 0x272c430853d0aa2))))))) (q (q (q (q (q (q (w 0x170c5ea89931402 0xe3c2ce8147044e 0x2633180091376 0xfdc01e81e71865) (w 0x5c008801b0c62 0x6ca01ec81903da 0x19c42a786e10c7e 0x13742ce89b50b8e)) (q (w 0x1984004803d028f 0x86411940099376 0xaf448e83bb0482 0x26ec63886630012) (w 0xf245d240098412 0x1ae445d896d1202 0xeec29685511612 0x2f541c48861134a))) (q (q (w 0x51c2b585c3120a 0x24841d38c1f0126 0x8242ce89bb0012 0x283c070899a8013) (w 0x260c4b48c710c9e 0x1b6c1048009140e 0x167453282090b3a 0x17d44fb40098412)) (q (w 0x1ae44348a270bfe 0x297c28b852d07f6 0x228a01ec6a70222 0x11340348451083e) (w 0x144c28b815b0aba 0x333443980d50e72 0x150410181310d72 0x2e44476803d1192)))) (q (q (q (w 0x19cc4c889fd0d4e 0x24ec16086d70c9e 0x6ce1328b6c82d7 0x1ae44338ac313ee) (w 0x14720f3c6a70a7a 0x81c48782650792 0xbf44518cb513ee 0x1364344830d0646)) (q (w 0x1b5467881e71392 0x19cc4c8816b0b2a 0x23b449d838f0582 0x5ae4fe8c1f1722) (w 0x79c4e4811101bd 0x27d41c883b51322 0xdc401940df92be 0xe444af816b01be))) (q (q (w 0x9c00489fd13ea 0x5ae2e786f481bf 0xc6c34484df1145 0x28c43d883eb061a) (w 0x243c0fa83c9171a 0x27dc4c8826502d6 0xe3c1608cf10ce6 0x307c53286d90b2a)) (q (w 0x257c47680df0cb6 0x245c880271276 0x28c468e8a0e81bf 0x34082803e83cf) (w 0x170c4828bd50332 0xf440a38c9d007f 0x22dc1398c1f18e2 0x16745c88b8506e2))))) (q (q (q (q (w 0x7b2104c0df0012 0x31c41e88147007e 0x16745c8891d183e 0x145c5d48354807f) (w 0x31c42ce8b770a9e 0x1a9c3188ccc83db 0x241400e88190406 0x2e441e881470332)) (q (w 0x11200ecc1f0b3a 0xe5c49f88db0406 0x7b406a8105003a 0x5341b882731722) (w 0xdc4139803f003b 0x1162a0814d0262 0x88a0f6c37103d9 0xfc492801d07a2))) (q (q (w 0x15042ce86db075e 0x2406f8209008a 0x4140cc8904803b 0x8c0a381ed1102) (w 0xddc15c8b91183e 0x745c2859d1296 0x37c69f800901be 0xc1420b86808013)) (q (w 0xec2ae845308a2 0x7615785130a2e 0x2f44fb85f51505 0x21cc4348705144e) (w 0x1b5c32786a70d72 0xee6648d048047 0xe3c54b80d50a25 0x17342b9403f8db6)))) (q (q (q (w 0xfc4878cb519e2 0xec1bc80c70712 0x264403c80230a5a 0x27d4353893b12f2) (w 0x8e36d8093183e 0x193c01180790079 0x2722011c9f50dae 0x213c31e866f0a1e)) (q (w 0x9a433186ef0d0a 0x48406389f704d6 0x32d41e083d315c6 0x3bc06e890f02d6) (w 0x26ac19683311112 0xe7433884a51276 0x2b0c43987050f46 0xa04487403b90ce))) (q (q (w 0x117418684bf10ee 0x18f404384d909ce 0x1ae4296853d1392 0x24ec4bc89910076) (w 0x26241f5403b8d4e 0xe3c118869f0666 0x289c27f83551112 0x21a42de87bb0f46)) (q (w 0x1a9c35c817f10e6 0x4f41b5807105ce 0x14f4066403d8792 0x264419081f5007a) (w 0x4441b58071078a 0x33c425280790076 0x8c2d5859511da 0x307c4fa893b1356)))))) (q (q (q (q (q (w 0x744190801c8047 0x239406a80e511da 0xe3c4fe88c91276 0x1e44bc832d0db6) (w 0x333200ec9fd1322 0x4c403c8541019e 0xc8433982031322 0x745c8837711da)) (q (w 0x15044fa86a71276 0x17a00ec9fd1192 0xe7407289910262 0xee101854112f2) (w 0xccc4c482c50ef5 0x308c1dc83eb0d3e 0x5ac0ac890f0792 0x80c4fc89ab05ce))) (q (q (w 0x24b44fb403d894a 0x1b6432783570462 0x349c5bc803d0582 0x1ce45138a2d02b6) (w 0x219c06a87bb0f46 0x1ae4666887310d2 0x80c2a086a71356 0x1e449d89910262)) (q (w 0x16544768cf10076 0x8c464801d0b56 0x27f400489f5183e 0x169c678401d804e) (w 0x482011ca650b2a 0x1a0c34284bd070e 0x18e40118b5f0ce2 0x9c49d801d0cb6)))) (q (q (q (w 0x14f4461401d8012 0x19840f240238a82 0x1ae2013c8610dae 0xcc4552886901ee) (w 0x2b241c7802701aa 0x9e4dd859d0aa2 0x31c44486f51165 0x241443983890f46)) (q (w 0x18bc64e86b90b86 0x230c60f86db0126 0x26ec2ce80271196 0xbbc07f4027865a) (w 0x69c687840f16ee 0x2f542a7803b857e 0x307c3af403d8b3a 0x9c5ea803d007f))) (q (q (w 0xe2448240278b3a 0x1b6c049856b0776 0x22ec1198219183e 0x307c1f1403d8b3a) (w 0x167401d404590c2 0x14f40228bd5007e 0xf42ce80270a5a 0x218460f8260804f)) (q (w 0xec5ea403d8aa2 0x9c45e8551007a 0x1e8c4d640278b3a 0x1ae433988730dc2) (w 0x24141c480f7018e 0x239201dc5410b86 0x20641f180d50c5e 0x1504196803b03ca))))) (q (q (q (q (w 0x6e40d7403b871e 0xe243ed89a50776 0x1ae42e1890510e2 0xec4e189730ad6) (w 0x167460f86db0126 0x1bda01dc5411376 0xf606c80e91a4e 0xe3c06a805f0ad5)) (q (w 0x307c36d8b770b86 0x22445ea81ef0b3a 0x1674098803b0a9e 0x1ac656403b8a82) (w 0x240c4c584b10e72 0x1ae437a81b910e6 0xe2407b80c70776 0x15044dd85c3120a))) (q (q (w 0x9842ce80930db6 0x7fa01fc027183e 0x1b6c5bb85c30386 0x6da022c59d183e) (w 0x1145ea405f8256 0xec01f854f1122 0x9e2ce8027029a 0x24140dd8bd50841)) (q (w 0x1b6c24083bb0b86 0xac400782bd183e 0x1082013c59d004e 0x24140cc800d020a) (w 0x23f426688528077 0x444353862f01aa 0x440f280170036 0xf4401d881907c6)))) (q (q (q (w 0xddc15c8b91183e 0x337c1b2403f8b3a 0xfec2ff869f0bea 0x38c06b8d270a2e) (w 0x4c4666815b01aa 0x289c43987390f46 0x1ae44338a2d10d2 0x121c01f40458d4e)) (q (w 0xfe2ce83770642 0x11421583c71749 0x22dc49786b90406 0x250c07a8bd50046) (w 0x193c49285c3190a 0x1a9c60f8c710902 0xfc494893f11b6 0x167413c80271722))) (q (q (w 0x10dc4a28516804f 0xc1c0e784c90386 0x171c37082f906f2 0x167436d86710126) (w 0x1dea01fc4dd08e2 0x56c1e383c3007a 0x4c468881ad199a 0x1c1439c87a3065a)) (q (w 0x1ae44338a2d10e6 0x29410882f8807b 0x1b6c33885c70776 0xfc15882b7057a) (w 0x13421b40458b3a 0xbe410f83070992 0x11c42e383d10dc2 0xddc33a84dd08f6)))))))) (q (q (q (q (q (q (q (w 0x1361bb832114e2 0xbe40f184370991 0x19c42e386e1014a 0x13400a82b7057a) (w 0x16740228b91170a 0x84c10f404589ba 0x1142a789b480f3 0x17ba013c0270b3a)) (q (w 0xdbc0dc80570cfa 0xea022c3890776 0x1b8418180451722 0x154419086730dea) (w 0x241443080b30712 0x1b6c04988810b86 0x9c2ce8c1f18e2 0x18a01dc009003a))) (q (q (w 0xec5ea86d70cc2 0x2400e80270b3a 0xec4a5803e8077 0xfe004801d004e) (w 0xfc5c88b850099 0x24013894b0b3a 0x1e201fc01d0076 0xfd415f83210652)) (q (w 0x2f5409d84c3097e 0xfc2a788910db6 0x24013894b0076 0x1674532801d0b3a) (w 0x4c40e54009803a 0x72013c265003b 0xc5a01dc2650856 0x219c5d28b390782)))) (q (q (q (w 0x13842f4403f8262 0x2cc468840458a9e 0x15e18d8876809b 0x244ec86e913c5) (w 0x6cc4ee40638006 0x2b0c004800312b6 0x263431786b910ce 0x278c4e2895712e2)) (q (w 0x1e6001800913b6 0x31c26e86630d11 0x3241e980530242 0x24cc2e586f50dc2) (w 0x22243508c3a814b 0x29448580b3827a 0x24001850f0cd6 0x1e8c5168ac313ba))) (q (q (w 0xc35c887310ce 0xc4c6862f0012 0x255c4b880790012 0x244ed89c513c6) (w 0x93203cc0630006 0x14fc01d40a5865a 0xce40e7403b8c5a 0x1a2402e838705fa)) (q (w 0x13742e386710dc2 0x299436c85a500a6 0x2449986c314a6 0x18c03c85f90006) (w 0x28b42da852880bb 0xfe0988867007e 0x1e63b88265058d 0x242c1ce83c90149))))) (q (q (q (q (w 0x29cc15d8acb11d2 0x13a44ad85d10876 0x18c02e80090006 0xf9c0c98872814b) (w 0x23142a0803d1236 0x277c4d1832d014a 0x24001895b0c62 0xc5432a8720814b)) (q (w 0x1c7c047823b0742 0x19bc42787810dde 0x6140c0818305ee 0x1ae428d81d903ba) (w 0x99c5248c0311b2 0x28c4421874b10ce 0x2e343ce879f0f42 0x4f40fa863104ca))) (q (q (w 0x6d419c408f8792 0x172c1e886f500a6 0x23a44ee808f1216 0x25c40528975159a) (w 0x256c49989df1346 0xc00489db00c6 0x2634001800913c6 0x14a047c0030012)) (q (w 0x13a431b86830ce2 0x17e43618a5314ca 0x24001808f014b 0x42047c06300ba) (w 0x108c2f489b50b86 0x174421d81a714e6 0x54c48540bd89d2 0xf40f781fb19ae)))) (q (q (q (w 0x268c05e88c50a82 0xf64b889db13be 0xf205ec8771215 0x174031808f07da) (w 0x2f201ec0090006 0x171c2738281061a 0x24cc01e8053024a 0x174031808f0c7a)) (q (w 0xc4c680090006 0xfec53b403d8012 0x56c3a7805508b2 0x289c21284310dd6) (w 0xfc07180d70e72 0x1ae4666887310d2 0x23142a081310406 0x2b34474898d016a))) (q (q (w 0x17d4311803d12ea 0x268c274863d13ba 0x9e4031805d1266 0x25c400189db011e) (w 0x2400189e30012 0xc02e8063014a 0xf045c140098012 0x14e3278462807b)) (q (w 0x144202ec08308ad 0x32c2031c4150aa6 0x143c505408f8aa6 0xbc461740a58c8a) (w 0x2942878b6d0f02 0x2d631e8280814b 0x8ba01fc42b007d 0x184c294406180c2)))))) (q (q (q (q (q (w 0x115205eca2d0fe6 0x42024c45f0092 0x187a064c4d909c6 0x3365618b3906be) (w 0x1ae2032c0650c39 0x97c50240cf97b6 0x282443f89d481af 0x299a06cc9ff13ca)) (q (w 0xc4f840df8b22 0x2443089d681c7 0x3a62c885e909d2 0x27a44f5889917c1) (w 0x100436b864f14ca 0x271c4ab89e90c5e 0xc27e859114ca 0x37e07180df0d52))) (q (q (w 0x3a207ac00913ad 0x28c23f40df81be 0x257420e88a1063e 0x23444f4805500d6) (w 0x289c3ed8be1088e 0x18a4651886910e2 0x145c26583fb13d6 0x6ec0df864f0bde)) (q (w 0x71435583890372 0x25dc36d86d70ae6 0x153c49b89c7118e 0x64454c80f50012) (w 0x28e06f852d0b22 0x1b6c36b8b1f0ae5 0x1be2074c0a30b22 0x3de2c886db126e)))) (q (q (q (w 0x41428b8a651849 0x15cc07b8199001a 0xebc00489d70a9e 0x164407486db0dae) (w 0x3d2006c0a301be 0x3606f800d0aa2 0x28e0348201019d 0x33e10581fb111d)) (q (w 0x347a074c40117c1 0xc41040f580d2 0x152435c40f797fa 0x4162cb8b0881ff) (w 0x7e0ad801f02ad 0x48613584310039 0x135a092c23f0c01 0x30dc0ab815d0072))) (q (q (w 0x4ee2cd85108073 0x51e0e08389077d 0xc6c0368ad30511 0x30ec2b280a482a7) (w 0x289c5168ac317d6 0x6c439987310952 0x17d429f8a2902b6 0x1320acc42b0c4a)) (q (w 0x244bb404d865a 0x24372894e82bb 0x10a421f416b9296 0x16841f641818956) (w 0x640b5882e830b 0x2b5a007c015001e 0x211200ac22d0c6e 0x167c28c40198b36))))) (q (q (q (q (w 0x6462c785ec82d7 0x64e06d80eb0ded 0x149a0b5c55102d5 0x1abc50d41998d32) (w 0x2450d41ad8006 0x1a5c34781a0835f 0x43c28a41a18d32 0x6ce37289f28363)) (q (w 0x3420dac6e913cd 0x56a068c2650bea 0x6de0988adf0f22 0x676132842b0339) (w 0x17aa020c59b0081 0x83c07d41b98a9e 0x6c620b81b081f7 0x6e20b5c10b02d5))) (q (q (w 0x167c28941b98b3e 0x57437289848377 0x11ec2d8415d9306 0x106c65241bf88e2) (w 0x70e3358cb28383 0x22fa0e2c3090161 0x72e19a8c5309f2 0x35a005c00b0235)) (q (w 0x138c62640d78666 0x71626381c4839f 0x14020e8c7271859 0x43c5be41dd8602) (w 0x2e009800a821f 0x11f44da887f0b65 0x117421c847108f6 0xb6408641e589d2)))) (q (q (q (w 0x15344e3410d870e 0x7244f881ed8046 0x8260ed860883ff 0x278a0eac4f103a9) (w 0x1b9c4fe40e381c6 0x84e2078a68841f 0x88e46c8baf14ad 0x2202113c61306cd)) (q (w 0xd9a116c58f0b36 0x13c40988535165a 0x6b635481ac847f 0x7fa06fc5c301bd) (w 0x166c02241ff829a 0x73e31b81ce808b 0x3fa074c6b301d1 0x1acc66940ff8d52))) (q (q (w 0x5be18d816e8483 0x672068c62701a1 0x189c03c419d8c5a 0x93629a84b680f3) (w 0x31405f82ff0161 0x3162aa845c8163 0x9664ea86291421 0x96e50886231411)) (q (w 0x97e46a80ed1309 0x9647c802504f9 0x1caa115c1310455 0x10941fd8b870aea) (w 0xafc0d381010bd2 0x13a427880030aaa 0xf8400f83f08203 0x10c41b38c53171a))))))) (q (q (q (q (q (q (w 0x28b405e8c6f0c26 0x1fec3f887a30e72 0x93c1ab40bd8262 0x354073825f004a) (w 0x1832012c8d5129e 0xd941968985049e 0x97c3098b1284bf 0x15d41fd85ef03de)) (q (w 0x9412685050a0e 0x40446a8131017a 0x285c508862b12d6 0x6b400185d10dca) (w 0x4310853309e2 0x142af85f909d2 0xc4fd40bd8b86 0x104417740bd817a))) (q (q (w 0xafc0d381011882 0xf041138b128203 0xca437080b5019e 0x188427386710b8e) (w 0xf6c68840b58262 0x48c127898500e6 0x4c412680b50ad2 0x267408088d5004a)) (q (w 0x2704508862b12d6 0x6b4001894f142e 0x2f42fc80010a66 0xfec11e40258dca) (w 0x4372825a80e7 0xaaa012c0250006 0x1b944ea40b5959e 0x9400180010c52)))) (q (q (q (w 0x1322012c00316ae 0xabc5b540bd89ba 0x4061628600819f 0x6b635485450d71) (w 0x1f8a113c1030a25 0x1cdc37f81270772 0x8f63ce87a11272 0x27ca12fc00911f1)) (q (w 0x98e4f28261804a 0x17140c842678aa2 0x9be26e85688323 0x9c627885310aad) (w 0x1db2045c08b0ee5 0x2b52034c0690416 0x167c645412f825e 0x9f62c78c6484eb))) (q (q (w 0x99c0be82610e5d 0xba41ff83b084c3 0x28241f586030c02 0x226c1c7823113aa) (w 0x27940508c79128e 0x2dc4000869f0666 0xf244f9836306ce 0x1eec415899d009e)) (q (w 0x21a451388730f46 0x2d6a140c267023e 0x279463c8c1b0462 0x27cc44480010d3e) (w 0x248c4ce8a091362 0x8540af89190502 0x21cc3d1826103de 0x99c4c28869144e))))) (q (q (q (q (w 0x170417082628003 0x5f20afc267010e 0x286a130c267042a 0x98e50d82a7004a) (w 0x792140c6e91435 0x275431e82bf009e 0x96c00086b90a7a 0x1ba44ff826702be)) (q (w 0xdac19d889b1362 0xe02000c14b1436 0x98c4f280010232 0x33c063400186d6) (w 0x34c54888010712 0x5e413382a6819f 0x286c4a780cf0b82 0x98c4f2836b0002))) (q (q (w 0x33e08783808003 0x34e4b5862b1421 0x1040c8826f1595 0x43e10a8a1b04ce) (w 0x5fa08cc58f1909 0x24645c383c9197e 0x12544d8899d021e 0x275429e81c1147a)) (q (w 0x15440888519081e 0x52e50d859b13e6 0x52c2b485511369 0xcaa0afc9ff0232) (w 0x181c334417f85fa 0x14540bf86890d16 0x19c445a86e10136 0x79626e85510b8e)))) (q (q (q (w 0x15a4088836b021e 0x43e4ff81190296 0x52c2b4811103c9 0x52e4ff81cd0232) (w 0x85413080cf02ed 0x27fc50d85510222 0x52c48c40cf821e 0x44f940cf819e)) (q (w 0x27fc0af859f019e 0x27ca000c2810222 0x4067c9e504c6 0xb9425186688003) (w 0x28b45908362821f 0x1304155414b9462 0x64e0c9877a82bf 0x44064807f0825))) (q (q (w 0x1ac0fc8bdc80ff 0x172c10881b883cb 0x9862e38b5283f3 0x1b5c4f4864f01c1) (w 0x61c07b40e194ca 0x171c07b418781be 0x37c4ab8b51054a 0x1ba44f989e70466)) (q (w 0x2ff2119c52d0dca 0x22442f8858f0b8e 0x7fc29684e90082 0x15244eb854b13ce) (w 0x2ff2119c233118e 0x17cc25d849901be 0x99e2ce8c710a9e 0x1a0c137c67117f9)))))) (q (q (q (q (q (w 0x196c27485910b42 0x18a44f489c714ca 0x9ba140c6210c46 0x18dc56285910b42) (w 0xe2137c4e914ca 0x129446380e70406 0x23ac0c38bfd0aaa 0x15d42c885a50b42)) (q (w 0xe613389d713da 0x17bc2e183ed01ed 0x9bc4f4803919ae 0x21cc434873914f2) (w 0x13a44eb86a90d72 0x2ff201cc28104ce 0x171c17c40f787da 0x345f380e8830f))) (q (q (w 0x271c0c380f70b86 0x1ae44348a270072 0x3614089e90d4e 0x1b84344810d0db1) (w 0x171c33884dd0c9e 0x16844eb8bfd01d2 0x289c006859d0b22 0x27a435386b910d2)) (q (w 0xe44e38281126e 0x1b840868688801b 0x2ff42e3867109ba 0x196c5af85910b42) (w 0x27aa01cc93714ca 0x6cc1198039001a 0x18a40f2400d836a 0x3de09489c703fe)))) (q (q (q (w 0x279c372818513e5 0x16442b941298dd2 0x19ec36b41858b86 0x2ff42e185910dc2) (w 0xbf411241b398f6 0xe7453e8344836b 0x255c49641e5865a 0x1c41a884d30462)) (q (w 0xe44f4815d1536 0x171c56482fd13d6 0x87c13c86d90c9e 0x4545fc81f30652) (w 0x6cc08681b517fa 0x24dc37289f30252 0x1c600686e913ce 0xdc20f2c0f303c9))) (q (q (w 0x1c4019817f116a 0x179447581e502ba 0x1b6c08a8bf9131e 0x275c0da8bfd0b8e) (w 0x6cc1e0810d1592 0x7bc49b830d0252 0xe44f486a7001a 0x1b944f986e913ce)) (q (w 0xd5c0b4837080e3 0x193c06882310066 0x27ac01c89e90db2 0xccc336403392ba) (w 0x123414181330272 0x289c3b5836706c2 0x1ec43d987b51462 0xe3c16083eb05ce))))) (q (q (q (q (w 0x27b449b890d0066 0x27a42fa81ef134e 0x27ac4ae82650072 0x16442d08bfc81a3) (w 0x24dc0f983d118f6 0x44428c410d876a 0x1ae41fd88c70a5a 0x289c43585ff1a3a)) (q (w 0x1ecc3da864f1462 0xfac2ce8c710f62 0xcc068838f13ae 0xa0435381ef12ba) (w 0x27a400689eb0bea 0x43448683c90072 0x1b944f986e913ce 0x3464da8bfc8067))) (q (q (w 0x1ae41fd852d011a 0x1ed4513886b0bfe 0x193c1c783eb0f66 0x7bc2ce8c711592) (w 0x27ac2fa82810d4e 0x279c01c89e9001a 0x45637289f30dd2 0x271c3d98a2701d1)) (q (w 0xe3c32783f507d6 0xddc36d86d70ce6 0x4a601c89e9126e 0x193c20086fd0359) (w 0xfd434489c712ae 0x16442f38bfd0ce2 0x275c09481398aea 0x24dc0198245022a)))) (q (q (q (w 0xa0401c89e903de 0xf24038800d13d6 0x1ba44f3810d121a 0x27a2019c6e513e6) (w 0x27ac14080390272 0x279c37289f3001a 0x45627e80710dd2 0x271c0d68bd301d1)) (q (w 0x1b5c339864f07ea 0xe44f4811506ee 0x1ba44f389eb0502 0x27cc49b824500e2) (w 0x4cc37b41158dca 0x1c24199836303a2 0xac121874f0eae 0x2b0c30085ff058a))) (q (q (w 0x21a443387a3144e 0x342094c5f510e6 0x4a435c852d01be 0x31c41bb864f05ce) (w 0x91408a89d70b3a 0x269c4f6893704f2 0xa0401c89e90d4e 0x43448683c913d6)) (q (w 0x1b944f986e913ce 0x34208ac15d0066 0x275c33080df0b3a 0x1ae407f86890a5a) (w 0x28c419c88670ce6 0x231c1b88b1b04e6 0x99445084ef043a 0xcc08a895d0636))))))))) (q (q (q (q (q (q (q (q (w 0xe44f486a7126e 0x1c400689eb0502 0x279c0ae810d121a 0x263c37289f30dd2) (w 0x255c5cf81ac8067 0x27cc4f58281138e 0xcc37489e70dca 0x27a44e3840113ae)) (q (w 0x27cc37489e70072 0x108a068c9d70dca 0x69c33084e700fe 0x11844ae81ab0c7a) (w 0x37c10a890d0792 0x1ae407f852d118e 0x32a40688aa510d2 0x27a4353839d01e6))) (q (q (w 0x344f582810072 0x1ba44f386e513e6 0x13f4019832d00e2 0x24342a4819480ff) (w 0x23ac10c8211118e 0x3437489e700fe 0x6145fe407f8066 0xde40638c7b0712)) (q (w 0x16745648c1f0126 0x24dc4c7807f13ae 0x1b944f986e913ce 0x243407b88a08127) (w 0x84410d83f5118e 0x384682895d0432 0x1fc4eb859d1592 0xcec0498673131e)))) (q (q (q (w 0x1a9c4f580710066 0x27cc4f3803913d2 0x3600686e50dd2 0x29fa019c33501ad) (w 0x155408880398b36 0x1fe21a845480e3 0x23a2049c49f0cd1 0xe2068c8eb004a)) (q (w 0x446a40398a9e 0x37e00489e681af 0x4ba070c00911a9 0xb8c33440f789d2) (w 0x16fc2168ce681ff 0x53c0658a970b7a 0xd9a065c32d000a 0xce00283630066))) (q (q (w 0x1e742c183fd1a45 0x1abc278805b0196 0x43651880328197 0x4560ab87911989) (w 0x17a42f882190b65 0x89a094c47b08e2 0x291c131412f8b3e 0x9ac0c941398006)) (q (w 0x45c0ae414f84d2 0x25ac004895c822f 0x5720b4c9690dca 0xecc0ae41098212) (w 0x616124815c82ff 0x5720c9c35502b9 0xd5c0ae41118222 0x46e19d811a832b))))) (q (q (q (q (w 0x57207ec0fd02b9 0xeb40ae41a786d6 0x6b6127815c8357 0xdb20d9c25302b9) (w 0xcec12b41b58676 0x7961a7815c83a3 0x572112cb6302b9 0x2d840ae4227965e)) (q (w 0x916526815c8467 0x572124cc7902b9 0xcec08e424f9942 0x6360c6815c823b) (w 0x572129c35902b9 0xcec1be4035806a 0x95612a815c84af 0x572050c0a102b9))) (q (q (w 0x31540ae42679836 0x2e19d800a84df 0x57208cc11902b9 0x35c0ae40018002) (w 0x1c6038815c81af 0x18420aecbb102b9 0x9ce32e868d092a 0x2a4a0d5c1ab0329)) (q (w 0x3ce35780f30752 0x74a0ddc5510375 0x286a140c5c30b26 0xa2600482878dce) (w 0x2eaa145c21119a9 0xa4656183610d3e 0x98a080c2cb0201 0x34447b40038006)))) (q (q (q (w 0x98e555815681a3 0x11c423d85b30975 0x18dc064845e8527 0xa5600689f08193) (w 0x279a14fc10902f9 0x231c0f6854b09d2 0x23e085808e83db 0xe7c43e859f13fd)) (q (w 0xa9e004800c8547 0x117c22a807707f1 0x6c42fb89be8557 0x83c50d42ad8aa6) (w 0xab400b8595041f 0x13642748063092e 0x154c0d886370556 0xab600a84150bee))) (q (q (w 0x17e437486e501b1 0x5c2ca84fd0876 0x6c415584d9092e 0x18dc03180150bee) (w 0xab420a855300ee 0x16c4043825680ef 0x1dc1fc847f08b6 0x18dc155849709d2)) (q (w 0x89404780630362 0x105400a85f70aa6 0x16c432d820880c7 0x8042a081a880ef) (w 0x23b445188c90752 0x8c437489e713fe 0xea40db899a811f 0x27c429d82050d62)))))) (q (q (q (q (q (w 0x234c50d89fd11ee 0x18c56b8231011e 0x13b427480550c6e 0x1dc2ca8cb101aa) (w 0x115424b84e909b2 0x23e31b841508b6 0x10e206cc59d01bd 0x1ba406c808f037e)) (q (w 0xa34260868a81b3 0xb7c08d81d10036 0x18343048cb1005e 0x13a431b8063082a) (w 0x36443f859b04fa 0xb4658402f811e 0x74414683f4805b 0xb40df84c105ae))) (q (q (w 0x10541c584390896 0x27c4004808f0c6e 0x18dc20a860d005e 0xbc0058cb0805f) (w 0xbe20a851100c6 0x1fe00b84d900fd 0x40c42a86e9137d 0x165c03f859f1962)) (q (w 0x18dc0178c630b52 0xb4064408f882a 0xbc6318597011e 0x45c658402d882a) (w 0x13a403b402f805a 0x11cc23c84550a22 0x99c31b801507f2 0x1de0178415005a)))) (q (q (q (w 0x1dc03f84e30091 0x18dc0168255082a 0x232437188d480ef 0x23e2a081ec80ff) (w 0x22bc069816f12d5 0x8c429c86e301ae 0xa435280a28193 0x27fc47688a312be)) (q (w 0xa4064800c8053 0x6b4107807f011e 0x35402484ed15ae 0x9f4046847f1962) (w 0x99c017825500ee 0x18c20a8015005a 0x37c0b640158c6e 0x153c016c6e90053))) (q (q (w 0x4c408a402f802a 0x153c14489fc80ef 0x5600a802f13e2 0x652017c00913e1) (w 0x1aac663407f8366 0x23e18c870a811b 0x13c429a80e70455 0xa52051c0030b0e)) (q (w 0x189407440c98012 0x1adc076826281a7 0x37e10e8a8881b3 0x5a2073c2a102d1) (w 0x3f40c940e9835a 0x1d603a816881fb 0x1e2081c2650edd 0x42c0dd40799586))))) (q (q (q (q (w 0x45632f86888217 0x9d208dc29d02d1 0x153c097416d8a9e 0xa601489fc825f) (w 0x22844568025113d 0x245c0fd88d282df 0x23dc10188d28353 0x176276805c835b)) (q (w 0x6c641780091055 0x620d9c63d02d1 0x3cc00140198a9e 0x6de119834a81e7) (w 0xa0ddc6230445 0x14c405d40cb8196 0xc357862509e2 0xc9c0b440bb8802))) (q (q (w 0x6160c28168837f 0x5a20e8c63902d1 0xc840b441ed8652 0x80e14781688403) (w 0x5a2040c08102d1 0x21c0b44085810a 0x1ee03d8168810f 0x5a2102c24b02d1)) (q (w 0x69c0b4420f84a2 0x88e14c8168834f 0x5a2115c29702d1 0x9e419541698536) (w 0x6d613c81b48467 0xd8409983331a65 0x6c2099c3c906ce 0xd9a0d8c9bf0dca)))) (q (q (q (w 0x9945248c8f007a 0x86c436403d8262 0x153c59e424b83da 0x6fc102816884a3) (w 0x6fc10080c684ab 0x95e1cf8cc48403 0x98e04381b308b9 0x99e32e841b0c21)) (q (w 0x1544469803b1335 0x153c4e989f1141e 0x19740e8820884eb 0x82613a847508e2) (w 0x50e0a281430361 0x9d607382fb0235 0x46a073c1bf01cd 0x1e4433420f841e))) (q (q (w 0xf406b407990e6 0x219c03c87a31586 0x1a9c50b891b10e6 0x96c00a8258807b) (w 0x5c00d81b080f3 0x261c10040118022 0x1a3200bc6830d12 0x6e0e8865f037e)) (q (w 0x33a094c4dd0251 0x10fa0dfc2a70dca 0x96e2f484cb18be 0xf0448c82211339) (w 0x15a426e8c7b1596 0x154412d858f0b36 0x1f6c508842b005a 0x3429e8ca310e2))))))) (q (q (q (q (q (q (w 0x6fc15386e50002 0x15a40ed813a8443 0x154411085c70b86 0xa9c37281bf005a) (w 0x60c0cc83848277 0x1df4059826d065e 0x216448c83190eca 0x6ec565898707d6)) (q (w 0x129426e847d040e 0x167c151856904be 0xf0412d858f0b36 0x174445a86e1115e) (w 0x285c0df802d0aa2 0x21cc3d187bb0856 0x17d443887db145a 0x143c3358b6d05e2))) (q (q (w 0x219c561813b1412 0x412c853d1946 0x1b9450889d5001a 0x8dc04640b3854e) (w 0x8640c0825f07f6 0x120c2cd8041014a 0x148c2b486a109ee 0x2cc2da85c70b86)) (q (w 0x1f6c09d8a090bea 0x21c43828a2d1586 0x10ac651887310ce 0x275412c80010a7a) (w 0x3415386e51422 0x140df802d0aa2 0x24645de88ae8003 0x1e8c39c888903e2)))) (q (q (q (w 0x1a543498527100e 0xb4098803f0d72 0x1b94508800d0856 0xf04368408d854e) (w 0x15a42938c7b100e 0x1ae42c7859b0d26 0xb4098803f011a 0x2844006842b037e)) (q (w 0x3844ce82a70dca 0xa9c37289d504b2 0x600680010046 0x2844006803d1339) (w 0x15a423e81b31412 0x1143728bd50b1e 0xa9c00081bf002a 0x249c43d4023805a))) (q (q (w 0xfac3c987b301aa 0xa8c11c88af0636 0x150446a80d7116a 0x11f41e081b30046) (w 0x163c0f7856918f6 0x17445ea80450be2 0xb4274854f001a 0x543728a0900f2)) (q (w 0x8e0df82a70002 0x24f443e8a971339 0x35426688d501ae 0x24642b4859b0072) (w 0x8c2e585c70b86 0xb400686e500f2 0x6fc00080151362 0xbfc1194001854e))))) (q (q (q (q (w 0x1a2c08a8986801b 0x17ba011c4dd0ce2 0x42016c58f0b86 0x1724008403d89ba) (w 0x153c635403f8322 0x171c2e18010808b 0x6c200cc019008a 0x94a022c07500f6)) (q (w 0x13744d74079830a 0x74407482730022 0x69c03c818c811b 0xf040e180cc80f3) (w 0x2ce0c280e6814b 0x21c0d38219053d 0x14413a40cd8aaa 0xf3c3bb40518236))) (q (q (w 0x1fa070c033079a 0x13d442e407f82fe 0x21c10940e7866a 0xa2c00841158366) (w 0x31a08dc211030e 0x3c01b40c7801e 0x4ee007818c806f 0xbb20bfc00f03e5)) (q (w 0x3c03c4181801e 0x616007820080f3 0x42007c00f002d 0x2140c440178b36) (w 0x6260d789f0830f 0xa1a0c6c2090381 0x6be4fe8199805e 0x39403bc0771335)))) (q (q (q (w 0x7fc4f888f7035a 0x6ee0c4839f11a6 0x4162cf81050235 0xcb409880d913c6) (w 0x234c0ff89f11336 0x3660c4839f035e 0x156a0dfc1bb0b6a 0x84404c81c19a62)) (q (w 0x82c456809989de 0x16d40d788d3037e 0x16c4cd41bf8376 0x7fc65687311462) (w 0x17c20e1c9f111a6 0x13bc10d81c18382 0x6fc48b81c3015e 0x16d40d788d30376))) (q (q (w 0x26402180d8837f 0x6ec0d788d30b96 0x4ac0538a288087 0x27c402189170352) (w 0x6fc46981ff13a6 0x25c0b381c08087 0x13bc0f681bb0436 0x10c02a80af00de)) (q (w 0x10e46989d3035e 0x1be071859d17a9 0x1ad44cd813103ad 0x544fe8a070a76) (w 0x234c4f880e300de 0x25e47b85b50086 0xe7403bc07713e1 0x26650d88d301ca)))))) (q (q (q (q (q (w 0xc3441c80530d11 0x31143c98a0f0f2a 0x14e1e081b30472 0x19c463d847d140e) (w 0x17a44f1822d002a 0x13a404c852d0a6a 0x286c35886e713fa 0x6b41ce80e5012e)) (q (w 0x10c46989f111ee 0x60448b40978b6a 0x1bc2d589fd0b76 0x16d44f88a1b01c6) (w 0x10c04b86e700df 0xe7c03b88d2814f 0x1de021809700de 0x1da057c59f17a9))) (q (q (w 0x2bc4f188d301da 0x16d404b80a713fa 0xf8402640778086 0xe7c35889f11336) (w 0x2bc4f180ed00de 0x16d404b80a713fa 0x1da026c8d30086 0x2bc4f1804d0a6a)) (q (w 0x16d404b80a713fa 0x13602188d313e2 0xbc0d6809911ed 0x1de0d9818680df) (w 0x19c463d805308f9 0x23dc072839d035a 0xbc50d86b109d2 0x14d44f18015140e)))) (q (q (q (w 0x10c46989f100de 0x942017c19913fa 0x1cdc0aa80551882 0x1dc0058c450f2e) (w 0x87c20780390256 0x2f542e58167122e 0x281c00c802f045a 0x14b429a89e3002a)) (q (w 0x3940cc89fd00de 0x234c4f888f7035a 0x4c45a0400b8086 0x278c2f7899b0aea) (w 0x27c410881f90b96 0x6a402f402f89d2 0x234c4f8802f122e 0x1ac4005804d0086))) (q (q (w 0x6644fe8189073e 0x7e405b8916805f 0x13a4017853513c6 0x1ac41cf819913fa) (w 0x10c46989f10312 0x59c057402f8016 0x278c0cc89fd0072 0x2c01780d501da)) (q (w 0x59a005c8d30086 0xbe2f685f3092a 0x2b2c0208191020d 0x27f4021c2150aa2) (w 0x14e005804d8332 0x164023c25d008d 0x34040b4842d013a 0x1de202cc5f903a2))))) (q (q (q (q (w 0x124c3a28b3f0d7a 0x16f42df8059140e 0x8744568b230626 0x2c50989bd02ea) (w 0xf24196819913fa 0x1d2c186879f027a 0x3bc06e80d50f42 0x2b7c162823104ae)) (q (w 0x1ac402d879d154a 0x21dc1ce80091436 0x11a02fc9f11336 0x3404111842d013a) (w 0x8b2023c5f903a2 0x11c289817116a6 0x22b459185b51812 0x26f402a807b0102))) (q (q (w 0x15444e9832d1426 0xf24005819913fa 0x1d2c3cf830d027a 0x3bc06e80d50f42) (w 0x2b7c162823104ae 0x1ac402d879d154a 0x21dc1ce80091436 0x27c44cd8053122e)) (q (w 0x281c6288a0e808f 0x22b4115805904ba 0x2c4de821d02c2 0x4f4196819913fa) (w 0x2a9456f82310f3e 0x266c4f8805b0f3a 0x17b426e822c80b3 0x16402081670be2)))) (q (q (q (w 0x374162804700be 0x2a94358825715be 0x243ce830d1436 0x14c48b805b10ee) (w 0x274c4cd89f1073a 0x2c0cc89fd0aa2 0x167c017816a808f 0x11c017c8f70432)) (q (w 0x6644fe800b0aa2 0x9dc0d28610808f 0x74412a82050cbe 0x95c556827080a7) (w 0x63c01b40598006 0x217201bc5cb0236 0x3c3f8864f0342 0x44c2f18af50ce2))) (q (q (w 0x16406a80370aea 0x14c50385f50c4a 0x13c435b84cf018e 0xa2c37a8a0f0552) (w 0x32c48b800b0b96 0x6644fe839f1426 0x274c29881d511ee 0x278c001899b065a)) (q (w 0x83a01bc9f1008e 0x2ec13b8a0703a2 0x47c1e5814502ca 0x172c37a8a0f006e) (w 0x245c0cc89fd0016 0xe7c50985310196 0x266c4e989f10006 0xef201bc04713c6)))))))) (q (q (q (q (q (w 0x281c32786210802 0x28e400d800f0d16 0x7a42f18185018e 0x58c0c580fb099e) (w 0x15402280750102 0x23dc15486b7006e 0x172c37a832d03aa 0x245c0058a0f0856)) (q (w 0xe7c50985310196 0x11c4f1899b0006 0x274c4f8819913fa 0x5240948112801f) (w 0x245c47b85cb001e 0x14c41cf80cb03aa 0x11c4f180e30006 0x2c4f88a1313a6))) (q (q (w 0x266c196819913fa 0x98c10a80f6801f 0x15540d9808709d2 0x6644fe800b001e) (w 0x5a42608140806f 0x241868231016a 0x2a941ce887715be 0x6e2004c05b0f3a)) (q (w 0x2447b821902ce 0x5408a8a070d6a 0x21c274845f04c6 0x2c00785550366) (w 0xdc48b819913fa 0x3da004c9f11336 0x278c07988f70432 0xdc48b83c90012)))) (q (q (q (w 0x13a404381b304c6 0x27c44cd800f0aaa 0x260cc89fd0016 0x3e0de80ad03d1) (w 0x22b201bc42b0205 0x85410e891700ae 0x6644fe800b13e2 0x22d445640458012)) (q (w 0x10418d804782ce 0x244f8804510ee 0x27f402189170aa2 0x1544017800b0332) (w 0x266c0cc89fd0016 0x44c2458128805f 0x10e10c80c30b46 0x283c01bc62d006d))) (q (q (w 0x22b4265806d0636 0x1162e58bbd0bde 0x283a007c00f0ea5 0x266c1968009033a) (w 0x346a029c9f10a62 0x2450782650f36 0x8a02bc3c11336 0x5cc02a8057061a)) (q (w 0x31c16d8621001e 0x172c37a81b5099e 0x31ec07180430bc6 0x245c02281130ce2) (w 0x864509839f0196 0x14c40ea88f70016 0x266c196800913a6 0x27c401789e30006))))) (q (q (q (q (w 0x14a007c19913fa 0xbc4f1800f023e 0x59c45a400f93a6 0x8e10e85510082) (w 0x2418d819f13e1 0x2c0078bf7122e 0x2647b819913fa 0x17408e804f0155)) (q (w 0x59c250849b0162 0x37c45a80b90526 0x22b4041821d0046 0x155421d814d0012) (w 0x2c0078bf709d2 0xa92004c19913fa 0x8e10c893d087a 0x6644fe800f0012))) (q (q (w 0x14ec01440098016 0xfc5a980108017 0xa2007c0410322 0x4004402f8dce) (w 0xf6272803c8013 0x5a01fc5cb0209 0x545ea847d0b1e 0x85400740178366)) (q (w 0xb4008400f8aa2 0x13bc016c2610082 0x622020c551043a 0x446940438002) (w 0x8642cf84ba80a7 0x3a412440578aa2 0x304a02cc009034e 0x1b418d82650c5a)))) (q (q (w 0x22b40f78a0f074a 0x15c45a826111ee 0x4640c6888102ce 0x10c1e4802f0aa2) (w 0x2403189d30222 0x1b418d8036805f 0x15e5188290806f 0xa402dc6e70085)) (q (w 0xbc026891680bf 0xbe02980590002 0x24140cb826f018d 0x31ec37a822d1102) (w 0xf041e4891702ce 0x4d8012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,8322211925),(2,67),(3,96722847282313285153030176),(4,53),(5,123151275712537),(6,797231701709414441),(7,123709353615513),(8,14631420108),(10,15369674953),(11,9298172445125858893864),(12,123709353959584),(13,125908041441320),(14,257522661258232982507327111193),(15,10330573015638421454853),(17,1013420427614298232),(18,123703179010133),(19,257522661258232982507327135769),(20,1835104),(22,1013428677710053536),(23,125908376018968),(24,7969880750134792495237),(25,767554863178799545422083964932),(26,70126147101307335622295604),(27,255042247670913655402580484113),(28,1013427027905683604),(29,3800421132487614603289),(30,15101280465),(31,123709353615517),(32,123709353566353),(33,124),(34,37388999907752434093179153734238134313),(35,8302007722849264926736),(36,8560262142083443753095),(38,574473397533583597121613324343),(40,8560185567693155401768),(41,1245208),(43,1022569908321378652671854321702),(45,97),(46,7969898772232433508497),(47,224),(48,17614360255194815450199046304487841801),(50,17282053276055929747872018204377530390),(52,257518126310462718574099349521),(56,8301994212603360124980),(57,8560226109437931724809),(58,84121834545192),(59,8302007721202883371048),(60,6420183096313606733864),(61,84121834528808),(62,3468235600881009205267),(63,1031419432960950324),(66,110510650499112),(67,110511187370024),(68,2048751176628746425861783922286597),(69,1052281676603528315020660416529),(70,8449622215533712015400),(71,1460496914359107618120211330285572),(73,1135037413527888044),(74,10330573045875393896468),(77,12819210398),(79,114852565071885135562367005),(80,959370087072210996),(81,4280036485001132613657),(82,68625959218253471928990979179806187575),(84,62871780364728738858016904),(88,515045321926098099812703469702),(89,8560118007649551155240),(90,9298230997419579539653),(93,3800484190580992712726),(94,8781663611061588770958),(98,70125999509340898131648648),(99,12483674284),(100,253),(102,8301940143016330559528),(103,16913170556),(104,123709286481948),(105,13134568225872584286281),(107,138546787024920),(111,1013430875927552145),(112,8032601757908981983470255819898884),(113,16980279416),(115,124826092403235885968449555),(116,125905154768936),(122,84628054184645643940839441),(124,207993875794555023565875363844),(126,828752501658509364),(127,1135037413527748797),(128,107598678058756990325628973),(132,86321931657268),(133,123709353599129),(134,1022570511271587882051303555076),(135,138554371768461),(136,117108257234996),(137,1013431426018943096),(139,117108525670452),(140,1013430326977044532),(144,31435871735624142365597703),(145,125907840344228),(146,881448370804924729788666847237),(147,8052809885671217246535492279984153),(150,84628054247701536751951879),(151,1013427027636887699),(153,51509734935508186875742947133395877892),(154,103064763508823717417771046),(156,102762974703728482190598164),(157,783720903834050612),(161,87421443301508),(163,1135028614817218715),(164,1013430876934234269),(165,124824837894019089818902550),(167,17614360242809067532637432951517421589),(168,6004316231099598000573751083728900),(169,257513593355233567821487407121),(172,20771276772418671401920975528800731144),(174,990910679572783156),(175,76170886951906917381406919),(179,123710025072760),(182,1013427027636887685),(183,123709286383632),(189,2089306092920198452038083394478102),(191,12819202207),(194,12483698728),(201,101166076821556),(202,103365100077108),(206,255042247670882120309248696342),(211,101715093651496),(212,86871620124705),(213,842263300809064500),(214,85772108496929),(216,9798992004),(217,15638011944),(219,841845473624351596392808595508),(226,131402243891334),(227,124826203083700328024465463),(228,109957136179225),(229,36876517584271886373928979),(231,125907840344240),(232,15638241320),(233,1013431976714281105),(238,462822570843592982172689955343823975129170),(242,103914923008052),(243,124826018373041568799252505),(246,11879456808),(248,10330573038178409824273),(251,8744747601617900642452),(254,65974388989991),(255,13422501913),(257,128104984256552),(274,972894630654976052),(275,9298019301843981729844),(276,8302025741646223876248),(278,1013431426489106552),(279,262474421489161483201370275844),(286,232729247879097050920508260729972235754185100844326937),(287,26297272838396777641328665),(288,107598235323386772274618404),(289,10773132750418941878276),(290,972894630990356532),(291,10773348927599370608644),(293,8301741978034784763944),(294,51676091358126142837011972436879654932),(295,959351393092788276),(304,123709555335328),(305,7969930299079226761256),(307,1044961021927202980),(311,127558718169140),(314,8560118002701749501992),(317,66797579207197349019983913),(320,123709756252305),(324,8053858391),(329,76170628643448888942133404),(330,86),(361,1819512527802261548),(362,130870204740245898366582796),(375,123710025072775),(415,68916815471344631649206420),(513,41875387950821565366804226225718100088),(529,1026937276964839556),(540,13826056326),(574,1135034664748851407),(599,28412966877248818111520788),(604,2535563671855448907461402672087084),(621,71939277553794800009076881),(673,31133566511758590756855849),(675,1031448023216292015),(770,119688268305299409180672066),(811,1639370194458083372),(820,1135037413527748780),(823,201218077605934),(888,1787965337157812228),(890,14899601567),(891,1823994134176776196),(895,3514711),(900,1751958533056086060),(911,1769972931565568044),(923,3514649),(924,3547417),(930,262470492037476332793191841836),(933,3514655),(977,3547447),(997,999895335282401430),(1004,3481929),(1052,3481957),(1057,3481959),(1079,12416385065),(1090,3121473),(1092,1396163716932059167),(1114,1013431976445812881),(1119,11474424316780132057138),(1154,123709823869082),(1299,3416421),(1304,3383607),(1309,84628017489329074735357972),(1316,13208364209366676987945),(1325,977365239832772680),(1337,977365238222061640),(1340,3416405),(1377,3383655),(1379,905298849701363728),(1381,1013428677374107801),(1417,26297272838392927807021076),(1419,2352987321590326626475598363672596),(1420,10330847766002486419478),(1450,124523639479311455545344068),(1462,13208332683068834390054),(1467,1139534415280119956),(1468,14942159953224739758086),(1478,1396163716931960863),(1481,68010047175511386971357332),(1491,19275672138467954986321925487148081172),(1494,108202698242202934377373737),(1502,123709823377553),(1512,84628054382809525573066757),(1514,1013431976714739913),(1531,123708548309145),(1533,1819512527466668073),(1537,13208332683068297371689),(1546,26598397344524330000916488),(1565,103366958002694580072947734),(1587,1062977070509400240),(1597,15101190334),(1610,1013431976714305681),(1621,124825059259460919809728537),(1622,10330573045875393896456),(1663,12617996332616766398486),(1678,93695551328666361425813529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2748735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe240f78b190329 0x31c1168c95120a 0x19cc3388167011a 0x7b4277801b0d16) (w 0x52c39881f1115a 0x72409889d30856 0x1340178015052a 0x17c0e880e904ce)) (q (w 0x450780090002 0xee01d8a0e809b 0x274c026802f052a 0x44cd8001002a) (w 0x242cf815c802b 0x1a7c3508064805f 0x1362158265033a 0x19c142802b0885))) (q (q (w 0x9d2015c7d30ece 0x9ba02cc1b100f6 0xc4f840638012 0x400a89e30dce) (w 0x19e00089e280cb 0x240c9406f802a 0x25e00481948103 0x90a04cc009022d)) (q (w 0x24123409d8012 0x2ae00481e4814f 0x89a056c0090449 0x240db40af8012) (w 0x2e60048244816f 0x93a061c00901f1 0x240a840cb8012 0x376004813a81b3)))) (q (q (q (w 0x28201ac0090069 0x2406b40a18012 0x1c6004807081af 0x422072c0090231) (w 0x2408840ed8012 0x3ce00481aa81df 0x69a074c00901d1 0x2407e40f78012)) (q (w 0x236004808c81f3 0x1e2066c0090199 0x2405940798012 0x26004807e8167) (w 0x1fe03780030529 0xa401a84e90189 0x3e402c807500a2 0x3a4032801501ee))) (q (q (w 0x94469403583a2 0xd4012c8c9118e 0xa201ac06f00ca 0x73c023405980ca) (w 0x7d41f5830d0636 0x1ec401180d1074a 0x245c1e48b8d1462 0x11e00a855517ee)) (q (w 0x44c09e8149122d 0x18b42988261009a 0x37203ac21913a6 0x245c2e586f50012) (w 0x296c316804d027a 0x2607680750a5a 0x22d4265803702dd 0x4f448b85cb1596))))) (q (q (q (q (w 0x274c3168531009a 0x99402b4037802a 0x2fec32b809e80af 0x7aa03ac84b062a) (w 0x25c161814702fe 0x1d41418231014e 0x36403688ad192a 0x1d5c02b88830ece)) (q (w 0x2dc07883fd0dee 0x17e409a81390a02 0x13c413286af0d86 0x47c2c3842b1426) (w 0x172c10a8137027e 0x18b4026813d122e 0x8c41c4809680af 0x2fec1618283018e))) (q (q (w 0xac05b86f705a6 0x2940f587670fe2 0x1bd402b83c10786 0x4dc48b82150b96) (w 0x13408f813f027a 0x284c068862d0856 0x2401b852d14b6 0x13c41328065008e)) (q (w 0x54002800113e2 0x1bc03f803500b2 0x283c0378065004a 0x6a460a40098002) (w 0x33a012c14d122e 0xd600a802b81c6 0x1abc0a784b9162d 0x1bd406e403784d2)))) (q (q (q (w 0x56c04783ea808f 0x3ac06d87370f62 0x2e9c0a787a11462 0x1b2436386bd06c6) (w 0x9ac1e486af0d36 0xfac18c816e809b 0x71c3dc81d30e8a 0x1cdc2ba85830d9e)) (q (w 0x28ec58b86150e62 0x14d427881311626 0x9a435780a301a2 0x6142a380c680af) (w 0x2e32032c4e90036 0x9342de85bf00ae 0x19407980d5095e 0x11c48b81a90792))) (q (q (w 0x28c00d8a0f01a2 0x27c40b386af0262 0x13a409189e31426 0xd40a680150bf2) (w 0xa04046401b81d2 0x1ce40f888ad03da 0x283c0688c3b100e 0x1abc09884f10146)) (q (w 0x278c4f889d303fe 0x6e01a80150036 0x31ec48b81130451 0x140202bc3c10792) (w 0x11c302802500e6 0x33fc03186f10b6a 0x29e437f80eb01b6 0x10c43ce87a1049a)))))) (q (q (q (q (q (w 0x8fc1b38425085e 0x28c50780d100ae 0x4c4278853503fa 0x278c50989f10d5e) (w 0xd40a680150bf2 0x5627486370036 0x544f8803b13a5 0x2400280010036)) (q (w 0x44cd400980b2 0x10bc58940098012 0x13c4001814f006e 0xc72001c5350262) (w 0x10d40d840158202 0xd60af80108037 0x50a01bc001140d 0x11e0bb817d00f6))) (q (q (w 0x11a02cc0ed1725 0x11e10a855101de 0x394038803504c5 0x242a781b309d2) (w 0x1c243a7809c806b 0x19607b88d280c7 0x35a01bc009006d 0x3dc050406d8192)) (q (w 0x71408780c080df 0x1dc0f680b50d1a 0x13a40d9821f010a 0x2ec4e940738012) (w 0x1640668067023e 0x16646980650216 0x3fc171809303ed 0x19c419f40758012)))) (q (q (q (w 0x80c04040778012 0x1d403b86830d12 0x39401a803d00de 0x234c03286c301de) (w 0x4296805b0052 0x1b7c1c6407b8086 0x31c055819b0bd2 0x19cc0bc84750936)) (q (w 0x2d4009804f0846 0x117c21c80510062 0x6cc131847d0166 0x274c0438bf709d2) (w 0x16403d80670a62 0xdc296805b0052 0x19414a80430d86 0x4e004800111a6))) (q (q (w 0x1b0c02d80350051 0xc600088d30086 0x10941fd814b16a9 0x98c22f813d0792) (w 0x2fdc27481b3122e 0x3342aa88f70b0e 0xc403384f100be 0xdc02186ad010e)) (q (w 0x4469899b052a 0x1f2c03c40318026 0x47c09e89170b96 0x42c10c80670176) (w 0xa5401b805b0052 0xc44e988d31336 0x1dc00340358002 0x7d40a587b1007a))))) (q (q (q (q (w 0x245c03a813d0792 0x1544072804700de 0x1944cd86c301de 0xa41d2842b11a6) (w 0x274c01a88f70dce 0xa5400980010062 0x194c03140078086 0x90406982690042)) (q (w 0x1f6441c8b6d0886 0x1fc43fb8ac3038e 0x13c420085870a02 0xd447b800700ce) (w 0xc44e986250856 0x10c35685f50026 0x266c5098295006e 0xbbc00b40078002))) (q (q (w 0x4bc04c81b10072 0x103c024401382da 0x6cc00c807302ce 0x1b0c00984e9002e) (w 0x5e2e580168027 0x2c29a80670026 0x53402186c30a5a 0x2e14a8001000e)) (q (w 0x1b9c4fe854f0025 0x5c4fe4013829a 0x10c36180130dce 0x182009c001000e) (w 0x284c012823f0396 0x8ba00bc3c9039a 0x39c5138613024a 0xfac3d887b30296)))) (q (q (q (w 0x2222010c5f50632 0xc60018333117e 0x160c36680170042 0x17d436785790d8e) (w 0x7ec27881310d5a 0x77200bca130792 0x1e7402a842514f2 0x13c45c68025047e)) (q (w 0xa010c3c9039a 0xfaa001c3950746 0x194c18c86d3110a 0x13400180310d5a) (w 0x1ab42fa80170042 0x7ec278843b0262 0x16c4fe84e90792 0x2c00980670366))) (q (q (w 0x10c509899b000e 0xa540008005006e 0x92c0878c668007 0xc4568ac703da) (w 0x28c47b86c30366 0x266c14a801300ce 0x1c01b80430d5a 0x24000805b13fa)) (q (w 0x240d984028007 0xc48b85cb0422 0x28c47b805b13fa 0x1ab4361801300ce) (w 0x1c0a680370086 0xe14a80011336 0x30c0e985b500f9 0x52005c1a30b3e))))))) (q (q (q (q (q (w 0xe945bc83eb0f12 0x55c456800b11ee 0x1cc441a801f03e2 0x1b9c0a589fd0f62) (w 0x17d400281fb0792 0x19c09080430d5a 0x7413481310176 0xa5400381c90856)) (q (w 0xdc00189d30c4a 0x562005c0011336 0x27f2009c20b00d6 0x53410681ad007e) (w 0x8b402a80a8802b 0x7b45de8159042e 0x5414489fd09de 0x2c48b8013115a))) (q (q (w 0xc4e980bb00ce 0x44cd80070262 0x1401b8043052a 0xc0008a0e8007) (w 0xa4373806c8007 0x1a2400684c8800b 0x26c05686690892 0x2fdc63d867108fa)) (q (w 0x442e384e90082 0x2400180e500e2 0x44e980ef16ee 0x1600285d114e6) (w 0x14a003c54f005d 0x1a2002c067000a 0x1c7a005c0030636 0x19bc0ec884f0306)))) (q (q (q (w 0x2eb45248c030a36 0x1e7c3d088430e96 0xc3c50786271a3a 0x4c45038a13062a) (w 0x3600480030792 0x341f581e70f61 0x640f789170792 0x23dc0648a1b074a)) (q (w 0x2e400d400d8006 0x78c0ef80bd0196 0x8b463d867103c2 0x642a785cb17aa) (w 0x8b40578c7a8023 0x4e01c816717aa 0x35404a81e70e61 0x245c00683c90026))) (q (q (w 0x44cd80c90022 0x5344378007052a 0x16001805f000a 0x19c002800113a5) (w 0x8d411d810c800b 0xe941f581530f62 0xc6c09e83c911ee 0x245c0f782190c66)) (q (w 0x281c4cd8a1b115a 0x2ddc01e802d1426 0x3942a88041001e 0x234c004800301de) (w 0x1403382950002 0xec001400780be 0x44f8899b001b 0x13f4002c007000a))))) (q (q (q (q (w 0xc13f8132800f 0x194c11a808a801f 0x1ec43db8a310066 0xe9418d808907d6) (w 0x4600280030b0e 0x2c405f804b00b9 0xa4c0b384a10936 0x87445a808301be)) (q (w 0x4f40fa801102de 0x8c48b80d10792 0x281c5098a5b17ee 0x13c4071802b0ba2) (w 0x274c274899b052a 0x2400280070002 0x3474217823c8023 0x1429a8627004e))) (q (q (w 0x136c48b81a90006 0x74c30d81130cd6 0x2c3cf816f1086 0x9c132842506ce) (w 0x284c50786270bea 0x4c44e9802b137a 0x28c06880570a6a 0x281c359829511a6)) (q (w 0x1c00880011336 0x2e00480050006 0x194c1d1823505a9 0x1c54070800f0122) (w 0x4b45e880f50f46 0x1cc44038cad024e 0x33fc24189170352 0x16d40b385cb1956)))) (q (q (q (w 0x14d406880570016 0x4446981310146 0x281c35989bd1426 0x44cd802b052a) (w 0x2400380050006 0x4f40bd8a0e8017 0x14c400084f10792 0x283a007c003000a)) (q (w 0x9ec02240118a86 0x4503800f122e 0xc00282190a62 0x161c008400f8012) (w 0xa540008a070056 0x240018005000e 0x3c00688d28007 0x266c005800301a2))) (w 0x1c000829500be 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h64 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2748735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,(R Z4141 u115 115),Z788,Z788⟩,Z1726,Z2563⟩,⟨⟨Z184,Z3872,Z184,Z184⟩,Z1001,(R u101 (R Z1904 u69 69) 101),(R u120 Z2904 120)⟩,⟨⟨Z491,Z3964,Z491,Z491⟩,(R u85 Z1159 85),Z2138,Z3335⟩,⟨⟨Z619,Z4045,Z619,Z619⟩,(R u21 Z1464 21),Z2342,Z3531⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z827 u96 96),Z1761,Z2647⟩,⟨⟨(R Z323 u5 5),(R Z3908 u107 107),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1041,(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨Z513,Z3984,Z513,Z513⟩,(R u120 Z1215 120),Z2188,Z3410⟩,⟨⟨(R Z670 u69 69),Z4080,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1514 32),Z2369,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3786,(R u1 Z102 1),(R u1 Z102 1)⟩,Z903,Z1840,Z2700⟩,⟨⟨Z402,Z3927,Z402,Z402⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R Z3129 u63 63)⟩,⟨⟨Z533,(R Z4003 u115 115),Z533,Z533⟩,(R Z1309 u28 28),Z2233,Z3452⟩,⟨⟨Z707,Z4099,Z707,Z707⟩,Z1553,(R Z2406 u63 63),Z3635⟩⟩,⟨⟨⟨Z152,Z3840,Z152,Z152⟩,Z943,(R u37 Z1873 37),(R u120 Z2793 120)⟩,⟨⟨Z469,(R Z3945 u91 91),Z469,Z469⟩,(R u85 Z1110 85),Z2048,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z597,Z4026,Z597,Z597⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2278 37),Z3503⟩,⟨⟨Z756,Z4119,Z756,Z756⟩,(R u64 (R u32 Z1616 32) 64),Z2465,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u32 Z793 32),Z4146,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1732,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,(R Z1015 u28 28),(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z497,Z3969,Z497,Z497⟩,(R u85 Z1171 85),Z2142,Z3345⟩,⟨⟨(R Z644 u5 5),(R Z4052 u91 91),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),Z2349,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z847 1) 21),Z1771,Z2655⟩,⟨⟨Z335,Z3912,Z335,Z335⟩,(R u21 Z1050 21),(R u37 Z1960 37),(R u57 Z2949 57)⟩,⟨⟨Z518,Z3991,Z518,Z518⟩,(R u120 Z1227 120),(R Z2195 u59 59),Z3424⟩,⟨⟨Z681,(R Z4084 u107 107),Z681,Z681⟩,Z1519,Z2373,Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,Z920,Z1847,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3931,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1079 21),Z2009,(R u64 Z3162 64)⟩,⟨⟨(R (R Z563 u91 91) u107 107),(R Z4011 u124 124),(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,Z1313,Z2239,Z3463⟩,⟨⟨Z720,Z4105,Z720,Z720⟩,(R u32 Z1559 32),Z2417,Z3642⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,Z954,(R u37 Z1879 37),Z2804⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,(R u21 Z1130 21),(R u120 Z2054 120),(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z603,(R Z4031 u124 124),Z603,Z603⟩,(R Z1367 u59 59),(R u37 Z2296 37),Z3509⟩,⟨⟨Z772,(R Z4125 u107 107),Z772,Z772⟩,(R u64 (R u32 Z1626 32) 64),(R Z2482 u128 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z807,(R Z4152 u115 115),Z807,Z807⟩,Z1750,(R Z2593 u122 122)⟩,⟨⟨(R Z269 u5 5),Z3898,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1029,(R u37 Z1913 37),(R u57 Z2916 57)⟩,⟨⟨Z501,Z3973,Z501,Z501⟩,Z1188,(R (R Z2164 u105 105) u122 122),Z3359⟩,⟨⟨Z651,(R Z4056 u91 91),Z651,Z651⟩,(R u32 Z1501 32),Z2358,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1785,Z2662⟩,⟨⟨(R Z352 u69 69),Z3918,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R u57 Z2953 57)⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,(R u57 Z1245 57),Z2225,Z3432⟩,⟨⟨Z694,Z4088,Z694,Z694⟩,Z1536,Z2379,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,Z925,Z1858,Z2770⟩,⟨⟨(R u65 Z437 65),Z3935,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1083 21),(R Z2032 u56 56),Z3178⟩,⟨⟨Z567,Z4017,Z567,Z567⟩,(R (R Z1336 u89 89) u122 122),Z2262,Z3489⟩,⟨⟨Z734,Z4109,Z734,Z734⟩,(R Z1579 u63 63),Z2435,Z3651⟩⟩,⟨⟨⟨Z163,Z3863,Z163,Z163⟩,Z960,(R u101 Z1889 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z477,(R Z3954 u115 115),Z477,Z477⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3321⟩,⟨⟨Z608,Z4037,Z608,Z608⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u101 Z2317 101),Z3515⟩,⟨⟨Z778,(R (R Z4130 u107 107) u124 124),Z778,Z778⟩,(R u37 (R u1 Z1672 1) 37),(R Z2486 u128 128),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z816,Z4159,Z816,Z816⟩,Z1754,(R Z2615 u59 59)⟩,⟨⟨Z291,Z3904,Z291,Z291⟩,Z1037,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z505,Z3979,Z505,Z505⟩,(R u32 Z1196 32),(R Z2169 u122 122),Z3390⟩,⟨⟨(R Z665 u69 69),(R Z4060 u91 91),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1510,Z2365,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,Z898,(R (R Z1817 u107 107) u115 115),(R u120 Z2686 120)⟩,⟨⟨Z377,Z3922,Z377,Z377⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R (R Z3076 u28 28) u59 59)⟩,⟨⟨Z529,Z3999,Z529,Z529⟩,Z1256,Z2229,Z3439⟩,⟨⟨Z700,Z4092,Z700,Z700⟩,Z1546,Z2387,Z3618⟩⟩,⟨⟨⟨Z148,Z3825,Z148,Z148⟩,Z932,Z1867,(R Z2777 u56 56)⟩,⟨⟨Z462,Z3941,Z462,Z462⟩,(R u85 Z1104 85),(R u120 Z2043 120),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z589 u28 28),Z4022,(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1340 u122 122),(R (R Z2272 u107 107) u124 124),Z3496⟩,⟨⟨Z747,Z4115,Z747,Z747⟩,(R u32 Z1609 32),(R u64 Z2443 64),Z3656⟩⟩,⟨⟨⟨Z177,Z3868,Z177,Z177⟩,Z989,(R u101 Z1894 101),(R u120 Z2888 120)⟩,⟨⟨Z484,Z3959,Z484,Z484⟩,Z1154,(R u57 Z2080 57),Z3326⟩,⟨⟨Z615,Z4041,Z615,Z615⟩,(R u21 Z1456 21),Z2335,Z3522⟩,⟨⟨Z782,Z4135,Z782,Z782⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z789 32),Z4142,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1727,Z2565⟩,⟨⟨Z185,Z3873,Z185,Z185⟩,(R Z1011 u28 28),Z1905,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z492,(R Z3965 u91 91),Z492,Z492⟩,(R u85 Z1166 85),Z2139,Z3337⟩,⟨⟨Z621,(R Z4047 u124 124),Z621,Z621⟩,(R u21 Z1467 21),Z2346,Z3534⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,Z830,Z1763,Z2649⟩,⟨⟨Z332,Z3909,Z332,Z332⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z515,(R Z3985 u91 91),Z515,Z515⟩,(R u120 Z1218 120),(R Z2191 u59 59),Z3412⟩,⟨⟨Z671,Z4081,Z671,Z671⟩,(R u32 Z1515 32),Z2370,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3789,(R u1 Z103 1),(R u1 Z103 1)⟩,Z904,Z1842,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z404,Z3928,Z404,Z404⟩,Z1076,(R u101 Z1998 101),Z3158⟩,⟨⟨Z539,(R Z4004 u115 115),Z539,Z539⟩,(R Z1310 u28 28),Z2236,Z3454⟩,⟨⟨Z709,Z4100,Z709,Z709⟩,(R u32 Z1554 32),(R u127 Z2411 127),Z3637⟩⟩,⟨⟨⟨Z154,Z3841,Z154,Z154⟩,Z944,(R u37 Z1874 37),(R u120 Z2794 120)⟩,⟨⟨Z470,Z3947,Z470,Z470⟩,(R u85 Z1111 85),(R u120 Z2049 120),(R u64 Z3276 64)⟩,⟨⟨Z600,(R Z4027 u115 115),Z600,Z600⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2284 37),Z3505⟩,⟨⟨Z758,(R Z4121 u124 124),Z758,Z758⟩,(R u32 Z1620 32),Z2472,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z794 32),(R Z4148 u115 115),(R u32 Z794 32),(R u32 Z794 32)⟩,Z1734,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z261,Z3895,Z261,Z261⟩,Z1026,(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z498,Z3970,Z498,Z498⟩,Z1180,Z2143,Z3351⟩,⟨⟨Z645,(R Z4053 u91 91),Z645,Z645⟩,(R u85 Z1487 85),Z2353,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z849 1) 21),Z1773,Z2656⟩,⟨⟨Z343,Z3913,Z343,Z343⟩,(R u21 Z1057 21),(R u37 Z1961 37),(R u57 Z2950 57)⟩,⟨⟨Z519,Z3992,Z519,Z519⟩,(R Z1229 u96 96),(R Z2196 u59 59),Z3425⟩,⟨⟨Z684,Z4085,Z684,Z684⟩,Z1525,Z2374,Z3606⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,Z922,Z1851,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z414 1),Z3932,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1080 21),Z2011,Z3166⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z4012 u124 124),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R Z1314 u28 28),Z2242,Z3465⟩,⟨⟨Z723,Z4106,Z723,Z723⟩,(R u32 Z1561 32),(R u127 Z2418 127),Z3644⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,Z956,(R u37 Z1880 37),Z2806⟩,⟨⟨Z474,(R Z3951 u107 107),Z474,Z474⟩,(R u21 Z1131 21),Z2055,Z3317⟩,⟨⟨Z604,Z4032,Z604,Z604⟩,Z1434,Z2299,Z3510⟩,⟨⟨Z773,(R (R Z4126 u107 107) u115 115),Z773,Z773⟩,(R u32 (R Z1627 u28 28) 32),Z2483,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z4156 u124 124),Z808,Z808⟩,Z1751,Z2604⟩,⟨⟨(R Z270 u5 5),Z3899,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1031,Z1931,(R u57 Z2917 57)⟩,⟨⟨Z502,(R Z3974 u115 115),Z502,Z502⟩,(R u32 Z1190 32),(R (R Z2166 u105 105) u122 122),Z3372⟩,⟨⟨Z656,(R Z4057 u91 91),Z656,Z656⟩,(R u32 Z1503 32),Z2359,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,Z894,Z1788,Z2663⟩,⟨⟨Z359,Z3919,Z359,Z359⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u57 Z2954 57)⟩,⟨⟨Z524,Z3996,Z524,Z524⟩,(R u57 Z1248 57),Z2226,Z3433⟩,⟨⟨Z695,(R Z4089 u115 115),Z695,Z695⟩,Z1543,Z2380,Z3615⟩⟩,⟨⟨⟨Z139,Z3822,Z139,Z139⟩,Z927,Z1859,Z2771⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z3937 u124 124),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1085 21),(R Z2034 u56 56),Z3183⟩,⟨⟨Z576,(R Z4018 u91 91),Z576,Z576⟩,(R (R Z1337 u89 89) u122 122),Z2264,Z3491⟩,⟨⟨Z736,(R Z4111 u124 124),Z736,Z736⟩,(R u127 Z1595 127),(R u64 Z2438 64),Z3652⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,Z962,(R u101 Z1890 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z478,Z3955,Z478,Z478⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3322⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,Z1447,(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨⟨Z779,(R Z4131 u107 107),Z779,Z779⟩,(R u37 (R u1 Z1677 1) 37),(R Z2487 u128 128),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z818,(R Z4165 u124 124),Z818,Z818⟩,Z1755,(R Z2616 u59 59)⟩,⟨⟨(R Z298 u69 69),Z3905,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨Z506,Z3981,Z506,Z506⟩,(R u32 Z1199 32),Z2175,Z3395⟩,⟨⟨(R Z666 u69 69),(R (R Z4062 u91 91) u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1511 32),Z2366,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3782,(R u1 Z91 1),(R u1 Z91 1)⟩,Z899,Z1818,Z2689⟩,⟨⟨Z379,Z3923,Z379,Z379⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨⟨Z530,Z4000,Z530,Z530⟩,Z1288,Z2230,Z3445⟩,⟨⟨Z703,Z4094,Z703,Z703⟩,(R Z1547 u96 96),Z2389,Z3619⟩⟩,⟨⟨⟨Z149,Z3830,Z149,Z149⟩,Z934,Z1868,(R u120 Z2790 120)⟩,⟨⟨Z463,Z3942,Z463,Z463⟩,(R u85 Z1106 85),Z2044,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z590 u28 28),Z4023,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1353,(R (R Z2273 u107 107) u124 124),Z3498⟩,⟨⟨Z748,Z4116,Z748,Z748⟩,(R u64 (R u32 Z1610 32) 64),(R u64 Z2447 64),Z3658⟩⟩,⟨⟨⟨Z181,Z3869,Z181,Z181⟩,Z990,(R u101 Z1895 101),(R u120 Z2889 120)⟩,⟨⟨Z486,Z3961,Z486,Z486⟩,(R u85 Z1156 85),(R u57 Z2083 57),Z3327⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,(R u21 Z1458 21),Z2336,Z3524⟩,⟨⟨(R u32 Z783 32),Z4136,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1712,Z2551,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,Z4143,Z790,Z790⟩,Z1728,Z2567⟩,⟨⟨Z186,Z3874,Z186,Z186⟩,(R Z1013 u28 28),(R u37 Z1906 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z495,Z3967,Z495,Z495⟩,(R u85 Z1168 85),Z2140,Z3339⟩,⟨⟨Z622,Z4048,Z622,Z622⟩,Z1470,Z2347,Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 (R u1 Z836 1) 21),Z1765,Z2650⟩,⟨⟨Z333,Z3910,Z333,Z333⟩,(R u21 Z1046 21),Z1958,(R u57 Z2947 57)⟩,⟨⟨Z516,(R Z3986 u91 91),Z516,Z516⟩,Z1220,(R Z2193 u59 59),Z3413⟩,⟨⟨Z677,Z4082,Z677,Z677⟩,(R u32 Z1516 32),Z2371,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R u1 Z104 1),(R u1 Z104 1)⟩,Z906,Z1843,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z405,Z3929,Z405,Z405⟩,(R u21 Z1077 21),(R u101 Z1999 101),(R u64 Z3160 64)⟩,⟨⟨Z543,Z4006,Z543,Z543⟩,(R Z1311 u28 28),Z2237,Z3456⟩,⟨⟨Z716,Z4103,Z716,Z716⟩,(R u32 Z1556 32),Z2412,Z3639⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,Z945,(R u37 Z1875 37),Z2796⟩,⟨⟨Z471,Z3948,Z471,Z471⟩,(R u85 Z1112 85),(R u120 Z2051 120),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z601,Z4028,Z601,Z601⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2287 37),Z3506⟩,⟨⟨Z764,Z4122,Z764,Z764⟩,(R u64 (R u32 Z1621 32) 64),Z2474,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z796 32),(R Z4149 u115 115),(R u32 Z796 32),(R u32 Z796 32)⟩,Z1735,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z262,Z3896,Z262,Z262⟩,Z1027,(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z499,(R Z3971 u107 107),Z499,Z499⟩,Z1182,Z2154,Z3352⟩,⟨⟨Z647,(R Z4054 u91 91),Z647,Z647⟩,(R (R Z1496 u89 89) u125 125),Z2354,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z862 65) 85),Z1774,Z2657⟩,⟨⟨Z344,(R Z3915 u124 124),Z344,Z344⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R u57 Z2951 57)⟩,⟨⟨Z520,Z3993,Z520,Z520⟩,(R u57 Z1239 57),Z2223,Z3427⟩,⟨⟨Z689,Z4086,Z689,Z689⟩,Z1532,Z2375,Z3608⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,Z923,Z1855,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z420 1),(R Z3933 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1081 21),Z2016,(R u64 Z3172 64)⟩,⟨⟨Z565,Z4013,Z565,Z565⟩,Z1325,Z2243,Z3467⟩,⟨⟨Z724,(R Z4107 u115 115),Z724,Z724⟩,Z1565,(R u127 Z2424 127),Z3645⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,Z957,(R u37 Z1885 37),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z475,Z3952,Z475,Z475⟩,(R u21 Z1133 21),(R u120 Z2056 120),Z3318⟩,⟨⟨Z606,(R Z4034 u91 91),Z606,Z606⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u101 Z2304 101),Z3512⟩,⟨⟨Z775,(R Z4127 u107 107),Z775,Z775⟩,Z1659,(R Z2484 u128 128),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3747,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z4157 u124 124),Z810,Z810⟩,Z1752,Z2610⟩,⟨⟨(R Z272 u5 5),Z3901,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1032,(R u101 Z1932 101),(R u57 Z2918 57)⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,(R u32 Z1193 32),(R (R Z2167 u105 105) u122 122),Z3375⟩,⟨⟨Z657,(R (R Z4058 u91 91) u115 115),Z657,Z657⟩,(R u32 Z1504 32),Z2361,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,Z896,Z1798,Z2667⟩,⟨⟨Z366,Z3920,Z366,Z366⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u57 Z2955 57)⟩,⟨⟨Z525,(R Z3997 u107 107),Z525,Z525⟩,(R u57 Z1251 57),Z2227,Z3436⟩,⟨⟨Z697,(R Z4090 u115 115),Z697,Z697⟩,Z1544,Z2382,Z3616⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z929,Z1865,Z2772⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,Z1102,(R Z2035 u56 56),Z3204⟩,⟨⟨(R Z586 u28 28),Z4020,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1338 u89 89) u122 122),Z2267,Z3493⟩,⟨⟨Z741,Z4112,Z741,Z741⟩,(R u127 Z1599 127),Z2439,Z3653⟩⟩,⟨⟨⟨Z175,Z3865,Z175,Z175⟩,Z968,(R u101 Z1891 101),(R u120 Z2842 120)⟩,⟨⟨Z479,Z3956,Z479,Z479⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3323⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,(R u21 Z1449 21),Z2329,Z3519⟩,⟨⟨(R u32 Z780 32),Z4133,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1758,(R Z2618 u59 59)⟩,⟨⟨Z305,Z3906,Z305,Z305⟩,Z1039,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z510,Z3982,Z510,Z510⟩,(R Z1205 u56 56),Z2179,Z3399⟩,⟨⟨(R Z668 u69 69),(R Z4063 u91 91),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1512 32),Z2367,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,Z1822,(R u120 Z2692 120)⟩,⟨⟨Z400,(R Z3924 u91 91),Z400,Z400⟩,(R u85 Z1069 85),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨⟨Z531,Z4001,Z531,Z531⟩,Z1294,Z2231,Z3446⟩,⟨⟨Z704,(R Z4097 u124 124),Z704,Z704⟩,(R Z1548 u96 96),Z2395,Z3620⟩⟩,⟨⟨⟨Z150,Z3833,Z150,Z150⟩,Z936,Z1869,(R u120 Z2791 120)⟩,⟨⟨Z465,Z3943,Z465,Z465⟩,(R u85 Z1107 85),(R u120 Z2045 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z591 u28 28),(R Z4024 u107 107),(R Z591 u28 28),(R Z591 u28 28)⟩,Z1355,(R (R Z2274 u107 107) u124 124),Z3500⟩,⟨⟨Z749,(R Z4117 u115 115),Z749,Z749⟩,(R u32 Z1614 32),(R u64 Z2454 64),Z3660⟩⟩,⟨⟨⟨Z182,Z3870,Z182,Z182⟩,Z992,(R u101 Z1896 101),(R u120 Z2897 120)⟩,⟨⟨Z488,Z3962,Z488,Z488⟩,(R u85 Z1157 85),Z2117,Z3328⟩,⟨⟨Z617,(R Z4043 u115 115),Z617,Z617⟩,(R u21 Z1461 21),Z2340,Z3525⟩,⟨⟨(R u32 Z785 32),(R Z4138 u124 124),(R u32 Z785 32),(R u32 Z785 32)⟩,Z1723,Z2557,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z791 32),(R Z4145 u124 124),(R u32 Z791 32),(R u32 Z791 32)⟩,Z1729,Z2579⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,(R Z1014 u28 28),(R u37 Z1907 37),(R u120 Z2908 120)⟩,⟨⟨Z496,Z3968,Z496,Z496⟩,(R u85 Z1169 85),Z2141,Z3341⟩,⟨⟨(R Z642 u5 5),(R Z4051 u91 91),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1475 85),Z2348,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z842 1) 21),Z1770,Z2651⟩,⟨⟨Z334,(R Z3911 u115 115),Z334,Z334⟩,(R u21 Z1048 21),(R u37 Z1959 37),(R u57 Z2948 57)⟩,⟨⟨Z517,Z3990,Z517,Z517⟩,(R u120 Z1221 120),(R Z2194 u59 59),Z3417⟩,⟨⟨Z678,(R Z4083 u107 107),Z678,Z678⟩,Z1517,Z2372,Z3596⟩⟩,⟨⟨⟨Z113,Z3792,Z113,Z113⟩,Z908,Z1844,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z408 1),(R Z3930 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R u64 Z3161 64)⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z4008,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R Z1312 u28 28),Z2238,Z3458⟩,⟨⟨Z719,(R Z4104 u107 107),Z719,Z719⟩,(R u32 Z1558 32),(R u127 Z2416 127),Z3641⟩⟩,⟨⟨⟨Z157,Z3858,Z157,Z157⟩,Z946,(R u37 Z1876 37),Z2797⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,Z1129,(R u120 Z2053 120),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z602,Z4029,Z602,Z602⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2290 37),Z3508⟩,⟨⟨Z767,(R Z4124 u107 107),Z767,Z767⟩,(R u64 (R u32 Z1622 32) 64),Z2476,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R (R Z4151 u115 115) u124 124),Z804,Z804⟩,Z1749,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z265,Z3897,Z265,Z265⟩,Z1028,(R u37 Z1912 37),(R u57 Z2915 57)⟩,⟨⟨Z500,Z3972,Z500,Z500⟩,(R u32 Z1187 32),Z2161,Z3353⟩,⟨⟨Z648,(R (R Z4055 u91 91) u107 107),Z648,Z648⟩,Z1500,Z2356,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z868 65) 85),Z1782,Z2661⟩,⟨⟨(R Z349 u69 69),Z3916,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u57 Z2952 57)⟩,⟨⟨Z521,Z3994,Z521,Z521⟩,(R u57 Z1242 57),Z2224,Z3428⟩,⟨⟨Z690,Z4087,Z690,Z690⟩,Z1533,Z2377,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,(R u65 Z129 65),(R u65 Z129 65)⟩,Z924,Z1856,Z2753⟩,⟨⟨Z429,Z3934,Z429,Z429⟩,(R u21 Z1082 21),Z2024,(R u64 Z3174 64)⟩,⟨⟨Z566,Z4014,Z566,Z566⟩,Z1331,Z2260,Z3488⟩,⟨⟨Z731,Z4108,Z731,Z731⟩,Z1570,(R u127 Z2428 127),Z3647⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,Z959,(R u37 (R Z1888 u5 5) 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,(R u21 Z1141 21),(R u120 Z2057 120),Z3319⟩,⟨⟨Z607,Z4036,Z607,Z607⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u101 Z2311 101),Z3514⟩,⟨⟨Z777,(R Z4128 u107 107),Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),(R Z2485 u128 128),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3749,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,Z4158,Z812,Z812⟩,Z1753,Z2613⟩,⟨⟨Z288,(R Z3902 u91 91),Z288,Z288⟩,Z1036,(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨Z504,(R Z3978 u124 124),Z504,Z504⟩,Z1194,(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨⟨Z660,(R Z4059 u91 91),Z660,Z660⟩,Z1506,Z2362,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,(R (R Z1815 u107 107) u115 115),(R u120 Z2685 120)⟩,⟨⟨Z375,Z3921,Z375,Z375⟩,(R u85 Z1065 85),(R u37 Z1973 37),(R u57 Z2956 57)⟩,⟨⟨Z528,(R Z3998 u107 107),Z528,Z528⟩,(R u57 Z1254 57),Z2228,Z3437⟩,⟨⟨Z698,Z4091,Z698,Z698⟩,Z1545,Z2383,Z3617⟩⟩,⟨⟨⟨Z147,Z3824,Z147,Z147⟩,Z930,Z1866,(R Z2776 u56 56)⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,(R u85 Z1103 85),Z2042,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z588 u28 28),Z4021,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2270 u107 107) u124 124),Z3495⟩,⟨⟨Z743,(R Z4114 u107 107),Z743,Z743⟩,(R (R Z1600 u91 91) u96 96),(R u64 Z2441 64),Z3654⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,(R (R Z988 u91 91) u115 115),(R u101 Z1892 101),(R u127 Z2852 127)⟩,⟨⟨Z480,(R Z3958 u124 124),Z480,Z480⟩,(R u21 Z1145 21),(R u57 Z2076 57),Z3325⟩,⟨⟨Z614,(R Z4040 u107 107),Z614,Z614⟩,(R u21 Z1452 21),Z2330,Z3521⟩,⟨⟨Z781,(R Z4134 u115 115),Z781,Z781⟩,(R u101 (R u65 Z1692 65) 101),Z2511,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3755,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z824 u96 96),Z1760,(R Z2619 u59 59)⟩,⟨⟨Z308,Z3907,Z308,Z308⟩,Z1040,(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1214,Z2183,Z3408⟩,⟨⟨(R Z669 u69 69),Z4079,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1513 32),Z2368,Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,Z902,Z1839,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z401,Z3926,Z401,Z401⟩,(R u85 Z1073 85),(R u101 Z1995 101),(R u57 Z3124 57)⟩,⟨⟨Z532,Z4002,Z532,Z532⟩,Z1296,Z2232,Z3449⟩,⟨⟨Z705,(R Z4098 u124 124),Z705,Z705⟩,(R Z1550 u96 96),Z2400,Z3632⟩⟩,⟨⟨⟨Z151,Z3835,Z151,Z151⟩,Z941,Z1870,(R u120 Z2792 120)⟩,⟨⟨Z466,Z3944,Z466,Z466⟩,(R u85 Z1109 85),(R u120 Z2047 120),(R u127 Z3257 127)⟩,⟨⟨Z592,Z4025,Z592,Z592⟩,Z1358,Z2276,Z3501⟩,⟨⟨Z753,Z4118,Z753,Z753⟩,(R u64 (R u32 Z1615 32) 64),Z2457,Z3661⟩⟩,⟨⟨⟨Z183,Z3871,Z183,Z183⟩,Z995,(R u101 Z1898 101),(R u120 Z2901 120)⟩,⟨⟨Z489,Z3963,Z489,Z489⟩,(R u85 Z1158 85),Z2135,Z3331⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,(R u21 Z1462 21),Z2341,Z3528⟩,⟨⟨(R u32 Z787 32),Z4139,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1724,Z2562,Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
