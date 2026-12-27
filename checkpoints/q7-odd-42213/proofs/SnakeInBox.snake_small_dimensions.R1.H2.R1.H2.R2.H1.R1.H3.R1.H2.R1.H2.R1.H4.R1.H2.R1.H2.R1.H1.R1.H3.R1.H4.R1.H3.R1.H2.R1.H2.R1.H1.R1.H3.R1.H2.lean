import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 1062977070777794724) (lf 1597603)) (node (lf 918828892453732493) (lf 101717107974297) (lf 679987) (lf 17047249022)) (node (lf 100615985488007) (lf 8412670172896167502018) (lf 3522857) (lf 100615985488007)) (node (lf 88521357631641) (lf 14027432081) (lf 9663963152) (lf 88521357631641))) (node (node (lf 9463472261) (lf 11879702695) (lf 66527500738633) (lf 17046683683)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 8523800679) (lf 139652204838996)) (node (lf 828746454143238280) (lf 8486430125394151096454) (lf 3391803) (lf 828746454143238280)) (node (lf 1351717) (lf 5839052823) (lf 100065759117336) (lf 1351717))) (node (node (lf 10134610055) (lf 11879686313) (lf 893035) (lf 116560312827956)) (node (lf 46732801187861) (lf 4228243487) (lf 139104060407996) (lf 16643981419)) (node (lf 981886983952621714) (lf 1794253) (lf 3424597) (lf 981886983952621714)) (node (lf 56628003282983) (lf 8120868889) (lf 98966515908636) (lf 56628003282983))) (node (node (lf 110510650499205) (lf 1499191) (lf 17114718415) (lf 139650191573046)) (node (lf 30238650343447) (lf 581699) (lf 3416479) (lf 30238650343447)) (node (lf 87421577519247) (lf 1695823) (lf 3178861) (lf 87421577519247)) (node (lf 10920940892388331913224) (lf 16980353181) (lf 13087522846) (lf 10920940892388331913224)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 108203214755541699262988326) (lf 14228414548)) (node (lf 87420906365063) (lf 136901614297241) (lf 2040021) (lf 126457259802696)) (node (lf 6715326495144419672198) (lf 1630279) (lf 3457325) (lf 6715326495144419672198)) (node (lf 10805829777) (lf 5839167571) (lf 116557896908816) (lf 10805829777))) (node (node (lf 13221601413) (lf 11745419407) (lf 15638257865) (lf 11274838056)) (node (lf 10403094675) (lf 4094074909) (lf 7986798647) (lf 15772336214)) (node (lf 32437673631771) (lf 110514274869385) (lf 3473729) (lf 32437673631771)) (node (lf 55528894341157) (lf 1761430) (lf 116558433779736) (lf 55528894341157))) (node (node (lf 13356032135) (lf 3691421747) (lf 1941613) (lf 136351522422836)) (node (lf 117108257235091) (lf 140200551866551) (lf 2089150) (lf 17046683755)) (node (lf 103914654638235) (lf 1794243) (lf 3490135) (lf 103914654638235)) (node (lf 56628540203047) (lf 1810525) (lf 109961632350236) (lf 56628540203047))) (node (node (lf 92919001391241) (lf 11437512780695877238806) (lf 16040927441) (lf 14228676692)) (node (lf 87421443301523) (lf 1630403) (lf 3457287) (lf 87421443301523)) (node (lf 720663361889681550) (lf 16040714439) (lf 3391859) (lf 720663361889681550)) (node (lf 8560081976655523119240) (lf 69825364418591) (lf 125354929586206) (lf 8560081976655523119240)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 130857454854342) (lf 15302156388)) (node (lf 113810124955783) (lf 136901614182553) (lf 2072757) (lf 139651399532616)) (node (lf 10330320810210796666888) (lf 56630687948871) (lf 3473717) (lf 10330320810210796666888)) (node (lf 10805780625) (lf 6107586579) (lf 138548129792016) (lf 10805780625))) (node (node (lf 1105927) (lf 16040452239) (lf 128108608430249) (lf 117659019165736)) (node (lf 29139004465171) (lf 103916399665309) (lf 16712007864) (lf 126459138850916)) (node (lf 120407194837147) (lf 1044949476249747652) (lf 3227973) (lf 120407194837147)) (node (lf 95119098552453) (lf 5839167561) (lf 10201423896) (lf 95119098552453))) (node (node (lf 22541666164741) (lf 3691405331) (lf 15906676909) (lf 13087719478)) (node (lf 117108525703317) (lf 140200551833759) (lf 1024121) (lf 139654889193596)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 3391845) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 14832853205) (lf 126454307012636) (lf 127005875364007))) (node (node (lf 1155085) (lf 101717107859607) (lf 130857723297968) (lf 15302418532)) (node (lf 100615985504407) (lf 55530236715013) (lf 3490077) (lf 100615985504407)) (node (lf 1318945) (lf 14027448521) (lf 3187075) (lf 1318945)) (node (lf 10994736881380318609442) (lf 1802400) (lf 139648580960286) (lf 10994736881380318609442)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 66527500755045) (lf 16643981347)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 8523817079) (lf 14227955796)) (node (lf 88520954912905) (lf 127008023060679) (lf 3408183) (lf 88520954912905)) (node (lf 417827) (lf 121510330671253) (lf 10200834072) (lf 417827))) (node (node (lf 79187223900077411688054791) (lf 3288670225) (lf 16712016073) (lf 100067638165556)) (node (lf 29138736029701) (lf 4228341815) (lf 2072701) (lf 15435915366)) (node (lf 837756402579759250) (lf 1044949476249731208) (lf 3244363) (lf 837756402579759250)) (node (lf 125906229436549) (lf 5839069209) (lf 86871887822876) (lf 125906229436549))) (node (node (lf 110510650499207) (lf 1387137825643986964) (lf 1957999) (lf 125356540198966)) (node (lf 99516339626117) (lf 516157) (lf 3252619) (lf 99516339626117)) (node (lf 86441664369572614550765582) (lf 15906480325) (lf 3359079) (lf 86441664369572614550765582)) (node (lf 1384489) (lf 16980353237) (lf 10940039198) (lf 1384489))) (node (node (lf 86321394720901) (lf 104465954168982) (lf 974899) (lf 16644595832)) (node (lf 118209782161559) (lf 117111747322053) (lf 3375401) (lf 118209782161559)) (node (lf 2214846481) (lf 14027448465) (lf 3383707) (lf 2214846481)) (node (lf 1433763) (lf 6913040483) (lf 12080930868) (lf 1433763))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 1892455) (lf 13422362659)) (node (lf 918828892453707908) (lf 136901614297269) (lf 13651140118577370775602) (lf 116561655005256)) (node (lf 118208171532423) (lf 8412634141899923931268) (lf 3162411) (lf 118208171532423)) (node (lf 88521357631633) (lf 1712329) (lf 10939924496) (lf 88521357631633))) (node (node (lf 10000343173) (lf 12819243183) (lf 66527500738601) (lf 17046986878)) (node (lf 7674638256168252833928) (lf 104466222637210) (lf 8523800663) (lf 125358687682646)) (node (lf 828750302635278472) (lf 8486466157489704943750) (lf 3375425) (lf 828750302635278472)) (node (lf 55528357437477) (lf 103367511432038389123694614) (lf 10201096216) (lf 55528357437477))) (node (node (lf 11208351879) (lf 11879686289) (lf 909419) (lf 117659824472116)) (node (lf 46732801122309) (lf 8523341855) (lf 2089087) (lf 16644923512)) (node (lf 1286173) (lf 1695939) (lf 3473749) (lf 1286173)) (node (lf 30239321546759) (lf 8120770585) (lf 100066027552796) (lf 30239321546759))) (node (node (lf 92919001325701) (lf 11437260579116744491030) (lf 17114718383) (lf 13422362691)) (node (lf 47830836387863) (lf 680003) (lf 3514795) (lf 47830836387863)) (node (lf 105014032031895) (lf 7449731143) (lf 3211631) (lf 105014032031895)) (node (lf 101716705222823) (lf 9298154428528259072156) (lf 109961766567966) (lf 101716705222823)))) (node (node (node (lf 1204359) (lf 90673421238059478307602444) (lf 131407277777095) (lf 14362001443)) (node (lf 113809185431687) (lf 101716973658265) (lf 2039989) (lf 13422649416)) (node (lf 7896026205551422750854) (lf 56630687899719) (lf 3375413) (lf 7896026205551422750854)) (node (lf 88521223381137) (lf 6107603027) (lf 117657408552976) (lf 88521223381137))) (node (node (lf 13221666949) (lf 16040452263) (lf 15638257833) (lf 13087604776)) (node (lf 10403111059) (lf 8389107765) (lf 7986667575) (lf 136353804124246)) (node (lf 50029859676187) (lf 128107132035271) (lf 3522881) (lf 50029859676187)) (node (lf 55528894275589) (lf 14430027926) (lf 117657945423896) (lf 55528894275589))) (node (node (lf 1122313) (lf 3959857203) (lf 68726792429645) (lf 138550545711156)) (node (lf 99516339626131) (lf 140200551866527) (lf 17114710206) (lf 17047576702)) (node (lf 121506840682651) (lf 1053962173398220994) (lf 3318163) (lf 121506840682651)) (node (lf 100617059377319) (lf 51132995575837) (lf 116558702215196) (lf 100617059377319))) (node (node (lf 110512261177481) (lf 11437512784544503480342) (lf 16040927409) (lf 14362001475)) (node (lf 100615582834835) (lf 1613893) (lf 3375385) (lf 100615582834835)) (node (lf 855771900802187414) (lf 13893165199) (lf 3539315) (lf 855771900802187414)) (node (lf 8560118005452542083208) (lf 14832771233) (lf 126454441230366) (lf 8560118005452542083208)))) (node (node (node (lf 1597587) (lf 15906218149) (lf 130857454854310) (lf 15435874339)) (node (lf 927837190414786694) (lf 833265998702641304) (lf 1876181) (lf 117661971955796)) (node (lf 88520954929301) (lf 56630687883271) (lf 3506485) (lf 88520954929301)) (node (lf 725166411895472272) (lf 1744981) (lf 139647641436176) (lf 725166411895472272))) (node (node (lf 4764803079) (lf 1450033) (lf 16712016101) (lf 136350717116456)) (node (lf 46732801122323) (lf 103915996946589) (lf 8389615707) (lf 136354743648356)) (node (lf 120407060603027) (lf 936859236700815496) (lf 3293509) (lf 120407060603027)) (node (lf 99517145063557) (lf 8120885333) (lf 136349643374616) (lf 99517145063557))) (node (node (lf 22541666230281) (lf 1482805) (lf 16980484269) (lf 109963377180726)) (node (lf 99516071190661) (lf 140200551768223) (lf 3162371) (lf 99516071190661)) (node (lf 8117414157133615939724) (lf 14832771277) (lf 3457381) (lf 8117414157133615939724)) (node (lf 6715398561535624495238) (lf 16980353243) (lf 136349911810076) (lf 6715398561535624495238))) (node (node (lf 15944059559941) (lf 105015642742935) (lf 130857723101360) (lf 15436636262)) (node (lf 118208171548823) (lf 55531042086981) (lf 3359007) (lf 118208171548823)) (node (lf 18144022470673) (lf 14027448521) (lf 3219847) (lf 18144022470673)) (node (lf 1433773) (lf 14765654176) (lf 11274616867) (lf 1433773)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 57731273498697) (lf 16644333688)) (node (lf 7674566190327676371080) (lf 94905178124558541550665754) (lf 8121147495) (lf 15772319828)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 3473719) (lf 6789122479188201341064)) (node (lf 811043) (lf 120960574849172) (lf 10939990040) (lf 811043))) (node (node (lf 10134560903) (lf 97318524493969) (lf 16712016041) (lf 12080144436)) (node (lf 46732801155093) (lf 4228309039) (lf 8389615725) (lf 136354877866086)) (node (lf 981871590655615122) (lf 12175328519692063703106) (lf 3293515) (lf 981871590655615122)) (node (lf 8412526040113556504708) (lf 8120885273) (lf 10469269532) (lf 8412526040113556504708))) (node (node (lf 92919001325703) (lf 11363464594523139899412) (lf 13503584176538449985582) (lf 126456051843126)) (node (lf 7822122132367603810436) (lf 1441185969645944864) (lf 3293443) (lf 7822122132367603810436)) (node (lf 88521357615255) (lf 13758931085) (lf 3408231) (lf 88521357615255)) (node (lf 10920940892388331929636) (lf 14832803997) (lf 92369580261406) (lf 10920940892388331929636))) (node (node (lf 95117487743109) (lf 101167352037526) (lf 1007699) (lf 16912449603)) (node (lf 100615985488019) (lf 125908377215173) (lf 3408169) (lf 100615985488019)) (node (lf 2214830105) (lf 14027432137) (lf 83572547584016) (lf 2214830105)) (node (lf 1532079) (lf 1876069) (lf 12214255651) (lf 1532079))))) (node (node (node (node (lf 1204357) (lf 4094042157) (lf 108203214782563847118798918) (lf 13423108168)) (node (lf 17043571204103) (lf 101717107875993) (lf 2072825) (lf 117661166649416)) (node (lf 118209782210711) (lf 8412670170696942895236) (lf 3244331) (lf 118209782210711)) (node (lf 10805829789) (lf 14027399313) (lf 98965710602256) (lf 10805829789))) (node (node (lf 11074084997) (lf 16040468655) (lf 57731139051561) (lf 98967321215016)) (node (lf 1543675923) (lf 1548349) (lf 8523800631) (lf 126458199326806)) (node (lf 828750302635262088) (lf 1646665) (lf 3408193) (lf 828750302635262088)) (node (lf 55528894308389) (lf 1761478) (lf 13087473688) (lf 55528894308389))) (node (node (lf 11208417415) (lf 11879653521) (lf 1941739) (lf 125356405981236)) (node (lf 86321931657363) (lf 69823216672799) (lf 2089198) (lf 16912449643)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 3490133) (lf 85837127663781805736280084)) (node (lf 56628540153895) (lf 14832853147) (lf 10469531676) (lf 56628540153895))) (node (node (lf 110511187370117) (lf 11437512784544503578662) (lf 9372022478413690945710) (lf 13423370312)) (node (lf 47832447000599) (lf 811075) (lf 3547567) (lf 47832447000599)) (node (lf 105014032031887) (lf 14027448519) (lf 3482023) (lf 105014032031887)) (node (lf 101716705222793) (lf 52232909938719) (lf 116558836432926) (lf 101716705222793)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 128108608413863) (lf 14362632278)) (node (lf 96217938927759) (lf 136901614280873) (lf 2072805) (lf 136352864600136)) (node (lf 1253401) (lf 47833655336967) (lf 3391797) (lf 1253401)) (node (lf 10805813401) (lf 5704933395) (lf 125353990062096) (lf 10805813401))) (node (node (lf 13221798021) (lf 12819226767) (lf 136904835915977) (lf 109962437656616)) (node (lf 84672462880915) (lf 8389107741) (lf 2039929) (lf 138552827412566)) (node (lf 87421711769747) (lf 114912455598217) (lf 3547567) (lf 87421711769747)) (node (lf 88255274378863047984037892) (lf 14430027926) (lf 125354526933016) (lf 88255274378863047984037892))) (node (node (lf 40133315338247) (lf 3557187603) (lf 68726792429613) (lf 139650057355316)) (node (lf 86321931657349) (lf 105015642808479) (lf 1040509) (lf 138555109113976)) (node (lf 103914386186381) (lf 7315497029) (lf 3514795) (lf 103914386186381)) (node (lf 100616656707719) (lf 68725718556701) (lf 117658213859356) (lf 100616656707719))) (node (node (lf 110512261243017) (lf 105015777091751) (lf 15906709713) (lf 14362894422)) (node (lf 118207768879251) (lf 55530505183301) (lf 3490073) (lf 118207768879251)) (node (lf 855771900802187406) (lf 16040714383) (lf 3252619) (lf 855771900802187406)) (node (lf 8560118009301034123400) (lf 1802448) (lf 136350046027806) (lf 8560118009301034123400)))) (node (node (node (lf 873787397950718084) (lf 15906218125) (lf 127558852591782) (lf 15436374118)) (node (lf 927837191354310790) (lf 1116994424628740248) (lf 1876149) (lf 125358553464916)) (node (lf 88520954929289) (lf 118211393167559) (lf 3522869) (lf 88520954929289)) (node (lf 303139) (lf 6241820741) (lf 85772107743256) (lf 303139))) (node (node (lf 2617434119) (lf 3288719377) (lf 15638241481) (lf 138549740404776)) (node (lf 29139004497941) (lf 1135011022429847708) (lf 8389615675) (lf 138553766936676)) (node (lf 120409073885339) (lf 1044945627757707400) (lf 3162443) (lf 120409073885339)) (node (lf 99517413499013) (lf 5839167513) (lf 138548666662936) (lf 99517413499013))) (node (node (lf 40134926016521) (lf 1387141674136125476) (lf 15906480301) (lf 116560447045686)) (node (lf 117108257235077) (lf 860289795624386718) (lf 3187075) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 3506533) (lf 8117414157133615890572)) (node (lf 8486285992611741450374) (lf 14832853149) (lf 138548935098396) (lf 8486285992611741450374))) (node (node (lf 24740957921293) (lf 855785096552431766) (lf 130857454665904) (lf 1925187)) (node (lf 100615582834823) (lf 55531042021381) (lf 3490079) (lf 100615582834823)) (node (lf 2214846493) (lf 1712335) (lf 3416479) (lf 2214846493)) (node (lf 1417379) (lf 1704096) (lf 11275624488) (lf 1417379)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 57731273498665) (lf 16912449571)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 8121147479) (lf 136353669906516)) (node (lf 720660063086346376) (lf 127007083520135) (lf 3506487) (lf 720660063086346376)) (node (lf 1351843) (lf 1761367) (lf 92369177608216) (lf 1351843))) (node (node (lf 11208302727) (lf 11879702697) (lf 15638012073) (lf 13087703092)) (node (lf 29139004465157) (lf 4228309023) (lf 14020088513050138345532) (lf 138553901154406)) (node (lf 981886983952629915) (lf 1695949) (lf 3342667) (lf 981886983952629915)) (node (lf 1368103) (lf 8120868937) (lf 10940022812) (lf 1368103))) (node (node (lf 110511187370119) (lf 1387141674136010772) (lf 17114718439) (lf 136351656640566)) (node (lf 7822230220957683957892) (lf 1597507) (lf 3326211) (lf 7822230220957683957892)) (node (lf 105014166282395) (lf 15906611405) (lf 3457383) (lf 105014166282395)) (node (lf 10920940888539839889416) (lf 16980353229) (lf 98966650126366) (lf 10920940888539839889416))) (node (node (lf 95118293082253) (lf 104465886920854) (lf 811091) (lf 16913031292)) (node (lf 118208171532435) (lf 117111478853765) (lf 3424553) (lf 118208171532435)) (node (lf 2214830097) (lf 14027432137) (lf 85771570872336) (lf 2214830097)) (node (lf 1532067) (lf 13134568226422340206628) (lf 12215148598) (lf 1532067))))) (node (node (node (node (lf 1335429) (lf 3288702989) (lf 108203214782563847118798886) (lf 14227767331)) (node (lf 25840603766799) (lf 136901614297257) (lf 2040037) (lf 125357748158536)) (node (lf 118209782145159) (lf 8412670172895966150788) (lf 3309867) (lf 118209782145159)) (node (lf 10805829785) (lf 1712273) (lf 13087408144) (lf 10805829785))) (node (node (lf 13221568645) (lf 12819226791) (lf 16712016103) (lf 100066832859176)) (node (lf 10134659219) (lf 4094074925) (lf 7986798679) (lf 14362173526)) (node (lf 17044376608787) (lf 40136939708425) (lf 3440961) (lf 17044376608787)) (node (lf 55528088969221) (lf 14430027926) (lf 109961363914776) (lf 55528088969221))) (node (node (lf 13355901063) (lf 797232803100295312) (lf 1958123) (lf 126455917625396)) (node (lf 99516071190675) (lf 105015911309471) (lf 17114710206) (lf 16913358972)) (node (lf 85837127663781805736230924) (lf 1925327) (lf 3539285) (lf 85837127663781805736230924)) (node (lf 56627600613383) (lf 14765744282) (lf 13087506460) (lf 56627600613383))) (node (node (lf 110512261111941) (lf 11437512784544503578646) (lf 16040960209) (lf 14227767363)) (node (lf 47832447049751) (lf 1614019) (lf 3383707) (lf 47832447049751)) (node (lf 105014031999119) (lf 16040730831) (lf 3359091) (lf 105014031999119)) (node (lf 6789194545579406164104) (lf 52232641437727) (lf 117658348077086) (lf 6789194545579406164104)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 131407143297191) (lf 15301640227)) (node (lf 113810124972175) (lf 136901614280857) (lf 2072789) (lf 138551887888456)) (node (lf 1677893641) (lf 56629748359175) (lf 3424565) (lf 1677893641)) (node (lf 10805813393) (lf 5839151123) (lf 136349106503696) (lf 10805813393))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 136904835915945) (lf 116559507521576)) (node (lf 1220629) (lf 68723570810909) (lf 16712016057) (lf 139652339056726)) (node (lf 102815008792731) (lf 128107132035209) (lf 3178821) (lf 102815008792731)) (node (lf 99517413531813) (lf 14430027926) (lf 126454038577176) (lf 99517413531813))) (node (node (lf 22541666164743) (lf 3959873587) (lf 13429788191944845393964) (lf 12214362166)) (node (lf 99516339658901) (lf 140200551833775) (lf 1040505) (lf 139654620758136)) (node (lf 6936696433977169445004) (lf 100344827939109294114897932) (lf 3375461) (lf 6936696433977169445004)) (node (lf 127005875314855) (lf 68725718491165) (lf 125354795368476) (lf 127005875314855))) (node (node (lf 7379454317793297612932) (lf 105015777091735) (lf 130857723298000) (lf 15301640259)) (node (lf 87421443301511) (lf 55531042054213) (lf 3440925) (lf 87421443301511)) (node (lf 855771900802154638) (lf 44535388905489) (lf 3449251) (lf 855771900802154638)) (node (lf 8560118009301034107016) (lf 14765654176) (lf 138549069316126) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 1908841) (lf 1925283)) (node (lf 97317584773257) (lf 1531963) (lf 1745077) (lf 126458065109076)) (node (lf 101715631349911) (lf 127007486189767) (lf 3359031) (lf 101715631349911)) (node (lf 319523) (lf 12544200348022960848916) (lf 86871619387416) (lf 319523))) (node (node (lf 4764917767) (lf 3288703017) (lf 15638241449) (lf 139649252048936)) (node (lf 46731190542357) (lf 1564735) (lf 8255135803) (lf 139653278580836)) (node (lf 120407194820755) (lf 1044949476249747592) (lf 3195211) (lf 120407194820755)) (node (lf 125905692565637) (lf 8120885321) (lf 139648178307096) (lf 125905692565637))) (node (node (lf 84122371432583) (lf 1387141674136125460) (lf 9298226494919463764140) (lf 117659958689846)) (node (lf 117110136316053) (lf 1144019321196232862) (lf 3227907) (lf 117110136316053)) (node (lf 86441664369572614550798358) (lf 14832738501) (lf 3539301) (lf 86441664369572614550798358)) (node (lf 8486322024707295297670) (lf 14832804045) (lf 139648446742556) (lf 8486322024707295297670))) (node (node (lf 42333143965709) (lf 104465954168998) (lf 129757943038128) (lf 16643981379)) (node (lf 118207768879239) (lf 97926090784102505085681668) (lf 3309861) (lf 118207768879239)) (node (lf 2214846489) (lf 14027448465) (lf 3539325) (lf 2214846489)) (node (lf 1532077) (lf 14765654176) (lf 12080021539) (lf 1532077)))) (node (node (node (lf 4630683653) (lf 7449600047) (lf 57731273269289) (lf 16912769148)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 8121147447) (lf 138552693194836)) (node (lf 828750302635278484) (lf 127008023109831) (lf 3522871) (lf 828750302635278484)) (node (lf 1368227) (lf 6376054855) (lf 98966247473176) (lf 1368227))) (node (node (lf 13355786375) (lf 11879702673) (lf 136904835670185) (lf 109963242962996)) (node (lf 46731190509573) (lf 8523341879) (lf 16980353213) (lf 139653412798566)) (node (lf 981886983818403986) (lf 1679555) (lf 3391821) (lf 981886983818403986)) (node (lf 30239724216359) (lf 5704851481) (lf 92369446043676) (lf 30239724216359))) (node (node (lf 84122371432581) (lf 846777897163456660) (lf 16040911023) (lf 138550679928886)) (node (lf 1237015) (lf 565315) (lf 3350935) (lf 1237015)) (node (lf 105014166282391) (lf 15906480269) (lf 3539303) (lf 105014166282391)) (node (lf 10920940892388331929608) (lf 14832738461) (lf 10603749406) (lf 10920940892388331929608))) (node (node (lf 112710479093893) (lf 101717107974313) (lf 811059) (lf 17046683715)) (node (lf 118209782145171) (lf 125907571875973) (lf 3457321) (lf 118209782145171)) (node (lf 2214797329) (lf 1712333) (lf 86871082516496) (lf 2214797329)) (node (lf 1053944579064430754) (lf 13134550210374361710628) (lf 1335363) (lf 1053944579064430754))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3640da82b304bd 0x15462ba8550836b 0x1b4e12480bb04ad 0x13ac36ac5790a2d) (w 0x55414f814089d7 0x924133415182a2 0x3cc1d446d781ce 0x89c13681d68db3)) (q (w 0x1b76242864a8db7 0x122c36fc4910d99 0x1b8e0c381228dc3 0x13ba372c3f90809) (w 0x1492373c50f0ade 0xe0c1f646e98aea 0x139c2b384828dd7 0x1bb621f84b08acf))) (q (q (w 0x1bbe145828f0c65 0x142a287c56f0a1d 0xb4413c46f18daa 0x51c373825a8de7) (w 0x1bd618c84148dcf 0x1ba616d86e90a19 0x150237bc3190755 0x51c1cb84ef0ade)) (q (w 0x1894148864889df 0xc6c1d645418dde 0x1bbe1c18336875b 0x97237cc6d50a45) (w 0x143e16d85270a1e 0x99237dc4390961 0xe0c1fb45178a2e 0x1bfe12482588dfb)))) (q (q (q (w 0x1a7236ec48b0db9 0x13c2380c64901ae 0x123c34e44e389c6 0x152c29d44f1890a) (w 0x14ee0f8833b0a0e 0x1c0e24884850c91 0x97a382c31b0029 0x1240f54707835e)) (q (w 0x11fe23f83fe8e13 0x1c2e19a8351066d 0x1432106c20d03fd 0x19e400a470d8aea) (w 0xa4432e46798c36 0x1534289470f850a 0xb240ff47118a8a 0x96c24083968e27))) (q (q (w 0x12062a6854484b7 0x15622a2c2e90e09 0x1c562a787058af2 0x7c238bc3dd07d9) (w 0x61c1fa45078a0e 0x1c6e1e283f08e33 0x11ba38ec36908c9 0x4cc1e3471f86b2)) (q (w 0x114c12084768267 0x99c27085188e43 0x1bfc12484e18a1a 0x178400a46ff893e) (w 0x9ec2fe45e18bb2 0xa0c2d04723833e 0xa3c31c47258b3e 0x13ea31cc7250512))))) (q (q (q (q (w 0x492286c50d0aea 0x15bc2934725819a 0x15b426b472789fa 0x1cae00085050e53) (w 0x14e227ec56f09f9 0x15be19d80010e52 0x992394c24904a9 0x1cbe252872d8492)) (q (w 0x1372398c1a507fd 0x15342a444dd89be 0x152615f872e89bf 0x1cbe0d2842507fd) (w 0x95a399c2ab0da5 0x84423747358556 0x12ac36b473788ea 0x11bc39b84568daf))) (q (q (w 0x8840f181d28e73 0x2de05b85c083c7 0x135e26c84d70001 0x115a26cc4e70a2d) (w 0xd56238847506aa 0x1402238c12f02d5 0x139428f44e789ca 0x139627285148a03)) (q (w 0x7c228ac72b03e1 0x73c32945058a0a 0x14e419d45178c5a 0xacc15881fe8a3f) (w 0x14e624286d08563 0x205bc0bb016d 0x1ad2269c4d509a6 0x135624386dd034a)))) (q (q (q (w 0x9aa27fc56509fd 0x78a2e0c4ab057a 0x11e413141e3833e 0x924134426384d6) (w 0x11e6121809e84d7 0x13e2395c12d0159 0x7cc1aa473b8af2 0xaf4396435583a6)) (q (w 0x26611480988e7b 0x78c242848706a9 0x1b2c25882890522 0x78e02484c5033e) (w 0x167c32083b50c85 0x1cfe378825686ab 0x1a823a0c40f0989 0xc643578489076a))) (q (q (w 0x1d161df86a08e87 0x16dc3a186910912 0x103420781e30e82 0x1d06175839a83c7) (w 0x2521f7c36507dd 0x4ac29d47438452 0x7dc16b47478252 0x3fc1d542d783e6)) (q (w 0x1d2e07f86788e93 0x1d36023804904f5 0x48a3a7c22703a9 0x1d343a74751807a) (w 0x3e41d5827b04f2 0xabc1e6825a8e9f 0xdec1fb425b8182 0x15942ae475387ba)))))) (q (q (q (q (q (w 0x1d561ba83f48abb 0x1d3c3abc0f90e45 0x1d661ef83f68e9f 0x15623adc3d507e1) (w 0x10e434145598e76 0x1d7603287248e77 0x49c04280870a29 0x5cc0ab81590252)) (q (w 0x1b441f485ee810f 0x144412d41578d5a 0x1c441cb41598a86 0xeac206827a84b7) (w 0x10362b2855287d3 0x150e0918023023d 0x97a2a9c4270961 0x832012c023004a))) (q (q (w 0xfc20a420d8446 0x137626e80008e23 0x5140a380750e8d 0x2340b7475f82e6) (w 0x118c22e81d48ec3 0x1c4a3b1c4c704ee 0x7ec15a4713859e 0x9e4113827a856b)) (q (w 0x101e1fc84068ecb 0x42e00280030215 0x9e2295c52d0a55 0xfe4204452d8e26) (w 0x1da6253830b0ecf 0x1dae1c18429066d 0x1d5a3b6c3b90d19 0x122c30d475784c2)))) (q (q (q (w 0x1dc617583308edf 0x13223b5c31d0ed5 0x3c43794773856e 0x17bc073865e8eeb) (w 0x7fc16584c88eef 0x1d0e02187428597 0xc8a232c44708c9 0xba4190432385d2)) (q (w 0xc0617383008643 0xc0a183c2e7060d 0xb9c182430385ce 0x74e0cf81d2860b) (w 0x7520ebc19f03ad 0x111422b41d5833e 0x6ee0ce81ba888b 0x1c7222bc19f0db5))) (q (q (w 0x121426a46db888e 0x1c76140877489ab 0x113a106c19d0419 0x110c22d444f8882) (w 0xbde16f82f688b7 0xeb20d6c1950359 0x106c3b447798206 0x170607385c08ed3)) (q (w 0x23a7c2610e9d 0x13a401c400189b6 0x7c628181f08073 0xa6a105c5090415) (w 0x14d419d429b8a42 0x13a629b833a89b7 0xd3a19dc53d0675 0x15a4241434f8a7e))))) (q (q (q (q (w 0x120e2b584828a07 0xa6a279c57909e5 0x15d41a7429b8aea 0x140e2ba8502869f) (w 0x82a01cc5650071 0x1534276420b8aca 0x13d62a684f489db 0x136a0f8c57103e1)) (q (w 0x15cc27444db8ae2 0x14262b6853089d3 0x2290c54b0a65 0xd0c00a40018a96) (w 0xb9e17380148687 0x5216ec2dd0029 0xcfc00a42e985d2 0xd261a48014867f))) (q (q (w 0x52298c62b0029 0x199400a45338ce2 0x14de33480148a6b 0x5229ec67d0029) (w 0x19b400a453f8d02 0x153632880148a97 0x522b2c6730029 0x18f400a45698b4a)) (q (w 0x15b62c380148ad7 0xd2a00ac5c70029 0x18041a540138026 0x26004834a8ae3) (w 0x15c2007c00f0695 0x17fc16e434b8c2e 0x14c62fa853085bb 0x14d2299c6110a65)))) (q (q (q (w 0x182429b45358c0a 0x14f630f853c8a6f 0x152a29fc6230a7d 0x17f42a6454b8c1a) (w 0x159630a85648a9b 0x15aa2b4c59b0ad1 0x160c2b6456b8bf2 0x562de80148adb)) (q (w 0xaf436b86f905b5 0x69423f82548ae3 0x15ce02e876a88ff 0x15d615482ab0ba9) (w 0x11fe386855108fd 0x2400780130cf1 0xbfc19c45798d86 0xb9a2c1c4350706))) (q (q (w 0x19e22c3c0f501d6 0x99a2d2c0f501d6 0xcda2dec2bd01ce 0x1a0a2e3c383087a) (w 0x14ea2fac3b3076e 0xffc2208209069a 0xdbc1a745ff87fa 0x112c1e782ed00ee)) (q (w 0xd3e26786d085db 0xdd41f6436f89a2 0x178c15e8652879f 0xbd403984ee8c03) (w 0x9dc164820c80e7 0x73c21581ed03d6 0x836154857083db 0xb26124873f0dad))))))) (q (q (q (q (q (q (w 0x14bc17b4571857a 0xe341c5856e8c0b 0x7040e385148adf 0x185e0de81da8383) (w 0x76a315c1c5080d 0x20a31ec197032a 0x714204408386b6 0x194618a83a486b7)) (q (w 0x1b2c004800f0a7d 0x19a6083874a8ccb 0x110426d8561089d 0x113e104844e8883) (w 0x132226dc45d0989 0xdc204466d85a2 0x86c10b8406806f 0xd601a8036842f))) (q (q (w 0x1a4435f84290de9 0x10a418c8410806f 0x126c3b3421b88ba 0x19c601682e68937) (w 0x19c2339c01d03b9 0x1184262419d833a 0x23c1bc809e8ce3 0x19f600982e886f3)) (q (w 0x74622f81d10825 0x4c004800f0a95 0x41c1d5445f8d52 0x1c4c26446818636) (w 0x1bd6254862a8d53 0x102237cc55903bd 0xfe420e862b06c6 0xcda1b1c1c50952)))) (q (q (q (w 0x14042af462b8632 0x136626c84f88e97 0x1992393c72705b5 0x1022332c6cb0026) (w 0xfe425481c50df2 0x131436546f9883a 0xc6c33e4767888e 0x12a41ad467d862a)) (q (w 0x1dae11f809e86b7 0x1c2e38583070669 0x1054208822b03a5 0xcdc01383308ef7) (w 0x1dfe18383308efb 0x27a3c0c4610e71 0x131a3c1c23f011a 0xcda231c46305a6))) (q (q (w 0xaf413347858612 0x72413240e181c2 0x116a0e4c4a90576 0x8404f42bb8ac6) (w 0x78c209409f8142 0xc820f1c4c30822 0xfda205c40b06d2 0xcbe09184b1065e)) (q (w 0x24a22dc37107e9 0xd140b58169045a 0x5a624286348127 0x158e03280d30249) (w 0xfa607c83e90e9d 0x1c423a7c481072d 0xf40904711807a 0x3e41d4478784f6))))) (q (q (q (q (w 0x1e2e02f81248f13 0x4923c6c0f90755 0x11da01dc11f0076 0xe0c1fa478f8706) (w 0x1e4e12482568f23 0x434084815b07e1 0x1e561e283a90156 0x13243cbc4cd0cfd)) (q (w 0x50c3ccc1390542 0x1e760c683f08f37 0x121433d879b0b8a 0x1e542d180f3078a) (w 0x1c92079c3a90156 0xee4331472580c6 0xf1437547958cd6 0x1e86242867a8f3f))) (q (q (w 0x15c23cac79f0f29 0x4dc2e285df0182 0xfc209bc3c50266 0x17143cd85df830e) (w 0xaac09b879d078a 0x122c242863b0cf6 0x1e542d184890cce 0x3cc33583c50c9e)) (q (w 0x4de1c383f281e7 0xfce1f683830cc5 0x19ec2478667077a 0x1e560798677078a) (w 0x1e523cdc4d10ced 0x3ce079867709a2 0x5423cac4d10cf5 0xb7409d800900fe)))) (q (q (q (w 0xe9405583ef0cea 0xea203fc6d90752 0x1fc0c6813b0156 0x61c09d407f8db2) (w 0x2a41f88151831a 0x1e6c33d407f80fe 0x12b41d98667091e 0x1fe079807f0cd6)) (q (w 0xa84054c4610995 0x1c6409d813d0026 0x199c1de86630706 0x19ec1ec83e107ba) (w 0x19d426784d10cfe 0x4c00482dc87df 0x95a3d1c3750f3f 0x304154825b84b6))) (q (q (w 0x1e9616f82e30492 0x1fe07983ef00fd 0x1e8a1f7c0c104ad 0x1df43bf47a386fe) (w 0x1e9e24887948eff 0xf043d4c48f0ccd 0x1e5403f87ab8b46 0x1eb615084c880ff)) (q (w 0xb9617282df0e61 0x1ebe03f84850ced 0x95a3d8c4e50aad 0x96a2b3c5670a16) (w 0x96e16f82e30182 0x132218fc31f0749 0x19ea0b1c10902c6 0x19d43d147b3899a)))))) (q (q (q (q (q (w 0x6343d6813c8f47 0x3cc3d183f50e32 0x3ce3d7867b0f2e 0x58a3cbc7af0f65) (w 0x19aa0b1c3a90156 0x12243338163076a 0x1e5c33f80f30b46 0xfd203fc07f0cee)) (q (w 0x11c1d440f38312 0x10ec3144163874a 0x1e5e0b1807e8c53 0x1c2a1d5c0450755) (w 0xc7424484870e22 0x99a18ec003085a 0x11740f14711857e 0x117426341e3884e))) (q (q (w 0x544077816e8f5b 0xee42d147af8016 0x24415087af0f67 0xf6c007813b027e) (w 0xf141d8866707ae 0x168a048c00b0cea 0x1e6209fc3b90bbe 0x4fc1f887b3031a)) (q (w 0x2c242867b0122 0x4fe1f980918cd6 0xf7c0a5845b001d 0x19d409f83c50276) (w 0x4ee04886630016 0x1e4209fc4cd0f41 0x4fc33f84c902ba 0x1fc04886630276)))) (q (q (q (w 0xecc33b40918f2e 0x19da09dc7a90122 0xea209fc0910f56 0x4ec335813f01ee) (w 0x924281407f80fe 0x19dc03f87948277 0x12343ca407f8122 0x4fe00787a28123)) (q (w 0x1e7a0a5c3d90f29 0x19d409f415d801e 0x1174237413f86ea 0x57633a815c8543) (w 0xeb21f9c0650b05 0xf841f843ad81ee 0x1fc1e34503831a 0x177e1bf83ec8b07))) (q (q (w 0x5762c183cf02ba 0x160e0c687a50b89 0x19d62e282af04b5 0x160c1de87910cc5) (w 0x199c1e483c10b46 0x1e9c31d815d0296 0xdec1f6414b8c9e 0xf241ea867482bb)) (q (w 0x1214155867a8b07 0xe5c2a384e504ae 0x168c24486670176 0x52c33b82df05c6) (w 0x193c31d82490792 0xaa412d86668ceb 0x19d40c685c50912 0x9241e4814b0cee))))) (q (q (q (q (w 0xfd4245864f0c76 0x96e0a5867707da 0x18ec33382490b05 0x4fc2458489078e) (w 0x52c33b807f0c9e 0x52c33b87a104b6 0x4fe21d84b080ff 0x1fe12d837f00fd)) (q (w 0x10520a5c2ab04a9 0x10b418c877b0756 0xdce1b9847484b7 0xe921d5c05d0239) (w 0x1e2403f44158642 0x193e1c183388b07 0x19da33ac1cf03d5 0x1e1a048c091090e))) (q (q (w 0x634197467f81ea 0xf341d885c50cc6 0xb7c17183970792 0x1fc14484850cf6) (w 0x19bc1728628865f 0x6342e242e5882e 0xcbc05780c1023e 0x198a197c07f0512)) (q (w 0x18a60c6875d0762 0xb8c06083cd072d 0x18a42e242df85be 0x3d407582dd05be) (w 0xb942aa8481065e 0x1fc14484850cf6 0x18ec2c1866b0122 0x12c424486670916)))) (q (q (q (w 0x782048c07f0512 0x2443cd42dd8472 0x19dc1d987a885bf 0x19ac16f867b0122) (w 0xac09040918b06 0xfc3c64027804e 0xb8e168827c85bf 0x1a3c35683b10d3d)) (q (w 0x1df41ac830685cb 0xdd43c0432f8662 0x4c29b4555867a 0x160e34d800f0012) (w 0x171606380d30a6d 0x18a606280cd0a6d 0x9a415c80a50a29 0xc8a132c2650392))) (q (q (w 0xcc419c8369007e 0xac1cc83068c77 0x198e14386ec8733 0x3a337c3d3078d) (w 0x52a34dc37106f6 0x18620a5c1950332 0xbbc1ff478189a2 0x1e560cd81950f0f)) (q (w 0x1274310821b0c15 0x64405044998932 0x126c3094797870e 0x126e0cb83090632) (w 0x186426884910c39 0x133431047998916 0xdce23083728f37 0x1e7e3cc814b0bed)))))))) (q (q (q (q (q (q (q (w 0x181c26884890c31 0x1e8e1c187188f43 0x18823d2c2690bf5 0x65c2a4872d0ee6) (w 0x1e522a4c7990bee 0x183c30987690e2a 0x10e421984270c06 0x1e7a38ac417032e)) (q (w 0x15262a485190e1a 0xa243d087150961 0x15242fd84d10c32 0x15241da85988a93) (w 0xecc30c45498f42 0x1c562a4861d090a 0x1c543d0c48f0c0d 0x1d022a4c5490c3a))) (q (q (w 0x13942af4715815e 0x954286863c8e83 0x12740f186188a1b 0x129c30984a30c42) (w 0x98c2fd44a38a92 0x132406f826f056e 0x182c0cb83a90962 0x52c28586d50946)) (q (w 0x121430e87990bee 0x1e543d8879e8297 0x181c20b84390c06 0x1874243860f0912) (w 0x18743cd814b090a 0x140c2dd414b890a 0x6540cc82590182 0x1e642fb848f0c0e)))) (q (q (q (w 0x186421087948a93 0x3e43d244218296 0x65c37b849901be 0x1864251860b0332) (w 0x126c3b841978296 0x65c309841907fe 0x182c0cd81950706 0x180c0a586190946)) (q (w 0x1b54382840d0842 0x183c2a4850b0a22 0x65e2478607091a 0x1e820cdc0ed0ded) (w 0x52c30c84198782 0x14320cbc1970b32 0x16ec2c082a90472 0x1e442f9818d0322))) (q (q (w 0x17dc0ca8199087a 0x6560cb84170f32 0x65e0c8838707e9 0x186424783bd0c0d) (w 0x6560ca86030296 0x18640ca84190b31 0x1e020cac61d0296 0x168a0a5c1950296)) (q (w 0xd5c1cc40918122 0x66606b85c4832b 0x8321ccc4ab0b79 0xd1c2aa420d82ea) (w 0x1ce05f8072868f 0x1c2a05fc41d0de9 0x1cc2015c3350056 0xd428a433587f2))))) (q (q (q (q (w 0x95410c8299014a 0x1cb413481db04b2 0x92428084e709ca 0x8660a581c50952) (w 0x8640ed820504a9 0x71412484e709ca 0x87c26c81da840b 0x714254841d042e)) (q (w 0x2940004217817e 0xffc134801f006a 0x1c342a886d504b2 0x1fc12484fb09f2) (w 0x69425483f904c2 0x7e0a581c5083a 0x1394102801904b1 0xd6130807f0492))) (q (q (w 0xbdc259838d0905 0xc9c1a6844f0002 0xffc1fe85ff0036 0x76c01980350aae) (w 0x14842b0801f03ba 0x98403f850703e2 0x71420e840906c6 0x92410b83f90952)) (q (w 0x52c05f8443034a 0x12dc1c88482803f 0xbdc2b78482814b 0x147c2208509096a) (w 0x18120f8c14b069a 0x29424184d30716 0x82400f81f1096e 0xffc1fe8327069a)))) (q (q (q (w 0x98403f80350aae 0x76c05f844306c6 0x107420481dd0066 0x52c1fc84a9038a) (w 0x71c02781dc8067 0x9643d883fe809f 0x127425386ba814b 0xfe41858404838f)) (q (w 0x16c0e681ea83e3 0x2c00180dc840b 0x1da43a582688017 0x34c3c540dd8956) (w 0x127424f86568413 0x197425586aa842f 0xdfc3ac4217842e 0x11402483a68433))) (q (q (w 0xa6607e83a8843f 0x22185c3190749 0x21a193c38106ee 0x52c3a340878296) (w 0xd8e0a5875e869b 0x134a0e0c14b0381 0x52c26e43818296 0xe360a584d68717)) (q (w 0x1412000c14b0001 0x52c29d43918296 0x52e0a58264874f 0x99635181a50c61) (w 0x60d6800109ed 0xea20d6c38b0675 0x69412c433b81fe 0xf0c1df869c8717)))))) (q (q (q (q (q (w 0x108605a85ca8833 0xa043b244418176 0x95c00e8000889f 0x6dc200400184aa) (w 0x20610a8080803b 0x1a4a0dbc2a907dd 0xfbe2fa8685077a 0x92425580e504cd)) (q (w 0x10060d281e081cb 0x120e09180a70249 0x49224cc1c50e59 0x1143a8449b81aa) (w 0x12762678766808b 0x127e26684850d8d 0x1312251c0f10dc5 0x6cc0f54447888e))) (q (q (w 0x127c36144b380c6 0x111e22386cb093a 0x1276125824d0381 0xcd224fc1630829) (w 0x1bc412a44b785de 0x135e0d2825489a7 0x1022269c1a509a5 0x8dc0f041c18382)) (q (w 0xbd41ff42378346 0x70c1c64409834e 0x9fc13c41c38722 0x137603685c689b3) (w 0x6941fc803503b9 0x13de0dd81e8806b 0x7521c6c0c30719 0xb440b780430452)))) (q (q (q (w 0x16e2114c18505c6 0x14162e185d705c6 0x141e0d282a904b9 0x16d2284c4cf0bad) (w 0xcc2286c59f0922 0x178a28ac4290706 0x9ea28fc6530e3a 0x46419945218502)) (q (w 0x6600c86728667 0x75209bc18f026d 0x67c13b40438086 0x7fe22381fe8a77) (w 0x1ce2158c4470561 0x111c3894549888e 0xb2e22382ca8aab 0x7b2296c4470a59))) (q (q (w 0x111c00441ed888e 0x3e223800e8013 0x19f2009c4470025 0x111c3544561888e) (w 0x1606223869a8adf 0x15aa193c447064d 0x4c29e44478012 0xdc42c080090b33)) (q (w 0xdc4332458186f6 0xb4c165437186f6 0x10f432742d38992 0x6541f6437b80da) (w 0x168e21e83830c9e 0x111e009800f088d 0x16ee00480130a61 0x16622dec3f907f9))))) (q (q (q (q (w 0x15f22ccc009001e 0x3042cf45c582fe 0x1e3a2f9c0b70b2a 0xac438345f5887a) (w 0x14822fbc2cf0aaa 0x13222fdc0f5039a 0x1b409045ff84e6 0xb3416381fe8c07)) (q (w 0xe661248398858f 0xc8c302c3690989 0x12420783228c0f 0xe0c21e84748c17) (w 0xa9c0d482548c1f 0x16ee00785ba8c27 0x7fa30cc06d0dc5 0x47a238c2c708e2))) (q (q (w 0x17e230ec0f1030e 0x3ec33c45f98ede 0x83c2aa40fb8202 0x14b2310c27703ce) (w 0x1dc277463d8b4a 0x18f21e5c3cb05e6 0x13be30d81af0366 0x29c00180f501b5)) (q (w 0x3a4077867881b7 0x19ce1ea85788c7b 0x19f621e823d03dd 0x18f234dc0cb0e55) (w 0x1a342d981870ac6 0x158e086868d0c32 0xc8c1ac840f08dd 0xd1c183804703d6)))) (q (q (q (w 0xdec26e8383087a 0x12e403686030216 0x10f4384440f87f6 0x34c33c806d09ba) (w 0x1334367840f018e 0x1a342b1839d0726 0x103e1da85b30762 0x11c19183590541)) (q (w 0xe0c21e8347060e 0x12e4301837b09ba 0x1b42d1404787f6 0x1bac1ee83068543) (w 0xac412f456386f6 0xf7c00945a3819e 0x814303460387aa 0x10f426e81ed09de))) (q (q (w 0x9fc03684cd0d9e 0x19742d9868d0dbe 0xe741da83b10916 0x136c35d41ed8766) (w 0x103c0d98046840b 0xe741c986b30542 0xec434683b50b66 0x98426686cf092a)) (q (w 0x9a023c3b303da 0xe541b1410b8216 0x11c1d986e083db 0xa861da85b2808f) (w 0xf7c33943958766 0x11c2a08394881f 0x11e24583b303b2 0x192437683b10c7d))))))) (q (q (q (q (q (q (w 0xd521cac0470766 0xecc2a0839d0726 0x11e023839503b2 0xe561e983dd088d) (w 0x14fa096c12d0cf1 0xba2074c0ef01d2 0x8840eb40ef8e9a 0x13be26686cc89bb)) (q (w 0x1a321b9c3730645 0xdd42bc46198f22 0x19ce1bf83f68c7b 0x4fa1bec37d08ed) (w 0x133433046a98522 0x1b1e15b82da8d87 0x196a365c70d036d 0x1bb236fc4a70956))) (q (q (w 0xf342ca46e38522 0x1bb60f186608b2b 0x6b618983110359 0xc4e26681e30b6d) (w 0x146237ac1850f21 0xf742bc46cb8d96 0xf4c2bc470787a6 0x1a343a983f108b6)) (q (w 0x1c26124871088b7 0x116a218c4310ce9 0x1aca22dc5b3030e 0x3042eb4675891a) (w 0x139c38280328e17 0x6941fe85570a9e 0x18fa388c24907f2 0x17433c47138df6)))) (q (q (q (w 0x157420480328e5b 0x146428d855109fe 0x1cc612481a507f2 0x1de0a3807706c5) (w 0x12621b1c0650e59 0x10742de472d8e62 0x1ce633887068b7b 0x92e126824b0381)) (q (w 0x1d1e14480f10245 0x19402e872b0a7d 0xfda02ec181023a 0x9240db4181831a) (w 0x14ae29586c68e57 0x202014c0290105 0x344314408186be 0xcd620e83348107))) (q (q (w 0x1c22259c28b0965 0x129c0f84629894a 0x12de21284b683e3 0x17da24cc4a90931) (w 0xb840d645f784fe 0xb8620e8710835b 0x52a019c1a50065 0x106c0f8414b8952)) (q (w 0x106e20e873083e3 0x11ba363c2910961 0x16f417584490c76 0x1c1427f80328e13) (w 0x1c4602587848067 0x11c6163876108e1 0x8e4398c1970b1d 0xb0c35981a50a1e))))) (q (q (q (q (w 0x17b41548175091a 0x16cc281845b0ba6 0xec41da86490c66 0x140e24884850d9e) (w 0xcd239cc73907e1 0x1074372831103da 0x19dc36086bb038e 0x138c263845908ba)) (q (w 0xadc1608705081a 0x143c28585110a26 0xaa411c83cb04ba 0x6340c885d30b1e) (w 0x16cc1c4873902e2 0xed4281845b0bda 0x121431981a50762 0x124424286490cea))) (q (q (w 0x12141d8861883db 0xfb425f82a28797 0x9cc0ff834502a2 0x10c40f5867d0646) (w 0xb40028003004e 0xe0c1bd85630e42 0x1c3c036843d0b8e 0x174c15485710cba)) (q (w 0x116c2f683cb031a 0x7b430d8393073a 0xed42d983b10d1a 0x19d41fd84850c92) (w 0x170a0a8c491090a 0x30431f41ed8182 0x1c2c32642a38b92 0xf2e06085ce86f7)))) (q (q (q (w 0x63434683e10df9 0x2ec2e983b10b66 0x12140a886490182 0x10c61d981518922) (w 0x178222dc4cf0c99 0x63400544bf8026 0x158e24485368a07 0x44003800d0c36)) (q (w 0x19d624486828c33 0x26a33ec19f04f5 0x26e0988161064e 0x160a0b0c08f02dd) (w 0x7fa193c3d307ba 0x61404d42238446 0xe1419c409b80f2 0x1c2e1dd876c8dfb))) (q (q (w 0x972387c24901c1 0x135a38ac47f0e2a 0x134c36b47218492 0x7cc0fb82d489a7) (w 0x139400c838a8e73 0xb842de855709ce 0x714124841d034a 0xb8627284d68033)) (q (w 0x139424c82d909ad 0x185216cc2490a02 0x1d2c05f450183c6 0x1ec412e461584c6) (w 0x1d460e287688e9b 0xffa014c0290139 0x69e21281a705e2 0xbc61dd83b70b4d)))))) (q (q (q (q (q (w 0x1d42072c73f01c9 0x157a16cc2d90abe 0xfbc34e42e185c2 0xeee218848f073a) (w 0xeea1ffc24909a5 0x71401a43bb890a 0xaf41ff403589ce 0x19c419386ea87ff)) (q (w 0x123c26786a10776 0xeee21884f10862 0xb72269c4850d39 0x11242de42dd80aa) (w 0x8fe11f81fe8abf 0x1ae228fc51f0c7d 0xaea221c44303e2 0x7c43b484e9043a))) (q (q (w 0xfc19841f18886 0x83432e403f8672 0x8ec04c81e6843b 0x1c03c81b30b46) (w 0x26614580690316 0x62e258826f0991 0xe940b186fb0815 0x70a11dc4b1098a)) (q (w 0x1240e941bf837e 0x4e20e1c4130822 0x56c055829f0292 0x19bc0ad83a883a7) (w 0xfc427884310d56 0xfba137c48507a6 0xf1c0ad83a90706 0xfc41f6826f091e)))) (q (q (q (w 0xf4c375415b87a6 0xa8c37f863e84df 0x6841de86010a2e 0x70c209802f03b2) (w 0x20423684670692 0x13040fe81fb0922 0x3e408981150272 0x58c06f80ab03a6)) (q (w 0x56c337849f0752 0x6442468301031a 0xf4c1a283ed07e2 0xfbc13783930682) (w 0x7fa017c26f0726 0xc8420981d1033e 0xea41d281630212 0x1304229846d08ce))) (q (q (w 0xd1433781350292 0x4cc0ad83ed07e2 0x64c1f7808187a6 0x9bc1c9815b07e2) (w 0xf4c1f68387005e 0xf041de85a6805f 0xfc41c381928227 0x2040ad83d307da)) (q (w 0x4ce24286aa8103 0xe0c01784310102 0x18a2040c3d307da 0x1b3c32e82490d96) (w 0x45c2a987030ba6 0x136c1d480df01f2 0x6341378133093e 0xd14218802f0102))))) (q (q (q (q (w 0x13c2017c3d307e2 0x123c26d86a1099e 0x2060178345093e 0xbc24783bb0d25) (w 0xf4c1f683830102 0x5fc0bb857e805f 0x1aac0a884f08103 0xf0420c868c8267)) (q (w 0x10c42c141358726 0x90c051413988be 0x52614485528147 0x1d8c0f082b70e4d) (w 0x1a842438695034a 0x16240bc8239099a 0x12c02f8683083e 0x1c94092875d0c5e))) (q (q (w 0x17940a486970c12 0x20c075853701e2 0x1a7c15580f50b96 0x122c3208289090a) (w 0x782041c5cb031a 0x54611c80550e4e 0x64402f807b0145 0x15540a88589070e)) (q (w 0x1cec0d28763056e 0x4fc258862f082e 0x3ac07a85370c12 0x5d424586410552) (w 0x1a5407885e50106 0x1a7a041c289090e 0x133434f40a3890a 0x20e04186a1090a)))) (q (q (q (w 0x75433f85030089 0x1aa413c827b044e 0x524041815b8512 0x92407240838916) (w 0x526266861e81cb 0x1b6416a419f890a 0x70e0fe81f9098e 0x1d5c0e141d18512)) (q (w 0x67c31141c383a2 0x187a0cfc4590386 0xb8405f41c3890a 0xaac2b284870a66) (w 0x15ac2a6825b0492 0xa4414782890a62 0x187c00680070022 0x67e0cf86fb090a))) (q (q (w 0x135c30487b10f0d 0x12241fc841d034a 0x121c28085310a66 0x340038011027e) (w 0x1534124861f0556 0x1214245856b0eae 0x1c008819f0a6a 0x121c308419f801a)) (q (w 0x146438684d703a3 0xaac36c85e10e7a 0x71425484850c3e 0x15ac2a682490a02) (w 0xa4414782890a62 0x340038011033e 0x67c2668622833f 0xec4304419f8386))))))))) (q (q (q (q (q (q (q (q (w 0x3437d84890a6a 0x7a0e1c011000e 0xaac22687290e82 0x10c4396861f0572) (w 0x6420e81a5094e 0x44003800d0ad6 0xa24298854d0ac6 0x67c30681c30522)) (q (w 0x44003800d0916 0x186421881488387 0x18340e185010c46 0x186c0e8861b033e) (w 0x133c31141498b36 0xeec268861e833f 0x123c30f41c38292 0x1e242a541d189a2))) (q (q (w 0x74e0068011000e 0x4426784c90a7d 0xfc20fdc00d000e 0x134430f818707ba) (w 0x74c0fe81f905aa 0x7ec2cd81490386 0x19c41a541c38292 0x134429f861f005e)) (q (w 0x340038011099e 0x2ce059838c83a7 0x5260a481c303a5 0x14420e1c3650641) (w 0xce124850b0066 0xfc20e9c3db0735 0xf441f841fb86a6 0x7fe08282e283fb)))) (q (q (q (w 0x89e1eb83d10695 0x1b3212dc42d0ef5 0x34c2a5426f8776 0x3d42a5429f818e) (w 0x15c2a542bb81d6 0xc5c3bf405780be 0x122435042e1885a 0x9ae0e2826a85c7)) (q (w 0x3f607e81030a7d 0x19ca081c3f90149 0x2ac0a7430187ae 0xf140a040a7814e) (w 0x40e0d281028157 0x74a0a0c3190a29 0xf6c1fb40d181a2 0xc5e257823a83a7))) (q (q (w 0xc5c1a0c18b0751 0xd2e22a837c862f 0x221c6c4d10c95 0x111a18ac561062a) (w 0xfd41f8837507a2 0x190a1f7c1870602 0xfbc32086d90762 0x19321f7c3830c7e)) (q (w 0xfbc38c4411899a 0x104e1dd864a87df 0x10b636e81e30821 0x1d4402586ef0c7d) (w 0x146c27f855d03be 0x71432186070b82 0x1e42221c647083a 0xe941d48321022e))))) (q (q (q (q (w 0x8c6118809488a7 0xe1c02f879708ea 0x110c11982390b0a 0xfbc1a385dd08a6) (w 0x43425885410c72 0xc2438645095a 0x1b7420884b9085a 0x102c1d28642885b)) (q (w 0x122432084c50762 0x110e31f842d0006 0x1932229c4cd0db9 0x10b421c84530886) (w 0x110e08b83a8885b 0xea40b180ed0ad5 0x1224320442d885a 0x1c4c21686430762))) (q (q (w 0x11640e28614885b 0x191426d84c50c8e 0xaf43548625090e 0x18e41f785dd01ce) (w 0x104a1f7c10d085a 0xfbe1f7864d099a 0xc82209c4430f21 0xe9426d8163068e)) (q (w 0x19342098321895e 0x190c36e84b9099a 0xfbe243842d07de 0x10b61ba837f088d) (w 0x12e422ac4870641 0x119e36e84110dba 0x93c0df446d864a 0x8c61b68230849f)))) (q (q (q (w 0xd4419684930605 0x131422d43038736 0xcb61c6839506ce 0xd4619684530c91) (w 0xd521b3c3eb0f21 0xcb432483ef07a2 0xe921aac42d073a 0x78c0e1436586ca)) (q (w 0xd9c31f41c3864a 0x190c0b183a50386 0x19241a8864d06aa 0x10b41f641c3865a) (w 0xfc2196c395005e 0x2520e1c3f50386 0x1224324422d845a 0xbc2ef858286a3))) (q (q (w 0x1a7c3508671064e 0x16d2193c4d1099e 0x14da1aac6350522 0x88a1b3c0f501d6) (w 0x7c2107c29d041e 0x6c17b41f18806 0xa7626686908447 0x1aac17883c30d09)) (q (w 0x10c435542f18e16 0xf5c2dd42f78d3a 0xf04304436d87a2 0x1d1a1c6c14903a2) (w 0xf5c2bc4395830e 0x4bc0b6439b87a2 0xaee07c82ba825f 0x582178c10d05e1)))))) (q (q (q (q (q (w 0xf5c0ae41618312 0x6260c1847082bb 0x40a170c33d05c1 0x12a43964103883a) (w 0xd620e80348787 0x16d203bc17300ed 0x16dc218842d899a 0x16d405d864a88b7)) (q (w 0x12be26785b688e3 0x108e35a84230c69 0xad2274c71f0a91 0x1e342a642b583e6) (w 0xf543ce450185d2 0xa242a9815a8a07 0x7ee0fd83f482b7 0x24a28ac3870ed5))) (q (q (w 0x24e2c083850e36 0xe1634f83b10d1d 0xe14049800b0755 0x1a7a049c253030e) (w 0x180c08443858912 0x1e441c1818507da 0x15d41d481630ca2 0x18a428c870d0da6)) (q (w 0x12241d4869f01be 0x1b4a1d5c10d04c2 0x1464301870d0aea 0x57c1f682670212) (w 0x1af43c883830952 0x1a7c18c82b701be 0x13241d481630ca2 0xeac3688489074a)))) (q (q (q (w 0xeae124810d04c2 0xe1428bc3bf0d1d 0x49c10381be8a63 0x514373850f04c6) (w 0x5d414b86d509c6 0xb5428585130aea 0x1b141aa81b7034a 0x17bc12482610cf6)) (q (w 0x6fe15b85d50182 0x6fc258832b0815 0xd2411786b5002e 0x3b426284c9090e) (w 0xea41d2816301be 0xd942cc86d90a06 0xfc41fa83c906a6 0x16d4244869f0c3e))) (q (q (w 0x8e43548634837f 0x6dc386852505b6 0x16442ba82bd036f 0x61c0c885d50bde) (w 0x1a7c0df8171031a 0x6fe12485b50912 0x8ea103c3ab0a61 0x6fc32f822f8512)) (q (w 0x1b720dfc5b50dba 0xc5c0df865f040e 0x1b741d58516837f 0x6dc2c842078cbe) (w 0x1b740c882490aea 0x1b4415f82070b6a 0xfd40b885d5037e 0xc6435e41b78cbe))))) (q (q (q (q (w 0x1aa41df85b4840f 0x8ee244869f0d1e 0xd5414383ab0cbd 0x10ec36e84b10c6a) (w 0xed434f42978c6a 0x16d215fc6ad0912 0x8ec14b82bf0d8e 0x1ab211dc6350876)) (q (w 0x12241724297876a 0xb562128400857f 0x1a3a172c3b10709 0x24c1d885030b02) (w 0x1c6436e84890d3e 0x13fc30b82768127 0x143c288865f056e 0x8e42ba8507041a))) (q (q (w 0x6442ea85910182 0xfd2195c171031a 0xd5626284b108d2 0xd540c3832b0bdd) (w 0x12c426a86b5082e 0x1ab436e823b090e 0x1e44347432b837e 0x1ab419581170762)) (q (w 0x1a7a1aac385037e 0x1af2195c4890656 0x121c35a841b03c6 0xcac144865f0732) (w 0x6fc35686dd0476 0x17ba195c4890d3e 0x1ab41aa832b0126 0x1b6415f4093837e)))) (q (q (q (w 0x109c35e432b8706 0x61c19583f486ab 0xafe37d82be8657 0xd521b2c47d0e9d) (w 0x1ad432f82c50786 0x76436e848707d2 0x17bc04986d10476 0x105c244869f0656)) (q (w 0x96a15fc2bf0962 0x1ad420d86bd063a 0xc2432f81d9090e 0x55c25283890746) (w 0x137c172868f0eee 0x192c35686d70a3a 0x1b44162823b051e 0x197c19585ef0126))) (q (q (w 0x55e1c282bf0512 0xafc144818d036d 0xfd4244869f02ae 0xafc22183f0836f) (w 0x1b2c133425b82ae 0xea43ad80df0baa 0xdd42cc42e58492 0x96c1a983eb05ca)) (q (w 0x55c244869f036e 0x197c32584a5058a 0x17bc15f8289051e 0x24e04986d10656) (w 0x1dfa03ac0750415 0xa5a0abc33106ae 0x24c2da86dd0756 0x1a7c28b84890d3e))))))) (q (q (q (q (q (q (w 0x6de04985b50912 0xe1404985170b69 0x16d408282968417 0x197c244869f0126) (w 0xea414b425b836e 0x16d4244869f04b6 0x1e44105425b8126 0xcbc2de8206857f)) (q (w 0xb6c119878f0892 0x1ab40df86d10586 0x1c342068525076a 0x17542ba85070a22) (w 0x122c238864b0706 0x121c35a84890d3e 0x17bc0bb823b09aa 0x16d4105843904b6))) (q (q (w 0x63c15f42078126 0x10241254207840e 0x1c342a887050716 0x12840f084fb09f2) (w 0xc6435e83f9083a 0x92e33d86c50612 0x92c3a4877d0a79 0x1b44161850f054e)) (q (w 0x192c1c181bf0d02 0x122434f848b08e2 0x5dc26a84870d6a 0x16d4029825b0bde) (w 0x81c2c882390126 0x10e40db865f0476 0x122434f82970416 0xf1a049c0930b6a)))) (q (q (q (w 0xd3a098c13107aa 0x79c107846b098e 0x6cc12f861f0966 0x10ac0f741b781a6) (w 0x1b5429182db0466 0xa9415a826303ae 0x6cc0db825f037a 0x197c15e80d30006)) (q (w 0xdbc10d868e836f 0x98c0e286bd077a 0xa9416d85230daa 0x6fe31a82bd04be) (w 0x71405f855903b5 0x136c26286bd08b2 0x1ad421184cf0da2 0x8e40df81a10372))) (q (q (w 0x3e432f81b70c6a 0x5c406f83b30d5a 0x61c2f781910b22 0x2fe0698125031a) (w 0x6de04983b30d99 0x1bea0dcc2f50065 0x3b429e41bf8512 0x31c07741db81ee)) (q (w 0x45405f40ef81a6 0x122c36640bf83b6 0x81e07683a883b7 0x1e44105c3bd0d1d) (w 0x83e0ed84970d3e 0x1a7c0db80bf0d59 0x45c0ed820f092e 0x6dc35683a9041e))))) (q (q (q (q (w 0x190205fc4970d3e 0xd7c22241db86a2 0x11b42a9420f842a 0x12b41da81da842b) (w 0x17d20edc3ef0b3e 0x90c11f423b83ca 0x92e229864c847f 0x193212dc3690a91)) (q (w 0xf5422384530ce2 0xd441f1429787da 0x1b7425c84ad068a 0x1052153c29707da) (w 0x190c0b1863f042a 0x62c208416383b6 0x58c37d84390526 0x17d20c5c3ef0dba))) (q (q (w 0x1ce40c98445048a 0x1934264832102be 0x4fc2438287099a 0xa5c1d482a70316) (w 0xfbc36e84b90386 0x193a0c5c1db0c86 0x70e1ab835d0476 0x4fc21d818b07da)) (q (w 0x76c321813f08ce 0x62c19e8162842b 0xa4c18b824a8317 0xfbc10a818b0df6) (w 0x58a0c5c1db0c86 0x58e0c5838306ea 0x62e1a281e30829 0xcb20edc07d08f1)))) (q (q (q (w 0x133c325864d0ce2 0x58e0b1864909a2 0x92415486e904ad 0xf7422f42158182) (w 0x12440b1423b87a6 0xfb41bf845e8497 0x1abc338823b005e 0x8ee26886ad099e)) (q (w 0x60c0b6814d0f05 0x944127414d811a 0x1ab40db869e82db 0xe2c0dc81028307) (w 0xd7422241038492 0x10a418c877c8373 0x16d41e0869e849f 0x58c05b842084a3))) (q (q (w 0x17341d985ca816f 0xa5e21a878e84af 0x1302153c4cd0d41 0x94c14942b587c2) (w 0xb162458162857f 0x1c52172c4850125 0x53a18bc1a50e1a 0x133404940ab8156)) (q (w 0x61410c80088633 0xf5400441858262 0xd94397421987be 0x56412e840d0a26) (w 0xf340d282af0182 0xc7626682e482b3 0xefc2db43218dda 0x1aba196c6910657)))))) (q (q (q (q (q (w 0xefc01b834f876a 0x100c14482710b6e 0x154c24481e30d42 0x16da01bc31d0642) (w 0xd4e3578351876a 0x1a821aac4cd0659 0x12240f1831d069e 0x1bdc1aa82a6869f)) (q (w 0xd3c1a084850126 0x122c244803702b6 0xc4c049434f884e 0xdc0ad834f090a) (w 0xde190848b0912 0x6061bf83df0301 0x1abc21786c706a1 0xc8612487348627))) (q (q (w 0x1e8c2f8434f806e 0xd3c28586d50732 0x58c3578431036e 0xd3e1a980370916) (w 0x1a421a8c4870d6d 0x1abc1a783558762 0x18dc26b8350869f 0x6121afc0370492)) (q (w 0x1741b880e905c2 0xe642f884870262 0xaac1af850b0daa 0xd5401b81630d5e) (w 0xd4c1a780af06f6 0x10c40db83130916 0x199201bc3930d5e 0x63418f875b0302)))) (q (q (q (w 0xcb40ac85d7006e 0x14e41a8869105de 0x18dc354832a80bb 0xc2c162869100ba) (w 0x78c26682e3006e 0x5b4131403785ca 0x176130807f04ce 0x1fe10c860305d1)) (q (w 0xca4303804903d1 0x183c3c7863b065e 0x95416d81a10466 0x146436a870d0a46) (w 0x9240bb8399057a 0x392074c383073a 0x1bd426480b7056e 0x24c15580e90bca))) (q (q (w 0xdc3418487090a 0xed424581630912 0xea4175863a81d3 0x1ce423d815f072e) (w 0x1e3c22481b9097a 0xf2415b82db0466 0xfb426484c502e2 0x12e414380370f22)) (q (w 0x121c24581630556 0x115434241318706 0x120429285770262 0x1b4c289870d09ca) (w 0x2ec07484b90556 0x1e4a098c48b02c6 0x2dc15b80df09c2 0xd1c03f84c90752))))) (q (q (q (q (w 0x121c1d2831b0dd6 0x1a4c34186090952 0x24c09882ab0d2e 0xdc12480e9090a) (w 0x2de24581630912 0x14035824509ed 0x42422b81930e72 0x1bac264807f02be)) (q (w 0xe943c8831b0752 0xc1c001860680ff 0xfb431d81570386 0xd1c03f8383098a) (w 0x17f403fc487090a 0x1b1c01b80b70ca6 0x2de143848b0912 0x2dc0a4807f0b4d))) (q (q (w 0x12243638037050e 0x24a03fc13f0916 0x181424f40b7891e 0x10ec03f40e9874a) (w 0x426146816280ff 0x1e3a098c6630cc1 0x1b6c11281f3088a 0x57e1c1877f0a92)) (q (w 0x96a0b6c3b50d05 0xe9424f833d06ea 0x5b4342843b090a 0xf8a0c0c3fb006e) (w 0xcf41f683f5031a 0x1aa42d34185868a 0x121c34341818302 0xa720c0c18103c7)))) (q (q (q (w 0x2de0c080b700fe 0x1fc18e86e30b6d 0x8961da8181816e 0x95605b843f0c9d) (w 0x121c37581c302bd 0x10fc01b813f090a 0x70e11286ae827f 0x4fe03f813f016d)) (q (w 0xf441ec825b0cc9 0x10fc1c185c70dd6 0x95409f82f905f6 0x38209fc07f016e) (w 0x9242f8811109d6 0x58c06f80fd0176 0x1afc254848b0752 0x19c02581c3006e))) (q (q (w 0x4fc035859302fe 0xb8c03f80b70302 0x2dc03f813100fe 0x171203fc4850632) (w 0x84400e40b782f6 0x3f611f809e803b 0x292098c03701d1 0xfc2052c2f50356)) (q (w 0x4fe1fa837506da 0x1be050809f00dd 0x18c204fc49702c5 0x3a431780a18762) (w 0xdc37d84890c5a 0x62c0fd85ba8303 0xec431880f70eaa 0x45c09f862f0c5a)))))))) (q (q (q (q (q (q (q (w 0x60408b87910302 0xd041da863081ef 0x10e4245862f0526 0x4fe2ce86fb0912) (w 0x4fc31681310141 0x286266862f0c6e 0x18d20c5c4890c5d 0x62c1c984850142)) (q (w 0x4fc1dc862c8143 0xeec31a84cd0c6e 0x1e4209fc59d0c62 0x3042df818b831a) (w 0x18b43d185db0ae2 0xaac244862f0762 0x60414485410c4e 0x133431b84ad027e))) (q (q (w 0x4fe31883bb0c6a 0x133431b80f70751 0x2860b4813f0142 0x16ec07bc37f0e2d) (w 0x18d431b802f0ce2 0x28431984d1099e 0x33e06781628143 0x58a09fc345093d)) (q (w 0x6bc0b141698566 0x6ae14781628303 0x58a0d7c1b502c5 0x35c0b141b58506) (w 0x70e12f816281af 0x58a06cc0d902c5 0x31c0b140cb8196 0x34e0698162818f)))) (q (q (q (w 0x58a112c49502c5 0x6cc0b1423f8516 0x95613f81628367 0xa5212dc28102c5) (w 0x94c0dd425f84a6 0x99e37081628377 0x58a13fc2b102c5 0x1c740b14025804a)) (q (w 0x6660cc81628503 0x2a104c20902c5 0x113c0b1400b84a6 0xa2e26c81628507) (w 0x17ca146c52102c5 0x1a6c0b1428f84a6 0xa562fb81628527 0xa8a14ec5a302c5))) (q (q (w 0x2640b142a384a6 0xac62fd81628133 0x58a0adc25302b5 0x3bc0b140bf817e) (w 0x58e14f816281df 0xea0b3c1670459 0x2425f400b8016 0xf1409e422d801e)) (q (w 0x30415782c8827b 0x524280856884a7 0xabe247853c853f 0xf5c1e886510025) (w 0x133435e42b38dd6 0x67c30d42c98d7e 0xb8617483a4833f 0x194400782270012))))) (q (q (q (q (w 0x1bac1e883d70566 0xf4c1ee8314844f 0x34c11f81c28567 0xeec268869e8387) (w 0x6de21881b685f3 0x55212bc2570ba5 0xe1c03740ab8156 0xaac0d5802480df)) (q (w 0xa940aa83e10d5a 0x860c680210046 0x56217dc4850d59 0x1224349815985de) (w 0x1ab437d82c50d0a 0x4940c685cd090a 0x1ab2177c6a90c62 0xaa415585cd056a))) (q (q (w 0x112439082a5854a 0x6ac32b80190066 0xdc35282ef0512 0xad63548631002e) (w 0xad615a84870d45 0xa2425b86fb0d09 0x40c2888657081a 0x1a4c24386a30a0e)) (q (w 0x33406a81630b9a 0x1aa431882b5015e 0x33600180370d4a 0xadc16187630d5d) (w 0x994155817902a2 0x187416286ad0bce 0x8c001860d090a 0x121c00280570b16)))) (q (q (q (w 0x18c40328685083e 0xdc35280cd00c6 0x184c0a582588047 0x19ac35382650492) (w 0xb1431881c50d46 0x13e4187870d0daa 0x8e40ef86f909f6 0x15c2c5804b002e)) (q (w 0x107c24386a3000a 0x195c0e280650d0a 0x33403186310046 0x1732002c0370d4a) (w 0xcc39480210552 0xa240d5865704ca 0x121c31886a3000a 0x1a9400b80cd00c6))) (q (q (w 0x6c19a4005806e 0xcc27f840d03ba 0x112415287210a22 0x5e20e81c50032) (w 0x195c15d848902b5 0x1a943188265002e 0x1aa43518005006e 0x121c35582c50d56)) (q (w 0x5e11d80058d56 0x6e03c80d902a9 0x4fa010c4cd036d 0xc541d24023806e) (w 0x44c09a85b280af 0x33611d86aa80cb 0x282089c0050b55 0x1d2c1ad413583de)))))) (q (q (q (q (q (w 0x546104858e8297 0x28202dc05b0141 0x96c296415583d6 0x224096415b81f2) (w 0x1a92096c16f02d6 0x9842548217006e 0x9dc0e5827e82d7 0x17b20f5c2550a76)) (q (w 0xb142d941ef858a 0x99628684d104b3 0x5a403e80a70155 0x3e409140a783ee) (w 0x172c02385cd0157 0x2ac2f342a584b6 0xa940ba85e5008e 0x7cc0c0809f053a))) (q (q (w 0x11e034825b02e2 0x5d4055c2090bc1 0x14b407582b102e2 0x52412d8281008e) (w 0xb1412b418184ca 0x1d0c3cb40998132 0xa760348343048a 0x60414e809f0131)) (q (w 0x56c296827701d6 0xa040a480470aaa 0x11e13282b104b6 0x3e413981eb04ad) (w 0x70c08d82c50c42 0x34c0d9809f00c6 0x178204cc25b02e2 0x47a0adc56d02f2)))) (q (q (q (w 0x2640ad80eb018e 0xac412d828102e2 0x5f40ba857e8133 0xa040a480470132) (w 0x1140ea404784ca 0x96c04cc283051a 0x3d407580aa82b7 0x5f40ba857f02b6)) (q (w 0x99412d828102e2 0xedc2f640ab808e 0x17843ae82c50a3e 0x3e407a80eb0bce) (w 0xa0413085b902b6 0x54433c415b84b6 0x161c068836682a3 0x34607580f5002a))) (q (q (w 0x344104809f0b11 0x8242a5418184b6 0x5440c083b30b16 0x3d407c825b058a) (w 0x56c0bc814901d6 0x9940b880470156 0x99412d80470132 0x234021404782e2)) (q (w 0x1414168816f0516 0x5c413080b70b72 0x11c0bd81770986 0xb3c11584ca8087) (w 0xdac1d7409983aa 0xddc1d985e703b6 0xf7c1ed822d0bca 0x15542f6813707aa))))) (q (q (q (q (w 0x26413d827d036a 0x8a42ec808102e2 0x26602381770086 0x3c1bb808b08f1) (w 0x4dc03e83d507be 0x132411485d90aaa 0x5c411480810132 0x22e021804702ee)) (q (w 0x7340d780cb0bc1 0x19f413d852d052a 0x22c12a828b0de6 0x10e02381770086) (w 0x17b41d9809f0bc9 0x862045c5e7058a 0x29c2aa81370152 0x3fc08385e101b2))) (q (q (w 0x19b404085d90116 0x5c402381770086 0x10c33685b88087 0x136c023817702f6) (w 0x540ba85e08087 0x179a023c0d3018e 0x15fa040c5e50766 0x16e42f0817d00be)) (q (w 0x5402f857c8117 0x3ac045817502f2 0x5c408f803b024a 0x36c022827a802b) (w 0x5c400a80d7008e 0xecc2c4401584b6 0x9ea01dc58b0b1e 0x96c00a80f1007a)))) (q (q (q (w 0x5e1d98016807b 0x5c36782f709dd 0x1a4c17c8700802f 0x46c1ca80d7002e) (w 0x10c0b886d9007a 0x5e00a80f104b6 0xb140b183b30af1 0xcfc1a1829f0692)) (q (w 0x98406980c70332 0x5c30e810d0292 0x187200ac25b002a 0x5e00a80cf04b6) (w 0x33c12d8171023d 0x5e40a8403d802a 0x342022c1710bda 0x202023c2bb0766))) (q (q (w 0x17c04f803b02f2 0x3ac1628045008e 0x96c01e80f901ea 0x540a1810d0292) (w 0x10c1b74017802e 0x5c092403d8496 0x96c0b88015019e 0x5e02184ae802b)) (q (w 0x53a022c4cf0be1 0x9603c80250136 0x11e04680790a29 0x11c07d86fb00dd) (w 0x23408081cb0442 0x92023c2cd04ee 0xb1407d402581b2 0x11c2fc827f004a))))))) (q (q (q (q (q (q (w 0xf40bb81ee804b 0x5c401e802504b2 0x5dc2d94025802a 0x5412c40478bda) (w 0xb142c7405f807a 0x94037c05f02fe 0xf40374025807a 0x2240ed818880df)) (q (w 0x19e203cc3870c36 0x9e416381af0526 0xb142f6861b00f2 0x94037805f02ee) (w 0x16ca012c171007a 0x142201ec5d302f6 0x94037c04302f6 0x1e600a8043095e))) (q (q (w 0x9403c82c50079 0x1bc01e4025802a 0x5c00a8025036a 0x5401281b5007a) (w 0x6240b4801a802f 0x1be0b0840f025a 0xde40b2840f02a5 0x9fc03e824303b6)) (q (w 0x1e61c382cd058e 0x1e400d80fb00dd 0xe1c0a6827e8037 0x3ec09780fc80df) (w 0xe1c2078161011e 0x163c03c806f0036 0x6d4021817106de 0x17c0bf8017004a)))) (q (q (q (w 0x6d4021819f0496 0x5dc0224017804a 0x6d400b804700be 0x560218015004a) (w 0x19e424783c10a6d 0x12241824017890a 0x133429f401b890e 0xc1c1ab83ec804b)) (q (w 0x1161c182270087 0x121c33c83c10291 0xb9c1138537008a 0x19e41c682e6808b) (w 0x74433c4047890e 0x11c18282e70036 0x122430d401b808a 0x152c1dd853d09a2))) (q (q (w 0xcda022c2e70036 0xc8c1fb8247012e 0xd5c1ac807f08ee 0xc941c18439067a) (w 0xdc0238305060e 0x11429b83b30c36 0x7e40fa801b0a96 0xf0433c401b85ce)) (q (w 0x52400b853c808b 0x11e21e80a0802f 0xcfc1a482e10271 0xabc29e80170686) (w 0x1be255816a80bf 0x5a020c04102cd 0x96c07740178022 0x1f606180a480f3))))) (q (q (q (q (w 0x14b203fc253036d 0x282040c2610e46 0x10ec05040898522 0x23612080a08117) (w 0x282047c1b10141 0x10ac0504097886e 0x26e14380a08133 0x282052c2450141)) (q (w 0x8f405040a783ca 0x1a603480a08157 0x282035c06b0141 0x18c050406d80da) (w 0x2de0d980a080c7 0x282065c2850141 0x73c05040cf84aa 0x19e03380a081a3))) (q (q (w 0x28206bc1cd0141 0x42405040d9847e 0x3be0f380a081b7 0x752050c1e90141) (w 0x76415f40f183b2 0x3f6268805e81f7 0x121c33c40ff8cf2 0x22c258410181fa)) (q (w 0x3f433c80898112 0x7c15c8498820f 0x142c22686d50e0a 0xaac29987210032) (w 0xa240d5854d090e 0x19e401b856500be 0x19e4258810701fa 0xb1433c401981fa)))) (q (q (q (w 0xec429b401f81fa 0x6421c85350912 0xca084c0fd0cf2 0x924390853700fa) (w 0x42400285010912 0x14cc1fc801f0556 0x41c00c84170866 0x19e401b81490aca)) (q (w 0x1602f810d01fa 0x17c21c83410049 0x142b480450a6a 0x2ec1df81030a9a) (w 0x14ca00cc0050ad2 0x14d200cc0190202 0x159400d83bf0282 0x6600285690032))) (q (q (w 0x7e00283c10ad1 0x1e3c0fa81b907d9 0x193c19880a705d2 0xefc29a86fb0706) (w 0x40400f86790116 0x17c25c801b0032 0x19e200cc0050ad2 0x642b1401b8912)) (q (w 0x6a00fc0ff0033 0x14da00dc05f09a2 0x7c2a5801b076a 0xb1400dc0050ad2) (w 0x55200fc0fd0cf2 0x18aa012c0cb00da 0x11c19b40458706 0x3d400f405f80da)))))) (q (q (q (q (q (w 0x7a053c4830246 0x48c08f82df018a 0x1c3a062c54301f2 0xd6a07ec50b0daa) (w 0x1b5438282690742 0x1c8428581c5094e 0x3fe20e83f90492 0x29a080c21f03ad)) (q (w 0x13740aa40a78936 0x35c13d4107826a 0x11340d483fc8213 0x1c00680168237) (w 0x48e04780a0802f 0x7a092c04706f9 0x26004800f0026 0x127a007c3dd07a6))) (q (q (w 0x19c426d800f0dd6 0x1a42007c3bb0476 0x1192009c4cf077a 0x11c092846f0156) (w 0x1a8437580128157 0xe92092c00f099e 0x12e400b81250566 0x8ec26786a10026)) (q (w 0x3e247800f0776 0x25c228808d08ed 0x134410583268027 0xdd40c24017801e) (w 0xfcc1d6801e824b 0xea408b8106825b 0xc6c327819d0f12 0xe0c023805f00da)))) (q (q (q (w 0x1e2432f412f840e 0x175406086b50206 0x134419386bd017e 0x4bc103812d031a) (w 0x5e00780170f22 0x94205fc0df0751 0x5e00b800f09a2 0x3c00b84d10305)) (q (w 0x5c11380e8802f 0x8ea09bc00f06de 0x13443478137076e 0x19c42cc4137801e) (w 0xdbc375815d07a2 0x5c007813709a2 0x3e007836f09b6 0x5e02d80630035))) (q (q (w 0x6e10882130269 0x2202dc0f70011 0x7ec004413787be 0x4e609f8125031a) (w 0x44003800d003d 0xe0c09783f4800f 0xf7c1ea8056801b 0x41a008c6eb000e)) (q (w 0x16a02bc1550092 0x4b202dc671005e 0xf5409b4107840e 0x4be2288296825b) (w 0x4de11384db01d1 0x1ada002c0d50009 0x35634886bf096e 0x5060d2874d0669))))) (q (q (q (w 0x5020a1c4870d29 0xa24062414985d6 0x8e3758022818b 0xf3c01185df0011) (w 0x123c27740238792 0x127a0a6c0230d3a 0x53e36783cf09b6 0x1a7411383c9029a)) (q (w 0xefc346414d8046 0x534008806482a3 0x5361e4879d0046 0x3dc01783cf0011) (w 0x89c266814e805f 0xbc36683cd0d3a 0xf24011814d0ba6 0x2426d813e8047))) (q (w 0xfb41e7838306fe 0x3de2ca85a88013 0x1552091c0670245 0x1c165413f800e) (w 0x53e00382d2829b 0x1e20a9c0070add 0x1c1594079800e 0x2b7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177306242105847302383458256748167174),(2,959350843269857414),(3,163),(4,17114562775),(5,64079857562056183929430069),(6,1035946125285335080),(7,121),(8,14430052509),(9,125908041441320),(10,12281348129),(11,689131016530862120),(12,9187446902900583858229),(13,8744801627218558124072),(14,8560320682279919001733),(15,9798992004),(16,8523538517),(17,14429388893),(18,70125113953016125653721128),(19,887310291930628229),(20,515042602433362833698198765704),(21,70126110207819738898407560),(23,2072796),(25,93393320049403090404974596),(26,1072164276793168497290850508841),(27,2040039),(28,128450951049373550557331463),(29,1117010369560313872),(30,1116978479696379937),(31,1044949476249731207),(32,113262516691087),(33,1026937277233275012),(34,1044962121573015688),(35,15638011944),(39,89464348038143194538647559),(43,574473698805677192465142054952),(45,2089213),(46,6287839163020111044943508718927876),(47,936859236700463144),(49,84121834528808),(50,136352864862293),(51,110510113595432),(52,84122371432488),(53,110510650499112),(54,110511187370024),(55,14362271799),(57,2048751176628746425861783922286597),(58,1052281676603528315020660416529),(59,386578382959305066761281567924922548912145),(60,896316941429547060),(62,31435797993682744155455493),(63,26297272802364132197392413),(64,1148519072331563158),(65,1121512867729973332),(67,389300641935207681905832873525591345864708),(68,16711360552),(69,16712015912),(70,11879686184),(71,95118829854760),(72,548888),(73,16913473660),(75,15638241320),(76,15638257704),(77,136901614297128),(79,1744948),(80,8560081975006121230376),(81,136903425753172),(82,11879456808),(83,7859141738347757772936),(84,17114456254),(85,628944875066769578662406201384),(89,14647097636781151133702),(91,90718635196456),(95,1761303),(98,75263565195209064509022358),(99,84122639949876),(101,101717107744808),(102,16644751446),(103,101717106917416),(104,127005875298344),(105,84122639835188),(106,7221166761961598888032859725406249),(107,100616522227752),(108,101715093651496),(109,136901613223976),(110,255046176679795867854066466838),(112,11437512780695877181465),(114,26296424243129542303227924),(116,140203169341640),(119,6789194543930004275240),(120,1035923583015108649),(121,13959946385),(123,7822122132365992763416),(125,833265996822650921),(126,11400619292548659404825),(127,31133566489225747199598633),(128,1035946124010438823),(129,31133566480215799031472148),(131,125908511432857),(132,828762946817548328),(133,64684800195310100008870021),(137,117655797940248),(141,107599010100150317097590829),(145,70125113921494776686878760),(146,138552693874841),(150,14832746653),(151,125907571703981),(152,140204444410056),(153,139104865665144),(154,8560118009300698333224),(155,17114521813),(156,76170813106386025940492441),(157,126035018231857714196570165),(158,995397782834741403),(159,140200551833772),(160,31133566403657354145243156),(161,136903425556564),(164,59543397100196222292271124),(165,93997819861729392307134505),(166,140199410892959),(167,17114169503),(168,1117002666804420633),(169,17114259628),(170,8560118003803140194344),(171,70126110248358183530209478),(172,37782658488106155097006109),(173,1139532216189657287),(175,628949710843934104760843075785),(182,954873078004383769),(193,138552828133500),(197,13490167961),(202,125359158239381),(203,1253521),(205,1040449724912705683),(206,108312969494662),(211,13134536697924534214661),(214,262474421489161483201370275844),(219,8322211925),(221,1026915284114505781),(223,136902688039065),(224,32702415023542671729326757736682564768141433520132),(227,136354877857879),(228,1396172513025081391),(233,117111948312733),(235,1035927981531652230),(241,136902620250184),(246,6715317451105015078933),(248,59485508650031222213458178638443257922),(254,14698586272),(255,1148536114761744543),(258,140204376522854),(259,14429659283),(262,3209981195945246973981),(263,138554371768461),(266,25691961310803129731907613),(267,136353804632183),(269,140203236450505),(270,614073270037951501975567982621),(273,11953868503918762827785),(274,1876020),(275,14430150857),(279,1148554808607039641),(280,131402243891334),(283,10920940921525658525704),(295,1040449725382860933),(299,1117010369560412188),(301,101717107744820),(303,1116994424628510773),(305,1396149973036613654),(307,8322482228),(309,93696104915636158239940630),(311,136347764326487),(320,1148518520964980788),(326,824250001542791220),(327,702645110458195989),(332,14429708435),(333,126035017979635242799349786),(336,1116976278525370453),(337,7379400237759766896661),(339,139652204830804),(354,2039860),(356,139654890045542),(362,89464237222577361335427080),(363,139650795937950),(364,31133566489232894025179177),(366,10920940906132227260433),(369,139654687866964),(370,2039932),(374,126035128835749417312296977),(376,136353804779545),(379,1139547059529613432),(381,136903559970902),(384,14295867552),(385,8117526774061730963588),(387,1026937276964839556),(389,15503909065),(395,1032508491542867359161358131241),(396,16913473663),(398,2039935),(399,15503909071),(400,1387177408398270484),(401,1035945575865442438),(407,71637415128354257066598598),(409,62871559102898837489131669),(410,13134545706772720951337),(413,14429905043),(416,1148554809748152503),(419,1148556459015700687),(421,1044947826982125741),(422,2150128559605231334346751075393563),(424,139654687866980),(433,9150490368207477612664),(441,631419546219547743431612039302),(448,1751936540138848260),(456,1783483730447679532),(460,1396163716932083743),(461,1117014217918627960),(467,262470492037476332793191841836),(477,2072663),(485,8412417914134711410709),(511,30528586948984429892411423),(515,108203214782563847118823462),(518,3481957),(519,1117014217448464504),(521,118210990383257),(524,136353669521433),(534,138548666687512),(536,16979255381),(544,954848886466486293),(557,1143997874074984472),(561,17114194079),(575,126034354072493372836585513),(590,2150190453584401461496005454520324),(591,126458267287752),(593,828762947421675656),(617,139102448975956),(619,11363649245956354228265),(621,2089191),(625,3514653),(626,3547445),(627,3547433),(628,9298230997419579539653),(630,3514649),(631,138555109138552),(632,16979525716),(633,3383583),(634,3514655),(638,3449129),(639,3481897),(643,11363649242107258052628),(647,18740564052032768300023828),(661,1950163646038802464),(673,828750302635278469),(674,7933005284632488460420),(680,3416421),(686,3481959),(687,13135149190224514719780),(691,302093036513242585241462652948),(696,3210003715043230998548),(697,127007083143303),(698,138548934582325),(722,9150409303414520447096),(734,13134568225872583925796),(767,140200014831767),(771,1148544363179597958),(773,1076477972511776935),(777,1387164214124494893),(782,828762947421675668),(797,72241878047169870420320452),(798,1117012568382734456),(807,127556839309448),(808,14430101705),(820,9150553435095270719608),(822,17114259615),(824,2089167),(826,136902620119112),(828,1116972980930379896),(831,828762947018981511),(832,118210990366855),(865,139650191564854),(874,3383607),(876,14429708441),(879,126456051982423),(882,108203214782563847118823494),(885,1802441),(888,2548021),(890,13490184349),(892,31133566412661804285370376),(893,16711753912),(894,1044945627623071880),(898,3383655),(899,1139547059999326328),(900,484600642772778244580416666657750595739684),(902,3416373),(903,11437512780696078508057),(904,1044949476248707081),(908,13959946393),(912,11363649245956488470569),(916,1387141674270367780),(917,1387155418165714973),(920,136349710483472),(921,11363757346091440709657),(923,130857454665901),(924,105015575683230),(930,1144030862040965145),(935,15827720793143261036564),(938,1695904),(953,2089023),(954,1148519072331456665),(956,118210990170247),(964,14429905049),(967,129757942980784),(968,1646752),(974,14765236377),(977,13490184345),(982,17114652862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x193a003c0070a89 0x7c0338135033a 0x4dc367415d808e 0x13c409bc6cd099a) (w 0x55a0b0c0650d3a 0x11c24686eb02b6 0x56e0b082270706 0x17b419084a901f9)) (q (w 0x4c0a9814f0cba 0xc2c35d84cd0d9e 0x2ec0ad83830d9a 0x5842d982270d3a) (w 0x3f60ad84ee8027 0x53414c808d02b9 0x1b5438785ed08c6 0x97c19084a90a16))) (q (q (w 0x136c35d86cd0cba 0x1b3c00481570636 0xe0c023801301fa 0x89c34e80bb02b6) (w 0x48a0adc1610b66 0x7c0ae83a904e2 0x56c0a9833b011a 0x1b3c00481570636)) (q (w 0xe0c023801301fa 0x1baa009c161044e 0x3f60b086510e0e 0x2fc135415b89de) (w 0xc84254850b0daa 0x16cc113869d0176 0x1aec07e86cd0026 0x7205fc1610616)))) (q (q (q (w 0xcec097801f05fe 0x2fc32e81530d02 0x56c3678161086a 0x2fe121809c803b) (w 0x4440c980950096 0x1c41d480df020a 0x54c340814703e6 0x144c32e84ed09c6)) (q (w 0x1acc35d85070206 0x1e44328801d0436 0xaa41c1815b0d9e 0x2ec01185d3007a) (w 0x16cc0b082270d3a 0x4e0b080110026 0xba00ec0c9002d 0x17b2038c13707b2))) (q (q (w 0x65c0c3858f00ee 0xbc38383610eaa 0xaa433b86c10046 0x127a011c0130ba6) (w 0x138c0e48023024a 0x1cac28585130daa 0x174c038869d0182 0x8e00986bb0492)) (q (w 0x8c038c7890cb9 0xc7c38340238026 0xbe2778023005e 0x8c01784db0d9d) (w 0x1acc08180708047 0x4c35d800d020e 0x8c113869d0182 0x93c33c400d8ba6))))) (q (q (q (q (w 0xe0c006819b0ae6 0x103a006c0130046 0x340c6879d0eaa 0x20c32a400d8026) (w 0x8e03586fc8027 0x1a42017c22f0cb1 0x121404984cd0e8a 0xc742db40718912)) (q (w 0x34098800d00e2 0xd7432880aa80e3 0xe0c24383ed02be 0x10e424280370912) (w 0x784119878e8157 0x193c2de804b0892 0x144417584ff081a 0x107405d825d0282))) (q (q (w 0x1afc35b86a1034a 0xaac1138487099a 0x121401b80ab0126 0x12e00680710872) (w 0x1214025842d0b6d 0x234091404b801a 0xa6408080fb0032 0x53c3bc84630682)) (q (w 0x2ae21c84b1006e 0x1ac05280290045 0x64c07d80410e72 0x1e441a083a90992) (w 0x10e425880110706 0x1c402580ab0ca2 0x150c00c4029801a 0x3e414480c50016)))) (q (q (q (w 0xd42c986610322 0x694273870505ba 0x35435b85570a9e 0x1a44350841f090e) (w 0x122418e86bf0d92 0x2e10380370112 0x4e404981590ba1 0x1a2434b86b100b6)) (q (w 0x22401b84870912 0x8e415b82148033 0x163426485cf02fa 0x1a5401781970272) (w 0xdc24380890912 0x69c341402f890a 0x1444019840d00fa 0x10741fc82490e42))) (q (q (w 0x56409c85c28067 0xbc01980130ca6 0x6424280930556 0x2c04487890912) (w 0x104c37d400b806e 0x2e00680290016 0x36005826f0d55 0x3200cc00b0265)) (q (w 0xbc2006c6cf099a 0x1baa014c5b30016 0x13bc017c2f707b2 0xba019c0290016) (w 0x1322017c0290016 0x84c00d80a104da 0x54c023808d0f1e 0x10342af84728037)))))) (q (q (q (q (q (w 0x143c35d85110466 0x10a402381a50a0e 0x2a41a386b3056e 0x1a741cd849308c2) (w 0xbc1c183b507da 0xaa405a80330d9e 0x2c35585d3007a 0x1baa017c0290b66)) (q (w 0xed434e403387b6 0x2c355802f0066 0x8a014c0290b66 0x34413d4023808e) (w 0x324002402f8196 0xc040fe863c800b 0xa40c387190067 0x1340de8038806b))) (q (q (w 0x4050830d010a 0xa6a000c3fb012e 0xbb41d3834d096a 0xf941f380010d66) (w 0x6442c78087046a 0xa43608677023a 0x146c07382bd0492 0x2bc28e84f50466)) (q (w 0x68419080bd0162 0x146438687290406 0xaa41dd86cd0732 0x2c355865d041a) (w 0xbb40f882048073 0x1b3c34686770d66 0x21c1f283e70926 0x1b0433b80690b1e)))) (q (q (q (w 0x157407382bd0052 0x133428e84f50a36 0x1ca41018321017a 0x1b341cc85190e1a) (w 0x17b410682a90776 0x2c355865d006a 0x1acc06e86ba807b 0x3bc0008099037a)) (q (w 0x64408b858f026a 0x39c12480290cee 0x1c3439481a10a36 0x2c35583990a32) (w 0xcc1fa40018cba 0x80c01e80390002 0x1c3419087290162 0xeec28c82330d9a))) (q (q (w 0xd42f68399041a 0x197400586ab0552 0xf6c1f840018d1a 0xa400085d3031a) (w 0xce1d8869c8003 0x2c355868d0002 0xd601487a30003 0x13a405083690c15)) (q (w 0x1ca41dd82330342 0x146438682a9041a 0x6340e940398732 0x17c24980390ba6) (w 0x11c03683830672 0xd42f680290002 0xe600586ab0cba 0x1a7403f818b0ba5))))) (q (q (q (q (w 0xd42f682bd0072 0x2c355865d0002 0x7405340018052 0x7606581870c3a) (w 0x32c09081090009 0x3ba01ac0290002 0x54c046808f0bfe 0xd42d284cd0d9e)) (q (w 0x406580190d9a 0xc0c1f640198052 0x1b3c04081f7027a 0x47c366818d099a) (w 0x324075848f015a 0x7400c801700c6 0xcc01480010196 0x5e00586ab0d1a))) (q (q (w 0x9413a82d70375 0x1a74249800501ae 0x2c35586cf0042 0x32c01381210946) (w 0xa4036864f0002 0xdca002c017008e 0x140408109011a 0x4065800b005e)) (q (w 0x5c1c1805f008e 0x2a419140058052 0x8406882730d9e 0xbf4016869d02aa) (w 0x17c00285a501ea 0xe0c03680470c9e 0x1aac00080cb002e 0x13ea000c0290016)))) (q (q (q (w 0x1aca002c2d5062e 0x174c15480050926 0x411c868d00aa 0x107c00586ab0066) (w 0xe6a002c0010d1a 0x1400680178ce2 0x2c35580330d76 0x1601487310d1a)) (q (w 0x1600284db0019 0x3200cc0290f3a 0x1400c840f0ce2 0x2c10e86aa800b) (w 0x132429585468033 0xe2406082eb072e 0x124c21a869d0c9e 0x174c154800b0d56))) (q (q (w 0xe0c00683ed0792 0x5c1f6401d800a 0x107437240178706 0x1aec0e384590622) (w 0x138c3d684cb00ee 0x144c15b82c10e0a 0x304283850f0a16 0x1acc0d280170d3a)) (q (w 0x1aac3608677003a 0x411c82a902e6 0x2c2e987a30bda 0xe0c00683ed0792) (w 0x2b200bc029000a 0x5c1b181150232 0x54c1f681f7027a 0x411c80190706))))))) (q (q (q (q (q (q (w 0xa400287a30bda 0x143c8800d0ba6 0x140c580290e62 0x1624280018052) (w 0x2006c4890105 0x1224000401785ca 0x4e00985a88033 0x2c00084890d25)) (q (w 0xc8a012c3bf003b 0x18ec0ab83070006 0x13141f6808d0696 0x179c1a38463029a) (w 0x1b54357870f090e 0x1bc399850b099a 0xe0c37d809b0cae 0xdc04580250d0a))) (q (q (w 0x2c00082fb090a 0x1aba001c01d0726 0x1334198803f0c0e 0x121c351814105d6) (w 0x9434284390706 0x7405d80030556 0xdc00586a505f6 0x6405140038002)) (q (w 0x124303401d8002 0x1dcc07240258142 0x18ec1948024804f 0x8cc3c78475065e) (w 0x148c39482db0342 0xaf428c86d50e1a 0x110437a85e501c2 0x13343508487004e)))) (q (q (q (w 0xdc36f808b0016 0x7415582490002 0xee400c86830706 0x5c43c8401d8006) (w 0xee400c8683003a 0x1418c401d8006 0x7400c8654800b 0x7404d84b0803b)) (q (w 0xc1da80010116 0x9618e8000803b 0x1ada013c3b90005 0x1bec0b640298926) (w 0x401380fb0032 0x9e00e8003021a 0x139411b849d09ad 0x122434b402d89ce))) (q (q (w 0x1cdc09f402f806e 0x93425d85668067 0x88c2978381071e 0x16f4088844b00a2) (w 0x13fc20684ed009e 0x50412e85110a26 0x10740d28177094e 0x19d201ac2ab07f2)) (q (w 0x400183b9076a 0x1544384847e8073 0x6941c18037007b 0x740178143083a) (w 0x2c24481830556 0xed401c8439090a 0x157a020c0010006 0x8cc016878f0aae))))) (q (q (q (q (w 0x10427d81e103ba 0x38c01a80b9021e 0x17940d2841d0556 0x1a6433381430306) (w 0xe421c8489090a 0xed401782e30cda 0x7401380250772 0xe000800b0006)) (q (w 0x7600080370591 0x17aa013c6f10731 0x401b86b107fe 0xd600580030226) (w 0xc04480050b6d 0x133401440058002 0x4c16c81428053 0x2c08980370d2e))) (q (q (w 0x400185a90112 0x1c8401385e48073 0xe434181430f46 0x22426980930556) (w 0x400c85a90026 0x9e00580030226 0x1e72012c02506a1 0x1060c68755025a)) (q (w 0x2c089845b004d 0x2c01e40278006 0x6940008439006e 0x1bec0f1403d883a) (w 0xa2424386588093 0xa415340498092 0x14089801d01fe 0xaac25c800b0006)))) (q (q (q (w 0x3400b86c3002e 0x84006c0270002 0x5e00580030226 0x1400e80ff0049) (w 0x340db82ab0862 0x400580030226 0x1a440df8660800b 0x341d88005002e)) (q (w 0xc0898001004e 0x642d440058016 0xc00581130762 0x144c175874e801b) (w 0x3dc26283210c76 0x16d401b86f5051e 0x16a41c18389090a 0x400284390912))) (q (q (w 0x342d3800b0226 0xc419140178006 0x1e3c1c8832f0166 0xb6c2bd8233046a) (w 0x184c25a8171031e 0x1c3409d852307ea 0x15c428c86d5051e 0x5c2cb8399057a)) (q (w 0x129c2d880910492 0xdc2d785ad07f2 0xe0c2da82ab0712 0x44c24485a9068e) (w 0x10e424284870016 0x4001800d0b4e 0xfc1914017800a 0x1c44016401d8662)))))) (q (q (q (q (q (w 0x155c06184070dca 0x13a419a814108b2 0xf42ad801d05d6 0x5c2d0809b083a) (w 0x16d41558383068e 0x122424284b10b52 0x129c00685a70872 0xdc2d785b10b5a)) (q (w 0x2c00181130122 0x360008005090e 0x44c1d880190071 0x3fa00bc00b0006) (w 0xbc34a85cb0552 0x10404484870226 0x4006800b0006 0x1e8c01a40218032))) (q (q (w 0x22424380370d12 0x842188575002e 0x2c00180410226 0x17a2012c001001a) (w 0x1a1c1e587a30ae2 0x10c42ba802501fe 0x22424381130042 0x3400580030082)) (q (w 0x196a010c0170002 0x9601b8689037e 0x49c09481ad0381 0x46c0ba81450256) (w 0x1c1420684e30bc6 0x142c28885130eea 0x141c14482f505e6 0xa8c32983cd0282)))) (q (q (q (w 0x6dc048868b0b92 0x6400984310aea 0xc08984a70082 0x9420e83f90016) (w 0x1401080490112 0x9e0008017001a 0xa2400e81ed0291 0x10e437d8383068e)) (q (w 0x10c42ba8025004e 0x6401080130092 0x340448041002e 0xc0898005090e) (w 0x3c0058001006e 0x26403680448003 0x1600082c48007 0x27a005c0010449))) (q (q (w 0x6dc17d400d8002 0x164030801e8027 0x66007869c802f 0x34a00ec001018d) (w 0x413340218002 0x9e0008280804b 0x1e2014c0010519 0x412d402d8002)) (q (w 0xc600080da805f 0x2da01ac00101b1 0x400a40378002 0x600080ce802b) (w 0xbda01cc00f0d9d 0x1aaa009c1830026 0x1c015403d876a 0x1b4090801d0042))))) (q (q (q (q (w 0x7a010c00b008e 0x52c131402b806e 0xea41d280df0612 0x3b40154037838a) (w 0x1b4010831b00ae 0x89c1c1805f008e 0x92001c003006a 0x16ca010c00f099a)) (q (w 0x92015c031006a 0xc0744025801e 0x3c36785b30d56 0x1aaa001c0210806) (w 0x443554031844e 0x83c04e4035801e 0x29427484770462 0x11c0c9806b0046))) (q (q (w 0x48a011c00b0706 0x118c003808d03ae 0xc6c0118299029e 0xe0c00481570f22) (w 0xc401a800b008e 0x43401284b90806 0x3c35586cf0006 0x3420c40078042)) (q (w 0xc00780070d1a 0xce408580428007 0x1b43d18383008e 0x3400c83b10d1a) (w 0x16cc0158003073a 0x62003c00b001e 0xc00383b5001a 0xc3c485b28007)))) (q (q (q (w 0x19a41d44007801e 0x26001800f019a 0x1b3c00480670035 0x5440108003001e) (w 0x3400c80cd000e 0x1b40904007801e 0x8e1d8868c8013 0x35c00f801d0012)) (q (w 0x6400085a50052 0x6c3674001801a 0x16cc000802100c6 0x8c001800f000e) (w 0x3c0068019000e 0x3400c8007076a 0x8400786cf040a 0x1400c4001800a))) (q (q (w 0x8401c4003801a 0x1ec00b80be800f 0x3c40ff8193012a 0x54c32881f30f22) (w 0x1e241c1830b0022 0x1c340833b003e 0x10a401940098002 0x461c187ad08ba)) (q (w 0xda00bc03d0005 0x1e8c2f68019857a 0x1aec35983f9083a 0x2c000800f0436) (w 0xfe420e80188037 0xc241d240198002 0x163c02982390df2 0x16cc00c85ed01e6)))))))) (q (q (q (q (w 0x86c32e86bb0036 0x3c35983830012 0x260058001000e 0x13f40ef81c50409) (w 0x109415e82db0a4e 0x1a3402a865d0d66 0x163c0be82390012 0x1042e982ad032e)) (q (w 0x40038025001e 0x1b642f640198016 0x24032800f0032 0x1e2403240198006) (w 0x2600180090032 0x17422681a300e9 0xb6c29185290daa 0xf34156823900e6))) (q (q (w 0xea00cc0030002 0x39c0ba8019032e 0x62c2f68257057a 0x4c35986c10f46) (w 0x85c32e80cd0712 0xc006800f0d1a 0xa8406640198016 0x660018019001e)) (q (w 0x33400c83b10005 0x65419940198012 0x101200dc00b005a 0x13cc3828087073e) (w 0xa416d80df0a46 0x13240788459056e 0x1cc00d867f098a 0x7cc100803b0472)))) (q (q (w 0x1e440a9819707da 0x541c486770d82 0x107406681c70706 0x1acc00886bb07f2) (w 0x6401385ed005e 0x62c12b83cd055a 0x1c00780090026 0x2c00680010006)) (q (w 0x16ca000c00f0d1a 0x3c0048001002e 0xc00480cd0762 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h64 h111 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R Z2590 u113 113),Z3992⟩,⟨(R Z297 u69 69),Z1423,(R u57 Z2928 57),Z4102⟩,⟨Z555,Z1759,Z3515,Z555⟩,⟨Z804,(R u112 Z2052 112),Z3898,Z804⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1156 85),Z2661,Z4015⟩,⟨Z404,(R u85 Z1487 85),(R u57 Z3010 57),Z4123⟩,⟨(R Z615 u108 108),Z1814,Z3591,(R Z615 u108 108)⟩,⟨Z883,(R u44 Z2179 44),Z3924,Z883⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1221 120),(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨Z478,(R u32 Z1561 32),(R (R Z3208 u125 125) u128 128),Z4156⟩,⟨(R Z670 u69 69),(R u101 Z1891 101),Z3710,(R Z670 u69 69)⟩,⟨Z943,(R u44 Z2239 44),Z3944,Z943⟩⟩,⟨⟨Z180,Z1341,(R u120 Z2840 120),Z4064⟩,⟨Z518,(R u37 (R u1 Z1672 1) 37),Z3331,Z518⟩,⟨Z761,Z1958,Z3810,Z761⟩,⟨(R Z1015 u28 28),(R u112 Z2371 112),Z3968,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),Z2618,Z3996⟩,⟨Z331,Z1430,(R u122 (R u121 Z2975 121) 122),Z4107⟩,⟨Z559,Z1765,Z3531,Z559⟩,⟨(R u112 Z812 112),(R u57 Z2067 57),Z3907,(R u112 Z812 112)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),(R u120 Z2679 120),Z4020⟩,⟨(R u65 Z437 65),(R u32 Z1512 32),(R u57 Z3014 57),Z4128⟩,⟨Z621,Z1848,Z3617,Z621⟩,⟨Z901,(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3929,Z901⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),Z2753,Z4047⟩,⟨Z489,Z1592,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4160⟩,⟨Z700,(R u101 Z1898 101),Z3722,Z700⟩,⟨Z954,Z2329,Z3949,Z954⟩⟩,⟨⟨Z184,(R Z1365 u28 28),(R u120 Z2891 120),Z4082⟩,⟨Z539,(R u101 (R u65 Z1698 65) 101),Z3345,Z539⟩,⟨(R Z772 u111 111),(R u101 Z1996 101),Z3835,(R Z772 u111 111)⟩,⟨Z1038,Z2401,Z3973,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1106 85),(R (R Z2641 u113 113) u123 123),Z4002⟩,⟨Z344,Z1440,(R u122 (R u121 Z2979 121) 122),Z4113⟩,⟨(R Z586 u28 28),Z1782,Z3568,(R Z586 u28 28)⟩,⟨(R u112 Z821 112),(R u57 Z2083 57),Z3916,(R u112 Z821 112)⟩⟩,⟨⟨Z88,(R u85 Z1171 85),Z2683,Z4024⟩,⟨Z465,Z1532,(R (R (R Z3103 u108 108) u123 123) u128 128),Z4141⟩,⟨Z648,(R Z1865 u108 108),Z3635,Z648⟩,⟨Z921,(R u44 Z2225 44),Z3934,Z921⟩⟩,⟨⟨Z155,(R u57 Z1251 57),(R u120 Z2792 120),Z4052⟩,⟨Z498,Z1598,(R u64 (R u32 Z3277 32) 64),Z4167⟩,⟨Z719,(R u101 Z1932 101),Z3776,Z719⟩,⟨Z980,(R u112 Z2356 112),Z3954,Z980⟩⟩,⟨⟨Z247,Z1375,(R (R u120 Z2907 120) u128 128),Z4088⟩,⟨Z544,Z1728,Z3456,Z544⟩,⟨Z777,(R u112 Z2042 112),Z3866,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3980,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1131 21),Z2649,Z4011⟩,⟨Z400,(R u21 Z1449 21),(R u57 Z3000 57),Z4118⟩,⟨Z602,Z1799,Z3574,Z602⟩,⟨(R u21 (R u1 Z847 1) 21),Z2161,Z3920,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z113,(R u32 Z1199 32),(R u120 Z2690 120),Z4034⟩,⟨Z473,(R u32 Z1554 32),Z3158,Z4148⟩,⟨(R Z665 u69 69),(R Z1870 u108 108),Z3665,(R Z665 u69 69)⟩,⟨Z929,(R u44 Z2232 44),Z3940,Z929⟩⟩,⟨⟨Z174,(R (R Z1312 u28 28) u58 58),Z2806,Z4057⟩,⟨Z502,(R u64 (R u32 Z1610 32) 64),Z3322,Z502⟩,⟨Z749,(R u101 Z1937 101),Z3784,Z749⟩,⟨Z989,(R u112 Z2367 112),Z3962,Z989⟩⟩,⟨⟨Z284,(R (R Z1390 u89 89) u123 123),(R u57 Z2922 57),Z4098⟩,⟨Z548,Z1749,Z3508,Z548⟩,⟨(R u32 Z785 32),(R u120 Z2047 120),Z3881,(R u32 Z785 32)⟩,⟨(R u85 Z1065 85),(R u57 Z2490 57),Z3984,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),Z2594,Z3993⟩,⟨(R Z298 u69 69),Z1424,(R (R u57 Z2929 57) u58 58),Z4103⟩,⟨Z556,Z1761,Z3517,Z556⟩,⟨Z805,(R u120 (R u112 Z2054 112) 120),Z3899,Z805⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),Z2662,Z4016⟩,⟨Z405,(R (R Z1496 u89 89) u125 125),(R u57 Z3011 57),Z4125⟩,⟨(R Z616 u108 108),Z1817,Z3614,(R Z616 u108 108)⟩,⟨Z896,Z2196,Z3926,Z896⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1224 120),(R u37 (R u21 Z2716 21) 37),Z4040⟩,⟨Z479,(R u32 Z1563 32),Z3211,Z4157⟩,⟨Z671,(R u101 Z1894 101),Z3712,Z671⟩,⟨Z944,(R u44 Z2243 44),Z3945,Z944⟩⟩,⟨⟨Z181,(R Z1362 u28 28),(R u120 Z2841 120),Z4079⟩,⟨Z519,(R u37 (R u1 Z1677 1) 37),Z3337,Z519⟩,⟨Z762,(R u37 Z1970 37),Z3820,Z762⟩,⟨Z1020,Z2380,Z3969,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1102,Z2626,Z3997⟩,⟨Z333,Z1434,(R u122 (R u121 Z2976 121) 122),Z4108⟩,⟨Z564,Z1773,Z3563,Z564⟩,⟨Z814,(R u57 Z2070 57),Z3908,Z814⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R u120 Z2680 120),Z4021⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),(R u57 Z3015 57),Z4130⟩,⟨Z622,Z1850,Z3619,Z622⟩,⟨Z903,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3930,Z903⟩⟩,⟨⟨Z141,(R u57 Z1242 57),Z2770,Z4048⟩,⟨Z491,Z1595,(R (R (R Z3261 u111 111) u125 125) u128 128),Z4161⟩,⟨Z701,(R u101 (R Z1904 u69 69) 101),Z3756,Z701⟩,⟨Z967,Z2347,Z3950,Z967⟩⟩,⟨⟨Z186,(R Z1366 u28 28),(R u120 Z2892 120),Z4083⟩,⟨Z541,Z1712,Z3432,Z541⟩,⟨(R Z773 u111 111),(R u101 Z1997 101),Z3841,(R Z773 u111 111)⟩,⟨Z1039,(R u112 Z2476 112),Z3974,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1109 85),(R (R Z2642 u113 113) u123 123),Z4003⟩,⟨(R Z349 u69 69),(R Z1441 u96 96),(R u122 (R u121 Z2980 121) 122),Z4114⟩,⟨Z592,Z1785,Z3569,Z592⟩,⟨(R Z824 u96 96),Z2117,Z3917,(R Z824 u96 96)⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R u120 Z2684 120),Z4031⟩,⟨Z469,Z1543,(R u57 Z3111 57),Z4145⟩,⟨Z651,(R Z1866 u108 108),Z3639,Z651⟩,⟨Z923,(R u44 Z2226 44),Z3937,Z923⟩⟩,⟨⟨Z158,Z1288,(R u120 Z2794 120),Z4053⟩,⟨Z499,Z1599,Z3317,Z499⟩,⟨Z721,(R u101 Z1933 101),Z3780,Z721⟩,⟨Z983,(R u112 Z2358 112),Z3958,Z983⟩⟩,⟨⟨Z258,Z1384,(R (R u120 Z2909 120) u128 128),Z4090⟩,⟨Z545,Z1729,Z3460,Z545⟩,⟨Z779,(R u120 Z2043 120),Z3868,Z779⟩,⟨(R u85 Z1060 85),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3981,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),Z2650,Z4012⟩,⟨Z401,Z1470,(R u57 Z3001 57),Z4119⟩,⟨Z612,Z1800,Z3577,Z612⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2165 u105 105) u108 108),Z3921,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R u120 Z2691 120),Z4036⟩,⟨Z475,(R u32 Z1558 32),(R u64 Z3160 64),Z4151⟩,⟨(R Z666 u69 69),(R u37 (R Z1888 u5 5) 37),Z3668,(R Z666 u69 69)⟩,⟨Z934,(R u44 Z2233 44),Z3941,Z934⟩⟩,⟨⟨Z175,(R Z1313 u58 58),(R Z2830 u56 56),Z4058⟩,⟨Z507,(R u32 (R Z1627 u28 28) 32),Z3325,Z507⟩,⟨Z751,(R u101 Z1938 101),Z3786,Z751⟩,⟨(R Z1011 u28 28),(R u112 Z2368 112),Z3963,(R Z1011 u28 28)⟩⟩,⟨⟨Z285,(R (R Z1391 u89 89) u123 123),(R u57 Z2924 57),Z4099⟩,⟨Z550,Z1752,Z3509,Z550⟩,⟨(R u32 Z789 32),(R u112 Z2048 112),Z3895,(R u32 Z789 32)⟩,⟨(R u85 Z1066 85),Z2541,Z3985,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1078 21),Z2615,Z3994⟩,⟨Z305,Z1428,(R u122 (R u121 Z2973 121) 122),Z4104⟩,⟨Z557,Z1762,Z3521,Z557⟩,⟨(R u112 Z807 112),(R u112 Z2055 112),Z3901,(R u112 Z807 112)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),Z2663,Z4017⟩,⟨(R u1 Z408 1),Z1500,(R u57 Z3012 57),Z4126⟩,⟨(R Z617 u108 108),Z1818,Z3615,(R Z617 u108 108)⟩,⟨Z898,(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3927,Z898⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1227 120),(R u101 (R u85 Z2736 85) 101),Z4042⟩,⟨Z486,Z1572,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4158⟩,⟨Z694,(R u101 Z1895 101),Z3713,Z694⟩,⟨Z945,(R u101 Z2311 101),Z3947,Z945⟩⟩,⟨⟨Z182,(R Z1363 u28 28),Z2858,Z4080⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),Z3339,Z522⟩,⟨Z764,(R u101 Z1985 101),Z3830,Z764⟩,⟨Z1032,Z2395,Z3970,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),Z2630,Z3998⟩,⟨Z334,Z1435,(R u122 (R u121 Z2977 121) 122),Z4111⟩,⟨Z565,Z1774,Z3564,Z565⟩,⟨(R u112 Z816 112),(R u57 Z2074 57),Z3910,(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),Z2681,Z4022⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1516 32),Z3052,Z4131⟩,⟨Z645,Z1857,Z3620,Z645⟩,⟨Z906,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3932,Z906⟩⟩,⟨⟨Z148,(R u57 Z1245 57),Z2771,Z4049⟩,⟨Z496,Z1596,(R u64 (R u32 Z3268 32) 64),Z4165⟩,⟨Z705,(R u37 Z1911 37),Z3763,Z705⟩,⟨Z970,Z2348,Z3951,Z970⟩⟩,⟨⟨Z187,Z1372,(R u120 Z2897 120),Z4084⟩,⟨Z542,Z1724,Z3437,Z542⟩,⟨(R Z774 u111 111),(R u101 Z2000 101),Z3854,(R Z774 u111 111)⟩,⟨Z1040,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3978,Z1040⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),(R (R Z2644 u113 113) u123 123),Z4004⟩,⟨(R Z352 u69 69),(R Z1443 u96 96),(R u122 (R u121 Z2981 121) 122),Z4116⟩,⟨Z596,Z1796,Z3570,Z596⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2128 44),Z3918,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1190 32),(R u120 Z2685 120),Z4032⟩,⟨Z471,(R Z1550 u96 96),(R u57 Z3112 57),Z4146⟩,⟨Z654,(R Z1868 u108 108),Z3661,Z654⟩,⟨Z926,(R u44 Z2227 44),Z3938,Z926⟩⟩,⟨⟨Z160,(R (R Z1310 u28 28) u58 58),(R u120 Z2795 120),Z4054⟩,⟨Z500,(R Z1600 u96 96),Z3318,Z500⟩,⟨Z723,(R u101 Z1934 101),Z3782,Z723⟩,⟨Z985,(R u112 Z2359 112),Z3959,Z985⟩⟩,⟨⟨Z261,(R Z1388 u89 89),(R (R u120 Z2910 120) u128 128),Z4092⟩,⟨Z546,Z1732,Z3465,Z546⟩,⟨(R u32 Z780 32),(R u120 (R u112 Z2045 112) 120),Z3875,(R u32 Z780 32)⟩,⟨(R u85 Z1061 85),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3982,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),Z2651,Z4013⟩,⟨Z402,(R u85 Z1475 85),(R u57 Z3002 57),Z4121⟩,⟨(R Z613 u108 108),Z1801,Z3578,(R Z613 u108 108)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2170,Z3922,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1215 120),(R u120 Z2692 120),Z4037⟩,⟨Z476,(R u32 Z1559 32),(R Z3183 u58 58),Z4152⟩,⟨(R Z668 u69 69),(R u101 Z1889 101),Z3670,(R Z668 u69 69)⟩,⟨Z936,(R u44 Z2237 44),Z3942,Z936⟩⟩,⟨⟨Z176,(R (R Z1314 u28 28) u58 58),(R u120 Z2837 120),Z4062⟩,⟨Z510,Z1659,Z3327,Z510⟩,⟨Z753,(R u101 Z1939 101),Z3789,Z753⟩,⟨(R Z1013 u28 28),(R u112 Z2369 112),Z3964,(R Z1013 u28 28)⟩⟩,⟨⟨Z287,(R (R Z1393 u89 89) u123 123),(R u57 Z2926 57),Z4100⟩,⟨Z551,Z1753,Z3510,Z551⟩,⟨(R u32 Z791 32),(R u120 Z2049 120),Z3896,(R u32 Z791 32)⟩,⟨(R u85 Z1069 85),(R Z2563 u58 58),Z3986,(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1079 21),Z2616,Z3995⟩,⟨Z308,Z1429,(R u122 (R u121 Z2974 121) 122),Z4106⟩,⟨Z558,Z1763,Z3524,Z558⟩,⟨(R u112 Z810 112),(R u120 (R u112 Z2057 112) 120),Z3905,(R u112 Z810 112)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R u120 Z2678 120),Z4018⟩,⟨(R u65 Z434 65),(R u32 Z1511 32),(R u57 Z3013 57),Z4127⟩,⟨Z619,Z1822,Z3616,Z619⟩,⟨Z899,(R (R (R Z2218 u105 105) u108 108) u111 111),Z3928,Z899⟩⟩,⟨⟨(R u65 Z129 65),(R Z1229 u96 96),(R u101 (R u85 Z2742 85) 101),Z4043⟩,⟨Z488,Z1591,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4159⟩,⟨Z697,(R u101 Z1896 101),Z3715,Z697⟩,⟨Z946,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3948,Z946⟩⟩,⟨⟨Z183,(R Z1364 u28 28),(R u120 Z2888 120),Z4081⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),Z3341,Z531⟩,⟨Z767,(R u101 Z1987 101),Z3833,Z767⟩,⟨Z1036,Z2400,Z3971,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),Z2639,Z4001⟩,⟨Z335,Z1436,(R u122 (R u121 Z2978 121) 122),Z4112⟩,⟨(R u44 Z580 44),Z1775,Z3566,(R u44 Z580 44)⟩,⟨(R u112 Z818 112),(R u57 Z2080 57),Z3915,(R u112 Z818 112)⟩⟩,⟨⟨Z87,(R u85 Z1170 85),Z2682,Z4023⟩,⟨Z459,Z1519,(R u122 Z3093 122),Z4132⟩,⟨Z647,Z1863,Z3632,Z647⟩,⟨Z920,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3933,Z920⟩⟩,⟨⟨Z149,(R u57 Z1248 57),(R Z2777 u56 56),Z4051⟩,⟨Z497,Z1597,(R u64 (R u32 Z3271 32) 64),Z4166⟩,⟨Z718,Z1931,Z3775,Z718⟩,⟨Z971,Z2349,Z3953,Z971⟩⟩,⟨⟨Z191,Z1373,(R (R u120 Z2906 120) u128 128),Z4087⟩,⟨Z543,Z1726,Z3454,Z543⟩,⟨(R Z775 u111 111),Z2024,Z3861,(R Z775 u111 111)⟩,⟨Z1041,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3979,Z1041⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),Z2647,Z4008⟩,⟨Z396,Z1447,(R u122 (R u121 Z2982 121) 122),Z4117⟩,⟨Z597,Z1797,Z3572,Z597⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2142 u58 58),Z3919,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1193 32),(R u120 Z2686 120),Z4033⟩,⟨Z472,Z1553,(R u57 Z3124 57),Z4147⟩,⟨Z657,(R Z1869 u108 108),Z3663,Z657⟩,⟨Z928,(R u44 Z2231 44),Z3939,Z928⟩⟩,⟨⟨Z172,(R (R Z1311 u28 28) u58 58),Z2804,Z4055⟩,⟨Z501,(R Z1603 u96 96),Z3321,Z501⟩,⟨Z747,(R u101 Z1936 101),Z3783,Z747⟩,⟨Z988,(R u112 Z2366 112),Z3960,Z988⟩⟩,⟨⟨Z262,(R (R Z1389 u89 89) u123 123),(R (R u120 Z2911 120) u128 128),Z4097⟩,⟨Z547,Z1734,Z3495,Z547⟩,⟨(R u32 Z783 32),(R u112 Z2046 112),Z3879,(R u32 Z783 32)⟩,⟨(R u85 Z1062 85),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3983,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1144 21),Z2657,Z4014⟩,⟨Z403,(R u85 Z1481 85),(R u57 Z3003 57),Z4122⟩,⟨(R Z614 u108 108),Z1808,Z3579,(R Z614 u108 108)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z2175 44),Z3923,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1218 120),Z2693,Z4038⟩,⟨Z477,(R u32 Z1560 32),(R u122 Z3203 122),Z4153⟩,⟨(R Z669 u69 69),(R u101 Z1890 101),Z3672,(R Z669 u69 69)⟩,⟨Z941,(R u44 Z2238 44),Z3943,Z941⟩⟩,⟨⟨Z178,(R Z1335 u89 89),(R u120 Z2839 120),Z4063⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),Z3328,Z512⟩,⟨Z756,(R u101 Z1941 101),Z3792,Z756⟩,⟨(R Z1014 u28 28),(R u112 Z2370 112),Z3967,(R Z1014 u28 28)⟩⟩,⟨⟨Z291,Z1422,(R u57 Z2927 57),Z4101⟩,⟨Z554,Z1754,Z3512,Z554⟩,⟨(R u32 Z794 32),(R u120 (R u112 Z2051 112) 120),Z3897,(R u32 Z794 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2565 u58 58),Z3991,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
