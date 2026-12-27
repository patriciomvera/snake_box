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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2214846481) (lf 34638307647519) (lf 131407143297191)) (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707295297670) (lf 40136939708425) (lf 17114718415)) (node (node (lf 83418980732527781374738436) (lf 15436374118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154436111) (lf 14027448465) (lf 8523833455)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 16711885001) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 499761) (lf 57731139051561)) (node (node (lf 9887797121271134789636) (lf 92369446043676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128105521160359) (lf 745549) (lf 1007715)) (node (node (lf 117110136283269) (lf 117659019165736) (lf 117110136283269) (lf 117110136283269)) (lf 26941189333009) (lf 5839151123) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 139652204838996) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424628740248) (lf 68725718556701) (lf 3506487))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 88255274378863047984037892) (lf 55530236715013) (lf 16712016073)) (node (node (lf 82209907429036952849072136) (lf 92369580261406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433773) (lf 1679437) (lf 8523817079)) (node (node (lf 47832446984211) (lf 12080472116) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 12617969311018801217558) (lf 3375385)) (node (node (lf 51129237069845) (lf 136354877866086) (lf 51129237069845) (lf 51129237069845)) (lf 8389107771) (lf 1761487) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 98965710602256) (lf 40134925950983) (lf 40134925950983)) (lf 56628540153895) (lf 47834058006599) (lf 15906676941)) (node (node (lf 29138736029715) (lf 11275624488) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 8707854109071898083468) (lf 8389615675)) (node (node (lf 118209782145159) (lf 139650191573046) (lf 118209782145159) (lf 118209782145159)) (lf 12148056213) (lf 66526426882073) (lf 3211559)) (node (lf 34636696870935) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (lf 88521357631641) (lf 140200551866551) (lf 127558852591782)) (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663433) (lf 99135754527527676485877768) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 16643981347) (lf 117108257235091) (lf 117108257235091)) (lf 91277957943850287122137102) (lf 114912724066449) (lf 8523849849)) (node (node (lf 119307280507017) (lf 13422649416) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 9150562459341049888920) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 1351843) (lf 1597507) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 876635) (lf 679987)) (node (node (lf 1237015) (lf 15771959336) (lf 1237015) (lf 1237015)) (lf 3288702993) (lf 48933972254741) (lf 3383707)) (node (node (lf 50029859676187) (lf 15772336214) (lf 50029859676187) (lf 50029859676187)) (lf 4094124083) (lf 14832853149) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (lf 125905692598437) (lf 97926681079912863791333380) (lf 9150634525732254580904)) (node (node (lf 7674638256168252850316) (lf 13087522846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433763) (lf 6241755205) (lf 8523800679)) (node (node (lf 84022336846697872777953286) (lf 139650057355316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 92484965266054652776169490) (lf 12618104419007622332438) (lf 3522841)) (node (node (lf 51131384569877) (lf 16644923512) (lf 51131384569877) (lf 51131384569877)) (lf 4094074909) (lf 1695903) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 56629748359175) (lf 15906480301)) (node (node (lf 46732801122323) (lf 12215148598) (lf 46732801122323) (lf 46732801122323)) (lf 12685025453) (lf 7449731143) (lf 114248139091603012690067514)) (node (node (lf 7896026205551489900678) (lf 14228676692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 30239992635415) (lf 66526426767385) (lf 3375401)) (node (lf 10551816850933027094542) (lf 1564735) (lf 13134568226422340206660) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (lf 10805829785) (lf 140200551768223) (lf 66527500755045)) (node (node (lf 110512261243017) (lf 10201423896) (lf 110512261243017) (lf 110512261243017)) (lf 10920940888539839889416) (lf 128107132035209) (lf 130857723297968)) (node (node (lf 86321931657349) (lf 17046683683) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 1712329) (lf 3162371)) (node (node (lf 119307280490633) (lf 139651399532616) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 12765696388745191374874) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 811075) (lf 136904835915977)) (node (node (lf 25840603766799) (lf 125354795368476) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 1794253) (lf 2040021)) (node (node (lf 17044108140551) (lf 100067638165556) (lf 17044108140551) (lf 17044108140551)) (lf 11879702697) (lf 12544182333624451366932) (lf 3227913)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 16980353229) (lf 3506497))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 99517413499013) (lf 117111478853765) (lf 1007723)) (node (node (lf 1812111379) (lf 125354929586206) (lf 1812111379) (lf 1812111379)) (lf 1925307) (lf 14027432133) (lf 7986798647)) (node (node (lf 87421443301511) (lf 116560447045686) (lf 87421443301511) (lf 87421443301511)) (lf 1387141674136125476) (lf 14430036119) (lf 3490077)) (node (node (lf 103914654638221) (lf 17047576702) (lf 103914654638221) (lf 103914654638221)) (lf 8389107741) (lf 17114456223) (lf 3260747))) (node (node (node (lf 79791760533807327459983364) (lf 138548129792016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005338443943) (lf 127007486189767) (lf 69826438291535)) (node (node (lf 29138736029701) (lf 13423108168) (lf 29138736029701) (lf 29138736029701)) (lf 15906218149) (lf 1695943) (lf 8389615677)) (node (node (lf 48929945329673) (lf 15302418532) (lf 48929945329673) (lf 48929945329673)) (lf 11437512784544503578646) (lf 14564384921) (lf 3506473)) (node (lf 10671579287) (lf 4228309039) (lf 1062977070777794724) (lf 3359067)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (lf 10805813393) (lf 1144019320927797406) (lf 66527500754985)) (node (node (lf 24740957921293) (lf 139648178307096) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 8560262138234951729288) (lf 129757943038128)) (node (node (lf 117108257235077) (lf 11274838056) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 5839167571) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 14227955796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 51133398294557) (lf 3522869))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (lf 55528894341157) (lf 46734412161093) (lf 15638241481)) (node (node (lf 113810124972175) (lf 138548935098396) (lf 113810124972175) (lf 113810124972175)) (lf 876589) (lf 1925327) (lf 2072757)) (node (node (lf 47830433718279) (lf 116560312827956) (lf 47830433718279) (lf 47830433718279)) (lf 11879686289) (lf 990910679573102740) (lf 3178773)) (node (node (lf 981886983952629915) (lf 138553766936676) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3227973))) (node (node (node (lf 22541129293831) (lf 85771570872336) (lf 22541129293831) (lf 22541129293831)) (lf 1368103) (lf 7822338331541218279556) (lf 68726792429645)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 15906480325) (lf 16712016057)) (node (node (lf 118209782161559) (lf 12214689846) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136010772) (lf 66526426882133) (lf 3522847)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 1777825) (lf 3375445))) (node (node (node (lf 110510650499207) (lf 10200834072) (lf 110510650499207) (lf 110510650499207)) (lf 127005875364007) (lf 7896134315035445444742) (lf 13503584176538449985582)) (node (node (lf 46731190509573) (lf 14362632278) (lf 46731190509573) (lf 46731190509573)) (lf 3288719399) (lf 1513254010252525584) (lf 68726792364093)) (node (node (lf 10330573011789929414664) (lf 16912449603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015777091751) (lf 14564368585) (lf 3309867)) (node (lf 18144022470673) (lf 8523341871) (lf 108203214782563847118798886) (lf 3342685))))) (node (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 2214830105) (lf 69823216672815) (lf 130857454854342)) (node (node (lf 110510650499205) (lf 10201096216) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 99135754527527676485877828) (lf 17114718383)) (node (node (lf 83418980840616371454885892) (lf 1925155) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468967) (lf 14027448465) (lf 14093884496544902529086)) (node (node (lf 88520954929289) (lf 117661166649416) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168998) (lf 14564270233) (lf 3440943))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 319523) (lf 499745) (lf 66527500509225)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402121) (lf 876621) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 125355600674856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719377) (lf 6107586579) (lf 3416479)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (lf 1116994424494424216) (lf 12839492372788972978204) (lf 3522871))) (node (node (node (lf 79187223900077411688054791) (lf 3309947) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88255274414894044026257412) (lf 55531042086981) (lf 16712016041)) (node (node (lf 97317584773257) (lf 98966650126366) (lf 97317584773257) (lf 97317584773257)) (lf 1417379) (lf 5436448837) (lf 8121147495)) (node (node (lf 47830836371463) (lf 15772057652) (lf 47830836371463) (lf 47830836371463)) (lf 3557187603) (lf 12618104419557713788950) (lf 3408153)) (node (node (lf 51131384569883) (lf 138553901154406) (lf 51131384569883) (lf 51131384569883)) (lf 68723570860085) (lf 2089175) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 9664225296) (lf 13745036271621) (lf 13745036271621)) (lf 56627600613383) (lf 56630151028807) (lf 15906676909)) (node (node (lf 46730922074131) (lf 12080021539) (lf 46730922074131) (lf 46730922074131)) (lf 7315365933) (lf 1695823) (lf 8523833435)) (node (node (lf 7895918115861830975622) (lf 13422362691) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 66526426865737) (lf 3227943)) (node (lf 34636696838159) (lf 139100905906333) (lf 1876069) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 105015642808479) (lf 1071984270166769830)) (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 99135754527527676485861384) (lf 16040960233)) (node (node (lf 99516339626131) (lf 16644333688) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 1712333) (lf 1040509)) (node (node (lf 88520954912905) (lf 15772221512) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974313) (lf 1794139) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 1368227) (lf 565315) (lf 16712016103)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 13651140118577370775602)) (node (node (lf 17044108140563) (lf 136350717116456) (lf 17044108140563) (lf 17044108140563)) (lf 3288670225) (lf 51132995510293) (lf 3457287)) (node (node (lf 10404369013426501148690) (lf 136353804124246) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254890043) (lf 14832804045) (lf 3408193))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 117111747322053) (lf 893035)) (node (node (lf 7674638256168252850312) (lf 109961766567966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532079) (lf 7315497029) (lf 8523800663)) (node (node (lf 87421443301523) (lf 12214362166) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 14564384967) (lf 3244315)) (node (node (lf 85837127663781805736280084) (lf 16912449643) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107765) (lf 2089119) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 56630687948871) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 1335363) (lf 15944596496389) (lf 15944596496389)) (lf 15906250925) (lf 5302181903) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 14564384981) (lf 3408169)) (node (lf 10805829787) (lf 4228341815) (lf 13134568226422340206628) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (lf 10805829777) (lf 860289795624386718) (lf 57731273498697)) (node (node (lf 7379454313395251101828) (lf 15771828248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 1071986469257216176)) (node (node (lf 99516339658901) (lf 17046986878) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 14027399313) (lf 3187075)) (node (node (lf 119309428007061) (lf 117661971955796) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297257) (lf 1810651) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 1614019) (lf 136904835915945)) (node (node (lf 43433863667727) (lf 126454307012636) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034107016) (lf 1925325) (lf 2039989)) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (lf 11879702673) (lf 12544200348022960848916) (lf 3244301)) (node (node (lf 120407060603027) (lf 15301697636) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 14832738461) (lf 3522881))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (lf 6641602578041397330052) (lf 125907571875973) (lf 1941739)) (node (node (lf 3422740499) (lf 126454441230366) (lf 3422740499) (lf 3422740499)) (lf 1053944579064430754) (lf 14832771277) (lf 7986667575)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674136125460) (lf 118761685827734) (lf 3522845)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810925) (lf 1144034166482518174) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 139647641436176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100616656707719) (lf 127008023060679) (lf 61029808201775)) (node (node (lf 46730922074117) (lf 14227767331) (lf 46730922074117) (lf 46730922074117)) (lf 15906349229) (lf 16040714439) (lf 68727732019293)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512780695877238806) (lf 136903762043081) (lf 3522857)) (node (lf 105014032031887) (lf 4228309023) (lf 1892455) (lf 3391835)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 10805780625) (lf 4228358177) (lf 57731273269289)) (node (node (lf 42333143965709) (lf 86871887822876) (lf 42333143965709) (lf 42333143965709)) (lf 101716705222823) (lf 8560262142083443769480) (lf 974947)) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (lf 16040452239) (lf 6107603027) (lf 3260675)) (node (node (lf 7969822190145161576596) (lf 15772319828) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 68725718605853) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 55528357404677) (lf 55530505183301) (lf 15638241449)) (node (node (lf 927837191354310790) (lf 139648446742556) (lf 927837191354310790) (lf 927837191354310790)) (lf 483375) (lf 1794243) (lf 1876181)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 11879653521) (lf 1761367) (lf 3277077)) (node (node (lf 981886983952621714) (lf 139653278580836) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 1794263) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 86871082516496) (lf 40133315338247) (lf 40133315338247)) (lf 30239724216359) (lf 8412670170696942895236) (lf 68726792429613)) (node (node (lf 84672462880915) (lf 138549069316126) (lf 84672462880915) (lf 84672462880915)) (lf 7315267629) (lf 15906611405) (lf 16711884985)) (node (node (lf 100615985488019) (lf 15772074038) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 48934106603545) (lf 3178789)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 1712289) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 10939990040) (lf 92919001325703) (lf 92919001325703)) (lf 127005875298439) (lf 8486430125394151096454) (lf 17114718439)) (node (node (lf 46732801187861) (lf 15301640227) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 14027448521) (lf 14020088513050138345532)) (node (node (lf 10330573015638421454856) (lf 16913031292) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015777091735) (lf 16711885013) (lf 3326251)) (node (lf 2214846493) (lf 8523341855) (lf 108203214755541699262988326) (lf 3318163))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 2214830097) (lf 69823216672799) (lf 130857454854310)) (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 99135754491495030974873608) (lf 140203773452495)) (node (node (lf 86321931657363) (lf 1335403) (lf 86321931657363) (lf 86321931657363)) (lf 4228243471) (lf 14027432137) (lf 17114718399)) (node (node (lf 101715631349911) (lf 125357748158536) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168982) (lf 16711884953) (lf 3522863))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 417827) (lf 401441) (lf 15638257893)) (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222821) (lf 745551) (lf 811091)) (node (node (lf 7822122132367603810436) (lf 126455112319016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288703017) (lf 1744981) (lf 3514795)) (node (node (lf 17044376608787) (lf 126458199326806) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 14832853205) (lf 3309885))) (node (node (node (lf 9597689991) (lf 3342715) (lf 9597689991) (lf 9597689991)) (lf 99517413531813) (lf 55531042021381) (lf 15638012073)) (node (node (lf 6493974569610265067656) (lf 100066161770526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532077) (lf 6241787981) (lf 8121147479)) (node (node (lf 47832447049751) (lf 136351522422836) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 103367511405016791359471638) (lf 3473689)) (node (node (lf 51129505521685) (lf 139653412798566) (lf 51129505521685) (lf 51129505521685)) (lf 68723570860061) (lf 1761439) (lf 3408201))) (node (node (node (lf 22541666164741) (lf 13087408144) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 56630687899719) (lf 16980484301)) (node (node (lf 29139004465171) (lf 12080930868) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238059478307602444) (lf 5436465223) (lf 8523833403)) (node (node (lf 7896026205551489900690) (lf 13423370312) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1499191) (lf 48933972287513) (lf 3309863)) (node (lf 10551816850933027127318) (lf 851282596235411612) (lf 55531981545509) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (lf 10805829789) (lf 140200551833775) (lf 130857387475110)) (node (node (lf 110511187435657) (lf 125354526933016) (lf 110511187435657) (lf 110511187435657)) (lf 10920688686960707141640) (lf 110514274869385) (lf 16040960177)) (node (node (lf 117108525670547) (lf 16912449571) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 14027432081) (lf 1040505)) (node (node (lf 101715631349909) (lf 136352864600136) (lf 101715631349909) (lf 101715631349909)) (lf 101717107974297) (lf 8255152219) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 581699) (lf 15638257865)) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 1695949) (lf 2072825)) (node (node (lf 30238247673875) (lf 138549740404776) (lf 30238247673875) (lf 30238247673875)) (lf 11215841098488869093392) (lf 12544200349672429731908) (lf 3178761)) (node (node (lf 87421711769747) (lf 138552827412566) (lf 87421711769747) (lf 87421711769747)) (lf 4228341811) (lf 16980353237) (lf 3440961))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 125906229469349) (lf 125907840344261) (lf 909419)) (node (node (lf 7674638256168252833928) (lf 116558836432926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925295) (lf 5167947789) (lf 8523800631)) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834773) (lf 14564384919) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 16913358972) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4094009373) (lf 17114554527) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 15771762704) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952352403462) (lf 56630687883271) (lf 9298226494919463764140)) (node (node (lf 29139004497941) (lf 1597603) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 14027448519) (lf 8389615725)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 14564384969) (lf 3424553)) (node (lf 10805829783) (lf 4228341791) (lf 13134550210374361710628) (lf 3490135)))) (node (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (lf 88521223381137) (lf 1144019321196298398) (lf 57731273498665)) (node (node (lf 7379454317793297612932) (lf 136349643374616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 130857723101360)) (node (node (lf 117108525703317) (lf 98967321215016) (lf 117108525703317) (lf 117108525703317)) (lf 11745419407) (lf 14027399313) (lf 3195139)) (node (node (lf 101715631349897) (lf 125358553464916) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297241) (lf 1810525) (lf 3473717))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (lf 55528894308389) (lf 1630403) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 10469859356) (lf 87420906365063) (lf 87420906365063)) (lf 385069) (lf 1695939) (lf 2072805)) (node (node (lf 47830836387863) (lf 13087703092) (lf 47830836387863) (lf 47830836387863)) (lf 97318390276241) (lf 12544200349672429617172) (lf 3522833)) (node (node (lf 120409073885339) (lf 15772450916) (lf 120409073885339) (lf 120409073885339)) (lf 12685107355) (lf 16980353181) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 8412490009117514285188) (lf 117111747289221) (lf 1958123)) (node (node (lf 82814444134824463330082835) (lf 10604077086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 15906513101) (lf 2039929)) (node (node (lf 100615582834823) (lf 125356540198966) (lf 100615582834823) (lf 100615582834823)) (lf 1387137825643986964) (lf 1777753) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 139654620758136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 1810593) (lf 3342667))) (node (node (node (lf 79791760605869319544422404) (lf 85772107743256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 127005875314855) (lf 118210990497927) (lf 13503584176538450182222)) (node (node (lf 46732801155093) (lf 14228414548) (lf 46732801155093) (lf 46732801155093)) (lf 15906218125) (lf 1695887) (lf 8389501021)) (node (node (lf 84628054144109948558278664) (lf 16643981379) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11437512784544503480342) (lf 119311441666201) (lf 3162411)) (node (lf 1318945) (lf 8523341879) (lf 57731273252903) (lf 3178845)))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (lf 725166411895472272) (lf 516157) (lf 66527500738633)) (node (node (lf 9887797112474236461060) (lf 10469269532) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121824393) (lf 8560262142083443753096) (lf 974931)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 5704933395) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 136353669906516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 68725718556749) (lf 3408183))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 55528894275589) (lf 55531042054213) (lf 136904835899593)) (node (node (lf 26939175837705) (lf 10603487262) (lf 26939175837705) (lf 26939175837705)) (lf 876603) (lf 1925339) (lf 1876149)) (node (node (lf 30238650327059) (lf 125356405981236) (lf 30238650327059) (lf 30238650327059)) (lf 797232803100295312) (lf 48934106488855) (lf 3211543)) (node (node (lf 1286173) (lf 15435915366) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 2089179) (lf 3342661))) (node (node (node (lf 22541666164743) (lf 10939924496) (lf 22541666164743) (lf 22541666164743)) (lf 56628003282983) (lf 8412670172895966150788) (lf 13429788191944845393964)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 14832738445) (lf 136904768684216)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 12685058213) (lf 66526426882121) (lf 3227941)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 120960776274080) (lf 3424597))) (node (node (node (lf 110511187370119) (lf 92369177608216) (lf 110511187370119) (lf 110511187370119)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 46732801122309) (lf 15302156388) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 14027448521) (lf 139104060407996)) (node (node (lf 10330573015638421438472) (lf 17046683715) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717107859607) (lf 14564368537) (lf 3391789)) (node (lf 18144022437905) (lf 34638576148511) (lf 108203214782563847118569510) (lf 3514795))))) (node (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 2214797329) (lf 105015911309471) (lf 1071984270166769830)) (node (node (lf 110511187370117) (lf 109961363914776) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 140203773452463)) (node (node (lf 99516071190675) (lf 1925283) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 14027432137) (lf 17114710206)) (node (node (lf 101715094462601) (lf 126457259802696) (lf 101715094462601) (lf 101715094462601)) (lf 101167352037526) (lf 136903761928345) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 811043) (lf 1441185969645944864) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222793) (lf 876623) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 11275165736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 26941055115281) (lf 51133264076869) (lf 3547567)) (node (node (lf 32437673631771) (lf 14362173526) (lf 32437673631771) (lf 32437673631771)) (lf 4228358203) (lf 16980353243) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 97926090784102505085681668) (lf 136904835670185)) (node (node (lf 7674566190327676371080) (lf 10603749406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925293) (lf 7315529805) (lf 8121147447)) (node (node (lf 47832446984199) (lf 138550545711156) (lf 47832446984199) (lf 47832446984199)) (lf 3691405331) (lf 12618104419557713690646) (lf 3490073)) (node (node (lf 51129237020685) (lf 16643981419) (lf 51129237020685) (lf 51129237020685)) (lf 4094074925) (lf 2089167) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 109960827043856) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137479) (lf 47833655336967) (lf 16980484269)) (node (node (lf 46731190509587) (lf 12214255651) (lf 46731190509587) (lf 46731190509587)) (lf 11879686309) (lf 7449747535) (lf 8255135803)) (node (node (lf 7896026202252887867526) (lf 14227767363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638307680279) (lf 66526426865689) (lf 3326247)) (node (lf 10551816850933027127310) (lf 1135011022429913260) (lf 57731139018789) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (lf 88521357598865) (lf 140200551833759) (lf 1908841)) (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929636) (lf 128106595147913) (lf 130857723298000)) (node (node (lf 117110136283283) (lf 16912769148) (lf 117110136283283) (lf 117110136283283)) (lf 11879702671) (lf 14027432081) (lf 1024121)) (node (node (lf 101715094446217) (lf 138551887888456) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297269) (lf 8255135771) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 680003) (lf 15638257833)) (node (node (lf 17043571204103) (lf 117658213859356) (lf 17043571204103) (lf 17043571204103)) (lf 8560118005452542083208) (lf 1679555) (lf 2040037)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 97318524493969) (lf 12544200349672429731860) (lf 3211529)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 14832803997) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 125905424130181) (lf 112713432342661) (lf 876643)) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (lf 1532067) (lf 7315628109) (lf 7986798679)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 119311441649815) (lf 3440925)) (node (node (lf 85837127663781805736230924) (lf 17046683755) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8389107757) (lf 17114521759) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 136349106503696) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 98531217785703672605851654) (lf 1957999)) (node (node (lf 46731190542357) (lf 13422362659) (lf 46731190542357) (lf 46731190542357)) (lf 11611185293) (lf 1712335) (lf 8389615709)) (node (node (lf 18143619768329) (lf 15301640259) (lf 18143619768329) (lf 18143619768329)) (lf 11437512784544503578662) (lf 16711885015) (lf 3457321)) (node (lf 87421577519247) (lf 8523341883) (lf 13134568226422339960868) (lf 3539287)))) (node (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (lf 10805813401) (lf 1144019321196232862) (lf 66527500755017)) (node (node (lf 15944059559941) (lf 138548666662936) (lf 15944059559941) (lf 15944059559941)) (lf 97318121824421) (lf 8560226109437932765320) (lf 130857454665904)) (node (node (lf 99516071190661) (lf 100066832859176) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 1712273) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 126458065109076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 68725718605909) (lf 3506485))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (lf 55528088969221) (lf 1613893) (lf 16712016101)) (node (node (lf 96217938927759) (lf 136349911810076) (lf 96217938927759) (lf 96217938927759)) (lf 483373) (lf 1794255) (lf 2072789)) (node (node (lf 30238247673863) (lf 109963242962996) (lf 30238247673863) (lf 30238247673863)) (lf 11879686313) (lf 121510330671253) (lf 3358995)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 1122313) (lf 83572547584016) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 8412670172896167502018) (lf 1941613)) (node (node (lf 10134659219) (lf 15771877406) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 14832738501) (lf 1693419988264484952)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 11363464594523139899412) (lf 48934106603593) (lf 3490079)) (node (node (lf 8117414157133615939732) (lf 139654889193596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 1777873) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 127004935774343) (lf 127007083520135) (lf 13503516619794991923246)) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 1712209) (lf 8389369917)) (node (node (lf 10330573015638421454868) (lf 16644595832) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 93696104730988573316399126) (lf 136903762043033) (lf 3244331)) (node (lf 18144022470681) (lf 4228243487) (lf 108203214782563847118798918) (lf 3277149)))) (node (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 516145) (lf 66527500738601)) (node (node (lf 9887797121270329483268) (lf 10940022812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104984289447) (lf 647245) (lf 974899)) (node (node (lf 117108525670533) (lf 116559507521576) (lf 117108525670533) (lf 117108525670533)) (lf 3288719401) (lf 6107619411) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 138552693194836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 833265998702641304) (lf 51132995575837) (lf 3473719))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 88253503491431971867082756) (lf 46734143692805) (lf 128108474212521)) (node (node (lf 82209907429036952849072140) (lf 10940039198) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 1745077)) (node (node (lf 47830836371475) (lf 126455917625396) (lf 47830836371475) (lf 47830836371475)) (lf 3691421747) (lf 12618104419557713788998) (lf 3277079)) (node (node (lf 33537051025429) (lf 15772467302) (lf 33537051025429) (lf 33537051025429)) (lf 4094124061) (lf 1794207) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 92368640737296) (lf 40133852209159) (lf 40133852209159)) (lf 30239321546759) (lf 1630279) (lf 16980484325)) (node (node (lf 15944596496403) (lf 11274616867) (lf 15944596496403) (lf 15944596496403)) (lf 3020201997) (lf 15906480269) (lf 8389615707)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (lf 12685058197) (lf 48934106505241) (lf 3309861)) (node (lf 1302559) (lf 103915996946589) (lf 6913040483) (lf 3473749))) (node (node (node (lf 110512261111943) (lf 98966247473176) (lf 110512261111943) (lf 110512261111943)) (lf 8486285992611741450374) (lf 1646665) (lf 16040911023)) (node (node (lf 83417800140907063963435012) (lf 15435874339) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243495) (lf 1712335) (lf 2089087)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (lf 105015642742935) (lf 136903762026697) (lf 3457325)) (node (lf 2214846489) (lf 69823216705591) (lf 128108608413863) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a374c6510dd1 0x94608e825107be 0x276608e824b06c5 0x74a4edc5190a85) (w 0x201a4eec2ed05de 0x1a742a049df9096 0x1ca43f285418a8e 0x27860bd87410a8f)) (q (w 0xcfc4f1c0f506a5 0x279e42887e493cb 0x21443cd49e98f86 0xdc44f6c74113d7) (w 0x27be07a833f02ee 0xe224f8c84b1091 0xb4c2068707062e 0x27ce37e83dd07c6))) (q (q (w 0x27d609d855b02ed 0x7540ee83b50375 0x27e64f3874093ef 0x1ac2af817b0a86) (w 0x17242df84be93f7 0x1a7c354854293fb 0x280619f837093ff 0x155c2974a03828a)) (q (w 0x21444274a058a32 0x155c0a28544909f 0x251a503c5190da6 0x1ae44e94a098d5a) (w 0x67a506c6b31417 0x177c2fb4a0f8422 0x16142c1898c9423 0x22542c088869427)))) (q (q (q (w 0x21443ec4a159426 0x286629f8a178fca 0x14c250dc84b0f55 0x287e29f8a1d942e) (w 0x20ae394882b0d55 0x24aa510c6470db9 0x2602511c3970736 0x1e4a512c5830afa)) (q (w 0x20a43f54793906e 0x27ac3c74a27902a 0x28ae20783849453 0x1822516c84b0fb5) (w 0x286c3c84a2f88e6 0xec40d54a31884e 0x11cc2a943b18b1e 0x1f7641b87dc8b1f))) (q (q (w 0x1d3e0e785330e9e 0x232a519c5831321 0xe744a24a358b06 0x2882511ca23122a) (w 0x144424d4a378732 0x1cf639e81489473 0xd6251dc9eb0f51 0x1e4e21387ad0f26)) (q (w 0xdba51ec6410db9 0x14e2182c3050602 0x1e6c1b74a3f8896 0x290e28885dc9483) (w 0x2822522c33f06a9 0x46c4ce4a098d66 0x197c37e4a47928a 0x1c9639287509493))))) (q (q (q (q (w 0x1d4635686b71339 0x292e35c86b71271 0x12ac3bc87fb0fa5 0x1ab44a24a4d857e) (w 0x9141b14a4f8d72 0xafc390877a94a3 0x294e02a82ae8ef7 0x17b252ac2730701)) (q (w 0x1b2c4ea4a578d4e 0x24541c8893094b3 0xe5c1c6891694b7 0xe444524a5b94b6) (w 0x134424d4a5d9142 0xb9c1694a5f8932 0x298e425879094c3 0x25de48589770029))) (q (q (w 0x2996493839112b1 0x299e1c8839d12b9 0x16dc534c6650df9 0x29ae3fe87968b6f) (w 0x29be1aa8a6d8fc2 0x29ce19f8a718a62 0x29d640488290fbd 0xb4a53bc5ed0a62)) (q (w 0x1aa42994a798812 0x1ff43f04a7b86ae 0x29fe32b86fc94fb 0x14c4540ca2d1069) (w 0x2a16428880e9507 0x2a262fd8a87900a 0xafa545c6a90a61 0x16542ee47798ef2)))) (q (q (q (w 0x2a3e2798688951b 0x12fa548c4d90d1d 0x1774278859309ae 0x199c19b86989527) (w 0x22fc4648014952b 0x8ac1c388e89193 0x5540a68014952f 0x66254cc97f12c2)) (q (w 0x155436e4a9b811a 0x2a7e02b849c953b 0x2a8643f838f1101 0x2a841ca839b1261) (w 0x212650d88489543 0x2a8e3c8884b0ed5 0x1eb2552c1110341 0x1fba3b6c76d106e))) (q (q (w 0x1eb63d185490e4e 0x1c5a553c6a906a5 0x43bb8aa99062 0x455487ce9557) (w 0xcfc1a84aa98956 0x1f6c42587c4955b 0x2ac619f836e955f 0xf8c1694ab38d9a)) (q (w 0x8d42f64ab587ba 0x1c7e390871e956f 0x201c29686a50bd1 0x1fb2390c7230fb6) (w 0x201e3d087238ffa 0x2aca55cc235051d 0x18842f64ab387ea 0xf2c4f24abb846a)))))) (q (q (q (q (q (w 0x2afe369853e957b 0x2afa560c3cb06a5 0xbac3474abf8a32 0x152c36e4ac38d2e) (w 0x280e3698a02958b 0x2b1e3478ac30cd9 0x2b26185829b04f9 0x1f22565c80706e5)) (q (w 0x1dc63b887c98ffa 0x14b23a4c7270e91 0x3bc4514acd887a 0x1f763ee884c959f) (w 0x1c5e38c87170001 0x5f238cc7291481 0x10f4455484d8e86 0x1aa42974a419162))) (q (q (w 0x13dc3474ad186aa 0x1a5c26a866c95a7 0x18842434ad58d22 0x10f449e4ad780de) (w 0x10f44a74ad9926e 0x1c9c3b94adb92aa 0x1e8e39387a28ee7 0x291256ec27105a5)) (q (w 0x1c9c3cc4adf81ea 0x1e6655582be8e4f 0xafa0b7c16f090d 0x1bc24347778eee) (w 0x1f3e3e784aa9557 0x2b861ef83d905a5 0x5f2571c6ad13ad 0x212c3a14ae580ae)))) (q (q (q (w 0x277c3b54ae78f22 0x2bae07a835495d3 0x1b34099840513dd 0x1f1e41487c695db) (w 0x14c2567c0f5159d 0x28b43a14aef955e 0x1c4c388800095e3 0x282411a89b88e23)) (q (w 0x279c3c747138d5e 0x1dbe414876e95e7 0x27e42a24af58e8a 0x1b4c09d89f515ef) (w 0x2b2c2a24af98a32 0x1b4c09d833f15f7 0x2bfe3938aea95fb 0x14bc580caf102ed))) (q (q (w 0x2c16578852e9607 0x2c1e110822515d5 0xdd2584c13702f5 0x2b22585c6d307e6) (w 0x286c3ed4ac98456 0xdd434f836c9437 0xdd609a88c486db 0x5f2586c6a90a89)) (q (w 0x18841484b0f81e2 0x1e6c1b94b11846a 0x29c06447298e52 0x1d1c53583528f37) (w 0x2c4e19c80c894d7 0x2c4258ac06f1621 0x1dc60378ad70ee2 0x1f0a58bc1ad01b5))))) (q (q (q (q (w 0x161c36e47c390a2 0x2c6e42887689633 0x2b5257dc6d315f5 0x66a58ec27d0582) (w 0xfcc5584b1f81ba 0x31618a80c49643 0x6821dac3b507cd 0x161c1ce8b238122)) (q (w 0x2c9e4038544964b 0x2c721bbc6d306ee 0xe7456486ad0d5e 0x27442c286dd072a) (w 0x13c423c4b1d8456 0x10d436e8ac50b0e 0xe541ce827c9653 0x2c7438383131652))) (q (q (w 0x1c1a58ec0550456 0x154115827d0626 0x24e42ad893a9653 0x28a41a94b2b90fe) (w 0xb141688ad4965b 0x172c20986ad0d5e 0x2b2459482710e0e 0x9c602a86010bfe)) (q (w 0x180413883790e0d 0x13c42c0847884e3 0x10d413886dd158a 0x2522138c5ff00aa) (w 0x1acc28c855b15fa 0x11cc4d786b11342 0x171446e437988be 0x14645908ac5935e)))) (q (q (q (w 0x1e743f085310d3a 0x1e443cb884b0ffa 0x159407a83cb13ca 0x275c4dd89a1087a) (w 0x264435686af0d62 0x1acc4a4437986f2 0x96444c896106f2 0x17fc3008b1d04e2)) (q (w 0x264421e877086f3 0x15542c089bb1342 0x1dc636e86af0d62 0xc7426c8a9f0519) (w 0x144434b868f158e 0xa3458a8990851b 0xd643c8884b0ed6 0x26841e5823501ea))) (q (q (w 0x1ac436d89d71376 0x1dc44e886ad0d5e 0x9d449786b31292 0x2c74138889906f2) (w 0x18042ff845f04b2 0xa3621b853884e3 0x20121bcc773051d 0x1a9c2f5477190a2)) (q (w 0x1354348479186aa 0xc5405d44d58d2e 0x1f862ad8af8862b 0x1c0a54fc06f0525) (w 0x14ba564c5f70d42 0x144c24a4af98b42 0x69c0d48a4c95fb 0xb041628416962b))))))) (q (q (q (q (q (q (w 0x189e3138608963b 0x2ca6002800302c5 0x154a557caaf0915 0x5744bb4b2f82ba) (w 0x276c50b852e9663 0x21443ec852e9667 0x276c56787e50b42 0x1ac449c8b2b0a32)) (q (w 0x2cd6451853b02da 0x20420bacb0502e9 0x1541c34b059096 0x27a42434b3780a6) (w 0x2cee189827e9673 0x2cea59ec049033d 0x154c1c38385166e 0x285c2a24b3b82b2))) (q (q (w 0x1ff440b85fa967f 0x29ea3f6c7ed0d4e 0x29ee07d83d50b42 0x1b3c2a287ed06ed) (w 0x1fb628285dc86ef 0x6a42c84b418b62 0x1f763ee86fa9687 0x17a25a2c6411315)) (q (w 0x6a40e54a7594ea 0x1fc4428874c968f 0x147c0d48b430396 0x250c4fe88c28e9b) (w 0x20a440a49fd926a 0x1f6e58287da902b 0x2cec582c159152d 0x2d0e2d985dc9677)))) (q (q (q (w 0x260258dcb1b101d 0x21c5524b498c82 0x2bc05887989697 0x7940f481a7034a) (w 0x1f6429641e983f2 0x1f7c3ca8a7a969b 0x154c2ff838694f7 0x2d3e09483868bff)) (q (w 0x66a404c8291011 0x1b725a8c19f004e 0x117c3044b538c56 0xe0a5abc25916ab) (w 0x279c4194b5984f2 0x9c014836296b7 0x6be0d781d696bb 0x67a540ca810a5d))) (q (q (w 0x1dc43f24b5f8ae2 0x10f42a285ed0ee3 0x29825b0c5df08ca 0x12c3044a61861a) (w 0x1c7e38f800096c7 0x72c0e780991629 0x9ec1c34b1583f2 0x2d9623285fc84f7)) (q (w 0xe0c341867b04fd 0x103453c4b678e0e 0x2da6337870694f3 0x7925b5c70b13a9) (w 0x1d54298852d0382 0x1fa442888370fb2 0x155c21e85430fca 0xc5c1c147558a32))))) (q (q (q (q (w 0xe1418983868fcb 0x2db62ef85f88fd3 0x5aa5b7c4770935 0x1eca0b5c0050006) (w 0x29e41c247b38f6a 0x2dce28b80cc96e3 0x11945bac5df0bf5 0x18b424d4b778d9e)) (q (w 0x157c4c64b798a22 0x5a4005816496f7 0x203c3e1848682cb 0x1f0e2ab89da82d3) (w 0x2be2407c8371025 0x2c12409c5590a32 0x1acc485483786ca 0x2df607d8af8960b))) (q (q (w 0x14fa599c5191665 0x1ed43ac4b7f88ca 0x28f62c08a3c8eb3 0x2de252cc6c514b1) (w 0x188c4c74b7988ee 0x28aa5c0c6d70e1e 0x5144af4b8382a6 0x10f44dc4b8591b6)) (q (w 0xbbc12a4b87931e 0x13418a4255805a 0x9561148254809b 0x11f218ac6550d11) (w 0x10d423d447d886a 0x11e621a847888f7 0x117222bc43308ad 0x10cc22c445d8866)))) (q (q (q (w 0x116e219845a88b3 0xa0213ec22b04f9 0x8ac13f42818456 0x19b6329866c84ff) (w 0x95a129c22904a5 0x195454742578452 0x1c4e35687128d13 0x2982547c38d1705)) (q (w 0x192c32e42298452 0x9a611182688cbb 0x9aa136c22304d9 0x8941a4426b8446) (w 0x112621584488693 0x8fa237c42d08dd 0x193433c423f8442 0x111e21584468cf3))) (q (q (w 0x19da33ac64d0ce9 0x193c2f046778c9a 0x90611082408bc3 0x2a62121c2210485) (w 0x184c5bb4a619226 0x2c2e0a28b0a9533 0x2b22549c4331525 0x1acc59a4ac98d92)) (q (w 0x2cee1b28b3a966b 0x25b0c6cf16c1 0x1c54000471d8e3a 0x638d80008e2b) (w 0x352021c72b0085 0x1dd415f40d58e6e 0x1c6e3be82e4857f 0xb92395c77f05c9)))))) (q (q (q (q (q (w 0x1e0c18442e58f02 0xc263c283088e6f 0xd223bac78b0691 0x1f2c25543498f1a) (w 0x1dfe3e684aa8efb 0x12aa3c0c7d10955 0x1f5425547838fa6 0x1e163f885908957)) (q (w 0x17822c8c7f30b21 0x20042f0478b9006 0x17863ff85e08f1b 0x1aaa3e5c82d0d55) (w 0x211437446ab905e 0x1ba642186e88f9b 0x1e1206ac85101a9 0x212c38d478590a2))) (q (q (w 0x164642585908e37 0x10a3e5c84b0f95 0x20a439540439052 0x1d1e3fe87468e57) (w 0x1d4a3abc7fd0ead 0x1ed439a47538f6a 0xb963da82e48e6b 0xafa184c7b50611)) (q (w 0x20fc3be42bf907e 0x178641f85e08efb 0x1dfa38ac8410e29 0x20c4398477f9082) (w 0x1d76418875c8e63 0x1ee23b1c8310ec5 0x20c43df47b59062 0x641280008f73)))) (q (q (q (w 0x1eea3c0c8250f01 0x1fec38e47bb8ff6 0x1e0e3fd87828e3b 0x523b3c7a70ecd) (w 0x10cc00a44b5896a 0x10a621480148867 0x5221ac4350029 0x12ec00a44af895e)) (q (w 0x1e9e48d80148977 0x523dfc9710029 0x25a400a47d192ca 0x1f564bd80148fa7) (w 0x523f8c97f0029 0x253400a47f392da 0x1ff64b980148ff7 0x523ffc8850029))) (q (q (w 0x219400a4801926a 0x5645480149007 0x12fa009c013097d 0x2425f482591da) (w 0x3e00784be8013 0x10a225fc9071049 0x89c3c5442991d6 0x1e36113878c8f17)) (q (w 0x1e9a2f0c2270bc1 0x23f43df47a791c2 0x1f4647887d08f7f 0x1f523e9c8f50fa5) (w 0x244c3f847d5921e 0x1fce47c87f28fe3 0x1ff23fdc8e90ff5 0x21ec3ff47fd9202))))) (q (q (q (q (w 0x200647288008fff 0x52401c85d1005 0x2cd45044015913e 0x20a63098b60904b) (w 0x109a3c8c2350f21 0x20b61f98a031476 0xd42417c2350bdd 0x2de2418c23514ae)) (q (w 0xf2c45c483f80fa 0x187c4c248418792 0xd043cc48438c46 0xd4c11988458686) (w 0x277c418484b86b2 0x4c4bb483194c6 0x21464e48009001e 0x21760aa814d0865))) (q (q (w 0x21960aa814d12ed 0x22161f9814506e1 0xdc244fc2750c11 0x28645be48a98f46) (w 0x1a3a474c4650a32 0x3a476c6610a16 0x1b5a483c5bd0b8e 0x126a48dc0fb1506)) (q (w 0x260249ac5110c8a 0x29324a6c5590aba 0x17b432582db0996 0x119449f49658bd6) (w 0x19ec3484969926e 0x119c38b496d8c5e 0x25c62a185410a42 0x25ce4dd843d1321)))) (q (q (q (w 0x25ee1fd83f312c1 0x25fe4c8861d1375 0x28ee387870d13ad 0x295e362855913b5) (w 0x2a0e4dc861d131d 0x25e22280970e9d 0x3561a181a501a9 0xabc1c184090451)) (q (w 0x2cd613a862f0562 0x23a62ab86cf11d1 0x280a416c3c91059 0xfcc5b0c33f165a) (w 0x5540a6880096ef 0x2e2613a860496f3 0x1edc2234b8b8cf6 0xd8c12a81dc971b))) (q (q (w 0x147428d8aa8971f 0x28b454583529723 0x98c3cc4b9394c6 0x964147425d84ba) (w 0x2e5e1308b6c972b 0xa3a5ccc3450f31 0xdc25cdc2230442 0x20e2096c12d068e)) (q (w 0x165453f4b9d8ede 0x38c0958176973f 0x1aa434e83708257 0x1d0451689eb0a5e) (w 0x2e8609981770e86 0x1cea5d1c6a906e1 0x9842fd473b8002 0x37e06f871c974b)))))))) (q (q (q (q (q (q (q (w 0x2e9e037843d0915 0x1fc25d4c25f06e5 0x2eae4e88009001e 0x4c602e813102f5) (w 0x88411385eb11f5 0x2ebe0b087f0975b 0x2cc25d8c1bb03b1 0x10ac2964b3182c2)) (q (w 0x206c32e4bb3885e 0x1f5a5dac64b0efa 0xb6c32e47d78efa 0x111c38f87bc976f) (w 0x17aa3dec42b0042 0x1a9c2fd4bb98c9e 0x40e39d81029777 0x2db239dc03f0bf5))) (q (q (w 0x5f217ec2fd05f2 0x20e25dec06501e6 0x177c36b85eb1012 0x110c5c848398d86) (w 0x2efe5d9852f0a6a 0x20f239dc03d0e75 0x18b45174bc18e92 0x1a5a517c991138a)) (q (w 0x177c2f44bc38cf6 0x132426785ee978b 0x133e26785e8978f 0x2f2631684730c05) (w 0x2f2e36185df0e75 0x2ee25bac6c316e9 0x1745844bb98c96 0x2f3600f82909613)))) (q (q (q (w 0x24009800f0f7d 0x2f463a38176979f 0xa52090c1210fa9 0x20ea57ac17d15ea) (w 0x19ec3054bd38f92 0x2f5604f81cc8c17 0x131e26184c70e41 0x1c86325864f0bd1)) (q (w 0x2e605c85030191 0x1812281c2590711 0xc943bc4bd78cf6 0x9e43024bd9863e) (w 0x3c3f94bdb8cfe 0x2f764d480130012 0x154a5efc67b0c05 0xa420b0c47502c2))) (q (q (w 0x146c296447584b2 0x2f8e3688b9697c3 0x122a5f2cb1b0525 0xa425f3c7450f8e) (w 0x177c13085ed15d2 0x11d6116847497d3 0x18545cb84e90bf5 0x2e5e13086d10bbe)) (q (w 0x18b45f5c4730935 0x4ac5de871697db 0x1e8c40c412b8262 0x5ec4f6836c8263) (w 0x1c6638c876893db 0x2eaa3b6c76d084d 0x27b25d5c9d10026 0x17ea5f7c3f30266))))) (q (q (q (q (w 0x177c368826117ca 0x277c2f44be58c2a 0x2e963688ba497e3 0x12725f9c3330191) (w 0x2fde2848bf5889e 0x297e52f845d0931 0x1824301831704f9 0x2fde0418bf697f3)) (q (w 0x2fee24d802b0925 0x12525fec45d0925 0x20e041844f0a12 0x2b1a284c45d0929) (w 0x2dc0644bff8d02 0x10443834c018666 0x300e22f849a8823 0x17a2602c0ef15f1))) (q (q (w 0xdc221dc43b0cb2 0xdba603c13307e6 0x302636883f104ca 0x302e27384e50bed) (w 0x322606c8210cf1 0x5da607c0cb004a 0xb8411f4c118e86 0x2e2e3178b8a847f)) (q (w 0x1bfc30182710c09 0x13c42a8847884e3 0x3640dd4c1380a6 0x439f8148982b) (w 0x1b7424885dc8293 0xb2c20c4491833e 0x13c423e4415882a 0x21c08b81a08833)))) (q (q (q (w 0x305e386892e8e7f 0x24a60cc70b125d 0x2cea60dc1270016 0x2cee0ac85ff8bfe) (w 0x11ea60eca7d0a65 0x154c2e08c1f8096 0x3c00480929843 0x2d8a611c5170a16)) (q (w 0x198434c4b638092 0xe1c024819c984b 0xc5c300827e984f 0x2040d0431780aa) (w 0x30ae0ac85529853 0x30b62a984f108f5 0x1dc1078151033d 0x30c60a28a56985f))) (q (q (w 0x30ce0cd80470341 0x112638887b70891 0x1f9261ac9e70f85 0x1b3c4ed47e58632) (w 0x30e612c8a98986f 0x14413f4c3b8706 0x30fe12c8380987b 0x1c7a620c2e11769)) (q (w 0x12ac4b8812f0272 0x289c2fb49718f9e 0x289c2fd4c438a82 0x311e3658b32988b) (w 0x72a624c43d14ed 0x16b437e4c4b8346 0x313628886988b5b 0x752627ca750a61)))))) (q (q (q (q (q (w 0x2e620f6c1ed03e2 0xdb41b8812d04ca 0x2e6609d854483e3 0xd4a628c6b112e9) (w 0x1c2c4be4c53867e 0x2a960428aa498ab 0x11ee323863308f5 0x25e2323c0ed02ed)) (q (w 0x16845d94c578d5a 0x316653683529767 0x47e08f84510a71 0x180a62dc70f12e9) (w 0x1a163428c5d88e2 0x25f262fc61f0bd9 0x1c3c4bc4c618b86 0x25f2632c6b718c7))) (q (q (w 0x2ac4fb4c678e1a 0x319e2e18c6693ef 0x24cc634c6b912f1 0x31b62ae853e98d7) (w 0xd4a637c6b712f1 0x2f4c36b4c7181f6 0x10ac11a8c5e97a7 0x2fec5fe4c5f8862)) (q (w 0x22a645487ee97fb 0x2ada639c6b712cd 0x203263ac4310856 0x1c9c4064c7786f2) (w 0x31ee4fc817698f3 0x151263ec4f10aa5 0x83c54d4c7f98f6 0x20ac3c78352841f)))) (q (q (q (w 0xcfc09983709537 0x280c36987ac9903 0x231c4b583f3028a 0x10bc21685cb0b86) (w 0x1acc4998c550f5b 0x31562028c80918f 0x2af2640c6431231 0x1d5c3d04c838e4e)) (q (w 0x301c1f981e5190b 0x231c62b4c878266 0x15cc2a948c79296 0x2d8c52f4c5780a2) (w 0x18c423b86b10d5e 0xfd41b84c898006 0x10bc07a85309917 0x19ec1384c8d8856))) (q (q (w 0x19ec3834c8f8c56 0x5ea649c3e91923 0xcec34b4c9580d6 0x32661e48352992f) (w 0x24cc38687ad12f9 0x252c46389750d72 0x252e63389748f5b 0x7960f28c8506e1)) (q (w 0x318a642c33f0f95 0x1eb646389750f5a 0x1b5a463c6b518c5 0x19ec3474c638c3e) (w 0x318e3638c629937 0x1b5a64ec0dd0331 0x31642984c9f8ab2 0x32863e5879c98b3))))) (q (q (q (q (w 0x1b72651c0910935 0xf2c1a84ca58c86 0x2fe462b8608994f 0x33262bc63108e6) (w 0x5e2654c50f0152 0x13f434b4af195e2 0x37426f81da9957 0x32be03e8198995b)) (q (w 0xe1a658c3e90711 0x9d46104cb384ea 0x30863d68159070e 0xaba65ac5110939) (w 0x1f40cf4cb784ea 0x231c35789749973 0x309e0aa8c269977 0x1b5a65ec2170335))) (q (q (w 0x2d6c2a24cbf906a 0x1b14217842d0dae 0x330e1a787ca9983 0x1b72662c5871441) (w 0x1eb41ca8cc78b0a 0x332423d85fe9993 0xe542a985c1166e 0x11ee3d681590b0a)) (q (w 0x229c4b182170921 0x14c42ca85a10aae 0x1614215842f0a66 0x1eb41ca86ad12f2) (w 0x25bc63a8c808923 0x85c45345ff8c1e 0x124406e80fb0336 0x12462c287ad072a)))) (q (q (q (w 0x15c4b18557090d 0x10b410b81a11696 0x16842994c758856 0x3206215842f01f6) (w 0x3204453811118e9 0x12440aa814d0852 0x17fc40587c914fa 0x1ab44bc85850c1e)) (q (w 0x25ac65d87ad072a 0x259c359893308f6 0x11ee2c286dd0d62 0x1272248c7ad072a) (w 0x258c48c85110122 0x32ec4b7861d0c3e 0xa522ffc49112ea 0x20343b98c758656))) (q (q (w 0x24644318c5f046a 0x25d402b8091011a 0x218e65d896f0922 0x25aa640c49118b5) (w 0x318636286c118c2 0x332e2488cc992ea 0x252a2ffc60f0bfd 0x2f4c243494b8922)) (q (w 0x15c43189630aba 0x12444ba842b085a 0x252c4b585ff1996 0x20d464f8c7290c7) (w 0xe4448c8c5f13be 0x32ec4b787ad033e 0x25e4665849112ea 0x252c4b585ff1902))))))) (q (q (q (q (q (q (w 0x156448d486390c6 0x85c45386b712ce 0x25d4215842f10c6 0x32044bc8ccb0922) (w 0x218e4a5896b0bfe 0x4a4660855918e5 0x17fc4a5896b10c6 0x32044bc849112ea)) (q (w 0x20cc4f3853e8bff 0x332c217842d10c7 0x17fc2b8896b0aaa 0x160c4b1861d0dae) (w 0x25d466585ff0aaa 0x124665d896f0922 0x12444998c8118d1 0xac017819c8923))) (q (q (w 0x86c61080928bff 0x2cbc0ce819b091a 0x12440ac85ff0852 0x12c61540938f5a) (w 0x156463289669297 0x31445e9cc6712d6 0x1abc51e845a9843 0x12440ac85ff1842)) (q (w 0x2f4c4ba83950aaa 0x28f44b14c218f5a 0x30844b589670aae 0x1eb45e98975072a) (w 0x2f4e5e989750d62 0x3086637870f18a1 0x25d2628c6310db9 0x319623d88c7918e)))) (q (q (q (w 0x319e2c18091033d 0x31aa634c47b1991 0x229c29880fb1766 0x6843f38217145a) (w 0x25ac015802f0a8a 0x10b4094815910ba 0x1eb4215842f11d6 0x30844b38bd30922)) (q (w 0x316a475c58318d2 0x2ece35c897908f6 0x2464453861f1235 0x6740cd8091042e) (w 0x25d45e9842b085e 0x25bc610896708f6 0x23ac2c18c6918ca 0xe1262dcbb31266))) (q (q (w 0x1914347897d0e0a 0x202462f89190e1a 0x316c06e85310fbe 0x13642688bb31266) (w 0x160c47585ff08ba 0x12443d6842b085e 0x259c23d897517a6 0x23ae632896f1842)) (q (w 0x24c0948cc112d5 0x258c30e8bd30bfe 0xc4b7847b12ea 0x3194475845b005e) (w 0x32fa049c4911842 0x317e62f8c5b93be 0x229c635c217032d 0x24cc660891b0252))))) (q (q (q (q (w 0x24c2b8896b1766 0x259c5e9842b085e 0x25d44b1861d18d2 0xbc015896f08f6) (w 0x308463288eb08b6 0x318462f402b8922 0x24641ca897517a6 0xac1c689330722)) (q (w 0xe5446340938f5a 0x9b2217c7ad0056 0x10bc4b7447b8ec6 0x94a049c093085f) (w 0x6cc06d425385de 0x24c30f842e8367 0xe541c889751232 0x267a015c7ad0056))) (q (q (w 0x24e4c789ad0aae 0xbbe4d186cf1361 0x124c5fd84d908b9 0x124607a89f4885f) (w 0x229e25684ff17fd 0x1f4a463c9ff06e5 0x266c00780090026 0x246653c870691d7)) (q (w 0x45c3e9491b866e 0x4443e94963820e 0x2a40ea49f5820a 0x33c3cc4bb38b66) (w 0xdbc604837307d6 0x19fc198869097a7 0x11f25ffc6fd156a 0x124c24e84f30096)))) (q (q (q (w 0xbc29b845c9843 0x11941438486805f 0xc0c13445379532 0x2882134c5f70bf6) (w 0x3f438f4c5f8726 0x4c3ff4c6181d2 0x31964498009001e 0x31a627d8505001d)) (q (w 0x1b4c637c9ff06e1 0x31ce4f389eb0276 0xd4a323c1f70c8d 0x8c0a44845908a) (w 0xd4c1ac833f0686 0x18a444f41498a56 0x51c5d482408c53 0x1de43bb871d0eba))) (q (q (w 0xb0416583e68ebb 0x2ea6272846e87cf 0x32061108225194d 0x5143d087230f85) (w 0x1ba2653c6d31406 0x2f0436b4cbb8f06 0x14644144cbf82ee 0x33060fd8cbe9053)) (q (w 0x884664c43d0bd9 0x1c344884ccb844e 0x2f065e0817c999b 0x1a4a667c61d11dd) (w 0x86c06546938a22 0x1a40be4cd18a2e 0x1c3c35c890c99a7 0x244266ac6b31212)))))) (q (q (q (q (q (w 0x4ec1b94cd78e16 0x11e266cc2250446 0x65a66dc60509e6 0x32aa66ec15500f6) (w 0x32044714cab8d02 0x1ac44844c8199aa 0x11e266fc8f30e1e 0x172c488427784ee)) (q (w 0x88c5908ab3117a 0x332a45eccd511c6 0x23ec47f8a99150e 0x190431b862b11de) (w 0x3202665c60f0446 0x22f645e879d14c6 0x337c2c28ccb0db9 0x239c3878909072a))) (q (q (w 0x1bbc29748bd917a 0x1e3c3cb882b14fa 0x3d41138225160e 0x156c28c8cd511c6) (w 0x89e66f88bd10f2 0x87c33d891b0d2d 0x23fc2888ccd1206 0x239c30e861111de)) (q (w 0x1b5c30789eb19b2 0x238c5838a63106a 0x23ea45ec55919aa 0x3206486891b8d6a) (w 0x320445e861f11bd 0x2c1c53188350dae 0x33544718559044e 0x246e30f891a917b)))) (q (q (q (w 0x1c9c5cd842106a1 0x246c64f883d0ee6 0x894113890d0442 0x2ac25cdccd511c6) (w 0x88c1c888e7083a 0x2eb2111ccd511c6 0x227435a85b514fe 0xd441aa83bb01f6)) (q (w 0x20f441a872713be 0x24341108225193e 0x239e66a88e3044e 0x32d25d6c5831485) (w 0x23bc0488ccb8b06 0x14c421b8c810c3a 0x197c5ff4c818c1e 0x185c30e88ff11f6))) (q (q (w 0x85c2da8bad11de 0x183c64080fb113a 0x87c5cd88df11ce 0x1564113890d1206) (w 0x21e428c8cd511c6 0x3ec44e421f917a 0x238c2ca85b50a5e 0xeec53f48bd99aa)) (q (w 0x23be2c18b2291cf 0x333a10fc21f1211 0x22f410b88fb175a 0x21e407d889d0d6a) (w 0x20cc58383550dae 0x884112821f0f1e 0x238c28c8227121a 0x87e484855919aa))))) (q (q (q (q (w 0x85c4778ccf11f5 0x246c46f82230d6a 0x21e406e80fb113a 0x2c1c1aa83510dae) (w 0x33544718221044a 0x28b43d18727106a 0x24242ac821f0fc6 0x24343568227121a)) (q (w 0x1adc479421f844e 0x87e113890d043e 0x2062110c0dd0519 0x2440cc42238e4e) (w 0x89e27785dc844b 0x2422146c6e30f95 0x1b2c48886c5191e 0x87e10f86cf11fe))) (q (q (w 0x23da43cca6d0a5d 0x243466b821f0b86 0x1e541a8489d8d5a 0xba419e48bd8ede) (w 0x199c33d891891bf 0x23ce33386fc91c7 0x23ee332850b0d31 0x87c47b85c31999)) (q (w 0x220a10fc89d1212 0x10c43c6402b8056 0x1e2e218878a8f1b 0xba218c4310bc1) (w 0x3234015402f89ae 0x220e08d89628bc3 0x2dd241fc583107d 0x18445e5489d8c22)))) (q (q (q (w 0x23fe3628c9e91ef 0x3372481c2191765 0x39406a49098722 0x2216369888481ab) (w 0x20e2416c1fb1059 0x2c61648398c22 0x24463698b98921b 0x20a2453c4b9114d)) (q (w 0x18845d348298aae 0x258e27f8c229237 0x25a583c1ff190d 0x18545f4409781f2) (w 0x231e36988c69647 0x2f8a5bac62f17fd 0x159448d4b998c2a 0x131e26284c69237))) (q (q (w 0x26c24b1c51112c5 0x21ba5cdc6190c3e 0x25da5d3c92b011e 0x2ada5d9c92b00fe) (w 0x3ac06f4ab78bbe 0x316c55b40df843e 0x14c2075c6c30c22 0x1f9c5bf4bcb9986)) (q (w 0x2fa65c9883497c7 0x1cec3cc4bff8dae 0xd4417d83a7019e 0x2ac41b9828f06aa) (w 0xcfc3d187730e4e 0xbee10f82610da2 0xbec14782d906a1 0x98419f87730e4e))))))))) (q (q (q (q (q (q (q (q (w 0xc1c38c828e85b3 0x984368861505fa 0x33c38e42fb9732 0x17b41b980210e76) (w 0x298c4ef89eb06aa 0x1eb419f876b0ed2 0x8d436885df06ca 0xe9e10f82610c2a)) (q (w 0x1c9c16c801906a9 0xb661b287ad067e 0x111c36f851d0d55 0x12042658bb70e3a) (w 0x17b42f58965003a 0xa3c01d82d9101a 0x1eec40d83a70522 0xd943d68779057e))) (q (q (w 0x98430a85fb172e 0xcfc17d85df0da2 0x87c5cc864d046a 0x1b9c29186aa857f) (w 0x111c5c886aa85f7 0x1f3c5da87b50dc2 0x2e321d3c21f0996 0xbec35587110a36)) (q (w 0xb6c15f83a70dce 0x17b42f584810996 0xd943d682d9101a 0xa3c5cc864d172e) (w 0x18542fd82910076 0x87c2ef86d104c2 0xe9e11e835485f7 0x155c21e8aaf0a59)))) (q (q (q (w 0x17414845238a32 0x87c22446ab84c6 0x199c19c86988893 0x1e6653683588e33) (w 0x1f1c40485370bd9 0x2b343ec87df150a 0x14de2ef85570a32 0x1ed64f589e7118d)) (q (w 0x157c290812f0a89 0x17b23ddc6cf08ca 0x276a463c35518f2 0x27024b2c17713f2) (w 0x17da557c6c50d9e 0x5e25c6c5df08ca 0x26d45e74b918276 0x275c54788da972f))) (q (q (w 0x2f3e4a3889712be 0x308e03d8273055d 0x49a616c61f125d 0x2aa2093c00b0006) (w 0x30dc29f812f08d6 0x11942a24aa9843e 0x4c41b94c5b8d9e 0xdca640c6d31532)) (q (w 0x3fa643c141068e 0x3fe10f87110e72 0x30a2646c2d70485 0x1ed44194c29822e) (w 0x327e2b0813b18c6 0x2d6e52b8b5b11fd 0x333636286c712a5 0x33344ae86d31355))))) (q (q (q (q (w 0x17a4170865c999b 0x1e42170c6a50bda 0x20f441a872713be 0x333e2b380f50dae) (w 0x1e600180790a11 0x278a284c7c108dd 0x140400449e38682 0x7fc0bd4cd58a1a)) (q (w 0x87c0f44cd7826a 0x2c5610f8b1483d3 0x972425c21f1095 0x87c388425d843e) (w 0x610f80008e23 0x1c7a38ac21f0e29 0x87c38b471f843e 0x1c7610f871c8e2f))) (q (q (w 0x1dea3bcc21f0ef1 0x87c3bb477b843e 0x2efe10f8bbe8eef 0x2f62526c21f1499) (w 0x87c0954bd9843e 0x40e10f81028257 0x7c23dec21f0f79 0x87c4b841f1843e)) (q (w 0x2f4e10f8bd292e3 0x21120a4c21f0291 0x87c6304845843e 0x87e10f875c98c3) (w 0x1d7603d82730561 0x3366082811112ed 0x32dc0428865070d 0xe444af4cdd84ea)))) (q (q (q (w 0x8d44904cdf912e 0x132c32e4ce19346 0x8d42ef8ab70bd6 0x1cb6388872c99c7) (w 0x1c743af4ce580e6 0x1abc4dc42418482 0x2efc2c68cba99cf 0x31225dfca2d0f96)) (q (w 0x4ec4b24c498bbe 0x141c3474cbb8da6 0x1c7c2554ce98cca 0x76c0f581dc99d7) (w 0x33b611a835483d7 0xaaa363c6c70dad 0x2712014c2b10052 0x22b2677c6c10d86))) (q (q (w 0xbcc0ee4cf181da 0x8ac56e4cf385ea 0x1fa267ac60715bb 0x156c4ed47e9871a) (w 0xd4c00f824099ef 0x31843c54cf986a2 0x1cf267dc46508ce 0x4d44b2473d8e2a)) (q (w 0xb2c1f24cfd83fe 0x33c07f4cff8582 0x31c61e48c7081ff 0x25344c185631325) (w 0x340e21c8cea9a03 0x204c29680f901ce 0x119c23085190aba 0x1b4c09d83709a0b)))))) (q (q (q (q (q (w 0x9d43064d07867e 0x1c9c5168ad09a13 0x1a3a568c83d106a 0x342e32986550a22) (w 0x1812686c5f11369 0x8d414a4d0f8c4a 0x181402a86029a23 0xde441e4d138caa)) (q (w 0x5641c3437998c6 0x1b5c5ce82929a2b 0x345e35b89cc973b 0x34660cf80d70341) (w 0x2b4268dc2611561 0x1ad42ca8b97046a 0x12f425c84b30dfa 0x7f40bd4ad18ca6))) (q (q (w 0x347607a817883fb 0x327a68fc6550e0d 0x9841494c9f84c2 0x3d456886d69a43) (w 0x1ae44cd89430ace 0xafa2d6c6530b5a 0x346c1a883ff05c6 0x27ac53186c9067e)) (q (w 0x277c2f58769150a 0x18542ef82350ed6 0xe0c61e838487ff 0x30f663b85ea95a3) (w 0x68263bc3ff051d 0x22f414a4d238232 0x1ed245ec235067e 0x1c7c28447b58276)))) (q (q (q (w 0x349611a89428a13 0x349e1b986a91221 0x262c5cb806d1a21 0x12cc307862d0c4a) (w 0x65a25ec4bd0972 0x14459e4d298222 0x26a45e4898a967b 0x2f2632a85590ac6)) (q (w 0x2732695c70d13a1 0x34be35b8d2d8e1e 0x2f265e48d319336 0x2722699c5170d1d) (w 0xa6c36e4bc99792 0x155432a86330c0a 0x18ac6994d359792 0xb1c5e48d35067a))) (q (q (w 0x2f2632982cd0caa 0xcf432986551a65 0x34de16682c71a6b 0x194c21b843d1a19) (w 0x34ae2e18d2a9a1b 0x34e669b862b1392 0x14fa68bc3cb1a2d 0x250c68b83510d52)) (q (w 0x146429f4d178d7e 0x1afc6928d169a77 0x24a422f8d3b1336 0x34b268bc9a9136a) (w 0x8d44a18d258d72 0x345c3068259051e 0x20cc3b9872713ce 0x26a436286d7107a))))) (q (q (q (q (w 0x2f2418e86551a72 0x18944da860f1252 0x2f2669b862b1392 0x274438385cb0825) (w 0x2e2632a8b889a2f 0x27325d1cba31221 0x274469bc70b0d5a 0x2f22138c65504e2)) (q (w 0x1c344e44d398c5e 0x15469c86049a7b 0x1b744e44d3f8caa 0x34e4302829b1a56) (w 0x11e42a58bc90caa 0x34222a5c4b91a7e 0x34e43034d098caa 0xa7c3014d2b8caa))) (q (q (w 0x34ae5e486551a56 0x345c38682711391 0x2e2416882cd0caa 0x2f24695854b0c5a) (w 0x152e0a98a0e84e3 0x218a5c4c0910b06 0x1adc36b899b0a32 0x262c2e189a90aba)) (q (w 0x170c4d484651a16 0x2734685898b0c2e 0x1b0c386870f13a2 0x33f2431c271137e) (w 0x1b742c2889301ea 0x26a446b84130726 0x170c4cd89430b96 0x195435886b30e0e)))) (q (q (q (w 0x218c4e482d1059a 0x172c1c984129793 0xb3432a87070dba 0x2f242aa8d1785a2) (w 0x345a5e4c8631392 0x2f2436789a90ade 0x218c4e48271137e 0x345e35989429793)) (q (w 0x2722695cb931021 0x2f244e888631a6e 0x98411a8c769793 0xd0c12e4c778c2a) (w 0x10f455b4d378682 0x1cb639680709a73 0xb341638bc91a69 0x34d6358899a9793))) (q (q (w 0x335c69fc5cb11ad 0x170c4d4855d00de 0xfa43834d418e92 0x2eec1b74d438caa) (w 0x1c3c35a89cc9777 0x235c09a8a569a8b 0x347c64f895b081e 0x9c44df8d2f1336)) (q (w 0x20cc4f385c31352 0x14bc0948c9c881f 0x1654698851914ae 0x86c2c1808d175a) (w 0x28b44f3840f1126 0x1b3c36b88351066 0x9c44df85c31352 0x103c2ac8d30881f))))))) (q (q (q (q (q (q (w 0xb1c494833d0c92 0x170c4d4860f059a 0x103e4da86d504e2 0x26a42ae86451315) (w 0x119469d48d78b86 0x34bc4cd86451316 0x235c36b883313ce 0x1b3c5e4860f081e)) (q (w 0x9c44df85c31352 0x1dc469c48d79a8a 0x14644a187718a7e 0x1ac44cd86b30aae) (w 0x26a452bc4650d9e 0x7fc09a89e0993b 0x2d1464e89b4993f 0x272432189290c6e))) (q (q (w 0x9c44df85c311ae 0x295a46bcbc90c1e 0x18dc4da89290c1e 0x9c44df8bc9168a) (w 0xe540ac838094af 0x171463b841712b6 0xc7416886b31286 0x235c4e88271137e)) (q (w 0xb3431b89b51252 0xb4652b89a91792 0x1dac4ef8d391a69 0x26fc18e8235052a) (w 0x18dc4da860f04e2 0x24a4168889300de 0x190c68b8bc9168a 0x97414742d19792)))) (q (q (q (w 0x27441688d3c94af 0x170c4d442d191ae 0x1c344e8855911af 0x12414e827e9793) (w 0x2f265e48d30853b 0x24d419e807904fd 0xb1c2f1889d08be 0xa7412c89bf0966)) (q (w 0x34bc166827105a2 0x11944c540798a22 0xa762b885831352 0x235a259cd451369) (w 0x1e464ec98b08ca 0x20cc542889d053a 0x96425986110dae 0x9c44df86c305a2))) (q (q (w 0xa7638689d11792 0x34bc36a85c30b11 0x12ce14e870d13a2 0x347e25986391a15) (w 0xb44685829f081d 0x347c259870d13a2 0x1e464e889c881f 0x184436b8833150a)) (q (w 0x26fc36182d104b2 0x1c344e88bc904e2 0x350441e4079881e 0x18e436b89291316) (w 0x26d4431860f053e 0x274414e889300f2 0x26fc36182d10e1a 0x272203ccbc904e2))))) (q (q (q (q (w 0x272214ec0790d66 0xa6c14f8079198e 0x34ac54c440f85a2 0x96413889bf1a1a) (w 0x26d41688297053e 0x1ab44e683cb0d5e 0x2724358899b01ea 0x224c14e894300f2)) (q (w 0x16044c5429d881e 0x155403c89c9053a 0xa6c03c89c90dba 0x26a214ec2d1053e) (w 0x272436e829d0ade 0xb4414d829f00f2 0x34e45748ab8853b 0x183c31b8b45136a))) (q (q (w 0x96413889bf063a 0x24a403c89c905a2 0x186c29b4271853a 0x266c1388d16853f) (w 0x34cc03c89c90d62 0x1954163829d067a 0x2db203cc653059a 0x1a42138cab91636)) (q (w 0xa76329865500f2 0x9a6134871d0ec9 0x26a2163c8090bd1 0x11944ad88931856) (w 0x1214591891b08be 0x21b4405806d0f92 0x13dc28b8ab7046a 0x190c34a843d1252)))) (q (q (q (w 0x1e43298655168a 0x2e4a166c29d0c1e 0xa72168c56501ea 0x345a207c9290c86) (w 0x120c3e289df1a72 0x1ac44cd843d0aae 0x103c30789a908ca 0x26d431589bf168a)) (q (w 0x1a5427b829d0c6e 0x103e03c86530caa 0x15bc35982cd1285 0x26fc20786b11336) (w 0xa7431b89b50c56 0xb365148350853b 0xb32207c23506a1 0x8fc2f442cd846a))) (q (q (w 0xd041a8423f8bda 0x3d421e8b92890b 0x10f42cb8be08967 0x202e12e85fa8a6f) (w 0xa52431c71d17b1 0x13e248dc231064a 0x11142f644f98fae 0x145c4364237846e)) (q (w 0x14444c547d7840e 0x2ba614e89c90ad2 0x2c6e14e870f1391 0x109a5a2c29d1a79) (w 0x16b441e83bb0f66 0x26a44cd86c511fe 0x27446a185c30d6e 0x145c436832b168a)))))) (q (q (q (q (q (w 0x2c6c4e6829d1392 0x1f5c348860f1252 0x1e432986550d2a 0x1adc4cd45ad9126) (w 0x21b4035848b087a 0x1f2457484f70a2e 0x26d436186d71076 0x18ec574898b137e)) (q (w 0x1a5430786450c5e 0x2c6c4e685ad0d22 0x272403c86530caa 0x2ffa2d6c893053a) (w 0x97c38b47d781ea 0x4e438f48938eee 0xe2c1c249a9825e 0xec01c8d26936b))) (q (q (w 0xfbc3bc49cd8276 0x11944df43ef87f2 0xcac03684bd0912 0x145c4a6898b10da) (w 0x1a5435b84f70a22 0x1e432986550d22 0x27221fcc29d1392 0x1a52244c29d1a4a)) (q (w 0x1e432986550bae 0x175e0488934897b 0x34244df84651316 0x14fc22f83f91252) (w 0x20ec3b989e70f92 0x156447f883d1066 0x16b435b899b0a32 0x34b414e89c90d8a)))) (q (q (q (w 0xfe614e89c91286 0x20f43d188851a7d 0x272435b899b11fe 0x256c696833f053a) (w 0x250c5a289d107f2 0x12f414e89c90912 0xfe65a289d111ae 0x195430b86931315)) (q (w 0xa744e480790ca6 0x11e203cc3f90c1e 0x344c25c853b1a16 0x195403c89bf0c06) (w 0x274446b83f90c1e 0x1a842fc4079968a 0xfe60428d28853b 0x17e2244c1470e2d))) (q (q (w 0xa3a17fc2ff060e 0xa42183c7730a06 0xb6611a85df05b2 0x5e225cc0fd0e2d) (w 0xa4a25ec05d0272 0x16b6237803b0082 0x2d6c29f803f01fd 0x279c2ac85190d8a)) (q (w 0x194e01588ff1066 0x1b140ff8135197d 0x1a4e224852c8cab 0x26a438f846d0a89) (w 0x110c267852c90db 0xaf43ba882a899f 0x13a433c42bd8ca2 0x20e41428b6d113a))))) (q (q (q (q (w 0xbf440f8827176e 0x236c2e58a3a8eeb 0x1634415489d8d72 0x2ee41438b6c91af) (w 0x1c3c4e149298c9a 0x253610380729287 0x1e063c087f70b45 0x14fa3fbc511092d)) (q (w 0x12942d1495b88be 0x1f043fc85ad1317 0x168c252846e8b5b 0x26a410187c10ff2) (w 0x15c0bc817d0272 0x24b24cdc45f0fee 0x172c4eb49bf8d72 0x274635c89c991b6))) (q (q (w 0x22765ad81351139 0x2272574c64f0579 0x1934675489d8e1e 0x2c6e1308b99190e) (w 0x279c5a2c13b19ed 0x1b1447f88331793 0x32761f881f097ff 0x9b21d6c3ad0691)) (q (w 0x3426148829505f2 0x26a438f805d02f1 0x343602082909a17 0xd225a2c6c51689) (w 0x34244158243056e 0x25c43b0875f0b1a 0x1c743c5806f08c2 0x4ec4d484490e2a)))) (q (q (q (w 0x14fc2168139025e 0xa524b8c4c913ce 0x740118bbd084a 0x457489709a27) (w 0x10b409c812f0276 0x9b24b8c9e70a7e 0x32341218293056a 0x11942244d179a12)) (q (w 0x10b409c812f12e2 0x25c626489e70a7e 0x1c743b0875f1a2d 0x1af45c34d1f8e2a) (w 0x32341484d258d72 0x14243af82611a42 0x1ae44c74d278e3a 0xa4464682929a53))) (q (q (w 0x7424084489a57 0xd641e38ce29a5b 0x28ac4a44d2f846a 0x1c3469789311186) (w 0x10b42d184a50a12 0x8d437c83589a5f 0x1c3c6974ccf999e 0x4a44ef8727087a)) (q (w 0x132409a81390276 0x20d4516852f0a62 0x10b4685881f0ff2 0x279c28c86c50a7e) (w 0x1d245ad812f1066 0x6f42ac88ff107a 0x255435a895e9a63 0x2a7c12c83871a67)))))))) (q (q (q (q (q (q (q (w 0x1634415834117b2 0x1fe409485a30952 0x1e343a481bd1a16 0x4bc22484650e3a) (w 0x279c29f842d0272 0x14bc4b8813b0992 0x1dcc41a8a2d0a62 0x2d6c47f8833107a)) (q (w 0x1c3c36285190ab2 0x24a425549719a62 0x2a1441a89df0a12 0x2522494c42d1066) (w 0xd6254fc8c30b96 0x2a7c698c2350792 0x277c3938d2f0e1a 0x132409a813b0252))) (q (q (w 0x207c3fc81390a5e 0x1b1429f842d1a16 0x2d6c097883313ce 0x14c421e883d0e92) (w 0x23fc41a8a2d0a32 0x333c4514d0b8ab2 0x1c9c3628d0b1026 0x14642ac852f107a)) (q (w 0x25c447f8835145a 0x333e38688ba9027 0x5f4101889b0b96 0x1d244b888131a5a) (w 0x4d409c812f107a 0x1b1429f842d16b6 0x14c4264883313ce 0x28b428c85590a5e)))) (q (q (q (w 0x14c468988ff106a 0x1dcc3a485590a32 0x23fc41a8a2d107a 0x3d43868a9e9027) (w 0x2d6c09a83a31026 0x204e36a816d113a 0x168a4b8c0131001 0x1ad44a34d0b8952)) (q (w 0x11842554d13927a 0xf1c11c83589a5f 0xe8c5158c169a6b 0x230409d89170252) (w 0x5b444e8b5b026a 0x2532409c8130daa 0x1ae444b489d8076 0x2eb4694494d90fe))) (q (q (w 0xea460bc42703ea 0x1c7c1d683490eea 0x177c41580d30e3a 0x4fc4e84349950a) (w 0x165401583490a12 0x279c29f803f0992 0x305a1a4c94d0d8a 0x2f64147823107ae)) (q (w 0x9844158367068a 0x1c7428487a50bbe 0x165401583490282 0x1b144f3853f007e) (w 0x244b84349929a 0x89c2ee8b4118d2 0x251c4518583042e 0x165c4a6834915b2))))) (q (q (q (q (w 0x12942c5858d0b32 0x2d6c40985590a32 0x20f43b987b31066 0x11142f1859511fe) (w 0x21da1a4c079087a 0xeb609f83a98b96 0x1ae41ebc70f112d 0x25c640987a590fe)) (q (w 0x305e46585cb1321 0x20e40fa8285084d 0x19e432e8bad16da 0xaec1df83af182e) (w 0x177c4158bbf056e 0x34c09f846f0b46 0x1ee43fa881b1042 0x1f3c3be877f0e3e))) (q (q (w 0x1ecc01586c50956 0x16544198a85107a 0x111401f852f0992 0x20d45168531087a) (w 0xaee2ac851911fe 0xe341c3822b16e1 0x1444249446f80f2 0x206e2c187b98c5a)) (q (w 0x69c0e18bd9084d 0x1fd42d181fb03ce 0xe1438e871107d2 0x257c5e7838d027e) (w 0x4a4409802b0d72 0x132441e87590f66 0x20cc4f3853f007e 0x1464362855911fe)))) (q (q (q (w 0x70e1a4844516b6 0x844249862d11a5 0x1fd62c18bad0a22 0x275c410c5cb1709) (w 0x13ac0e183650d72 0x14c41a489710576 0x1c3441a8a2d0a5e 0x279c29f881316b6)) (q (w 0x1b142ac88ff1066 0x1ee449f41c38a32 0x2a7a15dc45f08d6 0xaec255871f027e) (w 0xac0e18ad90b06 0xfc26484371026 0x1b1441989e70a7e 0xd2422285e316b6))) (q (q (w 0x28b429785310e1a 0x14642ac88ff106a 0x1ee44e241c392e2 0x178c21b8a3312e6) (w 0x2a3c46542bb887a 0xf7c5c74349929e 0x70e38781c292e3 0x415e8b1b0a11)) (q (w 0x12a4327882b01a6 0x10f40e18651094e 0x1e8c409802b088a 0x14c42648a85107a) (w 0xfc41a8a2d0a5e 0x23fc41989e70a7e 0x2d6c28c86c50ab2 0x1d6c3b18d168387)))))) (q (q (q (q (q (w 0x34aa15ec77d0f9e 0x345a254c82b06d2 0x10c43c5875b0ece 0x2f3c35c8a9e8863) (w 0xfc2248141027e 0xaf23b1c4c90056 0x34c218882b0b1a 0x163425440d39a3e)) (q (w 0x1c74255878b0ebe 0x119406981410e3e 0x14643b184610902 0x34e01f84c90056) (w 0x34cc15ec38d070d 0x10c614882590252 0x98435c87f5131d 0xa4468984311862))) (q (q (w 0x34c21f801d0046 0x165441e877316b6 0x279c29f845f086e 0x1b142ac88ff1066) (w 0x33aa069c70d0a32 0x83a218c43f08c2 0x1c3c06944a98b06 0x20d4516852f0a62)) (q (w 0x1e9428c855911fe 0x272a069c8130386 0x1d8e4d986b50e1e 0x1dda069c1c301a6) (w 0x167c67541c388f6 0x2f3223dc0f90b32 0x7c14a47678032 0x33cc34a477d8032)))) (q (q (q (w 0x8641c4870514f2 0x220443a88570a2e 0x1fd603c887b1132 0x1c3c58dc2bd12bd) (w 0x118427c848a971f 0x1ae45c787f489f3 0xa4418e832b04b2 0x194c00c801f0efa)) (q (w 0x2d6c094859501ba 0x1fd647f883d0ee6 0x2f6414980bf00e1 0x79c1fb83ed04da) (w 0x1394275846108d6 0x1cbc3b08ae908f6 0x1cf438a871d0002 0x3e40e281c70382))) (q (q (w 0x1dcc067802b0fea 0xfc41e87350eb2 0x23fc41989e70a7e 0x2d6c28c86c50ab2) (w 0x71e2e5889a80e3 0x26423fac3a91131 0x165c27c8a33041e 0x275c43988dd0b3a)) (q (w 0x172c46d420f939e 0x2e3e2e588ca9467 0x2efe328864f1055 0x85c5e6cbad171d) (w 0x16742cb8bbf09f2 0x1fd410781c71466 0xa4419583690d72 0x194c00c801f0efa))))) (q (q (q (q (w 0x14ac2ca80dd0056 0x20f43b98b5b0252 0x156429f883b0f92 0x1c461885190d8a) (w 0x83e47f883313ce 0x13e6108821b10b5 0x1ddc118846b0f15 0x2efc147882b08f6)) (q (w 0xfc41b3836b0dd2 0x71428c842707d6 0x1c7c2d085990392 0x33c07c871d0e2e) (w 0x16844e841c5807e 0x1c340388c31041e 0x20cc4f380d31026 0x1d84684407191fe))) (q (q (w 0x1ba62c1898e8393 0xd62190c3210eed 0x124a3bec22f078e 0x1e2e2c185110c72) (w 0xd64171c2e30cb9 0x34224e8c2350f22 0x2b6a5e7c48108ca 0x238c4f94adb8d6a)) (q (w 0x26ec47e88b11362 0x2b6c35a88e380f2 0x345e3128bde9863 0x347e4eb89b91386) (w 0x10c42cc85971862 0x8d4224847f08ca 0x34a622f84c90b2a 0x2f3c37b89d10891)))) (q (q (q (w 0x207c3b08d2906b2 0x4a4015871f0e2a 0x277c41e87270ee6 0x28b429785310992) (w 0x279c29f803f106a 0x1b142ac88ff1066 0x2342694cb5b0a32 0x2924699c9bb0b96)) (q (w 0x8d41dd86f71392 0xd0c09f835506a6 0x108414a49c98b2a 0x34a4119801d06b2) (w 0x28b429785311392 0x1c9c28c8559106a 0x2d6c47f883d0ee6 0x192c3c887629393))) (q (q (w 0x277c41e87271392 0x204c06988ff106a 0x804213464b8e1a 0x1ddc14983f70e5a) (w 0xac38e871717b2 0x1ad447189548ec7 0x3ec2328d1f11c7 0x1d8a4e4c70f08be)) (q (w 0x26123b1c02b04ba 0x22c410b888d175a 0x2eb2524c6b5111a 0x22e44c78d1f842e) (w 0x8d44e48a49112e 0x1c3c2ca812901f6 0x270c312860a9393 0x238c4eb89b91a53))))))) (q (q (q (q (q (q (w 0xd045ec828f04b2 0x16343e648e38e1e 0x238c1a8882b077a 0x1464362846519f6) (w 0x1c9c3b9883301f6 0x318422f88ff107a 0x165407480fd0e3a 0xc1c4af48e38e1e)) (q (w 0x80421383e91492 0xd345ec82950e5a 0x1c743b987b30682 0x16b2183c70f0056) (w 0xa3c12e8509093e 0xd4421083c7077a 0x3f407d88e3060e 0x20f4393877301d2))) (q (q (w 0x16540158c6111fe 0xb8c41843078e1e 0x27241838bc70bde 0x23fc41a89df0252) (w 0x207c07480fd0e7a 0x14ac015803f18c2 0x128c68542e38e1e 0x1fe407d870f05c6)) (q (w 0xb8e015803f18c2 0xc1e2ce85970f9d 0x1822190c3270641 0x1c3c4dc89c30c4a) (w 0x16b62da88b0864f 0x9641938c310d6a 0x20ac3738bd90526 0x120467d84390f9e)))) (q (q (q (w 0x1b1423f846108ca 0x1dcc41980fb0a32 0xd3c22f88ff107a 0x238e2da88aa864f) (w 0x238c32f86390be1 0x16b61168a490b5a 0x225c4dc878b131d 0x4a407d83270b5a)) (q (w 0x3a438e871708be 0x10dc015803f01fa 0x20d451682e30a5a 0x1c3c2ac851911fe) (w 0x2f6438d8762864f 0xac38e8341069a 0xf1c1de8a568b5b 0x14242d683510842))) (q (q (w 0x112424f84cb099a 0x1dcc3d98327179e 0x1d8439e883d0e4e 0x3a407e803f0e2a) (w 0x28b4171852d0056 0x156428c88ff106a 0x26cc35a89ca864f 0x1642193c70f064e)) (q (w 0x11ac213892903c2 0xad4396826d0402 0x2f6432e8295051e 0x1a9c1a0834d0bd6) (w 0x20f43b987b30d46 0x1d8440f871d0e7a 0x2ee4015803f0e2a 0xd3641a89df046a))))) (q (q (q (q (w 0x1cb45d48301017d 0xa3c67180a10eee 0x108c1e383bd052a 0x2ee41a683510842) (w 0xc9c11a843d0886 0x1c9c3b980fb0e1e 0x1f044ef883d0e6a 0x1c5c3998c61103e)) (q (w 0xac07e80e9007e 0x279c29f82e30a5a 0x28b45ad86c51066 0x156428c88ff106a) (w 0xbe439682908143 0xac38b87770642 0xc9e1e1848485c7 0x2821a6c72d1a11))) (q (q (w 0x286325870d1026 0x732242c0711a25 0xb7c0f0c42703c2 0x7ec1218c8d079a) (w 0xf341df825c8b23 0x1cb405f81e3084e 0x7ec0158295051e 0x2f640d381cc817f)) (q (w 0x133428480bf0842 0x2f3c224849f0986 0x1d843af8ae90b22 0x1c5438e800103f6) (w 0x14b401080ff0e7a 0x284409802b090a 0x1ecc32580cf0e1e 0x20f439a87530ee6)))) (q (q (q (w 0x14fc01f8835145a 0x156447f883313ce 0x2fe5ad85190d8a 0x11ac0f38c93127d) (w 0x70423d894909d6 0x1c34409802b00e2 0xfc41e8759019e 0x23fc41989e70a7e)) (q (w 0x2d6c28c86c50ab2 0xfb41fb87768383 0xc04396829283c7 0x6fc3bb81e70162) (w 0x78c0fd8427077e 0x2f52058c02b0e2e 0x10845ec832b034e 0x14b456684430162))) (q (q (w 0x7ec3998ae90382 0x1cf438b871d0002 0xac00f823101fe 0x192c06780a11026) (w 0x1d4c3ac87730f66 0xfc41a8a2d107a 0x23fc41989e70a7e 0x2d6c28c86c50ab2)) (q (w 0x33444304001817e 0xa3c02b831d0656 0x183412c804d0522 0x177c2e3893f0cf6) (w 0x252443f85ed0b96 0x1c3440980710a56 0x20f43b980a10c96 0x14fc22f883513be)))))) (q (q (q (q (q (w 0x156447f883313ce 0x405f85190d8a 0xf3404c81e0803f 0xac14a80b10e5a) (w 0xd32038c1fb019e 0x1d84038832b0eea 0x3fc39e871f0e2a 0x14b456680210886)) (q (w 0x2fc0008bb9003e 0x279c542853f007e 0x1d643a98a2d13be 0x20cc06787b30ee6) (w 0x23fc5ad883d106a 0x156428c86c50e1e 0x192c38688130056 0xf1437d40018142))) (q (q (w 0x206c49f401f8dc2 0x262a038c43715b2 0xb8c14740a1893e 0x235a058c02b04ba) (w 0x8d426484310f1a 0x1564522852f0a62 0x1b1428c833f177e 0xa1c24540bf88ca)) (q (w 0x168c1f584c51562 0x33ec415858d0f9a 0x1fe419f8519046a 0x96c3bb40cf8a56) (w 0x10841e383bd051e 0xc2207fc33f06a2 0x2f641f8825b060a 0x10e421886e7043e)))) (q (q (q (w 0x33c67d852d1056 0x11842328675017e 0x20d451687a30ab2 0x20cc5df883b0f92) (w 0x209c38e86c50a32 0x20f43938c710e3e 0x8bc11a833f11fe 0x14c42648448817f)) (q (w 0x9845e940cf8a5e 0x127c05086928383 0x2fc06781c10a12 0x31c407f8235045e) (w 0x1dcc3d185590e1e 0x20d4516883d0e4e 0x23fc419833f177e 0x1fe438b86c50a32))) (q (q (w 0xeac3e640bf8e3e 0xac05f40ff8b1a 0x2fe0a381411026 0x2fc07e82331489) (w 0x2fe47f883d0e4e 0x34a20f0c6b513ad 0x34cc0f0845f0d6a 0x14b4240829304b2)) (q (w 0x90c64682b908f6 0x1dcc0a285590a32 0x23fc41a8a2d107a 0x50438e84610ebe) (w 0x11ea0f3c465028e 0x12041b4852d177e 0x20aa10fc295051e 0x27c1b481cd0762))))) (q (q (q (w 0x14b424084390522 0x10841958425090a 0x1d2c3998753028a 0x119438e878d0e2e) (w 0x194c23081e7043e 0x14fc38680bf01a6 0x1dcc41a8a2d13ce 0x20cc0a08147107a)) (q (w 0xac0008b5b11fe 0x1b1428c85591026 0x1dcc0f3821f064a 0x194c41a8a2d107a) (w 0x51c38680bf01a6 0x2d6c0a088130056 0x20cc4f3853f08c2 0x1b142ac800111fe))) (w 0x9f8a32 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,50779349004302458756186153),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,14020088505352482938909),(20,8560118009301034123397),(21,548888),(23,125359158239381),(33,128450951049373550557331463),(38,113260906135695),(56,564560506383721302857372704820),(60,235),(65,7969916788280344584325),(73,9298122900031526633561),(75,2048751176628746425861783922286597),(79,27916303229887011406225199252812144644),(80,1567320846287626268),(88,27038962371691806019827908198121344988148683292676),(92,7637744768021773295756),(95,228690688366233339739682294446672920780823),(98,53199193175658590463164552),(103,462800636147486141472262206144633223823364),(105,415984427043245742130542747668),(106,124824616379946375282081811),(111,14942159953224739758086),(117,36573806527533662142373929),(127,15053110685878018875453),(129,207993875794555023565875363844),(143,8117540287063193264261),(144,76170185763930494244798588),(147,954862087519248519),(149,8052809885671217246535492279984153),(150,11437512784544503373843),(152,2941239),(164,419243330046222858619203263263967698673670),(176,972895730502393991),(178,963870386419859607),(180,108504929629537204097810440),(181,963870386419851397),(183,6652887868124980829597840403800087),(186,1866199586675566982899421140910088),(215,66497856896837421320347796),(217,986374640124461203),(224,3456776136663793465656812243666799677413572612),(225,262474118076966323544475885574),(226,169914416738426129313830227890542074906815578813195683529348014101),(227,140198201770012),(228,7951437456570546440298380358909958),(240,139653345689724),(241,1783483730783207455),(242,292172589650920817312087097366),(244,47522050948155554692703369871835144196),(245,8117414156583860076684),(246,8117283551094752051340),(248,3456776136663793465658928048318557219538911236),(254,84628054139606348930883592),(263,2018388962886632584423344975709046197245378581),(272,990910679572062229),(273,2941237),(274,65289410611503914898604180),(275,120960776265888),(276,1053947328648847525),(283,107598235323386772274356229),(287,7221260807318735326679160785797124),(288,247607956756593339174915981316),(289,10773348927599370608644),(296,828761848849604741),(297,810740302977540228),(298,125355601207437),(299,1026919682631049348),(302,2150190453584585897409895756611588),(308,3991994021096221501340137090413146846458331140),(309,10847144907794660253702),(310,10847144912193109417990),(312,2393596711475411687838498813190182),(315,69823362217059870284521639),(317,1040432681274491015),(318,819750800968704134),(319,1035923583082487942),(320,1035927981531652230),(326,126035202699298451896287282),(334,108203399286036679835312166),(335,255046176864326375480163336233),(349,628933387430315299982946246725),(350,824258248752439446),(351,886396201694690895436865437737),(355,15680218908594258329668),(358,11474329710398611537961),(360,126033652970117782307250201),(364,589428548463732511108972005697780283940902),(368,901327947572963502295234478148),(370,130870204740245898366582796),(375,1035953272983052388),(381,59488956659663841706005026728650768388),(382,108203214755541699464142895),(383,108203214755541699262930991),(387,119688268305299409180672066),(388,130870278536229392593764366),(394,1144045712428351662),(395,131404995559591),(400,14610298719827592028177),(403,1387177408666705956),(420,77076400513297743734030366),(438,1396149973036613654),(442,6715326459403781218327),(443,17282053251296826546188019068156821526),(444,2454429084098647300345526502080548),(467,11363649242107861958661),(468,140197933334552),(470,9408524072565598248979),(474,1135011022027194523),(491,138548666638360),(499,138551150149807),(503,1819524075560099884),(508,55616823422432118175875205),(511,89767428043307229095829545),(519,11363649245956354228265),(520,140203705884831),(522,139650796011678),(524,126458200121478),(532,80273342496835),(535,586853704731496090487578239174),(536,144294679154210597108698960016868626284550),(537,887298196832829572),(538,896305396087570564),(541,107599010100150317097787465),(547,11953868503918762827780),(548,247610980104290664207699984388),(555,1026937276964864197),(556,954875284611965060),(557,1026937276696404100),(558,1026937276964839556),(567,9408663735841026416790),(570,10921224683490514378760),(572,963883583378350214),(573,2150165700526935801809428260470790),(574,1035945575865442438),(578,27916303229887011406252221950893391913),(580,119989097627488584571437060),(584,84628017489329076144701465),(596,7416307274094698725521),(597,15053020595190753755202),(599,923326993851793540),(601,1032472521387962221729939890201),(602,932334193106534532),(604,119989023840511190087385094),(605,986377388634980484),(606,84628054391816724358004743),(607,119860593524899),(611,126034354072504369630814285),(615,7221379649562506723196548432937037),(618,130857454641328),(636,88520953937936),(641,104465886789671),(644,252563344724350999821138575364),(657,257522056942897136030431387656),(667,102763306808175503287689289),(672,1540279456911376406),(675,1860035030454681622),(677,7969822202789947973768),(711,1040450275608436886),(731,139101979771037),(747,972888033719558297),(752,1531272257522393141),(767,7969880750134456926341),(773,1148545463832068262),(787,1121523316177813670),(788,1040457421293019305),(803,84628054238688839737745430),(809,2454429079867296237708086993920004),(810,36573843362474462166589460),(822,1135037413527748780),(827,1648378493358686254),(828,1648386740299874350),(834,1148545463832142025),(836,1144045712428294318),(853,89464348038143194538647559),(867,1693419987324829751),(884,1135026413377650760),(904,1751936540138848260),(905,136897519493157),(906,1769950938648330244),(907,1787965337157812228),(908,1139538263033618577),(910,1823994134176776196),(911,1842008532686258180),(912,1603340298196131908),(913,3514711),(914,3514653),(915,3547445),(916,15237542059880044871702),(917,128452353101016640017170444),(918,178283313818643190094904737796),(920,3252489),(922,3547409),(923,126941269622481847775969294),(925,108203214755541699262603271),(927,65289410679069454651039877),(931,3514649),(932,3547417),(934,2474681780119004701627357191184404),(935,1866192158128120523177374324523020),(936,16979525716),(937,3547421),(938,19608161676624737146870827046683254806),(939,3514655),(942,70124486763723117422649479),(947,10920940888539839766533),(950,1337603178216423456),(951,3481897),(952,1315885541293805062755913011391653921654480937),(953,3547433),(955,1783483730447679532),(956,1819512527466643500),(957,1842030525603495980),(958,1387137825308483604),(959,14499618272979467206722),(960,307041169708493860410606764060),(961,14942340130748496445506),(962,15237560094622271291418),(965,1031434828875595929),(966,222108194734179),(968,881506399244266231986032812052),(969,18740564052032768300023828),(972,1535760461839237140),(973,62870636653085369849487502),(977,3547447),(978,83571004309528),(979,756685010740740136),(982,1491011),(985,3547457),(986,15237406969483745345561),(988,1040450274668888260),(989,12618036865012607426579),(990,25390246441303524251942918),(991,1026900988382969956),(993,12618104419007823683606),(995,3481929),(996,3514697),(997,15385134061506068627506),(998,15053110685878018850874),(999,14610298737421724516418),(1000,900800198816596040),(1001,954843394345042004),(1002,1134987379439861884),(1003,2454463747326441790823180771172377),(1005,2941269),(1006,12581242475300793319484),(1008,26297272838392927807021076),(1010,131403989049519),(1012,824258249356419222),(1014,990910679036272800),(1016,1143994578694602878),(1017,963850593599782998),(1018,83571339673624),(1019,1044945627757707400),(1021,819735405523927094),(1022,1035908187637710950),(1023,684627416702812184),(1024,810728206269186100),(1025,657604719426961424),(1027,2810167),(1028,3481957),(1029,32702415023542671729326757736682564768141433520132),(1031,3449191),(1033,6198651001501764984857),(1034,3481959),(1040,9408974484761849028631),(1042,75261388186634251780956182),(1044,31133566489239492302766102),(1045,15237560108916392214578),(1046,3209981195945246973981),(1047,107598382910851808959569961),(1048,126034354072493372836585513),(1051,968375087236669593),(1052,4464598511229095051300),(1055,127007083143303),(1056,138548934582325),(1057,1026930674324283433),(1058,51177427936563469212387987540404125700),(1060,3121473),(1061,51177427936563469212387987541813526534),(1062,15348087403687419478024),(1063,3383679),(1064,1117012568181407864),(1070,7268841412844082880644),(1073,262463237744567271133242507268),(1074,9150409303414520447096),(1078,556758779173054506858215528194726961496068),(1084,11400502217102437531668),(1089,815235655193903188),(1090,1396163716932059167),(1097,17613609726801645310645872814238875652),(1102,653654104027051669067353104388),(1103,1044962120432017577),(1107,1148556459015700687),(1108,12654997893409333985302),(1118,257522055762161382530610438152),(1123,257522057164172478927826354196),(1124,711649014467035166),(1135,851277648030400656),(1139,139102985756733),(1140,37782732284096247601995805),(1141,981901280825409620),(1142,130857454837965),(1143,7416419872882147139732),(1145,139102986404013),(1147,13208413748962577801223),(1149,139103791849648),(1151,1693419987324821589),(1153,923324245609709713),(1155,140203437686919),(1156,6752269527285920596103),(1158,8486475169636828758163),(1160,103366404595866019574505497),(1164,9408911462958328283298),(1165,10920940921525658525704),(1178,972888033719558280),(1185,138553901129830),(1189,7969961814377993674887),(1190,83571205636120),(1197,12618469227620272365650),(1201,1053962173599252617),(1202,292180448849497559105689272340),(1204,8486403092793753395252),(1206,1148547662855143593),(1208,4624934138867132626823659052572820),(1209,9371972920119111884869),(1211,1116972980930379896),(1213,139650191056927),(1215,9371972920119112179817),(1229,14062130193552049734692962501614873040305609099206207448711172),(1236,15089828501747556081668),(1242,855784546662424726),(1247,99517077618728),(1254,6937351642939786918192336760545287),(1256,60487095108641116949374121985440030740),(1260,6936804533563372576901),(1261,12618104419557713813526),(1262,6383316631413488566420),(1263,3416421),(1264,26599578080260235085398024),(1265,11363577188362718978073),(1266,11363577188362450542617),(1267,3383639),(1268,2810185),(1269,3383607),(1270,217896187293743957622208512008),(1271,2393542236369772647757286555721750),(1272,3416445),(1273,5172640917926311784907799620984982),(1274,7822126636516986896468),(1275,4462669916623847844076646281920645),(1276,2810137),(1277,292180146433521171515771633681),(1278,112162266054686),(1279,1540279456911220758),(1280,11437512784544503603222),(1281,11437373172956055117855),(1282,12544200349122673844244),(1283,103366367693365725098336287),(1284,16711122996),(1285,136351589564536),(1286,12147720312),(1287,7969822189595405762696),(1288,108203214782563847118823494),(1289,119307280253000),(1290,119305065267224),(1291,2810197),(1292,12581210931410294685766),(1293,2793793),(1294,12654862798066708676628),(1295,292180448849497586596500242452),(1296,1121515067961442473),(1297,833250051756556328),(1298,119307279958088),(1299,2941271),(1300,2548021),(1301,1148519072331456662),(1302,3416405),(1303,9371914354632258535496),(1304,1391646373744869408),(1305,140204644991006),(1306,977367990826237982),(1307,1121515067961417897),(1308,1044953874296258696),(1309,17047715961),(1310,16711753912),(1311,8117540287063462060180),(1312,8412616103304641421340),(1313,120960776216736),(1314,1387138925356941332),(1315,9150274193224595308596),(1317,16979230772),(1318,262470492037476332793191841836),(1319,16979525684),(1320,6936804533563641110676),(1321,70125040170545079710187655),(1322,7010591510957722353799),(1324,139654620700759),(1325,833250047327371304),(1326,6825997952930667626524),(1327,574473094970082794893887996036),(1328,9371635123209427206198),(1329,3416373),(1330,833250050884157480),(1331,833258850064728118),(1332,139102986543292),(1333,1265544484197122068),(1334,2793781),(1335,1535756613347213332),(1336,217903139613466041255649902612),(1337,217903139613466042355362856980),(1338,12581165904211053658180),(1339,2109620692289638961272484285153300),(1340,9408893424920318804130),(1341,128150748948012475185659933),(1342,3514709),(1343,139102986403949),(1344,13909259411126936551444),(1345,9298185943824139755625),(1346,3383655),(1347,2941285),(1348,107900983300638041969311782),(1349,12544182333623511703572),(1350,118761215754333),(1351,1148518522441425049),(1352,1071984268623323333),(1353,8634049118378147750048),(1354,1139538263033618601),(1355,101166009729078),(1356,13208332683068834390054),(1357,302093036513242585241462652948),(1358,136904768421977),(1359,98964502642718),(1360,1121498015665127448),(1361,2531625),(1362,65288783422205409042309253),(1363,1387154318989631508),(1364,255925562459845446811054254324617735346180857113133060),(1365,812120101089475198925517692953),(1366,1387141674270367780),(1367,136354877857879),(1368,11437512784544503603238),(1369,1396185707164639270),(1370,9335106447525364908189),(1371,107598235332395619655786537),(1372,89464348029142593159110694),(1373,107598124629397786098835497),(1374,11363757346091440709657),(1375,12617969311019002544183),(1376,1387177408264028180),(1377,130857454665901),(1378,139646433148958),(1379,76171108339870595209101516),(1380,945894393560854487196821405758),(1381,12654997889560707645462),(1382,102762421323925919114084425),(1383,810733700538114069),(1384,8486358059002946240680),(1385,130857723297873),(1386,76171108339870595208839340),(1387,812119194395110487953636663321),(1388,8412616116498780954676),(1389,9334953321283770163254),(1390,8634116660276118233255),(1391,11363577185613537116185),(1392,8633927506343123763357),(1393,139654687867004),(1394,10330793722806957973524),(1395,2531609),(1397,11363577184513824161817),(1398,314463369482712331315556114457),(1399,12138353964002841231380),(1400,12581075788782494711816),(1401,2810165),(1402,2109588490735310581555671108583432),(1403,84931392655893696445202454),(1404,102763306749625409193877524),(1405,217903744076384856869003640854),(1406,7969898772232433442952),(1407,15975263202941212065817),(1408,12581075792630986752020),(1409,227807566732857297717214494740),(1410,12148039800),(1411,4353679326864830840857),(1412,84628054247701536751951879),(1413,1396163716931960863),(1414,103367511405016790554009622),(1415,84628054238689389224984581),(1416,89464237222577360865640456),(1417,7674624745369370738828),(1418,3166850113202627131669033295454382120826470417),(1419,716158662482231443),(1420,1121523864054464665),(1421,76169005104757981714546742),(1422,139650795937950),(1423,7969822190145161576469),(1424,11437512780696078565407),(1425,31133566403654604560826376),(1426,9187383865151929393300),(1427,93998336303003415255498774),(1428,963857191877664901),(1429,7896161325634938413108),(1430,1400652473018236948),(1431,972895730301067411),(1432,9150553435095270719608),(1433,35666706275905724880175124),(1434,77077655117091787232321672),(1435,109413756493959),(1436,103669226351078687398985736),(1437,70427898954367079189643417),(1438,7969822193993922060423),(1439,103065279950113134065795094),(1440,1139529466739499168),(1441,972891882479943837),(1442,12618117929806705647641),(1443,703177750965524787600768081940),(1444,1121524414547656776),(1445,65289410679057909577621637),(1446,15200531496286605164612),(1447,101167352037399),(1448,7969822190145161576581),(1449,136904701575352),(1450,127558852329543),(1451,127558851551271),(1452,1040435979876753583),(1453,544992735355641878),(1454,846777897163235461),(1455,7932928701997742473352),(1456,26296424243129542303277076),(1457,127558852092039),(1458,886400735498763035596462563366),(1459,77076031591943567542861958),(1460,17114316911),(1461,139654620749944),(1462,108203214782563847118823462),(1463,70126220906302428157116551),(1464,77077654905422054251839638),(1465,792721505079361672),(1466,626468995135876361187879043229),(1467,3210003715043230998548),(1468,6752319063033396625460),(1469,9150485846462082768921),(1470,102763306749625409194074141),(1471,103367511472571335861485641),(1472,113648325103574745883541545),(1473,1148519072331456665),(1474,9297978755151536250903),(1475,9298185943824139460677),(1476,7416419880579332563097),(1477,140203236188329),(1478,886400735498763035597402202185),(1479,140201154904094),(1480,84628054391824420939399176),(1481,126033763704625420093005844),(1482,10921224649951651635236),(1483,1026940575633997924),(1484,13208364209366676987945),(1485,1035953266741813289),(1486,299617156656059768576068075528),(1487,139100838273117),(1488,1866199586674829216723113083084820),(1489,56830784658962734433899197080849817622),(1490,108202698242201285109932073),(1491,9150490359409638965264),(1493,1144034165945630846),(1494,120959769247897),(1495,76774722469722402436710526),(1496,4462669911486872350414054800638092),(1497,74960817064825511073480744),(1498,37480722203628425615786028),(1499,1639378441399271473),(1500,1603340298196131876),(1501,7261870196598804012851694345314342),(1502,84628054382809525573066757),(1503,1860051524471373874),(1504,13909241365938074451976),(1505,1148545463832150192),(1506,13134568226422474448964),(1508,15237542077474579865625),(1509,567647482688692371098211988829132670017573),(1510,9408830357481091301406),(1512,15827702749603867836436),(1513,3456776136663793465656812243666798028146130948),(1515,140203303690406),(1516,1819512527466668073),(1517,127558852468911),(1518,981902380337037398),(1519,140203303690438),(1520,12544200351321898524740),(1521,125732639135441975593549897),(1522,31133566412661804285370376),(1523,84930876147055783683063816),(1524,113944505508479128345944084),(1525,70126220906306276918108296),(1526,8523368657784785150088),(1527,26598397344524330000916488),(1528,15385071003414905503812),(1529,7674633752568625479820),(1530,70125667467949770584162437),(1531,8560262140434175893637),(1532,8560329690579020873862),(1533,8560262142083443769477),(1534,574473094970082798742581878982),(1535,4464580488033418534937),(1536,7674633752569565028492),(1537,8560262142083443261511),(1538,102763306749625409193877529),(1539,11437512780695877181465),(1540,1396172513025081391),(1541,108203214755541699263078479),(1542,1765480330611507246),(1543,7674638256168252850309),(1544,15348087403687419494420),(1545,13423403159),(1546,981886983952621719),(1547,109959619084318),(1548,139649252040744),(1549,4300366066397728973297321344311428),(1550,15827720793143261036564),(1551,1035941177416278153),(1552,591805464962424588981524570308),(1553,70124486763719268796407943),(1554,1044961021591658672),(1555,7969822202789545279623),(1556,65288783476248604302254213),(1557,972895730301067417),(1558,9371702663459204046949),(1559,7969822189595405721735),(1561,7969822190145161560199),(1562,15237542077474580013078),(1563,12618036865563303256086),(1564,13208620914545437368393),(1565,886422498893990006202122821705),(1566,267426484283635801780595769380),(1567,855785096552300583),(1568,37480722203628425615786021),(1569,2393596711475411674346944002048022),(1570,103669742931986839857840166),(1571,38386789370038640523264020),(1572,2109625644956490467504556098224148),(1573,85839452097665674579779604),(1574,129757942980784),(1575,2190757759251544668354817846444052),(1576,1121523315305423032),(1577,1387141674270367764),(1578,93696437024583479422345241),(1579,9187518998432269648040),(1580,217903139613466045104142041108),(1581,103366958002694580072947734),(1582,1071984270166843593),(1583,1121515067961434281),(1584,15089819494550180372486),(1585,13872496534515737878569),(1586,981897982155882520),(1587,7416419872882147139734),(1588,1053962173599522951),(1589,6789108968389319229576),(1590,103367622220589222437920838),(1591,846844682976048207787620491286),(1592,1387155418031472669),(1593,15237406969484215246873),(1594,10920940888539705516040),(1595,38387195256937462955900969),(1596,2924853),(1597,12654862768925824958484),(1598,118761685901462),(1599,2393542236974973494869998593818644),(1600,255046176679795867854066466838),(1601,15975443364518828613657),(1602,126035018231857714196570165),(1603,11437512798288398827539),(1604,1121523315305422983),(1605,11437553347727475490838),(1607,17114800359),(1608,17114652862),(1609,17114652735),(1610,84628054328761381772509201),(1611,1071984268623028369),(1612,1387137825643929620),(1613,1148547662922703056),(1614,3456776136663793465656812132986326439130349572),(1615,3247018808625449869320),(1616,11474424317879643684914),(1617,70125667467947571359850649),(1618,136903694680233),(1619,26297272851907576523563039),(1620,7563957791726800871560),(1621,1148545462221480112),(1622,71636972302900499045367829),(1623,65289410570967669760229511),(1624,100616455241791),(1625,1040432681274646678),(1626,1044953874296242312),(1627,70126220762173494038659208),(1628,65289410679057909309161607),(1629,26599578147826874349461524),(1630,7969822188495894134932),(1631,299617156656059759778901180436),(1632,2454463747326441547607358067359764),(1633,1032478869355378394698168442901),(1634,1121506820483260569),(1635,136904768422041),(1636,107598235323386772274618404),(1637,1044945627623137416),(1638,136353804632183),(1639,139648446701596),(1640,792717656788680840),(1641,84628054184646193696636945),(1642,1053962173599064197),(1643,10330573045875393896456),(1644,9150292209824074612856),(1645,70126220897290830721892486),(1646,5030612055706097990402083015303288),(1647,9297992271997732044824),(1648,8412679160296561352741),(1649,7383678546517717019819654160678953),(1650,178283314408939000453610389508),(1651,138555176222820),(1652,1139541563179376841),(1653,262470492037476332790507159556),(1654,11363649242107862130708),(1655,139653412757623),(1656,7822122094977765023765),(1657,8744747577974843482260),(1658,589330189420618157237992784041),(1659,12618104419007823290390),(1660,51177306242105847302383458256748167174),(1662,35666558697448432440909844),(1663,103915929854108),(1664,963886881912594521),(1665,17614096571487847391846150224063021060),(1666,3791296845040390002765814717956572204096831517),(1667,11437373172956055117849),(1670,89464347894028006462652423),(1671,130857387729062),(1672,89464348029142593159110664),(1673,98964368818228),(1674,968375087236694169),(1675,140203236565190),(1676,7969822190145161552008),(1677,93696104915640006664953897),(1678,84628054382816122173046792),(1679,120959769223321),(1680,89464348038150891925479432),(1681,65289853400915678338285701),(1682,900819439598608453),(1683,221502997016559089918075834167429225614762821153767428),(1685,6004316231099598000573751083728900),(1686,247610980067397176060280905734),(1687,1010191111911895880212456988738),(1688,11363649242107258052628),(1689,125352782102558),(1690,1387164214124453908),(1691,2150190453584401461496005454520324),(1692,881444743842984925567394422825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2efc41586df1a09 0x14b42408d2b06d2 0x1dcc3c6809f0b42 0x194c41a8a2d107a) (w 0x1d7c38680bf01a6 0x204c01581410e3a 0x14fc2328b5b028e 0x447f883313ce)) (q (w 0x27e28c86c50ab2 0x10f4566872108f5 0x5040158461013e 0x20d44ef8a2d028e) (w 0x2fc06988130ca6 0x23fc41989e70a7e 0x2d6c28c86c50ab2 0x14b204fc0010e1a))) (q (q (w 0x142424f8449038a 0x1464121828f04c2 0x51c0a0871d0ebe 0x1cb410281cc83cf) (w 0x127c2508d270356 0x1b140e2852d0892 0x51441985590a32 0x20f43a987730f66)) (q (w 0x1d2c47f8835145a 0xac0a381410e2e 0x79c15b82dd05be 0x14644f3853f0ca6) (w 0x1ecc3b98835145a 0x2d6c47f8833107a 0x6ae36285590056 0x1e3425287cd1055)))) (q (q (q (w 0xa3c13083690a12 0x1ecc0f382b70356 0x20d4516883d0ee6 0x23fc41989e70a7e) (w 0x194c28c86c50ab2 0xac0a0871d0e3e 0x12120d5cb5b028e 0x20cc4f3853f017e)) (q (w 0x1464362855911fe 0x14b4386800116b6 0x1cb4693849f0892 0x20f43b981ab0656) (w 0x2fc0698835145a 0x23fc41989e70a7e 0x1c3428c86c50ab2 0x51c409802b0282))) (q (q (w 0x6ae04f800116b6 0xad437d86790539 0xc84147824305ba 0x349c00f82610e5a) (w 0x127c25184cb0a12 0x6ac2d0852d0892 0x27c4516883d0ee6 0x34c3298a85106a)) (q (w 0x20cc4f3853f017e 0x1464362855911fe 0x1c7c41387170e1a 0xac0a0871d0ebe) (w 0x45ad81471026 0x6fc213401f813e 0x81435183670f0a 0x8c423d84ab0382))))) (q (q (q (q (w 0xde432684cf0e5a 0x9845cc85df1a42 0xac38f8a850a12 0xda418487768357) (w 0x25320dfc34506ce 0x1ae403841c1979a 0x1c62d385b118ca 0x263c44b84a910e1)) (q (w 0x7020e6c129170a 0x11ac271845f00e2 0x146436285590a7e 0x87e15d889883cf) (w 0x178c22f81cd03ce 0x1b142ac853f08d6 0x109c0fa82050a32 0xd943e683af0756))) (q (q (w 0xac0a3871f028a 0x109a0f3c4a50282 0xdac1028777077e 0xa54147872d04b6) (w 0x6fc0f3882b0bca 0x13a4253871701ba 0x27c00f81ab09d6 0x5040a387a313be)) (q (w 0x1ecc3b981c50a5a 0x2fc0698653107a 0x2d6c41989e70a7e 0x1b14409802b0e1a) (w 0x447f8835145a 0x109a0d5c5590a32 0xa3c396836b040a 0x6ac11883cd1236)))) (q (q (q (w 0x1ecc0a381410056 0x204c329883d0ee6 0x279c29f80bf01a6 0x1b142ac88ff1066) (w 0x43868b5b0a32 0x2e620d5c01f013e 0x1c7c41385090cf2 0x13e435c887e837f)) (q (w 0x73410f80710382 0x11ac27185e308be 0x146436285590a7e 0xd141b782850bde) (w 0x127c2538bb717b2 0xd9420f831f037e 0x277c41e87a3028a 0x34c06e8a85106a))) (q (q (w 0x20cc4f3853f017e 0x1464362855911fe 0x7c04f881f0e3a 0x51c38f81ab0656) (w 0x2d6c0a088130056 0x7e387870d0002 0x2a7a038c5cb1185 0x8407c852d041e)) (q (w 0x14fc05f80d3003e 0x20cc0a28a2d13ce 0x447f8b5b106a 0x204c2ac85190d8a) (w 0x119c21840018e1a 0x16d468f401f8872 0x27e108889a8043 0xa4205fc03b1a19)))))) (q (q (q (q (q (w 0x2fc2a2803d006e 0xf638b881c806f 0xe0a016c02d04a5 0x19ec68740bf8456) (w 0x119c030848681a7 0x6ae35c89ca81f3 0x6fe4a386bd1371 0xb4a073c0e708f5)) (q (w 0x1e44f941c180f2 0x73603c8a92838b 0x2ad20f3c07915a9 0x1e4570420f80f2) (w 0x90e03c8ac6843f 0x29e2114c0790451 0x1e45b8425380f2 0xa7603c8b34850b))) (q (q (w 0x3a004c0790011 0x1e4009400f80f2 0xad603c89068027 0x246215bc07912c5) (w 0x1e45ba42b980f2 0xb4e03c8c688577 0x33d216ec07919a9 0x1e456e42df80f2)) (q (w 0xb8e004880080f3 0x229444d8a8f1175 0xc161f887788603 0x1ee2073c0e70a61) (w 0x4c3fd430988be 0x172c462431f8012 0x614180008643 0x241a6c0130fa9)))) (q (q (q (w 0xb4e28284fb05a6 0xd9e28284fb1755 0x24009800f0ff9 0x4409887c86d3) (w 0x9d4317860a86d7 0x3d454086d686f3 0xebe50b8c5a8757 0xec604886451969)) (q (w 0xefe009800f05c5 0x18ec12486630be1 0x2400987a68493 0xf362ef85ea878b) (w 0x107e49880f51101 0xdaa019c0a30065 0x90a210c38d0716 0x32743bb44258cf6))) (q (q (w 0x112604784968873 0xd36004800f0699 0x1de2112c5830449 0x23ba23dc3bd078e) (w 0xde44e14481842e 0x175a242c45f08ca 0x197c2f8448b8b06 0x12862338544893f)) (q (w 0x17b21d8c5830761 0x3ec43f44a38bbe 0x27a252cacf10ea 0x864430409f842e) (w 0x12a63228c4c894f 0x130e00880071191 0x1c3c262c6b912bd 0x133e00089be899b))))) (q (q (q (q (w 0x2942274c6bd12e1 0x13e62068253043e 0xaf2284c20110ad 0x6722c8c15504e6) (w 0x16b604885a38b06 0x2f8a2ebc45f0915 0x55452a45ef945a 0xcc419b81c08c97)) (q (w 0x197632282ad0ca7 0x19d636281351981 0x23020a1c1430941 0x101c0e044a18b96) (w 0x18a44e244078816 0x1c3c35c89d68cf3 0x1b9e65989c48d27 0x2aa238dc33f1109))) (q (q (w 0x199c0e247218046 0x154300847c8e5b 0x179407f882a8e7b 0xd541a983a70e3e) (w 0x140c5b640ff8a62 0xae4648866f124a 0x1ad4396892304a6 0xbb437e43a791c2)) (q (w 0x191419b86670566 0x14c31a847c85db 0x171c2ed8495093a 0x236c09a88968bcb) (w 0x4a42628a2b0d72 0xc82262c70f16b6 0x2a7a3a5c881026a 0x21fc5ad8759826a)))) (q (q (q (w 0x108426644c5898a 0x10843ac887e8843 0x1e92210c4c516b6 0x2f7a210c42117fe) (w 0x172c46984c58c5e 0x16b422f8b8f08ca 0x172c26144cd8252 0x1d662c18a0e8987)) (q (w 0x3492242c485131d 0x3744df83970b5a 0x20d4516852f0a5a 0x14645ad812911fe) (w 0x108438780010ab2 0x1dd621b83b08ec7 0x28b42f1852d15b2 0x14644ed87e71a26))) (q (q (w 0x448a85590d8a 0x14645668d128f0b 0x25a23c6c9370ab2 0x1f644f3853f1966) (w 0x156436285190f1a 0x24d23dcc001122a 0x1f644f3853f08be 0x16b42c180dd0a5e)) (q (w 0x1e1409487b90122 0x1b1428c8a5b1262 0x1e1600089150ab2 0x84406e82250f19) (w 0x51451688c30a5e 0x23fc5ad88350252 0x14643b189150f0a 0x108438780010ab2))))))) (q (q (q (q (q (q (w 0x144432286968ec7 0x1e3613987d48f0b 0x1ee640b872318d9 0x9d44e18a9908ca) (w 0x6fc58d898f04b2 0x16b435c86c512be 0x2d6c09484cf0a32 0x42108a5b0e1e)) (q (w 0x257c3c68b1a837f 0x6fc08381170d72 0x1c3c2678b5b0252 0xe5c26641bf8842) (w 0x283a266c001137e 0x166403d84310dd2 0x14c445c87d50992 0x3740898107022e))) (q (q (w 0x156428c8b85099a 0x26fc1cb816d0056 0x14fc35c80010252 0x5040a38a2d13ce) (w 0x2d6c41a8833028a 0x14640df836511fe 0x108438785590d8a 0x24417641bf8ec6)) (q (w 0x118400f80e685db 0x39e2cc85590a32 0x24dc4b487b91531 0x964176893f0d8a) (w 0xcdc689896d070e 0x296c49882850cce 0x239400089150a32 0x6fc5ad8129128e)))) (q (q (q (w 0x108438787630b2a 0xbb40a2807085db 0x33a0dfc1bf16b6 0xd5407f82ed8046) (w 0xd42210c5310a5e 0x1f2a218c3c70472 0x199463244cd8b1a 0x16d40e285c70b7a)) (q (w 0x107c252887b112e 0x1c3c094834b01ea 0x223a20fc1bf16b6 0x19bc12c82750bf2) (w 0x21ec12982b90712 0x133e43d872d0d4e 0x178407f86b51119 0x182a2c6c8970a5e))) (q (q (w 0x11ac44782750c6a 0x221c01187170f9e 0xf242cc80e706b2 0xeb42c684cf10ea) (w 0x4a41b58881112e 0x1784542883d0e4e 0x14fc387803f08be 0x2d6c362883313ce)) (q (w 0x14c429784c90b2a 0x20d45168519083e 0xeb62ac81bf11fe 0x270a267c74b16b5) (w 0x234a2c6cb870c52 0x19bc12c82750bf2 0x1a9c12982b90712 0x178454284210cce))))) (q (q (q (q (w 0x18a469946e9917e 0x1ba4232843d11a6 0x172c44d88bf038a 0x1c9c094836b1466) (w 0x1c3c01f845f107a 0x1b1441989e70a7e 0x156429785950a62 0x23fc41a8a2d0a32)) (q (w 0x133c5ad812f026a 0x1ba60df841f075a 0xa8413a87f7130d 0x109c1f483850712) (w 0x1cbc3bc80730646 0x1c5438e8aa91a6a 0x5f401180571a5a 0x39c101834106b2))) (q (q (w 0x1ba463883c90b32 0x10dc1d6812f099e 0x107c29785310992 0x1ecc094836b0002) (w 0x178441e87270e92 0xfc22f8835145a 0x23fc41989e70a7e 0x2d6c28c86c50ab2)) (q (w 0x5141d44073837e 0x1ce0398bff16b6 0x24b445085b5074d 0x22ca1b5c6c5122e) (w 0x16b4455846506f2 0x117c10b8a5d114a 0x1194262895686f3 0x7121d6c45f129e)))) (q (q (q (w 0x22ca20fc5b519e6 0x107c45584651966 0xe4454b8285090a 0xdac1bc8225075a) (w 0x20cc54281290002 0x3ec06e870f11fe 0xde61b2882086d7 0x7040eb83b71921)) (q (w 0xfac55843ad841e 0xeb2242c26b0ef2 0x121417b820f11e6 0x234c35a88d10862) (w 0xeb62da833f0b96 0x11941d6800d0985 0x1c9c3d18379171e 0x1c543b0871d107a))) (q (q (w 0x5b4015803f01fa 0x1c3c250822501d2 0x27c06e81290002 0x279c29f836b028a) (w 0x1b142ac88ff1066 0x6fc07d8b5b0a32 0xdac0a281c700e6 0x20cc4f3853f01f6)) (q (w 0x1464362855911fe 0x27e0df807316b6 0x13ac3bc83230181 0x1f3c69a807509ca) (w 0x1c7438b80cf0e5e 0xd041ac80230e2a 0x31c41e4859901ce 0x1284450885f027e)))))) (q (q (q (q (q (w 0x14bc264803f0056 0x1d62ac85190a62 0x22e435a83b11481 0x28b428c8531086e) (w 0x85c2ac88ff106a 0xc8c1d888668183 0x34d43bc81e3084e 0x8c38e8717019e)) (q (w 0xd041ac8149003e 0x31c41e485990686 0x85c10d80750182 0x5b4015800103ea) (w 0x20f439a87270f66 0x10dc297870f007e 0x20d451685190a62 0xf12060c55911fe))) (q (q (w 0xe9c4504149801e 0x14bc2ca8a850252 0x24b441a8a2d013e 0x23fc419870f0002) (w 0x2d6c28c86c50ab2 0x144c2c18494838f 0x39c03a891d011a 0x4fc0e381bd03f6)) (q (w 0xac00089170942 0x20f439a872702da 0x10dc297803f08be 0x27c41a8a2d0a62) (w 0x23fc41989e70a7e 0x2d6c28c86c50ab2 0xc8203ac1bf00e6 0x2442c1819f0722)))) (q (q (q (w 0x263a073c129182e 0x71e0b68cdf18ce 0xe4418fc00f063d 0x171c0cf8b410b7a) (w 0x2ec21b5c0910b06 0xf8c17a85bd020a 0xe1420481c5083e 0x2a5c14280e703be)) (q (w 0x71c1b5894f0722 0x4a428c852f0b2a 0x4a40e3836b1156 0xde62c6895e81cf) (w 0xe4465986b51361 0x119421e837915b6 0x117c09480e708fe 0x261a073c5190a62))) (q (q (w 0x253c23583911966 0x71c38b836b0f9e 0xd0c1ac801f0046 0x39c63883c90b32) (w 0x5b401580c100ea 0xfc41e87270252 0x20cc4f3853f0e1e 0x13240398b5b0d8a)) (q (w 0x146404f85310a5e 0x6fc47f8835145a 0xf1c120401f8ab2 0x29141a980ff0046) (w 0x14c400f833f0282 0xfc387809f0a5e 0x1c9c51689e70a7e 0x2d6c41e88351066))))) (q (q (q (q (w 0x1cc0b6802b11fe 0x15643628519037e 0x1a4c4a4401f8002 0x11244394023803e) (w 0x5f44dd82070c7e 0x1ce21b801d088a 0x11fc232867912e5 0x16dc5d5407588be)) (q (w 0x1de417b820f0b92 0x1cc067871d1a6a 0x22ec3c0858b06ce 0x275c264845f1226) (w 0x1d421083411322 0x24bc5ff89610a62 0x11ac09780f50002 0xeac4be870f0a7e))) (q (q (w 0x8c28c86c50ab2 0x279c09a88dd0e4e 0x1d2441a8a2d1066 0x2d6c09c88ff107a) (w 0xd62039c01f1132 0x1cc1e485990e42 0x1c9c5ad813912fa 0x132441989e7107a)) (q (w 0x3d429886c50756 0x20d451685190046 0x156400f889911fe 0x26ec222899a80e7) (w 0x1cc4e286290c6a 0x132421b80751322 0x3d41d5870f0a62 0x279c29f845f0046)))) (q (q (q (w 0x20d44198749145a 0x2ffc4b088ff107a 0x156436285191132 0x7c4be8001125e) (w 0x1ce00f86928047 0x4a40008225125d 0x51446e820901ba 0x3ec45d802316b6)) (q (w 0x1d600f80731292 0x27e10781af0381 0x26ec218848505ee 0x24bc15d86670cbe) (w 0x16d44e2833f1226 0x2644232870f13ae 0x51446e820900ea 0x1c9c3d180230002))) (q (q (w 0x3ec45d80dd107a 0x3f438a87610e3a 0x20cc4f3853f007e 0x1464362855911fe) (w 0x2524074897d16b6 0x1b9a01fc01f00e6 0xe442d6899108ca 0x24bc06e803f12c2)) (q (w 0x2d6c09480230002 0x23fc41989e70a7e 0x14643628559003e 0x4245892e807f) (w 0x279c29f845f0046 0x1b142ac88ff1066 0x8e00f89910a32 0x11fc4b9870f03c1)))))))) (q (q (q (q (q (q (q (w 0x28b401f85310046 0x146400f88ff106a 0x18d444f401f8ab2 0xfe13a83828047) (w 0x1ce03d8151032d 0x32ba03ac30304d5 0x10fc68140c18b06 0x38c079871e819f)) (q (w 0x3fe048875881cf 0x6be2df85c9077d 0x6fe2328b390a7d 0x83c47d831119d1) (w 0x78610b8224838f 0x1d655880750e05 0x26f200fc70d003d 0x193412c82750bf2))) (q (q (w 0x1c3c0d542258c9e 0x2d3a0d5c01f1282 0x279c54289ff044a 0x194441a88330f96) (w 0x44c24042258c9e 0x1b1c5df88328483 0x107c142426b867e 0x249c11288fe86d7)) (q (w 0x6ac13589590002 0x7c28c86c50ab2 0x16841ea87dc844b 0x172c4e7437996fa) (w 0x3d432a870d11aa 0x9ac1128a651122 0x1564000801f0356 0x66a000c5190d8a)))) (q (q (q (w 0x239200fc1530422 0x56c4bb41ab960a 0x289c54c422582be 0x336c304426b98b6) (w 0x1f1424343a78c66 0x22dc07788948757 0x70406c83b8875b 0xd8c4ec824512ee)) (q (w 0xe0c1378273043e 0xf164ea84f9136a 0x288220fc0010d66 0x16140cd44218b02) (w 0x10dc24b4449842e 0xaa417482528903 0x3bc44c44858706 0x1ab43ea44979176))) (q (q (w 0x1252261c155029a 0x2b32262c505089e 0x219414244c98bde 0x110c04d874e899f) (w 0x92c26744e58b3e 0x492267c90b048a 0x49606b800302aa 0x13ae0a5815112ed)) (q (w 0x2eca2c5c5a910a1 0xa0c1b182af0216 0xcc40f3458d93b2 0x27ea0f3c6450d06) (w 0x17860ff813b0a32 0x171c2de85b310a1 0x86428b85dd0bdf 0x18a662289108bf3))))) (q (q (q (q (w 0x13aa327c10b162d 0x225450a82110e7e 0x2c0457c4651931a 0x4ec0bb465f8406) (w 0x2be410187e30e92 0x22dc28c83ad112a 0x1a4e28b85dc8cf3 0x3fe4c6865101fd)) (q (w 0x3fa328c5c910a1 0x80c58140ff82da 0x225445b83ad0d8f 0x17362e688508dcf) (w 0xebe28c83af1599 0x81c2328ba71319 0x1ba602b89ed06ee 0x2754390c5cb11b1))) (q (q (w 0x1ba41fa83f30e5b 0xaac12c80791382 0xf641ef83310566 0x1e64858283043e) (w 0x1e84155c72319ed 0x1364300868e87bf 0x117402982af08fa 0x122c2888645114e)) (q (w 0x2442d6816b0762 0x294a374c5e30dd6 0x1cbe048848b0c8a 0x1ba4083811712ee) (w 0x14ec292870b13aa 0x22542ab898d01fe 0x136464d46e98ab6 0x229c22e805308fa)))) (q (q (q (w 0xec424585110c8a 0x1cd62f186eb0b5a 0x117c2998a170a91 0x14641d8848b086e) (w 0x12c42e9473f81ba 0xec4245845d09e2 0x1d2e0a587fa8ba7 0x1d3e089821f06c5)) (q (w 0x2e34241866f15a5 0x2274488475988ca 0x1d1c391817702f2 0x99c1bb47638276) (w 0x1e84096437788da 0x95a38fc71f0ec6 0xac417383a70006 0x16cc00942e7855e))) (q (q (w 0x29d429647638b52 0x14c400d8af08f03 0x39c38f844514ee 0x167418384ab0e62) (w 0x156c09d83770bbe 0x1784390401b8a32 0x26342c485f910de 0x19e44ea853b0a4a)) (q (w 0x178600088950ab6 0x19ec3c2829b0c09 0x196c0f8471f8c8a 0x277c29885e901e6) (w 0x1fbc3f387a3145a 0xddc00d846b1222 0x165c09d855b0a32 0x14ac3f047318bbe)))))) (q (q (q (q (q (w 0xfcc00d873108d6 0x27042e588d903fe 0x165c2f0847f0e3e 0x27544db88950506) (w 0x450680010732 0x17860d888508037 0xdb4096803919c9 0x1d0410387a302f2)) (q (w 0x33dc6398cbb0fde 0x27ea096c13b0ab6 0x16242fc886f040e 0x17e644a853b08fe) (w 0xf123c6cbe702f5 0x168445b81130e16 0x2b221e2c38b1216 0x1fac391881510aa))) (q (q (w 0x19c623586710a7e 0xf1600083c51419 0x1062264c5190991 0x13244c6848b0e5e) (w 0x26dc5c58aaf1382 0x1c2c4ea84cf0d7a 0x28341c580010a76 0x44ae8895078a)) (q (w 0x1cbe2c28ca4878b 0x26321e2c6b30789 0x10f402384090cba 0x177c62783870706) (w 0x26dc5c583611382 0x3741c5890b0d7a 0x42c08e897704e6 0x22dc38589d5083e)))) (q (q (q (w 0x242c28c85a10dea 0x25da32ec38b0002 0x42c08e858d04e6 0x242c20f836106be) (w 0x23621afc38b0002 0xd8609481351456 0x19141af83ad1665 0x2abc4e083af131a)) (q (w 0x5b435e8b8b136e 0x41c589d506c2 0x2574506865d0e16 0xd7e1e286b30002) (w 0xa742678c230831 0x1c2c4ea86450916 0x2634505838b0122 0x155c359895d112a))) (q (q (w 0x429d835f0ab6 0xd8637a8bf086bf 0x14642ef84c917c6 0x9dc30243c5887a) (w 0x19ec31785c70c06 0x14ec4c683c51382 0x9de000870b13aa 0x16840a28b3f0a59)) (q (w 0x22dc21b845f11b2 0x9041d8848b01fe 0x107e23f86d30a32 0x1cc4222852b0259) (w 0xfcc1b287ad0da6 0x4ec1ae8078825b 0x17ac32d843880f3 0x31cc3f788050f46))))) (q (q (q (q (w 0x79c0e083a513b6 0x1c5c1b1822d048a 0x2e8406e80e301e6 0x14642ef8377025a) (w 0x242c3d686d30506 0xd9409d847f136e 0x23641f9889503fe 0x420f86eb0b96)) (q (w 0xedc2d98cac83cf 0x90c3478cbb0ca6 0x270433d87850e0e 0x23640ff807903ce) (w 0x107c44a86790b96 0x26dc13b86450a22 0x242c36985190d7a 0x438589d50dd6))) (q (q (w 0x1d6432b878080f3 0x1f64542843d0bbe 0x146456687df0f8e 0x1e603c835e83cf) (w 0x1cfc374824b0e69 0x168429d8525136e 0x156c44a8241116e 0x51435e8557131a)) (q (w 0x155c44a80ff11b2 0x1c2c4ea80790ab6 0x41af86d306ca 0x3fe3298c4c80f3) (w 0x2c520b5c16b0bfd 0x450642418a4e 0x17e44c6407980f2 0x4ec36985190a4a)))) (q (q (q (w 0x275444a855b0cf2 0x196c37d42778002 0x301c0f886a3079e 0x31cc3f788470f46) (w 0xd943d686d313b6 0x7fc58180f307e6 0x7c628c855b0276 0x7c21aec5b30b15)) (q (w 0x23641f981f186ee 0x14644db801b0b96 0x4ec1b287ad0da6 0x27542ad871f1382) (w 0x17c200dc001112a 0x21421bbc661089a 0x6a20fc5bd0b8e 0x283438582770d7a))) (q (q (w 0xd7c14180791446 0x17442e6401b8002 0x9de37a85e880f3 0x6a1afc3610fcd) (w 0x1abc4d8401b8d66 0x24fc36783c486c3 0x155c357893d191e 0x1c2c4a48421126e)) (q (w 0x6c4a38001128a 0x1d8c15a82e28873 0x13262ee85b30b52 0x230c1f9812d03e1) (w 0x4ec28c84c9041a 0x228c567865e825b 0x24dc288812c83e3 0x1b6c647893f078a))))))) (q (q (q (q (q (q (w 0x4ec0f886d3128a 0x21fc29d85251656 0x4b628c80011446 0x177c1d7835f18b5) (w 0x24f4453812c83e3 0xe4c49886af128e 0x1c2c4a486430506 0x44a289470872)) (q (w 0x44a286ad0036 0x28b45e5401b8036 0x146462d88290fce 0x4b62ef843d0aae) (w 0x1f2c298834f0bd9 0x31221afca2d13be 0xabc255822d18c2 0x1cec02b8c0b04b2))) (q (q (w 0x204424384831532 0x4b4232835f0f8a 0x155c00d85190bbe 0x54c659435f887a) (w 0x23645bb895c878b 0x684275886501ba 0x24410b8aa5033e 0x11f221cc98d1426)) (q (w 0x126624c849d09da 0x275c3658cfd11b5 0x2c9410b88ba8993 0x33da267c0dd01f6) (w 0x13ae4f2878f13ce 0x13aa1d3c275074d 0x32dc24c44eb8276 0x21940aa824f08a6)))) (q (q (q (w 0x114e048863f0722 0x37407d81e1116d 0x12660a8874a83c3 0x52e0a8814b0fe1) (w 0x96413a8a991381 0x13b6573817682a3 0x29b4638458b86b2 0xa0618582808b1b)) (q (w 0x17362ce85971499 0x42e8c70b13a5 0x17e637985e88bdb 0x177c21e812d075e) (w 0x146462d87e713be 0xdfc5b485fc8c7f 0x18ec12782af04b2 0x1fac40a863f136e))) (q (q (w 0x2abc4e0846518b6 0x4a40008519053a 0x122c453847c849f 0x28544c684530c8a) (w 0x2194042829d049e 0x274c00d853b02aa 0x22541c885ed13aa 0x31244db424f8002)) (q (w 0x1d74154863b045a 0x374082897704e6 0x22dc10b83f9032e 0x146414e89c111d2) (w 0x44858285066e 0x5a40a844538722 0x11620b4c001087a 0x198c12486990a16))))) (q (q (q (q (w 0xa8c2328169136e 0x21465983871382 0x149419b845300ae 0x41c8890b050a) (w 0x27544e9801b08fe 0x11f20b4c0010bda 0x122c14e84539956 0x2441c883370c8a)) (q (w 0x10e42fec5ad024e 0x93c1428169131a 0xd2c29d85250722 0x6c4e983cb1216) (w 0x444a85ed13aa 0x1c841f98ca682d3 0x17b44ea801b049f 0x2df221cc00112ba))) (q (q (w 0x17b619f858d8b1a 0x144424581cd0761 0x10e450a898d0cbb 0x25742f688b7042e) (w 0x146400d89d302d2 0x2daa0b4c001112a 0x4d439044398002 0x279c4ff83528cbf)) (q (w 0x5dc3a1874114c6 0x172c46c81ff0cf3 0x6c32f80f50796 0x5a44e980010872) (w 0x142c2ee41698002 0x1724428835d0873 0x7dc581465f8b7e 0x29f45be46db8b42)))) (q (q (q (w 0x1c7e28386988dd3 0x1972398c5bd10a1 0x156c44a85550422 0xa1239ac557131a) (w 0x2abc2a481290bfa 0x299c3ec829d13ce 0x2ddc29989d512ba 0x22dc07d85a10e16)) (q (w 0xec410b845f086e 0x14ec292865d0916 0x244485834b0a32 0x1cd446c89d30796) (w 0x155c4c685550036 0x40b4855b112a 0x17f6385889882d3 0x1cd6659815f074d))) (q (q (w 0x313c32b8759138a 0x1f14408869f0d4e 0x26441e582d118b2 0x146429d89bb12e6) (w 0x3d435783930c86 0x32942c285fd0e16 0x5a400d83930842 0x1cbe1ce872e8e77)) (q (w 0x13aa39fc5b318c9 0x25841e5874b8da6 0x6c39d870b1132 0x304239dc1690e5e) (w 0xf2c09a81ff05a2 0x23744c8897301ea 0x1abc210870b1132 0x5a4397801b0726)))))) (q (q (q (q (q (w 0x3d41e58b768ebb 0x1c2c44c896111ba 0x1cbc00d873b0eba 0x1d762e5873b82d2) (w 0x2f8c1af89df0bf1 0x79c2ef859d0b2e 0x221c447843d0d9e 0x1abc2108c8f111a)) (q (w 0x1cbc32185190726 0x276a0f3c02b02d2 0x5141afc7a10e46 0x17e6369833f110a) (w 0x6c43b81e71102 0x1d7439d81690e5e 0x1e060ff817683cf 0x12cc31f874311a6))) (q (q (w 0x316a31fc3cb01ea 0x23441b081ff18f6 0x18fe07a85190c7e 0x12cc3dcc8111531) (w 0xe1c46888d304b2 0x31623e0c129026a 0x18fc34f82ef087a 0x3d428c853b0f82)) (q (w 0x2592177c3cb0726 0x261c09a81ff0d9e 0x6c07a82ef1196 0xe4c3578421191e) (w 0x79c3ae81690e76 0x13ac67e88c485df 0x7fc5e844eb81ea 0xd4c4628797026a)))) (q (q (q (w 0xf2c275869f0da6 0x1d740f382ef01ea 0x1c2c4b041e78036 0x13ae38588ba85df) (w 0x1cd231fc1350cf1 0x195c62747358726 0x1cd44e185df0eb2 0x1f643ef8a850f8e)) (q (w 0x10844c78b870a62 0x14ec1c98ce70d5e 0x275c36586430a32 0xfd41ef8d068e6b) (w 0x1b2c39a895f0276 0x225c07a89d70992 0x132600d81690e5e 0x2e1a39aca6318e1))) (q (q (w 0x1cee1c986af0842 0x14c439d871b12bd 0x1d0c3a08a2d13d6 0x236c09a81ff02ee) (w 0x225c07a84c90b96 0x6c28c872f03ce 0x1b4c4ab41e782d2 0x201c44244c98d9e)) (q (w 0x2d8c173473b940e 0x18cc1c98275074e 0xdcc5ab891085cf 0x1abc173475993ce) (w 0x7fc1f989ee85cf 0x8a620482288ebb 0x22323e0c39d1989 0x323c4b047cd8d5e))))) (q (q (q (q (w 0x26123fbc9570fbb 0x33aa403c88d0f82 0x5a2409c46d08d6 0x205e0f38555194a) (w 0x206e3858c8f1131 0x1bb42f4481d8ab6 0x22143ce89df0f96 0x223c2ef85cb10ee)) (q (w 0x1b4c28c8529103a 0x156c3858899067e 0x14a45bb83a88a53 0x156c38588990796) (w 0xea435788068753 0x156c1ce83931102 0x5a400d88170aae 0x1f0444b43a983ce))) (q (q (w 0x79c2ad83a90126 0x5a629d852502d2 0x287a0f3c7350f39 0x22121d4c45f086e) (w 0x22a44ed435f86be 0x29dc35383568a53 0x169c2d8885086af 0x2a140a883868e6b)) (q (w 0x263421e85310fb2 0xcfc64547c198ce 0x32cc0df89c0900f 0x1a3430341bf80ae) (w 0xaec4328c130052 0x1a364858cb30c5e 0x119462187010259 0x54434689c10bbe)))) (q (q (q (w 0x257453388ef131a 0x1fac3d18815100e 0x29644ea89db0fde 0x85c0b485b501ba) (w 0x400d80fb116e 0x5344fb8864825b 0x16d4485839106d6 0xcfc1af4701842e)) (q (w 0x2144380895d199a 0x172c2e385bd11b2 0x37407d88b7025a 0x22540b4801b0a76) (w 0xec44c6412d8002 0x14c41afc437087a 0x29644ed87e7145a 0x2d02380c0010a32))) (q (q (w 0x219240bc98d142a 0x1bf46598485010a 0x29dc627822d0cae 0x276c0a8869b155e) (w 0x14c43ec89e7150a 0x44858519087a 0x18d465b41518722 0x276c1168aaf103b)) (q (w 0x1f6439389e706ae 0x208628c85310fc6 0x16b431a812708f9 0x10dc2f2849d092a) (w 0x85c45b83c91042 0x285440b80910a0a 0x21442d88151131a 0x14941c885c70b7a))))))))) (q (q (q (q (q (q (q (q (w 0x5a400d834b0a76 0x444a812d0e02 0x16b61f9872082a3 0x2574666833f0a52) (w 0x14ec096870102a2 0x4b600088950036 0x5461c881bf032d 0x2afc255828d0fcd)) (q (w 0x27042ef84650ce2 0x214426086650576 0x236463085c90b7e 0xcfc0a283f5028e) (w 0x29644ea815112ba 0x37448589750a32 0x22dc10b81690b6a 0x7844c6843d01f6))) (q (q (w 0x6c44a812d0252 0x299c1b541518002 0x172c46c814512ba 0x54410b81291216) (w 0x6c06e80fb116e 0x4b4000889502d2 0x119465989c082a3 0x14c43ec89e70a7e)) (q (w 0x6fe52c8519087a 0x1f644f385d70a7d 0x1dd452c85190a62 0x4a41c881bf131a) (w 0x1a8403a41e18002 0x1d8432b8c09189e 0x1c5438e86fd0ef2 0xeec1de87a3109e)))) (q (q (q (w 0x1f8c3ec8239047a 0xcfc2988a7318b2 0x16fc428407587ea 0x205c1b5c5c9051b) (w 0x16d403a843d0baf 0x1d644a821112ea 0x22dc1e4835f18b1 0x51c0a088d900ea)) (q (w 0x7844ae833f028a 0xa0c28c8a5913aa 0x444a81690036 0x214203ac151025a) (w 0x7142e385bd0cd6 0x242c1c882850b6a 0x54428c87c0838b 0x225409681290722))) (q (q (w 0x16640e541e18002 0x270429f88130352 0x8f41c38275155e 0x1c9c3a989e706ae) (w 0x146429887e30fb2 0xd7c00089750036 0x78410d886f09ca 0x71445b83c903f6)) (q (w 0xe442e588d9027e 0x444a801b0a32 0x1d40a8812d0252 0x514390415182d2) (w 0x1d40a8895d038b 0x1e203ac12d0002 0xc12096c67b19d2 0x1a1c208415187d6))))) (q (q (q (q (w 0x225410885d683c3 0x3ec43c8c70860b 0xd5e2ca85b5116e 0x1d41afc6b5136d) (w 0x16da03ac00102d2 0x16fc3228851038e 0x242c2e4865f0b12 0x14ec29281c7841a)) (q (w 0x403a816d02d2 0x175e3658cfc8823 0x1504557845f0045 0x14c421e898d19fa) (w 0x1d0c3a08a2d13ce 0x236409a81ff02ee 0x1d407a85190822 0x109a208c0010036))) (q (q (w 0x278c1f7877b0646 0x1d1c53187b11a6a 0x80c1e480f50e86 0x197e13a83888bcb) (w 0x33a454a8315080e 0x1bf42c48cff0c8a 0x214428586650bba 0x172c48585c90b7e)) (q (w 0x169c2d886508b13 0x162629d85250b12 0x10f4168806b1099 0x194610183c901ea) (w 0x26a42f28063161d 0xf2427284ab0f06 0x12ae28c80f50406 0x23ec198865f0629)))) (q (q (q (w 0x172c146864519d2 0x14443228a95080e 0xfbc213428d9216 0x5f469a81cf017a) (w 0x1ecc3a487270ea6 0x14bc04b87e30e3a 0x2f610183c901ea 0x166414684e30955)) (q (w 0x21bc328898d017a 0x4bc09c85890426 0x29644ea89650252 0x5a41a585190b96) (w 0x6c07a816d12ea 0x420888b70406 0x8c4e0428d80ea 0x1a7c2a2845f1026))) (q (q (w 0x354638898d088a 0x298c2598b9313ce 0x1d0c3a0859f0b32 0x236409a86470dce) (w 0x104445b83c9051a 0x5b400089750a32 0x8e00d807501ea 0x257206ac4070711)) (q (w 0xd62011c0010046 0x298c5168b9305da 0x4011835e851b 0x1c9c4f2402382d2) (w 0x33dc294841b0fde 0xcfc36980f51976 0x2b9c24842ed8276 0x104619f820318e2)))))) (q (q (q (q (q (w 0x6c03a82ed0045 0x1d61c98cb28047 0x5a601186ad02d1 0x22ea248c1350f01) (w 0x2a1417d44e381f6 0x231c3c784450b3f 0x8d42ef83ff06aa 0x2b2c2a143ff867e)) (q (w 0x8d421e8a708bcb 0x197e537852e8ca3 0x19ae12f846715f5 0x19c631586371361) (w 0x203440287730b3d 0xcfc2ef82350bd6 0x161c31e86dc8b3f 0x1a1e3538a768c7b))) (q (q (w 0x194611a843d0ca2 0x14a2067c42b019d 0xf7c1b9469f880a 0x1e42373c13b067e) (w 0x1bf439389df0cae 0x150c2ca87ef0fce 0x1c063658519188e 0x1fbc3b0c72706b1)) (q (w 0x1b2c38089db0776 0x239c3c84701846a 0x19f4303477586b2 0x2b7c2f385308ef7) (w 0x1fbc3f38727145a 0x3d428c813b13b6 0x1e0e37187028f03 0x1a5a3d8ca3d126d)))) (q (q (q (w 0x17242f047c18cfa 0x51434f45e191b2 0x51c12f85e48d3f 0x1a7e19f869e84bf) (w 0x14a2410cc2d1375 0xbea294c33f028a 0x277c3b78815046e 0x8d42ef879d0f3e)) (q (w 0x26c58a4847867e 0x2e7c3c84855839e 0x298c51689df0a5e 0x1b3c13086e68f23) (w 0x1d863b0883c8dcf 0x2d1242fcae706b1 0x219e4f2878f13ce 0x1dea328c6210ca1))) (q (q (w 0x179c1ac477b88e2 0x1f9c39388799726 0x1b14294489d8fde 0x13f627e87c09153) (w 0x26323e0c6670571 0x14fa45fc62b0c5a 0x110c0968a591336 0x14bc46c8437088a)) (q (w 0x1d1c53e84910a62 0xd643c7879713ce 0x17cc375851901ea 0x231611a8975117e) (w 0x199c348c2e90d21 0x2574666852891af 0xfa446c88d70572 0x14ec33d8c91025a))))) (q (q (q (q (w 0x234668412d9216 0xcac27e886f0176 0x3ec0fd8793063a 0x236445b8cff07f6) (w 0x22fc1828021107e 0x14a644a89450776 0x164c13e87c10df9 0x181423b88510626)) (q (w 0x4b4342860319d2 0x4b6485867b1922 0x236223bc67d18b9 0x214407a85d70b7e) (w 0x293c01085b7112a 0xc2429f47c18d5a 0x279c53e8531086e 0x23143c78797142a))) (q (q (w 0x22dc07d83c906b2 0x293c11a85190f82 0x263423b8a5913aa 0x2362184c8bf0d5a) (w 0x231429447c1860a 0x8d44c683090776 0x4b435689d5149e 0x1ab4527898d136e)) (q (w 0x207c4e8412d917e 0xd0c393880910da 0x14bc32f87e30fbe 0x177c53b8443088a) (w 0x185407a8519046a 0x14a64238d1a8613 0x83c1f186830571 0xf3630a83cc87c7)))) (q (q (q (w 0x236232fc3e90f25 0x2c42db813f00f2 0xf241e383bd116e 0x2e7c2974079938e) (w 0x1e5c4048a7d079a 0x30dc03c83590f2a 0x1dac3f38445006e 0x8d428c879114ee)) (q (w 0xae203cc5df0c2a 0x1e443a140b18d16 0x21b628c80f50922 0x8445b80fb00f1) (w 0x263430a886d112a 0x1e64ea85cb11b2 0x30dc29f813f1025 0x279c53e852f0b32))) (q (q (w 0x1114221878f0f2e 0x22dc07d8a7706b2 0x236403c83bb07c6 0x271c28c89d50b96) (w 0x8d4557890b12ea 0x27042ef8615128a 0x1e635689b7025a 0x1c7412e8bd91879)) (q (w 0x1df457583bd0686 0xf34406872706b2 0xc242ca86fd0cae 0x177c53b84450dd6) (w 0x1dac11a87e7006e 0x97630a85190f22 0x204c2cc86e30e99 0x7ec380853f027e))))))) (q (q (q (q (q (q (w 0x8446c88b70792 0x110c12e8895060a 0x1e4453b87e7088a 0x26344ba89c70a32) (w 0x4fe2ef8615046a 0x225412ec021116d 0x4fc184c0f501f6 0x101c61f413f931a)) (q (w 0x338c5db82d5051e 0x8d409489a9103e 0xe8c46c8c370c2a 0x25d4375816d0bae) (w 0x29dc22184451216 0xf3430a85df0a32 0x1e4a147c945046a 0x86c1fd886f0656))) (q (q (w 0xc145d688d903ea 0x14bc2ca828f112a 0x279c3b7880914fa 0xd643c787950f2e) (w 0xeec11a898d0a32 0x27045578079027e 0x1ab44a289b7025a 0x1ab44c689450612)) (q (w 0x211c44287c080f3 0x1e44ae86e7067e 0x25144db89c10c2a 0x1e635a812d0d5a) (w 0x24aa096c5c70e69 0x2c203cc0790d5a 0xd0440540b18cce 0x256c303413f8686)))) (q (q (q (w 0x9e433f8a590fce 0xeec10783e31062 0x13c4301428f9216 0x7040da88510cfa) (w 0x1bf40eb866717b6 0x16d4485828f0b6e 0x14fc2308676836b 0x2f641f786e50e06)) (q (w 0x1d941368ab9064a 0x3e4630871d104e 0x1dac3e287e710a6 0x20c417b89d514b2) (w 0x271c1dd820f07c6 0x10f4310890b12ea 0x3ec45b80e901fa 0x9b61b285190ca2))) (q (q (w 0x2ae40e083a517b1 0x1c74306825904f2 0x279c29f803708be 0x296440688050ee6) (w 0x199c058868b105e 0x6d413686fd0cae 0x18844858975138e 0x3f406e843d046a)) (q (w 0x22dc10b85b501d2 0x194407a889501f6 0x1c0a01bc5f30a32 0x2754050867707ea) (w 0x7843fc88270d42 0x23646308abb159a 0x221407c880914fa 0x1f1442987950f2e))))) (q (q (q (q (w 0x20c41a882f70f3a 0x25d437583bb041e 0x10f411a86211216 0x146432880fb116e) (w 0x1782050c33f0be6 0x20bc40687a3110a 0x16dc37e81d70cae 0x2574666833f0142)) (q (w 0x10f4310853b006e 0x22dc10b85b501ba 0x194407a889501f6 0x11943b840378a32) (w 0x188401b89c1155e 0x2514495835f0a32 0xffa01bc0790d5a 0x101c1c240798c2a))) (q (q (w 0xe540a9819e8143 0x1a41038af48163 0x1f458b87f0836b 0x1f61048199010e) (w 0x17720f0c3f300e1 0x2dfa104c585042e 0xecc1f2426d8d9e 0xa3e4fc8cf684f3)) (q (w 0x16142ee85b1035d 0x2a427041af8422 0xbde117835085ab 0x27d20a3c1470cd5) (w 0xe443254309822a 0xf961c58cb2874b 0xdda1f7c1530931 0x18b43bd43778c72)))) (q (q (q (w 0x126630a8ab687ff 0x2e222f0c6d3190d 0x1b34403464b8722 0x11de31684768ca3) (w 0x34e2335c6cf1719 0x1b4468d468b8c42 0xebe2ab83ae8d43 0x1f5a32ec5830cb9)) (q (w 0x159425946e38ace 0x19562b086548967 0x204a27cc38b09f1 0x4cc3ae442d885a) (w 0x1a7e365869e8dcb 0x33f2373c55b12c9 0xe4466e47018ab6 0x9c630a82708e07))) (q (q (w 0x19d23a6c6d31399 0x18542cf467581da 0x179636985e48b3f 0xbea12fc6d304bd) (w 0x1b445e942fb846a 0x19ae309866a8ebb 0x211a14fc43d053d 0x158433a47658c2a)) (q (w 0x1dc60378b908ceb 0x17c23bdc43d0a61 0x1ac0be445988b2 0xe746634791840e) (w 0x195c610868e8f83 0x1a823ebc3cd086e 0x1dbc17d47f99452 0x10b42fd42fb950a)))))) (q (q (q (q (q (w 0x2f42cc84aa900f 0x11ac2c4821310de 0x14fc094812f0272 0x25d428c889d0dce) (w 0x271c176895d0046 0xf241018aaf1382 0x175c46c81c7116e 0x156c292853b006e)) (q (w 0xd7c3568945112a 0x80c37340bd8d5a 0x71c06a88b70252 0x29644ea85d711b2) (w 0x14ec29282751716 0x156c176895d1216 0x2362255c6ad112a 0x2f44ea85cb0e02))) (q (q (w 0x144454a84ab155e 0xdc4e380230c1e 0x1ab44a288950ab6 0x1b9c09480d4817b) (w 0x22dc28b87190406 0x9d43c881c710de 0x184c3f189c10e92 0x146429d85250ef6)) (q (w 0x156c011860f1216 0x172c52c89c7112a 0x156c17641c78d5a 0x12440e388d885db) (w 0x26dc3bd87e30e92 0x2634176895d0d6a 0x22542ad8037017a 0x2f635689450a32)))) (q (q (q (w 0xe4430983c51381 0x2f4325898d06be 0x1ab44e380370046 0x2f41088bac838f) (w 0x14644a2833f06ae 0xd5e35681c712ba 0xf2445b85b706d5 0x263421e8c590776)) (q (w 0x71c4ae833f06ae 0x71e28c86ad128a 0xd7a1abc5cb13a9 0xec20e3c6ad038e) (w 0xea628c848b0752 0x6fc3ec81291869 0x6fe52c85190ef6 0x299c0df83a91319))) (q (q (w 0x296401b80bd12ba 0x275434f835f0d5a 0x1ab44a281c711b2 0x11f40298284837f) (w 0x1444245829d152a 0x1c0a14ec5c70122 0x324443280290452 0x184c4e08cb304ea)) (q (w 0x1ad44db829d131a 0x299c4ae860f1216 0x8c46c81bf0bf2 0x251401b80bd038e) (w 0xa635689c70a76 0x2205ec0571805 0x17ea0dfc50509f6 0x184c4db41c78262))))) (q (q (q (q (w 0x1d02114c6b51382 0x1ae401443c58e52 0x164c27a88508053 0x86c34980cb102e) (w 0xc74195886f011a 0xfec4db82350f26 0x23641e481fb0d6a 0x14440108305116e)) (q (w 0x2514495898d112a 0xa42ab855b0aaa 0x12ae35c86ad13aa 0xffc27e830b04f9) (w 0xbc24a427d8c5a 0x4b45d6402f8342 0x126227ac98d112a 0x1854508846b0482))) (q (q (w 0x25d44e389c1155e 0x1c94383866f0cf6 0xfa41fb8a851012 0x1e4c3c787950f2e) (w 0xf2419584e506b2 0x85c10d88b710de 0x225428c84f503ea 0x156c255830511b2)) (q (w 0x24ac11a80290aae 0x89c39842418d5a 0xd7a096c817025a 0x1ae435689450482) (w 0x22544c6865d0483 0x1ab401485570ab6 0xc40e84188957 0x24d41d885d30062)))) (q (q (q (w 0x2ddc4ae8a670122 0x12ac10b88b70792 0x149429d830511b2 0x155c4c682410aaa) (w 0x2514014855b112a 0x1ab41af85e30d5a 0x191414e44ab8d72 0x299c29d890b053b)) (q (w 0x22dc1e48b7712ba 0x251418288d9042e 0x263412084ab025a 0x15542ad88950aae) (w 0xa635c86ad0052 0x1b4c31486a715f5 0x20c43b5412d8276 0xc1607d88a48483))) (q (q (w 0x12ae45580fb126d 0x22ca272c4e31291 0x13f649f84fb81f6 0x24f4282c0fb1161) (w 0x26342da8a428b13 0x15542ab8895042e 0x3ec07a88b7006e 0x1ae43568029128a)) (q (w 0x1e8c40a8bba806f 0xb8a2e9c7ef0fd6 0xb8e2de82b50026 0x3ec45b80211319) (w 0x1ab401480f5112a 0x270433282ba8baf 0x1ad44db861306d6 0x1942314c5b51216)))))))) (q (q (q (q (q (w 0x236232ec7ef0f46 0x8c314869f8bf2 0x299c07d88b7138e 0xa407a8895006e) (w 0x1a322ebc6ad0bae 0x263411485b504ea 0xb7a114c21711de 0x199c04f82cb0cfe)) (q (w 0x11e430989c10576 0x1ad42e48073136e 0x26342da860f1216 0x257434f821711de) (w 0x271c011853b0452 0xdc07d88b70bae 0xa407a889501ba 0x1ae435689450d5a))) (q (q (w 0x288c07d825c8047 0x155c4c682830052 0x1ab4011855b112a 0x3ec5274073806e) (w 0x1cc4778217116e 0x156c2ab8895131a 0x37401b86ad0046 0x210c48e40238052)) (q (w 0x248c30889248053 0x187449140379736 0x248a039c8430052 0x208204fc61d0c46) (w 0x187c0a442298e1a 0x33a42e385bd172e 0xa401b860f0cf6 0x8a40118001013e)))) (q (q (q (w 0xa635a80230002 0x139407a80211131 0x108c0bb40379292 0x27e3f7889d0e92) (w 0x1fd404f8b550a89 0x9d406a864b0252 0x244c2ac86c50a32 0x183c0148511152a)) (q (w 0x27e0ef80230002 0x25841d487811131 0xa42ac86c5013e 0x226204fc0230002) (w 0x27c46e83a90e02 0x26ec4bf8949006e 0x156401480010d8a 0x22a440040378046))) (q (q (w 0xad400480131192 0x16f42e58559063e 0x142c332868e813f 0x171c1f48b8b013e) (w 0x183c01b8c910cf6 0xde01480230002 0x27e4dd86111389 0x35649e8611127d)) (q (w 0x223c0a4c3910509 0x2a542a18129026a 0x24044c388d30a22 0x156428c861d0c22) (w 0x8c000860f0d8a 0x52444642298052 0x2a542a18129026a 0x34cc30b89850a22))))) (q (q (q (q (w 0x146411489b111fa 0xa430786c50ab2 0x5260118001013e 0x401b85cb013d) (w 0x13f444e42298046 0x199437e83bb041e 0x1a0c2de83690b62 0x261c2888a950572)) (q (w 0x183c30e86111202 0x1c04446425d8b8e 0x1bf410785890752 0x16f45cb85b10cca) (w 0x144454a82b90d06 0x23f44688617130a 0x5242e3825d1362 0x27c014860f0d8a))) (q (q (w 0x1564000803701aa 0x22ca014c2290046 0x1e740108a6318e2 0xcfc3728a03111e) (w 0x255c4c388d307e6 0x4362861d0c22 0x25520a4c0230ab2 0xa40a488d10bf2)) (q (w 0x401b80d50452 0x1c34014c0230ab2 0x1fc201bc6b50046 0x1ae401b40d582be) (w 0x8ac5eb8912806f 0x8a612983828293 0x1f4a12ec217024d 0x3448582bb8d62)))) (q (w 0x2602165c011000e 0x277c3ba42df8d62 0xd5218fc23514c6 0x4be1a1812f09da) (w 0x34d41ac823d1089 0xea6115838686d3 0x6c40f782dd018d 0x363))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,6235476935654773530676),(15,7969822202789947973780),(16,139101711081625),(17,139096274690133),(20,9335079420976576520277),(21,548888),(22,98967322140813),(23,37887480827245477927309364557297950856),(25,59243416400319521383055493),(27,16979255381),(30,1643850149081956356),(31,1040435979876753577),(33,128450951049373550557331463),(38,113260906135695),(56,140199812562974),(57,1026930677478531177),(58,1121523313090568342),(60,314467903544966805623409025044),(62,5152266890178884779361178118946942),(65,7969916788280344584325),(73,9298122900031526633561),(75,2048751176628746425861783922286597),(79,9371981942711529709673),(80,6789226072425796722838),(88,75263602088697212062343304),(92,7637744768021773295756),(94,8560262142083442728969),(95,104465954168995),(96,7416311777694326096007),(98,53199193175658590463164552),(103,262470492295739760873408970758),(105,140203236565158),(106,76773541770015293968515198),(111,14942159953224739758086),(115,15089819494548301324294),(117,36573806527533662142373929),(124,812120101089538250969568321543),(127,8707908148417860542626),(129,207993875794555023565875363844),(143,8117540287063193264261),(144,76170185763930494244798588),(146,7822243731756700311687),(147,954862087519248519),(149,8052809885671217246535492279984153),(150,2109625641027444646751466701504537),(151,217903743006320565560457461779),(152,2941239),(159,32702415023542671729326757736682542253991788879876),(161,846786653429897554816993058823),(163,217903744076398367667885776903),(164,127558852305022),(165,9371662145907978174590),(168,1819512527802261548),(176,972895730502393991),(178,963870386419859607),(180,6235476935654840655957),(181,534854781771479588856430534789),(183,6652887868124980829597840403800087),(186,1866199586675566982899421140910088),(213,10939727924),(215,76473745506021691867996212),(216,3245579248972817609419290917798021),(217,986374640124461203),(218,257518126310462717474587705361),(223,119860794826885),(224,102266259734690),(225,262474118076966323544475885574),(226,9408956436275995795479),(227,93998336375069806460190758),(228,7951437456570546440298380358909958),(230,972891882077593760),(240,1148516865254285364),(241,1783483730783207455),(242,292172589650920817312087097366),(243,1400666216913584157),(244,47522050948155554692703369871835144196),(245,8117414156583860076684),(246,8117283551094752051340),(248,170158465513752715301670901531484764012566),(254,84628054139606348930883592),(260,1121517267454238873),(263,1139514621251829917),(271,851279847053607069),(272,990910679572062229),(273,2941237),(274,9150409306713055330424),(275,120960776265888),(276,9408668240540165521570),(283,107598235323386772274356229),(287,7221260807318735326679160785797124),(288,89766579484054497595400233),(289,9298230997419579539660),(292,125907236135081),(295,631424377863970484799402336309),(296,828761848849604741),(297,1148522920622260386),(298,125355601207437),(299,1026919682631049348),(302,7822230223706731487367),(303,26599578134316076675440647),(308,3991994021096221501340137090413146846458331140),(309,255046176716752421241219235862),(310,12618036865563303231561),(312,292187098531873319065309487142),(315,107599010100150317097918532),(316,860291444757594268),(317,1040432681274491015),(318,8523328117689812320390),(319,1035923583082487942),(320,1035927981732978822),(322,9408668240540165488790),(326,4649841501463635461889897146413960515029188614),(327,10367601642015257993238),(334,5172640911276002129788888214159513),(335,31133566511758590756855849),(341,15827837887833285271574),(346,17114431623),(347,119860794556553),(348,1148548759145513122),(349,1121476580557750356),(350,824258248752439446),(351,886396201694690895436865437737),(355,15680218908594258329668),(357,10939727956),(358,11474329710398611537961),(360,126033652970117782307250201),(361,1135026966892191868),(362,71334740861516989099909265),(364,589428548463732511108972005697780283940902),(367,136902620119112),(368,901327947572963502295234478148),(369,1148531168368820276),(370,130870204740245898366582796),(371,75264155630653003640766633),(374,391859900516835353),(375,139650191564854),(379,11363464594523139973161),(381,8621046651157975999391358970568708),(382,108203214755541699464142895),(383,108203214755541699262930991),(384,54709649410832983379918876),(386,6715317451105015078933),(387,119688268305299409180672066),(388,707149264137011284),(394,1144045712428351662),(395,131404995559591),(399,1032518465439133596883513319444),(400,140199946797086),(403,1387177408666705956),(420,77076400513297743734030366),(422,1135026966690889852),(427,136350113185912),(430,1117014217448464504),(431,139104864895076),(432,136904633532516),(435,1144034166146932862),(436,6247244631740855176926266120110086),(437,136353133355128),(438,1396149973036613654),(442,6715326459403781218327),(443,125907840344228),(444,309521886043736398337828888605),(466,855784545856987271),(467,75264155630653003640676486),(468,101167352012950),(469,125732122559045669837373448),(470,9150287705672744869909),(471,31133566511758590756855830),(472,110514073313433),(474,1135011022027194523),(479,981897982156111924),(482,10367601624420723245078),(486,13134568225872583925796),(491,138548666638360),(495,11474406286437831090198),(497,9408978992213727133853),(498,1040432131384615062),(499,138551150149807),(503,716156463525953590),(508,55616823422432118175875205),(511,127007486189734),(515,860288145685758111),(519,11363649245956354228265),(520,3210116305033915244569),(522,139650796011678),(524,126458200121478),(527,140204377211000),(528,136902688047273),(530,77078319204407881947021516),(532,80273342496835),(534,262474421489161483201370275844),(535,586853704731496090487578239174),(536,1387164214124494893),(537,887298196832829572),(538,896305396087570564),(540,120960776249504),(541,107599010100150317097787465),(547,11953868503918762827780),(548,9187307297360724541588),(553,631419546219547743431612039302),(555,1026937276964864197),(556,584377824689800799288105926788),(557,1026937276696404100),(558,1026937276964839556),(567,9408663735841026416790),(570,10921224683490514378760),(571,15503843529),(572,963883583378350214),(573,1819512527668027438),(574,1035945575865442438),(576,8560226109437932273733),(578,5172482445883365803653988177166472),(580,119989097627488584571437060),(581,110514207531161),(584,10330573045875393896468),(587,9371648634557662142485),(588,13134545706772720951337),(591,1139538264443093156),(592,140199007158302),(593,13134550211474074664996),(594,810733705034899477),(595,810736454149242896),(596,129755862401193),(597,7379508363184359145493),(599,923326993851793540),(601,126034243319974085320417305),(602,932334193106534532),(604,119989023840511190087385094),(605,986377388634980484),(606,84628054391816724358004743),(607,119860593524899),(609,9187302791561939550332),(610,7969916788280344510597),(611,126034354072504369630814285),(612,126456051982423),(614,126034870567830383797878834),(615,5152348594221846531311549372866581),(618,130857454641328),(625,9371648620261259255829),(626,9371756723147742289941),(628,544749234551770163685759361172),(629,139648446734364),(634,77078356169914583492395032),(636,631407152995754114171500994708),(637,8486204891529061244949),(641,104465886789671),(642,8412417914134711410709),(644,684626310412361752),(657,257522056942897136030431387656),(660,2393581855892634949342602126073897),(667,102763306808175503287689289),(672,1540279456911376406),(675,1860035030454681622),(677,7969822202789947973768),(709,217895582757038166813528211476),(710,37782178872765186451062813),(711,1040450275608436886),(712,824258248953766023),(719,32644797613767974375989252),(721,7416419864085382987912),(726,1148554252474900535),(731,139101979771037),(742,2535563671855448907461402672087084),(744,138555109138552),(745,849262534098836176721727119398),(752,1396163716931960851),(754,26599578134316076675416086),(758,37782178872765186585305117),(759,1148554259253665912),(764,3247018816873397919775),(766,139648178298904),(767,7969880750134456926341),(773,1148545463832068262),(787,1121523316177813670),(798,1121522214787023001),(799,217903743264651543786459176980),(803,84628054238688839737745430),(807,815238954265788563),(808,1396185707164639254),(809,102266461036706),(810,4464580488029794410516),(814,1544804494867865622),(815,57728421734604559184298004),(821,13208364209366677250121),(822,1135037413527748780),(824,136904834859108),(826,36573843357952170841579545),(827,1648378493358686254),(828,217903743264651543786056499220),(834,1148545463832142025),(835,2109620689267213718252972486721556),(836,1144045712428294318),(837,107598198429891477224464425),(840,1071986469257060525),(841,120960775880849),(848,11437445230550093045801),(853,89464348038143194538647559),(867,227807566732857296067947053076),(877,2535519103596072102388280030576660),(881,299617156656046268773577433113),(882,35666558688424741988196377),(883,35666521794923948306251796),(884,129661906236050908331286557),(904,1751936540138848260),(905,136897519493157),(906,1769950938648330244),(907,1787965337157812228),(909,1396163716932083743),(910,1823994134176776196),(911,1062977069167222960),(912,140204376522782),(913,3514711),(914,3514653),(915,3547445),(917,128452353101016640017170444),(918,136347898544158),(919,16711491737),(922,1139547059999326328),(923,126941269622481847775969294),(925,26297272851911974570049567),(926,1076477972511776935),(927,8154442778558623580184),(931,3514649),(932,3547417),(933,3210116307782828728345),(934,846844681869239042170750574599),(935,55617266207344130883035289),(936,16979525716),(937,3547421),(938,19608161676624737146870827046683254806),(939,3514655),(940,4605525872183853048983273107377499559612850198),(942,421967749342159458715783104809592705564676),(944,1697890048424574996),(945,121509860581523),(946,93997782959226897801060393),(947,10920940888539839766533),(950,1337603178216423456),(951,3481897),(952,693273021577906737622934560788),(953,3547433),(955,1783483730447679532),(956,1819512527466643500),(957,102762421305909871135760404),(958,1387137825308483604),(959,14499618272979467206722),(961,14093884494345342246974),(962,130855374028969),(965,1031434828875595929),(966,2109588500407897874208609993408520),(968,10330573038178409807889),(969,18740564052032768300023828),(972,1535760461839237140),(973,62870636653085369849487502),(977,3547447),(978,83571004309528),(979,756685010740740136),(982,1491011),(984,1121497474365194292),(985,3547457),(986,15237406969483745345561),(988,15348154995619142377510),(989,12618036865012607426579),(990,25390246441303524251942918),(991,1026900988382969956),(992,136904768299161),(993,12618104419007823683606),(995,3481929),(996,3514697),(997,15385134061506068627506),(998,136899399024664),(999,14610298737421724516418),(1000,900800198816596040),(1001,954843394345042004),(1002,1134987379439861884),(1003,3969848465594639959279380343780892915039281188),(1005,2941269),(1006,1121523313023107126),(1008,26297272838392927807021076),(1010,131403989049519),(1012,824258249356419222),(1014,990910679036272800),(1016,1143994578694602878),(1017,963850593599782998),(1019,1121496371229933622),(1020,11400551742402673942569),(1021,819735405523927094),(1022,1035908187637710950),(1023,684627416702812184),(1024,810728206269186100),(1025,657604719426961424),(1027,3991994021428548795083833469492981830307168260),(1028,3481957),(1029,32702415023542671729326757736682564768141433520132),(1031,3449191),(1034,3481959),(1037,1121523311009832984),(1042,75261388186634251780956182),(1044,31133566489239492302766102),(1045,15237560108916392214578),(1046,3209981195945246973981),(1048,126034354072493372836585513),(1051,968375087236669593),(1052,4464598511229095051300),(1055,127007083143303),(1056,138548934582325),(1058,51177427936563469212387987540404125700),(1060,3121473),(1061,51177427936563469212387987541813526534),(1062,15348087403687419478024),(1063,3383679),(1064,1117012568181407864),(1066,3166850113202627106908418604445470220431294481),(1070,7268841412844082880644),(1071,1265544484197007380),(1073,262463237744567271133242507268),(1074,9150409303414520447096),(1075,36573216159650315363590169),(1084,8458527407524975764585747292004372),(1089,815235655193903188),(1090,1396163716932059167),(1097,17613609726801645310645872814238875652),(1102,849258604979174418986444431380),(1103,1044962120432017577),(1107,1148556459015700687),(1118,257522055762161382530610438152),(1123,257522057164172478927826354196),(1124,711649014467035166),(1135,851277648030400656),(1140,37782732284096247601995805),(1141,981901280825409620),(1142,130857454837965),(1147,13208413748962577801223),(1149,139103791849648),(1153,923324245609709713),(1156,6752269527285920596103),(1158,8486475169636828758163),(1160,103366404595866019574505497),(1165,10920940921525658525704),(1178,972888033719558280),(1185,138553901129830),(1189,7969961814377993674887),(1190,83571205636120),(1204,8486403092793753395252),(1209,9371972920119111884869),(1211,1116972980930379896),(1213,139650191056927),(1215,9371972920119112179817),(1242,855784546662424726),(1261,12618104419557713813526),(1262,6383316631413488566420),(1263,3416421),(1264,26599578080260235085398024),(1266,11363577188362450542617),(1267,3383639),(1268,2810185),(1269,3383607),(1270,217896187293743957622208512008),(1275,4462669916623847844076646281920645),(1276,2810137),(1278,112162266054686),(1279,1540279456911220758),(1280,11437512784544503603222),(1281,11437373172956055117855),(1282,12544200349122673844244),(1284,16711122996),(1286,12147720312),(1287,7969822189595405762696),(1288,108203214782563847118823494),(1289,119307280253000),(1290,119305065267224),(1292,12581210931410294685766),(1293,2793793),(1294,12654862798066708676628),(1297,833250051756556328),(1298,119307279958088),(1300,2548021),(1301,1148519072331456662),(1302,3416405),(1303,9371914354632258535496),(1304,1391646373744869408),(1305,140204644991006),(1306,977367990826237982),(1307,1121515067961417897),(1308,1044953874296258696),(1309,17047715961),(1310,16711753912),(1311,8117540287063462060180),(1315,9150274193224595308596),(1317,16979230772),(1324,139654620700759),(1327,574473094970082794893887996036),(1328,9371635123209427206198),(1329,3416373),(1332,139102986543292),(1333,1265544484197122068),(1336,217903139613466041255649902612),(1339,2109620692289638961272484285153300),(1341,128150748948012475185659933),(1342,3514709),(1343,139102986403949),(1345,9298185943824139755625),(1346,3383655),(1347,2941285),(1348,107900983300638041969311782),(1349,12544182333623511703572),(1350,118761215754333),(1351,1148518522441425049),(1352,1071984268623323333),(1355,101166009729078),(1356,13208332683068834390054),(1357,302093036513242585241462652948),(1358,136904768421977),(1360,1121498015665127448),(1361,2531625),(1362,65288783422205409042309253),(1363,1387154318989631508),(1365,812120101089475198925517692953),(1366,1387141674270367780),(1367,136354877857879),(1368,11437512784544503603238),(1369,1396185707164639270),(1373,107598124629397786098835497),(1374,11363757346091440709657),(1375,12617969311019002544183),(1376,1387177408264028180),(1377,130857454665901),(1378,139646433148958),(1382,102762421323925919114084425),(1383,810733700538114069),(1384,8486358059002946240680),(1387,812119194395110487953636663321),(1391,11363577185613537116185),(1393,139654687867004),(1394,10330793722806957973524),(1395,2531609),(1398,314463369482712331315556114457),(1399,12138353964002841231380),(1401,2810165),(1403,84931392655893696445202454),(1405,217903744076384856869003640854),(1406,7969898772232433442952),(1407,15975263202941212065817),(1409,227807566732857297717214494740),(1411,4353679326864830840857),(1412,84628054247701536751951879),(1413,1396163716931960863),(1414,103367511405016790554009622),(1416,89464237222577360865640456),(1417,7674624745369370738828),(1419,716158662482231443),(1420,1121523864054464665),(1422,139650795937950),(1423,7969822190145161576469),(1424,11437512780696078565407),(1425,31133566403654604560826376),(1427,93998336303003415255498774),(1428,963857191877664901),(1429,7896161325634938413108),(1430,1400652473018236948),(1431,972895730301067411),(1432,9150553435095270719608),(1433,35666706275905724880175124),(1435,109413756493959),(1437,70427898954367079189643417),(1438,7969822193993922060423),(1440,1139529466739499168),(1441,972891882479943837),(1443,703177750965524787600768081940),(1444,1121524414547656776),(1445,65289410679057909577621637),(1446,15200531496286605164612),(1448,7969822190145161576581),(1449,136904701575352),(1451,127558851551271),(1452,1040435979876753583),(1454,846777897163235461),(1455,7932928701997742473352),(1456,26296424243129542303277076),(1457,127558852092039),(1458,886400735498763035596462563366),(1459,77076031591943567542861958),(1461,139654620749944),(1462,108203214782563847118823462),(1463,70126220906302428157116551),(1465,792721505079361672),(1467,3210003715043230998548),(1468,6752319063033396625460),(1469,9150485846462082768921),(1472,113648325103574745883541545),(1473,1148519072331456665),(1474,9297978755151536250903),(1475,9298185943824139460677),(1477,140203236188329),(1481,126033763704625420093005844),(1482,10921224649951651635236),(1484,13208364209366676987945),(1486,299617156656059768576068075528),(1488,1866199586674829216723113083084820),(1489,56830784658962734433899197080849817622),(1490,108202698242201285109932073),(1491,9150490359409638965264),(1493,1144034165945630846),(1494,120959769247897),(1495,76774722469722402436710526),(1498,37480722203628425615786028),(1500,1603340298196131876),(1502,84628054382809525573066757),(1504,13909241365938074451976),(1505,1148545463832150192),(1506,13134568226422474448964),(1508,15237542077474579865625),(1515,140203303690406),(1516,1819512527466668073),(1518,981902380337037398),(1520,12544200351321898524740),(1522,31133566412661804285370376),(1524,113944505508479128345944084),(1525,70126220906306276918108296),(1526,8523368657784785150088),(1527,26598397344524330000916488),(1529,7674633752568625479820),(1530,70125667467949770584162437),(1531,8560262140434175893637),(1532,8560329690579020873862),(1533,8560262142083443769477),(1534,574473094970082798742581878982),(1536,7674633752569565028492),(1538,102763306749625409193877529),(1539,11437512780695877181465),(1541,108203214755541699263078479),(1542,1765480330611507246),(1543,7674638256168252850309),(1546,981886983952621719),(1547,109959619084318),(1548,139649252040744),(1549,4300366066397728973297321344311428),(1550,15827720793143261036564),(1551,1035941177416278153),(1552,591805464962424588981524570308),(1554,1044961021591658672),(1555,7969822202789545279623),(1556,65288783476248604302254213),(1557,972895730301067417),(1559,7969822189595405721735),(1561,7969822190145161560199),(1564,13208620914545437368393),(1565,886422498893990006202122821705),(1568,37480722203628425615786021),(1570,103669742931986839857840166),(1573,85839452097665674579779604),(1574,129757942980784),(1576,1121523315305423032),(1577,1387141674270367764),(1578,93696437024583479422345241),(1579,9187518998432269648040),(1581,103366958002694580072947734),(1583,1121515067961434281),(1585,13872496534515737878569),(1586,981897982155882520),(1589,6789108968389319229576),(1591,846844682976048207787620491286),(1592,1387155418031472669),(1593,15237406969484215246873),(1594,10920940888539705516040),(1595,38387195256937462955900969),(1596,2924853),(1598,118761685901462),(1599,2393542236974973494869998593818644),(1600,255046176679795867854066466838),(1601,15975443364518828613657),(1602,126035018231857714196570165),(1604,1121523315305422983),(1607,17114800359),(1608,17114652862),(1609,17114652735),(1610,84628054328761381772509201),(1611,1071984268623028369),(1612,1387137825643929620),(1613,1148547662922703056),(1615,3247018808625449869320),(1616,11474424317879643684914),(1617,70125667467947571359850649),(1618,136903694680233),(1619,26297272851907576523563039),(1620,7563957791726800871560),(1621,1148545462221480112),(1624,100616455241791),(1626,1044953874296242312),(1627,70126220762173494038659208),(1628,65289410679057909309161607),(1630,7969822188495894134932),(1631,299617156656059759778901180436),(1633,1032478869355378394698168442901),(1635,136904768422041),(1636,107598235323386772274618404),(1637,1044945627623137416),(1638,136353804632183),(1639,139648446701596),(1640,792717656788680840),(1641,84628054184646193696636945),(1643,10330573045875393896456),(1644,9150292209824074612856),(1648,8412679160296561352741),(1650,178283314408939000453610389508),(1651,138555176222820),(1652,1139541563179376841),(1654,11363649242107862130708),(1655,139653412757623),(1656,7822122094977765023765),(1659,12618104419007823290390),(1660,51177306242105847302383458256748167174),(1663,103915929854108),(1664,963886881912594521),(1667,11437373172956055117849),(1672,89464348029142593159110664),(1674,968375087236694169),(1675,140203236565190),(1676,7969822190145161552008),(1678,84628054382816122173046792),(1679,120959769223321),(1681,65289853400915678338285701),(1687,1010191111911895880212456988738),(1688,11363649242107258052628),(1689,125352782102558),(1691,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7be2d385b111d5 0x18cc1d38053113d 0xc3618681c085bb 0x227a1d3c5bf11d5) (w 0x91c65b44ed886a 0x56c276837b080e 0x8340d8424782be 0xd041a941b18146)) (q (w 0xdee289849c8683 0x2dea276c10d12ed 0x1c540e444fd8ac2 0x144e1038c948393) (w 0xdd22c4c33f180d 0x1ce408043758276 0x2ac2080c02b0e22 0x31a201c40304b6))) (q (q (w 0x37429c45d7816a 0x20c411083588c47 0x18a655183588443 0x280a325c33f081d) (w 0x279c63742cd859a 0x1b5c41e88330f46 0x1ac4c6468d8d8a 0xba434a469f90de)) (q (w 0x34458347018cce 0x4ec43b40d1868e 0x1d9c6764703828a 0xf3440687730e4e) (w 0xcfc30a82350b3e 0x1c9c207459f84c2 0x1a8420e840e8e33 0x1ca619f87a30e4e)))) (q (q (q (w 0x3b4398c85f02f9 0x1a940e347398792 0x24020e3cafb06e6 0x1aa40e34767991e) (w 0x31e41ac412d825a 0x1e060378cd68eeb 0x2a623fac98d09fa 0x1574443481384c2)) (q (w 0x1d3438e48178ac2 0xfac3bc80e101e2 0x10c465f817b07e2 0x1e8c19f813b1a0e) (w 0x279c41e87270e92 0xfc636286d71066 0x328a3a6c20f0439 0x4ec09646358c6a))) (q (q (w 0x20761308465025b 0x335a40fcb2d1a0d 0x204a410cc730e82 0x1ce2394c7291032) (w 0x20b239cc203046a 0x1eac21348278656 0x1c6440c482f8656 0x23340a2868c9087)) (q (w 0x265c64885cb07d2 0xdc48f88130d1b 0x1b5c4198a850d6e 0x1bf2423c6c50c3a) (w 0x19bc32b82b90d22 0x265c324866b079a 0x2a1441a89df11ea 0x1b1430e86d71066))))) (q (q (q (q (w 0x292c11a85c703de 0x14ec680884712a2 0x267438689a11302 0xdc35b8995123e) (w 0x1bf428587008d23 0xae42de866711d6 0x171c0f786910cf6 0x1c344d0884712a2)) (q (w 0x34044ca898111ea 0x1adc01b899d0a76 0x22143548c5a8d23 0xdc2e588cd028a) (w 0x1e8c4f3868d0d6e 0xdc36b883d1066 0x1a3630e86c50d6e 0x1a34423c70d1341))) (q (q (w 0x23aa346c0370d6e 0xcdc2de86950a16 0x19ac33782b90cce 0x265c36b8833150a) (w 0x1b1447a8b8b0b8e 0xdc34689510c3a 0xdc35b88470d6e 0x14ec4ce8d010d22)) (q (w 0xdc35b89951302 0xb3619f82cc8c3b 0x199e2af86d31039 0x27ac4f3845f1745) (w 0x5ec12c87410c0e 0x181e09d86d313da 0x199a30ec6ad0c39 0x1ad430e46678c36)))) (q (q (q (w 0x1dcc13082d88c3b 0xf34265844685b3 0x1c4440487b70932 0x1941ac812f0f2a) (w 0x22b439c80ed00ba 0x23d44b383bb07c6 0x187423f80370d6e 0xfcc16644cb846a)) (q (w 0x22b446683c9059b 0x268448f80210b96 0x187435b80370e1a 0x108c38c883c8d1b) (w 0x22242b083f118c6 0x26644b3833f0d1a 0x1adc01b891f0c3e 0x108c35c89388847))) (q (q (w 0x1d4401b86b7132a 0x6141c44423806e 0x1c141388ad104b2 0x33fc46f86950cde) (w 0x23ac19586650dfa 0x2eb410d85bd10d2 0x1ae4288891f0042 0x17cc2e381ef1496)) (q (w 0x20e42658a7e8d1b 0x1a34444856103fe 0x172c46686c50c3a 0x292c11a85c703de) (w 0x108c4a8870d1342 0xdc35b8995123e 0x19ec56182528997 0x132c4cb862d1922)))))) (q (q (q (q (q (w 0x23d438689a10a22 0xdc21189510c3a 0x1ad401b87510d6e 0x171c2de80088847) (w 0x2332265c3b108ba 0xfc40ff85c7074e 0x259c26588890ac2 0x23321d3c9951332)) (q (w 0x83c2e588ad105a 0x23ec37e8683063a 0x23d41d3866519d2 0xdc30e84230c8a) (w 0x171c0f743a78d6e 0xe9e35b8037074e 0x19d444483910539 0x199437e83e3115a))) (q (q (w 0x23340f785bd11d6 0xe9c4a885cb0b8e 0x1adc01b88f50a76 0x23aa0f7c4230c3a) (w 0x171c33d85bd19d2 0x18440f78a4a853b 0x1874322829d132e 0x1adc01b89950846)) (q (w 0x1d4401b86b7108e 0x26720f7c6b5006e 0x1b463a429d8d5a 0xf8e32b83cc874f) (w 0x12521f8c3330381 0x1ef46764423811a 0xd261a489368997 0x26f2244c1410911)))) (q (q (q (w 0x30322b0c64d0cd6 0x19ac54c877f0606 0x18c21643038ac2 0x3560ad80d480c7) (w 0x19422b0c4651555 0x12c249461d8276 0x11b42a0466b893a 0x1eec13446758272)) (q (w 0x15423c426988ca 0x9a2301c6030c0a 0x2572134c9e7150a 0x314154468d905a) (w 0x28c125874f065e 0xe5c0458215000e 0x231c3548a76818b 0x85611a8621087a))) (q (q (w 0x14ba197cbc10dad 0x2a1c5dc4691954e 0x193430a82351422 0x96e12d88928c9b) (w 0x1f3c183859b0201 0x1b5a080c02b0e2e 0x11e2183c3c90ec2 0xe1c33e854f166e)) (q (w 0x31522a7c6050c12 0x188413b459b8d9a 0x29c213bc43d159a 0x26ba302c233087e) (w 0x1ae449d467d8e1a 0x1d8651489e48e33 0x257419f81e70ca1 0x194635b899283cf))))) (q (q (q (q (w 0xa3635483430519 0x1dfe10381ff10b5 0x1d423ddc0550711 0x2602011c9ab0046) (w 0xa523dec86900d6 0x8d40378b1105f2 0x207621e8bc485f3 0x7f2360c6c1135d)) (q (w 0xdc47541fd80d2 0x159c65f483997ba 0x214e2b386d6908f 0x660bd801902ed) (w 0x1b4c133846d0259 0x8ee11d85ea90db 0x34a449c3390199 0xbda44fcd1700aa))) (q (q (w 0xec2fd42f787a6 0xe647b817b0072 0x2d4a01dc70d0fe1 0x22961ca83d38b0a) (w 0x2d9c14a83e90ed9 0x26843578995046a 0x21a4100832b0e16 0x15c04089810c36)) (q (w 0x2a940d08b4b123e 0x2334452899711ea 0xc240a687d302a6 0x267c1e58155115a) (w 0x24e41ca85850d5a 0xc2645682170d66 0xcac036876d0529 0x20405288928edb)))) (q (q (q (w 0x1db443485170436 0x8d45b383e904a6 0x1b7448f860f1692 0x5543e988f5194a) (w 0x1acc49c83c9029a 0x54c466830903f6 0x16141ca86af132a 0xc26356899e814b)) (q (w 0x1ab4449c70b133d 0x2cf2052c0a51342 0xc4c13f8c2704ba 0x16143978385070e) (w 0x2294052825d872a 0x172c46640a58d66 0x229635989388627 0x32c453804d0561))) (q (q (w 0x145c10c86430726 0x1ef4456891f0676 0x335c323805700de 0x151c3a085cb119a) (w 0x1ab4232855f08fe 0x151e45280a51112 0x22242a381350625 0xce434b4547814a)) (q (w 0x21a4315867b0a2e 0x94c1e581ff0eda 0x29444488f507d2 0x172c46682350c42) (w 0x22940f7899f1922 0xb9e35982e68c8f 0x265c1738647123d 0x14ec4ca847f0a8e))))))) (q (q (q (q (q (q (w 0x191e1c98ca48a8f 0x151c4d081ef1125 0x1ef62b78ca48a8f 0x1dea40fc33f103d) (w 0x1822449c2150d4a 0x8ae47c84730456 0x2c62304c1ef1275 0x1c2c48748a58c82)) (q (w 0x104a459c6ad1153 0xb3c16487070b9e 0x104a45fc3950827 0x244a209c8bf106e) (w 0x104e33784131166 0x2e62459c6ad121d 0x1ff435787bf1086 0x1fec62b833f0796))) (q (q (w 0xe6c1ca87a71002 0x340038011073a 0x104c45286ad121e 0x23d463c8cc88827) (w 0x177c30a8235081e 0x1d9c3d387bf0d62 0x1c0088ca50d5e 0xcfc48783cb001a)) (q (w 0x1acc40088370ff6 0x15dc20987d10d5a 0x104e00680070022 0x103c41bc6af11f9) (w 0x2324590879d14c6 0x1ab448783cb0b9e 0xcfc3b382610da2 0xe543d388010ff6)))) (q (q (q (w 0x44209839d0736 0x244a209c00d000e 0x2ab2209c4130e16 0x22ca2e7c3f50ff2) (w 0x4c440944138826 0x1cbc47041318d42 0x105a098c3f50262 0xe5405f83a907de)) (q (w 0x3400380110ff6 0x23c2167c2cf0592 0x205415f43a9914a 0x173c3cf8325077a) (w 0x1e9c11a86a118ee 0x4409883a9073a 0xb3c1fa800d000e 0x200420988f91226))) (q (q (w 0x44003800d0d66 0xb3e3f3826c8263 0x155c0b487a71062 0x23d4309843d0a32) (w 0xf2c45286b10fa2 0x200448281ef121e 0xc960088007001a 0x196c5568223057d)) (q (w 0x14a448783eb0796 0x8d436785e30052 0x34400859f0c2a 0x1fec15d8011000e) (w 0xc941ce83950f4e 0x104c47c81310dfe 0x44003800d0d66 0xb2c01b88a88053))))) (q (q (q (q (w 0x23e401487671226 0x242c41b890b0826 0x244a098c87b0053 0x1c3c48742238e1a) (w 0x1fc215dc8f903de 0xaec38682cb8b86 0xaee008800d000e 0xc9660584630905)) (q (w 0xea638786b7121d 0x12e2098c2bb0261 0x186436b43bd81d2 0x104e2d587ec87df) (w 0x224a20bc0dd0341 0x1ae4472446381ea 0xbec3ca44b981ea 0x244217dc33f0f1e))) (q (q (w 0x159423145cf95e6 0x1d9e2d7853888c7 0x17a23d3c20719a5 0x3cc38e45e994fe) (w 0x1bc68e47ed81c6 0x20063188bf88ff3 0x1d9a41bc461157d 0x7bc4e947678afa)) (q (w 0x21ee38789ac9087 0x1fca449c93b0d72 0x1fca454c107022e 0x31aa459c14d02aa) (w 0x1dc3f948bf8226 0x2143f940778102 0x3ec54548c580f6 0x235e5168a6318e2)))) (q (q (q (w 0x109a38ac0e10e29 0x1ecc2ef82ff05fa 0xbf64198a85107a 0x16a44d085c711d5) (w 0x279217fc5b30b5e 0x173e2ad85190b9e 0x23862ad80f50c7d 0x11c6318847117f9)) (q (w 0x2682471c9eb1615 0x1b3c13448e58d62 0x71a134c06700be 0x71e369826108ca) (w 0x17c13383c502f5 0x239e38789d6878b 0x231a475c15d175d 0x16ac21c48ef8bbe))) (q (q (w 0x7541da81dc8873 0xed611a88ee83ab 0x14c41dd86a50bd1 0x17a651689df05a2) (w 0x177c24c82611511 0x110417d48ef8c2a 0x1b4419f840f11de 0x45608a87668883)) (q (w 0xde635186a906f1 0x32d23b3c6ad06bd 0x1a62477c583011a 0x1582478c6610c76) (w 0x1c3c4a345618abe 0x134c1df48f38c12 0x1502269c59309de 0x4ec4f387b516ae)))))) (q (q (q (q (q (w 0x177428589fc89df 0x16140ef821109a6 0x23de38589488f6b 0x1ed40d785cb128e) (w 0x12c42d989f6835f 0x282464788f68f6b 0x15c51c893691fb 0x1dbc40a82931026)) (q (w 0x24ec20c8b0b0f3e 0x204e49f861504c2 0x334434b831b0175 0xcac43085170102) (w 0x230c2e18813063a 0x288c55081af114e 0x161436a816d0dba 0x23f400186af127a))) (q (q (w 0x6be50488f70dd6 0x1c2c504431b8db2 0x24e414f893a8db3 0x1b644a486b10b86) (w 0x1cbc1e98915127e 0x24dc2ca86af127a 0xc6e0d786410636 0xa7a409c641035d)) (q (w 0x228c35889390b42 0xefc49d850b0412 0x25242e385bd0b86 0x18ac48a893f0db2) (w 0xc6c40989370e5e 0x1abc49e81af1412 0x2de4358825c835f 0x24dc0368be51262)))) (q (q (q (w 0x18ac320893f12d2 0x24540d786af127a 0x238c3d441af8e5e 0xfcc49f842704c2) (w 0x251c55083d1191e 0xcac0d786ad0dba 0x228c0fa821b10c2 0x142c48a82090bba)) (q (w 0x24ec2c2816d0e5e 0xa7c49b41af9292 0x24f43158641127e 0x308218dc93b0d5e) (w 0x1d5449b868f191e 0x7ec1f986d3028a 0x5b418d86dd1542 0x24ec357893d0b0a))) (q (q (w 0x183c00d431b9146 0x24e418d89150f82 0x16ac2d984d709b6 0x24ec0d7859509a6) (w 0x170c2e388c3077e 0x25044a485cb0b7a 0x86c34941af8e16 0x6be0d78a088637)) (q (w 0xd1c2f085211941 0xc6618c81c089a7 0x23da091c0030245 0x28422f0ca090b86) (w 0xbcc18c475588be 0xbce1d986990d2e 0x2caa12dc34504b5 0x160462843198d62))))) (q (q (q (q (w 0x228e2838c249027 0x11e668b889f08f1 0x14b244fc70d1289 0x117c2fb44818902) (w 0x1bac504889e8a5b 0x14543228c968bef 0x17dc2e1894891c7 0x1b6444f45f78c12)) (q (w 0x48e00581228c13 0xc3244fc6b11289 0x4443da48ff876e 0x264a480c217000a) (w 0xe7444b49058b86 0x3c438a4907925a 0x5540a687d28e2b 0xecc174830c9233))) (q (q (w 0x154c2478c1e861b 0x296436043b398fa 0xc0e2f98302891f 0x2642223c01d088d) (w 0x1c243f846c18e16 0x15a44c1492792ee 0x15a627e89ab102e 0x9ea494c1ff1135)) (q (w 0xdc445427b82aa 0xdc490495b9112 0xdc4d54963923e 0xb42704965933a) (w 0x112c283849c805b 0x52631681488a0f 0xdc4b6c5c30fe5 0xea447a870f121e)))) (q (q (q (w 0x23d600680070022 0x1c00881ef12d9 0x14743bd496d801a 0x1d6c3af87110fda) (w 0x2c202fc05f00ce 0x14c2058c2110b0a 0x16ac428475b8f32 0x2c9c1b645a58b4a)) (q (w 0x1d7e28c813b0ab6 0x123a014c2bb0051 0x56445942bb8daa 0x15a60b68568891f) (w 0xfba451c6391145 0x143da43ef8d86 0x158630d85608f6b 0xbca3fcc5650ff1))) (q (q (w 0x1b442e942f3861a 0x11c625684708ba7 0xed2269c6d309a5 0xcac0da43b58c2a) (w 0x14a63688528836b 0x4b2097c0e1025d 0x186c0e3412d8d9e 0xb6630a82d8838f)) (q (w 0xf12302c0fd0c09 0x1bc1344137826e 0xf160fc885484d3 0x17a201cc6110071) (w 0xc3c05d45e981ea 0x270a187c0cd018e 0x225a42ac98f0c2e 0x25c601b88b38e16)))))))) (q (q (q (q (q (q (q (w 0x262e4e186111371 0x2f0a4b8c9711131 0x3d44a3499b8a22 0x16f41a649a9912e) (w 0xddc51d870f0d0a 0x1a16000860f006e 0x22624d9c0371475 0xa5c06949bd8e1a)) (q (w 0x183c34289b31786 0xdda069c0010a22 0x345a016c661005a 0x4c0078009086a) (w 0xf543cc46859756 0x252427288bb0a5e 0x16542d98c9b13ae 0x19841bb802d045a))) (q (q (w 0x1af423b8685089a 0x183c2ac8519006e 0x52406985110002 0xde42c6402d8e1a) (w 0x16f401b88e681a7 0x1b1a016c70d005a 0x16f44d943798276 0xa9414b822888ef)) (q (w 0x11341bb88a30492 0x28ec48785c7069a 0x270c30c892d08ee 0x92601b8001005a) (w 0xec420c844d0569 0x341a14bc53b0916 0x9344a38867083a 0xf7c2e3834d06ee)))) (q (q (q (w 0x275c14b88970276 0x24b4124895f0e1a 0xdc36289c30c32 0x1c3c23b802d0002) (w 0x4387898a805b 0x24b2124c02d006e 0x93638789b90c3e 0x28ea14bca910485)) (q (w 0x9341d882970cf6 0xdc1eb85110c1e 0xa96124802d0002 0x3bc0ed870f1171) (w 0xedc1ba86e701ba 0x1dfc383825305e6 0x194c2e584df09b6 0x90c471868f1586))) (q (q (w 0x93451d867b1786 0x183c01b86c50292 0x92401685110002 0x263a016c70d054a) (w 0xdc00086170e1e 0x52601b8943005a 0x52423c870f1505 0xb401b853b0b8e)) (q (w 0x1fea016c9b30002 0x13820a4c4351856 0x92605681db8cd2 0x1b5a126c2d70bd5) (w 0xf4c12e42a58ac6 0x145c5f9425d872a 0xbce0f788b8856b 0x236a1bbc5bf05a5))))) (q (q (q (q (w 0x166c1dbc9ad0b8a 0x1ac44cf43d78c3a 0x1b3409d8cf707bf 0x274c20ec7a10e46) (w 0x225c4a383d70e1a 0x13641dc80fe886b 0x28f4320839f196a 0x5cc2b28057131e)) (q (w 0x279407a86e50776 0x1d1c0d186b1133e 0x7fc09981e514c6 0x10541a6879d0f42) (w 0x16ec2e083d711b6 0x1bfc1b2890f0b8a 0xd2c0b683f50d9a 0x275a07fc56f067e))) (q (q (w 0x79607f81a38b86 0x270a20ac5b30699 0x287462d447788e6 0x1f044d445598a32) (w 0x1ac44cf86d5141a 0x26b22c6c92d0c86 0x2e1c2b285590f7a 0x1ac44cf898f0d5e)) (q (w 0x257a30bc72f112e 0x282430b839301fe 0x15644d685c313ae 0x2e1c39788970aca) (w 0x1ac44cf898f0d5e 0xe4c0f2895e8c2f 0x282436e892d120e 0x187649685810c86)))) (q (q (q (w 0x172c4eb841d07ad 0x5b462f895f02ca 0x5964d685811412 0x5941ebc7c1112d) (w 0x24b432186170c3a 0xe4c01f41658b1a 0x145948167048e 0x59e2c08c5e807f)) (q (w 0x1fbc20d87a31401 0x1b4c48887e10b9e 0x297c22f816712be 0x28242c086430d5e) (w 0x1ac44cf855b0a32 0x91c001803e848f 0x26b40b68643121e 0x2b7c62f895e807f))) (q (q (w 0x298c51685310bce 0xfc02b81790e86 0x26b428c855b02d2 0x267c35789b91396) (w 0xfe50485810d62 0xfc0f2816712bd 0x3fc504403f9412 0x257a0b3c5c313ae)) (q (w 0x59e2b781670c8e 0x257c3bd84ef0fb1 0x59c4d682dd0a32 0x26e401f898f0aca) (w 0x190c358899f0d5e 0x14642ab877a807f 0x270c01f83d682cf 0x24b4321858d02ca)))))) (q (q (q (q (q (w 0x5961c986dc807f 0x257c3e080ff112d 0x15bc2e189d702ca 0x59649686431412) (w 0x236c2e5843513ad 0xe4c2ad895f0dca 0x28344968907073a 0x1ac44cf8a090daa)) (q (w 0x10844c742478d9e 0x2a740b442dd8c26 0x26e44e5824705ba 0x190c358899f0d5e) (w 0x91e0b289ad125a 0x59c3d087590fb1 0x1f0444b89a90556 0x1b54506898f0126))) (q (q (w 0x146432186af1372 0x282419f86b1133e 0x1052155c9ad0da6 0x17241bb85dd0b7e) (w 0x22e437288db041a 0x108448384110ab6 0x257c36982ab0b02 0x26b412389c300ea)) (q (w 0x2824496803f02ca 0xeda01fc6b1133e 0xe4c4af813b0266 0x59601f892d120e) (w 0x5a2123c56f0db9 0x257c03a89c305ba 0x1cbc44b813b0ab6 0x4a40b28247135a)))) (q (q (q (w 0x26e44cf8643007e 0x24b44e586af0d62 0x1bc2af8820807f 0x329c1ef416587e6) (w 0x91e46d83f31412 0x188445e42ab8b96 0x96422f86271372 0x100c559853f08f6)) (q (w 0x1b4c4e589eb13ce 0x344216ec32b00da 0x1da467383778c42 0xfc036832b05ba) (w 0x155c28c82ab13ae 0x16cc34942dd9412 0x21c43c78c711172 0x1f3c33b8782876f))) (q (q (w 0x213c201853f08c2 0xb741db89eb13ce 0xfd436989cb1386 0x8442c282ab13ae) (w 0x16fc2e4834d0982 0x97c0a0871d048e 0x18144bc84891046 0x155c28c8a09067e)) (q (w 0x174c1364141807e 0x1464130861b08ca 0x19743e142478aae 0xfc50482470282) (w 0xaac4eb83f50da6 0x300410f414187be 0x143405485b303d6 0x80c1a688711172))))) (q (q (q (q (w 0x172406e81f5040e 0x236c3b8817b0b7e 0x157c63981650e82 0x225c21a813b00de) (w 0xaac4eb83f50282 0x22e20a0c03f121e 0xb4c63885dd0b66 0x5043ce898f14c6)) (q (w 0x6144af833f0e36 0x26b42c28a09072a 0x171c2de834d0b86 0x21c23e802e83d7) (w 0x130c0b3898f1026 0x1e5c4af8a7d02aa 0xfc4208d3116ee 0x1abc4dc85c3135a))) (q (q (w 0x16cc45c80fb03d6 0x171c2de834d0bba 0x91e4cf85851412 0xfa43b78b950705) (w 0x20b43c9879512be 0x3ec19588411a62 0x85c10d88b910e2 0x142c123425f83ea)) (q (w 0x1c4c4dc860f04be 0xd340f586af0dba 0x282401f85c70b7a 0x267c2e189ad0b0a) (w 0x8543538a7083d7 0xaae1028792848f 0x14942e581eb11b5 0x183c12f41eb87be)))) (q (q (q (w 0x1abc36e87131372 0xf245bb895f072a 0x84445c88db01f6 0x170c4d6803f042e) (w 0x161450486b1133e 0x2ddc12e895e85bb 0x66c06e834b1082 0x1ac42e189ad0b0a)) (q (w 0xede0f582dd1412 0xedc2d982b70411 0x67c2e385bd069a 0x7ac2c2803f0506) (w 0x323c4e141eb85ba 0x1c6c35789b90eca 0xfc0f5839512be 0x267c2e189ad1412))) (q (q (w 0xaaa0f5ca330d62 0x127404688710656 0x1a844e186310e26 0x3ec638878f13d6) (w 0x16cc26b88b91082 0xfc169834d0bba 0xe6c4a3833f0b0a 0x275c1ca895f07ea)) (q (w 0x8442e485bf03d6 0xd342d585dc8557 0xaac4cf85bf05a6 0xaae10885850b92) (w 0x5061ca814112bd 0x1654036852319cd 0xd34280822710e2 0x1b744cf850b0c1e))))))) (q (q (q (q (q (q (w 0xb4c4c781410d62 0x26b41088585007e 0xade2df84f70b8a 0x16ac0a986b304b9) (w 0x17742df85c9069a 0xb4e2c28211056e 0x204c4dc80791385 0x7ac4eb803f0c7a)) (q (w 0x283c5a88c1a80f3 0x24c59981290336 0xa0c4a380fb00f2 0x17144d686cb007e) (w 0x267c2ca81eb13ae 0xd342d988b90b56 0xadc2ee85bf0b92 0xb4c4af85850422))) (q (q (w 0x263a03cc6d5141a 0x17144d682ab0282 0xb4e31589c28557 0x28143ec89e704da) (w 0x16cc45c859501f6 0x1b744d6899f0a32 0x1714049898f0556 0x16fc2e4834d0b56)) (q (w 0x161410882b70bba 0x106401742dd9412 0xb7431e8813011a 0x17741558079185e) (w 0x161410885c5056e 0x26e45c38246805f 0x24c28c86af0e26 0x1ac44cf803f135a)))) (q (q (q (w 0x307203cca3d131e 0x18ac1d940938d4a 0x2c7a123c5850dba 0x1c4c03c89b904be) (w 0x91c4d68a090d5e 0x267c01788db007e 0x161436e860f0d62 0x20a41e989c2848f)) (q (w 0x26b435787131372 0x263c358899f007e 0xaae1238129147a 0x26e45c38b2305a5) (w 0x564357871312be 0xfc02b82470556 0x161436e86b1133e 0x14a41694247947a))) (q (q (w 0x2cec4dc895f080a 0xfc1418a090d5e 0xbc46d81eb13ae 0x1b7430786b1133e) (w 0x97c20b42ab8b0a 0x1abc38980791372 0x91c15589ad1412 0x1ac436e899f0c1e)) (q (w 0xbc46d8585007e 0x270c644880080f3 0xa0c35789b90eca 0x14642a4845f12be) (w 0x263c5c286cd0b0a 0x280c3d087230282 0xfc1cd8947135a 0x236c0f589d7080a))))) (q (q (q (q (w 0x1e41ca895f005e 0x18ac34c414187be 0x1a8421389c3063a 0x1e3c53189eb0f56) (w 0x22e44208c7103f6 0x17041a685b309b6 0x275c202803f0b76 0xcfc01788db03d6)) (q (w 0x267c0a0839512be 0x1e41cd89470d62 0x21c4531882e848f 0x21040fa821b18e2) (w 0x91c10485dd1172 0x275c2028585007e 0xcfc01788db03d6 0xe6c4a3839512be))) (q (q (w 0xbe358899f00f2 0x17042dd850b0699 0x1caa017c02f0282 0x135c5fe40798132) (w 0x1b4c5e441418926 0x79456f89ad0f1e 0x225c01f8a090e26 0x796358899f005e)) (q (w 0x146462d89f90ff1 0x1464577856083d7 0x1f8c3538afe848f 0x3d411a8463042a) (w 0x263c504825f8aca 0x26e40178897007e 0x32d2155c6af07be 0x2a3429742b7839a)))) (q (q (q (w 0x1d0c45c8a2d041a 0xfc03487a70e72 0x1acc4d489470a22 0x156c28c86af1372) (w 0x267c2c085c5135a 0xbc44b82ab0d62 0x14bc22f8a1885a7 0x84c34985950282)) (q (w 0x156c36582d310e2 0x275c2e289ad0a32 0x26a428888970b96 0x1ac44cf802f0d66) (w 0xaac2c086410d5e 0x1e4c0ae8cb08427 0xc5c18e87d5135a 0x1a3c626804b11c2))) (q (q (w 0x136c5fb8cb51082 0x13c41a681cd0b66 0xa0c34985930282 0x26a44a386af0a22) (w 0x1c4c358899f0d66 0x84c46d81ff007e 0x19040f2895f0b02 0x57601788970556)) (q (w 0x11da169c55b0921 0x313432b842f079a 0x275c1fd8427063a 0x1eac16989ad0b86) (w 0x1e5c53188090e8e 0x22e44208d310f2a 0x1acc4d489470a22 0x1abc4dc86b1133e)))))) (q (q (q (q (q (w 0x236c0ff803f0e26 0xaac32085810426 0x57216ec02f112e 0x4fa0aec2dd0432) (w 0x277c5428ced046e 0xa543b5876914c6 0x270c2ef86150d92 0x25e44e5845f08e6)) (q (w 0x2cbc5fd87d4827f 0xfec3c983c7027e 0x14442e1816113ae 0x267c35989a9128e) (w 0x1c4c35789b90d62 0x1a410988db03fe 0x21c4195802f112e 0x257c2c0803f02ba))) (q (q (w 0x4fe155864103ca 0x298c4f389ff19d9 0x4d416987430e82 0x236c09f89ad0ab6) (w 0x251c4d489b90426 0x1ac435986af133e 0xbe0178897007e 0x68a09fc68714e1)) (q (w 0xb44d6815d8e1a 0xbc01689d282c3 0x5e41438ade8347 0x17943f787490e4e) (w 0x146409d80f513b6 0xbea0bcc33f0da6 0xe5445241e5888a 0xaae316847c8427)))) (q (q (q (w 0x58635f8161133d 0x274a16ec5c31475 0x32e20b0c1610d66 0x26aa18bc1570aea) (w 0x97c49d86b30e1e 0x26b412f87188767 0x1a9456643b38766 0x24e21dbc43b0b3a)) (q (w 0x137c33643c7913e 0x170c47942f585ea 0x7fc03843d7928a 0xf7e2c0893680e3) (w 0x23f44b481e10ebd 0x24e449886d308fe 0x282438589490d62 0x117c02b89348807))) (q (q (w 0x1c40f0875f13da 0x24e420189370b02 0x24c4369813b0d62 0x282438589490632) (w 0x24fa18cc53b02da 0xe7c3d88c8f0cce 0x1c2c4a48319122a 0xc664988a0902da)) (q (w 0x27ac4f38b0d06e1 0x115429c44038da6 0x10463f28ad0880b 0x21fc36a855b078d) (w 0xa9c25443c7835e 0x1abc2888935085e 0x11944b487b10b02 0x117c35886430be6))))) (q (q (q (q (w 0xa9c647893e854f 0x23c434082e2854f 0x218419d85170d2e 0x190c309893d0a26) (w 0x1d2409d89410036 0x24443f788fd127e 0xf1c36c8949054e 0x21fc35889390a32)) (q (w 0x109a171c931035e 0xd143bc83cf0652 0x1fb40718ce506e2 0x1f840bd801903c2) (w 0x99c13282e300e2 0x1e8c3a488fd127e 0x24443f783190f66 0x1b4c36c8949054e))) (q (q (w 0x24cc4a089310276 0xf1c0d7887f1412 0x1ac449c85190506 0xb9c309893e80e3) (w 0x1abc21087b1127a 0x24e400d80710726 0x1c629d89410d62 0x23da0f0c33907e1)) (q (w 0xa9e50488c30b96 0xa9c09a8af719ad 0x25a449f86cf0a32 0x245443f806f08fe) (w 0x24e40d783c700e2 0x129a153c8fd0d62 0x16cc3a485dd03fa 0x20942a183bf0fde)))) (q (q (q (w 0x230c36781350b7a 0x323c45385cb127e 0x1abc28883c70dd6 0x2454504887f07be) (w 0x1c444f89390a32 0x24dc36a8641035e 0x8345a14071854e 0x282403888f6835f)) (q (w 0x1c42f0893a80e3 0xa9e3f6877880e3 0x240df808917e9 0x6fe0538b128113) (w 0x8fa171c6091291 0x1dec033805f0d4a 0x1c41eb405f82fa 0x4d42a0406785c6))) (q (q (w 0x17e101805e80e3 0x20e211fcc2111d9 0xb9e2de82e38b8e 0x16f46808b4105c5) (w 0x1c3c4d789ad0d6e 0x268a171c5550e1a 0xb9a18cc6110d6a 0xda2173c6b70b62)) (q (w 0xeec03382fd01ea 0x7fc37e80390d72 0x172c41c88cf0cca 0x2eb42e3888b0b7a) (w 0x1ad44d185df05ce 0x20cc3a48727150a 0x1adc4c986d7107a 0xc64361896b134e))))))))) (q (q (q (q (q (q (q (q (w 0x146c2668be08073 0xc9411c834f176a 0x207466485f71726 0x264c35c83bb087a) (w 0x130433286b70dfa 0x260c375896b17ba 0x277c51689a30bbe 0x20d401c85c70b7a)) (q (w 0x20ec3e48833150a 0xe618c86c30dae 0x169c2d885c717b9 0xc3434a40398072) (w 0x16c4173c6650dfa 0x19ec2e38bdd0a16 0xe44d28c910b7a 0x21ec17188f90d6a))) (q (q (w 0x175417340398cfa 0x19ec2e38bdd0bb6 0xb8e47c8c910b7a 0xc6c18385671115) (w 0x1b0c35a88df19c2 0x176417189a50632 0x83c45780fb0072 0x23e418687070d06)) (q (w 0x19c35b89930dfa 0x1c344d786650d72 0xb9e38789ad0b62 0x20644a9872718a5) (w 0x117c23e8a11074a 0xc6436186b51346 0x26b401c82e3134a 0xbf638689af0e1e)))) (q (q (q (w 0x10f415288d71069 0xbf424589831a02 0x3ec173833b043a 0x19bc341820f115e) (w 0x1ae438385cb00ce 0x1bf44c983bb061a 0x12b42d886650d6e 0x1b0c35a89a311f2)) (q (w 0xe417189a50632 0x1c344d7870f135a 0x171c2de8bdc85cf 0xf24518835285fb) (w 0xc3607d8307867e 0x1c344d782e705f9 0x169c2d88bdc85cf 0xda635c806685fb))) (q (q (w 0x260c6808be90549 0xb8c4d283190d86 0x26bc38789ad0072 0xe964c988930e1a) (w 0x123c195850304e1 0xe94254844f1242 0x1b8c445821b10d6 0x1b0c35a89a3086e)) (q (w 0xb9c17189a50632 0xe435b89931126 0xbf433286fd0776 0x26b438689af0b8e) (w 0x1d5424a42718e1e 0xc7c1d181951022 0x268c49084110c92 0x656337834b134a))))) (q (q (q (q (w 0x268c4c1843d0749 0x264c38789ad0d6a 0x1c141388194874b 0xe9434a84a90cde) (w 0xeec10788af01f6 0x2f7433288fb0dfa 0x264c2de85db0bb2 0x23e42e382fd0d6e)) (q (w 0x269418c86c30d6a 0x1c3c4d6803905c6 0xb9c36a870d135e 0x22422e41959126) (w 0x19141d886651956 0xfcc29489210952 0x222c2de8211119e 0x20d436b88530aaa))) (q (q (w 0x3ec63883a514c6 0x1b0c35a89a30792 0xe417189a50632 0x1c344d7870f135a) (w 0x1494449833f05ce 0x233c2b386e48113 0x22bc10b820d1116 0xb8c4d286c30112)) (q (w 0x1c344d7870f135a 0x254c32888930072 0x1c3c4d681950073 0x1a0c15c80388113) (w 0x26bc4d680890582 0xe647c870d0e1e 0x482044c3b31325 0x16ac202410f821e)))) (q (q (q (w 0x6561a3825a8243 0x8364d681a3133d 0xcfc67681e50769 0x10640258cb483cb) (w 0x28fa025c511039a 0x12424a420f8b56 0x11cc5fd425b80aa 0x159c4d042718c5a)) (q (w 0x2b3c67842e39132 0x1b0c4d242e780ce 0xaac26242fd8d8a 0xc2c18087196a) (w 0x1772155c44f095a 0xb44d043198b26 0xb445643a5935e 0x11c1c043b1915e))) (q (q (w 0x1b0c42340478092 0x18b411543b38c32 0x83e2bc820e8457 0xefe4d2802d132d) (w 0xb9e1a582e70b15 0x26021e3c70b1341 0x14342ee43d78a8e 0xfc62da86fc87bf)) (q (w 0x19a1cfc34b073d 0x97c4c144058d66 0x258c4d1895b1326 0x1056356802e8823) (w 0x88611a8a630441 0x3e456b80e71a5d 0x105e2068b5881cf 0x4fa20dc1ef112d)))))) (q (q (q (q (q (w 0xba10ac2150d4a 0x2ac0f6441d8e16 0x2ae2df80090b66 0x220f6c3d71325) (w 0x9c40b185bf035e 0x14288858107fe 0x24c55d42718006 0x29ec1ac88090f2e)) (q (w 0x168411a83d501f6 0xade28882b68127 0x1f741ebc70b0829 0x2d4c51e854e87ff) (w 0x323c497839304ea 0xffc1eb84358c56 0x264412f88988877 0x1ba222ac9bb089f))) (q (q (w 0x1e5c45d85190ab6 0x28bc1ac8271135e 0x3d412f83cb1322 0x17cc1ca837d1132) (w 0x8d43588c8f1342 0x113a138c6b300ce 0x268413883d3147a 0x1ab4647802f1376)) (q (w 0xffc35980670876 0x9c635886af07ae 0xf2c1bec85f0921 0x226446e855b01ea) (w 0x298406a8235135e 0xbc4dd89a111d6 0x1abc3568435191e 0x1acc03382710d62)))) (q (q (q (w 0x9c622a892e81ab 0xf5c2f980d50fed 0x19c0f7841081ab 0x1d41eb82708823) (w 0x2d4c2b781ed191e 0x28f435880d504ba 0x1d635786b300ce 0x9c221dc70b04e1)) (q (w 0x1acc03386af191e 0x7b4208802f0e16 0x1ac406a825d0d5e 0x104603a83930d66) (w 0x21cc2ca81f50d25 0x15c3d3852f02fa 0x1e5c24e874714fa 0xf2c3ad8359086e))) (q (q (w 0x8d407a85190ab6 0x10d44dd89a1135e 0x16040178c8f07ae 0x1abc20885110d5a) (w 0x18ac35980670d62 0x163c21d83c68823 0x15bc2e186ad005e 0x35412e86af0822)) (q (w 0xe4c35980670d62 0x1cfc2ee407580ea 0x206c01744118632 0x35412e80750d5a) (w 0x1d61ff86b30d62 0x356356870b007d 0xffe28585b30411 0x10f431082350429))))) (q (q (q (q (w 0x1f043a58898842b 0xdc0d180750796 0x1acc4d780670c66 0x22642ad8178886b) (w 0x24bc3598067135e 0x2b020bcc075086a 0x113e03a843b867e 0x36c45d82051895)) (q (w 0x61c0d784af10e6 0x2eac4778087031e 0xc640e682b70b2a 0x144413e8bf9175a) (w 0x1d41b2883f07a6 0x84431885871226 0x1c941e5871b11ba 0x113c3c7879713d6))) (q (q (w 0x19c4d780370346 0x5e403a84350d66 0x63e35789ba830f 0x61c4c88557042a) (w 0x19c21a892f135e 0x103c0c741878d66 0x9f603a833f125e 0xd9c0a584710155)) (q (w 0x161435785bf00fa 0x1e3c4f5871b11ba 0x19c4d783cb04fa 0xf2c207407d80ea) (w 0x1f3a055c075067e 0x29f41db8537106e 0x1e543cb89e71012 0xef431080ab0f1e)))) (q (q (q (w 0x1abc2ab81471376 0x374272807d1322 0x19c19f8179030e 0x146421a892f0d66) (w 0x1eb44d780370346 0x14944e7807506ca 0x16ec1ff8baa80fb 0x24c45d807d0b82)) (q (w 0x26442f1843d04e2 0x2ae571818f0506 0x168434982191175 0x1e4429a88730b2a) (w 0x12cc3cb874314fa 0x3d42b283cb13ca 0x25cc44c86ad007e 0x1abc397856f1376))) (q (q (w 0x1f403a80ab125e 0x5ca01fc4051322 0x81c3a388dd0266 0x3d443987970b8a) (w 0x226402b808f13ca 0x275c31a849b0796 0x19c2dd86ad06ce 0x15cc31880750d66)) (q (w 0x315c03e803f08e6 0x1f401f807506ca 0x1054647870b11ca 0xdc40ca836c807f) (w 0x2dba03ac3650f5a 0x10f448f407d96c6 0x2244d140ab923a 0x51e10c83de8113))))))) (q (q (q (q (q (q (w 0x263a044c6af0111 0x263a0a5c20d0ae6 0x314a0a5c14b0afe 0xab20bcc17715ce) (w 0x10bc246841900aa 0xc743c28c4d1842 0x1ea41a88427045a 0xfcc3ce89eb14c6)) (q (w 0x14ec19f81ff0e36 0xbc1e583130a22 0x26042c086af0d5a 0x1acc03386b1007e) (w 0x61e359806705da 0x269446786d1180d 0x1e3c4f585c30b96 0xcfc01f83cb13ca))) (q (q (w 0x24143598067030e 0x1ac40c386ad005e 0x172c1ba8cf6830f 0x13242ad8169113a) (w 0x257c1e585c312a6 0x1abc35680f512aa 0xfc0c3895112b2 0xe4c35980670d62)) (q (w 0x1b7c2168548830f 0x1e743d08c850e46 0x1c6c26080e901fa 0x21dc632814516ee) (w 0x222c28c85cb0b7a 0x229c1e585df0b86 0x1b443578897111a 0x220444888890d5a)))) (q (q (q (w 0xfc1c98187111e 0x1acc03386b10f82 0x1d0c5318878830f 0x3d42e588cb0922) (w 0x260c4c281690796 0x52c50a89891302 0x1ab421086af0aaa 0x1b540c387bd194a)) (q (w 0x190c35980670d62 0x5a61cc80668297 0x27941a984cf1131 0xbb45624187867e) (w 0x61c514833f180e 0xfc0a589c50da2 0x317c39789611132 0x160451b80670796))) (q (q (w 0x1c2c0a586ad005e 0x52c356802f078e 0xb043368c4c830f 0x2ff412186890622) (w 0x1ac40c341958a22 0x1ab438580fe830f 0x253c03382ed1306 0x264465283930732)) (q (w 0x260439788870296 0x107207fc1870d62 0x3fc2b78983006e 0x61c4c886b11302) (w 0x1abc4c240ff8296 0x172c39d88c08297 0xcfc01f892508ca 0x61e01b802f1832))))) (q (q (q (q (w 0x277c3e586f31039 0xebc41487e7069e 0x2ac09485590a8a 0x248c12e860f0bbe) (w 0x245c1ca86af0dba 0x14943678585030e 0x11fc01b802f0a32 0x155c01f892508ca)) (q (w 0x1282055c4050696 0x12442504187826a 0x61c2a287ef0e92 0x119428c85570d9e) (w 0x10120c3c03f124a 0x61e43e818701ea 0x231a0a3c5b3028d 0xa9a11ec445047a))) (q (q (w 0x247a121c26504ce 0x303c04a4271805a 0x9c449540958196 0x266a065c5810af2) (w 0x1afc03342718c5a 0x247c055892084fb 0x2294358891d0b86 0x1b3c0ff86e6854f)) (q (w 0x172c49088c1026a 0x247c03380f50b86 0xfc49286b10d66 0xc46385892f10fa) (w 0x1c2c1a7c5c3125d 0x24b21b3c6ad125a 0xc4649081ef0622 0x347c10b804b0281)))) (q (q (q (w 0x23045bb80fb1142 0x1abc32085110b96 0x1ac448f80ab123a 0xe5451189170796) (w 0xfc36a8311054e 0x7bc496870b125e 0x61c48f40ab9242 0x32c2bd8585123a)) (q (w 0x24b4385892f0156 0x2ae1b3892103de 0x2ac495870d069d 0x1c3c49681ef1242) (w 0x19a055c0ab1256 0x46409040cb8226 0x5140e341138afa 0x61e12280668243))) (q (q (w 0x19a0e3c39b00cd 0xe3c033424584a2 0x46e08d806684a3 0x19a153c36300cd) (w 0x42c033411d823a 0x41e08380668217 0x19a08bc11700cd 0xe5c03343118d7a)) (q (w 0x92e1258066869f 0x19a1b1c38b00cd 0xf640334367871a 0xe361ed80668717) (w 0xe821c7c34b0745 0xd2c12b43978696 0xd6e1ad806684af 0x19a1ccc3e100cd)))))) (q (q (q (q (q (w 0x87c033439b941a 0xe865ae8066843f 0x19a1d1ca8f00cd 0xd2c1f343b79106) (w 0xf66614806687a7 0x19a093c34b024d 0xd2c67f43db8fd2 0xf864da806687bf)) (q (w 0x19a1f3c46f00cd 0xd2c25242bd857a 0xf961f2806687ff 0x19a210c64f00cd) (w 0x13e4033443589d2 0xc061808066889f 0x12aa22ac74f00cd 0xd2c13c44618696))) (q (q (w 0x316062806684f3 0x752231c8bf00cd 0x164403341d58696 0x48e1a5812288df) (w 0x19a12ec34b04b9 0x22a4033416182c2 0x19e08780668697 0x43e4ce803f132d)) (q (w 0xca238c1271865 0x13442f840338222 0x2faa23bc6610d32 0x1464602447b8ada) (w 0xf545b044898ab6 0x47c276448b81f6 0x47c08684ae8923 0x47e2e889d4821b)))) (q (q (q (w 0x47c38786b702b9 0x57635b86b10b86 0x125609881490ffd 0x270a250c6b70fa9) (w 0x242a252c9c50e16 0xd3c15342238446 0x1c3c4cf44a7822e 0xb6c12644a983de)) (q (w 0x68e01b81a2849b 0x5da16dc3b1116d 0x145c04a43b194d6 0x298c5168690812b) (w 0x12dc2dc82268957 0x1cd42ee44b7895a 0x71c1d044c38b82 0x7742da89ad0796))) (q (q (w 0x85c01280270776 0x131635689ac804b 0x264c266c43d0125 0x28f420289830d62) (w 0x85c45786ad135a 0x1cbc49085850342 0x22bc1f889ac899f 0xfc61dd83c90796)) (q (w 0x167c17d86570c96 0x133c1ca81c712a6 0x248400b803f134a 0x1abc4d144cf8e5e) (w 0x28f44c144cf899e 0x254c40483950d16 0x268c69881e50f2a 0xd2c45789930d5e))))) (q (q (q (q (w 0x133c06e81110232 0xfc4d2872f1242 0x2d9c4d741e58006 0x8043b683e907f6) (w 0x26b44678ce10796 0x23e4356801f080a 0x21ac01380030b0a 0x186c357800500ee)) (q (w 0x21449080871306 0x9e01f89a503ca 0xcfc218875d06a9 0x268c4b589a719c2) (w 0x27ac202892104c2 0x1dac3b4846914c6 0x5c195829317ca 0x1403b886b00ae))) (q (q (w 0x260c30d86af1346 0x9c4a98261010e 0x26940f280851242 0xf244574005807e) (w 0x338417d8aad004a 0x141ca81c712a6 0x21435789211346 0xfc4d2801703ca)) (q (w 0xa4400e8498800b 0x1e5417d876f1012 0x167c32b83f10c96 0x97200ec61504c2) (w 0x744a9848f0d62 0xfc4d2892119c2 0x26ac39789a3000a 0x26ac35789ab080a)))) (q (q (q (w 0x68200ec039000b 0x14c3dd40258196 0x1de07a8790804f 0x21e051811d03b9) (w 0x33920f2c2d71559 0x1c2c0d1425d8652 0xfc61cc86fc86ab 0xde2234c6f90a69)) (q (w 0x168428c855b01de 0x3bc02f43798346 0x3be2d88a6880bf 0x16ec2e08b411755) (w 0x16ec42844cf8ada 0x139601c89aa89bf 0x2072274c0051115 0x19439844ed8c26))) (q (q (w 0x3d41d844ef81e2 0x10602084868763 0x2aa278c21b1759 0xf6443744f78566) (w 0x1ee03d80aa89f3 0x15dc01f814f1219 0x1fec22087be829f 0x8d431483768883)) (q (w 0xabe15780aa8a03 0x140e0ac83670509 0x1a3c34c83310629 0x146e2e588ce8a1b) (w 0xfc4d2452383fe 0x14a61b286d1199a 0x2fc1c1826f043d 0xe8c46940bf86c6)))))))) (q (q (q (q (q (q (w 0x101446c4539911e 0x151e20288948a87 0x2d7a2a4c94d0e1e 0x6c457854f82b2) (w 0x15661b388ad116a 0x233400d854f119d 0x183c2ac81fb11aa 0x61c159827d08aa)) (q (w 0xd9c0fa82c1066a 0x16841d7401b8116 0x5844688a35119a 0xda418883d904fa) (w 0x7ec29c88cf1192 0x4a4281846f03ea 0xe8c00d8285029a 0xace2a4813106ce))) (q (q (w 0x316062840505b5 0x12d419d804d19a1 0x9f406242c18116 0xe0c0a682b30582) (w 0x6c1298503050a 0x11bc1b383a30262 0x2fc16d401b8a92 0x1014242815906fe)) (q (w 0x9f404284a7032e 0xd9c0fa81170496 0x200c10088c8817f 0x101413e82da818b) (w 0x66c2b883e1089e 0x2fc062814d020e 0x11bc1b383a303ea 0x8140fd885a817f)))) (q (q (q (w 0xe8c098801b017e 0xb446c401b8a92 0x161405fc8cf119a 0x9fc59e85c30afa) (w 0xd9c1d183db057a 0x233400088d8818b 0x23442be85850c2a 0x233c464831107b2)) (q (w 0x3140ac8155029a 0x8140fd853910b6 0x15241b383a303ea 0x2332000c01b0156) (w 0x15f451a826b0a32 0x15745ce426b8aaa 0x216c46c80570656 0xf6420281a10692))) (q (q (w 0xe0c12c826b1696 0x91446882530c2a 0x233c46486cf0622 0x4a40ac8155029a) (w 0x14e444d80c50196 0xd9c1d1813106ca 0x13e44bb40c58156 0x217408a891884d7)) (q (w 0xace0a68155002a 0xacc1ec827d10d1 0xf643f942c186ce 0x9ac160802d10d6) (w 0x5540ac8367080a 0x56400e42c1829a 0x94c61d43358a92 0xc441228a85132a))))) (q (q (q (q (w 0xfbc51282b31066 0x15541b383bf005a 0x5642c2857d05b6 0x115c11680328693) (w 0x284c4db87b51052 0x21bc4ce89c10622 0xb6c19a834912ee 0x6040c485850b06)) (q (w 0xe8c09882c10afa 0x406282010156 0x56409481f50036 0xce2a4814d02aa) (w 0x46c2e1858505b5 0x12459e81970196 0xcc1ed82bd04fe 0x15241b3801b0002))) (q (q (w 0x9f4466400183ea 0x101446c801b805a 0x7fc2e585c3119e 0xb1415c40018002) (w 0x87c12a81d3182a 0xa4065841708aa 0x76a019c31106ce 0x1832056c0ad0a16)) (q (w 0xcc0b1805100a6 0x40fa867b0b7a 0xce0008b8b0b96 0x21da028c5c70ec5) (w 0x4c481877f0a12 0x53406c85bd0b8e 0xce2e5803301ae 0x31610181fb10ed)))) (q (q (q (w 0x316062892910e9 0x80416d857d0581 0x401f81f503f6 0x35e2e58033018a) (w 0x216c466857d07b1 0x233c4648205005a 0x3140fa830111b2 0x58c01480d682c7)) (q (w 0x3141b3827b029a 0xfc37f83650066 0x2252019c5cb0002 0x170c01940c58f4a) (w 0x170c00d88ce8067 0x172c01f81ff11b2 0xfc062401b8002 0x6ea00dc0010036))) (q (q (w 0x10d44ee85a900a2 0xe8c1f280cb08aa 0xb1401483db06ce 0x7ec0b1402987ce) (w 0x36c13e857105b6 0xfc37f83650336 0xa41b3827b0746 0x7d400080330036)) (q (w 0x540fd88c880a3 0x6e2062c117020e 0x31402880d78b7a 0x9ec1f382c50052) (w 0xcc00d83a306ce 0x233a000c1f50002 0x2fa00dc8cd005a 0x16142b882db03f6)))))) (q (q (q (q (w 0x20442d40298afa 0xce44d88c9040a 0x80400a808110b1 0x6840a6803303f6) (w 0xce0fa819b1866 0x3140928b3d070d 0x7d401480330236 0xb4434402986ce)) (q (w 0xe1a019c86b10de 0xa40a980518092 0xb400e40bf86ce 0x27544b285d0803b) (w 0x291a00ec01d018b 0x46c00e89930952 0x171405f81970162 0x54c1b3800103ea))) (q (q (w 0xb41a5401d8052 0x41c1db857112ee 0x65c0cf80b1022e 0x2142058c15306ce) (w 0x12ec202834b005a 0xedc25784b5092a 0xd9408b81070322 0xe9205fc16d0262)) (q (w 0x3142b8857d0e1a 0x7c2c285710afa 0xa400e80b1017e 0x761b3800103ea) (w 0xf6c1c3847508a9 0x2ac02b836700e6 0x2e0441e87730622 0x15540b681310156)))) (q (w 0x118c065801f0b06 0xa61b4836702a6 0xfe401689090fa5 0x7d415d8029118a) (w 0x15c42be84630002 0x32c58b8367003e 0x14c01d02a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140200013889569),(2,117658012811350),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10330573015638421454853),(13,963886879094022174),(14,824244503983849505),(15,7969822202789947973780),(16,139101711081625),(17,139104865665144),(18,65288783381671362859958324),(19,109414159147143),(20,6752224487439207923745),(21,548888),(22,8120885333),(23,16913473660),(25,1117010369560313872),(27,16979255381),(28,14362288214),(29,1143994578694602873),(30,1643850149081956356),(31,2040039),(32,812120101089475197824059637767),(33,128450951049373550557331463),(35,855785096552194183),(37,70126184012817579273412768),(38,113260906135695),(40,828762946817564807),(47,266421886471617520436048729648915207765301450787495961),(49,17614360255194815450199046304487841801),(51,9298118361792853803060),(56,12617969311017995591705),(58,6287839163020111044943508718927876),(59,84628054382827119168397329),(60,1052281676603528315020660416529),(61,84121834545192),(62,8560329700476370624647),(65,7969916788280344584325),(67,66497856775238581174181940),(68,75263528432284618715373593),(73,309515538334565630801816657949),(74,495229214649041821922741043334),(75,2048751176628746425861783922286597),(79,9371981942711529709673),(80,6789226072425796722838),(82,1121512867729973332),(85,1376296),(86,990904631118110877),(92,7637744768021773295756),(94,8560262142083442728969),(96,7416311777694326096007),(101,86321931657268),(103,262470492295739760873408970758),(104,4353679316419067682835),(105,37782916756040584928862237),(106,16711147560),(107,1148520170165338267),(111,14942159953224739758086),(115,2010713477733794357728998179068635011523182542116035436565),(117,36573806527533662142373929),(119,16980222140),(124,812120101089538250969568321543),(127,16711491656),(128,20771337599837721755763337266649415684),(129,207993875794555023565875363844),(131,84122639949876),(133,86321663205428),(134,4462664967283202742408972254486662),(135,116556286443604),(137,117111746928773),(138,117111142981785),(139,84122639835188),(142,86321663090740),(143,139654890193016),(144,255042247670882120309248696351),(145,702645114753835061),(147,954848892909838389),(149,8052809885671217246535492279984153),(150,257522661258232982507327111193),(151,26599578003701240913141779),(152,1335320),(155,2393579375478051402244477753171975),(159,2109620689267213718252972620939284),(160,574473095154568256077478568134),(161,846786653429897554816993058823),(163,118761014403217),(164,534855082711522775972787028022),(165,136902620250184),(167,1121514518138265747),(168,1819512527802261548),(174,1761493),(176,16912449588),(178,3210062261837581508633),(179,12544240881519320178708),(180,136901614182452),(181,534854781771479588856430534789),(183,6652887868124980829597840403800087),(186,1866199586675566982899421140910088),(188,217895582830901704302031716372),(195,95119098552372),(199,139654687866980),(202,5152356031233508186203026036981961),(209,8322211925),(213,10939727924),(215,972891882479935645),(216,48060594305461619596001413),(217,986374640124461203),(218,31435318121604709032820753),(223,7674624745370176069774),(224,102266259734690),(225,262474118076966323544475885574),(226,9408956436275995795479),(227,136901614051380),(228,402911604467305548626650698080924291088388),(230,972891882077593760),(234,623988277066311086771828523061),(240,102266460979345),(241,1783483730783207455),(242,11363464595622852960301),(243,614073270296354555387726503958),(244,47522050948155554692703369871835144196),(245,2089306092920309132497576909807638),(246,75264044950195159594098772),(247,2072663),(248,170158465513752715301670901531484764012566),(254,84628054184645643940839441),(260,1121517267454238873),(262,138552828133500),(263,117111747322004),(265,136902688039065),(266,30528623955072463600427028),(271,851275997957562420),(272,8458309563629885174702225714749481),(273,17047683235),(274,9150409306713055330424),(275,120960776265888),(276,9408668240540165521570),(277,127007083225174),(283,107598235323386772274356229),(285,107598382910851810972770309),(286,257522057164249040121491521541),(287,4706088549684231943544261899264196),(288,89766579484054497595400233),(289,17614360242809067532637432951517421589),(290,828757449729155124),(291,2089306092920309132505823247015956),(292,8117504253867792375965),(293,92919806599220),(294,13134550210374361554989),(295,631424377863970484799402336309),(296,136901614297140),(297,1148522920622260386),(299,1026915284114505781),(301,7969930299079092658311),(302,1460496914359107618120211330285572),(303,3726625148993387438105),(308,68623504908040331697814292930874253321),(309,41210449325417077955995403580885860368),(310,12618036865563303231561),(312,140203236335792),(315,59157542141209536726412096308383391785),(316,860291444220592181),(318,1744948),(319,1035923583082487942),(320,1035927981732978822),(322,9408668240540165488790),(326,567607605159135185196445648264706773909510),(327,10367601642015257993238),(331,9298230997419579539653),(334,139102448975956),(335,31133566511758590756855849),(338,13872496543862660702281),(339,846777896022474804),(341,963883033689268357),(343,8560118003803140194344),(345,55314333681582931612172316),(346,788217905452007564),(347,8560262138235018543240),(348,1148548759145513122),(350,824250001542791220),(351,886396201694690895436865437737),(355,15680218908594258329668),(357,968354193227153534),(358,30528586948984429892411423),(359,15348154988472316870729),(360,126033652970117782307250201),(361,10330568541176254898196),(362,71334740861516989099909265),(364,1072164276793168497290850508841),(365,1117010369560412188),(366,16913195129),(367,136902620119112),(368,901327947572963502295234478148),(369,9371900836136795185241),(370,130870204740245898366582796),(371,4300257099864993048043846396747798),(374,391859900516835353),(375,139650191564854),(377,85770229178396),(378,138554371768461),(379,11363757328498919055401),(380,732891939054826197901163962393),(381,93393320049403090404974596),(382,126458199482487),(383,121506571993172),(385,59485508650031222213458178638443257922),(386,6715317451105015078933),(387,18740379584592030936047636),(388,136903425753172),(390,25691961310803129731907613),(391,515045321926098099812703469702),(392,1876020),(393,140201960308766),(394,1144045712428351662),(395,7933005276386017091719),(396,120411020460192),(397,120960775823505),(399,1032518465439133596883513319444),(400,140199946797086),(402,59489605733910268203474826212166672452),(403,1387177408666705956),(407,299617156656059759778901164040),(416,1387141674538803220),(422,1135026966690889852),(423,101716168220724),(426,8523538517),(427,136350113185912),(429,103914923008052),(430,1117014217448464504),(431,139104864895076),(432,136904633532516),(433,101717107875892),(435,101717107744820),(436,2072628),(437,136353133355128),(438,1396149973036613654),(442,819741999438700567),(443,89464237222577361335427080),(444,391859900516638745),(445,8560262138234817093768),(446,217903743264651545985482432532),(453,103916399468596),(454,139100906020916),(455,1116994423688986677),(459,1116994424628510773),(460,139100905775156),(461,8322482228),(463,833265997897203765),(464,846777894210412596),(466,1144031967324389497),(467,10920940906132227260433),(468,14295523449),(469,125732122559045669837373448),(470,9150287705672744869909),(472,217903138801741746367543582742),(473,299612622483048260936046657556),(474,31133566403653505653219348),(478,14647097636781151133702),(482,386578382959305066761281567924922548912145),(483,139652204830804),(486,13134568225872583925796),(489,138551150108725),(491,2039935),(493,824254949345116212),(495,103915594154037),(497,13135149190224514719780),(503,1693419987257720873),(504,1139540462862049332),(511,702645110458195989),(513,124824837894019089818902550),(514,2039860),(515,860288145685758111),(519,11363649245956354228265),(520,65289669032554133313486872),(521,972894631259349152),(522,2039932),(524,126458200121478),(525,83571205922840),(526,16913473663),(527,140204377211000),(528,716158662482223156),(529,65289669010057028514816145),(530,77078319204407881947021516),(532,80273342496835),(534,262474421489161483201370275844),(535,586853704731496090487578239174),(536,1387164214124494893),(537,887298196832829572),(540,118761551667360),(541,1387177408398270484),(544,310367761530363595476730972761572304658473),(547,11953868503918762827785),(548,9187307297360724541588),(553,631419546219547743431612039302),(554,55617007907890002828402740),(556,584377824689800799288105926788),(557,1026937276696404100),(558,1026937276964839556),(560,7379400237759766896661),(561,6789108968389319131188),(564,841837009667708115662812979220),(568,534854176828846334940351094837),(571,1044961021390094500),(572,9408879935014238273736),(573,8560329699926614810760),(574,1035945575865442438),(576,56496895854930783956627178620023644242),(580,12544348967910376710169),(581,309511307094147432856978448413),(583,824242854582845526),(584,5030582340612753309935096401281144),(587,9371648634557662142485),(588,13134545706772720951337),(591,1139538264443093156),(592,959346993972412540),(593,13134550211474074664996),(594,139654890045542),(597,126033911292098154500366356),(599,923326993851793540),(601,126034243319974085320417305),(602,932334193106534532),(603,9298131907231251431580),(604,1139500321626857493),(605,986377388634980484),(606,84628054391816724358004743),(607,119860593524899),(609,76473708648581586209734776),(610,136903559970902),(611,126034354072504369630814285),(612,126456051982423),(613,419244659253953566905695262797196106547206),(614,37782658488106155097006109),(615,9372085518361167134846),(617,4501446954581060010003),(618,130857454641328),(623,1117010918913966200),(625,9371648620261259255829),(626,16644751446),(628,117655797940248),(629,139648446734364),(630,13134568225872584286281),(631,217895582757060687011158106117),(632,120959769190545),(634,77078356169914583492395032),(635,8560118009300698333224),(637,8486204891529061244949),(638,1117002664724062233),(640,250085953045702788528489005064),(642,8412417914134711410709),(643,8560262144832491298952),(646,76775497453693314849685673),(649,10330573038178409824273),(653,140202094542878),(657,1148535558495281177),(660,117655730831415),(662,108206203191135883687157858),(667,102763306808175503287689289),(672,1540279456911376406),(673,86869472083998),(675,83570937200664),(677,7969822202789947973768),(692,1117010368754556953),(708,11437512780696078508057),(717,11437553313092724842521),(719,3984960646211910934569),(721,7416419864085382987912),(722,1117014217918627960),(726,1148554252474900535),(731,139101979771037),(742,2535563671855448907461402672087084),(744,138555109138552),(747,62870046294216368882516103),(756,567633029321879689881552235532509650526233),(758,37782178872765186585305117),(759,1148554259253665912),(764,3247018816873397919775),(766,139648178298904),(767,7969880750134456926341),(769,8781695141207252517064),(771,39549238965584192134316546891953938440),(773,1148545463832068262),(785,990910679573102613),(799,217903743264651543786459176980),(805,11363649245956488470569),(806,35667259745789626152296489),(810,4464580488029794410516),(815,57728421734604559184298004),(821,8560262142083443753095),(824,136904834859108),(826,12618036865563302764551),(828,217903743264651543786056499220),(837,107598198429891477224464425),(838,614073270037951501975567982621),(847,9150485859658302169097),(848,11437445230550093045801),(853,89464348038143194538647559),(864,139651399524424),(877,2535519103596072102388280030576660),(882,35666558688424741988196377),(883,35666521794923948306251796),(896,1139541561568633005),(897,711652309847171095),(904,1751936540138848260),(906,14499438108649850052614),(907,1787965337157812228),(909,1396163716932083743),(910,1823994134176776196),(911,1062977069167222960),(912,140204376522782),(914,3514653),(915,3547445),(916,31133566489232894025179177),(918,136347898544158),(923,126941269622481847775969294),(926,1076477972511776935),(931,3514649),(932,3547417),(934,626454788043575819639310188688),(936,16979525716),(937,3547421),(939,3514655),(943,292180146544188141653834645529),(944,11474257652804707852313),(946,93997782959226897801060393),(947,16979525732),(951,3481897),(953,3547433),(954,1607818055877165076),(955,1783483730447679532),(957,102762421305909871135760404),(958,1387137825308483604),(960,84628054391834317617881113),(965,1031434828875595929),(966,2109588500407897874208609993408520),(968,10330573038178409807889),(969,18740564052032768300023828),(973,62870636653085369849487502),(977,3547447),(982,1491011),(985,3547457),(988,15348154995619142377510),(991,1026900988382969956),(993,12618104419007823683606),(995,3481929),(996,3514697),(998,136899399024664),(1000,900800198816596040),(1001,954843394345042004),(1002,1134987379439861884),(1003,3969848465594639959279380343780892915039281188),(1005,2941269),(1008,26297272838392927807021076),(1016,1143994578694602878),(1017,963850593599782998),(1018,693321382779867170222953979929),(1021,819735405523927094),(1022,1035908187637710950),(1023,684627416702812184),(1027,3991994021428548795083833469492981830307168260),(1028,3481957),(1029,32702415023542671729326757736682564768141433520132),(1031,3449191),(1034,3481959),(1035,900803496478711895),(1039,26296424243129542303227924),(1043,26296165957179614920155153),(1045,15237560108916392214578),(1046,3209981195945246973981),(1048,126034354072493372836585513),(1052,9335034403677772824780),(1056,138548934582325),(1057,136347764326487),(1058,51177427936563469212387987540404125700),(1060,3121473),(1061,51177427936563469212387987541813526534),(1062,15348087403687419478024),(1064,1117012568181407864),(1065,13872496543862660702233),(1066,9298194951023394496617),(1073,262463237744567271133242507268),(1074,9150409303414520447096),(1078,31435871735624142365597703),(1090,1396163716932059167),(1106,136902688047257),(1107,1148556459015700687),(1113,138548666687512),(1124,711649014467035166),(1131,15384980920974782668829),(1136,26297272793355832021737497),(1138,139654687866964),(1140,37782732284096247601995805),(1142,130857454837965),(1146,17114095737),(1149,139103791849648),(1151,860284847150874779),(1152,923324795566891141),(1165,10920940921525658525704),(1171,9372062962425382600829),(1189,7969961814377993674887),(1202,1139547059529613432),(1206,17114833059),(1208,1143997874074984472),(1209,9371972920119111884869),(1211,1116972980930379896),(1213,139650191056927),(1215,9371972920119112179817),(1221,9298194966416557285481),(1246,139648178266136),(1263,3416421),(1264,26599578080260235085398024),(1267,3383639),(1268,2810185),(1269,3383607),(1279,1540279456911220758),(1288,108203214782563847118823494),(1289,119307280253000),(1290,119305065267224),(1293,2793793),(1300,2548021),(1301,1148519072331456662),(1302,3416405),(1309,17047715961),(1310,16711753912),(1329,3416373),(1339,2109620692289638961272484285153300),(1342,3514709),(1345,9298185943824139755625),(1346,3383655),(1347,2941285),(1355,101166009729078),(1356,13208332683068834390054),(1357,302093036513242585241462652948),(1366,1387141674270367780),(1367,136354877857879),(1374,11363757346091440709657),(1377,130857454665901),(1382,102762421323925919114084425),(1394,10330793722806957973524),(1398,314463369482712331315556114457),(1403,84931392655893696445202454),(1406,7969898772232433442952),(1409,227807566732857297717214494740),(1412,84628054247701536751951879),(1413,1396163716931960863),(1416,89464237222577360865640456),(1419,716158662482231443),(1422,139650795937950),(1424,11437512780696078565407),(1432,9150553435095270719608),(1433,35666706275905724880175124),(1440,1139529466739499168),(1443,703177750965524787600768081940),(1444,1121524414547656776),(1445,65289410679057909577621637),(1446,15200531496286605164612),(1448,7969822190145161576581),(1458,886400735498763035596462563366),(1461,139654620749944),(1462,108203214782563847118823462),(1465,792721505079361672),(1467,3210003715043230998548),(1472,113648325103574745883541545),(1473,1148519072331456665),(1481,126033763704625420093005844),(1488,1866199586674829216723113083084820),(1490,108202698242201285109932073),(1491,9150490359409638965264),(1493,1144034165945630846),(1494,120959769247897),(1502,84628054382809525573066757),(1515,140203303690406),(1516,1819512527466668073),(1520,12544200351321898524740),(1526,8523368657784785150088),(1527,26598397344524330000916488),(1536,7674633752569565028492),(1539,11437512780695877181465),(1547,109959619084318),(1552,591805464962424588981524570308),(1554,1044961021591658672),(1555,7969822202789545279623),(1564,13208620914545437368393),(1568,37480722203628425615786021),(1570,103669742931986839857840166),(1574,129757942980784),(1593,15237406969484215246873),(1599,2393542236974973494869998593818644),(1600,255046176679795867854066466838),(1601,15975443364518828613657),(1602,126035018231857714196570165),(1608,17114652862),(1609,17114652735),(1612,1387137825643929620),(1615,3247018808625449869320),(1616,11474424317879643684914),(1620,7563957791726800871560),(1626,1044953874296242312),(1630,7969822188495894134932),(1633,1032478869355378394698168442901),(1635,136904768422041),(1636,107598235323386772274618404),(1637,1044945627623137416),(1638,136353804632183),(1639,139648446701596),(1643,10330573045875393896456),(1644,9150292209824074612856),(1650,178283314408939000453610389508),(1655,139653412757623),(1659,12618104419007823290390),(1660,51177306242105847302383458256748167174),(1667,11437373172956055117849),(1674,968375087236694169),(1675,140203236565190),(1676,7969822190145161552008),(1679,120959769223321),(1681,65289853400915678338285701),(1688,11363649242107258052628),(1689,125352782102558),(1691,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1444bb82450141 0x11242318b170052 0x5b4098836702a6 0xe92014c01d0196) (w 0x15c42be8b6b0e12 0x40fa84490336 0xda40b080cb06ce 0x8041354051803a)) (q (w 0xaca039c1f511b2 0x6a050c48f005a 0x20413e80330402 0x62420280730142) (w 0x1440ac8155029a 0x6f40b6813106ce 0x28ea00dc029003a 0x2dac014c3690002))) (q (q (w 0x58400d81a10b0a 0x7d400e83690196 0x26f200dc3670002 0x1c3446e401d8002) (w 0xe840d881d280a3 0x1242eb40738146 0x2dc05182b48093 0x89451e80948103)) (q (w 0x57c137830b0102 0x2062058383016e 0x892039c11d00e5 0x6ac10f8073080a) (w 0x7fc2a140738102 0xa403985470052 0x2252039c01b03ea 0x151a040c8d903fe)))) (q (q (q (w 0x21ba04ac0290036 0x28604a8207080a 0x282039c02900e6 0x2a42eb40a18052) (w 0x6fc203804706d6 0x11e28b890b016a 0x101c122842112ed 0x23644858047070a)) (q (w 0x28404a81ff080a 0xa60fa802900e6 0x11e45b82031129 0x1ce0008203199d) (w 0x6c00089bd0052 0x28420280468143 0x11a014c01b0052 0x6c014825100e6))) (q (q (w 0xa41288047003a 0x1244bb401d8036 0x2a4600821f010e 0xe242e4835d06d6) (w 0xd740ec40498a2e 0xce40df80b903e6 0x102c203821f014e 0x89402440738a2e)) (q (w 0xdaa024c073010e 0x87c05b82b50152 0x21e2d9836a80e7 0x1240d6810b03ad) (w 0x28ec4378073010e 0xa4128800103ea 0xda404a8207003a 0xa412880010446))))) (q (q (q (q (w 0x2540ff8050803b 0xa4128801d0102 0x14b2000c0010036 0x199434a85530cde) (w 0x17044e28bab0bbe 0x16ec10e81e117da 0x26ec288856d099e 0x6e1c6839902da)) (q (w 0xcba00ec5150845 0x12e45a0856703ea 0x25dc35b84af0fa6 0x170425f40298d5a) (w 0x1ac422d40498b76 0x1c2c3f840518d5e 0x8dc02e803c80e7 0x1304014851d05c2))) (q (q (w 0x1efc22e85310bbe 0x1c3c48786b50972 0xfbc41a8a2d13be 0x10dc21480ab0c32) (w 0x159c3fe86c30ada 0x8ac098815d0fa6 0x1432014c4330a76 0x144432284ad0b86)) (q (w 0x8ac0ae845d09b2 0xa601484330a76 0x190414b85c30629 0x12b4014890b0d5a) (w 0x14ec11582c908ba 0xa6288815d0866 0x10cc014844d0091 0xf635789268053)))) (q (q (q (w 0x1abc4bb88f50865 0x1ad401e87d48093 0xea44bb403d8092 0xf422d843300a2) (w 0x1ac448540298052 0x1fcc0f787d50e1e 0x126a024c4330052 0x11f42ee833d0186)) (q (w 0x135c26c80ff0d32 0x14442c08641095a 0xf422d845d08fe 0x1f4c016890b007e) (w 0xb0c01487f30092 0xea014c4330592 0x1ab4485402d92da 0x2aa016c7d5005a))) (q (q (w 0x1c344bb403b8c8a 0x20e416587d50d5a 0xb425a84af0976 0x14a201ec4a10faa) (w 0x4401640498da6 0x14624481a2805b 0xfc202ec5790825 0x188417c40878b6a)) (q (w 0x28647481a2812b 0x7aa051c6d30ebd 0x3f411e40b18abe 0x2de24581a2816b) (w 0x4da03bc56500ed 0x2a5c14240b98da2 0xe7405540bf86ca 0x330a07fc6dd018b)))))) (q (q (q (q (q (w 0x7c208dc4ed0de6 0x68c30985190aae 0x190c0554125887a 0x58e19b80aa826f) (w 0x2aa0c0c1870155 0x18bc05541878c76 0x6ae1c980aa8313 0x2aa0d6c33b0155)) (q (w 0xa6c05541b18662 0x22e04580aa8373 0x2aa047c08f0155 0x21405540918122) (w 0x1fe03f80aa810b 0x2aa0ddc24b0155 0xd8c05541bf8722 0x75e15180aa83a7))) (q (q (w 0x2aa0edc2a10155 0x9d405541e184de 0x7c614c80aa83d7 0x2aa0f9c2730155) (w 0x5a40554205869e 0x88e15480aa82d3 0x2aa112c2b10155 0xa0c13f40ab855a)) (q (w 0x8de141833c8457 0xe7a11ec283071d 0x15942f442458506 0x17e2b2805e8497) (w 0xdbc09e834510c5 0xf209ec3f306da 0x2a1c66442518e1e 0x331a12ac5df1532)))) (q (q (q (w 0x25dc135c0c5026e 0x16144bb426f84a2 0xfac350427384a2 0x196c4f58a85057e) (w 0x1efc325859f0f1e 0x71c3fd86af0796 0xfc3fe803d072a 0x1b74137825112ee)) (q (w 0x71e139825112ee 0x9d6128840512ed 0x4fc09480dd0891 0x14640928557002a) (w 0x1ac43e9843d0126 0x1ff42328441072a 0x19043e8860f007e 0x9d411a803d0796))) (q (q (w 0x71c31b87bf04de 0xbea00ac25112ee 0xcfc32587d3016a 0x5400281490d62) (w 0x1efc2ef82750796 0x9cc0e3860f0c6e 0xfc09887fd04de 0xf40b6825112ee)) (q (w 0xf42e18072800b 0x7ac0c48bd6802b 0x13b423484b280e7 0x277c51680f5087a) (w 0x1c3c35889768127 0x172c3f840b5807a 0x1b9440f88c907ea 0x1ff4367855b01ea))))) (q (q (q (q (w 0xf2c00a87f3007e 0x143ff80b50fa6 0x9a41d54131807a 0x10f404984650fb2) (w 0x1f4430981670bbe 0x6ac3578a3d0f7e 0xfc3fe81310ff6 0x156c07a803d0852)) (q (w 0x543f980b50fa6 0x124a01ec0050ffe 0x190428885810832 0x1abc3df825f0fa2) (w 0x9444bb803f007a 0xa400a80b50fa6 0x1014014c0050ffe 0x2dca01ec25112ee))) (q (q (w 0x2bf205ac1ad0432 0x24415741318af2 0x144423d4149837e 0x9460df8d14838f) (w 0x9be45b83ad168d 0x9ce0b181b10381 0x1dac03080410521 0xec24d40418f8a)) (q (w 0x75c1c340618122 0x170426f41d7837e 0x33402280c884eb 0x67c0aa803c808b) (w 0x41401e40c99a32 0x5640cf819b1296 0x7ac12840cd96a2 0xdcc29e8ba4820b)))) (q (q (q (w 0x98436789eb150a 0x177c19f864b0f1e 0x4dc07f427b8c2a 0x32669180c884ff) (w 0x45e08b81bb054d 0xa0627b8281055d 0x402141c16309ed 0x31140a14285864a)) (q (w 0x119430d86cf04c6 0x7ac0c482248533 0xa6e1e18340844b 0x201a150c1f3070d) (w 0x1bcc54d83431a6e 0xf34297865b0b2e 0x1e5c542880914fa 0x110c222878f0f2a))) (q (q (w 0x185411a8a7706b2 0x68c28c86cf0bbe 0x11b457b84bc8547 0x17aa09cc6cf0272) (w 0xb211cc65b0472 0x3102016c007001a 0x177c27684a3064a 0xab635d898a8553)) (q (w 0xc52158c03b0e3d 0xf2159c6950312 0x26004800f0026 0xe2007c5b10b4e) (w 0x21a009c1ef0b86 0xad644c849701ea 0x1f24154859917c1 0x20ec51689df150a))))))) (q (q (q (q (q (q (w 0x22ec15288351066 0x130428585dd042e 0x1bac2b885bb1756 0x158c4be81ef0072) (w 0xa96677870d138a 0x13b445d8657010d 0x28b44ef824b00be 0x214c41e88350e92)) (q (w 0x33bc38689c512fa 0x22642e082a480bf 0x1c340f7803900be 0x3e2e0800e80bf) (w 0xda2043c1ef0072 0x2714043805f01d6 0x158c4bf89731376 0x25ea02fc70d1322))) (q (q (w 0x235c3d58427020a 0x85c46e838d1176 0x171418e827303ea 0x142c47d83bb0bba) (w 0x15c42dd8bab01de 0x7bc01c86eb005a 0xb1a043c1890e1a 0x1dec34c87df0cae)) (q (w 0x1a6c34e8517035a 0x20d43c8885310e6 0x1c3407a824b0e86 0x170404340eb8ac6) (w 0x6241b480eb1132 0x7bc01c85630e1a 0xda42718500810f 0x142c1dd85dd042e)))) (q (q (q (w 0x2eac036832b01de 0x15c418d85bb10e6 0x3ae38681ef0072 0x3ac44c825f06d1) (w 0x21c2e0870d1322 0x1c344c881ef0072 0x25cc4bf805f001e 0x1c344dd81ef0072)) (q (w 0x1a3c0d88314801f 0x1a5202fc03b0562 0x21e18a8701046e 0x13c404383df06d1) (w 0x199402f80ef0042 0x14442e085bb1756 0xc7c542801a810f 0x20d4419812900ae))) (q (q (w 0xad442983b3065e 0x17c043889905c6 0x17145d580ef0cca 0x1444375802d0b82) (w 0x3c26781f50b76 0x33bc0f780391342 0x1ad44dd89c5013e 0x133c2ea80130e1a)) (q (w 0x1c344d086b5001e 0x6e00981ef0072 0x19fc2e281830e99 0x30c37e868f0aa6) (w 0x71c21786990282 0x133c00d862d08e6 0x1ad4007856d0a22 0xb438680131342))))) (q (q (q (q (w 0x1adc0f780390dd6 0x832009c2dd001f 0x6e00780130e1e 0x188c64c40878d76) (w 0x85c19282f3086e 0x13042d584390606 0x14fc1a686a90a3e 0x26e42ef85c70b7a)) (q (w 0x279c54287c9010e 0x20f4419883b0e4e 0x5842ae84650dae 0x1c3c4e1898f10aa) (w 0xe4007870d1476 0x6c2be801305fa 0x1b5a043c16d0056 0x236c03889e71066))) (q (q (w 0x215420d84650b96 0x28ec38789c3131e 0x21c40b82fd001e 0xe02038c0130072) (w 0x257c11a832b0cbe 0xf45bb803b04b6 0x42442088710a0e 0x347c0bf818b031a)) (q (w 0x225c0b084f10556 0x112c06e81f50caa 0xd342d5820f00ba 0x172c2e385bd11b6) (w 0x28ec38782ad1372 0x14442bc80130072 0x3c00d80710d76 0x170c33d86028027)))) (q (q (q (w 0x3c51d80130b8e 0x21e2be831a80e3 0x21c11a83a710e1 0x1dcc3c0889702c2) (w 0x6245c0883d0e92 0x2a0c4dc85ab00e2 0x11e41a686c50aba 0x172c2e3803911b6)) (q (w 0x16f44c7801b0b86 0x1c3c0078a3b0026 0x19c18388b88037 0x1f406e810d03ea) (w 0x15e42d5820f00ba 0x171c4af820d069a 0x324415c83e90b86 0x18b41388ac3063a))) (q (q (w 0x1c3c016801b0a22 0x28ec009867b0b7a 0x1894476400f801e 0x6e27f80088027) (w 0xb628586690d29 0x17042dd84390011 0x16f400440398ad6 0x2202ec05d0b8e)) (q (w 0x170418c85dd09b6 0x21401440678ada 0xbc427b402980f6 0x16cc004407185d6) (w 0x1c006803c80fb 0x198c22c40078022 0x460c08282801b 0x24410282170049)))))) (q (q (q (q (q (w 0x15414040258b06 0x10f41254087855e 0xa41398224813f 0xe1c1c1814d0812) (w 0x22061c1eb037e 0xef442240eb8a16 0xff42008776820b 0x1474415410d80ea)) (q (w 0x4140f14141868e 0x586131810587ee 0x220bfc5a900f9 0x4e33d85bd0026) (w 0x141a002c1190009 0x182a08cc03b0122 0x61c612418383d6 0x271434589ba8317))) (q (q (w 0x61c24f41b19322 0xd644db8437045a 0x298c07a84b31726 0x6e418a84d4838f) (w 0xe241c281e103b6 0x8d43ba84988373 0x896357899483b7 0x1d9a11bc43703b5)) (q (w 0x332125c98d04be 0x4fa066c577072a 0x185411a83b50d52 0x1ac42e183c6827f) (w 0x8242dd80ea84c7 0x98c01742718b82 0x1b4437242638d5a 0x300418a868e8503)))) (q (q (q (w 0x82c28780a90cc2 0x3fe2bb80fe8417 0x6d2141c57704fd 0x8d407a81db0a4e) (w 0x26ec43988990c2a 0x51c2e1870b138a 0x1abc2e085bb0012 0xbc2b783cb007e)) (q (w 0x165413882630d5a 0x1b443b0858884e3 0x22644e288dd12c2 0x142c2e181af0e16) (w 0x16ec36e80090356 0xf2c01f81370b82 0x346401e41af8ade 0xa960488b4b062e))) (q (q (w 0x6840ab81110029 0xa940a78029033e 0x9c40d78217018a 0x98c356802f0ade) (w 0x10542d084ea818b 0x31606282630b86 0x2674088c6b70ba1 0x170c4ea4157818a)) (q (w 0x55e0628157033f 0xb444db844d1319 0x1e4c21b87ab046a 0x74419584e1084e) (w 0x51c1dd84c310de 0xfec2db86650a16 0x170446c808110a2 0x225407a85c50b76))))) (q (q (q (q (w 0x7442b6824a83a3 0x1d0c03b41d1912a 0x183c4db898d013e 0x9cc47d818b0562) (w 0x142c0a383dd10de 0x170442885b70cca 0x2b9204fc0070b76 0x171413a8ca90102)) (q (w 0x1dc4378219035a 0x9d20a3c89501ea 0x1d0c0e383bb01de 0x15542b6898d028e) (w 0x27e44a81d1013e 0x174406281570b2a 0x97c4db4147818a 0x51c0cf4157931a))) (q (q (w 0x142c13a4147818a 0x170c5b5418b8986 0x85c0c581c793a6 0x3140a381d18ae2) (w 0x92e58e8278828f 0x2674576895d070a 0x3bc01c85550a9a 0x170c4ea82750316)) (q (w 0x267201cc5c511b2 0x1adc04186b502ae 0x9d41c285511662 0x5cc14584268107) (w 0x298c3a387a906b2 0x4cc3ce87a113d6 0x874041895d0b36 0xfec11e80390bb2)))) (q (q (q (w 0x11c46c80ef0496 0x47c13a89d50792 0x171445b889501da 0x7ac1c440838b86) (w 0x62c1cb854d0372 0x92c2e088950072 0x170c2e2827501de 0x6b415988fa8073)) (q (w 0xf7c0418039043a 0x47c285866501de 0x17042e185c504ea 0x3140a38039808e) (w 0x1e4c11a835e8107 0xc3208fc86f0656 0xc544ae8695063a 0x9444ae41338372))) (q (q (w 0x1a3c18e8601061a 0x154c09981890d32 0x5640f341338cca 0x3ec08f41578252) (w 0x92c3a881570266 0x236407783fb07be 0x9d40fa821b0bb6 0xf240c585c10b8a)) (q (w 0x3be37f8571116e 0x17440628083028e 0x20e062819f018a 0x3160be80930e85) (w 0x87a08fc0070381 0x1c1294133800e 0x55e0038454828f 0xae20bec00711fd)))))))) (q (q (q (q (q (q (q (w 0x1c061418b800e 0x6e600382728187 0xa4a003c0070451 0x16d404f41c19a6e) (w 0x170c4ea815d133a 0x170c4ea85d10072 0x27e08480288073 0xe42e180ef13a9)) (q (w 0xe601c81d1038e 0x12ac42640ef8d62 0x71e07a83c90406 0xdea0e8c0a512a1) (w 0x320c4b0408f811e 0x1b7429a81ab0fc6 0x15942b780f512e6 0xbc38589911342))) (q (q (w 0x4dc35786b10d5a 0x87e1eb889883cf 0x97c4dd41e783ce 0xf5c114c9911342) (w 0xe40f386af01de 0x170c01c821f0106 0x35606a89a08107 0x13640d7808f0439)) (q (w 0x6542e0805f00ce 0x35428886af0b8a 0x1ab401f802f0d62 0x313202fc5730c82) (w 0x15c32b8295063a 0x1dbc4048cb5079a 0xd640ed8795086e 0x268411a861501ea)))) (q (q (q (w 0x1abc38589c51376 0x17c01783cb02ba 0x15cc32086ad007e 0x226202fc0390106) (w 0xe4356805f1166 0x2d4400a405f8b86 0x5641ca80cd08e2 0xb6443989610436)) (q (w 0x8d43b98a85074e 0x6c44dd880d100a 0x26444d0861b0d5e 0x1ac41eb89c5139e) (w 0x53c2bb803f0506 0x190407f40158b86 0x2c8446e4067802a 0x26844dd87650b8a))) (q (q (w 0x984368815d0d5e 0xbc01f870b138a 0x84c17780670d5a 0x5600a86ad005e) (w 0x98436887651641 0x17c2e1801480cf 0x210c4d540158072 0x19642654039802a)) (q (w 0x12641e6867513fe 0x1d0453189df13ce 0x70a02fc2350e86 0x2c4404a846705ee) (w 0x1dbc193854113fe 0x1d043a28a6313ce 0x20e11a806f0e86 0x3b40fb83d50cf1))))) (q (q (q (q (w 0x540114095826a 0x3563858038819b 0x172c5b540ef93aa 0x25604a88d901ff) (w 0x542b489ab116e 0xd5a0a7c039112a 0x60c4ae415981aa 0x27ac4e0871b0312)) (q (w 0x27543a0845f08ca 0x4d43858cd713c2 0x26ac0ac88d90102 0x225400a8569131a) (w 0x345c4db415d8072 0x117c23289c10106 0x4d43c0816513c2 0x27540ac88d90102))) (q (q (w 0x26ac4e3815d01aa 0x225400a8569131a 0x32a420f40838072 0x3544ea814f0432) (w 0x15c34f806f035a 0x20e44a898d0106 0x225400a80951355 0x25606689d3116e)) (q (w 0x3ba047c03b011d 0x18b420c40d58b8e 0x5cc02b849d0262 0x48c69887970e8e) (w 0x112c1078135011e 0x172c20f88d9043a 0x1aec4db80ef00ba 0x2542aa855b133a)))) (q (q (q (w 0x22dc02380ed0a22 0x20c44a80151356 0x2364040863e808f 0x225400a89ab0b96) (w 0x23e07780390796 0x96c01d823d0705 0x12444ae81470cd6 0x112c1078b770492)) (q (w 0x16bc2e5841f11b2 0x23c2aa855b133a 0xe41e5851101de 0x20c44a80151356) (w 0x83c20f4039808e 0x37407a899d01de 0xe644a80830072 0x11e0df81eb070d))) (q (q (w 0x107a002c1090009 0x274a041c5dd09a2 0x10a047c6b701fe 0x119c057805b04b2) (w 0x178c0c38cf90156 0x16e0f4886e8087 0x271c4ba81990436 0x1d5c0a283f30072)) (q (w 0x10ec07b80dd0f42 0x1e745318aad05ae 0xf240f789d30e36 0x544d5895d105a) (w 0x25d4045805a812b 0x5141f98039138e 0x10ec07b87a10eae 0x1e745318aad05ae)))))) (q (q (q (q (q (w 0xf240f789d30e36 0x257404788d9105a 0x270202dc0151356 0x62412c89b71902) (w 0x21bc27b82230086 0xe44ba821b030a 0x8b43cf8145067e 0x1c6c3ce8a63155a)) (q (w 0x10e4ae80151356 0x10c045c439083d 0x39416b805b012a 0x1c2c21d8aad13aa) (w 0x1e7418e89d314c6 0x236438d882d03de 0x544d583c9011e 0xe42be898d12ba))) (q (q (w 0x1c2c04189d48087 0x16bc08a86b713a6 0x15f402188b7042e 0x17e439640438072) (w 0x10c4ce855706aa 0x257400a89ab131a 0x18410882b68087 0x160c01d80910a22)) (q (w 0x1cf202dc0390086 0x8b414b80ab09e6 0x20b455681ef063a 0x1c6c3ce8a630792) (w 0x25620f8b6a811f 0x23c45b802113a6 0x127403086bb0232 0x160c01d80910a22)))) (q (q (q (w 0x16c46c80390086 0x8600a89ab12ba 0x2dc45b8217056d 0x23641f98021133a) (w 0x24401d806100b6 0x257402185830a22 0x8601c80151356 0x84400f809f0191)) (q (w 0x1200fc57d037e 0x15f40df819d0542 0x252021c0390042 0x274c02188650226) (w 0x10e01c8021019a 0x275405f82c501ad 0x66c4e982170e16 0x4240a686b701b6))) (q (q (w 0x15f400f80430052 0x7e01c8021037e 0x26ac00f83551339 0xa8466c4043802a) (w 0x28445b8217032e 0x840df80471382 0x263400f899d0072 0x107a02dc0151356)) (q (w 0x270405088b71202 0x219438589d50186 0xe4010805b02a6 0x263400f899d0346) (w 0x3202dc0151356 0x2b4428400d88ee 0x3422d88a706ba 0x28445b8cd90366))))) (q (q (q (q (w 0x75c1c3816303e2 0x270402189d5017e 0x1ec042814d008e 0x26744b2805b0052) (w 0x544d5898d003e 0x3601c8021037e 0x5241c08b1d04ad 0x267435d800503e6)) (q (w 0x544d589d506aa 0x6fc2ff819d0a96 0x2442c18cb50042 0x16006803b0072) (w 0x2fc150816308a5 0x6fc00a8047000a 0x1444030803b0042 0x1601c800d0b06))) (q (q (w 0x7ac4ea85c708f9 0xc44ce82af06aa 0x14432815508a2 0x24401d8cb500c2) (w 0x6fc00685830a22 0xe400a89ab0042 0x16bc0418114800b 0x2364413886e801b)) (q (w 0x544d582110436 0x15f404580050072 0x85c006401f8072 0x4444ea801f116e) (w 0x364ae80390afa 0x344ce835513a9 0x263200fc0151356 0x344ce895d049e)))) (q (q (q (w 0x3600f80151356 0x29c3cd80450175 0x7740ea83d305d2 0x86050899c803f) (w 0xe400a89ab0afa 0x1daa014c98d116e 0x26da018c3770442 0x22dc1e480310d76)) (q (w 0x14195898d00da 0x26ac01480210063 0x263430d88b7002a 0x171c2d24029800a) (w 0x844e0802901de 0x270445b80151356 0x15f40454029931a 0x21bc01080438436))) (q (q (w 0xe44d589c10052 0x5407788b7131a 0x188400989b68043 0x263400280310b8e) (w 0xe42be802101de 0x26dc266899d0b4a 0x263400280d50026 0x3bc01189d3116e)) (q (w 0x1a3a014c021002a 0x34c4db86570c4a 0x267428c8557099a 0xa443785170086) (w 0x8c4e980210cf6 0x544d588b701de 0x864c680050072 0x18841bb843d0481))))))) (q (q (q (q (q (q (w 0x8bc11981608053 0x1c9c21383a70526 0x9b43f787b30ee6 0x26dc23c89c10c36) (w 0x15f44ce85190052 0x107c28585dd0aaa 0x25d4036832b0402 0x263400289ab138e)) (q (w 0x5401189d30796 0x3bc2e385cb11b2 0xa601c8021042e 0x31c19c804d000d) (w 0x33640c98191008a 0xc6c42880a9003e 0xa443785170b7a 0xe410b80230b8e))) (q (q (w 0x8407785cb002a 0x17bc0774007801a 0x26aa003c021000e 0xe12006c0150d1a) (w 0x3740c6879307d2 0x177c30a880a803f 0x2abc04c846b034a 0x73c1e281cb1382)) (q (w 0xfdc54287251922 0x1e3c3cb83e907da 0x168404b8d310f26 0x83c4ce851901f6) (w 0x271c4ba8235003e 0x274c1e481f91356 0x107c15588650046 0x14195800d002a)))) (q (q (q (w 0x1c07785cb11b2 0x8fa006c039116e 0x26dc31c844d0026 0x5420f85c7001a) (w 0x1c28880390b06 0x12c3c5400d81de 0x171c2c186390026 0x270430a82948027)) (q (w 0xfa438b8c9100b2 0x694195842703c6 0x1eac0e781cb0132 0x1e5c531876f0e4a) (w 0x8d404b83590f2a 0x146407d8013136e 0x16544ce83d509ae 0x2eb402e89d3083e))) (q (q (w 0x25d40fc800d09ea 0x5b400a89ab138e 0x172c46c847f000a 0x22dc01c800701de) (w 0x49c02980c0800b 0x137426b830f003a 0x13c427a84b7083e 0x21bc046821b0086)) (q (w 0x160c23f816d000a 0xe400385cb0a22 0x17bc68f400581de 0x1c0778005001b) (w 0x1e35680058072 0x13ba009c6b10149 0x1054002401f8466 0x8e35880048043))))) (q (q (q (q (w 0xf2014c33f0241 0x28ac0af8a2b02b6 0xe62ad82468063 0x121a021c1d11111) (w 0x1c2c262404584d2 0x264a023c015000a 0x12e00a80050d62 0xfc4d282810a35)) (q (w 0x544d7804b0aca 0x1a62026c005008e 0x145c0d680bf00e2 0x1ac0bb886b0252) (w 0x24c062874300ae 0x6ac35789a30a46 0x11c4d7804d12a6 0x3d401f89a50aca))) (q (q (w 0x54262804b026e 0x162428d4047800a 0x1e3c38589eb135e 0x6ac4a98049157a) (w 0x13140238983147a 0x11e0258015000a 0xd4a024c20b0011 0x8bc531876f0382)) (q (w 0x6d400f87430e8a 0x3d4103832b00ee 0x7e037861b0aca 0x12c2928089008d) (w 0x1062026c015000a 0x76c21b84930cd6 0x160428886af1346 0xf2c02689830c82)))) (q (q (q (w 0x131402580f5008e 0x1401f8015134a 0x140118308808f 0x2a64132832c8097) (w 0x2054213851319f2 0x1e7c3d487410f1e 0x4ec0a88d070806 0x13619f80b908ca)) (q (w 0x1ea43c781e5084d 0xfcc18940598806 0x1c743c3804d00b2 0x5e407880e10e2a) (w 0xf2c09d833f0172 0xc4a026c4651332 0x1c2c4d0804d03fe 0x1c0178023132e))) (q (q (w 0x11c002803f0f5a 0x2ac02a8418809b 0x15c18e849b00ab 0x2ab466b8427045a) (w 0x27ac53187470f52 0x301c1f9879d0f42 0x1c2c4d085cb119a 0xfc2648137002a)) (q (w 0x16041e58047067e 0x8c4c08511000a 0x22b202cc04d0096 0x80c2ee870b05fe) (w 0x1604288805903ea 0x13402580231302 0x123402a404d800a 0x313434b842f1842)))))) (q (q (q (q (q (w 0x2ab4213822d063a 0x1e744f58a630f52 0x172c4668c0707e6 0x5438589a10d5e) (w 0x1401f84c9026e 0x12c1e58555067e 0x157c01189810a22 0x1f2025c047009a)) (q (w 0xc6445688cd0b92 0x7d410181ff0bba 0x8c4c085110096 0x11c02685550abe) (w 0x1e003841c8097 0x12e025802312a1 0x1abc358858103d9 0x5402581ab0dba))) (q (q (w 0x11a025c005026e 0x19e2026c04b06aa 0x156c07a85cb06ea 0xbb44b081a30796) (w 0x15602680470096 0x258402a81ff0641 0x12c023804d05da 0x31413487d880ab)) (q (w 0x26ec2ef81670c26 0x3d40d1897d138a 0x12cc3a140598ab6 0x3d446989b105a6) (w 0x1ee202dc1a30796 0xe1c46882590126 0x156c0d18129026a 0x1743678c7e80bb)))) (q (q (q (w 0x1642e5805b08ca 0x156c07a8519007e 0x2384465405986ca 0x28f402c89910b96) (w 0x12c0d183cb009a 0x1540d586af008e 0x1f140b74059800a 0x119404981250c26)) (q (w 0x68c4e289bb12e6 0x494468406b8ab6 0x1ac2e5805b00ba 0x28f460b81ff007e) (w 0x1abc02c81ff009a 0x11c02580550356 0xf5c002404b800a 0x15635d89ba809b))) (q (q (w 0x8d4097805f02f5 0x16e357800480b3 0x1c9c48d8d37081d 0x1ac44cb405d8ee6) (w 0x1ae002805f807e 0x1402685cb11c9 0x1b464f88cc80db 0x1194025806f0046)) (q (w 0x71a035c04700d6 0x7fc470406d8b42 0xfc4e285cb11a6 0x68c1e5804d000a) (w 0x122038c06b008e 0x18dc43985bf0b92 0x8a445d88dd003e 0x134002803f139e))))) (q (q (q (q (w 0x68c1e5852508fe 0xe421580b1026a 0x126025804701ea 0xb5203bcac3028d) (w 0x171c00485b30cc2 0x7c42d85170b7a 0x172c44d88d511a2 0x4d421b842b0092)) (q (w 0x1b403880b10072 0x68c07a82150796 0x12c023806f00d6 0x7fc09a8058803f) (w 0x21a410c81cc8073 0x15c0348cb50936 0x4d40ff82e70072 0x8342e583cb119a))) (q (q (w 0x144411286ad046a 0x26845a489810b02 0x11c00a805f0046 0x7c02680050096) (w 0x25f4151818e8073 0x12c01f89c5139e 0xf2c07a804d000a 0x172c01c80470346)) (q (w 0xec414687428093 0x26c202cc1ff05a6 0x234c357837d046a 0x4d402c406b807e) (w 0x3d4357896f11a2 0xa8a02cc1a30796 0x4fc1be842b11aa 0x1ac09c8059046a)))) (q (q (q (w 0x146407a83cb0092 0x11c00f80390346 0x2a6a00fc0050096 0x1c4429083430dda) (w 0x196403284470f6e 0x1d1c35583cd02e6 0x1e543cb876f1012 0x7fc36781db06b2)) (q (w 0xf2c2ef8615046a 0x157c2ad82de8073 0x126002801f008e 0x1664ef87d71061) (w 0x185411a8511007e 0xf2c025805f044a 0x1ab400a86b1041a 0x156c2aa80490c82))) (q (q (w 0x1960028047003e 0x174626880d07c5 0x1dac14a8291063a 0xe4078817100ca) (w 0x8d430a83cb026a 0x259c112820d119a 0x190435886ad1332 0x17c47285cb0092)) (q (w 0x13400f855f0ab6 0x1400a80470096 0x1401f84a4803f 0x11e514871a8073) (w 0xfc4d882cd11a5 0x5400f84e9000a 0x9ac00388988093 0x28f2003c005003e))))))))) (q (q (q (q (q (q (q (w 0x1400f8887048a 0x15638580548097 0x265c02187290449 0x9ac00a84e9007e) (w 0x196002801f1112 0x172c32580471199 0xf2c38589a1044a 0x10c135829d005e)) (q (w 0x13a400280231112 0x2262017c015003e 0x4941aa87030b96 0x223c274805b111a) (w 0x1401f801504d6 0x2b32023c02f003e 0x28b44ef8b930236 0x96412a8a991022))) (q (q (w 0x11c44081ab070e 0x177c09286130252 0xf2c02d888d087a 0xfc135888f0d9e) (w 0x13a401785190346 0x11e0028015003e 0x1614104822701d5 0x1401f836080d7)) (q (w 0x1c2c02d8d3280db 0x13a40d1806d0052 0x5400f802f008e 0x1242e580388053) (w 0xdc01485e30e52 0xbc0d183cb008e 0xa600a801f09d2 0x19cc5ec80b30e6d)))) (q (q (q (w 0x1c744258105101e 0x34dc14c85fb019e 0xa6c21f86a70686 0x298c5c983530efa) (w 0x68c1e585190056 0x11943678891005e 0x223c30d801509d2 0x11c00f8005007e)) (q (w 0x1b628c82ce80b7 0x1b3c0a189e901f1 0xa1c1a840718c36 0xc9427386a716ca) (w 0x1f1c40a8483090e 0x1c4080826d0fd6 0x16c07480fd0a56 0x172c43b806d14c6))) (q (q (w 0xf2c28c859d0b2e 0x1b3c448802f0346 0x186c00a84e908ca 0x7c002803f111e) (w 0x1f34002405b808e 0x16c44c406d803e 0x223c036829f0e16 0xbc0d18005007e)) (q (w 0x11c00a801f09d2 0x68402b81c880b7 0x20c402082170ed6 0x37407480fd09f6) (w 0x19c410a843d046a 0x255c1ca86dd0c1e 0xf2c023802b007e 0xa4274802f0346))))) (q (q (q (q (w 0x7c002805b0b0a 0x1340c74029802a 0x1aa03dc00500e3 0x171c0bf82170b7a) (w 0x1abc05088b100d7 0x16c01784e900f6 0xa400a801f000a 0x1f14408828480b7)) (q (w 0x3f441880410b3a 0x177c14f864d01d2 0x16c10a843d046a 0xa436784650c36) (w 0xbc0d180470796 0xa600a801f09d2 0x542748971005d 0x17e443b4041803e))) (q (q (w 0x28f40d588810b96 0x1401488870082 0x5400f84e9005e 0xfc00a8058808f) (w 0x185411a80050c82 0x126c013847c80b3 0x109c14a83e900ae 0xcac02c87ab0ed6)) (q (w 0x10440fa821910ae 0x12c28885fd114e 0x185415183ff142a 0x1b42f18047046a) (w 0x224444386410796 0xdc015803f111e 0x7c274802f0346 0x9e0028029002a)))) (q (q (q (w 0x2552023c8a50295 0x11e02383950d5e 0xbc0d180290d81 0x12e00a801f09d2) (w 0x242fc85c911b9 0x85c68f83190b66 0x68c4b085ed1176 0x7c274802f0a32)) (q (w 0xe542888585002a 0x14013804b114a 0x1244ab4009809a 0x261c45285cb072a) (w 0xf2c1358029007e 0x7c274802f0346 0x1400486af002a 0x1184151404b804e))) (q (q (w 0xa40158989130a 0xbc0d183cb04d6 0x1abc00a801f09d2 0x9c004806b0096) (w 0x19c458404d800a 0xa8a02dc5ed1136 0x16c023830512b2 0x13445285cb072a)) (q (w 0x24357804b00d6 0xa4013826b0796 0x1401781a30a32 0x5400f84e90056) (w 0x9ec02a83c68013 0x1c00484e90072 0xf2c3758015003e 0x4c01082ef0042)))))) (q (q (q (q (q (w 0xd54009c041000a 0x8600a801f09d2 0x1c01c827b00e1 0x4c0d183cb006e) (w 0x5400f84e90012 0x84c4b04007800a 0x155c00380211322 0x13a400280410026)) (q (w 0x1e0048015003e 0x13a42ab80231111 0x4e00f80150012 0x11f2010c5cb000d) (w 0x1ddc21783bd006a 0x215c18e8323189a 0x1b840fa8219084e 0x32143d484110862))) (q (q (w 0x1e744f583ff14c6 0x21dc38d83f316ee 0x2244015833f0042 0x223c44685df0d9e) (w 0x225c1e58519007e 0x1ac444488a70a22 0x1ab4357801509d2 0x7c00988870c82)) (q (w 0x1c00280090aaa 0x124c335847c8043 0x284405e805c804f 0x19bc40680fd16da) (w 0x10dc14b849903b6 0x185402c8811004e 0x229c01088810356 0x222444b83cb0a22)))) (q (q (q (w 0x190435886ad0dba 0x22343678013110e 0xac01f888f1122 0x1abc00a801f09d2) (w 0x242aa8005000e 0x155c01180648027 0x5400f800909d2 0x22b41e4827a8043)) (q (w 0x1abc274805f132a 0x1ac004855504fe 0x4c0038015003e 0x122014c023000a) (w 0x155413f86af0b96 0xa401b88410012 0x5400f806b09d2 0xbe0028013000e))) (q (q (w 0x14142e58b7711a1 0xdc420802f04f6 0x9fc35784e90052 0x7c03580090aaa) (w 0x140098007002a 0x261c10989568053 0x10b4405402f807e 0x72c0d481a5034e)) (q (w 0x1c94465823903f6 0x1e5c5c18a851012 0x1114221878f0f2a 0x16840ed8d31072a) (w 0x26244558461129e 0xdc42081a30056 0x1b3c03580230086 0x177c00a801f09d2))))) (q (q (q (q (w 0x155413f802f0c2a 0x1c01480470012 0xae00280210026 0xe540138305046d) (w 0x19044528511114e 0xdc420802f0056 0x8c0148043008e 0x4c13f806b0042)) (q (w 0x242aa80070d5e 0x1401f801f09d2 0xe0a002c00f002a 0x142c00d400783c2) (w 0x4e00284048013 0x9f200ac0050621 0x68c262401b800a 0x86007899c803f))) (q (q (w 0x41a011c005054d 0x141c54027800a 0xae002835a8053 0x4ca017c0050735) (w 0x140814035800a 0xe600283da806f 0x55a01fc0050579 0x140854041800a)) (q (w 0x11e00283668087 0x472024c0050195 0x140b4404b800a 0x1560028204809b) (w 0x202cc0050375 0x140e94001800a 0x176002818080b7 0x9202fc005022d)))) (q (q (q (w 0x140084025800a 0x4600789d4800b 0x2fba025c04b0079 0x1960b688d90102) (w 0x99412185cd1605 0x5ec12e842680cf 0x3cc07187470f52 0x2e8412187a113d6)) (q (w 0x1bc437786e106e2 0x1ae13383f30d46 0x7e106801f12c9 0x90c033846b0fc1) (w 0x156c09d85190346 0xb6c1d686da80cf 0x14642ad801f02da 0x10c025406d9356))) (q (q (w 0x12e126832c8087 0xba038c00f136d 0x12465e407b8e16 0x1ee007807a8093) (w 0x1f62ad828f02f5 0x13602680551129 0xba02ac01500e1 0x170c4d5402f801e)) (q (w 0x1c603d800f13aa 0x8409481251319 0x13400d8049004a 0x1c141dc4049912a) (w 0x12c408f802b036e 0x14c22e8683033a 0x21c0b582970016 0x229c002849d08fa))))))) (q (q (q (q (q (q (w 0x172c288803b00c2 0x842ab898d0122 0x17cc2aa80490036 0x14ec01786eb00aa) (w 0x225402689d500e2 0x1603d8015001e 0x117c21b84031699 0x18424e814507e6)) (q (w 0x172c288803b11b2 0x942c188b70b42 0x24400d80210a32 0x25744ea8071005e) (w 0x1ec002800f112a 0x840e28124800b 0x275403880550036 0x3c002898d12ba))) (q (q (w 0x6c010400580f6 0x2e03880050ab6 0x19405184d300c5 0x961f981df138e) (w 0x277c2fa823b0859 0x1ea43d584030282 0xae2ef8329084e 0x19c1a28ca11109)) (q (w 0x1bd4012802b0093 0x1bdc2cb86ef0b3a 0x7fc28c813b0bbe 0x17cc55789c707e6) (w 0x117c5168480804b 0x194051879d00ae 0xfcc0ef85191616 0xf041e780668057)))) (q (q (q (w 0x1bec4248426809b 0x134024865b0652 0x177c012802b00d6 0x7fc28c847f0276) (w 0x8401d851107e6 0x2574002800b0036 0xbc2f98aaf138e 0x1c400787ad00aa)) (q (w 0x2d417a8c4c8017 0x2c4378ba7035a 0xde445b86eb0076 0x2574038801b0042) (w 0x540078005005e 0x1ec00789d50e42 0x6f406880368017 0x109c3c4804a804b))) (q (q (w 0x9445b83d101be 0x201400c851302ee 0xfcc20187a90e82 0xbc2ef87ad03fe) (w 0x49443685f3155e 0x119409682650276 0x184c038800509fa 0x257402a800b131a)) (q (w 0x3c4ea8721001e 0x1034003400580f6 0x3c0cf400780b6 0xd4011400b80f6) (w 0x2442d140198086 0x2a643ed8acc8047 0x1684011898d0aae 0xf40208027116e))))) (q (q (q (q (w 0x2fc12c81f300ba 0x26dc02d8865007e 0x8428c81a3000e 0x5403d89d50036) (w 0x2754155841e8047 0x2254011853b00f6 0x96002800f00e2 0x1f6401f8a851871)) (q (w 0x155c0928acd0252 0x22dc2d08025131a 0x2254011805f006a 0x68c00389b700b6) (w 0x6c01080710a32 0x1ec002800f13aa 0x7cc00c4023802a 0x16c05f838700ba))) (q (q (w 0x6e41114025800e 0xe0c204814700ba 0x263402d81f300fe 0x844db8071024a) (w 0x3c00289d50036 0x47a013c01500f6 0x36402e81470772 0x94013803d0032)) (q (w 0x236409a8007006a 0x1402d89d50062 0x1ec0388023001e 0xeb42d08b32804b) (w 0x236409a8025116e 0x68c557805b0062 0x84011855b02da 0x1400789d50036)))) (q (q (q (w 0x9603d80710be6 0x10b4236809b19c9 0x9bc0d281750a8a 0x2abc4ba89c7026a) (w 0x279c2ad85190be6 0x1d4c0e781cb0fb2 0x22dc2d080510fc6 0x9e0b683ad0346)) (q (w 0x236451581291665 0x2abc000847f004e 0x5b41d680170ab6 0x22dc0d185a107a2) (w 0x9400180590032 0x6c010805b000e 0x17cc002800f13aa 0x5e03d802300e2))) (q (q (w 0x184c232843d0089 0x1f7c3e38017131a 0x6445b80510fb2 0x156c012800300b2) (w 0x6c01080710046 0x26dc4ea85df000e 0xd9402d800f12ea 0xe00a807b000a)) (q (w 0x16f400484d50849 0x1600a81890cf6 0xa5c30180911995 0x19ec2de8009114e) (w 0xc4ea89c10312 0x1c429d801b12ca 0x1ec00a800f112a 0x32d42ec81d8800f)))))) (q (q (q (q (q (w 0xa402b869f02fa 0xd7417a86070e0e 0xa5c04081b9035a 0x16b44538ac30d1e) (w 0x172c2de8009000a 0x156c45b81890cf6 0x2594003816d06f2 0x1c429d801b021e)) (q (w 0x3c4ea895d1382 0x1603d80150006 0x3c4ea80731381 0x4c03d8003000a) (w 0x6c00980208007 0x1e03d8010800b 0x2600182890279 0x460ee83330069))) (q (q (w 0x324433d862d00ed 0x4d403640178a22 0x6600d800509ca 0x116c4328249017d) (w 0x107c28589010b66 0x172c23f800f008e 0x1e2010c0150036 0x27ac03a865b0462)) (q (w 0x25c21387a90f5e 0xc2d083d10656 0x13c00e4023800a 0x137426b830f018e) (w 0x23427884b7083e 0x7ec01180330436 0x236416d83f3028a 0x271c50985cb001a)))) (q (q (q (w 0x14644b2801f136e 0x1444666895d09ca 0x1400d800f131a 0x8c4172401d802a) (w 0x2404e865b079e 0x7f43d18733021a 0x335c0958b09177a 0x236404087410fde)) (q (w 0x172c6398cf70982 0xde42ad85ad083e 0x271c00e88950276 0x7c27289b712ea) (w 0xc666800f12ba 0x2600a801b000a 0x277c44286a704ed 0x1fbc3f387a3145a))) (q (q (w 0x172c46c81450f86 0x155c28c800f136e 0x2400a8003000a 0x7c272895d199a) (w 0x14003800f0016 0x286c21340098036 0x1a5406e831d0a66 0xfa43828c27086e)) (q (w 0xe14115825b0cd2 0x219401c803f017e 0xf442d0841f0556 0x284c023800d05b6) (w 0x42728519003e 0x2c4c680170a22 0x140038009001e 0x32a2006c01b0006))))) (q (q (q (w 0xcc10c80a90022 0x16cc02b806901ba 0x4d420f807d0dce 0x400785cb11b2) (w 0x6c2728017155e 0x1c82008c0050006 0x3444a80110032 0x3c004800b131a)) (q (w 0x324c213400d800e 0x1ecc0c5802d063a 0x107c4e087e30cf6 0xf442d0829f159a) (w 0x7c4db802105b6 0x155c0008519001e 0x6c001800509ca 0x14dc0734011802a))) (q (q (w 0x131c51687c702ce 0x1fd43c687430e8a 0x1bc2e588d9026a 0x18842ab8011112a) (w 0x4006847f087a 0x2c272801f0012 0x3c4e389b712ea 0xc00d8015000e)) (w 0x13000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h32 h64 h111 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z785 32),Z1570,Z2639⟩,⟨⟨Z178,Z3924,Z178,Z178⟩,Z988,Z1822,(R u120 Z2840 120)⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,(R u21 Z1141 21),(R u112 Z2046 112),(R u64 Z3213 64)⟩,⟨⟨Z595,Z4103,Z595,Z595⟩,(R Z1388 u89 89),(R u112 Z2266 112),Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),(R u64 (R u32 Z1621 32) 64),Z2663⟩,⟨⟨(R Z272 u5 5),Z3943,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1024,(R u37 Z1875 37),(R u57 Z2923 57)⟩,⟨⟨Z505,Z4024,Z505,Z505⟩,Z1188,(R u57 Z2080 57),Z3328⟩,⟨⟨Z617,Z4123,Z617,Z617⟩,(R Z1443 u96 96),Z2348,Z3578⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z906,Z1728,(R u120 Z2690 120)⟩,⟨⟨Z378,Z3963,Z378,Z378⟩,(R u85 Z1060 85),Z1905,(R u57 Z3000 57)⟩,⟨⟨Z528,Z4044,Z528,Z528⟩,(R u57 Z1242 57),(R Z2192 u47 47),Z3432⟩,⟨⟨Z678,Z4151,Z678,Z678⟩,(R u32 Z1504 32),(R u112 (R u111 Z2413 111) 112),Z3651⟩⟩,⟨⟨⟨Z151,Z3901,Z151,Z151⟩,Z945,Z1770,(R u120 Z2791 120)⟩,⟨⟨Z462,Z3982,Z462,Z462⟩,(R u21 Z1083 21),Z1957,(R u57 Z3112 57)⟩,⟨⟨Z558,Z4064,Z558,Z558⟩,(R u122 Z1334 122),Z2233,Z3500⟩,⟨Z736,Z1545,Z2511,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,Z1592,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z183,Z3929,Z183,Z183⟩,Z995,Z1843,Z2858⟩,⟨⟨Z489,Z4011,Z489,Z489⟩,Z1154,Z2050,(R u64 Z3265 64)⟩,⟨⟨Z600,Z4108,Z600,Z600⟩,(R (R Z1393 u89 89) u123 123),Z2273,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z862 65) 85),Z1659,Z2677⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,Z1036,(R u37 Z1885 37),(R u57 Z2928 57)⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R u32 Z1196 32),Z2132,Z3341⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,(R u21 Z1452 21),(R u112 Z2359 112),Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,Z922,Z1735,Z2697⟩,⟨⟨Z403,Z3968,Z403,Z403⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u57 Z3010 57)⟩,⟨⟨Z533,Z4049,Z533,Z533⟩,Z1256,(R Z2196 u47 47),Z3439⟩,⟨⟨Z690,Z4157,Z690,Z690⟩,(R u32 Z1512 32),(R u112 (R u111 Z2417 111) 112),Z3658⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,Z957,Z1775,(R u120 Z2795 120)⟩,⟨⟨Z469,Z3986,Z469,Z469⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z3129⟩,⟨⟨Z563,Z4082,Z563,Z563⟩,Z1355,Z2243,Z3508⟩,⟨(R Z749 u47 47),Z1553,(R Z2562 u58 58),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u112 Z810 112),Z1599,Z2649⟩,⟨⟨Z187,Z3934,Z187,Z187⟩,(R Z1013 u28 28),Z1863,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z496,Z4015,Z496,Z496⟩,(R u85 Z1159 85),(R u120 (R u112 Z2054 112) 120),Z3317⟩,⟨⟨Z606,Z4113,Z606,Z606⟩,Z1428,(R Z2299 u47 47),Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,Z896,(R u37 (R u1 Z1678 1) 37),Z2681⟩,⟨⟨Z308,Z3953,Z308,Z308⟩,Z1040,(R u101 Z1891 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z517,Z4034,Z517,Z517⟩,(R u120 Z1215 120),(R Z2141 u58 58),Z3353⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,(R u21 Z1467 21),(R u112 Z2369 112),Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,Z1753,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3973,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R u57 Z3014 57)⟩,⟨⟨Z543,Z4054,Z543,Z543⟩,(R (R Z1310 u28 28) u58 58),(R u111 Z2214 111),Z3456⟩,⟨⟨Z711,Z4161,Z711,Z711⟩,(R u32 Z1516 32),(R u111 Z2428 111),Z3666⟩⟩,⟨⟨⟨Z163,Z3916,Z163,Z163⟩,Z969,Z1797,Z2823⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,(R u85 Z1109 85),(R u111 (R u101 Z1995 101) 111),(R u64 Z3162 64)⟩,⟨⟨Z580,Z4088,Z580,Z580⟩,(R Z1364 u28 28),(R u112 Z2256 112),Z3514⟩,⟨(R u111 Z763 111),(R u32 Z1558 32),(R Z2590 u113 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u112 Z818 112),(R Z1604 u96 96),Z2656⟩,⟨⟨Z261,Z3939,Z261,Z261⟩,Z1018,Z1868,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z500,Z4020,Z500,Z500⟩,(R u85 Z1170 85),(R u57 Z2067 57),Z3322⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,Z1435,Z2336,Z3570⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,Z901,Z1723,(R u120 Z2685 120)⟩,⟨⟨Z335,Z3959,Z335,Z335⟩,(R u21 Z1048 21),(R u101 Z1896 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z521,Z4039,Z521,Z521⟩,(R u120 Z1224 120),(R Z2165 u105 105),Z3412⟩,⟨⟨(R Z668 u69 69),Z4146,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3635⟩⟩,⟨⟨⟨Z147,Z3896,Z147,Z147⟩,Z936,Z1760,Z2770⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u122 Z3093 122)⟩,⟨⟨Z548,Z4059,Z548,Z548⟩,(R (R Z1314 u28 28) u58 58),Z2226,Z3467⟩,⟨Z721,Z1532,(R u112 (R u111 Z2468 111) 112),Z3707⟩⟩,⟨⟨⟨Z174,Z3920,Z174,Z174⟩,Z980,Z1813,(R Z2830 u56 56)⟩,⟨⟨Z477,Z3998,Z477,Z477⟩,(R u21 Z1130 21),(R (R Z2035 u48 48) u56 56),Z3178⟩,⟨⟨(R Z589 u28 28),Z4099,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1372,(R u112 Z2260 112),Z3524⟩,⟨Z779,(R u32 Z1562 32),Z2616,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z789 32),Z1571,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z180,Z3926,Z180,Z180⟩,Z989,Z1839,(R u120 Z2841 120)⟩,⟨⟨Z484,Z4006,Z484,Z484⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R Z3237 u47 47)⟩,⟨⟨Z596,Z4104,Z596,Z596⟩,(R (R Z1389 u89 89) u123 123),(R u112 Z2267 112),Z3539⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z842 1) 21),(R u64 (R u32 Z1622 32) 64),Z2667⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1025,(R u37 Z1876 37),(R u57 Z2925 57)⟩,⟨⟨Z506,Z4026,Z506,Z506⟩,(R u32 Z1190 32),(R u57 Z2083 57),Z3331⟩,⟨⟨Z618,Z4125,Z618,Z618⟩,(R Z1446 u96 96),(R Z2353 u48 48),Z3579⟩⟩,⟨⟨⟨Z113,Z3871,Z113,Z113⟩,Z908,Z1729,(R u120 Z2691 120)⟩,⟨⟨Z396,Z3964,Z396,Z396⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R u57 Z3001 57)⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,(R u57 Z1245 57),(R Z2193 u47 47),Z3433⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,Z1507,(R u112 (R u111 Z2414 111) 112),Z3652⟩⟩,⟨⟨⟨Z152,Z3904,Z152,Z152⟩,Z946,Z1771,(R u120 Z2792 120)⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,(R u21 Z1085 21),Z1958,(R u57 Z3117 57)⟩,⟨⟨Z560,Z4079,Z560,Z560⟩,(R Z1335 u89 89),Z2237,Z3501⟩,⟨Z741,Z1546,Z2541,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,Z1596,(R Z2645 u123 123)⟩,⟨⟨Z184,Z3930,Z184,Z184⟩,Z1001,Z1844,(R u120 Z2886 120)⟩,⟨⟨Z491,Z4012,Z491,Z491⟩,(R u85 Z1156 85),(R u120 (R u112 Z2051 112) 120),(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z602,Z4109,Z602,Z602⟩,Z1422,Z2276,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u120 Z2678 120)⟩,⟨⟨Z291,Z3949,Z291,Z291⟩,Z1037,(R u37 (R Z1888 u5 5) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,(R u32 Z1199 32),Z2135,Z3345⟩,⟨⟨(R Z644 u5 5),Z4130,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1456 21),(R u112 Z2366 112),Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,Z1749,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z404,Z3969,Z404,Z404⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u57 Z3011 57)⟩,⟨⟨Z539,Z4051,Z539,Z539⟩,Z1288,(R u111 Z2201 111),Z3445⟩,⟨⟨Z694,Z4158,Z694,Z694⟩,(R u32 Z1513 32),(R u112 (R u111 Z2418 111) 112),Z3661⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,Z959,Z1782,Z2799⟩,⟨⟨Z470,Z3991,Z470,Z470⟩,(R u85 Z1106 85),(R u37 Z1971 37),Z3158⟩,⟨⟨Z564,Z4083,Z564,Z564⟩,Z1358,(R u112 Z2250 112),Z3509⟩,⟨(R u111 Z754 111),(R u32 Z1554 32),(R Z2563 u58 58),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u112 Z812 112),(R Z1600 u96 96),Z2650⟩,⟨⟨Z190,Z3935,Z190,Z190⟩,(R Z1014 u28 28),Z1865,(R u120 Z2908 120)⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,(R u85 Z1166 85),(R u112 Z2055 112),Z3318⟩,⟨⟨Z607,Z4114,Z607,Z607⟩,Z1429,(R u111 (R u101 Z2304 101) 111),Z3566⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,Z897,(R u101 (R u65 Z1692 65) 101),Z2682⟩,⟨⟨Z320,Z3954,Z320,Z320⟩,Z1041,(R u101 Z1892 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z518,Z4036,Z518,Z518⟩,(R u120 Z1218 120),(R Z2142 u58 58),Z3375⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,(R u85 Z1475 85),(R u112 Z2370 112),Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,Z930,Z1754,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z420 1),Z3974,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u57 Z3015 57)⟩,⟨⟨Z544,Z4055,Z544,Z544⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2220 u105 105) u123 123),Z3458⟩,⟨⟨Z718,Z4165,Z718,Z718⟩,Z1518,(R u111 Z2434 111),Z3668⟩⟩,⟨⟨⟨Z164,Z3917,Z164,Z164⟩,Z970,Z1799,Z2825⟩,⟨⟨Z474,Z3995,Z474,Z474⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z3166⟩,⟨⟨(R Z586 u28 28),Z4090,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1365 u28 28),Z2257,Z3515⟩,⟨Z764,(R u32 Z1559 32),Z2594,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u112 Z821 112),(R u32 Z1609 32),Z2657⟩,⟨⟨Z262,Z3940,Z262,Z262⟩,Z1020,Z1869,(R u57 Z2920 57)⟩,⟨⟨Z501,Z4021,Z501,Z501⟩,(R u85 Z1171 85),(R u57 Z2070 57),Z3323⟩,⟨⟨Z614,Z4119,Z614,Z614⟩,Z1436,Z2339,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,Z902,Z1724,(R u120 Z2686 120)⟩,⟨⟨(R Z352 u69 69),Z3960,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,(R u120 Z1227 120),Z2170,Z3417⟩,⟨⟨(R Z670 u69 69),Z4147,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1500,(R u112 (R u111 Z2409 111) 112),Z3639⟩⟩,⟨⟨⟨Z148,Z3897,Z148,Z148⟩,Z941,Z1762,Z2771⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3979,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u122 Z3094 122)⟩,⟨⟨Z550,Z4060,Z550,Z550⟩,Z1331,Z2227,Z3488⟩,⟨Z722,Z1533,(R u112 (R u111 Z2470 111) 112),Z3708⟩⟩,⟨⟨⟨Z175,Z3921,Z175,Z175⟩,Z982,Z1814,(R u120 Z2837 120)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,(R u21 Z1131 21),(R u112 Z2042 112),(R Z3183 u58 58)⟩,⟨⟨(R Z590 u28 28),Z4100,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1373,(R u112 Z2261 112),Z3525⟩,⟨(R u32 Z780 32),(R u32 Z1563 32),Z2618,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z791 32),Z1572,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z181,Z3927,Z181,Z181⟩,Z990,Z1841,Z2849⟩,⟨⟨Z486,Z4007,Z486,Z486⟩,(R u21 Z1143 21),(R u112 Z2048 112),(R u111 Z3257 111)⟩,⟨⟨Z597,Z4106,Z597,Z597⟩,(R (R Z1390 u89 89) u123 123),(R u112 Z2268 112),Z3543⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z847 1) 21),(R u64 (R u32 Z1626 32) 64),(R u120 Z2674 120)⟩,⟨⟨Z285,Z3945,Z285,Z285⟩,Z1026,(R u37 Z1879 37),(R u57 Z2926 57)⟩,⟨⟨Z507,Z4027,Z507,Z507⟩,(R u32 Z1193 32),Z2117,Z3337⟩,⟨⟨Z619,Z4126,Z619,Z619⟩,Z1447,(R u112 Z2356 112),Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3872,(R u65 Z115 65),(R u65 Z115 65)⟩,Z920,Z1732,(R u120 Z2692 120)⟩,⟨⟨Z400,Z3965,Z400,Z400⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u57 Z3002 57)⟩,⟨⟨Z531,Z4047,Z531,Z531⟩,(R u57 Z1248 57),Z2194,Z3436⟩,⟨⟨Z684,Z4153,Z684,Z684⟩,Z1510,(R u112 (R u111 Z2415 111) 112),Z3653⟩⟩,⟨⟨⟨Z155,Z3905,Z155,Z155⟩,Z954,Z1773,(R u120 Z2793 120)⟩,⟨⟨Z465,Z3984,Z465,Z465⟩,Z1102,(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨⟨Z561,Z4080,Z561,Z561⟩,Z1341,Z2238,Z3505⟩,⟨(R Z747 u47 47),(R Z1547 u96 96),Z2551,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u112 Z807 112),Z1597,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z185,Z3932,Z185,Z185⟩,(R Z1010 u28 28),Z1848,(R u120 Z2889 120)⟩,⟨⟨Z492,Z4013,Z492,Z492⟩,(R u85 Z1157 85),(R u112 Z2052 112),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z603,Z4111,Z603,Z603⟩,Z1423,(R u37 Z2284 37),Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u37 (R u1 Z1672 1) 37),(R u120 Z2679 120)⟩,⟨⟨Z293,Z3950,Z293,Z293⟩,Z1038,(R u101 Z1889 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z515,Z4032,Z515,Z515⟩,(R Z1205 u56 56),(R Z2138 u58 58),Z3351⟩,⟨⟨Z645,Z4131,Z645,Z645⟩,(R u21 Z1458 21),(R u112 Z2367 112),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,Z1750,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z405,Z3970,Z405,Z405⟩,(R u85 Z1068 85),(R u37 Z1912 37),(R u57 Z3012 57)⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,Z1294,(R u111 Z2203 111),Z3451⟩,⟨⟨Z695,Z4159,Z695,Z695⟩,(R u32 Z1514 32),(R u111 Z2424 111),Z3663⟩⟩,⟨⟨⟨Z160,Z3913,Z160,Z160⟩,Z962,Z1785,Z2804⟩,⟨⟨Z471,Z3992,Z471,Z471⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u64 Z3160 64)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,(R Z1362 u28 28),(R u112 Z2254 112),Z3510⟩,⟨(R u111 Z757 111),(R u32 Z1556 32),(R Z2565 u58 58),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z814,(R Z1602 u96 96),Z2651⟩,⟨⟨Z191,Z3937,Z191,Z191⟩,(R Z1015 u28 28),Z1866,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z498,Z4017,Z498,Z498⟩,(R u85 Z1167 85),(R u120 Z2056 120),Z3319⟩,⟨⟨Z608,Z4116,Z608,Z608⟩,Z1430,Z2329,Z3568⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,Z898,(R u101 (R u65 Z1698 65) 101),Z2683⟩,⟨⟨Z331,Z3955,Z331,Z331⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,Z1220,(R Z2143 u58 58),Z3399⟩,⟨⟨Z654,Z4143,Z654,Z654⟩,(R u85 Z1481 85),(R u112 Z2371 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,Z932,Z1756,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z429,Z3975,Z429,Z429⟩,Z1076,(R u101 Z1934 101),Z3052⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R (R Z1312 u28 28) u58 58),Z2223,Z3463⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,Z1519,(R u112 (R u111 Z2465 111) 112),Z3670⟩⟩,⟨⟨⟨Z165,Z3918,Z165,Z165⟩,Z971,Z1800,(R Z2827 u56 56)⟩,⟨⟨Z475,Z3996,Z475,Z475⟩,(R u85 Z1112 85),(R u111 (R u101 Z1999 101) 111),(R u64 Z3172 64)⟩,⟨⟨Z587,Z4097,Z587,Z587⟩,(R Z1366 u28 28),Z2258,Z3517⟩,⟨Z777,(R u32 Z1560 32),Z2604,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z824 u96 96),(R u64 (R u32 Z1610 32) 64),Z2661⟩,⟨⟨(R Z269 u5 5),Z3941,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1021,Z1870,(R u57 Z2921 57)⟩,⟨⟨Z502,Z4022,Z502,Z502⟩,Z1182,(R u57 Z2074 57),Z3325⟩,⟨⟨Z615,Z4121,Z615,Z615⟩,Z1440,Z2346,Z3574⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,Z903,Z1726,Z2687⟩,⟨⟨Z365,Z3961,Z365,Z365⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z524,Z4042,Z524,Z524⟩,(R Z1229 u96 96),Z2179,Z3424⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,(R u32 Z1501 32),(R u112 (R u111 Z2411 111) 112),Z3641⟩⟩,⟨⟨⟨Z149,Z3899,Z149,Z149⟩,Z943,Z1763,(R Z2777 u56 56)⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,(R u122 Z1332 122),Z2231,Z3491⟩,⟨Z723,Z1536,(R (R u112 Z2487 112) u128 128),Z3710⟩⟩,⟨⟨⟨Z176,Z3922,Z176,Z176⟩,Z983,Z1817,(R u120 Z2838 120)⟩,⟨⟨Z479,Z4002,Z479,Z479⟩,(R u21 Z1133 21),(R u120 Z2043 120),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z591 u28 28),Z4101,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1375,(R u112 Z2262 112),Z3528⟩,⟨Z782,Z1565,Z2619,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z794 32),Z1591,(R Z2643 u113 113)⟩,⟨⟨Z182,Z3928,Z182,Z182⟩,Z992,Z1842,Z2850⟩,⟨⟨Z488,Z4008,Z488,Z488⟩,(R u21 Z1144 21),(R u120 Z2049 120),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,(R (R Z1391 u89 89) u123 123),Z2269,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z849 1) 21),(R u32 (R Z1627 u28 28) 32),Z2675⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,Z1032,(R u37 Z1880 37),(R u57 Z2927 57)⟩,⟨⟨Z510,Z4028,Z510,Z510⟩,Z1194,Z2128,Z3339⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,(R u21 Z1449 21),(R u112 Z2358 112),Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1734,Z2693⟩,⟨⟨Z401,Z3967,Z401,Z401⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u57 Z3003 57)⟩,⟨⟨Z532,Z4048,Z532,Z532⟩,(R u57 Z1251 57),(R Z2195 u47 47),Z3437⟩,⟨⟨Z689,Z4156,Z689,Z689⟩,(R u32 Z1511 32),(R u112 (R u111 Z2416 111) 112),Z3656⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,Z956,Z1774,(R u120 Z2794 120)⟩,⟨⟨Z466,Z3985,Z466,Z466⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u57 Z3124 57)⟩,⟨⟨Z562,Z4081,Z562,Z562⟩,Z1353,Z2239,Z3506⟩,⟨(R Z748 u47 47),(R Z1548 u96 96),Z2557,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,Z808,Z1598,Z2647⟩,⟨⟨Z186,Z3933,Z186,Z186⟩,(R Z1011 u28 28),Z1854,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z495,Z4014,Z495,Z495⟩,(R u85 Z1158 85),(R u120 Z2053 120),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,Z1424,(R u37 Z2296 37),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120)⟩,⟨⟨Z305,Z3951,Z305,Z305⟩,Z1039,(R u101 Z1890 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z516,Z4033,Z516,Z516⟩,Z1214,(R Z2140 u58 58),Z3352⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,(R u21 Z1462 21),(R u112 Z2368 112),Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,Z925,Z1751,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3971,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u57 Z3013 57)⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,Z1296,Z2205,Z3454⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,(R u32 Z1515 32),(R u111 Z2427 111),Z3665⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z967,Z1788,Z2806⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,(R u85 Z1108 85),(R u111 (R u101 Z1986 101) 111),(R u64 Z3161 64)⟩,⟨⟨Z570,Z4087,Z570,Z570⟩,(R Z1363 u28 28),(R u112 Z2255 112),Z3512⟩,⟨Z761,(R u32 Z1557 32),(R Z2567 u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨Z35,Z3791,Z35,Z35⟩,(R u112 Z816 112),(R Z1603 u96 96),Z2655⟩,⟨⟨Z258,Z3938,Z258,Z258⟩,Z1016,Z1867,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z499,Z4018,Z499,Z499⟩,(R u85 Z1168 85),(R u120 (R u112 Z2057 112) 120),Z3321⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,Z1434,Z2335,Z3569⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,Z899,Z1712,(R u120 Z2684 120)⟩,⟨⟨Z334,Z3958,Z334,Z334⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z520,Z4038,Z520,Z520⟩,(R u120 Z1221 120),Z2161,Z3401⟩,⟨⟨(R Z666 u69 69),Z4145,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),Z2375,Z3632⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z934,Z1759,Z2753⟩,⟨⟨(R u65 Z434 65),Z3976,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,(R Z1313 u58 58),Z2225,Z3465⟩,⟨⟨Z720,Z4167,Z720,Z720⟩,Z1525,(R u112 (R u111 Z2466 111) 112),Z3689⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,Z972,Z1801,(R Z2829 u56 56)⟩,⟨⟨Z476,Z3997,Z476,Z476⟩,Z1129,Z2011,(R u64 Z3174 64)⟩,⟨⟨(R Z588 u28 28),Z4098,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1367,Z2259,Z3521⟩,⟨Z778,(R u32 Z1561 32),Z2615,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,Z830,(R u64 (R u32 Z1615 32) 64),Z2662⟩,⟨⟨(R Z270 u5 5),Z3942,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1022,(R u37 Z1873 37),(R u57 Z2922 57)⟩,⟨⟨Z503,Z4023,Z503,Z503⟩,(R u32 Z1187 32),(R u57 Z2076 57),Z3327⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R Z1441 u96 96),Z2347,Z3577⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z904,Z1727,Z2689⟩,⟨⟨Z377,Z3962,Z377,Z377⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R u57 Z1239 57),(R Z2191 u47 47),Z3427⟩,⟨⟨Z677,Z4149,Z677,Z677⟩,(R u32 Z1503 32),(R u112 (R u111 Z2412 111) 112),Z3645⟩⟩,⟨⟨⟨Z150,Z3900,Z150,Z150⟩,Z944,Z1765,(R u120 Z2790 120)⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,(R u122 Z1333 122),Z2232,Z3495⟩,⟨Z724,Z1543,(R u57 Z2490 57),Z3712⟩⟩,⟨⟨⟨Z177,Z3923,Z177,Z177⟩,Z985,Z1818,(R u120 Z2839 120)⟩,⟨⟨Z480,Z4003,Z480,Z480⟩,(R u21 Z1140 21),(R u120 (R u112 Z2045 112) 120),Z3211⟩,⟨⟨Z592,Z4102,Z592,Z592⟩,Z1384,Z2263,Z3531⟩,⟨(R u32 Z783 32),Z1566,Z2630,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
