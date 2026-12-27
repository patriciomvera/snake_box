import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 57349) (lf 57349)) (node (lf 18143888220177) (lf 17047249022) (lf 18143888220177) (lf 18143888220177)) (lf 8412670172895966150788) (lf 123710025212121)) (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 14027432133) (lf 876643)) (node (node (lf 117108525670547) (lf 139648178307096) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 103367511405016791359471638) (lf 7986798647)) (node (node (lf 118757524668552) (lf 1925288) (lf 118757524668552) (lf 118757524668552)) (lf 35738356211759) (lf 122060556427418) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3490121) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 15772319828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 127007083520135) (lf 59930162274341)) (node (node (lf 112710479126669) (lf 3277179) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 7449862223) (lf 1067481769849749676)) (node (node (lf 17044108140551) (lf 15771861020) (lf 17044108140551) (lf 17044108140551)) (lf 35737953558553) (lf 53332287348809) (lf 68727732019261)) (node (node (lf 981871590655615122) (lf 136351522422836) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691307167) (lf 139103322218715) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3408215) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 136354475212896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 82209907429028706310520840) (lf 9664225296) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8781505959783715618958) (lf 6510223433) (lf 892977)) (node (node (lf 100615985504407) (lf 10604077086) (lf 100615985504407) (lf 100615985504407)) (lf 12685107355) (lf 123709622509781) (lf 8523849849)) (node (node (lf 121508719730837) (lf 139650191573046) (lf 121508719730837) (lf 121508719730837)) (lf 106115691421873) (lf 69825498701911) (lf 3227941))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044931881915957412) (lf 16912449643) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1794253) (lf 8121032777)) (node (node (lf 29139004465171) (lf 11275534360) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 48933972369477) (lf 2040021)) (node (node (lf 31338296188937) (lf 1925155) (lf 31338296188937) (lf 31338296188937)) (lf 106115557187765) (lf 136904298930377) (lf 991329)) (node (node (lf 105014031999119) (lf 14227767363) (lf 105014031999119) (lf 105014031999119)) (lf 55530505183301) (lf 140202833862863) (lf 3277107)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 125357748158536) (lf 53330676293661) (lf 53330676293661)) (lf 56630687899719) (lf 1013431976714764496)) (node (node (lf 110512261177481) (lf 3391859) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 14832738501) (lf 1941613)) (node (node (lf 99516071190661) (lf 98966515908636) (lf 99516071190661) (lf 99516071190661)) (lf 93696104703966975552176150) (lf 119311441649815) (lf 13872496543862660726840)) (node (node (lf 50029859676187) (lf 100067638165556) (lf 50029859676187) (lf 50029859676187)) (lf 34638576148511) (lf 51133398294557) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (lf 7896134315035445444742) (lf 13134568224772871192612)) (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 16040730831) (lf 7449927759)) (node (node (lf 47830433718279) (lf 10603487262) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023605) (lf 48934106505241) (lf 68726792364093)) (node (node (lf 51129237069845) (lf 12214362166) (lf 51129237069845) (lf 51129237069845)) (lf 140200551866527) (lf 123709890928845) (lf 3326235))) (node (node (node (lf 4765048839) (lf 3539287) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 15301697636) (lf 127005338443943) (lf 127005338443943)) (lf 128106595147913) (lf 127558852591782)) (node (node (lf 936845489248256136) (lf 117657408552976) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751783081) (lf 123709085556937) (lf 974947)) (node (node (lf 118209782161559) (lf 139648580960286) (lf 118209782161559) (lf 118209782161559)) (lf 33539064504349) (lf 123709622509769) (lf 1040505)) (node (node (lf 990895282651873420) (lf 116561118134336) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115624304816) (lf 69825364451415) (lf 3162407))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044931881915941000) (lf 138555109113976) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1925327) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 12544200349672429731860) (lf 2072757)) (node (node (lf 84628054252196339615170568) (lf 12080971828) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115557138605) (lf 9150593986187843240136) (lf 3162371)) (node (node (lf 999903581552459918) (lf 15033172035) (lf 999903581552459918) (lf 999903581552459918)) (lf 55531042086981) (lf 122610245099679) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 136352864600136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 56630151012359) (lf 123709958062288)) (node (node (lf 15944059559941) (lf 3375481) (lf 15944059559941) (lf 15944059559941)) (lf 12685025453) (lf 15906480269) (lf 8389501005)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 104465886920854) (lf 122060287959190) (lf 8389615707)) (node (node (lf 87421711769747) (lf 109963242962996) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672799) (lf 68725987057693) (lf 3358995))) (node (node (node (lf 11074117765) (lf 3440973) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 15772336214) (lf 99517413499013) (lf 99517413499013)) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 16040845519) (lf 140203773452463)) (node (node (lf 30238650327047) (lf 105563719991326) (lf 30238650327047) (lf 30238650327047)) (lf 4228358203) (lf 53332287332377) (lf 2089087)) (node (node (lf 85837127663781805736280084) (lf 117659958689846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7084410014100092207262) (lf 123709890863261) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3342685) (lf 13355786375) (lf 13355786375)) (node (lf 819750800968704134) (lf 139653278580836) (lf 819750800968704134) (lf 819750800968704134)) (lf 8560262142083443769480) (lf 66527500755045)) (node (node (lf 82814444134824463330082835) (lf 9664552976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 1008921229322191048) (lf 1007699)) (node (node (lf 118208171532423) (lf 12885426211) (lf 118208171532423) (lf 118208171532423)) (lf 35738221977629) (lf 119311441666201) (lf 1040449)) (node (node (lf 34636831121435) (lf 126456722931776) (lf 34636831121435) (lf 34636831121435)) (lf 565315) (lf 69825364418591) (lf 3195179))) (node (node (node (lf 92918464454791) (lf 3408231) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 1679437) (lf 128108474212521)) (node (node (lf 29139004465157) (lf 117657945423896) (lf 29139004465157) (lf 29139004465157)) (lf 11363464596172608782372) (lf 121510330671253) (lf 8523817079)) (node (node (lf 119307280507029) (lf 1597608) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472877) (lf 1794139) (lf 3252619)) (node (node (lf 35736342749213) (lf 15435874371) (lf 35736342749213) (lf 35736342749213)) (lf 117111747322053) (lf 140202699514015) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 811043) (lf 123159530176596) (lf 811043) (lf 811043)) (lf 118211393167559) (lf 1876069)) (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 6376005711) (lf 139104127590573)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 53332287348821) (lf 2072701)) (node (node (lf 120409073885339) (lf 125356405981236) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117051) (lf 68725718491165) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682631049348) (lf 125359358771296) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 99135754527523827993837576) (lf 108203214782563847118569510)) (node (node (lf 113810124955783) (lf 11275468816) (lf 113810124955783) (lf 113810124955783)) (lf 16040452263) (lf 5436465225) (lf 7449976913)) (node (node (lf 87421443301523) (lf 117658348077086) (lf 87421443301523) (lf 87421443301523)) (lf 4228341787) (lf 66526963769417) (lf 17114710206)) (node (node (lf 121506572230805) (lf 12214689846) (lf 121506572230805) (lf 121506572230805)) (lf 4362592317) (lf 9298167940976811344076) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 138553901154406) (lf 128104447402121) (lf 128104447402121)) (lf 745539) (lf 66527500755017)) (node (node (lf 1220629) (lf 139647641436176) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 5704933395) (lf 679987)) (node (node (lf 7896026202252887867526) (lf 14362001443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570810925) (lf 123709622493337) (lf 8389599297)) (node (node (lf 86441664369572614550798358) (lf 138551351017536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 123710025195679) (lf 3326251))) (node (node (node (lf 84122371432581) (lf 3539303) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 6241755205) (lf 1049465172316979368)) (node (node (lf 86321931657363) (lf 10201423896) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608667668) (lf 52232641372183) (lf 8523800679)) (node (node (lf 972861642219094152) (lf 15033761888) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905906333) (lf 6376087635) (lf 3350935)) (node (node (lf 53328528793625) (lf 16644595832) (lf 53328528793625) (lf 53328528793625)) (lf 125907571875973) (lf 6510338141) (lf 3522871))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (lf 1630279) (lf 123710025212113)) (node (node (lf 110512261111941) (lf 3506545) (lf 110512261111941) (lf 110512261111941)) (lf 4094042157) (lf 14832771277) (lf 1007723)) (node (node (lf 86321931657349) (lf 86871887822876) (lf 86321931657349) (lf 86321931657349)) (lf 93694038668630720082395158) (lf 103367511432038939215052822) (lf 7986667575)) (node (node (lf 1269787) (lf 16644374648) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 1810525) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3539273) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 136353669906516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 127008023109831) (lf 13134568226422340206660)) (node (node (lf 112711552868493) (lf 3342715) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 6375989263) (lf 1135037413930401964)) (node (node (lf 30238650343447) (lf 136349911810076) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 66526963769431) (lf 68727731888189)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117039) (lf 123709890977949) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 10847144907794593103878) (lf 138553498501216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 128107132035271) (lf 130857454854342)) (node (node (lf 792713258540826760) (lf 13087408144) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450033) (lf 5436416017) (lf 663601)) (node (node (lf 118208171548823) (lf 15771877406) (lf 118208171548823) (lf 118208171548823)) (lf 12819325083) (lf 119311441764553) (lf 1040509)) (node (node (lf 846763051944411276) (lf 12885450816) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115624304816) (lf 53332690001951) (lf 3260709))) (node (node (node (lf 40133852209159) (lf 3375461) (lf 40133852209159) (lf 40133852209159)) (node (lf 8560081976655523119240) (lf 16913358972) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1925325) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 51132995625029) (lf 2039989)) (node (node (lf 84626873552489231146975240) (lf 16643981347) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115557187741) (lf 123709622395033) (lf 991297)) (node (node (lf 855771350710796430) (lf 14228676692) (lf 855771350710796430) (lf 855771350710796430)) (lf 55531042054213) (lf 123710025097375) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 35736342700049) (lf 126457259802696) (lf 35736342700049) (lf 35736342700049)) (lf 47833655336967) (lf 1013431976714764496)) (node (node (lf 110512261243017) (lf 3424627) (lf 110512261243017) (lf 110512261243017)) (lf 7315234829) (lf 15906480325) (lf 8389501029)) (node (node (lf 117108257235077) (lf 100066027552796) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730989123407757334) (lf 122609976533143) (lf 16712016089)) (node (node (lf 10404369013426501156891) (lf 105565196386356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823216705591) (lf 53332555767885) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 125358687682646) (lf 99517145063557) (lf 99517145063557)) (lf 8486430125394151096454) (lf 13134568226422339960868)) (node (node (lf 17043571204103) (lf 3473789) (lf 17043571204103) (lf 17043571204103)) (lf 91277957943850287122137102) (lf 14027448463) (lf 7449927727)) (node (node (lf 47832447000599) (lf 11275583518) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 66526426882073) (lf 14020088513050138345532)) (node (node (lf 51131384569883) (lf 13087719478) (lf 51131384569883) (lf 51131384569883)) (lf 140200551833775) (lf 139103322218709) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3178845) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 15772450916) (lf 100616656707719) (lf 100616656707719)) (lf 128107132035209) (lf 130857387475110)) (node (node (lf 936845489248239752) (lf 123154966773776) (lf 936845489248239752) (lf 936845489248239752)) (lf 97318524493969) (lf 114912724066449) (lf 974931)) (node (node (lf 100615985488019) (lf 1376291) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860085) (lf 136904298930391) (lf 8523817057)) (node (node (lf 990895282651824268) (lf 117660629778496) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953567408) (lf 52232909938719) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (node (lf 483375) (lf 139654620758136) (lf 483375) (lf 483375)) (lf 1794243) (lf 128108608430249)) (node (node (lf 29138736029701) (lf 13087473688) (lf 29138736029701) (lf 29138736029701)) (lf 33538930286629) (lf 12544182333624451366932) (lf 1876181)) (node (node (lf 84628054252200188107210760) (lf 12215189558) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115557138589) (lf 8265118743802991411352) (lf 3187075)) (node (node (lf 999903581552427150) (lf 15033983072) (lf 999903581552427150) (lf 999903581552427150)) (lf 46734412128261) (lf 140202699612319) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (lf 56630687883271) (lf 123709823844560)) (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (lf 11879686285) (lf 8707854109071898083468) (lf 8389500973)) (node (node (lf 6641530511650192507012) (lf 109961632350236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12752183462) (lf 118761685827734) (lf 8389615675)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 96114251527134608856825886) (lf 68725718556749) (lf 3424531))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 136353804124246) (lf 125905692565637) (lf 125905692565637)) (lf 99135754527527676485877828) (lf 108203214782563847118798918)) (node (node (lf 113809185431687) (lf 3383707) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 14966972559) (lf 1076488969238724782)) (node (node (lf 47830836371463) (lf 10603749406) (lf 47830836371463) (lf 47830836371463)) (lf 4094124083) (lf 66526426865737) (lf 8523833439)) (node (node (lf 85837127663780156267462668) (lf 123157516910646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 9371806279240076607646) (lf 139103322218653) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583082487942) (lf 15435915366) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 10134659219) (lf 15771762704) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 941365585509941392) (lf 1007667)) (node (node (lf 118209782210711) (lf 1597475) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311925) (lf 136903762043033) (lf 8523620417)) (node (node (lf 52231030448159) (lf 12885778496) (lf 52231030448159) (lf 52231030448159)) (lf 581699) (lf 105785658228184424664121374) (lf 3244331))) (node (node (node (lf 92919001325703) (lf 3424615) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 5436448837) (lf 136904835670185)) (node (node (lf 46731190509573) (lf 123155503644696) (lf 46731190509573) (lf 46731190509573)) (lf 11363464596172608782356) (lf 990910679573102740) (lf 8121147495)) (node (node (lf 119307280507017) (lf 13423149128) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472861) (lf 6376104027) (lf 3260675)) (node (node (lf 53328528793629) (lf 1925187) (lf 53328528793629) (lf 53328528793629)) (lf 112713432342661) (lf 8265145767599913156766) (lf 3424567)))) (node (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 127007486189767) (lf 59930162520101)) (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 7449747535) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 125354795368476) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558581) (lf 48934106603593) (lf 8389615709)) (node (node (lf 120407194820755) (lf 126455917625396) (lf 120407194820755) (lf 120407194820755)) (lf 106115691372719) (lf 105181121531399715726917660) (lf 3408153))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 99135754527527676485877768) (lf 131407277777095)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 6510223439) (lf 909393)) (node (node (lf 100615582834835) (lf 123155906297886) (lf 100615582834835) (lf 100615582834835)) (lf 8254906427) (lf 53332287234073) (lf 17114579134)) (node (node (lf 103914386186381) (lf 15772074038) (lf 103914386186381) (lf 103914386186381)) (lf 35738221944865) (lf 9298154428528259072156) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 139653412798566) (lf 128104984289445) (lf 128104984289445)) (lf 12175328519692063703106) (lf 8121032805)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 6107619411) (lf 13651140118577370775602)) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570810909) (lf 136903762026697) (lf 1024097)) (node (node (lf 86441664369572614550765582) (lf 139650862661696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1630403) (lf 123710025162959) (lf 3440941))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 7315628109) (lf 1117020815994978472)) (node (node (lf 99516071190675) (lf 15771828248) (lf 99516071190675) (lf 99516071190675)) (lf 103366241058964) (lf 103367511432038939215151174) (lf 8523800663)) (node (node (lf 118757524684948) (lf 15302197348) (lf 118757524684948) (lf 118757524684948)) (lf 9298010295745849426076) (lf 14967087323) (lf 3391749)) (node (node (lf 35736342749201) (lf 16912449603) (lf 35736342749201) (lf 35736342749201)) (lf 117111747289221) (lf 53332690051105) (lf 3473723))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 47834058006599) (lf 123710025179345)) (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 15906513101) (lf 1941739)) (node (node (lf 99516339658901) (lf 10469269532) (lf 99516339658901) (lf 99516339658901)) (lf 93696104730989123407855654) (lf 103367511432038389123694614) (lf 2039929)) (node (node (lf 17044376608787) (lf 16912810108) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956087) (lf 53332555817045) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 138552693194836) (lf 99517413531813) (lf 99517413531813)) (lf 118211393151111) (lf 13134568226422340206628)) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 14027448519) (lf 1957999)) (node (node (lf 47830836387863) (lf 138548935098396) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 53332287348761) (lf 8389501021)) (node (node (lf 981886983952621714) (lf 139650057355316) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117023) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 2617434119) (lf 3473751) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 139653010145376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912455614601) (lf 130857454854310)) (node (node (lf 936828446616682632) (lf 109960827043856) (lf 936828446616682632) (lf 936828446616682632)) (lf 4362477615) (lf 123709085573321) (lf 13577299093589848621104)) (node (node (lf 100615582834823) (lf 136350046027806) (lf 100615582834823) (lf 100615582834823)) (lf 1548349) (lf 136903762043093) (lf 8523849825)) (node (node (lf 990878240020267148) (lf 13087801408) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115624304816) (lf 53332689936415) (lf 3309861))) (node (node (node (lf 13745036271621) (lf 3391845) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044928033423917192) (lf 17046683755) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695939) (lf 128108608659625)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (lf 92484965266054652776169490) (lf 12544200349672429731908) (lf 2072805)) (node (node (lf 84628054144109948558278664) (lf 16912449571) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472891) (lf 136904298930329) (lf 8120967233)) (node (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (lf 46734143692805) (lf 140202833862815) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 53328528744465) (lf 13422649416) (lf 53328528744465) (lf 53328528744465)) (lf 56629748359175) (lf 123709958095064)) (node (node (lf 7379382255801213173892) (lf 3539315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 13758931085) (lf 7315693645)) (node (node (lf 117110136316053) (lf 105563585773596) (lf 117110136316053) (lf 117110136316053)) (lf 93696104730988573316399126) (lf 122060287959238) (lf 16712007896)) (node (node (lf 10404369013426366930962) (lf 12080144436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307647519) (lf 68725987057749) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 126458199326806) (lf 125906229469349) (lf 125906229469349)) (lf 8486466157489704943750) (lf 1062977070777794724)) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (lf 11879702695) (lf 14966972615) (lf 8523735119)) (node (node (lf 47830836371475) (lf 98966650126366) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023577) (lf 53332287332425) (lf 16980484285)) (node (node (lf 51131384602653) (lf 109963377180726) (lf 51131384602653) (lf 51131384602653)) (lf 140200551833759) (lf 123709890928797) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3244381) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 136354743648356) (lf 127005875314855) (lf 127005875314855)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 1204243) (lf 125353990062096) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 123709085556881) (lf 974899)) (node (node (lf 118209782145171) (lf 12080021539) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 123709622509721) (lf 8523817025)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (lf 12953551024) (lf 69825364418639) (lf 3309863))) (node (node (node (lf 9739988966106397196292) (lf 3539301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 483363) (lf 139654889193596) (lf 483363) (lf 483363)) (lf 1925339) (lf 136904835899593)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 31339638464533) (lf 12544200348022960848916) (lf 1876149)) (node (node (lf 84628054252200188107194376) (lf 12886278208) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139101174472885) (lf 9150562459341049888920) (lf 3195139)) (node (node (lf 18144022470681) (lf 15301640259) (lf 18144022470681) (lf 18144022470681)) (lf 55531042021381) (lf 140202699579599) (lf 3522869)))) (node (node (node (node (lf 106662426886276) (lf 3227975) (lf 106662426886276) (lf 106662426886276)) (node (lf 319523) (lf 139651399532616) (lf 319523) (lf 319523)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 1695823) (lf 68726792429645)) (node (node (lf 7822230218758660702340) (lf 116558702215196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12752183446) (lf 122060220711062) (lf 8523833403)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405495) (lf 51132995575837) (lf 3490067))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 810742502202318980) (lf 138552827412566) (lf 810742502202318980) (lf 810742502202318980)) (lf 99135164195684672269221896) (lf 108203214782563847118798886)) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 16040714383) (lf 1144045712696787118)) (node (node (lf 47832447049751) (lf 109961766567966) (lf 47832447049751) (lf 47832447049751)) (lf 4094124059) (lf 48933972287513) (lf 115457101795695841518534718)) (node (node (lf 85837127663781805736230924) (lf 125356540198966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1581121) (lf 121510330736797) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 15772467302) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 647245) (lf 8121032807)) (node (node (lf 10403094675) (lf 136349106503696) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 5839167571) (lf 811091)) (node (node (lf 118209782145159) (lf 13422362659) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311901) (lf 123709622493385) (lf 1024121)) (node (node (lf 52228882915351) (lf 15772155968) (lf 52228882915351) (lf 52228882915351)) (lf 680003) (lf 123710025195735) (lf 3260715))) (node (node (node (lf 110511187370119) (lf 3457383) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 6241787981) (lf 1117020816129425608)) (node (node (lf 46732801187861) (lf 125354526933016) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 1761367) (lf 8121147479)) (node (node (lf 119307280490633) (lf 14228455508) (lf 119307280490633) (lf 119307280490633)) (lf 103915996946589) (lf 8255152219) (lf 3293443)) (node (node (lf 18144022437905) (lf 1925315) (lf 18144022437905) (lf 18144022437905)) (lf 125908377215173) (lf 9371950412022486253726) (lf 3473719)))) (node (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 127008023060679) (lf 55531981545509)) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (lf 12684992653) (lf 6375989319) (lf 1135037413930598604)) (node (node (lf 30238247673875) (lf 126454307012636) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 66526426882133) (lf 8389615677)) (node (node (lf 120409073901723) (lf 12080472116) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372703) (lf 105181121517887267174711324) (lf 3424537))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 15033262176) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485861384) (lf 131407277777063)) (node (node (lf 927837191354310790) (lf 100065222246416) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 5436448841) (lf 893033)) (node (node (lf 118207768879251) (lf 125354929586206) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124558541550665754) (lf 66526963769369) (lf 140203706269886)) (node (node (lf 121506572230797) (lf 136351656640566) (lf 121506572230797) (lf 121506572230797)) (lf 4362543153) (lf 1826911) (lf 3326241))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 16643981419) (lf 128104984289417) (lf 128104984289417)) (lf 1695949) (lf 7047258185)) (node (node (lf 29138736029715) (lf 86871619387416) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 5839151123) (lf 2072825)) (node (node (lf 1253401) (lf 15301640227) (lf 1253401) (lf 1253401)) (lf 68723570745373) (lf 119311307448473) (lf 1024065)) (node (node (lf 105014032031895) (lf 13422362691) (lf 105014032031895) (lf 105014032031895)) (lf 1613893) (lf 140202833862871) (lf 3440943))) (node (node (node (lf 110510650499205) (lf 3408241) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 7315496973) (lf 1925227)) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 103366625961301253300994070) (lf 8523800631)) (node (node (lf 972861642219094152) (lf 15436415078) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 14832853147) (lf 3416479)) (node (node (lf 53328528793617) (lf 16913031292) (lf 53328528793617) (lf 53328528793617)) (lf 8412670172896167502018) (lf 6510338081) (lf 3277117))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777233) (lf 123158724870216) (lf 53328528777233) (lf 53328528777233)) (lf 56630151028807) (lf 123709890961617)) (node (node (lf 110511187435657) (lf 3359091) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 14027432077) (lf 1958123)) (node (node (lf 117108525703317) (lf 11275567132) (lf 117108525703317) (lf 117108525703317)) (lf 93696104730989123407855638) (lf 122610110881991) (lf 8121032761)) (node (node (lf 32437673631771) (lf 17047027838) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956063) (lf 68725718605909) (lf 3227913))) (node (node (node (lf 78582687194285503361908741) (lf 3195211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 95119098552453) (lf 139652204838996) (lf 95119098552453) (lf 95119098552453)) (lf 127008023044231) (lf 13134550210374361710628)) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 14966989007) (lf 8523735143)) (node (node (lf 30238247673863) (lf 139648446742556) (lf 30238247673863) (lf 30238247673863)) (lf 35737953542169) (lf 66526426882121) (lf 8389369917)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 139103053766813) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 119310502125705) (lf 1071984270166769830)) (node (node (lf 936845489248256140) (lf 116557896908816) (lf 936845489248256140) (lf 936845489248256140)) (lf 3288719377) (lf 123709085573265) (lf 1007735)) (node (node (lf 118207768879239) (lf 138549069316126) (lf 118207768879239) (lf 118207768879239)) (lf 35738222026805) (lf 119311441764505) (lf 8523849793)) (node (node (lf 990895282651873428) (lf 109964048269376) (lf 990895282651873428) (lf 990895282651873428)) (lf 12953567420) (lf 69825498701855) (lf 3326245))) (node (node (node (lf 40133315338245) (lf 3424613) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044931881915957384) (lf 17047576702) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1794255) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 102762089264516544363790356) (lf 2072789)) (node (node (lf 84628054252200188107210772) (lf 17046683683) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139100906021021) (lf 136903761928345) (lf 794689)) (node (node (lf 999903581552459926) (lf 14362894422) (lf 999903581552459926) (lf 999903581552459926)) (lf 55530236715013) (lf 140202699612375) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 15772221512) (lf 53330676293657) (lf 53330676293657)) (lf 56630687948871) (lf 123709958095056)) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 14832738445) (lf 7315693613)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 105015642742935) (lf 999917878962077846) (lf 8523849851)) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216672815) (lf 53332555767837) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130181) (lf 14362173526) (lf 125905424130181) (lf 125905424130181)) (lf 1646665) (lf 1892455)) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (lf 12819243183) (lf 16040714439) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 100066161770526) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 66526963769429) (lf 139104060407996)) (node (node (lf 85835946946058649289785356) (lf 116560447045686) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551768223) (lf 139103322218701) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3277149) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 138553766936676) (lf 127004935774343) (lf 127004935774343)) (lf 8560262138234951729288) (lf 7047274597)) (node (node (lf 5570207763) (lf 126453501706256) (lf 5570207763) (lf 5570207763)) (lf 106114751766697) (lf 123709085524113) (lf 1007715)) (node (node (lf 100615985488007) (lf 12214255651) (lf 100615985488007) (lf 100615985488007)) (lf 35738221977645) (lf 136903762043081) (lf 1040481)) (node (node (lf 18144022454295) (lf 125357211287616) (lf 18144022454295) (lf 18144022454295)) (lf 1597507) (lf 52232641437727) (lf 3162411))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 876603) (lf 1053962173398220994) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 12544200349672429617172) (lf 1745077)) (node (node (lf 84122774184073) (lf 1376323) (lf 84122774184073) (lf 84122774184073)) (lf 106115557073053) (lf 9150593986187843141784) (lf 3227907)) (node (node (lf 18144022470673) (lf 15302418532) (lf 18144022470673) (lf 18144022470673)) (lf 97926681079912863791333380) (lf 140202699579551) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (lf 98531217821735768159698950) (lf 106993846205060452603936802)) (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 5436465223) (lf 139104127590605)) (node (node (lf 7822230220957683957892) (lf 117658213859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282282134) (lf 1777753) (lf 114248139091603012690067514)) (node (node (lf 120407060603027) (lf 123157382692916) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405471) (lf 68725718556701) (lf 3522835))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284316102788) (lf 139652339056726) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 99135754491495030974873608) (lf 108203214755541699262988326)) (node (node (lf 113810124972175) (lf 83572547584016) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 1712209) (lf 909421)) (node (node (lf 47832446984199) (lf 116558836432926) (lf 47832446984199) (lf 47832446984199)) (lf 8254890043) (lf 66526426865689) (lf 17114710238)) (node (node (lf 103914386186389) (lf 126456051843126) (lf 103914386186389) (lf 103914386186389)) (lf 35738356260897) (lf 139103053652125) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3342687) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289447) (lf 136354877866086) (lf 128104984289447) (lf 128104984289447)) (lf 745551) (lf 7047274569)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 6107603027) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 14227767331) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661785629) (lf 136904298930389) (lf 8389599329)) (node (node (lf 52231030431767) (lf 136352327729216) (lf 52231030431767) (lf 52231030431767)) (lf 811075) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 3506535) (lf 110512261111943) (lf 110512261111943)) (lf 1925293) (lf 7315529805) (lf 1117020816129425576)) (node (node (lf 46732801122309) (lf 126454038577176) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 65427317907527) (lf 8121147447)) (node (node (lf 84122707067016) (lf 14362673238) (lf 84122707067016) (lf 84122707067016)) (lf 139100905971869) (lf 6241869851) (lf 3326211)) (node (node (lf 35736342749209) (lf 16643981379) (lf 35736342749209) (lf 35736342749209)) (lf 117111478853765) (lf 1843297) (lf 3506487)))) (node (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275589) (lf 14227955796) (lf 55528894275589) (lf 55528894275589)) (lf 118210990497927) (lf 57731139018789)) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 5302181903) (lf 1135037413930598572)) (node (node (lf 47830433718291) (lf 10469859356) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 48934106603545) (lf 68727732019293)) (node (node (lf 837756402579759250) (lf 15772057652) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117047) (lf 123709890978005) (lf 3473689))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 56628540137479) (lf 15772418144) (lf 56628540137479) (lf 56628540137479)) (lf 114912455614661) (lf 128108608413863)) (node (node (lf 26939175854089) (lf 105562780467216) (lf 26939175854089) (lf 26939175854089)) (lf 16040452239) (lf 5436448785) (lf 893009)) (node (node (lf 87421443301511) (lf 126454441230366) (lf 87421443301511) (lf 87421443301511)) (lf 12819341499) (lf 66526426767385) (lf 140203706269886)) (node (node (lf 121506572181645) (lf 138550679928886) (lf 121506572181645) (lf 121506572181645)) (lf 96716463925156082222497824) (lf 53332690001999) (lf 3178789))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 792726454291169416) (lf 16644923512) (lf 792726454291169416) (lf 792726454291169416)) (lf 1679555) (lf 66527500738633)) (node (node (lf 46730922074131) (lf 10200834072) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 1744981) (lf 2040037)) (node (node (lf 18143619768329) (lf 15435874339) (lf 18143619768329) (lf 18143619768329)) (lf 95509714830349899919622172) (lf 136903762026649) (lf 8389402689)) (node (node (lf 105014032031887) (lf 13423370312) (lf 105014032031887) (lf 105014032031887)) (lf 46734412161093) (lf 123710025162911) (lf 3522863))) (node (node (node (lf 92919001325701) (lf 3457393) (lf 92919001325701) (lf 92919001325701)) (lf 128655344124076) (lf 100344827939109294114897932) (lf 893035)) (node (node (lf 99516339626131) (lf 138548666662936) (lf 99516339626131) (lf 99516339626131)) (lf 31339772698647) (lf 103367511432038939215151126) (lf 7986798679)) (node (node (lf 118757524684936) (lf 1376363) (lf 118757524684936) (lf 118757524684936)) (lf 35738356244535) (lf 14967070875) (lf 3514795)) (node (node (lf 53330676293663) (lf 17046683715) (lf 53330676293663) (lf 53330676293663)) (lf 8412634141899923931268) (lf 106389051217826615441096736) (lf 3326269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25aa38bc6830e2d 0x148427d4a6f8646 0x148c50c4a718812 0x14745144a73942e) (w 0x1a539ca730a5e 0xbea53ac12f026e 0x8c6087823106ea 0x9fa1bac4d509fd)) (q (w 0x219253bc3990746 0x1b2c27e4a79914e 0x1e0c41f84fd8a06 0x29ee0b585038f32) (w 0x29f62e1852509f9 0x29fe16d80ef05e5 0x20fa540c5ed0a19 0x2a1640d8a839166))) (q (q (w 0x1e64543c8b30fdd 0x2a2616d8167060e 0xae418c4a8b81de 0xde413f83ab0e72) (w 0x88a546c72f06ce 0x1c3b4876b0f7e 0x2a4615f80ba951f 0x2a4e095851f02cd)) (q (w 0x7140e583410349 0x2a5e5418798952b 0x1ac294816b09fe 0x1b3436c84fe9533) (w 0x2a7616d83069537 0x146c2744a9f826a 0x22cc4584aa189aa 0x2a8e09a85009163)))) (q (q (q (w 0x2a9626a87030a36 0x2a9e2ed84190a1d 0xd44554c0e705e5 0x29f2555c6d9064e) (w 0x1ba45344a7d824a 0x9fa557c6e3155b 0x18ca1cbc3970742 0x159450343a18c2a)) (q (w 0x158c5084ab18ace 0x23ca558cab11482 0x2ac447e88ed0ac2 0x1eae45387aa9563) (w 0x20ca559c6dd1345 0x1eb255ac83f1166 0x25e255bc7e7112a 0x13aa55cc9750ab2))) (q (q (w 0x147427d8abb956a 0x221c36d4abd89aa 0x179430648878f06 0x2b06339870c957f) (w 0x29023f3c8950fcd 0x2b0e50389791582 0x2112562c3a50e75 0x1f8a563c8751102)) (q (w 0x2b044d64ac9950e 0x1b543134acb937a 0x2b3e1d68314959b 0x2164568c8a71069) (w 0x135428c85ff09ce 0x2b4e18f82f489cf 0x2ade0da8ab705ed 0x2b564ed8acf134d))))) (q (q (q (q (w 0x20da56bc41d0a25 0x13b43d68ad9912a 0x177c2884adb836a 0x271c2b189cc95bb) (w 0x28542b18a4495bf 0x8b4525827e95c3 0x1bd455e4225844a 0x2b8e167827e957b)) (q (w 0x2b965108a77144d 0x2b4a573c3f109e5 0x4344b44ad385b6 0x1b8c5594ae992ea) (w 0x26840868a2295d7 0x1dfe3bf87ae95db 0x1b743d7c6e71445 0x1ba4373899295df))) (q (q (w 0x1f5c42a882c95e3 0x2682579c27108b6 0xc5a57ac6e90dba 0x1b8c4c84af78496) (w 0x107c00a4af99422 0x2bf61d283ca95f7 0x1f6613887790fb1 0x2bfe3f288a71125)) (q (w 0x2c061ce824b0621 0x29aa581c3a503d5 0x12042284b058df6 0xa3c13f4451889e) (w 0x2c2645387e4960f 0x1faa4fcc9f90029 0x2c3641d8b0b90b6 0x20e2587c4eb05ea)))) (q (q (q (w 0x13ac588c8691102 0xe9c13f4b138c4e 0xbdc36c84ec962b 0x20ee42d883a962f) (w 0x2bea58cc58d11fd 0x1a243974afb87b6 0x2c7656888929637 0x21ba58fc29504fd)) (q (w 0x1d44535486f9166 0x2c8e36c84ea9643 0x99a3ebc7d704e1 0xc5a592c66b049e) (w 0x65c2c04b27849a 0x2c0e2f28b029653 0x1f94183877d0fe1 0x1bdc569831f05b6))) (q (q (w 0x51409d80149657 0xf32596ca011382 0x1f9c4544b2f86e6 0x2cc6043817e8fcf) (w 0x2cce28b863f0e19 0x2cd6476852d11dd 0x2cde08180f90029 0x60259cc5170e19)) (q (w 0x1b641794b3b8206 0x2cfe44a8842967b 0x1dba3f9c8950fe5 0x1c3e98b41911e) (w 0xa5414d82689687 0x2d044144b458d46 0xbc25a0c45b000e 0x223c4144b4785b6)))))) (q (q (q (q (q (w 0x1bec2e084fa9693 0x20d4453881c9697 0x16025a7c433169b 0xc125a8c1950b4e) (w 0x1bf418d8b5385b6 0xd9c1bc827e96ab 0x1dde3bc877696af 0x116c3c5889d1049)) (q (w 0x1e2e36a86228ef3 0x1df441a886509ca 0x219642d88468efb 0xe145aa4b598fee) (w 0x163c07a84e896ab 0x2d761ca83c696b7 0x1b745afc75b11fd 0x273c1f189c696c3))) (q (q (w 0x2d9638184fa96c7 0x26d25b3c3450791 0x13545b24b698d16 0x2dae26a84e896cb) (w 0x2db638685070e6d 0xc7454fc703153d 0x2dc65ac830896df 0x2dce09582db09fa)) (q (w 0x261a410c85b1041 0x1e043d14b758e8a 0x2dde3a28a268f47 0xf341e5836f072d) (w 0xe5c1b183c696f3 0x13925bdc2cf04fe 0x3a44844b7d87c6 0x22a656c88a896ff)))) (q (q (q (w 0x2e063a2875f13b5 0x1dc63b8876f000d 0x2e0e17a86d909d1 0x28225c2c19303cd) (w 0xf8c4cc4b878d16 0xf8c4d64b899322 0x1e043fc4b8b936a 0x2e36124827e8ff3)) (q (w 0x3bc18e82db05e9 0x1e063c087ec971f 0x28223f6c2d50195 0x9c25c8c3ed07ca) (w 0x2d3c2774b439686 0x294432e84c107c6 0x13042194b93942a 0x1f4e3e98270972b))) (q (q (w 0x9fa5cbc82908b5 0x220443f4b9986c2 0xf8c32e843290ff 0x2e7637189a49737) (w 0x17ac5cfc1950b01 0x1b745b68a6c8bd7 0x1e6a5d0c6410c7e 0x20723f2c7e5114e)) (q (w 0xc844c44ba394f2 0xc744c54ba5864e 0xbd25d2cba5134e 0xe445454ba781de) (w 0x207a5d4c6fd0246 0x2eae3cf881f9102 0x13aa5bfc0ef16fd 0x1ac45c4bad969a))))) (q (q (q (q (w 0x2ec6568879a975f 0x1da63b58769000d 0x1dae4df824d1309 0x1d3c5d04bb3863a) (w 0x2a0c3f14ba18eb6 0x2a4c54b8500976b 0x2ede26a87030256 0xb6c5dccb710a01)) (q (w 0x1ce25ddc7030256 0x2eec3b54bbd873e 0x28d426a8aeb1766 0x2d84599823b0806) (w 0x2ec40b3476b9742 0x2ec42744ba189d2 0x84c10b8ba69767 0x1dae3ad876a977f))) (q (q (w 0x261a5e0c24d12d9 0x22543ce4bc3849a 0x2f1626a8b4a8f3b 0xc0e18586cd0605) (w 0x1daa185c125125d 0x1c0c5b9476b8dba 0x2f1e36c850096e7 0x5b25e4c75b1449)) (q (w 0x1fbc1844bcb81d6 0x1dac5e447838f06 0x6440e3476b8dba 0x1e8458582f28fdf) (w 0x2f3609289349617 0x2f3e4bb85c1130d 0x1daa5e0cbc1134d 0x1b744c2476b8dc2)))) (q (q (q (w 0x13425e9c24d17a3 0x2f5606480c3090e 0x251a5dcc7031771 0xdf41c883cb16f6) (w 0x223c3b78a75061a 0x3dc4ec845b1052 0x2d5449285850b16 0x1fdc5ad84e509d6)) (q (w 0x211c459885b1066 0x1cdc5368bc5107e 0x10a41f18495095a 0x92438685671426) (w 0xf6c201823b130a 0x2ccc320863f00b6 0x29844fd89650ed6 0xb6c36f8a4f14c6))) (q (q (w 0x2f4c4df870315d6 0x1b845128a3509aa 0x154c386476f8dba 0x1dac31f876f1053) (w 0x29d606c84e88edf 0x6025e2c2b70175 0x2d642804bd38116 0x10ca5ebc703061a)) (q (w 0xda45cc4bd99036 0x249c07a8b929733 0x2e4e2c68745134a 0x2f6e201836316ee) (w 0x2dde5bb84031725 0x11a45ed827f06de 0xd0c5bd83b29727 0x2cdc0e383cd078e))))))) (q (q (q (q (q (q (w 0x1cdc5c08b9316ee 0x117423384ad0b72 0x154c2b3842908d2 0x1b8c370870d0dbe) (w 0x18fc02d83db04a2 0x1dac59985f70c82 0x2dd22dcc76f0e32 0x159c21484ad0e6e)) (q (w 0xf6c126870d0aa6 0x1dac320863f00b6 0x1d143b7476b8ede 0xad41248739130e) (w 0x16e6320876b0b72 0x29143b5c5650e19 0x1cdc25684288edf 0xf6c3868b6d0ace))) (q (q (w 0x27323b7c05b0ede 0x13545dd4b338eba 0x264c28f8994966f 0x2b241794b7591c6) (w 0x2dee3ae8a4296ef 0x2dca5c0c24d12f1 0x265c5c089b3063a 0x10bc2b08ab11452)) (q (w 0x1cdc2de84ad0852 0x1c345b686e30a2e 0xf6c20187050476 0x16e4320863f00b6) (w 0x2dce2b0870c96db 0x155c51b8b37144d 0x100c38685170a96 0x240452289c1173a)))) (q (q (q (w 0x16e43b78b6d0476 0x2e7259bc63f0c82 0x24044e08b37063a 0x19042dc876f16da) (w 0x1dbe5b68bc30c7e 0x2f259bc8b310c5 0x147c5db42b7856e 0x140436a863296db)) (q (w 0xf1c1668b989703 0x165c5504b938796 0xb4c53b4b9d81d2 0x10ea5dbc3c7079a) (w 0x165c2744bbb8986 0x61c0c48af29787 0x198e331864897b7 0xf1c159829105b1))) (q (q (w 0x207421e4bdd8796 0x2d365a6843c97bf 0x14325f0c5db0a19 0x5342894be38baa) (w 0xf3414782fa97cb 0x2fa62ee873a97cf 0x17445354beb873e 0xdd455a84e897db)) (q (w 0xdb45318b9897df 0xd8c1b7827e97e3 0x2fd62f2873a97e7 0x13aa5d9cbb302c9) (w 0x2b544984bf796c6 0x59256ac119024a 0x2fee21d8bf99756 0x2ff602c805b062d))))) (q (q (q (q (w 0x1ad25ffc5bb0c11 0x2e8c21c4c01895e 0x2a1654284389807 0x18d2602c2b504a5) (w 0x13c0bf4c078476 0xc545fe8c049813 0x30160a48513062e 0xc5415a8c0904a5)) (q (w 0x2ad42804c0b862e 0x102428d8aa1181b 0xc32550c4d50dfe 0x22d43fa87350da6) (w 0x21cc43a88951102 0x216c43b8636916b 0x2c5a423c8470dae 0x2c5e07a835b0b2e))) (q (q (w 0xf2c1e6839b17e5 0x14044238bd6981f 0x132430948478dfe 0x18d2609c5af1823) (w 0x22a439548b5916a 0x219a60bc4ed182b 0x216c4354867912a 0x306e58886229833)) (q (w 0x2a8243ac88110e9 0x177c3084c1d8b2e 0x30862ed8610983f 0x308e2ea85a30c19) (w 0xc54156814504a5 0x20459d4c258626 0x30a60568bda984f 0x61405580ad1685)))) (q (q (q (w 0x7bc0ec81db030e 0x30ae35287368157 0xe7c39c863d0625 0x30be58684ec985b) (w 0x18fe289863f062d 0x30c611d8119062d 0x5ea434c88110d1 0xf2a440c17f0052)) (q (w 0xb4c1cb4c33855a 0xf3261ac3c7079a 0x100c3244c37852a 0x224261dc23b1873) (w 0x30fe27e8c3d9506 0xc4a620c39504fd 0x15042884c43873e 0x311e58e84e8988b))) (q (q (w 0xad4187805704a1 0x2cde59b883e9893 0x10241f185010c4e 0xabc5834c4b8c2a) (w 0x31360288648960f 0x29aa627c5971245 0x130c21e4c518e86 0x3156159873898a7)) (q (w 0x184a62bca770796 0x1ddc0034c59890a 0x6d40498bda8eef 0x2a8262dc1ef0362) (w 0xd7462d4c5d826a 0x76405780ad17b6 0x7bc3d687b703b6 0xd141be83c698bf)))))) (q (q (q (q (q (w 0xe6c619831298c3 0x13ec0ea81b098c7 0x229c44a88410f5a 0x2c520eac835106e) (w 0x6a40ec47ad8756 0x20cc3db84eb09ca 0x20fc42188b3112a 0x135428d83e309fe)) (q (w 0x20d615c83128353 0x144241bc6150c69 0x240ad483f8bba 0x2eb421c48438016) (w 0x201e4048806962b 0xc52156c2ad0621 0x185431b4bad8f5a 0xc52632c6ff0812))) (q (q (w 0x30643d04c67873e 0x31a62948a109833 0xdd2635c3970795 0x22544394c6d8a36) (w 0x147426a8bc290e7 0x31c62de860c98df 0x31ce1b8836504fd 0xdea63ac0f51785)) (q (w 0x31ca1bdc27304f2 0xab41e54c5598aa 0x13545f742ad8736 0x31de20484fa97df) (w 0x1cda3ddc8090f75 0x160c6384c798c76 0x2c1637a8b0498e3 0xc1c63dc37d0e75)))) (q (q (q (w 0x203263fc6d318fb 0x20361f7845b1692 0x26fa5a4c141159d 0x1cea640c947026a) (w 0x29b2641c27f0752 0x293a642c7550e92 0x8da643ca1307c6 0x1cea018c0310532)) (q (w 0x12d454842378746 0xade02a82b68533 0x1aca216c3db0859 0xf6c21546b38d0e) (w 0x10a61ed84288857 0x10021fec3d907f9 0xf641ff440187b2 0x2a462a48aa687ff))) (q (q (w 0x1a7235ac6870d69 0x1a14350469d8d0a 0x1a8e34286a28d43 0x300234fc6850d3d) (w 0x8541224aa78d0e 0x90610a8240848b 0xb92121c2150485 0xf441f742e5842e)) (q (w 0x105e1e9841687df 0x88220ac3d30829 0x1a0430b42218426 0x88e10982228c2f) (w 0x2c0253fc31d14fd 0x1dc5924b01829e 0x30063298c64964b 0x2ea2538c6ff14e1))))) (q (q (q (q (w 0x1a145a24ba9863a 0x2b560958ad4968b 0x31fa545c31d1515 0x1c0445a46c78d8e) (w 0x312e37f8c4a916b 0x1a547c213151d 0x1db400347758eea 0x1e3b980068edb)) (q (w 0x342013c77b004d 0x1e4c06847738f22 0x1e463ca80d08ef7 0x9c2068c79701a1) (w 0x1f4413847938f9e 0x9c63ea82708f2b 0xaaa146c7db0519 0x1f7c15547978fba))) (q (q (w 0xb963f082e48557 0x116a19ec7fb0679 0x209c22d47cf904a 0x1f56415845a8fa3) (w 0x116a3edc82d08b5 0x20c423f445b905e 0x1f76430861688ff 0x1b6a30bc85f0c2d)) (q (w 0x222c36d47df9112 0x1b6e44686da8fc3 0x1c5a3fdc8a10e2d 0x22cc3d947179146) (w 0x1dce45987728f67 0x1f7a013c8a7004d 0x22543bd47df914e 0x1f8644a87e08ef7)))) (q (q (q (w 0x1ee23d0c85b0f41 0x216c3c847b990b6 0x1ec640487b08f23 0x3423c7c8090f1d) (w 0x202415540d19012 0x1f2644e87c88557 0x1f3a3c9c89d0f25 0x227430b47cf913a)) (q (w 0x1db644f876c8c2f 0x1f423cac89f0f29 0x223c3c347d1913e 0x1f0644787c08f0f) (w 0x1f0a404c88f1029 0x21ec40747c390f6 0x1e43d8006901f 0x1f52138c87b04e1))) (q (q (w 0x215440b47d590f6 0x1dd642a8774902b 0x1f1a3edc8550fb5 0x200c3d447c79006) (w 0x1e2640187888f53 0x1ef23ffc8030ffd 0x27d400a47bd9006 0x119623280149007)) (q (w 0x521ecc3d90029 0xf3c00a481792a6 0xf6e1ed8014879f 0x5222fc45f0029) (w 0x25c400a446b88d6 0x209e4f78014904b 0x52415c9df0029 0x271400a482d93c6)))))))) (q (q (q (q (q (q (q (w 0x20c64fe8014905f 0x5242aca010029 0x26ac00a485b93ce 0x2186475801490bf) (w 0x5243dc9eb0029 0x230c00a4889931e 0x5648880149117 0x11ba009c01308dd)) (q (w 0x44237400d801a 0x11be10c87dc8023 0x315230bc2190c2d 0x194c62547dd8782) (w 0x51409d882e911b 0xd441a98924911f 0xb7c16e8b42912b 0x4400989f8913b))) (q (q (w 0x27e244fca5f001a 0xc1a450c1450276 0x1922451c383026a 0x1fe418348a7849a) (w 0x31d40ea8aa09167 0x102426a80f506b6 0x178400841d58b2e 0xa3c11c48c38bae)) (q (w 0x93c3358b2504ca 0x244657f82f291d7 0x254e28e85271405 0x25c64c884091335) (w 0x1cdc39d82bd0761 0x13742058770931f 0x1f6a4d5c4ff09fa 0x26624e2c5cf0b96)))) (q (q (q (w 0x196c52849df8cb6 0x279e32d89b493c7 0x27ae49e865f1269 0x27be32d86611411) (w 0x27d63ac874d14d9 0xdd24fec65b149d 0x26b2500c6f50a3a 0x1dca625c9350706)) (q (w 0x7523b9c2df030a 0x76a0eac51b0dfe 0x76c05781d91852 0xb6c5bb8a9e815f) (w 0x31561c1831b1853 0x31960a2813b1049 0x2b1263fc24d0c89 0xe8c1e54c898bde))) (q (q (w 0x1f7663987dd1917 0xf1c16682d31881 0xe6c1e54c41879a 0x310463982cd191b) (w 0x32462988a22991f 0x30a3eec7dd078d 0x72a649c2af0576 0x2d0264ac2fb0062)) (q (w 0x13ba64bc4d909ae 0x130421e4c9981d2 0x32765d884ee9937 0x163c0748c9f82da) (w 0x2b4459182f29943 0xb3413f4ca39612 0x4743b84ca585a6 0x1a942de8736994f))))) (q (q (q (q (w 0x2d0e1708b429953 0x23522f4c5e916a1 0x32925a8ca5f194a 0xc1a45ec8bd1376) (w 0x32b608e8cab85c6 0x1cea657c39d0629 0xe944974cb18bde 0xe7c4a44cb39382)) (q (w 0x59a659ccb3073a 0x251208dc0df0236 0x179c44f4cb5874a 0x1b643658306996f) (w 0x1e645688a8709d2 0x32e609181670f36 0x2a0265dc6d9060d 0x4c4174cbd8832))) (q (q (w 0x18ca65fc00d0022 0x30a660c6150d4e 0x18944ae4cc3813e 0x329a662c2130432) (w 0x54c4984ca7824e 0x33260918306998f 0x188a665c7bb03b1 0x27b44fd8ccd8d16)) (q (w 0x2002667c3d107ae 0xe4e198839304e2 0x20061ea83d109c9 0x1432668c0e91219) (w 0xeb439d4cd3883a 0x1a541f4877c99ab 0x11e02386368d2b 0x1c243128869112d)))) (q (q (q (w 0x325a44bc6f30c2a 0x200427484ef07d2 0x3366250863299af 0x336e1b6836b1249) (w 0x226a023c045008d 0x1c240b58cdd8f46 0x33861d68cb099bf 0x17be53685ef128d)) (q (w 0x18aa671c6150c45 0x1672672c47908f6 0x1dc442780df01b6 0x298206dcb970faa) (w 0x1b5c311459d8dd2 0x33a623d862299cf 0x251a675c41d0c85 0x444134ced875a))) (q (q (w 0x2b5a677c00d0026 0x1bcc41b45438a86 0x32fe4ea8cbe99e3 0x11ce23984770ef9) (w 0x29b44a385ef1589 0x19fc340862288ef 0x33ce09183088efb 0x216a67ac01307b5)) (q (w 0x28c4009800d0022 0x107c0aa851290b7 0x1e7c40f843c99ef 0x1894367872a99f3) (w 0x33f61f3843899f7 0x20da43cc7f910f1 0x1e840b148378e02 0x1a1c39b8a6682c7)))))) (q (q (q (q (q (w 0x464201851499ff 0x340e2c689be9a03 0x188a682c123137d 0x107c67a4d0794f2) (w 0x10042274cf58832 0xae41284d0988a2 0x2762128c6490c86 0x34363b38d0b8eb6)) (q (w 0x1cdc687c2bd0d65 0x1342264d118e76 0xfcc265844c9a27 0x2840e5407d80fa) (w 0x2c605880c28997 0x2f0a68ac1231271 0x101c66c4d1781d2 0x346e40089e09a33))) (q (q (w 0x329c68ec23f0611 0x347e3eb87d30eea 0x125e24d84970c65 0x126e038807b105d) (w 0xf4c1e8843313b9 0x348e12383129a43 0x1046208823f0c6d 0x882692c5e70a19)) (q (w 0x1c042084221850e 0xfb407684ee8823 0x347e3808d1e9a4f 0x1cc4321876f0c89) (w 0x34ae257842a9a53 0x142c2144d2d8c76 0x692697c059095a 0x112c3094d3181ae)))) (q (q (q (w 0x1842699c17f0e1a 0x34de2f18d35898a 0x26143a18ac5130d 0x176430685a11a73) (w 0x10b422684c9001a 0x25b438686671a6e 0xd408489690636 0x20944b580810302)) (q (w 0x4e409f81410286 0x2ea69dc5651302 0x34f60f381e50576 0x4a69fc4670bb2) (w 0x1d0c4c24d419a6e 0x17944c38c131a87 0x34fc6a0845d1a7a 0x1d4043882501aa))) (q (q (w 0x34ec440817b02fe 0x1dea69dc5631302 0x1b741bd477b830a 0x1ce44c34d3d85ce) (w 0xdcc4c287431a7f 0xa4416c82b31a7a 0x1ce269ec3c70796 0x261c2f08d418d66)) (q (w 0xb3463989850e86 0xf2c1e389811a7a 0x45a69ec70d0cce 0xdec2d585a1001a) (w 0x6040bf81c101a6 0x1314264844b05b2 0x34f4308860d099e 0xf1c38683cb0522))))) (q (q (q (q (w 0x70617385631302 0x94c4c382b90e71 0xc4c18a80570e86 0x1b744c2870d0cce) (w 0x7044b6831b12d6 0x1b8c4b441c18ac6 0x184a0e0c1c11a7b 0x351622684010912)) (q (w 0x1b746a3c75d1309 0x352e3a189869a93 0x12cc15d80530179 0x123c0df80a89a9b) (w 0x3140648293005e 0x184c0c0817f1a9a 0x158c26780870c22 0x142c256842c837f))) (q (q (w 0x34c4128035089a 0x11342788d449a9b 0x5fc6a6800900b2 0x2bca6a2c5630302) (w 0x1c44389840f047a 0x1fcc3f08505061a 0x241c07a8c5f167e 0xa0400984710b62)) (q (w 0x1d0c4c38a770bc2 0x1b8c4c2896905b6 0x25bc4a589810dba 0x16f430a837d12fe) (w 0x1354380857b0b06 0xcfc16c83cc8fc3 0x319460547f384ea 0x25d409a87e09817)))) (q (q (q (w 0xecc2ee86e112ee 0x1d44128c0b12d6 0x18443098d450102 0x25ec333897d1256) (w 0x22e42b1870d0cda 0x56a0dfc1bf0fe6 0xe7c39b88c30bba 0x261c36e8d428fc3)) (q (w 0x5fc06987e10fe7 0x132422586b30302 0x199c4c081bf098a 0x1fca0dfc5630e1a) (w 0x35244b681bf0746 0x261a0dfcd3b0382 0x25ac1cf81c18e92 0x260c3748969063e))) (q (q (w 0x1d4412444b837e 0x5ec0bf80fb0fc3 0xca437489689817 0x34ec225896c9a77) (w 0x1f82225c1bf1306 0x31940bd817f01f2 0x4240c047e1984e 0x302e6058d458102)) (q (w 0x2f9e53b836917cd 0x112c6a4c7551309 0x3522225c1bf1306 0xc7c4b48d4d8dd2) (w 0x6040408c6512d6 0x6fc4c1856302f6 0xf2c1598b989a9f 0x261c2de873d078e))))))) (q (q (q (q (q (q (w 0x25dc28e874117de 0x165c0a386f712da 0x241c412896b14de 0x41407d8c650232) (w 0x25a45748d451816 0x6fc4c185631302 0x4166a780d90896 0xd4320863d089d)) (q (w 0x5bc6328739184a 0x5be4c08bad1886 0x17442cb851d17dd 0x524085897712ea) (w 0x1bc406c811918ca 0xa440b78987062a 0x1f8448383c70796 0xc7c194896b12da))) (q (q (w 0x6fc4c18563020a 0x4166a7844b1256 0x31cc15987491a7d 0x34ec4b683c70796) (w 0x26042258105130a 0x2f12082c1bf1306 0x78c18881e70966 0xca406a896d073a)) (q (w 0x1d40438969104a 0x22040bd817f1816 0x4fc412416f8282 0x25a46a28c0b0272) (w 0x4140b7896b063e 0x4162b181bf1306 0x5be37487591309 0x5fc08b800f011d)))) (q (q (q (w 0x1f720dfc88102f6 0x26040e081e3873e 0x1b744c1832912da 0x260a0e0c6e912d2) (w 0x25a418f844b8dba 0x7060e0896b0dd2 0x3012259c6e712e9 0x7046a3463f8c7e)) (q (w 0x1f863ae896c8fbb 0x1caa537c5830c19 0x1b3c175837518e2 0x22b4311862b0d92) (w 0x20e441d8a8310d2 0x135428d84eb1066 0x1b5460b4bc587c6 0x1b443954c0b8d9e))) (q (q (w 0x20ec45584ed182f 0x22ae311886b10d2 0x31c61ad85971816 0x51c4128103120e) (w 0x1b8c4b48bc512ee 0x5fc06c80d30232 0x1a2c33d85650302 0x25ec1f181c1130a)) (q (w 0x13b269dc10512e6 0x188c368886b1076 0x260a69fcc0b0e56 0x353e3aa8d478ed6) (w 0x34ee0e089851a76 0x25ac18f86e11305 0x5fc574810b18ca 0x34ec4ba8ab90302))))) (q (q (q (q (w 0x1d544c14ab98bee 0x261455c8ae98dbe 0x19846a34ab98382 0x4144b98ab90c9a) (w 0x1dac38389829573 0x7046a14c658c9a 0x351e1f184389a77 0x176c6a8c0510855)) (q (w 0x2b726a9c5110a26 0x134a6aac54d0286 0x129409e882500f2 0x184428880590906) (w 0x355e2a6860d0a1a 0x2612626c04f1899 0x353a574c1c115d2 0x7044c287050cf6))) (q (q (w 0x18aa33dcae9020a 0x2f1440e82ed14f2 0x24ac2618135087a 0xf1c5db83a51172) (w 0x1a2c1f1851b1302 0x353e07a89068c57 0x1ac409a8bf3178a 0x26045fa87391256)) (q (w 0x4d407a8bc49ab3 0xe945f9892b120e 0x25ac3158d590746 0x260433c868b185a) (w 0x1b8c4b4897b12e6 0x19ec4c185650ed6 0x7044c2810515d2 0x1f744b68ab900ba)))) (q (q (q (w 0x70669d898718ca 0x355a315c4a50a19 0x261c0e089770bba 0x41655c81051a76) (w 0x25d4370867b1305 0x5242884105820a 0x19ee32d897a8383 0x25e23eec7611305)) (q (w 0x261255cc1050ec2 0x94a574c6dd0eb6 0xc4c61681450572 0x2f165de870d062a) (w 0x2ae4632cae91305 0x144a082c10512f2 0x18ec3594ab98292 0x143411b8737095e))) (q (q (w 0xdbc62b8bf29a77 0x1444256842a98af 0x101c3194d578a26 0x1b2c2744d598d52) (w 0x357637187dc9ab7 0x357e0bd804d0301 0x10245388ca90c65 0x1da440583ee94e3)) (q (w 0x358e32a897c9ac3 0x26126b2cac51255 0x1d6c4bc4d678dd2 0x13ac17686269ad3) (w 0x190c2dc86449ad7 0x2b4453c8d6a9adb 0x20d615e88349ad7 0x52e0a5814f1049)))))) (q (q (q (q (q (w 0xdd207fc0ff1049 0x12c4359414f8dfe 0x25a41958c649adf 0x319608288e11aba) (w 0x13f264cc3e31931 0x15c1294d5d8812 0x30b418a88351ae3 0x25ac1cf8bbd1886)) (q (w 0x23843718969063a 0x32945bc4c2d820a 0x1b842b54d7386c6 0x2b1c319456b8e1a) (w 0x18546664d7589fa 0x35de5638636999b 0x30d26bcc6fb17dd 0xacc5f94d739ae6))) (q (q (w 0x2de41d283c70e7a 0x35f63d6873a9af7 0x185432983e31625 0x360665283c29aff) (w 0x35363718d4d1305 0x2e026c1c06b18a5 0x7aa5c0ca8310de 0x352a6c2c31100aa)) (q (w 0x25a418e896b073e 0x2f4408288e11a9a 0x35344b4832b1306 0x13aa6c3c10511c2) (w 0x30b46a54d899836 0x25a419589830e1a 0x30b608288e11a9a 0x1cec36485bd06e9)))) (q (q (q (w 0x2a0c43489870c46 0x13ac41988390e86 0x4641f1868b0cba 0x3bc36f831512f6) (w 0x15844b985171b0e 0x25d42a5897709aa 0x25e418e896b0dc2 0x25a4195898318ca)) (q (w 0x30b408288e11a9a 0x25a4195898317a2 0x30b608288e11a9a 0xcb44c183271a79) (w 0x4144708c2d12da 0x2f0c4548d3e820b 0x14d464c48a98b2e 0x14b41f184ee985b))) (q (q (w 0x1854327862498cb 0x3fe08780fe9933 0xc1c656823d1685 0x13143044b438606) (w 0x13a269fc5db1a7b 0xc122bcc5730af2 0x1402182c215042e 0xd0c5834d4d8256)) (q (w 0x27ea6c3c3cd078e 0x22426c5c9ff0e1e 0x18344f44d8d950e 0x32861028ca09b1f) (w 0x14c464ecc9d02cd 0x363c07482050b1e 0x5740ab8195121e 0x1b844f0811907a2))))) (q (q (q (q (w 0x15f42bf851101ae 0x15f42bf860c9b23 0x34ee69d870c9b27 0x363a6cac07f1675) (w 0x363e36e89fb0e8a 0x23026cbc57d0afe 0x6c403583451b02 0x20f43d187b102ca)) (q (w 0x3a4102858f09de 0x6540ce81dd121e 0x27cc08c80d702ae 0x3606474818307a2) (w 0xc746ccc6e31319 0x26a46cb855311d2 0x99c16a88c09b2f 0x1eda6cdc05d00d6))) (q (q (w 0x7e40ec816b0f3a 0x24cc09183910b8e 0x366c650890f032a 0x145421586690b72) (w 0x27a447489e11b02 0x152c2a9854513ba 0x26a41e885170a9e 0x25bc2bf84670306)) (q (w 0x15f42bf8d8f1b2e 0x171c3a989c28b8f 0x27a42a58d928b8f 0x19a421545c78b8e) (w 0x1434386879d8ce6 0x25bc2bf84670aa6 0x34ec19089c29b03 0x27fc2bf89a91b22)))) (q (q (q (w 0x171e6c088e90b8e 0x27b441c881f1735 0x263407786df09d6 0x1b8c1e883d507a6) (w 0x145c6c088e90982 0x152c4f4854f13ba 0x171e2e3854513c2 0x27ea69dc58d1001)) (q (w 0x363e69d8d818dba 0x36466a6884115a2 0xf4c1ea89dd0a52 0x24ca6cbc9e50e06) (w 0x59a6cdc90f032a 0x83c0b34d9d81ce 0x1b844f043218642 0x183a6cbcd971b3f))) (q (q (w 0x367a6d0c435096e 0x13ac4f04da381de 0x26346d1860d0aae 0x2b446cb89e90dc6) (w 0x27742948d4d1082 0x15fc1e883d507a6 0x365e4f287030afa 0x15846d1cac112dd)) (q (w 0x369e06a83ce9b4b 0x2b443708d8f13c1 0x27a42928d4d1082 0xf541e98d971b4a) (w 0x2e526c7c9e50e06 0x207c1e883d30c9a 0xd5407a81b09b2f 0xe9448789c30412))))))))) (q (q (q (q (q (q (q (q (w 0x27fc499873b032a 0x2a0c2808b4b026a 0x163441e88330f62 0x26344f085191a76) (w 0x1b744fd86e30dc2 0x15fc0c183d507a6 0x26a42e389e50e06 0x23a42b289e906ab)) (q (w 0x171e4d485c71b1e 0x27a26c7c57d0c19 0xd562e383551b26 0xf541e9851f1a99) (w 0x165c40045c78e06 0x36962b2860c9b27 0x7aa6d4cb0d05e5 0x369a6d5c73d057e))) (q (q (w 0x145c3064da78216 0x36be1d28bf49b5b 0x2a94399893313fe 0xf4c541888716ca) (w 0x5da399c3d707aa 0x243c0ca819702b6 0x13ac02e80d901ea 0x1ccc40d8833086a)) (q (w 0x27844ee860f096e 0x15342ac856313ca 0xf541e982db0c1a 0x27a46d686f707a2) (w 0x15f41aa89f70ec2 0x10ca0cbc9a90afe 0x10d61e883d30cc2 0x6544fd8d93121d)))) (q (q (q (w 0x2a0c55289330dd2 0x10d440e881b15a2 0x158c4f289e113ba 0x183425b854d0ab2) (w 0x15f42bf83d30c1e 0x27a46d68197131a 0x27dc2be857f0ec2 0x27ea0cbc9a906aa)) (q (w 0x1cce37484358eaa 0x18326c9c1ed1971 0x36c62be857f0a82 0x21043fc86c70fbd) (w 0x4ac2958d4d1092 0xf541e98db113ca 0xc9437b857f07ae 0x23a4399898d05b6))) (q (q (w 0x1d044ff89a9032e 0x29fa363c35513ee 0x20cc3c088870e3a 0x14dc07784eb107a) (w 0xf441ea86c713c2 0x263416d86f707ae 0x26a40cb88e90e66 0x27b2363c35513ee)) (q (w 0x224c38486e50cb6 0x14dc07784eb15a2 0xc9437b83d107aa 0x36c437389e09b63) (w 0x263436389fb1b63 0x26a40cb88e90e66 0x2e520cbc35513ee 0x1b1e1e883d30cc2))))) (q (q (q (q (w 0x65c6d9c76113d1 0x366a0cbc35513ee 0x27da0ffc1ff0412 0x270c1aa82098ec6) (w 0xf4c5514197832e 0x8b417d435587aa 0x2a8e6658848845b 0x32052c0a51529)) (q (w 0x177c548860b0992 0x141254ac54d0286 0x2a8e1ea83d31546 0x270a665c07f12dd) (w 0x178439e4d9b8ec6 0xd5455a88009b6b 0xf3a6dbc6f70a3a 0xbca6dcc013001a))) (q (q (w 0xd0c1e34c2f985e 0x36f60d183411b77 0xbea0dcc0d50372 0x16cc21a4d879b0e) (w 0x27726decdbd1b7f 0x147429989e51522 0x158c33089dc9b83 0x3704384817b1b87)) (q (w 0x278437b89f30026 0x3d41794dc581ae 0x27ec487835b1b8f 0x224c6e285af0b62) (w 0x278441e8ad10f02 0x243a6e2c31f05b6 0x370407a80130b62 0x27cc6e284e509da)))) (q (q (q (w 0x27842c183d107aa 0x1bb44f64dc181ae 0x20e440f84390cbe 0x145c2b1880113ba) (w 0x26340bb817b00ba 0x6e46de80d71b82 0x27842c183d107a6 0x15646d941b99b66)) (q (w 0x370606b817b1b7b 0x65c6cd8dbd0371 0x332c0c04dbd9352 0x369c6e08dbd079e) (w 0x65c6cd89a90372 0x36f61b9872e8373 0x243c49985bd1af5 0x163c1aa84fb13fe))) (q (q (w 0x15444f489e51696 0xf544f983d30ac6 0x370628b88911506 0x16f40bb805d1b41) (w 0x15a428084fb0232 0xf441ea83d313ca 0x20844488a830e0a 0x36864ee85171132)) (q (w 0x36842a686c713d1 0x13ac06c8dc113ba 0xf441ea89e11a36 0x20844498ad10dee) (w 0x27726d0c5171132 0x15642ae89e90d8e 0x226441085171b42 0x10e402e81808d8f)))))) (q (q (q (q (q (w 0xf4c37589ed0cbe 0x369c44c882107a2 0x1b9c2ee8d8a9b43 0x14e44f289e91b5a) (w 0x5f229ccda10a4e 0x35c4b78d8b8116 0x14e44ee83f7079e 0x1bbc4c682db0fbe)) (q (w 0xf5c1ea8da709e6 0x14e636388930dee 0x60406b8ccb079d 0x6e43638ccb82f6) (w 0x6826d0cd9b1352 0x27a44f289dd152a 0x14bc28e85330206 0x36406a84eb079e))) (q (q (w 0x2b4429c89e11b42 0xf441ea89f31126 0x6e46cd81971352 0x2a562a68db28a73) (w 0x40c44081430341 0x2a5466580d5079e 0x13140094a95832e 0xfc41fb8613079e)) (q (w 0x27744f48da709e6 0x1474293852313c2 0x148e4f987090a2e 0x13cc24084a71b71) (w 0x27cc2ac86130c1a 0x2af26d0cda71b66 0x183466585bd01b2 0x36cc1e883d31b86)))) (q (q (q (w 0x27942918da113c2 0x1bdc0cb8539152a 0x26320dcc1b91352 0x26a40dc831f0e66) (w 0x148e53c8cce8373 0x27ea29cc5e50e79 0x1c2254ac7550dce 0x13ac56888930cb6)) (q (w 0x2a544f0853701de 0x1bdc1e883d513da 0x26a40dc88e9064a 0x27ea0dcc733131a) (w 0x6e60dc87550dca 0x2a8a459c8b31091 0x1842551c1350b86 0x1e044364ccb898e))) (q (q (w 0x6e436e89f69b43 0x144425685129b4f 0x37062b2817a9b5b 0xf1c1e682af163d) (w 0x1c0c28042af93e6 0x2a8a58fc3d507a6 0x152c56e4aa38e06 0x370e18e830695bb)) (q (w 0x30ba6e2c2db0246 0x30be1e883d501ea 0x37264fd875b13d1 0x2a026e5c67312dd) (w 0x369c6e44dcd8846 0x55c0ee873a9b93 0x37461a1873a9b9f 0x374e3b383a51385))))) (q (q (q (q (w 0x270a6eac75b13f5 0x1d744fd4dd78eba 0x19a44b74dd99b4e 0x141429188409bb7) (w 0x24cc4f281350e06 0xf4c2de85e50bba 0x3546e0452387aa 0x37441d28d31034a)) (q (w 0x193436f85230e76 0x1d0c4ff40d58ed6 0x37644e180d51a63 0x6e44fb81971352) (w 0x3566e48da713f6 0x27c20cbc74313f5 0x369c0cb4dd99bb6 0x37761c88dc49b4f))) (q (q (w 0x20fc2ee80d71b9d 0x171c28f8aba9b9f 0x27840778dcf13ca 0x26a41e883d50dc2) (w 0x369c4ff80d511d2 0x369e0dc89f71b92 0x27842e380ef1575 0x145c2a5855713ca)) (q (w 0x27726e7c3d107aa 0x30ac3194ddf9b96 0x30ae1eb83d310de 0x26a44c68dcf1b4d) (w 0x27dc6e480d511d2 0x6e44fb86e30372 0x143402c851081ab 0x369e6cb88388373)))) (q (q (q (w 0x27a42a585dd0c21 0x14d45cd8d3b096e 0x33044ff86e113c2 0x21ac43788211076) (w 0x27744f88ccf10c6 0x19bc339866913da 0x27ec32683d312de 0x14b46d388009b93)) (q (w 0x154c0dc4da78b1a 0x37862ee8d309b9f 0x37844f48da71bbd 0x1b844fd8dcf13c2) (w 0x1b7406a8dc911d2 0x544212850e9b4f 0x16cc2d781a10022 0x1ee43fb4151801e))) (q (q (w 0x1ee6039817e884b 0x154c0bf80510a25 0x1c843114dc9828e 0x29fc16d8653110e) (w 0x1e04434898d13da 0x20cc41c86e30dbe 0x27844ee8d3b107a 0x152c2a2854f13d2)) (q (w 0x3724474870d0a2e 0x36041eb83d107aa 0x36066d380d51352 0x1922127c24f12dd) (w 0x27c4127c24f084e 0x360606a8da71b02 0x93a6d3c0570a25 0x360438089f11bb6))))))) (q (q (q (q (q (q (w 0x333a127c0d51352 0x12144ee872f0cba 0xd0453c86130992 0x6940d085b11082) (w 0x15fc2f288c30a0a 0xf544f983d30b7a 0x279438180d5001e 0x36064f681191352)) (q (w 0x426e4cd8f0349 0x1cf42be84830952 0x37240ee860d0c22 0x15c3318d811ba2) (w 0x93c06a800f13e6 0x2e45818dd68cc7 0x16cc2d889fb0022 0x3c4f981a30c1a))) (q (q (w 0x37446e48d8f1ba2 0x7626c0c0d5001e 0x270a6e4c38303f6 0x13344608dc9078e) (w 0x141442487bb0c26 0x16c409a83410686 0x230c49981a50342 0xf4c2de857f0bca)) (q (w 0x3c0c183d513e6 0x16433148c38e06 0x3544d488c31b02 0x1cea331c24f13ca) (w 0x2fcc5db48c39ba6 0x1cdc4e188c10d62 0x67c55181ff03fa 0x230c1be8933034a)))) (q (q (q (w 0x26a44f98dd10e76 0x279406a800f0306 0x7f633189e9049e 0x14645b28ab51a75) (w 0x1b8436e89e113f6 0x27a40fe85bd07a6 0x93c4f289a90cc6 0x27fc36e819683fb)) (q (w 0x3bc275419783fa 0x333a0fec3d107aa 0x34ec41c865d10d2 0x1b7436f89fb13da) (w 0x15944f089dd13d2 0x7fe28b855f0ace 0x27744f48d970ad5 0x7f44f0855b0aae))) (q (q (w 0x3534420884515a2 0x1b8c4c681ff11d2 0x279438183d507a6 0x2e8c66741ff8a2e) (w 0xf4c4f6865d0866 0x7fc0cb466387a2 0x36620cbc9a9049e 0x7fe4208ad103fa)) (q (w 0x15944f088e90b8e 0x23064f485170aae 0x23a408c87b912dd 0x20cc54185c7163e) (w 0x230426f851b1a36 0x2a8e09f81ea9187 0x10ca58fc06b02d5 0x207c30884b70cae))))) (q (q (q (q (w 0xf541e98d4d108a 0x14a42f1870307a2 0x2e41a18aa311d2 0x440d081a30bc6) (w 0x230c4f085a90b5a 0x3c4f985830afa 0x34c22f1c9e91182 0x3502461c60d0bca)) (q (w 0x6942fa82790686 0x1834309857f094e 0x27ec2f188c3001e 0x27c446089e90dba) (w 0x193438645e393ca 0x2794460870c9187 0x27746e589a9049e 0x35412781970bc6))) (q (q (w 0x34dc68845e39352 0x2d962c18d1a9183 0x156c4748d9113c1 0xf4c6d185170ace) (w 0x93c4f2870307aa 0x29c25d1c5e31352 0x195c219881b10de 0xf4c5a589ff0982)) (q (w 0x1c0c1eb83d107aa 0xf4c5ca4a718a42 0x211440f865707a2 0x2e8c4ee852114e2) (w 0x27c44d4824f13ca 0x27da0cbc5e3032e 0x178e0cb824f8ec2 0x822538cad116c9)))) (q (q (q (w 0x2aec2e34209832e 0x171e1e883d501d2 0x158c4ee86611a41 0x2d2e307860d096e) (w 0x441a180b91545 0x2d2c2be85af0346 0x2a0c40f83551266 0x2af441988390b7a)) (q (w 0xf544f983d309d6 0x23a400786f707a2 0x2e6487851d0b8e 0x3d44c6836d1b0d) (w 0x243c4f980b901b2 0x35437389e11b36 0x27a44d4819713ee 0x36ec15740b98bc6))) (q (q (w 0x8244e183730e5e 0x178c4f480b90b66 0x1ba46d8898c8173 0x177c0d041a391d2) (w 0x1b9435041a18afe 0x65c0d189f68413 0x109418341a39352 0x316439742af83b2)) (q (w 0x442d9834106ab 0x177c2ed81a1034a 0x153400789f30afe 0x27cc0a8860c8343) (w 0x15340d08d8f0a9a 0x35405c89e50346 0x1f7a05cc5e313d2 0xb6c17940d585b6)))))) (q (q (q (q (q (w 0x27dc05c843482a3 0x16b468d40b9832e 0xdac0e341978b06 0x3644c68d9b0343) (w 0x2b440cb84eb03fa 0x35342e38841121e 0x15242aa89e513c2 0x2e41e883d507a6)) (q (w 0x65e28b89a90dee 0x243a0d1c5e50c1d 0x364074898d0342 0x346c27581fd0b06) (w 0x6864f083d107aa 0x224c1a0c6610e11 0xd02212c9dd15a2 0x27946a68a831122))) (q (q (w 0xf4c21281a10a82 0x145c37b80b907aa 0x65c4ee89a9064a 0x1b1a0cbc7631386) (w 0x68628b889314e2 0x1c2418f86e91319 0x277428b86f70cc2 0x10d42ac81a10ac6)) (q (w 0x26a40cb88e91b36 0x27cc0088db8832f 0xd0615086a28343 0x1602212c51d0e11) (w 0x2c74384457d8baa 0x88c3e187fa8aff 0x1164002865b0e92 0xcdc142871d000b)))) (q (q (q (w 0x224c56982f30e12 0x20cc5688781110e 0xf5406c84eb107a 0xb6c37b83d707a2) (w 0x11664f0898d063e 0xf542e3cda909d5 0x1c7444345e387a2 0x17542ed81a08d8f)) (q (w 0x71c1b984348e3b 0x26a439984590172 0x11666df87631386 0x224c56980050e11) (w 0xd241ab8781110e 0x20f44198ad106b6 0xf5407a84eb0bc6 0xb6c37b83d707a2))) (q (q (w 0x11644874005863e 0x26344d489e1000a 0x175c2c040058e66 0x129c254873c88b3) (w 0x1654a80048bc7 0x30ba3e1c5ab0869 0x27ec487893386b6 0x29c62c185af0b62)) (q (w 0x10d42d08c210341 0x278428e89e514e2 0x10d618f82db0f86 0x68429984c513b9) (w 0x120c2d585a113c2 0x13142d181a094e3 0x14cc49989dd121e 0x29c44fd84830b06))))) (q (q (q (q (w 0x24cc3e189e09267 0x10d618f82db086a 0x263421a80b90b01 0x144d481970e66) (w 0x2e469e81a08173 0x65c399898d086a 0x278429989dd1352 0x279438e8005152a)) (q (w 0x1454a89e10a3a 0x278429989dd1822 0x26340028435152a 0x160cb89a90e66) (w 0x33044ff85231855 0x27b443783d30e02 0x26a436e86df1bb2 0x2e6326800513ee))) (q (q (w 0x221a0cbc385060d 0x2e438641a18e1e 0x27da05cc00513ee 0x27b221ac0050e1a) (w 0x1b7436f8ccf0c9e 0x2e4431800513ee 0x144fb84351bb2 0x10d614f86a28173)) (q (w 0x23a438181ff1a99 0x155c2b289e513c2 0x27dc05c85170a96 0x26a41ea83d3000a) (w 0x27a436e8dd4800b 0xd4c17840b9800a 0x148e5d8816883ff 0x36ca38ecd071081)))) (q (q (q (w 0x1605c89f7000a 0x99205cc42b0a19 0x78c4fd4733849a 0x1d243aa89c313fe) (w 0x1f0e00289f30ec6 0x514499c07502fd 0x1f0c36f89f69353 0x1f0e3e189f693db)) (q (w 0xf4c3848c3d0a01 0x198a538c6f507aa 0x2a5628c84c10dba 0x27ec6678b111a75) (w 0x159c46185190dba 0x27b46cf8a9513ba 0xba43ef424f849e 0x230e2b38ac085d3))) (q (q (w 0xc5254ac39f0621 0x94a551c0050292 0x2ff42dc842b1582 0x5242888513095a) (w 0x2a8c15a80050aa6 0x93c4f2876113ee 0x27940028149062e 0x1dac4f4424f849e)) (q (w 0x1e7431f45b9849e 0x144c2ed8bfd0b72 0x93c4f485650a22 0x27722dcc0050292) (w 0x13ac2c1851b1a66 0x15941e883d509da 0x1e763268cce8c7f 0x159431f80d902f5)))))))) (q (q (q (q (q (q (q (w 0x277428d84388c7f 0xf4c0c08c2700ba 0x165c2764aa387a2 0x2af61e883d501ea) (w 0x2af448781031545 0x18fc0a2813b079e 0x1e7443588211076 0x1b744fd85650c9a)) (q (w 0x27b4002824f13d2 0x1b8c4c685b913ca 0x159438686e113c2 0x93e3e1824f13d2) (w 0x2ae21e7c33f0e5d 0x199c38645b980a2 0x1e76045817e8c7f 0x177439b47c38ac6))) (q (q (w 0x28d428d8a24931b 0x1d7451249e59426 0x1d7453449ed9392 0x2a4a55ec9d71547) (w 0x2a6c1844b1d81de 0x34009882c9697 0x1ad25b2ca210022 0xb2457146b58566)) (q (w 0xd4278840095c7 0xe2c1c78af28803 0x3bc374898a871f 0x2e5632b8d5889e3) (w 0x2e8e07280f70eed 0x34008801310c1 0x16842be4bfd91f6 0x131426480108afb)))) (q (q (q (w 0x30ae3d687389843 0xc1a617c32b0e11 0xcfc13f4c599536 0x333e0f68d9c867f) (w 0x346e019802904bd 0x229a44ec89d05e5 0x12d43594d218cca 0x315c1e34d31857e)) (q (w 0x1242804d33873e 0x22443fc8a830612 0x7fa69dc1371136 0x31b20ffc213042e) (w 0x2a7c09a87f710ca 0x1cc6ab4c6d8e06 0x1c2269ec08b0cd2 0x35660b38d4199ba))) (q (q (w 0x13f2446c4d51119 0x36062048c01158e 0x252a6c7c6731295 0x348a6c8c95f0cd2) (w 0x102431b4d238736 0x365e10c82150dfe 0x2bda6ccc6a70c69 0xf8c3134af782aa)) (q (w 0x25426cdc2190426 0x33740b64d9f8ec6 0x1ba43aa896499bb 0x259a6d1c6e312c6) (w 0x1d244b14db18e92 0x16e62dc817e9b67 0x340088013102d 0x24a41be8cb0902f))))) (q (q (q (q (w 0x85c10a8cf3060a 0x32c63b089629253 0x36e635285bd0e79 0x366610c82151b31) (w 0x33125b5c58d16d5 0x5b2662c95d0d16 0x1d544b14dbb8402 0x37264ab86e11b7f)) (q (w 0x372e32284af0851 0x373e326866f1989 0x252a6e8cdcb114d 0x365c6c84dd39b9e) (w 0x363e6c789549b23 0x1dac6eac75b12b5 0x374e53c8dd29baf 0x19346e988711b21))) (q (q (w 0x36fc6eb8d8f1bae 0x364618f87089b1f 0x21bc6cb4dbf8a3a 0x19a4431895512be) (w 0x365e3268dcf0ce6 0x21a417b87210c51 0x20cc41c8781110e 0x84c10b84eb107a)) (q (w 0x18a66d1894d0432 0x135410c82170d8d 0x20cc3c082f71b92 0x256c2c684e9107a) (w 0x18a41f1895516e6 0x1b7c4ae894b1b2e 0x3bc26a8213042e 0x237c28f8da3129a)))) (q (q (q (w 0x13a2314cdc91b1e 0x1fac443883b0e36 0x258c1958bbf0fc6 0x237c077851f0c52) (w 0x85c6e484d51b1e 0x18a66d1894d0432 0x1d241f7880f0ff5 0xe13680030cc2)) (q (w 0x9b64a7837d0609 0xdf41dc83c712a1 0x2d7457143b9868a 0x367c363c961165e) (w 0xc161dc8305129e 0xbd41a280f5120a 0x109444d878105e2 0x18a44b28213042e))) (q (q (w 0x36c21dccda3129a 0xc7c4a7896103c6 0x368c4a6832912a2 0x1b1c13683c68e37) (w 0x196c001426d86e6 0x13a427584790aea 0x2534136890501ea 0x367c4b2871b1b46)) (q (w 0x25944a5871b0772 0x221c543851d0c52 0xe26a8219042e 0x16cc27480f51209) (w 0x9b66d1894d0b06 0xee624882a10d41 0x15a2363c56317a5 0x15a60bd81770116)))))) (q (q (q (q (q (w 0x258a390c8130829 0xd0c57140038006 0x71c4a58b2f078e 0x25843b0895b04da) (w 0x24143b180d912a2 0xbd417880f5068a 0x85c00187e30e36 0x135431489650426)) (q (w 0x258c28e8da3129a 0x2414182894a8007 0xbd417880f5068a 0x368c4a68213042e) (w 0x20f43fc87810e36 0x18a44b289630006 0x25546cd895c8007 0x259436e800284db))) (q (q (w 0x1b9c4ab40038c52 0x18a44b2800305e3 0xc1625386128007 0x36643528bbd12cd) (w 0x9344a546298c6a 0x1c0c4a7839f0626 0x1bfc4af86fb12ce 0x1d744b2471b8006)) (q (w 0x258c38d89510dba 0x13a2001c0030dea 0x152c386471b961a 0x19bc339826c961b) (w 0x9b637089570c9a 0x1b844ab865d1b35 0x1b7c2a7895d12aa 0x9b400189590e1a)))) (q (q (q (w 0x2d764a587e910d2 0x368c4a68327177d 0x2dce5ae86e112ae 0x3640a48d3d02f9) (w 0xc6c17b894b129e 0x1b744b281ff06a6 0x85c5b988df0aa6 0x253400189590426)) (q (w 0xf320ffcb5d1b46 0x259c0c08c5704ba 0x85c17b874301b2 0xf8c58b890512c2) (w 0x20ec4ae867312aa 0x193436f8cc510d6 0x1b744b2821316ba 0x253400189590aa6))) (q (q (w 0x254437089571b46 0xe644b3421383fe 0xf341e38ae30e86 0x25944b08213068a) (w 0x252c0ff89510dba 0x13ac36586288427 0x21bc41d853507c6 0x21ac4ae895512be)) (q (w 0x19bc339866910c6 0xc744a5894f04da 0x84c46f80ef177e 0x85432681ff12a2) (w 0x253437089570432 0x37520ffcb5d1b46 0x1b744b2870d0a96 0x7fe0ff800312b2))))) (q (q (q (q (w 0x205a109c07f0301 0x4f456b421592c2 0x8660ff8cb0842f 0x16842d784a90429) (w 0x177430687370c22 0x8644ad874912ce 0x7fc4b1800312b2 0x153410c895a842b)) (q (w 0x8560018959042a 0x258c1958bbf05e1 0x8666d1894d03fe 0x1d8c4ad8beb12a1) (w 0x258c00189590ec2 0x7fc4b18db103fe 0xbc60ff8db284db 0x259c4948ac90431))) (q (q (w 0x9b44a786f705e2 0x237c195800312b2 0x25340ff8963042a 0x154456b40039b46) (w 0x8662d78354842b 0x258c3aa800312c9 0x93c474400383fe 0x93e1eb846e83ff)) (q (w 0xd02136c3d70c2d 0x122420042f18922 0x7f60fe81fe8683 0x33c210bc551042d) (w 0x1bd421243558ca2 0x386070877287af 0x3282200c64f1981 0x1c0c45144258a62)))) (q (q (q (w 0x1246328889688df 0x353230bc00f1aad 0x152469f46298e06 0x1dce18e8b1c8ca3) (w 0x23aa40bc51b1119 0x1bd45f7486b8012 0x225e37f8b80911b 0x2d2a451c7031a75)) (q (w 0x1be420048df8e06 0x21ae03b886a8803 0x11ca34ac5930d29 0x1474446447388ea) (w 0x113c01a8d0888eb 0x260c04488d4911b 0x16142c5845a8113 0x23ae66389a691d3))) (q (q (w 0x13ea174c2e909d5 0x210420486331952 0xee40e5490590e2 0x1cda4a5c72f1253) (w 0x224a4a6c6af0bc2 0x253e617832b1946 0x2446617832b1221 0x13924a8c21f05e9)) (q (w 0x135428d83e3169a 0x255e0018d6092ab 0x237a4acc5b31219 0x140246fca871506) (w 0x102429484dd023e 0x3684313495b8dfe 0x2a5c1ba495d85ea 0x4ac550495f82ce))))))) (q (q (q (q (q (q (w 0x1bd437f8a5692c3 0x1854204863292c7 0xc94095816892cb 0x2a5e5258cee92cf) (w 0x251a564c03f0481 0xca417a4ad79692 0x47c27f43298dae 0x1cc1258264962f)) (q (w 0x2d2e24286a0963b 0x2d760a3813d10a9 0x2dce0078009022d 0x13ec08f840f1681) (w 0x174a5a0c003029e 0x1402429c7d110a6 0x188a5c0c6ff0812 0x1b541f08bbf8d1a))) (q (q (w 0x4f407d817a87c3 0x315e61e83d697a7 0x15640c04ca19402 0x32c63a08a669953) (w 0x29a2178c2f10071 0x1d8452f4cc198a2 0x331e3ad8a68998b 0x33be37a86f71361)) (q (w 0x28ca678c6b10e7d 0x33be67789bd0e06 0x290a684c7551481 0x4c4454d3b8eaa) (w 0x222e4698011001a 0x1452182c3050c19 0x17843074d3d8bba 0x9346214d4d898a)))) (q (q (q (w 0xaec14e833e9aaf 0x79c0f281c5038e 0x79620e8be2838b 0xcfe09285cb09fd) (w 0x3b43bb88190829 0x46c0b581670082 0xfac27548198006 0x204c3e8876d01da)) (q (w 0xc0c6568049082a 0x2a0c314881903a6 0x172c3fc87a315a2 0x328444d88931122) (w 0xc9409284d507ae 0x131c00643eb8006 0xc0554819899a 0x2f6e0018bda8157))) (q (q (w 0x316a62fc00318bd 0xc3b44c5b8006 0x1e00180068ed3 0x325a3b6c0030ed9) (w 0xc3bb4c978006 0x1dc600187708eef 0x1f5a3bac0030ee9 0xc05747d78006)) (q (w 0x1f6600187d8815f 0x1e4a3e9c0030fa5 0xc3ca47938006 0x9c600182708f2b) (w 0x335a4d5c0031355 0xc5794cd78006 0x36e00180da95e7 0x329a1c9c0030725))))) (q (q (q (q (w 0xc68f4ca78006 0x2d0e0018b429a3f 0x22721c7c003071d 0xc5d1489d8006) (w 0x23f42a38a328007 0x15142af88f09747 0x19bc523455f9746 0x154c4774ba38cd2)) (q (w 0x40c4fc4d61942e 0x1f341214d8f81f2 0x1dd43eb4d978eea 0x1c142af8d609b33) (w 0x93433286449ac3 0x367e001845a9b37 0x368603787690f09 0x25941f18d6b10e1))) (q (q (w 0x257a6d1c6ff0c2a 0x29126d8c7030256 0x21ea6d9c7510ece 0x28fc009800d0022) (w 0x373e3bb845a9b93 0x302a6e9cbf30799 0x1e0444382f70c36 0x13b6276883d1066)) (q (w 0xe944728a9f11b9 0x144230dc37d073e 0x1bdc6c84dd5829a 0x99c01582609b23) (w 0x7d410089028057 0x25d429a89729baf 0x14fc29a8a229bb3 0x377e07389149bb7)))) (q (q (q (w 0x15343094de181de 0xa8414f81ca9bc7 0x300e60186229bcb 0x30a6f3c51f06e9) (w 0x37a603c8ca50136 0xa7e14f82950791 0x257a119c2330c59 0x371a6f5c1f7024a)) (q (w 0x1d544ec4ded86a2 0x14cc50b4def8ec6 0x324a9c953140a 0xf7c6e74df199fe) (w 0x42c2ae84f29be7 0xa4226455d87ee 0x26026fac3f709e6 0x4ac1834df78cd2))) (q (q (w 0x37e616d8703063a 0x1bec2e8812509fd 0xe7c1ce8a671286 0x1fe45418df91376) (w 0x37ee1be883d1066 0xf8c6fec6df1495 0x2ff40778dfb09d6 0x118c2b08565141e)) (q (w 0x135428b846d08d2 0x1a1c6fb8d6c9bf7 0x152c6fd8a309adb 0x28826b6cd6d147e) (w 0x267c6b68dfb8dc2 0x37dc3864d6d8dc6 0x9343254d6d9ada 0x10cc6c884031376)))))) (q (q (q (q (q (w 0x20e4568881f1126 0x16cc49080f509de 0x184c2c1875514c6 0xb5444584d30986) (w 0x14cc1f1865f1302 0x11a42318687085e 0x37fe6b68a5f08da 0x26ec26a8c471b7d)) (q (w 0x33ac1268a3119de 0x297c343866b0c8a 0x1e045688b829c03 0x26025c1c89b1126) (w 0x29c0e14e019c02 0x5ec401808701ae 0x24846138d5f0302 0x36407780f511f6))) (q (q (w 0x2f5a701c46304ee 0x4d416d823b09aa 0x26ec32284031462 0xe7c32185dd1286) (w 0xb64533866b074a 0x184c53184cf0e82 0x38042c1872f0c1a 0x1a1413d868704ee)) (q (w 0x35b452f865b06fa 0xf046ff8a0f1c06 0xb646248b3097af 0x33ac20e866b0c96) (w 0x14dc28e88fb10b6 0x9dc6ff8a0f17ae 0x11a4231827b0d0e 0xb666b68a5f08da)))) (q (q (q (w 0x297a598c2d51301 0x31266b68bd78eaa 0x292c3728ceb94c6 0xe7c53342d985b2) (w 0x1d846e44dff9376 0x11b423184691c03 0xb64702cd6d14be 0x381e3ab8dc885b3)) (q (w 0x33aa704c0510851 0xb6616c8a210dce 0x33fa675c75514c5 0x38143008e0b8e92) (w 0x1a146248a630e5e 0x35b452f82d90782 0x267c3748cea85b3 0xb666b68a5f05b2))) (q (q (w 0x18065cb88090829 0x299c67f83a50be5 0x2f5a2f9c46d08d2 0x2f5e3748a630dc6) (w 0x1d5451086e714c5 0xc1c54388911b7e 0x28c44dd831f05b6 0x195408c8147028a)) (q (w 0xdf44c0807302fe 0x267c16c8a550de6 0x380c5074c4997ae 0x224c5688b7d09d2) (w 0x35b61eb851d09aa 0x5fc289808b0855 0x2a5c6b6885b027a 0x1b9c37285831442))))) (q (q (q (w 0x11b423484630e5e 0x195418f8ceb0d0a 0x1d245334ceb94aa 0x33ac4dd839f1adb) (w 0x2f5c4cf82d90782 0x602624cc491006 0x2602675c17f01a6 0x9744c04c499892)) (q (w 0x7242c18aa084bb 0xb5433980a7141e 0x29541e0846304ee 0x288408b898105b2) (w 0x51c0d28a310dc2 0x46406c8803027e 0x9740bf818119d6 0x1c345eb846d04fa))) (w 0x53cc4914be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1491011),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,126033025614159698469126149),(21,1044931881915957381),(24,125355601207437),(35,108203214755541699262603271),(62,7969916788280344584325),(68,1117003217701371920),(82,544759511306613043529272934533),(83,71032361765099049862766724),(85,389300641935207681905832873525591345864708),(87,3189150858733424164177580376726053472253952017),(88,6493970066010503446663),(92,69521425955105635424600198),(104,130869245464505973024653331),(106,126035018231857714196570165),(109,168797668150216573936684183442075429158916),(112,124824616379946375282081811),(127,815243902068105350),(130,1376313),(141,693273021504043187489376247827),(165,824251101457080452),(167,103366958029716727928627222),(168,11363464596172743024660),(177,129659360333134167904780296),(183,99517077594177),(203,767561212105432901075004178454),(208,124826276911220015699214386),(209,1148541614803255455),(212,160630060596891669320068071977207424327702),(220,122060287959175),(223,4381525421418350378097667254435984),(224,999917878961954969),(226,579423041885830131666939723924),(234,2535556242401824443232662807896093),(241,1148557008905445559),(242,8523409192380991725769),(254,1531272257522393141),(255,548888),(260,139104127385772),(265,972870438513442949),(266,1040449724912705686),(267,1040449724912705683),(268,1139534415280054460),(272,1315111018065862660),(273,1315106069726666756),(274,6863004042621361627236),(278,1031427680908943508),(280,99517413433477),(281,8707908163811694452869),(283,140202632290479),(288,1324087980348203014),(289,1324114368627269638),(290,1324114369164140550),(295,222108194734179),(296,8560329690579020873862),(310,213861857525859),(312,1806001728584532012),(326,126941195826498353548787724),(332,131401304367238),(335,130305081458861),(341,130870278536229392593764366),(342,106115154436246),(343,19608019637851744244579809760379093014),(347,113260906135695),(364,1058472918978650289),(370,14757656497436332810258),(372,567647482688692371098211988829132670017573),(376,76171071275208273185276037),(385,11437260579666835849238),(386,123709823844559),(389,6715326459403781218327),(400,693275741697858329887904022548),(404,93091752668284384958513172),(414,128150638163960843855085594),(415,846786653540582525608260788249),(416,125359158239381),(426,13208413752811003355174),(442,103367511432038939215175702),(445,1135011022027219100),(455,2576128490155799620174094440783916),(457,311992928795602618697247981598),(459,1053948428495978655),(464,108203214782563847118823494),(476,15906668685),(487,1139540462862327995),(491,13872496536164938457144),(492,108311694327940),(493,109411205955716),(496,13134550210373355151433),(501,90553729192580482933780585564332394368246109331251225),(503,11953940561512800755716),(510,1026937276964864197),(511,1026932878649892996),(512,1612358492500041798),(520,108202698242201285713911815),(522,12027736546106405347334),(523,12027736550504854511622),(530,29319587378422851043532808),(532,963883583378350214),(533,1035941177416278150),(534,1035945575865442438),(538,138554371571901),(549,16979918968),(552,8560262140434176327816),(556,1148541614803345562),(557,15053020595190753755202),(559,112709740839044),(562,113809252466820),(565,120406322233476),(567,93694961046367352297766943),(569,126034354072504369630814285),(570,36573474445607390108893204),(571,9298127393180827484190),(575,126941195970631135958433804),(584,36573991003988746660413476),(587,108203214755541699263078479),(589,7084310912915574169664),(601,16979918932),(613,8117490733720443977873),(627,1967626492090101650069814245589012),(630,1393962652311383053320290390642009411860971540),(632,9334917239159027605525),(638,12617996333166656798742),(641,10367493556174091501590),(657,103064173001319434529439752),(668,1148548761964232863),(673,1040449725718405270),(686,990909029500002437),(687,977398225181523992),(692,614085967227608355171441229972),(693,9187523506980571906200),(700,12544213862120780636180),(702,1139534415481462938),(703,12581224458702992113720),(718,12147720299),(732,7969961814377993781383),(739,1785062519713513841494781069770772),(753,140201759989950),(756,1139531116677685405),(757,1148538865956675741),(759,9298163434072474353694),(761,8670978638620717998206),(768,2150187984958800258232302042628102),(779,8486475169636828758163),(781,6288178384889771512600837054963736),(788,103366404595866019574505497),(789,999917878962168015),(799,136904701575369),(808,1013430876867518665),(817,9298185882248535416899),(829,125355600846953),(842,126035128849273411341033549),(846,138554371768524),(847,138554371768492),(848,130307430383788),(849,138554371571884),(857,131407076245678),(858,139654017433777),(867,1013420428419604628),(877,15938536383717355175986),(907,15053110685878018850874),(909,11400502217102437531668),(910,12654952880505891864644),(912,14462706763836066160646),(921,8560329682331811217544),(948,1751936540138848260),(949,136904768757913),(950,1769950938648330244),(951,1121523314164293758),(952,1787965337157812228),(953,84628017489329076144701465),(954,1823994134176776196),(955,1842008532686258180),(956,9924825742699498405954),(957,1042370297902406326266942881811),(958,1603340298196131908),(959,3514653),(960,3547445),(961,124825944559043676800860182),(963,3252489),(964,3350793),(965,13134568226422340083780),(967,3547409),(968,129660319644891343849947155),(969,1751958533056086060),(970,1769972931565568044),(971,126941269622481847775969294),(974,972888031773270166),(976,3514649),(977,3547417),(980,3350811),(981,3416349),(982,1148546560659218604),(983,139104864895060),(984,3547421),(985,3383583),(988,972870438513459335),(989,3547423),(990,3350817),(992,3252517),(993,1013420428419604630),(995,3350821),(996,3186983),(999,14352044320389790793794),(1000,14499618272979467206722),(1001,1783483730447679532),(1002,14794766178158820032578),(1003,1819512527466643500),(1004,1842030525603495980),(1005,14942340130748496445506),(1006,16644374625),(1007,15385134061506068627506),(1008,12886278269),(1010,2531609),(1011,3121461),(1014,7674714822309720457352),(1015,8117414156583860076691),(1017,17047691432),(1020,3547447),(1021,14757962780698666025018),(1023,3350845),(1024,1531274456747122755),(1025,129202415255684),(1027,3547457),(1028,3252551),(1030,2150183033198643116711202311913476),(1031,3285317),(1034,3318087),(1035,31133566489239492302766102),(1036,8634089656273022886021),(1039,3481929),(1040,3514697),(1042,92368775725188),(1043,1026900988382969956),(1044,136904768675993),(1045,900800198816596040),(1046,954843394345042004),(1047,864771401797632064),(1048,1134987379439861884),(1050,16040517807),(1051,108202919607636520111366182),(1053,3514709),(1055,1148541614534877334),(1057,963870386419851397),(1059,17282053251296826546188019068156821526),(1065,2555846082366163931527589801771038),(1066,1143994578694602878),(1069,981902380337037398),(1071,819735405523927094),(1072,684627416702812184),(1074,3514711),(1075,3449189),(1076,3481957),(1077,8523422693281852891271),(1079,3383655),(1081,3449191),(1082,3481959),(1084,2941239),(1085,1008886589873487968),(1087,3481969),(1088,118757524684933),(1091,15237560108916392214578),(1092,810728206269186100),(1093,981897982155816976),(1094,574473094970082794893888102536),(1095,7084373967159050666048),(1098,1134992872366907445),(1099,1022571721747150195846537592854),(1102,419245489656327940694835022079388746301444),(1103,1117012568181407864),(1104,9150409303414520447096),(1105,933433389199311043900706537479),(1107,1044962120432017577),(1108,170159130148033017363185223364170981023764),(1109,20771378191898562058808354532296720404),(1112,3383679),(1113,103669742742809814099181590),(1114,21103725755664602793293956060455157782),(1118,7121280982050014674960),(1120,77077507516138492727468191),(1121,136902687924377),(1135,1022566885453503851782761398294),(1140,123314344747336099095494722),(1141,7932964725840985636894),(1154,69125028087449841710086479250392236105),(1160,2454463747326441678224943078383636),(1172,8744783632612264747156),(1177,972888030699503751),(1189,9335079442970970398868),(1190,140203236532431),(1191,20106967018098211150423496877444112404),(1192,93091014604860055328292869),(1193,963886881912594521),(1194,257522056942897136030431387656),(1195,247610980104290664207699984388),(1196,9335065932722111774748),(1197,12618036865012607426579),(1198,2109620692288900960889202582781972),(1199,19608019702233996569353263451172159508),(1200,255043456596755788029891911700),(1201,136354877857879),(1202,886400735498763035597402202185),(1203,693282995252875096854754394120),(1208,8486403092793753395252),(1222,140203706294487),(1223,9408839382274747580574),(1236,972888032712794247),(1237,65969876167093161339265914265216925700),(1250,122407650373614628820762655),(1263,1026919679208005684),(1265,1144039658134380649),(1266,9298122900031526633561),(1267,1026920778719633462),(1269,8412616104406569263134),(1270,138552693751892),(1271,125357748330601),(1274,139654889152577),(1276,1116972980930379896),(1278,1135032458745421929),(1280,12618117933655130808342),(1335,123709958062173),(1336,36573843362474464582762518),(1337,1008923978503233625),(1338,12544457057050414456914),(1339,1148546560793501868),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,12618009843414641926169),(1343,11363577188362450542617),(1344,1148536666665377990),(1345,3383639),(1346,103669226351078687398985736),(1347,3383607),(1348,19607897943394122334570776875350802452),(1349,2393542236369772647757286555721750),(1350,631425893301551731556127842454),(1351,30225580658762184805892100),(1352,1013428127551529110),(1353,693272719272588296476533399572),(1354,1148524020133838998),(1355,1026940575633997924),(1356,19608019699756604890786126845876289553),(1357,12617996333166656643094),(1358,93696104730989123407880214),(1359,93694961032856553415680031),(1360,31133234447846165530722324),(1361,138555109081153),(1362,103366367693365725098336287),(1363,139654017376430),(1364,93089501971846011145134105),(1365,11363568183911840456729),(1366,136351589564536),(1367,12147720312),(1368,977347096280104984),(1369,136901278269492),(1370,2810197),(1371,1866130252360779871084523250941964),(1372,972895730301067417),(1373,12654862798066708676628),(1374,138555109671032),(1375,1148541614803320991),(1376,136903694819497),(1377,1008925071840641096),(1378,140202632290463),(1379,2941271),(1380,1324087980348203017),(1381,7969813187891493929014),(1382,13134550210373355077668),(1383,140200014766230),(1384,3416405),(1385,11363739315200122454036),(1386,7084117225690567483415),(1387,9408974485313551302686),(1388,3449173),(1389,1866192158128120523177374324523020),(1390,1121520016703086742),(1391,8006751703237483102272),(1392,9371923354684687646792),(1393,1053948428160475305),(1394,7822288786995836600404),(1395,8117540287063462060180),(1396,16711483489),(1397,16711122996),(1398,9150274193224595308596),(1399,16979525716),(1400,16979230772),(1401,262470492037476332793191841836),(1402,16979525684),(1403,118209782292615),(1404,109959216431156),(1405,968384434159108228),(1406,140200685994143),(1407,3088693),(1408,869295344739147911),(1409,9408852893621573304462),(1410,139654620700759),(1411,1053947328648847525),(1412,3416373),(1413,10367340416192292995092),(1414,136904768757975),(1415,1785062519713513823478733091405844),(1416,2924885),(1417,2109620692289638961272484285153300),(1418,2109588501919387212659114977165320),(1419,846786653651262990050518048787),(1420,9297843613625530097688),(1421,139102986403949),(1422,8560113501852780404871),(1423,693273021061321329719944331281),(1424,139654620708929),(1425,12544182333623511703572),(1426,1040442026653720711),(1427,127005875314838),(1428,999920078253432979),(1429,36572293687334791498874900),(1430,9371635123209427206198),(1431,139101174366365),(1432,129205569724561),(1433,123158188236896),(1434,7822320290747717984280),(1435,2924887),(1436,16712007769),(1437,972863841443577989),(1438,11363568181163262910484),(1439,3449175),(1440,2096542207671053905721006649448592403062715895584928088068),(1441,28317910111549796070677938874462989585784925896708),(1442,9298226493818341236872),(1443,11363464596172743024676),(1444,140200014766233),(1445,130307430424748),(1446,103064763441275221303656456),(1447,103064763441275221303672900),(1448,9150454357554480742416),(1449,93696104730989123407880230),(1450,11437553318590417379366),(1451,1139539361270186141),(1452,2810167),(1453,102762273731957281459183645),(1454,9371914347487110922366),(1455,138548666441752),(1456,136899399000088),(1457,8412616123095850721344),(1458,981901280825409620),(1459,106115624206397),(1460,1026920778988101686),(1461,102763306790159455443656724),(1462,215427259092119380839597547540),(1463,93694961032856003525468185),(1464,103669742715787666243502102),(1465,954862087519248519),(1466,7896161325634938413108),(1467,11474145060614866092052),(1468,1053948427489239197),(1469,138553498271809),(1470,102762421323925919114084425),(1471,810733700538114069),(1472,103366958002694580072947734),(1473,933434598162037657476048125972),(1474,8191210155471250104470),(1475,1026930674592751688),(1476,8412616116498780954676),(1477,8412616117598292582454),(1478,8634116660276118233255),(1479,11363577185613537116185),(1480,1026930671908069381),(1481,1053948428428943505),(1482,13208400238163494821961),(1483,14610298737421724516418),(1484,1053948428361834670),(1485,99135643847065983477424198),(1486,102763306745121808962527257),(1487,999920078253449373),(1488,1866199586675567090989660689842196),(1489,1121524411662123108),(1490,864791196093325337),(1491,93090424309049696622772249),(1492,314463369482712331315556114457),(1493,2695449),(1494,1148546560122257558),(1495,756683907134595081),(1496,2793753),(1497,1866199586675566982899421140910088),(1498,2810165),(1499,1148546560793477265),(1500,1785067471473744751977227037753366),(1501,99135754527523827993419784),(1502,140203706032311),(1503,13134550210374361784388),(1504,1040437078246555702),(1505,102763306749625409193877524),(1506,631424683637677689901174554777),(1507,103367511405016790554009622),(1508,138552692973652),(1509,693273020434118520414937350149),(1510,7379409246058533036055),(1511,1144031964371361887),(1512,16711483516),(1513,972895729159970963),(1514,67707446857794294348103816),(1515,1925301),(1516,124523196739434889154707524),(1517,2150128559605231334346751075393563),(1518,1076466426565689488),(1519,125732122559049518329397256),(1520,1013428677844263110),(1521,1013430327178879174),(1522,972895730301067411),(1523,9408893426020367376532),(1524,140202833797310),(1525,1148541614467588279),(1526,9372062948129113825311),(1527,292182262422707962826025254932),(1528,869298644079460476),(1529,1053948428361777309),(1530,140202833592479),(1531,6896583826352857004366684597256212),(1532,99437395434389155948429320),(1533,17281748995341499459303909360840900616),(1534,981897982155882520),(1535,5111724360241326109880550195560604),(1536,13208332683068834390054),(1537,2190757759251544668348219971371016),(1538,8486475169635688054937),(1539,108205022599515166275854434),(1540,972869339001831559),(1541,309517654471344368206515503124),(1542,103065279950113134065795094),(1543,1053948427959140509),(1544,1013430876934611145),(1545,1139534415280054473),(1546,12581242475300793319484),(1547,14020088505352483135548),(1548,2924825),(1549,12581165904211053658180),(1550,309516142871316460353938964500),(1551,1013428677844271263),(1552,8634089656273023344775),(1553,1013430327178879133),(1554,8486358058452787724441),(1555,972888030967963781),(1556,215420307399721715249061290004),(1557,1148548762568155308),(1558,102762421323924269040902169),(1559,113643491687322916674248729),(1560,12281241623),(1561,106115624198311),(1562,1053948428294545553),(1563,130305081442477),(1564,127558852329543),(1565,127558851551271),(1566,3088727),(1567,13909268418326325411862),(1568,1053948428294742161),(1569,140200686051494),(1570,1013431976379195542),(1571,13909259411126936551444),(1573,7379517371482253041727),(1574,127558852092039),(1575,9150287690829337960533),(1576,139654620749944),(1577,99135754527523827859202056),(1578,26296534923593984560586772),(1579,12655011427300108050488),(1580,56830784658964547859598668365763633174),(1581,3166850113202627131669033295454382120826470417),(1582,255043456596755788029891960852),(1583,38365811920806453636391324482660539411576364630033),(1584,12952526909),(1585,12953510063),(1586,102762421346446116274118676),(1587,140200686051478),(1588,9150485846462082768921),(1589,1053948427489345695),(1590,1906761930002459846718472539512863),(1591,102763306898245296610058260),(1592,2535568626940742380259387772215316),(1593,1139539361538744494),(1594,102763306749625409194074141),(1595,846786653983331405525146026057),(1596,1148546013588078791),(1597,17114579007),(1598,767599901568822027320432148502),(1599,1071984270166646953),(1600,9297978755151536250903),(1601,9408893441962145054879),(1602,17047715961),(1603,9298185943824139460677),(1604,140202162528415),(1605,140200685994159),(1606,106115154444463),(1607,1139539361538695313),(1608,9150539889658148102169),(1609,860283745827127432),(1610,68916889132202542184505492),(1611,262468981064678267941168398340),(1612,1603340847884836900),(1613,99135754568064471178706952),(1614,1866199586675050582155596822396948),(1615,1866199586675050582155596822380552),(1616,36573843389496063554945046),(1617,1032468592268291441402105470996),(1618,1053948428160475281),(1619,14647012062339038109700),(1620,1013427024415588488),(1621,93696104730989123407626259),(1622,93696104730989123407650835),(1623,106115154305174),(1624,139653748334713),(1625,869299739899117598),(1626,9408956476415150063646),(1627,77078171589914098054824056),(1628,15287907014040200980392813865637978132),(1629,93696104825568014184669206),(1630,1148536666665377993),(1631,981897982156210240),(1632,139654890193016),(1633,6494033123002691993736),(1634,16644923489),(1635,138555109081185),(1636,767558489956262898957153460249),(1637,1013431976446255249),(1638,13134644787616139747396),(1639,693273020434118519865450110998),(1640,7084252332579876970517),(1641,1040453574210543817),(1642,140202632208543),(1643,56494340006368608151984496294695583748),(1644,886400735277397600364078424134),(1645,869298644079050780),(1646,113944505377854945593819144),(1647,2454463747326441660198998019063816),(1648,140202162446495),(1649,13134568226422474448964),(1650,13134550210374026240036),(1651,13134568226422339960883),(1652,107598235323386772811522116),(1653,118757524660360),(1654,9408974489713611079710),(1655,136353804632183),(1656,1148544913472209071),(1657,767558489734897463723427094553),(1658,70730204196258027646017668),(1659,972895730502393991),(1660,84930876147055783683063816),(1661,7708197100478522779962659396091940),(1662,812120101569158100485777981445),(1663,15772401790),(1664,122060219670551),(1665,9297978721614351212598),(1666,9297978736453596946455),(1667,15385071003414905503812),(1668,136354475253856),(1669,138551350796352),(1670,16913006689),(1671,131407076245695),(1672,140203169398990),(1673,65289669010057028514799751),(1674,7895918079571503816727),(1675,102763306749625409193877529),(1676,886400735277397600364078424137),(1677,792726454291046533),(1678,767558491468895913001336619015),(1679,28317776302989068642133190450579977017154502541316),(1680,1040457421293019305),(1681,106115154436265),(1682,1148538315999994054),(1683,102762421323925919113617413),(1684,1148554810150944999),(1685,1076486768202145926),(1686,1076488417469587590),(1687,122608969900183),(1688,16040902799),(1689,1148546560793436317),(1690,1013431976446255305),(1691,1013428677307343007),(1692,1135029164841435295),(1693,138553498476640),(1694,1148541614467629206),(1695,8302025743849005637833),(1696,10367615169857845919800),(1697,16912810111),(1698,972888032578576517),(1699,812120101569158107083049582600),(1700,16912810105),(1701,17047027837),(1702,1148541614803247305),(1703,756690505009897493),(1704,1035941177416278153),(1705,69521536635570077278847113),(1706,123709487833241),(1707,1148544911525994665),(1708,2454463747326441660198998019063828),(1709,12544321949061593341972),(1710,103366958029716727928528918),(1711,118757524668551),(1712,1121515609998917656),(1713,126455112474729),(1714,1148539963723546654),(1715,12148080764),(1716,15033761917),(1717,69288118900981029514072215501398286389),(1718,17047576697),(1719,131407076384942),(1720,1035923583082487959),(1721,1053948426348372113),(1722,19608344260406572436277187413438677014),(1723,103669742931986839857840166),(1724,314465183129844807774209490964),(1725,9408893441963420016797),(1726,1148546562739593388),(1727,255046176716743414041964478484),(1728,255046176938117856474140295190),(1729,99135754527523827859267601),(1730,8191210153272226791559),(1731,8633945524590393647252),(1732,2190757759251544668354817846444052),(1733,7969898756286629200020),(1734,3088695),(1735,9150292209824074612856),(1736,13872496536165005320245),(1737,15287907014040200980392813315747946516),(1738,972870438781919365),(1739,30830043577577798159613956),(1740,262463237744553761983627837444),(1741,1071983720276615337),(1742,693273020434118520415205924886),(1743,2150158272886700134584118252052486),(1744,21763099804354644795244548),(1745,149741523498496407493868425085578671235125),(1746,1121520017173348505),(1747,972895730300936327),(1748,12580949705037439189012),(1749,9408839381174497566870),(1750,118761685901462),(1751,140202833617055),(1752,1906764406487444022121956890583060),(1753,17047486529),(1754,1148548761964372158),(1755,36573400636111996414517279),(1756,140200484135007),(1757,693273020434010430175254290440),(1758,1139540462862344349),(1759,930967483902549332847837503541),(1760,1121520012542263444),(1761,767558489956258394258014412822),(1762,93696104730988573517668377),(1763,93090424327065744601137181),(1764,1008926177124515936),(1765,70126220897290830721892486),(1766,1148544913069760719),(1767,262470492037476332790507159556),(1768,574474001590606476477851811974),(1769,1053948427489362077),(1770,999917878961954963),(1771,711654505246302225),(1772,954873083440341017),(1773,1117009261793714201),(1774,93696437024583479422345241),(1775,7822122094977765023765),(1776,954848886466486293),(1777,1013430876867526809),(1778,1067474069576982676),(1779,103367511432038389324652566),(1780,579414275919322376788329480325),(1781,19608019702233996569393809042360705044),(1782,93090424349583742737989661),(1783,16913006713),(1784,8191336266709196644478),(1785,17614096571487847391846150224063021060),(1786,66498890031625530464845957),(1787,136904970150119),(1788,11437373172956055117849),(1789,16712032340),(1790,16712032356),(1791,1058452028122972214),(1792,1008926177124515961),(1795,8265123243004034785401),(1796,963883583378350217),(1797,15772401785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0453181d5141d 0x28843a48a5f0dba 0x24840c081ef0216 0xb546ca807f1116) (w 0x299c4a18a311302 0x118c1cf839d0292 0xb6452a846d08d2 0x29c4408bd7133e)) (q (w 0x165c34588aa834b 0x1b7453141c986b6 0xf8c30a81c903ab 0x2b043378a0f152e) (w 0x1934236846908c6 0x299c2ee8df084bb 0x14bc42d8749147e 0x2a1c448870907ae))) (q (q (w 0x97452f831f060e 0x42c1328a210c9a 0x24840c080d90066 0x11a42318d9500fe) (w 0x220408c837d08da 0x29c004827b04aa 0x1c045eb899f05b6 0xb6452a81a51376)) (q (w 0x1d3c2f940a79302 0x118c2b285531b92 0x2a920d2c46d08d2 0x250c4dd8dbf187a) (w 0x298a12ec3a5073e 0x118c37385591c0e 0x17ca297c46d08d2 0x11a42318dc90e96)))) (q (q (q (w 0x35b22f9c4f508da 0x158c507840904ba 0x14bc51086f30be6 0x216c2a68e0084bb) (w 0x11b4234846304ba 0x2f5c4cf82d914aa 0x694053425d814e 0x297c32a825c814f)) (q (w 0x29e16c8a55014e 0x288212ec1f502d9 0x3643778d590a6e 0x96c44582fb03ea) (w 0x37144cf898105aa 0x295437983c106fa 0x48c192864d05b2 0xe944a1839f1376))) (q (q (w 0x11a423680a717fa 0x226c3fc8d6d08c6 0x28844cf8537185e 0x1d5453186e70dd2) (w 0x11b40538bfd0c9a 0x2954379846308d2 0x7d465c452f85b2 0xe941cf89431376)) (q (w 0xb54445874914ce 0x14dc077832b1302 0x1ba42c18a21133e 0xdf4342872f0dce) (w 0x11b40538bfd0782 0x18922f9c46308d2 0x2d0c10d82250d26 0x5ac02e806504ca))))) (q (q (q (q (w 0x8fc16a888b03ea 0x267c36b89810476 0x29e46e28cc90606 0x226c44987f90f46) (w 0x26ec19281230e12 0x9ec1d2839f1286 0xdf44f9867d04fa 0x11a423680a717fa)) (q (w 0xb6452a86f308c6 0x32c42f98a630a5e 0x33fa112c5f314c6 0x14be3a18a670bba) (w 0x14f42958a3f10b6 0x17cc5318655044a 0x29c5fe82d914aa 0x896231846908da))) (q (q (w 0x2a2c0fa8b3111a5 0x267c3708a210be7 0xdf438686e30a2e 0x26ec091822514be) (w 0x2ff41d28943073e 0x118c234846d014e 0x48c1be85f28cfb 0x11a423680a717fa)) (q (w 0x306431145f388c6 0x36403583e302ca 0x222c17d8a0f03ea 0x260416a825b0ce6) (w 0x18541e085f3133e 0x89452f82d914aa 0x250c1cf89bb0246 0x11b40538bfd074a)))) (q (q (q (w 0x299c33e846308d2 0x216c2ee8a3e84b7 0x2ff412d851f0a62 0x3444231846d014e) (w 0x37ec23482d914ce 0x1a2c1128a5f0e86 0x1c0437c8dfe814f 0xb6452a80a704b7)) (q (w 0x89452f86dd14c6 0x37f416c8a550c9e 0x5aa053c22514be 0x1e8c0b4422583ea) (w 0xc4c6b8831485b3 0x11b60858ca888c7 0x29e34380a70e71 0x35b22f9c6e914c5))) (q (q (w 0x1b7452f467d814e 0x10ca33eca630cfa 0x1d0c33e46858812 0x28fa053c0a714ce) (w 0x4ac46f467d961a 0xc2436c86288d27 0x15e02b8c088df3 0x9ec13b866b05ad)) (q (w 0x1d345334277814e 0x4f407e817c85af 0x40c07c83da8e97 0x16545cb417982f2) (w 0x179451f488b8b12 0x16b430743b18762 0x234e3438c7e9157 0x1fe40958cbb0c51)))))) (q (q (q (q (q (w 0x237e4488a831136 0x29c4ea874d19fd 0x299c3a381d49243 0x19a44f9c6871a52) (w 0x29c4ea892114be 0x1d8c52f49219302 0x260405389d50cd2 0x1a1c02d8645152f)) (q (w 0x17743b28a3e9663 0xb5c05389d51242 0x297a16bc0a713aa 0x141c54b82d70e1a) (w 0x11a459884291242 0x1a1c54b864685af 0x11a412b864288d3 0x297a234c9810d0e))) (q (q (w 0x1ce2283c74d13e6 0x1dbc52f87650762 0x9ec343850714ce 0x248405389d504fa) (w 0x11a416b827711a6 0xb5c13b86451302 0x5fa13bc68708d2 0x9ee04585630282)) (q (w 0x13ba13ec0590859 0xa2431242d785de 0x22c5074289850a 0xbbe295852711f6) (w 0x27521d8c6871319 0x141e05384698ec6 0x298c053875f13a9 0x191e2838a5f0dba)))) (q (q (q (w 0x159447d80ef1bd5 0x179451889430e1a 0xec4510899f0b7a 0x28fc37086e30e6e) (w 0x29c4ea86870c8e 0x28fa3b2c50714be 0x2ce43b2476f8ebe 0x19f23b2c50714be)) (q (w 0x1d9437f8a310c8e 0x141c52f827714aa 0x267c19388fa8cfb 0x275438686e30aca) (w 0x29c4ea867d0ede 0x141c52f86dd14c6 0x29c3a889d48cfb 0x19f633e80a794ce))) (q (q (w 0x2e23b2c0331005 0x1f043e9476f8372 0xeb61d68bf48f83 0x188c5cd86b912c9) (w 0x211453c881f10ea 0x146c26a84fb1082 0x288430a840907c6 0x19cc3708a4b141e)) (q (w 0x295437f864d0cde 0x1cdc2de898104ee 0xec4518850714be 0x19f43438647147e) (w 0x141e0a4831084ef 0x369a053c277014d 0x179439b405b80b6 0x1ce453342778d0e))))) (q (q (q (q (w 0x1dac51f81a50e9e 0x28820d2c70d0d0e 0x250c4cf8a0f18da 0x155c2de837d1462) (w 0xec413b86e30ac2 0x299c51f87370e72 0x1a1c0ea87430eb6 0x1d740ea42778e1a)) (q (w 0x2ef4533464793aa 0x1d743a189d50cfb 0x9dc4dd86dd14c6 0x1b8c4cf42778d0e) (w 0x26ea13bc277063a 0x75413b87430cfa 0x191c34381a511f6 0x26020eacdf7034b))) (q (q (w 0x260213bca4b0cde 0x298a33eca0f0ce6 0x299a401c6dd0eb6 0x146c20489050802) (w 0x28c2469c61509aa 0x29e412d88d30a5e 0xf8c311886310de 0xf2a12dc6150d16)) (q (w 0x96c33e452f814e 0x28840ea8a550a5e 0x19344018a3f0dc2 0x9dc36e8a63034a) (w 0x3bc65141a5834a 0x191a0eac535064e 0x225c3cc41a5834a 0x9de3438bbc84b7)))) (q (q (q (w 0xbca297c37d1bf1 0x4740b34647868a 0x189c11086228cfb 0x3bc1f18ca28443) (w 0x47c06f81688d0f 0x234e077894e9007 0x248608f81290eed 0x328432d86e51495)) (q (w 0x26ec518832b0256 0x17cc13b83b1133e 0x1b9c53389d51442 0x297c53187490ec6) (w 0x17ce51f88fb034a 0x17ca47dcb270855 0x1d840d28a5f0eaa 0x297a2f9c1a514be))) (q (q (w 0x17cc2de81a51c16 0x10401f86f88be7 0x133c2b646f98256 0x62a4a7c60f0c1a) (w 0x1e543e5418b8672 0xe741e547958486 0x27ce2d98dbc93ab 0x292e0d2874914bd)) (q (w 0x110622484410c59 0x297a531c23b0c71 0x250a234c1a508d2 0xc7c1be83a5153e) (w 0x28824a1c1a514be 0x36fc06c82ef1952 0x2c2444882f31b22 0xd144a187f1150e))))))) (q (q (q (q (q (q (w 0xb6c4c083cd0796 0x11a413b89bb063e 0x29c37a8bd7133e 0x28fc2f981a514be) (w 0x28c213bca4b14ce 0x292c53382770762 0x195452f4277947e 0x9a2177c277034a)) (q (w 0x1b1c5928ceb0eca 0x193405385630116 0x28fc1778a5504ee 0x283a053c9810be6) (w 0x69452f80a70cc2 0xdfc3e940a784ee 0x29c0d28cc484ef 0x6962a8879c814f))) (q (q (w 0x3562177c3e31599 0xec637a81f7024a 0x24843bb84130a01 0xfa467484e488d3) (w 0x9bc17288868be7 0x103c66c426f8d06 0x82c03742e59682 0x9bc1728b968ecb)) (q (w 0x2a0c26a80070ee2 0x213c2cd426f90de 0x21442cd42e58faa 0x140427d89210af2) (w 0x11e41e888911506 0x2b4426a84e909d6 0x115c2cd49439126 0x242c633890c88af)))) (q (q (q (w 0xeb44ed4981924e 0x27344d3899f9262 0x133c61082989377 0x79c307873d032a) (w 0x283e05385e51606 0x26fc4ec8caf128d 0x168c2d88cbe9443 0x212c24e87ce9463)) (q (w 0x11e42bc859b1286 0x2b4426a84e909d6 0x248447449439126 0x1bd42fd85bf1ab2) (w 0x2b4426a851d09d2 0x260251fc3d71126 0x27044d98c6f141e 0xc54510892f135a))) (q (q (w 0x173c2808cb30232 0x2a0c37a849d0b9a 0x147427485831122 0x26064498ad109aa) (w 0x4640928caf1255 0x3282510c96b141f 0x4140b7896d141e 0x52c6c24a0f92d6)) (q (w 0x1bc0fa892b073a 0x356424e845b0f12 0x9bc08f88030a02 0x325408780ff0076) (w 0x186417386f506d6 0x2244541889b0f46 0x16f40b7896d12d6 0x13a423c85830af2))))) (q (q (q (q (w 0x135427583ed07c6 0x14741eb889315a2 0x4144b78a0f12fe 0x1c84280410f8c2a) (w 0x3fc51087d10076 0xdac0878c951302 0x1ba44c28c6f120e 0x11e41f183ed147e)) (q (w 0x13a427585790b06 0x186428e84d50dea 0x224c568897f12de 0x4141eb88911506) (w 0x3fe507816f12da 0xbec0188d870385 0x241c053861906d6 0x25b407f80d901d2))) (q (q (w 0x62c3c8403182de 0x32b4171820103ea 0x1ea43c4877700de 0xf8c1f686f908b6) (w 0x2a4c4b3857908f2 0x18a424e84e909d6 0x4ac6f3851d09aa 0x16cc4a540ff8dea)) (q (w 0x170c6b28bce821f 0x16f427a810f12f2 0x36407489071a92 0x1e8c4498ad101fe) (w 0x25fc44c889b0ff2 0x2a0c0958de712de 0x1bd408283d71122 0x3a4483836b0c32)))) (q (q (q (w 0x2b44541803101fe 0x224444c87f90f46 0x25b41eb889b1126 0x5bc4b7897f020a) (w 0x47e11d86488063 0x293a0a5c36d0799 0x5be48d8a39021e 0xf1a0e1c6e9137d)) (q (w 0x1bb44bd426f873e 0x10c440640318062 0x14040b4849d003a 0x17ec00e816c85c7) (w 0x13a444d87a3147e 0x224c56884d509d6 0xb8a218c51d07ae 0x13ac23c8de70af2))) (q (q (w 0x261a171c4d509d2 0x9c43fe4721875a 0xdcc087427186be 0xd3c10e82f8821f) (w 0x25e43a487208fa3 0x494495812b12d6 0x1d92390c1051942 0x14040b48d590082)) (q (w 0x1d9637a87891242 0x14044c38119159d 0x1d9422d849d0b9a 0xfb407f83e312d6) (w 0x1e8c3fc88990dea 0x25bc4488a831136 0x13a4275847912fe 0x2b44390857909aa)))))) (q (q (q (q (q (w 0xec449583d71126 0x3bc082851d12da 0x166a3b2c03112d2 0x2f2c17c820306a6) (w 0x2484425801d004a 0x261c2e6845b0f9e 0x464095896b159e 0xec4495876505c6)) (q (w 0x1e043d186f512da 0x25bc4488a831136 0x13a4275847912fe 0x3bc390857909aa) (w 0xf5c4498ad112d2 0xec628e8031020a 0xb7c30a81a11285 0x1bc3bb84150402))) (q (q (w 0x14040b48d590082 0x2e5c3c489211012 0x1e8c37a85cd08b6 0x11e44488a831136) (w 0xf8c1f6857909d2 0x2b4426a80ef09d6 0x68628e83d71126 0x261c3b2c39f0e75)) (q (w 0x226407f896b0342 0x2a0c44d87a30ff2 0x3bc4bf896f1122 0xf5c4498ad112d2) (w 0x1c842de8031020a 0x15418c41a18762 0x6b44838191104a 0x740128bcb05f2)))) (q (q (q (w 0x3bc4b78921002e 0x24ac095896b0232 0x1cec4c34055824a 0x7ac02a845b0b9a) (w 0x25ac495839d03ce 0xb8c08c812b024a 0x16f42bc83b10342 0x1e043d186f50e42)) (q (w 0x25bc4488a831136 0x13a4275847912fe 0x135428e896901de 0x4141eb889315a2) (w 0x23fa018c7610062 0x237202ac8e30dd2 0x27620d0c8e5075a 0x10146e743b18dd2))) (q (q (w 0x2bf44a3472187ca 0x9fa3c4c14b14da 0x29c18a83950736 0x16242ca8dce8ffb) (w 0x1a0444340f381e6 0xec44c548038d06 0x203c20283ee9013 0x166c425884f0f9e)) (q (w 0x1f6c12747cf88f2 0x9b2127c4050812 0xfbc406880b081e 0x1f3c3918887049e) (w 0x29c615424f88f2 0x1eb605387ac84db 0x202e2c98587172d 0x1caa406c9591399))))) (q (q (q (q (w 0x115a1a6c713069a 0x11e44ab445588aa 0x1c5a22bc4e909d6 0x269219bc575066e) (w 0x213e536880f8dd2 0x248651e85b3123d 0x1c861ef840b0e41 0x116c28081330005)) (q (w 0x39426a83df0e42 0x26cc66a893a87bf 0x256637288f492af 0x273a4abc9571489) (w 0x26e24b3c9b50eca 0x29944e98a6103c6 0x34cc4924981814e 0x29c53689d9137e))) (q (q (w 0x28860978790941f 0x273251fc5730b35 0x173c4ab4a4b8eca 0x29562de85bf0b9a) (w 0x4b60c2812d0f21 0x26944c487651315 0x38e07180f28f23 0x32aa079c6b10e6d)) (q (w 0x2f9c1e34a5f825e 0x29c53b4a67814e 0x9fe053827e94ef 0xe5a546c0a71519) (w 0x29c5bc4397814e 0x2b360538b56952f 0x2fca592c0a71731 0x29c6074b31814e)))) (q (q (q (w 0x2c1e0538b069673 0x31aa5a0c0a71869 0x29c6394b43814e 0x2de60538c8296af) (w 0x2e4a5ccc0a71759 0x29c0064b93814e 0x2eb60538c40801b 0x32925dbc0a7176d)) (q (w 0x29c0084bcb814e 0x4e05380128023 0x78a5e7c0a717cd 0x29c67a41e3814e) (w 0x2f9e0538d7c97af 0x35ea5f9c0a71ae5 0x29c6474bfd814e 0x303e0538d329813))) (q (q (w 0x3082571c0a715c5 0x29c40c4c19814e 0x71605381c49033 0x37a2610c0a71ba5) (w 0x29c5c64c2b814e 0x2e361708886814f 0x24b44c58ac51349 0xf1c3588bf0986b)) (q (w 0x20c261ec3a50e7a 0x2c92620c17b0272 0x312653383cb0566 0x118a5c6c7131719) (w 0x1cf2631c39f18c6 0x2b7a624cbcf1892 0x5dc0bd805d0876 0x31b6006888898d7)))))))) (q (q (q (q (q (q (q (w 0x13aa1b5c36b078d 0x6844804c7381c6 0x34009885e8343 0x320e009883098ff) (w 0x13242628c19001a 0xc601888e0991f 0x37c1f4846908b5 0x349c27484e51002)) (q (w 0x200628e86f509aa 0xdaa64acb25078d 0xb245f84ca5874a 0x32cc4ea8bf1878e) (w 0x1d546f78947137e 0xd8457149d58062 0x23741d283cb078e 0x2492654c8e71202))) (q (q (w 0x1d544ec8947194a 0x224c56884e901d2 0x135428e832507ae 0x32ae3aa8a6c994b) (w 0xc44ea8ca9194a 0x32960c280d093ab 0x26fa654c75511fd 0xfaa658c7650eaa)) (q (w 0x2b445418b7d1002 0xc941eb88931122 0x147437a84d51b6e 0x20063528c0687d7) (w 0x32a41f58cb11bdd 0x27542e585cf0b7a 0x1d9447249d59956 0x2dfc5fe892c980f)))) (q (q (q (w 0x268a66ac0ef198b 0x33d66178cd98eaa 0x33fe2748ad11126 0x1bd426a8c0719aa) (w 0x3bc66c4cd58a3a 0x224c56884e91a4f 0x3354654832507ae 0x27542de851d09aa)) (q (w 0x3bc6238c2e99ab 0x34ce4c588e7188f 0x311e4d28c471201 0x2b4434a8d9f09d1) (w 0xc7c6c888a31126 0x23fc4718c0705b6 0x1bd428e8d3303fe 0xb245984c0789aa))) (q (q (w 0xe7c1e583c71acb 0x35b60778b7f1312 0x172c60383eb19fe 0x34cc6238cd50b9e) (w 0x1bd426a803113aa 0x2fc24eac5bd0a3a 0x1d544a38789074a 0x2b4444983d7020a)) (q (w 0x135462480d909d2 0x228a3c4c5bd0a3a 0x241a451c2db063e 0x24ac4b480f517fa) (w 0x290c3638a1297e3 0x224c5688b7d0eaa 0x3d46df8a0e980f 0x2fc460387551346))))) (q (q (q (q (w 0x16f428e86f509aa 0x3644ea87610f12 0x2c0414c8b0297e3 0x26fc39e82d50282) (w 0x290c6df83a515fa 0x4143aa89a3128e 0x13a4568889307ae 0x13543c4876117e2)) (q (w 0x27542de851d0dea 0x228c00142999bde 0xa6614c8c848f13 0x224c6248ad114e9) (w 0x147426a810507ae 0x2c061b48a7694eb 0xf1a5f8c3cb079a 0xb3c5928c0794ee))) (q (q (w 0x29d45f8cbf10592 0x303c451896a94eb 0x31d422d89070006 0x224c568869509d2) (w 0x4144c2896907ae 0x5740ff851d09aa 0x33561cf83ca8d2b 0x33fe56888931b21)) (q (w 0x2df255acab51701 0x1b1c5078a1319fe 0x33fe52180d901ea 0x36fc6b8c765137d) (w 0x33fc2748ad11126 0x1bd426a87551346 0x16f453a86950a3a 0xa642e185cf0b96)))) (q (q (q (w 0xa666f78c8513aa 0x23fc11680e919b5 0xa6406c8755149e 0xc946b842998062) (w 0xf5c642875511fe 0xa642748ad11126 0xa662de851d09aa 0x1a56009801118d9)) (q (w 0xf1c1e682cf14ed 0x29d66938ca893ab 0x33d46544c6d8532 0x31b42748ad11126) (w 0x147437a84d50532 0x186030843a8533 0x3122636ca770e75 0x2492624c5bd01b2))) (q (q (w 0x16f43aa894717fa 0x2a0c1ef84e499b7 0x284c449889115a2 0x290c50786c71b22) (w 0x336c2e785cb0eaa 0x7fc28e86f509aa 0x1d8466c80f502ba 0xa646a480d91892)) (q (w 0x226c3fc8a9e8533 0xa6614c8caa87bf 0x32c2624cbf119b1 0x16f437a8c491b7e) (w 0x14742748ad11126 0x352414c8c8509aa 0x346442942999bde 0x32ae6df88e49893)))))) (q (q (q (q (q (w 0x1ba46b64cb1985e 0x33163748cc499b7 0x2dfa1f5c5cb07d5 0x33d606c8997021e) (w 0x336c66285cf07d5 0xc438c85bd00aa 0x23cc08788da87d7 0x3641f580ef01ea)) (q (w 0x70c3c843eb8c32 0x1d9438c8055064a 0x13a4568889307ae 0x224c65884d50a3a) (w 0x1d841f584e915a2 0x147437a84d50eca 0xf0a0e1c2990b7a 0x43c49343eb95c6))) (q (q (w 0x1e4648080d901d2 0x70c623c6e9188d 0xa6428e86f509aa 0x3bc37289988387) (w 0xdb4116816e9963 0x3644ac80e91962 0x32ac02a416f8e32 0x1b944da40558dea)) (q (w 0x224c1eb8055064a 0x1d840b784e915a2 0x16f428e84d50eca 0x70c01882990e32) (w 0x147437a84d5188e 0xd9457140558532 0x20920b7cafd13aa 0x30640e1c00d0026)))) (q (q (q (w 0x304c30885a1098a 0x2df44b985630c1a 0x25e41eb889315a2 0x8b628e84d5020a) (w 0x311e53b8ae30795 0x32ae4ea837106ca 0xa6402a8761045a 0x1b944bd40558b7a)) (q (w 0x15614c80551956 0xf1c0e3834315c5 0x249c1b985b3165e 0x291406c880f01ea) (w 0xf1c1ca8ae2845b 0x2b8c6464343879a 0xd0c407c36516ae 0x26946df89c1191b))) (q (q (w 0x13a456888930dd2 0x1544c38761045a 0xa6428e86f509aa 0x13543748d3280ab) (w 0xa6402a851d0dea 0x3316372894a9963 0x263a66dc3af0e75 0xde45668cdb17ce)) (q (w 0x24344068cc506ce 0x364374898b01ea 0x1ba414c43678b7a 0x5f4187825e99b7) (w 0x33fe4e38adf0116 0x1cbc01c85af07f9 0x89c12f82950526 0x2f04593888f00fe))))) (q (q (q (q (w 0x1b1c4e38da313a2 0x25b428e84d509be 0x1aca01cc9cf134e 0x18342548171164e) (w 0x368c56f43fd8c1e 0x253425489d10c22 0xff42d085af197e 0x25b437289cf0072)) (q (w 0x1cdc15e86a507ae 0x16f439d87ad139a 0x2b444498dbf134e 0x135428e836709d2) (w 0x2f0412f40398dea 0x368c4aa89d100ba 0x183c25b86e5139e 0x25564b6851d09aa))) (q (q (w 0x22fc08c84c318d5 0x27440638aa10812 0x32fc25486af096a 0x33fc4aa85a10b5e) (w 0xf5c41c881f12da 0x269c39b86a50e76 0x13a456888931b7e 0x273437a84d50a3a)) (q (w 0x18344aa8ade98d7 0x298c12f4955939a 0x274456f81750812 0x32fc25486af0c22) (w 0x31ac4aa85a10b5e 0xe4148829d052e 0x1cdc39d86a50f5a 0x336c4c58dbf134e)))) (q (q (q (w 0x2b44437889307ae 0x13541b384e91066 0x25b42de851d0dea 0x273414c8cb113b6) (w 0x239201cc0550ec2 0x1e2202ac98901de 0x320a14cc51d09aa 0xe21b3c00d0022)) (q (w 0x158c6c540398ec6 0x18c631882428f13 0x255647980ef132d 0x189a531c40b0a01) (w 0xebc6d546278c2a 0x236c07a88e298d7 0x3bc47a4c8396fe 0xebc6784cb19332))) (q (q (w 0x33c6352873c99b7 0x331267fc13714c5 0x1be406d4cc5959a 0xe206dc0ed02d6) (w 0xc9462b46f98bf2 0x315e28e84d50c52 0x239a68cc3ed09d5 0x2fc44ec4d278ec6)) (q (w 0x1d546b387630dd2 0x162c06d84309a67 0x15cc28e86f50bf6 0x1fe462b849d0256) (w 0x2244541889b0f46 0x262a06dc32507ae 0xdbc62344318ec6 0x262a1b1c9d506c6))))))) (q (q (q (q (q (q (w 0x24244b483630eb2 0x17ee69980390b2e 0x25a43b18cab1315 0x17ee69985fb1346) (w 0xeac39b83fd1989 0x102c07143fd8e76 0x2b4441084eb0866 0x147426a88931132)) (q (w 0xfb4020806e81c7 0x14040b481f507c6 0x1e1c092816705c6 0x16342b9880b10a6) (w 0x1be26a84eb0b26 0x1e1e07c810310f5 0x1dc452f818b1441 0xa6417a84eb004a))) (q (q (w 0x135418f88a305b6 0x1fe444c851d0dea 0x224c568889b0f02 0x4ac171418b8f52) (w 0x3fe28e86f501fe 0x11e42b98a5505c9 0x2a0c07f84d509d6 0x1e8c4498ad11122)) (q (w 0x30bc44c889b0ff2 0x27a4195851d0dea 0x255e2de89568f53 0x255c52ac125199d) (w 0x2b4454180ff0f52 0x224444c87f90f46 0x30bc195889b1126 0x1be44f488f312aa)))) (q (q (q (w 0xb9c01c851d0dea 0x24323d4c7550bf6 0x27324abc9251956 0x16f44d987650ec6) (w 0xc2754c478df2 0x214c2e9847910ae 0x62c42645d38ae6 0x15cc2e9845510a2)) (q (w 0x2b4426a851d1146 0x32ac4e6418b9126 0x7fc0c5846f10af 0xb6c18f8a4302ba) (w 0x215a62bc89b0ff2 0x226c3c08c571bda 0x311c6c8831f05b6 0x1ea437c89791486))) (q (q (w 0x17ec01c851d0eaa 0x304141835e8f53 0x1ffc3de821105ba 0x21440b682f505f2) (w 0x115400e80250042 0x174c27584990946 0x1e8c3c0878f15a2 0x250c44d88930002)) (q (w 0x13540778c2f0656 0x17ec01c851d0dea 0xaaa010c7a90bee 0xd3c3e48793048a) (w 0xb7431983bb076e 0x127425184a11096 0x5b417a832905f2 0x9400082e50b36))))) (q (q (q (q (w 0x844a18479003a 0x2b4443781fd09d6 0x224c44887a30f02 0x3bc617832b1136) (w 0x1bd426a87550342 0x17ec01c85730a3a 0x239a000c7a90bee 0x250a010c8db06c6)) (q (w 0x2a0c171806f1a32 0x224453887a315a2 0xcac092889b1126 0x1bd426a80ef185e) (w 0x17dc2fd80390a3a 0x82060c5cf0f52 0xc400080c10ec6 0x24bc56289a68003))) (q (q (w 0x3043b289ba8183 0x1ea42de87630bee 0x23943b288e68183 0x4940f68d588343) (w 0x6820fec6f50656 0x3d406081fd0ec6 0x17ec2de851d0002 0x242c1b189a68003)) (q (w 0x303c4b640c192d6 0x34844e841a1920e 0x2b7c3ce89c683fb 0x1d941fe890c8423) (w 0x3040d08755141e 0x1ea401c85830b7a 0x298a0d0c7630002 0x5c3b841338266)))) (q (q (q (w 0x24aa122c88f01c2 0x26fa141c96b075a 0x2b5a155c9a71956 0xa0c15589bb03c6) (w 0x1d944b642838bee 0x1d944ec42dd92d6 0x13e41228b268653 0x368c099843313a2)) (q (w 0x20e41eb8a83103e 0x2d8c5fb80e31066 0x2b7c25b86e512ce 0x183430786a50ac6) (w 0xaac19487650e6e 0xa0c2e78b9705ba 0x16f428e86f509aa 0x1ea42fb85730b06))) (q (q (w 0x3d4000815d03fe 0x6842ca85970bf6 0x271a000c7630072 0x221a071c91306c6) (w 0x1db438b87cb0c62 0x13ac07b80e50532 0x14041c6838908f2 0x4d454f82e50612)) (q (w 0x1bd43aa818b0b9e 0x1ea42fb80390ae6 0xb6c26a88a3063e 0x226c3fc82fd000a) (w 0x2244541889315a2 0x17ec28e80011b22 0x221c30e82228267 0x1ddc3b487170f7e)))))) (q (q (q (q (q (w 0xd240d583571442 0x2b4c17984eb004a 0x2b4409980f50b2e 0x224c44888990f02) (w 0x228c16d80051136 0x417e8d91063e 0x147437a84d50bf6 0x3212000c0390ae6)) (q (w 0x68600081338e32 0x40d086e914d9 0x9160c983ea8357 0x1d8c4e08c8d13b5) (w 0x40d08a6d130e 0xa665a784ea8507 0x276a16ec6e50f21 0x2a0c07f82dd0ec6))) (q (q (w 0x22643fc87a315a2 0xf5c44d88931122 0x240406d8325148a 0x68453689ff0072) (w 0xf1a06dc2830002 0xdf44ed822d0c8e 0xb7616d8a9f08de 0x1cbc2b1848509a5)) (q (w 0xd14306860f1682 0x37b424a82f313b6 0x25240c585d301ea 0x1fe43c08ad105ba) (w 0x228c16d889b1126 0x6ac4d28d91063e 0xa0c06d86f9148a 0x261c4ff81a114da)))) (q (q (q (w 0x16f401c85830002 0x1aca000c51d09aa 0x32cc18a40399aae 0x32820c5cad501b7) (w 0x319a0d0c12b064a 0x25ac4b68ca10232 0x12bc39b41ab820a 0x25b40f189848507)) (q (w 0x3e40bd42dd92d6 0x187419b888686bf 0xbd417989510eee 0x1d54404433789d6) (w 0x33621ddc1ab17e2 0x6ac1f5c98b1956 0x31ac64a41ab8776 0x4d449585e5074a))) (q (q (w 0x25b44b48ca10232 0x32621ddc10512f2 0x1d541d844998d6e 0x1ac439c43b197e2) (w 0x128e2eb8cbe8943 0xeea0c8c1910389 0x43b081ab0762 0x40d583bb07d6)) (q (w 0x2b3c49d41ab8ec2 0x1d8c0d541c5824a 0x11343388b4a8357 0xec60458563089e) (w 0x1354202872118e5 0x115a1ddc5890a3a 0x4640e243eb804a 0xcac0d08ca11366))))) (q (q (q (q (w 0x1d840d5800111e6 0xb7e16f8ca4838b 0x26cc3aa81e31485 0x273408c8ca1063e) (w 0x290c5ab83c48b37 0x2e643aa8273059e 0x166c4bc89cd073e 0x221c30e824e8bf7)) (q (w 0x13ec01287230b0e 0xbcc63a84e909d6 0x2a0c52180d915a6 0x32ac2b4878115a2) (w 0x364444d88931122 0x17ec4d9831f05b6 0x13d426f89cd0b36 0x147437a870509aa))) (q (q (w 0xfaa127c97913d2 0x13ac27482f5066e 0x7143b1824e87d7 0x71600081ab0ec2) (w 0x31d4127ccab11fd 0x2104473802115a2 0x135465083750656 0x15a6018851d0dea)) (q (w 0xcac4738c6711c9 0x49408c818a8b37 0x1cf22fdc0c10317 0x17ec01046319a62) (w 0xf5c4498ad118ea 0x42b481190b36 0x14740d5803109aa 0x62c12788e68043)))) (q (q (q (w 0x42b480210556 0x912010c1ab0062 0xeec27442459662 0x236c6418c7507d6) (w 0x17940f38c6b048a 0x2a0c46e861b09f6 0x4bc3fc878115a2 0x224c4488119026a)) (q (w 0x144738ca11136 0xc7c16d8d911146 0x135401082fd0342 0xb9c000851d0dea) (w 0x1d8c01881c50356 0x16cc6358cc48043 0x72c2d880108063 0x9fc5e582930176))) (q (q (w 0x2cc40c981950792 0x31ac0f3873d096a 0x241c2f283a51606 0x223a05dc96d1256) (w 0x2e620f3c13b014a 0x32fc0f38a8d1bca 0x24341fe85e10bae 0x283c0f183ad101a)) (q (w 0x33120f3c2dd0182 0x1794406824581e6 0xd8c49889d913a2 0x1e24071840912ae) (w 0x4d454180bb09f6 0x364465088910232 0x3d43aa81e7063e 0x147437a84d501b2))))))))) (q (q (q (q (q (q (q (q (w 0x7140d587610002 0xb3c1e540bb8042 0x1a6c5cc40e3873e 0x175c4478cbf151a) (w 0x24341fe81030bc2 0xb7450781e3101a 0x2fda0f3c0c103ce 0x1adc311424f8dca)) (q (w 0x273a149c61506aa 0x2c9c4e843558dca 0x20cc54184fb0812 0xe439c43bb849e) (w 0xca41bd80398bc2 0xaac0f189d5073e 0x304c251860c8653 0x276412785631a9a))) (q (q (w 0x21042c18ad10652 0x1bd426a837508ea 0xeea1ebc2dd0a3a 0x38c4ec8211085e) (w 0xaac1eb81191732 0x13540f381a705ba 0x2a3a0f3c51d0dea 0x13ac0128285066e)) (q (w 0x2b4456982f309d2 0x224c448812f0f02 0x36444518ca11136 0x1d540f3831f05b6) (w 0x147437a84d50176 0x6ac17387610002 0x840ae81ff038a 0x16cc6f28a8c8043)))) (q (q (q (w 0xc62f280308177 0x131c0d5c4cd06cd 0x16cc12241c591ae 0x863b1802083cf) (w 0x31fa0e1c0110385 0xe5413f42118022 0x843b08a44848b 0x4ce099884e8557)) (q (w 0x328408c812501b5 0x6844e081330656 0x276c01080011202 0x1e7450a40db8042) (w 0x8409941a195c2 0xb761f68dce8267 0xd0c3aa880f14d9 0x261c650831f1382))) (q (q (w 0xab45ab433793b6 0xf8c54743bb8686 0xbcc2758025050a 0x224c3c08ad115a6) (w 0x3644451812f1136 0xeec4e0831f05b6 0x6843aa8a6d045a 0xaac2fb83370232)) (q (w 0x13544ed80db0266 0x27fc4c380010a3a 0x13a2000c7630042 0xa9c121402194de) (w 0x4ce33588a681b7 0x3fa0d0c24d0625 0x1b9467a40ff864a 0x1d24000422d91c6))))) (q (q (q (q (w 0x1cc09f81768003 0x64609c81908557 0xf3419bc2cf072d 0x2b8c5a143d7878e) (w 0xf5c1b8836507d7 0x9161cd82448947 0x37ca1cdc5631351 0x3b43bb456987ca)) (q (w 0xf8c171459b81be 0x18542f945fb89d6 0x366a2f9ca7915a2 0x5da30dcd21154e) (w 0xa14111463381b2 0x1be6372810e8c8f 0x167238bc76313a5 0x1676000899d0eaa))) (q (q (w 0x2ce23c7c5b307f9 0x22423c8c3431aca 0x1e7616d8d911006 0x305205dc0bb1731) (w 0x1ea663a859706b6 0x19fc1b1891f1302 0x274c3a48a650d06 0x135437a879d0ec6)) (q (w 0x428e897f0b3a 0x2e045638c008003 0x19a46e586488b3b 0x248c07488fc8f3b) (w 0x1ffe2b08ac08f7b 0x1a2c30a871d1701 0xbc6178862c8e3b 0xc4c12f82910f59)))) (q (q (q (w 0x4ec36e88309013 0x348c592480d828a 0x212e23c82e4901f 0x265c27587ff1711) (w 0x2fbc420858d15a2 0x1b7c26a86ff029e 0x16f44cd811915d6 0xe7c39d8d57062a)) (q (w 0x215e2d1889e909f 0x223e26384cd113d 0x13542758bb11525 0x24be16a88d49147) (w 0xb924a1cd770c51 0x1214307495787d2 0x1ef41018ba09303 0x2df24ddc8fd1246))) (q (q (w 0x18b24ffc4d5156a 0x21941714a0f8d46 0x1fc43fb8ad10f42 0x5dc03f89f89443) (w 0x10844464a638556 0xaac62044218cd6 0x19a43588d288557 0x1fc039883094df)) (q (w 0x1ae635c843294e3 0x2194387862911fd 0x100443888770fbe 0xc1a387c6150df6) (w 0x8ec1324a8d99ce 0x2a9e12a8d1a9527 0x2122563c7f1060d 0x8fc42342d985b2)))))) (q (q (q (q (q (w 0x8f431a48478826 0x3640c046358d56 0x18546018d8900ba 0x264426a899b12e2) (w 0x26842b28b891332 0x1c744cd4ad58002 0x2411c471d8cd2 0x2e0256bc28f0f3a)) (q (w 0x26444cd8971150a 0x167410d8a9292e3 0x99a2cec4d5102e 0x4a549c26515ae) (w 0x139256bc5a30b62 0x6c2914adf9836 0x102c542452389d6 0x365a542c70319fe))) (q (q (w 0x33e40b54ae1807e 0x2d2e15e8acc964b 0x2a8a5a7c5b30c19 0x3142551c7190002) (w 0x455189d717e2 0x2a8e3718001155a 0x29aa556c75113ad 0x1c946834bb18e9e)) (q (w 0x215e2d888568e4b 0x30562eb85e1113d 0x291a392c7251081 0x8045d04c1b8dbe) (w 0x311e3a18a589883 0x290a62bc7431425 0xf8c56f4c738e86 0x32563ad8a1298ff)))) (q (q (q (w 0x1672650c75b14d9 0x13544cd897100ba 0x16765c489991322 0x26843b5866915a9) (w 0x25c64c8851b0002 0x146c3c88b7f109d 0x44d087ff1322 0x24245bf88a8909f)) (q (w 0x29bc4ea83451662 0x2624095871d0b3a 0x262c4b888e3109e 0x264428d875d0d16) (w 0x1b7c3ff89991712 0x26843a189a509aa 0x1d6c4cb459d8002 0x2a8c4d1859d0e3b))) (q (q (w 0x27fc3928b808b3b 0x16bc34a47258c2a 0x1b742ce484f8b42 0x16760008aa31342) (w 0x205c4208ad105d1 0xf8c28d84d51702 0x18c0b442e98c2a 0x36544068dc092e3)) (q (w 0x159406c80f5124a 0xaae10982aa901b 0x29c227dc40309f5 0x15940bf8dc101f2) (w 0x114c252842c9547 0x4ec413444f889e 0x15946ca8dc11abe 0x36407a8cb11236))))) (q (q (q (q (w 0x6445314ad585ce 0x8bc1fc862c8323 0x20ec1714a638ce2 0x1f8c3f58a830f42) (w 0x1e725c4ca7f05c7 0x4ac5c4479d849a 0x4e46ca88309713 0x295a652c565027e)) (q (w 0x339e11d824d1802 0x33d633486731415 0x2ee2037c49d00dd 0x2a162058a85007e) (w 0xf8c26084090531 0x1994399429989aa 0x34663fc8df899f3 0x13aa691c68b1b11))) (q (q (w 0x94291461d8c3a 0x148e3c987bf0446 0xc24694c2a70725 0x1d1c5344d339bf2) (w 0x27fc38f86228e8f 0x29e430a83e305d2 0xba626a8b811082 0x2e1238fc0011579)) (q (w 0xe43b24b858752 0x1d0c5358039873e 0xb9c3c8834306f6 0xb3c5bc4d4d94d2) (w 0x1cea5bccafd0bca 0x314c46a43c18782 0x8ec12f805d010a 0xf041e5837d061a)))) (q (q (q (w 0x2fbc2de85cb0e42 0x251409a8aa505be 0x207c17b821b16f2 0x20e43fc87811506) (w 0x31d42cb883d1066 0x248c1bd834501ea 0x1d0c535836313aa 0x35344de8cef05b6)) (q (w 0x27dc17384d509ea 0x1674534871f11fa 0x1d6c52047218002 0x453487211acf) (w 0x2dcc5bc815a8e43 0x31441b189d506f6 0x1f0c3638d4d19d6 0x13d426f8a411562))) (q (q (w 0x28440458a6905ce 0x1674390875b11fa 0x1c8638f800114d2 0x2e825bcc1f511a9) (w 0x46284d6d83da 0x35366a689bc9ae3 0x1c7c5348daf1ae1 0x1fe45b74d718002)) (q (w 0x2fbc5d0883d03a6 0x49407784d509d2 0x35ce2eb889e96df 0x7b45d0831d1a99) (w 0x13541b189230b2e 0x29a4628812501de 0x1c7c0008d71128a 0x29a46b3859d0e42))))))) (q (q (q (q (q (q (w 0x466047218002 0x2dcc01c815a9a9b 0x36bc1b189d506f6 0x5fc3638ceb1a9a) (w 0x2904508808b0e3e 0x147c28c851b11fa 0x13d426f87210a2e 0xe62ce82e70002)) (q (w 0x29fc2e383e305c5 0x379c03784e88e3f 0x2a0c3d0883b0c52 0x1c7a037c7e30fd6) (w 0xb6c38180ef09aa 0x7dc0b3471f8256 0x1d743a189da8e43 0x359e334870c9a9b))) (q (q (w 0x35c609d81451055 0x348a12cc259062d 0x35de67a8ba307c6 0x1bfc30a8d071209) (w 0x1a2c386866913a2 0x271c4e78b630aca 0x1b7c6a6875d11ce 0x341e01c84d50ffe)) (q (w 0x35ee37f8703136d 0x3624601805d0c65 0x24142008a6c9807 0x13ac4198ad110de) (w 0x1bfc64384d5101a 0x18543ff8a130812 0x19bc527866914b2 0x11ba406c5650e1a)))) (q (q (q (w 0x2a8a6becaa516b2 0x3642e38895194a 0xb6c6be89470556 0x102440689bf0636) (w 0x19a43378a59190e 0x15943ff870d1426 0x135468389d911fe 0x2a4a155c0390b3a)) (q (w 0x19a4126879d189a 0x362430a89d1101b 0x1d744e78b630d16 0x135427a86df0ffe) (w 0xaac077803905ce 0x14bc5fa4a938b3a 0x3bc5c44aa3950e 0xc2461d86289713))) (q (q (w 0x19a43fc8c4d9506 0x2fdc4e8883d1066 0x3bc26a842f05d2 0x186409582db0e06) (w 0x1c0c26a806e994b 0x1794460406f8256 0x74c1ba48c18ac2 0x1fe442087731bf2)) (q (w 0x221c36d87df0f32 0x23044988b6f0e46 0x1c0c26a89d10c2a 0x32fa36dc12b05b6) (w 0x183430985d70992 0x243436d894d1462 0x15840378a7f06b6 0x1d0c4ed8ca5138e))))) (q (q (q (q (w 0x269c00280ef0072 0xaac1738ba50eba 0x148a36dc59d1526 0x2e3c6fc8309054e) (w 0xb8c510834b06b2 0xb6c09586db1712 0x2e943ae89a70e06 0xb9c26a8a93000a)) (q (w 0xb8e2ce82ab01de 0x148e37d86a712c9 0x362236dc6df1019 0x185420489650d72) (w 0x207c36d8a590dfe 0x13ac419883910de 0x1ffc5278c871426 0x1ae626a84f50dbe))) (q (q (w 0x228c41e83b71a31 0x13541f1871f09d6 0x251a37dc32701de 0x29fc62a87e31546) (w 0xe0c545480d81de 0x168c64748c183ee 0x22542f28abf0c22 0x15843a88a6d101a)) (q (w 0x1c0c09588c1128e 0x214423c8a3e901b 0x1f645d088a31b62 0x28846fc8381076e) (w 0x1bec1a8834f068e 0x4ac4068a130e3e 0xc9c35c89bf0e06 0x3bc17189fb13b2)))) (q (q (q (w 0xb9c26a85f70556 0x2732155c0390b3a 0xb8e3ae82ab1a16 0x290a37dc3591a51) (w 0xb8c4ec82ab0ece 0x1a2c07a88a88557 0x282c48e834507c6 0x28ec3ff87910686)) (q (w 0x159412c817e85c7 0x72446d42598ed6 0xb9c12c87911906 0xba408c83e30c2a) (w 0x20363c889188e3f 0x2034454c0f50391 0x1c7e30a83e30e3e 0x2854406c5bd0ec9))) (q (q (w 0x3642cb874317de 0x1fc6ca81811226 0x23b412c81191ae2 0x23065588ac1140e) (w 0x10bc38f86db05c5 0x426a84f51182 0x10bc558471f85ce 0xb8c33486db0e1a)) (q (w 0x135427a871f0dfe 0x35da171c2e70002 0x247407a85971816 0x296c4ea8363068a) (w 0x23dc3b5868b188e 0x13b238fc4d51476 0x320c46d859706b6 0x1b3c0e444ed85ce)))))) (q (q (q (q (q (w 0xd8c64188db09da 0x239416d87431202 0xf8c17384d50ed6 0x2cc44ea44ed8cd2) (w 0x28fe60581c89183 0x230448c80f518e1 0x31cc5228a6f0d16 0x13b61f182e309da)) (q (w 0x1c0c4d9876b11c9 0xf8c38f866909da 0x33d438644ed85c6 0x13b600084ed1562) (w 0x5fc06c805d1629 0x320a38fc5651b82 0x1a2c4808d8906c6 0xf8c30a84d50e1e))) (q (q (w 0x165c46d470f8812 0x239416d870e9183 0xb8c17384d50e3e 0xba408c840907c6) (w 0x300a387c4ed0dfe 0x1c3c479868b07c6 0x135420482e90232 0xba627686150dfe)) (q (w 0x2a0c2de8119029d 0x3644318da51b82 0x2b7c6c486230b06 0x2852387c61509aa) (w 0x244c1b188638e86 0x8745794a6f81ea 0x2fbc17b86350b9e 0x1c4c09a878110de)))) (q (q (q (w 0x24d441e88330e22 0x36bc63a85970f52 0xd8c4ea8913068a 0x1bfc26a8c57142a) (w 0x1c3c1f482db0c2a 0x2b045378619170e 0x23b42ce80390556 0x2ac45608acb140e)) (q (w 0x417184ed05d2 0x7fc01c82ab0b3a 0x91c6b742e38eb6 0xba66218765177a) (w 0x13b639c8d6f0e75 0x1c3e16782c914ee 0x348a08fc11f0611 0x3bc26a83e30c2a))) (q (q (w 0x29be3a18a5a8e27 0x13d417386db05d2 0xae01582389527 0xa9c0e983590725) (w 0x1dcc53f8de70612 0xb6c095831d1bf2 0x1e043d187f90e06 0x2a8e4198a83107a)) (q (w 0x30431186cf0f51 0x186455189c116d2 0x1354275883910d2 0x2a4c3a1859d01de) (w 0xed421783e30e26 0x167417180390556 0x229c22382668183 0xba450a4713849a))))) (q (q (q (q (w 0xb9c27a86db0e86 0xd8c63a89129527 0x26b462b8a151546 0xed42ce84d51526) (w 0x30417180390556 0x2a4e6ab82e88183 0x2752565cc73148a 0x291453f8adf868a)) (q (w 0x26cc18e8c7300de 0x3043ff89e91596 0xb8c07780390556 0x2822037c75b0b3a) (w 0x3072060c8f51186 0x96448d8ba30232 0x30456a87910ed6 0xb8e36f8a3911ea))) (q (q (w 0x2b2e51c876b11e9 0x30456ac66f0e19 0x317449e40c19562 0x246c6d780f50b2e) (w 0x26d451c8a5106c6 0xb8e171866f1746 0x1d0c17186df1595 0xaac2ce80010182)) (q (w 0xb8e3ad806f0072 0x2c5651c87ff1411 0x2da64d987ff1359 0x2e0258ac6df1629) (w 0x26d436d8a470316 0x31d44198aa31506 0x13d452883631236 0x10bc1da82e709aa)))) (q (q (q (w 0x16743a18b150dbe 0xb8c03780390556 0x294454989b4962b 0x13a43a28aa30dbe) (w 0xb8c0778b150b1a 0xed42ce84d500de 0x2e02037c0390556 0x1c7c43b811910ca)) (q (w 0x293c64384090a46 0x1dac334866f14b2 0x290a171ca1309aa 0x230c17185238e9e) (w 0xb8e037803911fe 0x26fc6fc8c6114fd 0x20f43fc87810d72 0x321a38fc0ef05ce))) (q (q (w 0x1c7c27588778dbe 0xe415584d50ffe 0x167417180ef00de 0x235c5f9894685c7) (w 0x163c10681f9124a 0x4ac18e8bef12be 0xb8c291471f81de 0x35ac48242e380de)) (q (w 0x1c0c16d86150b8e 0xca452c834501ea 0x321c33489d5124a 0x1b7c3b58363149e) (w 0x284c1da82e709aa 0x3d414c43299186 0x1b6c52c8791124a 0x230c50982e709ea)))))))) (q (q (q (q (q (q (w 0x139a482c3291486 0xf0446b85bd040e 0xbdc10d826905aa 0x27542c780f5068a) (w 0x326c52c805d0cd2 0x26fc16d84c10532 0x230c50983e3120a 0x207c41e878101ea)) (q (w 0xd8c4928b5b1072 0x81e26a83291486 0xc2415382850725 0x37e453f8b8f199e) (w 0x1c0c16d812b063a 0x1e8c3c086b9137e 0x2494275883d0ff2 0x13543ff8363190e))) (q (q (w 0x23fc07783b505ce 0x29b436f8a4f040e 0x1bc01c82ab05c6 0x2a4c53642998b3a) (w 0x1cec1d289468653 0x1c7c1c9c5bd0b86 0x290c19489bf0e06 0x293c10388ff0532)) (q (w 0x1bc1718a6d0dbe 0x1be01c859d0556 0x81e209840f1b9d 0xe4560875d138d) (w 0xa66037851b0a2e 0xba4155cc571429 0xb8e560870d0cd2 0x18d4194c23f1b31)))) (q (q (q (w 0xb7c4378b8d061a 0xb6c45788a50ff2 0x1dd4066882a85bf 0x97c3eb807f00e6) (w 0xf0611d823d047e 0x21d409682070c6d 0xf0418687f50fee 0xb7c395834d0e22)) (q (w 0xdf453b8281052e 0xf2c1f48b91026a 0x3d42cb81c9126a 0x244c1a28daf0e1e) (w 0x315c50a836313aa 0x18541718b6905b6 0x19bc67a8b870dfe 0xa6450388ed0cd2))) (q (q (w 0x1354560870d0182 0x145c01c859d0002 0x147c0ff851b0a32 0x230c47f40c180de) (w 0x1bc28f80c113ca 0xe627a84df0072 0xc42037c2d104bd 0x9346cd861b057a)) (q (w 0x72601f843a8183 0xbd422b802509d5 0xbca14ccb0915a2 0xdfc1a388470006) (w 0x1f7c22d87d50ff6 0x1c6426a8b090be6 0x167418d82db0072 0x2d641ba42df8c2a))))) (q (q (q (q (w 0xb7c56342e388de 0xb7e2ce831b05b6 0x21145dc881f0391 0x13a20e4ccff0816) (w 0x2b446f684eb12ae 0xfa416e43c19612 0x5e449183510b8e 0x295c3358421111a)) (q (w 0x46427c87890802 0x2d541838a5f008a 0x18641e087f110e2 0xb6c4fb84d509be) (w 0x173452083850116 0x943e741798b92 0xbd427584e90a02 0x2c2456888651bda))) (q (q (w 0x135418387f10fee 0xb2c13f42dd85b6 0x22cc1ba440185a2 0x25140a0819088af) (w 0x16f41fe8a6b0ba2 0xe0c16f41918b66 0x2df42b984550ba6 0xe438c859d09aa)) (q (w 0x29ac0f38a57156a 0x16f44fb803909aa 0xb7e00089231482 0x116459380d7033d) (w 0x1314264889f0d66 0x160c5088ab10c12 0x2d2427584e907c6 0x1cec1d383ab0e6e)))) (q (q (q (w 0xff647e8a410f1e 0x11be58986d705ed 0x17241c283c1158d 0xc6c16d84d50b9a) (w 0x20f43fc8c7c8783 0x183455883e309d6 0x139e16d84d50b66 0xf8c41d8ab10041)) (q (w 0xb7a010c5c70fd6 0x72400188510ea2 0x12dc55882db0636 0x183c30689bd19de) (w 0x3d449185b30322 0x167426a84f501b2 0x16f447e89f70072 0x1cba001c0011482))) (q (q (w 0x1b140b986891012 0x183c30684b7164e 0x227a0b9c7370d4a 0x5cc0e4c5a10b5e) (w 0x368c6738a570d5e 0x1cdc352800109aa 0x1684254889e82e7 0x2ac4609860d0c22)) (q (w 0x5ca16fca411422 0x43a88a6b077a 0x1b5c3608d88877b 0x86c1de82f3077e) (w 0x135416f83e308de 0xeb44a281f10e6e 0x248c1a8873b06fa 0x29043a88a6b0f1e)))))) (q (q (q (w 0x21bc43f800111fa 0x20cc41c88070f02 0x29ac1fe83bd907a 0xe42ce84d50ea2) (w 0xff600180010b7a 0x248c1a880211bd9 0xf0453584e70043 0x26f467782db0636)) (q (w 0x135427a800307fa 0x27dc01c87190b3a 0xe0008a410b7a 0x128c6558bed1289) (w 0xc459043c193ae 0x6444de8135128a 0x406c80f51246 0xef427541918232))) (q (w 0x13543e18a1107c6 0xf040c881190b7a 0xef600088fd1482 0x2ac41fec4b70865) (w 0x248c2d98b4f0c1e 0x171c41c8351103e 0x237ca4109d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,22655159935895276656996770261711749129837555679254),(2,1491011),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(16,12455149255128327020148656266719023770881084661643310537048084),(19,126033025614159698469126149),(21,574473093641755076055350427813),(24,77078356066331244790726804),(28,9297920179767735935061),(35,108203214755541699262603271),(42,6715425574331791884309),(43,118758464233607),(45,118761685573767),(48,812120101089506725772310749191),(55,6383334649111002620040),(62,7969916788280344584325),(68,1117003217701371920),(82,544759511306613043529272934533),(83,1040433780048076967),(85,389300641935207681905832873525591345864708),(87,3189150858733424164177580376726053472253952017),(88,6493970066010503446663),(92,69521425955105635424600198),(93,77078356066344438930260116),(96,9371986446864738492566),(104,130869245464505973024653331),(106,126035018231857714196570165),(109,1324114369768120326),(112,124824616379946375282081811),(113,1148524020133896361),(121,140203236507823),(127,39190326541199315507580780537013566795643286134804),(130,1376313),(135,9335079445720085012628),(141,693273021504043187489376247827),(143,6288121451133017772724770960719894),(150,1062178850868924119162109984787),(153,1040442028130230441),(165,139101174407344),(167,103366958029716727928627222),(168,11363464596172743024660),(177,129659360333134167904780296),(183,1148557006153785503),(185,83235448299542010181861716913360472785203348539965526442529488552381880115248),(188,459511865430891310850558442993857902456107767763954274917644281652054889249284116),(197,55313005218724215127220247),(200,23112760238981733465087079913319539376958824701973),(203,767561212105432901075004178454),(208,127006345191593),(209,1148541614803255455),(210,968384432145899670),(212,160630060596891669320068071977207424327702),(213,76170628652454438862200956),(220,122060287959175),(223,4381525421418350378097667254435984),(224,999917878961954969),(225,119860593524904),(226,9298172442926566572048),(228,9335169517714511872120),(234,1032467685131204875410242707481),(241,140204712665271),(242,8523409192380991725769),(243,77078356093389130800799892),(254,69218308948382454345678912),(255,548888),(259,2150190460839210870385628521054212),(260,139104127385772),(264,981897982156128310),(265,972870438513442949),(266,1040449724912705686),(267,1040449724912705683),(268,1139534415280054460),(272,881501563393400308432514744324),(273,1315106069726666756),(274,693273020434019437374643249160),(278,626455997190711291417698140181),(280,99517413433477),(281,8707908163811694452869),(283,140202632290479),(288,1324087980348203014),(289,1324114368627269638),(290,106115691372716),(295,6896645723354821273380429553467412),(296,8560329690579020873862),(300,9187491959240171659414),(301,695755551375809803273168797718),(302,693273020434019437374509031432),(310,140203705950380),(311,140200686092471),(312,307041168638452088749129302044),(315,119687567144360528807575596),(317,8301940157311056339097),(318,1035945575865442455),(319,12483674284),(321,140202632405191),(324,13134550210374361653293),(326,126941195826498353548787724),(329,886472666990858475654907199526),(332,38091501579990101703802037423275590603022245445638),(335,130305081458861),(341,139654889799752),(342,106115154436246),(343,19608019637851744244579809760379093014),(347,113260906135695),(363,841827035254919523731119710245),(364,103668635911126749116792840),(366,51016567510848539314426801131046163922950025758663799817134850068),(367,626472622097762058435371270168),(369,160628897400700899896474083688214713065494),(370,2515281263158786803703400460992540),(372,1148544361770180777),(375,107598235323379625314820132),(376,623991905946860888497117528197),(385,11437260579666835849238),(386,123709823844559),(389,6715326459403781218327),(400,693275741697858329887904022548),(404,17614360195764928077432756408097587204),(411,869299743322611871),(414,128150638163960843855085594),(415,846786653540582525608260788249),(416,125359158239381),(417,106115490046121),(422,14020088505352482938909),(426,139101106634816),(431,972863841443692691),(433,140200685936797),(435,1135026966690889852),(437,106115624247453),(442,103367511432038939215175702),(445,1135011022027219100),(455,2576128490155799620174094440783916),(457,77078319028708663815299159),(459,106115691282591),(461,1013420429359128711),(464,108203214782563847118823494),(470,140202833535135),(472,586851588115106511314404843673),(476,15906668685),(477,1139516820879122582),(478,189339731409422703235267953744540947292892050768461847),(480,76473708436860169337102400),(487,1139540462862327995),(491,106115489931423),(492,108311694327940),(493,109411205955716),(495,113944468511401592092008479),(496,13134550210373355151433),(501,869296994207998111),(503,11953940561512800755716),(510,99139628415845147576156228),(511,1026932878649892996),(512,102266461036689),(520,108202698242201285713911815),(522,12027736546106405347334),(523,12027736550504854511622),(528,4685801184391266585330841166086279),(530,29319587378422851043532808),(532,963883583378350214),(533,1035941177416278150),(534,1035945575865442438),(536,105565196853300),(538,138554371571901),(544,8707894637619850805385),(549,16979918968),(551,574473699433001609407595872390),(552,8560262140434176327816),(554,12839492374438441771036),(555,19608019702233996569380298245089411094),(556,1148541614803345562),(557,15053020595190753755202),(559,112709740839044),(561,1035932380182200488),(562,113809252466820),(564,556758779173054506858215528194726961496068),(565,120406322233476),(566,1013427024415490181),(567,104090618381355133791275366114390963147142890521275670267731050516),(569,126034354072504369630814285),(570,36573474445607390108893204),(571,9298127393180827484190),(575,126941195970631135958433804),(584,36573991003988746660413476),(587,108203214755541699263078479),(588,1603342497152278564),(589,7084310912915574169664),(592,140203236245679),(593,139101174309023),(601,16979918932),(613,8117490733720443977873),(627,859452389478821306965801885278929344910903770579320563497117308600340),(630,140203169136814),(632,9334917239159027605525),(637,103370499912668569821438034),(638,12617996333166656798742),(641,10367493556174091501590),(643,968378385771577497),(657,138553498525820),(663,11437841561061196996633),(668,1148548761964232863),(673,1040449725718405270),(686,990909029500002437),(687,977398225181523992),(692,2150158272886700121074969509773318),(693,9187523506980571906200),(700,12544213862120780636180),(702,1139534415481462938),(703,12581224458702992113720),(717,15089819494548301324294),(718,761165517469425716),(732,7969961814377993781383),(739,1785062519713513841494781069770772),(753,140201759989950),(756,1139531116677685405),(757,1148538865956675741),(759,9298163434072474353694),(765,2096708343687157063366080853138790086770976883091525779476),(768,2150187984958800258232302042628102),(779,8486475169636828758163),(781,9371986446864738533545),(782,841829755743855546414513037332),(787,13134550211474074664996),(788,103366404595866019574505497),(789,999917878962168015),(792,1148544363716395151),(793,84122706968597),(794,108203214755541699262865455),(799,136904701575369),(803,1315106070867517444),(808,1013430876867518665),(817,9298185882248535416899),(829,125355600846953),(830,693273020434127527614192189459),(834,812120101642945084477869203524),(835,8458014895210186520411667782082585),(841,1022566885453503851782761398297),(842,981897982156111924),(846,138554371768524),(847,138554371768492),(848,130307430383788),(849,138554371571884),(857,131407076245678),(858,139654017433777),(867,1013420428419604628),(877,75264155630653003640766633),(892,1139534413736157332),(893,2555893127108827505275501581492254),(903,1148544361770131625),(905,70126220910802178286157993),(907,12885893227),(909,11400502217102437531668),(910,123157382930484),(912,693273020766173423990835691540),(914,170158465513752715301670901531484764012566),(921,8560329682331811217544),(931,1135043454063018049),(933,7969961830870668173448),(946,140202632290487),(948,1751936540138848260),(949,136904768757913),(950,1769950938648330244),(951,8486502191785355886792),(952,1787965337157812228),(953,84628017489329076144701465),(954,1823994134176776196),(955,1842008532686258180),(956,9924825742699498405954),(957,1042370297902406326266942881811),(958,1603340298196131908),(959,3514653),(960,3547445),(961,124825944559043676800860182),(963,8264848494286016135264),(964,8301940149613401129108),(965,13134568226422340083780),(967,631425892895669298397084623001),(968,106115154387101),(969,1751958533056086060),(970,32040297616812779986280454),(971,126941269622481847775969294),(974,75264155630653003640676486),(976,3514649),(977,3547417),(980,309521886043736398337828888605),(981,3416349),(982,140200551833772),(983,139104864895060),(984,3547421),(985,3383583),(988,972870438513459335),(989,3547423),(990,9150287705672744869909),(992,1319612968828518444),(993,1013420428419604630),(995,3350821),(996,3186983),(1000,93091014645394101443600404),(1001,1783483730447679532),(1003,1819512527466643500),(1004,1842030525603495980),(1005,14942340130748496445506),(1006,16644374625),(1007,15385134061506068627506),(1008,12886278269),(1010,2531609),(1011,3121461),(1014,7674714822309720457352),(1015,8117414156583860076691),(1017,17047691432),(1020,3547447),(1022,106115154411670),(1023,136904298799273),(1024,108207679151342560238952546),(1025,1860051524471373874),(1027,3547457),(1028,77075994693944123780792456),(1029,119688268305299409180672066),(1030,140200686051423),(1031,869298644213735593),(1034,3318087),(1035,31133566489239492302766102),(1036,1013429776952729733),(1039,3481929),(1040,3514697),(1042,92368775725188),(1043,1026900988382969956),(1044,136904768675993),(1045,900800198816596040),(1046,954843394345042004),(1047,864771401797632064),(1048,1134987379439861884),(1050,16040517807),(1051,108202919607636520111366182),(1053,3514709),(1055,1148541614534877334),(1057,963870386419851397),(1061,2515281263158786803703399991230492),(1063,9335065932723052249140),(1065,2555846082366163931527589801771038),(1066,1143994578694602878),(1067,9150598491985956544632),(1069,981902380337037398),(1071,819735405523927094),(1072,684627416702812184),(1073,139651399524424),(1074,3514711),(1075,3449189),(1076,3481957),(1077,8523422693281852891271),(1079,3383655),(1081,3449191),(1082,3481959),(1083,9298280519416314241093),(1084,2941239),(1085,1008886589873487968),(1087,3481969),(1088,118757524684933),(1091,15237560108916392214578),(1092,810728206269186100),(1093,119687567270473414545522717),(1094,574473094970082794893888102536),(1095,9150598490336890331256),(1098,1134992872366907445),(1099,1022571721747150195846537592854),(1102,419245489656327940694835022079388746301444),(1103,1117012568181407864),(1104,9150409303414520447096),(1105,1785067472380365329711902872510484),(1107,1044962120432017577),(1108,309516445619338751469943169053),(1109,1013431976244936861),(1112,3383679),(1114,21103725755664602793293956060455157782),(1118,7121280982050014674960),(1120,5756068766866458976280),(1121,136902687924377),(1129,2454463747326441790823180771172377),(1135,7646760601025529179849719768604697),(1140,123314344747336099095494722),(1141,7932964725840985636894),(1149,62267059304099828821311622),(1160,2454463747326441678224943078383636),(1168,1139532208941039644),(1172,8744783632612264747156),(1175,9150454352606141546512),(1177,972888030699503751),(1185,160630559239959010684460686724348699263001),(1189,9335079442970970398868),(1190,140203236532431),(1191,614086269754247217548077760657),(1192,93091014604860055328292869),(1193,963886881912594521),(1194,8264952076524132671509),(1196,139098422280216),(1197,12618036865012607426579),(1198,2109620692288900960889202582781972),(1199,19608019702233996569353263451172159508),(1200,255043456596755788029891911700),(1201,136354877857879),(1202,886400735498763035597402202185),(1203,9408866420359413891126),(1208,693273021061321325871452291079),(1216,1067476821644902605),(1222,140203706294487),(1223,9408839382274747580574),(1231,8301899624911523545118),(1236,972888032712794247),(1237,65969876167093161339265914265216925700),(1245,337586031014712154788212491460444082864150),(1250,122407650373614628820762655),(1258,140200686092457),(1263,1026919679208005684),(1265,1144039658134380649),(1266,9298122900031526633561),(1267,1026920778719633462),(1269,8412616104406569263134),(1270,138552693751892),(1271,125357748330601),(1273,1139540463197888669),(1274,139654889152577),(1276,1116972980930379896),(1278,1135032458745421929),(1279,255046176864330880180107681814),(1280,12618117933655130808342),(1287,76170886956408317247062180),(1296,3467926509262997984477803574276673743448358932),(1304,8302030241949530955840),(1311,170159130148033018572110979924006856269844),(1317,9408848405966474707008),(1322,693273021577830175329086578713),(1329,1062975419631083653),(1331,1148524020469506196),(1335,139653412790374),(1336,9297920205609078169724),(1337,1008923978503233625),(1338,9297969744653545283605),(1339,140200686117036),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,12618009843414641926169),(1343,11363577188362450542617),(1344,1148536666665377990),(1345,3383639),(1346,141572087911836714624909125210598973554695),(1347,3383607),(1348,19607897943394122334570776875350802452),(1349,2393542236369772647757286555721750),(1350,484613600473844797177101074233688811036694),(1351,30225580658762184805892100),(1352,1013428127551529110),(1353,140200686051497),(1354,1148524020133838998),(1355,106114684543133),(1356,19608019699756604890786126845876289553),(1357,12617996333166656643094),(1358,93696104730989123407880214),(1359,93694961032856553415680031),(1360,31133234447846165530722324),(1362,103366367693365725098336287),(1363,569507430690105025280703774853),(1364,93089501971846011145134105),(1365,11363568183911840456729),(1366,136352327786616),(1367,12147720312),(1368,977347096280104984),(1369,136901278269492),(1371,1866130252360779871084523250941964),(1372,972895730301067417),(1373,12654862798066708676628),(1374,138555109671032),(1375,1148541614803320991),(1376,136903694819497),(1377,1008925071840641096),(1378,140202632290463),(1380,1324087980348203017),(1381,9187523509171943899160),(1382,139100905914525),(1383,140200014766230),(1384,3416405),(1385,11363739315200122454036),(1386,136904567357609),(1387,1013431426018943123),(1388,3449173),(1389,1866192158128120523177374324523020),(1390,1121520016703086742),(1391,140200685936701),(1392,30830043577577798159638532),(1393,106115355779241),(1394,7822288786995836600404),(1395,8117540287063462060180),(1396,16711483489),(1397,16711122996),(1398,9150274193224595308596),(1399,16979525716),(1400,16979230772),(1401,262470492037476332793191841836),(1402,16979525684),(1403,118209782292615),(1404,109959216431156),(1405,968384434159108228),(1406,140200685994143),(1407,3088693),(1408,1148524020670898357),(1409,9408852893621573304462),(1410,139654620700759),(1411,105015844151461),(1412,3416373),(1413,10367340416192292995092),(1414,136904768757975),(1415,1785062519713513823478733091405844),(1416,2924885),(1417,2109620692289638961272484285153300),(1419,846786653651262990050518048787),(1420,9297843613625530097688),(1421,139102986403949),(1422,8560113501852780404871),(1423,693273021061321329719944331281),(1424,139654620708929),(1425,12544182333623511703572),(1426,17281748995341499385625023305551626248),(1427,127005875314838),(1428,999920078253432979),(1429,36572293687334791498874900),(1430,9371635123209427206198),(1431,139101174366365),(1432,106115557081245),(1433,123158188236896),(1434,7822320290747717984280),(1435,2924887),(1436,106115154444445),(1437,972863841443577989),(1438,11363568181163262910484),(1439,3449175),(1440,106115489849489),(1441,106114684649631),(1442,9298226493818341236872),(1443,11363464596172743024676),(1445,1139542110183596189),(1446,103064763441275221303656456),(1447,1139534415682797725),(1448,9150454357554480742416),(1449,93696104730989123407880230),(1451,139101174472878),(1454,9371914347487110922366),(1455,138548666441752),(1456,136899399000088),(1457,8412616123095850721344),(1458,981901280825409620),(1459,106115624206397),(1461,102763306790159455443656724),(1462,215427259092119380839597547540),(1463,19607979137414789266012428202932428825),(1464,103669742715787666243502102),(1465,954862087519248519),(1466,7896161325634938413108),(1467,11474145060614866092052),(1468,9150233644879191466009),(1469,138553498271809),(1470,102762421323925919114084425),(1471,810733700538114069),(1472,103366958002694580072947734),(1473,933434598162037657476048125972),(1474,9408839379524156366998),(1475,1026930674592751688),(1477,8412616117598292582454),(1479,11363577185613537116185),(1480,1026930671908069381),(1481,106115624247441),(1482,13208400238163494821961),(1483,14610298737421724516418),(1484,140200014872726),(1485,99135643847065983477424198),(1486,102763306745121808962527257),(1487,999920078253449373),(1488,1866199586675567090989660689842196),(1490,864791196093325337),(1491,93090424309049696622772249),(1492,314463369482712331315556114457),(1493,2695449),(1494,106115490046097),(1495,756683907134595081),(1496,139654620708961),(1497,1866199586675566982899421140910088),(1498,2810165),(1499,140200686092433),(1500,1785067471473744751977227037753366),(1501,99135754527523827993419784),(1502,140203706032311),(1503,13134550210374361784388),(1504,1040437078246555702),(1505,102763306749625409193877524),(1506,631424683637677689901174554777),(1507,103367511405016790554009622),(1508,138552692973652),(1509,106115355779217),(1510,7379409246058533036055),(1511,1148524020670832788),(1512,16711483516),(1513,972895729159970963),(1514,67707446857794294348103816),(1515,8043748802220925706372),(1516,124523196739434889154707524),(1517,2150128559605231334346751075393563),(1518,1076466426565689488),(1519,125732122559049518329397256),(1520,1013428677844263110),(1521,1013430327178879174),(1522,972895730301067411),(1523,140202632208556),(1524,140202833797310),(1525,1148541614467588279),(1527,292182262422707962826025254932),(1528,140200686035113),(1530,140202833592479),(1531,6896583826352857004366684597256212),(1532,99437395434389155948429320),(1533,17281748995341499459303909360840900616),(1534,1148539963723473053),(1535,5111724360241326109880550195560604),(1536,13208332683068834390054),(1538,8486475169635688054937),(1539,140200686092460),(1540,139101174423697),(1542,103065279950113134065795094),(1543,140200686051485),(1544,1013430876934611145),(1545,1139534415280054473),(1546,9408956494009484279928),(1547,14020088505352483135548),(1548,1013429776953188487),(1549,136904633532516),(1551,1013428677844271263),(1552,106114684666013),(1553,1013430327178879133),(1554,8486358058452787724441),(1555,972888030967963781),(1556,215420307399721715249061290004),(1557,58337533764408135539343493),(1558,102762421323924269040902169),(1559,113643491687322916674248729),(1560,12281241623),(1561,106115624198311),(1562,8191165085933495549982),(1563,130305081442477),(1564,127558852329543),(1565,127558851551271),(1566,77077544396099895996702844),(1567,13909268418326325411862),(1568,15287907014046245609373789572305158161),(1569,140200686051494),(1570,1013431976379195542),(1572,267898914757487425874477988433085196714621089008336926),(1573,7379517371482253041727),(1574,37728467944930124177270973295636480898698553008150),(1575,9150287690829337960533),(1576,139654620749944),(1577,99135754527523827859202056),(1578,26296534923593984560586772),(1580,56830784658964547859598668365763633174),(1581,3166850113202627131669033295454382120826470417),(1583,38365811920806453636391324482660539411576364630033),(1584,12952526909),(1585,1148544361770180776),(1586,102762421346446116274118676),(1587,140200686051478),(1588,9150485846462082768921),(1589,1148539962515513494),(1590,140202632290476),(1591,102763306898245296610058260),(1593,138553498525792),(1594,102763306749625409194074141),(1595,846786653983331405525146026057),(1596,1148546013588078791),(1597,17114579007),(1599,2190757759251544686370865824809033),(1600,9297978755151536250903),(1601,810733705034899477),(1602,17047715961),(1603,9298185943824139460677),(1604,140202162528415),(1605,140200685994159),(1606,139101174423721),(1608,9150539889658148102169),(1609,860283745827127432),(1610,138551887667272),(1611,262468981064678267941168398340),(1612,1603340847884836900),(1614,1866199586675050582155596822396948),(1615,1866199586675050582155596822380552),(1616,139654889193569),(1617,1032468592268291441402105470996),(1619,14647012062339038109700),(1620,138548666638360),(1621,140204712665257),(1622,93696104730989123407650835),(1623,106115154305174),(1624,8412526029114077519893),(1625,869299739899117598),(1626,9408956476415150063646),(1627,77078171589914098054824056),(1628,15287907014040200980392813865637978132),(1629,93696104825568014184669206),(1630,1148536666665377993),(1631,981897982156210240),(1632,139654890193016),(1633,6494033123002691993736),(1634,1139531663682019476),(1635,138555109081185),(1636,767558489956262898957153460249),(1637,1013431976446255249),(1638,13134644787616139747396),(1639,693273020434118519865450110998),(1640,7084252332579876970517),(1641,1040453574210543817),(1642,140200686051504),(1643,56494340006368608151984496294695583748),(1644,138550545686580),(1645,1148544913472086175),(1646,113944505377854945593819144),(1647,2454463747326441660198998019063816),(1648,140202162446495),(1649,13134568226422474448964),(1650,13134550210374026240036),(1651,7261716711681375559422779744510025),(1652,107598235323386772811522116),(1653,118757524660360),(1654,9408974489713611079710),(1655,136353804632183),(1656,140202632265839),(1657,767558489734897463723427094553),(1658,1121524411662123080),(1659,972895730502393991),(1660,8523427186985137373320),(1661,7708197100478522779962659396091940),(1662,812120101569158100485777981445),(1664,122060219670551),(1665,9297978721614351212598),(1666,9297978736453596946455),(1668,136354475253856),(1670,16913006689),(1671,131407076245695),(1672,140203169398990),(1673,65289669010057028514799751),(1674,7895918079571503816727),(1675,102763306749625409193877529),(1677,792726454291046533),(1678,767558491468895913001336619015),(1679,28317776302989068642133190450579977017154502541316),(1680,1040457421293019305),(1682,1148538315999994054),(1683,105563317805080),(1684,311992928795602618697113722910),(1685,1076486768202145926),(1686,1076488417469587590),(1687,122608969900183),(1688,16040902799),(1689,1900388765847086308813239364379504958963490259595811823638),(1690,1013431976446255305),(1691,1013428677307343007),(1692,1135029164841435295),(1693,138553498476640),(1694,1148541614467629206),(1695,8302025743849005637833),(1696,10367615169857845919800),(1697,16912810111),(1698,972888032578576517),(1699,812120101569158107083049582600),(1700,16912810105),(1701,17047027837),(1702,17047224445),(1703,756690505009897493),(1704,1035941177416278153),(1705,69521536635570077278847113),(1706,123709487833241),(1707,1148544911525994665),(1708,2454463747326441660198998019063828),(1709,12544321949061593341972),(1710,103366958029716727928528918),(1711,118757524668551),(1712,1121515609998917656),(1713,126455112474729),(1714,869298643810984093),(1715,136904701575337),(1716,15033761917),(1718,15287907014046245609382798970784497684),(1721,77078171598925695356076152),(1722,19608344260406572436277187413438677014),(1724,314465183129844807774209490964),(1725,126456051982423),(1727,255046176716743414041964478484),(1728,255046176938117856474140295190),(1729,99135754527523827859267601),(1732,2190757759251544668354817846444052),(1734,3088695),(1735,9150292209824074612856),(1736,13872496536165005320245),(1737,15287907014040200980392813315747946516),(1738,972870438781919365),(1739,30830043577577798159613956),(1740,262463237744553761983627837444),(1741,1071983720276615337),(1742,693273020434118520415205924886),(1744,21763099804354644795244548),(1746,1121520017173348505),(1748,12580949705037439189012),(1750,118761685901462),(1751,140202833617055),(1752,1906764406487444022121956890583060),(1753,17047486529),(1754,1148548761964372158),(1756,140200484135007),(1757,693273020434010430175254290440),(1760,1121520012542263444),(1761,767558489956258394258014412822),(1762,93696104730988573517668377),(1763,93090424327065744601137181),(1764,1008926177124515936),(1766,1148544913069760719),(1767,262470492037476332790507159556),(1768,574474001590606476477851811974),(1770,999917878961954963),(1771,711654505246302225),(1772,954873083440341017),(1773,1117009261793714201),(1774,93696437024583479422345241),(1775,7822122094977765023765),(1776,954848886466486293),(1777,1013430876867526809),(1779,103367511432038389324652566),(1781,19608019702233996569393809042360705044),(1782,93090424349583742737989661),(1783,16913006713),(1786,66498890031625530464845957),(1788,11437373172956055117849),(1792,1008926177124515961),(1796,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183469b85a1113d 0x15ce5088ab11826 0x4d44a2846f07c6 0xef44de82db0636) (w 0xf0400184f90322 0xe42ce84d51482 0xe2de800111fa 0x64611f84131771)) (q (w 0x29ac3b3816f13ad 0xc2e185c1128a 0x18ca001c0010072 0xc6c0cb416f8282) (w 0xbb41df419785b6 0x634172834719ca 0x76c0ec80bf0aee 0x5bc4a2838703f6))) (q (q (w 0x1e9c0368197137a 0x1743b480070f0a 0x10cc21e840b080a 0x2b4453c881f16fa) (w 0x211440387f90f76 0x29ac1ba88491082 0x27dc38c84d5160a 0x12dc07b80e50006)) (q (w 0x183455883e30c1e 0x3d449180390b66 0x452088fd0b3a 0x1dc410e8276800f) (w 0xc6c542881708ae 0x33bc1528a5705b6 0x1e3c66281e7137a 0x183455883e3000e)))) (q (q (q (w 0xc4fb84d509ea 0x16cc07b80e501b2 0x167407a89230072 0x1e00088fd1482) (w 0x2282036c0011641 0x16cc05d813b014a 0xb6c18d82e2814b 0x227c05289bd19de)) (q (w 0x17942f085d7128a 0x3d4491800700da 0xe42ce84f501b2 0x4520800311fa) (w 0x127c1628bda800f 0x76427e81730d1a 0x21bc43f821b03b6 0x2c4c6c487bb1506))) (q (q (w 0x20f441988390b8e 0x6a427586cd0d92 0x27dc26a82df07c6 0x16741a8837d0e6e) (w 0x25143c7892303e2 0x1cec3d68281075a 0x2904003806d0072 0x29600088fd0006)) (q (w 0x29045088ab11825 0x202403f88a0817f 0x86c344872f164e 0x1b244b18b131b12) (w 0x2a0c437837519ce 0x13541f184eb1066 0x227c2d780bf0002 0xe405285e10bae))))) (q (q (q (q (w 0xc520800700da 0x248a052c00111fa 0x37b42f280e589ce 0x21241c18781128a) (w 0xb6c18d837508ae 0x1b405289bd19de 0xe42ce84f5000e 0x1e0008a410006)) (q (w 0x36407a810f1245 0x27cc16783b0814b 0x56c08b8059165e 0x1f0c6758c8d1086) (w 0x2844558808b0d8e 0x29427583dd07c6 0x2c141ba884115a2 0x1c4eb84a31956))) (q (q (w 0xb9c26a84f509be 0x186447e80390b3a 0x1e0008a410006 0x251409a80bb1379) (w 0x275a018c1190062 0x248c018806d014a 0xe42ce80d901ea 0x1c0008a410c32)) (q (w 0x34dc2ec889e814b 0x21bc67383168177 0x28441f184eb1066 0x46405284d50f86) (w 0x452088fd000e 0x1cdc31e8674821f 0xa6c14a826904be 0x1cbc2b1817504fe)))) (q (q (q (w 0xc45668b4f170a 0x4642f28c6b0b66 0xc6c4a285e50042 0x43c4de82db026a) (w 0xe42ce84d500da 0x4520861911fa 0x26f2010c0a5000e 0x128c1dd8945026a)) (q (w 0x1c08c802113ae 0x33ba003c0010072 0x163c5f789631aae 0x2ec41b1892301ea) (w 0x167427a876713ae 0xe00380030002 0x8600083bb1379 0x8409a84a31289))) (q (q (w 0xc08c876713ae 0xe0008039000e 0x1c0c2e5838305b9 0x15cc52040078636) (w 0x8405f80ba8043 0x865208a111562 0x248c07a871b1bd9 0x2932018c5830b66)) (q (w 0xe4001806d8dca 0xeb459040038002 0x212a052c0011482 0x4ca05dc5cb0b9e) (w 0x37ac27e89630806 0x13ac1f18a110176 0x1e6c3cc8ad11506 0x4940fb81671742)))))) (q (q (q (q (q (w 0x13540d380a5128a 0x3bc4fb80390e32 0x42ce8003064e 0x81c0998a56821f) (w 0xfb436685010806 0x2a0c0708ded1422 0x162458486871946 0x26ec3cd87990b2a)) (q (w 0x2944a28125199e 0x1354087892306a2 0x3bc0ae800113ee 0x1d9c2ce8003064e) (w 0x40368001137a 0x127442540a58072 0x228c5b68ba10ae2 0x1324262820b113e))) (q (q (w 0x253c307856d11aa 0x13d426f85bd169e 0x5744fb871909aa 0x43e52081a70256) (w 0xedc424878114fd 0x3bc6d88de708ae 0x4ac16d8703064e 0x37b43f287728267)) (q (w 0x5be16d83270406 0x13545208031021d 0x4cc16d832701de 0x29fa018c16f1246) (w 0xe0458487d9069e 0x2e843cd88e906fe 0x83c19085bf1516 0x1c0c09581330062)))) (q (q (q (w 0xe426a8327014a 0xc077800113ee 0x32344eb40a58b3a 0x43e01c8001014a) (w 0xe3c099c35714fd 0x11e424e8b0910a6 0x2db45458ba10f36 0x248c10087731146)) (q (w 0x131444f8571173e 0x183c2b688d50992 0x13d426f860d129e 0x3bc0ae89f709aa) (w 0x7342de831d0256 0xdf45b3416f9482 0x23546fc8a7f05aa 0x20f410087f90f02))) (q (q (w 0x16cc5d084e91246 0x3bc26a816f0b06 0x5be18e812b1482 0x2ec4a78b791145) (w 0x27dc27a84df034e 0x160c2de8a4102ba 0x2c2409987d68177 0x1e6c4e28389071a)) (q (w 0x7b466785951516 0x25145b780bb1246 0x3bc4fb871902de 0x9c205dc31d0256) (w 0x5be1988133850a 0x29fc5c782a7035a 0x21243fc87810612 0x36c46f38bef08ae))))) (q (q (q (q (w 0xb6c095831d0176 0x13d408789bd19de 0xc07780390e32 0x405289d70b3a) (w 0x163c1028ba0821f 0x25145628a6a82e7 0x5d62de85c30b82 0x8341be892f0791)) (q (w 0xdcc0ba8db108ae 0x4ac18e81731246 0x32344de8cef05b6 0x3bc05289d7021e) (w 0x426a84f50006 0x20ba001c0390b3a 0xe2087c139027e 0x184201cc0030dba))) (q (q (w 0x230c505413f8aca 0x494390417391ee 0x65e36f8a38831b 0xf1a0d4c66f0ed5) (w 0x13fa0d6ca97066e 0x4dc0c841f196e2 0x1ce4258873a8323 0x159c336870c83f7)) (q (w 0x9de16c8374841f 0x15a216cc5a10385 0xe4422b42dd87a2 0xae435942df8ba2) (w 0xb9630f84ea85c7 0x1e04176cad1171e 0x4ac1ba88491082 0x26b218bc0ef09aa)))) (q (q (q (w 0x5a2190c9b30ac2 0x4d416f43378fca 0xc4c142df85b6 0xd3e36e8001068f) (w 0x33ac0ad86e510d5 0x260c04587c3191a 0x1d3c5208ab10042 0xb9c52b88fd09ea)) (q (w 0x260a0adc6dd1422 0x1b740ad8a6b1956 0xdd632e806c82b7 0x1974526437f8dba) (w 0xd3c1ba815a8703 0xb7a0adcaf50dba 0x256216fc6f5063e 0xe1e0ad834f0cb6))) (q (q (w 0x56c1c7c6e50cf5 0x1b9449e43bb869e 0x279a1dec4a30cb6 0xef416f83c18dca) (w 0xd3c0ad83bb0686 0xf765718266877b 0x22c237c6e513dd 0xdc41b280a707ba)) (q (w 0xd3c32683bb077a 0x26da1c3c38702b6 0x128c49f82df191a 0xb7e0ad838712fa) (w 0x278a1c3c65b1471 0xb7c1c786e51956 0x277a16fc15b069e 0xb7c37483bb8dca))))))) (q (q (q (q (q (q (w 0xf720adc15b069e 0x1b9452440a7814e 0x2974000865b05bf 0x29a0adc15b0dba) (w 0x29741a340a78116 0xef615986b2869f 0x56c1a7864f00d9 0x1954000434f8dba)) (q (w 0x56e0ad834f093f 0x29021a7c1410559 0x25462d44e79762 0x19640004569836a) (w 0xc4c1ca83dc8adb 0xc5c0ba80ba872b 0x323452689bd19de 0x13d44c180030dca))) (q (q (w 0x2ee36e8a5d02b6 0x2bd20bac1251289 0x29dc25040bb8176 0x20aa18bcb5706e2) (w 0xf76009800d0022 0x3bc5bf83631349 0x2e3c3238a7e8943 0x20443e383bb0ae7)) (q (w 0x13ac00e847907de 0x2b44250827708ea 0x280442488410f02 0x1bd426a83250256) (w 0x9de000838f0cb6 0x9dc1e0cc8d0781 0x278a13bc001071e 0x1ba413b43ef8dca)))) (q (q (q (w 0x3bc11642778e92 0x1efc2b9422d82ba 0x11e606a899c88eb 0xe3e05d838f0001) (w 0x3bc2fc85fd1741 0x16f426a85c3186a 0x2250c12b064a 0x9da2bbc0bb0cb6)) (q (w 0x56c05d87490942 0xfbe1f780008943 0xfbc1dd8c7b1bf1 0x437a82df1442) (w 0x56c09583250b7a 0x128411682fd000a 0x56c05d874904ee 0x2ec00083c10aee))) (q (q (w 0x3fa0adc6e9071e 0x2a0c40187a11076 0x29fc3f187eb150e 0x3fe37a84d505b6) (w 0x291a116c6551335 0x1407f42778caa 0x56a07fc0ef05fa 0x2ee05d80010cc2)) (q (w 0x56e2d085af197d 0x54216fc74913ad 0x196c1aa438f863e 0x1b7405d89d70002) (w 0x1de03b84208177 0x2b3216ccc1305b1 0x9b61bc826d0d62 0x26a442a8b2d06bd))))) (q (q (q (q (w 0x31da1aac9c1184e 0x1a6c397435f8dfe 0x26f21bccacd04fe 0x2ec01083ad0062) (w 0x11321d6ca4114ba 0x227c26484530c76 0x1cec0fd87390bae 0xfbe6b9860c8783)) (q (w 0x14520f2c54903c9 0x151c0e044218bce 0xf8632e83e08943 0x325a2bbc5470e95) (w 0x136c19f43d587aa 0x162637f8964867f 0x27fa096c4dd0259 0x1c0431a45958a36))) (q (q (w 0x29e33580a68b8f 0x36c22e4c53711a5 0x1c0c46f45cd8a3e 0x17ce1e986008ba7) (w 0x212a2fec5350d0d 0x19ac38943d187a2 0x81e1e982068c03 0x257a1e9c6ff1ae9)) (q (w 0xbf40c546338a3e 0x7c638181f08317 0x11a222bc70308ad 0x7bc05744698dfe) (w 0x16263298588815f 0x30f20c5c7310315 0x196c14946358bca 0x18f61f184ea8527)))) (q (q (q (w 0x2b4414c82e505e9 0xa6642488410f02 0xb96105806b02d9 0x290428f87670175) (w 0x2ea323c6dd11fa 0xeb4590466d9642 0x1a1e36e851f0176 0x2e9c20186cd0a01)) (q (w 0x13ac4de861f114e 0x2c245688a830062 0x4940c6879b0f32 0x193c52b8687128a) (w 0x191c2fb86e5149a 0x268419384d5085e 0x2ec22580a50c9a 0x1b7452e88fd0a3e))) (q (q (w 0x6361ba8a108063 0x2ec22580a50062 0x1b7452e88fd0a3e 0x1d4c5678a6a8063) (w 0x50436e80bb1482 0x9ec0c643758062 0x112c052803106ea 0x9ee36e8a5d0176)) (q (w 0x2ec36e87671481 0x187e32e8a1086eb 0x1e2414c84fb1119 0x115c08c8137025e) (w 0x10bc045856302f2 0x19344fb84df0e32 0x33bc52e844b014a 0xdd401885f709ea)))))) (q (q (q (q (q (w 0x13544d082db0636 0x26f405d83850c32 0x29430f86dd04f6 0x1b7405d8a5d0896) (w 0x29ac32e83ac825f 0x112c05289a1025e 0x17dc36e8a5d0176 0x1b74336412f86ea)) (q (w 0x1b74097806c82f3 0x4d418d8456825f 0xf0213dc2db0706 0xa3c3d68239006e) (w 0x295c126873304ce 0x1b432686190c9e 0x6344de808b0ac6 0x16f40728006806f))) (q (q (w 0x1c0c18d827b06a2 0x17dc01b8c55026a 0x5744a2817906ea 0x112c018812f014a) (w 0x27dc52e87191342 0x18da003c0bb0dba 0x80c0b3403190f2 0x2963c18798806f)) (q (w 0x1132003c6e9000d 0xfba072c1810682 0x178469a412f860a 0x2fc09781c902f3) (w 0x2ab2097ca411422 0xb3c350427b991a 0x210c08b89f3165e 0x275c0c08ceb0f86)))) (q (q (q (w 0x13d405f827b1642 0x22c520851709be 0x29ac47e8a110896 0x147c28c80210c32) (w 0x1b436e80070a36 0x146c09786e90dba 0x1c28b851f0a32 0x3a448340078dba)) (q (w 0x250c36b8bb88043 0x238205fc12b0e06 0x131c30740218042 0x244c07a8990825f) (w 0x23f4363818c84f7 0x1c06c89a101de 0x1b7452e844b0006 0x28420c6c6e906ea))) (q (q (w 0x146c47e8a410d8e 0x1b740c6851f0a32 0x1e00380d90896 0x6364b9865f12f5) (w 0x9da14cc66112e5 0x1d8c05d42778cb6 0x246a05dc0070a3a 0x1eb418943418cb6)) (q (w 0xaf430d4375849a 0xeb607788f68707 0x25d21e0c6551415 0x140c0b343ef8176) (w 0xbe410f889c8897 0xe7c0fd42f98fa2 0x115e5e580c683f7 0x44604c81110395))))) (q (q (q (q (w 0x2d920f5c0b703d5 0x229a27dc5a10b5e 0x140e334879d00b2 0x3742162c2c505f1) (w 0xf6c45342f9849a 0xe0e1c18d9a8c37 0xd261a483570fad 0x26ac26d83e1172d)) (q (w 0x12041ff461f89fe 0x18de08087ee87ff 0x31a2323c0bb15dd 0x102c53d466d8a56) (w 0x22ea094c12900c6 0x2ca400946878402 0xc2e095830a8d73 0x2c9a030c4c300c1))) (q (q (w 0xad45ab46c18276 0x2ec2389c3cb079a 0x174132471b8ec2 0xae4276471f8436) (w 0xc7c1ef8d908e43 0x4d461f8d9087bf 0x1dce3b389d68e97 0x22443fc8a8318b1)) (q (w 0x1e0e37a87091136 0x1e1646a806b1421 0xece13982750765 0x1e2609a812b11b9) (w 0x36023c7c767197d 0xc4c18a823b0232 0x270418e89008f3b 0xc2436a80308f4f)))) (q (q (q (w 0xc605f86d91772 0x21bc27e8c311801 0x23b205fc4091506 0x14ba3e1c52b0a4e) (w 0xcb44c5452f8ff2 0x1c7c24847c78656 0x1aec35b823b0876 0xc2248c5891802)) (q (w 0x156430940318256 0x1aee3a489008b13 0x1c7e3b1874913b5 0x33c21e0c6610781) (w 0x22442e9889706fa 0x34c08945d38256 0x155426486088227 0x1f465bb8df88f9f))) (q (q (w 0x2bba1f7c6e707dd 0x2ec3738a190ec2 0x1f6625189368fab 0x226443788210921) (w 0x197c18f8d911122 0x102437380bb1436 0x1ba44c9862f0cea 0x280c1f784f512a6)) (q (w 0x124605d86e71446 0x1b5430f821f0c49 0x16f43a584ff080a 0xf7c344837d0e76) (w 0x13ec49b872f026a 0x287418b894d1b5e 0x224453c8a830922 0x1ba44c98d911126)))))))) (q (q (q (q (q (q (q (w 0x197c37a8a1f13c2 0x1d2451387631392 0x286c3ea84f512a6 0x1b9c05d8a231406) (w 0xf7c64689ae87bf 0x288c1f787631392 0xf7e36e80bb0dce 0x174c54185bd09f9)) (q (w 0xf7a248c12b1122 0x32ac1f743df8dca 0x2ec37387631392 0x187e3a48a268ba7) (w 0x174e05d86e70ba6 0x2ec2e987ff1445 0xfbc3ea83df0dce 0xfbe1be8db887bf))) (q (q (w 0xe8214fc29f0d41 0x2222207c6a9081e 0xaec5ab45d38216 0x21406483cd0796) (w 0x7f44d346a985aa 0x100c27c811e83fb 0x12462048490823f 0x1dda27cc12b1b39)) (q (w 0x1f323a5c0eb01ba 0x195448e47d5902a 0xcac0738d588fdf 0x1fee65d8b808feb) (w 0x2c5a403c06919f9 0xc0431c44dd89ba 0x10e2180c86f112e 0x19c013481180d2)))) (q (q (q (w 0x87c1f380f10122 0x19e25786b2804f 0x2462ee85490a19 0x29943b08beb1479) (w 0x3c638b89b9145e 0x934115880905f5 0x1074335864885f7 0x2c343ad8a3c87cf)) (q (w 0x25fa38bc6dd14c2 0x294c51787170cd2 0x19a38bc0f114ba 0x143439d87370756) (w 0x20d4174846280cf 0x274c1d5c39f177a 0x26e436e8a610ebe 0x19a231c62f14ca))) (q (q (w 0x28f2033c54b0bba 0x3c452e806708c6 0x18bc5328a2f1372 0x150428640f18e2e) (w 0x1c5e3a48a5c88c7 0x202636e874314c1 0x1c5a40accdd0e11 0x75c0b347179012)) (q (w 0xf8c45441d783a6 0x3c638b80f09013 0x59a38bcb3d09d1 0x25a40bc53101de) (w 0x1d744e4409788fa 0x11f636e8a2518ce 0x165c17987e70e55 0x37723f3c35b01ea))))) (q (q (q (q (w 0x1d0c534482f8dfa 0x17ea003c007108f 0x13543d0883b10ca 0x36a463a45fb8a36) (w 0x17945fe484b81ea 0x214e15a8c3290a3 0x21ae230846709a5 0x356243fc7631395)) (q (w 0xc7c472489d8246 0xc944c448a18656 0x2362451c8a111c6 0x14cc47648a58e92) (w 0x1b7451948b38a6e 0x237e1ef8a1691a7 0x168430648e98dce 0x134c2a488de920b))) (q (q (w 0x183c482846108ce 0x79c688492f8b42 0x6dc4e4874d144e 0x2f406141b786e6) (w 0xa8408a80090052 0x1a844a58273052a 0x15f40db872f0dca 0x1184233892f129e)) (q (w 0x16843748b290e0a 0x6dc2f488de836f 0x79e3308a02836f 0x1fd20dbc6e7036d) (w 0x26bc49b86f70246 0x264c30f8beb1b5e 0x79c3b189c90dd2 0x27246d7861e83cf)))) (q (q (q (w 0x79c0f68203126e 0x15242a088ef122a 0x241428b81b711d2 0x15642a688de836f) (w 0x269a0dbc905036e 0x1cba0f3c32d064a 0x302443542a186e2 0x168430789050a92)) (q (w 0x191c519432d8baa 0x17a61ef897688c3 0x25da323c5d70ec9 0xcb61ef832d191a) (w 0x187a435c4190a19 0x285c36e8a2317d6 0x2842474c3df0dce 0x24be26f85371bb6))) (q (q (w 0x338a49fc7491349 0x1d24519494387c6 0x2ec4bb4953946e 0x256664688e912af) (w 0x21ae2ed854910d5 0x257e36e8c8d1305 0x25ec61686f10afd 0x414483898712e6)) (q (w 0x23a445988e1031a 0x257c4ac8beb191a 0x1e2a2bfc5b30b06 0x29e439784eb0d12) (w 0x224c1a2896395a2 0x1bc41f187090b92 0x25a44c3897312f6 0x320c0c6c8e1031a)))))) (q (q (q (q (q (w 0x22cc4ac8beb020a 0x15fc374895f11d2 0x4140c645c9991a 0x23a4459895917d6) (w 0x32342bf86e912be 0x63406c894a831b 0x6362bf85c906e6 0x6322bfcbaf12e5)) (q (w 0x21ac0e1418d8dca 0x323419685c99826 0x6364ac818d0a92 0x2204474c013022d) (w 0x158c0a4886b02f6 0x255e4ab897492bf 0x158c60985b312be 0x63437485ab065a))) (q (q (w 0x2ae442d495f991a 0xf6c3738b650176 0x257c1828013001a 0xcb42b1839b1826) (w 0x5242fa439b831a 0x8645ab834f055a 0x1834182861309a6 0x30241cd81e3065a)) (q (w 0x2ec4a942ad831a 0x3234156854d12ea 0x78e0c681e30dba 0x6340f185590559) (w 0x15340a481be83c7 0x323460486e912b2 0xe6c0f185ab0b66 0x23c0c0418d831a)))) (q (q (q (w 0x36345a941e3822e 0x176c3158610855b 0x4f40f1800d065b 0x16bc2a681bf028e) (w 0x70a0dfc5a10b66 0xe3a0f1c5a10b5e 0x1d2450a434f9a9e 0xd3a1cdcd910a66)) (q (w 0x70a1a7c34506e6 0x226c3c0834f0432 0x260c14c83050736 0x18342ee85d50dba) (w 0x6344b589750a9a 0x6fe0df834f92d2 0x78a1a7c4df069d 0x176c0e141e3898e))) (q (q (w 0x16842d7854d0c22 0x137c0f181be8c57 0x12cc1a7862b069e 0x78e2ed8cca837f) (w 0x2a20dfc6e9037d 0x1c4c64984cd1a36 0x6041b88b570d52 0x2141e683cb165e)) (q (w 0x168447440a985aa 0x1ba42698de30b56 0xb24597854d0152 0x229446a434f837e) (w 0xe6c3a48ae48967 0xe6e1c78b091126 0x2f6c098833d1b31 0x1cd410e86ad0156))))) (q (q (q (q (w 0x1e0401388b105ee 0x207440d881f0f76 0x1bf41f184371046 0x28445358923149a) (w 0xe6c5118a5d128a 0xcf625b837d05b6 0x26f4315c7491381 0x1ba449f89a08d53)) (q (w 0x1f4c09887708d5b 0x9c17b821d0156 0x208c40e87bb0f02 0x293438a83e3086e) (w 0x25145088a6b1246 0xb6c1cd868315de 0x12cc35486ad067a 0x100c37286450c9a))) (q (q (w 0x33ac02e85131aa6 0x16f408b80cd027a 0x378c30684b70dce 0x3641a784710b5e) (w 0x1ba436e818d000a 0xa94139854d0152 0x2cbc65584a310a6 0xaf41be83cd068a)) (q (w 0x2a60df82c90796 0x1fc407a8b09071d 0x1b9c16d8307105a 0x5444486fd063e) (w 0x4f45ae885f13f2 0x2a40bd8d5f0232 0x1ba436e854d031a 0xf341a28b2f1956)))) (q (q (q (w 0x6fc16483cb06fa 0x2a468d82128153 0x6fc2a682c910a6 0x4c62ea89048153) (w 0x3410ccb570431 0x8662a68218854b 0x44655874910a9 0xa9410c8013113e)) (q (w 0x6fc09886dd0152 0x2a62a6832d0a9a 0x70c04582c904bd 0x15340988c1310a6) (w 0x2a20dfc0a910d6 0x8662a681310b92 0xb3c08b83b113e5 0xf3410c86c70dd2))) (q (q (w 0xf643738bd716ae 0x304c00680110026 0x2a4435854d0262 0xb2459781168433) (w 0xf1a152c6c70dd2 0x8d40a5836d160e 0x9cc13c81bf054a 0x3400986e70432)) (q (w 0x2a4609886b0262 0x177c0ab40a98a9a 0x2a40c6850d0a26 0x52e2a4813117ae) (w 0x420dfc5371ab1 0x1524098814b10d6 0x8662a48c128297 0x14dc384414b8296))))))) (q (q (q (q (q (q (w 0x4c006814a846b 0x55a0a5c5490262 0x21ac0a542798012 0xf7c3a28a688297) (w 0xcb62d285ea854b 0x190a19ec6570d09 0xc21a7c6af0846 0xe6e381823f0826)) (q (w 0xd7a1d8c53d1921 0x135428d8943166e 0x12ce1b88396886f 0xf5c1b4836107d5) (w 0x14cc6a343d7820a 0x14f62ec81b687d7 0x1726386866912e9 0x154c2f5c6e30db5))) (q (q (w 0x17264ba85c90ace 0x11f63a9847d144d 0x1b7451387451449 0x11f623e89c918ce) (w 0x25d423e82591431 0x360436f8a1a84b3 0x4642e48a1d0a42 0x52450b85c30476)) (q (w 0x11f612c8141126e 0x230c5de883504a5 0x27240a285c9144e 0x28943a28a0304b2) (w 0x3092129c47d0dba 0x28643b583cb04ae 0x9642e4830f04a6 0x89c12f42539392)))) (q (q (q (w 0x9663a18a2684af 0x272436e8a251886 0xf7c512425384a6 0x27b223ec75b061f) (w 0x94c2e4c3b50dba 0x190e2de873a84a7 0x94c47785290f3a 0x286c2e489c9073e)) (q (w 0x1a1659883c68b93 0x172450e85eb12e9 0x1cca2e4c4f5085e 0x1d0c18746a98cd2) (w 0x1f42187c5c9144e 0x1fc30d45c985b6 0x1b041268265163a 0x2a0c5558b808c37))) (q (q (w 0xdc3cd87991612 0x1ab6193852901ce 0x1842360c3df1329 0x101c21946db8a9a) (w 0x103431c4497892e 0x10aa31cc701047e 0x16a460846fd894a 0x1b6e2ee86da8e27)) (q (w 0x18a238ac31f1539 0x1ffc4124733976a 0x1d4e2d684f28e6b 0x18323e8c5dd1889) (w 0x1d8c4fc48358906 0x217e2cf860c90a7 0x12e41ea48a58baa 0x23a626680ca9163))))) (q (q (q (q (w 0x160c4a9cb1b0c45 0xd144acc4ef0daa 0x152c286495f8c7a 0x1e3e3c78dc892cb) (w 0xf6c2ee896510a5 0x117c23283b50f1e 0x1d4442a478f88d6 0x1d244fc478f8f1e)) (q (w 0x1b743a1883090a7 0x370a429c853133b 0x7e440b49a985b6 0x21542ee8e00902f) (w 0x11ac22f846510a6 0x1b743ad88309357 0x27162ee89649377 0xf6c4e289bb1b91))) (q (q (w 0x215422f846b08ca 0x26ac4fc49bb90a6 0x1d940ab49ab9376 0x1d846e4854d1912) (w 0x27e44d5850d0a2a 0x32fc42988551376 0x11941ed846b0f1e 0x1cd444f43db88be)) (q (w 0x20c43ad8dc90eaa 0x11941ed885b07be 0x28fa3c7c46b08be 0x1a2c32e83e30b2e) (w 0x209c00a834510a7 0x209436f836313aa 0x20b43c7882b01de 0x21543aa889f0dc2)))) (q (q (q (w 0x1d7465f88610e86 0xf6c42d83df1062 0x1e3e235845f08ca 0x20ae4448bf11049) (w 0x21543ae8cbf0f1e 0x216c1ef88310e86 0x11ac22f846507b6 0x165c07a8a3e8f1f)) (q (w 0xd8c4ea8015068a 0x1dac32683e3104a 0x1b8c44486e1105a 0x32fc36f88270d16) (w 0x1e3c3ad8dc90eba 0x1d0c42a8755113e 0xf6c42d83df1062 0x56235845f08ca))) (q (q (w 0x372400a873507b9 0x20c43aa875b113e 0x11941ed885b07be 0x1d4a00ac46b08be) (w 0x176c0dc43db8ab2 0x11962ea81b888bf 0x2af239ac3df14d1 0x1b3c63f475387be)) (q (w 0x3743b646cf8da2 0x1e5e43987968f1f 0x4c412c00d0029 0x175c413c4c91832) (w 0x158430683050c26 0x13543998a7e905b 0xd6c42547338a3e 0x216e2c68a6c9097)))))) (q (q (q (q (q (w 0x2b4453c82ef09c9 0x32c25580c285df 0x22261668b3090c3 0x18c11f80a502d5) (w 0x26ae3ad8a44814b 0x26ee54b8d650359 0x12c625784b10a1d 0x17ca4f0c42317c1)) (q (w 0x1b544a949e3893a 0x29e40ea84eb068a 0x175428841d595a2 0xf6e08383da92a7) (w 0x298c22984c91689 0x1b643d449e787f2 0x1b7403646d38da6 0x19c63c850c80db))) (q (q (w 0x32033c5dd0a96 0x1a5220ccbd70832 0x129e2bd84a70906 0x2a0c3498c3b09f9) (w 0x1d0c4d246938256 0x1334263869493ff 0x28fe3528538945f 0x2f20d4c1a912d1)) (q (w 0x14344ca42bf857e 0x298e2ce899294bf 0x1dac32689690dc2 0x2f7439c4a85932a) (w 0x262c1a28bb6953b 0x20ec456875d0e56 0x135428d8b7d0d9e 0x1774542472b8d16)))) (q (q (q (w 0x2a165758743134a 0x262c36e875d1345 0x2aae5428da49547 0x12a4687866709a5) (w 0x159438687370e76 0x2a1409f848313fe 0x18ec52f4aad9556 0x266468887370e56)) (q (w 0x1c3432689930352 0x133c4c884c70aca 0x2aac2c1813f155a 0x1b744d189ff150a) (w 0x106428941a98dc2 0x259437e86108e57 0x1bf62a585db08be 0x213c48481e30d0d))) (q (q (w 0x7d445d46878b66 0x184c2ef8a2f125a 0x1a1e09886870c1a 0x22ee26181f51649) (w 0x34aa4ffcd6712d1 0x17744ff850d0372 0x25a24ffc54b131a 0x2aca4ffc9ff0ffe)) (q (w 0x194c4c84a2f8e86 0x1b844c987ff0b3a 0x8e252fc6df1332 0x103421c4a85859e) (w 0x2aae3ff8104881b 0x152c2ab8a631329 0x197436f899894c7 0x27fc52f8994955b))))) (q (q (q (q (w 0x26924cdcd671336 0x266e4cd8a2f945e 0x4144cd8aad14c5 0x17fa38ecab30e3a) (w 0x207442c843d02c2 0x266e3ad8ab282c3 0x1c744d04a5f932e 0x170428c8d788e3b)) (q (w 0x298e3278ce28b83 0xef639c83bd0789 0x1c744c88aab14bd 0x62c4c443c59342) (w 0xd8c4b4418b8256 0x2ab66458c208e3b 0x297a55ac54f1581 0x35b252fc9a113fe))) (q (q (w 0x24b42cb84d51906 0x1b846d7899316ea 0x1c7448483c51566 0x6a44718a5f132a) (w 0x6a4471818b1342 0x26544d083b5132e 0x62e4d0899b14be 0x2eb20d4c19503d1)) (q (w 0x28ba1e2cb391112 0x18fa0c5c9a10316 0x19844c8471d8ac2 0x28be3b089969337) (w 0x1dc215fc4b5057d 0x24fa25ac06900c6 0x129e25484a70e6e 0x3364253884f145d)))) (q (q (q (w 0x213e0c58aa2894f 0x2a02253c4a71342 0xa3c1ba4a5f894a 0x2a063b189a0851f) (w 0x11c68e4aa39566 0x2acc1dd89a0808f 0x1d844d043bb8e32 0x2a8e38c8aa29573)) (q (w 0x319a562c5dd1a21 0x304c34a4ac78292 0x152409885b31a7e 0x22744964acf8d82) (w 0x264c60f85371906 0x1a1c1dd86e70992 0x262419286f70a92 0x1b0405488e3031a))) (q (q (w 0x2b3c38c8ab31342 0x2a8c4c586c10296 0x1c6455989a1145e 0x10f402084168777) (w 0xd8c49f44178866 0x992343c9090316 0x45a49fc267150a 0x51c0bb817f0a8e)) (q (w 0x33620bbc009001e 0x129c30645478d82 0x5dc2a344a78c22 0x1a1c0d380730316) (w 0x3b41ea84e482ef 0x1a1e213851289cb 0x213a542c5dd094d 0x16a434a484f8e0a))))))))) (q (q (q (q (q (q (q (q (w 0x213c3a489a09547 0x2b3e1068b1e9567 0x10e257ac5411509 0xaec05e44399a02) (w 0x2a8e2cf8aa28577 0xf8c345878b0c79 0x1e3a582ca7915a2 0x50c0bf478f81d6)) (q (w 0x2c1e6ed88ee8287 0x3542589c5dd0a19 0x11266d685130892 0x26122bfc57f02d1) (w 0x1b544ae4b158ffe 0x1f0c29f8a04962f 0x28ca336c66d1466 0x21fc51947538ea6))) (q (q (w 0x21fe6f78abc8f87 0x2af647780bb11e1 0x28ca58dc4d51095 0x21fa58eca230176) (w 0x3bc4ba4b1f8dca 0x167c2d481c2965b 0x10543ea80da965f 0x1f560738dba882b)) (q (w 0xc22150c69b0541 0x2f9206dc30701b6 0x23ee57b814d11f6 0x2bdc593842b0a25) (w 0x139627284ee966f 0x2cf62cf85a9113d 0x11820c9c19303d1 0x16ac27d4b458dba)))) (q (q (q (w 0x25e145809689f7 0x19b2145c5d71209 0x9d4615466d82ba 0x1f3e2d487ce920b) (w 0xde25a4c153195d 0x1bfc20743798b6e 0xfae32f83ea881f 0x2b3a2dcc1450b71)) (q (w 0x12420a4acf8a76 0x13e618e84f8882b 0xbba2e4c31d0b91 0x1bfc01842ef87c6) (w 0xc0638083008063 0x1fea023c701008d 0x20c4f347fb8e02 0x22ee03588ba8107))) (q (q (w 0x2920b0c53b02c1 0x7bc2b440a5824e 0x47e27b811e83df 0x75227bc51f1441) (w 0xac405e41d581de 0x2062c0cb018a 0xd8c64242b18e0e 0x15a605d84df022e)) (q (w 0xd042018c0d18e9 0x40c4fe89df111a 0x60408c85690106 0x1bd4045817f19d6) (w 0x147426a80bb09be 0x20e2b180010c9a 0x13243518435186d 0xd401984530c5a))))) (q (q (q (q (w 0x604000864d0176 0x16432440358ac6 0x33ac01a801500ae 0x19ec2b1864d02fe) (w 0xd600080831ac6 0x358c326813b04a1 0x319c4b542518002 0x241c42582db190a)) (q (w 0x10d64c2817b01f2 0x212c3098ad7120d 0x25ac20d844505b6 0x5421a813b04a2) (w 0x135401a808100ea 0x358c2b182b10a3a 0x2ec041898512d2 0x1bb433d40358002))) (q (q (w 0x1dc00a40758002 0x1b1c3768ceb04ee 0xd46a280750116 0xd600084df0ac6) (w 0x1d605d8bf11909 0x1a0c34084791371 0xa9c19887c08107 0xc1c01283090446)) (q (w 0xb6c5c784f7050a 0x268c4df812b01fe 0x2b4404184eb0eaa 0x135405d86f51612) (w 0x105207fc0050a3a 0xc243148a01093a 0x195409582db1bf2 0x437a89a3137e)))) (q (q (q (w 0x1fc428e84d50176 0x3fa111c7551082 0x1d5447f89fd0c32 0xd415880bb0002) (w 0x3bc4d140ff80ea 0x29d407f425191fe 0x3fe03a80350176 0xe0e12683830625)) (q (w 0x32c41c183ad0459 0x320c1b1865b0caa 0x195463a8a58875b 0x411687910fde) (w 0x8b628e84d50176 0x8b41268c430705 0x8b603a80ff15a2 0x27f463787910681))) (q (q (w 0x1d407f83ad045a 0x2b4400080bb006a 0x28042de8be681ff 0x21040718b990232) (w 0x38e05d80ff190a 0x3fc07182231951 0x10bc15880bb00ea 0x2ec6a44035806a)) (q (w 0x1c1405d887f006a 0x1d6369884a806b 0x284a071c45d0b75 0x2ec3aa80ff8cc2) (w 0x166a01ac0350002 0x5ae0b6816b024e 0x18c3bb859b0cf9 0xbca0b5c16b00d2)))))) (q (q (q (q (q (w 0x72a111c2db063a 0x2aa2116c5b306ee 0x51c43d42b186b6 0xcc41834341827a) (w 0x14cc38443318666 0x131c26683dc8667 0xe0e2ee81b886ef 0x1c0c31489e309fd)) (q (w 0x1d6c50343ad8256 0x26421eec0bb1426 0xd8c489884b17e2 0x105605d8a1309aa) (w 0xe146258bf51429 0x218a1c2c37d05fa 0xf741c289c7082a 0x284c381830712e6))) (q (q (w 0xe16095851f0176 0xe1416d803515f1 0xf7606c857e870b 0x106e2ef8835183d) (w 0xb6c1838c6105e5 0x11162ec885e886b 0x1cec435841d1a1d 0x11e62ee850d0e6e)) (q (w 0x12762a5875114da 0x26a441d86cb0c79 0x14d453f87f10fd6 0xdf408c80ef0bfa) (w 0x1cec41f8a4f144a 0x152c2ee86df0dc2 0x1294308451d9426 0x16c41b345698bba)))) (q (q (q (w 0x22542b4860d1846 0x25942a5831b0a3a 0x1b84512431b8bba 0x1c342218d2c8a3b) (w 0xd9c5f181b90e6e 0x183409f848314be 0x6e647f854b0bba 0x1faa18dc49d0635)) (q (w 0x19346c1416382c6 0x261456a870d190e 0x14d4667879f103e 0x152c46b8b151426) (w 0x32e2221c31d0246 0x284c29a873b06fa 0x18343088583099e 0x152c49281ed0886))) (q (q (w 0x110e077831d0bba 0x16c41b38a5f0c21 0x17742a5860d0b46 0x1274221851c893b) (w 0xc6e18d8aea8887 0x27fa033c0671619 0x1cc437184770886 0xc6c4ec44438372)) (q (w 0x6e403389bf0886 0x1834241861080cf 0xd141a189d88373 0x2e3c17b8327137e) (w 0x21b436c878112ba 0x3bc30a86271afe 0x2fe46c1431b8a6a 0x17540d5434380d6))))) (q (q (q (q (w 0x28d430683050c26 0x18f427784d50b06 0xf5425a840c8357 0x135c26c8497172e) (w 0x312206c5350d96 0x2f8c40c8367013a 0x1bf459b842b02a6 0x1a342068b81146a)) (q (w 0x21bc40f88691286 0x6ac41988391506 0x1c2c4fd8a6100f6 0x293c3348a590c2a) (w 0x1b7c643853501de 0x289432686731426 0x2760048aeb0dc2 0x8044ec87911249))) (q (q (w 0x27446b83430416 0x3bc36f8c870c9a 0x19cc509853515d6 0x5a204ec6e1144a) (w 0x82e0358d831756 0x59c53f83b713b1 0x1e8c3c089a9086a 0x235c0d5883d0ff2)) (q (w 0x3bc18e87010416 0x23ec4ce41ab8a6a 0x19c37e8af714da 0xede33486730e16) (w 0x103626a8abb1701 0x103404e83b71469 0x3bc38581ab137e 0x296418d821f0a6a)))) (q (q (q (w 0x19cc5098c870cd2 0x293c3708a250c9a 0x341204ecaeb0dbe 0x2b746d68947166e) (w 0x27408c86730e16 0x27401c8a34813b 0x1b845128a610a6a 0x2763398a130c9a)) (q (w 0x6ae51a89e50071 0x2894339864d14c2 0x11240bf431b8dc2 0x23fc334870b0636) (w 0x13643bd431b813a 0x2ac3eb87b70eea 0x250c433828c876f 0x1a3c10e809306ae))) (q (q (w 0xb5419788d7076e 0xb0c3a889d915c6 0x8ec11f823d1a36 0x249428685bd116a) (w 0x6046ca842b01b2 0xb6c1c880170dfa 0x29c44df899d0d4e 0x5240a38a6d128e)) (q (w 0x29840338d55027a 0x1b845128aeb13f6 0x19cc509870b0c9a 0x293c3348a590c2a) (w 0x46404e88ff0dbe 0x193433981ab0636 0x19e3708a2514c2 0x1c14557876b04a1))))))) (q (q (q (q (q (q (w 0x261403386e1144a 0x6ae033876a813b 0xa362a580670e19 0x321c29a840d146a) (w 0x1b845128a130dbe 0x23fa18dc1ab11fe 0x1ffc18d43b78ed6 0x359a18dc09d130a)) (q (w 0x47c31444438a96 0x20cc3fc8a830d26 0x18f416d831d107a 0x28d428184d5137e) (w 0x1ffc50985350886 0x289436f8a4f15d6 0x18f224ec0670dc2 0xeda2b4c4d50a36))) (q (q (w 0x27418d8a59093a 0x261204ec98500ce 0x1ffc509428d851a 0x313441943b78ca6) (w 0xc742fd85690fee 0x27943b588ff04a2 0x2abc4fd8a611426 0x19c36f8a4f0e0a)) (q (w 0xb6c3708a2509aa 0x1ffc51a870315d6 0xc6c52c8b27137e 0x2764c2809d051a) (w 0x2c9c52c83b70071 0x23fc095851f137e 0x4645868a350356 0x293c5128067013a)))) (q (q (q (w 0x261453086df0dc2 0x276077863c80cf 0x9f20a0c141195d 0x5fc072850b095a) (w 0x133c043813f0c26 0x21e38e820f0aca 0x184c2bd80e30be9 0x1f7a071c565027e)) (q (w 0xb840678cad0676 0x8843df87930ed2 0x189c6718023050e 0x1602011ca790c2a) (w 0x235a067c1950b46 0xd45344195841a 0x1d8452141ab80ce 0x83e53481ab041b))) (q (q (w 0x8864928a97128d 0x9f607781250c65 0x261453085190071 0x293a143c1ab1486) (w 0x284c32e828d8dbe 0x261414388ff1186 0x130419e4287841e 0x19a43378a59190e)) (q (w 0x83c0d58a430a32 0x15a2170ca13130a 0x293c509881d15a2 0x83c337867305c2) (w 0x6ac29142e1930a 0x1f8c3fc84348637 0x3bc6f386931092 0xcf618e812b0e06))))) (q (q (q (q (w 0xe4e0d583931485 0x8140fc870f0441 0xc741c985cd067a 0xc6c5368a93137e) (w 0x26140d58a430a32 0x343414380ef05c2 0x29b20d5c1ab1486 0x2bac10742218e9e)) (q (w 0x4f4418420f8356 0x1d845344287828e 0x2f4c538818085c3 0x1bbc512820f146a) (w 0xc6c2a6820c8637 0x1bbc512820f146a 0x8343718a68841b 0x135c26c82dc841b))) (q (q (w 0x154c1708a428637 0xa1c538817f0a9a 0x28d4106810901f6 0x8363778a25041e) (w 0xa1e277831b09d1 0xb860a385511265 0xf52106c20d1309 0xf8c277863d08f6)) (q (w 0xcf612683948637 0x262a1c9c4a7132d 0x62e3ae87550316 0x2a1c5418bc7060d) (w 0xfec27943958e06 0xfee242862c876f 0x11ee33282290c35 0x97a24ec84f1501)))) (q (q (q (w 0xb411944a78802 0xb4414a8441011a 0x8a423d826119f2 0x3484332805906ea) (w 0x49427e402d849a 0x26840c68cd8811b 0x28bc24e898b109e 0x174a119c84f1342)) (q (w 0x213c55c437581fa 0xd44ca4441932e 0x26842ac854d1326 0x1b0223dc441109e) (w 0x34f224ec441131a 0x1a421e44ad8806 0x269457a8440899f 0x148e09389708a33))) (q (q (w 0x262c082817706e9 0x268445189890646 0x13ca0bbc233109e 0x2a8c30983238902) (w 0x1a5401a899302ee 0x2a142eb85e1132a 0x11ec55989a50726 0x8cc42789a11146)) (q (w 0x337a0bbc4410bee 0x26821bac06b03ea 0x34421c9c84f0a8e 0x320c0df447b88ce) (w 0x24b428c81ed1326 0x1bdc0548c8911c6 0xe4c0bb82331312 0xeec4cd89a50882)))))) (q (q (q (q (q (w 0x213c4d0818b1346 0x213c4d084311212 0x1fe453c8a8c837f 0xf8c199889b1126) (w 0x1cbc4cc8af10d12 0x6fc2d986e5159a 0x26444cd837d057a 0x268c1dd8be9093a)) (q (w 0x8cc4c486f70316 0x5dc220884f1342 0xe4a0bbc393134a 0x62e22089a5150a) (w 0x48c4968c890861 0x26240c5854d11c6 0x26941c981770466 0x1d2442789a10882))) (q (q (w 0x25da0bbc84f1342 0x1d2451b8a351956 0x62e38287c30eaa 0x36420dfc5d70c19) (w 0x175c0db4233855a 0xab61b68176836f 0xdb61ef87571449 0xe4e232845f0021)) (q (w 0x28921ddc5411149 0x4ac27b44318b1e 0x64a220c31d1bf2 0x64e5e582d3072e) (w 0xeda1cbc5ed196d 0x51c34343b78b52 0x12761cf8bc488bf 0x13de51a820f1449)))) (q (q (q (w 0x10d228cc5e708f5 0x151e18e87030256 0x34a22bdc2d504d1 0xc2427f880303ae) (w 0x1c0c6fc83590b82 0x163416d82230256 0x1e043d187f909aa 0x2dac4198a83107a)) (q (w 0x1f943ea457f81de 0x1ffc47045c18562 0xad412a45d391da 0x33e2ec80ce84ab) (w 0xad62ee886b1a21 0x18322ecc41d0121 0xa9c09945e78b5a 0x17d618483070662))) (q (q (w 0x1c5418482a70651 0xca616d831f0dee 0x5da30dc5a915cd 0x85c602462d8dde) (w 0xb840d28881002a 0x114a0d2c1490aa2 0x37d4014841d0cee 0x152426485a9076e)) (q (w 0x53400a402987ee 0x2dfc6ef421782aa 0x1bcc51643b782ee 0xd451344538dea) (w 0x196e3a08633946e 0x13e027804d0621 0x5345f289530831 0x155430d44198a92))))) (q (q (q (q (w 0x19de37784f68c37 0x19ee2c685911229 0x28a233ec3df0315 0x2c24176468187be) (w 0x147c18e83850fe2 0x1dac2f588ed135a 0x28445028a0b09aa 0xbb6326865d0c9e)) (q (w 0x1d21c2c25311dd 0x17ae4ba89070a3e 0x1cea341c0671485 0xa3c35446878bae) (w 0x180425784470d6a 0x93433488a70c8a 0x1424386428f9582 0x19a44538b270a06))) (q (q (w 0xc3e1878a02888f 0x52147c28f088d 0x26fa088c1110c6e 0xa3c4d984478eb6) (w 0x197401c45038dba 0x152c19089af1362 0x145c28185f70aae 0xa3c36f89b51372)) (q (w 0x14d4275428f9ace 0x1e2c4d680551716 0x189202ac9b51716 0x133430943218d1a) (w 0x1e6c2c189628a07 0x360a2abc16d193e 0xa3c4b54601903a 0x25b424e89868c4b)))) (q (q (q (w 0x1d743a1828f0c4a 0x238231bc28f11c2 0xa3c31b868d8aca 0x25b460789868c6f) (w 0x18943ae87430d2b 0x214c4b94625851e 0xd6c38e897b12ea 0x5dc37083b7120e)) (q (w 0x1b7c31b86250dc6 0x2ec48b4625851e 0x1b740334637922a 0x2ba2312c6250d47) (w 0x1d3c65046a7851e 0x189435389788d53 0xc3c50b428f851e 0x189628f8c40861f))) (q (q (w 0xbf43af87a70afd 0x1a9e48080bb041e 0x1a9c35ac6e302ed 0xa3c2b08567148a) (w 0x151c4ed45678a2e 0x1fdc3f58a7f06a6 0x1e9c09580ef0bf6 0xbf400285651202)) (q (w 0x2ec107870314ca 0x2ec3ad820e86a7 0x5dc1a98a450a8f 0x1b8c1478567142a) (w 0x110c4c38d67146e 0x32845224353930e 0xd4e36e83530acf 0x982353c1231175)))))))) (q (q (q (q (q (q (q (w 0x289a130c2490592 0x33ea1a9c3530dc2 0xeb2360c68b06b6 0xc7435a40418082) (w 0xf7c68643ad851e 0xc2437d82f28d8f 0x1c0c3fb87eb1bf2 0x11f2369c2db0256)) (q (w 0x1bbe29283b50afe 0x13da37dc2a715c1 0x1b8c37081770dde 0x13d41d686c70dba) (w 0x102c27e43ad851e 0x1b745e44137826e 0x19a43b58a190817 0x13da363c6e111de))) (q (q (w 0x1b1c26f86dd0eb6 0x23c43b58a288ddf 0x1c1e3a183528dfb 0x1b1c26f86dd09ee) (w 0x165c36787a88e17 0x2462367c65d0d16 0xd8c46d475786c6 0x2ac436787570ed6)) (q (w 0x359c0bb8acb0a2e 0x135438586e30dbe 0x1b7427b86ef0dfa 0x1b1c26f86690e0a) (w 0x239a385cb330ddf 0x19a4385875d0ed6 0x1b7434146ef8dde 0x1bbe3ad86ef0e17)))) (q (q (q (w 0x137c37786dd09ed 0x2d8447946c78d8e 0x1b1c41486c70886 0x1dac4bc46c78cd2) (w 0x51c00a46ef8d8e 0x177463c89c48eaf 0x1b1c37789790e0e 0x25e2377c6c711c2)) (q (w 0x314c45c477b8d8e 0x5fc4958b4100ba 0xbcc08c8135068a 0x1fc440e8781086a) (w 0xb6c2b48b05107a 0x10d628d870307c6 0x2eda2b4cdaf0e0d 0xd4c383caad1112))) (q (q (w 0x15a44218743011e 0x3646e08d5f0302 0x146c4258907086a 0xbf44b9897709aa) (w 0x1c34326871d020a 0xa3c371817705b6 0x1b1c3bd86ef11c2 0x10d6363877b0d1a)) (q (w 0x10d436386df12f5 0x15a63708974886b 0x10d638584350d8e 0x1442346c6af1b69) (w 0x1d7434146ef8eae 0x10d44b6870b8dba 0x4f428844358d8e 0x1d6c21a46ef8dde))))) (q (q (q (q (w 0x10d636386dd130a 0x1b1e5db8b011725 0x1c764b983e312e9 0x160c5188cd109d1) (w 0x1dee0958d148eaf 0x168c008c0111049 0x422d1c5b115ae 0x308c0f180118026)) (q (w 0x19744bd478b8a06 0x14c429d8a028f3f 0x1abc2f687368f83 0x1f7e3ad8a348f87) (w 0x1fbe27b854f1425 0x1fbe3f7855b1425 0x42401cad1050d 0x2c3a2d3c5a70b6e))) (q (q (w 0x209610f85b7962e 0x2cca414c31d1511 0x1e52418c6dd1a1a 0x26a40b482a7007e) (w 0xd2c42487f90f46 0x1ccc2808bb906b2 0x4ac07784d50a3e 0x28a451e8a190e06)) (q (w 0x15fa41fc31d05b6 0x47c349457f8ebe 0x1ccc53f87e3150e 0x47e28f831d05b6) (w 0x1a4e4ba873312ed 0x145c3338c390a01 0x4ac381823b0c7e 0x1e52333c28f086a)))) (q (q (q (w 0xbd4111821d0696 0x36c15387cb0f1e 0x21243fc87811bf2 0xbf4002862f0cce) (w 0x18fc3f7831d05b6 0x1c0c35a842f0dba 0x1d7e14784350256 0x10d431783ad107d)) (q (w 0x1fbc2a7855b0ac2 0x1ad421786dd0c7e 0x20c420478f851e 0x1e3c02486670ebe) (w 0xb9c14782fd0e06 0x1d6c51446678d6a 0x1fbc2a785610ebf 0x20fe21786dd0c7e))) (q (q (w 0x20c0b485930081 0xbf407784e90af2 0x4ac381831d05ce 0xeb450c404195a2) (w 0x1e8443280410107 0xc240f887f10fee 0x1c0c095878f0cce 0xc7416d862f107e)) (q (w 0x145c21a828f0d6a 0x18fc3f7855b0ac2 0x20a020c42f0dba 0x10d4020883f09aa) (w 0x10631f855b0ac2 0x18fc2ad85610105 0x15fc0cb4083886a 0x10d4147831d0106)))))) (q (q (q (q (q (w 0x18fc3f785610a2e 0x10435a842f0dba 0x31941464041907e 0x1b740208a131076) (w 0x235c334857a8107 0x10d402e806b130a 0x7c636e80411426 0x86c0f888770849)) (q (w 0x1fac6f68b8f13b2 0x1d6c512858f0106 0x1b74147831d05b6 0x1ad421a80e70082) (w 0x106c0f18b648107 0x24dc463854b12a6 0x2d4a146ca19142e 0x63c13583390486))) (q (q (w 0x1e943e580970366 0x2e44653876d0f1a 0x1b4426b87e70dbe 0x165c42584ef0d96) (w 0x48c08e8127051a 0x18bc2e081690232 0x39c02082fd000a 0x1e843f18a8706b6)) (q (w 0xac43f5883b0efe 0xb6c36e80830d06 0x10d414786b5063a 0xce46cb8b528367) (w 0x6c43d2818f04d6 0x48c093815f194e 0xd6c07382fd000a 0x1fac3bf87e3150e)))) (q (q (q (w 0x57e18e82db0562 0x57c18486fb1351 0x1b2c26b84d9003a 0x18bc2cb884b09de) (w 0x2a1c07382fd000a 0xac43f5883b0fc6 0xa3c35a831d05b6 0x110c4ba415f886a)) (q (w 0x57c50c8a17031f 0x1b7404186830366 0x285c2218dd882bf 0x6ce21a80411432) (w 0x90e503844312e5 0x1040d98535140a 0x1b840af84350106 0x57e36e8d0c8107))) (q (q (w 0x16dc592821b03e1 0x130432e812303f2 0x14ec16d873108ee 0xc740208a1301de) (w 0x1b7421a828f0d6a 0x293c643815f0442 0x1b8436e8a250082 0x123c151415f8dbe)) (q (w 0xb2401582608367 0x57a015c2730492 0x104121415f8eb6 0x7d43cf8b2483e3) (w 0x2ebc45c84b70246 0x106c28186131256 0xf8c29a831d0b62 0x27840e1424392f6))))) (q (q (q (q (w 0x1ad41478c230486 0x25e4483854b086a 0xb541e6424383e2 0x1e6c39385fc84c3) (w 0x1ac0fa8169193e 0x24ec09182611196 0x28e459883e3035a 0x19a4221802b1232)) (q (w 0xa3c18e82e70486 0x7c429a86dd0d06 0x1b7c21a86b501de 0x7c43708a1883e3) (w 0x90c370818e8487 0x1d74486418f83e2 0x90e3a1868283e3 0x197435342618dba))) (q (q (w 0x24c445f853507c6 0x1d744e389cf1392 0x37342d18abf0f16 0x1ad418e826106a6) (w 0x152c0208435051e 0x1b74341818f03e2 0x1b7434188310dc2 0x20c0af86df031e)) (q (w 0x1dec32e820a82bf 0x2cc416a81ad1192 0x25dc334802b1842 0xc741738a2b07c6) (w 0x3bc0418917051e 0x1b8450b85350d6a 0x1040af8a05086a 0x1d744e5402b8dbe)))) (q (q (q (w 0x1b740af8a350056 0x20e36e87de8057 0xc740b387e50445 0x39c19b82b082bf) (w 0x6b62eb8010831f 0x7c6281860d060a 0x1b8428b84151405 0x1ad418e82db1ace)) (q (w 0xa3c21a802b0082 0x1d7402089c712e6 0x379a105c74306a6 0x21043698df903ae) (w 0x2c142fd87f10f36 0x25d44bd897f04c3 0x1c0c18e82fd000a 0x1e7c59685290256))) (q (q (w 0xa3c36f87430eba 0x82c35a802b086a 0xbb4130426b8dc2 0x27b44e789d301de) (w 0x13d418e82fd000a 0x1d0c3ae812b0e06 0x2b7c08f42618a52 0x1b7c13083530cd2)) (q (w 0x104015826b0e86 0x10d4382828f0dba 0x47e10586e10d6a 0xd6c146c1ed02bd) (w 0xb9c1db8915126e 0xd8c6d7811f05db 0x1b8413586df04c2 0x10436e86b50e0a))))))) (w 0x1d0c1a9828f0256 0x10d4015820b0a52 0x23f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,74959636293042663672438869),(2,1491011),(3,1116962534630023253),(6,119860593524869),(8,14631420108),(9,119860593524883),(10,9798992004),(16,756690509506453525),(17,20942311772028407259450669245808007882336491326012478061715462),(19,126034243265919892595023877),(20,5030602150373538811198292566016133),(21,16711999574),(22,9408879935012157595799),(24,2109625641027444592700574591664153),(26,123703179010133),(27,693273020766173422891324063764),(28,6235476935654840655957),(32,16711999689),(35,7261870192367526728186649626689543),(39,104465886683271),(42,3969995467244518207959082323898528944991158297),(43,118758464233607),(45,118761685573767),(48,99135754527523827993419783),(51,138555177050236),(54,16979525732),(55,6383334649111002620040),(58,309517654065484471737440968733),(59,571997214891512034342143697031),(62,7969916788280344584325),(65,136903559749718),(67,1121520015763513489),(68,1117003217701371920),(70,103366625961301252495368217),(72,1148541614467653830),(75,1207024624592855044),(78,841829755338013664344149499929),(82,19608202243916197124102777795615334407),(83,69822882543159460287029401),(84,1139534415212847257),(85,389300641935207681905832873525591345864708),(87,389300641935232441916208542080267184160785),(88,6493970066010503446663),(92,69521425955105635424600198),(93,16979255381),(95,1022593784606455670780904267849),(96,9371986446864738492566),(98,62871743390167550533894278),(103,123709756268701),(104,130869245464505973024653331),(106,126035018231857714196570165),(109,6288274921542192701679705044205574),(112,124824616379946375282081811),(113,42208100649953348723276749690570506393),(114,564567459035597412695129923720),(120,7181353014),(121,140203236507823),(127,1135017065582633065),(130,1376313),(135,7084265880767993774144),(136,66498779238544156535169158),(137,6641530511650326749316),(141,693273021504043187489376247827),(143,136904701649021),(148,232759326963745275909612183559),(150,129660504112334830194294803),(151,1013431976714690705),(152,1139534415481471191),(153,307041168638452088749129244700),(155,103366625961301252696891399),(159,1121520017173250201),(160,106115154305177),(161,972895727683575944),(165,9335065929424383320257),(167,103366958029716727928627222),(168,11363464596172743024660),(173,9335065932723052347456),(175,217895582830901704302031716372),(176,69121965391603185937408012434232778777),(177,93391585744695292663595016),(181,67962460577095985751341483566418886681),(183,307041168638461097597651427356),(185,9187514469537230159896),(186,9150296695277598482455),(187,1474612),(188,1148541614534811849),(197,14362288214),(198,139103321989303),(199,2535519094830290084594336280002568),(200,255042247670922653255986462727),(201,67102504229048926839382158),(202,9297807599672186118169),(203,136904230862944),(208,127006345191593),(209,1148541614803255455),(210,118210990366873),(212,8191340761509711290510),(213,1134975281657454645),(214,1148541615004565708),(217,71334777741484990446018724),(219,9408979012007352016980),(220,123709958062285),(223,1148541614803345624),(224,999917878961954969),(225,119860593524904),(226,9298172442926566572048),(228,9335169517714511872120),(234,4650049776204838419509675913482319057916436505),(235,693275137234939515924220420116),(241,1013428677844263057),(242,1040455223679312073),(243,864791192133902361),(245,8191286718314182787217),(247,386578382959305066761281567924922548912145),(248,1148541614803320977),(253,140201625657527),(254,69218308948374753267679286),(255,548888),(259,262474421489161483201370275844),(260,139104127385772),(262,138550613057660),(263,138546787311701),(264,981897982156128310),(265,972870438513442949),(266,1040449724912705686),(267,118209782145156),(268,1139534415212945609),(272,139654889177185),(273,11363464595622852763668),(274,693273020434019437374643249160),(278,9335065910729531097228),(280,99517413433477),(281,2454463747326441687233791936340006),(282,113643491687322916472946713),(283,140202632290479),(288,1324087980348203014),(289,138555176247392),(290,106115691372716),(295,6896645723354821273380429553467412),(296,9297969744653746610197),(297,1121512867729973332),(298,1035932929870848134),(299,6494033129601170997381),(300,139652204830804),(301,695755551375809803273168797718),(302,693273020434019437374509031432),(310,9408979015303874142365),(311,140200686092471),(312,307041168638452088749129302044),(315,126459139006569),(316,6715326495144419672197),(317,7379508363184359145493),(318,2393557092255555536858890199359513),(319,12483674284),(321,140202632405191),(323,6896281736338437305702642129993734),(324,13134550210374361653293),(325,1148557008301678808),(326,1785000614550746757140843417747476),(329,108211995482281978876166182),(332,109962438058089),(335,1067478469704163518),(336,1139531665762689197),(338,1116962534630105175),(341,139654889799752),(342,139101174472756),(343,19608019637851744244579809760379093014),(344,93091900048575593386844185),(346,1148544363917926601),(347,113260906135695),(349,927846537203146886),(351,131402243891334),(354,419245490366227134823456305071734929915910),(363,841827035254919523731119710245),(364,76472860120872743329145000),(366,262470492295739760873408970758),(367,136352327786560),(368,118210990121095),(369,131407076245671),(370,693273021061361875310730182673),(372,1148544361770180777),(374,35227746895292722031784763275075592214),(375,1032473428561973812063675949092),(376,623991905946860888497117528197),(380,70126220897290829648175238),(381,631419242253950260462308360325),(384,8376907544552654404374835960995895),(385,11437260579666835849238),(386,123709823844559),(389,819741999438700567),(391,75264044950195159594098772),(395,1148557008704118973),(397,462802131894104388263474821567616265535492),(400,13134550210374361784356),(401,8117540287063730528404),(404,3456780220052196516919280683034774613589639172),(406,1148538315798208669),(408,93696104726487173115076630),(409,113643491687322916473086008),(414,8560329687830308921480),(415,103367511418528140332621849),(416,8265109703064537825376),(417,2109588498292093060308836764778513),(419,74957828512123440136380501),(420,14905446626656480772125),(422,14020088505352482938909),(423,1148545463832207567),(426,76774759444278642153078838),(431,103366958029716727928602697),(433,140200685936797),(435,1135026966690889852),(437,106115624247453),(438,954829647966298196),(442,20106967018098210707647579968088752145),(443,8302016732800453058632),(444,1139523418150256797),(445,1135011022027219100),(447,139096274837577),(448,1117018059967373385),(449,1148541614534877319),(450,1121512867729408024),(451,1026943868463816800),(455,11363739317949035880468),(457,1013428677844238471),(458,1022565072027804383796517068822),(459,9408956492909435781240),(461,257522661258232974810745610247),(464,108203214782563847118823494),(469,140203169161399),(470,1121523307318534169),(472,1117009262330716185),(473,1144019320927789214),(476,15906668685),(477,123709756727509),(478,9408875418768817766588),(480,126457259958377),(482,106115154288785),(487,1139540462862327995),(488,307041169819187842248950194204),(489,2231322579063310946033274303594518),(490,32039670540121858879045636),(491,106115020087353),(492,108311694327940),(493,1013427027301343385),(494,5679569915818564072930309405089814),(495,2072663),(496,1603336998251765833),(499,1040449724912836774),(501,99136381775375726545518600),(503,140195182403647),(509,8560320689428623818916),(510,99139628415845147576156228),(511,1026935627428962436),(512,102266461036689),(517,136903425531988),(518,255042247670936173401589596180),(519,13208337187768913027151),(520,108202698242201285713911815),(523,54504960150234700260387877024921362500),(524,8302003219252859297939),(528,1148538315932745878),(532,963883583378350214),(533,1035941177416278150),(534,1035945575865442438),(536,9298113844446847803421),(538,16711999512),(539,267426484357436314166170918985),(540,6653180060358790731307307306770440),(544,160630891486083492514140404995917533618196),(546,1013430327178862751),(547,138550679707702),(548,8597218685024631701641),(549,1906764406486890619787100750528532),(551,574473699433001609407595872390),(552,8560262140434176327816),(553,126458199482487),(554,12839492374438441771036),(555,7674714831655569309836),(556,1148541614803345562),(557,15053020595190753755202),(559,1040450275608043655),(560,139104865665144),(561,1013431976379195590),(562,1013430327178879111),(564,67963718123630520544414784668303507460),(565,120406322233476),(566,1013427024415490181),(567,139101643677801),(569,126034354072504369630814285),(570,960734561463297070718536327172),(572,1148541614534877385),(573,140203169399003),(574,116554742816852),(575,126941195970631135958433804),(584,62645041573335752944782998421450973209),(587,59489605733910268203474826212166672452),(588,1603342497152278564),(589,7084310912915574169664),(590,77078208451864951910629529),(591,66527366406229),(592,999917329071923353),(593,139101174309023),(595,6862949995027450962056),(598,1148541614467235911),(600,1076479072627450006),(601,1139516821416157343),(602,14647043593583743614985),(613,8117490733720443977873),(615,812120101089506725772176596997),(622,103367511432038939214684179),(626,56494339984084478408316045981397491718),(627,139654621560952),(630,140203169136814),(632,9334917239159027605525),(635,138552828133500),(636,693273021577825671729526317081),(637,1139534415615606868),(638,12617996333166656798742),(641,1013430876934611089),(643,968378385771577497),(652,140203169374423),(654,138555176222804),(657,693273021061321342364328034311),(663,15975740603193746694169),(668,1148548761964232863),(670,9335065931620386021460),(673,1040449725718405270),(675,6510272597),(683,2821300177236061059605807082560269325929971720),(686,990909029500002437),(687,977398225181523992),(691,139654889996414),(692,16711483476),(693,9187523506980571906200),(694,544992185599828041),(697,762659319474357768217977626628),(699,968391028141875336),(702,1139534415481462938),(703,2535541387423658314594162489860121),(708,1013430876733309081),(714,31133566511758590756855830),(717,15089819494548301324294),(718,761165517469425716),(721,123709890871453),(723,139103053660317),(732,972895729294188679),(739,13208337187768711438383),(740,26296424243129542303227924),(742,232759024658426834214059188244),(745,1121520012474515480),(748,1148544913673740489),(753,140201759989950),(755,1013431976446304413),(756,16980295848),(757,35227949719388759286372291338461159449),(759,9298163434072474353694),(761,262474119257666047147497807878),(762,3456784305434502404136173582022734745482526742),(765,583944149899419076058556067327289436848148),(766,1032472521277227706945060118553),(768,125732122559045669702803473),(779,8486475169636828758163),(781,1013427027905683604),(782,841829755743855546414513037332),(783,139652204798036),(786,15287886731636641957703365625053872145),(787,13134550211474074664996),(788,103366404595866019574505497),(789,139650191532086),(790,1744948),(792,1148544363716395151),(793,9371959417022582866041),(794,77077544409610694878814332),(795,1139528367697264668),(796,108202919607636518232317959),(798,102762421305909871135760404),(801,17114316895),(803,1148541614736023735),(808,1013430876867518665),(813,9371959417022582857849),(817,9298185882248535416899),(822,1117010368754556953),(827,138552827879548),(829,954848891298914397),(830,16980295801),(832,139103255052384),(833,138555176222816),(834,106115624190109),(835,140202833830078),(838,1148544913673674942),(841,529902416081003626732450127897),(842,824251101322657856),(846,138554371768524),(847,138554371768492),(848,130307430383788),(849,16711950460),(852,17047715937),(854,255041944922882352690147565590),(857,131407076245678),(858,2039860),(860,8191345273908451582099),(861,139648178266136),(864,7708197100478375192494320417800221),(867,140200686035089),(871,309515538445300146137526083613),(873,4772530995569819090252438557388883972264763412),(877,1148541614467711129),(887,999917878961709188),(892,1139534413736157332),(894,9187523501475093987352),(899,140200685838481),(901,16710893633),(903,1148544361770131625),(905,1013428677710029001),(906,93696215663658443332821014),(907,6896781864114308599323804630949908),(909,17047683169),(910,954873083440439365),(911,17047224441),(912,1148549312055591079),(914,170158465513752715301670901531484764012566),(917,8043753311868068372630),(921,26297272838395678129823769),(922,136347764326487),(931,1135043454063018049),(933,15089733919008555704326),(937,136353804714104),(939,56496753910251510352051510907788328985),(943,123159664631894),(946,140202632290487),(948,1751936540138848260),(949,136904768757913),(950,1769950938648330244),(951,8486502191785355886792),(952,1787965337157812228),(953,136352327729249),(954,1823994134176776196),(955,1842008532686258180),(956,9924825742699498405954),(958,1603340298196131908),(959,3514653),(960,3547445),(961,2454429081983027260142811110367254),(962,9150485859658302169097),(963,8264848494286016135264),(964,711652309847171095),(968,106115154387101),(969,1751958533056086060),(970,32040297616812779986280454),(971,108505150873358752861700110),(974,470472527085176068175894863945),(976,3514649),(977,3547417),(979,9371765728147973546037),(980,309521886043736398337828888605),(981,3416349),(982,140200551833772),(983,139104864895060),(984,3547421),(985,3383583),(988,972870438513459335),(989,3547423),(990,9150287705672744869909),(992,954873078675611673),(993,140203236450511),(995,864790092622274585),(996,3186983),(999,1013431976244912329),(1000,1148541614467752086),(1001,1783483730447679532),(1002,693273020434118518765669982216),(1003,1819512527466643500),(1004,9335007370532249829406),(1005,14942340130748496445506),(1006,16644374625),(1007,138552827191382),(1008,12886278269),(1014,7674714822309720457352),(1017,17047691432),(1018,2454463747326441646688199405412374),(1020,3547447),(1021,56830784621824533255351299632825557014),(1022,106115154411670),(1023,136904298799273),(1024,108207679151342560238952546),(1025,8458027275819615928346580479016966),(1027,812120101569158100485778120709),(1028,309516445619338751470278713373),(1029,119688268305299409180672066),(1030,140200686051423),(1031,869298644213735593),(1032,812120101089475198925517561861),(1034,2454463747326441660198998019047432),(1035,693275741587137331949891428374),(1036,1013429776952729733),(1039,3481929),(1040,3514697),(1042,17282012686477014263365474452278247429),(1043,1013429776953229513),(1044,2393542229418190921537392270819348),(1045,9408708752593296326708),(1046,1148554809278431433),(1047,11437553313092724842521),(1050,1013431976446271693),(1051,108202919607636520111366182),(1053,3514709),(1057,963870386419851397),(1059,138555109138552),(1061,309511609325692409056575504413),(1064,1148541612990914717),(1066,1143994578694602878),(1067,9150598491985956544632),(1069,9372080965826292457557),(1072,932341889620869256),(1073,139651399524424),(1074,3514711),(1076,3481957),(1077,123709488226505),(1079,3383655),(1081,3449191),(1082,3481959),(1084,2941239),(1087,16913465536),(1088,118757524684933),(1091,15237560108916392214578),(1093,119687567270473414545522717),(1095,9150598490336890331256),(1099,1022571721747150195846537592854),(1102,20106967018098210080453778412495118356),(1103,1117012568181407864),(1104,819738703185780789),(1108,309516445619338751469943169053),(1109,1013431976244936861),(1112,262468981064691778740520271876),(1113,900803496478711893),(1117,2109588498292093168398526557896721),(1118,7121280982050014674960),(1120,5756068766866458976280),(1121,136902687924377),(1129,139102583193686),(1135,139102583947348),(1140,8301958167859664355464),(1141,7932964725840985636894),(1154,7121222419309793493125),(1160,2454463747326441678224943078383636),(1168,1139532208941039644),(1172,8744783632612264747156),(1175,1117002664724045849),(1183,574473094121388434720839237764),(1185,107598382910852910686052425),(1189,9335079442970970398868),(1190,140203236532431),(1191,614086269754247217548077760657),(1192,93091014604860055328292869),(1193,1013430327178879126),(1194,8264952076524132671509),(1195,139102583947432),(1196,484618587817152357510885721671666388992020),(1197,12618036865012607426579),(1198,2109620692288900960889202582781972),(1199,484618587816944382677111784211198048182292),(1200,255043456596755788029891911700),(1202,1121520017173307590),(1203,9408866420359413891126),(1216,1067476821644902605),(1222,140203706294487),(1223,9408839382274747580574),(1231,8301899624911523545118),(1237,139653010145405),(1245,106114214781085),(1258,140200686092457),(1269,8412616104406569263134),(1271,125357748330601),(1273,1139540463197888669),(1274,139654889152577),(1276,1116972980930379896),(1287,76170886956408317247062180),(1304,8302030241949530955840),(1311,1148541612789588079),(1317,9408848405966474707008),(1322,693273021577830175329086578713),(1327,1148536666665394383),(1329,1603340847884836932),(1331,1148524020469506196),(1335,139653412790374),(1336,9297920205609078169724),(1337,1008923978503233625),(1339,140200686117036),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,12618009843414641926169),(1343,11363577188362450542617),(1345,3383639),(1347,3383607),(1349,2393542236369772647757286555721750),(1351,30225580658762184805892100),(1352,1013428127551529110),(1354,1148524020133838998),(1356,19608019699756604890786126845876289553),(1357,12617996333166656643094),(1358,1148524020603617424),(1359,93694961032856553415680031),(1360,31133234447846165530722324),(1362,103366367693365725098336287),(1363,569507430690105025280703774853),(1365,136904298799161),(1366,140200685994141),(1367,12147720312),(1368,977347096280104984),(1370,136903627710633),(1371,1866130252360779871084523250941964),(1374,1139528367697231896),(1375,1148541614803320991),(1376,136903694819497),(1377,1008925071840641096),(1378,1148544363917926606),(1379,1148536115432972441),(1380,1324087980348203017),(1383,84628386370167902683971601),(1384,3416405),(1385,11363739315200122454036),(1386,136904567357609),(1388,3449173),(1389,1866192158128120523177374324523020),(1394,7822288786995836600404),(1398,9150274193224595308596),(1399,16979525716),(1401,262470492037476332793191841836),(1403,118209782292615),(1404,109959216431156),(1405,968384434159108228),(1406,140200685994143),(1407,3088693),(1409,9408852893621573304462),(1410,1032479775533247785705746800660),(1411,9150539907249797234761),(1412,3416373),(1413,10367340416192292995092),(1414,136904768757975),(1416,2924885),(1417,1148541614534877382),(1420,9297843613625530097688),(1421,309511609399492896150295822365),(1422,1139547059529613432),(1423,16644874432),(1424,139654620708929),(1425,12544182333623511703572),(1427,127005875314838),(1428,999920078253432979),(1429,36572293687334791498874900),(1431,1013431426489106600),(1432,106115557081245),(1433,123158188236896),(1434,7822320290747717984280),(1435,65289927286993157224734870),(1436,106115154444445),(1437,972863841443577989),(1438,9150598491986426708088),(1439,3449175),(1440,106115489849489),(1441,106114684649631),(1442,16980295800),(1443,11363464596172743024676),(1444,118210453495967),(1445,1139542110183596189),(1446,103064763441275221303656456),(1448,9150454357554480742416),(1449,93696104730989123407880230),(1451,139101174472878),(1454,9371914347487110922366),(1455,138548666441752),(1457,8412616123095850721344),(1458,981901280825409620),(1465,954862087519248519),(1468,9150233644879191466009),(1469,138553498271809),(1473,933434598162037657476048125972),(1474,9408839379524156366998),(1475,1026930674592751688),(1477,8412616117598292582454),(1479,11363577185613537116185),(1480,1026930671908069381),(1482,13208400238163494821961),(1483,14610298737421724516418),(1484,140200014872726),(1485,99135643847065983477424198),(1486,102763306745121808962527257),(1488,1866199586675567090989660689842196),(1490,864791196093325337),(1491,93090424309049696622772249),(1492,314463369482712331315556114457),(1493,2695449),(1497,1866199586675566982899421140910088),(1500,1785067471473744751977227037753366),(1501,99135754527523827993419784),(1502,140203706032311),(1503,13134550210374361784388),(1504,1040437078246555702),(1505,102763306749625409193877524),(1508,138552692973652),(1509,106115355779217),(1510,7379409246058533036055),(1511,1148524020670832788),(1512,16711483516),(1513,972895729159970963),(1514,67707446857794294348103816),(1516,124523196739434889154707524),(1519,125732122559049518329397256),(1521,1013430327178879174),(1523,140202632208556),(1524,140202833797310),(1525,1148541614467588279),(1527,292182262422707962826025254932),(1528,140200686035113),(1531,6896583826352857004366684597256212),(1533,17281748995341499459303909360840900616),(1534,1148539963723473053),(1535,5111724360241326109880550195560604),(1536,13208332683068834390054),(1539,140200686092460),(1543,140200686051485),(1546,9408956494009484279928),(1547,14020088505352483135548),(1549,136904633532516),(1551,1013428677844271263),(1552,106114684666013),(1556,215420307399721715249061290004),(1558,102762421323924269040902169),(1559,113643491687322916674248729),(1563,130305081442477),(1569,140200686051494),(1570,1013431976379195542),(1572,267898914757487425874477988433085196714621089008336926),(1575,9150287690829337960533),(1576,139654620749944),(1581,3166850113202627131669033295454382120826470417),(1583,38365811920806453636391324482660539411576364630033),(1585,1148544361770180776),(1586,102762421346446116274118676),(1587,140200686051478),(1590,140202632290476),(1593,138553498525792),(1594,102763306749625409194074141),(1597,17114579007),(1600,9297978755151536250903),(1601,810733705034899477),(1602,17047715961),(1603,9298185943824139460677),(1604,140202162528415),(1610,138551887667272),(1612,1603340847884836900),(1614,1866199586675050582155596822396948),(1615,1866199586675050582155596822380552),(1619,14647012062339038109700),(1620,138548666638360),(1623,106115154305174),(1625,869299739899117598),(1626,9408956476415150063646),(1628,15287907014040200980392813865637978132),(1630,1148536666665377993),(1631,981897982156210240),(1632,139654890193016),(1633,6494033123002691993736),(1635,138555109081185),(1636,767558489956262898957153460249),(1638,13134644787616139747396),(1639,693273020434118519865450110998),(1641,1040453574210543817),(1642,140200686051504),(1643,56494340006368608151984496294695583748),(1645,1148544913472086175),(1648,140202162446495),(1652,107598235323386772811522116),(1653,118757524660360),(1654,9408974489713611079710),(1655,136353804632183),(1657,767558489734897463723427094553),(1658,1121524411662123080),(1659,972895730502393991),(1665,9297978721614351212598),(1668,136354475253856),(1670,16913006689),(1671,131407076245695),(1672,140203169398990),(1673,65289669010057028514799751),(1675,102763306749625409193877529),(1677,792726454291046533),(1679,28317776302989068642133190450579977017154502541316),(1680,1040457421293019305),(1682,1148538315999994054),(1683,105563317805080),(1687,122608969900183),(1688,16040902799),(1689,1900388765847086308813239364379504958963490259595811823638),(1690,1013431976446255305),(1691,1013428677307343007),(1692,1135029164841435295),(1693,138553498476640),(1696,10367615169857845919800),(1697,16912810111),(1700,16912810105),(1701,17047027837),(1702,17047224445),(1706,123709487833241),(1708,2454463747326441660198998019063828),(1709,12544321949061593341972),(1710,103366958029716727928528918),(1711,118757524668551),(1712,1121515609998917656),(1716,15033761917),(1725,126456051982423),(1729,99135754527523827859267601),(1734,3088695),(1735,9150292209824074612856),(1736,13872496536165005320245),(1737,15287907014040200980392813315747946516),(1738,972870438781919365),(1739,30830043577577798159613956),(1740,262463237744553761983627837444),(1741,1071983720276615337),(1744,21763099804354644795244548),(1746,1121520017173348505),(1750,118761685901462),(1751,140202833617055),(1753,17047486529),(1762,93696104730988573517668377),(1763,93090424327065744601137181),(1764,1008926177124515936),(1766,1148544913069760719),(1767,262470492037476332790507159556),(1770,999917878961954963),(1771,711654505246302225),(1773,1117009261793714201),(1776,954848886466486293),(1783,16913006713),(1786,66498890031625530464845957),(1788,11437373172956055117849),(1796,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d40ae86690ad5 0x25e401584f50082 0xaa020c75b023e 0x1043418435075a) (w 0x1b8427b402b8dba 0x47e1be85c88083 0x281432785170071 0x1b7c5868a090e1a)) (q (w 0x280c0158a0b141a 0x5e42d140398dc2 0xe20bcc561105a 0xa0c3b740398ffe) (w 0x17dc385420b8a1a 0x82e2ee820a84c3 0x1cdc22e84a917fd 0x316a135c47b1a22))) (q (q (w 0x21cc3d5840f0b8e 0x18540558c5f0f6a 0xddc3f640ab826a 0xa7405588c5010a) (w 0xf2c1be8a770502 0x2fbc28f88ed13aa 0x4d413585bd0bae 0x24d4380820b140a)) (q (w 0x9ec4d683e91722 0x22a41ad870f1b5e 0x1b8c1748af90b2e 0xac38286dd00ce) (w 0x185450689dd0c9a 0x280c1b1891319ea 0x282413089c70dc2 0x2ae01c86730cde)))) (q (q (q (w 0xc743878cd51359 0x16740338b8700ea 0x2ac450284d50176 0x244c05585170a96) (w 0x271c37083631406 0x1934339866f04c2 0x17dc01587050072 0xe603387ff10c6)) (q (w 0x19a03ac743124d 0x177c51540ab8e86 0x1b7401c4261927a 0x1c3436f86788073) (w 0xa0e2b2827b8056 0x16c4281428f885e 0x25ac08c8cae853b 0x70a174c9611542))) (q (q (w 0x184c30684c90baa 0x1cba19bc86b0a92 0x1e4c23a42098412 0x8f438e83e50fd6) (w 0xd645dc840d0bf6 0x13540d580ef0696 0x25bc4ba89570d26 0x1c04217897f020a)) (q (w 0x25dc204812b05b6 0xce636381768357 0xba21a9c8511a95 0xd4c48380210b2e) (w 0xa3c05d88e1130a 0xa3e2b4802b12fa 0xa3c4bb854b04f5 0x3a4312428f885e))))) (q (q (q (q (w 0xb6469c42e989aa 0x25cc2b08d370c1a 0x255c6a142d9851e 0xb642f285df130e) (w 0x111438981c285b3 0x25cc2b08d3705b2 0x175c23d428f851e 0x297c2d142d98056)) (q (w 0xf745e743538c1a 0x6ac0bb836b0d8e 0x2e744838c0f12d6 0x212442087a315a2) (w 0x1bfc20484d50a02 0x152c4708977024a 0x25cc13d85170aca 0x24ac015897d020a))) (q (q (w 0x6ae3708975051e 0x1a2c08281790bd5 0x13540d586df12f6 0xdae370897512ee) (w 0x3d41bbc37d1851 0x21c4838a9d06b6 0x25dc1b588e102f2 0x25d4147892b020a)) (q (w 0x6ac37181770dc2 0x5e665e8ac4810f 0x127434a85eb11c1 0x25dc04384d512d6) (w 0x414371817702f2 0x1b844ba802b076a 0x25ec34585610e62 0x1fcc5e881ab0dbe)))) (q (q (q (w 0x15ca043cbd11ad2 0x33ca0d5c7750f8a 0x1c0411e85c710f2 0xdae3278ccc851f) (w 0x30a1d6c0870fb9 0x32242f443b7857e 0x7ae2f881ea87bb 0x103603480eb02d1)) (q (w 0x260c20ac18d1a91 0x106e1d68979010e 0x25e430785b31a91 0x10960438983075a) (w 0x177421ac5e91a91 0xeb44bc8987084a 0x2382212c0871306 0x25d429383db06ea))) (q (q (w 0x4d445c89730532 0x7c42648481006a 0x181430181c312ee 0x4142eb85e10bba) (w 0x1bdc1d68979130e 0x35220f8c0871306 0x21c4c183db8dce 0x1ac45e58c208887)) (q (w 0x160428c87370332 0x22e426684c70386 0xa64470812306ea 0x181c2a4854d12e6) (w 0x7c437b81050a2e 0xeb44bc803512ee 0xd4c4c380871306 0x110c4ba803512ee)))))) (q (q (q (q (q (w 0x21c4c1842503e2 0x25ac1d68979130e 0xf746a441f18836 0x261c0f883539256) (w 0x25e20f8c0871306 0x10d44c383ad17d2 0x1e0a1eec0871306 0x4d428b85550532)) (q (w 0x177459789770c26 0x260c08285bd0bc2 0xeb44bc8987010e 0x183c2d58d488837) (w 0xdf41d689790836 0xe7c4b583a51256 0x21c4c1898707ba 0x145c2c18d928837))) (q (q (w 0x184430788e10042 0xd44bb85dd0db6 0x24ac4b5841b12ea 0xf741be83a5073e) (w 0x25e40438983020a 0x7c44838987075a 0x70c2d08d4887bb 0xf74303848314be)) (q (w 0xeb44bc803512ee 0x70e4c380871306 0x25aa1eec6f71139 0x4140f683dd082a) (w 0x7c448380871306 0x841a983ad12f2 0x145c2a6829911c2 0x17740e1860d066e)))) (q (q (q (w 0x21c4c1803512ee 0x7c44c383ad12f2 0x841ed89748043 0xdd2010c0871306) (w 0x2e9a0e1c6f70246 0x1e0436b86d50c3a 0x3bc4498ad11136 0x1b743f0898483e3)) (q (w 0x1d8c4c14087810e 0x1d240104299810e 0x21c4c1829912da 0x21e52f86da8043) (w 0x5da118c23102ed 0xda40bb429986c2 0x4360868176866f 0x45a08ac2e70229))) (q (q (w 0x3ec0bb411785ce 0x426084817681f7 0x5da1a9c6e902ed 0x8ac0bb43618dda) (w 0x8e617382388457 0x2e921b4caaf02ed 0xb9c1bd43ad85ce 0xf6e5e9817686f7)) (q (w 0x5da20ac2e716e5 0xb9c4aa441b94ce 0x10d64078176884b 0x5da221c2e71905) (w 0x2fc40bb44458c6a 0x11de17387c688eb 0x5da1ebc3d702ed 0xb9c08942fb85f6))))) (q (q (q (q (w 0x94617382508227 0x5da23dc2e7127d 0x8340bb422d845a 0x5de33b8176841b) (w 0x254202ac2e700a9 0x2e9a173c3ed1646 0x7400d84eb0db2 0x288c0158a1c893b)) (q (w 0x7860f082ba8a07 0x1e519800714d5 0x357a15dc2db1b8d 0x16417c4415882a) (w 0x16633280c11a42 0x42060c06b0fa9 0x28aa17cc5a50b6a 0x174c47e450d8dbe))) (q (q (w 0x152423c4561885e 0x29a43738b1d0ad3 0x39c2e4456b8d46 0x15ac38c887e8af3) (w 0xd6c07383768af7 0x18b4519831d0e76 0x191c21f8091137a 0x2cf444f84f30c12)) (q (w 0x30542aa85e71246 0x36bc4a28d350c36 0x15ec30d8c150aaa 0x246370856b0ac2) (w 0x821bbc4c5104d 0x1316217843f8072 0x158628f84d51a2d 0x15ae53483170e5d)))) (q (q (q (w 0x276c2bdc5dd0c15 0x1b844eb84c90e82 0x16962a486e713b2 0x1b9c3a1874914d1) (w 0x321453545ab8dc2 0x2fac37086e70b56 0x16c65f58a6a8b57 0x15246fa8be306ed)) (q (w 0x17063a38a6a8b6f 0x1b9c2d286e113ea 0x15246ea84190bba 0x15ec53644198b56) (w 0x152437384c90e9a 0x15ea2e9c5ab0b4a 0x174a2bdc4c90a92 0x17042d585a50eb2))) (q (q (w 0x1b9c2d286e10af6 0x1754306457b8b56 0x15ec4358549001a 0x10642a48cf7002a) (w 0x1b9c3aa8a588833 0x7960f286e114ae 0x15ee373874114b1 0x15242bd817914b5)) (q (w 0x19440f2801082f3 0x1b840bc8a5683cb 0x1134026801482f3 0x150c20e85b701a6) (w 0x13241f8861b02f2 0x144a0bcc54903ca 0x2a9a0f2c41f1a26 0x124c34f8273052a))))))) (q (q (q (q (q (q (w 0x34c00a802f0052 0x5e431784190dd6 0x794370861b0dce 0xa62a484c907e2) (w 0xa43e88c851981 0x1caa014c6e10dce 0x15241c9815712a6 0x4a017c0290832)) (q (w 0x15240698a9112a6 0x177c30640d38052 0xbe2a480d3005e 0xa42a483930029) (w 0xbe01780fd0aba 0xe4c27983f707b1 0xbe2a48029005e 0x175428880d70b01))) (q (q (w 0xa4435802f0026 0x21ac00840138a92 0x4e00985a90b3e 0xa616d831f0611) (w 0x239a017c0bb041d 0x1ec25340d38292 0x2d8c11388bb117e 0x1b945f383a71392)) (q (w 0x198443f8be90dce 0x2f041f389c70a7e 0x1bdc4d3821711d6 0x275c37889db0bba) (w 0x13c412741578056 0xac4eb89c70a7e 0x15346ca86ee82f3 0x1bc44ed85dd11ce)))) (q (q (q (w 0x796486802b13ae 0x792107c02b10fd 0x1b2c0bc8bf701ea 0x2f041f389c70a66) (w 0x275c37b86e506a6 0x2c9a0bcc20f0056 0x3d4179832b01a6 0x1cbc1a2826d121a)) (q (w 0x1e0443486230d12 0x2d8c0bc883d1072 0x56c1a986e5139e 0x1b24366820f129a) (w 0xf9c4e38661134e 0x1bc44ed86f71782 0x18b2069c02b13ae 0x464473815708ee))) (q (q (w 0x34c4e48c450942 0x1bdc4ed89a70bba 0x34e01589d70de2 0x55e01586e710fd) (w 0x1c7a069c0d312d9 0x56e01589d70bba 0x271a0bcc02b05bd 0x7960bc89db0bb2)) (q (w 0x6645f3840104ad 0x28c4062881908b2 0x5540f6890d0132 0x126c17e88eb02a6) (w 0x3bc17d40c5829a 0x126c0628d5901b2 0x272429b8375117e 0x56c01589d702ae))))) (q (q (q (q (w 0xbf4475814d0232 0x126c03740c581a6 0x1bc1a188be80df 0x8c448680e903da) (w 0xcac0d0822b0f5a 0xac4eb86610a6e 0x314357864a80df 0x2f040fe8b6300de)) (q (w 0x55c4e4862f12da 0x275c0f28661085e 0x85c0a681190056 0x5e44ed82fd11d6) (w 0xf543ab860c818b 0x2e6c03184730972 0x14dc4e989cf07d6 0x19840ad81571392))) (q (q (w 0x2b4400b802b13ae 0x18342d1890c82ab 0x20840aa8361199e 0x226c44988990f46) (w 0x55c4e485370666 0x275c0f2866102b6 0x23ac10b81190056 0x108c20180d305fa)) (q (w 0x2d8a062c0c50a12 0x2f04062806f005a 0x276c0ab89c912da 0x4640f2842f02f2) (w 0xbf44758217029a 0xb4593896c805b 0x2e6c1f088b0805b 0x274c4e78bf7100e)))) (q (q (q (w 0xb74408406f938e 0x136425c84bd07aa 0x6ac1b040c589ae 0x1364062843307ca) (w 0x47406d40c58c32 0x15cc3df87c90ed2 0x13ac1f2836105b6 0x18bc4e989c3018a)) (q (w 0x224c56887810ff2 0x14fc29188991042 0x1bdc199889b0f46 0x186401589d70cc2) (w 0x1e8c29f852300de 0x224c53c8ad11136 0x1bdc19988991042 0x271c01589d70cc2))) (q (q (w 0x10741b08b6280df 0x28411640c581de 0x202c2b889d9197e 0x12e425e84e508b6) (w 0x3146c18433117e 0x274c4e1859b0ee2 0x224c568853f0846 0x1bdc19988991042)) (q (w 0x3bc06c89c70cc2 0x3a448680df01da 0xac4eb81e700de 0x27244d38403083a) (w 0xd844e740c582ae 0x3bc062806307d6 0xccc44c882100de 0x1bdc0ab81e71392)))))) (q (q (q (q (q (w 0x275c3308403134e 0x1be20e89c70056 0x29aa062c6610001 0x19741a340d3854a) (w 0x382206fca5d0a36 0x348402c833d0d5e 0x193432b8a571b36 0x37c52689830006)) (q (w 0x10bc27a8a5d0a36 0x115a001c0c5137a 0x227c04784cd0146 0x5fc6d680bd166e) (w 0x9d4139854d12a6 0x73427381490ffa 0x1660a48c67085e 0x330a047caf71305))) (q (q (w 0x28e13a88d516a2 0x29aa02cc08f00b1 0xa44534874519aa 0x9bc38d408f86e2) (w 0x153452087fd011e 0x16602c81491102 0x1c5a047cb0b02cd 0x28ca062cb0915a2)) (q (w 0xe00189bd00b2 0x1660e781d1060d 0x20ec4578c1709d1 0xc1206fc7eb0f02) (w 0x3a622e84670b76 0x3b62ee88350db5 0x28d20a6cad512ed 0x20220aac6dd0eba)))) (q (q (q (w 0x28d20abc6570c2a 0x554519415b8dba 0x59e5a28a3482ab 0x22a448b41798e86) (w 0x185401c836307c6 0x1bf4326802b145a 0x1b7451a815d0bee 0x1ad43708a1712ee)) (q (w 0x5544e58179146e 0x15940a68a331456 0x21a4313414d9466 0x59c0a6875e82ab) (w 0x59e4218880829b 0x2720bcc18b0299 0x65447f409d87aa 0x666095815e832b))) (q (q (w 0x686102835b01ce 0x18420e6c75b0e69 0x16d426541cf982a 0x79e1bb860883cb) (w 0x7020fec0ef05c9 0x119421541c18a9a 0xac233854b17c6 0x2d4c0228714841f)) (q (w 0x2fa45a5872e808b 0xb9a113c5b3131a 0xb5c17740f781ee 0x1ca4277422b95a2) (w 0x177414581e6845b 0x1b9446641e78a92 0x22f45a142319682 0xd141b28371071e))))) (q (q (q (q (w 0x2b4a118c18d0462 0x42127cd9115fe 0x263415a85af0d5e 0x1fe42fa425783ce) (w 0xf74488889b03da 0x48c1928d91049e 0x2ec0c5426d85b6 0x1524098825684df)) (q (w 0x2e005827884af 0x11820a5c2190295 0x10bc0a580390cfa 0xb24010414b8042) (w 0x28446ae8a328433 0xa1c024806084eb 0x1fe456888210612 0x18644d88931132))) (q (q (w 0xcca13cca5f0d75 0x14cc37b866100c2 0xc7c24a82db0232 0x18647688ef11f2) (w 0x8cc449823f1005 0x23dc1c886590666 0x143c4c684231202 0x307c46e80610962)) (q (w 0x110c29988b704f2 0x2af447785db03c6 0x12540a588ed11f2 0x160c18f86f70dce) (w 0x5fa030c3050b66 0x2a433e423380ba 0x110a030c06104f3 0x114344831b13e6)))) (q (q (q (w 0xdf41f18a6301ee 0x1b9439d88f711ea 0xc7c37b8495129a 0x23bc47c814b11da) (w 0x145c13c8abd0bb6 0x1e043fc86e700c2 0x224c53c8ad11136 0x23bc18f83330d76)) (q (w 0x1bdc0a588ed0dce 0x257c15d404584f2 0x1861f188db0886 0x9e447686610089) (w 0x1b7447e40458296 0x532148c0450517 0xa44152c0a907be 0x16cc0974045808a))) (q (q (w 0x7b40fa892311aa 0x128c010412f9752 0xf5215ac9450523 0x3dc275852307c2) (w 0x2c245688a790f42 0xc7424a87f10fee 0x33241f180ef14ba 0x1cec52b837d0e02)) (q (w 0xad40978a6b129a 0x288c508892f0bb6 0x1b9c16d814b163a 0x1b740368045063a) (w 0x4be01c897281ef 0xad601086e70fb1 0x9b406c86f91bc1 0xed438c865f056a)))))))) (q (q (q (q (q (q (q (w 0x3dc022853f0dee 0x286a15ac6e7143e 0xad637382b50dca 0x29e431185230635) (w 0x7c410f87a315a2 0x8d4127889b1126 0x250449e89eb07c6 0x3bc29f86f7063a)) (q (w 0x1df4674809c8593 0xf8c0f8821f0456 0x8ae4498a7915a2 0x8ac16bc74914a1) (w 0x93c44d87a30a46 0xc7416d82351222 0x3224077853f0dee 0x125402286e50592))) (q (q (w 0x3dc15a826f0296 0x3dc0a586e513de 0xb760a5846e8593 0x248430742df81ee) (w 0xf7446881ed098e 0xb2416f826d0386 0xad413780ef0bb6 0xed438c85f70a7e)) (q (w 0x3dc37b8045063a 0xf442ba80d4856b 0x87c66b862309c6 0x49c3448a0903e2) (w 0x244c2fa89f30dca 0xb6c48884950bee 0x2b4444d87f9049e 0xc7411a889314f2)))) (q (q (q (w 0x3dc37b8a0d0a6e 0x1143738a0301de 0x52c15a8719076a 0x8045a088c48593) (w 0x24d416d8911068a 0x1bdc506853704da 0x1c641da804501de 0x52c07b86e71406)) (q (w 0x335a16fc2c9056a 0x4746538a8f1116 0x20543fa803d093a 0x1e0456882c905be) (w 0x93c44d8893050a 0xbf400282351222 0x1bdc18e849505b6 0x3bc07b8537141a))) (q (q (w 0x1b9c0a582b51406 0x52c07b846f008a 0x1b7416e8a10807b 0x11616e837f0296) (w 0x2c1a07bc5dd18d9 0x280a08ec7050a66 0x23ba08ec11d1166 0x289a142cde10886)) (q (w 0x14f40db8937105e 0x188a0dbcb6511de 0x24d449e83e303e2 0x2ea215ac89314f2) (w 0x28445118a6b1bb6 0x15ac18b8c368593 0x72438c8ac501ee 0x23a435041c9807a))))) (q (q (q (q (w 0x1741d986e50772 0x27cc1b981690792 0x235449187a105aa 0x7d40f680210fee) (w 0x72453582c9105e 0x25146ed80ef0246 0x52c17e8a111446 0x72636e86e7063a)) (q (w 0x30c028807b08d5 0xa7c0ee81df0a2a 0x66c0ce8bcb0772 0xa2c14881c880a3) (w 0xdcc15d88da8337 0x36431e419d868a 0x18431186d51252 0x1a5c030c8f507c6))) (q (q (w 0x2b442d7872f0d12 0x674476889314f2 0x1c2444d878111de 0x1bdc0a586e7023a) (w 0x1820e4c31f008a 0x1cbc10486890d32 0x6740e480110b42 0x1e0401e88ed11de)) (q (w 0x224c53c8ad11136 0x52c373811d0e12 0x18602286f7063e 0xa8434b80f705ad) (w 0x160c39786890c46 0x1e0453f834509de 0x3bc27586d51136 0x1c244498a7915a2)))) (q (q (q (w 0x67602286f7063e 0x9b46c182311279 0x67410486991492 0x1b5439786890c46) (w 0x1c6427784eb0b06 0x224c53c8ad1076a 0x29fc1a288991042 0x226c03080ef0f02)) (q (w 0x52c373811d0e12 0x66c02286f7063e 0x1cbc61b8208833b 0xd1401e80110b42) (w 0x226c3c0806114fe 0x52c373811d0e12 0x66c02286f7063e 0x20bc130860e8393))) (q (q (w 0x3dc34b848514a2 0x7242d782a10e5e 0x29fc1a287f909ea 0x1c2444d878100c2) (w 0xc7c0a586e7023a 0x7260cd80450dee 0x7762d789810e5d 0x1cbc307805109a5)) (q (w 0x77400885a10afa 0x283413640518bbe 0x29e431182b507c6 0x7c430c80ef1126) (w 0x77618f86f70e12 0x1884136819d1269 0x8402881dd0cfe 0x29fc1a281c90c32)))))) (q (q (q (q (q (w 0xed438c80ef171e 0x1c2444d8781007a 0xc7c0a586e7023a 0x66c03080450dee) (w 0xa8407b861e80a3 0x1fe402884fb036e 0xc7c08e87091136 0xf40a5819b0dee)) (q (w 0x234a01ec6e7008a 0x237c01e80bb04de 0xa9201ec6e7007a 0xf61a9803d04f2) (w 0x116459892f11f9 0x8aa028c12b0895 0xf8c2fe8b8f092e 0x226441087811126))) (q (q (w 0x185444d87f9008e 0x186448886f05b6 0xfe01f804907d5 0x20e205dc389153d) (w 0x31941f1865302aa 0x55611480208297 0x24040c6874f11e5 0x1d0c480419b873e)) (q (w 0x66c47f839f033b 0x6de12680208337 0x26ba0e4c6531285 0x10c449241dd9a06) (w 0x1bc4e641df8cf6 0x7c62a6821280df 0x23a104c0850041 0x8fc6e7408f81de)))) (q (q (q (w 0x83435a8d088427 0x9a4010422986a6 0x8a40f880208457 0x8320f8c1790212) (w 0x27e405482318e82 0x8fe2a683db0d6a 0x9362a683db1055 0xf6c126823f10a9)) (q (w 0x1d54106423f8a9a 0x7c411f8228849b 0x1cc01041f182f2 0x290211fc17f00e7) (w 0x121422642618e92 0x1d2452242698916 0x8a42a6823e84db 0x5e60bc81f1028e))) (q (q (w 0x51c4fc41f18ec2 0x97c0104229827a 0x926124802084bf 0x5e40f8875b06d1) (w 0x7c60e68a4082f3 0x9be10683df02f1 0x9bc20d87431355 0x9e627a865a84df)) (q (w 0x13d413c80071445 0x1ad4003c62d02f2 0x9bc1a9820d0836 0xab4003820c84df) (w 0x8423a826f0d6a 0x41b089ee800f 0x5e400381f102f2 0x9dc00042798d6a))))) (q (q (q (q (w 0x5e41b080a703e2 0x8435a8299066e 0x29e003826f04f2 0xab4106875b1431) (w 0x16fc2e7893a84ef 0x1c316827684f3 0x82003c26f014e 0x10d401040a78b3a)) (q (w 0x9de23a8c6284df 0x3212106c7430419 0x9de317818d04ee 0x9dc4d7803d0461) (w 0x1c0868179006a 0x8c623a8020806b 0x43427a80350c66 0x2bb201ac179000e))) (q (q (w 0x193405342778d6a 0x8c453581790ed6 0x8c6003803504ee 0x5e427a8b1d0419) (w 0x1c1188035021a 0xd41a980aa806b 0xdb450c40358462 0x16740bc420d95da)) (q (w 0x193c4618a4c8463 0xd840bc849f0462 0x11f450c42318042 0x1c086823104ef) (w 0x832118c03502f2 0x5e401a8007021a 0xf04000420d8d6a 0x8c431781791422)))) (q (q (q (w 0x832000c6b5041a 0x2902118c1790a8e 0x1ad400082310ada 0x60bc8035041a) (w 0xd60bc8755005d 0xd8403b81cd1561 0x27e40bc810d02ba 0x295c00380fb0212)) (q (w 0xd4010842f0002 0x28441b0838080ef 0x5e4053803500ee 0x158c0728612806b) (w 0x140c1ef824c80ef 0x43401a800102f2 0x291a000c6b5000e 0xac00086df0d9e))) (q (q (w 0x82003c51b09aa 0x1c48e803586c6 0x5cc01040078056 0x1e015815d000e) (w 0x8401c88c3140d 0x190c1af40398eb6 0x3d45e188331506 0xe428d800709aa)) (q (w 0xd8c48d40a78002 0x3ee01080e58dbe 0x4fc3268b8b07f9 0x10bc4d9876b0dbe) (w 0x1b7c600893c8213 0xaec05382ff074a 0x16f43b28109026a 0x2a0c437881f06be))))))) (q (q (q (q (q (q (w 0x20f441988390f02 0x3d42cb8bc31542 0x102426a800106b6 0x1d6c01c851b000e) (w 0x42601a8902814f 0x42409a859501f5 0x42601a891881f7 0x4246d2858301f5)) (q (w 0xdaa07dc73b074a 0x29e401080e507c6 0x3ec2de835f1082 0x1354003875b014e) (w 0xa0a003c0390a36 0x2462072c02b0e1e 0x242a07dc9b3181e 0x39455683cb073e))) (q (q (w 0x1d6c053800701f6 0x2f62003c039085e 0x174448d83e3017e 0x38c48186df096e) (w 0x249c204851b0282 0xac48e89131216 0x1dac32684f509be 0x2fe4dd8020814f)) (q (w 0x38e00387431381 0x29c071879104f5 0x29e2b280070e32 0x29c03a874306a9) (w 0x82053c0070aca 0x26cc48c80e38f22 0x1d3c4e040a7814e 0x3ee053800701c6)))) (q (q (q (w 0x1c07d874f124d 0x2b0401040a7814e 0x29440ab843e81f7 0x1d0c5228a5b0dbe) (w 0x405380070056 0x1b3c52840a78eb6 0x2aac0828a1515aa 0x29c16d84d51096)) (q (w 0x1d6c52285650002 0x1a2c4a14105800e 0x210456a8a7914a2 0x2fc4a48aa50042) (w 0x146c2048105124e 0x1dac2b2864d087e 0x1c0158a4514b6 0x1e3a1875b014e))) (q (q (w 0x29e09e844919d5 0x16e430b88810029 0x4162a9802b0292 0x241406584ab0179) (w 0x1e603c827305a6 0x365400a8b5d0f71 0x29440ab80a7124e 0x1c34015800114b6)) (q (w 0x5342a9827b0dbe 0xe42178705000e 0x24640ab8a388213 0x42410583631476) (w 0x154c015800104f6 0x1d6c36f8039085e 0x1e3828007029a 0x306a01cc1470f71))))) (q (q (q (q (w 0x1d0c00341098056 0x1b743a78682800f 0x346a09fc007021b 0x541e5818104aa) (w 0x9ec01c870f14e2 0x29b438680a7020a 0x5342a986dd027e 0xac3828007005e)) (q (w 0x29e55a80208073 0x1c017814d0072 0x1b7428e80078e0a 0x103c26d82128073) (w 0x2cfc43985051802 0x2bc3da87b7004e 0x3346758085118e 0x4d400a828108e2))) (q (q (w 0xdf457280110b7a 0x3a4135893702ce 0x2bf41e58915082a 0x289c072836305b2) (w 0x7fc50c87430aca 0x287c38c815d0056 0x102427a864f0e02 0xe401088c31406)) (q (w 0x286c0008253135e 0x1c38285030dbe 0xe2042c00708fa 0x82c51340cd8eb6) (w 0x35840668a190e86 0x5744618085029a 0x1c01c80210056 0x19cc01040078e0a)))) (q (q (q (w 0x1e37080068073 0x2bec010867508f5 0x1c375805b0a26 0x51c22f80010aee) (w 0x216132802080b7 0x9c417a86d70511 0x11446e440cd8266 0x21e2a6808681cb)) (q (w 0x1c04677802b1459 0x198452b410585fa 0x7dc47e41338cae 0x92c010413f928a) (w 0x248c10188fc8283 0x5261318020828f 0x4120b9c31b0391 0x14c0f041058e06))) (q (q (w 0x7863e08b3482f3 0x7320fbc561005d 0x193c20741ff8ec2 0x83637b87148407) (w 0x334a109c5550e25 0x153407642318bda 0xa637b802881db 0x3442125c743005d)) (q (w 0x14a4094424d8056 0x94e32984368253 0x15fa03cc00900f1 0x14d40fe42558a3e) (w 0x29638080a483fb 0x70a0b5c53502d5 0x3bc22041c38a7e 0x99618e86d284c7)))))) (q (q (q (q (q (w 0x1c9202ac05511c9 0xbc32984d50a36 0xb3c010426b87c6 0xa0e168802084f7) (w 0x82144c2d50041 0x19c4010428b8cca 0xa6633580208523 0x8214fc2cb0041)) (q (w 0x1fc010408b8116 0x1ee03d802080ff 0x82038c0710041 0x8bc0104247848e) (w 0x861338020845f 0x8a0eac53503a9 0x8b42fe40238e02 0x2b4407783e30392))) (q (q (w 0x91c598422d94f2 0x54c1ce83110786 0x99e1958176848f 0x365a152c6f51a81) (w 0x1260248409081a 0x3ac0b4801b05e9 0x178c4558a4281d7 0x11c41b385f103fe)) (q (w 0x28d45308d97040e 0x13dc19689fb01d6 0xe2c1c48a6d128e 0x1dd43828a610fae) (w 0x30bc44d878101d6 0x28d429582670dea 0x283a156c37d13f6 0x284c23883f50522)))) (q (q (q (w 0x365c0248a4f040e 0x29844fd8281043a 0x12610d84f7146a 0x3ac02482ad0f05) (w 0x136c44d87811536 0x2a0c27e84dd09fe 0xa9437a8c2f1122 0x90451a852b04ce)) (q (w 0x13744fd876d0f96 0x22445418a9b01d6 0x1bd4617889b0f02 0x28d42958267054a) (w 0x293a120c0e7124a 0x298410386eb0642 0x29e46cb84f7146a 0x136c36a84fd1126))) (q (q (w 0x3ac26e89fb09fe 0x1e044488a831536 0xa9437a8c2f1136 0xa0651a852b04ce) (w 0x5a448883311591 0xa0402482410fae 0x136c27e87f914c2 0x1db43e5877509fe)) (q (w 0x2a6c07584dd13f6 0x226c3c088911506 0x99c15286f5185e 0x2b6a024ca350a56) (w 0x7400c8ab70db2 0x1cc438d40198036 0x23dc00389d0803b 0xfe417842418056))))) (q (q (q (q (w 0x10240464267845e 0x2365088a330cda 0xc1a0dbc1b71885 0xa2406542819ab6) (w 0x23543c28bba854b 0x5d453d42ad9422 0x1d4a0bac5bd0bca 0x12c06342b5876a)) (q (w 0x3f40bd404b8196 0xb2603f846c818f 0x33ac0bf81450029 0x31e09d80c68597) (w 0xb3e16580730029 0x13e165804f0029 0x23b2165c2c9059d 0x1cc02d42cf979a))) (q (q (w 0xb460c688e480b7 0x290a169c0fd0029 0x286416ac7550dce 0x60216cc53705af) (w 0x23cc28b81070116 0x2040c042dd85b2 0x392040c17b0682 0x20453940e59a4a)) (q (w 0x145c16c88f305ba 0x20417087868103 0xb7453982d911e6 0x281c29982d68103) (w 0x2dea040c08105af 0x1c4e682d98dba 0x3ea16ec0811482 0x20452082df8a2e)))) (q (q (q (w 0x310c65e82e285c3 0x2902171c02b177a 0x14d450c82e58dc2 0xb7447982e1140e) (w 0x1d8c52040818102 0x50454a42d985b2 0x1a0469d4141828a 0xb644e680071482)) (q (w 0x290404582d6828b 0xb5e16c89cd000e 0x281c14c841d01c9 0x373416a8a190a66) (w 0x27340038a410a2e 0x39616b814505b2 0xb760038d3b1481 0x221c595833b0651))) (q (q (w 0x138408c868f01c2 0x21a44ae817d1932 0x185400b8033150e 0x28e411c87e30fd2) (w 0xa4418f82db071e 0x97c01089b30436 0x86415c83450a0e 0x29dc2768739077a)) (q (w 0x50c49d8a3d13d2 0x246407a86550de6 0x14cc5038cbd0002 0x28ec0038a411432) (w 0x27340a282d701ca 0xce16c85170102 0x21bc43484990741 0x100c56987e30fd2))))))))) (q (q (q (q (q (q (q (q (w 0xe7c226821b1366 0x123c2418a390546 0x1b9434d84ed0912 0x9cc13d82a106e2) (w 0xb7428c8dc90066 0x3d42998a07197a 0x20448c85171432 0x1bcc16b81450002)) (q (w 0x29040728a3b0caa 0xb5416c89cd000e 0xb644e680071482 0x1b8416a8a408067) (w 0x14dc29a8ac28103 0xcc47980811432 0xb7c50340338a2e 0x20629b8a410a6a))) (q (q (w 0x2864172803304d9 0x1c13040818102 0x29144e6808111e6 0x2402d40818066) (w 0x2040198db280b7 0x8611d80208067 0x290a072c6dd1485 0x26c03c417d87be)) (q (w 0x26e17c811080f3 0x5f2088c13b18cd 0x1c4058413b8eba 0x5f64ad84b48163) (w 0x1d5452186e5070d 0x8346c68d9084c3 0xdf44d9826d8232 0xcc39d87650a2a)))) (q (q (q (w 0xa6432442738d02 0x1a0420e80290476 0x48c10a88f285ab 0x226c3fc82d50232) (w 0x322449d80331b22 0x26ca10ac68106a6 0x29141308215036e 0x27343aa8a430e92)) (q (w 0x169c4a542158ec6 0xb5606c80f51232 0xf8c16a89590c79 0x286216bca390066) (w 0x1f0c16b82d98dce 0x2b4453c86e5062e 0x1a040198d911126 0x281c1a981b71366))) (q (q (w 0x1d245228261042a 0x1d545218763139a 0x1cdc2578272842b 0x291434083530bda) (w 0x27343aa8a430e92 0x6ca139c2610ec6 0x29dc150869b04f6 0xb54127821b077a)) (q (w 0xcc37386e51432 0x9843b189cd06a6 0x85428c82731b92 0x29143aa8a430d02) (w 0x3d416c41b38e92 0xd141b982f31232 0x364444d87810366 0xd4c019831f05b6))))) (q (q (q (q (w 0x1d8c4e687551486 0x1c8428341b384c2 0x6cc4d9839f177a 0x290c3408763139a) (w 0x8543a48a450eaa 0x333c08c83188367 0x1e8c19583731232 0xf240198c2f1136)) (q (w 0x2ef427682b30572 0x1bcc644893b073e 0x93e51d868106a6 0x28e407780cd14fd) (w 0xe3437386e51432 0x48c6e28ccf0712 0x1e0453c824f1366 0x226c44987f90f46))) (q (q (w 0x6cc479832b185e 0x85451d86f306a6 0x29143408c891276 0x1d543a489cd1486) (w 0x9840198a3d0ec6 0x6ce10d825e819b 0x42066c7610199 0x259a10ac5af0b42)) (q (w 0x349a127c9cf007a 0x334450832b031a 0x66c01e88e484c3 0x26da0cdc0cd1a4e) (w 0x1bcc37b89d1031a 0xace2ee860e84e7 0xb5606683df0316 0x62c16bc54d0415)))) (q (q (q (w 0x15216cc0cd07be 0x2d8c310803d031a 0x2e0c5688a7909de 0x9846178de11126) (w 0xd4c08e8763019a 0x160c2ee86e5049e 0x1d8c13982d50b66 0xf044c68ac50952)) (q (w 0x62c5f482d90336 0x26ba02ac0cd07be 0x9ce4e4803d031a 0x344c78485079d) (w 0x35540e081310c12 0x2fa42a680a90dde 0x362ee87c3042a 0x1543e182150565))) (q (q (w 0xf7c0c5876304e6 0x9b428a4131819a 0x17dc016806f134e 0x2403d83b6805b) (w 0x2ca408a894a80df 0xafc02e80c28383 0x67c0f6800f0aae 0xa5403781c11216)) (q (w 0x1cbc269857d0772 0x32cc15082111716 0x634644839916ae 0x4c4016803d01ee) (w 0x4740cd826101de 0x1b944f7824f001a 0x1543e1821506a6 0x1774398876304e6)))))) (q (q (q (q (q (w 0x2fa44c682bd06fa 0x95c06683df0316 0x3e06683df0316 0x1c7c01e818d0c55) (w 0x3e373800f019a 0x62400f8779012d 0x2e200fc1b1036a 0x13ca016c5dd0706)) (q (w 0x3c6f7405587fe 0x3c3aa8a1280df 0x14640768010812f 0x3c3aa84f68173) (w 0x1bcc030823481ef 0x289447f89bf149e 0x186007875514b2 0x32140668ac501ed))) (q (q (w 0x160c3074131801e 0x3342ee8251050e 0x1c244498ad114c2 0xd8400788ff064a) (w 0x1c24448886f0c72 0x23fc4df86f3064a 0x1d540078a59144a 0x21c24a86a50952)) (q (w 0x3c64280cd01ee 0x3c64285dd0e6e 0x10f20c4c0f7019a 0x1afc01181730036) (w 0x189c14985c7007e 0x29e443788210392 0x224444c87f915a2 0x1c24030889b1126)))) (q (q (q (w 0x1bcc64383250c2a 0x289447f89bf149e 0x1424a8a6114b2 0x3214043811d0312) (w 0xf0409880f7019a 0x1d943aa800f012e 0x3340078c850bba 0x31b200dc06f01ee)) (q (w 0x355437784d300f2 0x21c2a686db01da 0x37144a340238bba 0x177439d837d074a) (w 0x1bdc384889b0ff2 0x47447f832501fe 0x3c64280f70046 0x235a01fc0cd00de))) (q (q (w 0x11144a381c30672 0x23fc4df8325007e 0x6c011809701fe 0x1bc0078c8501ee) (w 0x1bc3b28755019a 0x3c64280f70bba 0x3c654401b819a 0x18604380b8807f)) (q (w 0x178c08c837d0ff5 0x167c21d80110466 0x184430681b9096e 0x13f203cc4090ab2) (w 0x1e42de85e51902 0x22643fc8a831042 0xc7c6c8889b1122 0x149c52c89bf0812))))) (q (q (q (q (w 0x3c64280610316 0x6c04b8755019a 0x150410540798782 0x3c64280cd010f) (w 0x12444df40b98036 0x114c617875514b2 0x228429f80b90316 0x3c6428079007e)) (q (w 0x5da03cc3c1012e 0x33403c80870eaa 0x1e600d800f190a 0x118c39e84af0059) (w 0x13a016c5dd0a82 0xe7c2ac82c90222 0x21e14483ca809f 0x3c49280c111ae))) (q (q (w 0x1d54195852700de 0xe7c617889b0f46 0x32140378c0f0a4e 0x13c01f862d001e) (w 0x1bc0078c85019a 0xe7c01684530316 0x1bc06683c100f2 0x6c04b800f190a)) (q (w 0x18441dd81c4809f 0x249437b87f50402 0x15042f380ff137e 0x6c3e881190bba) (w 0x3214011803f0a7e 0x25c066806f001e 0x1e600d862d0eaa 0xbcc2c480d90645)))) (q (q (q (w 0xf1c00883450b52 0x2e62ac868d0d0e 0xdf41d28c810419 0x30600789bf00de) (w 0x224454181370091 0x4ac0148df9054e 0x149c6c8889b0ff2 0x30405c803f0c86)) (q (w 0xb6c44d87f90f02 0x3fc4df8d91063e 0x3c642806f019a 0x62c293804f0036) (w 0x18b43aa809700f2 0x1a1c008401b8036 0x6dc02740298d1a 0x1bc0078c850036))) (q (q (w 0x156406382ca8037 0x6c2b480f6807f 0x167c1bb4049819a 0x13e2aa86110c1a) (w 0x84c02785e10359 0x6c0668049009f 0x6c0078c848037 0x1cc03f8014801f)) (q (w 0xe241c682708037 0x16cc254860e8093 0x1be2ee8ac5131a 0x32405080b30021) (w 0x131c00840738096 0x1ce0398079899a 0x1fe1be8a3f0601 0xe7c0fd83730779))))))) (q (q (q (q (q (q (w 0x25c5a48946812f 0x2e616888fe8167 0x23fa060c3e9177d 0x2e62063c94703f2) (w 0x8ac227817104f6 0x5411783f904ce 0x4440a081a50dca 0x1a12064c2910116)) (q (w 0x10b2066c3cb0432 0x158c0a0807701d2 0xddc607808b00c2 0x48c40b40618c8e) (w 0xa8c24284d080ef 0x3b604f80cb10c2 0x19143248427057d 0x51447940f7856e))) (q (q (w 0xea41bc801081ff 0x4761f181d48223 0x349411884510021 0x107414c808b0aa2) (w 0x60409c801a8263 0x8e0988022826f 0x72c03d8b290229 0x133404f80c30022)) (q (w 0x59c08b40c38b46 0xb0208acceb0302 0x9241d780b5053e 0x109c00a40b58d62) (w 0x45e00886b90842 0x5209ccced137d 0x2f52038c07100f6 0x23ca026c053009a)))) (q (q (q (w 0x54c18a405396be 0x42e085801480f7 0xa920a0c2170629 0xa2412341458142) (w 0xbcc0b782f482a7 0x4e403d894682df 0x209203dc9bf14da 0x101c5cb413987da)) (q (w 0x46c0b68433096a 0x9320b6c79b103a 0x152c2ee860914be 0x5ce3b3870a82e3) (w 0x1eba03ac59700e9 0x5cc1da887f02e6 0x7f45d58d8282ef 0x26400a4189864e))) (q (q (w 0x56038886100e6 0x5406580a10021 0x44200ac071111e 0x1bc5f4894d01e6) (w 0x21fc039c0cf0bba 0x29043a88a6b076a 0x105a04cc76702e6 0x204c22a84b70c5e)) (q (w 0x1db4426860f00de 0x46c0348063096a 0xf8c3cd881d0aae 0x29341c0872d023a) (w 0x89c3728a11008a 0x27dc27a871903ce 0x23f40778327034e 0x2644a2813f0bba))))) (q (q (q (q (w 0x29040bb875114d6 0x21fc0b985830ece 0x2c82022c173076a 0x5cc3b38a410bba) (w 0x160c022854d0c1a 0x1163b381731482 0x1b0c08c84ad1735 0x1e6c40e83bf006e)) (q (w 0xdf403685fd100a 0x2fa45118a11125e 0xc9c1a886e703ce 0x1d44535887f01ce) (w 0xed42c188fd028e 0x11449187671482 0x12bc687403782e6 0x1cdc5f48b13001a))) (q (q (w 0x29ac43f854d0bba 0x5cc52080370ea2 0x276201bc3b50ece 0x1164e489cd0b1a) (w 0x1e6c40e843902c9 0x29642c68a1c80d3 0x33e58c88ee8133 0x3ce0ca8153018d)) (q (w 0x1b74088c74f18e5 0x54e37080448237 0xb8a0b9c85b144d 0x2e541ea41778a9e) (w 0x59431e81210d96 0x206c3d18ad110de 0x1ac6c18823103a 0x2cc46b86150c9e)))) (q (q (q (w 0x321c0798a4f1426 0x2f242c580ef0b1a 0x50400b817703c2 0xbf41e2839f01e2) (w 0xac04c81df09ea 0x2ce37081730dbe 0x3ce2f78bfd128d 0x2a2c090cb0902dd)) (q (w 0x7e4091828f02da 0x185432784c101e6 0x321c5308a4f1426 0x16142c580ef0b1a) (w 0x1c0405381e11792 0x140ee82db063a 0x5cc0d386df0166 0x54c37081df0132))) (q (q (w 0x1b8406740058056 0x46c01b86dd000a 0x232c5828600800b 0xac51d8653078a) (w 0x26636f8a3907c6 0x5ac41e805901a1 0x27449d8ca70ee2 0x3224405845b07aa)) (q (w 0x20744388047092e 0x4e411687f10f36 0x26cc16d831d0e02 0x185432983e30132) (w 0x1b7c0538a39140e 0x165c2c385931232 0x1a0c3708a1901de 0x23cc51d8a450dba)))))) (q (q (q (q (q (w 0x27340408a3d13d2 0xdc015811b000a 0x7600e8a40800b 0xaa43ca4047800a) (w 0x7641818043066a 0x874380804903b6 0x1ecc5438b8f0bea 0x23c3cd87991612)) (q (w 0x7e416d812300ee 0x1260db80968087 0x26f418e85f90085 0x1b438c8a5d0092) (w 0x25144eb858f1246 0xec40238a6b1912 0x275c52086e71446 0x331c00288fd006e))) (q (q (w 0x2bca002c0051482 0x57c414834b071a 0x10e091845b0e96 0x10c3a5835902bd) (w 0x26f2021c12308b6 0x133a01ec03d031a 0xf4660404787ca 0x166002803713ae)) (q (w 0x2c375811300a9 0x1f445f58abf0c12 0x165c51180130a82 0xf453485831246) (w 0x1401b89d70bba 0x2fec20380428017 0xb6c0fa8123014a 0x251446a87850e02)))) (q (q (q (w 0x14640998daf111e 0x29a44fb8a5d14ae 0x15a450884b7007a 0x12041fd4013863a) (w 0x55407b80c309a6 0x29dc1d2827b06de 0x4c145834f0e76 0x288c07785690bba)) (q (w 0x4e60789bd11fa 0x31b40bc836f0185 0x223c263873b0842 0x10cc46a84030512) (w 0xf8c582881d1b06 0x164c0098a4d0702 0x150451180ef0b0e 0x183425b8a110a2e))) (q (q (w 0x1774005860f0ad2 0x29a447e858300b2 0x1401b89d7007a 0x194c1168bde8017) (w 0x12943b7401387c6 0x152c01589650c12 0x16603a825880ab 0x233c58283e30c01)) (q (w 0x1d629a802b0212 0x20659c827b0489 0x23643d3806b0025 0x14d403a874314a2) (w 0x67415586df01de 0x184c25b82590102 0x4402c829d019a 0x83c32680550bb6))))) (q (q (q (q (w 0x1b84053870d00ce 0x2c0b8854b0dba 0x2a008c583000a 0x276c3a180050d46) (w 0x2c0b880370022 0x23ba002c583000a 0x9ec603400b9182 0x1d3c008ca6b155a)) (q (w 0x2bbc2c7892306e6 0xdc4eb8a4114d2 0x29a41b980108027 0x4f400d401193ae) (w 0x156002818102f6 0x288c491855f020e 0x2904009858d0b22 0x4e002815d09ea))) (q (q (w 0x153402d82c905a5 0x363c114823e80b3 0x288c2cb89230206 0x29a42a6805500b2) (w 0x275c00280130152 0x1b740224013806e 0x4c00380370dc2 0x1b740554045800a)) (q (w 0x1c2c1817113b6 0xdc0028013008a 0x1f6c25d85fe800b 0x135c1f4885d0b7a) (w 0x23c3d1873b0692 0xdf41c68ba1193a 0x1b465c812300ee 0x1b9c4a28a230762)))) (q (q (q (w 0x29740028a6b1912 0xb6c073820513ee 0x2904491874f063a 0x4e5208cc711fa) (w 0x26f452081b70e35 0x945c740138026 0xd5c5848a871a3e 0x32743cd879909b2)) (q (w 0xe341c48ba1011e 0x251465c8123199e 0x14c43a78a6b1912 0x1416d831d15de) (w 0x39c10289f714ba 0xeac535402594ae 0x23f401289bd003a 0x331c00989231482))) (q (q (w 0xe3409040139482 0x7e403b8cb90f36 0x745358c89128a 0x297400282db063a) (w 0xec438c81a7076a 0x1b9c51180ef1482 0x29aa012c8fd0026 0x944de874f0092)) (q (w 0x290466380131482 0xd2c1ac87d28027 0x29040098772804b 0x2cf444786128027) (w 0xde2a081e30776 0xb60db839f0059 0x39c18e816302a1 0xb44de404586b6)))))))) (q (q (q (q (q (w 0x36bc6eb8119008a 0x29ac46a87850fa2 0x29a447e8743006e 0xb64918013007a) (w 0x36c0918cb50e75 0xa1c3ba8b950f9a 0x1af435f8523008e 0x1e6c40e88711076)) (q (w 0x1b2c36a84d90fe2 0x212c06287eb01be 0x297416d831d0576 0x29ac1ad80e713ee) (w 0x1d0c2d840378e86 0x116009803d14d2 0x177402280371379 0x288c6ed874314d6))) (q (q (w 0x23f40028923005a 0x2844009803d14d2 0x23543c2825c805b 0x2b445438280806f) (w 0x45a022c79b0f32 0x215c05e85190012 0x218444784cd02f2 0x2602e80cb0146)) (q (w 0x112023c5410bcd 0x1cec0d5837d024e 0x13bc26c83e307ca 0x1e6c5848ad109d2) (w 0x116077831d05b6 0x5a40fa809f0011 0x25140918cb9006e 0x29dc1d183a504f6)))) (q (q (q (w 0x3bc022873b06fa 0xc740238a231bb6 0x29ac2ee8c0f137a 0x27dc002802d0e86) (w 0x275c01e8a6911fa 0x29aa004ca110026 0xf4534874308f2 0x4c004854913ae)) (q (w 0x2c7a016c7510013 0xefa01bc009076a 0x20143c08063058a 0xf8c2fe883d193e) (w 0x2bbc6ed837d185a 0xb453586e717d2 0x4c4fb8a5d000a 0x39c0a38a11064e))) (q (q (w 0x24491835111fa 0xed401b887f149a 0x18ec0a440378012 0x1bc141829b0c82) (w 0x26f408c87ad0a2a 0x32e464e88d500ba 0x3bc1f1818900d2 0x4741be8945027e)) (q (w 0x1cc1138a231bb6 0x1774373873717d2 0x29341c0802d14d6 0x4c00285b30dca) (w 0x284447e8009064e 0x241da887f006e 0xb42b48a6a8013 0xf32004c0130012))))) (q (q (q (q (w 0x1cec53b827b06e2 0x25140f985ff0b7a 0x21643a78a6b1912 0x1b945268c6515a2) (w 0x1457780f50a5a 0x284426089d71246 0x4e5208cc71482 0x6ca016ccbd1a21)) (q (w 0x1ce417b82190572 0x1cbc53b834516ae 0x9a422684830542 0x1544114850b07e6) (w 0xde1cb80090116 0x3662022c08b02fd 0x6140c380930822 0xd140d881b503de))) (q (q (w 0x21bc3bf872f0b8e 0x1f8c3f588d50906 0x1f41f98269089a 0x8a42858037002e) (w 0x2b1c4de82db008a 0x193c30a802d072e 0x4c452b86e5149a 0x2bbc07a874f14d6)) (q (w 0x22c0a1894503e6 0x248c4fb8a5d000a 0x4c2a889d71482 0x1d9c5208cc70012) (w 0xb5c62840139482 0x5e00480a914d2 0x2a4534802318a1 0x5e4eb80170012)))) (q (q (q (w 0x15343a8820b14d5 0x8e00980170012 0x1d4443f800d14d5 0x5c0048023076a) (w 0x15a4628400d8026 0x244eb80a914d2 0x21fa011c751002f 0xed40118a6b04ae)) (q (w 0x36009800d002e 0x1cc4006875b0021 0x3e400d40119482 0x2cea009c17f02f6) (w 0x4c09e82290036 0x1d9c00884e6802f 0x5c00640119482 0x24008854d0012))) (q (q (w 0x442006c6dd0013 0x159c00680090a96 0x46004854b001a 0x26fa00bcb4d09dd) (w 0x97c3b2823b106e 0x17fc14486b70b7a 0x21a442c88d70392 0x174035821b10de)) (w 0x52c419883915a2 0x321c52784ef193e 0x343452c86570dbe 0x8e260802b0eb6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953264180),(1,614076595801589187452196012063),(2,118205553811509),(3,16711688345),(4,136353871233077),(5,7822122132365992763416),(6,139102650302517),(7,121),(8,1144033616793108533),(9,118757793144982),(10,614086269606475075234286411896),(11,2109598406346506572403574967533576),(12,1866192151478474986872263139205125),(13,10268852361),(14,136354475270264),(15,212523987742980980700956184073507477238047535863595024),(16,127555161096231),(17,23295492577810750238157932149206666399262877884436),(18,14610384314609596538926),(19,126034243265919892595023877),(20,1148544913673650366),(21,2040039),(23,8322211925),(24,2109625641027444592700574591664153),(25,15033172057),(26,17114341533),(28,16712016073),(30,1139547060267655288),(31,123709353812121),(32,138555176960124),(33,93546884545815113971362315587717988171233438927626246),(37,936845489248239751),(38,67707446857794294750781575),(39,140202833780937),(40,1906764406486890619799745604034580),(41,138553498730520),(43,118758464233607),(48,42374254102385648814738351874488328345),(56,9799082121),(60,123709689569425),(61,9298127356347053162526),(63,562188843859691843024933992267020354707511),(65,136903559749718),(66,127554490237064),(67,12953567377),(68,1117003217701371920),(69,13490135177),(70,6937198167393267421107041014636569),(72,77077322994643010936012920),(77,64382900799801523545710726),(83,16711868617),(87,389300641935232441916208542080267184160785),(88,792720955323547783),(90,1148544910317838481),(92,8301904111468586385432),(93,93694961019345754533568543),(95,12953313437),(96,13134550210374361849933),(99,9297870665461944557601),(100,77077507534141344821207193),(102,12953567389),(104,130869245464505973024653331),(105,1144050652847808599),(106,126035018231857714196570165),(112,124824616379946375282081811),(113,12953510045),(114,136904231059552),(116,9298172441827256950940),(117,6247675430945148609106063938207749),(118,4543754984059695882088566936969352),(120,7181353014),(125,16711876809),(127,123159664394264),(130,14362271799),(133,959350843269857414),(134,16711147644),(135,7084265880767993774144),(138,4381530376805358720402952939438133),(143,57729417890313586323169300),(148,28412966823206172338888711),(150,129660504112334830194294803),(151,136904298790984),(155,972864940955328660),(157,123151745474625),(162,7674768878700193783944),(165,255046177048816334215395442708),(166,117658012811350),(167,103366958029716727928627222),(171,37782732347146642385182749),(173,136903559970902),(176,69121965391603185937408012434232778777),(179,7969957310228946165893),(186,2843682610309700677426142001868891618984271880),(190,983027758150590121552694681609),(199,2535519094830290084594336280002568),(200,255042247670922653255986462727),(201,67102504229048926839382158),(203,136904230862944),(204,217903743264660562530653118484),(206,139648178298904),(208,309514329519489523862856769561),(209,1148541614803255455),(212,8191340761509711290510),(213,51177306289149382257757807293560307716),(219,140203236270263),(220,123709958062285),(223,1148541614803345624),(228,13134568225872584286281),(230,136347495702615),(231,77078171598921847199596664),(235,693275137234939515924220420116),(242,7859236316688510255249),(245,9408771827179013193873),(248,136354475212887),(251,1531271707766267929),(255,16643792983),(257,1612345298226176079),(259,262474421489161483201370275844),(260,10268844169),(261,9408875429215721939144),(268,12953460911),(272,139654889177185),(273,11363464595622852763668),(274,693273020434019437374643249160),(278,69288544836535373050657345516545155097),(283,140202632290479),(284,1026915284114505781),(288,136896043286552),(289,138555176247392),(292,15503581351),(293,8523538517),(297,32644797613789417134792777),(298,309514329482587029066073153561),(300,139652204830804),(301,695755551375809803273168797718),(303,96768164659336),(305,19608263120859801332292529906728214553),(306,582584350045143931915580874082809567977492),(309,3800484190580992712726),(311,106115557154868),(314,6937198167393267421107041015103510),(315,123159530102868),(316,1008893184325640271),(317,12953460909),(318,2393557092255555536858890199359513),(319,12483674284),(322,954848893110493205),(324,12953460881),(325,15638257893),(326,1785000614550746757140843417747476),(342,6653244428708837631184871268859929),(343,19608019637851744244579809760379093014),(344,93091900048575593386844185),(346,136353804124225),(359,7379409281793667956759),(372,227807264501285298820341743633),(374,35227746895292722031784763275075592214),(380,121510330744989),(389,819741999438700567),(391,75264044950195159594098772),(406,1148538315798208669),(412,140200685740084),(415,103367511418528140332621849),(422,14020088505352482938909),(431,103366958029716727928602697),(432,1876020),(436,8322482228),(437,1603350193733673028),(443,123709689569481),(445,1135011021691519029),(448,1117018059967373385),(450,1121512867729408024),(458,1022565072027804383796517068822),(461,257522661258232974810745610247),(469,140203169161399),(470,864791187838902297),(478,9408875418768817766588),(482,106115154288785),(489,2231322579063310946033274303594518),(491,106113542856756),(495,2072663),(503,140195182403647),(511,1026935627428962436),(517,136903425531988),(518,693273021061321341264816422917),(522,7969948288735704571957),(530,8264825944947502260245),(532,963883583378350214),(547,138550679707702),(557,15053020595190753755202),(564,67963718123630520544414784668303507460),(575,126941195970631135958433804),(601,1139516821416157343),(610,16711950537),(636,693273021577825671729526317081),(646,136903559774294),(663,15975740603193746694169),(668,1148548761964232863),(692,140202833797321),(700,26296424243129542303260697),(708,1013430876733309081),(721,123709890871453),(739,13208337187768711438383),(740,26296424243129542303227924),(742,232759024658426834214059188244),(753,140201759989950),(755,1013431976446304413),(761,262474119257666047147497807878),(765,583944149899419076058556067327289436848148),(788,103366404595866019574505497),(790,1744948),(792,1148544363716395151),(795,1139528367697264668),(817,9298185882248535416899),(822,1117010368754556953),(833,138555176222816),(835,140202833830078),(838,1148544913673674942),(846,138554371768524),(849,16711950460),(852,17047715937),(854,255041944922882352690147565590),(857,131407076245678),(858,2039860),(864,7708197100478375192494320417800221),(871,309515538445300146137526083613),(899,140200685838481),(921,26297272838395678129823769),(922,136347764326487),(937,136353804714104),(946,140202632290487),(952,1787965337157812228),(954,1823994134176776196),(955,1842008532686258180),(960,3547445),(962,9150485859658302169097),(964,711652309847171095),(971,108505150873358752861700110),(974,470472527085176068175894863945),(976,3514649),(977,3547417),(979,9371765728147973546037),(980,309521886043736398337828888605),(984,3547421),(989,3547423),(990,9150287705672744869909),(999,1013431976244912329),(1001,1783483730447679532),(1003,1819512527466643500),(1007,138552827191382),(1020,3547447),(1024,108207679151342560238952546),(1030,140200686051423),(1039,3481929),(1044,2393542229418190921537392270819348),(1053,3514709),(1059,138555109138552),(1061,309511609325692409056575504413),(1072,932341889620869256),(1074,3514711),(1076,3481957),(1079,3383655),(1082,3481959),(1095,9150598490336890331256),(1099,1022571721747150195846537592854),(1103,1117012568181407864),(1109,1013431976244936861),(1175,1117002664724045849),(1191,614086269754247217548077760657),(1200,255043456596755788029891911700),(1231,8301899624911523545118),(1276,1116972980930379896),(1317,9408848405966474707008),(1322,693273021577830175329086578713),(1335,139653412790374),(1339,140200686117036),(1342,12618009843414641926169),(1343,11363577188362450542617),(1345,3383639),(1347,3383607),(1349,2393542236369772647757286555721750),(1356,19608019699756604890786126845876289553),(1359,93694961032856553415680031),(1360,31133234447846165530722324),(1362,103366367693365725098336287),(1383,84628386370167902683971601),(1384,3416405),(1388,3449173),(1401,262470492037476332793191841836),(1409,9408852893621573304462),(1410,1032479775533247785705746800660),(1412,3416373),(1416,2924885),(1421,309511609399492896150295822365),(1422,1139547059529613432),(1432,106115557081245),(1433,123158188236896),(1438,9150598491986426708088),(1440,106115489849489),(1443,11363464596172743024676),(1451,139101174472878),(1455,138548666441752),(1468,9150233644879191466009),(1474,9408839379524156366998),(1475,1026930674592751688),(1488,1866199586675567090989660689842196),(1497,1866199586675566982899421140910088),(1502,140203706032311),(1508,138552692973652),(1527,292182262422707962826025254932),(1536,13208332683068834390054),(1543,140200686051485),(1546,9408956494009484279928),(1552,106114684666013),(1572,267898914757487425874477988433085196714621089008336926),(1575,9150287690829337960533),(1576,139654620749944),(1586,102762421346446116274118676),(1594,102763306749625409194074141),(1597,17114579007),(1604,140202162528415),(1610,138551887667272),(1636,767558489956262898957153460249),(1645,1148544913472086175),(1648,140202162446495),(1653,118757524660360),(1655,136353804632183),(1670,16913006689),(1687,122608969900183),(1688,16040902799),(1689,1900388765847086308813239364379504958963490259595811823638),(1702,17047224445),(1725,126456051982423),(1744,21763099804354644795244548),(1751,140202833617055),(1788,11437373172956055117849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xb6644875b018d 0x4420580231a1a 0x1400485170a8a 0x1d6c5274037801a) (w 0xf1400f8924808b 0x72406085c505d6 0x58430a814b11ae 0x26fc03587b110d2)) (q (w 0x20e45688a5900f6 0x31943ad8017107a 0x198c022865d07c6 0x1304398802b0dbe) (w 0x343427a831d01e2 0x24c200fc009000a 0x7e401683ad19c2 0x102c01b8327003e))) (q (q (w 0x2428b85450022 0x3bc2054011801a 0x4600485450022 0x44016c00d16bd) (w 0xde0068c948023 0x2c441b540118022 0x65c022c3e309de 0x28ec21286dd1486)) (q (w 0x140088a071432 0x152c2a285170056 0x1b7435440118012 0x3bc5e440478012) (w 0x31c00f80228093 0x3224024840b0eb6 0x11c00480050dc2 0x291a00fc00d0a76)))) (q (q (q (w 0x3432011c6570cba 0xdc016800d003e 0xb63708008803f 0x11201bcb330d05) (w 0x2944023c0ef0a6a 0x1b7c5378743144e 0x140ce86830056 0x2400f800d0d06)) (q (w 0x10940224049805a 0xcc51d8a191472 0x272402389ce80ab 0x1b7c1058054808f) (w 0x1a0c01680490056 0x440048005001a 0x4bc5034005803e 0x1600f8009000a))) (q (q (w 0x1b74006c0071a19 0x2400386dd006e 0x1c6a64011800a 0x82c36e85f70d06) (w 0x242a9802b0022 0x29c0044005800a 0x34c5194005800a 0xf44234009800a)) (q (w 0x275c53580091482 0x4639a8a328013 0x1d44004401f800a 0x1e14112400994d6) (w 0x72c3d0809f11aa 0x25141b787f701b2 0xe9453b8df90b92 0xb6c699402d86fa))))) (q (q (q (q (w 0x1e201bc12b063a 0x1e141be860f0d0e 0x19b4073818f0b92 0x28cc095831d05b6) (w 0x19b40164049800a 0x14519812b063a 0x124491873b005b 0x156073828c8093)) (q (w 0x154491802d0199 0x4ac02485e5128a 0x143368a33137a 0x23f40db8a410b06) (w 0x7fc393800914ae 0x7c4eb80051466 0x72c246889e80b3 0x336c39f8b310d5e))) (q (q (w 0x16e19683a509e6 0x1a34491837d0af1 0x145198b3d0b5a 0x1abc026809a80c7) (w 0x3b413f873f170a 0x86c14480b500ba 0xc7416d82f502d2 0x2182026c3a50256)) (q (w 0x64c06b81bd00e2 0xbe40f580b703d2 0x235402680d900b6 0x1fdc58487a1159e) (w 0x251401b83a50fe2 0x2974520856f0b86 0x19b450889d70e62 0x4ac18e8cef0012)))) (q (q (q (w 0x1451988fd137a 0xd6c4918359068a 0x1a7201bc5bd003e 0x27c10d82a30dd6) (w 0x2c2446a82f5099a 0x251413d87f103ea 0xe9453b8df91052 0xb6c677873b06fa)) (q (w 0x28cc4de812b063a 0x1c642d6860f000a 0x1e143d08224809b 0x251404f87f711aa) (w 0xdf41d28a771bf2 0x3640e584870052 0xdc2d6860f009a 0x19b44eb80090b7a))) (q (q (w 0x23f44de812b063a 0x248c1a280051466 0x10a01bc01f06b6 0x4a40ba84db080a) (w 0x23543c281f51532 0x19b45088a5d13ee 0x26f4095831d19de 0x17944a280051466)) (q (w 0x5202dcc1508e2 0x16c0f281010512 0x2447e85d7182a 0x27c5bc82ae802b) (w 0xdf41d28a77128a 0x72c0c184870052 0x13430780d9038e 0x122026c5ad002a)))))) (q (q (q (q (q (w 0x23f42de803700c6 0x295c00f89d70012 0x1451981ff1482 0x10a43254037937a) (w 0x1ac416682490096 0x248c00a80a11662 0x16c4a2888f00aa 0x17942f085d7182a)) (q (w 0x19b400480630092 0x28cc47e89bd0256 0x1344914015800a 0xdc00a834506b6) (w 0x7c33689d70012 0x33bc0ff8a4114ae 0x26f4095831d05b6 0x560028a3311fa))) (q (q (w 0x1fdc13281d31bf1 0x13542fd8bef1742 0x4ac00a8a2301de 0x27dc4de8cef063a) (w 0x243988a3314ba 0x23f4002866d1422 0x295a00ac059003e 0x275c00a8009036e)) (q (w 0x2c40dd837a802b 0x35c0ac83c9055a 0x2c0c0f482191036 0x1a9469886b3112e) (w 0xe940d185390bc6 0x7c38c866d128a 0x4ac32b84090c5e 0x5450888fd137a)))) (q (q (q (w 0x2452080051466 0xa24269403793ae 0xac2024c5e30792 0x1a9449188970fc6) (w 0xdc1d285390b5a 0x19b44eb8009128a 0x5432b8409003e 0x4ac18e82db1422)) (q (w 0x7fc52088fd137a 0x1aca025c0051466 0xb42f1873d046e 0x15449185ad1156) (w 0x28cc095862f0cda 0x5f421d402d800a 0xe543fb881b10ca 0x12f4024837d1bf2))) (q (q (w 0x248c57988ab08e2 0xd6c1a58359004a 0x172c2e7802d068a 0x29744fb85bd0096) (w 0x4ac00f89d70012 0x10243368031047a 0x284432b88fd063a 0x7fc52089bd002a)) (q (w 0xda012c0051466 0x16b400489450bca 0x21243c082b11246 0x54095802504ea) (w 0x7c47e831d0cda 0x7fc52089bd05b6 0x2932016c0051466 0x2ec3e986eb043a))))) (q (q (q (q (w 0x2d1c06e8771005a 0xa241e483450446 0x37e420682ad06fa 0x1fe43d18781103e) (w 0x9413a8849108a 0x4ac4eb8a5d13ee 0x19b4018823d0736 0xc740028a330812)) (q (w 0x54508865711fa 0x1c9c5504025937a 0x9451180ef0e66 0x7c47e89bd0256) (w 0x540028a330812 0x7c451940259422 0x1d944eb402d800a 0xde01280090063))) (q (q (w 0x2934600823b0625 0x23442288750dd6 0xdc2de85e5128a 0x1451988fd005a) (w 0x941cf8a11002a 0x313a016c9d70012 0x4945508037981e 0x7fc5208daf128a)) (q (w 0x940168a2301de 0x28cc508801f002a 0x275c00488fd000a 0x140e68a32802b) (w 0xa41ad811e804b 0x179c3e780d91246 0x5447e80910aaa 0x1451983df14d2)))) (q (q (q (w 0x7d44a2402d8012 0xa41be83a51516 0x183c4a784c911aa 0x147c004812b002a) (w 0x14519802d1446 0x20f2014c9d711fa 0x168c274868d0a5e 0x212c49180290b06)) (q (w 0x288c07784d50a3e 0x28cc1ef8a69005a 0x23f418e82db000a 0x2240a240298012) (w 0x173449181f511aa 0x3bc26a851f1096 0x25141bb804f1446 0x16f42f285d7182a))) (q (q (w 0xc740128a410052 0x23f44de8cef05b6 0x29a400a89d70012 0x145198a5707be) (w 0x275c0db80088053 0x2902014c02914ae 0x1451981ff009e 0xdda016c009002a)) (q (w 0x14e40d18d310352 0x74c02140498bca 0x3ac0d5404b8b9e 0x212406887a30f02) (w 0x12c2e6814f03a2 0x98c1be8049128a 0x1bfc3178a5d13ee 0x95452080ef0256))))))) (q (q (q (q (q (q (w 0x2c6c49184d50322 0x28cc28f82db063a 0xe94024404b800a 0x253c5bc80428093) (w 0x29744fb85bd0b9e 0x288c12a8a410a3e 0x23f40028a33063a 0x3543918a7e809b)) (q (w 0x53c42488410f02 0x18540248945009a 0x29040c889230096 0x147c58d85930b0e) (w 0xb4511825509aa 0xb6c31789d70b06 0x1bfc00f812b063a 0x540028a330052))) (q (q (w 0x37e2024c8fd0012 0x1fe43d1826503ae 0x13a45f7883d1076 0x288c07784d50a3e) (w 0x4ac00f8049005a 0x1cc447e8a5d063a 0x28cc01486ff0012 0xdc511401f800a)) (q (w 0x144eb8011005a 0x46004801f137a 0x81a018c5e50061 0x104c00c8da1012a) (w 0x3842808165036a 0x2514092833f03da 0x27dc491835b0062 0x1e8c01786ff14ba)))) (q (q (q (w 0x20cc541883d0f62 0x135428f80ef09d2 0x290460780051466 0x440168a23004a) (w 0x10bc014801f137a 0x2447e89d7002a 0x5600282b48023 0x13543d440118022)) (q (w 0xf2c10c8b568033 0x3f4085401f878e 0x6c02b825e8053 0x29da016c0fd0052) (w 0xf2c1e6802d052e 0x31ec186402d8ab2 0x2a9420186490476 0x16f43fc8a830516))) (q (q (w 0x293441e883314ae 0x1b3c63a8aa117de 0x288c26a80f50b2e 0x290400885170ab2) (w 0x4d416d8cef004a 0xc60028a33137a 0x8743eb838d015d 0x9c09682f70eea)) (q (w 0x21f444187bb0f02 0x192c35286c5110a 0x34bc042832f0cea 0x9ec0bf823904fe) (w 0xec02b82c30432 0x3f4014802d0036 0x2354279847101b2 0x223c1ff85bd182a))))) (q (q (q (q (w 0x16240df860d096e 0x4d416d8a5d13ee 0x28cc0088daf128a 0x28441c0835b000a) (w 0xf45348a4d0d16 0x6e0128a4113ae 0x17840e784a90e6d 0x1bac00d8b3d0b52)) (q (w 0x28440188167137a 0x29ac6d78005128a 0x275c01e8a690e86 0x6e00880251482) (w 0x8240dc84d30c21 0x27e45f78ceb0b7a 0x3a407a85970a36 0x59c00d8a23082a))) (q (q (w 0x4d46778a110062 0x1d0c5358daf128a 0x29044eb803d14d2 0x28cc4de8011004a) (w 0x45200dc923000a 0x6c2b1808b009e 0x1d0c5358daf000a 0x29044eb803d14d2)) (q (w 0x29ac01a8011004a 0x275c01e8a690e86 0x5600a80251482 0x54008803f1445) (w 0x314200dc0251482 0x290400189451b5e 0x4400a82fd004a 0x28cc00d802f1422)))) (q (q (q (w 0xe0028753000a 0x54012803f1481 0x324030401b8022 0x29040088009036e) (w 0x2c740018015004a 0x143a980050036 0x29a401e89d68007 0x4636e80028013)) (q (w 0x4435482431489 0xc7402840158006 0x13e4095825a8037 0x7c2598b40804b) (w 0x9e00287de803f 0xa647b81a114b1 0x9400d83ef1051 0x102402980e70256))) (q (q (w 0xac29080290cae 0xac3ad8a588037 0xc006801a804b 0x8140068b5e8037) (w 0x9c6bd80150036 0x111c001802b0022 0x20343ce400d8022 0xe7c36f875b149e)) (q (w 0x540128d0d0a42 0x44013800d0006 0x343ad8924801b 0x4464a400d8022) (w 0x21c465400d801a 0x1ab4100837d139a 0x28ec09581990b92 0xd6c07380330056)))))) (q (q (q (q (q (w 0x961cf879c8037 0x28ec01989cd032e 0x4ec00d89b30056 0x16f43ae8a4a804f) (w 0x1a0c00d89b3004e 0x281c51489190022 0xc00a800501fe 0x14041400d801a)) (q (w 0xf7c11040158006 0x23fc00389d88037 0x23d400389ce804f 0x141ef80408053) (w 0x563ad80150006 0x2864016c55b01f5 0xc63cd8ad103ee 0x7e4e6801f0d05))) (q (q (w 0xc2401c82890041 0x7c15887e3150e 0x80449d805d1196 0xc427c8a5502d2) (w 0xcc16d831d0256 0xac51d86ff01ce 0x193c400401f939a 0x28e45de83130c2a)) (q (w 0x2914437839f0dbe 0x28640fb824b1066 0xac51d86ff0dc2 0x7e4e6801f1366) (w 0x7c3ae80e50005 0x5407f8a291232 0x360018005001a 0x143200fc6e10005)))) (q (q (q (w 0x28b400f8a1702ae 0x1436e8a350056 0x860028a050006 0xc600186a30019) (w 0xbb43a1807f144d 0x287429484090cae 0x20ec0fb86e11406 0x88c2e487e30fd6)) (q (w 0xd6c073802b0256 0xe636f89b4806f 0x26dc37089af02ae 0xc40158037135a) (w 0xde00680210006 0x291c528880d06bd 0xee26a802b0d9e 0x24d416780e108d1))) (q (q (w 0x87c3888daf08b6 0x80c36080190182 0x28245c386150c9e 0x27745068a0b142a) (w 0x21bc43488ad0076 0x20cc41c883b1506 0x147c0fb85970496 0x1b8436f830f09aa)) (q (w 0xc0ae802b000a 0x165c36f80468033 0x271c4e8801f1392 0x84351802b0032) (w 0x6600680370006 0x23c2010c6a30005 0xe943184037829a 0x4643c48b030bca))))) (q (q (q (q (w 0xec3a187a68077 0xa14550851b1636 0xb6c00f800b11de 0xac00388ed11ca) (w 0x1401b80030482 0x2e00680190042 0x55c01bc6df0051 0x271c00f89c90077)) (q (w 0x8400182410016 0xe12005c00d0032 0x1b8447680218076 0xbf412080070172) (w 0x1a0c00f80208077 0x2c01d89c70dba 0x17dc00180190482 0x1d74018400b801a))) (q (q (w 0xc262800b0033 0x1b9c31b400b801a 0x258439387328043 0x21c462440318812) (w 0x4942c985870e86 0x9ac0228b0504a6 0x1b7c48d86150d16 0x17dc26289130cae)) (q (w 0x247437f891f121e 0x1c46d851f0056 0x24943708915050a 0x1448b80070042) (w 0x6448640218006 0x2e005800d0042 0x3601586dd14b1 0x56c086801b1489)))) (q (q (q (w 0x2a7c1be87388033 0x1a944df87f9063a 0x29f41e980251092 0x102430a81250b86) (w 0x293c01189470a4a 0x2fc34180271426 0x6e01586e70dbe 0x6400d86dd13b1)) (q (w 0xc0ad800b001a 0x9dc001802d000a 0x14001815b005e 0x446868682801b) (w 0x360068003076a 0x32008c1370025 0x28a2006c0030d46 0x3fa00cc005002a))) (q (q (w 0x1d74006401b802a 0x24c400388dc8043 0x9f413c80428047 0x962c38593063a) (w 0x29140fa87071195 0x2e82013c0bf1276 0x2fc49d8027004a 0xc7409581910e86)) (q (w 0x28f401989e905b6 0x28ec37f815d084a 0x2912012c4d50056 0x944d987430756) (w 0x5450c89cd0056 0x3400580030032 0x84002801b003e 0xe8c13d8c20802b)))))))) (q (q (q (q (q (w 0x2c066825914ee 0x7c4e4801f001a 0x1fc41168a2a8033 0x41418e8cc90dbe) (w 0xdf44d8893905b6 0x14d406680e3017e 0x28b44788a051396 0xc0158005029a)) (q (w 0x1600c800d0016 0x98c3f8865d1609 0xdf46bd89b71bf2 0x3bc28f80cd01c6) (w 0x294c1208a0b13a2 0xc200dc02b13e2 0x9ac01c401f81de 0x7c4d380bf0616))) (q (q (w 0x14001800b0036 0x273a00fc00d0032 0x96092826b0dbe 0x4c0088103021d) (w 0x8c05f88e70aca 0x4d413580368023 0x1e00388e50047 0x1e0038023134d)) (q (w 0x1b7c08c826b0051 0x38c47385650026 0x1400d8011000e 0x2c00680150032) (w 0x944cf40078006 0x1c00f80e30e86 0x5400c80050036 0x4bc001800b001a)))) (q (q (q (w 0x5426280150006 0xe00780210006 0xc35a400586c2 0x2e0018338800f) (w 0x18b2006c00f1445 0xc1b440118006 0x5600183d68027 0x9ba000c0030001)) (q (w 0x3c00e40038006 0x447e4019800e 0x3c004400193ae 0x6435187510032) (w 0x3c00940198e86 0x29aa00dc75d0027 0x11fa00cc019001e 0x1a442cc8095097e))) (q (q (w 0x1ddc0c281ae803b 0x2bcc22d835d0126 0xe340568796803f 0x171c11e86ab058e) (w 0x36008800c8043 0x3c520875b0025 0x4e00c85690023 0x193c01080c1003d)) (q (w 0xfa400e401f8c2a 0x18a41a6801f0be6 0x21a445685cb0b9e 0x17c4a287b11506) (w 0x20e441d8ad900ca 0x2fbc00a883d1066 0x4ac17481f71766 0x33bc51984d50a3e))))) (q (q (q (w 0x27dc52e842f0026 0x8040ae87bd137a 0x165c000800b11aa 0x1a2c4eb80351246) (w 0x3c0088009149a 0x1400d8019001a 0xe0426180168027 0x2844497878507c6)) (q (w 0x1ef449185970026 0x2c004803511aa 0x40ae8a4d0022 0x64006800f13ae) (w 0x1cea000c0050036 0xc00883bd0bc2 0x275c000839f036e 0x1c00d8019001e))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h56 h64 h80 h81 h92 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,Z4102,Z788,Z788⟩,Z1763,Z2462⟩,⟨⟨Z182,Z3830,Z182,Z182⟩,Z1076,(R u101 Z1932 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z492,Z3939,Z492,Z492⟩,Z1358,Z2194,(R u57 Z3014 57)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4029 u20 20),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1558,(R (R Z2325 u105 105) u125 125),Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z904 u20 20),Z4119,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1801,Z2560⟩,⟨⟨Z288,Z3870,Z288,Z288⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R Z2802 u120 120)⟩,⟨⟨Z517,Z3956,Z517,Z517⟩,Z1400,Z2228,Z3167⟩,⟨⟨(R Z666 u69 69),Z4047,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1587,Z2358,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u20 20),Z4138,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1848,Z2639⟩,⟨⟨Z376,Z3904,Z376,Z376⟩,Z1180,(R u56 Z2028 56),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z544,Z3975,Z544,Z544⟩,(R u85 Z1481 85),Z2250,(R u64 Z3265 64)⟩,⟨⟨Z716,Z4064,Z716,Z716⟩,Z1634,Z2388,Z3491⟩⟩,⟨⟨⟨Z148,Z3773,Z148,Z148⟩,⟨(R Z1037 u92 92),Z4158,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1891 101),(R u56 Z2664 56)⟩,⟨⟨Z465,(R Z3922 u20 20),Z465,Z465⟩,(R u57 Z1248 57),Z2119,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z582,Z4006,Z582,Z582⟩,Z1527,Z2266,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z767,Z4081,Z767,Z767⟩,Z1724,Z2416,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z793,Z4106,Z793,Z793⟩,Z1773,(R Z2482 u128 128)⟩,⟨⟨Z186,Z3835,Z186,Z186⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2753⟩,⟨⟨Z499,Z3944,Z499,Z499⟩,Z1365,Z2205,(R Z3076 u58 58)⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,Z1565,Z2336,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4124,Z922,Z922⟩,Z1813,(R Z2566 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1987 101),(R u56 Z2812 56)⟩,⟨⟨Z521,Z3961,Z521,Z521⟩,Z1407,Z2232,Z3178⟩,⟨⟨Z678,Z4051,Z678,Z678⟩,Z1595,Z2366,Z3449⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4142,Z969,Z969⟩,Z1854,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z404 u80 80),Z3908,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1213,Z2048,(R u57 Z2920 57)⟩,⟨⟨Z548,Z3980,Z548,Z548⟩,Z1506,Z2254,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R Z721 u80 80),Z4068,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1656 u80 80) u128 128),Z2394,Z3498⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,⟨(R Z1041 u92 92),Z4165,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1896 101),Z2682⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,Z1296,(R Z2140 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z589,(R Z4017 u20 20),Z589,Z589⟩,Z1537,Z2270,Z3317⟩,⟨⟨(R Z774 u80 80),Z4085,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1729,Z2421,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z801,Z4111,Z801,Z801⟩,Z1784,(R (R Z2486 u80 80) u128 128)⟩,⟨⟨Z258,Z3858,Z258,Z258⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u56 Z2767 56)⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2219 u105 105) u123 123),(R u57 Z3111 57)⟩,⟨⟨Z645,Z4038,Z645,Z645⟩,Z1572,Z2345,Z3401⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,Z4128,Z926,Z926⟩,Z1822,Z2610⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,(R u85 Z1158 85),(R u101 Z1998 101),Z2850⟩,⟨⟨Z529,Z3966,Z529,Z529⟩,(R u21 Z1449 21),Z2236,Z3211⟩,⟨⟨Z694,Z4055,Z694,Z694⟩,Z1600,Z2370,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u81 81),Z4147,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1869,Z2649⟩,⟨⟨Z429,Z3912,Z429,Z429⟩,Z1220,(R Z2058 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z556,Z3987,Z556,Z556⟩,Z1512,Z2258,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z727,Z4072,Z727,Z727⟩,(R u37 (R u1 Z1666 1) 37),Z2401,Z3519⟩⟩,⟨⟨⟨Z173,Z3786,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2689⟩,⟨⟨Z476,Z3930,Z476,Z476⟩,(R Z1310 u58 58),Z2161,(R u57 Z3000 57)⟩,⟨⟨Z595,(R Z4021 u20 20),Z595,Z595⟩,Z1541,Z2276,Z3322⟩,⟨⟨Z780,Z4089,Z780,Z780⟩,Z1749,Z2428,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4115,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1796,Z2541⟩,⟨⟨Z284,Z3863,Z284,Z284⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2797⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,(R (R Z1393 u89 89) u123 123),Z2224,Z3158⟩,⟨⟨Z654,Z4042,Z654,Z654⟩,Z1583,Z2349,Z3432⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,⟨(R Z934 u81 81),Z4133,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1842,Z2619⟩,⟨⟨Z344,(R Z3900 u20 20),Z344,Z344⟩,(R u85 Z1168 85),(R u56 Z2017 56),(R u56 Z2862 56)⟩,⟨⟨Z539,Z3971,Z539,Z539⟩,(R u21 Z1461 21),Z2240,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z704,Z4059,Z704,Z704⟩,(R u64 Z1610 64),Z2376,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z4152,Z1025,Z1025⟩,(R u37 Z1882 37),Z2655⟩,⟨⟨Z459,Z3917,Z459,Z459⟩,(R Z1231 u120 120),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨Z562,Z3997,Z562,Z562⟩,Z1518,Z2262,(R u64 Z3277 64)⟩,⟨⟨Z747,Z4077,Z747,Z747⟩,(R u101 (R u65 Z1692 65) 101),Z2412,Z3525⟩⟩,⟨⟨⟨Z178,Z3792,Z178,Z178⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R Z2696 u120 120)⟩,⟨⟨Z486,Z3934,Z486,Z486⟩,(R Z1314 u58 58),Z2188,(R u57 Z3010 57)⟩,⟨⟨(R Z613 u80 80),(R Z4025 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1546,(R u37 Z2287 37),Z3328⟩,⟨⟨Z784,Z4098,Z784,Z784⟩,Z1754,(R u64 Z2438 64),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z789,Z4103,Z789,Z789⟩,Z1765,Z2463⟩,⟨⟨Z183,Z3831,Z183,Z183⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z496,Z3940,Z496,Z496⟩,Z1362,Z2195,(R u57 Z3015 57)⟩,⟨⟨Z618,(R Z4031 u20 20),Z618,Z618⟩,Z1559,Z2329,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3660,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z4121,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1808,(R Z2562 u58 58)⟩,⟨⟨Z289,Z3872,Z289,Z289⟩,Z1128,(R u37 Z1973 37),(R Z2803 u120 120)⟩,⟨⟨Z518,Z3958,Z518,Z518⟩,Z1401,Z2229,Z3168⟩,⟨⟨(R Z669 u69 69),Z4048,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1588,Z2359,Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z959 u20 20),Z4139,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1850,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z400 u80 80),Z3905,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1182,(R u56 Z2030 56),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z545,Z3976,Z545,Z545⟩,(R u85 Z1487 85),Z2251,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R Z718 u80 80),Z4065,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1653 u80 80) u92 92),Z2389,Z3493⟩⟩,⟨⟨⟨Z150,Z3775,Z150,Z150⟩,⟨Z1038,Z4159,Z1038,Z1038⟩,(R u101 Z1892 101),Z2675⟩,⟨⟨Z466,Z3923,Z466,Z466⟩,(R u57 Z1251 57),Z2122,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z586,Z4011,Z586,Z586⟩,Z1529,Z2267,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z771 u80 80),Z4082,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1726,Z2417,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,Z4107,Z794,Z794⟩,Z1774,(R Z2483 u80 80)⟩,⟨⟨Z187,Z3837,Z187,Z187⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u56 Z2764 56)⟩,⟨⟨Z500,Z3945,Z500,Z500⟩,Z1366,Z2214,(R u122 Z3092 122)⟩,⟨⟨(R Z642 u5 5),Z4035,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1566,Z2340,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,Z4125,Z923,Z923⟩,Z1814,(R Z2567 u58 58)⟩,⟨⟨Z305,Z3877,Z305,Z305⟩,Z1154,(R u101 Z1988 101),(R u56 Z2813 56)⟩,⟨⟨Z522,(R Z3963 u20 20),Z522,Z522⟩,Z1410,Z2233,(R Z3183 u58 58)⟩,⟨⟨Z681,Z4052,Z681,Z681⟩,Z1597,Z2367,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z4143,Z970,Z970⟩,Z1863,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z405 u80 80),Z3909,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1214,Z2050,(R u57 Z2921 57)⟩,⟨⟨Z550,(R Z3981 u20 20),Z550,Z550⟩,Z1507,Z2255,(R u64 Z3270 64)⟩,⟨⟨(R Z723 u80 80),Z4069,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2395,Z3500⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,⟨(R u21 Z1050 21),Z4166,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u101 Z1898 101),Z2683⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,Z1299,(R Z2141 u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z590,(R Z4018 u20 20),Z590,Z590⟩,Z1538,Z2271,Z3318⟩,⟨⟨(R Z775 u80 80),Z4086,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1730,Z2424,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4112,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1785,(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z261,Z3859,Z261,Z261⟩,(R u85 Z1105 85),Z1957,(R u56 Z2768 56)⟩,⟨⟨Z506,Z3949,Z506,Z506⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2220 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z647,Z4039,Z647,Z647⟩,Z1577,Z2346,Z3405⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,Z4130,Z928,Z928⟩,Z1839,Z2615⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,(R u85 Z1159 85),(R u101 Z1999 101),(R Z2855 u120 120)⟩,⟨⟨Z530,Z3967,Z530,Z530⟩,(R u21 Z1452 21),Z2237,(R u64 Z3214 64)⟩,⟨⟨Z696,Z4056,Z696,Z696⟩,Z1605,Z2371,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z985 u81 81),Z4148,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1870,Z2650⟩,⟨⟨(R u65 Z434 65),Z3913,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R Z2060 u120 120),(R u57 Z2925 57)⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,Z1513,Z2259,(R u64 Z3274 64)⟩,⟨⟨Z734,Z4073,Z734,Z734⟩,(R u37 (R u1 Z1672 1) 37),Z2406,Z3521⟩⟩,⟨⟨⟨Z175,Z3787,Z175,Z175⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2693⟩,⟨⟨Z477,Z3931,Z477,Z477⟩,(R Z1311 u58 58),(R Z2165 u105 105),(R u57 Z3001 57)⟩,⟨⟨Z600,(R Z4022 u20 20),Z600,Z600⟩,Z1542,(R u37 Z2278 37),Z3323⟩,⟨⟨Z781,Z4092,Z781,Z781⟩,Z1751,Z2430,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4116,Z883,Z883⟩,Z1797,Z2548⟩,⟨⟨Z285,Z3864,Z285,Z285⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2799⟩,⟨⟨Z513,Z3953,Z513,Z513⟩,Z1395,Z2225,(R u64 Z3161 64)⟩,⟨⟨Z657,Z4043,Z657,Z657⟩,Z1584,Z2353,Z3433⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨Z936,Z4134,Z936,Z936⟩,Z1843,Z2626⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u56 Z2019 56),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z541,Z3972,Z541,Z541⟩,(R u21 Z1462 21),Z2241,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z705,Z4060,Z705,Z705⟩,Z1620,Z2380,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,Z4153,Z1028,Z1028⟩,(R u37 (R Z1888 u5 5) 37),(R u56 Z2658 56)⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u57 Z1239 57),(R u57 Z2076 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z564,Z3999,Z564,Z564⟩,Z1519,Z2263,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z749,Z4078,Z749,Z749⟩,(R u101 (R u65 Z1698 65) 101),Z2413,Z3530⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R Z2699 u120 120)⟩,⟨⟨Z488,Z3935,Z488,Z488⟩,(R (R Z1335 u89 89) u92 92),Z2191,(R u57 Z3011 57)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4026 u20 20),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1551,(R u101 Z2304 101),Z3330⟩,⟨⟨Z785,Z4099,Z785,Z785⟩,Z1756,Z2439,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,Z4104,Z790,Z790⟩,Z1770,Z2466⟩,⟨⟨Z184,Z3832,Z184,Z184⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z497,Z3941,Z497,Z497⟩,Z1363,Z2196,Z3052⟩,⟨⟨Z619,(R Z4032 u20 20),Z619,Z619⟩,Z1560,Z2330,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z4122,Z920,Z920⟩,Z1809,(R Z2563 u58 58)⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,Z1129,(R u101 Z1985 101),Z2806⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,Z1404,Z2230,(R u64 Z3172 64)⟩,⟨⟨(R Z670 u69 69),Z4049,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1589,Z2362,Z3445⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),Z4140,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1851,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z401 u80 80),Z3906,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u56 Z1191 56),Z2042,(R u56 Z2882 56)⟩,⟨⟨Z546,Z3978,Z546,Z546⟩,Z1500,Z2252,(R u64 Z3267 64)⟩,⟨⟨(R Z719 u80 80),Z4066,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1654 u92 92) u128 128),Z2391,Z3495⟩⟩,⟨⟨⟨Z152,Z3776,Z152,Z152⟩,⟨(R Z1039 u92 92),Z4160,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1894 101),Z2677⟩,⟨⟨Z469,Z3924,Z469,Z469⟩,Z1256,(R Z2138 u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z587,Z4013,Z587,Z587⟩,Z1530,Z2268,(R u64 Z3283 64)⟩,⟨⟨(R Z772 u80 80),Z4083,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1727,Z2418,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z4108,Z795,Z795⟩,Z1775,(R (R Z2484 u80 80) u128 128)⟩,⟨⟨Z189,Z3841,Z189,Z189⟩,Z1102,(R u101 Z1938 101),(R u56 Z2765 56)⟩,⟨⟨Z501,Z3946,Z501,Z501⟩,Z1367,(R (R Z2217 u105 105) u123 123),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4036,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1570,Z2341,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,Z4126,Z924,Z924⟩,Z1817,(R Z2590 u113 113)⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u56 Z2814 56)⟩,⟨⟨Z525,Z3964,Z525,Z525⟩,Z1413,Z2234,(R u122 Z3202 122)⟩,⟨⟨Z687,Z4053,Z687,Z687⟩,Z1598,Z2368,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,Z4145,Z971,Z971⟩,Z1866,Z2647⟩,⟨⟨Z406,Z3910,Z406,Z406⟩,Z1216,Z2052,(R u57 Z2922 57)⟩,⟨⟨Z554,Z3983,Z554,Z554⟩,Z1510,Z2256,(R u64 Z3271 64)⟩,⟨⟨Z724,Z4070,Z724,Z724⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2399,Z3505⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3783,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u21 Z1053 21),Z4167,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u101 Z1901 101),Z2687⟩,⟨⟨Z474,Z3928,Z474,Z474⟩,Z1302,(R Z2142 u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z591,(R Z4019 u20 20),Z591,Z591⟩,Z1539,Z2273,Z3319⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,Z1732,Z2425,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3645,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4113,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1788,(R u57 Z2490 57)⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,(R u85 Z1106 85),Z1958,Z2770⟩,⟨⟨Z509,Z3950,Z509,Z509⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2222 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z648,Z4040,Z648,Z648⟩,Z1580,Z2347,Z3408⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z930 u81 81),Z4131,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1840,Z2616⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R Z2856 u120 120)⟩,⟨⟨Z531,Z3969,Z531,Z531⟩,(R u21 Z1455 21),Z2238,Z3237⟩,⟨⟨Z697,Z4057,Z697,Z697⟩,Z1606,Z2373,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z4149,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u37 Z1873 37),(R u56 Z2652 56)⟩,⟨⟨(R u65 Z437 65),Z3915,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨Z558,Z3993,Z558,Z558⟩,Z1516,Z2260,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z737,Z4074,Z737,Z737⟩,(R u37 (R u1 Z1677 1) 37),Z2409,Z3522⟩⟩,⟨⟨⟨Z176,Z3789,Z176,Z176⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R Z2694 u120 120)⟩,⟨⟨Z478,Z3932,Z478,Z478⟩,(R Z1312 u58 58),Z2170,(R u57 Z3002 57)⟩,⟨⟨Z606,(R Z4023 u20 20),Z606,Z606⟩,Z1543,(R u37 Z2284 37),Z3325⟩,⟨⟨Z782,Z4094,Z782,Z782⟩,Z1752,Z2434,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z4117,Z901,Z901⟩,Z1799,Z2551⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,(R u85 Z1110 85),(R u37 Z1969 37),(R Z2800 u120 120)⟩,⟨⟨Z515,Z3954,Z515,Z515⟩,Z1397,Z2226,(R u64 Z3162 64)⟩,⟨⟨Z660,Z4044,Z660,Z660⟩,Z1585,Z2354,Z3434⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z954,Z4135,Z954,Z954⟩,Z1844,Z2627⟩,⟨⟨(R Z352 u69 69),Z3902,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u56 Z2023 56),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z542,Z3973,Z542,Z542⟩,Z1470,Z2242,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z706,Z4062,Z706,Z706⟩,(R u64 Z1624 64),Z2382,Z3475⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z1034,Z4156,Z1034,Z1034⟩,(R u101 Z1889 101),(R u56 Z2659 56)⟩,⟨⟨Z462,Z3919,Z462,Z462⟩,(R u57 Z1242 57),(R u57 Z2080 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,Z1520,Z2264,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z762,Z4079,Z762,Z762⟩,Z1712,Z2414,Z3539⟩⟩,⟨⟨⟨Z180,Z3827,Z180,Z180⟩,(R u85 Z1073 85),(R u37 Z1915 37),Z2700⟩,⟨⟨Z489,Z3937,Z489,Z489⟩,Z1341,Z2192,(R u57 Z3012 57)⟩,⟨⟨(R Z615 u92 92),(R Z4027 u20 20),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1553,(R u101 Z2311 101),Z3331⟩,⟨⟨Z786,Z4100,Z786,Z786⟩,Z1759,(R u64 Z2445 64),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z4105,Z792,Z792⟩,Z1771,Z2472⟩,⟨⟨Z185,Z3833,Z185,Z185⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z498,(R Z3943 u20 20),Z498,Z498⟩,Z1364,Z2201,(R u64 Z3070 64)⟩,⟨⟨Z621,(R Z4033 u20 20),Z621,Z621⟩,Z1563,Z2335,Z3353⟩⟩,⟨⟨⟨Z61,Z3663,Z61,Z61⟩,⟨Z921,Z4123,Z921,Z921⟩,Z1811,(R Z2565 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u56 Z2811 56)⟩,⟨⟨Z520,Z3960,Z520,Z520⟩,Z1406,Z2231,(R u64 Z3174 64)⟩,⟨⟨Z671,Z4050,Z671,Z671⟩,Z1592,Z2365,Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z967,Z4141,Z967,Z967⟩,Z1853,(R Z2643 u113 113)⟩,⟨⟨(R Z403 u80 80),Z3907,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u56 Z1192 56),Z2046,(R u57 Z2919 57)⟩,⟨⟨Z547,Z3979,Z547,Z547⟩,Z1501,Z2253,(R u64 Z3268 64)⟩,⟨⟨(R Z720 u80 80),Z4067,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2392,Z3496⟩⟩,⟨⟨⟨Z154,Z3778,Z154,Z154⟩,⟨(R Z1040 u92 92),Z4161,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1895 101),Z2681⟩,⟨⟨Z471,Z3925,Z471,Z471⟩,Z1288,Z2139,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z588,Z4015,Z588,Z588⟩,Z1536,Z2269,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z773 u80 80),Z4084,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1728,Z2420,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z4109,Z796,Z796⟩,Z1782,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨Z190,Z3854,Z190,Z190⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u56 Z2766 56)⟩,⟨⟨Z502,Z3947,Z502,Z502⟩,Z1384,(R Z2218 u105 105),(R u57 Z3106 57)⟩,⟨⟨(R Z644 u5 5),Z4037,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1571,Z2342,Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z925,Z4127,Z925,Z925⟩,Z1818,Z2594⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z2849⟩,⟨⟨Z528,Z3965,Z528,Z528⟩,Z1447,Z2235,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z692,Z4054,Z692,Z692⟩,Z1599,Z2369,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,Z4146,Z972,Z972⟩,Z1868,(R u56 Z2648 56)⟩,⟨⟨(R u1 Z415 1),Z3911,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1219,Z2055,(R u57 Z2923 57)⟩,⟨⟨Z555,Z3985,Z555,Z555⟩,Z1511,Z2257,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z725,Z4071,Z725,Z725⟩,Z1659,Z2400,Z3517⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),Z2688⟩,⟨⟨Z475,Z3929,Z475,Z475⟩,Z1305,(R Z2143 u58 58),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z593,(R Z4020 u20 20),Z593,Z593⟩,Z1540,Z2274,Z3321⟩,⟨⟨Z779,Z4088,Z779,Z779⟩,Z1735,Z2427,Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨(R u21 (R u1 Z847 1) 21),Z4114,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1791,Z2511⟩,⟨⟨(R Z270 u5 5),Z3862,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2796⟩,⟨⟨Z510,Z3951,Z510,Z510⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2223,Z3129⟩,⟨⟨Z651,Z4041,Z651,Z651⟩,Z1582,Z2348,Z3410⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u81 81),Z4132,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1841,Z2618⟩,⟨⟨Z335,Z3895,Z335,Z335⟩,(R u85 Z1167 85),Z2011,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z532,Z3970,Z532,Z532⟩,(R u21 Z1456 21),Z2239,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z703,Z4058,Z703,Z703⟩,Z1609,Z2375,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3757,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,(R u37 Z1879 37),(R u56 Z2653 56)⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1230 u120 120),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z559,Z3995,Z559,Z559⟩,Z1517,Z2261,(R u64 Z3276 64)⟩,⟨⟨Z743,Z4076,Z743,Z743⟩,(R u37 (R u1 Z1678 1) 37),Z2411,Z3524⟩⟩,⟨⟨⟨Z177,Z3791,Z177,Z177⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R Z2695 u120 120)⟩,⟨⟨Z479,Z3933,Z479,Z479⟩,(R Z1313 u58 58),Z2187,(R u57 Z3003 57)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4024 u20 20),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1545,(R u37 Z2285 37),Z3327⟩,⟨⟨Z783,Z4097,Z783,Z783⟩,Z1753,Z2435,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z903,Z4118,Z903,Z903⟩,Z1800,Z2557⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R Z2801 u120 120)⟩,⟨⟨Z516,Z3955,Z516,Z516⟩,Z1398,Z2227,Z3166⟩,⟨⟨(R Z665 u69 69),Z4045,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1586,Z2356,Z3436⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z956,Z4136,Z956,Z956⟩,Z1845,Z2630⟩,⟨⟨Z359,Z3903,Z359,Z359⟩,(R u85 Z1171 85),(R u56 Z2027 56),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z543,Z3974,Z543,Z543⟩,(R u85 Z1475 85),Z2243,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z715,Z4063,Z715,Z715⟩,Z1627,Z2387,Z3488⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨(R Z1036 u92 92),Z4157,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1890 101),Z2661⟩,⟨⟨Z463,Z3920,Z463,Z463⟩,(R u57 Z1245 57),Z2117,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z570,Z4003,Z570,Z570⟩,Z1524,Z2265,(R u64 Z3280 64)⟩,⟨⟨Z764,Z4080,Z764,Z764⟩,Z1723,Z2415,Z3543⟩⟩,⟨⟨⟨Z181,Z3829,Z181,Z181⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1931,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z491,Z3938,Z491,Z491⟩,Z1349,Z2193,(R u57 Z3013 57)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4028 u20 20),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1554,(R u101 Z2317 101),Z3337⟩,⟨⟨Z787,Z4101,Z787,Z787⟩,Z1761,Z2457,Z3604⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
