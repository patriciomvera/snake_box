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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138550545711156) (lf 286725) (lf 286725)) (lf 16040468655) (lf 122609976533143) (lf 991297)) (node (node (lf 17043571204103) (lf 139652204838996) (lf 17043571204103) (lf 17043571204103)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 118209782210711) (lf 55531042086981) (lf 130857454854310) (lf 3375481)) (node (lf 319523) (lf 6241755205) (lf 679987) (lf 126454307012636))) (node (node (node (lf 9463472261) (lf 12885450816) (lf 9463472261) (lf 9463472261)) (lf 3557187603) (lf 53332287332425) (lf 3178765)) (node (node (lf 46730922074131) (lf 126459138850916) (lf 46730922074131) (lf 46730922074131)) (lf 139101174472885) (lf 52232909938719) (lf 3539273)) (node (lf 10268876937) (lf 56630687948871) (lf 136904835915945) (lf 83572547584016)) (node (lf 1026919682631049348) (lf 14027448519) (lf 8523800679) (lf 125354929586206))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 93696104730989123407855654) (lf 119311441666201) (lf 3408159)) (node (node (lf 99516339626117) (lf 17047576702) (lf 99516339626117) (lf 99516339626117)) (lf 69823216607263) (lf 8265145767599913156766) (lf 3408215)) (node (lf 10478164998020038557708) (lf 99135754527523827993837576) (lf 7315693613) (lf 86871619387416)) (node (lf 128104984289447) (lf 114912724066449) (lf 8389615709) (lf 16643981347))) (node (node (node (lf 92918464454791) (lf 123158724870216) (lf 92918464454791) (lf 92918464454791)) (lf 35737953542169) (lf 6376087635) (lf 3326251)) (node (lf 47830836371475) (lf 12953575601) (lf 13134568226422340206660) (lf 3457381)) (node (lf 12953313433) (lf 745539) (lf 909421) (lf 136349643374616)) (node (lf 128655344124076) (lf 12544200349672429617172) (lf 140203706269886) (lf 16644374648)))) (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (lf 4362477615) (lf 118761685827734) (lf 3187075)) (node (node (lf 927837191354310790) (lf 14362173526) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723839311925) (lf 123709890928845) (lf 3178821)) (node (lf 1253401) (lf 125907840344261) (lf 7047274597) (lf 3506553)) (node (lf 55528894341157) (lf 14027432133) (lf 2040021) (lf 139648446742556))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 33538930286629) (lf 66526426865689) (lf 3522835)) (node (node (lf 46731190542357) (lf 138553766936676) (lf 46731190542357) (lf 46731190542357)) (lf 139100905906333) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 17044376608787) (lf 98531217785703672605851654) (lf 136904835670185) (lf 98965710602256)) (node (lf 56628540137479) (lf 16040845519) (lf 7986798647) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 105015642742935) (lf 123709622493337) (lf 3227941)) (node (lf 7822230220957683957892) (lf 106115691372719) (lf 15101321437) (lf 3178845)) (node (lf 52231030431767) (lf 110514274869385) (lf 139104127590573) (lf 100065759117336)) (node (lf 1044928033423917192) (lf 5839167571) (lf 68727731888189) (lf 12215189558))) (node (node (node (lf 92919001325701) (lf 15772221512) (lf 92919001325701) (lf 92919001325701)) (lf 4228358203) (lf 1810525) (lf 3375413)) (node (lf 47832447049751) (lf 565315) (lf 13134568226422339960868) (lf 3408231)) (node (lf 15101075615) (lf 1794253) (lf 893009) (lf 10469269532)) (node (lf 7315365933) (lf 52232775721031) (lf 8523849793) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 48934106603593) (lf 3293443)) (node (node (lf 82814444134824463330082835) (lf 139652339056726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570745373) (lf 139103322218653) (lf 3211591)) (node (lf 10330573011789929414664) (lf 8412670172896167502018) (lf 7047274569) (lf 3277179)) (node (lf 99517413531813) (lf 15906480325) (lf 2072757) (lf 100066161770526))) (node (node (node (lf 13221798021) (lf 12885778496) (lf 13221798021) (lf 13221798021)) (lf 11363464596172608782356) (lf 123709622509781) (lf 3490073)) (node (node (lf 46731190509573) (lf 136354877866086) (lf 46731190509573) (lf 46731190509573)) (lf 35738356244535) (lf 123710025162959) (lf 3490127)) (node (lf 10404369013426501148690) (lf 127008023109831) (lf 893035) (lf 13087408144)) (node (lf 127005338443943) (lf 6510223439) (lf 13872496543862660726840) (lf 12214255651))) (node (node (node (lf 13745036271623) (lf 16643981379) (lf 13745036271623) (lf 13745036271623)) (lf 12282282134) (lf 136904298930377) (lf 3162407)) (node (lf 30238247673875) (lf 140200686117023) (lf 15101305041) (lf 3211615)) (node (lf 10551960982613777367054) (lf 128107132035269) (lf 1957999) (lf 109961363914776)) (node (lf 483363) (lf 5839151123) (lf 16980484317) (lf 13423149128))) (node (node (node (lf 7379454317793767399558) (lf 117661971955796) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4228341787) (lf 53332555767885) (lf 3506485)) (node (lf 100615985504407) (lf 1614019) (lf 108203214782563847118798918) (lf 3539303)) (node (lf 15100780689) (lf 1925327) (lf 974947) (lf 105563585773596)) (node (lf 15906250925) (lf 103367511432038939215151174) (lf 1040449) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 15772074038) (lf 2483101701) (lf 2483101701)) (lf 864788446912544936) (lf 53332287348761) (lf 3514795)) (node (node (lf 84672462880915) (lf 15772418144) (lf 84672462880915) (lf 84672462880915)) (lf 103916399665309) (lf 69825498701911) (lf 3375433)) (node (lf 10330573028832560971784) (lf 47834058006599) (lf 66527500738633) (lf 3473789)) (node (lf 125906229469349) (lf 6375989319) (lf 8523817079) (lf 109961766567966))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (lf 103366241058964) (lf 123709622509769) (lf 3440925)) (node (node (lf 117108257235091) (lf 16644923512) (lf 117108257235091) (lf 117108257235091)) (lf 34638576148511) (lf 140202833862815) (lf 3473749)) (node (lf 1286173) (lf 8486466157489704943750) (lf 1958123) (lf 136349106503696)) (node (lf 127005875364007) (lf 5436416017) (lf 8389615707) (lf 14362001443))) (node (node (node (lf 40133315338245) (lf 17046683715) (lf 40133315338245) (lf 40133315338245)) (lf 66524279136309) (lf 9150593986187843240136) (lf 3195179)) (node (lf 47830836387863) (lf 7084410014100092207262) (lf 59930162520101) (lf 3514795)) (node (lf 10671595673) (lf 8560262142083443769480) (lf 140203773452495) (lf 125354526933016)) (node (lf 1925293) (lf 12544200349672429731908) (lf 17114710238) (lf 15302197348))) (node (node (node (lf 42333143965709) (lf 14227955796) (lf 42333143965709) (lf 42333143965709)) (lf 12819325083) (lf 68725718556749) (lf 3506487)) (node (lf 118209782161559) (lf 55530505183301) (lf 131407277777063) (lf 3359091)) (node (lf 15101075609) (lf 1679437) (lf 1007699) (lf 116558702215196)) (node (lf 4228243495) (lf 103367511432038939215052822) (lf 1024097) (lf 126455917625396))))) (node (node (node (node (node (lf 548869) (lf 139650057355316) (lf 548869) (lf 548869)) (lf 12819226791) (lf 122060287959238) (lf 8120967233)) (node (node (lf 25840603766799) (lf 123159664394326) (lf 25840603766799) (lf 25840603766799)) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 118209782145159) (lf 55531042021381) (lf 1071984270166769830) (lf 3408249)) (node (lf 417827) (lf 7315628109) (lf 13651140118577370775602) (lf 10469859356))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 3691405331) (lf 53332287332377) (lf 3244301)) (node (node (lf 29139004465171) (lf 15301697636) (lf 29139004465171) (lf 29139004465171)) (lf 139101174472877) (lf 69825364418639) (lf 3162443)) (node (lf 14563877013) (lf 56630151012359) (lf 128108608430249) (lf 85771570872336)) (node (lf 1368103) (lf 16040730831) (lf 8523800663) (lf 10604077086))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 93696104730989123407855638) (lf 136903762043033) (lf 3490079)) (node (node (lf 117108525670533) (lf 138555109113976) (lf 117108525670533) (lf 117108525670533)) (lf 96114251527134608856825886) (lf 1843297) (lf 3473751)) (node (lf 10537361557) (lf 99135754527527676485877768) (lf 8389501005) (lf 10200834072)) (node (lf 128104984289417) (lf 123709085524113) (lf 8389615677) (lf 16912449571))) (node (node (node (lf 92919001325703) (lf 125357748158536) (lf 92919001325703) (lf 92919001325703)) (lf 66524816023605) (lf 14832853147) (lf 3359023)) (node (lf 47832446984211) (lf 12953559217) (lf 13134568226422340206628) (lf 3506533)) (node (lf 15100797081) (lf 12175328519692063703106) (lf 7449976913) (lf 138548666662936)) (node (lf 1417261) (lf 121510330671253) (lf 8523849849) (lf 16912810108)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 3288719377) (lf 122060220711062) (lf 3195139)) (node (node (lf 26939175837705) (lf 15772336214) (lf 26939175837705) (lf 26939175837705)) (lf 33538661785629) (lf 139103322218709) (lf 3227973)) (node (lf 13745439023113) (lf 112713432342661) (lf 66527500755045) (lf 3539321)) (node (lf 55528894275589) (lf 14832771277) (lf 2039989) (lf 10603487262))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 31339638464533) (lf 53332287234073) (lf 3375385)) (node (node (lf 29138736029701) (lf 139653278580836) (lf 29138736029701) (lf 29138736029701)) (lf 7084401006900703232156) (lf 123710025195735) (lf 3293515)) (node (lf 32437673631771) (lf 118211393167559) (lf 1117020816129425608) (lf 100065222246416)) (node (lf 10846928735012479320070) (lf 8781650092566125265038) (lf 7986667575) (lf 139648580960286))) (node (node (node (lf 13355901063) (lf 15301640259) (lf 13355901063) (lf 13355901063)) (lf 104465886920854) (lf 136903762026697) (lf 3260709)) (node (lf 7822230220957885309060) (lf 106115691372703) (lf 15101321433) (lf 3244381)) (node (lf 10551816850382935736334) (lf 114912455614601) (lf 139104127393965) (lf 105563317338136)) (node (lf 1044931881915957384) (lf 6107603027) (lf 8389501021) (lf 12886278208))) (node (node (node (lf 110512261111941) (lf 136352864600136) (lf 110512261111941) (lf 110512261111941)) (lf 4094124083) (lf 53332555817045) (lf 3391797)) (node (lf 47832446984199) (lf 581699) (lf 1062977070777794724) (lf 3424615)) (node (lf 12953297049) (lf 1925325) (lf 892977) (lf 11275567132)) (node (lf 7315234829) (lf 48934106488855) (lf 1040505) (lf 12080144436)))) (node (node (node (node (lf 106662426886276) (lf 125356540198966) (lf 106662426886276) (lf 106662426886276)) (lf 106114751766697) (lf 66526426882133) (lf 3326211)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 95509714830349899919622172) (lf 9298154428528259072156) (lf 3227975)) (node (lf 10330573028832560988180) (lf 8412634141899923931268) (lf 66527500755017) (lf 3342715)) (node (lf 95119098552453) (lf 14832738445) (lf 1876181) (lf 105563719991326))) (node (node (node (lf 7231862348606289805445) (lf 15772155968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11363446580124630417428) (lf 119311441764553) (lf 3522841)) (node (node (lf 46732801187861) (lf 138553901154406) (lf 46732801187861) (lf 46732801187861)) (lf 35738356211759) (lf 140202833862871) (lf 3375445)) (node (lf 837756402579759250) (lf 127008023044231) (lf 876643) (lf 117657408552976)) (node (lf 100616656707719) (lf 5436448841) (lf 16712016089) (lf 12885426211))) (node (node (node (lf 40133315338247) (lf 16644595832) (lf 40133315338247) (lf 40133315338247)) (lf 104465886920854) (lf 123709622395033) (lf 3211559)) (node (lf 47830433718291) (lf 140200551866551) (lf 1013431976714764496) (lf 3318163)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 8523735143) (lf 116558433779736)) (node (lf 10994736881380318609442) (lf 1744981) (lf 16980484285) (lf 14228455508))) (node (node (node (lf 7379454317793767399556) (lf 123159530176596) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8254906427) (lf 68725987057749) (lf 3522869)) (node (lf 118208171548823) (lf 1630403) (lf 108203214782563847118798886) (lf 3285391)) (node (lf 15101075613) (lf 1794243) (lf 974931) (lf 10469531676)) (node (lf 15906218149) (lf 103366625961301253300994070) (lf 8523620417) (lf 117659824472116)))) (node (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 864788446912544912) (lf 66526426882121) (lf 3547567)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 139100906021021) (lf 53332690001951) (lf 3408201)) (node (lf 10268893333) (lf 56630151028807) (lf 8121032777) (lf 3506557)) (node (lf 99517413499013) (lf 7449731143) (lf 8121147495) (lf 116558836432926))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (lf 1499191) (lf 136904298930391) (lf 3490077)) (node (node (lf 117108525670547) (lf 16912449643) (lf 117108525670547) (lf 117108525670547)) (lf 69823216705567) (lf 140202699612375) (lf 3490133)) (node (lf 51131384569883) (lf 1646665) (lf 1941613) (lf 138548129792016)) (node (lf 819750800968704134) (lf 6510223377) (lf 8389615675) (lf 15033172003))) (node (node (node (lf 40133852209157) (lf 17047249022) (lf 40133852209157) (lf 40133852209157)) (lf 35737953558553) (lf 8265118743802991411352) (lf 3244331)) (node (lf 30238247673863) (lf 1581121) (lf 55531981545509) (lf 3539297)) (node (lf 10671595665) (lf 8560262142083443753096) (lf 140203773452463) (lf 126454038577176)) (node (lf 1532079) (lf 12544200349672429731860) (lf 17114710206) (lf 15436415078))) (node (node (node (lf 9887797121270329483268) (lf 15772319828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 104466222637210) (lf 51132995575837) (lf 3522871)) (node (lf 100615985488019) (lf 55531042054213) (lf 128108608413863) (lf 3391859)) (node (lf 15101075601) (lf 5436448837) (lf 1007667) (lf 117658213859356)) (node (lf 3154436111) (lf 103367511432038389123694614) (lf 1024065) (lf 12080472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 999917878962077846) (lf 794689)) (node (node (lf 43432789811215) (lf 125358687682646) (lf 43432789811215) (lf 43432789811215)) (lf 35738221977645) (lf 123709890978005) (lf 3522881)) (node (lf 6715326495144419672198) (lf 97926681079912863791333380) (lf 127558852591782) (lf 3449251)) (node (lf 811043) (lf 7315496973) (lf 2072825) (lf 136349911810076))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 1482805) (lf 66526426865737) (lf 3358995)) (node (node (lf 46732801122323) (lf 15772450916) (lf 46732801122323) (lf 46732801122323)) (lf 139101174472861) (lf 52232641437727) (lf 3195211)) (node (lf 972861642219094152) (lf 56630687883271) (lf 136904835899561) (lf 86871082516496)) (node (lf 56628540203047) (lf 14966972615) (lf 8523800631) (lf 15771877406))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 93696104703966975552176150) (lf 123709622493385) (lf 3522847)) (node (node (lf 6641530511650192507012) (lf 139654620758136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115691405495) (lf 6510338141) (lf 3490135)) (node (lf 12684861595) (lf 99135754527527676485861384) (lf 68726792429613) (lf 11275534360)) (node (lf 792726454291169416) (lf 941365585509941392) (lf 68727732019293) (lf 17046683683))) (node (node (node (lf 92918464454789) (lf 126457259802696) (lf 92918464454789) (lf 92918464454789)) (lf 66524279119897) (lf 14967070875) (lf 3440943)) (node (lf 30238650327047) (lf 106115624304816) (lf 13134550210374361710628) (lf 3539301)) (node (lf 12953313425) (lf 1695949) (lf 909393) (lf 139648178307096)) (node (lf 4094009381) (lf 990910679573102740) (lf 1040509) (lf 17047027838)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 4362477585) (lf 1777753) (lf 3227907)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570810925) (lf 123709890928797) (lf 3260741)) (node (lf 31337759285257) (lf 117111478853765) (lf 57731273498697) (lf 3187075)) (node (lf 10773132750418740527108) (lf 15906513101) (lf 2072805) (lf 11275583518))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 33538661720085) (lf 66526963769369) (lf 3408153)) (node (node (lf 46730922074117) (lf 15435915366) (lf 46730922074117) (lf 46730922074117)) (lf 9298010295745849426076) (lf 140202833862875) (lf 3342667)) (node (lf 50029859676187) (lf 127008023060679) (lf 1117020816129425576) (lf 105562780467216)) (node (lf 10847144907794593103878) (lf 1712209) (lf 2039929) (lf 1376291))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 12752183462) (lf 119311307448473) (lf 3309861)) (node (lf 1237015) (lf 140200686117047) (lf 15101321425) (lf 3277149)) (node (lf 10551960965571011592206) (lf 119310502125705) (lf 1135037413930598572) (lf 10201096216)) (node (lf 1044931881915941000) (lf 5704933395) (lf 8389369917) (lf 1376323))) (node (node (node (lf 110512261243017) (lf 138551887888456) (lf 110512261243017) (lf 110512261243017)) (lf 4094124059) (lf 68725718605909) (lf 3424565)) (node (lf 100615582834835) (lf 680003) (lf 1892455) (lf 3457383)) (node (lf 15100780697) (lf 1695939) (lf 663601) (lf 98966515908636)) (node (lf 11879686309) (lf 65427317907527) (lf 8523817025) (lf 13087703092)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 97318390276241) (lf 48934106603545) (lf 3350935)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 106115557187765) (lf 1826911) (lf 3293511)) (node (lf 84628054252196339615170568) (lf 8412670172895966150788) (lf 8121032805) (lf 3416479)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 1876149) (lf 10603749406))) (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (lf 11363464594523139899412) (lf 136903762043093) (lf 3244315)) (node (node (lf 46732801122309) (lf 139653412798566) (lf 46732801122309) (lf 46732801122309)) (lf 35738356211743) (lf 123710025162911) (lf 3391829)) (node (lf 981871590655615122) (lf 7896134315035445444742) (lf 1007723) (lf 123154966773776)) (node (lf 127005875314855) (lf 5436448785) (lf 16712007896) (lf 13422362659))) (node (node (node (lf 40133852209159) (lf 16912449603) (lf 40133852209159) (lf 40133852209159)) (lf 35737953558581) (lf 136904298930329) (lf 3309863)) (node (lf 17044108140551) (lf 140200551833775) (lf 6913040483) (lf 3342687)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 7449927759) (lf 117657945423896)) (node (lf 1433773) (lf 48933972369477) (lf 139104060407996) (lf 14362673238))) (node (node (node (lf 15944059559941) (lf 125358553464916) (lf 15944059559941) (lf 15944059559941)) (lf 12819341499) (lf 53332555767837) (lf 3359031)) (node (lf 100615582834823) (lf 1613893) (lf 108203214755541699262988326) (lf 3457393)) (node (lf 12953264273) (lf 1925339) (lf 974899) (lf 13087506460)) (node (lf 15906218125) (lf 103367511432038939215151126) (lf 1024121) (lf 123157382692916)))) (node (node (node (node (lf 2483134469) (lf 138550679928886) (lf 2483134469) (lf 2483134469)) (lf 3691421747) (lf 48934106505241) (lf 3383707)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 106115557138605) (lf 53332689936415) (lf 3457353)) (node (lf 10268893321) (lf 56630687899719) (lf 128108608659625) (lf 3539325)) (node (lf 125905692565637) (lf 7449862223) (lf 8121147479) (lf 117658348077086))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (lf 31339772698647) (lf 123709622509721) (lf 3522845)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 34638307647519) (lf 140202699579599) (lf 3539285)) (node (lf 10478020865789331144716) (lf 40136939708425) (lf 8389501029) (lf 139647641436176)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 114248139091603012690067514) (lf 15301640227))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 66524816023607) (lf 6376104027) (lf 3260715)) (node (lf 47830433718279) (lf 11806208975238779568176) (lf 57731139018789) (lf 3375461)) (node (lf 12953313437) (lf 647245) (lf 1076488969238724782) (lf 10201423896)) (node (lf 1925295) (lf 12544182333624451366932) (lf 17114579134) (lf 1376363))) (node (node (node (lf 112709673787525) (lf 136353669906516) (lf 112709673787525) (lf 112709673787525)) (lf 1548349) (lf 68725718556701) (lf 3277117)) (node (lf 118209782145171) (lf 46734143692805) (lf 131407143297191) (lf 3506547)) (node (lf 864778000343957648) (lf 6241787981) (lf 811091) (lf 123155772080156)) (node (lf 7449468967) (lf 122610110881991) (lf 8389402689) (lf 15772057652))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 122060287959190) (lf 3162371)) (node (node (lf 783713206245908614) (lf 126458199326806) (lf 783713206245908614) (lf 783713206245908614)) (lf 35738221977629) (lf 139103322218715) (lf 3547567)) (node (lf 7895918115861830975622) (lf 117111747322053) (lf 1908841) (lf 3473785)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 2040037) (lf 138548935098396))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 29140480991253) (lf 48933972287513) (lf 3490067)) (node (node (lf 29139004497941) (lf 136354743648356) (lf 29139004497941) (lf 29139004497941)) (lf 103915996946589) (lf 69825364418591) (lf 3244363)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 128108474212521) (lf 11275468816)) (node (lf 56628003266567) (lf 16040714439) (lf 7986798679) (lf 136350046027806))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 93696104730989123407757334) (lf 136904298930389) (lf 3178789)) (node (node (lf 7822230220957885309074) (lf 139654889193596) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 140200686117051) (lf 12986944728738600517712) (lf 3539287)) (node (lf 52228882915351) (lf 114912455614661) (lf 139104127590605) (lf 98966247473176)) (node (lf 1044931881915957412) (lf 1008921229322190992) (lf 68727732019261) (lf 12080971828))) (node (node (node (lf 110510650499205) (lf 13422649416) (lf 110510650499205) (lf 110510650499205)) (lf 66524816023577) (lf 122060556427418) (lf 3522863)) (node (lf 47830836371463) (lf 1597507) (lf 13134568224772871192612) (lf 3359079)) (node (lf 15100797073) (lf 1679555) (lf 893033) (lf 86871887822876)) (node (lf 3020201997) (lf 1761367) (lf 8523849825) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 53332287348821) (lf 3252619)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 68723570810909) (lf 139103322218701) (lf 3342661)) (node (lf 10330428896601853558792) (lf 117111747289221) (lf 8121032807) (lf 3219847)) (node (lf 10773348923200854310916) (lf 14832738501) (lf 2072789) (lf 98966650126366))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (lf 11363464596172608782372) (lf 66526426767385) (lf 3473689)) (node (node (lf 46732801155093) (lf 15772467302) (lf 46732801155093) (lf 46732801155093)) (lf 1564735) (lf 123710025195679) (lf 3440973)) (node (lf 10404369013426501156891) (lf 118210990497927) (lf 1049465172316979368) (lf 9664225296)) (node (lf 100617059377319) (lf 5436465225) (lf 8121032761) (lf 12080021539))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 12752183446) (lf 136903762026649) (lf 3326245)) (node (lf 17044108140563) (lf 140200686117039) (lf 15101305049) (lf 3342685)) (node (lf 10551960982613777399830) (lf 128106595147913) (lf 1067481769849749676) (lf 13087473688)) (node (lf 483375) (lf 6107619411) (lf 14020088513050138345532) (lf 1597608))) (node (node (node (lf 7379382255801213173892) (lf 139651399532616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8254890043) (lf 51133398294557) (lf 3473717)) (node (lf 118207768879251) (lf 811075) (lf 56631493189671) (lf 3506535)) (node (lf 12953297041) (lf 1794255) (lf 13577299093589848621104) (lf 100066027552796)) (node (lf 12685025453) (lf 52232641372183) (lf 1040481) (lf 109963242962996)))) (node (node (node (node (lf 872488965) (lf 12214689846) (lf 872488965) (lf 872488965)) (lf 106114751733905) (lf 53332287348809) (lf 3416479)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 139101174472891) (lf 53332690001999) (lf 3342663)) (node (lf 10330573028832560988168) (lf 1630279) (lf 7047258185) (lf 3441021)) (node (lf 99517145063557) (lf 1695823) (lf 1745077) (lf 13087522846))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 11363464596172608667668) (lf 119311441764505) (lf 3326235)) (node (node (lf 99516071190675) (lf 16643981419) (lf 99516071190675) (lf 99516071190675)) (lf 69823350956087) (lf 140202833862863) (lf 3424597)) (node (lf 981886983952629915) (lf 8486430125394151096454) (lf 1941739) (lf 125353990062096)) (node (lf 127004935774343) (lf 6510223433) (lf 8523849851) (lf 14227767331))) (node (node (node (lf 13745036271621) (lf 16913031292) (lf 13745036271621) (lf 13745036271621)) (lf 31339772813337) (lf 136903761928345) (lf 3162411)) (node (lf 30238650343447) (lf 140200551833759) (lf 1876069) (lf 3408225)) (node (lf 105014032031895) (lf 8560262138234951729288) (lf 7449927727) (lf 123155503644696)) (node (lf 1532077) (lf 51132995625029) (lf 2089087) (lf 15033761888))) (node (node (node (lf 24740957921293) (lf 126458065109076) (lf 24740957921293) (lf 24740957921293)) (lf 12685107355) (lf 68725987057693) (lf 3408183)) (node (lf 118207768879239) (lf 46734412161093) (lf 131407277777095) (lf 3482023)) (node (lf 15100747921) (lf 1053962173398220994) (lf 1007715) (lf 109961632350236)) (node (lf 8707709976289488437388) (lf 103367511405016791359471638) (lf 8389599297) (lf 125356405981236)))) (node (node (node (node (lf 4630814725) (lf 139650191573046) (lf 4630814725) (lf 4630814725)) (lf 3959857203) (lf 66526426882073) (lf 3178761)) (node (node (lf 29138736029715) (lf 139653010145376) (lf 29138736029715) (lf 29138736029715)) (lf 106115557138589) (lf 69825498701855) (lf 3490121)) (node (lf 14563877015) (lf 47833655336967) (lf 136904835915977) (lf 3383707)) (node (lf 1026919682631073957) (lf 100949364644900102929432590) (lf 8121147447) (lf 123155906297886))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 93694038668630720082395158) (lf 136903762043081) (lf 3359007)) (node (node (lf 117108257235077) (lf 17046683755) (lf 117108257235077) (lf 117108257235077)) (lf 69823216672799) (lf 140202699579551) (lf 3359063)) (node (lf 10478164998020038606868) (lf 99135754527527676485877828) (lf 7315693645) (lf 85772107743256)) (node (lf 1035927981531652230) (lf 123709085556937) (lf 2072701) (lf 15435874339))) (node (node (node (lf 9740205138888510980100) (lf 117661166649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 66524279136281) (lf 8255152219) (lf 3309867)) (node (lf 47832447000599) (lf 12953575613) (lf 59930162274341) (lf 3391845)) (node (lf 15100797085) (lf 745551) (lf 1144045712696787118) (lf 15771828248)) (node (lf 1925307) (lf 12544200348022960848916) (lf 140203706269886) (lf 1925288))) (node (node (node (lf 918828892453732493) (lf 138552693194836) (lf 918828892453732493) (lf 918828892453732493)) (lf 33539064504349) (lf 68725718491165) (lf 3277119)) (node (lf 100615985488007) (lf 55530236715013) (lf 130857454854342) (lf 3252619)) (node (lf 303139) (lf 7315529805) (lf 811059) (lf 125354795368476)) (node (lf 91277957943850287122137102) (lf 119311441649815) (lf 991329) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc22dec5350b79 0x2052464c31d082e 0xa9c11c48cb8a1e 0x8e20cdc0c10336) (w 0xfd2060c0c1032e 0xb3c0f048cd8792 0x1c5436f42c7858e 0xfe42b983f2859f)) (q (w 0x18ac30e86bf07e7 0x126c20c83f287f3 0x8740578230919f 0x234e25e840291a3) (w 0x19d246ac71f0d7d 0x90c31586758e3e 0x2bc46bc21d0226 0x1824323818e91b3))) (q (q (w 0x44a46dc0050c0e 0x4ca46ec0df082a 0x18aa04ac143012a 0x16041fa48df91aa) (w 0x87412148e18aea 0xf6a472c0e911c7 0xfda473c3c90822 0x16ac20888e981d2)) (q (w 0xcac20248eb8792 0x29c11848ed8962 0x233e06c88ce91df 0x162c478c5911185) (w 0x20dc0b487a891e7 0x135427848f5913a 0x115c22a886091ef 0x226c229886a91f3)))) (q (q (q (w 0x11443ab48f991f2 0x23e647c87610ea2 0x1aca47dc5851001 0x20d247ec6bf0e3e) (w 0x23fe44d87a702d2 0x19b633687050c71 0x24060bc81610f3d 0x160a481c8fd07b9)) (q (w 0x16d230ec61d0df2 0x1f5c44d86f98a52 0xb442ee490590c2 0x1bb437b86c2920f) (w 0x242e33a86689213 0x93a486c57d09c9 0x1c5435a490f85ae 0x8ca489c6d71223))) (q (q (w 0x19b411a491584b2 0x243c402466d8282 0xcb420449179072 0x1ade38286b69233) (w 0x18e60a083df0c72 0x131a48dc4b5080d 0x114c41549139226 0x84c0f0491d904a)) (q (w 0x248618383e4923f 0x23ea48ac21d1229 0x186431d49238b16 0x18ee2c7887c8c33) (w 0x163c3f849258b0a 0x1b4c35549278b22 0x24a60e983630cbe 0x24ae2c885850ffd))))) (q (q (q (q (w 0x1fba496c1b304a1 0x1982497c86b0b16 0x1c0a330c1d30c2a 0x1e1a498c66b0e2a) (w 0x6cc12549338b22 0xd5c1c48358926b 0x24e638a866a926f 0x19c2429c8530025)) (q (w 0x24f635d893b8db2 0x1ae249fc3dd0466 0xf744a0c6e10dee 0x14543ac494389ca) (w 0x251e0d7824a928b 0xf7a4a4c2d303c1 0x1aea4a5c2350b02 0x11cc3b146bb8db2))) (q (q (w 0x1fd40bc87e8929b 0x21cc0bc8826929f 0x220c0bc882892a3 0x5b40b5882a92a7) (w 0x5b40ac879e92ab 0x255e29d85d482b3 0x1b9a4acc9110e05 0x17c446246e78e3e)) (q (w 0x25762c083dc92b7 0x86a32fc65f03a5 0x6d4128421b83da 0x72416a821a92bf) (w 0x6d410dc24b0396 0x185c33b49618a46 0x96410e866b0486 0x4a4b1c59f122a)))) (q (q (q (w 0x13ec2da47978f2e 0x108443f4965881a 0x10843a9496790da 0x10342da49698ea2) (w 0x25b62c0823092d7 0x196c4b7c6ff0c19 0x25bc3534971800a 0x1a9a4b7c363000a)) (q (w 0x12641f849738dfe 0x1c5434d49758b46 0x25e619f89778d6a 0x9544bdc21d0481) (w 0xaa40f0497d8b4a 0x1854309429b8536 0x188438686a28c27 0x15f4270461586c6))) (q (q (w 0x1ad436f83d90c43 0x1b6436246178c2e 0x25f236fc6790d6b 0x2cc1ed497d856e) (w 0x17e43b1497f88ea 0x20924c1c5851303 0xfc24c2c82d05f6 0x14f440949878b56)) (q (w 0x261e1e489869313 0x17624c5c3c907b5 0x23924c6c5b507fa 0x1b7c12248e58b56) (w 0x37c10e83f30dbf 0x1a7e36c869e931f 0x2202319c61b0c65 0xbec1ec49918bce)))))) (q (q (q (q (q (w 0x2656054876c9327 0x20e238bc6b70e2d 0x124cbc5e70bfa 0xf6a306c60f0c1a) (w 0x218a307c2330b02 0xbec3fb49998a7a 0xbec405499b8fde 0x186c33d499d9026)) (q (w 0x6c60d881e08cf7 0x2bc12b821d0465 0x186e30d8672933f 0xf82339c97103a5) (w 0x145c1db82fb12f2 0xcfa4b8c86f1156 0x196c0e94979876e 0x1a9e35383628cb7))) (q (q (w 0x78214ac29503c1 0x1bd214cc2a70532 0x145c19f46f58dee 0x162c40149a185f6) (w 0x16144c688c69347 0x18b24d2c4fd09f6 0x1a6a335c66b0e2a 0x2a43bb49a7859e)) (q (w 0x98412d87e69353 0x201412b87e89357 0x2bc11949ab9356 0x35c15f88d8935b) (w 0x1bdc34e49af8b4a 0x26524d8c62f0d3b 0x1743934995815e 0x26d6488862c9367)))) (q (q (q (w 0x181c00249b787ba 0x6d43f146078c12 0x26e612b8609903a 0x26962fc85ef1349) (w 0xfda4ddc8d50cd1 0x37c10e89bd8dbe 0xb342ed49bf8b56 0x26e44df86089383)) (q (w 0xc5c44783c91246 0x26944c189650346 0xf6c4da81128c13 0x26e64da83da934b) (w 0x270e0bf81831359 0x1f2a304c5f90c11 0x6d43f249c5836a 0x27261e48974938f))) (q (q (w 0x8fe1238575047d 0x1822123c0d90f21 0x16ac4c746098b0a 0x272e2fc887e931f) (w 0x272a4e6c0ab0231 0x8c2304c5850c12 0x1e6249dc6311276 0x12643f249cf81b2)) (q (w 0x271440249d18faa 0x18262c48608938b 0x6d44e9c5850fc5 0x26f62d589bc93ab) (w 0x25f43c3816b106d 0x1b64359867912fe 0x272435f86c50e3e 0x115c2da46c58792))))) (q (q (q (q (w 0x231c2ec83a5066a 0xc5c0d1888f0d8a 0x13f427d804d05e6 0x2074491860912ca) (w 0x16142c4887f13aa 0x25f622185b48d8b 0x1b1630484fb0d8a 0x25c214ac29d0529)) (q (w 0x179c40187890166 0x5ac4c8831708e6 0xcd41d285d9132e 0x16d42c3844308ae) (w 0x134179858b0b12 0x18244b284fd09f6 0x11542da429d8d8a 0xcd2362c89f0c13))) (q (q (w 0x263422b85d9074a 0x13436282f30b6a 0x25962fd882a8d8b 0x1fca4b8c3c9137d) (w 0x26463a387f1082a 0x22724cbc90b0461 0x6d43eb49bf8bf6 0x204412b898e9393)) (q (w 0x23e444187f51392 0xe9419a833b08a2 0x162c20685d9092a 0x16b40d185b5131a) (w 0x13ec02682f3062e 0x16d24c6c29d09fa 0x25c4440498f88a2 0x103421d84471122)))) (q (q (q (w 0x207c4d183170b6a 0x26340d18765113e 0x13ec27e829d0d8a 0x25c412b89a292e3) (w 0x1b144c68765103e 0x271c27d84fd053a 0x1c7c36e44fb931a 0xfdc2be84f089fb)) (q (w 0x2a423e88e68d8b 0x263646f811092e3 0x24a24d1c47d07b5 0x4424e3c12b025a) (w 0x25dc1a249c9936a 0x2a44e483dc92ef 0xab60b982ac9393 0x10224eac4ab0805))) (q (q (w 0x12cc2ee49d781fa 0x10224edc2cd13b3 0xf6a4eec40b0996 0x17724efc8cd11fa) (w 0x26e408849e18972 0x278e4c283dc9373 0x33406c89170f25 0x27964d88110922f)) (q (w 0x279e025804d04a1 0x157a4f4c49309a5 0x269c1a049eb874e 0x27be0d184f293db) (w 0x104447388fd07ed 0x239e1e485a7063a 0x2cc147847d1295 0x1c5e38b85ce9297))))))) (q (q (q (q (q (q (w 0x250427049f187be 0x1bb637b86ec93e7 0x17624fac083138d 0x13e412649f78aa2) (w 0xf7a27cc2cd0bb6 0x1bdc37049f9927a 0x1bde18b85048dc3 0x235438049fb8346)) (q (w 0x9324ffc3f313fb 0x10c42034a01859a 0x28164ac83da9407 0x139427ec4fd0d7d) (w 0x135418e82fb07ee 0x11e02385048d7f 0x2312503c47d0f09 0xee41a24a098bca))) (q (q (w 0x184e30980049417 0x4fc0a08077138d 0x252616a8948941b 0x176c507c2050499) (w 0x13542794a1185aa 0x285625984069427 0x93a342c6870d09 0x135427a4a179292)) (q (w 0x93a50cc5a7063a 0x10744354a1b859a 0x287e20888cc943b 0x268a375c7050dd5) (w 0x782382c4130792 0x268a510c2a3052e 0xf244ef4a238166 0x289618e83f093bf)))) (q (q (q (w 0x1762322c6870c89 0xc5c1aa4a2789ee 0x28ae15785dc9453 0xc141b189730d15) (w 0x25ce078890e8d17 0x28b62fa85eb118d 0x28be43682fb1151 0x157219cc2f30671)) (q (w 0xbcc19b455d8a72 0xcd61798334866f 0xc52188c2f10621 0xbc4189431585e2) (w 0x23b621c88ec8627 0x153a2afc5390abd 0x14dc2a6454f8a6e 0x153629c89ea8a6f))) (q (q (w 0x6b20d5c1810355 0xba418241ad8302 0xc9e1758326860b 0x632194c2eb0651) (w 0x5fc0c7418d82fe 0x234612b88d0831f 0x23224f5c50d1431 0x95c4d748c98b4e)) (q (w 0x245e06f8916935f 0x1afa46cc25711b1 0x5fc46d46bf8b4e 0x1846308800491b7) (w 0x242002c60b0009 0x189c048460b8c4a 0x24631480908c4b 0x74a313c65703a5))))) (q (q (q (q (w 0x19740e946298cb2 0x195e33181fe83a7 0x7fa32cc66503fd 0x1a8c1b141ff8cce) (w 0x198e35283628cbb 0xd8a332c6a906c5 0x1ab41b146678d56 0xe1e357838686c7)) (q (w 0x160a1cfc6b1073d 0x1bf42c146a38df6 0x1a9638885bc8b07 0x18fa2dec7130b79) (w 0x1c7c305463f8e3e 0x195e38f86568c17 0x18c2351c7150d45 0x1b6432146318db2))) (q (q (w 0x189636c86248c87 0x18f21cfc6d9073d 0x1a1c048463d8d0e 0x7fe34381fe8123) (w 0x189a328c70d0ca1 0x1c3432e46278e1a 0x1638780048cbb 0x198a314c70f0c51)) (q (w 0x1bfc32446638e1e 0x1a1e37f86928c93 0x1a32325c6f30c95 0x1bcc0e9468d8de6) (w 0x1996379866483a7 0x1842349c6d30d29 0x1b4c33346118da6 0x193e340864e8ccf)))) (q (q (q (w 0x4a31bc6810c6d 0xbc4009436d86da 0xb9e173801285e3 0x4a179c2f30025) (w 0xdcc009436786ce 0x1a063e7801286e7 0x4a34ac83d0025 0x208c00946a99082)) (q (w 0x1ab642b80128d57 0x4a357c85b0025 0x202400946b1908a 0x1b663a780128da7) (w 0x4a379c8490025 0x1cc400946fb8fda 0x4e3ba80128dfb 0xdda008c01106ed))) (q (q (w 0x3c1bb400b8016 0xdde28686be801f 0x1afe07a80ed0d55 0x1bfe14382890f0d) (w 0x19ce110821f0ce5 0x2c007801110a5 0x3b4429470d9172 0x3a4121470f81ea)) (q (w 0x6d42824711856a 0x1c5649882308e27 0x1c7e209841b10b9 0x1cc63f7831d0ff1) (w 0x17642ee820705b1 0xf4418f860c8e9f 0x199a3bac3f507e6 0x21ba3e7c4a50942)))))) (q (q (q (q (q (w 0x1fda3f6c8ab05f6 0x145445548098a2a 0x20f628a88129047 0x21063d085190f31) (w 0x211628a851b10c5 0x21262fb85ed118d 0x233242bc5151151 0x21d242dc59d0826)) (q (w 0xad44054a198a2a 0x4a43054a318f32 0x542519c2210c17 0x544042814f13ea) (w 0x8744cb88e493eb 0x28de15a8255146b 0x241a51cc1b50a01 0x108c43e4a3b897e))) (q (q (w 0xf341e5896e947b 0x28fe05483e092df 0x464520c9b507c1 0x291623a80a91487) (w 0x24e4488895d0461 0x2926068860c948f 0x292e2a884950bb1 0x93a526c2230485)) (q (w 0x12fc2ee4a4f8596 0x294e26d86a294a3 0x295640f82d10f21 0x295416582cd0f55) (w 0x28406781128597 0x295e16887a694ab 0x90a52cc4bb0e19 0x19d41ed85810ae6)))) (q (q (q (w 0x44c316862b1222 0x16041214a5b81ae 0x1cb40ad877094bb 0x297e19588d282b7) (w 0x13542a985a109e1 0x298618b832d1162 0x2c00780110d55 0x2c00786ae94c7)) (q (w 0x154c2784a659182 0x138c3de4a6789aa 0x2922534c17f030a 0x5743924a4981b6) (w 0x35c121472582de 0x29b6322814e94d7 0x2154537c53d09c1 0x29c617482ef1096))) (q (q (w 0x9a416181d30cfd 0xbb417483d88587 0x29ce19684028cff 0x177253ac433080d) (w 0xfc27a4a7785ae 0x138c3708706807f 0x1c1e2cd84d50b62 0xf6c1f0830112dd)) (q (w 0xe742784a798cfe 0xa8414f878694f7 0xfe01e803e94fb 0x45c53fc6330e15) (w 0x12fc3d44a818b62 0x13542704a83918e 0x28404e8482950b 0x1a9c332860d0d9a))))) (q (q (q (q (w 0x120e2c888ba813b 0x1ea2543c38309c1 0xc41784a8985ae 0x2a3621989189517) (w 0x102a547c59b1425 0x298a548c253009a 0xdfc30b4a639066 0x2a0c483437b86f6)) (q (w 0x13821bfc8c70f52 0x912298c5310a66 0x44179461781ae 0x2c00786b09507) (w 0x232358c88b0022 0x40c20440898112 0x1a741a2408d865e 0x15dc2e74a938c5e))) (q (q (w 0xbfc1a04a9589c6 0x2a5e2198a7285ff 0x284a54cc67b0de1 0x445324a9b8b52) (w 0x12fc3ca4a659182 0x18c408744bf90b2 0x14e42ec88c0953b 0x2a86239881c953f)) (q (w 0x1382551c0d71039 0xcbc5414aa5859e 0xc541ab4a838656 0x8140dd4aa7926e) (w 0xd4a0ddc50509fe 0x20da554c359004e 0x2ab63028aab8bf2 0x1764557c2070ab9)))) (q (q (q (w 0x10c1aa4ab18bba 0xc2c1e083549567 0x2a44d1406780ce 0x29ee18d8a7a8783) (w 0x90a55ac67f107d 0x91255bc0d7056a 0x196c3088a490352 0x1943554ab98cbe)) (q (w 0x6bc126406180c2 0xc8c0d484f48d57 0x2aee25d84028647 0xf82191c5a90645) (w 0x2ae255ec303015a 0x13ec2804ab98b52 0xcda55fc5d709fe 0x17943f14ac1874e))) (q (q (w 0x2b162c587c69587 0x2b1e2c285fb0fc5 0x2b0a564c5e50fc9 0x1f8a561c7e50b0a) (w 0x2b362c88acb8bea 0x2b3e2c885f70fc5 0x5e43e58ac70fc2 0x2b1c3f082630f8e)) (q (w 0x1f2a563c1790f96 0x16143f04ad182f2 0x2b562fd87ca95a7 0x27c62bb857d13e1) (w 0xf7c56bc5790b9d 0x1b8c37086bb0e32 0x11f44f8871989c2 0xbec1a04ad9851e)))))))) (q (q (q (q (q (q (q (w 0x10f4079891a95b7 0x116022804681e7 0x101a023c23d09e9 0x14543ec4add81f2) (w 0x2b862ff87e095bf 0x2b8e56385ff0fad 0x2b962c285f90fc5 0x13e407a82050379)) (q (w 0x27042da824f049a 0x2ba657287e095cf 0x2b1e56387d715c6 0x102420383a5066d) (w 0x155418d84f095c7 0x2bb62c58ae095d7 0xc744648a4b09e1 0x181c34483049193))) (q (q (w 0x2bbe28787da8d13 0x1f8a578c9070f19 0x17e43eb4af38b22 0xf7411584e495eb) (w 0x283a115c911059e 0x169c4664a0f840e 0x2be61d4855c95ef 0x2bb43e3826515d1)) (q (w 0x28fa574cac70e8a 0x6e45004a3f85f6 0x2bb602481bc8373 0x280427c824f141e) (w 0x95c3e482cd1382 0x2b1c3a2858b0f8e 0x16d42c4845a89f3 0xfcc48484f088b7)))) (q (q (q (w 0x29be26a8a6e95f7 0x177257ec5a313bd 0x2b343f04aff9292 0x1745054acd8b16) (w 0x235437386c49603 0x1f241668ac88d8b 0x1d1456687c704ae 0x9943f089d3158e)) (q (w 0x2b1c3a28acd0f8e 0x2c164f983dc9607 0x1f842da84f91591 0x1d1456687c704ca) (w 0x125446644f9958e 0x1f9427085dd0ae2 0x1ae42f288d50dc2 0x14f428b83dd0d66))) (q (q (w 0x93c3ec80cd05f6 0x103458180af0b0e 0x1f541e484510fa2 0x1f242c487d30876) (w 0x1f8457487d704ae 0x1d1456687c704ca 0x1f844e984f9158e 0x1d1456687c704ca)) (q (w 0x98456244f9958e 0x13e43e582670fc2 0x28fa27ccac70e8a 0x18841ee4a3f884e) (w 0x108417d83e0958b 0x135428484e2958f 0x2b361de84d29593 0x11841ed4ae98962))))) (q (q (q (q (w 0x60c120446188ba 0x37c1fb42418302 0x45c02e872e9607 0x19d43804b0782e2) (w 0x290652081129613 0x1faa585c16d0ee5 0x11cc33f4b0d8b16 0x2c462c28854961f)) (q (w 0x2c0c3608911161e 0x2c5605381129627 0x20fa58bc25b0225 0x1be43e64b198b12) (w 0xbac28389789637 0x2c0a58ec69d05d2 0x16ac17682eb082a 0x2c8623e867e963f))) (q (q (w 0x2782591c93d0461 0x5e44234b2585a2 0x17d442a4b278bfe 0x212a595c5911653) (w 0x1c0c2d8858d0a2a 0x10a405783dd1222 0x97c2cf82e905da 0x2cb42c7883e965b)) (q (w 0x30c18683e4965b 0xbac28d89788187 0xbac4744b2f85d2 0x66411c48e985da) (w 0x29b653686c68333 0x2cc60b681630269 0xbb41758a6d07f5 0x2cce300882094db)))) (q (q (q (w 0x19fa59ac4b70bbd 0x167c20988e911fa 0x4400582e6966f 0xa1c4fc823085cf) (w 0xba4176821d0166 0x2cc118425d84ba 0x5ac0b0813493f3 0x2c9e5938b329673)) (q (w 0x1e5259dc2a50ba9 0x11d4474877302ba 0x114c22088471086 0x23a6206870111aa) (w 0x11662d6817908b1 0x116421e8b2f108d 0x20fc55a88e91076 0x1a7c38189110b3e))) (q (q (w 0x20ea22cc40d0e12 0x11242268847165e 0x1c2434f840d08b2 0x23a61678a7088b3) (w 0x2cbe2fa858f10a9 0x2cf638185150b61 0x10a405783dd1222 0xbb44258b2f107e)) (q (w 0x1d3412f859f05d2 0x2cac3f58807164e 0x17d42c68854967f 0x126c5364b3f967e) (w 0x186c3724b4181d2 0x2cfc2c288509687 0x101c1d28408968b 0x2d062d58b40968f)))))) (q (q (q (q (q (w 0x90a48dc43b1235 0x87406b8b4984ae 0x21542fc88469697 0x2d3e29487cc969b) (w 0x2d325a8c33111a5 0x55c2ee4b4d968a 0x9e42ee4157820a 0x1814168882096a7)) (q (w 0x2d5e2fc885496ab 0x2d665a285fb10a9 0x1b025adc5210f99 0x3a42d583fb11d2) (w 0x12e425987951086 0xfee17682eb092a 0x2082474c5e510b1 0x2d665a68b5902f2))) (q (q (w 0x21325aec5e510a9 0x2d145ae4b5f96b6 0x2d8615f8b4a968b 0xbbc176821d0b05) (w 0x55a2c1c5b70b4a 0x55e50a84b3012e 0x210c58f84151205 0x162441f80af02ae)) (q (w 0x1d3440382e905da 0x2d345a2885916b2 0x240a0abcb3f10a2 0x210c41f8b1f015e) (w 0xbb4206843b088e 0x2d3c41d45b785d2 0x1b9c4fb84f0968b 0x55a4fbc2ef05d6)))) (q (q (q (w 0x1d3440387eb0b6e 0x2cfc4288b4d16b2 0x55e59f88510b16 0x16de201804b080d) (w 0x211a58ecb1d0d71 0x1dcc085810d160e 0x2c841ee8341161e 0x1aec2c4883f084e)) (q (w 0x1b9437186330d3e 0x1494294883b14e2 0xba417682eb0f9a 0x19fa085c8550a0e) (w 0x4362398421163a 0x23a2583c4430b6d 0x4345a248e98966 0x2c1c41f88e9108e))) (q (q (w 0x42c3a6858910aa 0x16da085c58502ae 0x27dc42c410d886a 0x1fac42585830a1a) (w 0x1acc35d858b0b0e 0x10fc423883b161e 0x21542db840d0876 0x436086883f0b0a)) (q (w 0xad40a786430cf1 0x160e12d80d7156e 0x8742c185e9097d 0x32225fcb0d092a) (w 0x18c2c481250286 0x1d3407b84430b16 0x3409387cd097e 0x2ce20a1c10d000e))))) (q (q (q (q (w 0x171c27044bf801a 0x234410e850d0c3a 0x186c37087eb1096 0x1acc35c858b0b0e) (w 0x20fc41d8b0f0d7a 0x10ec21a843f108e 0x12fc3a685b5081a 0xba417681431042)) (q (w 0x2c44086846505de 0x4360858157100e 0x14120a1c1b70f99 0x21340a1c1430666) (w 0x42e0ab810b021a 0x16a44268b5b0285 0x42e0ab88070216 0xb62086c1550bb9))) (q (q (w 0x17642ee855b02e6 0x345a9810d0266 0xad4410410d82ae 0x3a42d5817314da) (w 0x12e43ca8143826a 0x34093849508ca 0x210c0ab8807021a 0x2d542ee410d8216)) (q (w 0xabc5a0879482ab 0x49c40385dd02aa 0x434423810b1086 0x261c47e8b0e82ab) (w 0x161441f8855081e 0x55424a82eb0b12 0x210c403810d108e 0x16145ae410d8216)))) (q (q (q (w 0xf72086c10d10b2 0x55617482ed015e 0x145c19f89a714e1 0x6de17482eb1096) (w 0x1b0448881551619 0x20fc3a68b1f0667 0x211c206844708aa 0x1d340b18794897f)) (q (w 0x1acc46a8b1f11d6 0xbac1e98411156a 0x345984583908e 0x96c02e81168c87) (w 0x5a40b388210e5e 0xeb4288833e84b7 0x1b1c319825a875b 0x16ac17682eb1606))) (q (q (w 0x1d3412dc41d01be 0x20fc24681350c86 0x3423484630b06 0x58c3a64463908e) (w 0xf14269425b84b6 0x5dc1b7836908ca 0x11940a145839662 0x49e3ca8127092a)) (q (w 0x1a7409383ad09a5 0x1d3420e8b030d86 0xcec231825b0b06 0x3417482ed05d6) (w 0x213425f88470b56 0x141c2da41279086 0x210c25f85b48287 0x20ec5a788070216))))))) (q (q (q (q (q (q (w 0x55c085810d024e 0x2c4c41f4127900e 0x103422b844b0e9a 0x16ac17682eb1636) (w 0x49c403810b1086 0x1a6437388c884b7 0x21641db8511067e 0xba417682eb12ea)) (q (w 0xeb620b85ab05de 0x144417482eb12f1 0x105c1d686c30d3a 0x42c421825b1076) (w 0x49c086884d100e 0x4362ff88508217 0x240c58f41278216 0x96e17482ed0152))) (q (q (w 0x104c12d81790e99 0x163c41f8b330ee6 0x211c403810b10a2 0x49c423816d024e) (w 0x163c0aa883e875b 0x1b0448885910fd6 0xeb43a6841f1606 0x21442cf82ed05d6)) (q (w 0x1faa1d6c8070216 0x118e3a68591165a 0x2142232c58d0a9d 0x118e403810b08c6) (w 0x21640bc85ed1041 0x10f407b8a15097f 0x55c1d6884308c6 0x49c423810b10a2)))) (q (q (q (w 0x55e10e86a2824f 0x2ca21d6c21d0461 0x42e0858851024e 0x96c3b981731665) (w 0x10e42228843107e 0x1dca093c40d100e 0xf74054825b82e6 0x118e41f82e905da)) (q (w 0x1c0c2c1c51b0b61 0x160a321c83b1222 0x210c58188d50e02 0xbac32184630862) (w 0x97c206859f05da 0x2084093883b100e 0x16443f541278c02 0x167c28d85b104b2))) (q (q (w 0x1164229883b081a 0x49c3a68b331652 0x26dc0894127900e 0xb9a22cc2e905da) (w 0x16c2173c84f001e 0x12ac23344638826 0x190e4ac85b08b07 0x17ac0c7864b0d49)) (q (w 0xe1b080030a2a 0xba41768b2307b9 0x170e2e1861c86c3 0x192e25584b105cd) (w 0x1c0c48a80030b61 0x9fc145861b0c3a 0x1af43598911051e 0xbb405983dd06c2))))) (q (q (q (q (w 0x8742cf82ef05d2 0x1804410825b04b2 0x2cac3f58807107e 0x96e25684668007) (w 0x2ca2001cb2f0005 0x97441042ef8916 0x1d340b681790ee6 0x11a4177883f0852)) (q (w 0x974085846684bb 0xc4038b2b0fd6 0x42c56682e68217 0x49c59587eb04ba) (w 0x20fc212883b100e 0x210c3258003165e 0xc597883f0826 0x210c25984be8217))) (q (q (w 0x20fc214874d0826 0xefc2698003165e 0x20fc212883b0216 0x1fac001825d165e) (w 0xe40381271656 0x299c42c83fb13ed 0x212c37382eb0b52 0x201c2c2858716be)) (q (w 0x16d4283800310a2 0x2142085c00310a2 0x212a093c0030b6a 0x16142c38a710a12) (w 0x42c36e800310a2 0xc428812716be 0x16ac1998b028217 0x1154421883f0e9a)))) (q (q (q (w 0x42c206843b088e 0xbb4175800310a2 0x16145ab4003900e 0x8ba001c003108e) (w 0x26d408a410b8512 0xc59f8850824f 0x8be19b84028007 0x214212ec1b50391)) (q (w 0x2142173cb270b0e 0x27f41fb42ef964e 0x167417682eb0b62 0xedc2c281b68667) (w 0x25045874361881e 0x103c2c2885514e2 0xd8441d84570286 0x43608682e71632))) (q (q (w 0x1be20a1c2270d45 0x3e4127422788ae 0x1be40de43618006 0xe944f3829d066e) (w 0x110c07c84070812 0x21441b082030006 0x94408688430bfe 0x434421800301f2)) (q (w 0xf7c23e8b0a821b 0x161442a82e905da 0xd862838a70853b 0x1aec14e80b31615) (w 0x211c2c283610dc6 0x162c3f582e7021a 0x11542da8589107e 0x436177810d108e)))))) (q (q (q (q (q (w 0xa76013802f0249 0x16d213ac2750ba9 0x12cc2ec42e78a3e 0x223c208887e85df) (w 0x17ec43f436190da 0x17ec46143fb904e 0xc52325c835097f 0x1a8e1a98aa90722)) (q (w 0x912397c0af11b9 0x44354479591c2 0x201e43d800f0016 0x247a2afc2010abd) (w 0xf8c18a484b841e 0x16443f443e3805e 0x7f40d5484d815e 0x2baa0d5c4f109ea))) (q (q (w 0x2d430941fd8a22 0x121c2c1484f814a 0xef41df800e8b07 0x23a64a485da9193) (w 0x712475c2650b61 0x712010c02b0042 0x8c2015c02d0046 0x147438946738ce6)) (q (w 0x91402083f6923f 0x1c2c380867b11aa 0x60c085495981d6 0x1ad450f410b82fe) (w 0x16ac47280e90cf2 0x14840318ae292eb 0x29fc2d8497980da 0xf241bb49878226)))) (q (q (q (w 0x27ac48483f286ef 0x14a43d64909863a 0x279e0f781c4936f 0x27de3df85210f59) (w 0x13d250fc2c90d55 0x6140c085a7063a 0x154e2a984f294db 0x1392538c1031259)) (q (w 0x2aa60c2817f05f6 0x46255ac6010f65 0x17d43e14a7f94fe 0x2ade2c587c10b22) (w 0x1f02571c5eb0f89 0x13c0e64aeb8bd6 0x6cc04b8106960f 0x1e2c1578a509617))) (q (q (w 0x60c0c086170482 0x1e2e0c881c68483 0x29462a884950bbd 0x154e0c281810aa5) (w 0x29a24c5c4731315 0x1f02534c7bd0a7a 0x1edc2c48b0d8bea 0x14041d38334961f)) (q (w 0x141c2928a689623 0x27da58cc7ad1627 0x26dc3da49f794da 0x2c6e2fc87ba936f) (w 0xb3c58c4b1d8c12 0x2c6437489f69633 0x2c744db8b1d0a0e 0x9642d849b7961a))))) (q (q (q (q (w 0x29b2586c41313ef 0x1b743da87bf0dce 0x141c58985290a42 0x8d42e384e694db) (w 0x1ae430d861d0dc2 0x60c1ee86bd0d66 0x2adc3d7818502fe 0x6140c185c289cf)) (q (w 0x186c11a8b0f0792 0x11cc1ed86bd0d66 0xbec3da898f0f76 0x1ef43d68a6d09ce) (w 0xf240bf81830b0e 0x105455b87af015e 0x139e58789b70e86 0x187435d85c107b5))) (q (q (w 0x9944e186690ce2 0x2bc20a84e70f82 0x2c3c1e489b70e86 0x2adc3d781850306) (w 0x270c49c8b3c89cf 0x104c55b87af04ca 0xc1434686a48b83 0x744000851b0bd6)) (q (w 0x24e438185b10b82 0xf744e1838108be 0x139c057826507b6 0x6140c1861d0826) (w 0x61e48ab70f5e 0x2cc3b4816b1569 0x1eec4bf876883a3 0x98c3d9817902d6)))) (q (q (q (w 0x1eea2e0cab70f5e 0x2ad42e1c5ff02f2 0x1f0400087430b8f 0x9942e087428003) (w 0x1d0a2e0cab70f5e 0x7464e1823303a2 0x60c00086690b82 0x2adc3d783c902fe)) (q (w 0x742000c7c10826 0x2adc3d7817f0306 0x1ecc2e1874283a3 0x1ebc0e8826304ca) (w 0x435e861b156e 0x2aa43de40018f82 0x161400041d18f6a 0x1eda000c4e70f86))) (q (q (w 0x1f0c00082638b1e 0x27043e2400189ce 0x139e27985530aa2 0xb3412681b50f59) (w 0x168c3e285ab0f62 0x154e00085a70f7e 0x1ecc2c285fb0f85 0x42ce87c10aa6)) (q (w 0x154e21d85b48003 0x141c292852903a1 0x2aa20e8c5890f6e 0x1ed42c487b70a2e) (w 0x16d42c3843f0f7a 0x1b840e880010f72 0x270a2e0c7ad0cde 0x1edc55b87af04c2))))))))) (q (q (q (q (q (q (q (q (w 0x4922e1c5c10b12 0x1ec404d80f912f2 0xa2412a82350f5a 0x110c2c287c30216) (w 0x5fc0c185c30e86 0x2adc3d780010f72 0x5ac3b4410b8b82 0x14a43da82fb1296)) (q (w 0x1edc55b87af02fe 0x1aec3de85c10b12 0x141c2c38a690dc6 0x42c3d985850f86) (w 0x15cc273417f8f5a 0x1aec21382fb07ba 0x1ef43da87bf0dce 0x14a429086dd0dc6))) (q (q (w 0x1eb43d881d10a4a 0x1d0c05789c304ae 0x141c08587b302fe 0x16243db81850302) (w 0x42e2e08ab70f5e 0x1f0c2da843b1635 0x42c00087b90b0a 0x42c2e387c08217)) (q (w 0x9944e1826282ff 0x2adc3d7810b0f82 0x1eec4ed87b28303 0x43dc85ff0c02) (w 0x1f04571810b0f82 0x42c57541838216 0x9044858180830b 0x1ec42cf81850f8a)))) (q (q (q (w 0x99400087b90306 0x42c3e0817f0e86 0x462000cab70f5e 0x110448c417f809e) (w 0x17d400087c28303 0x1d32000c10b0f82 0xe3c1f1410b821a 0x5560aa810a821b)) (q (w 0x118a0c1c50b151d 0x28c51941858b3a 0x7462848a668147 0x1c42120c4231489) (w 0x142c38342638b56 0xf8e2d58b028513 0x1cba231c43915d1 0x10441bb44e784ae))) (q (q (w 0x17062ce89de86ef 0x1b1222cc4590215 0x16ac4ac45c38b4e 0x1a362d587948b8f) (w 0x1c6038800700e5 0x1ce06380090195 0xdea063c5a103a1 0x104c2e040cb86fa)) (q (w 0xd5c0178aa683a3 0x11ac2388362805f 0x50e0a183dc86f7 0xc742788a4b07e1) (w 0x17621bec6e90d82 0x1c0a2e0c559096e 0x1a964758265148e 0x1b1647582650e29))))) (q (q (q (q (w 0x1a22371c18b0465 0xe442ea46898002 0x19d446a868c8e0f 0x8cc5a184e48d1b) (w 0x44c46f88cc8e23 0x1cbe06f88e68e2b 0x1d0e2ce85a71161 0x1d3626a831d09e1)) (q (w 0x207446389730f51 0x6cc0e447698ec6 0x2c24121406380c6 0x3400380c88f2b) (w 0x198c36884a88f5b 0x169c18e83f68cc7 0x1ebe29f84e08da3 0x61217cc57d05f2))) (q (q (w 0x1ece42d87b193fa 0x127e24f849b1121 0x127c3ce84990f55 0x1ed650488c2893f) (w 0x207a3dbc5ff1171 0x230a3dcc5990b3e 0x167c40747bb8bf2 0x16ac44647bd8b3a)) (q (w 0x226a3dfc7bd1036 0x17d444e47c18bea 0x1f16259840a8f87 0x275246fc1b51401) (w 0x12841fa4919865a 0x1a5c194494b81b2 0xe405686130d2f 0x452a81170226)))) (q (q (q (w 0x1c0431988d507c6 0x3641e481850e16 0x36408b495984be 0x263e00089c692f3) (w 0x181a4dbc0011419 0x400246078002 0x25be000896e800b 0x1832309c0010c25)) (q (w 0x4308460d8002 0x197e000865e8c23 0x19824e1c00113e9 0x432d46618002) (w 0x189e00086268cb7 0x74a314c0010c51 0x43ba41d38002 0x271e0008a788eeb))) (q (q (w 0x272494c0011251 0x4161409d8002 0x27d60008a488587 0x19ca4fec0011571) (w 0x442746738002 0x1d8421b888c8003 0x10d42278754909f 0x110c3a9444f909e)) (q (w 0x19540d6484f90e2 0x184432f4a0d8c22 0x16b4227884e9467 0x6d428e8500889f) (w 0x17c303861e909f 0xbec11586e880bf 0x8ae2d384d50e9a 0x187e2d580df0e29)))))) (q (q (q (q (q (w 0x29162f88605113d 0x44005800f0de5 0x184c1b14a499132 0x8d426c89f09497) (w 0x1af4359861b0c3a 0x3f420344d987be 0x1c1e1c7870694cf 0x71a4fbc59f13ed)) (q (w 0x1f42012c1cb004a 0x21f2534c7d3084e 0x1de2536c42f084e 0x2a3e0578a79814e) (w 0x23324f6c9ed09c1 0x6742754aa9882a 0x2ad606c8714833b 0xaae0ea81db0555))) (q (q (w 0x27e22f0c9490bc1 0x17d441b4ab7850e 0x10944384ab98c02 0x292a38fc71f10be) (w 0x11341f242f785ee 0xd52226c30d017e 0x2b8e18683e50046 0x90a574c5210fbd)) (q (w 0x8742d5825701be 0x186c488860e95d7 0x2302307c70b0e06 0x2922581c819059a) (w 0x17ac54f4b0f8bfe 0x1a9c34383289627 0x2a7c16884c08d0f 0x2c661ba83711182)))) (q (q (q (w 0x1c6258dc5eb1181 0x1c66147847d0a7a 0x2c6258ec5851179 0x11542218a490bde) (w 0xdae1ba837106d6 0x179446084b3153d 0x16a42d08b0286eb 0x2c0e31981148b43)) (q (w 0x2bb61268aed049d 0x2c6629c82e10bb5 0x2c6a58fc5911179 0x161445c4b1b9632) (w 0x23042f288bd1636 0x154c44c4b199632 0x1a3606f868c9637 0xf8a34bc6130d2d))) (q (q (w 0x862590c2450b02 0x2c640ee81d90a46 0x2c9e2f688c08433 0x2ca6237847b0d4d) (w 0xb6616c84b91131 0xf8a51cc5391471 0x1c2c33d80df14ba 0x2a7a52ec70111aa)) (q (w 0x2a7e58c88330bda 0x2afc46085e91639 0x22e42908abf8a72 0x1f7c58c8833153e) (w 0x148430088b8953f 0x2cae3ef8b191066 0x2cb629c804d0a02 0x2a7c25986031131))))) (q (q (q (q (w 0x20cc5938b191066 0x16d445c4b279632 0x2a7c1fe8b2b164e 0xcd61b88b2d066a) (w 0xdc629c8b2b0a05 0x14e41b881c109fd 0x2afc45c41c18fbe 0xb642ed43718bda)) (q (w 0x230427d88b90c06 0x77c0ee853906e2 0x28e454f8b191066 0x1f7c0e083350432) (w 0x70419a82190a02 0x8b41f041c18a72 0x7940f484e283bb 0x86629c82ee83d3))) (q (q (w 0x2c64116c6011065 0x2c642fe883285b3 0xb6445c8585117a 0x1d7c0578ab4866b) (w 0x222c3d285b508aa 0x21ec3fe84950972 0x16242c585d90432 0x22e429c83351132)) (q (w 0x17f444c437185b2 0x22e44b5837087fb 0xcd458d437185b2 0x22bc1b885a71116) (w 0xdc616c88b90382 0x11543fe82610ebd 0xff441985b50b16 0x22f458c883306e2)))) (q (q (q (w 0xdc616c88b90b0a 0x230458c85f11065 0x8ba1b8c37107fb 0x192432d44fb8b6e) (w 0x140e16b89e089ff 0x13844d085630e99 0x1b0c167869d0dda 0x10441e483f10d82)) (q (w 0x21ec26a831d05f6 0x14a42c488a510d2 0x22bc2d385070a4a 0x176424a87df0382) (w 0x86444582d91172 0xdc429c83351132 0x92e07c824a8383 0xcda0e0c1c107f9))) (q (q (w 0x12e42ec404d809a 0x176c46042d98a72 0x182444c836b0bde 0x21ea19ac5b50a72) (w 0x1e943fe886912ea 0x111c24a82af1116 0x86416c858b08a2 0x230444c85d90bb6)) (q (w 0x14e458e85e50bf2 0x17ec58e42d98b6a 0x2704460436b9066 0x17ec2f2883306e3) (w 0xb6440c8585117a 0x162c3fe42d98a72 0x206216cc2d904ae 0x2c7416c85e506e2))))))) (q (q (q (q (q (q (w 0xdac29c83350ebe 0x1f7a19acae905b3 0x1f7a1b8c8a50a4a 0x22f21fec8690a52) (w 0x23022f6c5850bf2 0x104418e837d018e 0x222a324c4d50792 0xb3c2d0864906ea)) (q (w 0xbec27086dd0dce 0xb921bac4d50a7a 0x7040ef81d9055a 0x7041ba83fc8383) (w 0x21ec2c58335115e 0x141c2f688990b12 0xdc42c288bd05b2 0xcfa0e0c36b05b2))) (q (q (w 0x18aa0ecc4e1134e 0x14e44e041df8b86 0xb661578aea855b 0x291a19ac1e91251) (w 0x1a921b5c0af05f6 0x3743094371815e 0x1634452437581a6 0x99406f87b30a2a)) (q (w 0x8643fe88191116 0x20cc43d8b1f055a 0x17ac300858f1182 0x1d7c0e088b9117a) (w 0x257c19b42199132 0x22e42fa8218855b 0x70445c85ff0382 0x70458988b88433)))) (q (q (q (w 0x2c8210cc219092a 0xff606f8039006e 0x194a097c271025d 0x2cea29cc1ad0c52) (w 0xd2427545a18922 0x8b445c4349869e 0x226410c81790382 0x8640e087b68433)) (q (w 0x86617d890c8383 0x261a116c2ad0815 0x13ae2ce82ad81b2 0xdd4309832507ed) (w 0xc0454383d88bdb 0x199436684808c53 0x118436784808c93 0x23541fb83f106ea))) (q (q (w 0xf741c082e90e02 0x1c0c48883c907b6 0xd7e1af84808cb7 0x19963c985031071) (w 0x1972352c82b100a 0x120432d86c90732 0xf6c1ee838108c2 0x120638189110792)) (q (w 0x125c4c3837506f5 0xf2420983db0b3a 0x196e0c287031222 0x197625184a50d49) (w 0x33406c8a4f0f19 0x13e456787cb0f66 0x5cc3b546c98f92 0x16443f187050d9b))))) (q (q (q (q (w 0xf74181865b0fae 0x1f743e684130792 0x13e40c287031222 0x1b263648acf0f96) (w 0x1dac3f1817315e9 0x1f2c36480a90b22 0x2bc44e846c9959e 0xf9c0b987d70936)) (q (w 0x2374054876b092a 0x37c554870b0c66 0x13e40c2870111aa 0x2b3c3e586c90b3a) (w 0x1d7e0d185048d93 0x1f623d2c5911039 0x1a2a364c6c90b2a 0x4541cc801b067a))) (q (q (w 0x6c08c433d87ee 0x1c2c319865b0d17 0x1c0c48883c907ba 0xcf232dc413030a) (w 0xf741c08aa908c2 0x1f9219ec3c907b6 0x74c33e47b78a06 0x62411b41d38526)) (q (w 0x17ac3db4293850a 0x1e3406f87c90fae 0x19f627c87b301b2 0x1ede2ce8375130d) (w 0x1f943efc0cd121d 0xd8c1cc84a307ee 0xc0c46e87c90f6e 0x235438586330b3a)))) (q (q (q (w 0xe043ee87cd0e02 0x11841e483db07ba 0x61438189110cfa 0x13e420984eb0f1a) (w 0x1ede36487c7015e 0xd8c1ba801b1399 0x1f2448787e50946 0x1edc19e80cd01be)) (q (w 0x18cc2ce84eb0f1a 0x1f3438088d50e16 0xf6c1ee83810fba 0x2bc33e84610792) (w 0x61438189110f8e 0x19f620986c909f2 0x1e32364c2cd0bb9 0x17fc33e47b782d2))) (q (q (w 0x1d1c2c887628cfb 0x1d2428187408ffb 0x20ce2c888369033 0x93c16282c903c1) (w 0x14cc30e48698382 0x20cc3f4487b8a6a 0x22660e088e89117 0x173a452c1c11291)) (q (w 0xd7a141c5bb0506 0x9bc2de435d86ba 0x164444e426f88be 0x1644401435f8fea) (w 0x29dc3cf45bb918e 0x58c3b345cf9022 0x22e62c68758915f 0x227a45ec49b0f51)))))) (q (q (q (q (q (w 0x1b2441645cf8b9e 0x5e441848c19026 0x1892474c75d112e 0x1b24415490d81c6) (w 0x128c25285ce9293 0x1892251c495092e 0x22a2312c12901c2 0x25d6400896b8b2a)) (q (w 0x200c3f386c90fd1 0x27360718a4c934f 0x782163c1c1058d 0x70414d41e18382) (w 0xa660e082988537 0x288214ac1c10529 0x70450b49d18382 0x2e0e0800a942f))) (q (q (w 0x42007c1c1001d 0x70454140118382 0x28e60e08afe9443 0x2322425c1c11095) (w 0x7042f048c98382 0x6c60e081b08bc3 0x1e3c3f489071005 0x1d5c0b487408383)) (q (w 0x5e43be4a4d9202 0x2c37d4a8382d6 0x2a7e50785e08df7 0x1d1240cc8190ec9) (w 0x17b41b1467d8cfa 0xf6433f80a10602 0x16741e48abd07b6 0x574391467f8826)))) (q (q (q (w 0xd4a0adc15b02ca 0x17d447a43538a46 0x57c3c347238bfe 0x231a55ec7a9113a) (w 0x4a40484abf8bea 0x2b3e2fa87628123 0x2ba636485f51039 0x23544c9867f12b1)) (q (w 0x61438187011222 0x104c1e48b3704be 0x25662a889ee8cff 0x2b3c33f8ae91571) (w 0x1c8c25084a5092a 0x99432d467f957e 0x27be2fa88008e47 0x2bc4f74abf91d6))) (q (q (w 0x2bc50288ea93df 0x2ba63f4874b140b 0x28164018a050ec9 0x2654578c1730fe9) (w 0x5e444e4aff815e 0x17fc4804b138bea 0x9642e34b198cfe 0x2c6455c45c7843a)) (q (w 0x2c6e2e380009633 0x207247ec8fd0da1 0x126c5894b1d8d92 0x19fe55c867f1632) (w 0x1d8c0cc80a914f9 0x19fc04d85f51152 0x97c58e41998cfa 0x61451685f50ec6))))) (q (q (q (q (w 0x6641ed89110e06 0x66624a84130792 0x19fe008800f0df5 0x66437dc9ef159d) (w 0x1c0c55f8ace93df 0x6644f783db1222 0x666209859d0792 0x17724f7c0530685)) (q (w 0x17fc3e14a7d858e 0x2cc5414abf82f2 0x66258cc94f1627 0x19ec4724199957e) (w 0x66455c4abf8e16 0x29ee53d86628333 0x2c764758b0d0e91 0x16fc3fe859115fd))) (q (q (w 0x2c860b9873e963f 0x2c7c05780b30eae 0x97c3d289a6963f 0x61436485bf0ffa) (w 0x104c1ed89110e06 0x24443818b1d0792 0x1b242ff8b1f07b6 0x1254209859d0792)) (q (w 0x5cc3c44b1d8332 0x1eaa58fc7650152 0x16445024b2782d2 0x104c2ce83c9163a) (w 0x164458c4a058332 0x2cae0bc8810963b 0x1c0c2c8894f161a 0x17fc58e83db1222)))) (q (q (q (w 0x2814209859d0792 0x2c7624a81990d92 0x17fc596c179113d 0x2ba2502ca05163a) (w 0x104c2ce83c90b22 0x1dc2574c199140a 0x16443f480b312aa 0x1e425289b6963b)) (q (w 0x58c0a0872d0f26 0x662597c82102ee 0x9240e24b318b22 0x209448e806d024a) (w 0x8a41058b2e9667 0xbec1dc84e90ade 0x14ec0f981f11666 0x5dc39689550ee2))) (q (q (w 0x14fc52544e99056 0xbd418a84e1002a 0xc9403683550146 0x23dc26a882507de) (w 0x17041d3882f0456 0x123c26784d114c6 0x16741e483d3090e 0x1b9c3e588210826)) (q (w 0x12542ec85510942 0x1572115c58d105a 0x257c269852b077a 0x48408d8123039a) (w 0x17540f981f109d2 0x16b44aa87710456 0x1b8435e863d0f96 0x154432e86b90dea)))))))) (q (q (q (q (q (q (q (w 0x22942c6882d040e 0x2c3440285d90bba 0x1c0c0c284950b3a 0x2c741ed86b31222) (w 0x48641583c90826 0x184c020820b03fd 0x1d403c83f706c6 0x1cb404181470252)) (q (w 0x5dc597813f0282 0x128431e882b1042 0x48413e82a90ee2 0x17742a882af114a) (w 0x1a9432e88050bb2 0x1c0c59887e9161a 0x1af4359891111aa 0x16741e48b1d07b6))) (q (q (w 0x2ba441c84950826 0x1d650285ff0332 0x4863f380af0e91 0x9ec12681531615) (w 0x2c6a091ca1703c2 0x6aa0a3c4130792 0xe41fb403f807e 0xdd408b81998c26)) (q (w 0x16741e482670142 0x6644bc41ab8826 0xf2413380a101b2 0x1d2050c4130b3a) (w 0x13bc0d640758c02 0x1d5c05787f48333 0x1ab414c80c083ff 0x93407f80fb035e)))) (q (q (q (w 0xfda060c2d7121e 0x135427240fb863e 0x1cfc059874681ff 0x2bc3ac422b932a) (w 0x15442ef42d78fee 0x564457877c862b 0x45c1fe809c82b3 0x2b40d5409d815a)) (q (w 0xc7e26280748357 0x3063d480c10f0d 0x1ec21bac2670cb5 0x104c1e483e304be) (w 0x2b41fe861289a3 0x167446e811714aa 0x235412f80e90826 0x1c2c380867b0c66))) (q (q (w 0x25aa1fec25f030a 0x20dc131857f0c52 0x19ec20983c902e6 0x1c0c16789110e16) (w 0x192455e825f030a 0x22743c384d10732 0x11742fa881d0ec6 0x261a274c00300ea)) (q (w 0x1d8c05480df04be 0x1674274847d103a 0xc7c2c880750826 0x13be18183dc89d3) (w 0x1e9229fc6010e95 0x16443e1456f88fa 0x20ca37ac31f0c53 0x1bd42fa860102f2))))) (q (q (q (q (w 0x17d41af44e989d2 0x2a7c09146f5863e 0x1e9611c8191114a 0xa9c14c88a50d55) (w 0x99c27542998f4a 0x6444f38238854f 0x944126811d114a 0xa9c04d829889d7)) (q (w 0x164406086c9106e 0x261a060c3e70272 0xa9c13387a90fbe 0x1644364859d106e) (w 0x1ff406089330152 0x1772060caf30826 0x114c09242998492 0x2c40c647a580da))) (q (q (w 0x244416783dd09ca 0x21b451789eb0dd2 0xa6450b81e30f4a 0x68c0da88b309aa) (w 0x165420983c909d6 0x24b435640b192ea 0x2c405b80bd0236 0x24cc23d87cf0c9a)) (q (w 0x1da40858af302da 0x17d406081090b22 0x8ec24a80750dea 0xff433140b189d2) (w 0x1174239847906c6 0x306268839900ea 0x1674238809d0cb5 0xe6406f845d0826)))) (q (q (q (w 0x1c2c319867b09a2 0x97c0c2870111aa 0x5cc30087e8813b 0x1c2c31988dd0456) (w 0x2743fa825f030a 0x1d43f587470182 0x13143fa40c18162 0x253a08dc0b100ea)) (q (w 0x46c06084c30c02 0x6ac1ba40c18162 0xa9c05680a08237 0x117420983630cc6) (w 0x18044d340a180ea 0x2b624a80b10182 0x198c058c0d90225 0x30623c847308ba))) (q (q (w 0x24320c6c0f51269 0x7c30689cd025e 0x8740a3823307ba 0x16741e482590b8e) (w 0x186c33d87090826 0x18dc38189110e16 0x11742518648825f 0x23741e483dd0702)) (q (w 0x1c2c31987031222 0x994209859d11d6 0x12542e741ab908e 0xa6406c8b148533) (w 0x1c2c31988dd0356 0x1d5c0ff88eb04ca 0x1d4209859d063e 0x6ae2fa80ad044a)))))) (q (q (q (q (q (w 0x204436486011055 0xf7214cc31f092a 0x12a41c086d50002 0x1b2a000c45d0cc6) (w 0x41ae86cf025e 0xf2420985c708ba 0x2552000c7031222 0x42c3be800104c6)) (q (w 0x19ec10e82590212 0x1294353412f8e16 0x4ec48689010c1a 0x8c41ee882b003e) (w 0x2cc23d8ab7122a 0x1c2430d8911025e 0x171c10e870b0e06 0xc7c14c89f704b2))) (q (q (w 0x17d40d581090216 0x1d422e84130792 0x1a2c1ee412f815a 0x1c2c38186331222) (w 0x2bc47582650902 0x2b4209859d0792 0x12020d5c12f0986 0x5540d542638d16)) (q (w 0x206447587031222 0x2b4209859d0bea 0x5cc3a54155825e 0x13bc24041ab8e7e) (w 0x244446a833d0182 0x1c0c38083330c66 0x23ac13280d90e16 0x104c2ce83c9015e)))) (q (q (q (w 0x4bc26180ad00ea 0x18040d54299894a 0x55609781550532 0x1b2414cc1690f21) (w 0x1804199c4c30d4a 0x1d2a1aec12f092a 0xab21bac7490d92 0xdd2156c59d04ca)) (q (w 0x2cc1ae82ad0c02 0x2b424a841302aa 0x5e40b6877082ab 0xdd648f882e86bb) (w 0x18040aa835d025d 0x3ee07380fa87fb 0x257c23380ed0265 0xef41df855d14c6))) (q (q (w 0x130c48e882509a6 0x1832240c16302f2 0x33435f80a3002a 0x3ec3a6882f12be) (w 0x278c35988d50dce 0x163446084810676 0x1a9c2a882d505a6 0x201432e85d90bba)) (q (w 0xf2441b83330f96 0x11a424a84130b3a 0x42408584c308ba 0x11f405680b30272) (w 0x5e403a83fd08f6 0x3ee3008155025e 0x16f432981990c39 0x2d40528147000a))))) (q (q (q (q (w 0xaf415c838107ba 0x2394324824507ee 0x17d400084a501d2 0x130c03a845d0b3a) (w 0xf242e38259025e 0x19ec11d8003043a 0x235438189110e16 0x104c07d89f70e02)) (q (w 0x136c0c74001815a 0x181c2de86470c3a 0x4ec145890d0c26 0x8c41ee801f04fe) (w 0x4059847d122a 0x1c04384861b1222 0x874001870b0e06 0x8ec4fb82590b8e))) (q (q (w 0x16741e480ad01f6 0x603a845d0826 0x4052c5bf1459 0x227c1568b26815b) (w 0x20e42dd80af0e46 0x1d9405688590826 0x46c1bd40fb8002 0x23543858633092e)) (q (w 0x46e13381850e02 0x40568591118d 0x2b42ce8262825f 0x216408d870b0c66) (w 0x2bc1ee800100ea 0x61438189110792 0x1ea0a3c41304ce 0x4f416e81e70116)))) (q (q (q (w 0x18d41298131055e 0x22d430681b50c46 0x46411b84f10036 0x2adc143857f043e) (w 0x33406e80d3028e 0x2841cc839d07ee 0x2bc15383dd0702 0x1b9c08d812f1006)) (q (w 0x186c31e891111aa 0x1c0c38086850c66 0x3ec13381850e16 0x104c2ce83c90eca) (w 0x21643f2807508ba 0x127a045c001103e 0x20e459683e702c2 0x22e000808b0c02))) (q (q (w 0x2c7c050c6011071 0x614385863311ba 0x1d9404e825f113e 0x4056885900ea) (w 0x5e405040758116 0x418f889f00ea 0x33450d89168003 0x83c109812280eb)) (q (w 0x93a045c2cd05ca 0x28648b809d8596 0x2b606f825f0f65 0xe94069c3a70bb1) (w 0xea426040dd8672 0x187207dc5dd0bb6 0x1b8c30984db04de 0x46e1ee82330462))))))) (q (q (q (q (q (q (w 0x2c008800f0025 0x20440b988048247 0x51e0d58756825f 0xd7a0aac1730fd1) (w 0x24cc115419982e6 0x1ff444580a90332 0x17fc00081d10bea 0x5560aa87f48333)) (q (w 0x1d2440280d90531 0x1d2a10fc81103cf 0x87c0668a1b00ea 0x6662ff819900eb) (w 0x164455c829f0115 0x55433e812f07ce 0x1dbc2b787e682ab 0x6bc14a808a843f))) (q (q (w 0x11f441942639402 0x372137c2630ee2 0x6e450b83550096 0x1744e882a30fde) (w 0x1ca426684cb009e 0xbd40bd81110116 0x1c141ee89a71002 0x1fa4115876d0fea)) (q (w 0x55410f826f0e8e 0x1b1c36086331222 0x16741e483e7119a 0x66403a867d0826) (w 0x1ff203ac5ff0002 0x403a80ad0bea 0x5560bc862880eb 0xd6c02585230671)))) (q (q (q (w 0x66625b84cd06aa 0x13c410fc5611591 0x5542fa883284df 0xa662ad85da82ab) (w 0x253c2ff815500e9 0x1e7a03ac5ff00ea 0x1d20aac0d9121e 0x3340aa40758c02)) (q (w 0x99405687b31022 0x17fc03a80010eae 0xa7e1e3835482ab 0xd6a048c2210121) (w 0xa7c19c8523078e 0xbec2c688928443 0xf7417a822110c2 0x5d408f836f06d2))) (q (q (w 0x17d444e80fb1632 0x63407686f300d2 0x204448880f1059a 0x1ecc46682590d82) (w 0x16741e483e7019a 0x1f5c41582250826 0x22744e882e481f7 0x285c2fa81d50426)) (q (w 0x964408818d859a 0x3ec3eb882b0f66 0x1f5c0c6882a8443 0x3a448040fb81f6) (w 0x20ac11080fb1022 0x1d42ff81550c02 0x28444e840fb8002 0x288c3b181558116))))) (q (q (q (q (w 0x1d2c0d587491222 0x1ecc46682650d82 0x104c2ce83c907ce 0x286c3a4418d8cfa) (w 0x1dba0d5c2650e96 0x334050412f825e 0x51c09780a181b2 0x1c0c48885ff1446)) (q (w 0x63406681ab030a 0x1d407d83c90002 0xa8c04541478826 0x285c050874b0ec6) (w 0x51c06683e703ce 0x3ec33e8001031a 0x3a4526414780ea 0x2b412c874b0f66))) (q (q (w 0x1d42ff8001028e 0x2cc1ae41478c02 0x6160a380fb00ea 0x176416a82d30901) (w 0x5e441281990bba 0x278a08ec11d023e 0x47419d818d8b1a 0x11a448883dd05ea)) (q (w 0x33446681d10d82 0x104c2ce83c907ce 0x15742ec411d82f2 0xd5429183bd099a) (w 0x158427041ab86ae 0x20b20c1c4d50306 0x68c0c181e78b1a 0x1b844af8251105e)))) (q (q (q (w 0xf7435986b90dce 0x285c0ea81ab05ea 0x60e229806d02f2 0x3744e285230435) (w 0x1b43d287ad0306 0x104c1e483e707a6 0x60e0bc880502ee 0xfc418e895f105d)) (q (w 0x20940c686b311aa 0x201441b811d0306 0x104c2ce83c902f2 0x4761ae813915a2) (w 0x7c0f2811b11b5 0x245411883db07ba 0x1c04071861b1222 0x171c3d9870b0e06))) (q (q (w 0x47412c821d13ee 0x16741e481850bea 0x1d411280010826 0x51c084810b01f6) (w 0xb140f040758c02 0x1d42ff889e81c7 0x29605285ba81f7 0x1ecc06680d90139)) (q (w 0x2b440f80a504ca 0x20e403a80010eca 0x5e407d400180ea 0x180403a88390002) (w 0x1d60fc81ac8003 0x93204ec5230e25 0x97c46e40a5836a 0x62f58000815b)))))) (q (q (q (q (q (w 0xbda071c2c901c5 0xbec19e40fb85fa 0x1534427410b87ba 0x2cc0ac411b923e) (w 0x940d081c6823b 0x5660f2818e828f 0x120a0c1c6011061 0x61600087fb0bea)) (q (w 0x20c20d6c2ad0f45 0x21ec380422182d6 0x225a14fc21d13ee 0x2bc3ae860302da) (w 0x40c280b30f06 0x2cc3ae87830442 0x8860008185015e 0x288c23e828f0e2d))) (q (q (w 0x23a428181ac854f 0x18042f588bf112e 0x167414f88170442 0x420981850792) (w 0x2c4428240018bfe 0x2a43b041858a42 0x114437c41ad8f0a 0x7140f788a48443)) (q (w 0x2a43b241ef849a 0x1c3c50b429f8f12 0xa5650f82948597 0x18e217bc3810c91) (w 0xc7e23d830100f2 0x6460c881970595 0x2dc387892d10a5 0x13544f640b7817a)))) (q (q (q (w 0xf74110899a817b 0x1b0423989110fea 0xf242d38af713be 0x1fe406689230b0e) (w 0x177446f824f092a 0x26d446e42cb859a 0x2692199c3c907ba 0x264a1afc761035a)) (q (w 0xcf21cec3c911fa 0x19e448886310d6a 0x148c45843a58cee 0xff62b1833e878f) (w 0xaa22ec1a30391 0x2c0c363402b837e 0x155c0d284f28903 0xee40bb87288907))) (q (q (w 0x1fe439884d503b2 0x7664cd87f70fde 0x7b40c280070341 0x11760c3845c893f) (w 0x127e0e4849f0395 0x49a251c9f307b1 0x2832093c3dd0032 0x2a4c08b44a9806e)) (q (w 0x130634e8342822f 0x12fe2df8001097d 0x12fc268c1791069 0x1d8444d88f10002) (w 0x192a274c58b0002 0x16fc2f288c504c6 0x13ae000810907ce 0x23ca277c5f11069))))) (q (q (q (w 0x162c000881b09d6 0xa5411c44e989d2 0x20d446280b70322 0x2de47885fd0bce) (w 0x98c0c8c5ef1189 0x206c05b8605106a 0x13a42c5800107ce 0x98e2e58aa4816f)) (q (w 0x2c141808335136d 0x8ec00184d50906 0x1a5c111860a866b 0x229c29e8283066a) (w 0x1b8438d859507c6 0x128431e88d50dce 0x1acc35c86bb094a 0x17402880570d7a))) (q (w 0x10544d189df1372 0x3a43b081ad0e72 0x23fc0bc817b08fa 0x12fc41a81730f0a) (w 0x8ec00185ab0792 0x23cc000889b016e 0xb78002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1491011),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(16,792726454290980997),(18,1044931881915957381),(21,569507430690105025280703774853),(23,574473094970082794893888102536),(31,7261830582517546880698291272990743),(34,127558852092039),(35,7261394823392441142168785078640663),(38,1035941177416278183),(47,21763099804354644795244548),(48,7084310912915574169664),(49,8560113501852780404871),(51,7969916788280344584325),(56,900812294652559497),(57,954862087519273109),(58,1324114369768120326),(68,4219251282054889266484086431613062),(69,77076917076194252033433752),(70,972895730502393991),(72,1072080858955935917306779172883),(74,102265185853589),(78,1040442028130230441),(80,55313005218724215127220247),(81,124824616379946375282081811),(82,127006345191593),(86,84629271876949780457529364),(88,84628054391824971097907220),(91,614072969614363113975498596437),(94,2190757759856118258619976816033800),(96,209532385447093093632368467833514620484220034870353940),(97,8117540287063193264261),(99,1612358492500041798),(101,126034354072504369630814285),(105,140202632405191),(110,1148544363179597958),(113,106115691372716),(121,123709487833241),(125,2150158272886700121074969509773318),(127,13134550211474074664996),(133,2096708343687157063366080853138790086770976883091525779476),(134,125359158239381),(139,2109588500407897874221804132941832),(141,9371986446864738533545),(142,5645136078852151558165),(144,6715425574331791884309),(145,981897982155915292),(147,14623232161493105241865710145923874821),(151,819707913034973212),(161,567647482688692371098211988829132670017573),(163,70126110063690805182537894),(170,77078356016810342332309656),(171,126035018231857714196570165),(172,1315106070867517444),(173,87415469604880),(191,10330793722808568586260),(192,1040449724912705686),(193,12885893227),(194,75264155630653002701127814),(198,6896645723354821273380429553467412),(199,1315106069726666756),(200,139654620708961),(204,42373706459991562486304825594690592904),(205,99517413433477),(206,8707908163811694452869),(213,5172571587238265121358350394925192),(214,9150287705672744869909),(216,1040433780048076967),(219,9298185882248535416899),(220,1148544911525994671),(221,8560329690579020873862),(224,8191165085933495549982),(232,36573474445607390108893204),(233,307041168638452088749129302044),(236,2564896072738247866231434998803203562916192308),(238,841827035254919523731119710245),(239,695755551375809803273168797718),(240,12483674284),(243,139101106634816),(244,13134550210374361653293),(247,77075994693944123780792456),(254,13208400238163494821961),(255,8264952076524132671509),(268,107598235323379625314820132),(269,5172588911144595985586886911590536),(271,1603342497152278564),(272,136904298799273),(275,136902687924377),(277,810733705034899477),(278,549710364806472507283817545862),(279,69521425955105635424600198),(287,11437260579666835849238),(288,29319587378422851043532808),(291,6715326459403781218327),(293,968378385771577497),(301,1148541614803345562),(302,8560329682331811217544),(305,126035128849273412012187716),(311,7261984087082418267854029911015460),(314,1139540462862327995),(321,14020088505352482938909),(324,36573991003988746660413476),(329,93091014645394101443600404),(330,869298644213735593),(332,140203236245679),(333,139100905914525),(334,972885831676248197),(335,9371648634557662142485),(339,309521886043736398337828888605),(341,864795044384989340),(342,299612924825390806163731456020),(353,311992928795602618697247981598),(355,140200686117036),(357,347129390395684232206234350097415738392596),(359,3416421),(363,8412526029114077519893),(364,11437841561061196996633),(371,136904701575369),(375,140203706294487),(376,108311694327940),(377,109411205955716),(379,2515281263158786803703399991230492),(380,13134550210373355151433),(383,812120101569158100485777981445),(386,11953940561512800755716),(392,1026937276964864197),(393,1026932878649892996),(394,140202632265839),(399,250089580634926464646554746897),(401,108202698242201285713911815),(403,12027664488512367419398),(404,12027736546106405347334),(409,217903744187056314662097461268),(411,1035941177416278150),(412,1035945575865442438),(414,255945842735248664961923183034647183938624240677470228),(420,8707894637619850805385),(425,69823436013043914066395305),(430,123705326305308),(431,41209232301600604832545470148979916822),(432,9298122900031526633561),(433,15053020595190753755202),(435,112709740839044),(437,8458014895210186520411667782082585),(438,113809252466820),(440,2454463747326441790823180771172377),(441,120406322233476),(442,69218308948382454345678912),(443,31133566489239492302766102),(445,123314344747336099095494722),(446,69125028087449841710086479250392236105),(447,9298127393180827484190),(451,126941195970631135958433804),(462,255046176864330880180107681814),(463,129661352860747545828704270),(466,3467926509262997984477803574276673743448358932),(470,11363464596172743024660),(480,102763306749625409193877529),(483,9150634509785375899750),(497,103366404595866019574505497),(505,12617996333166656798742),(508,10367493556174091501590),(509,138552693751892),(510,812122217484562397106763513924),(550,990909029500002437),(551,1121515609998917656),(556,3247009799778605383700),(557,9187523506980571906200),(558,1044928031409627173),(560,12544213862120780636180),(561,1013430876867518665),(562,139104127385772),(576,103668635911126749116792840),(577,108203214755541699262865455),(591,41376927459830768549340353820429172872),(593,2190757759251544686370865824809028),(596,30830043577577798159638532),(608,128452205653182433972502536),(616,1117016412914647104),(620,1393962652311383053320290390642009411860971540),(627,10330568541177865740313),(631,136352327786616),(636,1376313),(637,8486502191785355886792),(638,2924887),(639,1319612968828518444),(641,140202833535135),(664,1603340298196131908),(667,138554371768492),(668,32040297616812779986280454),(671,105563317805080),(679,130307430383788),(681,136904768757975),(686,131407076245678),(687,139654017433777),(705,1139534415481462938),(720,1139540463197888669),(731,122060287959175),(736,140203236532431),(737,1022571721747150195846537592854),(752,1148548761762848940),(758,556758779173054506858215528194726961496068),(771,1751936540138848260),(772,136904768757913),(774,1787965337157812228),(775,933434598162037657476048125972),(776,1823994134176776196),(777,1842008532686258180),(778,9924825742699498405954),(779,767558489734897463723427094553),(780,3514653),(781,3547445),(782,15237560108916392214578),(783,232759326963799319106684133396),(784,13134568226422340083780),(786,1062178850868924119162109984787),(787,1751958533056086060),(792,3514649),(793,3547417),(796,227806659927749087301724176396),(797,139104864895060),(798,3547421),(799,3383583),(801,12581224458702992113720),(802,3547423),(805,138555109671032),(807,3350821),(808,3186983),(811,124825649438156246720233486),(812,126941269622481847775969294),(815,1819512527466643500),(816,1842030525603495980),(818,8301899624911523545118),(819,14942340130748496445506),(821,2531609),(822,227799103071384261606796066828),(825,419245489656327940694835022079388746301444),(826,3383607),(829,3547447),(831,981897982156111924),(832,92368775725188),(835,2150187984958800258232302042628102),(836,247610980104290664207699984388),(838,1022566885453503851782761398297),(841,3318087),(842,900800198816596040),(846,3481929),(847,3514697),(849,586853704731496090487578239174),(851,14610298737421724516418),(852,954843394345042004),(853,104465886994601),(854,1134987379439861884),(855,1143994578694602878),(856,981902380337037398),(858,3514711),(859,3449173),(861,3514709),(866,2454463747326441678224943078383636),(868,140202632290487),(870,123708011511836),(872,103366958002694580072947734),(873,819735405523927094),(876,684627416702812184),(879,103669742715787666243502102),(880,3481957),(881,93091014604860055328292869),(883,3383655),(885,3449191),(886,3481959),(891,127558852329543),(892,136903694819497),(893,9297969744653545283605),(894,657604719426961424),(895,1134992872366907445),(898,102763306898245296610058260),(899,139101979844796),(902,1117012568181407864),(903,9150409303414520447096),(904,2109620692288900960889202582781972),(905,1044962120432017577),(906,2393557092557860909344880322592788),(908,2535558722513623052041774440882196),(911,963886881912594521),(914,106113408417808),(919,255043456596755788029891911700),(929,136354877857879),(934,886400735498763035597402202185),(935,9408839382274747580574),(943,127558852591655),(954,65969876167093161339265914265216925700),(965,8560104498502420471974),(970,113945612209534162084184086),(971,711649014467035166),(978,8301940149613401129108),(982,954862087519248519),(983,13134550210374361784388),(986,139654890193016),(987,123708011511838),(988,139650191532151),(989,138555109081185),(990,117659958976631),(991,136353804632183),(992,136354475253856),(993,138553498476640),(994,1148541614467629206),(999,122407650373614628820762655),(1014,9371972920119111884869),(1027,981901280825409620),(1028,1026919679208005684),(1041,1144039658134380649),(1054,1026920778719633462),(1056,8412616104406569263134),(1058,125357748330601),(1060,139654889152577),(1061,106115355779241),(1062,9334917239159027605525),(1063,1071983720276615337),(1065,1116972980930379896),(1067,1135032458745421929),(1069,12618117933655130808342),(1076,106115154411670),(1085,1860051524471373874),(1100,140203705950380),(1106,140200551833772),(1116,139098422280216),(1118,9297870650066969813079),(1120,9408866420359413891126),(1124,1013429776953188487),(1125,1035927977974374454),(1126,103367511432038939215175702),(1127,12618009843414641926169),(1128,11363577188362450542617),(1129,1148536666665377990),(1130,3383639),(1131,2393542229418227824044283816755220),(1132,292180448775607012665684336662),(1133,30225580658762184805892100),(1135,1148544911525994665),(1136,12617996333166656643094),(1137,93696104730989123407880214),(1138,93694961032856553415680031),(1139,31133234447846165530722324),(1141,113643491687322916674248729),(1142,1013428127551529110),(1143,93089501971846011145134105),(1145,12147720312),(1146,1134975282261262366),(1147,108203214782563847118823494),(1148,977347096280104984),(1149,136901278269492),(1151,1116958684728524830),(1153,12654862798066708676628),(1154,1008925071840641096),(1155,140202632290463),(1156,255046176938117856474140295190),(1157,2548021),(1160,3416405),(1161,12581116359116990382160),(1162,11363739315200122454036),(1164,8523409192380991725769),(1165,1121520016703086742),(1167,1040457421293019305),(1168,8117540287063462060180),(1169,16711122996),(1170,16979525716),(1171,16979230772),(1172,262470492037476332793191841836),(1173,16979525684),(1175,109959216431156),(1176,3088693),(1179,8560262140434176327816),(1180,3416373),(1181,10367340416192292995092),(1182,2793781),(1183,1785062519713513823478733091405844),(1184,2924885),(1185,2109620692289638961272484285153300),(1186,1026904286045216792),(1187,855784546259771542),(1188,9408848405966474707008),(1189,846786653540582525608260788249),(1190,9297843613625530097688),(1192,954847240085209152),(1193,963854439339966528),(1194,86321931223104),(1195,139102986403949),(1196,108207679151342560238952546),(1197,139654620708929),(1198,12544182333623511703572),(1199,127005875314838),(1200,5172586437984932613404623578988680),(1201,36572293687334791498874900),(1202,123158188236896),(1203,9298113886230101631065),(1204,7822320290747717984280),(1206,11363568181163262910484),(1207,262468981064678267941168398340),(1208,102763306745121808962527257),(1209,140200014766233),(1211,103064763441275221303656456),(1213,93696104730989123407880230),(1214,136904768675993),(1215,102762273731957281459183645),(1216,138548666441752),(1217,136899399000088),(1218,8412616123095850721344),(1219,299617156656059772973040713748),(1220,1026920778988101686),(1221,102763306790159455443656724),(1222,12654862765077332918280),(1223,2150128559605231334346751075393563),(1224,7896161325634938413108),(1226,810733700538114069),(1227,11474145060614866092052),(1228,1026930674592751688),(1229,8412616116498780954676),(1230,8412616117598292582454),(1231,11363577185613537116185),(1232,99135643847065983477424198),(1233,102763306749625409193877524),(1234,227807566732857310911354028052),(1236,7379400237759766667285),(1237,864791196093325337),(1238,93090424309049696622772249),(1239,38386641782557657631285273),(1240,2695449),(1241,756683907134595081),(1243,3166850113202627131669033295454382120826470417),(1244,227807566732857293868722454536),(1245,2810165),(1246,1785067471473744751977227037753366),(1247,138553498271809),(1248,140203706032311),(1249,389300641935232441916208542080267184160785),(1250,1040437078246555702),(1251,56494340006368608151984496294695583748),(1252,217903139613466028059832533000),(1253,138552692973652),(1255,7379409246058533036055),(1256,139101174472878),(1257,16711483516),(1258,1013430327178879174),(1259,972895730301067411),(1260,140202833797310),(1261,1148541614467588279),(1262,123709488152726),(1263,292182262422707962826025254932),(1264,140202833592479),(1265,6896583826352857004366684597256212),(1266,12138353931013465473032),(1268,5111724360241326109880550195560604),(1269,13208332683068834390054),(1270,2190757759251544668348219971371016),(1271,812120101089506725772310749191),(1272,309517654471344368206515503124),(1274,14647012062339038109700),(1275,13872496536165005320245),(1276,93090424327065744601137181),(1277,127558851551271),(1278,28317776302989068642133190450579977017154502541316),(1279,13909268418326325411862),(1280,140200686051494),(1281,1013431976379195542),(1283,9150287690829337960533),(1284,139654620749944),(1285,99135754527523827859202056),(1286,30830043577577798159613956),(1287,16040517807),(1288,17114259631),(1289,108203214782563847118823462),(1290,1148541614534877334),(1291,140200014872726),(1292,1026937271394050132),(1293,140200686051478),(1294,9150485846462082768921),(1296,8043748802220925706372),(1297,102763306749625409194074141),(1298,846786653983331405525146026057),(1299,1148546013588078791),(1300,7969930299079092404295),(1301,17114579007),(1302,17047715961),(1303,9298185943824139460677),(1304,7379517371482253041727),(1305,262463237744553761983627837444),(1306,215420307399721715249061290004),(1307,26296534923593984560586772),(1308,140202632208556),(1309,140202162528415),(1310,9150539889658148102169),(1311,102762421323924269040902169),(1312,227807566732794260516570841108),(1313,227807566732794260516570824712),(1314,17047486529),(1315,1032468592268291441402105470996),(1316,1008926177124515936),(1317,262470492037476332790507159556),(1318,106109314777112),(1319,106115154305174),(1320,140200484135007),(1321,1032478869355391905498124402725),(1322,84628054382817771843166227),(1323,9408956476415150063646),(1324,77078171589914098054824056),(1325,1866199586674829221239357094174740),(1326,7646760601025529179849719768604697),(1327,1148536666665377993),(1328,7261716721353962852079568195223653),(1329,981897982156210240),(1330,1144034165945630846),(1331,999917878961954963),(1332,954873083440341017),(1333,767558489956262898957153460249),(1334,1117009261793714201),(1335,13134644787616139747396),(1336,118209782292615),(1337,1040453574210543817),(1338,999917329072070806),(1339,140202632208543),(1340,7822122094977765023765),(1341,267898914757487425874477988433085196714621089008336926),(1342,140202632290476),(1343,13909241379132213985288),(1344,299617156656059772973040713736),(1345,106113140523036),(1346,13134568226422474448964),(1347,107598235323386772811522116),(1348,9408974489713611079710),(1349,108312969494662),(1350,1040449725718405270),(1351,954848886466486293),(1352,8191322747112812363911),(1354,7708197100478522779962659396091940),(1355,1040453574143418569),(1356,2941239),(1357,108202919607636520111366182),(1358,15827558630567299940360),(1360,9297978721614351212598),(1361,9297978736453596946455),(1362,15385071003414905503812),(1363,574473094970082794893887996036),(1364,103367511432038389324652566),(1365,138551350796352),(1366,16913006689),(1367,131407076245695),(1368,140203169398990),(1369,65289669010057028514799751),(1370,2393557092557860909344880725270548),(1371,93090424349583742737989661),(1372,16913006713),(1373,1148538315999994054),(1375,113944468511401592092008479),(1376,1076486768202145926),(1377,17047691432),(1378,7221379650771543236786418746949652),(1379,102762421346446116274118676),(1380,1603340847884836900),(1381,16912810105),(1382,8302034753247350743241),(1383,138548666638360),(1385,16979918968),(1386,12886278269),(1387,14020088505352483135548),(1388,2535568626940742380259387772215316),(1389,812120101569158107083049582600),(1390,999917878961954969),(1391,125355600846953),(1392,16644374625),(1393,66498890031625530464845957),(1394,16711483489),(1395,631424683637677689901174554777),(1397,11437373172956055117849),(1398,1035932380182200488),(1399,126455112474729),(1400,869293694665883700),(1402,15033761917),(1403,103366958029716727928627222),(1404,131407076384942),(1405,19608344260406572436277187413438677014),(1406,314465183129844807774209490964),(1407,7121253913167076204565),(1408,99135754527523827859267601),(1410,2190757759251544668354817846444052),(1411,1044931881915940873),(1412,3088695),(1415,1008926177124515961),(1417,7121132315977137430549),(1418,84628054252211733247762454),(1419,84628054292745229137264660),(1424,1013416029231218712),(1425,12580949705037439189012),(1426,140202833617055),(1428,119687567270473414545522717),(1429,869294793909076022),(1430,1144020418492874848),(1434,1148548761964372158),(1443,118761685901462),(1444,767558489956258394258014412822),(1445,93696104730988573517668377),(1448,1148544913069760719),(1456,93696437024583479422345241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e25684b70e19 0x405b85f911e5 0x98e13186c0816f 0x227205bc58b016d) (w 0xbec25143358bca 0x12fe02e89c88947 0x231a274c5f910d9 0x14840ec44eb8bf2)) (q (w 0x104400087ff0c12 0x265416541d98fde 0x8843f7841102e6 0x1ca2165c0010ffe) (w 0x5cc0bd876d097e 0x1d1c16587e701be 0x17ec29e87e903b2 0x1fdc4cd87ef0822))) (q (q (w 0x200c1e485870442 0x76600087ff0bca 0x764165c5f90fe9 0x1b420ecc0b71002) (w 0x98e26a839d04c6 0x2dc3ff858503b1 0x24440a140b78002 0xf2436883770d82)) (q (w 0x50e26a82fb0822 0x1e1a0ecc0550229 0xcf21bbc0b302da 0x19c446a86310d76) (w 0x12fe468833d8cd2 0x12fa0c2c1b50309 0x27ac45844bf81be 0x21922a6c1a3036a)))) (q (q (q (w 0x3022b1c5210a52 0x147412e40c18732 0x91422e899e8adf 0x229c1d2833d0a3a) (w 0x87412b80af10a2 0x16ee29e8b0488bb 0x49a2dec4db07b9 0x189c323818f003e)) (q (w 0xb0e0fc82c2824f 0x13822e3c5e91185 0xbec0a1839d0b8a 0x1b4436082cf09aa) (w 0x432541438792 0xe740bc8760873b 0x17e444d45c58002 0x446185c50b97))) (q (q (w 0x173e0bc889a8b8b 0x17a623e805d1371 0x180e24a86c91035 0x230c59280011411) (w 0x2692305c001073a 0x188e06c80af0792 0x8d4291818704b9 0x12944ef88e10e86)) (q (w 0x206c03c812d06c6 0x50409f886b0c26 0x174028805704ae 0x18f404888d5009e) (w 0x1acc4dc89a50c36 0x288c23e828f0d7a 0x5cc0bd87850e72 0xf2430587a701b2))))) (q (q (q (q (w 0xe7400088c310a2 0x172c05b85c5015e 0xe722e2c0011186 0x103c3b0889b02f2) (w 0xe7600085c5082a 0xf8c55480c107b5 0x19c446a86310d76 0x179441c40c18cd2)) (q (w 0x14842da45c58bf6 0x1354552837c8b97 0x16d4290882f0b4e 0x20b44c284550a7a) (w 0x17142fd874b104a 0xe741e482210b0e 0x169c2d588148c17 0x47608e8b048c4f))) (q (q (w 0x1b9c1be80c7118d 0xddc1ee86b31222 0xc742d38a2f0792 0x22cc26a822110da) (w 0x16d429288a90a42 0x2dc305876308aa 0x11424f4377873a 0x11629081b5030a)) (q (w 0x14f458284d5105e 0x8842fd882d130a 0x8941e483e70b0e 0x2dc1bb80af073a) (w 0x19d416c89e086fb 0x127e05784be85b3 0x235412289fb07c5 0x16ac1e480c0897f)))) (q (q (q (w 0x18ac27340c181be 0x18b2305c5c90c3a 0x1724273833314a6 0x1dc40af87930c46) (w 0x304468899f051e 0xc05783c90bca 0x17ec402821d0b56 0xdf41bb82251356)) (q (w 0x7e40934333816e 0xa344cf8aeb048a 0x127c19e83a50502 0x16ac10e80df0666) (w 0xc4d585fb100a 0x2bc11283c906fa 0x112093c0b706ee 0xff458240458b0e))) (q (q (w 0x169c26a831d0e9a 0x1b9c34e80451166 0x21b41ee86b30d72 0x161c11088a9145e) (w 0x1ea2199c3c907ce 0x234451b866905b2 0xad446c42d9815e 0xb640af86fe86fb)) (q (w 0xdf43d485f1118e 0xccc40e85ab01be 0xddc0578127106e 0x49e1ce80b7044a) (w 0x17ec0938aab1055 0xdde14682c285b3 0x20dc09386051139 0x5e43ad412785b2)))))) (q (q (q (q (q (w 0x1c6439f42d9912a 0x8940bc81730456 0x1c621fec2fb09aa 0x1d5c541849f8166) (w 0xff626a82fb07fa 0x1d422e4c4950d91 0x18de430862982f2 0xb62324c8f90df2)) (q (w 0x192419d83fd008a 0xff6112800107ce 0x1cfc23e828f09b1 0x1c6226cc2250456) (w 0x8ac39f84d90aee 0x18243a4821d02e6 0x148417d82250792 0x192616d895489b3))) (q (q (w 0x2b6232dc9f10e31 0x14f4324877d0166 0xbec1fe84d90eae 0x2044304874889b3) (w 0xb6429084d90b56 0x158c2da42d987fa 0xb6600082d911f2 0x2c1426cc1730455)) (q (w 0xbec26a83c90a7a 0x197623e873e8c93 0xb6411281790c91 0x14f417d811c8c93) (w 0x19243ab881101d2 0x169c1fe83c90286 0x21ba08ec2d909aa 0x5e409341438bca)))) (q (q (q (w 0x23e437c88610ea2 0x49c05b8001023a 0x2be208ec5f9073a 0x280436489c1035e) (w 0x176c57c85dc85b3 0x19263af824487fb 0xf2417d84d50b75 0x179445a45bb815e)) (q (w 0x89402282d90cc7 0x18cc273467d87ce 0x15dc15346858d7a 0x1a144c4812f09c2) (w 0xf7435c86e109ae 0x4be05b80af0792 0xcec17d85bb0cfa 0x4741ce812705b6))) (q (q (w 0xd340e545bb816e 0x21ba33ec1b50e26 0xf9c02285e505b2 0x288c3bb468b844a) (w 0x1a2c405868502e6 0x49c05b83c910c2 0x16ee2dd811d073a 0x227c345c8df05b1)) (q (w 0x136c3054697866a 0x4bc468899f07b6 0x95c19a80c10d0a 0x1a5c40885ab043a) (w 0xf242dd8221108e 0x2bc1ce812705b6 0x3062fc80b7023a 0x161c44981790eb1))))) (q (q (q (q (w 0x224c3048758823b 0x136e29285b4825f 0x3041ce811d024d 0x884431411d8bf2) (w 0x1b422ddc5871126 0x204c02288a10142 0x288c359868511aa 0xf9c44981730efe)) (q (w 0xcec16d82250792 0x2dc2f285bb0b0e 0x474060839d024e 0x22ac34588128b77) (w 0xf6c2f386850b0e 0x47405785bb08e6 0x49c05b83c90182 0x17bc44e40c1873a))) (q (q (w 0x49c3b18179023b 0x139c40e45bb8182 0x89435e86330666 0x161c517460b815e) (w 0x88430583dd0d0b 0x2bc060839d0792 0x1c522ddc0b70b76 0x182e05780df04ae)) (q (w 0x16ee06085bb0239 0xedc0b088bd098d 0x1b5c23a822710da 0x5ac3c3897f1222) (w 0x1a5e1e48179113a 0x1a9606f82571629 0x1af43198333103a 0x5cc517878707ba)))) (q (q (q (w 0x2bc11283c90442 0x49c2c386970ec6 0xcce05b80c1073a 0x1ea235fc68b118d) (w 0x125424d85dd05a2 0x20742d5860b0d97 0x1d8c199889d0d7e 0x3042dd88c70d2e)) (q (w 0x3061ce80b7024e 0x49e19283211495 0xe7437c85fb1049 0xcce0608411081a) (w 0xcca2ddc1a91465 0x10341ce86f90c6e 0x30420a8411081e 0xd8411387628667))) (q (q (w 0xe7406084150666 0x712060c3e707a6 0x8440f04333842a 0x25c09941e1842a) (w 0x1c342ae825b12be 0x23e426983bd077e 0xf6c17d846910d6 0xb542ec897307ba)) (q (w 0x226c0b685dd05a6 0x15fc11a42118ec2 0x58c3d3425b9286 0x182e0b68784873b) (w 0x1d8405b86378166 0x1c3234bc0011136 0x184a35fc487091e 0xbec505805300b2))))))) (q (q (q (q (q (q (w 0x69c1e381c880a7 0x52c4c786570346 0x61c0c586130102 0xc5c0d5405990a2) (w 0x96c2ba82f507ee 0x23e40368059046a 0xc7c1b1805310d6 0x78c0bb8739041a)) (q (w 0x191430d88d50d3a 0xabc16a88a5050e 0x128425280a30aa2 0x1e1435e86b30d72) (w 0x8443d385d90bba 0x17c4462850302da 0x1d8442880b70792 0x1a5c000889b092a))) (q (q (w 0xa1c51b839c80a7 0x14c40d816d0f0a 0x226c3b080b70d2e 0x13443b040538002) (w 0x206000863680b3 0x62c1ee893d04b5 0x3841b186130606 0xc7c25084a501ce)) (q (w 0x1e1439c87a7050e 0xf240b6817702c6 0x14c040800110a2 0x1d8405b889b00b2) (w 0xc944de40538002 0x58441a40598352 0x126c3d386050ec2 0x256a029c00100a6)))) (q (q (q (w 0x244410840818002 0x1ce418f89c30c82 0x229414381e302ee 0x5b42ee8785055e) (w 0x1e9c42880b70792 0x14c34b80810a06 0x52e000889b0ec2 0x257c0f780690e1d)) (q (w 0x2c140c3853b0baa 0x15342b887431286 0x1acc46a86e7119a 0x41e482fb07ba) (w 0x1d0c291825c834f 0x235412d88cd030e 0xf7435e86b30c36 0x1eb419c42118792))) (q (q (w 0xd6c1aa87a50a46 0xa1c10882f50332 0x1b41df816d0f0a 0x123c0d3886b11f2) (w 0x52c25b84ad0e1a 0x2dc11283e707a6 0x226c34b80810182 0x52e000876100a6)) (q (w 0x1b1c30d8ab70c15 0x1efc10e8255119a 0x2dc1f3814b1036 0x444d80530ec2) (w 0x444d876109a2 0x4b4237813e8297 0x1d0c45883f1024e 0x96c0c58251036a))))) (q (q (q (q (w 0x1acc30d863d11aa 0x2dc1e483dd0d7a 0x3720ccc00110a2 0x1e940d587ad12c2) (w 0xbec43588f900da 0x1ce418f819905ea 0x5b43c2828702ee 0x285c3d381d501c2)) (q (w 0xf241f383d30a06 0x14c3b080b7044a 0x52c06680011136 0x20604082db0d2e) (w 0x20440d80e90739 0x52c000889b0ec2 0x43b0889b09a2 0x1b5c1dd84c68103))) (q (q (w 0x11d439c80e19222 0x5ac3c2817512fe 0x181441a80010792 0x1d8405b80530102) (w 0x58c3b040538002 0x163445340819136 0x406080530297 0x226c281895a80a7)) (q (w 0x129417b41998002 0xc5c04e41a78942 0x69c55a83f30e86 0x23541ee82fb10d6) (w 0x2694316862b1222 0x6643d380d90226 0x3042df83c90272 0x14c13080af10a2)))) (q (q (q (w 0x22c20d3c001016e 0xfdc18b8127013a 0x2adc43583030aea 0xdac52388d50146) (w 0x18ac23d846f1272 0x36458a835f0c5a 0x1e1414381990f4e 0x442883c9034e)) (q (w 0x14c13080af0212 0x440d8605016e 0x27606080010296 0x125424c8a771189) (w 0x69e0af889a8333 0x84613080af0c3d 0x98455b866b09cd 0x69c3d3425b843a))) (q (q (w 0x1e1406f85ab06fa 0xa1446841a784b6 0xac415989390cc2 0x23644d2862d06f6) (w 0x8440d38b17092e 0x98404e85ab01be 0x2bc00088510792 0x231204ec0b700a6)) (q (w 0x84624a84a70d92 0x8d42bf854109c5 0xb0409d865f0312 0x2140a8814d0576) (w 0x15c309861106c6 0x244167811100a2 0x1b0431986450c36 0x2aa423d846f0d8e)))))) (q (q (q (q (q (w 0x21441e485a315fa 0x5cc3c280b7015e 0x14c06c817b0e72 0x20d40b487a70422) (w 0x231209dc001013a 0x4241f3813b02aa 0x404e883500a6 0x174344413b8182)) (q (w 0x4441ee805100ae 0x1b0431980911222 0x2bf4554847b0d8e 0x36405783c90b46) (w 0x30409d814a8123 0xa2c468413b8002 0x5560b4889a829b 0x197a12dc1731135))) (q (q (w 0xae415e8939029a 0x11ec46c862d0f9e 0x188c12d8785162a 0x37c42881550f4e) (w 0x7940e9414d84ae 0x187a12dc26902ab 0x206c3df8257029a 0x2bc1f3889b0276)) (q (w 0x27441a80b700a6 0x6643d3413b8002 0x11d407041998936 0x57439c878512fe) (w 0xa160cc83c902ca 0xf9c152808b0321 0x6e44e842b18212 0x277c46287430116)))) (q (q (q (w 0xac43c2847515fa 0x66414287a701b2 0x66608483e7015e 0x12643d389071189) (w 0x187c0dcc4950936 0x4ec0cc881b04ae 0x14c057809d106a 0x14e06080b70002)) (q (w 0x30602985850181 0x4ee3ad822710c9 0xfd2142c5871125 0x3ac02c42b18dbe) (w 0x176c1d485dc80b3 0xace24088cc81d7 0x1c5207dc2e901f5 0xaee2d180d9094e))) (q (q (w 0xf72160c2050ab9 0xce6488899f09ba 0x233436386c10c36 0xd7e05783c901be) (w 0xdee40884511015 0x161400080530fc1 0x1ce424d80e086fb 0x5d43d3897f08ea)) (q (w 0xf240b581610f0a 0x1d842e785850ec2 0x145c0a540e18b0a 0x229a1e3c585073b) (w 0x12428243f18a2e 0x386070892a88f7 0x932240c20f05c9 0x145445c44e781c6))))) (q (q (q (q (w 0x2b7a2a6c0e106fa 0x163441e45cf8b1a 0x18de42581ca8c47 0x224a320c58d1089) (w 0x5e42ff86578a2a 0x3841be854d0b1a 0xdf62c6880881c3 0x14542a6c58d1145)) (q (w 0x3842c288b70002 0x806100855c81c3 0x19860a08079136d 0x168c45b84990299) (w 0xacc027845c8d13 0x37c12b868906be 0x168c45b8053015e 0x934162863688bb))) (q (q (w 0x1b1c3198111009e 0x23fc06c84a7119a 0x117440d8199036a 0x38405785850b46) (w 0x6e40a645a38a46 0x206c3df835f029b 0x23142c6808b114e 0xf9c3f080530b46)) (q (w 0x21ac45b80e10212 0x23fa0dcc5851162 0x168e30f8499094e 0xa620dcc1b91255) (w 0xa664e882a3058e 0x6c422e84e71035 0x1ffc14c88c50fc2 0x6e415182970542)))) (q (q (q (w 0x6c62c288b101c2 0x52a0dccab511fd 0x139e2d3835f86be 0x139c40d81990371) (w 0x161445b80530b4e 0x1e9a0dcc0e1015e 0x129c44d84e782d2 0x6e62c281b90932)) (q (w 0x18de2c287e11256 0x1e1439c85090121 0x23fc0b9817b094e 0x95c40d81991136) (w 0x22dc029885101c2 0x1f8431b892b0b0a 0x5341af44a78b0a 0x24ac0a6c8b700a6))) (q (q (w 0x129c462808b1036 0x38408483e70fc2 0x129e0d885a70b0a 0x226c0cc85a31035) (w 0x265415d87a702d2 0xa843ff82a501c2 0x33438a42bb8b0a 0x206c31bc9470b47)) (q (w 0xd7e45b805306be 0xb1c1af814d0c05 0x274415182bb118a 0x1ffc07082a5132a) (w 0x2bda15dc5850542 0x334108804f131a 0x6bc4a388ff0396 0x95c40d819901c6)))))))) (q (q (q (q (q (q (q (w 0x14c42585070576 0x6c42d388b70fc2 0x26544e882970546 0xa843ff80e1054a) (w 0x1a520d8c585094e 0xaee008800b001e 0x1fe408d82c90901 0x42405782d70242)) (q (w 0x267c0ac88d085af 0x1a3c327837d02b3 0xf7400d8381060a 0x244457f82b303a2) (w 0x17fc36386c10c36 0xf2412f80df10b6 0x74600085150b3a 0xb5c4af82650b45))) (q (q (w 0x188c0458803116a 0x4241f385cf03a2 0x428a850f0b3a 0xace2c6882283a3) (w 0x7462f5859103a1 0x216bc1570ff5 0x2692182c1b10b9e 0x126c0e080af098a)) (q (w 0x37c12f84950792 0x6c428a80008383 0x17ac0e081d086bf 0x20e0c0e10362) (w 0x28ac57543818566 0x15341d2838106fa 0x97c24a80010b3a 0x8ec00180e101be)))) (q (q (q (w 0x17ac0e881c115fe 0x7061af80e10362 0x22d4172820f0235 0x746311808b1046) (w 0xb2445a811b1155 0x143c31181d10116 0x4241f3835f0382 0x3840d885eb0002)) (q (w 0x51a0e0c591060a 0x38c31b4147835e 0xb2626b880883a3 0x234433886310159) (w 0x51c164883d015b 0x141c26b85cf1096 0x143c3fc41478002 0x2b440182990593))) (q (q (w 0xa8415289950002 0xa64465430584fa 0x22fc19e435f903e 0x1254364823708b2) (w 0x3342ce826503a2 0x200a0e8c0e3128e 0x71c0c381d11422 0x173c425835f035e)) (q (w 0x141c4e88147060a 0xa5c151827d0002 0x17ac15082a5132a 0x51e07081b10382) (w 0x14a0d7c50f1141 0x22c20d8c8b70a2e 0x161412b81b908ba 0x84404841b981c2))))) (q (q (q (q (w 0x5ec47f87850e72 0x206c0cc889b02e6 0x1ffc3f081b10372 0x51c070858510a2) (w 0xcec32080008123 0x2462c881470122 0xf9c40d87bf0299 0xa6428888b0829b)) (q (w 0x1f84029814d0116 0x22dc08483e70ffe 0x3842c288c50b22 0x2b2029c091028e) (w 0x146c0a34091815e 0x298a029c0530002 0x20d2056c487091e 0x9641d640e18bd6))) (q (q (w 0x428a81e6828f 0x14e2c28053106a 0xaa444c855b0535 0x6662d38a24829b) (w 0x20428181a71035 0xd520d8c89b00a6 0x1c341df835b09ee 0x177407585db095a)) (q (w 0x70621c89188373 0xbe20e8c43715b9 0xbb44b741e78a2e 0xa5e1e7894a8423) (w 0x189214dc5a70e99 0x16a424142a987a2 0xbe6214837085db 0x2972182c4150c3d)))) (q (q (q (w 0xbac343433d8b56 0xdae213836a86bf 0x19f2174c2e905ed 0xbac09342f78a46) (w 0xbae2d38afa824f 0xab21b8c4150e29 0x8ec05042ad814e 0xac62d582b08143)) (q (w 0xa6a1c0c5a70bd9 0x107c156429b8a1a 0x2862eb80a0855b 0x4621e8c2fb07b9) (w 0xfac27a443780ba 0x1054302805287d7 0x11662c287611136 0x256a22ec95b00a5))) (q (q (w 0x161420a80530362 0xc5c2ba83f68363 0x206c26e8713135a 0x244446a81a707ba) (w 0x2c4316862b1272 0x22c40d887a701b2 0x130c2c688a70a12 0x1ffc13083c908b2)) (q (w 0x14c569809d0a0e 0x161445b8761082a 0x69e1ce886a8163 0x14c2c286051135) (w 0x6c40b180b08363 0x11662c2845c873b 0x684018c0310371 0x9740e581ed114a)))))) (q (q (q (q (q (w 0x135c28488b1036a 0x1b4229814b0a0e 0x182a0d3c1a71036 0x6c40d38a37050e) (w 0xe7404e87a708b2 0x22dc3ff8ad30162 0x2762c880530b0a 0x103c44d817909dd)) (q (w 0x231404e84150ec2 0x229401840b18b0a 0x72c10d81ed0e1e 0x1b429181b504ba) (w 0x177412481c88063 0xd5c09284cd1516 0x1c06e802f06b2 0x86a017c06d0012))) (q (q (w 0x2a9c38780dd0366 0x5e40bb806d005e 0xa740ea81aa805f 0x270a0d9c06d142e) (w 0x1b9c27883e9055e 0x1af435985510c8a 0x1afc26483df0756 0x7140f885d508d2)) (q (w 0xbd41a88a8b03c6 0x6ac04388a50492 0x214445b8a1107fa 0xc7c3a181a700da) (w 0x22c426a83c90e72 0x241e9802f114e 0x1c06e81b3019a 0x206c0bb83e70062)))) (q (q (q (w 0x5b43c28287146e 0x5e441a80810f4e 0x21ac56980b10ffe 0x1d84207889b0822) (w 0x161404e840d082a 0x92454581ee810f 0x21c15583fd0356 0x2400380dd0366)) (q (w 0x206c1f3803100da 0x5b43c28287146e 0x1ffc41a80810f4e 0x2b4c058817702f2) (w 0x103c44d841110d6 0x27420684150ec2 0xfac4e140878b0a 0xe7a0d9c63f0dce))) (q (q (w 0x39c30686a7010a 0x1bc437786451386 0x15842b481271426 0x1394270846f0316) (w 0x6cc35986dd07be 0x4340d184d3092a 0x94415782f506a2 0x37404783fd0356)) (q (w 0x1eb406481d503c6 0x21c38787a5142e 0x229c18f84d5005e 0x1b442888b70792) (w 0x22c439c83d3034e 0x206c1f380310e86 0x5b43c28287146e 0x1ffc41a80810f4e))))) (q (q (q (q (w 0x2b4c058817702f2 0x103c44d841110d6 0x27420684150ec2 0xbe2c8858d0b0a) (w 0x1d42018c0a90ed5 0xc43a240819352 0x1ddc05987ee8063 0x21e2a5800a810b)) (q (w 0x2bc3c2816d0ec1 0x161401787ff0166 0x24aa04ec5910362 0x226c0b687850166) (w 0x27420a840f0ec2 0x1f62017c02f0b0a 0x1f4204ec7d10a32 0x14540d740b18a36))) (q (q (w 0x104c300805281bb 0x14543bf402f805e 0x6d4452824c80a7 0x436103811a81cf) (w 0x1f4a08dc50f10c9 0xfe408941a7805e 0x8dc0c586728357 0xb3407541af8526)) (q (w 0x121c247880681d7 0x61402587128363 0x7cc0d041858a42 0x6ba012c1c7004a) (w 0x130431741af8412 0x6ce21b805d0772 0x213a0dcc2f30e25 0xa2c32f410d821a)))) (q (q (q (w 0x79c353420984fe 0x86e1fa8775079e 0x249211bc3890625 0x107c50e427f805e) (w 0x91e06f82468527 0x257a14ec3b913dd 0x17fc0c840ed81da 0x61c02781c88323)) (q (w 0xc4e10283fc8557 0xc7e12c8abf13ed 0xd4607489ff13ed 0x21aa1abc6051069) (w 0x1d021acc73900ba 0x298a1c4c0e901be 0x334484439d8c0a 0xe7e126824f0346))) (q (q (w 0x1d421d5c05d0e55 0x1fa21e7c41f0836 0xa221efc26504ce 0x15840d183430556) (w 0xa2614d89eb0aca 0x20e214dc5eb0ec9 0x46a155c6010bd6 0xabc18a411b8a36)) (q (w 0x37c380833d0b86 0xcf62228acc862b 0x134a1a1c0930189 0x2baa1f4c445077e) (w 0x163c0d343eb932e 0x21cc2ff8924834f 0x1e6a1fcc02f0b1e 0x1a7c144441b82d2))))))) (q (q (q (q (q (q (w 0x27dc38087090dce 0xbc43a851904b2 0x13b4295831d0b1e 0xf9c38f85910fe2) (w 0x163c43e885d034e 0x62c2714289805e 0xfd418c857d0436 0xabc2ee849506a2)) (q (w 0x1754074831f0a76 0x170459281b10f36 0x235414488770532 0x27dc3818701059e) (w 0x21e441f85910fe2 0x180441385190b3a 0xf9c38f85eb1102 0x21f442e887507f2))) (q (q (w 0x1fc210dc58f005e 0x1de43a98591055a 0x140c0b9879b12a2 0x2204413821b101a) (w 0x21f428c85eb0c02 0xbc2c7887510ba 0x86e2c283f90986 0xc5446a849507e5)) (q (w 0x86a144c0df0e02 0x1804413421b8b1a 0x1e6c1568778862b 0x5e43a9816902e6) (w 0x163c1fc8601104e 0x28642c887f1005e 0x220218cc58f005e 0x88443e431f8bd6)))) (q (q (q (w 0x86c2c7802f0632 0x69e2c681a707f2 0x23da10dc2af14a1 0x201218cc5550642) (w 0xfbc324432186ea 0xc741444351862e 0x2ac04f86128513 0xfbe349865486eb)) (q (w 0x1e021fcc50f0eb5 0x1edc3e5441f8a1e 0x994053898688a7 0xbfe02d82fe88b3) (w 0x15721a0c05b0681 0x10e4201445d874e 0x276c44b446f8966 0x205c44488bf0bfe))) (q (q (w 0x7bc11c41838306 0x14120f7c1b5032e 0x225a11cc32d0a46 0x161445d85530bf2) (w 0x120429087dc8903 0x60c45b88ad1112 0x120e2598a968903 0x17742ec82d508b9)) (q (w 0xb6457642d58806 0x117616689c1141e 0x161445d85fd1062 0x129e27688bf102e) (w 0xb5621d84b305a9 0x22dc16a84a7112d 0x22fc44488170306 0x100a0c1c48109da))))) (q (q (q (q (w 0x17ac45b44818862 0x16142f288ba894f 0x133653f85b08983 0x44a253c4c1094d) (w 0xbec24f41498292 0x60e25381828983 0x44a253c96d07b5 0x1ea26ec423015e)) (q (w 0x17ec413407b870a 0xe162c2887f1436 0x230a272c5a516c1 0x1ad408544ef8bca) (w 0x10441e486310d76 0x2cc5918a228217 0x9dc0a2813289eb 0xca0a2c153012e))) (q (q (w 0x75c0fa81f3012a 0x153c1a3834b05e6 0x17542c684030b6e 0x101c04b8153028a) (w 0xda40fac583012b 0xf1413bc48709a6 0xdbc492802f111a 0x121c0b384d306d2)) (q (w 0x180441441678b0a 0x119c0a984070697 0x121c0b48167034e 0x130c13b895282cf) (w 0x13de2f5889084ef 0x203c281c0d7130d 0x13da2a6c5ad0f7e 0x221428a854d0d92)))) (q (q (q (w 0x1fcc132879d0b1a 0x5cc21489950b22 0x59c41487550b22 0x9643a444f7805e) (w 0x254269454d84ca 0x180413b84f70b06 0x256243802f06d2 0x1d4213bc5990999)) (q (w 0xd2a27bc429084a 0x75c2324555805e 0x25c0a281330baa 0x15542c1855b880e) (w 0x2541e2817b02e2 0x121c269836906de 0xda42ad409582ce 0x15562c18167090e))) (q (q (w 0xdbc2aa81710789 0x155624384d306d2 0x15542adc5851119 0x22322aac095005e) (w 0xda42aa858503ea 0x254017848709a6 0x7d60d38870812b 0x101c0fa45558b1e)) (q (w 0x121c2c78467028a 0x18044a84565812a 0x2542c789250986 0x25c20388708b47) (w 0x1e6c3bc8133055a 0xc560b983148b87 0x75c2d187530b86 0x28642b285d50a9e)))))) (q (q (q (q (q (w 0x1634492892708ce 0xda40b380950b1e 0x146c42e4095890e 0xc562c7831482cf) (w 0x1e6c2cf80d708b1 0xc7c4ed8b25101a 0x180441385910fe2 0x10c43a9877902ce)) (q (w 0x103418a85550872 0x10f40fa4167812a 0x59e04a81670892 0xc564cd8ac50fed) (w 0x99e133825f1009 0xb7c4e88145128d 0x4cc04b822c828b 0x1634538854f03ae))) (q (q (w 0x2a420a2c1450baa 0x67c01983730206 0x9e403f858d0622 0xce1b4813303ae) (w 0x1cf434e83b91341 0x4642cc862f1156 0x21143e889b3099a 0x1f840b3822b0e8a)) (q (w 0x163418b8095081a 0x1c401980970816 0x5ec0b98073028a 0x16441b4836f02d2) (w 0x10ec4ed8583090e 0x25421c8431087a 0xa8c2ea40338956 0x51427c803280e3)))) (q (q (q (w 0x25421c816902e6 0xda41b785830956 0xbc3f94033890e 0x994446407f8fe2) (w 0x1aac4e841338eaa 0x99443e414585be 0x1fc099802f0ea6 0xcc2c885850b1e)) (q (w 0xe6c279407f82f2 0x1a440d1803f064e 0x184400282510caa 0x15c06680cf0dce) (w 0x13344c38701006a 0x166c28584d50b62 0x942ea41338476 0x6d412682df05c2))) (q (q (w 0x4ca0cfc58d0a46 0x2214443822b0852 0x210c3ce87330eaa 0xbc2aa413390e2) (w 0x4ce2c7858d0266 0x1f52116c27f1119 0x15540178133033e 0xcc2438591045a)) (q (w 0x1fc0bc817b02d2 0x1b22099c5850676 0x146c13b419f895a 0x174448855b085e) (w 0x1ccc3aa885f014e 0xcc2c887f30ef6 0x1fc0bc817b033e 0xce0b98133034e))))) (q (q (q (q (w 0xc7a03fc32b0805 0x21c42c2887d13b6 0x4da099c1a70b1e 0x3f41278099058a) (w 0xbcc04385d48133 0x23b420384090992 0x1fb41ee40878872 0x133409bc5730b32)) (q (w 0x464316891101ba 0x231406388b084ef 0x18ac3738277114e 0xbec4f640c78232) (w 0x22c443584d50a1a 0x2f43fc4277914e 0x9944cd87f70fde 0x2f6063827701ba))) (q (q (w 0x14ac05e81f3160d 0x133c2ea853b0a92 0x1342588407081a 0xcc04389dd062e) (w 0x5cc4ca858513b6 0x10a4536886a809b 0xb7c170804c810f 0x257c127886904a2)) (q (w 0x5cc0b4809914e2 0x9ec425404d8066 0x840fb40bd85ca 0x8620182f30326) (w 0x134c1a783a10789 0x166422c40c78806 0x1c3433f8a650852 0x4dc47541238246)))) (q (q (q (w 0x21ac17d8a0a826f 0xc5409b88a70e72 0x2444167869d0e12 0x444316862f0c62) (w 0xdb4063806b081a 0x141c02781230962 0x152c0f98025038a 0x276c019853b0ba2)) (q (w 0x5cc4ca817b0b0a 0x133c01040258b1a 0x92401285d50992 0x4d405e80e305c2) (w 0xcc0b481730132 0x860268103019a 0x2a12012c3d3010d 0x514010403385f6))) (q (q (w 0xf4c0b9859100e6 0x276c14d40218266 0x8601085850ec2 0x161401785eb1119) (w 0x4cc017808b1122 0x1f52010c1450042 0x1360108133005e 0x1ae258843900fd)) (q (w 0x1ce2c280210fc1 0x1f6451f85990c85 0x13e43b587e50fa2 0x4cc27b8745013a) (w 0x1cc02689db0042 0x188203fc49108d2 0xb3c2ea83dd0a76 0x1c0c13e80879222))))))))) (q (q (q (q (q (q (q (q (w 0x166417d85b105f2 0x1f1c3f287d10fb2 0x13e41158745013a 0x4cc27b804d13b6) (w 0x8403f859100e6 0x265203fc58d02e6 0x135401f408b8b22 0x277418b832d0fb6)) (q (w 0x33c37386110caa 0x1c040288057019a 0x16642d884cd130e 0x1f343ec84530e4e) (w 0x5cc2c6808b0fca 0x13e411d82db02f6 0x13403f89db0042 0xfe03981330852))) (q (q (w 0x13603980210b9d 0x84026803f0e89 0x2c244bd402182f2 0x10942f5886e807f) (w 0x17ac40f404d93ee 0x1fe255809480e7 0x87412c87950099 0x102425a8104809b)) (q (w 0x28840bc80210806 0x261a045c43900fe 0x1ac00740998852 0x22e21c807f0116) (w 0x200c44087b905f1 0x1d1204ec8c50eca 0x13e40b9822b0132 0x2743e987e10b32)))) (q (q (q (w 0xb8c0d08585038a 0xc2413e82a30542 0xd5428382f50e0e 0x3340218049126e) (w 0xefc2c781790042 0xcbc204832f0872 0x12604583670872 0x122045c4290b61)) (q (w 0x412024c0110016 0x179c461409d800e 0x10b451e40bd834e 0xcc27e8198818f) (w 0x2b6a067c3c90822 0x12bc0b34123884a 0x16d429087d28267 0x1162c58044826b))) (q (q (w 0x1f4c09a84570886 0x17cc1c28880826b 0x22042f3887e826f 0x4dc4138a1b0b0a) (w 0x16140bc83fa826f 0x21d209bc13710e6 0x21dc20b89090b0e 0x126c0d180cd026a)) (q (w 0x3c43cd80f910e2 0x283c0de40f1826e 0x4d444082271382 0x217409b882701ea) (w 0x3c42c2887f0bce 0x179444040f192a2 0x161443f8a0101eb 0x21fa078c0f1104e))))) (q (q (q (q (w 0x4de2fc8135834e 0x51616d858507f5 0x12542ee40f181e2 0x1d4c20e839f037b) (w 0x51441382cd01e2 0x24c083414590ea 0x21dc02287d2820f 0x5161f3833b028a)) (q (w 0x4d20f9c52104b9 0x4d60a288810bca 0x6e20a2c21d07d5 0x6d40e4806300d2) (w 0x964471406381da 0x3b64dd83e280d3 0x280a0dcc2210d01 0x180442941c98966))) (q (q (w 0x9461d782108493 0x15f4234895709c1 0xf4413e825d87c2 0x9e621d840284ef) (w 0x92213dc39d1491 0x9ec17984b304f2 0xdcc1b3836d05b6 0x9242f886ae8493)) (q (w 0x9ee2f588528493 0x9ec2c285e50d59 0x9fe10e8b4884f7 0x9ec35784b3161d) (w 0xb8e1b9836706da 0xbd62c285f90d59 0x292217cc4b304f1 0xdb417982f905ea)))) (q (q (q (w 0x9ec357836706e6 0xbd4171885285eb 0x28ec364810485c7 0x102c2ff8a49087a) (w 0xbd442982e30806 0x924531827b0d5e 0xd9c1b682f306e6 0x1bf405485e88493)) (q (w 0x4e0b9817b0026 0x10541e486d301be 0x6ea13dc5890d52 0x9ec15d82210a3e) (w 0x17ec53182f31562 0x17d438685f91492 0x69c35685e50d5e 0xd9c1b682490d62))) (q (q (w 0x17ec53186c906e6 0x69c35685e50d5e 0xd9c1b682490d62 0x1c3213dc6d906e6) (w 0x17e452485f50372 0x92435881a70d5a 0x6e61b9836706da 0x145c17d847d0cb5)) (q (w 0xf2400942bb8a7a 0x17ec53185890d52 0x1e5c06c85f50e1a 0x1794357827b0972) (w 0x69c35685f91492 0x1b640dc8695083a 0xd9c1b682490d62 0x5e4531401386e6)))))) (q (q (q (q (q (w 0x4c2fc8a490bf6 0x92435881a70d5a 0x4e1b9836706da 0x16da0dcc4b10b6d) (w 0x69c46142498956 0xb8e0d3864a84f7 0xbce2bc85770945 0x257217ac5f5111d)) (q (w 0x244449c8ab70166 0x1604f800485f3 0x13cc04fc6eb0cb1 0xc4600580128613) (w 0xc561df88c90022 0x10541e480ed11a1 0xc9e14784f481db 0xf621a7c473118d))) (q (q (w 0x86648882cf0432 0xda61d383a90809 0x9fa0ddc47b0375 0xe641af436d855e) (w 0xe16255840686e7 0xe6e2bd8581054d 0x100a0a5c5850295 0x12cc21d82d5144e)) (q (w 0x2884195800a85ab 0x1a344fd83f2873b 0x1fc21d4c0df11aa 0x17ec40043d9816e) (w 0xfae0bc87e90b0a 0x312216c39d0811 0xee408b4007800e 0x115e2e587c6818b)))) (q (q (q (w 0x115c20185b71581 0x115e21d82ef0966 0x115e22b82210f8d 0x1fba23dc5e511f5) (w 0x1fec11080b70a1a 0x161c3fb85890fe2 0x12be0808a028947 0x1fca264c22109f1)) (q (w 0x1fec21d844707b2 0x145c2c387f687b3 0x115c25187f2899f 0x200a251c5cb0ff2) (w 0x128e251847b88f6 0x13e425184cf07b1 0x131a165c8fb0596 0x17e447d43d98dae))) (q (q (w 0x1ffa267c7f50947 0x103c57e42cb8596 0x142454244998932 0x176c10082e489e7) (w 0x1fbc26484ce8403 0x1f9a165c7ff0596 0x1ffa050c0df0142 0x1be2264caf10946)) (q (w 0x115c26744f5887e 0x8ac4d244cf8ffe 0x1fc44c8847d0792 0x1db416588fb0b12) (w 0x1d1c26787f30992 0x1d1c05087ff07d6 0x1ffc16d87f507d6 0x1ffc25184cf0fe6))))) (q (q (q (q (w 0xb9a050c7ff08f6 0x17fc3fa42cb88a2 0x16c02a860c87d7 0x128e2208adc88f7) (w 0x39a264c3a111a5 0x18043ff41ed83da 0xdf43ff44cf91f6 0x133a1bec5bf11f6)) (q (w 0x12cc55844cf8b7e 0x142e07c8a1a89fb 0x10a411585030f1d 0xdf42c787f102d2) (w 0x843f3825f0b3e 0x23ec3ff81790e8e 0x133c3f481730b7e 0x16fc47d87ff07d6))) (q (q (w 0x102c08f840286fb 0x1e0068006823f 0xbec29e862107a1 0x12006c2cf1222) (w 0x29b43a940058156 0xfae25984028157 0x1f6187807d0729 0x1c42267c2210fc5)) (q (w 0x10bc42f452b8afa 0xa4e149888d079e 0x2232171c2e31119 0x2ae4325434b8696) (w 0x1d4c0178754879f 0x15561e483268a9f 0x2232058c0b10fc1 0xf3a2b2c87d005e)))) (q (q (q (w 0x2bc3e945778b1a 0xca41f780748af3 0xfbe05381188653 0x912038c54b00e1) (w 0x102203ac24300ea 0x15ee538895f066e 0x160e24284890e19 0x6c22d1c5850459)) (q (w 0x7ac03d41b18916 0x7ae25a84ae80f7 0xa4a04ac4ad0129 0x12241f442938212) (w 0x122e0808a4e87d3 0x48a18cc5a70631 0x10419441238a32 0x51612b81448653))) (q (q (w 0x13210cc2fb0431 0x174062404d8b3e 0xf6621583d8818b 0xe921a8c3ed06a1) (w 0x16bc00043a5882a 0x38c425878a87db 0x38e0da80a5058a 0x14c054847d1349)) (q (w 0x38c41e80df02e6 0x16544a2885701ba 0x141c20983c9005e 0x38e0bc83ed0002) (w 0x14d429982d7102d 0x7e413484fe858b 0x90c00f8245031e 0x8744cf83a503ca))))))) (q (q (q (q (q (q (w 0x200440e80df0122 0x244416283dd0bea 0xf24017859d1272 0xca2048c0030826) (w 0x9141f1885b0732 0x143c06f821d15d6 0x42ce8801103a 0x19dc20983c9005e)) (q (w 0x2420c7c5f50d82 0x17d43b1885709ae 0x5e41f6802f0002 0x2bc400409181c6) (w 0x1bec04842d78ec6 0x2460718179005e 0x4360da810d0499 0x107c2878a231165))) (q (q (w 0xbc00082c902e6 0x432164c4130792 0x244416481b51402 0x14a048c0e30122) (w 0x24442b870502e6 0xbc0bc80e309b2 0x28e2029c9110002 0x285c066885b092a)) (q (w 0x6540bf81cc8123 0xfe406e80910426 0x428384d911be 0x1b0431680e302f2) (w 0x104c1f68053145a 0x63c5674091805e 0xbc07180530122 0x14e0bc833b07da)))) (q (q (q (w 0xf3c029802f1595 0xc9a029c5ad005e 0x146c43640918736 0x401785f501bb) (w 0x95c118400180a6 0x15742f04053843a 0x23ba071c1d703b6 0x9a4121410d851e)) (q (w 0x10942d8417f84d6 0x75e25985b6831f 0x2041e484151349 0x2063a8813908fa) (w 0x16ac1f1837307e9 0x17e443041db81be 0x1dda134c02f10da 0xbc43681730102))) (q (q (w 0x28c44f0886e8103 0x9ae157823b056e 0x9a413580811049 0x37c08485ab0486) (w 0x874000892e84d3 0xcb4557426984d2 0x100c2ec85dd00d6 0x17c4463826b8966)) (q (w 0x15cc1e842b78876 0x19dc338827f0d76 0x2bc1b5842711a2 0x22a443f82af019a) (w 0x161c2c485dd142a 0xb26436843b0966 0x145c0d981710e75 0x2bc21385871152))))) (q (q (q (q (w 0xc5c12a82c90dfe 0x6ce259886d04f2 0x6cc13cc58910fd 0x1a0c10682dc8367) (w 0x1bfc15a8ab71272 0x20dc3d4873b04aa 0x5e40b181770f0e 0x1d8c2c4887f02da)) (q (w 0xadc0d94163843a 0x6ce54e867082ef 0x16d451785071601 0x18bc34e87e309b6) (w 0x133c4368427162a 0x95c06b843b0e76 0x5dc41b878702f6 0x5dc41b817304f2))) (q (q (w 0x207416a85b4841b 0x58e21d892302c6 0x154a0bbc1771245 0x83422b425585aa) (w 0x58c2eb858b06fe 0x8340bb8836841b 0x58e0b18255103a 0x5de02e89e51601)) (q (w 0x98417c862d1629 0x5ec0b888370f0e 0x109c05781770e76 0xf2448186d0841b) (w 0x21b4517820c84ab 0x162443f85070a52 0x2a8a106c9230b0e 0x246c5a387a90af6)))) (q (q (q (w 0x83406685290b66 0x834060888e841b 0x162443f88bb084e 0x836294886d0a0e) (w 0xad644783610181 0x231c0bc85f1106d 0xad4106876302c6 0x21fc45d85070a52)) (q (w 0x182416b41638b12 0x162443f85ad11e6 0x1822106c7e302c6 0x58c2da42b582c6) (w 0x95444782b78876 0x21b42c38a2f084e 0xad43b1858910fe 0xb26304876284ab))) (q (q (w 0x8343f1822104a9 0xb5621d85ca84ab 0x23541d4835107c5 0x95c35e86b30cf6) (w 0xf2440e83d1043a 0x109c16a888f030a 0x22a4491822110da 0x58c2c4887f0b0e)) (q (w 0xf2420883d085f3 0x22cc17c82c88653 0x1f8c0b1820d04aa 0xade15b87e2841b) (w 0xb26286822110d9 0xca433c84bf0d65 0x1d8c16b82570216 0x22ec43683610c12)))))) (q (q (q (q (q (w 0x22a42d688f310aa 0x21fc1e481630b0e 0x16ac491821d0b12 0x257c40e8221111e) (w 0x83415b82551166 0xb24060420d8fc6 0x105440e895f1166 0x223c15a876301be)) (q (w 0x58c10680cd0aa6 0x161c2c488a910fe 0xf420b1c7e31176 0x1234061420d815e) (w 0x58c00088c284ab 0xad42ff889c856b 0x3641b842b79186 0x103c06042c9815e))) (q (q (w 0xad444e87e31176 0xbe62c388a885af 0x1d8c113886d0a2e 0xb5e15b87e305ae) (w 0x227208ec2b50239 0x95c18282b50d96 0x474463868b103a 0x2ab416b80af0fc6)) (q (w 0x231a08ec2b5113a 0x248c15b42b58bde 0x17fc461411d823a 0x180446142b78b16) (w 0x22740bc88370b16 0xf3407d42b7856e 0xb5e1f083db0796 0xf841e883830421)))) (q (q (q (w 0x2843f4432985f6 0xf92050c5fb0bea 0x654031430f861e 0x7840e240638a3a) (w 0x1bc013819c86a3 0x15bc10a81f10692 0x39c0ca8063038e 0x6d448f851d0096)) (q (w 0x12e06c83f2804f 0x1f12031c0cd0131 0x16c1a2406f862e 0x39e06d81d880b7) (w 0x2ac20cac05d1501 0xdf4400419d86de 0xfc4fb40a18142 0x14542c68884807f))) (q (q (w 0x21c421480a9130e 0x1ef412f80d70b1e 0x1d543bd879d101e 0x254c0b981690042) (w 0x71e16d85ff1106 0x16b41a581d985ea 0x59e2568166842b 0x3a150c2a10141)) (q (w 0x21fa0dcc2490372 0x12f452c42f588ea 0xc3e244830e868b 0x21fa1a4c2cd15cd) (w 0x6721a5c88f023a 0x85c0e643618976 0x21ec0a482c2839b 0xa3424c824507ea))))) (q (q (q (q (w 0x14c06f85ab15d6 0x19ec1e48473043a 0x235435e861b0c66 0xb0e057898b0d66) (w 0xdc6086866b07dd 0xdce3a882210e89 0x1f4a0dfc203037d 0x1f5c3ea87c90586)) (q (w 0xc9c366420389f2 0x1f541e484150406 0x8743e984f905b6 0x1ac55842038f92) (w 0xcb4237437d8966 0x5fc0fc81548707 0x16ea0bfc2450486 0x167c034824503f2))) (q (q (w 0x2482121c21d04b2 0x165c05043998912 0xcb4296835a8737 0x12241878ae30046) (w 0xe961868439077e 0x40e08180fd0025 0x12c423184810925 0x1d8c214887e8753)) (q (w 0xdbc19583a887db 0x265453c432b86ca 0x166c44343a98142 0xe141ce43ef8b3a) (w 0xe7621c80fd13ae 0xd2a1ccc4450731 0x11dc3bc43f38b2e 0x69c0e343f588e6)))) (q (q (q (w 0xfe60d38882838f 0x9a433b89390671 0x1d44405841504ae 0x21941e48609008a) (w 0x145c284886b10be 0x3c43a940458a0e 0x1dac20a809081e3 0x58c44e42698fa6)) (q (w 0x103e25685dc8673 0xd342af81ed03e5 0x1c4c28082f7074e 0x7b637c81b50a42) (w 0x257c0c283ff0b69 0x21720c2c5210e26 0x7b40c24135826a 0x7b62fc881c830b))) (q (q (w 0x7ce2c281851022 0x203440785170181 0x130c223843b06f6 0x204c40b840d03e6) (w 0x6162e581850b0e 0x4844ce842707b9 0x204c4ce86211016 0x18b423480868243)) (q (w 0x2c02043c1191486 0x6143e441f38d36 0x1f2c1a487e485ef 0x17ec2f2818505ee) (w 0x1d1217bc1850e8a 0xbde0c282f708aa 0x17ec1a6c1730f95 0xaec3e8437b830a)))))))) (q (q (q (q (q (q (w 0xa3c16587d90fa6 0x2842c483a90ed6 0x161c17b837b0b16 0xbc3bd42bb830a) (w 0x16140b142cb8ef2 0x2b9215dc2bb05ef 0x17bc275437b830a 0xaec1bd87d68827)) (q (w 0x4d44384185830a 0xaee2c580a0826b 0x3121bdc4eb113d 0xa3c54a441f81ae) (w 0xe40ed44478a7a 0x61412b82ba8073 0x115e0d38aac83b7 0x2bac12283770461))) (q (q (w 0x37c2d586790ce2 0xb0c09b4377843a 0x12a2246c41905b6 0x12341a5449383f2) (w 0x16142c585890142 0x6141f381db08ae 0x115e2c289ca83b7 0x1d4c290860910e6)) (q (w 0x17e41a5448d8b12 0x126624683d30b0a 0x12a63aa86091105 0x14f423e82f3054d) (w 0x5ac3be42f38a2e 0x182459044af8eae 0x103447c82f3095e 0x161c2e580a1025e)))) (q (q (q (w 0x126425483c90b16 0x14842d685850696 0x2594097c48d07a6 0x17ec304874a8933) (w 0x4be09785210932 0x17e409785850671 0x4bc2c2834a825f 0x1d5a097c48d07a6)) (q (w 0x25f409782d51306 0x4a097c521025e 0x4bc3eb448d81ee 0x12be0bc87448933) (w 0x2cd224cc12f0932 0x123420344bb8ab2 0x16142fd8338891b 0x4bc24c87cb097f))) (q (q (w 0x123407784068933 0x1f8c2fc8498891b 0xc42097c12f0b0a 0x1012007c011001e) (w 0x145c3ec41bb8376 0x108c215885c8623 0x156425e85d88933 0x13662fc888e899f)) (q (w 0x13ae1a5843f10d9 0x13ae275844b10d9 0x24fa27fc91105ad 0x95c46b45018a56) (w 0x161455689648a2b 0x7e401b85388a3b 0x19ec319827f022a 0x26f414682810d8e))))) (q (q (q (q (w 0xf2420a80ed07ee 0x21cc2d580df015e 0x95c10e8883112e 0xb0e2fe82c2806f) (w 0x103428f86f707ed 0x37c2d581a305ce 0x14e228fc185025e 0x8cc02981890502)) (q (w 0x1d40fc8653000a 0x1b1c33d861b15d6 0x8ec00184ed0a3e 0xb9c2758257043a) (w 0x16ac15d833b0b0a 0x160c2812f01be 0x4bc27681db006d 0x13ac21f844b08a2))) (q (q (w 0xaec19d858505ce 0xb143604037830a 0xdc020851f000a 0x8940c2823b0b56) (w 0x17e444140058576 0x13ac21f845103f3 0x147e19d858505ce 0xb1408a84790071)) (q (w 0x8ec05783db08c2 0x37c2d58257044a 0x76c43940399222 0x18c435a8039058b) (w 0x91415886770cf2 0x16ac06f8037000a 0x95c10e84ed0a3e 0x103409781850576)))) (q (q (q (w 0xb9c275844b08a2 0xb12002c33b0b0a 0x4bc002851f0792 0x16173844b08a2) (w 0xb9c22584510589 0xb0c1424037825e 0x4bc0c28257006e 0xb9c2758451081a)) (q (w 0x1415d833b0b0a 0x2b1c17c40058a3e 0x1614002886d0d76 0x1cec29081cc806f) (w 0x4bc027805d0fc6 0xe62c2800510da 0x61c01c86850481 0x19c455b899f106e))) (q (q (w 0x17e443f8475006e 0x16140c28257043a 0xaec09780a7000a 0xdc1b88338806f) (w 0xaec12b821d0b0a 0x25ea0e6c12f030a 0x4c40e78271141a 0x36c4fa813f0c6a)) (q (w 0x29c11d800301ae 0x18643348675051e 0x95c10e810d0ce2 0x914249827e8263) (w 0xf2c1e6801b0262 0x11f419383e10ae6 0x29c11d800309da 0x19c435d86690cea)))))) (q (q (q (q (q (w 0xaec12b821d021a 0x1f4a098c12f030a 0x21cc43881cf85aa 0xdc19c81cd0262) (w 0xb5453441318b0a 0x4bc002887310e2 0x218416a87d0839b 0x734213885f0483)) (q (w 0x4c40978037000a 0x161455640378b12 0x45c0c380388263 0xedc28b80d70a02) (w 0x10ac10e85d706fe 0x95c002886d015e 0x161409781850576 0x22a45178131056a))) (q (q (w 0x16242c2887f000a 0xe4c0fb40398b0e 0xe62fc8038822f 0x174392815b0ecd) (w 0xb6c089811901ae 0x56e00282408263 0xdaa0e6c6cd0fad 0x454521862d0b9a)) (q (w 0x35c0b7873500ba 0x224c17d815d0f3e 0x95c0e682d50efa 0x109c2c28339030a) (w 0x4bc15d80af02b6 0x162443941158b0e 0x16240e7415b822a 0x1dc208ac11502b6)))) (q (q (q (w 0x179419c415b8bf6 0xbec28b841e839b 0x209c3c9872d084e 0x5c42fd8825105a) (w 0x61415d825702be 0x4540ad8005025e 0x14742c485850672 0x161c08a85850672)) (q (w 0x1dea01cc0370072 0xde01c803702e6 0x223c01b85fb1051 0x136201bc5850072) (w 0xdc44181158b0a 0x19ac02940378072 0x217201cc2570226 0x95c08485890102))) (q (q (w 0xdc06f80050576 0x21844128185025e 0x2062fd85f9000a 0xddc57581491551) (w 0x42c33b862d0d82 0x1f643ee810b801a 0x95c11d80030fa6 0x15e420e80df0b56)) (q (w 0x161c2f285fb0622 0xaec01b812f030a 0x42a0a4c5890102 0x20b441880af008a) (w 0x95c11d800307f6 0x17ec06f85ab07ce 0x4c2022c41d0bca 0xf2400683270c5a))))) (q (q (q (w 0xea420e8257043a 0x5242c3804502e6 0x6142c28005006e 0xaec112812f0b5a) (w 0x42e04085170b12 0xea43bc828f0071 0xc9c3bf4131844a 0x5cc09883c90216)) (q (w 0x16240a48587008a 0xaec12b821d0b5a 0x61406f80050b0a 0x4bc01b8081083a) (w 0x424290845a808b 0xdc1f38005025e 0x162fc80450fae 0xce409781db006d))) (q (w 0xd2a002c585000a 0xabc0a240378b12 0x142420680c0808b 0x154c43185b510be) (w 0x1443288670b0e 0x206110858910ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,1491011),(2,2040039),(3,810733705035423879),(5,119860593524869),(6,1032479775533247785705746800660),(7,14631420108),(8,119860593524883),(9,9798992004),(16,139103321989303),(18,1117002664724045849),(19,9408879935012157595799),(21,569507430690105025280703774853),(23,16979255381),(24,756690509506453525),(25,107598382910852910686052425),(27,138555176960124),(28,26598581888537805231144980),(31,2454463747326441687233791936340006),(34,57729417890313586323169300),(35,7261394823392441142168785078640663),(36,5152358504997523792227912499404993),(37,103366625961301252495368217),(38,5152227251917081788742482476310550),(41,11363464595622852763668),(44,255042247670922653255986462727),(45,812120101089506725772176596997),(47,21763099804354644795244548),(48,7084310912915574169664),(49,373894466224128208041773572116),(51,7969916788280344584325),(52,93696215663658443332821014),(53,123709488226505),(55,1148541614467235911),(56,1139531665762689197),(57,139650191532086),(58,6288274921542192701679705044205574),(61,1207024624592855044),(62,71334740884036637108084869),(63,1139534415481471191),(64,1121523865664954440),(66,7379508363184359145493),(67,344396994291511359815161997382844906897416),(68,4219251282054889266484086431613062),(69,113643491687322916472946713),(70,972895730502393991),(72,309517654065484471737440968733),(74,1148557008301678808),(76,299617156656046262174158602260),(78,6715326495144419672197),(79,108505150873358752861700110),(80,1474612),(81,124824616379946375282081811),(82,127006345191593),(85,9150539907249797234761),(86,9335065932723052347456),(88,136352864993385),(91,6235476935654773530676),(94,1116962534630105175),(97,8117540287063193264261),(98,257518127232921529345120583697),(99,1117009262330716185),(101,126034354072504369630814285),(103,267426484357436314166170918985),(105,140202632405191),(110,1135017065582633065),(112,136352327786560),(113,9408875427565783179447),(115,693273021061321342364328034311),(117,140201625657527),(118,26297272838395678129823769),(120,1121512867729408024),(121,123709487833241),(122,139652204830804),(125,262470492295739760873408970758),(127,13134550211474074664996),(129,118209782145156),(131,7895918115861831000198),(134,93091900048575593386844185),(138,136903559749718),(139,71334777741484990446018724),(141,126457259958377),(142,138546787311701),(143,122060220711065),(144,3969995467244518207959082323898528944991158297),(145,99136381775375726545518600),(147,262474421489161483201370275844),(152,4300257111048590036769329215905814),(153,9335065931620386021460),(154,75264044950195159594098772),(155,116554742816852),(157,9187514469537230159896),(161,139651399524424),(162,26296424243129542303227924),(163,11363739317949035880468),(165,16979525732),(166,9408979015303874142365),(170,307041168638452088749129244700),(171,126035018231857714196570165),(172,762659319474357768217977626628),(177,138555177050236),(179,9408979012007352016980),(187,257518127232921512302489010193),(191,3456784305434502404136173582022734745482526742),(192,1040449724912705686),(193,7181353014),(198,6896645723354821273380429553467412),(199,113643491687322916473086008),(200,17047683169),(202,2454463747326441736773385823895569),(204,103366958029716727928602697),(205,99517413433477),(206,140203169399003),(207,1148541614736023735),(211,2072663),(213,232759326963731765110260285460),(214,9150287705672744869909),(215,419245490366227134823456305071734929915910),(216,1139534415615606868),(217,11400340052877007552520),(219,9298185882248535416899),(220,1013428677844238471),(221,574474001885826456845374898344),(222,17114316895),(223,1035932929870848134),(224,1040455223679312073),(227,139102583791737),(228,1148541614467752086),(230,138555176247392),(232,999917329071923353),(233,307041168638452088749129302044),(235,1148541614534877319),(236,117660697174102),(238,841827035254919523731119710245),(239,695755551375809803273168797718),(240,102266461036689),(243,1603336998251765833),(244,13134550210374361653293),(245,1013428127954034847),(246,138550679707702),(247,631419242253950260462308360325),(249,125732122559045669702803473),(250,139102583947348),(252,123159664631894),(254,13208400238163494821961),(255,8264952076524132671509),(256,9408875418768817766588),(257,529902417003845292954518724633),(260,14905446626656480772125),(262,841829755338013664344149499929),(264,32039670540121858879045636),(266,14362288214),(268,1032473428561973812063675949092),(269,140195182403647),(271,1603342497152278564),(272,136904298799273),(273,9408956494009484279928),(275,136902687924377),(277,810733705034899477),(278,139104865665144),(279,69521425955105635424600198),(283,1026935627428962436),(284,1040449724912836774),(287,11437260579666835849238),(289,3456780220052196516919280683034774613589639172),(291,819741999438700567),(292,1013430327178879111),(293,968378385771577497),(296,262468981064691778740520271876),(298,8302007727800288780421),(301,307041168638461097597651427356),(302,484618587817152357510885721671666388992020),(305,170158465513752715301670901531484764012566),(307,864791192133902361),(308,35227949719388759286372291338461159449),(309,1148541614534877385),(311,7261984087082418267854029911015460),(314,1139540462862327995),(315,484618587816944382677111784211198048182292),(316,138555176222804),(317,136347764326487),(321,14020088505352482938909),(322,136904230862944),(324,62645041573335752944782998421450973209),(329,1117010368754556953),(330,869298644213735593),(331,103367511418528140332621849),(332,1148557008704118973),(333,139648178266136),(334,99135754527523827993419783),(335,9371648634557662142485),(336,139101174472756),(339,309521886043736398337828888605),(340,129660504112334830194294803),(341,17047224441),(342,36573843357952170841579545),(345,1144053402029727849),(346,139654889177185),(347,138550613057660),(349,2039860),(352,131407076245671),(353,2535541387423658314594162489860121),(355,140200686117036),(356,292182262238226994245469986841),(357,1139528367697264668),(359,3416421),(363,6896281736338437305702642129993734),(364,1148544361770180777),(369,136353804714104),(372,307041169819187842248950194204),(373,2231322579063310946033274303594518),(374,13208337187768711438383),(375,140203706294487),(376,108311694327940),(377,309515538445300146137526083613),(378,9298113844446847803421),(379,16711950460),(383,812120101569158100485778120709),(386,28412966877249369410838548),(388,19608344260406572436133050232445648910),(391,8302007727800557142149),(393,1148549312055591079),(394,1013429776953229513),(396,13208337187768913027151),(399,139652204798036),(400,69218308948374753267679286),(401,108202698242201285713911815),(403,309511609325692409056575504413),(404,462802131894104388263474821567616265535492),(405,9298172441277165543580),(409,6383334649111002620040),(410,138553498525792),(411,1035941177416278150),(412,138555176222816),(414,8302034753247149416649),(416,812120101089475198925517561861),(417,6641530511650326749316),(418,9408956492909435781240),(420,77078208451864951910629529),(421,138552828133500),(422,123706333700160),(423,9372080965826292457557),(424,6862949995027450962056),(425,69823436013043914066395305),(427,136352327729249),(428,9150485859658302169097),(430,123705326305308),(431,262474119257666047147497807878),(432,140203169374423),(433,15053020595190753755202),(435,112709740839044),(436,1076479072627450006),(437,1032472521277227706945060118553),(438,93698798207824914244902934),(441,1121520012474515480),(442,15089733919008555704326),(445,139654889996414),(446,1148544363917926601),(448,67963718123630520544414784668303507460),(449,1148544913673740489),(450,1013430327178879126),(451,126941195970631135958433804),(452,711652309847171095),(460,1013427027905683604),(461,1744948),(462,8302003219252859297939),(463,470472527085176068175894863945),(466,5030602150373538811198292566016133),(469,6715263401312416636937),(470,11363464596172743024660),(480,102763306749625409193877529),(483,139096274837577),(487,16913465536),(488,102762421305909871135760404),(492,125731864331660681699467289),(495,864790092622274585),(497,103366404595866019574505497),(500,1013431976244912329),(501,1148541614534877382),(502,9298113859841822761049),(503,126458199482487),(504,1117018059967373385),(505,138552827879548),(506,954848891298914397),(508,139103255052384),(510,140203169136814),(519,140202833830078),(521,17047715937),(525,1013426477343604766),(534,8043753311868068372630),(539,84628054328774575912026129),(547,7708197100478375192494320417800221),(550,990909029500002437),(551,1121515609998917656),(553,123706332938270),(555,136903425531988),(556,299617156656059771324041732118),(558,140203169161399),(561,1013430876867518665),(562,139104127385772),(567,1148541614467653830),(573,14647043593583743614985),(576,1013431976379195590),(577,9408879932815282184393),(581,118210453495967),(582,999917878961709188),(588,954873078675611673),(591,309516445619338751469943169053),(593,999917328266616985),(595,6896781864114308599323804630949908),(596,9187523501475093987352),(599,123708011511832),(605,1148544913673674942),(607,16710893633),(608,309516445619338751470278713373),(612,1148536666665394383),(614,299617156656059772973040697352),(615,140203236450511),(616,1117016412914647104),(620,138552827191382),(621,136904567357609),(622,84628386424211100091490326),(626,11437553313092724842521),(627,1117016415599001630),(628,138551887667272),(631,138555109138552),(633,1603340847884836932),(634,136903627710633),(635,900803496478711893),(636,1376313),(637,8486502191785355886792),(638,1148544363917926606),(639,8458027275819615928346580479016966),(641,2454463747326441660211642805461012),(645,1148536115432972441),(650,292180447927025258976262668308),(664,1603340298196131908),(667,138554371768492),(668,32040297616812779986280454),(671,105563317805080),(678,819738703185780789),(679,1139528367697231896),(682,309511609399492896150295822365),(685,139102583193686),(689,1121524411662123080),(690,1139547059529613432),(699,16644874432),(705,9150598491986426708088),(720,1139540463197888669),(721,16980295800),(734,841829755743855546414513037332),(736,140203236532431),(738,17047224445),(739,1135043454063018049),(740,140200686051423),(771,1751936540138848260),(775,933434598162037657476048125972),(776,1823994134176776196),(777,1842008532686258180),(778,9924825742699498405954),(779,767558489734897463723427094553),(780,3514653),(781,3547445),(782,15237560108916392214578),(787,126456051982423),(788,1013419880273739800),(792,3514649),(793,3547417),(796,227806659927749087301724176396),(797,139104864895060),(798,3547421),(799,3383583),(800,139101643677801),(802,3547423),(808,3186983),(811,1026943868463816800),(814,5756068766866458976280),(816,386578382959305066761281567924922548912145),(817,139653412790374),(818,8301899624911523545118),(819,14942340130748496445506),(822,227799103071384261606796066828),(826,3383607),(829,3547447),(846,3481929),(847,3514697),(849,586853704731496090487578239174),(850,84628054391824422818521113),(851,14610298737421724516418),(854,1134987379439861884),(859,3449173),(861,3514709),(866,2454463747326441678224943078383636),(868,140202632290487),(870,123708011511836),(880,3481957),(881,93091014604860055328292869),(883,3383655),(886,3481959),(892,136903694819497),(899,139101979844796),(902,1117012568181407864),(904,2109620692288900960889202582781972),(919,255043456596755788029891911700),(935,9408839382274747580574),(982,954862087519248519),(983,13134550210374361784388),(986,139654890193016),(989,138555109081185),(991,136353804632183),(992,136354475253856),(993,138553498476640),(1027,981901280825409620),(1056,8412616104406569263134),(1058,125357748330601),(1060,139654889152577),(1062,9334917239159027605525),(1065,1116972980930379896),(1067,1135032458745421929),(1106,140200551833772),(1120,9408866420359413891126),(1127,12618009843414641926169),(1128,11363577188362450542617),(1130,3383639),(1132,292180448775607012665684336662),(1133,30225580658762184805892100),(1138,93694961032856553415680031),(1139,31133234447846165530722324),(1141,113643491687322916674248729),(1142,1013428127551529110),(1145,12147720312),(1146,1134975282261262366),(1147,108203214782563847118823494),(1148,977347096280104984),(1151,1116958684728524830),(1154,1008925071840641096),(1157,2548021),(1160,3416405),(1161,12581116359116990382160),(1162,11363739315200122454036),(1170,16979525716),(1172,262470492037476332793191841836),(1176,3088693),(1179,8560262140434176327816),(1180,3416373),(1181,10367340416192292995092),(1184,2924885),(1188,9408848405966474707008),(1190,9297843613625530097688),(1192,954847240085209152),(1194,86321931223104),(1196,108207679151342560238952546),(1198,12544182333623511703572),(1199,127005875314838),(1201,36572293687334791498874900),(1202,123158188236896),(1203,9298113886230101631065),(1204,7822320290747717984280),(1208,102763306745121808962527257),(1211,103064763441275221303656456),(1213,93696104730989123407880230),(1216,138548666441752),(1218,8412616123095850721344),(1219,299617156656059772973040713748),(1228,1026930674592751688),(1230,8412616117598292582454),(1231,11363577185613537116185),(1232,99135643847065983477424198),(1233,102763306749625409193877524),(1234,227807566732857310911354028052),(1238,93090424309049696622772249),(1239,38386641782557657631285273),(1240,2695449),(1244,227807566732857293868722454536),(1247,138553498271809),(1248,140203706032311),(1249,389300641935232441916208542080267184160785),(1250,1040437078246555702),(1251,56494340006368608151984496294695583748),(1253,138552692973652),(1255,7379409246058533036055),(1256,139101174472878),(1257,16711483516),(1258,1013430327178879174),(1260,140202833797310),(1261,1148541614467588279),(1262,123709488152726),(1263,292182262422707962826025254932),(1265,6896583826352857004366684597256212),(1268,5111724360241326109880550195560604),(1269,13208332683068834390054),(1274,14647012062339038109700),(1275,13872496536165005320245),(1276,93090424327065744601137181),(1278,28317776302989068642133190450579977017154502541316),(1280,140200686051494),(1281,1013431976379195542),(1283,9150287690829337960533),(1290,1148541614534877334),(1300,7969930299079092404295),(1301,17114579007),(1302,17047715961),(1303,9298185943824139460677),(1305,262463237744553761983627837444),(1306,215420307399721715249061290004),(1308,140202632208556),(1309,140202162528415),(1311,102762421323924269040902169),(1312,227807566732794260516570841108),(1313,227807566732794260516570824712),(1314,17047486529),(1316,1008926177124515936),(1318,106109314777112),(1322,84628054382817771843166227),(1323,9408956476415150063646),(1325,1866199586674829221239357094174740),(1327,1148536666665377993),(1328,7261716721353962852079568195223653),(1331,999917878961954963),(1333,767558489956262898957153460249),(1334,1117009261793714201),(1335,13134644787616139747396),(1337,1040453574210543817),(1338,999917329072070806),(1341,267898914757487425874477988433085196714621089008336926),(1342,140202632290476),(1345,106113140523036),(1347,107598235323386772811522116),(1348,9408974489713611079710),(1350,1040449725718405270),(1351,954848886466486293),(1356,2941239),(1357,108202919607636520111366182),(1360,9297978721614351212598),(1366,16913006689),(1367,131407076245695),(1368,140203169398990),(1369,65289669010057028514799751),(1372,16913006713),(1373,1148538315999994054),(1377,17047691432),(1379,102762421346446116274118676),(1380,1603340847884836900),(1381,16912810105),(1383,138548666638360),(1386,12886278269),(1387,14020088505352483135548),(1390,999917878961954969),(1392,16644374625),(1393,66498890031625530464845957),(1399,126455112474729),(1402,15033761917),(1408,99135754527523827859267601),(1412,3088695),(1417,7121132315977137430549),(1418,84628054252211733247762454),(1426,140202833617055),(1428,119687567270473414545522717),(1429,869294793909076022),(1430,1144020418492874848),(1445,93696104730988573517668377),(1448,1148544913069760719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30620180d309f5 0x302069c4c3097d 0xe8c4f4410b8966 0x67455885d906ca) (w 0x277c20a8628825f 0x217c074812f092a 0x202c3cc85a90216 0xb6423e8b25010a)) (q (w 0x142c281630b16 0x21740b987770ac6 0x14a406988250b12 0x132c36440858102) (w 0x266404882571016 0xf2401780b702c6 0x103421d88f910be 0x5cc42e8777010a))) (q (q (w 0x219c06988250b12 0x20428385290a4a 0x8840a184c30b5a 0x17943c4408182c6) (w 0x2462f28162810b 0x14ba040c5850101 0x2de00285b50b0e 0x1b32069c4650ba9)) (q (w 0xfdc360891112e2 0x3642d3831d0792 0x115421d87450faa 0x1f6c3e880b7081a) (w 0x1f4c0b4878d000a 0x162410140b78b12 0x50e1578a34825f 0x162c050812f095d)))) (q (q (q (w 0x297c27e412f8476 0xd3413487448293 0x4bc1e487c90692 0x162c05081490faa) (w 0x1f4c00282db09f2 0x1f6429e84510b12 0x2b0c4e980b70b0e 0x56205bc9d315ea)) (q (w 0x185a097c6110c9a 0x16a40d282ed1532 0x57e2848a6e82b7 0x40a0c2c0b715c1) (w 0x67653a84330186 0x2b2a0e7c0211595 0x76e05b87e10b1e 0x80e0c281730fad))) (q (q (w 0x1f22110c59f0a05 0x1f8427c8221039e 0x73e0c287d7016e 0x10e419689db0375) (w 0x73c28380b115de 0xc421487d50966 0x1f9405b87e10002 0x1d1416d84530406)) (q (w 0x60c287d702f2 0x600081db0fa5 0xc62cf80d70329 0x15fc2be85bd1359) (w 0x1c0c488870b0c36 0x2b543f140b1815e 0x1f820c2c0b70b0a 0x20ddc1850c02))))) (q (q (q (q (w 0x1f840dd87cb0bd6 0x2fc1874001830a 0x24c50a40bf8892 0x66e0cd80a0830b) (w 0x282064c2250191 0x165405041bb8b22 0x65e0cb80a0839f 0x2820d0c2250341)) (q (w 0x8943d641db91e6 0x7fe11281fe8407 0x8aa120c2950141 0x8941ef422b844a) (w 0x7be0f780a084d3 0x1a138c2250685 0xadc0504007844a 0x2861f980a084ff))) (q (q (w 0x1b8a090c2250241 0x26b2112c30312ba 0x6c00c83dd0b02 0xac610e89f8852b) (w 0x1d8215bc5871109 0xfaa162c33b06e6 0x10e413542d5865a 0x230c2c7856505b3)) (q (w 0x16fc1e742e785ee 0x29c0a142f985ce 0x223412b85dd051e 0xd1c237881b0736) (w 0x1c341f284d3033e 0x11140b987850b06 0x19820a1c3990446 0x14c15e86710c32)))) (q (q (q (w 0xe6c14780a7028a 0xcac44686c91036 0x1e1442888b70b7e 0xcf4234839702e6) (w 0x1e9c0a1817b0e72 0xbe41cc8223164a 0x50e2c482e7058a 0x20cfc3bd0629)) (q (w 0xb9e19d82c58102 0xbe620a83c90781 0xc3e06180bb06cd 0x784188c1d50111) (w 0x38c1d2853702fa 0xe542f188390966 0x2b8c0118029065a 0x1ac0f58593017e))) (q (q (w 0xc1c2c48835077e 0xe64187858f106e 0x20e205fc439011a 0x2fc1b381850bc6) (w 0x163c0468835106e 0x2fe21c85890732 0x163c2f285eb1185 0x28b446241858b12)) (q (w 0x276c2c4858f030a 0xc564ed88c4830b 0x10e457189d5033d 0xcf62e388c48657) (w 0x163c05f85891092 0x10e4533839d0966 0x7c40444343830a 0xe5429b817d03aa)))))) (q (q (q (q (q (w 0xc3c22680230052 0x2340f585930d5a 0x163c1df834300d6 0x61421c83070732) (w 0x78418885368113 0x38c011802900fa 0x128c00983a502fa 0x164c2598483033a)) (q (w 0x1ac21c808d03d6 0x163c1df8343030a 0x222011c5890732 0xcf40c280bf0bee) (w 0x163c05f85890046 0xf0c0be4023830a 0x113400584ab09a6 0x1ac21c81eb04aa))) (q (q (w 0x2340098023030a 0x22ca011c3430872 0x1624458858f0bea 0x178c459407d8382) (w 0x52445a40898b1e 0x3a044c4390112 0x22c203ec46300fa 0x4a044c5890112)) (q (w 0xcac04983550086 0xe640448a8d065a 0x10e403e83bf060e 0xcbc55984088087) (w 0x7540f8802a80fb 0xa41d283950a6e 0x8c2c980930026 0xe642c7804309da)))) (q (q (q (w 0xefc183807d0b12 0x28b43da40298872 0x16242c780290392 0x54c233800a8053) (w 0xa40358a0304e2 0x4141c2842c8057 0xa401184390372 0x23b41c280108047)) (q (w 0x10e01484390126 0x8c25a802b0735 0x6e400940238086 0x113401484390027) (w 0x2ec009402b8172 0x10e401580230186 0xc3417840138052 0xa400981b907ca))) (q (q (w 0x25c23340138872 0x4c00884ab080e 0x4621c802900d6 0x1224242806b001d) (w 0x96412240118022 0xbc08e4013843a 0xa607c874a8047 0x314396806506a1)) (q (w 0xb4c41389850326 0x27642c7858d1472 0x2094217851b079e 0x201408189c50472) (w 0x166441c84b30b3e 0x632015c005106a 0x20d4412842f109a 0xd743a54043800a))))) (q (q (q (q (w 0x1f600283ce80cb 0x10c4f180b300c9 0x8e441284250ae6 0x167c2c681bb138a) (w 0x10e03e8005106a 0x8c4132802912bd 0x9f40a687710166 0x1b84270853b0baa)) (q (w 0x10c35e86b90c36 0x6ec2c6882d130a 0x15d403e85c1015a 0x209428d88050ae2) (w 0x20e42cf89c50472 0xa600288350b32 0x1d2c01582690735 0x209c50181d1019a))) (q (q (w 0x20e440284b30052 0x1441a85990b3e 0x142c783ce8053 0xa601487ca8057) (w 0x1441a82690132 0x3340158827015e 0x1441a851b080e 0x20d425982aa8087)) (q (w 0x14070407d800a 0x20e41c188248113 0x2bc0f7408d8112 0x1cb403089870136) (w 0xac4138429032a 0x3f40668005106a 0x18419940938052 0x25c0bb872c812f)))) (q (q (q (w 0x22940cd87710152 0x10a413280a5032e 0x25e00288350a36 0x271419089850126) (w 0xac41384ed0f96 0x20d4046851b0676 0x40c07e80cd000a 0x24e04488390476)) (q (w 0x278c021809b03dd 0x15406583af0422 0x20c441681231342 0x1f401588270852) (w 0x1441a851b0676 0x73a04cc911002a 0x1a7c03080990086 0x65438187090e5a))) (q (q (w 0xac4138429031e 0x20d4046851b00fa 0x40c07e80cd000a 0xc5c04488390052) (w 0x2612014c09307fe 0x27140148097004e 0x20e401588270f96 0x334046833b0112)) (q (w 0x9e11d810301fa 0x9e013895f0f95 0xbfc4d081e704a1 0x2094418882d13c6) (w 0x84407d83408053 0xf2c1e683af0766 0xbf409781ce8087 0x135c1e68043067e))))))) (q (q (q (q (q (q (w 0x181c06880748087 0x8740ac86470ca2 0x10c1ee82fd039e 0x19ec27688311042) (w 0x1a7c38189110c36 0x18cc21780e70e12 0x146c2cf818f0e16 0xa426b8005106a)) (q (w 0x1c2c319842f01ce 0x1a7c38182cf1222 0x146c2cf818f0e12 0xa64128005106a) (w 0x2bc19681cf1309 0x2c040b8872c8087 0x1c2434f842f0086 0x209428d859f031e))) (q (q (w 0x99c01480a90ee2 0xc5c1968005106a 0xa60158827100a 0x44a015c0bd1189) (w 0x244425340439276 0x2b5c1ed40619272 0x19c430d86bb0e3a 0x22626d87d480fb)) (q (w 0x2362c285fb111d 0x24e28884d50981 0x223204bc585111d 0x168c447408d811a) (w 0xbec24f877a8133 0x221c26a808102e6 0x130c2548507000a 0x1f542c2888f0212)))) (q (q (q (w 0x20a415d858910e2 0x2244468885011a 0x3fa044c88d08aa 0x2240fc408d8dc2) (w 0x84410640898132 0x29606f80388133 0x9ea056c28f014e 0x67c26940b98bf2)) (q (w 0x2f605784368177 0xcda05fc43d15b9 0xdbc21d89d50492 0xf403440c3800a) (w 0x2d4112403d92f6 0x24440ee8218816b 0x12cc04a80ba8197 0x163439b40958872))) (q (q (w 0x24c448a40bb82ca 0x156400740e193ee 0x254177837d091e 0x3e612f822081c7) (w 0x97c214850f0441 0x2de04080b681f7 0xa7c19d80fb118a 0x424008888102e6)) (q (w 0x10a4159822081fb 0x22d400288c504be 0x22040b9829f01fa 0x1fc07181690f56) (w 0x3f608480110872 0x168a082c02f03b1 0x1d4a07ec0fd038e 0x476082858f02f2))))) (q (q (q (q (w 0x38e21c807f01c5 0x476071811d0b45 0x3f408e81790ec9 0x17ac05b876081fb) (w 0x2de19d817901fa 0xefc19683530001 0x14b208ec4390722 0xdb417241238b0a)) (q (w 0x43c31585d30cea 0x2a3c2048257019a 0x13c09181c30376 0x2dc2d286a306aa) (w 0x5cc1df83910022 0x151c08e80fd0872 0x142454c8a60821f 0x229c45882bf14d6))) (q (q (w 0x95c10e85eb11fe 0x169426180810376 0xcec2a380b701fa 0x4087811d05b6) (w 0x10e403f8048821f 0x26004809c8093 0x175c087806b0091 0x242c535409d81fa)) (q (w 0x21f447f88d1057e 0x17ac10e82570b4a 0x175413e82a10b0a 0x2740358049091e) (w 0x175c16d84c30022 0x8b2024c0b701fa 0xcec0248081038e 0x83c00040498002)))) (q (q (q (w 0x33415f804c80d7 0x132420287650a36 0x1d4c25884d30742 0x5e452687510a9e) (w 0x1362c780490986 0x91416b80410539 0x1c2433d89110d3e 0x146c0c7870b0e06)) (q (w 0x87406684250b3e 0x1d4c3ae8259072e 0x6a427f40418ea2 0x144c0c7803f0e06) (w 0xcc43b2875b057e 0x1041b4840505de 0x109439081690e82 0x1d4c258817b0456))) (q (q (w 0x1243a8875d0a9e 0x9642cf858f072e 0x5e4026849108d2 0xca42d0822a807f) (w 0x13cc05a803d0a76 0x1d6c3ac82af05f6 0xe5c2e0858d0bba 0x1243a882590b3e)) (q (w 0x153c25887530eba 0x163c01f840d02f2 0x2444385861b0cf6 0x63c14d8703059e) (w 0x1d442c7875304b2 0xf60bc859f0092 0x1cfc11582770561 0x146c01e403f85f6)))))) (q (q (q (q (q (w 0xf602481790ea2 0xf4020c5850ec1 0x79c108403d82f2 0x18c405a83dd01ce) (w 0x19e449c8911059e 0x22dc12b83970cee 0x16a453582fb015e 0x17042ee88b1055e)) (q (w 0x12c427389af118a 0x159443e886b004a 0x95c2c7821d0092 0x1362c2814b007a) (w 0x106a04ec0810fa1 0x5cc54740b58b1e 0x10bc28c80b501f2 0x2d62c7804d007a))) (q (q (w 0x163c05a858d10e9 0x13840738328816b 0x62c3198911059e 0x38438587030162) (w 0x1e8442082fb0116 0x10bc2cf82570f46 0x2a1c04c40b7815e 0x2c40c580cb0a62)) (q (w 0x1c0c167891105f6 0x32e2f588aa8133 0x1c2c31980e70132 0x87404586c501c2) (w 0x2bc217859f04ae 0xf42c680b71476 0x2d40828049072e 0x1242c68845009a)))) (q (q (q (w 0x1243204099809a 0x26407c804d016f 0xf421780b5015e 0x117c0ab4099809a) (w 0x271c27083d705d2 0x14ec43180b10316 0x5fc2d0858d01b6 0x1b141cb84c30eee)) (q (w 0x1c2c33d80e1043a 0x22c38182cf1222 0x167c433842904ae 0x163c42e80af009a) (w 0x2642df82db007a 0x2ca44e340b58092 0xa5406889f511b6 0x2d42668459006a))) (q (q (w 0x1c0c0f2861b1222 0x22c36280e10e16 0xe5c10e823b0006 0x10a4433859f04ae) (w 0x26442e80af009a 0x190401e858f0092 0x21aa01ac049009a 0xf1c0248585016e)) (q (w 0x12cc53e403d816e 0x16b421280aa809b 0x22c27b885c8117 0x2a3c11587528117) (w 0x1e6c27288808133 0x201c3a9813302ce 0xbec05884e08157 0x1c0c16787990f42))))) (q (q (q (q (w 0x231453689ae8163 0x161447f886b10fa 0x130c2478071009a 0x229a05ac04905b6) (w 0x35c2c680c505f6 0x1ce447f887d081a 0x3c061807f10d6 0xb6c261817b016a)) (q (w 0x95c01e80350092 0x1cfa020c0410b1e 0x2d613e82a50562 0xfe3ac8173007d) (w 0x244424785d50a8e 0x2d43a88703059e 0x16c4385861b0ea6 0x167c024858f0116))) (q (q (w 0xfa05bc259007a 0x121c2ea80d30a92 0x1d4c05a80b7001e 0x1c2c30d80350ea2) (w 0x16c438182cf1222 0x964024858f0116 0x32a01fc03d0b3e 0x13840388547009a)) (q (w 0xf8423485d50a76 0x1c2c30d88d104fa 0x244405783dd0afa 0x9642d88703059e) (w 0x1e8205ac03d0b3e 0x152407c8b010176 0x14ec27080b501a6 0xf74234857d0baa)))) (q (q (q (w 0x1c0c167891107c2 0x234413e87090d3e 0x1c2c01f80af0c36 0x1242c7808b0b62) (w 0x10401e859f04b2 0x2de0b487a0816b 0x1754069854901f2 0x2bc01a800f090e)) (q (w 0x186c01f88d104fa 0x163c04585b10e16 0xf42cf82590092 0x139405b40bb8082) (w 0x175402685471156 0x19ec05d848f00e2 0x186c01f88d104fa 0x163c04585b10e16))) (q (q (w 0xf42cf82590092 0x3e405840b78082 0x167c2d884d7015e 0x2d43cc40b184b2) (w 0x5a405884df01f2 0x186c057899f016e 0x163c04585b10e16 0xf42cf82590092)) (q (w 0xc7a01fc041007e 0x6c40558071009a 0x16c4385867b007e 0x1042cf82590116) (w 0x163c01e80350092 0xbc082855a806b 0x163c01a81f5006a 0x1d82017c1bb02f2)))))))) (q (q (q (q (q (q (q (w 0x6aa01ac4f7004a 0x23435c403d81be 0xfe56382fb0a1a 0x1d9401085ef0ead) (w 0x17943b24041859a 0x1043b182cd0093 0x2360da80008083 0x2032019c50d0065)) (q (w 0xbd43c340ab9542 0xa441540b187ea 0x10e05780428053 0x6ec13f82bb0f81) (w 0x17ac44d40b582f2 0xe441c68354816f 0x30e2f5889e8177 0x214a062c5ff0169))) (q (q (w 0x2065c0ef01ee 0x17e40ed40d1838a 0x226a05ac0b5018a 0x12943cf40c58172) (w 0x164c45340d3892e 0x3be120800081b7 0x228207bc13710e5 0x1405a858705e6)) (q (w 0x1e0207cc4110792 0x3e600280f902d6 0x42407c813b0001 0x89c43040f9800a) (w 0x2062fc80010102 0x1acc46a81bd0331 0x3e41e480b31346 0x3f605a80810822)))) (q (q (q (w 0xb442c389eb0f41 0x3a415880fd047a 0x66424a86c91656 0x1acc30d88d50dce) (w 0x11f44d188e70d7a 0xf2405a828f0166 0x17e4040841101f2 0x1e22074c5f91506)) (q (w 0x2a0c074816b0bde 0x3f637c800081f3 0x161c45580930589 0x142f2889f116a) (w 0x17e405a80f901d2 0x3e62fc8b2c81d3 0x22543be80931125 0x2d407c810b02d6))) (q (q (w 0x20419d8443000a 0x3a404485f90b0e 0xce2040c5e50b5a 0x204074c5850bde) (w 0x2b1c24a891281f3 0x14a443689670182 0x1cec05983bb0002 0x5ac0ba87870162)) (q (w 0xce41e98005016a 0x231c2c388a90b6a 0x2242c2844301f2 0x20604085ad0046) (w 0x9e2060c4f50001 0x254207cc5850102 0x20409b808105b6 0x43e2fc80f8820b))))) (q (q (q (q (w 0x21cc2f2810b1101 0x414044844f021e 0x40028109044e 0x16242d6808101f2) (w 0x3e604183088103 0x74c119857f03d1 0x24dc524410582aa 0x18e0578062821f)) (q (w 0x8a08ec49912d1 0x17fc05c412385f2 0x4ce58980b4825f 0x1a209bc5090631) (w 0x12f453940698b3e 0x4e2cf80128277 0x2ac20a4c5e50045 0x1434067414d800a))) (q (q (w 0x54e20a82c2819f 0xc205ec4270179 0x4843a44031885e 0xf2420882628243) (w 0x55617d80230a1a 0x20abc2130001 0x85c00041598326 0x59e293800082cb)) (q (w 0x20bbc5230001 0x72c000406d80da 0x5f60ae87a88003 0x5c33685810c71) (w 0x64200bc0190036 0x20441740198bae 0x12a00dc0050eb6 0x21ac4468293063a)))) (q (q (q (w 0x2360468a008097 0x1d420c2c2db05c5 0x843a4418d939e 0x17d42c7889c831f) (w 0x10a40cac8730327 0x66e3008954832f 0x1d5a087cabb021d 0x6520cbc1970336)) (q (w 0x26fa0cac861084a 0x204415819b8b0a 0x3f20cec1971136 0x65c44d81a9881a) (w 0x280452f82c08357 0x226a0d8c0051382 0x109c43981b58b12 0x6743ab81ab10c2))) (q (q (w 0x180444d4197832e 0xfe43e1419b8336 0x66c41580811136 0x226c0368194833b) (w 0x6560cd882b0102 0x21840bb832d021d 0x2d440c98873084a 0x20ac040889b081a)) (q (w 0x43e0ca819d0336 0x6ae04087c31135 0x18744b182730485 0xf5406685410146) (w 0x1b8438881251592 0x135400a802d0cea 0x224c0d086690cde 0x59c12c821d028e)))))) (q (q (q (q (q (w 0x3440008811030e 0x1ac102827d0496 0xb1c1fe85db0402 0x5843cf8897108e) (w 0x1df4059850f0b36 0x10944308a5f016a 0x2254040889b10e6 0x20ac0ce8195021e)) (q (w 0x60cd840d032e 0x1b9c370821f11ed 0xc5c48a86690cde 0xb341aa81871022) (w 0xe4c1c5889303ee 0x16342a583fd071e 0x7540ab80710546 0x6ac1b08a490002))) (q (q (w 0x2cc212886114be 0x65c3be840d10e6 0x166c0ca819d016a 0x226c08788950a1e) (w 0x64c0cd882b0102 0x66c41580811136 0x16240c9889a8003 0x10a42138904821f)) (q (w 0x43ab810f10e6 0x6a44304001881a 0x43e214889b084e 0x21cc0da80010185) (w 0x20405b40c3821e 0x227c41580c30eae 0x452240b78002 0x161444e4001816e)))) (q (q (q (w 0x17ec0d3889c8187 0x15140c484e2821f 0x22742c68656828f 0x2c244fb41678bea) (w 0x2044034c0cd00d2 0x1774364840b055e 0x14120c9c3f90002 0xcb400981a302ee)) (q (w 0x6043ab401387f2 0x19ec00980cd01ae 0x1e7c00089f70e16 0x4e1fc81bb1476) (w 0x59c009808d1021 0x17d444e85eb113e 0xf42009c6011056 0x417d813304ba))) (q (q (w 0x163c43941819126 0x163414c8181032b 0x1cd40b7877c8303 0x1d5c06b8031162a) (w 0x18cc48882cf0302 0x9644fb870b0e06 0xfe451d879f0002 0x21840dd808d1022)) (q (w 0x17ac44f81670026 0x17d444e86011056 0x17641d381928027 0x227c1fc81bb097a) (w 0x20ac2fa889d0bd6 0x45a0c0c1670c02 0xb1c038854b02ae 0x4cc07081870402))))) (q (q (q (q (w 0x6ec000858f10e6 0x29240b386011056 0xfe400983610302 0x17ac44f85f5113a) (w 0x1df4059819481c3 0x38413e82a50462 0x8744fb870b0c36 0x22740dd800104b2)) (q (w 0x59c300882b0bea 0x2704189824a81c3 0x20ac0708811059a 0x17d444e83f90c02) (w 0x38600985eb113e 0x163c129806310e5 0xb344e083fd040a 0x22540dd82650b36))) (q (q (w 0x2bc08288d080c7 0x163c2c688731126 0x2d2c58a82b9057a 0xb3c031881101ae) (w 0x1c0c33d86330c36 0x1d5c13288eb0e16 0x22542cd81bb01c2 0xfe451d879f0026)) (q (w 0x17ac415889d113e 0x444b86010bea 0x61c068401382ce 0x4e2ff801280c7) (w 0x3862478487001d 0x416416802f1181 0x153413280210a7d 0xbc3a441178026)))) (q (q (q (w 0x106009853f0082 0x167c41780211029 0x5cc41341338b36 0x1044c380af151e) (w 0x10f44ee80cd022e 0x180426981bb081a 0x69c10a89d90966 0x10f408541578026)) (q (w 0x59e00981a7042a 0x137c01780210241 0x244416783e1130a 0x23ac54787030c1e) (w 0x22c3008013022e 0x12cc2c681050376 0x4cc0ab849108d2 0x13f41d183a70c02))) (q (q (w 0x59c020811b05de 0x4c0d3821513b2 0xbc010880c8243 0xe3413a4133904e) (w 0x1fc269800b0e9e 0x5e424680f3017e 0x133c07089d9087a 0x167c0ab400b8966)) (q (w 0x130c0138029100a 0x133c070858d108a 0x4cc090800b0082 0x69c10a89d90c02) (w 0xeac043407f8026 0x27440bd880b133a 0x211403f802f0042 0x22c259858d020a))))))) (q (q (q (q (q (q (w 0x2c02080af022e 0x180409981210376 0x8544ec82ef040e 0x102a03fc013034e) (w 0x9c014880500d2 0x5ec1e240278986 0x1fc013804d00e2 0x2114005808b0082)) (q (w 0x133c07081bb0b1a 0x12cc30081330242 0x69c10a89d9055e 0x69c10a80e30026) (w 0x8403940278026 0x9c00982ab005e 0x185403d40278b1e 0x4fc0a0812d003a))) (q (q (w 0x12cc0eb822e803b 0x10611b83e48053 0x21b2026c0271571 0xd2a034c0270bea) (w 0x1cea039c0270bea 0x5a43d4803102f6 0x3743b1881d04be 0x134013817900d2)) (q (w 0x1b24018c5f50026 0x28b403984b3009a 0x2b3a03dc013004e 0x5e4026407f804e) (w 0x10c408540878026 0x9c51680130117 0xa2440e40bf80f6 0xfbc47585f51166)))) (q (q (q (w 0x153421780bf042a 0x9c516808700fe 0x282034c11b00d2 0x1a404580878bea) (w 0x1ec0138a2d0026 0x177c1d3802880d3 0xa625984310902 0x130c3c382ad11e9)) (q (w 0x13416d80270026 0x4c02681730bea 0x4c0bc807f0736 0xb340148215009a) (w 0x134009811b00d2 0x1a603d8027145a 0x1ee25d840f001d 0x28b4018808d00d1))) (q (q (w 0x28b2018c04d004e 0x28ac46c4069804e 0x276c40e859f01ae 0x12cc43f87a907da) (w 0x9c039807f0bea 0x4c026817902d2 0xab42c988568117 0x1fc2fa87a90f0e)) (q (w 0x5e40b48173004e 0xc40088215009a 0x22e034808b0026 0x207407d82d51165) (w 0x5cc3c380a913b6 0x17d421c887f11ea 0x4c261807300fe 0x22c05a803105b6))))) (q (q (q (q (w 0x1360348027009a 0x440458027010d 0x4e0098031009a 0x9e15c82bd03a5) (w 0xb3407582a50401 0xc424587a88063 0x1a60c78762809b 0x1372039c3010f5d)) (q (w 0x51c4fe407f81ae 0x22e0ce8756810f 0x2aec09d8937001d 0xcb40bb806d0882) (w 0x286544881c801f 0x93a054c9810ead 0x40c12740bf8202 0x8c412d823281bb))) (q (q (w 0x28405f87a881c3 0x36a050c81d118e 0x1a9a05fc8b10a12 0x46419f847b0636) (w 0x36e316869b14aa 0x12cc26984c90299 0x181425f40eb8876 0x21623e808481e7)) (q (w 0xb6c1e780f30c75 0x26c458040fb81e6 0x1ce205ec261017a 0x2f617d80bd02e2) (w 0x21ac01a88a707e2 0x23143b080950b1a 0x181444d80fb0be2 0xb6c1e780f308d2)))) (q (q (q (w 0x3cc44d816d01e6 0x1bc4d040358c0a 0xb74089856d019a 0xdac341862d0d36) (w 0x21ac01282af0296 0x163c04a89d910fa 0xf3c0538261050e 0x11a43b085f1118a)) (q (w 0x1e14302889b05b6 0x2aba01ac0f3006a 0x27641f5800b074e 0xf3c21e84b30bb2) (w 0x226c01a85f1118a 0xd616d860501e6 0x209c4158473106d 0x22cc239887680df))) (q (q (w 0x3ce4a68752812b 0x161407dc5ef0669 0x40e2c4806e8203 0x6c2082c34f1101) (w 0x7f41084113887e 0x4441e880d50ae6 0x1a6431989110dce 0x17458086a10d36)) (q (w 0x13439d84d50a12 0x11cc51788a910da 0x4744e58471015e 0x60c06e80150226) (w 0xf9c11d816f059a 0x161c00280950162 0x382026c589020a 0x36c46c80d59272)))))) (q (q (q (q (q (w 0xedc0be80d702b6 0x22a443684d50a12 0x2bc2398a2f1176 0x4744e5846b08e2) (w 0x87412b85a90182 0x161c02680030156 0x162405880950272 0x3ca001c0050206)) (q (w 0xd42c280030b12 0x340f940038202 0x2254286816f0e6a 0x161c44982fb000a) (w 0x11f43be80c110c2 0xce42c48873015e 0x20ac05b87570b0a 0x226a001c0350006))) (q (q (w 0x13600180198032 0xec13681fb0a71 0x9c0a8814f047e 0x267c0bf81890b52) (w 0x18ac49c863f0cea 0x35c03f80430c5a 0x2340184027843a 0x95c26280268063)) (q (w 0x16fc45b80311036 0x20d423a87850296 0x1344628a3b0f4e 0x226c2c7887d018e) (w 0xc3b08035106a 0xe001889b0f76 0x145414082bd1251 0x35c1b183750072)))) (q (q (q (w 0xdd41468038804f 0x9e06b8363004e 0x8601780211035 0x1ed2017c2fd00b5) (w 0xc01a88350042 0x164c13880408077 0x276c0b484d30012 0x21f400884310392)) (q (w 0x230c234878508fa 0xd441a84b30042 0x20d401d81730006 0x3d2004c003006a) (w 0x16240b18173010a 0xc00480eb0b0a 0xbdc004401188d2 0x4441c85e50006))) (q (q (w 0xc00480eb006a 0x19743a9400388d2 0x460b587848013 0x226c461892508ea) (w 0xee0018035106a 0x42020c16b1069 0xc44d803b08ee 0xc0bc8035106a)) (q (w 0x1ba008c035106a 0x20401a85890b0a 0x24201dc0030022 0x11a407588390b0a) (w 0xc008803b0102 0xec42634003806a 0xc0436d84950cce 0x18cc2ee82090796))))) (q (q (q (q (w 0xaf44d28a410086 0x296c06b807f055e 0x1e9c43e80c70296 0xc4628a3b0b1e) (w 0x8740538851116e 0x226c3c285ef04ae 0x4644d87bb0ec2 0x206c44d808d0321)) (q (w 0x7c4cf40118022 0xa2c49c867513fa 0x2904316862b079a 0xaf415c89a50086) (w 0x1e9c52d80d7162a 0x108c2f788c51476 0xc10e8257124a 0x22c40538851116e))) (q (q (w 0x6422e88c4803f 0x226c3b0801f1036 0x226c3dd80110f0a 0x18b415e80d48023) (w 0x28ec3d3807f14b6 0x87412b8019118a 0x4e416d88b70006 0x2bc44d80c70b7e)) (q (w 0x1d84008858f10fa 0x17bc01888c4803f 0x4444d801f1036 0x226c1ab889b0f76) (w 0x23416680288023 0x95c0d983ac803f 0x206a014c28f014e 0x7240668029003e)))) (q (q (q (w 0x17940bd88c506b2 0x4401088c30ec2 0x295c2ee401f8f0a 0x7f432a807501ae) (w 0x39c01782d70c22 0x1ba435d85670ad2 0xf3433b862d0d36 0x19c403e85730afa)) (q (w 0x95c158832700c2 0x29c42888b7043a 0xbe2f288c5051e 0x8446185e50629) (w 0xbc40d40318022 0x179446284b30062 0x1e1400f887d14da 0x8446187610006))) (q (q (w 0x20d40b9886b0022 0x9ac462401f8022 0x20d401088c30bca 0x7e008801f0872) (w 0xb6c2bb402f8be2 0x6bc16e4031803e 0x290c341861b00aa 0x28fc17d836b0d7a)) (q (w 0x27644928a6d055e 0xc01788c50b1e 0x9840088851116e 0xa1c3b080a710d6) (w 0xf3c453801f0f0a 0xc600f82db0062 0x163c43e8a6d0179 0x442c688a707e2))))))))) (q (q (q (q (q (q (q (w 0xc44358761003e 0x7e00f82db079e 0x7c01782d91189 0x125408f40118022) (w 0x1b5c4d08317098e 0x2b1c35c89110d3a 0x2cc210858d114e 0x1e140088003124a)) (q (w 0x1eec44d886b076e 0x297c558401f9136 0x1ac1028062805f 0x9f44e885db046a) (w 0xe2c03885d5058e 0x100418580bb06aa 0x4403684410196 0xb40d04031868a))) (q (q (w 0x754035820501a2 0x9ba016c5db07fa 0x19a433786e70dc2 0x270a01ac4d50a12) (w 0x1b7432286e7008e 0x82201dc5a90dca 0x8f4072861101f2 0x13c437886451386)) (q (w 0x3fc2b585610606 0x8d4119803b09c6 0x135428480b3006a 0x23c51485a9043a) (w 0xe2c0c381590192 0x78c038870701a2 0xb1c0df82df05c2 0x1ce4101802d055e)))) (q (q (q (w 0x214445b8175024a 0x22c41e9806d0f0a 0xb640d8379114e 0x4ac03b83231465) (w 0x4fc0a086610252 0x18642ea82ed04fa 0x19c439c838b0dce 0xc2c05d83550cd2)) (q (w 0x1004018801500ce 0x206c10e802d0196 0xbc24a83450a16 0x1634453850909aa) (w 0x17bc462800f1162 0x5843d389250166 0x214445b800300da 0x110441a889b0f0a))) (q (q (w 0x226c3dd8011003e 0x42007c89b0c0a 0x231200ac83502f2 0x4421e85f10216) (w 0x231200fc00f002a 0xb6c2f883cf0016 0x3c00a8011003e 0x7e2f880148017)) (q (w 0x7c46280e3079d 0x3c005801505b6 0x181400880410017 0x2c008816d1136) (w 0x3ea007c5850017 0xdec007800b0876 0x46005843b001e 0x207200ac97707c1))))) (q (q (q (q (w 0x34436481a31536 0x131c0b28561092a 0x1b8436b873b0066 0x13c02e81870dce) (w 0xfc35986b91222 0x28bc45483e11486 0x2ab445985110b0e 0x7e1db80050bf2)) (q (w 0x103421a801108ae 0xb600780030016 0x1e1a017c5f91151 0x1274114816f003a) (w 0xfc39d803300e6 0x18f437083d909aa 0x244445980a100ba 0x17e400a86bd0d72))) (q (q (w 0xbc28b82fb158e 0x175c0028587036e 0xf9c12b8183076e 0x760058003155a) (w 0x10d40088457005a 0x46007800b081a 0x10d400880af08ad 0x3c4c040118016)) (q (w 0x13a2008c011005b 0x46008802f801e 0xbec1f0894102bd 0x161444e82850063) (w 0x2184439889503fe 0x103400280030022 0x46005843b086a 0xce00585850825)))) (q (q (q (w 0x7a01ac0af1395 0x162401a8457003a 0x10ac019800b0006 0x145c450401d801e) (w 0x74016401f8a22 0x1624005401d805e 0xbe4b28338805b 0xce05784270061)) (q (w 0x198c2f288811156 0x12419c80050b0e 0x7400783390006 0xc201ac02d0016) (w 0x2254439889303fe 0xcc416403b8002 0x42c01d4033904e 0xb401a80050b0e))) (q (q (w 0x2c001800f0672 0x2182001c01d0022 0x740058003013a 0x3e0408aac8007) (w 0x2042c2802f0b0a 0x1712008c0030016 0x161426183390102 0x110c00280110216)) (q (w 0x2a001c0030016 0x2232001c0030182 0x13ba005c0030056 0x2314005889b0042) (w 0x9ec446400b906a 0x2a00ec0030023 0xe2005c8c50be2 0x223406f8293014e)))))) (q (q (q (q (q (w 0x5cc3c2402b8006 0x1d8440d802b005b 0xac147802c8057 0x4bc44d801d106a) (w 0x22c2015c003111a 0x20d4015800b011a 0xc062888c805f 0xe63648834806b)) (q (w 0x93201dc02b0016 0x164c45389eb0346 0x1e9c02586c30dda 0xd401d84950972) (w 0xbc001888d0ec2 0x2c01582cd10d6 0x5cc503402b906a 0x2c943d380d911ce))) (q (q (w 0x21f4057812f1136 0x21ac00e802f0056 0x2c3b08003111a 0x2e4446402b906a) (w 0xa3c022402f8006 0xfa404d878500f6 0xac3b0814302e6 0xc44681a71186)) (q (w 0xb201ac8350016 0x10540d388c3064e 0xd443e83c9043a 0x1d8412b8003111a) (w 0x5dc1ad4035906a 0x5cc3c28029009e 0x223406f8445060e 0x2bc182403b8006)))) (q (q (q (w 0x88c0cf803b10fa 0x226c01a8495095a 0x1d8440d8257005e 0x230c01588350016) (w 0xc44688b1034e 0x20d4046800a806b 0x21a01ac0351162 0xae433a86e10552)) (q (w 0x15c334866f0ce2 0xa3c014810d028a 0x26c0ad87850e72 0x50c47f817302f6) (w 0x229c26a812f1136 0x22dc4288593017e 0x95c10e84ed106a 0x223401a801d01be))) (q (q (w 0x1d84005802b0006 0xb6016889a8053 0x21f40a984150aaa 0x95c10e88350052) (w 0x1d84001888d003a 0x1c083824e803b 0x226c0a1816902e6 0x206c41a82cd005e)) (q (w 0xc005802b003a 0x11cc23e802c800f 0x20d4008800710fa 0x12e401c40118006) (w 0x17c03c81268053 0x4440a08325002e 0x36414b80a307ee 0x1e1414780290f4e))))) (q (q (q (q (w 0x8c2d388b710a2 0x235435e863d0c66 0x105405783db0d66 0x5cc001888d0792) (w 0x1c43e802f1136 0xd400e881b0022 0x1d8441a802b0676 0xc0c240078016)) (q (w 0xa9a003c0070017 0x134444d40118792 0x1e0058007005e 0x2e46180211069) (w 0x227a00bc585000d 0x1c00b8413039a 0x8612b803c803b 0xa635280df03bd))) (q (q (w 0x22ca015c00309b1 0x1452016c75b015a 0x37c01480210436 0x144418e80a9014e) (w 0x860028417005a 0xa600285f91165 0x74003800f0041 0x1400b802b0c4e)) (q (w 0x3e00b81ed000e 0x17e445485c9073d 0x2ab420b82cd0b0e 0x3c003801d0052) (w 0x1e1a007c0170056 0x3e00b800f0bf2 0x3e007801709d1 0xa3c05380010149)))) (q (q (q (w 0xa6166839e8043 0x2254000882b050a 0x43c0108811000a 0x12542fd89488057) (w 0xce401088110056 0x2184441877d002e 0x1c00e80030116 0xc08a400f801e)) (q (w 0x69c15a401d800e 0x1d8c04088368043 0x1d64040882c8057 0xc0d38036805b) (w 0x762fc801d000e 0x21cc017c44b01f9 0x1a9431689110246 0x14244ac40358002))) (q (q (w 0x224c4e0824d09aa 0x227c37382cd0b0e 0x21cc09181490d66 0x1444a85a70b12) (w 0xd641580351022 0xd42fd80c3000d 0x7404588830efa 0x3e0038003001e)) (q (w 0xada01ac589000d 0x221c01a88710126 0xc2c2888f000a 0xde001885f000e) (w 0xe600382f7001d 0x162442e841d0261 0x14c33886bb0246 0xee14780a701be))))))) (q (q (q (q (q (q (w 0x24c01ec5871025 0x202c40a8589101a 0x1c01c80050076 0x17240cc403b806e) (w 0x1417988a11156 0x28c1c0403f8792 0x2c941b18799031a 0x44039818b0b72)) (q (w 0x13542848137088e 0x219443788631332 0x1c6c01f883b10ce 0x1aec46a86e70dc2) (w 0x11f40a486b30d72 0x4d41e484150246 0x1400185890b0e 0xca008c0070212))) (q (q (w 0xd4413847d0b0e 0x140088825105e 0xec003803705ee 0xbdc0034011801e) (w 0xde04487548067 0x26447381690711 0x1d2401a80090ea6 0x1c00d80810ea2)) (q (w 0x440198003006e 0x161c0164009801e 0xd4413802d8126 0x1c00d8009104a) (w 0x2600780110066 0x1d44016c02d01e1 0x6c04080690b12 0xd401640338476)))) (q (q (q (w 0xcc41285850672 0x1c008801b0012 0xe2004c00f0986 0xb9c00480118bf6) (w 0xb2a004c00f000e 0x1734076401b8b1e 0x29ea016c31d0e5e 0x11e423685e50dd2)) (q (w 0xc400680cf01b2 0x1dfc26a853d02aa 0xb9c3bb85110b0e 0x169c3c187730986) (w 0x1cfc20a80050f02 0x16243bc80990102 0x1dec040801b0f0e 0x1dc2006c0070006))) (q (q (w 0x24007800d0022 0x142c288b28013 0x3a4010889e801b 0xabc2ed400f812e) (w 0x207433d825711ca 0xbac01486c70aa2 0x135406c849b119e 0x7c3d48419063a)) (q (w 0xce4015886d1152 0x142c7858702ba 0x442c288368023 0x25c004800d001e) (w 0x1c0178003000e 0x1c04b802301ee 0x2ab419c400d8006 0x3400382db002e))))) (q (q (q (q (w 0x220a006c00705ee 0x22a007c003003a 0x17ec0064011803a 0xb240698026802f) (w 0x2694236847904ae 0x37c02c815d0f3e 0x4423821d04ae 0x169c08481ff112e)) (q (w 0x61e48005112a 0x20442f2845d113d 0x21cc41580050002 0x24003800f003a) (w 0xc0088035001a 0x5cc0044001802e 0x3e01a88270002 0x2400181731051))) (q (q (w 0x5cc41740038002 0x2bc0164005800a 0x91c0aa803c8023 0x14008880502ba) (w 0xc00380090002 0x20b2008c00d001e 0x6e06c81550b0e 0x409c817300c9)) (q (w 0x6c332401d8012 0x7400881730bca 0x40078003000a 0x2740038009001a) (w 0x41738001000e 0x60098017000e 0x415d4003839e 0x1e009887c800b)))) (q (q (q (w 0x76a004c0010735 0x405a400d8002 0x600080ee801f 0x4600280130031) (w 0x3e41a800f0ec1 0x17c400880130015 0x462f2801105ee 0x17ec006c0130019)) (q (w 0x4400988c4802f 0x1e41da83868023 0x4f200cc54308fe 0xa4403b86130252) (w 0x27a00dc92906c6 0x155c10582bd0106 0x1a00ec2ed034a 0x17e400640078012))) (q (q (w 0xb64004c0131136 0x1cc00d400d8022 0x6e26a8509003a 0x6c1af83010031) (w 0x128425283e30506 0x18f446a86e10e36 0x1adc02b80510f4e 0x1af435986b90d76)) (q (w 0x48c4dc89df02d2 0x22341e4841501be 0x22dc19d800d0f7e 0x4240d6881b10a2) (w 0x11f4007817b0e72 0x14f441a81730f0a 0x4c004800b114e 0x360018017000e)))))) (q (q (w 0xbec1f883b90029 0x34435802506b2 0x1ce40d6878508fa 0x240bd800b02e6) (w 0x20d40078109114e 0xc00b80070026 0x80425b85dc8007 0xb3404680010012)) (w 0x4400988350006 0x5002e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4048,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1159 85),Z2214,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z305,Z4123,Z305,Z305⟩,Z1507,Z2353,Z3613⟩,⟨Z557,Z1729,(R (R Z2642 u113 113) u123 123),Z3858⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u57 Z2928 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4065,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1245 57),Z2234,Z3372⟩,⟨⟨Z463,Z4141,Z463,Z463⟩,Z1539,Z2395,Z3660⟩,⟨(R u80 Z602 80),Z1782,Z2682,Z3895⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R u57 Z3010 57),Z3973⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1363,Z2258,Z3462⟩,⟨⟨Z502,Z4161,Z502,Z502⟩,Z1573,Z2430,Z3718⟩,⟨(R Z697 u16 16),Z1842,(R u56 Z2766 56),Z3919⟩,⟨Z1022,Z2050,(R u64 Z3161 64),Z4011⟩⟩,⟨⟨⟨Z173,Z4105,Z173,Z173⟩,Z1406,(R u37 Z2287 37),Z3525⟩,⟨Z525,(R u80 Z1640 80),(R Z2562 u58 58),Z3780⟩,⟨(R u80 Z809 80),(R u37 Z1882 37),(R u64 (R u56 Z2861 56) 64),Z3937⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2143 u58 58),(R (R Z3263 u123 123) u125 125),(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1191 56),(R (R Z2220 u105 105) u123 123),Z3318⟩,⟨⟨(R Z352 u69 69),Z4127,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1513,Z2366,Z3632⟩,⟨Z565,Z1750,(R u56 Z2648 56),Z3863⟩,⟨Z901,(R u101 Z1932 101),(R u122 (R u121 Z2975 121) 122),Z3960⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1299,Z2239,Z3410⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,Z1546,Z2406,Z3666⟩,⟨Z619,Z1788,Z2693,Z3901⟩,⟨Z956,(R u101 Z1998 101),(R u57 Z3014 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1384,Z2262,Z3491⟩,⟨Z510,Z1584,(R u80 Z2465 80),Z3742⟩,⟨Z743,Z1848,Z2797,Z3924⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),Z3168,(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z181,Z4109,Z181,Z181⟩,(R u21 Z1449 21),Z2329,Z3563⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3786⟩,⟨(R u80 Z813 80),(R u101 Z1891 101),(R u64 (R u56 Z2873 56) 64),Z3941⟩,⟨(R u21 Z1085 21),Z2175,(R u64 Z3268 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2225,Z3325⟩,⟨⟨Z429,Z4132,Z429,Z429⟩,Z1520,Z2371,Z3644⟩,⟨(R Z587 u16 16),Z1759,(R u56 Z2653 56),Z3870⟩,⟨Z920,(R u101 Z1937 101),(R u122 (R u121 Z2979 121) 122),Z3965⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1311 u58 58),Z2250,Z3437⟩,⟨⟨Z477,Z4151,Z477,Z477⟩,Z1554,Z2413,Z3686⟩,⟨(R Z644 u5 5),Z1808,(R u37 (R u21 Z2710 21) 37),Z3905⟩,⟨Z969,(R u56 Z2019 56),(R Z3076 u58 58),Z3985⟩⟩,⟨⟨⟨Z146,Z4097,Z146,Z146⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2266,Z3498⟩,⟨Z515,Z1589,(R u80 Z2476 80),Z3752⟩,⟨(R Z749 u16 16),Z1856,Z2806,Z3928⟩,⟨(R u21 Z1053 21),(R u57 Z2080 57),(R u122 Z3201 122),(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z192,Z4114,Z192,Z192⟩,(R u21 Z1461 21),Z2340,Z3569⟩,⟨Z544,(R u101 (R u65 Z1692 65) 101),Z2615,Z3792⟩,⟨(R u80 Z818 80),(R u101 Z1896 101),(R u57 Z2920 57),Z3946⟩,⟨(R u85 Z1106 85),Z2191,(R u64 (R u56 Z3273 56) 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4060,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1230 u120 120),Z2230,Z3337⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4136,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1532,Z2388,Z3652⟩,⟨(R Z591 u16 16),Z1770,Z2661,Z3877⟩,⟨Z924,(R u37 Z1969 37),(R u57 Z3000 57),Z3969⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1335 u89 89) u92 92),Z2254,Z3454⟩,⟨⟨Z489,Z4157,Z489,Z489⟩,Z1565,Z2418,Z3712⟩,⟨Z671,Z1817,(R u101 (R u85 Z2742 85) 101),Z3915⟩,⟨Z980,(R u56 Z2030 56),(R u57 Z3111 57),Z3997⟩⟩,⟨⟨⟨Z154,Z4101,Z154,Z154⟩,Z1398,Z2270,Z3519⟩,⟨Z519,Z1600,Z2548,Z3763⟩,⟨(R u80 Z804 80),Z1869,Z2849,Z3932⟩,⟨(R u85 Z1064 85),(R Z2138 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z262,Z4118,Z262,Z262⟩,(R u85 Z1487 85),Z2346,Z3578⟩,⟨Z548,Z1724,Z2627,Z3833⟩,⟨(R u80 Z822 80),Z1905,(R u57 Z2924 57),Z3950⟩,⟨(R u21 Z1140 21),Z2195,(R u64 (R u56 Z3278 56) 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4049,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1166 85),(R (R Z2217 u105 105) u123 123),(R u64 Z3283 64)⟩,⟨⟨Z308,Z4124,Z308,Z308⟩,Z1510,Z2354,Z3615⟩,⟨Z558,Z1732,(R Z2643 u113 113),Z3859⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R (R u57 Z2929 57) u58 58),Z3955⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1251 57),Z2236,Z3375⟩,⟨⟨Z465,Z4142,Z465,Z465⟩,Z1541,Z2399,Z3661⟩,⟨(R u80 Z604 80),Z1784,Z2683,Z3896⟩,⟨Z936,(R u101 Z1987 101),(R u57 Z3011 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1364,Z2259,Z3465⟩,⟨⟨Z503,Z4165,Z503,Z503⟩,Z1577,Z2435,Z3721⟩,⟨(R u80 Z698 80),Z1843,(R u56 Z2767 56),Z3920⟩,⟨Z1034,Z2055,(R u64 Z3162 64),Z4013⟩⟩,⟨⟨⟨Z175,Z4106,Z175,Z175⟩,Z1407,(R u101 Z2311 101),Z3536⟩,⟨Z528,(R u80 Z1646 80),(R Z2563 u58 58),Z3782⟩,⟨(R u80 Z810 80),(R u37 (R Z1888 u5 5) 37),(R u56 Z2862 56),Z3938⟩,⟨Z1076,Z2161,(R u64 Z3265 64),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1192 56),(R (R Z2222 u105 105) u123 123),Z3319⟩,⟨⟨Z365,Z4128,Z365,Z365⟩,Z1517,Z2367,Z3635⟩,⟨Z567,Z1751,Z2649,Z3864⟩,⟨Z903,(R u101 Z1933 101),(R u122 (R u121 Z2976 121) 122),Z3961⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1302,Z2241,Z3432⟩,⟨⟨Z473,Z4147,Z473,Z473⟩,Z1547,Z2409,Z3668⟩,⟨Z621,Z1796,(R Z2694 u120 120),Z3902⟩,⟨(R Z957 u20 20),Z2009,(R u57 Z3015 57),Z3980⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1388 u89 89) u92 92),Z2263,Z3493⟩,⟨Z511,Z1585,(R u80 Z2468 80),Z3745⟩,⟨(R Z745 u16 16),Z1851,Z2799,Z3925⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),(R u64 Z3172 64),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z183,Z4111,Z183,Z183⟩,(R u21 Z1452 21),Z2330,Z3564⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),(R Z2590 u113 113),Z3787⟩,⟨(R u80 Z815 80),(R u101 Z1892 101),(R u64 (R u56 Z2874 56) 64),(R Z3943 u20 20)⟩,⟨(R u21 Z1086 21),Z2179,(R u64 (R u56 Z3269 56) 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4057,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1219,Z2226,Z3327⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1524,Z2380,Z3645⟩,⟨(R Z588 u16 16),Z1761,Z2655,Z3872⟩,⟨Z921,(R u101 Z1940 101),(R u122 (R u121 Z2980 121) 122),Z3966⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,(R Z1312 u58 58),Z2251,Z3439⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,Z1558,Z2414,Z3707⟩,⟨(R Z665 u69 69),Z1811,(R u37 (R u21 Z2719 21) 37),Z3908⟩,⟨Z970,(R u56 Z2023 56),(R u122 Z3092 122),Z3987⟩⟩,⟨⟨⟨Z148,Z4098,Z148,Z148⟩,(R (R Z1393 u89 89) u123 123),Z2267,Z3500⟩,⟨Z516,Z1592,(R Z2482 u128 128),Z3756⟩,⟨(R u80 Z751 80),Z1865,(R u56 Z2811 56),Z3929⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,(R u122 Z3202 122),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z193,Z4115,Z193,Z193⟩,(R u21 Z1462 21),Z2341,Z3570⟩,⟨Z545,(R u101 (R u65 Z1698 65) 101),Z2616,Z3823⟩,⟨(R u80 Z819 80),(R u101 Z1898 101),(R u57 Z2921 57),Z3947⟩,⟨(R u85 Z1109 85),Z2192,(R u64 Z3274 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1232 u120 120),Z2231,Z3339⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,Z1536,Z2389,Z3653⟩,⟨(R u80 Z592 80),Z1771,(R u56 Z2664 56),Z3878⟩,⟨Z926,(R u37 Z1970 37),(R u57 Z3001 57),Z3970⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1341,Z2255,Z3456⟩,⟨⟨Z492,Z4158,Z492,Z492⟩,Z1569,Z2420,Z3713⟩,⟨Z681,Z1818,Z2753,Z3916⟩,⟨(R Z983 u81 81),(R u56 Z2031 56),(R u57 Z3112 57),Z3999⟩⟩,⟨⟨⟨Z156,Z4102,Z156,Z156⟩,Z1400,Z2271,Z3521⟩,⟨Z520,Z1606,Z2551,Z3764⟩,⟨(R u80 Z805 80),Z1870,Z2850,Z3933⟩,⟨(R u85 Z1066 85),(R Z2140 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1496 u89 89) u125 125),Z2347,Z3579⟩,⟨Z550,Z1726,Z2630,Z3835⟩,⟨(R u80 Z823 80),(R u37 Z1906 37),(R u57 Z2925 57),Z3951⟩,⟨(R u21 Z1141 21),Z2196,(R u64 (R u56 Z3279 56) 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R Z2218 u105 105),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z309,Z4125,Z309,Z309⟩,Z1511,Z2356,Z3619⟩,⟨Z559,Z1735,(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1915 37),(R u122 (R u121 Z2973 121) 122),Z3958⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1288,Z2237,Z3401⟩,⟨⟨Z469,Z4143,Z469,Z469⟩,Z1542,Z2400,Z3663⟩,⟨(R Z615 u92 92),Z1785,Z2688,Z3897⟩,⟨Z954,(R u101 Z1995 101),(R u57 Z3012 57),Z3976⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1365,Z2260,Z3467⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,Z1580,(R u64 Z2438 64),Z3722⟩,⟨(R u80 Z700 80),Z1844,Z2771,(R Z3922 u20 20)⟩,⟨(R Z1036 u92 92),(R Z2060 u120 120),Z3166,Z4015⟩⟩,⟨⟨⟨Z179,Z4107,Z179,Z179⟩,Z1410,(R u101 Z2317 101),Z3539⟩,⟨Z529,(R (R Z1654 u92 92) u128 128),(R Z2565 u58 58),Z3783⟩,⟨(R u80 Z811 80),(R u101 Z1889 101),(R u64 (R u56 Z2867 56) 64),Z3939⟩,⟨(R u21 Z1081 21),(R Z2165 u105 105),(R u64 (R u56 Z3266 56) 64),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1202 56),Z2223,Z3321⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1518,Z2368,Z3637⟩,⟨Z579,Z1753,Z2650,Z3866⟩,⟨(R Z904 u20 20),(R u101 Z1934 101),(R u122 (R u121 Z2977 121) 122),(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1305,Z2242,Z3433⟩,⟨⟨Z474,Z4148,Z474,Z474⟩,Z1551,Z2411,Z3670⟩,⟨Z622,Z1799,(R Z2695 u120 120),Z3903⟩,⟨(R Z959 u20 20),Z2011,Z3052,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2264,Z3495⟩,⟨Z512,Z1586,(R u80 Z2470 80),Z3746⟩,⟨(R Z746 u16 16),Z1853,(R Z2801 u120 120),Z3926⟩,⟨(R Z1041 u92 92),(R u57 Z2074 57),(R u64 Z3174 64),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,(R u21 Z1455 21),Z2335,Z3566⟩,⟨Z541,(R u37 (R u1 Z1677 1) 37),Z2594,Z3789⟩,⟨(R u80 Z816 80),(R u101 Z1894 101),(R u64 (R u56 Z2879 56) 64),Z3944⟩,⟨(R u85 Z1103 85),Z2187,(R u64 Z3271 64),Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,Z1220,Z2227,Z3328⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1527,Z2382,Z3649⟩,⟨Z589,Z1763,(R u56 Z2658 56),Z3875⟩,⟨Z922,Z1957,(R u122 (R u121 Z2981 121) 122),Z3967⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4076,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1313 u58 58),Z2252,Z3445⟩,⟨⟨Z479,Z4153,Z479,Z479⟩,Z1559,Z2415,Z3708⟩,⟨(R Z666 u69 69),Z1813,(R u37 (R u21 Z2720 21) 37),Z3909⟩,⟨Z971,(R u56 Z2027 56),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z150,Z4099,Z150,Z150⟩,Z1395,Z2268,Z3505⟩,⟨Z517,Z1597,(R u57 Z2490 57),Z3757⟩,⟨(R u80 Z753 80),Z1866,(R u56 Z2812 56),Z3930⟩,⟨(R u85 Z1060 85),Z2119,(R (R Z3208 u125 125) u128 128),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z258,Z4116,Z258,Z258⟩,(R u85 Z1475 85),Z2342,Z3572⟩,⟨Z546,Z1712,Z2618,Z3829⟩,⟨(R u80 Z820 80),(R u101 Z1901 101),(R u57 Z2922 57),Z3948⟩,⟨(R u85 Z1112 85),Z2193,(R u64 (R u56 Z3275 56) 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1239 57),Z2232,Z3341⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,Z1537,Z2391,Z3656⟩,⟨(R u80 Z596 80),Z1773,Z2677,Z3879⟩,⟨Z928,(R u37 Z1972 37),(R u57 Z3002 57),Z3971⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1349,Z2256,Z3458⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,Z1570,Z2425,Z3715⟩,⟨(R Z692 u16 16),Z1822,(R u56 Z2764 56),Z3917⟩,⟨(R Z985 u81 81),Z2042,Z3129,Z4001⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,Z1401,(R u37 Z2278 37),Z3522⟩,⟨Z521,(R Z1627 u16 16),Z2557,Z3775⟩,⟨(R u80 Z806 80),(R u37 Z1873 37),(R Z2855 u120 120),Z3934⟩,⟨(R u85 Z1068 85),(R Z2141 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z286,Z4121,Z286,Z286⟩,Z1500,Z2348,Z3602⟩,⟨Z554,Z1727,Z2639,Z3840⟩,⟨(R u80 Z824 80),(R u37 Z1907 37),(R u57 Z2926 57),Z3952⟩,⟨(R u21 Z1142 21),Z2201,(R u64 Z3280 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R (R Z2219 u105 105) u123 123),Z3317⟩,⟨⟨(R Z347 u69 69),Z4126,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1512,Z2358,Z3620⟩,⟨Z560,Z1749,Z2647,Z3862⟩,⟨Z883,Z1931,(R u122 (R u121 Z2974 121) 122),Z3959⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1296,Z2238,Z3408⟩,⟨⟨Z471,Z4145,Z471,Z471⟩,Z1543,Z2401,Z3665⟩,⟨Z618,Z1787,Z2689,(R Z3900 u20 20)⟩,⟨Z955,(R u101 Z1996 101),(R u57 Z3013 57),Z3978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1366,Z2261,Z3488⟩,⟨⟨Z508,Z4167,Z508,Z508⟩,Z1583,(R Z2457 u16 16),Z3724⟩,⟨Z737,Z1845,Z2796,Z3923⟩,⟨(R Z1037 u92 92),(R Z2061 u120 120),Z3167,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z180,Z4108,Z180,Z180⟩,Z1413,(R (R Z2325 u105 105) u125 125),Z3543⟩,⟨Z530,Z1659,(R Z2566 u58 58),Z3784⟩,⟨(R u80 Z812 80),(R u101 Z1890 101),(R u64 (R u56 Z2870 56) 64),Z3940⟩,⟨(R u21 Z1082 21),Z2170,(R u64 Z3267 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1213,Z2224,Z3322⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,Z1519,Z2369,Z3641⟩,⟨(R Z586 u16 16),Z1756,(R u56 Z2652 56),Z3868⟩,⟨(R Z906 u20 20),(R u101 Z1936 101),(R u122 (R u121 Z2978 121) 122),Z3964⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1310 u58 58),Z2243,Z3436⟩,⟨⟨Z475,Z4149,Z475,Z475⟩,Z1553,Z2412,Z3674⟩,⟨(R Z642 u5 5),Z1800,(R Z2696 u120 120),Z3904⟩,⟨Z967,(R u56 Z2017 56),(R u64 Z3070 64),Z3983⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2265,Z3496⟩,⟨Z513,Z1588,(R u80 Z2474 80),Z3749⟩,⟨(R Z747 u16 16),Z1854,(R Z2802 u120 120),Z3927⟩,⟨(R u21 Z1050 21),(R u57 Z2076 57),(R Z3183 u58 58),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z189,Z4113,Z189,Z189⟩,(R u21 Z1456 21),Z2336,Z3568⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),Z2610,Z3791⟩,⟨(R u80 Z817 80),(R u101 Z1895 101),(R u56 Z2882 56),Z3945⟩,⟨(R u85 Z1104 85),Z2188,(R u64 (R u56 Z3272 56) 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1225,Z2228,Z3331⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1530,Z2387,Z3651⟩,⟨(R Z590 u16 16),Z1765,(R u56 Z2659 56),Z3876⟩,⟨Z923,Z1958,(R u122 (R u121 Z2982 121) 122),Z3968⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1314 u58 58),Z2253,Z3449⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,Z1560,Z2416,Z3710⟩,⟨(R Z668 u69 69),Z1814,(R u101 (R u85 Z2736 85) 101),Z3910⟩,⟨Z972,(R u56 Z2028 56),(R u57 Z3106 57),Z3995⟩⟩,⟨⟨⟨Z152,Z4100,Z152,Z152⟩,Z1397,Z2269,Z3517⟩,⟨Z518,Z1598,Z2541,Z3759⟩,⟨Z762,Z1868,(R u56 Z2813 56),Z3931⟩,⟨(R u85 Z1062 85),Z2122,Z3211,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z261,Z4117,Z261,Z261⟩,(R u85 Z1481 85),Z2345,Z3574⟩,⟨Z547,Z1723,Z2626,Z3830⟩,⟨(R u80 Z821 80),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3949⟩,⟨Z1128,Z2194,(R u64 Z3277 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1242 57),Z2233,Z3351⟩,⟨⟨Z462,Z4140,Z462,Z462⟩,Z1538,Z2392,Z3658⟩,⟨(R u80 Z598 80),Z1774,Z2681,Z3881⟩,⟨(R Z931 u81 81),Z1983,(R u57 Z3003 57),Z3972⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1362,Z2257,Z3460⟩,⟨⟨Z500,Z4160,Z500,Z500⟩,Z1572,Z2427,Z3716⟩,⟨(R Z694 u16 16),Z1839,(R u56 Z2765 56),Z3918⟩,⟨(R Z988 u81 81),Z2048,Z3158,Z4003⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4104,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1404,(R u37 Z2284 37),Z3524⟩,⟨Z522,(R u80 Z1635 80),Z2560,Z3776⟩,⟨(R u80 Z807 80),(R u37 Z1879 37),(R Z2856 u120 120),Z3935⟩,⟨(R u85 Z1073 85),(R Z2142 u58 58),(R (R Z3261 u125 125) u128 128),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4122,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1506,Z2349,Z3610⟩,⟨Z555,Z1728,(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u57 Z2927 57),Z3953⟩,⟨Z1154,Z2205,(R u64 (R u56 Z3281 56) 64),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
