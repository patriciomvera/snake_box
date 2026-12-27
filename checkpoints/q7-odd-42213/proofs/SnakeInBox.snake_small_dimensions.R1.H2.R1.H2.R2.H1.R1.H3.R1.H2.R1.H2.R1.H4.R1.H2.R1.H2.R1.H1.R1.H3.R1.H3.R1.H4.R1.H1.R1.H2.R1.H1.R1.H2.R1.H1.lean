import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 155653) (lf 91880723694654925561987088) (lf 16980353181) (lf 141304358969537)) (node (lf 113810124972175) (lf 106115557073053) (lf 62129454243941) (lf 3424599)) (node (lf 33537319477275) (lf 1035945575462789254) (lf 69826572574799) (lf 86871619387416)) (node (lf 1368103) (lf 132506252353743) (lf 8523817079) (lf 2064508))) (node (node (lf 11074183301) (lf 8855301943827497320616) (lf 140202833862875) (lf 9482770504547611443392)) (node (lf 29138736029701) (lf 106115691307167) (lf 66528037642281) (lf 3457381)) (node (lf 8191210140627843104910) (lf 1794255) (lf 140203773255855) (lf 109961632350236)) (node (lf 1044928033423917192) (lf 1810629) (lf 140754200477928) (lf 138551887888456))) (node (node (lf 7305658333200028598407) (lf 3557105689) (lf 1585320401323032608) (lf 3211559)) (node (lf 1237015) (lf 869299194305052832) (lf 136905372803241) (lf 3408249)) (node (lf 53330676293649) (lf 14832738445) (lf 141303419314385) (lf 126454441230366)) (node (lf 15906250925) (lf 2040033) (lf 14020088513050675347516) (lf 136354743648356))) (node (node (lf 92919001391241) (lf 68723570860061) (lf 1892455) (lf 3227975)) (node (lf 2214797321) (lf 1026932878649892996) (lf 139104396091621) (lf 3441023)) (node (lf 8265006124671490523280) (lf 16040845519) (lf 2023651) (lf 109963242962996)) (node (lf 11879702671) (lf 68725987057755) (lf 14093884496544365527102) (lf 11879702671)))) (node (node (node (lf 1204359) (lf 106114751783057) (lf 69825498701915) (lf 141304224751857)) (node (lf 113811198697607) (lf 139100905971885) (lf 62129454243913) (lf 3440987)) (node (lf 6936696433977169445004) (lf 12101424440460528091144) (lf 13503521126143398363182) (lf 109961363914776)) (node (lf 127005338443943) (lf 132506252353737) (lf 8523800663) (lf 125357211287616))) (node (node (lf 1543577607) (lf 102266662445202) (lf 140202699579599) (lf 3293443)) (node (lf 10537312403) (lf 140200551768223) (lf 136904835916005) (lf 3457383)) (node (lf 53328528793629) (lf 7315529805) (lf 62129856946257) (lf 126454307012636)) (node (lf 1433773) (lf 1761367) (lf 8389615675) (lf 131955757547606))) (node (node (lf 40133852209157) (lf 8120705065) (lf 15436906723) (lf 3162411)) (node (lf 47830836371475) (lf 1153027620231053472) (lf 9150634525732254580904) (lf 3506553)) (node (lf 88521357598865) (lf 7449747535) (lf 9445818464106941382832) (lf 1376296)) (node (lf 12684992653) (lf 2039961) (lf 14020088509751603462204) (lf 136354877866086))) (node (node (lf 7379382255801213173892) (lf 68723570810909) (lf 108203214782563847118569510) (lf 3457353)) (node (lf 10805780617) (lf 47833655336967) (lf 139104396091565) (lf 85771570872336)) (node (lf 10773132750418941878276) (lf 53331750412361) (lf 2056403) (lf 131953475846196)) (node (lf 16040452263) (lf 53332555702301) (lf 140203773386943) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 97318390276241) (lf 53332690001951) (lf 141304224686273)) (node (lf 7674638256168252850316) (lf 1564735) (lf 57731273269289) (lf 3375457)) (node (lf 1302559) (lf 13490512009) (lf 132507192058063) (lf 131951596797976)) (node (lf 126455515504774) (lf 8855446076609906933904) (lf 17114783975) (lf 138551351017536))) (node (node (lf 10134560903) (lf 103366241173668) (lf 8265145767599913156766) (lf 3522821)) (node (lf 10537345173) (lf 1581121) (lf 132506789404841) (lf 3285391)) (node (lf 53330676293663) (lf 14027432133) (lf 13577312605488510992464) (lf 139648446742556)) (node (lf 1417261) (lf 12618104419007622332438) (lf 16980599003) (lf 125359358771296))) (node (node (lf 40134926082057) (lf 8254906427) (lf 107598678076773038304034852) (lf 3178801)) (node (lf 118207768879239) (lf 55530236715013) (lf 68727060930661) (lf 3375485)) (node (lf 88521223381137) (lf 7449731087) (lf 958547) (lf 123156577386536)) (node (lf 3288719399) (lf 1117015867253129368) (lf 1153060609606910140) (lf 138554572243056))) (node (node (lf 112710479126669) (lf 106115557187741) (lf 127008828350631) (lf 3244363)) (node (lf 102815008792731) (lf 12027736550504854511622) (lf 139104127393965) (lf 109960827043856)) (node (lf 125906229469349) (lf 62127843418185) (lf 1728691) (lf 1572928)) (node (lf 8781505959783715618958) (lf 12839492372788972978204) (lf 9445881521099197104318) (lf 8781505959783715618958)))) (node (node (node (lf 11074084997) (lf 106114751733905) (lf 69825364451415) (lf 141303956119745)) (node (lf 7748434236364146507923) (lf 69823216705567) (lf 66527500738633) (lf 3490145)) (node (lf 122606218076311) (lf 8560226109437932765320) (lf 132507191861423) (lf 86871887822876)) (node (lf 128104447385737) (lf 5839151123) (lf 2039929) (lf 125357748158536))) (node (node (lf 13355835527) (lf 103366241058964) (lf 1585320401457348688) (lf 3473689)) (node (lf 99516339626117) (lf 106115557105825) (lf 132506789388489) (lf 3457393)) (node (lf 53330676293661) (lf 14832738501) (lf 141303419363565) (lf 109961766567966)) (node (lf 4094009381) (lf 1761481) (lf 1144052860663316666) (lf 138553498501216))) (node (node (lf 110512261111943) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3350935)) (node (lf 963857191810515078) (lf 15369576645) (lf 68727060930605) (lf 3506557)) (node (lf 106113677861009) (lf 16040730831) (lf 1007715) (lf 136350717116456)) (node (lf 7449468967) (lf 14832853147) (lf 2089087) (lf 139654889193596))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 9076843046387410583718) (lf 3359055)) (node (lf 981886983952629915) (lf 127008023044231) (lf 1957999) (lf 131951059927056)) (node (lf 125906229436549) (lf 62127843385361) (lf 8121131061) (lf 1867876)) (node (lf 62125695688721) (lf 15101304989) (lf 141304359002353) (lf 62125695688721))))) (node (node (node (node (lf 141838207991812) (lf 106114751783081) (lf 9298167940976811278492) (lf 141304358904033)) (node (lf 113811198713999) (lf 139101174472877) (lf 66527500755045) (lf 3473751)) (node (lf 51129505521685) (lf 1646665) (lf 69826572574767) (lf 98966247473176)) (node (lf 56627600613383) (lf 132505178595473) (lf 8121147495) (lf 2080894))) (node (node (lf 13221798021) (lf 8855234388183685070992) (lf 140202833862871) (lf 3195139)) (node (lf 99516071190675) (lf 140200686117039) (lf 62129453998121) (lf 3506533)) (node (lf 8191210140627843072142) (lf 14631420108) (lf 1080995317645164718) (lf 117658213859356)) (node (lf 1044931881915957384) (lf 1810581) (lf 2056315) (lf 139651399532616))) (node (node (lf 1122313) (lf 8120606761) (lf 1859683) (lf 3227943)) (node (lf 47830433718291) (lf 1153027620231151792) (lf 132506789159081) (lf 3424633)) (node (lf 88521357631641) (lf 15906480269) (lf 9445818464107210014896) (lf 136350046027806)) (node (lf 12684992677) (lf 1843353) (lf 14020088513050675216444) (lf 138553766936676))) (node (node (lf 110511187435657) (lf 68723839311917) (lf 108203214782563847118798918) (lf 3375433)) (node (lf 10330320810210796666888) (lf 1630279) (lf 132507057823949) (lf 3473791)) (node (lf 1351717) (lf 16040714383) (lf 2023635) (lf 123157382692916)) (node (lf 16040468655) (lf 53332555816989) (lf 14093884494345342271550) (lf 16040468655)))) (node (node (node (lf 9798992004) (lf 132504104607919) (lf 53332690034719) (lf 141304224751841)) (node (lf 113811198828687) (lf 139100905971869) (lf 62129454243881) (lf 3277149)) (node (lf 8117288054694580748428) (lf 12101532526851584983048) (lf 13503584177088541343790) (lf 123155503644696)) (node (lf 127004935774343) (lf 132505178546321) (lf 7986798679) (lf 126456722931776))) (node (node (lf 2617319431) (lf 1482805) (lf 140202699579551) (lf 3326211)) (node (lf 12147925139) (lf 864796144299262110) (lf 128108608659657) (lf 3506535)) (node (lf 35736342749209) (lf 6241755205) (lf 62129856946225) (lf 131951865233436)) (node (lf 1532077) (lf 12618104422856248672326) (lf 8523833435) (lf 136353804124246))) (node (node (lf 40134925950981) (lf 8120705049) (lf 1876069) (lf 3244331)) (node (lf 47830836371463) (lf 1153027620096835744) (lf 9150666052579047833768) (lf 3539321)) (node (lf 106113677910169) (lf 6375989319) (lf 9445818463007429755056) (lf 105564391079976)) (node (lf 15906349229) (lf 15101141145) (lf 139105067180221) (lf 138553901154406))) (node (node (lf 86321394720901) (lf 68723570745373) (lf 131407277777123) (lf 3490121)) (node (lf 720660063086346376) (lf 56630687948871) (lf 139104127590605) (lf 86871082516496)) (node (lf 99517413531813) (lf 62127843434569) (lf 2056371) (lf 136351522422836)) (node (lf 12819226767) (lf 68725987057693) (lf 9445881521099734106334) (lf 12819226767)))) (node (node (node (lf 78582687194285503361908741) (lf 132503030833321) (lf 69825498701903) (lf 141304224555201)) (node (lf 7674638256168252850312) (lf 69823350956091) (lf 66528037642341) (lf 3408225)) (node (lf 34636831121431) (lf 15638012101) (lf 132507192058031) (lf 136349643374616)) (node (lf 1384489) (lf 8855446076609772716176) (lf 17114783959) (lf 139650862661696))) (node (node (lf 11208302727) (lf 103366241173652) (lf 9371954918371161194654) (lf 3547567)) (node (lf 99516071190661) (lf 106115691421857) (lf 136904835915945) (lf 3342703)) (node (lf 35736342732825) (lf 14832771277) (lf 13577312605488510992432) (lf 98966650126366)) (node (lf 3288703013) (lf 12618104422856248573974) (lf 16980598971) (lf 126458870415456))) (node (node (lf 84122371432583) (lf 12819341499) (lf 130307766132901) (lf 3178813)) (node (lf 118208171532435) (lf 1459208065542299652) (lf 62129722662989) (lf 3391869)) (node (lf 106113677893785) (lf 100949364644900102929432590) (lf 1007735) (lf 125355600674856)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 1153060609606779068) (lf 139654083887216))) (node (node (lf 95118293049477) (lf 139101174472891) (lf 9076870068535266394310) (lf 3260747)) (node (lf 120407194837147) (lf 127007486189767) (lf 1080994217999302828) (lf 123154966773776)) (node (lf 125905424130181) (lf 62128917192781) (lf 1126035161941164210) (lf 1638472)) (node (lf 1450033) (lf 16980353243) (lf 9445881518900173848766) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 132504104607913) (lf 52232909938719) (lf 141303419248833)) (node (lf 1220629) (lf 11732417495893935505438) (lf 66527500738601) (lf 3514795)) (node (lf 122606218043535) (lf 181425459019852) (lf 140203773452495) (lf 98966515908636)) (node (lf 792726454291169416) (lf 1761491) (lf 1693419988264583272) (lf 126457259802696))) (node (node (lf 11208417415) (lf 4362510377) (lf 1585320401457348640) (lf 3522841)) (node (lf 10537312389) (lf 141300197728433) (lf 132506789388457) (lf 3482023)) (node (lf 35736342700049) (lf 15906480325) (lf 132507192107185) (lf 117658348077086)) (node (lf 7315365933) (lf 2040023) (lf 2072701) (lf 139653010145376))) (node (node (lf 92918464454789) (lf 1548349) (lf 1044961022799544484) (lf 3547567)) (node (lf 1253401) (lf 15369609413) (lf 68726792429645) (lf 3359103)) (node (lf 123708011454617) (lf 14966972615) (lf 1007699) (lf 139649252048936)) (node (lf 7449600047) (lf 14967070875) (lf 14093884496544902529118) (lf 7449600047))) (node (node (lf 87420906365063) (lf 106115557138605) (lf 9076870068535266164902) (lf 3293521)) (node (lf 981886983818403986) (lf 1035945575865450695) (lf 69826572574823) (lf 136349106503696)) (node (lf 810742502202318980) (lf 62128917192721) (lf 8389566565) (lf 1884262)) (node (lf 62126769446957) (lf 139103322218701) (lf 141304359002305) (lf 62126769446957))))) (node (node (node (node (lf 1106053) (lf 97318524493969) (lf 1826911) (lf 141304358904001)) (node (lf 96217938911367) (lf 139101174472861) (lf 57731273498697) (lf 3490135)) (node (lf 51129505521677) (lf 57729796874311) (lf 69826438291535) (lf 1245208)) (node (lf 1324083581899038726) (lf 132505178579145) (lf 8121147479) (lf 109964048269376))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 140202699612375) (lf 3227907)) (node (lf 10268876947) (lf 140200686117023) (lf 66527500509225) (lf 3359079)) (node (lf 1318945) (lf 5436448837) (lf 1144046262788145326) (lf 123155772080156)) (node (lf 1044931881915941000) (lf 1613973) (lf 8523849851) (lf 125358687682646))) (node (node (lf 40133852209159) (lf 8120606745) (lf 6913040483) (lf 3309863)) (node (lf 47830836387863) (lf 1153027620231151776) (lf 9150666052579048063176) (lf 3449251)) (node (lf 88521357631633) (lf 5436465223) (lf 8892402629997261095088) (lf 138549069316126)) (node (lf 11611185293) (lf 2040009) (lf 14020088513050138345532) (lf 139653278580836))) (node (node (lf 110512261177481) (lf 68723839311901) (lf 108203214782563847118798886) (lf 3408201)) (node (lf 10805780631) (lf 47834058006599) (lf 132507057823917) (lf 3506559)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 2023603) (lf 125356405981236)) (node (lf 12819226791) (lf 68725718605853) (lf 141304358887647) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 132503030849681) (lf 53332690001999) (lf 141304224751809)) (node (lf 6493974569610265067656) (lf 139100905906333) (lf 66527500755017) (lf 3342685)) (node (lf 8117414157133615939732) (lf 12101532530700077023240) (lf 13503584176538181550126) (lf 125354526933016)) (node (lf 127005338427527) (lf 8855446076609906966728) (lf 17114800375) (lf 131954281152576))) (node (node (lf 2617434119) (lf 103915996995749) (lf 140202699514015) (lf 3350935)) (node (lf 86321931657349) (lf 1144019871287689390) (lf 128108608659625) (lf 3309933)) (node (lf 53328528793625) (lf 7315497029) (lf 62129722695729) (lf 136349911810076)) (node (lf 1532079) (lf 12617996332616565440534) (lf 8523833403) (lf 138552827412566))) (node (node (lf 40133852274697) (lf 8120508441) (lf 107598678076773038304280644) (lf 3309867)) (node (lf 87421443301523) (lf 1613893) (lf 9150666052578913616040) (lf 3187075)) (node (lf 106113677910161) (lf 7449731143) (lf 1007733) (lf 109962437656616)) (node (lf 15906218125) (lf 16711950489) (lf 141304224522429) (lf 139653412798566))) (node (node (lf 95117487743109) (lf 95507501207548606221221916) (lf 131407277777095) (lf 3162443)) (node (lf 50029859676187) (lf 56630687883271) (lf 139104127590573) (lf 98965710602256)) (node (lf 125905692598437) (lf 62128917192783) (lf 1859795) (lf 138550545711156)) (node (lf 16040583343) (lf 68725718491165) (lf 9445881521099734106302) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 106114751766673) (lf 53332689936415) (lf 141303956250849)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 62129454227529) (lf 3440993)) (node (lf 122606352326799) (lf 13490495625) (lf 140203907735759) (lf 138548666662936)) (node (lf 92919941079177) (lf 1728595) (lf 16577781975) (lf 117661166649416))) (node (node (lf 13355786375) (lf 99517749035156) (lf 9371954918370892693662) (lf 3383707)) (node (lf 10268876933) (lf 141300197744829) (lf 128108608430249) (lf 3375473)) (node (lf 53328528777241) (lf 15906513101) (lf 13577312605488242360368) (lf 1294366)) (node (lf 4094042157) (lf 9076798001593970114710) (lf 17114816731) (lf 131956428636256))) (node (node (lf 92918464454791) (lf 16845873339) (lf 130307497435301) (lf 3309887)) (node (lf 118208171532423) (lf 1459221259950268420) (lf 62129722662957) (lf 3416479)) (node (lf 106113677893777) (lf 14027448519) (lf 974947) (lf 126455112319016)) (node (lf 7449485359) (lf 14967087323) (lf 1139548160517701820) (lf 138555109113976))) (node (node (lf 918828891648401540) (lf 103916399665309) (lf 9076870068535266394278) (lf 3293515)) (node (lf 120407194820755) (lf 127008023109831) (lf 1135039063399170220) (lf 125353990062096)) (node (lf 99517413499013) (lf 62128917192777) (lf 8389599349) (lf 1753174)) (node (lf 62125695688745) (lf 14832853149) (lf 9408965512754617893054) (lf 62125695688745)))) (node (node (node (lf 11074117765) (lf 132503030800529) (lf 69825364418639) (lf 9482770506747171700960)) (node (lf 15944596496403) (lf 106115691405471) (lf 57731139051561) (lf 3539297)) (node (lf 7010483411371519295630) (lf 1695949) (lf 140203773452463) (lf 1277980)) (node (lf 1044931881915957412) (lf 1794259) (lf 17249018103) (lf 131954818023496))) (node (node (lf 13355901063) (lf 4362510361) (lf 12986944728738600452128) (lf 3227941)) (node (lf 12147990677) (lf 141300197728417) (lf 136904835899561) (lf 3252619)) (node (lf 53328528744465) (lf 13758931085) (lf 132507192074417) (lf 123155906297886)) (node (lf 11879686309) (lf 1761433) (lf 68726792364093) (lf 126459138850916))) (node (node (lf 92919001325701) (lf 68723839311931) (lf 1062975421309026468) (lf 3178821)) (node (lf 2214797335) (lf 13758931077) (lf 68726792429613) (lf 3383707)) (node (lf 123708011454609) (lf 16040714439) (lf 811091) (lf 1474612)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 14093884496544902529086) (lf 11879702695))) (node (node (lf 113809185431687) (lf 106115557138589) (lf 9076870067985174806694) (lf 3359063)) (node (lf 981886983952621714) (lf 963883583378350214) (lf 62129856897103) (lf 138548129792016)) (node (lf 1026915284316102788) (lf 101553901283135817486237712) (lf 8389566517) (lf 1966192)) (node (lf 62125695639569) (lf 16980353229) (lf 141304358969585) (lf 62125695639569))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 53332690034775) (lf 141304358772929)) (node (lf 113810124955783) (lf 103915996946589) (lf 66528037642343) (lf 3391835)) (node (lf 121508719730843) (lf 12101532530700077023300) (lf 69826438291503) (lf 105563317338136)) (node (lf 96218610196615) (lf 132505178579089) (lf 8523800679) (lf 123158187999296))) (node (node (lf 1105927) (lf 12148170899) (lf 140202699612319) (lf 3252619)) (node (lf 99516339626131) (lf 140200551866527) (lf 132506789404901) (lf 3424615)) (node (lf 18144022470673) (lf 6241787981) (lf 1974385) (lf 125354795368476)) (node (lf 163831125229612) (lf 120960373522580) (lf 8389615707) (lf 126458199326806))) (node (node (lf 40133315338245) (lf 4362412057) (lf 15504023779) (lf 3326247)) (node (lf 47830433718279) (lf 9445602264933595480224) (lf 8855486620552901755048) (lf 3473785)) (node (lf 106113677910173) (lf 6376005711) (lf 9445818464107209818288) (lf 139648580960286)) (node (lf 15906218149) (lf 1646745) (lf 114852565098911132447113276) (lf 131956831289446))) (node (node (lf 110512261243017) (lf 68723570810925) (lf 108203214755541699262988326) (lf 3424585)) (node (lf 10268893321) (lf 56630687899719) (lf 139104396091597) (lf 83572547584016)) (node (lf 55528088969221) (lf 1712209) (lf 2056419) (lf 126455917625396)) (node (lf 11745419407) (lf 68725987057741) (lf 141304358756543) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 106114751766697) (lf 69825498701911) (lf 141304224686305)) (node (lf 7674638247921714299016) (lf 9298023808194401632412) (lf 66527500754985) (lf 3318163)) (node (lf 8117414157133615890572) (lf 12101532530700077006856) (lf 140203907735783) (lf 126454038577176)) (node (lf 95668787273862) (lf 8265082710607389065360) (lf 16712130791) (lf 136352327729216))) (node (node (lf 4764917767) (lf 99517816152213) (lf 9371954918371161194702) (lf 3449251)) (node (lf 99516339658901) (lf 1144019321196232862) (lf 136905372803303) (lf 3211631)) (node (lf 53328528793617) (lf 7315628109) (lf 62129722499121) (lf 138548935098396)) (node (lf 12483674284) (lf 12618104422856248672278) (lf 17114833147) (lf 139652339056726))) (node (node (lf 40134926016521) (lf 4228358203) (lf 107598678076773038304280612) (lf 3326251)) (node (lf 87421443301511) (lf 55530505183301) (lf 1941613) (lf 3219847)) (node (lf 123708011454623) (lf 5302181903) (lf 958563) (lf 117659019165736)) (node (lf 1433647) (lf 16711753881) (lf 1153060609606910172) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 128108608413863) (lf 3195211)) (node (lf 87421711769747) (lf 12027736546106405347334) (lf 130307497500845) (lf 1179664)) (node (lf 99517145063557) (lf 53331750395977) (lf 1859763) (lf 139650057355316)) (node (lf 16040452239) (lf 12839366271999406604316) (lf 9445881521099733975230) (lf 16040452239)))) (node (node (node (lf 10000343173) (lf 132504104607917) (lf 69825498701855) (lf 141303956250817)) (node (lf 10403111059) (lf 69823350956063) (lf 62129454227497) (lf 3473761)) (node (lf 87421577519247) (lf 15638077641) (lf 140203907735727) (lf 139648178307096)) (node (lf 128104984289445) (lf 6107619411) (lf 1144050661371723990) (lf 123158724870216))) (node (node (lf 10134610055) (lf 846776247694688404) (lf 1843297) (lf 3375385)) (node (lf 12147957909) (lf 141300197744801) (lf 136905372803301) (lf 3441009)) (node (lf 53328528777233) (lf 14027432077) (lf 13577312604388730732592) (lf 105563719991326)) (node (lf 7315267629) (lf 1843415) (lf 17114816699) (lf 136354475212896))) (node (node (lf 92919001325703) (lf 12819325083) (lf 1062977070778040516) (lf 3326271)) (node (lf 711652314142883974) (lf 125907840344261) (lf 68727060930637) (lf 3441021)) (node (lf 123708011454621) (lf 14966989007) (lf 974931) (lf 131952670539816)) (node (lf 4228243495) (lf 16846135515) (lf 1153060608667254972) (lf 139654620758136))) (node (node (lf 918828892453732493) (lf 139100906021045) (lf 8781695141208057757862) (lf 3342667)) (node (lf 837756402579759250) (lf 118211393151111) (lf 1135037413527748780) (lf 126453501706256)) (node (lf 125906229502117) (lf 53331750363153) (lf 8121131109) (lf 1835104)) (node (lf 62126769446959) (lf 16980386013) (lf 141304359002361) (lf 62126769446959)))) (node (node (node (lf 13221601413) (lf 132504104607889) (lf 69825364418591) (lf 9482770506746634698944)) (node (lf 29138736029715) (lf 140200686117051) (lf 66528037642313) (lf 3391845)) (node (lf 8191075032088930599054) (lf 1794253) (lf 131407143362735) (lf 105563585773596)) (node (lf 8560081976655523119240) (lf 1728659) (lf 17249018089) (lf 136352864600136))) (node (node (lf 13356032135) (lf 8120705077) (lf 1585320401457250336) (lf 3326245)) (node (lf 12147925125) (lf 141300197630113) (lf 128108474212521) (lf 3375481)) (node (lf 53330676293657) (lf 15906611405) (lf 132507057856721) (lf 125354929586206)) (node (lf 12685025453) (lf 1843401) (lf 14020088513050675347548) (lf 131956697071716))) (node (node (lf 110512261111941) (lf 68723570860085) (lf 1062977070777794724) (lf 3227973)) (node (lf 1677910025) (lf 15369543813) (lf 13429734148748914294828) (lf 3408255)) (node (lf 8264866511433774596240) (lf 13893165199) (lf 2056439) (lf 105565196386356)) (node (lf 12819243183) (lf 1810525) (lf 14093884496544902398014) (lf 12819243183))) (node (node (lf 96217938927759) (lf 139101174472885) (lf 1908841) (lf 3408215)) (node (lf 1286173) (lf 1035941177416278150) (lf 62129856897071) (lf 85772107743256)) (node (lf 1026919682631049348) (lf 132505178595529) (lf 2023543) (lf 2031736)) (node (lf 62126769446929) (lf 14832738461) (lf 141304358969569) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa3edc2490e91 0x121c3be47dd85ce 0x8e23f0c77b0fbf 0x177a05cc0b902de) (w 0x71408447e38b4a 0xa8c0d747e58386 0x156c2ef429f853e 0x1b5434f47e78aae)) (q (w 0xecc2ab83ac8d3f 0xece19e8074875b 0x8ca2abc4110759 0x1b7433e47e984fa) (w 0x1fb61d686630fd7 0x1fbe17384910616 0x1a4c369c6d50da5 0x10ec3f9c5bf0fe3))) (q (q (w 0x1fde26d83e70feb 0x1fe62b2856f08e9 0xc8c03c807d011d 0x1fee2d785ce80fb) (w 0x155a3fec6dd0db5 0x17dc3fd4557818a 0x1db427087648fff 0x182c3c3476d8ed2)) (q (w 0x18643c8460b8c1a 0x173a400c60b0f72 0xa840d748038abe 0x1114231429d853a) (w 0xf241e3879e900b 0x1c4c1e28708900f 0xf343cb4809900e 0xf2c3cf43cd879e)))) (q (q (q (w 0x1d821e5c3cd0f6e 0x1b7435f43cd878e 0x17ec2e943cf8db6 0x17dc3c8480b8b5e) (w 0x18343c9480d8c02 0x19ba407c80d0fb2 0xa9408e48118d9e 0x20562d785d29027)) (q (w 0x1a4240bc27f1015 0x206e36d88198dba 0x17ec3c7481d887e 0x207e40787d50fae) (w 0x208635486bb0d05 0x19f2411c3c70f09 0x20961d588199032 0x176a34cc69b0d31))) (q (q (w 0x20a61d588278ab6 0x1742409c14b1025 0x5ac0d7482b8b5e 0x20be1e38772905b) (w 0x1c6a418c1530e31 0x83c0d74833816e 0x20de10d82ca906b 0x1ad241cc3430ba9)) (q (w 0x20f6352883b8dba 0x175a41fc0b70eb9 0x1a3c33a484189c2 0x210e0d3831b0c9a) (w 0x9cc1418517035d 0x2ac1138232908b 0x2126055800a908f 0xd3e1a783511051))))) (q (q (q (q (w 0x8e21a8c21b0585 0x9fc2e9482982d6 0x52c15282c89097 0x69c316864e909b) (w 0x5ac14f82c28c9f 0xa2c2e9484f84fe 0x214e2c487d690a3 0x20ca42ac5b3035d)) (q (w 0x6f40d748338162 0x1c44249870c90af 0x16342fb85a090b3 0x217636286c290b7) (w 0x177a352c6dd0d49 0x19340d3485f8b56 0x20ee41d86da8c9b 0x8ca430c18b0345))) (q (q (w 0x1f9c1d74863817a 0x18d433e86db10cb 0x1b6e207843f0d22 0x219e261821b0345) (w 0x21a60a982850595 0x212236bc6c50dad 0xfac2e1486b817e 0x7940ee82c090db)) (q (w 0x21c61ed842e90df 0xd6e091811d06b6 0x1c02439c2d908b5 0x204435748758262) (w 0x1a02408c5090636 0xeac37086818d8a 0x21e6362866690ef 0x21f6186887b8d2a)))) (q (q (q (w 0x16bc2f5487f887e 0x116c0e384f49103 0xa240d7488388ae 0x15c42e683a6910b) (w 0xe9a2e6c2350472 0x9dc442488787be 0x1fce3f98438910b 0x1104444c7f10b85)) (q (w 0x1b4636885c09117 0x19c2446c82d0469 0x1564227488f8d7a 0x162420783aa9123) (w 0x225611281ae9127 0x9e613c828d035d 0xab2146c81b0bbd 0xab6091811f04ae))) (q (q (w 0x262315c62d0c55 0xb3422b462d844e 0x1a1634d86849037 0x225e14885a30bbd) (w 0x10ea44cc7f10881 0x13443be4825904a 0xdd4220489b8ef2 0x2226444843a913b)) (q (w 0x6ba44fc8190875 0xd6c39a48a18b6e 0xeb421f80c1024a 0x18bc33e86950aae) (w 0xc3433186670c6a 0xb8c1ba80510946 0xf143b9435b886e 0xd6e207835a8c5f)))))) (q (q (q (q (q (w 0x18ea31ac69b0cd5 0xa0414e46338c66 0x18ee0a382cb0592 0x1682335c37b087d) (w 0x228e237869b8b1e 0x189631386250005 0x189e0f281dd0585 0x150c2a4833509ed)) (q (w 0x1e64268879c914b 0x22a619685be914f 0x2e4455c2270015 0x6240d748ad8466) (w 0xdd4251830c915f 0x133c2df48b180a2 0x22d643d84409167 0x69a45bc375060d))) (q (q (w 0x156c2df464b8c96 0x22ee2ac844c9173 0x6ba338c6710635 0x9d40d748bd84de) (w 0x22b64568287850e 0x8e4119816f1155 0x15ac12a888c917f 0x1ae635d86b884ab)) (q (w 0x110429b888d8d2e 0x109c07983dc9183 0x1a7c33240f38b6a 0x23160e182329187) (w 0x231e3b8823d0eb9 0x18e4334c6bb0cd1 0xdd41bd86f08c73 0x232e12387489193)))) (q (q (q (w 0x13b422c48cd8ee2 0x4fc09a871e919f 0x234e09a843a91a3 0x63a46ac4270be9) (w 0x227c44948ad915a 0x16bc2f648d7881e 0x236e062873491b3 0x228c30688c70e09)) (q (w 0x62444288be91bb 0x183446e886b119a 0x2376382803f1146 0x89c1d3801b0015) (w 0x6fc11a81a50ae2 0x237e43588bf02d6 0x15cc0b7839f0015 0x237c44a886b046a))) (q (q (w 0xc7419088ad0806 0x9541dd83c505fa 0x11bc2c78189117e 0x225601f886b08e2) (w 0x22b646e84370e92 0x1e0a45fc2df08b5 0x1dd4466860106b6 0x1df430b88cc86b7)) (q (w 0x1c143b988a306b6 0x22b421b88dd112a 0xeec1e281e503ce 0xfc21b8895031e) (w 0x3bc08641e591ba 0x1bbc10c809286b7 0x10c02681250e92 0xc1c184843f0946))))) (q (q (q (q (w 0x220c3b982cd06ea 0xc741af835505e6 0x1a44331852705c6 0x22b60378090912b) (w 0x237e1d68819087d 0x1d3e3a7840f0eb5 0x1d7204cc0ef0131 0x220c3bc41e583ca)) (q (w 0xc2418682cd092a 0x10fc34a86c50cce 0x37c06e877d06ea 0xc74238846f05c6) (w 0x1254070830c81bb 0x22541ba8779087e 0x1a4433182e30efa 0x3741d6867d0dba))) (q (q (w 0x11c423782e30c3e 0x103c3c140dd886e 0x1dcc17a877501ba 0x1dc430b860105e6) (w 0x237438281e5047a 0x376237858f0b42 0xfc06e83bb05f9 0x1c41c640dd878a)) (q (w 0x3860a8808d0126 0x15220a8c0610125 0x4a444441e58c12 0x16fa179c57d04d2) (w 0x99c2e0446f89a2 0x9ec45e426789b2 0x54610e815088e3 0x1ddc06ec3c901b9)))) (q (q (q (w 0x17fe45187830bfe 0x19f620f82970bbd 0x22562a483350a85 0x169444d857b0b81) (w 0x1de412d827f0f02 0xb9c20f83ac9147 0x23762ae8462917b 0x82423848e18762)) (q (w 0xa7a471c2c9058a 0x239616282cb042a 0x17442b581bd0461 0xde418648e78382) (w 0x23ae27d85da91d3 0x934476c3c10efd 0x185630a85a091df 0x6ba478c06f021d))) (q (q (w 0x6f411c48f38a3a 0xa040d748f58596 0x5f411848f784e2 0x38a47cc1ab044a) (w 0x8e231cc30d0c72 0x141c42148fb82c6 0x157423345078a0a 0x1ade36286b691fb)) (q (w 0x8d247fc20b0591 0x85c14e4901816e 0x1aa2481c2c50596 0x13442e046a98d76) (w 0x13e4171847c920b 0x1a8635d86a0920f 0x11f235dc0b70465 0x1adc3334909807a))))))) (q (q (q (q (q (q (w 0x13c1bc830f0a6e 0xa740ee82c88ccf 0xa72485c27b08e2 0x243616282cb042a) (w 0xa74104807f03e1 0x243413d84711216 0x243e2b582329217 0x166c2e186d70d85)) (q (w 0x1afa36bc5750b4a 0x166c1d689118fd6 0xf3c2cd491385ce 0x166c48883ae879f) (w 0x184c1fb85d29223 0x9660788258922b 0x1f8a48bc3f70bad 0x8e248cc581079e))) (q (q (w 0x1c1200bc0170032 0x123c3cd48ef91de 0x13842e8491b894a 0x215e0ef8856923b) (w 0x23d248fc03508f1 0x89442b48f584f6 0x248616582330472 0x8d2491c56f0461)) (q (w 0x78c2f649258ade 0x24a61138234924f 0xe2625c83890a91 0xb12315c62b0005) (w 0x126c3df492b8522 0xb9c234492d8942 0x24c603f8122925f 0xa3a33ec5890cf9)))) (q (q (q (w 0x11142324933835a 0x24de1248770926b 0x1b0a462c8c50469 0x1406c46b78d6e) (w 0x96c47d4007800e 0x23ee27c85f48d87 0x24e63b882490efd 0x119a49dc3790a6d)) (q (w 0x24fe173893d888a 0x250626785a30ba9 0x24fa110c1bd0441 0x22842f6493f8b16) (w 0x251646687069287 0x251e0a7829d0591 0x1a9a477c3c311dd 0x91c38246a78d8a))) (q (q (w 0x25260f188a08d8b 0x252e1418273035d 0x1dfa48cc5751231 0x1daa4a6c75d0486) (w 0x1c4a3b5c703049a 0x1dae3b582430482 0x1c72429c58510a5 0x22824a7c78104ca)) (q (w 0x25462f985ef0a2e 0x223e18d888f0cbd 0x254e25284a10f39 0x255613d82170595) (w 0x22840d782a70bdd 0x9fc49082c492af 0x17c42af85f29243 0x17ce11380d88be3))))) (q (q (q (q (w 0x5f24acc41f0fc5 0xeca4adc01d038a 0x2bc3f443b3803e 0x25762b282328fd3) (w 0x1f7249fc485127d 0x31445e47dd8b16 0x239e14488e6917b 0x256236bc5810dad)) (q (w 0x53448649598b12 0x1fde2bd87f6921b 0x1b6a1a7c41d069d 0xfac17946db8b0a) (w 0x244e2c5891285e7 0x242a333c1fd0ccd 0x18a4001490b829a 0xe31180028c53))) (q (q (w 0x69a009c6310025 0x19b418d41a78c92 0x18c6337831a8c47 0xc6a324c6730635) (w 0x19dc18d466d8cea 0xd4e33c83528637 0xf4a337c68707a5 0x1b741a943d38d12)) (q (w 0x19be36a866e86a7 0x69a009c65b0025 0x1b3431141a78d9a 0xe36780028c47) (w 0x18f2318c6cf0c61 0x1af4321463d8d7a 0x196e35e865e8c87 0x192232fc6bd0cc1)))) (q (q (q (w 0x1a3c33d46498d62 0x18a634786288cc3 0x195a336c68f0cd9 0x196431f46578cb2) (w 0x191e32c86468c7f 0x244a1a7c589069d 0x128c3334659891a 0x1f6002807c8ccf)) (q (w 0x19ce252849b0f31 0x174a33ac57b1209 0x19e627986778396 0x24ea33dc1711251) (w 0x1d72343c1ff09a2 0x7b41554689847e 0xaae2d788810bde 0xeb41cc82e90c49))) (q (q (w 0x13ec3b3468f875e 0x5bc11a46b18ed2 0x1de4249877c8d7b 0x1cfc24c87388d9b) (w 0x124c24f87988d9f 0x1de424c87728dab 0x1f0c24987d08dbb 0x120c24987c6920b)) (q (w 0x19e633c85ce9227 0x1f0e2ba85770f85 0x24a62bb85790ec9 0xde42cd86b70a6d) (w 0x6fc4a446b7893e 0x252615182c89277 0x8c24afc2cd074d 0x23e411289618042)))))) (q (q (q (q (q (w 0x239c0ef81af11f3 0x258e49082cb058a 0x1b4c22785590b7d 0xc3a4b2c57b0d3e) (w 0x22d4187496786ea 0x25a60e384f2916b 0x174c118896b867e 0x25b62af85650ba2)) (q (w 0x175c2e981c110a9 0x25be2d785ee90ab 0x5f24b1c27f12c5 0x8c41198021038e) (w 0x25c62eb85d30ad6 0x23e611288f90465 0x85610a8209035d 0xc6a42fc40910bd))) (q (q (w 0x10ea4b9c36d06e6 0x89412c440b8816 0x13e420285ea84b3 0x25de10a86ee92eb) (w 0x25e637781550e39 0x1cd24bdc4090875 0x174a4bec783054a 0xf8c4bd497f8b66)) (q (w 0x26060de817c92f7 0x176a4c1c33f0ba5 0x25042ed49858dc6 0x17ec4b749418a62) (w 0x111427d8462930f 0x1ec037808c9313 0x26361b984409317 0x113214cc2990bbd)))) (q (q (q (w 0x169433a498f89a2 0x9b6329826c9323 0xcf619e801f05c1 0x194e05e810f074e) (w 0x264e13085a90b85 0x17724cac5930be9 0x20aa0e9c1d303aa 0x7a444249978bf6)) (q (w 0x266e0da85c89333 0x136c19288bb0b7d 0x267e0178466933b 0x26860ea81d11269) (w 0x1cba350c6a10d8d 0x267a4d1c27f04fa 0x143c2a4402d805a 0x1dc4308877c933f))) (q (q (w 0x2741f849a58f02 0x19c432486250d16 0xfc6274829c813b 0x192611b856b0ba5) (w 0x17ec3c6468b84fe 0x18443e949a78bf2 0x1f624d3c9a70f26 0x269c3e887910c0a)) (q (w 0xcbe197844c934f 0x1cd24d4c39b074d 0x160c49e49ab8856 0x26b6028830c927b) (w 0x104c21f83490bb5 0x13740da85c0935f 0x26ce45d85c09363 0xc324d5c9ab0f05))))) (q (q (q (q (w 0x8c00549b586d2 0x137444889b0936f 0x26e6274817c9363 0x26a24cdc1b71335) (w 0x160c49a49a9859a 0xc3c31a86c8926b 0xe6c05e83a69377 0x26fe0b18450937b)) (q (w 0x27063be821f0ddd 0x20aa4e1c5ad0bb9 0x20524e2c28909d2 0x1ab426f48158bf2) (w 0x1acc28444df8cda 0x1ab62fc89c48a13 0x21ee21f887b061d 0x178243ec87d0881))) (q (q (w 0x25422f0c5e30aa6 0x171a2f1c605053e 0x6cc0da844f0ab2 0x1b4c34f857b036e) (w 0x82c14f8942836b 0xc2a0dbc605042e 0xff419145c785a2 0x25462d985d09287)) (q (w 0x17424e3c51308f5 0x27260d7888509d2 0x2222185c2cd0615 0x273620b89cb8b4a) (w 0x273e20984090cd9 0x14da4e8c5f71055 0x7b423849d389a2 0x534486890b11c6)))) (q (q (q (w 0x85c10581ae9217 0x27164e2829e93ab 0x8e24ebc56b0469 0x87c16549d984fa) (w 0x14dc446843c93b7 0x27762d385be887b 0x11e423981e9031d 0x25864b08232831f)) (q (w 0x27424efc1ed0a45 0x16942ed49e19306 0x139c1fe87fa93c7 0x279e03f809093cb) (w 0xa1c119420d841a 0x26e411849e9817a 0x157c2b285d112c2 0x26e61ac852492c3))) (q (q (w 0x15ec16784db0899 0xd241a2846289b7 0x27b6357850a93d7 0x166a20ac415087d) (w 0x1a542a989ef90ba 0x11d24f8c43b1112 0x176423985ff8bfe 0x1a6436449f38b1a)) (q (w 0x27de1bb843e93eb 0x5403c49f9827a 0xa7a00ac0910126 0x173a47ac60711ea) (w 0x143c0db49fb89c2 0xcc48f49fd8b22 0x10ec40c83ae923f 0x166c4fa843e93ff)))))))) (q (q (q (q (q (q (q (w 0x1d4c24987569403 0xb0c29d89969407 0x14ee46c85171296 0xbce20b85a505e5) (w 0x166a502c5fb11b1 0xdd45004a07893e 0xdec29b4a09893e 0x283627d85e09417)) (q (w 0xb12507c1e30445 0x166a508c955053e 0x1b4c42e85bf0aa6 0x25b2509c6930d2a) (w 0x1814426496192c2 0x285e492845a942b 0xdec44cc8990b91 0x286e27685d49433))) (q (q (w 0xd3428185ad1085 0x1ff41d585e10bbe 0x23f43ee434d8fd6 0x13940bb845891fb) (w 0x287e24f8756943b 0x11d2510c4af0b41 0x10fa511c47301ba 0x1162512c1310822)) (q (w 0x12dc2d04a27888e 0x115a515c5fd1453 0x133c516c4a9088e 0x28c62c487e2945f) (w 0x14ea519c6091451 0x18042d0453b938a 0x124c5094a358b1a 0x18ea51bc4d10af6)))) (q (q (q (w 0x21fa138c271042a 0x100440540df81be 0xa3421d4a39850a 0x12a42238a22851b) (w 0x12a42d04a3b8b1e 0x9fc4b84a3d8b1e 0x30c063862a947f 0x19c418d868f1483)) (q (w 0xb941a783529487 0xd3e3fe87eb0a02 0x23aa1a9c82108c5 0x200c51948eb8b0e) (w 0x854165480389c2 0x15ec4c74a4582aa 0x5c047498f888a 0x14c2523c1eb02fa))) (q (q (w 0x9c4486483b9076 0x29262c6896e84e3 0x292e0a682150581 0x2382526c6010bdd) (w 0xc32470c7eb0d4a 0x1344744a4f8cc6 0x1114240844e91d3 0x101c1cb89fe94a3)) (q (w 0x1a842cd4a5387c2 0x295e223857294ab 0x26da52cc1350881 0xe9c11c8233044e) (w 0x296e05e827d136f 0x17c252ec60d1095 0x7bc0914a5f8a2e 0x19aa531c5f114c3))))) (q (q (q (q (w 0x5e411b4a65825e 0x29a60b8823894cf 0x29ae2c8850f0bd5 0x174a536c2850bad) (w 0x10b42f84a6f850a 0x10042ea4a718a2a 0x16bc14185d094e7 0xb6422f4a7589da)) (q (w 0x52403080ea94ef 0x29262fb8a4894f3 0xed253dc18b08f1 0x277c2f740d581aa) (w 0x15c0d149df8bd6 0x29fe09e866a94fb 0x10ea540c29d0581 0x10ea541c3df024a))) (q (q (w 0x86c2a54a85825a 0x25462708950950f 0x116a544c1cd09e9 0x184c4254a8b888e) (w 0x2a3e10c82ca951b 0x2a461ab83590be1 0x1782549c1cb09e9 0x1c404a45e1903a)) (q (w 0xdfc2a44387870e 0x2a5e28c8542952b 0x4a454cc4110875 0x19ee051867a9537) (w 0x16bc27085f90b9d 0x2a7e0ec850a953b 0x12bc550c6090b41 0x2a961d2845a9547)))) (q (q (q (w 0x149212cc2a704b1 0x8941184aa783c6 0x80c41a4aa982e2 0x62410381a2906b) (w 0x2ab62c884729557 0x1c7a011c02302f5 0x7640c24aaf8516 0x21d2558c46308ce)) (q (w 0x2ac3164875827e 0x95c07d462d873e 0x123424f87c69567 0x72c12981ae956b) (w 0x1ed22e7c5d30b9e 0x1e344d3860707d6 0x2acc08f49a78bb2 0x1694134886c823f))) (q (q (w 0xddc097843e90db 0x7bc1b185229567 0x24fc41083ac956f 0x9944444ab985ce) (w 0xdd443e4abb87d6 0x1af605f86bc957b 0x166c26889650d81 0x17d42028910957f)) (q (w 0x209c1d749118b0a 0x2b062b88234904f 0xfee1fd84f30ba1 0x233a561c40f1571) (w 0x52c1624ac582ee 0x2b261128232958f 0x10e2565c32d060d 0x10142f84acd87be)))))) (q (q (q (q (q (w 0x17f42d04acf89f2 0x2b4e20785da95a3 0x187c2d04ad58b4a 0x271e0c489c695af) (w 0x2aa256cc14b1501 0xa7c47f4adb84de 0x23fe508895508e2 0x284623a835d05f9)) (q (w 0x2a5254cc12d1531 0x7342794a958a2a 0x17f451041cd8686 0x2b760ac82ca9443) (w 0x29d2544c3431511 0x16445104a758bf6 0x24f6241893c9443 0x288a49ac4831269))) (q (q (w 0x16345264a238b1e 0x200e3048802949b 0x271a555c4b11555 0x12044c449c78962) (w 0x1a1e24a86869313 0x21b24f0c5af13c1 0x17ec427486d8afa 0x284e2ba8a12909f)) (q (w 0x271247fc60511fd 0x162c47049c58c0a 0x26ce2bd89b291c3 0x26c24cec57b1339) (w 0x10741a741b38366 0x10762c48826869f 0x14ea413c57513e1 0xc741c8453b8c0a)))) (q (q (q (w 0xc8421a43918726 0x158423d43938866 0x1634515443388ee 0x11de2c38988886b) (w 0x2b5223dc5f713c1 0xc9c4ce49898b12 0x6ce2bd81b2933b 0x1ef21a7c36b069d)) (q (w 0x1bda4d8c48f0936 0x214237bc6f50906 0x100405e828b121e 0x7360e6810e90a3) (w 0x15ca4f0c4c11541 0xcec2eb49f18892 0xe6406183b09457 0x2262550c58b05ce))) (q (q (w 0x2a56ac37509a2 0x162c3e44adf80ae 0xb9c2314ae18b0a 0x257a571c44508c7) (w 0x1fac1d58307072a 0x2b9636486350d7e 0xa2627482890bad 0xeba015c02b0309)) (q (w 0x27d42204ae78186 0xf1c3d149f58b36 0x104430d87ba95d3 0x2ba41818659098a) (w 0xf43d7847d0f9a 0x68c07580c101a2 0x15c0c381ed0e8e 0x2c0d7829d0aee))))) (q (q (q (q (w 0x5bc0b5822f0f8a 0x15bc2b2859902e2 0x8e2068c225044e 0x34616080d1016e) (w 0x8be2c582e70761 0x154416784d30899 0xd0403b47c58aba 0x273203bc3a1004a)) (q (w 0x1ebc3e18ae987d6 0x1eac39187ad0e76 0x1aac49f877895d7 0x1aae17383070c6a) (w 0x1ce4574c57b15d1 0x1e8439087a30f32 0x1ef4574874095db 0x1aac39487cb0f9a))) (q (q (w 0x151c1b38aeb15da 0x6240f485ed098a 0x27d2355c47f0302 0x1aac2384ae986ee) (w 0xb3416f82dd09ee 0x66c0d28077074e 0x52c15982b9057a 0x159402e812502b2)) (q (w 0x9fc13d825b0ad6 0x2dc0b7823904fa 0xef435e8571078e 0x20d416440778792) (w 0x222420787aa8d57 0x1ca2575c5a50dae 0x2b0e39087231586 0x2bae2bd83eb15d5)))) (q (q (q (w 0x2bbe3e1840f0cb1 0x1f543d087ad0f96 0x2bae5758ac295e3 0x1e943e08aef0f79) (w 0x1b5c37d4aef8f32 0x2b0c57583eb026e 0x8343c18af115de 0x187425885410322)) (q (w 0xc8a106c47f0302 0x17d4561c42d084e 0xaec0cd81a5041a 0x96c0b780050d56) (w 0x1c060827d04fe 0x20d40f4819a841b 0xb741064aeb88e2 0x2bac2b58565004a))) (q (q (w 0x1af4003829d044a 0x8360b7823904f6 0xf6423881e70241 0xe9c1a0840307aa) (w 0xaec0cd820d003e 0xa7411285710d56 0x9fc13e86bd000e 0x7e0b7823904f6)) (q (w 0x117401284bb1511 0x3aa012c2df117e 0x943bb8077003e 0x9fc1e383bd0792) (w 0x1740b78239124a 0x100c1d3401f816e 0x68410d84c4804b 0xec01e847d0336))))))) (q (q (q (q (q (q (w 0x15941138aeb0016 0x1de1378235124a 0xf5c090c2e1074d 0x9fc47f85b9063e) (w 0x23fc2cb420d84de 0xb76258820d0ae6 0x1d1c1ebc1291411 0x16e648c87d30e62)) (q (w 0x1ebe20b84110f5d 0x1ebc39d840f0e8d 0x24642dc87a28e77 0x1d141eb87a08b73) (w 0x1f0c2dc87d10e5e 0xa4439d877f0b73 0x15fc2c8861d0592 0x147430e82c88aff))) (q (q (w 0x15cc23e825503da 0x65c16e84c50afe 0x8b413e827f08fe 0x9561378834832f) (w 0xb762dc85810f05 0xa4414f873b0efe 0x11c4555846b03e2 0x29f423f81970892)) (q (w 0xec01b803d04aa 0x9fc13d83bd019e 0x39c03b80e504fa 0x2dc00f83c70792) (w 0xfac2bd8898832f 0x201c1ba84d10252 0x1f3c3ea872d0f82 0x2b543ca446b8e86)))) (q (q (q (w 0x209c20887a50f52 0x1cd438e812907d6 0x1efc24c879c8aff 0x1e042bf85b98daa) (w 0x1ef2235c46b0f86 0x1264246882d0312 0x23fc0948aec8aff 0x68c2bf87210dab)) (q (w 0x9fc12d847f0d9e 0x1ce22bfc27d04de 0x9fc12d87210daa 0x23fc3d746d584fa) (w 0x196455587288e5f 0x1c8e13e872308e2 0x4a43cac3eb104d 0x1c8e12d872f0e46))) (q (q (w 0xfac47f86d70e8d 0x9f412d87230e32 0x2aac2cb89f08e47 0x1c8a2cbc47111fe) (w 0x1b5413f87c30afe 0x15ec4e687d68aff 0x1f0447f812907d6 0x8342cb47238e5a)) (q (w 0x65c00580cd08d6 0x9f413f825b077a 0x39c03b822d01ca 0x2dc00f83c70792) (w 0x1d0c39187d4832f 0x83613e827f04b6 0x1eb43e5872f0cb1 0x8343e1857f0e8a))))) (q (q (q (q (w 0x95453e86d50962 0x2c067803b08d6 0x2dc03b8197073e 0xf241de83c7003e) (w 0x30413e827f04b6 0x66a03bc0e701ca 0x5c4005803b106a 0x7c07380770cf6)) (q (w 0x61c238407784de 0x15c07582b90336 0x19ec0b881978016 0x83603b801f016e) (w 0x2dc11a8227032d 0xfac38e4197803e 0x9f412d8827045b 0x1dfc39d827f0f02))) (q (q (w 0x15fe23f85ed04ab 0x104236835d05f5 0x61c53e857f03de 0x11b62b185690016) (w 0x7bc28c82fb0081 0xc7c1ea81208ac7 0x17c412a43d58862 0x158c0f8808907aa)) (q (w 0x22623f8187098a 0x29f40448aab08d5 0xf1c236800b030e 0x9fc12d83c9077a) (w 0x7c41a847104fa 0x52c092820d04de 0x1dc07582bd0566 0xf640904089816e)))) (q (q (q (w 0xe7c31680f9063e 0x3ac0a5808901f3 0x9bc1e3801f016e 0x226106807704fa) (w 0x10ca012c2e10049 0xddc37c41218a3a 0x95655a89f506ea 0x1e744538a190de1)) (q (w 0x9563e182550f42 0x201c159c57b15a9 0xaf63e787d50f82 0x954235c5850ee9) (w 0x29545284255857a 0x1cac394849909a2 0x9f439389a30e42 0x1be215ec27f0f86))) (q (q (w 0x1bd437b86fd157e 0x1f0c23582bd026e 0x4dc37d42bd84fe 0x48412a82bd0e5a) (w 0x9f413f825b0c3a 0x15142178a6084ab 0xccc12a82bd8c0a 0xc7416483df067e)) (q (w 0x1ba41f586fc8667 0x11ac4dd859a885f 0x24143d083750f86 0x1c741f589a70faa) (w 0xcc415e861d04aa 0xccc1d382cd0676 0xb24012831d05fa 0x18b407c80f5053a)))))) (q (q (q (q (q (w 0x18402b800b073e 0x10c0748199032a 0x58c23888350112 0x9f403b820d032e) (w 0x2dc13d827f04de 0xef41e3801f0562 0x29f400540778792 0x80c05b8233044e)) (q (w 0x3d60c3800a8113 0x3e605b8233044e 0x1cec0cac51d0be9 0x15dc3bc4197880a) (w 0x1a5442e820d8b36 0x1dfc15ec43b04ab 0x11b6235877e8667 0xccc39d829f032d))) (q (q (w 0x7b4484419788da 0x15fe07582c101b2 0x17541ea81950c39 0xe9c170833b063a) (w 0x49415b819707be 0x6642628ad90afe 0x80c07c808908fe 0xf241de83c7003e)) (q (w 0x15bc2b5856514d2 0x5ac11982270ae2 0x6bc05b80770472 0x8e40b58233044a) (w 0xb2a07cc0b700ee 0xfac3ea4197906a 0xf7c42582dd0e5a 0x22439d847f0666)))) (q (q (q (w 0xb0c3138291053e 0x54c0a58835035e 0xf1c00f8197024a 0x8cc112856b14d2) (w 0x1dc236823902d6 0x3e41de83c9016e 0x5442a081a28113 0x246457840f980c2)) (q (w 0x346160829101a2 0xb9c1bb812f11bd 0x201c3d587c90df6 0x11fc06080d10e86) (w 0x15c53e8aab01d6 0x21bc0f580f90016 0x89c53483c70582 0x86c1e480b70466))) (q (q (w 0xef4302873b0c22 0x1e841f5872081a3 0x1b2434c843f06ee 0x1f0c15e859b085e) (w 0x61c53e847f0efe 0x4940a981590016 0x1844302873b01a2 0x89c53483c7003e)) (q (w 0x6bc1de83c908da 0x86c56c8233044a 0x2dc11c816b0112 0xc8401240d180ee) (w 0x2c02082fb063a 0x1dfc39d82bc804b 0x11fc012884b07be 0xa7c0f581a31556))))) (q (q (q (q (w 0x4940a980e501d2 0x34441b82c30c4e 0x22410d81af15b2 0x89c112816b08da) (w 0x8cc11c856b0ae2 0x7c05b807714d2 0x1ddc1e483bd078e 0x964488674803f)) (q (w 0x10606780cd0015 0x4dc38c407781d6 0x4bc37440898dd6 0x11f2044c0890252) (w 0x1e72066c59111e6 0x2202068c37b06ee 0x76429a40f98bee 0x2074475415183a2))) (q (q (w 0x16ac20c85da832f 0x31420f841c8333 0xbee2b683a685bb 0xcce21f83270875) (w 0x1c421eac58f0ef5 0xf2438245418792 0x8fc3bf823d0aff 0x1de4241877a8b2f)) (q (w 0x192c32181848dab 0x3e62c680f88dd3 0x1f3237bc3750a69 0xc6a37dc58d0b1e) (w 0xfcc19146fd8c56 0x1a542a889ee8e47 0xce619c8a2a8e5b 0x1cbe0d180190339)))) (q (q (q (w 0x10ca3a1c76b0e91 0xd1c298476b915e 0x1afc3fe85010bb6 0x11e2280c6c70d72) (w 0x101c33847a585f2 0x3141d747a9881a 0xbf23d5c589083e 0x129c23a47af806a)) (q (w 0x11d401f84728f83 0x19c432f82ee8fa3 0x35617c80d485df 0xc1a3e9c4d91085) (w 0x16942df489185ce 0x11640118456914f 0x23ce2c88a048047 0x113a482c8ef0e91))) (q (q (w 0x23f20dcc1b90376 0x18f432548fd85ce 0x1594118463d82d2 0x1fac35288fc9213) (w 0x268e32786b291fb 0x17024d3c03f05fd 0x1a9423149bb8b4a 0x10fc0cb86910ab2)) (q (w 0x13ec2c383750912 0x18a432249ef881e 0xf8428346299562 0x1f742ae846293e3) (w 0x262437086810d4e 0x10e250cc587081e 0x29461ba8a2b881e 0x230e22688c3060d))))))))) (q (q (q (q (q (q (q (q (w 0x21de2c3887711d5 0x118a52ac3710a6d 0x21dc370855d0d4e 0xb9c27d858711d6) (w 0x104c28285da8d4f 0xb3c197844090ef 0xa4c4e1432f86de 0x2986028830e9387)) (q (w 0x10ec21f83e112e5 0x16a412f85c09513 0x234e1f588d284bf 0xa5614a82930c99) (w 0x119255fc4fb125d 0x13ec4758ad58ab2 0x2bb61ef810c95d7 0x11960eb81db08c9))) (q (q (w 0xed2577c3750871 0xbb41d84af1806a 0x1702579ca410c56 0x9fc5574af589ba) (w 0x17542d185da955f 0x16a62d485c095ef 0x2be60a381570e79 0x2bee3c088170f05)) (q (w 0x16a257ac26315e9 0x184c1654afd84ba 0x225c1624aff84fe 0x133c4df4b018ba6) (w 0x24c2324c5d70c92 0x184c49049318552 0x26fe382877702b6 0x11f214cc5ad0531)))) (q (q (q (w 0x93c2ef4b038a26 0x111c55645ad8b5a 0x1dc2582c4a70a1e 0x117a583c71d050a) (w 0x1f02584c4e10972 0x1f062c884470a1e 0x115a57dcafb0eb9 0x129c22b4b0b8ace)) (q (w 0x56c47a82c4961b 0x2c362238b0c91eb 0x14c428681f50a6d 0x259436185c8961f) (w 0x9b60d3826c8d87 0x2c4630386050f69 0x166c36086d30d85 0x25544a346c389a2))) (q (q (w 0xa7a589c61b0436 0x12ec50b4b1584f6 0x83c14f4a1782e2 0xb0258bc2c50596) (w 0x20d258cc29d106a 0x8e4119884f044a 0x9cc41a484f84fe 0x1ccc0a5884d162e)) (q (w 0x27141a84b1b8bf6 0x9cc14f86aa963b 0x2c5e2fd8b170506 0x2c7613f85fb1639) (w 0x692418c14b1061 0xfea58fcad902da 0x20d442a8adb0b66 0x2bfc41b820311ce))))) (q (q (q (q (w 0xaa452f43fb84fe 0x6ba57fc88511cf 0x47c0914b218552 0x2ac2043c0cf010e) (w 0x12b4545411f805a 0x2ac6154896e9517 0xa9c2f88ab70245 0x2ade4ab81af0b22)) (q (w 0x13ca531c2a914c5 0x43c2ea806f00e2 0x1644154819480e3 0x6bc039800a832b) (w 0x43c08680f101de 0x298e5318ab680e7 0x205255bc24b0e09 0x68a40ac5f915fe))) (q (q (w 0x114257fc21d0986 0x5c4545445189a2 0x9e4102808c9517 0x1ac085810f022e) (w 0x81c10981ae822f 0x1ce13c80729647 0x43403780f1035d 0x1cd2037c279021e)) (q (w 0x2c5c3c04b25829e 0x5c40384b278ee2 0xa2c11982390ad6 0x23641b0843080e3) (w 0x58c2274b2992de 0x2cb644285d29657 0x2a337c5a70cdd 0x18402e86f50cf6)))) (q (q (q (w 0x15ac41c46f580ae 0x8cc038816b00ea 0x1c605c8239021e 0x43441cc0f11631) (w 0xd0410c80749633 0xa7458c81090582 0x2c943bb43419072 0xfee30983fa9633)) (q (w 0x243e13f890f1095 0x2b6c25f88350349 0x33c0754b2582e2 0x83c14e4b2f80ae) (w 0x66a563cac70596 0x14ca598c18700ae 0x138458545338a06 0x1c34585c9fb0976))) (q (q (w 0xc1a599c7150e22 0x27541634327864e 0x12cc5088478966b 0x2cde44685349423) (w 0x9b24e6c1291399 0x2ce60ed826d8376 0x1a6a47dc40511f5 0x5b4467469b8966)) (q (w 0x2bfe0328afe9677 0x9f405c88290681 0x2cf628984749053 0x9660d788a104b1) (w 0x2cfe10381870345 0x262a117c67f045d 0xb94527498b80aa 0x12ec22c4a4f869e)))))) (q (q (q (q (q (w 0x233c0d74b4189c2 0x7744428aa91246 0x2ac2467c1a1034a 0x8e411a88850aca) (w 0x2d0e0aa82c09563 0x27ca45dc8bb08dd 0x13d25a2c4b30a3a 0x8e25a3c4590676)) (q (w 0xaaa057c0af050e 0x8e413b827f1562 0x2742155c2350aca 0x224a23dc47b09e6) (w 0x233a40cca511032 0x8140ce48cf82e2 0x208457149d18312 0xdd426888c29043))) (q (q (w 0x14ce0e985329563 0x8cc11c82251059 0x262a5a4c287105b 0xbac46f498b8422) (w 0x1f325a5c40d06da 0x27fa5a6c78b0c02 0x157c2d049ff825a 0x1f4a52ec60d14ba)) (q (w 0x29c38e47d389ae 0xa9452640a78016 0x27fe20889fe969f 0x2d4638d82850ebd) (w 0x2b7a5a9c5210be9 0x19ec25d88cf00ba 0x2d5e2238b4096ab 0x11da5acc1711211)))) (q (q (q (w 0x158422d447785ce 0xdf60a0837c96b7 0x642410c8210fb9 0x13e44c441dd83ba) (w 0x14c41668a2e96bb 0x1f742ac8352945f 0x1dea1a9c6a705ce 0x12f42d04b5f8b16)) (q (w 0x1dec510878296c3 0x54c47b82ca96c7 0x190e32187a896cb 0x28423d4c72f02fd) (w 0x2040494a118b1e 0x184c20787b696cf 0x2da62dd878f103e 0x282a5b5c2fd08f9))) (q (q (w 0xa7435541ff83fe 0x52c563828304e6 0xa1410188548d57 0x13b44154a0b90d2) (w 0x1040568116958f 0x13ec1a940ad80c2 0x9e42e941178b12 0x14c4446843e84f3)) (q (w 0x22360ef885486a7 0x147c1b083630559 0x1bbc4bb8adc855b 0x1de425b877c8a3f) (w 0x29d653a829e95bb 0x25ba0dbc53d036d 0x14f62d785ed06c2 0x25825b6c2410e91))))) (q (q (q (q (w 0x255a5b7c60d04fe 0x25bc1548885158e 0x118e2c5846292af 0xfc62e883f10585) (w 0x11e2563c5110a91 0xdfc2a54b718076 0x16c44ea82d70646 0x90c3a44b7388ae)) (q (w 0x280e4968a0296eb 0x68a5bbc9530e99 0x159c5b94b79906a 0x2dce270891d12a2) (w 0x1ec2479c51d11e5 0x11d23dac7b50926 0x5c45ab4b7b8a3a 0x20d4457819c96af))) (q (q (w 0x111c56d81711676 0x1c3453e82fc96fb 0x150c3b584e106aa 0x86c4a585130a92) (w 0x29f61398283115e 0x2dfe3aa84a10f8d 0x2bae35287fd15d5 0x1c243888b730e19)) (q (w 0xa0c14f88f29703 0x12e45b948f39296 0x2cd614e8b3496e7 0x1ef258cc0c51631) (w 0x27525c1c7bf090e 0x22bc5bd495192a2 0x2b1a5bdc591035e 0x13a40d7437f86fe)))) (q (q (q (w 0x2e1615381ae958f 0x2c82099c1330e49 0x129c51342a7854e 0xf6e1ed80fc9643) (w 0x22c04281ef16d5 0x6662c48198810b 0x278a0f7c4950f89 0x15d445347c58b02)) (q (w 0x2b8e2c58ae2914f 0x99a503c575140d 0x161c43b42678afa 0x11462bd845090ef) (w 0x11ba12cc28704b1 0x162c47e446f8af6 0x23d630388f491fb 0xab2043c009010d))) (q (q (w 0x12b45be42ad8a36 0x2bae2c38aea96d7 0x158a042c1e70109 0x122435341e78a26) (w 0x1a9e0a388388ac7 0x45a038c28b00e1 0xdac52741178912 0x293e2c58af29073)) (q (w 0x2b21a0c1470681 0x15dc36140ad828a 0xaf623582bc8d87 0x13ca1a6c5890699) (w 0xb8418a8313167e 0x5f411281af0676 0x11544db8005038e 0x15ac2ea8571074e))))))) (q (q (q (q (q (q (w 0x2f411c84010466 0x1214571428b8516 0xc4e0a2898a85c3 0x2c4a043c321010d) (w 0x51c4144315829e 0x79e0f481e688ab 0x1b0a235c0c513fd 0x163c55146c38926)) (q (w 0x128c24887c69053 0x175c2d98ac68f8f 0x5c45a0498b8ba6 0x260e4c1882a93ff) (w 0x1bfa286c9a30a19 0x23e24d1c139027e 0xaa45a9427784ee 0x146c4f94aa3885a))) (q (q (w 0x193a4f9c4470952 0x20b20fdc1fb03ee 0x19cc3a64ac7910a 0x1d4c241875495c7) (w 0x123c3ab49b19362 0x12643a94af3890e 0x2dda339c67315c6 0x1d9a3a9c953143e)) (q (w 0x1c3a3b2c7650906 0x2b1a4a9c70d0906 0x6ba50fc0671556 0x1e6a4bfc88512fe) (w 0x1ef2571c4990906 0x2b8e5718799091a 0x144c55587af0ed5 0x244c5c1476b835a)))) (q (q (q (w 0x2c4e2b385d29227 0x2cfe3b484870ecd 0x2d063ce84870f35 0xc2a04cc39f0131) (w 0xfcc4a1430b85c6 0x2cde59b843e9287 0x1d725a9c3df1139 0x18342d04b778482)) (q (w 0x2dde5bb874896fb 0x202a536c40114d9 0x2ddc38248f391e6 0x2e1e28985489707) (w 0x2e26163820910a9 0x19de2d786770ff5 0xd144d7855b1125 0x133c2948af68ff7))) (q (q (w 0x1ac05d810e95ef 0x111c255887280d7 0x48c1ab80928177 0x223416544ab8102) (w 0x77c0d7488d858a 0x1ff427c841c83bf 0xb8c34884330fd6 0x2e2e20788df087e)) (q (w 0x1a6a5c6c3710a61 0x231c3bf8b8f8c1a 0x5cc45f4b839706 0x16ac1e94b91888e) (w 0x2e321e9c419072e 0x6660cc831b09a6 0x1a3c1cb81ef0ce1 0x1fac207834f075e))))) (q (q (q (q (w 0x261c1fe8ac289a7 0x1e0c4be859111e6 0x9143ae45ab8e6a 0xd6a5c1c7051706) (w 0x100413c40a98152 0xd6e16d832284f3 0x219232ec65d05a9 0xc7c21848658b12)) (q (w 0xe5c1d7431f863a 0x32c34744318832 0x241c1d540cb8c4a 0xf0c3bb49078bb6) (w 0x14225c9cb83171b 0x13a459a45098c9e 0x2cd62e985d70b66 0x109c40588450be1))) (q (q (w 0x29c44f283231286 0x9143824845854a 0x10040a38b34972b 0x4744388122966b) (w 0x1d7208ec07f0956 0x25743ae412384fe 0x13a414f8b290957 0x202c4cb83f30746)) (q (w 0x21c61d484370246 0x2c4c4bf855f1605 0x2c0e13f884b0512 0x2104594c3a108ad) (w 0x21062708447094e 0x8c2422c8450ef9 0xa742b58b9782d6 0x9fc10d835107e2)))) (q (q (q (w 0x1bf616886fc9733 0xaba03ec03500f9 0x15ca5cdc1a90356 0x2db43824573873a) (w 0x2e7e33489ac973b 0x200a537c40114dd 0xd6a401c4e11652 0x2c2e4fd8b0b0b62)) (q (w 0xe841ad85b113f5 0x138451d8a2d0a22 0x14464b485d08743 0x13a429f8a4702bd) (w 0x256c2e883f11392 0xb0c11982390ad6 0x25c42d089d50746 0x21444b18b6f04ee))) (q (q (w 0x200a13bc27f0792 0x13a651983f18ac2 0x9de3b88277096e 0x8cc11c856b0a21) (w 0x9fc4b883fd0746 0x10862108a6a8a23 0xfcc19189610a79 0x279413f8817138a)) (q (w 0x14fc12487868a7f 0x26fa29fc7b70ea2 0x239a401c70b016e 0x257c3244961885a) (w 0x1926425856904fe 0x6ba4afc94b1315 0x16cc59d8b23152e 0x25a625d84e10ace)))))) (q (q (q (q (q (w 0x262e10d8a971295 0x1d7a4dfc3c30e09 0xc024e2c2450496 0xc74041836500fa) (w 0x9fc5ac407d8642 0x205c5ca875c8107 0x2ad45a0430187ee 0x5c42b582309393)) (q (w 0x245a519c27f1096 0x15ac13f8b9709e6 0x1e6a33cc3f70cf2 0x122e3e3879d0916) (w 0x1d8a3cec28912fd 0x2114438453f8a7e 0x16645ba853f0f8f 0x25845c2453f8a4e))) (q (q (w 0x14fc3b8484594e2 0xa1459a453f8fb6 0xb1c44b8a6e90e3 0x1bbc0ac8b070e3a) (w 0x2a0c4b142c79382 0x192605b8649112f 0x59c168804b0025 0xb9417486710c4a)) (q (w 0xfa4082810307c6 0x1a64365843915ca 0x4d438740138d92 0x19243b8404b8e52) (w 0x41609a871c8207 0x59e21d812512c5 0xea43ae810307a1 0x1a64360869f0b32)))) (q (q (q (w 0x1d2424d859b0d92 0x2dd42bb8783081e 0x40e3bb85850a7e 0xba61b783e90881) (w 0x40e3bc87db0205 0x18e10f806316cd 0x2dd43c187c70ebd 0x149c3e3421f8a4e)) (q (w 0x87c11587830ee2 0xb1c0948734843f 0x4d438c42c78a4e 0x1b2e4a1895e8a7f) (w 0x1c0639986490e01 0x257c10582a10591 0x214429f47c78296 0x1bb229fc7330e02))) (q (q (w 0xc8c1b3813700c6 0xfcc1fe84390e36 0x19243e383df0802 0x19243ae4063824a) (w 0x14fc09782c68c93 0xb1e29f812d0e0a 0xf7c3248a3f0e85 0x18c381453f8876)) (q (w 0x14fc09282c712c6 0x103c5ba824d0ee2 0x1a7c3fe8699043e 0x166c36086bf0d92) (w 0x16642bb87490936 0x1ddc3bc81030b0a 0x40e2c287fa80c7 0x52031c7db00c5))))) (q (q (q (q (w 0x253200ac0910392 0x1d242cc809184fe 0x87e4a687488393 0x15ac10f86bb0e09) (w 0x1d2412681c9123a 0x1cb441241c98b32 0x24e210fc5850876 0x18c2cc87490392)) (q (w 0x253413f893880c7 0x16644a641c98e92 0x72229fc749058f 0x5645c441c98b32) (w 0x2dd44b8876e8c93 0x261c3c147019016 0x1014208896d12fa 0x8343648699112e))) (q (q (w 0x280c2c287010a7e 0x192437647018ee2 0x1da4358866b1706 0x176c364869916ea) (w 0x1afc3fe85df0522 0x161450189290b36 0x176e2e985a3081e 0x1ff42ed81251601)) (q (w 0x1614494859b0d7e 0x1c044b8840f1406 0x1da22edc0630392 0x11340b28325069a) (w 0x5963fe87e7089e 0x5943df83730699 0x174426784f30362 0x217c3f385a30ab2)))) (q (q (q (w 0x24ac20787fd0bbe 0x1a6421d8439024a 0x1b0435f86c90d3e 0x103c2c289290b36) (w 0x1b2434c816682cb 0xf7c1fe8165041a 0x1d2450185850bb6 0x18c0e48701081e)) (q (w 0x2dd44b8875e82cb 0x1e141e3870682cf 0x10ec52888d1064b 0x1a640b383df0802) (w 0x1e342bb859b0d92 0x1c0420781650f12 0x18c50185850392 0x2abc5a841658fb6))) (q (q (w 0x1664048877082cf 0x18c3be40918e92 0x6b41bd8976889b 0x5640f982231182) (w 0x1c1453a82c50586 0x20ac27684cf049a 0x12842d785d307be 0x5940488749089a)) (q (w 0x1d242cc893900c6 0x24453a82c4889b 0x113e226812502ca 0x298c2b28a670081) (w 0x1cdc05b8ac312ae 0x1c7c46881290e0a 0x1134092844f0ebe 0x13b4275840116ea)))))))) (q (q (q (q (q (q (q (w 0x18c2d7882b0ba6 0x2463c1809102ca 0x283447582510535 0x9460948b0682cb) (w 0x45e2b1855b022d 0x133c1bd81fd0879 0x8941ef85d10a3e 0x2dc35d890f0ad6)) (q (w 0x1df4250840f058e 0x18c3a4824d0e0a 0x2482031c1c90122 0x1c14092894d107e) (w 0x18c5ba8749049a 0x24e43a540638b32 0x18e3ed859900c6 0x1e1a048c0b7074d))) (q (q (w 0x92412687631006 0x18e031875116ea 0x15a41d383c70679 0x54c0e6810f14e6) (w 0x72614284010162 0x32634780c90195 0x1b2434c8acd0025 0x15bc029818e8027)) (q (w 0x257407586ef0ef6 0x3043ae827f0d76 0x2b9400082e309a6 0x494360869f0026) (w 0x1a6421c83df026e 0x1a9423b85850d92 0x13343c1883f0d7e 0x17ec50185990606)))) (q (q (q (w 0x10e2000c43700c6 0x2012009c37307d2 0x10fa065c4fd05d6 0x1afc3fe87eb0206) (w 0x592081c6c90d32 0x1ff45758a0d03ae 0xebc01782ee82cb 0x47c1d6402f8756)) (q (w 0x7363ee82e70aba 0x26920ebc7e70fb9 0x10dc03185bb0a4e 0x17ec49c42498fb6) (w 0x2822163c7490b32 0x1de438e80010aee 0x2dd43be8375041a 0xb1c31081c90e92))) (q (q (w 0x10dc03185990b0a 0x934382882f0492 0x17ec3b840018e92 0x241a163c40f0f06) (w 0x154434887eb0ffa 0x1614504843f0a9a 0x2b6439a42ef86ea 0xbbc09b812912ee)) (q (w 0x6bc3bd800b031a 0x89c08b817702f2 0x8e44ae856f044a 0x9fc35d871d0f06) (w 0xb1c12485fb0efa 0x2dc21b80630fb6 0x14fc49c882f0516 0x1d2416380010b32))))) (q (q (q (q (w 0x1c1421b80630fb6 0x1df2000c749049a 0x1d2412480010942 0x1524289895e8003) (w 0x10fc21d836707be 0x4a43a340638c22 0xf8c4b942498e62 0x2c5a163c43f0876)) (q (w 0xbbe3c186ef02b2 0x252a19ec94b0581 0x24c16582c903d6 0x7ae10c806102b2) (w 0x1b2434c866b0ddd 0x944355873486e7 0x2a3c04442518562 0x94609286ab04a2))) (q (q (w 0x864030811d0679 0x7360e6877a823b 0x2a1a19ec0ad14f1 0x6244a543af8c22) (w 0x1c221ecb1f0346 0x1c639587690802 0x86c434861104a1 0x25c06c42518c22)) (q (w 0x12b421980eb0316 0x4bc377877b00c2 0x1bba226c1250222 0x1aaa227c735067a) (w 0x7c39987690c22 0x134e00f8788899b 0x1bba275c9290aee 0xddc1b3861103d6)))) (q (q (q (w 0x1a6421f87710efa 0x13ac2cd8a090d92 0x7ae00084370b0a 0x2b1c3238aab0399) (w 0x1d7441f831b00c2 0x1a943f581930dde 0x8fc0008585039b 0xddc1b4833303d6)) (q (w 0x19f428544ed887e 0x1a1435486e508c6 0x1abc3de87dd0d06 0x1bd40e786311556) (w 0x24a42bb80b7158e 0x166c2a6854f0aa2 0x42c284ed0d7e 0xda41ba833303d6))) (q (q (w 0x1c72231c43f06ee 0x118c1f1875d0516 0x118e21d81eb047e 0xf8c419844f0e39) (w 0x8320e6c3df039a 0x1df423181cd0d7e 0xccc1ba836906ee 0x42c2843f0876)) (q (w 0x161412a81eb047e 0x7ae1288770839b 0x1c72106c1cd0002 0x1dc409481c98392) (w 0x1a3a227c1cd041a 0x360608041001a 0xa743f381b10699 0x19c4006811d0522)))))) (q (q (q (q (q (w 0x1bbc39a82ef069e 0x1fac1d485bb164e 0x4943be800d8ffa 0x4275859b0d7e) (w 0x8342278585086e 0xf8c0e683e9026e 0x1a643b8877d15de 0x4275859b0d92)) (q (w 0x4761068585086e 0x83408e81c90ee1 0x1ccc19e86ec823b 0x20cc38e84010516) (w 0x6c609c8141047e 0x40e6811d0262 0x2d54266875e823b 0x250c58541c98a4e))) (q (q (w 0x86c1d7854306b2 0x1dc427084bb0c22 0x1d720e6c11d0002 0x7c3be8a090af2) (w 0x1dc400084370b0a 0x1ff40eb41cd839a 0x2d5434441d78fd6 0x12b40c48478841b)) (q (w 0x8d4492877b0aca 0x1a240b880b7158e 0x1fac3ee83ab05c6 0xdd42a8843f0d22) (w 0x734106877d1412 0x73608e80010b0a 0x3f401b832101c1 0xb0404b82570016)))) (q (q (q (w 0x18410c861101d6 0x1004505810d00d6 0x29a43af871b0dda 0x4a4097883302ce) (w 0x38609284370222 0x10f2088c4cd0f19 0x83625680610432 0x20cc0b383410e35)) (q (w 0x2cec10686ed026e 0x1d9c22384ad1722 0x1d7c58d876f022e 0x3840e481110e66) (w 0x7aa088c4370606 0x1df400081cd0262 0x43427c844c82cf 0x28e414287831282))) (q (q (w 0x2b9417182e70ee2 0xdd438e84010162 0x1b1c3fe86b902ce 0x3842bc859b0d7e) (w 0x16141d481310252 0x73409283030002 0x9443be40e1823a 0x4c1f1800c82cf)) (q (w 0x10e40928437026e 0x6a4039400d86ea 0x43439a86a7165e 0x3438e80b1050a) (w 0x59c1ba843907be 0x1afc36486990ee2 0x42c285790b36 0x3607081cd024a))))) (q (q (q (q (w 0x34088801f0ee1 0x4740e68001086e 0x40e680e10362 0x1d8400f8784801b) (w 0x36006882e8027 0x24fc31881d913d9 0x3c16a407385c2 0x1aaa070c30d060e)) (q (w 0x1cd4088c7710bf6 0x104420780010f06 0x190c015411d801a 0x111427f830d065e) (w 0xdd417382e1127e 0x1c74058806e8057 0x472037c6ef0292 0x20fc5634167847e))) (q (q (w 0x17e439a88e70eba 0x1a9431a802a8363 0x1b0435f86c90d3e 0x6542bb877b0b36) (w 0x1d7405b8ac70ef2 0x1df40c985af0b0a 0x10440b387350362 0x954000800d080a)) (q (w 0x3420787830b0a 0x3420887348057 0x59c11f811082cf 0x2cc400541118002) (w 0x17342fa82df03c6 0x8d415582a90aca 0x20fc0b8867b158e 0x59c08885af0eba)))) (q (q (q (w 0xac00684050002 0xae006840f0f06 0x1bbc03780ad1261 0x50438e84010e6a) (w 0x1014000811d0272 0xac092800d0822 0x36006840f0f06 0xae3b0828b0e41)) (q (w 0x18aa006c00d105d 0x2e62037c0a1013e 0x2f422a409f8c22 0x2b600687048143) (w 0x2b2088c5770b35 0x24d208ec75d048a 0x2c743be4167830a 0x2c943bc41858ee2))) (q (q (w 0x1dcc2cd80590aee 0x87c34a82e710ba 0x2ac1ef800b0876 0x16144278817017e) (w 0x1dc20d8c11d0002 0x2b40d881c98496 0xc8c57f807c8363 0x16c431381ed09ce)) (q (w 0x212c4af82890bae 0x1f613f83510436 0xaf419189691239 0x1f41ef83f307fa) (w 0x57c14886db06ce 0x21441a8839311b6 0x269413f809f106e 0x16ec3c187710efa))))))) (q (q (q (q (q (q (w 0x3400084370752 0x36230811d015a 0x1fac3fe82dd02c9 0x1de42bb859b0d7e) (w 0x195c3778065164a 0x1dc42c282c70cd6 0x1f64f7877309f6 0x2174475854d0b35)) (q (w 0x1f434886950ffa 0x16143c1828b0e3a 0x3408e80ad0002 0x36056824b0362) (w 0x25f44b7808312d9 0x149c3b885fb04fe 0x1f62028783030a 0x1f2041c4bf10e5))) (q (q (w 0x3420784110496 0x360568001023a 0x205c5b583df0579 0x1dec08e80010752) (w 0x1f605681c9001a 0x59610d84b100c5 0x8642ae8b2b0349 0xdcc01784b500ca)) (q (w 0x1df41ba8af70ee6 0xccc4bd83df02ca 0x1ff434c843f0876 0x1b24081869f0fd6) (w 0x15dc2cd86c10d7e 0x2dac14587790e3a 0x474000858504fe 0x1e0c0e4800d0ef6)))) (q (q (q (w 0x722017c0ad00fa 0xbc20784110b56 0x3600680ad0ef6 0x86400583131501) (w 0x1bbc200806b0152 0x1dc438e8b070e6a 0x4d409f81250002 0x2b4006813d025a)) (q (w 0xbe246882e801b 0xe143914065801a 0xb641d7898b1666 0x254c3848b8109c2) (w 0x11842dd861100ca 0x123423f8483090e 0x1f7c1928001001a 0x1c3a032c00d091a))) (q (q (w 0x29f4420407d9706 0x11fc18184990dba 0x2aac36540ad8c22 0x2b43b9806706fe) (w 0xea410d86110ef6 0x403e800d08fe 0x20ba056c0650efa 0x1f400680ad093e)) (q (w 0x2cfa032c77100ca 0x1c8c585407d848a 0x2dcc1d7898b070a 0x16ec3b2876d0ec2) (w 0x1234241848708fe 0x2e0c00082450c22 0x3403e800d01b6 0x1dec03280db1706))))) (q (q (q (q (w 0x271403280db1706 0x127c3b9406580ca 0xcc422b407d8efa 0x1a2403240ad866a) (w 0x149c0c2800080cb 0x476269870c8207 0x27fc383827f1245 0x47608e8b5502e2)) (q (w 0x5c438482d91611 0x120c000877916aa 0x2dca0b2c00d091a 0x1b544d2877304fe) (w 0x118429385bb0ee2 0x5920d8c00d091a 0x6c603281b10496 0x736387801f0f15))) (q (q (w 0x287a009c0130e11 0x4c38280b7816e 0x10dc08e8499039a 0x194115800d0002) (w 0x1ff443240138362 0x47614886910fd6 0xd4420788db00c6 0x1dec13f809f0436)) (q (w 0x4c3b889a50f06 0x11fc00085bb0206 0x6c42938065001a 0x2d5405b86dc80c7) (w 0x3400087050ef6 0x18c12581b100ca 0x9fc491808280c7 0x27243c6808382e2)))) (q (q (q (w 0x40e23084871226 0x1e2c48980831391 0x2dac3c640838206 0x127c5b587848207) (w 0x20c0b880bb0206 0x19400680010d9a 0x1c3c24387108107 0x19ec56f88ce8207)) (q (w 0x1c220e6c7110363 0x11fc0e6849f0362 0x127c16c87728363 0x1f843be86cd1516) (w 0x34000806500c6 0x1c14536810480c7 0x1dec36a802f09c2 0x342dd8771134a))) (q (q (w 0x1cd2017c52700c6 0x2e0c0968771013e 0x4017801301b6 0xf1c4a9401380c6) (w 0x1a24009402f95c6 0x5945aa870e80cb 0x34000802f00ca 0xbe0318013027e)) (q (w 0xa2c01584990e4d 0x1c145ab822b016e 0x4fc09c802f00ca 0x18c00680010026) (w 0x1c8424f872a8027 0xbe00980828057 0x1964e483c70205 0xf32041c3c70b71)))))) (q (q (q (q (q (w 0x2c411f8071093e 0x2e441e381b10056 0x4e4092847f0106 0x18c017813f00ca) (w 0xae000800d0026 0x5c45c880bb0361 0x1940158b8310b2 0x18c009802f027e)) (q (w 0x6006847f0002 0x363ce8207170d 0x2414009c0010eed 0xbe1ce80f28057) (w 0x1d72031c9bf0025 0x1962032c527030a 0x236c39a8773083e 0x1943c1875d062a))) (q (q (w 0xac03182450aee 0x4c1df87790026 0x11dc3be40658ee2 0x1afc35287830ee6) (w 0xc042c285770b36 0x1c63bc80db0026 0x18c03883bf0025 0x1963b880651226)) (q (w 0x2b9a038c0490b8d 0x2a8431440838732 0x92c031409f85ce 0x28ca032c065016f) (w 0x1dc43ae80f38c26 0x18c122801307ee 0x18c125802b00ca 0x45c940658ef6)))) (q (q (q (w 0xce41d3410380ca 0x175c0e3856909e6 0x184c13f868b151a 0x6b43ce410587ee) (w 0x1cbc01a806882cb 0x86c5bc8b0302ba 0x594457877107f6 0x194258860f0512)) (q (w 0xac081801307ee 0x1dc2034c06301b6 0x1a40818013020a 0x1341bc8638820b) (w 0xb8c3b9877d0dde 0x25fc16181ed08fa 0x16cc27888af106a 0x25b4092815d1632))) (q (q (w 0x2a3433c85d71626 0x4309827f07f6 0x40c00983f700ca 0x41404d87710056) (w 0x4c1df806300d2 0x341c0876a8003 0xfdc14484b10f3a 0x2dc000400d8c1e)) (q (w 0xea400681028003 0x19cc2dc801300ca 0x600983bf0002 0x40c1fb80f30ee1) (w 0x600080130056 0x4c00083c3156d 0x1824308878e8003 0x4e08b878c801b))))) (q (q (q (q (w 0x1f243e78b69022d 0x342dd881f0f3e 0x1e2c00987848057 0x182c3068013881e) (w 0x342dd881f0056 0x1d241e4894c8057 0x1d5c08b875a80c7 0xea43a887550e9e)) (q (w 0x1a6207811680cb 0x18e3ae80631739 0x26e3f586a5013d 0x10fc02280490d22) (w 0x27e173858b10fe 0x182438b80690e21 0x1dfa05bc7130bee 0x40e2bf80f38002))) (q (q (w 0x40c07988cb04ed 0x23342bf410380c6 0x40c0798511020b 0x18243bf410380c6) (w 0x1c2a0b2c0010206 0x1941e48247016e 0xac0b280f30bee 0x9da032c0010206)) (q (w 0xf2438780b7848e 0x40e3aa80010f92 0x40c0b2c5111199 0x1f2403183c90e1e) (w 0x1c3a081c0650002 0x40c01583c9048e 0x403287c90eaa 0x1c2405b874c80cb)))) (q (q (q (w 0x594000879f0792 0x1e7c03183c90e12 0x1c22031c0650002 0x18c01583c9048e) (w 0x4032879f0e9a 0x1b143a4402b920a 0x1dc2031c0f30792 0x19603180f30c1a)) (q (w 0x18c5c185111289 0x3cc1e4802b00ca 0x2de1e48b8280cb 0x18c032860904ee) (w 0xae482802b01e6 0x2222031c6090741 0x4d41f5806584d2 0xd1c2ae83aa8207))) (q (q (w 0x50421f416593d6 0x6c61f582b2830b 0x240c4a3826f13a9 0x114c0bf41cd92aa) (w 0x8a0ecc1a30336 0x17220f5c459038a 0xba106c5c50a9a 0x1224448402f87ea)) (q (w 0x146c17a8aac843f 0x111c254847284a3 0xa0c14e42558b1e 0x2c1401f87c084af) (w 0x5e449288be84ef 0xaae1f0831a8513 0x1f4a163c4a908b5 0xfac4c985c30b4e)))))))))) (q (q (q (w 0x23844ba83ac85ab 0x23dc16242dd8fd6 0x10643ee42df82ae 0x11c441642ef872e) (w 0xc0627b854485eb 0xc4e173837511bd 0x38218ac32b064d 0x2472192c4d10a5e)) (q (w 0x210a193c5af0bf2 0x4dc4fb432f8696 0xce61e787c48663 0xed219ec1d50a61) (w 0xf844ee434781ae 0x11cc0f485248697 0x215c165434d88f2 0x24ec1624351858a))) (w 0x210a1b9c5f10592 0xf94130826b0a66 0x37f87da 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,216055242866692),(3,117658348609669),(6,1157564208629350464),(9,594280739471172763566899650624),(10,515044718533180521813973803150),(11,103366240837765),(15,1008912431551160473),(17,71335183677961894102401192),(18,63145550647122476797166260155119534116),(21,1139536063473451095),(22,108203214755541699262603271),(23,140202430685341),(32,87421443301508),(37,8486204919017993150497),(49,9335174030110903541857),(50,2535603292888472296343973581291549),(52,4685981958111478079561),(53,8117414157133615865989),(55,1842001386330562566),(56,99135754586070623149301765),(57,59485508672314747789346716269643661385),(59,5903674260050381176964),(62,131954818097257),(65,12618104422856248205331),(66,609136323133382041685091147919),(67,67103020661321796974485639),(68,711654512695975969),(72,990907379897245849),(76,6567757048903082606739),(77,562166078375953813200379337870568524398596),(78,2515249074903823188992562502352900),(79,141574580437472461531079393268393857777689),(80,869294245227520157),(83,815233455163998236),(84,8117414157133750182035),(86,1044961022799651021),(87,815247201072816281),(91,139104932913332),(92,846776247090651269),(93,127008962584740),(100,983027758704023976658424029188),(101,886400735609443500039659511887),(102,77077544414117043620905126),(104,1080973868241920017),(106,74357461301979076927676551),(110,1121523314164293729),(111,2109610787560103656660681550405655),(112,812186592599971416576866459718),(121,16980574295),(122,788222854730760324),(124,1148557009912447198),(129,309521886338924840859684020249),(130,16711680168),(136,1693419988264484965),(139,4685981958111276752969),(142,13024261573393068515350),(143,7261830582517546880698291272876055),(144,9408884439712303276198),(145,139101174472756),(153,8264843959344669401113),(168,13577312602188096593959),(178,7261949424761318277198635013365830),(179,7261830583424462606339795325353990),(194,12986944728737795022865),(199,74357498236005667501834374),(202,9408965504507206557855),(203,314473646385412920766806753312),(204,555404300916011507175164874957569668005961),(211,213858904293420),(216,309519165702428374188352077853),(217,114861087508177387602190381),(218,126035128849273411609174061),(219,9408947495606993559729),(220,107598678058756990325727277),(228,12885893145),(230,77380144799395826363531423),(233,14093884496544902029359),(235,124826276812127629019258942),(236,586837986777181534616590286980),(238,126455716831366),(239,105015844151468),(242,76473745654672370307825840),(243,596759340149382546285063635079),(245,71335183677961894102368397),(247,13134590742770001485897),(253,1842034374364053553),(255,111225344855152483302383633),(262,1711436585126035516),(266,106115355779217),(271,99136086636478846428848196),(272,8855301943827497287845),(278,85770296369245),(279,15348154987922225438742),(292,9371657643955940237345),(296,9408884439714182652111),(298,1121527164602982598),(299,1139516821416157343),(300,9408654724793481027741),(303,14020088509751603191861),(307,14020088513050473570349),(310,32945590042491546430193692),(312,1153027618150523025),(315,1148550411634647175),(316,1153060609606402205),(323,103915996954781),(324,1044961019779252357),(325,16980025501),(326,314473646569853338256736239648),(330,1819524072808636460),(332,14093884494344268242975),(334,106115691282591),(335,140200686117036),(339,140200551743647),(341,15053106167432971141196),(342,72241841050086833722220694),(345,309519165702428384634585186336),(350,564565339910063281546428383264),(355,9187519006130528878756),(362,63140865388220205712173265938026971165),(366,68626588210679803741823939762308300822),(367,9445746381771072979101),(368,13208364209366677250121),(372,12986944719391476154397),(375,12618144960200965808201),(377,4686035998005518393373),(378,869294245563146388),(381,124809335308436),(384,5111763979158803083382923770331308),(389,12101960436988187844616),(393,279805582297442755326731616278),(394,12101532537847171063878),(397,224306412503116),(399,1008928926440464542),(402,54504919637412299927881254596147462193),(403,1148557009375502524),(407,28715308972093318854197292),(408,12986944728737324965905),(409,1585320401457225760),(412,314474553374993101358885568606),(414,111225344855152482161401903),(416,477901681024119830797096222852),(419,4990022472863264961729953019347078),(421,14020088509751603503195),(422,628947897750361596845895565510),(423,15237582624165011775561),(424,9445602263833949544608),(425,279807698323500492044639010848),(429,125908712800453),(441,77380661425339424266764448),(446,6815166954715201037145109479039009),(447,34897455101276050864788056354086357678587692687389),(451,72845344589573134576918664),(452,77380144857962415681773744),(456,1080987069898621072),(470,1540282755446259734),(473,108313439240333),(485,84120693375048),(489,15495837029652341907482),(490,16712130662),(491,2454463750954141640928243824713757),(493,1004404982089474194),(504,9335174033410109538533),(517,12986944727639021322271),(522,12986944721041146249247),(526,115465033918161135642271766),(528,77380661420846272550281435),(535,9297861653862831333392),(536,12618144968447303016470),(537,1071984270166769830),(538,140204444623077),(552,107599010140684363212816420),(562,108203214755541699262930991),(565,35666890761360860283920409),(566,16644751479),(567,14020088513050473963612),(568,106115557138606),(573,77078356174462170833584300),(581,1080990367828746281),(597,135802303709236),(621,107599010100150317097787465),(623,33853944789827131569438764),(628,1139547611097530597),(640,933445177517486532621052477519),(643,38387490413869084560539692),(644,33854018585804027250196524),(646,38085258954455229361668140),(669,9408979023553701093557),(670,9445881522749001294014),(672,136905304703000),(683,12618009843414641926169),(697,1126035161941237938),(703,2039832),(715,532533),(724,14020088509751603200059),(726,14093884494344268259387),(732,1080989268317249641),(743,9445872513898734149806),(752,38387453493361538668937248),(753,9408947495606255362220),(761,7896021713497137275014),(767,616568497283720817802066059390),(778,1121531563320606945),(785,213861052039244),(786,218254266122244),(790,99516138307731),(791,2039880),(792,216060075294796),(793,3547417),(794,3514697),(797,1153027619291390109),(798,17531343052985563626119172),(799,3350821),(803,3350823),(805,217707194990636),(806,222105241501740),(807,224854020571180),(809,564567156582745544208336289949),(812,36574286151890077655572502),(813,3252549),(814,1747451636101980164),(815,3252551),(816,3318097),(819,4169450589554852831249),(820,3481929),(822,222657145061452),(823,126035128804232467466305562),(824,217709342736460),(825,1026930677478531177),(826,14020088513050473963580),(827,1153061709319733421),(832,3449175),(834,3514711),(835,111225787599526599590420497),(844,3514721),(845,140754200354985),(847,3416421),(848,3088741),(850,3383655),(852,3481959),(854,1148557009375109293),(859,299617157098894249323277975569),(860,3481969),(861,103366241173657),(862,99517749076101),(865,448179029088864419654016999516),(871,8412616104406569263134),(872,15200680133768086650940),(873,3416445),(874,126459139006569),(875,4686036011203080978492),(878,125357748330601),(884,2140029502325107515398),(891,111225344864159682557190192),(893,136905774579814),(894,250091091644622533893229264902),(913,139103053660364),(925,1144031963700273247),(937,1080973873006977129),(949,4888635188481643205678709427503273),(970,309521583664748079433830891549),(978,74357498236005668642668679),(980,574473093641755076055350427813),(981,12618144951404268347417),(983,963883583378350217),(986,8855464099249048592480),(993,138553766912117),(994,14093884498194371297374),(1000,9076870068535266394247),(1001,37783101318059662709833774),(1006,12618036868861838114889),(1009,14093884498194169839678),(1010,6383316631413488566420),(1012,869294245831483545),(1013,3383639),(1014,1481735960290443286),(1015,255044061059611549399232200712),(1016,3121505),(1017,309521886338974382107604516944),(1018,309521886338974382107604516896),(1019,37783433323428041827393568),(1020,1071984270166614182),(1022,3383679),(1023,1148557009912430812),(1024,1157562001754161216),(1026,108203214782563847118823494),(1027,10268639304),(1028,8053653528),(1030,1157565308677881920),(1031,1157562001888608320),(1032,33854018585810625662386222),(1033,77076142159802075190575246),(1034,77078356138423477673042079),(1035,1148557007965921461),(1036,314470925711973432398193434694),(1037,1062977070778040389),(1038,1724931989905735712),(1040,2393596711475411687861041419141193),(1041,105563384512576),(1042,292183169190877664491053039648),(1043,309521583664748079435978604576),(1044,139104932995303),(1046,846776247426293908),(1047,1253448),(1048,869283249036443676),(1049,84122639171612),(1050,106115355779241),(1052,38387564205347329960124424),(1053,14130714927699797540944),(1054,3023207),(1055,10268876852),(1057,3320765255823988736044),(1058,9445881516149313994911),(1059,12617949331),(1060,99515802632324),(1061,9445872513898734166197),(1062,9445881489758954447001),(1065,139654620700759),(1066,9445872497403912134830),(1067,105015844151461),(1069,140204713124072),(1070,3449209),(1072,8560329678483520290951),(1073,103366241173661),(1075,8892235973167320187016),(1077,12147925126),(1078,14020097521897922011165),(1079,869298093920936096),(1080,9445872508949119623325),(1082,711652310518341665),(1083,14093884496543895789647),(1084,3449161),(1085,257520848090832965900827885576),(1086,257520848017045989606123896840),(1087,257520848090832965900962103304),(1088,9445881522749001547998),(1089,76171182117838041390874820),(1090,139100905971886),(1091,115461875466333),(1092,309521886338924840862301519904),(1093,309521886338924839761984585760),(1094,9445872497404247769248),(1095,178676679950412),(1097,12618144956902162448454),(1098,9445818464106941358256),(1100,309520072655047512638869700640),(1101,131956697178221),(1102,12987016787981905764384),(1103,1544788004811014176),(1104,140204578291884),(1105,114856808327471982779474047),(1106,633901471333153050184327233708),(1107,14020097521899533074524),(1108,114852565098911131373248581),(1109,99517815898244),(1110,62870636653085369849487502),(1112,99136086609449551411879961),(1113,14020592917858611003484),(1114,257520848017045989605989679112),(1115,99136086640987943144570948),(1116,14020088509751603462227),(1117,63145550647122476797166260155119796292),(1118,103367843513964111937658905),(1119,1044961022799282309),(1120,279807093712985204193264795680),(1121,2353026940507877404997256078737476),(1122,99517749108884),(1123,12886376473),(1124,900799097895395409),(1126,12886278169),(1128,864776896871931929),(1129,12987070831177568067609),(1130,77078245480485829578571935),(1131,38386973855493775927328800),(1132,9445881522749001547966),(1133,86867257270295),(1134,108203214782563847118676038),(1135,29319919505397767626555414),(1137,9445602264933125587089),(1138,9445881489759759761553),(1139,9445881516150320652447),(1140,99136086640974748803342353),(1142,1843320),(1143,1843241),(1144,66497856833787026402869393),(1145,1148557008704340161),(1146,77077322904563873509220500),(1147,106115557081245),(1148,1026924081684324520),(1149,9408965512751395758175),(1150,124825428261900238379884582),(1151,1148550409084117152),(1152,99517749035161),(1153,9445818439364976574623),(1154,1843368),(1156,135802303979684),(1157,1153027619626934417),(1158,1153027620096696465),(1160,347129557624287590739122175088373864742934),(1162,1139548159779283132),(1164,4686036011203080994878),(1165,1035937873579024425),(1167,9076843046387410083975),(1169,124807187701924),(1170,124806717800596),(1171,77380661420849018577494191),(1174,1080989263015518249),(1175,886400735498763035596462563366),(1177,9298023808193663434908),(1179,12885893161),(1180,16644571177),(1182,13208413748962578186278),(1185,16980353230),(1188,9445881489758954578080),(1189,139101174472878),(1191,138548934615101),(1192,77380587593330981445533873),(1194,9445818439364506919072),(1196,14093884498192089202719),(1197,125355601207437),(1199,9445872508950931841198),(1202,126035128867289459990429732),(1203,99136086640987943144554504),(1205,1080994217999442085),(1209,1837530776884428881),(1212,106113676836880),(1213,12987079838376621506589),(1214,106115690905630),(1216,1026918033095172228),(1217,9445881522749269713084),(1218,15643410998736504864862),(1220,14093884498193632993367),(1222,12987016787981905797152),(1223,107599010140684363347304516),(1224,14020097521898996146236),(1225,14020088509750529450013),(1226,9408965508355497582782),(1227,1148557009039663292),(1228,1139542110049312935),(1229,14020088509750529368109),(1230,114861087508177387602452557),(1231,77380661380308928101482672),(1232,108203214755541699464142895),(1233,702645111263600673),(1234,141295566585920),(1235,1035941177416278183),(1236,120960708673605),(1237,122609975935006),(1238,99135754491495030974652441),(1239,945892580172179116144766607392),(1240,1035953269896061033),(1241,940942028867007175288410374204),(1242,99135754568059523376398344),(1243,8117513251720191443078),(1244,1144046262788169902),(1245,14020097521899197530172),(1246,990910128676315293),(1248,106114751266832),(1249,14093884494345342033979),(1251,9076883578782177681577),(1252,1080990367828877417),(1253,314474553190431072933779046432),(1254,314474553190431071832119697437),(1255,1824027674583752780),(1256,8560329677933764706449),(1257,111225787599528250737033264),(1258,132504104681649),(1259,138000857333908),(1260,869294244891959444),(1261,9445818439364976574609),(1263,633902378359595187678180262094),(1264,1139547611433148585),(1265,14093884498194169970782),(1266,1153061709319905485),(1267,62870636662092569238446220),(1268,99517749117085),(1272,2576175538225075449395465706487852),(1273,1148554809681158351),(1274,299617157098853710880593018912),(1276,12986944728737324933137),(1277,9445872513900143747292),(1278,1148550411634352305),(1280,299617157098853710880727236640),(1281,1080989266169765993),(1282,9408979023553499766974),(1283,13872514559911377379401),(1284,299617157098894243277373513760),(1287,8855513613009849483408),(1288,616563963369094323334083297414),(1289,13023964332520066842716),(1290,9408924951216752156825),(1291,8892362075606959333524),(1292,314474552969101674194794111049),(1293,9335178527112722612397),(1294,8892375604550803300525),(1296,140204444623079),(1297,9187550532977523703905),(1298,12986944724889504325663),(1299,1062977070912282788),(1300,1153058410315260133),(1301,12987079838376689066064),(1302,1121526065091354820),(1303,7464543298107294035887320063410245),(1304,14093884498192559169598),(1306,140204444549313),(1307,13023964332520402362460),(1308,140204712665245),(1310,140754200355045),(1312,1842020078028251140),(1313,56826890376898315890425389822840610820),(1314,9445602263833949479057),(1316,1148557009912316094),(1317,7121298999747663880337),(1318,9408965514402811355326),(1319,1012738319093439253095324467204),(1320,106390158108042179981795401),(1321,37783285731457754636484630),(1322,111225344855152481960271920),(1323,9224480049372071608498),(1324,12986944727638283100185),(1325,8117513254468970586246),(1326,9335174025162362724533),(1327,9445881516150320775343),(1328,99135754491495030840434713),(1330,12987016787982039638033),(1332,1031427680908943508),(1333,9445881521099398504670),(1335,1153060609606557853),(1338,1148557008569901247),(1339,1062977070777835684),(1341,74357498236005667501842567),(1343,12987016787982039588881),(1344,7121289985950399856799),(1346,12986944728738600050713),(1348,123323420671532149682978848),(1352,1153061706366836926),(1353,1135039063399170237),(1354,77380661380308926490812592),(1356,12986944727638752878617),(1357,12986944727638752878621),(1358,1148557009375502556),(1359,13503584177088541343783),(1360,12618036865012607426579),(1361,9408965512752537133215),(1362,1044961022799282325),(1363,1144046262788145329),(1364,1031427681311695017),(1368,20771540473459218784380794667799199812),(1369,12986944728737324982289),(1370,1080990362527146057),(1371,10201538625),(1372,31133566520765789206003734),(1373,309521886338924840860489351197),(1374,279805884528888644087987830792),(1375,7261417110544757609586151284875302),(1376,116010624778388),(1377,140202699489439),(1378,9335097462319832539309),(1379,1139510223205376148),(1380,103366643851412),(1381,99135939067026007887781958),(1383,1153061705090981983),(1384,1148554810687889640),(1385,115457101795695841518559319),(1386,108203399286036679835312166),(1387,628949711471195467459417866432),(1388,7121289985950399848601),(1389,1031430430090764457),(1390,136904834941028),(1392,136354877857879),(1393,1035953272043544681),(1396,2454463750953809599533817541165073),(1398,6936696433977169444957),(1399,12987016787982040137801),(1400,74357129229057799958372487),(1401,1080956277666685031),(1402,114852565098911131977130029),(1404,869283249305419806),(1405,990898029350322228),(1406,14020088509751603241019),(1410,1148550411634647238),(1414,1085497268072390852),(1415,61151911480016112704235382378603331625),(1416,1157565304919687264),(1418,1148524020670898357),(1424,1085497268072390820),(1430,9445872513898734067886),(1435,279807698175895012607363776544),(1436,274855634311405921422960656412),(1438,74357830281905344559308966),(1441,7121298999746992775313),(1442,9408961000907847622825),(1443,623994323909329235073576566948),(1444,815247201408360596),(1445,34155954870289456265691158),(1446,9482747976646218530880),(1447,9408965514402811355295),(1449,12987503185538090344480),(1453,1112516666678870180),(1454,14094388902452416749655),(1455,15436013655),(1456,1153058410315161769),(1457,136905371926630),(1458,9445602257236074406041),(1462,11274723353),(1464,74357498236005667501695111),(1467,12080971801),(1469,77077581330138582339649705),(1470,1139547611433074881),(1471,8855473075661977755750),(1473,139103724535960),(1477,4706091006520444807941596649881622),(1478,1253472),(1479,1139547610426122409),(1480,1044962122512277637),(1482,10201538613),(1485,139650795937950),(1487,128452205617149788461277209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e21c2c181157d 0xec21c9c375080e 0x1f3a1cec5530ab6 0xa8c14743a18946) (w 0x19d21d7c2530352 0x1694453850106fe 0x1ff436086d309a2 0xdfe36386b90d7e)) (q (w 0x26a1d8c49b0b35 0x26e02480450b16 0x11021e6c05510c1 0xfa61b783cf87ce) (w 0xc4a1f6c6171451 0xda446f43f38822 0x2dc40c743f7881a 0x3f61ec80fc87f7))) (q (q (w 0xf6613584d90419 0x4dc2ba83eb15d1 0x10664ea861c87fb 0x952163c447058d) (w 0x95622386fb0bfe 0x100e18e83210805 0x1a8a21ec40f1395 0x5544ed444d8d32)) (q (w 0x115630b869a889f 0x118e0a9894916c9 0x23da23bc3750a61 0x51c23ec9030416) (w 0x143c26444878c76 0x252c4a844b58a96 0x3fc41944c98416 0x134e2718b0c899b)))) (q (q (q (w 0x11602480450c49 0x126582827705f9 0x281a13bc60514d5 0xc1c2aa86350d92) (w 0x136626885751186 0x14f2264c6110991 0x52273c59314ea 0x56104814d00fe)) (q (w 0x10fa273c5fb09cd 0xc8a275c417025a 0x17e44f240818102 0x16fc59c87c489db) (w 0x1afc12786d30ffa 0x166c48c86d70d82 0x2462278c5810b4a 0x18444af44f3882e))) (q (q (w 0x160420b83d689ff 0x142e09a84f087af 0x142a288c4171509 0x1b2434c843b027e) (w 0x142e2c085750b36 0x16b442182630535 0x16942ef89e303b6 0x142a14dc66d0caa)) (q (w 0x15d44dd450b87d6 0x14be2da89de8a3f 0x17bc2e781ed1101 0xda420a41ed8b5e) (w 0x11602286708a67 0x16941f5857d00c9 0x5961a2816480cb 0x6fe12981bf03bd))))) (q (q (q (q (w 0xc020efc1391575 0x271c3b5831d06aa 0x288c2b789e9040e 0x163c1e284c10776) (w 0xc0624c859a84a7 0xb4a1a2c57b0695 0x157408f42d3801e 0x1a943f583ad0756)) (q (w 0xd2e0558236823f 0x2a24cc8bf0015 0x115a24cc49902f2 0xe843cf453d86b6) (w 0x14f21d0c7530eb2 0x93c13644ef89de 0x9b60a582c0849f 0x14f62b385b716f5))) (q (q (w 0x8ca12ac4a904a9 0x14fe11c81791156 0x160c49e8a9f1009 0x229c1948aca8a9b) (w 0x18d436086d3062a 0x15d42c0859b0d92 0x28c40ed89e28a9f 0x158e5798b7e8aab)) (q (w 0x9522d5c4ad1721 0x2fc144425588c2 0x97e2be825e8513 0x32a2d9c61110e1) (w 0x124c08840cb8b16 0xec62bb83b08223 0x5920e6c61b0399 0xb941fb41658b16)))) (q (q (q (w 0x16de2c5882087ef 0x1362081c57d0205 0x124c1bf44d9893e 0x26e028809a86ff) (w 0x662192c52d0649 0x12343bd4199892a 0xb5c269452d8ee6 0x180c2da842085af)) (q (w 0x134e0d489328843 0x14222e2c6170b41 0x141c0ed85290692 0xd2648c87c50872) (w 0x2802059c0b30471 0x16141bd812f0822 0x2b6c41a819c8a13 0x63a294c4bb02e2))) (q (q (w 0x185c481418f85fa 0x10cc01c81f085fb 0x267a01cc4a7031a 0x1cec21d418d8c0a) (w 0xc6c4b983ce8b8f 0xf3e544840d080e 0x1a7c26e81b90a3d 0x40427841b98da6)) (q (w 0xf841e9843b0dae 0x103c364869910ba 0xf4e20785548203 0x110226ec14d0591) (w 0x14d2097c37b025e 0x1b2434c843911f6 0x1142278c6c70d72 0xb944da45c9859a)))))) (q (q (q (q (q (w 0x4e413281b08b9b 0xda4172887e8363 0x101c1cb88248b9f 0x175e04d86908ba3) (w 0xfca2edc57b1561 0x22842fa43f3818a 0x98c28345238a46 0xfac52c425d84ba)) (q (w 0x10fa2f7c37504c7 0x75423445f186d2 0xca42df41d183a2 0x132a194c3e70872) (w 0x117622b845d02e6 0x14ba0c8c0330321 0xd5c04343218642 0x24c0468337071a))) (q (q (w 0x2752029c07b00a6 0x86c13f84c911f2 0x21e1e1801e80f7 0x1d72046c8ff0eb9) (w 0xcac454433788e2 0xe3600087808657 0xa7423881770471 0x2a9411c42a18542)) (q (w 0x16142cd44699246 0x11f623e863a88e3 0x132613f807b0595 0x952190c4250641) (w 0x13e445242558a1e 0x205c4b582388a5f 0x1e9a13fc27f132e 0x27322ffc5850b06)))) (q (q (q (w 0xe343d6460387d6 0x229c19483488c17 0x40436987fd0d32 0x98436086bf0d92) (w 0x160436b859b04d6 0x4061f585a50aea 0x27c20bac1750165 0xc443d7434987ce)) (q (w 0xd3455380dd03b2 0x220c3bb831d1446 0x231c1f686190c02 0x111c51e81c70042) (w 0x8ac3bc8a2d058e 0xf241d287050b1e 0x7661d282c68043 0x1d7422584b30041))) (q (q (w 0x5c405b81d902e2 0x2d1c163402183b2 0x5ec05bc4a9088e 0x14941b188ac82f7) (w 0xc8a0ecc1a91372 0x247c04742c789de 0x58455482210016 0x6bc234884700f2)) (q (w 0xc741ac8363055a 0x11e41a681e91332 0x3042ad889305c6 0x1fac3fe841d15a6) (w 0x10fc14b86910e6a 0x1e0c2c4840f0bc2 0x4fc42d828b0512 0x13e421b858f0562))))) (q (q (q (q (w 0x1df41ba87051446 0x1dd45c18ac500c6 0x111c25483c90776 0x18c5be877080c7) (w 0x18e3b984a90b1e 0x18c03cc3c10eed 0x7a447b4063878a 0xf340ec83411422)) (q (w 0x25e439a871d0432 0x29fc27588d30dde 0x103c1ba86e50d32 0x1e0c010877d1312) (w 0x163c5b086010c2e 0x288c27c80630f02 0x16ac254844700f2 0xf143b983c90e0a))) (q (q (w 0x231a047c3bb0eea 0x187c29c845902e2 0x1e4511843700c6 0xf2438284a9088e) (w 0x23c4634161811e 0x2da047c3c90e0a 0x5c441684590396 0x5845108b45011e)) (q (w 0x18c25484470042 0xb1a010ca3d0776 0x15ca047c8a10b6a 0x5ec0d582c70452) (w 0x23c0c78009000a 0x84031858f078a 0x14744f985d904aa 0x12a422380791446)))) (q (q (q (w 0x8ec3b840098776 0x23e3ae80210e92 0x1c143b989f912f1 0xf141d281c3021e) (w 0x116401181eb0792 0x17041ef84cf08ae 0x1c743ae857d0b86 0x1dcc25184768047)) (q (w 0x18ba05bc5bd078a 0x8c05b816194a2 0x1d2404786170efa 0x1ae420785a50042) (w 0x21b437286990dc6 0x13e44c486df0da6 0x1d7425484471446 0x18c3c080090f06))) (q (q (w 0x1dd2004ca3d00f2 0x2600480238776 0x582047c0210209 0x1df44c486e50d32) (w 0x168451a86170f06 0x163c1dd8775011e 0x288c27c80630f02 0x23e254844700f2)) (q (w 0x842548a351199 0x259a05bc3c90e0a 0x13e41ba84a3145e 0x41625484471446) (w 0x28741438ac9035d 0x1ae4082877d0a26 0x262437086e310f2 0x1dd402880b70f06))))))) (q (q (q (q (q (q (w 0xeec05e87050ee6 0xfac38e83c9078a 0x13e40318781011e 0x12a422380791446) (w 0x2600480210e92 0x2af2010c3c10f71 0x227c1d64063892a 0x6a429e8194811f)) (q (w 0x1c7420280bd1692 0x1dcc1ba81b111be 0x1de4382813f078a 0x18043b882e30012) (w 0x1df4259858f0b42 0xf243ba87770f02 0xdd431740b78776 0x1cd4208813111be))) (q (q (w 0x16843008771016e 0xeec3ba84b30b1e 0x2de3be877705c6 0x13e438e87f910c5) (w 0x228c2378ad307d6 0x19fc34286d30dca 0x16242d2840f075a 0x1dd405b87830c3e)) (q (w 0x1de417180dd0776 0x1df43bb87810012 0x2de259858f0b42 0x29ea06ec1890241) (w 0x27a405c80a70ade 0x37407f82871692 0x1c740d8862e814f 0x1e040048779014e)))) (q (q (q (w 0x18043b8877d0eee 0x29e259858f0b42 0xbd409681891715 0x1c7405080bd0e6a) (w 0x1dcc1ba87f307d6 0x103c00f83c50e0a 0x187c2d283bb0eea 0x168405b80a70f06)) (q (w 0x15ec26884b30b1e 0x1ddc3c080090ef2 0xf4c32640b78efa 0x1b4c3fe826704be) (w 0x10fc33686930d22 0x103c2c485a507ee 0x2a400540b986ea 0x1ea44e8406b80d6))) (q (q (w 0x1ac14088f70312 0x12cc30f8219079a 0x1bbc39a869b00d7 0x2e4092813d025a) (w 0x1fcc1ef83e107ce 0x1dcc08183750e3a 0x13441e483c50e0a 0x1df400487790af6)) (q (w 0x1e042d280b70eba 0x8c3c18777081e 0x231c300869a8173 0x2dc05c83c90e0a) (w 0xb341ff82fa816f 0x110c2fa85db1586 0x2d1428e82a90a7a 0x236c05e8b490352))))) (q (q (q (q (w 0x29c17183bb0eea 0x1c741e48705118e 0x12cc2c784950362 0x1ddc3be80090ef2) (w 0x18bc3b880b70f02 0x29e259858f15ae 0x4f441c86fd10f5 0x51c03586ef009a)) (q (w 0xf841f3871d0142 0x103c3f983df07d6 0x168430087830b4a 0x134406188db018e) (w 0x1c1405380b70af6 0x163c25987810792 0xdd40048779092a 0x18bc01187770efa))) (q (q (w 0x1af44248ac680d7 0x10cc2b780a18312 0x13e40f983cd08e6 0x7fc29885370dde) (w 0x6644e1864e814f 0x13542c481f70a56 0x15bc0c580a0816f 0x2cdc27c84730866)) (q (w 0x1ff424a80a7016e 0x1a5c35c8691069e 0x2861ba840f087e 0x18c2e881ef0089) (w 0xd3c349869f1032 0x10fc34887eb0106 0x1162c4840f06ea 0xf8c18d8a410759)))) (q (q (q (w 0x1c41838045059e 0xd3c43c80a105c6 0x10fc34886950fd6 0xa2c3c1871d081e) (w 0x12cc2c78b8310b6 0xdd40048779092a 0x1dc4382813f0efa 0x1dcc1e48023171e)) (q (w 0xf043bb806b078a 0x169c20387f4808b 0x1ff414d89b280c7 0x198c096869f0da6) (w 0x144530887b0cca 0x16943f983e707c2 0x2f45bb406b8af6 0xfac166871d074e))) (q (q (w 0x20e43f9806b07be 0x125c2c4840f0b4a 0x13443a4805106ea 0x7d4421406b8af6) (w 0xb3c172826b04c2 0x2af444c80631182 0x125c1f58135116a 0x15ec268805106ea)) (q (w 0x28616688868107 0x7f409e86671182 0x9f447c8a450dde 0x18045b6875d017a) (w 0xdd424b806b0f06 0x1d24041871d09a2 0x2d3c39a406b8ef2 0x101420784110f06)))))) (q (q (q (q (q (w 0x290c2c48b0e814f 0x18c43f586b90d5e 0x10fc17286910d2e 0x2de028837510fe) (w 0x1e0c27c883b1311 0x13442cf86011446 0x1cd205cc0090ef2 0x4f409686ef04e2)) (q (w 0x2dc36983448187 0x10fc16882cf0d26 0x29c05c80c310f6 0x1c7403585690ada) (w 0x1e0426888cd0106 0x1441dd87750056 0x1ddc1ba83c90e0a 0x1143a4849708c2))) (q (q (w 0x1dcc00487790efa 0x114482402b878a 0x4dc032402b8056 0x1a7c3698024808b) (w 0x422012c4d10af6 0x18543bb406b81fa 0x20e01584af0b1e 0x15fc05bc1931199)) (q (w 0xac257858f0b8a 0x1d2422a802a8173 0x144c12940c38172 0x1c7405e8b490352) (w 0xeec3ba840f03be 0x2d8c2d2823d0eba 0x15ec2dd802b08c2 0x2e43a480090ef2)))) (q (q (q (w 0x30c3b880830afe 0x1e04414802a8013 0x89c1a540098012 0x20e1e487168057) (w 0x15ec34f86d31175 0x2f44ec40b989a2 0x5c423440c38eba 0x239458a88e2818f)) (q (w 0x3f634c8ab281bb 0x1d72082c62d0eb9 0x17dc0f641218466 0x146c2148880827b) (w 0x34606886f882c3 0x103417287ed0b99 0x63e145875c82f7 0x23ca05ec0bd0eb9))) (q (q (w 0x185c23e41999286 0x188c32e41c3828e 0x76613e875c8397 0x38626884d701c1) (w 0x10e20f5c481131d 0x22ca0f7c36d081a 0x7d62f585470b46 0x17c20fbc3e10ba1)) (q (w 0x89c3ae41fd881a 0x169c1f0888883ff 0x140c0e985348443 0xcac1b8830e83a7) (w 0x64c4828776844f 0x5ae0b5875c8453 0x1d72119c7e90eb9 0x8d43ae42318462))))) (q (q (q (q (w 0x94e137875c846b 0x1d7212ac27b0eb9 0x8e43ae4237846e 0x28e051875c8473) (w 0x1d72055c0ab0eb9 0x5bc3ae40bf817e 0x896112875c82df 0x1d72137c2750eb9)) (q (w 0x5dc3ae417182e2 0x5e60bc875c82ef 0x231a0bfc22b02fd 0xa1c3ae422b8456) (w 0x9d64aa875c84e3 0x1d7200bc0170eb9 0x22143ae427b918a 0xa1e471875c84fb))) (q (q (w 0x1d72145c9230eb9 0x23e43ae4297924a 0xb1e2f9875c855b 0x1d7217ac6ad0eb9) (w 0x194c3ae430f937a 0xc7640b875c8623 0x1d72195c9e90eb9 0x242c3ae43418a76)) (q (w 0xd364db875c8697 0x1d721acca690eb9 0x296c3ae43639096 0xf36480875c86e3) (w 0x1d7200fc01f0eb9 0x24243ae43e390d6 0x115647a875c883b 0x1d72237c6c30eb9)))) (q (q (q (w 0x285c3ae4473902a 0x96612c875c88ef 0x1d7223cca5d0eb9 0x1aec3ae40af815e) (w 0xa26144875c88fb 0x1d720e6c1cd0eb9 0x2443ae4497965a 0x128e423875c8123)) (q (w 0x1d7224cc4990eb9 0x14fc3ae44a9943a 0x12ce4eb875c895f 0x1d7226acac10eb9) (w 0x13243ae40b38166 0x21e043875c8993 0x1d72150c2a10eb9 0xac3ae446988d2))) (q (q (w 0x5d60ba875c8057 0x1d7203dc07b0eb9 0x14a43ae40c7818e 0x9fe13f875c89df) (w 0xc8a06ec0dd0eb9 0xce21fac3f507fe 0x9bc11b43398b02 0x5419b4237844a)) (q (w 0xffe14b845a802b 0xa3c1d782b903e1 0x154c56a41ad835a 0x15442ad81de8a07) (w 0xc062bb83008a4b 0x2e44c980110c79 0x14a626886d312ca 0xade2f582b70be9)))))))) (q (q (q (q (q (q (q (w 0x17aa295c1590119 0x14e62c985b5084a 0x43a29dc5650469 0x1ae0d5828100d6) (w 0xb0200ec01d00e9 0x150a03ac20902b2 0x332087c8d9037e 0x7fc04c40cd844a)) (q (w 0x53e0a781cc8133 0x1dd20d5c24d0e91 0x15d42df41bf91b6 0x2ac07a8336839b) (w 0xa2423b80c709de 0x12e416c81ab0392 0xf1c5ca83c70e0a 0x8d2063c3c50efe))) (q (q (w 0x23741d540f58156 0x13f417587eb0d4a 0x22e423541ab881a 0xccc3f883e709ae) (w 0x103c08042098822 0x6161bb818485d7 0x14c209ec58d0279 0x544281433386d6)) (q (w 0x1a9427d858703a6 0x1b1c35c86bf0ffa 0x74e5cd82c282a3 0x14a1b2c4f906c9) (w 0x97c32640538292 0xdec09b84408293 0xeae08b83ca86d7 0x4821e5c3a30ba5)))) (q (q (q (w 0x85426e446b8246 0x1ffc267835288ef 0x1d2225cc4f9080a 0xef43ba44dd803e) (w 0x140e1a0827e89df 0x8e20d2c1a50e91 0xcfc4cb453d83b2 0x17b229fc123063a)) (q (w 0x15bc09045538966 0x5c60b887488ad3 0x8d229ec4cd0a79 0x5d2051c0a303fe) (w 0x2324068417584aa 0x5dc0e384b481a3 0x95410b823903ea 0x184426441f58c0a))) (q (q (w 0x2ce0bc80b2842f 0xb2c162822510ad 0x54c29e823302f3 0x12d620789188467) (w 0x1e0c1e386730eee 0xa440bb84ef0efe 0x2b640b5814b0582 0x260400087810472)) (q (w 0x1872264c23909de 0xb1411289d50002 0x5dc150812115b2 0x8e4277814b0992) (w 0xab420c42a1803e 0xa7456c82c50002 0x52c15081750166 0x5d63bf801f09de))))) (q (q (q (q (w 0xb0a150c56b0241 0xab614f81af124e 0xc7c1ab83c7071d 0x1dfa15bc2b70a8e) (w 0xf1c0fa43578792 0x15d409289f506ce 0x275416185e90b32 0x1b04369850f1362)) (q (w 0x5ac3a487790762 0x89430282ad02ee 0x161423e808d0542 0xd043c0835709de) (w 0x54c11682390956 0x12ac1a08781011a 0x71c15b84550eee 0x18144ea814b055a))) (q (q (w 0x13bc1d4808d0a56 0x8e422a82a10956 0xe9a0fac47d044a 0x1b041ef869f0b92) (w 0xade2c2811108de 0x5ac50187790efa 0x7a1d8c16302ee 0x1a64532441988aa)) (q (w 0x1b241e386f10e72 0x1614044859b1412 0x1ddc264c4a10aea 0xec414f81af00ea) (w 0x13bc22a857103ea 0x8e41ab847d044a 0x10143be84190e92 0x13bc1d8829f0bea)))) (q (q (q (w 0x15c411c82a10956 0x14f60fa835708fa 0x4243f282150039 0x179c18f83db0582) (w 0x714035401d86a2 0x54c00e85f5053e 0xa8425584ef0752 0x7fc112823908aa)) (q (w 0x29d4502401d88fa 0xec414f406b84fe 0x1ac3c0857109de 0x8e41ab847d03ea) (w 0x7429e41c58956 0x12ac0fa806b0f02 0x1b4c44d81cc803b 0xd34360855b07be))) (q (q (w 0x2cc496859b1222 0x204c06080cf0016 0x15c4277858501f6 0x1ac3c0857503fe) (w 0x1d2415084ab11aa 0x7c0de822303c2 0x8e452581f508aa 0x9b41ab847d044a)) (q (w 0x3aa035c1c5003a 0x256c00b81090232 0xd6c1d3401782fa 0x6f4035801707ea) (w 0x7c13688d5085a 0x7142fa801d0296 0x8e422a82a10956 0x283a00bc47d0ae2)))))) (q (q (q (q (q (w 0xa941368a4b037a 0x89411c8455003e 0x7600b81f508fa 0x115c441833f0121) (w 0x1cd409786ee80d7 0xd6c1ee83df0eee 0x166c364869900d6 0x16142cc83c70996)) (q (w 0x5f42b187810aea 0xf7c2374005800a 0x14257834d0ef2 0x54c07b84190efa) (w 0x17ec2f282c10f02 0x1d428e81e30a42 0x15a425581af055a 0x161411c84550542))) (q (q (w 0x7fc112857109de 0x5c0fa835708fa 0xec43c04005803a 0x1400bc1770a06) (w 0x15c411c84ab09de 0x160fa835708fa 0x7d40028017053d 0x13bc1ab847d0ae2)) (q (w 0x13ba002c2390956 0x5e3c083570002 0x1dfc00ec0090ef5 0x201c277806900d7) (w 0x107c1d587b280eb 0x1d43db873d0012 0x143be878309de 0x15c415b877880eb)))) (q (q (q (w 0x58c00f847d1406 0x5c3be80750472 0x103c264409189de 0xd440ac87830eee) (w 0xd640908749044a 0x166430e877d0122 0x13bc00b85bb00ea 0x187203ac0050472)) (q (w 0x8cc00280918792 0xf0c03a818f00ea 0xf0c1e4817480eb 0x5d203ac00500ea) (w 0x33e03a800505fa 0x1dec24884b50efd 0x129c59e40f78ee6 0x5f4437822901ee))) (q (q (w 0xb041488b9b055e 0x1e0c3a4822513aa 0x15a4255801f08fa 0x1d410b8781000a) (w 0x13bc11c8019019e 0x48430b81788033 0x5f425383fa81f7 0xb041488b9b01ee)) (q (w 0x1c11489d5007a 0x1e0c3a48225058e 0x64075801f08fa 0x85c3c080cf01f6) (w 0x15a425584ef0752 0x6603a80050472 0x3f4390403d81ca 0xfac21786c90e32))))) (q (q (q (q (w 0x15d433982bd0b36 0x246c08040cf8b76 0x1fd4148824f0072 0x15d42d2828d1112) (w 0x6bc0f3822d039e 0x33c05981770016 0x1d24114873b0efe 0xac43c1803d003e)) (q (w 0x52c0a981250752 0x14429801902b2 0x8944ea81ff09de 0x1e02002c0750472) (w 0x13bc002803981e6 0xf2400c80e908fa 0x6611484dc800b 0x11f2002c3c70009))) (q (q (w 0x56c30d8351044a 0x1611c8075000a 0x152454880c7071d 0x14ac28b88a5112a) (w 0x48c12a8337053e 0x94c4ea83c3000a 0xc5c1c7403d800a 0x154a03ac31f1522)) (q (w 0x151c27b84530a76 0x145c52f831f00ea 0xea419b829f0a56 0x14091825509de) (w 0x2754426803d0786 0x1c6201ec00504a6 0x209c1f5842f0a12 0x1d625087770aea)))) (q (q (q (w 0x20c437583eb06d5 0x1b2434c87770822 0x1df425080750b36 0x1e040ec825b0aea) (w 0xf2423687490246 0xb240928159003e 0xf44268255053e 0x13bc1d483c3000a)) (q (w 0x1bca03ac3c90efe 0x22439e8725024e 0x8340f782d48113 0x1a6438e80b387d6) (w 0x166c36086c90da6 0x15d42508777019f 0x76412d84ef0efa 0x73c1e181230f02))) (q (q (w 0x11b43bf8005066e 0x1d2427783a90792 0x1d41298835007a 0x12844fa403d800a) (w 0xdec09b877f0aea 0xfac27783a908da 0x1c7437781230f02 0x76400f83c90e92)) (q (w 0x1d600283c30eee 0x1f5a072c9190efd 0x39439882490f2a 0x96c1e483c70742) (w 0xa44091878103b2 0xd2c39d8159050e 0x7c27783a90a4e 0xf0c00280750eee))))))) (q (q (q (q (q (q (w 0x12943bf4075807a 0xf1c3c1877301ca 0x1cec00f87490792 0xd2c14387770522) (w 0x48c3c084ef0752 0x56401e83c3000a 0xb24105877c803f 0x9540a58337053a)) (q (w 0x10f203ac075000a 0x15d40ec825b045a 0x1e0c27781230f02 0x1d4044803d0032) (w 0x140ec83c3003e 0x6200fc3c90efe 0x128406740198786 0x21c3a4877d0aea))) (q (q (w 0x48c3c081d904b6 0xea4300846d0032 0x181419b81cf09de 0x18043bf8005003e) (w 0x149c048403d803e 0x48c01e801f0786 0x185c3bf4075800a 0x1d600f80750efa)) (q (w 0x15d438e86030e69 0x6401e80750f06 0x48c3c081d904b6 0xd9c00a4019800a) (w 0x4dc51582d70dde 0x1de438e877b0d32 0x123c24d86d90ee6 0x10f436b85c3094a)))) (q (q (q (w 0x15d42d281d904b6 0x18740438749045a 0x48c3c081d90b32 0x64002801f0786) (w 0x561ab84ef0bb2 0x1b2436986990165 0x15d4250859b0d82 0x64302877c8033)) (q (w 0xea42368337039e 0x1e0400f80870e92 0x13bc002825b0246 0x76438e80150f06) (w 0x1ddc1e4877f000a 0x15c3a440058786 0x1641f8004802b 0x6630083731499))) (q (q (w 0x83200fc0690ef5 0x1d2201ec26907d6 0x219c3a440578342 0x27f41aa854880eb) (w 0x1814582850f0092 0x159c13b4049894e 0x222a043c42904a2 0x1c2a044c3eb026a)) (q (w 0x24643a873d0256 0x2ce4d181330e15 0x33e373813f0de5 0x39609d81410e15) (w 0x1dd2074c5af1305 0x130c3a440f38002 0x3ee4f0874881ef 0x2d3207ec0050e09))))) (q (q (q (q (w 0x39406741018012 0x32e24080ca819f 0x582072c5930641 0x161418041098b22) (w 0x49e2c485548233 0xf4a095c57b15e9 0x15d419c412f8b12 0x4de24285b68267)) (q (w 0x173a09dc5770371 0x162c0d5414b881a 0x56e2c0837e82b3 0x15320b0c2450a15) (w 0x12542ed41758906 0x18e1f0806282f3 0x43a0bec12d0411 0x6a40d6410f8bf2))) (q (q (w 0x6a626b83248343 0x1d2208fc58b023d 0x83c3a441ab8982 0x6e61088748835b) (w 0x1d220dec2130e91 0x80c3a4416b82d6 0x73e10c8748838b 0x1d220f0c21b0e91)) (q (w 0x12ec3a441e3897a 0x7be256874883cf 0x1d220fac4bf0e91 0x8743a442038962) (w 0x81e10387488413 0x1d22102c2050e91 0x19c3a4406180c2 0x17602e874880cf)))) (q (q (q (w 0x1d2202dc05b0e91 0x1643a4405580aa 0x5be0b7874880b3 0x1d220c3c1870e91) (w 0x62c3a441898312 0x5b60b687488317 0x1d220b9c1730e91 0x6743a4405f80be)) (q (w 0x66e0cd8748833b 0x1d220d1c1a30e91 0x64c263419f833e 0x82e2bd85288327) (w 0x116a107c3e10815 0xf7c515421182e2 0x185c0d585a08427 0x85e2c68ad0842b))) (q (q (w 0x5d41cb8a4f0d65 0x2a8417386a500e6 0xb9c08f41758fd6 0x86e2728b208433) (w 0x1b40dc805b0129 0x241e4870e80db 0x6f410381ae812b 0x87627e83328373)) (q (w 0xe9a111c20513cd 0x135c52a422989aa 0x1a3432883ef0402 0x2e320d3c64f034e) (w 0x2e542c081131412 0x3cc3c08959083e 0x11c435f87fd0752 0x69a089c579093e)))))) (q (q (q (q (q (w 0xca41138269008e 0x1f4c421851f0b7e 0x127c121823f0af2 0x10c2023c5a504ce) (w 0x192c06480470226 0x1e042d2812704ce 0x1a6435c829901e6 0x1fac3fe834f0c6a)) (q (w 0x1afc36486c70da6 0x15e424f84710d82 0x1dcc20f83a90b02 0x5cc45f40478e6a) (w 0x15a064c1ef088e 0x692089c1a503ba 0xc540e64127837a 0x6ac10b417389ae))) (q (q (w 0x278c232832e834f 0x111428385dd100a 0xa7a0dec5a50b0e 0x5ac0d241cd82d6) (w 0x7760c38033035e 0x73616181cd0471 0x8e4118856b0795 0x4240cc42018246)) (q (w 0x79c0b8845e8213 0xc340b281748333 0x26c31a84db00e2 0x1b2434f87eb0d4a) (w 0x123417386c10d7e 0x138c0cc409b888a 0x57406e416586b6 0x5760ee819c81bb)))) (q (q (q (w 0x63444a83810645 0x143c210820303c2 0x5b60b6821a82eb 0x540ccc05d0015) (w 0x7040e381a483bb 0x71e0fd831a8383 0x66c0d181710989 0x86e0b580ae83f7)) (q (w 0x81c0ae81990349 0x79c26680af046e 0x962051c1710146 0x4a44fa40af8436) (w 0x6b40e282588333 0x86e15281470582 0x49a113c36d0829 0xfc089412782d6))) (q (q (w 0x4b438a403f80ae 0x3a419140578e8a 0x3962fd84e701ca 0x392074c1cf1685) (w 0x160c3bd40e58246 0x86e0ec821a8227 0x55c16481c505bd 0xe2c213815e845b)) (q (w 0x22542a483890646 0xebc28b8a5f114a 0x181454a808d066e 0x9540ec8123000a) (w 0x14e404383228467 0x68a043c50f0c0a 0x8de10182070312 0x143c1018895010d))))) (q (q (q (q (w 0x7c2043c1e10c0a 0x624154807f040a 0xcec549407f8a3a 0x8fe1f3898c840b) (w 0x1dc2124c0fd1271 0xef455b424f81fa 0x16c00542598ee2 0x2adc3b8405b80aa)) (q (w 0x9b61de870484cf 0x9de4d3803b0769 0x67e0b881e7033d 0x148a13fc3bd1729) (w 0xa1e0d681c5053e 0xbfc4d3803503f5 0x9dc01881fa806b 0xd92146c035076a))) (q (q (w 0x7cc0e786f70722 0xec01b803103f6 0x164c2cc82f7076a 0x3f201bc9c90736) (w 0x140a01dc25904fe 0x2bec07281fb8746 0x9fc2c985d90f02 0x7ec0f6429984b2)) (q (w 0x3962c980e50bf6 0xa340fdc3710e39 0xe6c2c98599050e 0xfac1ef825904fe) (w 0x15d401d812d13ea 0x7ea157c9c90226 0xf7c1f582af006e 0xec1cd812d13ea)))) (q (q (q (w 0x15d412c827f076e 0x1b1c35c89c906ea 0xabe0898299140e 0x58c0b880250e7d) (w 0x7fc251823504b6 0xa341a340ab8156 0x164c2cc8287006a 0xa7c4ca42358736)) (q (w 0x12cc1ae8255056f 0x2fc0b783b50472 0x8d401b800b01ae 0xe6c2c982af0156) (w 0xedc01d80db1392 0x1ae4360825904fe 0x44c14c8a070d8e 0x1312055c3b70eee))) (q (q (w 0x674267801b08ba 0x13e40f485310336 0x12cc14b83370bea 0x2c05f816f0472) (w 0xd414683b501a6 0xe6c2c98599050e 0x22da00dc2a51392 0xd617183e31352)) (q (w 0xd342598aa3066d 0x34c00580bf02de 0xdc2018035076a 0xe6c2c983750036) (w 0x86c07283b71392 0x18d412c827f0156 0x281c36386b90d92 0xedc3bb81130532))))))))) (q (q (q (q (q (q (q (q (w 0x6e1dc87730efa 0x1de201ac5fb0211 0xbc40b882cd09b2 0x1c7432f80c3061e) (w 0x8fc1ef83eb0ce2 0xea41078227113a 0x33201bc12d06ea 0x2f40b581210ad2)) (q (w 0x289a055c0c303b2 0x1de426781ef02e2 0xfac069ca371426 0xbe401b80ab0e3a) (w 0xde23080270316 0x7ea055c0d30881 0xdc05583df07d6 0x1e0439a8375025a))) (q (q (w 0xde1cd87730eee 0x15a40c582f90199 0xfd41b8816b0242 0xe6c06181d9017a) (w 0xa8428d82b6819b 0x76405e80cd02d6 0x33613f801b0186 0x1c741f581350155)) (q (w 0xd413f83750f02 0xee43b9801b019a 0x1df412c826d0eee 0x2ae0c587a4806b) (w 0x16d452b81ff0016 0x111c128845b06b6 0x11fc2dc80c902e2 0xee413f83b7006a)))) (q (q (q (w 0x6e1cd85930036 0x15428a82770335 0x2fc2b5800b0bd6 0x734061823102be) (w 0x9540b582750946 0x9640f086050bc6 0xee41de839b0b26 0xb0a01ac27f0036)) (q (w 0x18142f182a504aa 0x164c01a825903c2 0x96201ac27f0036 0xedc00d8035010e) (w 0x6a01ac2430037 0x93401a80fd126e 0x2d4005401b8036 0xc8c29f8258806b))) (q (q (w 0x1e0400d8429084a 0x44c50440b584fe 0x108c202877d006e 0x16ec181801b0856) (w 0x96413f80b50aea 0xc0c096807d0076 0x6c2ec89ab0076 0xddc1f58978806f)) (q (w 0x1b2434c843f0876 0x2b8c08981250b36 0xdc0b28087011a 0x2d42ba8303080a) (w 0x6c21484250646 0x1dda01bc27f04b2 0x6e01b801b0846 0x1dcc00d824d04d9))))) (q (q (q (q (w 0x204049401b8772 0xc8a01bc145070e 0x8241c380370706 0xee0a982c0806f) (w 0x175201bc145006d 0x2b419140818ad6 0x152c2a185670a32 0x1c3c2448708810f)) (q (w 0x2b60f784588127 0x21a05ac1e30b41 0x79c2d889fb09c2 0x3427f81e113f6) (w 0x21e1dd877e801b 0x3361b4881d10ed 0xb12069c59501a9 0x181423140d5853a))) (q (q (w 0x51c0d680d481af 0x9a404440d58c76 0x180405a40898afa 0x3f60f988c081cb) (w 0x42624484950f79 0x692089c2410129 0x7aa0a2c19d0322 0x18cc34f80e305a6)) (q (w 0x2b20afc69d0d26 0x181424340ad888e 0x71415c885482cb 0x71447b4191857e) (w 0x2120e6c63b01aa 0x2162c881950ace 0x14d407084fd111d 0x23c414f40e18a6e)))) (q (q (q (w 0x68c0f7817e832b 0x23dc14081890336 0xeca0bfc1cf01d2 0x2a41d3810b0502) (w 0x35a054c0ef073e 0x7144a540d783c2 0x3aa077c2c50592 0x124443f410b83ba)) (q (w 0x124447e41dd85ce 0xd6052803483d3 0x13e027837703b9 0x4e41f585251049) (w 0xbc0308036814b 0x7ae0d6829e806f 0x3b620d80ed0cdd 0x69422c81ad09e9))) (q (q (w 0x86e034877283f7 0x89e3a380c50625 0x21c3ba8009003d 0x1e0c3b9877d0efe) (w 0x89e39d8226803f 0x3be07782571219 0x175a00fc01f0eed 0x1e4a11acabd0ab2)) (q (w 0x37c189423f8026 0x1dec05382e70912 0xdd42d780090e0a 0x29c1158704814f) (w 0x21c3bf87750efa 0x4d4382401f803e 0x2d4c09e401f803e 0xc4c16e84050d22)))))) (q (q (q (q (q (w 0xb9c2d785f70b1a 0x7c38e40a78912 0x7e3bb83570ee6 0x22206fc0870ee9) (w 0xdd409a8263046a 0x15fc1f5848905ce 0x37c3be877b0f02 0x7e00f877f0012)) (q (w 0xfac43e85d704c5 0x7c38e4089826a 0x1dfa00fc7770ee6 0x7e00f8235878a) (w 0x7a128c3c90e29 0xb0a00fc77f0782 0x64406284eb023a 0x734446840f0e82))) (q (q (w 0x100451c860d0f9a 0x2543c58375050a 0x243d9879b0f96 0x107c57c40958eea) (w 0xa14200888d022e 0x1dd403480211002 0x168c0688196823b 0x22342e9812502aa)) (q (w 0x103c14284010c1a 0x1dd408e87970f42 0x7340928226823b 0x1e8c1428401111a) (w 0x1eec3ec8083101e 0x47604a8775023a 0x2408e823f0f0d 0x15c1f9411d8eea)))) (q (q (q (w 0x8412887a10e8a 0x20341e48a39039a 0x7c04a811d0ee2 0xf14043877f0eea) (w 0x1dfc08980218efe 0x86120802080af 0x9440348a390105 0x15c01087770e12)) (q (w 0x1dfc3ba801f0792 0x1dfc1e28771010e 0x15e11e80218efa 0x256200813d0105) (w 0x1a41898113880a 0x23641538734823b 0x133c35a853109f2 0x17dc3ff82dd0cee))) (q (q (w 0x4c4041858d0b5e 0x12240348375023a 0x33a08ec40105ce 0xcd41a182230792) (w 0x494017842d0646 0x17dc13c84010ffe 0xf24048402f8b5e 0x3c001402f805e)) (q (w 0x1f74320821f0732 0x1a543f5821910f2 0x21fc21f80290d22 0xe1ba848905ce) (w 0xc04a802f0105 0x2024034811d0226 0x1dfc00f8775003a 0x8404380570eee))))) (q (q (q (q (w 0x8ec3bf805704a2 0x15c2a040218042 0x86476877f0042 0x37c035821b0eed) (w 0x1432014c77f078a 0x97c29b81d50366 0x1a5c34f86d30d72 0x10fc1a983f70d26)) (q (w 0x314208812d06ea 0x1d0423f879b09a2 0x7342d083c50f7a 0x1bec3e6810101ca) (w 0xbe00487b30f16 0x73202bc2a311ed 0x1ae3d187390c02 0x7c0a380190f05))) (q (q (w 0xa44be87350efe 0x1dc406f8411080a 0xe00183128033 0x1cd40e686010f05) (w 0xbc00c8003025a 0x7c01080df0052 0x196c0af40838efe 0xc6c33882ed00de)) (q (w 0x10fc46f8b4b14a6 0x314096817d0f32 0x1e8c035858d01ca 0x642c5857d0106) (w 0x8406f8029005e 0x663b8877f003e 0x180416580570591 0x1e143d18155039e)))) (q (q (q (w 0x1dfc00c837501a2 0x2a00cc029003e 0x6200fc05f00b2 0x663bb877f078a) (w 0x1224065883d0439 0x1df411e80188043 0xf9c1b7887c8033 0xbe33189ac8053)) (q (w 0x1dfa00cc2410031 0x6600c80578afe 0x6202fc82f0e09 0x33200cc77f0782) (w 0x534077406b8826 0x182430b879080df 0xc24270881a8107 0x1a5424288790ef2))) (q (q (w 0x1341bb833110fe 0xb843bc404d826a 0x1aa40f2800d09f2 0x23c341836707be) (w 0x1cd446d88bd11be 0x4d402686ef00de 0x103c1738a6f0e3a 0x1ddc3bd855f0ac2)) (q (w 0x8ac2d081e10f02 0x6ac04180df0012 0x1e0a006c77f0032 0x64006806f834e) (w 0xf043bf862f0efe 0x2d742a4400d8efe 0x237c34283670dca 0x1cd446d812d117a))))))) (q (q (q (q (q (q (w 0xb9c081871d0386 0x7843bb877b081e 0x6ac06f80090456 0x18bc2d2877f0032) (w 0x62006c00d0efe 0x36006877f00de 0x1dfc00686170455 0x363bf83c10032)) (q (w 0x3e40f685150e45 0x3200cc4ed0b1a 0x1cd2006c241047a 0x4b43b8871d0b66) (w 0x101c110406f826a 0x21e1f88a288107 0x1ca006c00d00ad 0x103403940578d52))) (q (q (w 0xdf421c4091880e 0x1c14122800c812b 0xa0c14e847681cb 0xe4a077c90d04e6) (w 0x6cc0a440f987c2 0x72c32d89a10352 0x3c338866d01c2 0x6c3c140e1861a)) (q (w 0xc2c17d41018eea 0x1e02081c4750866 0x17c4336411381e6 0x476174897b139e) (w 0xf9c183832d0419 0x2b3c0f4413d86de 0x29da0a4c6a5125e 0xf9c155415583ea)))) (q (q (q (w 0x5f65c680e482bf 0x1e0a0c8c5970ee1 0x13c20cbc0e501ae 0x1f439a80f115da) (w 0x6bc45085910efa 0x7140d6861d01a2 0xec16280e903e6 0x10dc006859912fa)) (q (w 0xee072815302fa 0x1bbc1ef819501d1 0x1dcc3be8ab315de 0x5f420880e502a6) (w 0x281c364803b0d32 0x65c3c187730efa 0x42c280e50162 0x42a01dc191001a))) (q (q (w 0x2141fa811b0152 0x54c058807f0116 0x62415181f101ca 0x3aa042c51d038a) (w 0x1bbc030817f000e 0x21439a84111566 0x1df450386c90d32 0x5f41d482a30ee6)) (q (w 0x54c058800d0b0a 0xec47b878301ca 0x662003c191032e 0x1241b387350dba) (w 0x7843c1818d142a 0xea42bc80e50406 0xee006858502fa 0x226c01a80c900ed))))) (q (q (q (q (w 0x73c39a803d00a6 0x49409486d300c2 0xff44fa86c10dde 0x1df403e8375140e) (w 0x39421b85790ee6 0x5f41f5800d0b0a 0x1c38e83eb0076 0x20ba003c17d0322)) (q (w 0x1e0407280070606 0x34080800d0002 0xc14109810c800f 0x30406c83ad012e) (w 0x1840d180eb0316 0xa7439a8ab30dde 0x1b74340869902da 0x1f8c48c86e10dca))) (q (q (w 0xea42c082c10522 0x5f4003840f001a 0x2c43b981e10406 0xee0c880e502a6) (w 0xd540f882b50a91 0x62421987af06be 0xec47b82370a26 0x78410183a90e3a)) (q (w 0x734023403b8322 0x1874006871d0efa 0x176421b85990076 0x5f4003800d0002) (w 0x62c01a403b8322 0x10403081a301d6 0x1cd437780c903c2 0x49423f86dd00fa)))) (q (q (q (w 0x9a402280650dae 0x3401d82f307d6 0x3940be8007081e 0x1e0407283c70322) (w 0xef43ba800d0002 0xfac54d400781ca 0x35c50a871d0e6a 0x1ba201ac0e503c2)) (q (w 0xe740e88467005a 0x97c29b899b0ab2 0x38419683e702e6 0x3e41ba8159116e) (w 0x1dec17380350efa 0x1b04369869f000e 0x18d435f86a50fd6 0x1b1c35c86c90d32))) (q (q (w 0x2e34006857908e2 0x17fc29687830ee6 0x3940c8800d000e 0x392016c00d0226) (w 0xb63ba802d078e 0x1fac32082ef0c61 0x1afc282854f023e 0x1dcc2cd813305ce)) (q (w 0x15e4207877b0a5a 0x17fc0be8007001a 0x44c006802d000e 0x1dd407283c7001a) (w 0x1c1de80e4800f 0x141a003c00d0486 0x802006c2e105de 0x172c52b402d8c22)))))) (q (q (q (q (q (w 0xae00381ff0056 0x2b401580ab0931 0x11fc55a8595088e 0xae003839b02e2) (w 0x81c0c38055033d 0x1c0164035800e 0xee00b8704805b 0x66c202803115e1)) (q (w 0x133c0e2818706a6 0x107450d8081035e 0x48c11882250ad6 0xe6c1d1800702e2) (w 0x8e405f800b0056 0x1dcc1ba81230946 0x5c4016877d0772 0x7bc3e8402b800e))) (q (q (w 0xac27c84fb0ef6 0x2c48a8777026a 0x8c43be80bf0ad6 0x128c11c828b083a) (w 0x72438e8123005a 0xec12681710202 0x1c3c0818f0002 0x78c274402b8226)) (q (w 0x43c1b089428063 0x12dc1938a9d0032 0x1e0c2fb858d09c2 0x78c42d87828033) (w 0xae015877e807b 0x1c091841d16f9 0x4e00987868083 0x1dec3be840f0005)))) (q (q (q (w 0x1dcc00987770166 0x1dd4020803d0012 0xeec0f18031078a 0xf040c7801702e2) (w 0x4e003802b0f02 0x5e00980b70075 0x45c3be8add010d 0x24225877b0ee6)) (q (w 0x18341e283bb0eea 0x103c0158781002e 0xeec3ba83c10eee 0xf7c55e40178056) (w 0x1df457d82e7026a 0x1dc43bb877b0e3a 0xf14317848b00a2 0xeec3ba80170032))) (q (q (w 0xf0401d8013048e 0xac0048781031e 0x12a41474013800e 0x5e00381e70146) (w 0x116a00cc0070131 0x16ec0f780ad040a 0xae00381710026 0xc61cb83e501d9)) (q (w 0x30a01dc1ff01e9 0xfc18c403d800e 0x1c01d403f866a 0x107448f81fa8077) (w 0xac10884990676 0x16ec22381ef015a 0x1c0b8803b0026 0x1c30380dc8083))))) (q (q (q (q (w 0x20442468218808b 0x4bc0af83e10c8e 0x2624194843b03fa 0x1b043698575081e) (w 0x1b2434c86bf0ffa 0x3c0e540478b4a 0xb9c186821f027a 0x1dec1ba815901f2)) (q (w 0x5c015877d00fa 0xa5c3bb822504b6 0x141e183cd0472 0x4c2dd844b107e) (w 0x1b4c35f830302e2 0x1b2434c86350d82 0x1dd402f8705000e 0x89400b400f84da))) (q (q (w 0xf3411c829700fa 0x4c2dd883f000a 0x11c4382800702e2 0x1dd402f8303001e) (w 0x924009857504da 0xcc005400f800e 0x5e0d2819d0512 0x229c20481bb09bd)) (q (w 0x4d417489af0dae 0x16941f588d30bde 0x1afc3fe86c10da6 0x15d42cd86c90d32) (w 0xedc3bb402b8b02 0x1dd41dc87730056 0x1c74009844b0202 0xae0038171007a)))) (q (q (q (w 0x7c0e0803f09e9 0xb640fa81550176 0xec00985bb018e 0x1cd200fc00702e2) (w 0x1df4377808d029a 0x17bc1fe87831532 0x1b2434c82eb07d6 0x1c2c285750b36)) (q (w 0x79c0f080168067 0x5e00381710076 0x16c3c183850335 0x23a437781cf008a) (w 0x1df4020877b05ce 0x1dcc0198777002e 0x1b243528635003e 0xac2c2859b0d7e))) (q (q (w 0x15d40e4803d0e3a 0x5c401d824b0026 0xae0078007049a 0x72400f801700f9) (w 0x3e007802b049a 0x31444487fd0535 0x234c04785510d22 0x235c03581f70052)) (q (w 0x4d417385a5081e 0x3c3bf401f87d6 0xb6c5498458801f 0x4c2dd83ff052e) (w 0x94c0ae4029800e 0x894156402b8576 0x7640bb81210542 0x3c30080bd0186)))))))) (q (q (q (q (q (q (w 0xd40144033800e 0x2cc06780bd04e2 0x5c401d800b0792 0x1c00781e30512) (w 0x9bc103815c806b 0x1c7401fc00704e2 0x1a4207877d014a 0x110c044404185ce)) (q (w 0x12241ba871d0422 0xa43be80bd074a 0x14e1e2800e8093 0x1bfa011c023001d) (w 0x103c38880a5007e 0x3f201fc2e700d2 0x117c1f58145099e 0x24c1ba86ff09a6))) (q (q (w 0xa438880bd074a 0x1c2401f8717034e 0x4c15885bb0e1e 0x8c1e2800916be) (w 0xa2401d800b0792 0x78c0b88469006a 0xd60038437001e 0xb9c3c181a70091)) (q (w 0xd43bd87730082 0xec23482890016 0x4c0b881e3078a 0x3c004802316be) (w 0x91c2bf4035800e 0x93c01ac00f006a 0x5c3b8403f800e 0x1c0154017806a)))) (q (q (q (w 0xe945ad80b50ee2 0xa2400580170052 0x5c40f1803b08d2 0x5e003800f006a) (w 0x1c7405e81d90955 0x1e0c2488051003e 0x4c21a83ed0c5e 0x243bd802316be)) (q (w 0xfc00b8771001e 0x1c72014c007006a 0x163401986970bde 0x1a445887830cd2) (w 0x14c3be877305ce 0x5c3bd87710052 0x4c01a8023007e 0x3a009c00f0012))) (q (q (w 0x482007c01300f2 0x1c12a4013800e 0x8e0038238802f 0x2fa014c0070179) (w 0x1c0b4402b800e 0xd600382248067 0x20fa01dc0070245 0x1c138403f800e)) (q (w 0x12600383368083 0x9f2029c00704f5 0x1c17a4055800e 0x196003831080b7) (w 0xcaa035c0070639 0x1c1a04077800e 0x206003808c80fb 0xd8a042c0070699))))) (q (q (q (q (w 0x1c0824087800e 0x236003846e8117 0x11e2047c00708e5 0x1c24b4093800e) (w 0x266003818e812f 0xf8a051c0070945 0x1c25940a5800e 0x1ee003807a8153)) (q (w 0x1332055c00705d5 0x1c0ec40ad800e 0x2ce003814e8163 0x1205ac0070415) (w 0x1c2814005800e 0x2ee003846a816f 0x5ba05ec0070541 0x1c0b540bf800e))) (q (q (w 0x2be00380ae8183 0x49a061c0070465 0x1c11440c5800e 0x326003824e818f) (w 0x4a003c0070491 0xd40d740cf8162 0x8b40f582ca81a3 0x35e30380b102ae)) (q (w 0x2ada06cc26d0ee9 0x1dc406dc77f01b6 0x51c54040dd81b2 0xac406440e18162) (w 0x78430882c281cb 0x30414e40eb8076 0x8a016c02d01d6 0x29405fc00b017e)))) (q (q (q (w 0x61c03a40a58146 0x168c04340ed80b2 0x144414883df0bbe 0x26943fe869901d6) (w 0xf5c35f86c90efa 0x1dcc2bb84170602 0xee43bc87350e3a 0x160415887810132)) (q (w 0x7840704087801e 0x35606a80c10c3a 0x1dec0a884fb02cd 0x1a943bc802701a6) (w 0x212013c00f0d7e 0x1914013800b0056 0x27d434c83df023a 0x28241ba86c9080a))) (q (q (w 0x1b743be81350602 0xb4051871d0ee6 0x15dc01d80990772 0xe6c04387790f02) (w 0x3c06e80e50b02 0x3a455986ee804f 0x13cc36482910d32 0xee43b986dd0602)) (q (w 0x1cd438e84170162 0xae00785810ef2 0x105c0b083b90db9 0xae007802b0e6a) (w 0xb601e80b101a9 0x1c72042c0a3017d 0x17642dd802b005a 0x34c036800a805b)))))) (q (q (q (q (q (w 0x6f4160877b053a 0x1a943fe814d0146 0x9ac130836706de 0x1bbc202840904b6) (w 0x27d435f815b1382 0xc041fe81610dae 0x1de41dc87730dba 0xac016813507d6)) (q (w 0x3c2ba85810736 0x9e06e80e5004e 0x1dda015c029019d 0x9340644027804e) (w 0x9e01380dd0562 0xb602c818b00e9 0x6ba013c0270ee9 0x214060803501da))) (q (q (w 0xa401e80b10056 0x136c22683e880db 0xeec013877e80eb 0x34403b40278eea) (w 0x2161018237018a 0x1de2043c039004d 0x25421d40a3801e 0xa541a4800d0cc2)) (q (w 0x1fac35286990652 0xa4c28286d30276 0x4cc36086bf0d92 0x120c222859b1232) (w 0x15d42d2840f0b12 0x11c2cd400d8146 0x1bbc36e87730282 0x1dec042806100ce)))) (q (q (q (w 0x1df400785750b12 0x15d420781df0e3a 0x1dc400687050b4a 0x72401380870efe) (w 0x156c4c2400d8efe 0x13e417081370d52 0xd9c377820903ca 0x1214173809f009a)) (q (w 0x1de438e84450ee6 0x3ec46883d5078a 0x16240d587810132 0x9c0048449081e) (w 0x342bf877d001e 0x1c742bd81de808f 0x14bc50c404d8ef2 0x1dcc2ce8207090a))) (q (q (w 0xf5403b80530ef2 0xa40d585bb0aca 0x133c3684053801e 0x13e432385450432) (w 0x27c50c815f06ce 0x1dcc2228485019a 0x10f42d2840f0ef6 0x81c12d80678af6)) (q (w 0x28c01480770026 0x28640fb825c80ef 0x6e424282e700ce 0x1dc01a877b0ee6) (w 0x242c480a30fee 0x16941e2813f0356 0x3c0264067881e 0x15fc2d2840f00ce))))) (q (q (q (w 0x343be80270ee2 0x15fc49c800d808e 0x363b8800d048e 0x292023c60b0fa9) (w 0x10f436a825b005a 0x1c7409a83eb0156 0x1df403682b10aea 0xf44072877f001e)) (q (w 0x9c00680050752 0x34072824d010e 0x304011402d8efe 0x24c1d180ba809b) (w 0x8540d585650f02 0x60c04e40678efa 0x38c038897b1572 0x198c34888db0b8e))) (q (q (w 0x1bbc0eb80ef0c6e 0x774027829106de 0xb9c38e82c30296 0xec04c807b00de) (w 0xea42ec87810ef6 0x127402882b1081e 0x1df405186170012 0xb4072862f00ce)) (q (w 0x7a01dc027001a 0x121438e88d30bae 0xf540298779088a 0xc0c2078589042a) (w 0x394317877d001e 0xa7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,279805582297442755326731681824),(2,1581209),(3,16643334168),(4,2040039),(6,1008911878171000929),(7,229),(9,12617924756),(10,84121834545192),(11,12953559213),(12,716158662482231443),(13,17114521721),(14,2039910),(15,172884213976852734642395806963912405098504),(16,34156139364759488244080713),(17,12617810068),(18,126035128889807458127020068),(19,15033426006),(20,1286293),(21,12953469085),(22,1117015861413937249),(23,124523196703402243643482137),(24,15385147557460805148701),(25,1315075283132653572),(26,1532083),(27,77077913047234800574930984),(28,16644014167),(29,1008876143841771617),(30,12953354397),(31,1253525),(32,12685000861),(34,140202833617041),(35,138555109851260),(36,12953559214),(37,8486204919017993150497),(38,103365704056872),(39,255044968012293730546609291281),(41,616552474920951789012252287016),(42,16980091054),(43,70617793137013418224916100399491547209),(44,110510113611816),(45,140204713058477),(46,84121834528808),(47,589848),(48,84122371432488),(49,37783211994024354503122976),(50,68916889231292180689322141),(52,4685981958111478079561),(53,140204712886465),(57,59485508672314747789346716269643661385),(58,309516445619338758067617079328),(60,2039904),(62,1148557009711145153),(63,9408879905323732836392),(64,140203907358880),(65,37783211944481459798507552),(66,1085494514326503464),(67,136354475270268),(68,170158465513745290381518260859804871532569),(69,10335994003),(70,44734867556760140534030428),(71,9408979020803647176863),(72,59485508672314747789378245865685745737),(75,1153060609606779054),(77,62642425194495804580988335130424188953),(80,115458653790277),(81,100),(82,12617564200),(83,42374274431802212840415775056638246934),(84,16845668500),(86,10537345173),(87,9408623191348745543720),(88,12953559197),(89,132506252222623),(90,69288544861295081010376518256036216861),(91,9408979023552828678292),(92,126035128889807458127282244),(94,16845865108),(96,11611185192),(97,77077913376021765313503408),(98,1085495065156059176),(99,120959433736340),(100,524312),(101,13208377720165559361615),(107,1148541612990898216),(108,704536),(109,16643530777),(111,983126),(114,1581080),(121,16980295801),(123,132506789158952),(124,106390084321065885076480073),(128,8456708182),(129,446491343988929609897948652180758539608072),(132,1035953266204942409),(133,5903647236803349594152),(136,1693419988264558693),(140,1693419987123494985),(149,14020088513049668362285),(153,4686036011203483730014),(157,1032480380771010924905849700397),(164,562189010621740360762681241231708316311590),(173,113945944534690003401089053),(178,1148550409083936925),(186,77380661380308377942892584),(188,309519165702432890982991708228),(189,31435650370187261385031688),(194,12986944728737325260817),(196,127005338427432),(201,8855486620552901754921),(208,5172638442649035714316601402818702),(211,140204444622888),(216,37783101282034713646080029),(217,114861087508177387602190381),(218,126035128849273411609174061),(219,9408947495606993559729),(223,117658347577367),(225,1121528811319713949),(227,34155475169369098644045873),(228,12885893145),(233,77380624270623805621510302),(240,132504104607784),(257,132506789404712),(260,132503030603816),(262,1711436585126035516),(263,12987070831177366765599),(267,140204444623080),(279,15348154987922225438742),(282,1646712),(307,12886147193),(333,63473212974270073294717581424647970846),(335,140200686117036),(342,633902378359595161836838142124),(345,309519165702428384634585186336),(397,224306412503116),(404,940940819941250617650820399181),(414,111225344855152482161401903),(418,14020088505353087230043),(454,8322490455),(487,123323420671532149682921504),(492,14020088508101261893661),(506,14832746653),(510,309521584181288440345229762577),(551,9445818439364976550033),(552,107599010140684363212816420),(566,16644751479),(568,1693419988130267223),(573,77078356174462170833584300),(604,347130056145635724750898549684899993485344),(621,107599010100150317097787465),(630,140204713058509),(640,933445177517486532621052477519),(646,38085258954455229361668140),(665,12986944720490987782175),(683,12618009843414641926169),(724,14020088509751603200059),(726,14093884494344268259387),(738,1121531563320606913),(759,106390084321065883868045337),(773,138552827412601),(791,2039880),(794,3514697),(799,3350821),(812,36574286151890077655572502),(835,111225787599526599590420497),(844,3514721),(847,3416421),(848,3088741),(850,3383655),(859,299617157098894249323277975569),(860,3481969),(871,8412616104406569263134),(873,3416445),(878,125357748330601),(981,12618144951404268347417),(986,8855464099249048592480),(993,138553766912117),(1013,3383639),(1015,255044061059611549399232200712),(1022,3383679),(1041,105563384512576),(1043,309521583664748079435978604576),(1057,3320765255823988736044),(1058,9445881516149313994911),(1101,131956697178221),(1106,633901471333153050184327233708),(1120,279807093712985204193264795680),(1133,86867257270295),(1139,9445881516150320652447),(1140,99136086640974748803342353),(1143,1843241),(1164,4686036011203080994878),(1180,16644571177),(1185,16980353230),(1191,138548934615101),(1202,126035128867289459990429732),(1212,106113676836880),(1224,14020097521898996146236),(1230,114861087508177387602452557),(1257,111225787599528250737033264),(1274,299617157098853710880593018912),(1284,299617157098894243277373513760),(1298,12986944724889504325663),(1306,140204444549313),(1308,140204712665245),(1312,1842020078028251140),(1316,1148557009912316094),(1361,9408965512752537133215),(1371,10201538625),(1392,136354877857879),(1393,1035953272043544681),(1406,14020088509751603241019),(1416,1157565304919687264),(1455,15436013655),(1457,136905371926630),(1478,1253472),(1487,128452205617149788461277209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1cd4377812d009d 0x1c7405881c3089e 0x103c2c4877b003e 0x127430b80510012) (w 0x18bc07280530146 0x34016803b0efa 0x4ac3b8400d804e 0xd142d683291086)) (q (w 0x1ff434c81db1322 0x140448c81330da6 0x124c36086bf0d92 0x169420785890222) (w 0x28c3bf84d10af6 0x7e043800d004e 0xa6c09d855d0f55 0xd142d683291086))) (q (q (w 0x1ff434c81db1322 0x246409986d30fd6 0x1b0435f86c90a02 0x103c2c481110926) (w 0x1dfc268857b0b4a 0x74034862e805b 0x9c006801f003b 0xee1e28192803f)) (q (w 0x34013801d010d 0x39401680a2809f 0x13c00f800d004e 0x1ddc0068027003a) (w 0x5e00b81d2801b 0x763ba83b70019 0x11a00fc3c30019 0xefc006402781e6)))) (q (q (q (w 0x11e2b88064805b 0xf0406d801f0e09 0x80c452404f801a 0x4cc32c84f90ef6) (w 0x5c3b986dd083e 0x78401688db0e6a 0x17640e4861b0166 0x3c2dd800d11de)) (q (w 0x28c01c857b0efe 0xf0400e804f0192 0x11c0154017801a 0xb600780b107f2) (w 0x3200bc0170ef9 0xe3400e40478782 0xb61df802c809f 0xb200fc01f156d))) (q (q (w 0x166c0ad871d02ae 0x742c4800d0392 0x28c249804f0aea 0x1dfc00f80c9002e) (w 0x5e080800d808e 0x23a00ec03901b1 0x21144a18323084e 0x7e27685f900b6)) (q (w 0x36200ec0db0039 0x614377402d81b6 0x1e0c3be8091006e 0x71a01bc00d0e6a) (w 0x32c07c89d315fa 0xde01b837509a2 0x83c299837500e5 0xdc0068a250262))))) (q (q (q (q (w 0x1ae41e3877309b6 0x1a7c36986a50d32 0x1b0435f86c90d8e 0x11141e187770b36) (w 0x1184570801d0af6 0x2adc01680a30906 0xf1c0398772806f 0x1a7c36986a5133a)) (q (w 0x209c36086bf081a 0x166c04189f5011a 0xfc2bd813907d6 0x253c5c6800d0906) (w 0x16ec55b80370e3a 0x28c2308ae1003a 0x64085401d805a 0x1dfa00cc143015a))) (q (q (w 0x343c1401d803a 0xde181805e805b 0x41c39c86cf0205 0x39c04581890032) (w 0x54052800b0082 0x143c042804300ba 0x3c2c8803f0406 0x1df403080848017)) (q (w 0x4c40c28a090dde 0x1a6400087c30822 0x3c3bc81190d92 0x1fc34386ee802b) (w 0x1cd400580af0efa 0x1ddc31a86b9002a 0x4641e186c90d8e 0x1dec38287730e3a)))) (q (q (q (w 0x6c236801d0ef2 0xb400b80010f02 0x1512005c00f006e 0x133c101850f0412) (w 0x834377877d06ce 0x4e41fe81b113ea 0x3c3bc826507d6 0x46436086d3171a)) (q (w 0x1dec38286dd0ee6 0x1e0401b800b0ef2 0x7400b80010f86 0x3c016801b08da) (w 0xf24005c77f01b6 0x69c026847a802b 0x250c25c4019801e 0xaa45518a490bda))) (q (q (w 0x762fb85af0b1a 0x15404b83a30031 0x2a8c1fa4019803a 0xd40d783a7003b) (w 0x8c00980c10ae2 0x31a009c58d017a 0x1c1200ec0a9003a 0x18bc0054015802a)) (q (w 0x236c053877a8047 0x1dd400c813f0012 0x1e042d785f70776 0x1df4084813f06ea) (w 0x2400a802d034e 0x1e400780230016 0xe5411740198016 0xf7c0b183a7004a)))))) (q (q (q (q (q (w 0x96c02082b3003a 0xb341688a410026 0x10440bc831b0e6a 0xc17380630042) (w 0x1d401483bb0eea 0x6c422284810e3a 0x1dec3be889b0af6 0x54004813f0ef2)) (q (w 0x2c01681a70b1a 0x1e400780230032 0x99c41180038016 0x164062829e8017) (w 0x3dc06180a50586 0x1dcc009c1e10c0a 0x563be802d0016 0x543c780130f3d))) (q (q (w 0x4e01680030efa 0x114200cc0030191 0x15c40b1808d0142 0x124c015803d0052) (w 0x18fc0088032803b 0xf3c05c83d912ca 0x7438e813507d6 0x1b2434f86d30d32)) (q (w 0x124c08884d10d82 0x430580190146 0x6c236800b002e 0x2e3bf8013005a) (w 0xf42008c0030ee1 0xb400d8011000a 0xab2009c303086e 0x2c401e856b0182)))) (q (q (q (w 0x4c3bf40218056 0xcf405a400b8016 0x1a4c34b81b50d72 0x4e2f783eb1182) (w 0xc3c383c304cd 0x28c04d877a8047 0x5d4571859b0192 0x1dd4181846d0eee)) (q (w 0xb458880030036 0x182c3be800f001a 0x43e180150046 0x2c016801b0eea) (w 0x72000c77f001e 0x1ec43da859b0d42 0x28e406b87c30c16 0x3c016801b0a4e))) (q (q (w 0x5600587768007 0x5600a83bf0ee5 0x16a200ec00b0045 0xb94286402384c2) (w 0x14c40d981f905ce 0x1bbc1bc86b711d2 0x1c743bb8023008a 0x1ae405184d10032)) (q (w 0x1b1c34f86d30c6a 0x5c23886c10d92 0x7400180270aea 0x6c2368015093e) (w 0x34000800b005a 0xe1e280018efe 0x163403583a3016d 0x2e00780110002))))) (q (q (q (q (w 0x163401580350041 0x5600080110c02 0x401681a70ef9 0xe0018772802f) (w 0x2e016800b0f01 0x1dd417380890e39 0xeec51a847f088a 0xdd400a80010022)) (q (w 0x12c009401b8032 0x2c268801b0e52 0x1400483750032 0x440008a3508fe) (w 0xc051802d002a 0x41e080170eee 0x2001c0070003 0x93402f4005849a))) (q (q (w 0x2e11a80078002 0x2c003862f0f3d 0xac41e48938800f 0x2005c7050002) (w 0x324005c00b048e 0x1a0c1bb8b9e8023 0xb9c040855712f2 0x2d8c3b8873508fe)) (q (w 0x3400080ff042e 0xb3c01880568027 0x155c3f7867f0d06 0x11fc173841102f6) (w 0x2d8c3bc87350e3a 0x4c1d481bf042e 0x400680510efe 0x1f43b8400d801e)))) (q (q (q (w 0x1dfc2c6800d0f02 0x5241bb802e801b 0x6043bd86ef05ce 0x145c47381150342) (w 0x11fc0db82c30092 0x17141528165029a 0x17f45af87710102 0x7c3bf80090b1a)) (q (w 0x400280df001a 0xb400380110eee 0x4477877d0016 0x41268002800b) (w 0x2c3b840038efe 0x149c01d8a34800f 0xc0038009000a 0x168001001e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h106 h108 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1203,(R u106 Z2374 106),Z3297⟩,⟨Z335,Z1540,Z2648,Z3719⟩,⟨Z674,(R Z1815 u97 97),Z2814,Z3919⟩,⟨Z936,Z2045,(R u57 Z3000 57),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1230,Z2411,Z3315⟩,⟨Z473,Z1587,Z2665,Z3780⟩,⟨Z774,(R u101 Z1895 101),Z2852,Z3949⟩,⟨(R Z1039 u92 92),(R u108 (R u106 Z2154 106) 108),(R (R Z3100 u92 92) u122 122),Z4112⟩⟩,⟨⟨Z139,(R u28 Z1408 28),(R (R Z2461 u44 44) u64 64),Z3500⟩,⟨Z512,(R Z1653 u92 92),Z2691,Z3859⟩,⟨Z797,(R u101 Z1940 101),Z2902,Z3974⟩,⟨(R u85 Z1106 85),(R u108 (R u106 Z2261 106) 108),(R Z3180 u64 64),Z4145⟩⟩,⟨⟨Z184,Z1510,Z2594,Z3645⟩,⟨(R u28 Z582 28),(R Z1761 u97 97),Z2790,Z3883⟩,⟨Z829,(R u101 Z1998 101),(R u121 Z2936 121),Z4038⟩,⟨(R u85 Z1158 85),Z2332,(R Z3235 u64 64),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1216,Z2385,Z3301⟩,⟨Z345,Z1544,Z2653,Z3737⟩,⟨Z718,(R Z1840 u44 44),(R Z2829 u53 53),Z3928⟩,⟨Z969,Z2054,(R u57 Z3011 57),Z4071⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1282 u81 81) u91 91),Z2425,Z3325⟩,⟨(R u106 Z492 106),Z1599,Z2675,Z3789⟩,⟨Z781,(R u37 Z1908 37),Z2862,Z3954⟩,⟨(R u85 Z1060 85),Z2170,(R u57 Z3112 57),Z4129⟩⟩,⟨⟨Z156,(R u28 Z1412 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3517⟩,⟨Z525,(R Z1657 u92 92),Z2697,Z3863⟩,⟨Z808,(R u37 Z1961 37),Z2910,(R (R Z4018 u27 27) u91 91)⟩,⟨(R u85 Z1110 85),(R u108 (R u106 Z2265 106) 108),(R Z3184 u64 64),Z4151⟩⟩,⟨⟨Z189,Z1519,Z2619,Z3656⟩,⟨(R u108 Z609 108),Z1774,Z2794,Z3896⟩,⟨(R Z904 u17 17),Z2016,(R u121 Z2940 121),Z4046⟩,⟨(R u85 Z1168 85),Z2344,Z3257,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1220,Z2389,Z3305⟩,⟨Z403,Z1553,Z2657,Z3758⟩,⟨Z724,(R u108 Z1853 108),Z2838,Z3936⟩,⟨(R (R Z988 u81 81) u91 91),Z2062,(R u121 Z3036 121),Z4077⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1336 u92 92) u122 122),Z2430,Z3338⟩,⟨(R u106 Z498 106),Z1606,Z2680,Z3823⟩,⟨Z787,(R u101 Z1932 101),(R Z2880 u64 64),Z3960⟩,⟨Z1076,(R Z2194 u44 44),(R u121 Z3137 121),Z4133⟩⟩,⟨⟨Z161,(R u21 Z1462 21),Z2567,Z3545⟩,⟨Z547,Z1728,Z2764,Z3873⟩,⟨Z814,(R u37 Z1974 37),(R u57 Z2917 57),Z4025⟩,⟨(R u21 Z1130 21),(R u108 Z2274 108),(R Z3206 u122 122),Z4163⟩⟩,⟨⟨Z288,Z1529,Z2636,Z3665⟩,⟨Z647,(R Z1791 u33 33),Z2799,Z3906⟩,⟨Z924,Z2023,(R u121 Z2944 121),(R (R Z4050 u27 27) u91 91)⟩,⟨Z1180,(R Z2354 u42 42),Z3261,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1225,Z2394,Z3309⟩,⟨Z455,Z1569,Z2661,Z3762⟩,⟨Z763,Z1867,Z2842,Z3940⟩,⟨Z1031,(R u57 Z2080 57),Z3052,Z4106⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1340 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3436⟩,⟨Z502,Z1646,Z2685,Z3829⟩,⟨Z793,(R u101 Z1936 101),Z2887,Z3969⟩,⟨(R u21 Z1081 21),(R u108 (R u106 Z2251 106) 108),(R Z3155 u117 117),Z4139⟩⟩,⟨⟨Z177,Z1496,(R Z2589 u122 122),Z3613⟩,⟨(R Z564 u91 91),(R u106 Z1752 106),Z2768,Z3878⟩,⟨Z820,(R u101 Z1987 101),(R u57 Z2923 57),Z4031⟩,⟨(R u21 Z1142 21),(R u101 Z2311 101),Z3211,Z4167⟩⟩,⟨⟨(R Z298 u69 69),Z1536,Z2644,Z3680⟩,⟨(R Z668 u69 69),Z1811,Z2806,Z3914⟩,⟨Z929,Z2030,(R u57 Z2950 57),(R (R Z4057 u27 27) u91 91)⟩,⟨Z1192,(R u106 Z2368 106),Z3292,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1213,Z2379,Z3298⟩,⟨Z336,Z1541,Z2649,Z3721⟩,⟨Z684,Z1818,Z2815,Z3923⟩,⟨Z946,Z2047,(R u57 Z3001 57),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),Z1231,Z2414,Z3319⟩,⟨Z488,Z1588,Z2666,Z3782⟩,⟨Z775,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2855 u117 117),Z3951⟩,⟨(R Z1040 u92 92),(R u108 (R u106 Z2156 106) 108),Z3105,Z4113⟩⟩,⟨⟨Z141,(R u28 Z1409 28),Z2488,Z3501⟩,⟨Z516,(R Z1654 u92 92),Z2692,Z3860⟩,⟨Z804,(R u101 Z1941 101),Z2907,Z3978⟩,⟨(R u85 Z1107 85),(R u108 (R u106 Z2262 106) 108),(R Z3181 u64 64),Z4146⟩⟩,⟨⟨Z185,Z1515,Z2615,Z3652⟩,⟨(R Z587 u44 44),Z1765,Z2791,Z3884⟩,⟨Z883,(R u101 Z2000 101),(R u121 Z2937 121),Z4041⟩,⟨(R u85 Z1159 85),Z2333,(R Z3236 u64 64),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1217,Z2386,Z3302⟩,⟨Z346,Z1545,Z2654,Z3746⟩,⟨Z719,(R Z1842 u44 44),(R Z2830 u53 53),Z3931⟩,⟨Z972,Z2056,(R u57 Z3013 57),Z4072⟩⟩,⟨⟨(R u1 Z91 1),Z1288,Z2427,Z3327⟩,⟨(R u106 Z495 106),(R Z1600 u91 91),Z2676,Z3791⟩,⟨Z783,(R u37 Z1910 37),Z2863,Z3957⟩,⟨(R u85 Z1062 85),(R Z2191 u44 44),(R u57 Z3117 57),Z4130⟩⟩,⟨⟨Z157,(R u28 Z1413 28),Z2541,Z3521⟩,⟨Z530,(R Z1658 u92 92),Z2698,Z3864⟩,⟨Z809,(R u37 Z1969 37),Z2911,Z4019⟩,⟨(R u85 Z1111 85),(R u108 Z2267 108),Z3193,Z4152⟩⟩,⟨⟨Z284,Z1520,Z2621,Z3658⟩,⟨(R Z612 u92 92),Z1782,Z2796,Z3897⟩,⟨Z920,Z2017,(R u121 Z2941 121),Z4047⟩,⟨(R u85 Z1169 85),Z2345,Z3258,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨Z61,Z1221,Z2390,Z3306⟩,⟨Z404,Z1557,Z2658,Z3759⟩,⟨Z730,(R u108 Z1858 108),Z2839,Z3937⟩,⟨Z989,Z2063,(R u121 Z3037 121),Z4078⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1337 u92 92) u122 122),Z2431,Z3339⟩,⟨Z499,Z1635,Z2682,Z3825⟩,⟨Z789,(R u101 Z1933 101),(R Z2881 u64 64),Z3964⟩,⟨(R u21 Z1077 21),(R Z2195 u44 44),(R u121 Z3138 121),Z4134⟩⟩,⟨⟨Z172,(R u85 Z1475 85),Z2580,Z3598⟩,⟨Z551,(R (R Z1734 u33 33) u42 42),Z2765,Z3874⟩,⟨Z815,Z1983,(R u57 Z2919 57),Z4026⟩,⟨(R u21 Z1131 21),Z2299,(R Z3207 u122 122),Z4164⟩⟩,⟨⟨Z290,Z1530,Z2641,Z3666⟩,⟨Z648,Z1797,(R Z2802 u117 117),Z3909⟩,⟨Z925,Z2025,(R (R u121 Z2945 121) u122 122),(R (R Z4053 u27 27) u91 91)⟩,⟨Z1182,(R u106 Z2361 106),Z3262,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1226,Z2395,Z3310⟩,⟨Z459,(R Z1574 u27 27),Z2662,Z3763⟩,⟨Z768,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849,Z3944⟩,⟨(R Z1036 u92 92),(R u121 (R u106 Z2093 106) 121),(R (R Z3073 u44 44) u64 64),Z4107⟩⟩,⟨⟨(R u65 Z128 65),(R u28 Z1405 28),(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨(R u106 Z503 106),Z1647,Z2686,Z3830⟩,⟨Z794,(R u101 Z1937 101),Z2889,Z3971⟩,⟨(R u21 Z1085 21),(R u108 (R u106 Z2252 106) 108),Z3158,Z4140⟩⟩,⟨⟨Z179,Z1500,(R Z2591 u122 122),Z3620⟩,⟨Z565,(R u106 Z1755 106),Z2770,Z3880⟩,⟨Z822,(R u101 Z1995 101),(R u57 Z2924 57),Z4033⟩,⟨(R u21 Z1144 21),(R u101 Z2317 101),(R Z3232 u64 64),(R u21 Z1144 21)⟩⟩,⟨⟨Z331,Z1537,Z2645,Z3694⟩,⟨(R Z669 u69 69),(R Z1812 u97 97),Z2811,Z3915⟩,⟨(R Z930 u81 81),Z2031,(R u57 Z2951 57),(R (R Z4058 u27 27) u91 91)⟩,⟨Z1197,Z2369,Z3294,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1214,Z2382,Z3299⟩,⟨Z343,Z1542,Z2650,Z3722⟩,⟨Z686,Z1824,Z2823,(R (R Z3924 u27 27) u91 91)⟩,⟨(R (R Z957 u17 17) u27 27),Z2049,(R u57 Z3002 57),Z4067⟩⟩,⟨⟨Z87,(R u121 Z1268 121),Z2420,Z3321⟩,⟨(R u106 Z489 106),Z1589,Z2667,Z3784⟩,⟨Z777,(R u37 Z1906 37),(R Z2856 u117 117),Z3952⟩,⟨(R Z1041 u92 92),(R u108 (R u106 Z2158 106) 108),(R u57 Z3106 57),Z4125⟩⟩,⟨⟨Z150,(R u28 Z1410 28),(R u57 Z2490 57),Z3505⟩,⟨Z519,(R Z1655 u92 92),Z2694,Z3861⟩,⟨Z805,(R u37 Z1959 37),Z2908,Z3979⟩,⟨(R u85 Z1108 85),(R u108 (R u106 Z2263 106) 108),(R Z3182 u64 64),Z4147⟩⟩,⟨⟨Z186,Z1516,Z2616,Z3653⟩,⟨(R u108 Z598 108),Z1770,Z2792,Z3885⟩,⟨Z898,Z2009,(R u121 Z2938 121),Z4042⟩,⟨(R u85 Z1166 85),Z2339,Z3245,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1218,Z2387,Z3303⟩,⟨Z400,Z1546,Z2655,Z3749⟩,⟨Z720,(R Z1843 u44 44),(R Z2832 u53 53),Z3932⟩,⟨Z981,Z2058,(R u121 Z3026 121),Z4075⟩⟩,⟨⟨(R u1 Z102 1),Z1319,Z2428,Z3328⟩,⟨Z496,(R Z1601 u91 91),Z2677,Z3816⟩,⟨Z784,(R u37 Z1911 37),Z2872,Z3958⟩,⟨(R u85 Z1066 85),(R Z2192 u44 44),(R u57 Z3118 57),Z4131⟩⟩,⟨⟨Z159,(R u28 Z1414 28),Z2562,Z3524⟩,⟨Z539,Z1712,Z2699,Z3866⟩,⟨Z811,(R u37 Z1970 37),(R u57 Z2915 57),Z4022⟩,⟨(R u85 Z1112 85),(R u108 Z2268 108),Z3200,Z4153⟩⟩,⟨⟨Z285,Z1521,Z2626,Z3661⟩,⟨Z622,Z1785,Z2797,Z3901⟩,⟨Z922,Z2019,(R u121 Z2942 121),Z4048⟩,⟨(R u85 Z1170 85),Z2349,Z3259,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1222,Z2391,Z3307⟩,⟨Z405,Z1562,Z2659,Z3760⟩,⟨Z759,(R u108 Z1859 108),Z2840,Z3938⟩,⟨Z1018,Z2064,(R u121 Z3039 121),Z4104⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1338 u92 92) u122 122),Z2433,Z3341⟩,⟨(R u106 Z500 106),Z1636,Z2683,Z3826⟩,⟨Z790,(R u101 Z1934 101),(R Z2884 u64 64),(R (R Z3965 u27 27) u91 91)⟩,⟨(R u21 Z1078 21),Z2222,(R u121 Z3143 121),Z4137⟩⟩,⟨⟨Z173,(R u85 Z1482 85),Z2586,Z3611⟩,⟨Z556,(R (R Z1737 u33 33) u42 42),Z2766,Z3875⟩,⟨Z817,(R u101 Z1985 101),(R u57 Z2920 57),Z4027⟩,⟨(R u21 Z1133 21),(R u101 Z2304 101),(R Z3209 u122 122),Z4165⟩⟩,⟨⟨(R Z296 u69 69),Z1532,Z2642,Z3668⟩,⟨Z657,Z1808,(R Z2803 u117 117),Z3910⟩,⟨Z926,Z2028,(R u57 Z2947 57),(R (R Z4055 u27 27) u91 91)⟩,⟨Z1189,(R u106 Z2362 106),Z3263,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1227,Z2399,Z3311⟩,⟨Z460,Z1582,Z2663,Z3764⟩,⟨Z771,(R u101 Z1889 101),Z2850,(R (R Z3945 u27 27) u91 91)⟩,⟨(R Z1037 u92 92),(R u121 (R u106 Z2096 106) 121),(R u108 Z3084 108),Z4110⟩⟩,⟨⟨(R u65 Z129 65),(R u28 Z1406 28),(R Z2459 u64 64),Z3491⟩,⟨(R u106 Z504 106),Z1648,Z2688,Z3854⟩,⟨Z795,(R u101 Z1938 101),Z2892,Z3972⟩,⟨(R u85 Z1103 85),(R u108 (R u106 Z2253 106) 108),Z3178,Z4141⟩⟩,⟨⟨Z181,Z1504,(R Z2592 u122 122),Z3632⟩,⟨(R u28 Z571 28),(R u106 Z1756 106),Z2771,Z3881⟩,⟨Z823,(R u101 Z1996 101),(R u57 Z2926 57),(R (R Z4034 u27 27) u91 91)⟩,⟨(R u85 Z1156 85),Z2325,(R Z3233 u64 64),(R u85 Z1156 85)⟩⟩,⟨⟨Z333,Z1538,Z2646,Z3716⟩,⟨(R Z670 u69 69),(R Z1813 u97 97),Z2812,Z3916⟩,⟨(R Z932 u81 81),Z2034,(R u57 Z2953 57),(R (R Z4061 u27 27) u91 91)⟩,⟨Z1201,(R u106 Z2372 106),Z3295,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,Z2383,Z3300⟩,⟨Z344,Z1543,Z2652,Z3735⟩,⟨Z707,(R Z1839 u44 44),Z2824,Z3925⟩,⟨Z968,Z2053,(R u57 Z3010 57),Z4070⟩⟩,⟨⟨Z88,(R u121 Z1271 121),Z2424,Z3322⟩,⟨Z491,Z1595,Z2674,Z3787⟩,⟨Z779,(R u37 Z1907 37),Z2859,Z3953⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u106 Z2168 106) u122 122),(R u57 Z3111 57),Z4126⟩⟩,⟨⟨Z154,(R u28 Z1411 28),(R u121 Z2516 121),Z3506⟩,⟨Z521,Z1656,Z2696,Z3862⟩,⟨Z806,(R u37 Z1960 37),Z2909,Z3980⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2264 106) 108),Z3183,Z4150⟩⟩,⟨⟨Z187,Z1518,Z2618,Z3654⟩,⟨(R u108 Z600 108),Z1773,Z2793,Z3895⟩,⟨Z899,Z2011,(R u121 Z2939 121),Z4043⟩,⟨(R u85 Z1167 85),Z2343,Z3247,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1219,Z2388,Z3304⟩,⟨Z402,Z1550,Z2656,Z3756⟩,⟨Z723,(R Z1844 u44 44),Z2837,Z3933⟩,⟨(R (R Z983 u81 81) u91 91),Z2059,(R u121 Z3027 121),Z4076⟩⟩,⟨⟨(R u1 Z103 1),Z1322,Z2429,Z3333⟩,⟨Z497,(R Z1605 u91 91),Z2678,Z3820⟩,⟨Z786,(R u37 Z1913 37),Z2875,Z3959⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2193 u44 44),(R u121 Z3132 121),Z4132⟩⟩,⟨⟨Z160,(R u21 Z1449 21),Z2563,Z3525⟩,⟨Z543,Z1724,Z2753,Z3868⟩,⟨Z813,(R u37 Z1971 37),(R u57 Z2916 57),Z4024⟩,⟨Z1129,(R u108 Z2269 108),(R Z3205 u122 122),Z4162⟩⟩,⟨⟨Z287,Z1527,Z2630,Z3663⟩,⟨Z645,(R Z1788 u33 33),Z2798,(R (R Z3902 u27 27) u91 91)⟩,⟨Z923,Z2022,(R u121 Z2943 121),Z4049⟩,⟨(R u85 Z1171 85),(R Z2351 u42 42),Z3260,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1223,Z2392,Z3308⟩,⟨(R u65 Z443 65),Z1563,Z2660,Z3761⟩,⟨Z761,(R u108 Z1861 108),Z2841,Z3939⟩,⟨Z1028,(R u57 Z2076 57),(R Z3050 u91 91),Z4105⟩⟩,⟨⟨(R u65 Z125 65),(R Z1339 u122 122),Z2435,Z3432⟩,⟨(R u106 Z501 106),Z1642,Z2684,Z3828⟩,⟨Z792,(R u101 Z1935 101),(R Z2885 u64 64),Z3966⟩,⟨(R u21 Z1080 21),(R u108 (R u106 Z2250 106) 108),(R u121 Z3144 121),Z4138⟩⟩,⟨⟨Z175,(R u85 Z1487 85),(R Z2588 u122 122),Z3612⟩,⟨(R Z559 u91 91),Z1750,Z2767,Z3876⟩,⟨Z819,(R u101 Z1986 101),(R u57 Z2921 57),Z4030⟩,⟨(R u21 Z1140 21),(R u101 Z2310 101),(R Z3210 u122 122),Z4166⟩⟩,⟨⟨(R Z297 u69 69),Z1533,Z2643,Z3670⟩,⟨(R Z665 u69 69),Z1809,(R Z2804 u117 117),Z3911⟩,⟨Z927,Z2029,(R u57 Z2948 57),(R (R Z4056 u27 27) u91 91)⟩,⟨Z1191,(R u106 Z2367 106),Z3291,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1228,Z2401,Z3314⟩,⟨Z462,Z1583,Z2664,Z3776⟩,⟨Z772,(R u101 Z1891 101),Z2851,Z3946⟩,⟨Z1038,(R u121 (R u106 Z2100 106) 121),(R u108 Z3095 108),Z4111⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1407 28),(R (R Z2460 u44 44) u64 64),Z3496⟩,⟨(R u106 Z505 106),Z1652,Z2689,Z3858⟩,⟨Z796,(R u101 Z1939 101),Z2897,Z3973⟩,⟨(R u85 Z1104 85),(R u108 (R u106 Z2260 106) 108),(R Z3179 u64 64),Z4144⟩⟩,⟨⟨Z183,Z1507,(R Z2593 u122 122),Z3635⟩,⟨(R u28 Z573 28),(R u106 Z1758 106),(R Z2776 u53 53),Z3882⟩,⟨Z825,(R u101 Z1997 101),(R u121 Z2935 121),Z4035⟩,⟨(R u85 Z1157 85),Z2329,(R Z3234 u64 64),(R u85 Z1157 85)⟩⟩,⟨⟨Z334,Z1539,Z2647,Z3718⟩,⟨Z671,(R Z1814 u97 97),Z2813,Z3918⟩,⟨(R Z934 u81 81),Z2043,Z2999,(R (R Z4062 u27 27) u91 91)⟩,⟨Z1202,(R u106 Z2373 106),Z3296,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
