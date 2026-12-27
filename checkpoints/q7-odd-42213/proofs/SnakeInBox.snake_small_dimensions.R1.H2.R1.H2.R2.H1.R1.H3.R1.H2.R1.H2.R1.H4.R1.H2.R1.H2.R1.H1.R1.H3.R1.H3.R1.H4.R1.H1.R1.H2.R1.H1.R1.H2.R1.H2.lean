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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 155653) (lf 155653)) (lf 16040583343) (lf 1810629) (lf 7986798679)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (lf 8120508441) (lf 140202833862863) (lf 141304358904033)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 1153027620096835744) (lf 62129453998121) (lf 3227975)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 132507192058063) (lf 3449251))) (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (lf 132503030849681) (lf 1843415) (lf 8389615675)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570810925) (lf 1859683) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 136354743648356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15369576645) (lf 128108474212521) (lf 3408215)) (node (lf 128104447385737) (lf 5436465223) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 9597689991) (lf 13423108168) (lf 9597689991) (lf 9597689991)) (lf 837768498751226002) (lf 68725987057755) (lf 114852565098911132447113276)) (node (node (lf 12147925125) (lf 14362894422) (lf 12147925125) (lf 12147925125)) (lf 139100905971885) (lf 1062977070777794724) (lf 3522835)) (node (node (lf 53330676293661) (lf 17047576702) (lf 53330676293661) (lf 53330676293661)) (lf 127008023044231) (lf 2056427) (lf 3309923)) (node (lf 1053944579064430754) (lf 8781650092566125265038) (lf 1007735) (lf 15771762704))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (lf 11437512784544167936022) (lf 9298167940976811278492) (lf 14093884494345342271550)) (node (node (lf 117658348609682) (lf 17047249022) (lf 117658348609682) (lf 117658348609682)) (lf 1144019321196232862) (lf 62129454243941) (lf 3309867)) (node (lf 811043) (lf 15638012041) (lf 139104127590573) (lf 3342703)) (node (lf 15906218125) (lf 132505178595473) (lf 1859795) (lf 15033171992)))) (node (node (node (node (lf 1204357) (lf 126454307012636) (lf 1204357) (lf 1204357)) (lf 62125695688721) (lf 1761367) (lf 16712130791)) (node (node (lf 17043571204103) (lf 13087703092) (lf 17043571204103) (lf 17043571204103)) (lf 12819341499) (lf 140202699612319) (lf 141304224751841)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 680003) (lf 128108608659657) (lf 3457353)) (node (lf 6912548903) (lf 7315628109) (lf 132507191861423) (lf 3219847))) (node (node (node (lf 9463472261) (lf 136350046027806) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 1843401) (lf 16980599003)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 106115557187765) (lf 8634112179769926238370) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 15772467302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1630279) (lf 136904835670185) (lf 3539287)) (node (lf 1044928033423917192) (lf 7449731143) (lf 132507192107185) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 103366241173668) (lf 53332555702301) (lf 141304224522429)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 4362592287) (lf 108203214755541699262988326) (lf 3473689)) (node (node (lf 53330676293649) (lf 138555109113976) (lf 53330676293649) (lf 53330676293649)) (lf 1646665) (lf 62129722662957) (lf 3457381)) (node (lf 7315267629) (lf 44535523123217) (lf 1007699) (lf 139647641436176))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 991285) (lf 53332690001999) (lf 9445881521099734106302)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (lf 106115691421873) (lf 66528037642343) (lf 3211569)) (node (lf 1859747) (lf 1695949) (lf 9298226494919463764140) (lf 3457393)) (node (lf 3288719375) (lf 132505178546321) (lf 8389599349) (lf 1925144)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 62125695639569) (lf 12618104422856248672326) (lf 16577781975)) (node (node (lf 96217938927759) (lf 125356405981236) (lf 96217938927759) (lf 96217938927759)) (lf 16845856923) (lf 140202699514015) (lf 141304224555201)) (node (node (lf 51131384602653) (lf 131956428636256) (lf 51131384602653) (lf 51131384602653)) (lf 1728707) (lf 136904835915977) (lf 3195211)) (node (lf 127005338443943) (lf 15906513101) (lf 8855513644349823500462) (lf 3441021))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (lf 132503030800529) (lf 136354475983048) (lf 16846119099)) (node (node (lf 15944596496389) (lf 15772155968) (lf 15944596496389) (lf 15944596496389)) (lf 139100906021045) (lf 107598678058756990325784612) (lf 3416479)) (node (node (lf 53328528793629) (lf 139653412798566) (lf 53328528793629) (lf 53328528793629)) (lf 47833655336967) (lf 1925227) (lf 3318163)) (node (lf 1433773) (lf 100949364644900102929432590) (lf 8892402629997261095088) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 103366241058964) (lf 16980353243) (lf 1139548160517701820)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 8523341855) (lf 131407143297191) (lf 3326241)) (node (lf 123708011454623) (lf 44535120437257) (lf 68726792429613) (lf 3424615)) (node (lf 90673421238059478307602444) (lf 44535388905489) (lf 111830139851395718072385586) (lf 1335320))) (node (node (node (lf 110512261111941) (lf 117659019165736) (lf 110512261111941) (lf 110512261111941)) (lf 335897) (lf 69825498701855) (lf 9408965512754617893054)) (node (node (lf 1677893641) (lf 136352864600136) (lf 1677893641) (lf 1677893641)) (lf 141300197728433) (lf 57731273269289) (lf 3359031)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 62129856897071) (lf 3359091)) (node (lf 7449600047) (lf 1728595) (lf 2023543) (lf 17046683672)))) (node (node (node (node (lf 873787397950718084) (lf 92369580261406) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318524493969) (lf 12618104422856248573974) (lf 140754200477928)) (node (node (lf 7674638247921714299016) (lf 131953475846196) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 12986944728738600452128) (lf 141303419248833)) (node (node (lf 6936696433977169445004) (lf 126459138850916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55530236715013) (lf 132506789388489) (lf 3342667)) (node (lf 1384489) (lf 15906611405) (lf 62129856946257) (lf 3359103))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 434227) (lf 6376087579) (lf 14020088513050675347548)) (node (node (lf 12147925139) (lf 139650862661696) (lf 12147925139) (lf 12147925139)) (lf 106115557073053) (lf 1062977070778040516) (lf 3490055)) (node (node (lf 18143888220177) (lf 16644923512) (lf 18143888220177) (lf 18143888220177)) (lf 127007486189767) (lf 1007723) (lf 3473761)) (node (lf 1532079) (lf 16040714439) (lf 974965) (lf 13087408144))) (node (node (node (lf 40133852209159) (lf 16107462768) (lf 40133852209159) (lf 40133852209159)) (lf 516119) (lf 139103322218701) (lf 14093884496544902529118)) (node (node (lf 5838659591) (lf 16644595832) (lf 5838659591) (lf 5838659591)) (lf 140200686117039) (lf 9076843046387410583718) (lf 3326245)) (node (lf 1008894837821505680) (lf 12101532530700077023240) (lf 132507057823917) (lf 3178861)) (node (lf 12684992677) (lf 62127843385361) (lf 2023603) (lf 548888))) (node (node (node (lf 24740152582149) (lf 11275165736) (lf 24740152582149) (lf 24740152582149)) (lf 3557105689) (lf 52232641437727) (lf 141304359002305)) (node (node (lf 17044376608787) (lf 125358687682646) (lf 17044376608787) (lf 17044376608787)) (lf 1153027620231151792) (lf 66527500738633) (lf 3506497)) (node (lf 125906229469349) (lf 1925339) (lf 69826438291503) (lf 3252619)) (node (lf 16040468655) (lf 1728659) (lf 991351) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (lf 16040452239) (lf 1810581) (lf 974951)) (node (node (lf 918828891648401540) (lf 139649252048936) (lf 918828891648401540) (lf 918828891648401540)) (lf 1531963) (lf 123710025097375) (lf 141304358904001)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 1597507) (lf 66527500509225) (lf 3375433)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 132507192058031) (lf 3473785))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (lf 106114751766697) (lf 1761481) (lf 8523833435)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 6913040483) (lf 3195139)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 15369609413) (lf 136905372803273) (lf 3424599)) (node (lf 792726454291169416) (lf 6376005711) (lf 13577312605488242360368) (lf 3506559))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 53332555816989) (lf 14020088509751603462204)) (node (node (lf 810733704834072708) (lf 15033172035) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971869) (lf 1892455) (lf 3178773)) (node (node (lf 35736342700049) (lf 136355548954736) (lf 35736342700049) (lf 35736342700049)) (lf 7896134315035445444742) (lf 1941613) (lf 3375461)) (node (lf 1417261) (lf 1712209) (lf 974931) (lf 131951059927056))) (node (node (node (lf 40134926016521) (lf 17046683683) (lf 40134926016521) (lf 40134926016521)) (lf 532533) (lf 1826911) (lf 115457101795695841518534718)) (node (node (lf 117657878806662) (lf 117661166649416) (lf 117657878806662) (lf 117657878806662)) (lf 1581121) (lf 66527500755045) (lf 3326251)) (node (lf 1351843) (lf 8560226109437932765320) (lf 130307497500845) (lf 3375473)) (node (lf 1433647) (lf 132505178579145) (lf 1859763) (lf 15301640216)))) (node (node (node (node (lf 1335429) (lf 10469859356) (lf 1335429) (lf 1335429)) (lf 62126769446957) (lf 52232641470535) (lf 16712130775)) (node (node (lf 87420906365063) (lf 109963242962996) (lf 87420906365063) (lf 87420906365063)) (lf 12685107379) (lf 140202699579599) (lf 141304224751809)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 811075) (lf 128108608659625) (lf 3490121)) (node (lf 6912598055) (lf 100344827939109294114897932) (lf 140203773452495) (lf 3375485))) (node (node (node (lf 10000343173) (lf 138549069316126) (lf 10000343173) (lf 10000343173)) (lf 132503030833297) (lf 2040033) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115557187741) (lf 1876069) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 131956831289446) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 47834058006599) (lf 9150666052579048063176) (lf 3391835)) (node (lf 1044931881915957384) (lf 5302181903) (lf 132507057856721) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 103366241173652) (lf 68725987057693) (lf 1153060609606910172)) (node (node (lf 2080579607) (lf 15435874371) (lf 2080579607) (lf 2080579607)) (lf 8523358271) (lf 108203214782563847118569510) (lf 3490073)) (node (node (lf 87045020344130017658339344) (lf 139654620758136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 44535120453701) (lf 68727060930637) (lf 3506533)) (node (lf 4094009381) (lf 62128917192783) (lf 811091) (lf 10469212184))) (node (node (node (lf 92918464454791) (lf 11274838056) (lf 92918464454791) (lf 92918464454791)) (lf 532521) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 2214797335) (lf 13422649416) (lf 2214797335) (lf 2214797335)) (lf 106115691421857) (lf 62129454243913) (lf 3244337)) (node (lf 1351717) (lf 1679555) (lf 1957999) (lf 3482023)) (node (lf 7449485359) (lf 8855446076609906966728) (lf 8121131109) (lf 16107044888)))) (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (lf 62126769446929) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 927837191354310790) (lf 126455917625396) (lf 927837191354310790) (lf 927837191354310790)) (lf 9224227824150620029082) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 51131384569877) (lf 136354475212896) (lf 51131384569877) (lf 51131384569877)) (lf 1859779) (lf 136904835915945) (lf 3244363)) (node (lf 127004935774343) (lf 14027432077) (lf 9372026984762365821102) (lf 3473789))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 132504104607889) (lf 6376104027) (lf 9372081034554964132026)) (node (node (lf 10182728842672787832836) (lf 131954281152576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115557138605) (lf 107598678076773038304034852) (lf 3449251)) (node (node (lf 53328528793625) (lf 16107044971) (lf 53328528793625) (lf 53328528793625)) (lf 56630687948871) (lf 893035) (lf 3375457)) (node (lf 1417379) (lf 14027448519) (lf 9445818464107209818288) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 1335403) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 417831) (lf 14832853149) (lf 1153060608667254972)) (node (node (lf 5838675991) (lf 16107044931) (lf 5838675991) (lf 5838675991)) (lf 106115691405471) (lf 9076870068535266394310) (lf 3178789)) (node (lf 106113677893777) (lf 12101532530700077023300) (lf 110016382146554406048989228) (lf 3457383)) (node (lf 11879686309) (lf 62128917192781) (lf 2056439) (lf 11274616856))) (node (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (lf 991273) (lf 69825364451415) (lf 141304359002361)) (node (node (lf 2214797321) (lf 138551887888456) (lf 2214797321) (lf 2214797321)) (lf 141300197728417) (lf 66528037642341) (lf 3522871)) (node (lf 99517413531813) (lf 1794255) (lf 69826572574799) (lf 3391859)) (node (lf 11879702695) (lf 6107619411) (lf 8523817079) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 14967038151) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860061) (lf 1585320401457348640) (lf 9482770506747171700960)) (node (node (lf 8117288054694580748428) (lf 15301697636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11953832472922519257092) (lf 132506789388457) (lf 3391821)) (node (lf 3288670217) (lf 14832738445) (lf 62129856946225) (lf 3383707))) (node (node (node (lf 2617434119) (lf 1335363) (lf 2617434119) (lf 2617434119)) (lf 417811) (lf 104576584825608357357961242) (lf 14020088513050675347516)) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (lf 139101174472877) (lf 1062977070778040484) (lf 3211529)) (node (node (lf 35736342732825) (lf 16912449643) (lf 35736342732825) (lf 35736342732825)) (lf 127007083520135) (lf 1941739) (lf 3490145)) (node (lf 1925295) (lf 13893165199) (lf 1007733) (lf 109960827043856))) (node (node (node (lf 40133852209157) (lf 16643981347) (lf 40133852209157) (lf 40133852209157)) (lf 319511) (lf 16980353229) (lf 14093884496544902529086)) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (lf 140200686117023) (lf 9076870068535266164902) (lf 3162411)) (node (lf 303139) (lf 12101532530700077006856) (lf 139104396091597) (lf 3211631)) (node (lf 11611185293) (lf 62128917192721) (lf 2056419) (lf 1597464))) (node (node (node (lf 42333143965709) (lf 15771959336) (lf 42333143965709) (lf 42333143965709)) (lf 8120606745) (lf 69825364418591) (lf 141304358969585)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 1153027620231151776) (lf 66527500738601) (lf 3547567)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 3375481)) (node (lf 12819226791) (lf 14698602707) (lf 8523800679) (lf 98966515908636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155772080156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715618958) (lf 1613973) (lf 974935)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228358203) (lf 140202833862815) (lf 141304358772929)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 565315) (lf 132506789404901) (lf 3408201)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 140203907735759) (lf 3506553))) (node (node (node (lf 4630814725) (lf 126454441230366) (lf 4630814725) (lf 4630814725)) (lf 132503030833321) (lf 2040023) (lf 8523833403)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 139653278580836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15369543813) (lf 136905372803241) (lf 3473751)) (node (lf 1044931881915957412) (lf 7449747535) (lf 13577312604388730732592) (lf 3539327))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 93091568025196665124454420) (lf 68725718605853) (lf 139105067180221)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 9298023808194401632412) (lf 108203214782563847118798918) (lf 3375385)) (node (node (lf 53328528744465) (lf 138554572243056) (lf 53328528744465) (lf 53328528744465)) (lf 8486430125394151096454) (lf 68727060930661) (lf 3391845)) (node (lf 3288703013) (lf 53331750412361) (lf 974899) (lf 136349106503696))) (node (node (node (lf 40134926082057) (lf 17046986878) (lf 40134926082057) (lf 40134926082057)) (lf 434217) (lf 53332690034775) (lf 141304358985919)) (node (node (lf 117658348609670) (lf 123158724870216) (lf 117658348609670) (lf 117658348609670)) (lf 4362575921) (lf 57731273498697) (lf 3457325)) (node (lf 1368227) (lf 647245) (lf 8855504637150434525356) (lf 3408241)) (node (lf 3288719399) (lf 132505178579089) (lf 1728691) (lf 15435874328)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 62125695672337) (lf 52232641470487) (lf 17114783975)) (node (node (lf 96216999387271) (lf 117659824472116) (lf 96216999387271) (lf 96216999387271)) (lf 16845873339) (lf 122609976598687) (lf 141304224686305)) (node (node (lf 33537319477275) (lf 15033262176) (lf 33537319477275) (lf 33537319477275)) (lf 1614019) (lf 136905372803303) (lf 3539273)) (node (lf 6912532487) (lf 14027432133) (lf 140203773452463) (lf 3391869))) (node (node (node (lf 11074084997) (lf 139648580960286) (lf 11074084997) (lf 11074084997)) (lf 106114751733905) (lf 2040009) (lf 17114816731)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 139101174472891) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 136354877866086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 56630151028807) (lf 8855486620552901755048) (lf 3440987)) (node (lf 1044931881915941000) (lf 7449862223) (lf 9445818464107210014928) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 15302156388) (lf 13355835527) (lf 13355835527)) (lf 99517749035156) (lf 68725718491165) (lf 1153060609606910140)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 8523341883) (lf 128108608413863) (lf 3522841)) (node (node (lf 106113677910173) (lf 139654889193596) (lf 106113677910173) (lf 106113677910173)) (lf 40136939708425) (lf 68727060930605) (lf 3359079)) (node (lf 7315234853) (lf 53331750395977) (lf 811059) (lf 10603446296))) (node (node (node (lf 110512261111943) (lf 13087604776) (lf 110512261111943) (lf 110512261111943)) (lf 532505) (lf 53332690001951) (lf 9445881521099197104318)) (node (node (lf 1677910025) (lf 15772221512) (lf 1677910025) (lf 1677910025)) (lf 141300197744817) (lf 62129454243881) (lf 3326257)) (node (lf 55528088969221) (lf 1794253) (lf 69826572574823) (lf 3506545)) (node (lf 4228243495) (lf 8855446076609906933904) (lf 8389566565) (lf 16643981336)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 91880723694654925561987088) (lf 12618104422856248672278) (lf 1693419988264583272)) (node (node (lf 26940249612297) (lf 12080472116) (lf 26940249612297) (lf 26940249612297)) (lf 1548349) (lf 1843297) (lf 141303956250817)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 1613893) (lf 128108608430249) (lf 3260747)) (node (lf 783718705347707014) (lf 15906480325) (lf 9372022478413690945710) (lf 3506557))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 8855234388183685070992) (lf 6241869907) (lf 2072701)) (node (node (lf 99516339626131) (lf 136352327729216) (lf 99516339626131) (lf 99516339626131)) (lf 106115557138589) (lf 125909316706469) (lf 3547567)) (node (node (lf 53328528793617) (lf 16108052592) (lf 53328528793617) (lf 53328528793617)) (lf 56630687883271) (lf 909419) (lf 3408225)) (node (lf 1532077) (lf 16040730831) (lf 9445818464106941382832) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 1925283) (lf 1122313) (lf 1122313)) (lf 417815) (lf 16980386013) (lf 2089087)) (node (node (lf 5838659603) (lf 16107724912) (lf 5838659603) (lf 5838659603)) (lf 140200686117051) (lf 9076870068535266394278) (lf 3195173)) (node (lf 123708011454621) (lf 12101424440460528091144) (lf 139104396091621) (lf 3506535)) (node (lf 12685025453) (lf 62128917192777) (lf 2023651) (lf 12080021528))) (node (node (node (lf 900799099506311300) (lf 125355600674856) (lf 900799099506311300) (lf 900799099506311300)) (lf 991257) (lf 52232909938719) (lf 141304359002353)) (node (node (lf 10330320810210796666888) (lf 139651399532616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 141300197630113) (lf 62129454227529) (lf 3178813)) (node (lf 125905692598437) (lf 1925327) (lf 69826572574767) (lf 3424627)) (node (lf 12819243183) (lf 5839151123) (lf 8121147495) (lf 10469269532)))) (node (node (node (node (lf 1409359877) (lf 105563719991326) (lf 1409359877) (lf 1409359877)) (lf 106114751783057) (lf 14967038103) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723839311925) (lf 1585320401457250336) (lf 9482770506746634698944)) (node (node (lf 8117414157133615939732) (lf 15772450916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11953940561512599404548) (lf 136904835899593) (lf 3359055)) (node (lf 97318121824421) (lf 15906480269) (lf 13577312605488510992464) (lf 3408255))) (node (node (node (lf 4764917767) (lf 1597603) (lf 4764917767) (lf 4764917767)) (lf 12550840499) (lf 14967087323) (lf 14020088513050675216444)) (node (node (lf 10537312389) (lf 13423370312) (lf 10537312389) (lf 10537312389)) (lf 139101174472861) (lf 1044961022799544484) (lf 3178765)) (node (node (lf 53328528777241) (lf 16913358972) (lf 53328528777241) (lf 53328528777241)) (lf 127008023109831) (lf 1958123) (lf 3514795)) (node (lf 1532067) (lf 16040845519) (lf 958563) (lf 117657408552976))) (node (node (node (lf 40134925950981) (lf 16644333688) (lf 40134925950981) (lf 40134925950981)) (lf 4228276263) (lf 14832738461) (lf 14093884496544902398014)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 140200551866527) (lf 9076870067985174806694) (lf 3195179)) (node (lf 319523) (lf 15638012101) (lf 139104396091565) (lf 3244399)) (node (lf 15906218149) (lf 132505178595529) (lf 2056403) (lf 13422362648))) (node (node (node (lf 9887797121271134814221) (lf 131952670539816) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4362412057) (lf 140202833862875) (lf 141304358969569)) (node (node (lf 50029859676187) (lf 14362173526) (lf 50029859676187) (lf 50029859676187)) (lf 9445602264933595480224) (lf 57731139051561) (lf 3178821)) (node (lf 125906229502117) (lf 1679437) (lf 110621361578709332567638062) (lf 3408249)) (node (lf 16040452263) (lf 1728709) (lf 8523800663) (lf 105563585773596))))) (node (node (node (node (node (lf 1106053) (lf 125354795368476) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 120960373522580) (lf 17114800375)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 8254890043) (lf 140202699612375) (lf 141304224751857)) (node (node (lf 981886983818403986) (lf 139652339056726) (lf 981886983818403986) (lf 981886983818403986)) (lf 581699) (lf 136904835916005) (lf 3424585)) (node (lf 1368103) (lf 7315497029) (lf 140203907735727) (lf 3187075))) (node (node (node (lf 78582687194285503361908741) (lf 131951999451166) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106114751766673) (lf 16711950551) (lf 17114833147)) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (lf 95507501207548606221221916) (lf 15504023779) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 15435915366) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8412634141899923931268) (lf 132506789159081) (lf 3490135)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 141303419363565) (lf 9663873040))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 103915996881045) (lf 68725987057741) (lf 141304224653501)) (node (node (lf 1677910035) (lf 15301640259) (lf 1677910035) (lf 1677910035)) (lf 1564735) (lf 108203214782563847118798886) (lf 3408153)) (node (node (lf 53330676293657) (lf 139654083887216) (lf 53330676293657) (lf 53330676293657)) (lf 8486466157489704943750) (lf 62129722662989) (lf 3424613)) (node (lf 4094042157) (lf 62127843434569) (lf 1007715) (lf 138548129792016))) (node (node (node (lf 79790579942186610048679940) (lf 98967321215016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 434201) (lf 69825498701915) (lf 9445881521099734106334)) (node (node (lf 1677910037) (lf 125357748158536) (lf 1677910037) (lf 1677910037)) (lf 11806208975238779502624) (lf 57731273498665) (lf 3178801)) (node (lf 1466531) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 3441009)) (node (lf 4228259887) (lf 132506252353737) (lf 1126035161941164210) (lf 876568)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 47834326425623) (lf 17114783959)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 12819325107) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 1630403) (lf 132506789404841) (lf 3162443)) (node (lf 96218610196615) (lf 14832771277) (lf 140203773255855) (lf 3416479))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 132504104607913) (lf 16711950537) (lf 17114816699)) (node (node (lf 15944596496403) (lf 12885778496) (lf 15944596496403) (lf 15944596496403)) (lf 103916399665309) (lf 107598678076773038304280612) (lf 3391749)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 9150634525732254580904) (lf 3277149)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 9445818464107210014896) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 846776247694688404) (lf 12839492372788972978204) (lf 1153060609606779068)) (node (node (lf 1677910023) (lf 1925187) (lf 1677910023) (lf 1677910023)) (lf 8523341871) (lf 127008828350631) (lf 3522847)) (node (lf 106113677910161) (lf 44535120453641) (lf 68726792429645) (lf 3408231)) (node (lf 7315365933) (lf 62127843418185) (lf 679987) (lf 286744))) (node (node (node (lf 92918464454789) (lf 109962437656616) (lf 92918464454789) (lf 92918464454789)) (lf 991297) (lf 69825498701903) (lf 9445881518900173848766)) (node (node (lf 2214797333) (lf 131954818023496) (lf 2214797333) (lf 2214797333)) (lf 106115557105825) (lf 66527500755017) (lf 3522869)) (node (lf 29140078338053) (lf 1925325) (lf 62129856897103) (lf 3539313)) (node (lf 7449468967) (lf 8855446076609772716176) (lf 8389566517) (lf 16912449560)))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (lf 106114751783081) (lf 12618104419007622332438) (lf 17249018089)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35738222026781) (lf 1585320401457348688) (lf 141303956119745)) (node (node (lf 103914654638235) (lf 139653010145376) (lf 103914654638235) (lf 103914654638235)) (lf 55530505183301) (lf 136905372803301) (lf 3293515)) (node (lf 1035923583015338118) (lf 13758931085) (lf 1974385) (lf 3539325))) (node (node (node (lf 13221798021) (lf 12885426211) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 6241869851) (lf 68726792364093)) (node (node (lf 10537312403) (lf 138551351017536) (lf 10537312403) (lf 10537312403)) (lf 139101174472885) (lf 130307497435301) (lf 3383707)) (node (node (lf 53330676293663) (lf 16643981419) (lf 53330676293663) (lf 53330676293663)) (lf 98531217785703672605851654) (lf 876643) (lf 3440993)) (node (lf 1433763) (lf 14966972615) (lf 9445818463007429755056) (lf 9664225296))) (node (node (node (lf 40133315338247) (lf 16107044899) (lf 40133315338247) (lf 40133315338247)) (lf 516135) (lf 15101304989) (lf 69826438225983)) (node (node (lf 5838725143) (lf 16643981379) (lf 5838725143) (lf 5838725143)) (lf 106115691307167) (lf 8781695141208057757862) (lf 3227941)) (node (lf 123708011454609) (lf 12101532526851584983048) (lf 132507057823949) (lf 3539303)) (node (lf 15906250925) (lf 53331750363153) (lf 2023635) (lf 12885426200))) (node (node (node (lf 900812293645844612) (lf 126455112319016) (lf 900812293645844612) (lf 900812293645844612)) (lf 4362510361) (lf 69825364418639) (lf 141304359002337)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 869299194305052832) (lf 62129454227497) (lf 3350935)) (node (lf 99517145063557) (lf 1794243) (lf 69826438291535) (lf 3506547)) (node (lf 11879702671) (lf 1761491) (lf 8121147479) (lf 10940022812)))) (node (node (node (node (lf 2483101701) (lf 109961766567966) (lf 2483101701) (lf 2483101701)) (lf 132504104607919) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311901) (lf 1585320401323032608) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 131956697071716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840344261) (lf 136904835899561) (lf 3359063)) (node (lf 128104984289445) (lf 1695823) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 79187223900077411688054791) (lf 13422362659) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12148170899) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 12147990677) (lf 14362001475) (lf 12147990677) (lf 12147990677)) (lf 103915996946589) (lf 1062975421309026468) (lf 3358995)) (node (node (lf 53328528777233) (lf 17046683755) (lf 53328528777233) (lf 53328528777233)) (lf 118211393151111) (lf 1925347) (lf 3539297)) (node (lf 1925307) (lf 16040714383) (lf 958547) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (lf 4228177943) (lf 16980353181) (lf 14093884496544365527102)) (node (node (lf 86871553228934) (lf 17046683715) (lf 86871553228934) (lf 86871553228934)) (lf 140200551768223) (lf 1908841) (lf 3244331)) (node (lf 417827) (lf 13490495625) (lf 139104127590605) (lf 3285391)) (node (lf 15906349229) (lf 132506252353743) (lf 2056371) (lf 14362001432))) (node (node (node (lf 112710479126669) (lf 136350717116456) (lf 112710479126669) (lf 112710479126669)) (lf 8120705049) (lf 140202833862871) (lf 141304358969537)) (node (node (lf 87421711769747) (lf 15772336214) (lf 87421711769747) (lf 87421711769747)) (lf 1153027620231053472) (lf 66528037642313) (lf 3227973)) (node (lf 125906229436549) (lf 5436448837) (lf 140203907735783) (lf 3424633)) (node (lf 12819226767) (lf 1728661) (lf 1040503) (lf 13087506460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10424a7c32f0821 0x124a8c33308d2 0x9424a9c0d501b2 0x197205dc0bb02ee) (w 0x17fc16889558c3a 0xb5416c81c092af 0x170c2e4865c85ab 0x256e3c7874492b3)) (q (w 0x170c209495d8eca 0xe5c04144138832 0x257e23684128833 0x1c7a4b0c2b50495) (w 0x259638189638f36 0x1e324b3c47112ad 0x25ae39a89698f1e 0x25be24d896d8c72))) (q (q (w 0x13524b8c54f088e 0x196a4b9c5d90bc6 0x23c04c49758ada 0x1b12047c37b010a) (w 0x173c20a497792c6 0x189c32545c58b8a 0x25ee3cd879892f3 0x25a43b2497d8f16)) (q (w 0x257a4bfc59d0c72 0x19cc4bc495f819a 0x1a2c34488a89303 0x245434b88b68d13) (w 0x174c32549838d12 0xb4c16b81c0930b 0x262625184c4930f 0x226c4c5c42d1115)))) (q (q (q (w 0x22d421688a4931b 0x264621687dc931f 0x1e6c3bd49938fda 0x19e432749958f32) (w 0x54445a49978c4e 0x22da4ccc9131052 0x22e24cdc67f0ce6 0x26764cd894d0d16)) (q (w 0x193a4cfc7890e21 0xadc4cb49a18c4e 0x1f5c3f787f11347 0x269e3cd8732934b) (w 0x26ae24e89a98f32 0x1dc635b87710ba1 0x22d24d6c4e90b45 0x26744a4894b0cf2))) (q (q (w 0x1d4c3b58724935f 0x26ce2e584b09363 0x10444dac9a70e3d 0x1cee39e873a936f) (w 0xb9e173849d0df2 0x104437cc5c90cb1 0x26ee12c865c9373 0x7024dec6270c99)) (q (w 0x58c0b98179123a 0x2706165865c937f 0x1e2a33bc6771341 0x10dc24c49a18f36) (w 0x5cc0e044378872 0x270e11181c08873 0x1d8a4e2c22f0601 0x27263a689c78f36))))) (q (q (q (q (w 0x1c5a4e5c5550ca5 0x6bc1b386e10e62 0x273e11f824a939b 0x2e400c49d18172) (w 0xeac1d789b893a7 0x26e611782f88757 0x193a4eac17304a1 0x1ab437149d7856e)) (q (w 0xb6c09546e3835e 0x276e161864e93b3 0x7024eec62b0381 0x236400c49df83a6) (w 0x13cc3f148d990ba 0x19cc30c49e18fd6 0x5940d449e38c0e 0x1e043bf49e582c6))) (q (q (w 0x27a63cd874c93cf 0x188c32e49eb8e86 0x1b8637081ae93db 0x1e624f7c4550ced) (w 0x27c632d89c7938e 0x6b24f9c1930355 0x27624fac22302e6 0x10524ecc151090a)) (q (w 0x8bc0d549f792b2 0x1e043c849f98a4e 0x274e06089d293f7 0x18ea4fec44b0c79) (w 0x12ec3f149ff92fa 0x12f2500c5430a8a 0x18c42f34a038642 0xd9c4cf875a8c63)))) (q (q (q (w 0x2743d3499f8af6 0x1e043914a05825e 0x1044504c79f140f 0x28363c087069417) (w 0x28461ac8a0f8e6e 0x189c3334a13893a 0x1540318a04942b 0x1c0c3998359093a)) (q (w 0x1acc3838358940b 0x12743d3873700c6 0x285e095812f029e 0x1f3250cc0d70f99) (w 0x104c4b380c5142e 0x281435b871f0f32 0x7cc0c887d30a02 0x28161ea846b03f6))) (q (q (w 0x1a9250bc0630f4d 0x6640ca4a1b8ef2 0x1f8a50ec05102ca 0x150c2a283150972) (w 0x1e34383863906a6 0x1cdc22586b10d66 0x53424e87cb0e6a 0xb1c3e6812b025e)) (q (w 0x19744b385bf018a 0x1c7c3cc84110826 0x18741ea846b0bfa 0x15d40e38214943f) (w 0x16942ce863b012a 0x1bf418e85450bda 0xd9c38786a10dce 0x125c01084470882)))))) (q (q (q (q (q (w 0x1e2c1ac8353093a 0x1adc38187330ec6 0x11ac3ec87e7143e 0x25630e87d707aa) (w 0x12e425e81dd0acd 0x75c0ee81ac943f 0x40c08f4a218ace 0x2740e084190556)) (q (w 0x288425d819d02ea 0x112c3e5835500aa 0x127424b812f087e 0xf540b287030e66) (w 0x165c50f83150fde 0x18cc2f341038fd2 0x1f3409680a9020a 0x19744b380c5058e))) (q (q (w 0x1adc38f87990826 0xff419280190206 0x13d43f18a1f080a 0x281450e87d3012a) (w 0x1f5c34587ef0c3a 0xdcc1b487e902ca 0xecc1db8619073e 0x1f7418783430776)) (q (w 0xca402884cf085a 0x17f432a84cd0c12 0x165c21287df08d6 0x191c2028250812b) (w 0x2a60bc84bb097a 0x8f4081c2c10381 0xc9c0bb824d04a2 0x19242034105880a)))) (q (q (q (w 0x67612682510bca 0x8f431583f90bcd 0x5cc0bb81c10032 0xff44e9819c87fb) (w 0x98c3ea80a9020a 0x1440b2830f0322 0x2a63f484cf099a 0x40a082c43f080d)) (q (w 0x9ac3e941038562 0xb8c34e80a9033b 0xda424a8597012a 0x10b418783430c32) (w 0x1954266860900a2 0x286c3894095884a 0x1f643e789528153 0x2ac148863287fb))) (q (q (w 0xd9a055c23f0bce 0x1a9c31e8713088e 0x254c12886a5052a 0x2ac00c801b02ee) (w 0xfc42df83f3018a 0x1e2c39184110826 0x1e7c4e986b70d66 0x98c4e087d50f32)) (q (w 0x1f5c3f7861d033a 0x2543f586950d0e 0x59432a85fd08d6 0x1f643f387cf0fd2) (w 0xd0c30c839f06e6 0x10b421287df061e 0x18241948051099e 0x25b424b4095899a))))) (q (q (q (q (w 0x16fc2a584470157 0x1e3431e42918b92 0x112c14f86498d62 0x3fc24e87cb0e6a) (w 0x16fc095812d025e 0x98c3ea49538b92 0x286e2f3823f140b 0x35c3e689530cca)) (q (w 0x1a941fe801b0032 0xa441b387130d4e 0x1f643f380c5081a 0x6e1f983f10fe2) (w 0x18f2148ca1b0fad 0x254e24f840d92d6 0x3fc3e5844b053e 0x16fc095812d025e))) (q (q (w 0x269c3784a1b8b92 0xb242368261093a 0x286c3e689a7826e 0x1f5c0c382910cca) (w 0xa462e785c307e2 0x45408b824b1409 0x1f34095812d020e 0x177c3178665134e)) (q (w 0x1adc3c5863a822b 0x280412886f1052a 0x9040bb826113a6 0xb1c0fd828f032a) (w 0x6408a86710bce 0x1f5c0c381650522 0x17242e185bf07e2 0x10e412641158b9e)))) (q (q (q (w 0x1f4c3ea8191022f 0x179c317826b04c6 0x59407180a3014e 0xfc400d81150fd2) (w 0x13340288165061e 0x1fc43ef84cf09a2 0x1fac1ea87d70fde 0x28e0bc8a048037)) (q (w 0x159c0ef82511409 0x6743f480a30976 0x133c2668a1f080a 0x1de438940a38fd2) (w 0xff40548366814f 0x1f9c208841708ca 0x18ea054c6050fb2 0x12b42d285c705ca))) (q (q (w 0x1acc3a2878d0ece 0xd4c38287070d62 0x4562f684f50a8a 0x5ac096c5c7095d) (w 0x81c17281ad0c76 0x1e2c1ac85a500aa 0x1adc38187430ec6 0xc5c18c80a90e3e)) (q (w 0x15141ea819d022a 0x28c3f185ed09ea 0x1fbc3eb87eb0036 0x1fc4339867f0cf6) (w 0xeec1db8619012a 0xd0c1b48373073e 0x10b43ee84250fbe 0x1443048329061e))))))) (q (q (q (q (q (q (w 0x11ac208401b899a 0x1bc0d640958bfa 0x2a611e81c08147 0x1aaa08ac9a90cb9) (w 0x1cf4393419d8d5a 0x2d605a89ce8483 0x127a147c61b0cb9 0x26dc24d429192d6)) (q (w 0xff61ea849e85cb 0x126a21cc40d0935 0x18bc0e045cf936a 0x1aae39e870a8ccb) (w 0x261a356c6b50d99 0x53418082ff0572 0x1b361ed849c8d63 0x1334378c6090c31))) (q (q (w 0x1a9c35280048e17 0x16d41c885688d4b 0x13f41ab46a78b5e 0x1d161e185b48e4f) (w 0x23ba3c6c2950c79 0x18c24dbc8e70a8a 0x194393463187f6 0x273e1c386388e4f)) (q (w 0x62379c6b50de5 0x92c05d8a01847e 0x286e0c881c0940b 0x21d434a854510f9) (w 0x1ad43774a1d90d2 0x1bbe507849e8d6b 0x6ba511c3d506a5 0x172431c46df8dbe)))) (q (q (q (w 0x289e2e384ac944b 0xd9a514c4fd123d 0xaa40e047138e26 0xafc15781c09457) (w 0x2802502ca05057f 0x2806128824b02ee 0x15042ef828d022d 0xa363b58768822f)) (q (w 0x127c2d287698e72 0x28be4ad8704945b 0x92a03bc02d00ed 0x99c4424a3183b2) (w 0x1dac3844a3384da 0x1eea51ac6c90e13 0x12ea51bc3d507b6 0x4f43fe4a398ac2))) (q (q (w 0x1a7c0024a3b828e 0x4f424d469f8d42 0x19962a086648d43 0x28160b28a050329) (w 0xbda51ec27110e1 0x9c44344a3f829e 0x189c3344a4184da 0x1a2c519801a9487)) (q (w 0x40c5004a458e16 0x652523c1650322 0x1a2c520419582ca 0x29260cc801b0e16) (w 0x22c2525c26d10d1 0x292c5238a4d84da 0x1a2c52289d31492 0x1440b2830f0e16))))) (q (q (q (q (w 0xbc00c4a458036 0x6b42f2823f080e 0x28040b981d5049a 0xfe400c4a4793a6) (w 0x274c12685e702ee 0x28142308a470152 0xd0c1b4837306ea 0x280408b8425085a)) (q (w 0x133c26686090322 0xc3c0b2805113a6 0x45e02881948153 0x17b431d89c11439) (w 0x1acc43a878b0f3e 0x1c7c391817f0d6e 0x25400c861d08d6 0x19c41f883f91106))) (q (q (w 0x1814194830f0bce 0x18cc33f8a40832b 0xc3c4e9824d032a 0x65614a887b1102) (w 0x206443482f30255 0x1acc3cf89671382 0x187423584130e46 0x8fc33880e31106)) (q (w 0x220419481950bbe 0xd0c1db83bb06e6 0x21c40698605061e 0x1adc399849a81c7) (w 0x10fc3d8871f028a 0x11ac20380990826 0x6444180370062 0x179411f80770ce2)))) (q (q (q (w 0x38c12582510bbe 0x6e40fd81f301a6 0xeec1d983b7022e 0xca421288710686) (w 0x6c26784d10c12 0xc3c0b2805113a6 0x1254054870b085a 0xc9425e4077948a)) (q (w 0x1dc138801a8153 0x38e07f811c80ef 0x45e20989b50939 0x11ac441419588d6) (w 0x287c44843b790e2 0xd541ac831509ea 0x1c7c079879b0e06 0xda41ba8413032a))) (q (q (w 0x34c44c83d508d6 0x221433f8695113e 0xca4446888b04da 0x291400d84cf099a) (w 0x99c19c833d00ee 0x133430486190036 0xc3c21283428037 0x6e21680510036)) (q (w 0x251a03bc6870b69 0x151431c41958d2a 0x13364da84968673 0x28aa267c5c90821) (w 0x271c2cf44d18566 0xe5425d46338cb2 0x9b43f846b3897a 0x1a5c391c8b90d6f)))))) (q (q (q (q (q (w 0x274e385801b122e 0x22a4500c26d0fc1 0x19f400d867f140b 0x1d0a33ec70b13a6) (w 0xe442d7470b8f36 0x27c42cf49d38b6a 0xcbc23d841293e3 0x28ae2e584c4943f)) (q (w 0x8742684a45882e 0xb52523c2ff05f6 0x292617d8301044e 0x177c525c1d30491) (w 0x3d2527c1d70c9a 0xd624bbca1f12ee 0x2b407a4a5187b2 0x2956048809c94a7))) (q (q (w 0x273252bc56d0cb1 0x1e6252cc0fb01fa 0x271c2d147998e16 0x1e043cf4a5b8cb2) (w 0x141c25384d894bb 0x27ec3a34a5f8c12 0x19402f87ba94c3 0xadc49e84d080bf)) (q (w 0xaac15c81c094c7 0x299e242866a94cb 0x131c31d89a10e99 0x105a3a6c4a30a8a) (w 0x1d324d0c4cb1362 0x60c124474d8bda 0xc02534c1b5047a 0x28d407a4a6b82aa)))) (q (q (q (w 0x5ac1284a3586b2 0x29be1dc859294db 0x2732538ca2f06ad 0xbda539c5770af2) (w 0x172c2644a75856a 0x29e63c0876694ef 0x151426387510b3e 0x18742b6874c94f7)) (q (w 0x128c2b68a7a8e9b 0x29f623d895694f7 0x167a4f5c9eb095d 0x87c17f4a7f92ba) (w 0x2a0e2e384c49503 0x1d423a3c7810e8d 0x187452d4a5d94ba 0x2a16392841094b7))) (q (q (w 0xbec1808229130d 0x1d4e3b58752950f 0x1d22544c5450c75 0x29e438347498ed6) (w 0x18c1ec835b0b4a 0x261c0f982fe8e0f 0x261a545c2b309a2 0x2a3617d8301044e)) (q (w 0x261c10e80910409 0x2a3415984d11516 0x2a3e2ef824a9517 0x1dfa548c32909b1) (w 0x187430a863d13f6 0x29dc20b49fb8bd2 0x2a564b1877a9527 0x2a5e19786150826))))) (q (q (q (q (w 0xa4a4cac9950c29 0x115432942938202 0x17cc4ca89549533 0x2a6e18a84b0932b) (w 0xae015802d04a1 0x9c454ec2730fd9 0x1932550c42b153f 0xcbc4774aa38aaa)) (q (w 0x1c2c38f4aa59202 0x1c7e0fa89de8e17 0x1c7a4efc04709b1 0xc041258251047a) (w 0x2a9e1788a548e3f 0x12ec554c5e30491 0x2ab61ec835a9557 0x19a2557c5e30499))) (q (q (w 0x8fc1264ab183f2 0x14641f385b49567 0x2161ce8084956b 0x13520cec19d0009) (w 0xcbc2654ab78c1a 0x2aee045809c9573 0x19a255ec1b90589 0x128c2634abf8ad6)) (q (w 0x28c6518824c9583 0x29b23bfca790efd 0xf642d24a6d852a 0xcbc25184c894f3) (w 0x7743294ac38c02 0x1e9c10887ea958b 0x15b419789a0958f 0x29043eb49a18bfa)))) (q (q (q (w 0x2b2e13887ec9593 0x386072800f01c1 0x3960a8898705fd 0x1e9a3a8c7810ea1) (w 0x7e43324acd87b2 0xaec15681c0959f 0x26562f4899495a3 0x1b3a569c4a709a5)) (q (w 0x27fc4aa46cf8df6 0x994139889a93ff 0x2b5e30e865a95ab 0x19bc33585870cc9) (w 0xd9c05386fe95b3 0xacc1148300814f 0x70416e866a95b7 0x14ec3264add8cca))) (q (q (w 0xbec125871f0bbe 0x174c337471f856e 0x76c0c1466d8cda 0xcc20c40318062) (w 0xc60b1803083b7 0xd1a20cc53d0b29 0x14f42c84347861e 0xd1618783448b23)) (q (w 0xd0a254c3130951 0xc341934343861e 0x65e0b28196864f 0x15922c9c53d0b25) (w 0x14ec2b345658a76 0x15a629d85688acf 0x6020c1c1630305 0x58c0c2418182c6)))))))) (q (q (q (q (q (q (q (w 0x165629e8a6e830b 0x92a2a9c5330aa5 0xc1418e466f8bb2 0xcde1838336863b) (w 0x15f20b8c15b02e1 0xc1418d457d8a6a 0x15ee29a857a8637 0x2b0a252c5370949)) (q (w 0x18044a74a6f89ca 0x25463008950929f 0x287a4e0c5ff1381 0xb045274a1f819a) (w 0x27ee2f989fa949f 0x29a2510c53b1441 0x53c54641bd837a 0x29ee2708a7a94d3))) (q (q (w 0x25c23a6c4e10e99 0x11dc1d549718bda 0x2a363008a968757 0x2682108c2110e0d) (w 0x14d4539470789d6 0x29ce0a78a8a9343 0x269a047c013011d 0x1aa400249a78c0a)) (q (w 0x1635180048d53 0xfa013c6af004d 0x1afc050403f8d72 0x28636080a08d47) (w 0x6ba357c6db035d 0x1b940e841af8dba 0x1ae6387836683a3 0xd9a35fc71106cd)))) (q (q (q (w 0x1c5c1b346c18e2a 0xd9e38c83668db7 0xec21c5c71b0715 0x1cac21d43b18e3a) (w 0x10ee396843a8dbb 0x1742252c7410949 0x1dd42e846e58ee6 0x17463bb85d08e1f)) (q (w 0xec2351c79b0d45 0x1e3c01343b18f36 0xe2e3c7838a804f 0x1b9236ec78f0db9) (w 0x1dac0e846e58f1e 0x1c3e3c0870e83a3 0xfa365c73d0d95 0x1bec050403f8e7a))) (q (q (w 0x1abe3c386ae8143 0x1b5235cc7870d71 0x1e2400246d58f12 0x6be3c481ae800b) (w 0x1b5a35fc7890d7d 0x1de437f46d78ef2 0x1bfe3bc87008df7 0x1aa2360c75f0d81)) (q (w 0x1cc436d46a98e62 0x1b6637b86d88db7 0x1bb2368c6f70da1 0xdc400c46ed8dee) (w 0xc46188801886e3 0x62186c30d0031 0xc0c00c46f791a2 0xc3e18780188607))))) (q (q (q (q (w 0x62189c3130031 0xddc00c436b86d6 0x1c06436801886ef 0x62388c8c90031) (w 0x228c00c4715917a 0x1c6646e80188e2f 0x6238dc8e10031 0x230400c471d91aa)) (q (w 0x1cb646680188e57 0x62398c7db0031 0x222400c473d918a 0x1d7e3dc80188e83) (w 0xdea00cc7ff0031 0x20f41bd4017802e 0x36006837a8ed7 0x1daa009c01306f5))) (q (q (w 0x5a4254437b90aa 0x1bde42986f68953 0xc4a181c83b0605 0x584252431382d2) (w 0x1c064188700894b 0x1c52388c84d0e21 0x20e438b47159082 0x1c6643087188e2f)) (q (w 0x1c7238dc8650e35 0x2114395471d90b2 0x1cb6428872c8e57 0x1cf2398c7d10e61) (w 0x20d43a0473d9092 0x1d7e3d7875e8e83 0x29ea00cc7f70031 0x17ec3a6476b8bf6)))) (q (q (q (w 0xeae2fe83aa8e9b 0x8423b9c4ef1519 0x1c04742118a02 0x1dd606b89a6811f) (w 0x13ee28184fb11cd 0x34009801711b1 0x17b454445039272 0x1de60ef864e8eef)) (q (w 0x4943bb810f0c71 0x1e943ce86cf12d2 0x187423d82d114fa 0x5e4559410f8a8a) (w 0x84c2a28a788f03 0x222c19788928f0f 0xfd419886a48f13 0xe2a3c7c4150826))) (q (q (w 0x113418b807b07a2 0x13fc473407b8a9e 0x13cc495438b89e6 0x17ac49143d189c6) (w 0x3e4351479b8bd2 0x43e2f6810e8d47 0xf6430a877f0b49 0x754567477f89fe)) (q (w 0x1ee616c82fe8f5f 0x9223edc315080d 0x6f411e87ff806a 0x293c0fa81c1037b) (w 0x20ee38f830105f6 0x20f612880310241 0x25a425785c70c71 0xd6a429c5ed12b6)))))) (q (q (q (q (q (w 0x1bbc1ad485587aa 0x21b60ee85648ddf 0x193c12488898732 0x222e2e985d90c9a) (w 0x194c32781d713b9 0x22f6313866a9147 0x60a41dc2b71075 0x924125803503ba)) (q (w 0xd6329864f0bbe 0x6f611e81bd0495 0x89e113821d0381 0xbda063c0c70d49) (w 0x119c4f648c1858e 0xf2c1e98366918b 0xa4e11e82929193 0x23362b584630ccd))) (q (q (w 0x89a468c6ad0edd 0x26a424d48d5837a 0x2386233849a91bb 0x140a4d3c3990ac9) (w 0x18ac32749dd890e 0x238622188e093db 0x193a53cc1890991 0x2bc3544a7b8732)) (q (w 0x4c00b87168d53 0x15b42624a89801a 0x212a546c4a31517 0x2a5e0ad8161095e) (w 0x1b12063c0cf018d 0x12b2067c65d12f6 0x231c46d8ab38a8a 0x1dda561c3050616)))) (q (q (q (w 0x1bd41534acf8c3a 0x14e414386af054f 0xc9a143c6430c72 0x48420383970066) (w 0x14e431c46f5817e 0xa6c310863c95bf 0x2b8e307867095c3 0x36e06d80dd11b1)) (q (w 0x2b960f381eb0cb5 0x2b9e0f381eb0cc1 0xb52574c6791379 0x19d450a4aeb8aba) (w 0xc1c182872695db 0x2bbe29b84ae8e4f 0x59429e81fd0205 0x2bce376836695e3))) (q (q (w 0x132256fc53315bd 0x7945604af5807a 0x1d243c14af783d6 0x2bee1d684c495f3) (w 0x16d257ac03b15e9 0x128c2564afd8afe 0xe141c484b295ff 0x1cbc057844e9603)) (q (w 0x113e38986c10d4a 0x1962360c55d130d 0x49a29cc5390a6a 0x2bd20f3c1e703d2) (w 0xfdc20341e98946 0x12741d286588e5f 0x14cc5774af588de 0x15440e3863a95df))))) (q (q (q (q (w 0x2c16513863a9607 0xc32583c3c506b1 0xf5c1ad4b09806e 0x15440968b029617) (w 0x2c3e2ae8182961b 0x3400b80130e21 0x2c4e06087189623 0x298e15b886114c5)) (q (w 0x42255dc14f1575 0x2fc2034109829a 0x58c5844b1587ee 0x2a264588a889613) (w 0x1e0a58bc6250cb5 0x15744de4b198ea6 0x1d842bd4b1b8582 0xbf436085b68ec3))) (q (q (w 0x2c7633a8b1a8d83 0x5c00680130e55 0x283c1ad4b1f91fe 0x107a590c49d141f) (w 0x284424f4b2387ee 0x19842e0865e9423 0x197a330c97b0cbf 0xb5456c4b2594ba)) (q (w 0x171c3204b278d06 0x7240e281c7095e 0x2ca64b4895b0bda 0x140a595c31906ad) (w 0x29842564b2d88b6 0x17b42a7837f0c72 0xfa40a786c0965f 0x1932360c68f0466)))) (q (q (q (w 0x23744aa4b318c56 0x2cce2c184da91bb 0x704081855d0c99 0x2cde30e8438966b) (w 0x1d5a59cc0131611 0xb7c56c4b3b8de6 0x11bc23386da95b3 0x11bc2338712967b)) (q (w 0x19863308732967f 0x28a25a0c6731379 0x15142d24a298a02 0x291c10084d09687) (w 0x29ce0a78a6914e6 0x8a6114821f0381 0x2d162a086671281 0x2d1e0b381630491))) (q (q (w 0xb525a2c53d1689 0x177c1264b1b9636 0x2d2e11482f89693 0x134416a858d0cd9) (w 0x292c0e04b4d8566 0x19ac17c858d0bbe 0x19a2525cb4d0cda 0x125a5a6c4390c36)) (q (w 0x30400c4a0f941e 0xad41284b4f817e 0x2d4e30e80aa96a3 0x23b440f8a730f75) (w 0xad45a34b559082 0x187c31c4b578fee 0x2d3e05c8b4e96b3 0x92a254c53f0951))))))) (q (q (q (q (q (q (w 0x8042c847ff8ffe 0x2d7653d8b4096b7 0x2d7e24d89a90cb1 0x19a25b0c61d0cb1) (w 0x116c4bc4b638b0e 0xb7c3344b658ab6 0xafc1254b678b0e 0x17941274b69817e)) (q (w 0x118c5a64b6b8062 0xacc2688b270b0e 0x20825a6c2f9052a 0x6f45a54b6d8196) (w 0x1ffc587824896df 0x1ffe2e985d90c9a 0x774587c40304a1 0x2c2e0308b0a96e3))) (q (q (w 0x12b257dc32d15f5 0x2dce2f683170a9e 0x13125bac395064d 0x1c5a5bbc3a50742) (w 0x15f25bcc06b00de 0xd4c45d4b7b8eb6 0x26a5bec307060a 0x1852014c09d0052)) (q (w 0x19f426a4b7f93ce 0x19f6303865509a6 0x25ba5c0c73b0f09 0x21ba5c1c13d0896) (w 0x104c1978b85885a 0x2e261eb849c970f 0x18744bf4b8b828a 0x18743194b8d8ada)))) (q (q (q (w 0x43a319c5fb0ada 0x18744f8410f81ae 0x137c2cf49f18a8a 0x13bc30a4b8f8ad6) (w 0x2e4e2aa864a9723 0x277a5cac32f10ed 0x96c26449df808a 0x27a420884130b96)) (q (w 0x26d420a4b9792c6 0x150c2564b998936 0x2e76568864c9737 0x2e7e30a8b810939) (w 0x2b4417c85a915d1 0x1e722d4ca430b0e 0xa8c4aa861d0c92 0x19e45214ba18896))) (q (q (w 0x2e9627f86149747 0x2e7e27f83d5173d 0x258c4bd89bb0829 0xf6c2d249bb8c0a) (w 0xc043d88207174f 0x2ea6418887b1492 0xcb62b7832d0989 0x127a5d5c56d0cbd)) (q (w 0xbea5d6c5a30ed2 0x18525d7cadb05aa 0x25a44f386390b82 0x222a5d8c7350e6e) (w 0x298432147ff8ffe 0x2ed62e48b989767 0x2abc25e4bb78872 0xa4614886429773))))) (q (q (q (q (w 0x27325ddc5610ca1 0x19741d485750c4a 0x258c4bd84110cbe 0x18542dd865c977b) (w 0x2f063c78712977f 0x12ea53bca77129d 0x20622acc55902fa 0x292416d87b1026a)) (q (w 0x4bc418887b05f6 0x2f1628686189787 0x6c26a4bc78c12 0x11b424e401b89a6) (w 0x129c25d4bc9826e 0x2f3628b86189797 0x129c25c4bcf8cf6 0x2f4e2a18bd18a0e))) (q (q (w 0x2f325eac5fd12a9 0xb8c5204bd78d0e 0x5625edc7d317b3 0x89c11a4bdd8132) (w 0x2e8c17c81f903ae 0xb525efc83110f6 0x21ec11e8bdf16e2 0x2dc64d182b71062)) (q (w 0x21c25efcb1b0b51 0x62c52c4be1884a 0x1b3c1e28261024a 0x1ca424c8b730de6) (w 0x2e5c4af87330e86 0x32c2518603065e 0x21e4435882f17c2 0x29663e9827510fe)))) (q (q (q (w 0x258c438832f0825 0xf5c24c8733084a 0x29643fc81530f62 0x9d443f8bdb10d2) (w 0x1ec252cc7d30196 0x2fc1eb883d02a6 0x99c0698867022e 0x20f65ed88690fa6)) (q (w 0x2f6c4348bc3065e 0x2f9613a87d297c7 0xcac18c86051781 0x1ec4066895f1616) (w 0x2ea40a681531032 0x1ce44b18a0d051a 0xf5424e87330e6e 0x21dc286887d0a8a))) (q (q (w 0x21ac4178bc317c6 0x10fc25587d310f2 0x181c30c84470882 0x2f9443f842510e2) (w 0x2f6c434844b0ff2 0x2ea613388669617 0x1fe43e98b0b056a 0x21bc5ed88690896)) (q (w 0x19fc30c84df085a 0x21a45f2887f0c0e 0x19fc30c4b0b97b6 0x1f4a5f3c60717c7) (w 0xf542d24be99752 0xbe443e82070a8a 0x12ac418887b16de 0x16940f3828697d7)))))) (q (q (q (q (q (w 0x79e2f6854507aa 0x21dc52c823716d1 0x79c43e850d175e 0xb5440c81c30196) (w 0x2fac16382d905b6 0x1ce43678969051a 0x2f0c24d873f0e6a 0x137c5f48243056a)) (q (w 0x19fc216886f17ce 0x1f4c418882f10f6 0x42c5858bdb10d2 0x79e5f2887e8217) (w 0x20c45b7410b8216 0x17145f0428790f6 0x137c43b886f14b2 0x181c30c850d0a46))) (q (q (w 0x70c13a80cb10fe 0xb1c16d82d51032 0x20c443d8baf050e 0x258c2558bdb10d2) (w 0x1fe409e849b0e66 0xa1e58587d30216 0x32c43f841517c1 0x1f4c16d881904ea)) (q (w 0x17b42798bb08a47 0x2e3c3344a598a8a 0x296443f86070c32 0x172429182f9040e) (w 0x151431c861b0b82 0x2f6c434828710fa 0x258c39a89690bda 0x126c39c828d0e66)))) (q (q (q (w 0x1f4c08587f9027a 0x296443e42879616 0x148e33f868310fe 0x181c26f861510fd) (w 0x87c2c38b4d0d4e 0xb642a285c110fa 0x134415986430c7a 0x20c443d8287052a)) (q (w 0x25a42f684ab0c6a 0x148c39b89e70e6a 0x42c3fc813d0936 0x2f6c4348b0b0fa6) (w 0x2f82085c7d31752 0x1ac2143c5bf129e 0x1fe4291c2ab044e 0x4f45e188190f62))) (q (q (w 0x20c443d8133028a 0x3b45094a598fa6 0x1094438832f022e 0x21dc43783d514b2) (w 0x137c283851d10fa 0x19fc3038619179e 0x21d45ed88690fa6 0x9d443f410b8216)) (q (w 0x42e3e9810b1617 0x2d3615e845f132d 0x2dbe3e982b71751 0xbe42b582070b3d) (w 0x9225c7c6791746 0x774133886716e2 0x21ec43e8b8f05aa 0x137c33c87d31062))))) (q (q (q (q (w 0x2bac2d44b718a86 0x126c39c828d16e2 0x2dbc5a08997087e 0x20c443d86070c32) (w 0x42c440867914b2 0x1f4c5858bdb10d2 0x45608a849a8217 0x182c2bd8b8710e1)) (q (w 0x145c2a9861906ca 0x1ccc4b185970d2a 0x6a1b2c8750936 0x154e3048507094e) (w 0x21f42bdc56d10ee 0xd962b5887506ca 0x6f450e8b4b10f9 0x9641b284ab0a8a))) (q (q (w 0x6bc357875b0eb2 0x2d7c4aa82c703e2 0x20c443c882f10f6 0x1ccc4bd8bdb10d2) (w 0x25bc0e782950936 0x42c441861d0872 0x255414281e710ce 0x126c399897b0bfe)) (q (w 0x42c441861d0872 0xd9613387d2835f 0xa1c43741af835e 0x15ac2a98877085a) (w 0x16e42f68b5f10ea 0x42c441861d035e 0x126c399896303ce 0x174c10f8b9c835f)))) (q (q (q (w 0x155428b8bd70b5e 0x21ec2b5856d10fa 0x1052143c68b1062 0x1d66305887101a6) (w 0x1314437832f17c1 0x1d6430c84df0a3a 0xa1c32c85c70b92 0xa1e34587d30bf6)) (q (w 0x147630485070c31 0xa1e345828710ee 0x21dc3acc0d3170d 0x1f4c305860910e2) (w 0x1d643e9499792c6 0x1d660f38be103ce 0xc5c19583f31781 0xd6c5088b990632))) (q (q (w 0x1ccc4b180f101ce 0x39e24d8737141a 0x1cfc35680d301e9 0xd342094aeb8936) (w 0x1ccc4b18aeb01da 0x39e2fe80e70936 0xfcc25685470e25 0x2e643c785bf0b96)) (q (w 0xd4c076805b0656 0x21c42fe80e7141e 0x21bc43e83d5084a 0x1d6443b85110a1a) (w 0x21d44cb861909be 0x6bc440868b050e 0x258c4f4897b141a 0x1cd4399873712b6))))))))) (q (q (q (q (q (q (q (q (w 0x21e4435882f0936 0x220c5ed88690fa6 0x1c4a073c1e70216 0x172c21a84ad0712) (w 0x10543c7832b0b7e 0x10940f341af8bfa 0x1d662b98658850f 0xd4c0d7828710e1)) (q (w 0x16c4ad8963141a 0x1cd4399873701da 0x20bc1ea849d1642 0x220c3e9887910d6) (w 0xd20d7c0e70216 0xd944338287856e 0x2f6c4348695087e 0x12ac26f81af10fa))) (q (q (w 0x219a1b2c1e701ce 0x1fe4133883d056a 0xcbc1b288810896 0x143443b842510e2) (w 0x21a43e981af10fa 0x39c21f81e717b6 0x113a1b2c4df0956 0x95c0c68955118a)) (q (w 0x1d4c3d180f514de 0x1c941208351078a 0x2e5c20981170d8a 0x17f418c838501a6) (w 0x21e4435882f065e 0x137c08588830fa6 0x79c212887101ce 0x3440ce444f86ca)))) (q (q (q (w 0x1c4c1b3878f0192 0xcac1d583b081a3 0xeae4bd89630ae6 0x34431184351375) (w 0x127439989630756 0x21dc286887d07aa 0x109443885fd089e 0x1f4c43c886b105e)) (q (w 0xe140f3810b1106 0xd961b2831901ce 0xc641d5844701a1 0xf5427a81af0882) (w 0x1a2c34a888110fa 0x20bc4b189970c32 0x21a43e9887910d6 0xd9407381e717b6))) (q (q (w 0x6be08588830bfa 0x104c1d8c9b10989 0x1394251832f089f 0x15ac304887701a6) (w 0x8cc34a85b50c32 0xf0c1ea87b110fa 0x6bc399849d1716 0x2f6c43487d30bfa)) (q (w 0xd940f3810b1106 0x295a0d7c1e717c2 0x15ac2bd42338bf6 0x1ccc4bd865906cb) (w 0x21f430e83d5093a 0x15ee34586951102 0x15b441ec50710ed 0x25ec4cb86590c32))))) (q (q (q (q (w 0x15ec1ea849d0e66 0x21d421288710bfa 0x42c44181e7035e 0x2582507cbdb10d2) (w 0x17641338867017e 0x283c43e85170c32 0x1f4c30e844b0ff2 0x109443885fd0af6)) (q (w 0x79c0d7887501ce 0x2f6c434810b1106 0x15544c28bd692c3 0x253c41e8618930b) (w 0x17243998963132e 0x21f41ea8a0f093a 0x15ec4b08881130a 0x21d421288710bfa))) (q (q (w 0x220c5ed8869035e 0x39c21f81e70216 0x54c113830081cf 0x21bc21681e6835f) (w 0x17b455940e781ce 0x3b4209457b8946 0x3b6355824106b2 0x7fc0c1802b0131)) (q (w 0x25864e3859c907b 0x8524cbc56d0466 0x71c2b9857515e6 0xa343bb859d0b4a) (w 0x18743ce87a112d2 0xad41228866938f 0x12bc17b86b50b9a 0x71c0e289870f2e)))) (q (q (q (w 0x81c10a81c31606 0x21ec3a4828d0b4a 0x17362f688691062 0x261c43388d505ed) (w 0x20c443d81c30542 0x17fc4aa48d5852a 0x1ddc46a89cd050a 0x1afc37485cd0f26)) (q (w 0x21a441785730aea 0x21d44e3861d0f62 0x2f822e6c86b10f2 0x173446ac6590bfa) (w 0x2ac2208447138e 0x10b443783d509ea 0x21ac43a8a1d0bda 0x3bc0a2812f10f2))) (q (q (w 0x4f43fc81331032 0x1a5443e87d301ce 0x21a434588810c3a 0x42c44181e717b6) (w 0x23564bd88d48b9b 0x9824aac59d0ec6 0xa5417b89c7858e 0x81c52f863b030e)) (q (w 0x10542d083290b7e 0x281c14684130b8a 0x1e943cf87a10de6 0x13ac2fe88770cb2) (w 0x10b4212886f10e2 0x2e124aac61d12aa 0xcbc1ac4a0f89d6 0x10b4212886f10e2)))))) (q (q (q (q (q (w 0x8cc3cf8a0d141e 0x1af403e8026941f 0xcac21a86b901a2 0x1cec2098415092e) (w 0x1e743cf87a3140e 0xc540b585fd0cb2 0x12e425d886f10e2 0x141c253842d084a)) (q (w 0x15342a58a0f10ee 0x21ac41789550a86 0x4f40a2812f10f2 0x39c07580f301de) (w 0x1a2c440861d0fa6 0x1a5443e85cd06ca 0x220c0f38bdb10d2 0xf545c240278216))) (q (q (w 0x79c34a887d004e 0x1e2a013cbdb10d2 0x17341b2802711aa 0x1a54440887d0c3a) (w 0x220c5ed88690d16 0x29a2013c1e70216 0x4f43fc80270a46 0x4cc40c81450f62)) (q (w 0x21ec41887d301ce 0x2992013cbdb10d2 0xb6c17d866d03f2 0x22f203ec6b1029a) (w 0x29043e940e78c0e 0x3be21283b681d7 0x292c2258b951421 0x18bc44083d700c2)))) (q (q (q (w 0x19ac45e87f90f62 0x206416d807d14e6 0x10b4438886f08da 0x1f4c418887b084a) (w 0x137c52c802708c6 0x181c075867f0c32 0x19aa013c02701de 0x9c5d440eb8cfe)) (q (w 0x9e3e98b0b0fa6 0x2912077c0611559 0x21fa079c96313d2 0x9c4398be50856) (w 0x42e3818358804f 0x196a0f3c3e70b6d 0x184528436594ba 0x128c27084ae87cf))) (q (q (w 0x148e1f98b98886b 0x105a2e6c44108ca 0x129c2f346bd81a6 0x1b3c16881248f63) (w 0x1fe64b384710f4a 0x2c2240cc13d093d 0x20c6128824b047e 0x101a438c267110d)) (q (w 0x2fc15a88319062 0x232c53c886a90f3 0xf54469850d0a4a 0xc1418384df06a6) (w 0x22063a987090616 0x275a46ac56b0aa5 0x161c33649558d16 0x287609a86cc941f))))) (q (q (q (q (w 0x35c23681311731 0x292e13a88d6948b 0x295e306857f0ccd 0x29e252cc2bd0ca5) (w 0x193a53cc30b060e 0x12143364ab3857a 0x2bce15d864c95d7 0x272581c5610c4e)) (q (w 0x9d43ec4b0b82a6 0x2dbe13687d89697 0x39a5b3c62716cd 0x13c453c40e78ce6) (w 0x18744e04b718c06 0x231c2f68ac2970b 0x2e1e06e841e9587 0x2576256895d0b39))) (q (q (w 0x144445d88811509 0x18643028309060e 0x182421588c308d6 0x2dbc4504a85917e) (w 0x199c5ad866a96df 0x12e25c7c60716b7 0xc1c35e4b958642 0x1f645cec6050612)) (q (w 0x234c11885b49753 0xf5c1ea856b0f6e 0xc1c1a984c50786 0x2e123dbc30b060a) (w 0x1a5446f88a108d6 0x236c04a8a090cf6 0xc1c33d868711be 0x1a2c4504a098612)))) (q (q (q (w 0x197c30e82cb11b6 0x2ec6235856d0466 0x107a5e0c1450d99 0xad408e4bc3867e) (w 0x2f9611785b697b7 0x12f2598c5551661 0x1a444eb4be9894e 0x29e63018a7897d7)) (q (w 0x236a5f6c1df0acd 0x13ac5454ac39586 0x181c30488df1196 0x235a545c30b060e) (w 0x2df25a5cb4b0856 0x2d2c461834907aa 0x232a5f7c70909be 0x14a4288886b14f2))) (q (q (w 0x137c3a98bef1176 0x10945d488be94f3 0x186253cca790e4a 0x181453c89e91516) (w 0x13ac37888ca9517 0xf54545870316fa 0x29e45a588c31176 0x109445f4a79885a)) (q (w 0x2b0a53cca791517 0x154c45d88c709ea 0x1964465856b085a 0x9044ad87a31762) (w 0xc2418384110e42 0x2d2c461846b0c0a 0x236c33f88df0c3a 0x2a2c5b78a790d16))))))) (q (q (q (q (q (q (w 0x29e64d5865e91b7 0x12f4561c4050499 0x231c5bec17916df 0x182446587b709ca) (w 0x21c430c85d50bb2 0x1c2446d88d31412 0x2e7439288810ea6 0x10b445d87d90c0a)) (q (w 0x237a3dbcb4b1186 0x231c2a9857f150a 0x21ac5b887271196 0x1c9438487530f6e) (w 0x234c2048a09173a 0x10b445d87d911b6 0x1c9e5458b4b1186 0x16ba3dbc3dd0b69))) (q (q (w 0x2d9a435c5b7076a 0x1c9c52548718cea 0x22062c485ae8e4f 0x126a297c1990a5d) (w 0x1c9c3ec48bb88da 0x1f660bc8bca8e4f 0x1862463c68d1395 0x2c6430a48cb8d0e)) (q (w 0x236e21f865091a7 0x2462504c4050979 0xa4a525c8f90c02 0x7e42c9429385ba) (w 0x5e411e8248950b 0x270e10b89c29517 0x2c660c8821b0355 0xd0a5a5c60d09a5)))) (q (q (q (w 0x2d9e26a84d70c22 0x2dc616682cf1399 0x12e40ec80370301 0x139445540378976) (w 0x934384817906b2 0x28cc56480ad0e4a 0xf5c19780f50826 0x6060a280d300c2)) (q (w 0x12720ecc349131d 0xcb2074c35901d2 0x5c398432d89d6 0x2e763f4800d0026) (w 0x2ea627784ff1255 0x192c0ef82890381 0xa8c4fe464b8c9e 0x4d424e49fd8c3a))) (q (q (w 0x158c25f4bb187ae 0x80c1df85908ac7 0xefe39984968407 0xcbc53789b10825) (w 0x112c14f84389363 0x20fc4d8884e9797 0x2fbe0ae85290a26 0x126a5f8c3d51421)) (q (w 0x10944214bf388e2 0x180419784c897eb 0x18e25fbc16102ba 0x212c2a28a9714c2) (w 0x1be637c841494c3 0x193254bc5e50499 0x116622c8bf98aca 0x1f3a5fdc1791405))))) (q (q (q (q (w 0x10ac42d4bfd84ea 0x11ac4d84bff97fa 0x181c3048863109e 0x1bcc4e34c0182ba) (w 0x29bc431875701ce 0x2fbc427846308d6 0x57460086190a26 0x17645b7475782be)) (q (w 0x147c0bc86190baa 0x211c06987571096 0x20fa3abcbf517fe 0x1d5e3ab89c7885a) (w 0x180c30c8513109d 0x1d5c3e74b6f8be2 0x34c3e7475796de 0x2fdc3aa82410826))) (q (q (w 0x271c23584f1065e 0x18244318843109e 0x2dbe30c86070c16 0x1f3c3ab8271105d) (w 0x2fbe13887ce8eaf 0x1d5c42dcbfd10b5 0x20dc13687ce8eaf 0x216c3ab868b17fb)) (q (w 0x53c36687ac8eaf 0x7e44b94bff825e 0x20fc5fd884a83f3 0x2c9659284c692e7) (w 0x19b25fac60517e9 0x18625fdc56b08c6 0x30162928c038cf6 0x18e414a85431555)))) (q (q (q (w 0x17b45304aab8c7a 0x2fbc4174a619096 0x2fda604c529180f 0x213c2a285ed13d6) (w 0x147c28988571096 0x20fc5f7882f0a4a 0x5840ad84df1812 0x1094421875710be)) (q (w 0x4bc37a87f493d7 0x127421f844b052a 0x18742358a610c76 0x9b441b867f10c6) (w 0x6c30c85e10f9e 0x1674427856b0c12 0x210c1a483d517ee 0x10ac42389eb084a))) (q (q (w 0x1cec3a189e90956 0x1e4c4ad87650e96 0x5842a284af0e92 0x1d5c42f85ed02b6) (w 0x1874235823282b7 0x181c3048863109e 0x56e0ad89c682c3 0x196411988d5109d)) (q (w 0x1fd40c9887894c3 0x213c09e843f14be 0x127424b832907e2 0x1cec076841517ee) (w 0x1e7c3d18a070ea2 0xf5430e846b14c2 0x10b433f883f10c6 0x1d5c42f8bf50c32)))))) (q (q (q (q (q (w 0x210c069842b108e 0x1f3c1368837084a 0x20de0ad884b13d6 0x1e7c41f875117ed) (w 0x18240b08a03109e 0x212c0bc88370baa 0x210c3ab885f02b6 0x27ac2158847084a)) (q (w 0x11ac32c415b980e 0x13d44e341618c3a 0x8b453a87f4906f 0x2e2c55587ad0896) (w 0x205441f817917fe 0xb4421685bf105e 0x98420a8271058e 0x1bcc4b48a070e76))) (q (q (w 0x1e943ce879f0f46 0x34c41b884b14c2 0x2fd40af815d0f9e 0x217c30e815b13d6) (w 0x1094421846b0eae 0x18620aec42b108e 0x165c4f5815d0d3a 0x57621587570caa)) (q (w 0x13ac2708973105d 0x1754304884f09da 0x56e0ad89eb02ba 0x218c3038be317f9) (w 0x212a0adc9eb02b6 0x20fc0698c0116fa 0x17542128843085a 0x2dbc41786190bb2)))) (q (q (q (w 0x211c0ad88570d2a 0x2ff43e789eb0856 0x576225849e82b7 0x2d9a0afc1911665) (w 0x1a9a3abc4d70766 0x216a3d6c6830afe 0xaa4545415b82b6 0x134416a8a808feb)) (q (w 0xd0a40acbaf15b6 0x1f3a1dcc4d50772 0x56e0ad883304ce 0x1eda3e7c1331175) (w 0x15fc33e47b78b0a 0x20ce2ee8406905f 0x2f1241bc21914a9 0x1434417483f8cf6))) (q (q (w 0x16dc1da84188a1b 0xe5c193482f8b5e 0x210e52e8232872f 0x2c0a252c30b0949) (w 0x183441f48478cf2 0x6e304801a907f 0x2612075c60701d5 0x143c58c484b8d0e)) (q (w 0x57e287815e909f 0x1e1a42bc4e11519 0x189c5ae478789ea 0x1af630286bc90b7) (w 0x2cba42fc5ef13f9 0x1a0c40a48638702 0x21e63418b1a902b 0x2c12079c60101e5))))) (q (q (q (q (w 0x71458648bb8bda 0x26163018b9692e7 0x1be21d5c4770755 0x1a0c5ef46f98bfa) (w 0x16a633c85a8938f 0xfb61f7836907d9 0xfbe26b85d509b5 0x215a26bc607179d)) (q (w 0x19cc42d44db8bf6 0x5862fe816090af 0x2e8242dc5ed12e5 0xf1c1d549738bde) (w 0x21fc03987c48757 0x21fc03688d893d7 0x29562fd8b2493fb 0x1aa60ad80b10d51))) (q (q (w 0x276a530c0171671 0x117c05f82c3151e 0x17c50b87dc93b7 0x1c4c37d831a80bf) (w 0x2c744388adc942f 0x11b445c881d0c0e 0x22c441c846308d6 0x29d629288ca90e3)) (q (w 0x2b22540c6ad14a5 0x29bc4554a8b8a4a 0x6ac0d6818702f2 0x1d162b58744951b) (w 0x128c272844f06b2 0x2de405c87811156 0x1ed41188a8d00aa 0x1ab438487530302)))) (q (q (q (w 0xcbc20987290e4a 0x176430488a5115a 0x34c5648619085a 0x22a445388710c0a) (w 0x1a1c545842b084a 0x32420b41818fae 0x21c6300832f07ea 0xa42545c51f0349)) (q (w 0x1312148c3d50a8a 0x2aae2518a8d865e 0x10441a983f10fb5 0x1e14355877b12c6) (w 0x2c0e48e8b108fb7 0xb062ae82c10ca5 0x11941f980c90829 0xc6c37e86b90d3e))) (q (q (w 0x214c39a40c982b6 0x127a582c54507fa 0x105a586c6151702 0x12b2588c601065e) (w 0x172c2df83170a8e 0x183c1fd841e9633 0x2c6e1eb8b0c87f7 0x2c96238846d120d)) (q (w 0x2c94410846b1059 0x12bc2e58414964b 0x247c27c88ee965f 0x16341f7438b8716) (w 0xa462f682909667 0x240a59cc58d0ce1 0x27da5aec5f90c0a 0x2d9e06b847b05a2)))))))) (q (q (q (q (q (q (q (w 0x2dbe23d82d11329 0x10d2096c12d0eed 0x4fc3f94b799766 0x4d43d447ab8f56) (w 0x23ba3d5c7ab0262 0x1d7a5bec3db07ae 0x1f04009800d002e 0x2e063398a148f83)) (q (w 0x2e5e0f281ef0b45 0x1d662e485c30eb1 0x8ca533c2db14cd 0x15244e649ab9356) (w 0x56c25884af070e 0x33423a84149743 0x11cc23b89cc975f 0x17842034bb382b6))) (q (q (w 0x12741c0849a8bc3 0x26860ad89a0978b 0x1234fc15b0d3d 0x56c0ce400582b6) (w 0x1a960ad86a4833b 0x1b8a370c15b0dc1 0x56c36f46e382b6 0x1abe0ad86ae8dbf)) (q (w 0x27323c7c15b0f1d 0x56c06349cd82b6 0x2ef60ad8bbc818f 0x2dc2068c15b01a1) (w 0x10943ef415b82b6 0x12b25e7c7ed16e3 0xf5c3e34bdf862e 0x10642d84be391e6)))) (q (q (q (w 0x15b42708a5497df 0x181c5c04bf58946 0x2fde23b865e9703 0x24c25fec3d50b45) (w 0x1cf25ffc6070c12 0x243c00b800d0026 0x301e0ce83669803 0x924015823f0e61)) (q (w 0x29ae5328a6a8057 0x2e72604c9b90fa5 0x2e8c605c43d077a 0x2ba44d18399164e) (w 0x1fa43e88879056e 0x30240cc87ff163a 0x19e43e887e910f2 0x10f45ce4b1d856e))) (q (q (w 0x18345d188bd0b16 0x2ba44d183990cf2 0x302c45e4c09856e 0x268c1cc86791746) (w 0x2c725d1c2b715d2 0xadc31386791546 0x302e2288b9c963b 0x9cc3e94c0d8732)) (q (w 0x75c2b281c10fea 0x163c17c87d10fd2 0x2ba41cc8679181a 0x1fb458e89a3056e) (w 0x2dfa0ebcba30c0e 0x2e6439b8b7f8b7e 0x2d343e581310936 0x12443f087cd01ae))))) (q (q (q (q (w 0x118c21e8b9d0902 0x1f7c27481d70cda 0x17c4303860f0fda 0x19e46048ba30fca) (w 0x2ba44d18399087e 0x75e58e87eb056e 0xb540ee8b0f1345 0x2ba43f487d103ae)) (q (w 0x4c43e641d7856e 0x6ac01681a4887b 0x1fac56687dc8903 0x2b3656a80268be3) (w 0xfbc50dc1651435 0x29c653884ac95ab 0x15cc32c83a30b39 0x1e0c146877b12f6))) (q (q (w 0x2c761a084d8961f 0x2e8e23484650e25 0x2e72604c5fd1189 0xdbc1bc887b04e2) (w 0x303e2898c0d86ea 0x304630482ed0c32 0x304e49a822f10f5 0x305629d85410c99)) (q (w 0x135260bc0470685 0x9d45ce4c198a0a 0x306e1bc837506de 0x30466088c1d9272) (w 0x14f426a805109a5 0x1bfc19b4c1f8a7e 0xd045c343378e26 0x2d1416d84928dff)))) (q (q (q (w 0x2d161bc83751282 0x25d2586c3db1619 0x14ec5ca49758c3a 0x15b44f84b878a7e) (w 0x10942158b44972b 0x81c5ca89410c0e 0x304449482ed058e 0x21ea5cacc1b1272)) (q (w 0x24d4117887b84e2 0xdd41bc8b9d172a 0x3044494860306de 0xbb41748c15127a) (w 0x13842738c1285d3 0xba6608892905d2 0x26fc176c267112d 0x6fc0dd851f0976))) (q (q (w 0xde45ce853f0a76 0xba448e836f06ea 0x2e7443d8c1b1272 0x6fe1bc837506de) (w 0x19a2174c54d1399 0x30524dfc67f0c0e 0x2e560dd893d14c6 0x23b2608c42b121d)) (q (w 0x26fc60e4c13885a 0x6fe2a0853d037e 0x1934531827b112d 0x24f429d81bb0a82) (w 0x1cec46d849e8377 0xf6c0a289ad0eda 0x81c17886911802 0x8b43e0853b0a82)))))) (q (q (q (q (q (w 0x15b41b7837906ea 0x2504606822f126a 0x1fa449e81bb037e 0x225c1338b9c8377) (w 0x6ec49c868b172a 0xdbc1bc8375127a 0xa1421989cc8377 0x7b431c84af0396)) (q (w 0x15145b98777065a 0x233c29884a30ed6 0x72e275861d0bf6 0x23fc219c32f06a5) (w 0x147c25c8425062a 0x72a3b5c53f0a76 0x196c3b58b030bda 0x25a44f4897b141a))) (q (q (w 0x1d943b1876712b6 0x13ac1ec8a5b0b46 0x17ec1bc837506de 0x3074609861d0ada) (w 0x8bc49a81bf1282 0xde41ba822d0f82 0x6ec1038c0d06de 0x24a4289887a8377)) (q (w 0x109c48741bf8376 0x134c60f801b0686 0x14fc1ba853d037e 0x6fe0dd89290c12) (w 0x144400d842f121d 0x24a429f853d037e 0x34c20941bb8376 0x72e30e8638837f)))) (q (q (q (w 0x6ec213c2751271 0xde41ba836f173a 0xdbe06a84148377 0x101a1bacaa1004d) (w 0x7c44e643799536 0x22c413687e8885f 0x29da0ddc1bb0a23 0x364549476b865e)) (q (w 0x1b5c36f47c1866a 0x109447f487b82e2 0x22c62ec8248912f 0x1dae4b189e90ed5) (w 0x304a46dc0510689 0x1e7c5038413065e 0x15b423580d302c2 0x181c305894111fe))) (q (q (w 0xbb65ca82ec91ff 0x182449488ff1821 0x6ec2d789350c32 0x1fa4176853b0a7a) (w 0x3a420941bb8a22 0x3a61ea832f09d6 0xccc1c080250191 0x265c2568639066a)) (q (w 0x1384251843509b6 0x2e1c48e85ed0a8a 0x17ec30e88cf0a62 0x1d443ce896912b6) (w 0x1e8c39d80e911da 0x5843cf8a07141a 0x1fa444b846b0ada 0x24d449e801b1252))))) (q (q (q (q (w 0x1a543458941121e 0x14fc29e867f0d2e 0x3263f48a4d0376 0x15044a08b45137d) (w 0x172c54640e98a7a 0x1e7c5038751129e 0x6ee2fd846b02c2 0x303219acc0f0191)) (q (w 0x14c606489350a4a 0x2504303842501d1 0x6ec44b40e9892a 0x1fa417680e90ada) (w 0x14c419a892909be 0x3044064852911da 0x185c06440e9981a 0x125a064c51101d2))) (q (q (w 0xd4a074c3d508d6 0x2732176c4ad145e 0x8ca19ac5490a8e 0x2a32288c5fb1416) (w 0x14443cf85cb0ea2 0xcbc2b685fb0466 0x14c639d83fc8a23 0x109a026c04d0689)) (q (w 0x6fa064c7e90192 0x15dc32c41bf88d6 0xfd4352442788de 0x127422088c88a77) (w 0x1874119453d8936 0x168c0e4859c8a7f 0x151e22586a08a83 0x19b2350c31706a5)))) (q (q (q (w 0x171c26347e98d0a 0x233e2b68233112f 0x2ca476c0d90d49 0x1f02059c69f0d86) (w 0x7c426346c3831a 0xf5424b41ed83da 0x23fe023841e8f83 0xd1a487c0d90339)) (q (w 0xd8c04e83bb0116 0xd8e310863a868f 0x18860a681551045 0x247615b86910601) (w 0x1f543f781d70fe1 0x24d604580529253 0xcac19786db0949 0x24e606a8416894b))) (q (q (w 0x1834253857f1831 0x25062ed84b8927b 0x70216ac0c905a9 0x32404741c18192) (w 0x261e0648986811f 0x1a9a358c0c90d61 0x32415f46a78192 0x134606484d0857f)) (q (w 0x2a1a505c0c914c9 0x3245344a2f8192 0x39606480e4949b 0x40a531c0c915a1) (w 0x32456e41038192 0x291e0648a4694cb 0x20ea006c0c90019 0x324524483b8192))))))) (q (q (q (q (q (q (w 0x228e06488a29493 0x4a113c0c9044d 0x32400b40138192 0x1b0606486c0802f) (w 0x2c9a534c0c91669 0x3245b44a778192 0x271e06489c6950f 0x29ca2d4c0c90b51)) (q (w 0x3241144a738192 0x205606488148453 0x1f243cc0c910f1 0x3240d7407d8192) (w 0x192e064864a835f 0x29824e1c0c91385 0x3243d64a618192 0x29ae0648a6a8f5b))) (q (q (w 0x286a549c0c915a9 0x9743b840c98192 0x216449e88508ee3 0x24f60b2884d10ca) (w 0x286e3f081510f99 0x190a54dc00d0e81 0xa9a536c85314da 0x4c39642a78d5e)) (q (w 0x2442568c00d002e 0x28256ac6850d06 0x25a453640a181f2 0x3e62a286150efa) (w 0x1a641178adb01c9 0x2b7615982d494db 0xbea593c2ff0602 0x85c11184d105aa)))) (q (q (q (w 0x146c5dc4b27964e 0x5443f94b3582f2 0x2a6a5a2c621100a 0xd6254dc0170026) (w 0x58c126405780ae 0x270c17b4b6982ce 0xe1c2ce4b87930e 0x1fd43158458870f)) (q (w 0x85c52789c31146 0x116615b891d138a 0x2fa248ec2df0381 0xcc420b49c58a16) (w 0x2e5625184b0949f 0x2ce630682df1671 0x79a527c0d9149d 0x151425941e78a4e))) (q (q (w 0x27160bc89c48967 0x12ba5dcc9290fad 0x40c3274be982d6 0x1b7630f86dc981b) (w 0x4745c3c101170d 0xe6c1168082981f 0x261c607811905ee 0x1a4422c4083970e)) (q (w 0xadc54789d68233 0x2a3e0c3826088b3 0x1fd429089c30359 0x88c4c34b8782f2) (w 0x30464e180e4981f 0x196a08ccb470231 0x15d42cf4c138aea 0x25062aa8940982b))))) (q (q (q (q (w 0x1fac3f18b930a36 0xe041a94c198fde 0x307611482fc9837 0x144c1dcc3b909b1) (w 0x30862ca84d4983f 0x308e12087a30cb9 0x7c40e7c1cf054d 0x297652e84ca854f)) (q (w 0x6aa5abcb571071 0x144c3784c25982e 0x29562b68a548de3 0x8cc32c88d51125) (w 0x5d60ba8a3891ab 0xad405d89d50105 0x27562c184d48107 0xa4e0e086650525))) (q (q (w 0x28e610d818f0355 0x42a613c04511b1 0x2a0a614c3ab0656 0x146c25d4a838ada) (w 0x54c17b4c2b8aaa 0x289e5138338985b 0x30be289858d0cf9 0x2d02618c6a51745)) (q (w 0x291242bc8570aca 0x8640d24a458c0a 0x15141764b418322 0x2b9460a4c3387aa) (w 0x30d60e2859e982b 0x70261bc7430869 0x92c128823d02e6 0x2e6261dc2bf1873)))) (q (q (q (w 0x174c30c4c3d8266 0x131a61fc68b12aa 0xba2263c5710316 0x277c60f42e98a96) (w 0x310e16d80ea9883 0x11b461e4c459036 0x163e2c78670987b 0x3012532cad914c9)) (q (w 0x11b46224ad98c0e 0x3244ea4c0588c6 0x176c3158c458382 0x11dc199844e988f) (w 0xcc46034c498bfa 0x31362ea84bc9897 0x2fa2627c5c10871 0xd945604be98e8e))) (q (q (w 0x31460b5843486cb 0x23020f9c1f3032d 0x13344a748c1852a 0xc545e944cd87aa) (w 0x171c1d84bd38b3a 0xec6288832f129e 0x314e0a283db093d 0x69262ac51f0c31)) (q (w 0x307a62bc16302ca 0x7c1ab4c1f8c12 0x1a44235891298b3 0x316e31a88b5135e) (w 0x154a36ac6d50d75 0x1d8c2ce45958b2a 0xd1e039834698bb 0xec62fe856d0761)))))) (q (q (q (q (q (w 0x1da62ce87690939 0x5441808c0f05f5 0x317e0fa88a2981f 0x22f2423c84705a9) (w 0xef63138669077a 0x1ffa45ec279004d 0x2a323ffc68b056e 0x1cc41b4a8d8c02)) (q (w 0x318615d8184906f 0x193417c855d130d 0x31960c0888498c7 0x319e49084f51285) (w 0xc7c53083dd0b6d 0x12ec25c86290452 0x27944e181aa863f 0x2cc42ed831e87bb))) (q (q (w 0x242218fc5551546 0x13524f2c91109e6 0x3240d244d58b1a 0x1fd40bc81751386) (w 0x25ec4674175894e 0xc7c3f147f593d2 0xc7e3e887dd0fd6 0x3072467cc2109b1)) (q (w 0x4c38a4a61930e 0x246260ec017001a 0x8a2610c91f09d2 0x32426a4b319662) (w 0x16da26ac60d0382 0x15ac5af455b8ab6 0x31ae2ae81c098d3 0x174c2ea80371545)))) (q (q (q (w 0xde28b86870aaa 0x196209dc13b1009 0xb7448e4c6d92f6 0x24762b58c6c85bb) (w 0x10d2636c5911485 0x1e645774a7f94fe 0xef463645398a72 0xfee24383fa8f33)) (q (w 0x299a58cc4f51631 0x17cc5b04a678d0a 0x72e2f481ca98db 0x2aaa5d7c3f3175d) (w 0x17a45d24aab8c02 0x25d62fd8974974b 0x12ca213c5fb084d 0xafc14944b38bda))) (q (q (w 0xce62f683388527 0x131a527c605149d 0x2da461d44c78c06 0x31be2388a1c9877) (w 0x2d9a61ccb471871 0x18043b54b678bfa 0x1b0e30286c28ed7 0x129219bc307066d)) (q (w 0x14cc174430b8616 0xcd6299833485d3 0x1fd20bac50b02e9 0x180422744a58bf6) (w 0x14462758510889f 0x30a21d8c4eb0761 0x138453f47f5878e 0x2c1627a8b0494ff))))) (q (q (q (q (w 0x2e8207cc5eb01f1 0x17f45de4aef95de 0xd7451c85649743 0x7041ca832706be) (w 0x7740c18b47047a 0x101c25b8831000e 0x92c2ef86510bca 0xb0c05f825108be)) (q (w 0xb0e2728aaa8307 0xc2a08cc2b70231 0x544536430b8a6e 0x20e0a6808286bb) (w 0x3e21afc0cd1879 0x13c449540f989e6 0x18ac63544b78a02 0x30aa29bc64f0ca6))) (q (q (w 0x29ec4de483182f2 0x5040a387ca937b 0xac615881bc9473 0x163e24882df0b1d) (w 0x19f2536c4631671 0x29ee25385070b16 0x30e241bc3e9106d 0x13ec4374aab8206)) (q (w 0x2ce427c88749673 0x138c44944fb89f6 0x138c3f248759122 0x27b40e04b398fc6) (w 0x138c47449ed8206 0x13bc48c4bbd89f2 0x2ada5decbbd11ce 0x5940b488650afe)))) (q (q (q (w 0x213c60b8a92956f 0x3082427c1b90b06 0x13a447443d187a2 0x10fc1fe4a9391de) (w 0x3086215888e982f 0x2962614c68b0c31 0x160c2da4a5988be 0xbf410e88a2987b)) (q (w 0x189c3bc8978843b 0x2bd42e480948ef3 0xea421740958742 0x129c2848a028743) (w 0x157c19184be8753 0x7340e285a4885f 0xbec62f8300839b 0x12040ee81848a13))) (q (q (w 0x11445964979834a 0x7d60fa81c095eb 0x258c4bd856b0df1 0x1274194873307de) (w 0x1bc2596c46b022e 0x188c21d4c5f8d16 0x1c4a21dc47307e6 0x10543c783f31632)) (q (w 0x258c23583ab0f1f 0x38e05b80e29633 0x99c44d8c5f1465 0x9c44334c6b84ea) (w 0x1fb2433cc6b04ce 0x31ae43387d504d2 0x1f54638c2630fad 0x9943e94c7390ce)))))))))) (q (q (q (q (w 0x31ac3ea8c7318be 0x5c186486790ce 0xc94191837b0026 0x31ae18a85e086f7) (w 0xd6c1ac83171895 0x1bf637e831c9897 0x239a1bfc37f06ad 0x13de51488ef09ee)) (q (w 0x124a4fbc5fd13ed 0x2a6a249c36906da 0x2212514c45108b6 0xf6402b4a9b84da) (w 0x31ce1f9841480af 0xdba059c7270165 0x1b8c3b0436f87ea 0x18ac2ae8a608dc7))) (q (q (w 0x2b323b0c64f0ca6 0x99c3f64a618486 0x117c0a68760959b 0x31d606b84128ec3) (w 0x1a8263bc1890ed5 0x172c1bc46a1879a 0x9d43ea437987e2 0x31ee13a8bb898f3)) (q (w 0x1fc2200c4010971 0x9d43eb4c7d84ea 0x32060b9824898ff 0x26e463189870bbe) (w 0x21fa641c2b7045e 0x1844784c8584d6 0x9c443f4c878f8a 0xb82644c7ed10ff)))) (w 0x9a170c1b1036a 0x34c3e64c8b84ca 0x26d44af4c8d81ae 0x136b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,9187550532977523703905),(19,1376296),(20,7674638256168252850309),(21,6936791013416493957144),(24,125355601207437),(26,77380587534779238151790760),(27,76473745681695617137934504),(31,129659876868988179732037639),(38,1035941177416278159),(43,99136086640974748803276807),(47,109960826789897),(59,76473745654672370307825840),(61,126035128835749417312296977),(62,77380661294719090073788573),(65,58337349278957948676317332),(66,1067447680156934276),(71,4422080338314117699579800034803847),(74,63477777053699592938987387461638414368),(80,1072080858845255452864521863187),(81,8560081976655388745861),(83,11990861078954968186946),(84,1044961022799282309),(85,309521886338974382107604516944),(89,1033125766064871882756),(90,103366241001619),(93,846776247090651269),(99,1787965337627713540),(100,1040433780048076967),(103,10367642193655572971582),(104,3813588059840100953665745196412329075820142596),(109,9150553421901131186296),(112,14362591383),(113,8117414157133750182035),(114,77379554359460933129224351),(115,1148557009912316094),(116,106390158108042179981795401),(117,9408965514402811355326),(118,1062183989246545999232332513305),(119,99136086640974748669124625),(121,124825649627337670324174870),(124,448179029088864419654016999516),(129,1139514621721690274),(130,115461875466333),(132,65893578449967793822720146),(133,15200585535083281694728),(135,314474553079768619037713752093),(138,314473646569853338256736239648),(139,29319919505397767626555414),(140,9335065917328211648672),(150,63145550647122476797166260155119534116),(157,8264843959344669401113),(173,314468809833471633322033012780),(174,12987070831176628568093),(175,9076883578782177681577),(176,14093884498193632993367),(184,10773132750418941878276),(186,76473081517817778801025186),(192,9335174030108285902912),(193,16980025501),(194,1026919682631049348),(202,9482770505094212337776),(203,126455515504774),(206,1842008532686258180),(215,77378373745327714468077713),(221,314474552969101674194794111049),(222,1026924081684324520),(223,12618144956902162350105),(224,102266259734690),(229,14020097521899533074524),(230,13577312602188096577573),(231,269902967459890680502558244892),(232,128452353101016640017170444),(235,1148557006153883672),(236,110513804476480),(237,108313439240333),(243,77380144848953015792959657),(244,108203214755541699463929863),(246,108203214755541699262930991),(249,126455716831366),(250,860289795288826018),(252,8560329680133324923046),(257,131957436235919),(264,4169450589554852831249),(270,5192923322692747408753945948192913),(275,869296994543485073),(276,1085473625552068770),(281,14093884496544566927454),(288,3514711),(323,77380587534779238487335080),(326,3481969),(327,14094442945647475408958),(328,309519165702428384634585186336),(329,77075699505508196780597405),(339,2251617368972795316747496375877660),(344,1139536062601142440),(351,851279847053607069),(352,9445872508950931742893),(353,13208364209366677250121),(362,1148524020670759074),(366,1148522919883980959),(368,139650795937950),(370,292183169190877664491053039648),(371,240188780329896536974230421536),(372,309519165997544756919495245870),(374,2353026940507877404997256078737476),(385,80273342496835),(389,30226798351064124178899015),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(397,1459208065542299652),(398,1459221259950268420),(399,5192923326319524858548848614244376),(403,1026932878649892996),(406,108203214796074095909396553),(410,279807395833728110513388732462),(411,262474119257666047147497807878),(412,14020088513050473963612),(417,963883583378350214),(418,1035941177416278150),(419,315820256148460409418912161107197832716433),(430,72846082535908822301819039),(431,35666890761360860283920409),(433,14020088509751603200059),(434,2576168112700718207387145928687654),(435,15053020595190753755202),(437,923326993851793540),(439,1540295950055694355),(440,932334193106534532),(442,1843368),(443,986377388634980484),(444,881479804352028280888970862628),(445,125908712800453),(447,99135754496000829826842632),(451,111225344864159681416372293),(453,1080989268317249641),(459,1026930679424852100),(464,2251609936497299083896645445173292),(468,127008962584740),(469,15237582624165011775561),(472,38387564200847579160395849),(475,9371909852130196578344),(476,609136625549358436973267959942),(478,9445881522749001294014),(479,1855536379099578448),(488,1080990369707925609),(494,8560158547195238596744),(499,99136086640974748803342353),(502,1080987069898621072),(503,1071984270166769830),(509,1148538315932745878),(510,12987016787981905764384),(512,1062977070778040541),(518,13023964333070359429180),(521,1540282755446259734),(524,1144045712428351662),(531,14093884496543895789647),(535,1139536614974398628),(537,99135754595085519656919108),(538,107598678099293235598630948),(539,12986944727088527310875),(540,309521886338924840862301519904),(541,15495837029652341907482),(542,711622069653315608),(551,272378244514564324466885181462),(556,9445872497404247711892),(576,1044931881915957381),(585,1008928926440464542),(594,124826276857169123925016614),(596,15436906723),(601,107599010140684363212816420),(603,1080990361453142057),(611,13208377720715449483311),(614,279805582297442758076450619465),(615,12618126954048994861126),(616,869298644079460514),(618,631419546256495266526410383522),(619,140204444623077),(621,13208440776058035019846),(635,1080989268317118505),(637,1026930677478531177),(641,1117012568181407864),(644,77380587498735597725696160),(646,1148554810352263394),(648,38387896287281850478157897),(654,140754200355045),(657,292183169190877666690411528214),(663,9150634525732254580777),(664,15827815375333176713248),(667,77380587593326033307549858),(668,314472437570291788827159412772),(669,14647106653327127003140),(670,8276094665860639745236720700375072),(671,14093884498193834369118),(672,13577312605488242360365),(675,12987070831177568067609),(681,1121527164602982497),(684,8892375604550803300525),(685,77380587593332631719747760),(689,8449626711987856973988),(690,1080994217999302828),(691,1135039063399170220),(692,1135037413527748780),(701,107599010140684363347304516),(702,13503584177088541343790),(711,9408965512752537133215),(712,1080995317645164718),(713,1144046262788145326),(714,628948804444721803116825395297),(724,77078356160951919358492834),(738,1540282755446104086),(742,37783285731457754636484630),(743,1544788004811014176),(744,129359564235807841105625138),(752,124809335308436),(760,1080973871396036632),(784,869283249305419806),(792,9076816018191838306482),(793,314474553079800153585719427120),(804,15385147574505182036028),(805,77380587633858430155210914),(815,1720444884026638398),(816,1589840494832894014),(818,1148555905367113890),(822,1153061708313116862),(823,135802303979668),(827,1148557008301686972),(830,9408961004756541432034),(836,1157564209166024768),(847,1751936540138848260),(848,99135754586083817758990406),(849,1022563257273840241868556894227),(850,1787965337157812228),(851,633901471333153050184327233708),(852,14942159953224739758086),(853,3514697),(854,3547417),(855,1751958533056086060),(856,9445602257235269116061),(857,1044961022799618212),(858,3547445),(859,17046683713),(860,14352044320389790793794),(862,1540278906820018201),(863,14499618272979467206722),(864,5132046386947922168615372374401169),(865,13209409045030117236743),(869,3514649),(870,12987016787982039646225),(871,3547423),(872,3350817),(874,2400521),(875,3252517),(876,3350821),(877,14942340130748496445506),(878,126035128804232467466305562),(879,1783483730447679532),(880,1819512527466643500),(881,277332120402588641210264829996),(882,126035018231867610875183154),(886,3350833),(887,257520848017045989605989679112),(888,140754200354985),(889,3547447),(890,564567156582745544208336289949),(891,80273342496875),(892,115465033918161135642271766),(893,3252549),(894,1747451636101980164),(895,74357461301979076927676551),(896,756685010740740136),(899,314470925933311840535187865622),(900,3481929),(901,2924887),(903,127243944051482240049889330),(904,1026900988382969956),(905,14610298737421724516418),(906,900800198816596040),(907,864771401797632064),(908,1134987379439861884),(909,1143994578694602878),(910,1080944183911415920),(911,77380587377131808972079252),(913,17047224446),(915,67),(917,963850593599782998),(918,1035908187637710950),(919,120960709066900),(920,80273342496792),(925,3514721),(926,1008886589873487968),(928,810728206269186100),(930,9445818460804647608401),(931,3449189),(932,3481957),(934,38388006967746293205008422),(936,3449191),(937,3481959),(939,589329584920792349826102902918),(940,14093884491595489370191),(943,657604719426961424),(944,633901773564405267664704102557),(948,279807698323500492044639010848),(949,124825428261900238379884582),(952,1022575349041176426090307510311),(953,36574286151890077655572502),(954,29319661219447290621902879),(955,14020088513050473963580),(956,1153061709319733421),(959,299617157098894249323277975569),(960,1031423831812767891),(963,111225787599526599590420497),(964,8486403092793753395252),(966,14020376745076497219676),(967,32522225018673593348898117115159058527139943071748),(972,633902378470275652120437309614),(973,138553766912117),(981,711654512695975969),(982,5172638443557316751253578446143660),(983,9408970012502665863330),(984,9224480049372071608498),(987,77380661380308926490812592),(988,9445881489758954578080),(992,12987016787982040137801),(999,12986944727638752878617),(1004,8707908164913420738729),(1005,62644331797942882655582522572473442374),(1012,9408911458013143376062),(1018,38387564205347329960124424),(1020,38388006895649661806395414),(1023,76473745681688467896443048),(1034,9408924951217087725728),(1036,12986944727638283100185),(1047,633902075796053850299794063534),(1048,9335137994716478873769),(1049,138003474841748),(1051,72845197011121893276901521),(1053,633901773084789917900367741088),(1054,2542568099300901199494519804879232591740412044),(1055,140204444623079),(1057,13245334269153927553118),(1059,9408979014204631015586),(1061,1139547611097506012),(1063,4888635188481643205678709427503273),(1065,126035128867289459990429732),(1066,99136086640987943144554504),(1067,77078356174462170833584300),(1069,114861087508177387602190381),(1071,14020097521897922011165),(1073,37783433336941040001228877),(1075,16980435124),(1077,9445818463007429746864),(1078,1080994217999302821),(1080,12618036865012607426579),(1082,8486529193585601749044),(1084,77078356138407532808282274),(1085,262460819671553603842240454660),(1087,136350717116441),(1088,77380144848956864486310063),(1092,1080994217999442085),(1093,77380587620358628872519861),(1099,108203399286036679835312166),(1105,77380587498732848208527522),(1112,135802303979684),(1117,940942028867007175288410374204),(1118,11274723353),(1120,869291495843684413),(1122,14093884494344469831742),(1123,9335137994716412084412),(1124,123314603042287727034376258),(1125,1139547611433148648),(1126,9445881521099733065823),(1127,628947897750361596845895303334),(1128,3023129),(1129,1616858794599284840),(1130,519992833521680273716852104938723656581172),(1132,1116972980930379896),(1133,1035941177416278183),(1134,314474553264218049228617269280),(1136,12987079838376621506589),(1142,14647106643978392584196),(1151,74357129229057799958372487),(1159,15089828501747421822980),(1166,15238087035022207795294),(1172,869264005636980760),(1178,59847953106111429574983815),(1180,12618104419007622332435),(1182,734156016010969188),(1184,9335183037310225391812),(1191,12618036868861838114889),(1192,12618036870511105556559),(1193,309521886338924839761984585760),(1194,9335178538107838931125),(1195,1720444885033271327),(1196,1720444882952806462),(1197,3416421),(1198,2353039321721917269672125079879748),(1199,12618009843414641926169),(1200,14130714927699797540944),(1201,3383639),(1202,2810185),(1203,1720444885033295903),(1204,3416445),(1205,3121505),(1206,13023964333070359560284),(1207,309521886338974382107604516896),(1208,37783433323428041827393568),(1209,314474553264218049226603929629),(1210,14093884498193834369086),(1211,21103583736698346516996984514950627336),(1212,71637415128336662732808358),(1213,3383679),(1214,3137917),(1215,2535603292889062664220725840937040),(1216,1148557009912430812),(1217,1157562001754161216),(1218,15237479035876493942854),(1219,869299742987010207),(1220,108203214782563847118823494),(1221,136901277843508),(1222,98964100153396),(1223,105561169920064),(1224,16710696984),(1225,8053653528),(1226,4686036011203080994878),(1227,314473646385435442613838397520),(1228,9150310206077084893214),(1229,1157565308677881920),(1230,1157562001888608320),(1231,2271904730338006202848682145497134),(1232,314470321470415540720478142508),(1233,1148557007965921461),(1234,8117382613242311344152),(1235,1080994217999442092),(1236,3137889),(1237,314473646385412920766806753312),(1238,111225640025578959729721392),(1239,1157494381789249600),(1240,31133566520765789206003734),(1241,107598678058756989319151652),(1242,13023838213036252061721),(1243,8855464086055177527368),(1244,9445818439365111021737),(1245,15237582629113283928146),(1246,9445881522749269713084),(1247,9408965514403885097150),(1248,1720444884831944769),(1249,869296994543542434),(1250,1040457421158785193),(1251,77078356160951919358419106),(1252,3023207),(1253,9445872508951536042172),(1254,262470492037476332793191841836),(1255,114852565098911131373248581),(1256,12617949331),(1257,9445818464106941358256),(1258,74357830281905344559308966),(1259,9445872513898734166197),(1260,9408852893621573304462),(1261,140754468380829),(1262,77078171589914098054824056),(1263,9076843046387410083975),(1264,1080989263015518232),(1265,140204713124072),(1266,8855464099249048592480),(1267,3449209),(1268,3383655),(1269,9150490359409638965264),(1270,77380587498728999716487330),(1271,140204712927420),(1272,2576175540341064627155385100779568),(1273,8560329678483520290951),(1274,8560158544446727987336),(1275,115465033918152339079282710),(1276,8892235973167320187016),(1277,4686036011203080978492),(1278,74960817064825511073480744),(1279,2576175541550174941234547688718396),(1280,15033172033),(1281,1044961022799585444),(1282,15033958496),(1283,3449175),(1284,1044961022799282325),(1285,869298643609600157),(1286,3449161),(1287,9445881516150320775343),(1288,257520848017045989606123896840),(1289,257520848090832965900962103304),(1290,9445881522749001547998),(1291,262470492037476336092465086468),(1292,86867257262103),(1293,869283245211238424),(1294,12987016787982039638033),(1295,103367843513964111937658905),(1296,76171182140357687318487176),(1297,99136086640987943144570948),(1298,14020088509751603462227),(1299,63145550647122476797166260155119796292),(1300,1139532215585505332),(1301,108203214782563847118676038),(1302,279807093712985204193264795680),(1303,77380144655277888233537695),(1304,99517749108884),(1305,12886376473),(1306,2109568691251538281200733216997384),(1307,900799097895395409),(1308,85768417058849),(1309,864776896871931929),(1310,117659019165721),(1311,7121298999746992791697),(1312,12886278169),(1313,9445881522749001547966),(1314,3579082729299630088221),(1315,77378373754332164943773841),(1316,77380661164111952100982929),(1317,1035953272983052388),(1318,9445602263832338882705),(1319,1540278906820042759),(1320,99136086640974748803276808),(1321,10330847735215691055112),(1322,314470925970277395074147401766),(1323,9445881521099398504670),(1324,1153060608667033757),(1325,2576175540341064627155384631164976),(1326,115759001155155279460483110),(1327,1121523316177813670),(1328,16644374581),(1329,1139516821281816738),(1330,633902378211998707190869541023),(1331,9408965512753745240223),(1332,633901773896662832675353378978),(1333,77379554359460933263442077),(1334,9408965504504052310111),(1335,13208332683068834390054),(1336,2353026940507877404993407586697224),(1337,9445602259984048185489),(1338,1139547611433148585),(1339,77078097884006443927306402),(1340,38387453493361538668937248),(1341,1148554809681158351),(1342,1720444885033213983),(1343,287236245327382478658266857508),(1344,15975551421770813849608),(1345,886403456061535570322036416582),(1346,1144046262788145329),(1347,815249400767201437),(1348,981897982156210240),(1349,9187509969790390550692),(1350,108202919607636519910301769),(1351,11437733491713040072726),(1352,9076843046387410321479),(1353,8855473093254163800136),(1354,3088727),(1355,116010624778388),(1356,1153060608667295932),(1357,105565196288025),(1358,16643334168),(1359,2031657),(1360,1843241),(1361,9445872513900143747260),(1362,8855401035659521876039),(1363,5213094309532466471032427897823368),(1364,124807187701924),(1365,9334867748498441519252),(1366,99136086640974748669059080),(1367,124806717800596),(1368,77380661420849018577494191),(1369,9445872513898734166173),(1370,77380144857962415681773744),(1371,1085495069048594558),(1372,886400735498763035596462563366),(1373,62871263855894124295159943),(1374,9298023808193663434908),(1375,9445881521099733713007),(1376,108203214782563847118823462),(1377,108314043498660),(1378,9445872497403912102053),(1379,1080943078694789144),(1380,12886278208),(1381,16643981353),(1382,16643981365),(1383,14020097521898996146236),(1384,1035947774888738918),(1385,9076870068535266418886),(1386,1157565304919687264),(1387,14093884498194169970750),(1388,140204444623017),(1389,9445818439364506919072),(1390,9408708777335999340706),(1391,1711436585663029340),(1392,14020088509750529450013),(1393,9408965508355497582782),(1394,14093884496544902029359),(1395,14093884494344268161071),(1396,1148557009039663292),(1397,9445881514501254660255),(1398,9408979023553701462238),(1399,3969690555134157295794631275832246199942234148),(1400,1139542110049312935),(1401,9445872513899807908013),(1402,1139547059999326328),(1403,108203214755541699464142895),(1404,3088741),(1405,886400735277397600364078424137),(1406,77380661380308928101482672),(1407,107598678076773038438522948),(1408,107598678058756989990314020),(1409,1026940575633997924),(1410,309519165702428384634584989728),(1411,99135754568059523376398344),(1412,108312969494662),(1413,62871263855893024783581320),(1414,2454463750954141672455091758825489),(1415,933445177517486532621052477519),(1416,12618036865013211799574),(1417,9297974246605583335548),(1418,990910128676315293),(1419,14093884494345342009403),(1420,37728980719132320828001134080784482580002718793732),(1421,2454463750953809599533817541165073),(1422,74357498236005668642668679),(1423,981902380337037398),(1424,257520848090832965900827885576),(1425,1108007568553853078),(1426,1144031963700273247),(1427,77380661164108104280064160),(1428,126035128849273411609174061),(1429,99135754586070623149162501),(1430,4706091006520444807941596649881622),(1431,484618917385847745090257904261781719908374),(1432,633901773564567400001813487778),(1433,9408884439712303276198),(1434,8892362075606959333524),(1435,314474553190431072933779046432),(1436,1035953266741813272),(1437,2941239),(1438,122408425186410819356295234),(1439,119688342092277903713206338),(1440,8560329677933764706449),(1441,111225787599528250737033264),(1442,869283245211238428),(1443,12617949347),(1444,138000857333908),(1445,9408911461862038323398),(1446,140204712665245),(1447,99515802632220),(1448,869294244891959444),(1449,314474553190480614179082043472),(1450,77378632022259989718745104),(1451,99516741582876),(1452,14020088509751603462235),(1453,633902378359595187678180262094),(1454,16644751479),(1455,314473646569911886701293961248),(1456,14093884498194169970782),(1457,77380661420849022000152751),(1458,1153061709319905485),(1459,1720563082667417631),(1460,12148039828),(1461,68916557090809215412502669),(1462,963857187447447575),(1463,4686036011203080937503),(1464,16710811672),(1465,107599010100150317097787465),(1466,1067478469435760772),(1467,108203214755541699263078479),(1468,2535588436701712375976671587041316),(1469,14462814868921438027822),(1470,1080973868241920017),(1471,1896081971496157267),(1472,1148557009912447198),(1473,309521886338974382107604000793),(1474,1720444885033271361),(1475,69218419633349396719222920),(1476,12986944728737324990481),(1477,12986944728737324933137),(1478,2576175539736601708340871393149008),(1479,633902378359608698477062373582),(1480,13872496543863466156105),(1481,9445872513900143747292),(1482,107598678058758090038738980),(1483,13577312602188096593959),(1484,292183169190877664491052728342),(1485,107603142224867673034735684),(1486,119860593524760),(1487,299617157098894243277373513760),(1488,4605276765716465124106420426129301742576713772),(1489,119687567288493311217205314),(1490,13872514559911377379401),(1491,111225344855152483302244369),(1492,1080990362527146057),(1493,14093884491596093440062),(1494,279807698175895011507852148768),(1495,12618104421206980812825),(1496,12986944728737324982289),(1497,2576128491667288936085707345477676),(1498,304568916554973918433837842454),(1499,20771581045703950444968154482511970326),(1500,567521727064997912),(1501,9335178527112722612397),(1502,1035953272043544681),(1503,945899833727092300320657358910),(1504,12987016787982039588881),(1505,74357129229057803783684231),(1506,1585320401457225760),(1507,140754200436967),(1508,12986944724889504325663),(1509,309521886338924840860489351197),(1510,1153058410315260133),(1511,8053768216),(1512,1121526065091354820),(1513,7464543298107294035887320063410245),(1514,14093884498192559169598),(1515,1139547611433148645),(1516,11274821657),(1517,66498041337256560517398676),(1518,4543774787472993519448473048547464),(1519,881448370804924729788667109449),(1520,136900472651816),(1521,9298059812248247607377),(1522,77380144848956864553558185),(1523,140204444549313),(1524,127245530462460982172885090),(1525,9335178524913699397813),(1526,1135039063399170237),(1527,5152328797761643523430703074508974),(1528,279805884528888644087987830792),(1529,12987079838376688615455),(1530,38387564200851427920691238),(1531,14093884489945752133694),(1532,633901773896658352167013810348),(1533,1153061705090981983),(1534,111225344864159682557190192),(1535,136905774579814),(1536,1008926177124515936),(1537,1148554810687889640),(1538,5172633494213572173168382269120564),(1539,262470492037476332790507159556),(1540,14093884482799195054142),(1541,1139532215585701912),(1542,77380587633858429484122274),(1543,77379554359467529997664415),(1544,633893309312749000191349375135),(1545,115457101795695841719599151),(1546,7748791630851748451635522859499567),(1547,12987503185538090344480),(1548,633891798266078358761368223768),(1549,99135754550044025355288644),(1550,981897982156275784),(1551,616563963369094323334083297414),(1552,136901278040116),(1553,12655038458795557371966),(1554,574468863360725217921069293734),(1555,9150337241971252297848),(1556,1139547611433074881),(1557,9335137994716478775460),(1558,7121298999746992775313),(1559,9408961000907847622825),(1560,2150175607069896720337864199553028),(1561,20771540473459218784380794667799199812),(1562,111225344864161882049978405),(1563,124523639573898044044517412),(1564,846776247426293908),(1565,815247201408360596),(1566,77380144830941916288123055),(1567,9335174025162362724533),(1568,41377211416042006888446679762555158665),(1569,9408965514402811355295),(1570,4990069519723467428909853051265186),(1571,5132071149981424160061994871103650),(1572,314470019275912684101796749334),(1573,29961965646353279914391515904291907012083186728964),(1574,1112516666678870180),(1575,309520979644560129890420490272),(1576,107600485893726007131431013),(1577,12987016787981905371153),(1578,1153058410315161769),(1579,127555161366691),(1580,99135754459968184181366789),(1581,77682819079699906169593920),(1582,15200626083974951534672),(1583,1139547610426122409),(1584,76472970675221550867980420),(1585,5192923331761461956805540697096351),(1586,9335174030108284944436),(1587,9150666049822886010953),(1588,591773726674721567951861547040),(1589,124809334915141),(1590,14093884498194371297374),(1591,12987079847173117173777),(1592,12885336088),(1593,12618104422856517148694),(1594,1540282755446259743),(1595,124825428261900238379884585),(1596,12080586804),(1597,567521730890301492),(1598,17046683769),(1599,12885893184),(1600,846776247694762153),(1601,633901773564405263816883191967),(1602,136350717116481),(1603,9150485859658302169097),(1604,16644374648),(1605,1376309),(1606,10603913239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6942408c610c99 0x117c559497992f2 0x318613387f09567 0x10062aa84011095) (w 0x2142425c22d0f91 0x1932286c1690a1a 0x20f40ac485190da 0x318c534855d0b56)) (q (w 0x9442ef80310c9a 0x8a420182f90496 0x1ffc15880350c32 0xadc5a389db1076) (w 0xac62ea84008063 0x1ffe28b85ab97ae 0x2142018c1810062 0x100c12582510bbe))) (q (q (w 0x60615b803508b6 0x7fc1ce839117b9 0x15940d082f905ae 0x320412489c30382) (w 0x194c28485df0c56 0x222c30c8b4712aa 0x177c5fc439d856e 0x100c555824b0362)) (q (w 0xadc4ed839d08b6 0x11f623e8a56873b 0xde241dc18914dd 0xc6425843798b7e) (w 0x14da0b6c4fd02da 0x2204531453794c6 0xb0c3ee483d845e 0xadc12448518fca)))) (q (q (q (w 0x1f52436c16302ce 0x172c546488184d2 0x21ca534c56b129e 0x2940834bdd84e6) (w 0x24a2083c12b0252 0x2fe632a863504d2 0xcb4631c3f3180d 0x2fe2196cb1110e2)) (q (w 0x2ea45494bf984ea 0x5e42ef82489527 0x14a647c2b713ae 0x42408f408d811a) (w 0x23bc27688e88213 0x13ac45644b7896e 0x3142276c8b3114a 0xb044f64c9192b6))) (q (q (w 0x29d42e989789927 0x113a4bcc525045e 0x298a64ac56b08c6 0xaf43b04c97843e) (w 0x202409e87e48ec3 0x326e13980269933 0x126c3e781310f95 0xf34224849e993b)) (q (w 0x2562fb8094993f 0x1e9a110c2210381 0x1e9a366c7eb0d9a 0x1042650c7cb027e) (w 0xec2183c3070612 0x20d2184c5110b92 0x2dac09043b1968e 0xc6442a45118dea))))) (q (q (q (q (w 0xdbc487405d80ba 0x112424b490f860e 0xccc4c44b4787a6 0x25424e4b6b8ade) (w 0x1cec3bd897b12c6 0xf419b40958f0a 0x253a01ec411082a 0x160c29b4ca392b2)) (q (w 0x126c1e1843f0b6a 0xbfa652c68f093a 0xcac3c74ca7825e 0x2f963478be48f1f) (w 0x328e4b1897b1945 0x249a06ac0d511d9 0x2dea476c5350586 0xb0c53786bf03de))) (q (q (w 0x8418e41ef91da 0x24e218ec35906a6 0x19c35d800507ea 0x1b0c1a983590042) (w 0x104a002c727065e 0x327c5d1849d069e 0x18d41348c7a80cf 0x320a1a7c26f0caa)) (q (w 0x2dfc3cf43538d1e 0x35c2fb8b67082a 0x1dec3d18bbe8d77 0xb1c35d89630482) (w 0x1a3c1a989b90f9a 0x24e615b87d10bee 0xb1c5d589590079 0xf540a7822d05ee)))) (q (q (q (w 0x12745e288e10d9a 0x1e1404a897b0e76 0x11ac3f385f70ef6 0x29543f2403d8fd6) (w 0x1f8c12c825b02ea 0x16f42df85eb082a 0x1aec3e6803d0c2a 0xadc23587d10bee)) (q (w 0xf63f582690faa 0x1f743f18073170d 0x1b3430a83d50bd6 0x258c399877b093a) (w 0x1f2c49c87eb007a 0x11ac13487d50306 0x17dc3eb87d10fe2 0xf613a834f1936))) (q (q (w 0x328441b8a630d81 0x4bc34785270ec2 0x10fc1df40958fa2 0x7843f28651094a) (w 0x25c0c381930786 0x1ac04581a3013a 0x30405c85df0e62 0x261c55581731902)) (q (w 0x8b43e682f705ae 0x1fac3e58ca10262 0x1f5415b89390306 0x1f443f8846b04d2) (w 0x4bc1a78c9b0fae 0x2fc041403d807a 0x22e4409889f0107 0xf2045c82d10ca)))))) (q (q (q (q (q (w 0x185201ec26f04ea 0x102c262425b8bd6 0x16ec30a434f8b96 0x12962908a02877f) (w 0x302a262c2691131 0x2f9441e8c1907c6 0x1f7418f85550642 0x130c31a868f1672)) (q (w 0x137c3e884e309d2 0xc7e64d803d09de 0x1f5a1f1c4e90989 0xc7e01e83e3063e) (w 0x224a1f1c8670fc9 0xc7c1f144c584d2 0xe3425c431f84ea 0x9bc18f43918722))) (q (q (w 0x1f5c15b8aa8863f 0x12e63f181791062 0xf42718c9b04de 0x16f618f852184ea) (w 0x1ccc4b1897b16cd 0x8bc23587cd194a 0x1f443eb8bb906a6 0x137c64d86350fca)) (q (w 0x16f418f8243007a 0x258c4bd89f686a7 0x1b0616387330b7b 0xd4e137827506a5) (w 0x5e415b8aa90949 0x13a41e88a931166 0x5d44f044a58986 0x12943f287d10fae)))) (q (q (q (w 0xc7c64d803d04ea 0x1faa18fc35302eb 0x1f721a9c7e509d2 0xc7a252c7eb09fe) (w 0x9a443a431f84de 0x13bc3ee44e9807a 0xfa43d546cd807a 0x2543478be514b2)) (q (w 0x137c26286cd0fae 0x326c2748555007a 0x1b363478a58898b 0x32623b0c8a51002) (w 0x1ea2366c8ad0d9a 0x1a3c5f28a5907d2 0x8c41f483468f57 0xc843d5881d0f6a))) (q (q (w 0x51436684ef0ec2 0x1554262813d0266 0x137c64d840909d2 0x1f921a3c12f007a) (w 0xc7c1a3852104ea 0x25421e87ca868f 0x13e40c187dd0fae 0xf418f88670972)) (q (w 0x9bc13a83471936 0x12920bac175012b 0x219c4f081790752 0x2540ba814706a6) (w 0xf601e8c9b063e 0x256649821b1879 0x5d61ba803d17b9 0x1f3218fc03d0fc1))))) (q (q (q (q (w 0x22041ae89a516ce 0x18543bd896312f6 0x1f4422a85f70c6a 0x2ce43f185eb0fae) (w 0x21421a3c31f02ea 0x10a42f585f711a6 0x1f5c5fc87f10ada 0xd1c1e887e30fd6)) (q (w 0x20d21a3c275063e 0x9bc1a3435d90da 0xea60608730868f 0x132a1e8c05b1655) (w 0x10f64f480f304be 0x17dc23d8c230d75 0x13163488c8e8973 0x1314265c26f0fad))) (q (q (w 0x9a418f84550faa 0x1f9413a834702ea 0x8b451f434784ea 0xc7e13a831e89d3) (w 0xd1a277c78f0825 0x2b144f6452190ce 0xb4425c46bb8206 0x4645f58a1b0c36)) (q (w 0xf431a89a50fae 0x5d4290831f08aa 0xf6451a403d84ea 0x2541ef884e8973) (w 0x1a34160850f1926 0xf6137803c812b 0x25442684f91081 0x10241c584fb10ce)))) (q (q (q (w 0xf418f8455068e 0x31fa01ec31f0852 0x5d42908455098a 0xf6137803d063e) (w 0x256343868f1169 0xc220bac3091165 0x23c4496894318b6 0xb0604a8635135e)) (q (w 0x11ac45681751149 0xb04344868b02eb 0xb0604a8635135e 0xedc43e83091105) (w 0xc7e204887310ee 0x1f521a3c46b0611 0xede01382711916 0x1faa262c6af0dcd))) (q (q (w 0x19cc34387f1068e 0xf43f644fb8fda 0x148413580308a43 0x22d2346c3b70fa6) (w 0xf443f46cd84fa 0x2f6401846e78d1a 0x1a361db868d0dce 0x1f5a373c03d1911)) (q (w 0x6043e9876184d6 0x1a340c08a41076e 0x1a1c642468d876e 0x1e3e01e868d0582) (w 0xf43468c850581 0x9f427d87e08f57 0x1e3c3d58673063e 0xc7e01e868d0582))))))) (q (q (q (q (q (q (w 0x1f9427dc27d0061 0x1a3643b803d125a 0x1a343c7c1811481 0x1a3618f83b70fca) (w 0x1a34160827d0fc9 0xc7e01e831f10ee 0x23c43ee84fb10dd 0xedc3ee878f007a)) (q (w 0x9f43ee44fb863e 0xc7c43784fb0582 0x2c6213ec375007a 0x1cd4399895b01a6) (w 0xb06590849d0632 0xb0218fc26b004d 0x1f5c0c18a3b00ca 0x11ac27b83d510ce))) (q (q (w 0x22ac45788b30bfa 0x267443488a51142 0x1b9c13e86350d16 0x60456442c1863e) (w 0x9f4160831f10ce 0x1a1c01888668583 0x22a40c088668063 0xc7c01882c10d12)) (q (w 0x10ac018c27d0dce 0xc61ba80308303 0x9f631282cd0cb9 0x10e2160c58115a5) (w 0x52424e44f78546 0x1606225829089f7 0x17fc167818b06c9 0x1896154822886cb)))) (q (q (q (w 0x1a2656d8a2f01ca 0x179a346c26918f1 0x194a373c16702d2 0x1fb23c7c55d0576) (w 0x256c57f47ab8856 0x120403a81aa9063 0x18fc2dd864280eb 0x11bc2b9865e8903)) (q (w 0x10ce27584328c7f 0x190e2c5833d1695 0x261a32fc6151325 0x6e411a48378576) (w 0x143c623483d836a 0x5fc55780a890a3 0xacc1548c1090d3 0x12f2436c375181e))) (q (q (w 0x187c17448758a0e 0x21de2258ae10c7a 0x258c07988cd0825 0x55450582fa90fb) (w 0xfcc239894e90ff 0x23360c389b09103 0x2fba469c02f1441 0x30e249cc369071a)) (q (w 0x15a42d849a589a2 0x27de1178c568b63 0x6dc0b2859514bd 0x181c33987988b2b) (w 0xcbc1ea81168f33 0x189c1fb86e69437 0x59400883b88dcf 0xe1460d43b982d2))))) (q (q (q (q (w 0x28fe12f87729443 0x2732373c60f0dcd 0x14645014a55874e 0x2e2252cc16902c6) (w 0xa741d84ac5827e 0x58c3594ac9852a 0x9b43e846b382d2 0x12ec359856695a7)) (q (w 0x59c5a7824c8d67 0x104a0b3c1630022 0x29ec1a14aff8656 0x594008859514be) (w 0x58c0d986b28687 0xd0c0c0459582d2 0x102401e885d18be 0xd0e13a87308303))) (q (q (w 0x1ace00880150016 0x1f42262c4c50429 0xc54380885500ca 0x165425f84df0a3e) (w 0x12042a18545109a 0x1cd439b8969141a 0x218414a844b092e 0x20d41ae8b570762)) (q (w 0x4400580150b2e 0x20e41ea816902c6 0x99c359885d15a6 0xa5417d40658fa2) (w 0x25a43fb8777029a 0x16744bf87650896 0x19b4075856b0c36 0x219440b867f05b6)))) (q (q (q (w 0x1094422846b08da 0x118c569883907aa 0x15142f684f500ca 0x4400580150e22) (w 0x1bb410a416990c2 0x1bb635988d88763 0x44005801502d2 0x7ae0f5859c82d3)) (q (w 0x147c38082710fa1 0x2c00a86b310ba 0x165c0b485950022 0x165613a88d882d3) (w 0x205c42e82db0f31 0x2114236803d0302 0x2c5a0c0c1b70dce 0x9a41ae46e7859a))) (q (q (w 0x1e660b48ad31072 0x1e643fbc42510b9 0x604432846b0e56 0x2c00a859702d2) (w 0x2b4c41c83490022 0xd7441c406580ca 0x60613f827b02d3 0x20d23ccc44116b1)) (q (w 0x2c376481796d2 0x2102426c011002a 0x2134032897f885a 0x2136138870080cb) (w 0x196032842b1091 0x23620c0c18111b1 0x2c03283438686 0x2362032c011002a)))))) (q (q (q (q (q (w 0xd2c256484984fe 0x134c0fe85928697 0x9ec46c44d989b2 0x29ee133873084f7) (w 0x2b4e39884250b29 0x19b417f87af05f5 0xddc2168c1c9633 0x2c86032836b06e2)) (q (w 0x10fc2258b4f080d 0xd0e59083429657 0x1cb458189c50e01 0xddc27584f50a02) (w 0x1941b58371061a 0x9b438b47018686 0x2c865f387311607 0x165c304851309b2))) (q (q (w 0x1941b8830f0626 0x258c4f4832c89b3 0x164399832d8c02 0x2c9c0978a1107fa) (w 0xc641368a890cfe 0x2cac1ea82ed062e 0x128c069832f00ca 0x3002508c5ed0a8a)) (q (w 0x1c445088a898856 0xd0c1818b210a3e 0x2c7c39884d90e5a 0xddc1b5837115a6) (w 0xc3418887010dee 0x2a22181c71900ca 0x1cb4181871b068e 0x2b4c58f834309b2)))) (q (q (q (w 0x1941bb836b06e2 0x19cc2318b8e8607 0x4f438d8a1b0c4e 0x60c6008019068e) (w 0x165c06983030856 0xd0c39884d90e5a 0xdac1b88ad3163e 0x1cc4426806506ee)) (q (w 0xc0c53d87408607 0xd0e2b68a8c8607 0x273226cc3030b29 0x111414d82a5182a) (w 0x136439846f7889a 0x17042e4841689b3 0x6c416c82c48e03 0x1bdc3bb42c58512))) (q (q (w 0x151430e81cb161e 0x1dec4bd877d12d2 0x1a237bc783051a 0xc00081710daa) (w 0xe13688b88003 0x1a6222844d1399 0x1a236ac26d1339 0x19a034c29b054a)) (q (w 0x1cec07a83d10d4a 0x237c49f86cb0d56 0x4f4069832f09ca 0xcb40f7406790e2) (w 0x12c418b8319065b 0x16fc1f980670e96 0x3cc35e8413075a 0x237c49f896313d2))))) (q (q (q (q (w 0xcbc27284a30986 0x2c12033c90701a6 0xe744a686cb8896 0x21942928617128e) (w 0x4f421688f5124a 0x13a21cec42b122e 0x13440e08b2505a6 0x6ac0c3818f1362)) (q (w 0x1843e4822d073a 0x9b407a88b900aa 0x219401c80670d8a 0x34c21688f5124a) (w 0x245c09e8425120e 0x29cc59240678856 0x15ac0fe844f00ea 0x2c144a386950d4e))) (q (q (w 0xadc10b894d0896 0x128c432839d134a 0x241c197892509ca 0x4f421688f5084a) (w 0xc21589170fe2 0x1c6c05c823f0496 0x241c3f880d300ce 0xebc0f74067884a)) (q (w 0x49c1a88545086e 0x2dcc25884af024a 0x1d4c399825701ea 0x113c35686cf12b6) (w 0x1c8439289631362 0x4cc4af846d0e52 0x25342f6826d0116 0x237c03388130306)))) (q (q (q (w 0x130c2158917113e 0xcbc49284e50946 0x1fc4069842d11ea 0x113a033c425120e) (w 0x16d4539856b164a 0x251c3e485250d2a 0x21941e183d507ae 0xcb203ac907065e)) (q (w 0x22c25880b1062e 0x1b0c57d85bf07e6 0x27a435e841312be 0x1c14381895b12c6) (w 0x85c03a80f106b2 0x24fc43288b9134a 0x10ac48b889f11be 0x249427284a30986))) (q (q (w 0x10b447a832f0c02 0x2b4212890701a6 0x19e3f8806704da 0x1d60d5822d0005) (w 0xad4582844b1025 0x22a078c8b9135e 0x22e0a38133027a 0x252c45c80f10329)) (q (w 0x252c37880f184da 0x27ca0cac8f5122e 0x6543f842d380d6 0x10b40bc892502d6) (w 0x1d20cac94b0856 0x274438d806b0326 0x1fc40bb87c9032a 0x30e203ac94b0a26)))))))) (q (q (q (q (q (q (q (w 0x1b520cac24b03f2 0x1ab439f849f0896 0x2b405f80f51026 0x1bc4289819503f3) (w 0xf5c06981f8832b 0x6540d541f980c2 0x1c6c2f1819113be 0x144c4e8824b1872)) (q (w 0xf5c03081f901e2 0x1bc4069808b00ea 0x241c033893117fe 0x10ac21288f5122e) (w 0x5dc0b98925085a 0x1fc444f816b02f2 0x9c444140679296 0x111c24f40758fe2))) (q (q (w 0xb020cac3cd01e3 0x77441741f9867a 0x1d20e9c1b103a6 0x11b450d406780ce) (w 0x11a41e281168583 0x19e6308066865b 0xcf6152854d0901 0x2c6a033c27500cd)) (q (w 0x1fc21a8c5e90896 0x4fc1a8406780ce 0xe76253887486a3 0x318a1d7c22f0349) (w 0xadc5f643cd87ea 0xda41b98460886f 0xcc406c841289d3 0x1af62358b3681b3)))) (q (q (q (w 0x223236acbb516bd 0x25f419c4741884a 0x113a3e4c61d12ae 0x1e2425184e501a6) (w 0x10b43ea88671126 0x290c231856b131a 0x19cc303861301ce 0x2244212888d113a)) (q (w 0x1de416a8a32905f 0x26d440d484d906a 0x124623184910936 0xb0c44c85310ea9) (w 0x12445c0856b0b0a 0x117c51487fb027a 0x224c3c4884d087e 0x10b444787d510ce))) (q (q (w 0x19cc309842b131a 0x224444e8425111a 0x31541db4491905e 0x227433984910c0e) (w 0x14c610081c08923 0x20be1718a330fa9 0x22641a388671125 0x262c248889f17ae)) (q (w 0xd1c449484d913a 0x23344bc48759132 0x175406984011122 0x226453a85250faa) (w 0x262c4338893068e 0x1a2c248889f08d6 0x100644e882f110a 0x2134433803710e9))))) (q (q (q (q (w 0x124444f84010062 0x1d0444e898b0692 0x10061f2855a806f 0x14c201bc0371841) (w 0xa242db85b503be 0x1d1c1a5898883bf 0x128c3c5879113d2 0x13ac37888928697)) (q (w 0x14c634a86f08923 0x1f540df813d0b9d 0x182c446846b0f12 0xd2422585310c32) (w 0x149401b842b111e 0x1e2463a45318d2a 0x182c3cf888d140e 0xdc378861912ce))) (q (q (w 0x1fec358881b08e2 0x1a54292822f0a62 0x10ac4478349106a 0x28e11680a28a63) (w 0x12ec25e839511a5 0x11ac3a0455b82f6 0x182e44d842b111e 0x2c2409082f10359)) (q (w 0x1c0048033005e 0x15ac4dd8c5c8067 0x1784203801b07e2 0x224c212888d0a26) (w 0x20be01b861d132e 0x2c2401982f50359 0x144c05e882f005e 0x112c44987fb0de2)))) (q (q (q (w 0x15140558997087e 0xdc30e84f50bda 0x223c298889907aa 0x2600380090856) (w 0x224c4d581450fa9 0x156c05184a70f66 0x24448851f02f6 0xf5401b861d0c6a)) (q (w 0x10ac44785311132 0xbe1a387408013 0x25ec19c88d51121 0x3a439a873312d2) (w 0xce2fe80370c3a 0xc6402d84f506b5 0x283446a80d11122 0x1cdc4b1897b0756))) (q (q (w 0x187444a88870e66 0x110422385fd07aa 0x307a051c0370066 0x3245a08327096a) (w 0xae41558a0b00fe 0x3fc07184070236 0xb4c18183f9016e 0x4cc3d9881b045a)) (q (w 0x28c24e8b8b025e 0xcc21f844b0ff6 0x224c212888d0faa 0xdc1a48835005e) (w 0x15144cb402f87aa 0x144c28f88931122 0x182c004802f09be 0x22641ea80370c3a)))))) (q (q (q (q (q (w 0x226c215888f0a62 0x284c0a282148013 0x68c36b80550dd6 0x5ac0e28171040e) (w 0x169457b81870632 0x1d5426482ed095e 0x1804251876d0e96 0x1f543c4889301da)) (q (w 0x1514212888d0de2 0xd2417183d50922 0x17b40cc842b111e 0x181c33f8c551122) (w 0x2b6444c402f806e 0xa542c0402f805e 0xbfc17c87fb025e 0x206c4e182db00fa))) (q (q (w 0x301423688990c5e 0x20d4212888d15b2 0x19fc62a8891006e 0x223c01784630c0e) (w 0x226c004889f0856 0x125a004c98d076e 0x87c505402f881a 0x1ac40a68033945e)) (q (w 0x87c5318b30806f 0x2de30881f88147 0x16602d80590d49 0x2a6a05ec68314ad) (w 0x1a3c05140098012 0x183c42383bc8147 0x4cc24e40d18cf2 0x183c57640e388e2)))) (q (q (q (w 0x2da076c5850916 0x19d45b240b78a0a 0x18e41538c6c81ff 0x1dec142896912f6) (w 0x18544ca89fb0efa 0x1f2208dc5f30c3a 0x183c53b41c588f6 0xa9e347853683f3)) (q (w 0x253c155c53b0e25 0x1d9215cc46b0aee 0x18b45ad42d39062 0xc96192872e8607) (w 0x19ac32582011429 0xfe633a835b8c4e 0x13da206c0590e25 0x124630e844b0bde))) (q (q (w 0x12d64ad89691175 0x167a100c2010b25 0xb4e2b684e105a6 0x7d614481d503e9) (w 0x7ba144c29b1399 0x5045e541ef8986 0xda41d985b08993 0x2a1c10d815f109e)) (q (w 0x1494212801b0bc6 0xae20afc609085a 0x104c18c83f303d2 0x1d445b984b1129e) (w 0x1e743cf895b140e 0x128c2f6846b0bf6 0x7a627281bb065e 0xfcc15c831918b1))))) (q (q (q (q (w 0xb0c2098b730076 0x7a42728a6f129e 0x1e744ad846b065e 0x1e7c3a88a0d140e) (w 0x138c4c9403b8946 0x279c2fe85ed0cbe 0x23b401d41e98f3e 0x1d4439384c303d2)) (q (w 0x13e430a403b8f3e 0xae62f6879883d3 0x93a18dc0210635 0x2a4186424f8172) (w 0x136438e43b3897a 0x5fe1d9817f0963 0x158a1d9c06510b1 0xa0436644e382fa))) (q (q (w 0xea605c83a889ef 0x41a0e7c285039d 0x41e41e823503ee 0x7de2ed862f09a9) (w 0x20e211ac6b305a9 0x2d8226ac7d104fe 0x24f2298cbd503e2 0x14341d9406580ca)) (q (w 0x14de55b83b28a1b 0xeca29dca590765 0x18141b7455b93ee 0x58e0b186ba86df) (w 0x9f22b1c0c110d1 0x17fc373427d8bfe 0x16c63008b6a8b27 0x96a1a7c5c3069d)))) (q (q (q (w 0x174c428425b89e6 0xd0e27583428b87 0x73a0efc1f503bd 0x14d437141cf8a66) (w 0x14ce2bb8c4883eb 0x243a02ec4fd00b9 0x1a64344460b8c0a 0x197e1ca89388c97)) (q (w 0x10f2196c32b0659 0x11b464e443d8c06 0xd2e272834a8ceb 0x1bda288c0bf0a21) (w 0xc1c277468989e6 0x163008004860f 0x11f6340862d08f9 0x2af2277c00d0961))) (q (q (w 0x1a5430c46a58362 0x29e235dc5250d67 0xce2366c47105a2 0xe940fa46d78c3a) (w 0x125c4d081f10b32 0x31b20f8c99518da 0x22da0fac3a50746 0x29409443a384da)) (q (w 0x27d406440a58256 0xd1c47940c98356 0x1a0c57e4129925e 0x16e42358414874b) (w 0x5ac5bc45998b7e 0x1514125824d052a 0xd9c46480f08b73 0x3c629e846908ca))))))) (q (q (q (q (q (q (w 0x126c4fd810d0235 0x1cec4f384410876 0x14c2086c46b0f0a 0x53c17f411b88d6) (w 0x1641bf83588877 0x15f43ad875d0d7e 0x14c618a84b286ff 0x14f62a282b91191)) (q (w 0x222bec32b160d 0x882004c7d50c26 0xa7c2c042218456 0x1724324422b8282) (w 0x19262f68c328b03 0x19c2371c0cd0581 0x18f22c8c5910cca 0x18742f481cb039e))) (q (q (w 0x18f62258818839f 0xf1424e46e787aa 0x2e4454a8b108dd7 0xe0c31c46f78bea) (w 0x104a1c1c447092e 0x28fc3b5471d819a 0x95420786e48e83 0x2160f0808484ab)) (q (w 0x304a0cbc045032d 0x226a0f0c9cd02b6 0xc0a004c0090d1a 0x724262430386e6) (w 0x1320e4c59d0b46 0x2a9c268404d8776 0xbec31282fe86e7 0x6f411443bb8d2a)))) (q (q (q (w 0x28e11782b70146 0x2201ac9cb0069 0x134400441bd902a 0x103e15b80088453) (w 0x2c4a262c385139d 0x218426889a513a2 0x1a3613a87ee8c4b 0x644312474b807a)) (q (w 0x2e458946258326 0x8e0118a168eb7 0x141625385050ab1 0x15664ad8963060d) (w 0x1d765548a0904a1 0xadc38f84030a11 0x101c21683268e3f 0x25643ac815a8edb))) (q (q (w 0x1e2624589dc8eb3 0x8ca3ccc5f70c29 0xcc35847b39506 0x200405f8bda8067) (w 0x45407b843f0896 0x23cc099861d0ff2 0x109438f88e5164a 0x23d42ff82c70856)) (q (w 0x261c40f80cb102a 0x1f7434a8adb0776 0x1c7e138886e8777 0x1f2615b80a30601) (w 0xeee4bf842d0775 0xeec3eac42d11dd 0x121c18143bb8012 0x1fee13387ea8607))))) (q (q (q (q (w 0x17bc40ac61d13fd 0xeee13383ba9033 0x264240dc42511c5 0x99c4c843bb8776) (w 0x2e642e48114903f 0x149461f482f88d6 0xb1c417843f006a 0x1a5415b80a305f2)) (q (w 0x19bc35d871e9063 0x21ba41ac2b5017e 0x10e413882951372 0x2e6408a85bf058e) (w 0x187441a88010896 0x4bc069883111e6 0x2f1c47486011082 0x10ac472846b0d2a))) (q (q (w 0x2b6438f48319322 0x10b4418899111ea 0xeee40f80090776 0xeec38fc42d1035) (w 0x9d43f543bb8faa 0xeec40dc9430fab 0x268c4448250903f 0x15a215bc2b715d2)) (q (w 0x1d2c48248318732 0x72c1c181f08e97 0x4344b4897b0e76 0xa6c3be877b0f0a) (w 0x17cc4fd8615054a 0x436225861d0bd2 0x72e4ca88c113f5 0x23e20f8c21f05f1)))) (q (q (q (w 0x2f4c42a4835807a 0x6c2b583d50a02 0xfaa41ec507094e 0xa3441e43b5876a) (w 0xfae3cf87a1141a 0x104a41ec42b1229 0x64459945cf8b9e 0x213633f86f0908f)) (q (w 0x25ba1c9c3930769 0x4121dac61f08ca 0x25840b04105862a 0x15f62be8c4a909f) (w 0x112c3e6814d0f95 0x4bc24e849f08da 0x256c4b4812c90a3 0x2f1a096c5450bda))) (q (q (w 0x281c20948598d2a 0x160c0af48698f3e 0x2fc61d81b102bf 0x93e11f824e90df) (w 0x1fc243ac46518e5 0x212c0d6488584e2 0x692425c05500c2 0x2694443c191042e)) (q (w 0x144c2028c610012 0x19c43288851106 0x25a451347238e46 0x220e2a285ed12b6) (w 0x1d2444c5a70975 0x2fc5a8488d8de2 0x942448c009111f 0xff414a873f1502)))))) (q (q (q (q (q (w 0x204c22588938522 0x99c004808b111e 0x26bc34a884b128e 0x34c03a86b71172) (w 0x10ac30b89170fe2 0x24944468425120e 0x10b447a8723073a 0x30ba03ac61300ce)) (q (w 0x22e05f8c3b155e 0xe741918bed0eb9 0x1c021cec4a70976 0x224c4418339069a) (w 0x258c1ce88ab09ea 0xff439a873312d2 0x34c04587fd0896 0x2f9c45b883f1166))) (q (q (w 0x278c13682670012 0x2f9c309898f0a26 0x28ea35bc51304da 0x144c5f386b70116) (w 0x76235bc2670012 0xc5432441d984da 0x211c25085e10652 0x1ff405f8c3b185e)) (q (w 0x278c45b843f0896 0x144c5f388b309ea 0x29b414945e1907e 0x28ec39a881d092e) (w 0x178458288530266 0x76445283d509ea 0x5cc45581f70a8a 0x22dc35b816b02f2)))) (q (q (q (w 0x278c0048be71166 0x184c133826d107e 0x76628984c30a1a 0x211c2c782191849) (w 0x5cc61d81f70322 0x1434304808b017e 0x1d8a0fbc5130986 0x1d2286c7650ab2)) (q (w 0x5e41ce455983b2 0x92c2f18c2e873b 0xba2f0c0bf1876 0x31c2017c4410c3e) (w 0x28e40ae46b7909a 0xafc2f0415d8f96 0x27143f1822b0f96 0x31aa391c5970766))) (q (q (w 0xca42408649087e 0x2fc2f08847052a 0x8ac27a87cb150e 0x1f8c2f184a10a8a) (w 0x165c1d985530cfa 0x150c3ec45e18a26 0x112c11584810fc6 0x30ec61c87cb052a)) (q (w 0x17842c68723080a 0x1e1c3d345e18a26 0x1f340bc81f70fc6 0x1cec0ae8bc90116) (w 0x17843c98795051a 0x1f741ea86b70012 0x10b442687d70812 0x125434e86f08117))))) (q (q (q (q (w 0x2a3a0aec6350b2e 0xc2c52f815b04aa 0x741aa83290656 0x217c06c836f0166) (w 0x25a45038a0d048a 0x1e743cf86f30d6a 0xc540b586590f4a 0x154c5e884bb0ad6)) (q (w 0x15142a587e3094e 0x181439385430a9a 0xbc11c861d0fce 0x762f783d508d6) (w 0x5bc03c820d03a1 0x1274368819d0296 0x3641b7836702b6 0x111c4b183ab0e76))) (q (q (w 0x1e2c3c987950896 0x206431d80ab05a2 0x1814393802f003a 0xf5430e846b0fce) (w 0x81c2d0401d8bde 0x5343b182f7005f 0x56c3e683ab0ae6 0x1f9c39382c705a2)) (q (w 0xbdc100855280f3 0x168427a82070fc6 0x165c1cf85730b3a 0x982059c3d500ea) (w 0x8240f2814b01ae 0x273436885750b42 0x214424e80b306ce 0x1e8c379828d0e76)))) (q (q (q (w 0x1e45ea87a50f42 0x1c9c0558441088e 0x187423587e70c0a 0x1f2c17183d500ea) (w 0x154c48e873280f3 0x151431b87e3092e 0xa8414c82a300f2 0x8e42f7801d052a)) (q (w 0x1d430e846b0c0a 0x264a00ec2e307aa 0x19643d1873b01d2 0x18dc3f185530ad6) (w 0x11ac30286130a8a 0x5e43ae40798c3a 0x178c4ef83dc8167 0x92c0dc81910e62))) (q (q (w 0x1f2c05f8c3b0176 0x1f8c2f680ab0896 0x7400489d10166 0x1e44c883d502ba) (w 0x11ac2898609052a 0x1f3203cc0750c3a 0x112c16887cb0106 0xf542a280ab102a)) (q (w 0x1fac235861d0bda 0x317c34a80750fde 0x10b43ee87d1109a 0x10943ef86050de2) (w 0x57205dc42b0fc2 0x1f8421287df0116 0x2f7c5d040e98856 0x30244ac84a10b76))))))))) (q (q (q (q (q (q (q (q (w 0x256c4bd801b1382 0x1ccc105856b0b36 0x12741738a790e6a 0x28e403a846b0596) (w 0x3a43f781830ce6 0x1f9c39383d509ea 0x1f7428984250fbe 0x10ac3f086f1085a)) (q (w 0x1f2a0a5c0bb0fae 0x18742f684c910de 0x232c03a87ef08d6 0x1f5c0a587eb0cf6) (w 0x1f4430484ab0176 0x144c21287df0de2 0x2fb205dc42b0fc2 0xc8c25d85a70c8e))) (q (q (w 0x154c4e281790166 0x144c05d87e3094e 0x2ee21587e10de2 0x1f7c074808b0039) (w 0x10b43ee8513084a 0x31c200ec42b0fc2 0x1fbc00e87eb0d2a 0x1bc405d800910ce)) (q (w 0x2752045c29d003b 0x30ec12581910bc6 0xa7c3f587cb017e 0x2400e80e9052a) (w 0xb8c28986090116 0xcd42dd84ae8117 0x30244e080bb82d6 0x256c4bd84a11552)))) (q (q (q (w 0x15cc39a87330036 0x29e424e856b0aea 0x13d43e58a39052e 0xb2c23587e307aa) (w 0x1f8405987eb0306 0xa54343886700ea 0x1f7c3ee86730856 0x10b4378801d0fde)) (q (w 0x22c2898727084a 0x1fac03c87ee8117 0x19fc34a8c5f0fc2 0x743eb87df0d2e) (w 0x7604584250de2 0x1f8203cc14f0255 0x4c408a408b8856 0x3a62ff847105a2))) (q (q (w 0x4565248add148d 0xfaa0a5c46b16a5 0x11ac0b08a5b0336 0xf542a9856b0c0a) (w 0x22c00e87d30a02 0x5745f3807482bb 0x30a20aec5070fae 0x1acc3f5416f8c12)) (q (w 0x141c0b787ef02ba 0xeda0aec7d70c12 0x2c64621419b803a 0x118c23687cd05b6) (w 0x283415c857d06de 0x1d8c3b3896912c6 0x8442d283190eca 0x4543d38ac700be))))) (q (q (q (q (w 0xd243e887e70e4e 0x1fac2a283d509fa 0x11b406b830683a3 0x1694563814f0f9a) (w 0x258c506828d00ba 0x1ccc39b873912b6 0x18143f388510e6a 0x1fac2a283d509fa)) (q (w 0x1f2c15a851080bb 0x7420fbc43f0896 0x1d20e8c05d0cfe 0x1740fb81d10296) (w 0x21643f583d50a8a 0xc43f785ed0336 0x743e9815d0fc6 0x2dc404583490fae))) (q (q (w 0x52e345828680bb 0x2642084c1090241 0x92c004405d80ba 0x7418f805c8243) (w 0x176339835a803b 0x20ba0aec0d316d9 0x2e0a0cdc6050596 0x239c4db88010bda)) (q (w 0x7de138887283a3 0x22a2100c01309dd 0x51c0cd420b84da 0x5c100419b81a6) (w 0x8462b98a788403 0x5e4622828b1585 0x129c28280b3138a 0x74215820a8167)))) (q (q (q (w 0xecc04181f68417 0x104c0c88a908107 0x1e7c4398a071876 0x208c23d8a7d04e2) (w 0x18245f380750106 0x20f400e80d310b2 0xad412585e30306 0x20e004820b017e)) (q (w 0x20c0fbc51303ed 0x7dc00e4083803a 0x9165f4879083ef 0x95600488590739) (w 0x30405c81930961 0xa1e1d989a5119e 0xecc44384d11552 0x113422281e08517))) (q (q (w 0x1e4c3bb86d7054a 0x1d0c3a4897b0756 0x7042508283095e 0x18141d98727050e) (w 0x151427a85ed0c3a 0xa1e22289cc83c3 0x18743bb80690dad 0x12bc2508c4080d3)) (q (w 0x1fd403487910e8e 0x64410b80c900aa 0x5cc0f081b903c6 0x13d42a2828b02d6) (w 0x21cc12a89090bda 0x5bc4c1807504e2 0x20140fb861917ce 0x182421688e50106)))))) (q (q (q (q (q (w 0x2434171801d0e4e 0x2410588591222 0x109447b40698812 0x72034c42b00d2) (w 0x322041cbe104e2 0x6e410b85e313be 0x2d44d2824b0962 0x5dc1d982b5017e)) (q (w 0x2164289884d0516 0x4f436540c98c12 0x23e40b580c91006 0x9541458901120a) (w 0x144c4268c5f084a 0x1a400e86090106 0x2b3a041c00910b2 0x1e4c3ac85a5038e))) (q (q (w 0x1d244bd89bb0eca 0x1284257874312b6 0x15ac22384410036 0x151429c884f0156) (w 0x181439383d509ea 0x17b430e806908d6 0x2d7c167899e8037 0x17341968971105e)) (q (w 0x24cc406813d0896 0x1c9c261861d0036 0x11ac06480d30c0a 0x2134145816b0ab2) (w 0x1a400e80830a26 0x6e304800910b2 0x20441ea813d1659 0x2aa0b7c9450c4a)))) (q (q (q (w 0x16fc16782cd05d2 0x2e642e6832d105e 0x201c1ea813d0896 0x5bc30e801b123e) (w 0x156412a80c908d6 0x2164393851318be 0x20c06986050012 0x9a00dc069003a)) (q (w 0x7400d808384e2 0x5be5be87c28037 0x1194220861f0155 0x1a74059815e8157) (w 0x30ec1dc86550362 0x182428986190ab2 0x10240c180bf0036 0xd240348495003a))) (q (q (w 0x60c00440b38012 0x6c21288a682bf 0x5e444485528307 0x2430c8069094e) (w 0x220dcc5130c12 0x2cc0c140bf817e 0x74520801d04da 0x110c29140b38036)) (q (w 0xe74004418388ca 0x8ac47c41e18a26 0x241440188a71202 0x1a740f081d9084a) (w 0x2cc03484950c6a 0x290428986090c32 0x7662cb801b003a 0x30e44e880c10961))))) (q (q (q (q (w 0x2cb40c981910206 0x28ec21288a701a6 0xf542cb88390166 0x7644d788b700d2) (w 0x2430c861304da 0x7452085130c12 0xa940ad41d98036 0x1af40c1882f12e2)) (q (w 0x229c069832d08d6 0x17fc30e844b084a 0x22ac03a88b70bda 0x22cc0dc883f14ea) (w 0x290445787fd03b2 0x6c0598a3b04da 0x1a400e87270c12 0x263c136801c8037))) (q (q (w 0x1d6309801b0776 0x22059c0830039 0x10b40e840c98192 0x11ac30e869d0192) (w 0x18642ac81e10caa 0x7430480b30a26 0x18d42cb801b092a 0x6c38f806900ea)) (q (w 0x2ce330849a80eb 0x1c7c03485590105 0x23ca064c01d0036 0x317c04141b9885a) (w 0x6e4064819b131e 0x1a400e86130e3e 0x52a034c0750036 0x2462f868b0a3a)))) (q (q (q (w 0x263a034c069087e 0x184c03480c984da 0x1d40dc801b003a 0x6e00e82670036) (w 0x76228845b0401 0xca034c3bb1149 0x1bf2019c14d0d2a 0x25f456740758d72)) (q (w 0x56a0cdc53f0297 0x884014415b8a96 0x74615a80088053 0x7662a2854b0639) (w 0x16742d285710429 0x7de270857a83c3 0x1b52105c56d0d99 0x88623580d3027a))) (q (q (w 0x92e1e58469092d 0x95617f8c9705f5 0xa2e2a48c35095d 0xa5e2ba8ae70b45) (w 0x2214cc48f14c9 0x21c4206429d8b72 0x8fe11f8008853f 0xa862ba8ae50b45)) (q (w 0x2215ac68f0f1d 0x924004417382e6 0x93612680088493 0x22154c2a90011) (w 0x94400442b38566 0x30e12180c284a3 0x2205cc0b90011 0x5dc00440c18182))))))) (q (q (q (q (q (q (w 0x8f611e800882ef 0x22157c2af0011 0x5f4004417982f2 0x616121818482fb) (w 0x22123c2470011 0x2b6c00442b9857e 0xb9e5188008857f 0x22081c1030011)) (q (w 0x2abc004430b9552 0xc7e4458008863b 0x221aac7810011 0x1bd4004435b962a) (w 0xe764d1800886df 0x221d5caf10011 0x29cc00443b7938e 0xf2e5aa80088773))) (q (q (w 0x221eec8790011 0x255400443eb93ae 0x110e3378008881b 0x22261c9db0011) (w 0x75c004402b8056 0x1346458800883af 0x2207cc0f90011 0x2cd400444ef970e)) (q (w 0xa4e149800889fb 0x2205ac0b50011 0x116400441198232 0x140661f800888b3) (w 0x22283c9ed0011 0x90c1f145119556 0x58e0b180088487 0x221f1c5630011)))) (q (q (q (w 0x192c004451390da 0x148e60680088a3b 0x220b3c1670011 0x27440044437886e) (w 0x5fe0bf80088a73 0x22271c4e30011 0x2d2400443a98752 0x152654b80088a7f)) (q (w 0x222a6c7c90011 0x1d74004437386e6 0x93e12780088aa7 0x222acc75b0011) (w 0xd400440a38146 0x14162828008806b 0x2215bc2b70011 0x9d43ef4009822a))) (q (q (w 0x114c22e8200822b 0x145c4a08aa28ac7 0x15ee13688b48ae3 0x15f6317823d0bcd) (w 0x12fa2cdc31d0979 0x19dc4a545a18732 0x168e236847b1226 0x2c8a2d3c5c1112d)) (q (w 0x2b2c4fe45b98c1e 0x16fc2e484c88b83 0x173613a84ca8993 0x79e34c822f03cd) (w 0x7a22f0c81f1165 0x9443d41e98bd6 0x25a4429888315c2 0x121c33345e78a8a))))) (q (q (q (q (w 0x26c2304c60f0c5a 0x93230fc0d708da 0xb445fa46258bb2 0x4c45f9463788e2) (w 0x7c634181f08c77 0x28ba323c2731205 0x9563478255106e 0x28f20a5c14b12e9)) (q (w 0x1f7c08a890315b2 0x54428e464b9202 0xe3e1c784608a3b 0x28ea330c281004d) (w 0xea2337c12f0602 0x173427e84ef00da 0xc8429d826904ea 0x57450c43219936))) (q (q (w 0x13f62f4863882bb 0x13ba33bc68316c5 0x14ec565808313fa 0xc8421683491326) (w 0x264c0648007001e 0x932007c3210692 0x3262f180838172 0x3c06483e311b1)) (q (w 0x1464501842d0642 0x3c0bc8c88801f 0x264a007c42d0642 0xc84064c34904ce) (w 0x25ec37c400f801e 0x29841f1432192c6 0xd54644451980e2 0x14642e080c90172)))) (q (q (q (w 0x13bc644435586c2 0x1fb42bd83550a76 0x10421b0c0c906ab 0xccc4b189e91456) (w 0xd7a208c4690ade 0x25ac223854b144a 0xc821afc46d178a 0x432223c46b0ada)) (q (w 0xf5c27d410d88d6 0x176303805c89df 0x167227dc3d514f1 0x2e5c2d343c7878e) (w 0x27a42b685fb0542 0x1e0c146877b12f6 0x2b940f285a68543 0x2e6c32841e58bf6))) (q (q (w 0xbe228cc61b0b8e 0x6c56845c185c2 0x28f43ef467d8a06 0x1a7613387de8d2f) (w 0x9a4359c2670f55 0x158401886468d6b 0x4640138a990852 0x103c0a8842b0842)) (q (w 0x1dfa2b0c6910d6a 0x238c48087bd0bd6 0x157c01888f91206 0x81c08384830402) (w 0x15844c382fd043a 0xecc210842b16ba 0x2a642a184c30852 0x11541f58629081e)))))) (q (q (q (q (q (w 0x1ad40a881190d22 0x1a440a88119006a 0xd622a86b5081e 0x240a083c0310d2d) (w 0x25dc4964151822a 0x1fb441488f1190e 0x19c0a8803d02ba 0x55c22c8249015a)) (q (w 0x5a408c85c3025e 0xad4463842b020e 0x27bc21482e30842 0x11541f585df081e) (w 0x41e01a86910d6a 0x321c07a85a3019d 0xf40ae87ed1052 0x19c163815116ba))) (q (q (w 0x116412482f9015a 0x270c09781570856 0x103c4f784290232 0xfac315861b0bbe) (w 0xd434886b508aa 0x10841ba81070766 0x33e2b583c0806b 0x41e21585210fbd)) (q (w 0x240a08cc03d0af5 0xd408c88a704de 0x1f7a083c1070856 0x210c26d411984da) (w 0x19344d3864e82bb 0x1bc03588d882d3 0x13e43ee4201804e 0x4fc24f421d8fc6)))) (q (q (q (w 0x9b445342b587b6 0x1156201864e8783 0x28f222cc5d30886 0x1a1c32785d314ea) (w 0x99c20744838fbe 0x1f7c08c88a70906 0x13e620781208907 0x29d42ec840304ce)) (q (w 0x120c08c88a70fbe 0x89c21d44838d2e 0x26042a187688877 0x742afc56b08c6) (w 0x189c1de866901ce 0xf5400d88fb09d6 0x200c09e84831202 0x19cc08388f702be))) (q (q (w 0x10b4471869d0c0e 0x100c28841078fbe 0xb641e043bd8a46 0x19cc34e8107077a) (w 0x1a5c3ef88450c4e 0x23e40bc8a8a820f 0x16742d38335030e 0xa3432d8b1703ca)) (q (w 0x1ce410389e912f6 0xff45d684670e66 0xf5409e84eb14f2 0x23dc40188e3073e) (w 0x10ac0af842d003a 0x15b42fd87df117e 0x120c4808107120e 0x10fc34b801b11f6))))) (q (q (q (q (w 0xf020f2c2c7003b 0x7963ef81e507d6 0x194c1cfc40f0781 0x1e84146859d0a86) (w 0x7447b83d50cb6 0x15b42fd87df0856 0x120c4808107120e 0x186c163801b11f6)) (q (w 0x186429488e309be 0x79634b81e50ba6 0xef618f817909a1 0x196a1cfc39f0fbd) (w 0x186c2a183c192c2 0x17ec00e864f0ca6 0xf5408389070ada 0x238c275842b11ee))) (q (q (w 0x240400d88fb085a 0x5a200ec39f0906 0xbe411189c30c56 0x315400e82cb114e) (w 0x21140f2839f077a 0x1a5c08389070906 0x41e08c88a6803b 0x5a634e801d0d16)) (q (w 0x9a0f2c3b7056d 0xe6457441ad835a 0x4821ccc40f073a 0x5e4013439f8bc6) (w 0x1a6410f830082f3 0xede11f824c843f 0x15320b7ca3702dd 0x2cec13043bd8d1e)))) (q (q (q (w 0x144623589948907 0xbe2294c5df0241 0x153616a81c11562 0x20a4407844b01d1) (w 0x92c43b45618c3a 0x2482125c44b0902 0x7d43ed436186c2 0x7d63bd897b08ee)) (q (w 0x168e33f8b1901d5 0x9a2d3c1a9004d 0x176c05e45c393f2 0x1f8205ec48b0c86) (w 0x157457945e384e2 0x252c27d89428abb 0x112c09e895289f7 0x193600d88fa8c8f))) (q (q (w 0x1a4627584ff1259 0x4ee51c813b0fc1 0x1efa34bc27f0995 0x1f820a3c7a7028e) (w 0x26f20a1c1430292 0x156c38b41498c4e 0x1ade330827f0d6b 0x14942d646b991b2)) (q (w 0x6c349841906ea 0x1bb418681b70962 0xc341ca838d06d2 0x10ac42444198caa) (w 0x1a4e18687d11072 0x8bc2db85250b29 0x1cc4258868106ea 0xe5420c88650d26)))))))) (q (q (q (q (q (q (q (w 0x156a1c6c30d071a 0xe341a483270a36 0x1066258830d06ea 0x2104007856903cd) (w 0x6cc25883750832 0x6ce01a838d061a 0x79e01382810fa1 0x2172140c4d50619)) (q (w 0xc340d982810856 0xc3413a87f68367 0xa0618687d10e56 0x9c41bac7d10619) (w 0x106613a8374871b 0x59458480550351 0xe3401384b10a4a 0x6a6186841910ba))) (q (q (w 0x1c243af87391715 0xcbc32f83570462 0x6dc18a8715064e 0x9c258852506ea) (w 0x217400d872d071a 0x19540d4830d0832 0xa040d9873d08d6 0x6de13688388353)) (q (w 0x6a41a482818776 0x106442e837509b2 0x2b6443241a9861a 0x9c20c885d0352) (w 0x6a618684b1071a 0x6c39684e50501 0x6a41ba871109b2 0x6a426f86b9061a)))) (q (q (q (w 0x1f420d4c30d06ea 0xa0626f830d0d6e 0x13c4013855b036d 0x217400d87d10e5a) (w 0xc3429d87150502 0x1ad2140c1a909be 0x6a428b88bd04ee 0x9de18687d10962)) (q (w 0x9dc1868405102d 0x17cc2fa806484ef 0x9ee13b827a80cb 0x12020b3c44b02cd) (w 0x12ec41c85431592 0x19840b2851b075e 0xc4c258827b02ce 0x1cf40d4830d1612))) (q (q (w 0x25a413b88d90366 0xa0430a877d0fa2 0x6a418684ab00ca 0x79a032c27711b2) (w 0x1940b2c8611856 0xc3458483130962 0x19613b88d90352 0x236403285e902c9)) (q (w 0x2c2418681a904ee 0x1f42032c3130962 0x14942ad4165836e 0x59425887d10302) (w 0x22f41ae41678e32 0x59438c81670fa2 0xb5430385a882cb 0x12c434786270aba))))) (q (q (q (q (w 0x16a20b3c71902ca 0x236401e872b0c1e 0x189c2ae82d502ce 0x1c64258868f02ca) (w 0x1a3c13384c282cf 0x173a0c0c7190962 0x10fc235832f01a6 0x19421284070e56)) (q (w 0x19f40b3871b0622 0xddc13a85030776 0x13640b2836b06e2 0x1cf40c08019027a) (w 0x1aea00cc719006a 0x1094395803108b2 0x64061840f0ae2 0x140c1dd83490302))) (q (q (w 0xdc403284d904ea 0x1a3c0b2836b06ee 0xdc45ce84b10e32 0x2c0c0b2836b06ee) (w 0x149c01340198e62 0x30e53a80268063 0x16c20a1c143028d 0x183c181414789c2)) (q (w 0x28e1ae80a282cb 0x19da0b3c2d903e1 0x17f408d418185b2 0x6a630782988237) (w 0xd92014c00b0051 0xecc0bf41b38af2 0x6de2788c7682ff 0x285a0f3c535133d)))) (q (q (q (w 0xc1401141f1860a 0x9de30084108047 0x1a220f2c35d03c9 0x13d4324427b8be6) (w 0xa6622083b48503 0x1eca181c2f306e5 0x17f411043058bf6 0xc36099835e8443)) (q (w 0xa72188c5bb0a31 0x1494013429d8bda 0x88e111802686bb 0x9a112c225004d) (w 0x85c013417382e6 0x8b61168026842f 0x9a117c22f004d 0x146c013435f8a3e))) (q (q (w 0xdae285802686cb 0x9a1b8c50f004d 0x8c401343738a2a 0x86e10d80268463) (w 0x9a10cc219004d 0x1cc013419f833e 0x1be037802680e7 0x9a035c06b004d)) (q (w 0x5dc013406d80da 0x63e0c7802682ef 0x9a0c8c191004d 0x5ec01341938326) (w 0x1c6038802682f7 0x9a0d0c1a1004d 0x68c01341a5834a 0x6ae0d580268347)))))) (q (q (q (q (q (w 0x14b2013c1a7004d 0x17b42f341998332 0x7d62fb81f4834f 0x16e21bac53506fd) (w 0x5e425e4377891e 0x134a1c6c36506ff 0x12c42bf8537061e 0x12c41b8871b0626)) (q (w 0x1a541ae8618861f 0xed63038c02875f 0x16bc35381dd0349 0x26c40eec56b030e) (w 0xeec34a84e50376 0x9b42358717045e 0xe341da87110e36 0x19425884d906ba))) (q (q (w 0x29ec00c86350626 0x1cc4069801b0e5a 0x1cf200cc73104e2 0x6646c80190856) (w 0x236400c84250e55 0x249a00cc73104ea 0x1f92032c9370036 0x86c0e043138036)) (q (w 0x1d541824411844a 0xcbc38e43058f46 0x294220cc8f11206 0x116647887c5190e) (w 0x118c2b582d50fd1 0x287c38e80f31296 0x258c197885d019a 0xf1e2b783c689a7)))) (q (q (q (w 0x10604f80410135 0x1fba04fc549080d 0x64c1f744d5807a 0x5ec054433b8676) (w 0x68a054c36b094e 0x7cc2d3417b831e 0x8940d641f3835a 0x25d42b68a5c844b)) (q (w 0x85c0e044d989d6 0x105c1d384148a07 0x152c51084fc874f 0x13f60b5812c882f) (w 0x1621dac35d0769 0x7b452a450b90e2 0x268432d898916c2 0x7b630e85fb0946))) (q (q (w 0x8d2287c2750fc1 0x5cc0d6451582e6 0x145e0c780450382 0x145617c851504a1) (w 0x94412485df08a9 0x6444ea4455881e 0x5c00c451986e2 0x1042006c00d0026)) (q (w 0x4e2d685b30a5e 0x155c1b281790981 0x55c004401786f6 0x146e11682fe8823) (w 0x3228bc5170349 0x8bc1d289d307be 0xe962bf847d06e2 0x160c28c84a70d4d))))) (q (q (q (q (w 0xdc415f83010452 0x11c0d543df845e 0x160c0c8875707de 0xf7c11481df0baa) (w 0x8bc1b882ff0602 0x2741c9809683bf 0x15ac10189ad040e 0x6ac0bc852a812f)) (q (w 0x4400c409d8346 0xa4a005c0150016 0x53417b8223042e 0x88c281401185b6) (w 0x5633582fd0c5e 0x2ff4332856b15c5 0xbdc1038223042e 0xd64262829e8527))) (q (q (w 0xcbc1ea82770866 0x61c0d1427792c6 0x8960b98224853f 0x1fba14fc16b053d) (w 0x321c9c82b0266 0x19e406881650292 0x8b461640d18766 0x1e9c2fc8b0c8293)) (q (w 0x74400841659942 0xbfc10b887e8023 0x12240ac43b382aa 0x16d455a800d07d2) (w 0x161c50786a713a6 0x1edc0de8229058a 0xacc0e8840f0d06 0x182405e800c858b)))) (q (q (q (w 0x6aa05ec57f0d06 0xf7e1b8821b0322 0x15fc1b889d30179 0x24d205ec22f0d06) (w 0xd040c9806b01ba 0x15e198805688fb 0x812198c46d1439 0x64416f80910432)) (q (w 0xe545f644898b1a 0x147e11e86308a07 0x12c2292c0dd1785 0x32293c06b00de) (w 0x13c20f452b88a2 0x9a297c8db0a5b 0x1642013c17906ca 0x2c1118217046a))) (q (q (w 0x236c023809c8a6b 0x10c04e4345868a 0x14de1a2841f0a5e 0x5ac0bc812d0fc5) (w 0x8fc29c824d052a 0xb6c04b86708a77 0xd4417987a700de 0x14fc12887cb16b6)) (q (w 0x12c406f81770022 0x107c29b83a90a76 0x183c3098535068a 0x19544948a9307ee) (w 0x1f841ea87e50bea 0x1be00587dd0fd6 0x8b45fe83ed019d 0x124021809d040e))))))) (q (q (q (q (w 0x184c19f841f009e 0x12654983f70c1e 0xc9422580f90fc5 0x5dc44884e90f96) (w 0x1241d4853b0962 0x1f740eb87e100de 0x1e0c146877d0fd6 0x17a43f285f50c2a)) (q (w 0x19542e682691252 0x108c13a84211526 0x1be02a81a28093 0x1fac3f782910fc5) (w 0x1f8a04bc7e10fba 0x5ac0bc872f0a62 0x1fac44880bf0ac6 0x12241148292813b))) (q (q (w 0x4bc09887cd05b6 0x1f2c2258165093e 0x1e1439d87eb07aa 0x17e430a8783051a) (w 0x1f7432a89290bd2 0x2c024842304d2 0x162c11a8670819f 0x2fc04e81730a52)) (q (w 0x256c067889103a2 0x17a42fc86150efa 0x195426589290fc2 0x33e13480490c1e) (w 0x33a06fc44b07f9 0x64c58e40cf84ea 0x1ec411f830f03af 0x190c25e837b0c5a)))) (q (q (w 0xe2c0548179094e 0x9a421080cf09be 0x183c32a80490846 0x14bc0d1404987ee) (w 0x64333806b0b0a 0x9240ac80c10bbe 0xafc29c85151122 0x1a0c53b82b302e6)) (w 0xfdc30785cd045e 0x2c13480490846 0x19f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,178279083316243392578520743945),(1,139650862661657),(2,487341180580491557492088282619628262457360),(4,77380661164097658315481140),(5,163),(6,14631420108),(7,16175112393),(8,77076142173315623119388712),(9,348490354683560364252417915683244256739490),(10,42540468488699840941574639393667547176),(11,72846230222465148972859432),(12,9798992004),(13,2040039),(14,9445872513348574822452),(17,32039854985043498058162197),(19,72846230033291969760231464),(20,72845455315073572302602373),(21,6936714437379219685400),(23,13577600837514064396368),(24,132506789158952),(25,9187564022331298013341),(26,16980385985),(27,9445818439363231735965),(29,948300458099523999769880616984),(30,16979533911),(31,129659876868988179732037639),(32,7674638256168252833927),(36,9408920463562660323368),(38,126457260597391),(43,99136086640982445585997831),(44,14647043593583743614985),(46,9408979025201693687970),(47,109960826789897),(50,8053940326),(51,17047003262),(52,1121506265894813760),(53,79723788034088),(54,110510113611816),(55,792724804888494089),(56,110510113595432),(57,110510650499112),(58,262473514794756239832709087236),(59,76473745654672370307825840),(60,67102504287595721525436558),(61,126035128835749417312296977),(62,77380661294719090073788573),(65,97867541930036),(66,130302598029444),(69,16710893592),(70,59848285179029953738506375),(71,4422080338314117699579800034803847),(74,1157564208629350464),(75,5111761500256114689516050776850456),(78,484601971696518073865790910068697803849752),(79,990899681168097332),(80,1072080858845255452864521863187),(81,1139543209829343284),(82,8191210140627843047566),(83,11990861078954968186946),(84,127008962027560),(85,37783211994024354503123024),(89,38387453493361539474243616),(90,103364630306868),(91,1085494519158989007),(92,10000425012),(93,3969757252139791343579595028697824770887467054),(94,9408924972110090608680),(95,10537312308),(96,10000310324),(97,1139547611433148456),(99,1787965337627713540),(100,13489864757),(103,631418941535313043723358511144),(104,631425893449107674697244876988),(106,1787976885251268612),(108,1540282755446284295),(109,9150553421901131186296),(111,106390084321065883868069917),(112,14362591383),(113,12987079838375883300889),(114,77379554359460933129224351),(115,1148557009912316094),(116,4686022487209253527581),(117,9408965514402811355326),(118,1148557009375387855),(119,99136086640974748669124625),(120,8276094665860639745236720230613024),(121,124825649627337670324174870),(124,366468035024979071254777266228),(127,140204713058509),(129,1139514621251829812),(130,115458653790277),(131,14362869846),(132,4462669912998103529001676059066508),(133,15200585535083281694728),(134,172884214037704915515739414656665107464221),(135,314474553079768619037713752093),(138,14362288214),(139,29319919505397767626555414),(140,14362001473),(141,14093884498192760496175),(144,103366039601204),(148,623991300413729154540505931863),(150,126035128889807458127020068),(157,123155771826209),(161,123154966519841),(163,13208377720165559361615),(164,7121298999745717608488),(165,38388006967746293205024828),(168,16644751446),(173,21104030014093391959346481738845511724),(174,38387896287281850947977286),(175,16979828788),(176,14093884498193632993367),(177,9445872497402972512308),(178,3164412461475260972586514307055640),(179,1148550409084174511),(180,139104932773974),(182,107598678045244540498288645),(183,1080973871396167761),(184,10773132750418941878276),(185,95118829191208),(186,594280739471172763566899650624),(187,90718635196456),(188,125905154768936),(189,6494042134049633394728),(190,125905692565556),(191,72544109497576520995094580),(192,9408965512754818982063),(193,35666890756857257301090326),(194,1026915284114505781),(199,96218475716648),(200,127005338427432),(201,127004801294376),(202,12987070831176427577376),(203,126455515504777),(204,8855486620552901754921),(205,38388006967746293205286972),(206,1842008532686258180),(207,128104984256552),(208,128104178720808),(209,792724804889280552),(210,1044931881714614312),(211,4649875533854591027643909671721600993779318813),(212,77380661380299578292846751),(213,1044931881714384936),(214,1044931881580167208),(215,77378373745327714468077713),(217,4686022491058282995759),(219,15237474527328594370601),(220,138555176222792),(221,314474552969101674194794111049),(222,9408924951215812640820),(223,12618144956902162350105),(224,102266259734690),(226,38388006967745193089622047),(228,500914421684389411279827512961182669799440),(229,3914940856760319666274954059169884),(230,13577312602188096577573),(231,63140905975324750946952262498361131036),(232,106115556941876),(233,77380624486820780614983845),(235,74357498236005668642414632),(236,6653432572926306143540192479879238),(237,108313439240333),(238,5192920853160968408138134008954919),(239,42540407629094349935071611255595106344),(240,500946157063640956718253866435971291349008),(242,77078356160944772532568116),(243,277332120254960645426268094510),(244,1693419988264460361),(245,111225344855152482161401903),(246,34897343597550057887119129673395410492580658888748),(247,487305287043602413890328299680920874065986),(248,32039854985043498058162180),(249,8560325168284608544808),(250,513182366088770383983095915480476465832006),(251,13134644792563942072388),(252,77077913330993465621053602),(256,9150242665829321605160),(257,131957436235919),(261,38387564200849227957665823),(264,314470925711982435748956061728),(267,106114751782952),(268,97318524297256),(269,132503030849576),(270,1026930674324283416),(271,8892344059559652221088),(272,38387453493360439626801177),(273,106114751766568),(274,8892375573758436868136),(275,869296994543485073),(276,869298643609600052),(277,37783101282034713646080029),(278,106114751537192),(279,132504104607784),(280,132503030603816),(281,14093884496544566927454),(282,1148524020670759033),(286,12550823988),(287,12013690932),(288,3514711),(289,139095066451992),(290,115156272266314690425823330),(291,103914923008052),(292,103366039732276),(293,517287686287229437464043646337152354467869),(294,97867541938228),(295,103365100068916),(296,103365100077108),(298,9335137974920974434463),(301,1693419988264558693),(315,20741873772389867703625679998376841146869776590512146065408025),(317,7646782895130054720405976321114141),(318,210015244501051),(320,309519165702432890982991708228),(323,20771337599837721755952508793843449885),(324,20771337592410081520240228793716146205),(325,7464808182514804135206361469042733),(326,3481969),(327,14094442945647475408958),(328,309519165702428384634585186336),(331,7748791630851600855159986304188463),(332,37783211994024354503122976),(334,440751388853116100960460701748),(335,792708303892570149),(336,113945944480637461352546351),(339,9335137989766461898914),(340,106115557187636),(341,2150158273491347520844867620093956),(343,103916399468596),(344,9335174033410109538533),(345,106115557072948),(346,12987016787981905403921),(347,77078356133923174768345140),(348,851275997957562420),(352,279805582297411222430007156758),(353,13208364209366677250121),(354,5172611206155225509463817572335668),(361,314471832996706020120186093616),(362,1148524020670759074),(366,1148522919883980959),(368,139650795937950),(370,292183169190877664491053039648),(371,97868145918004),(372,309519165997544756919495245870),(374,2353026940507877404997256078737476),(385,5213094309532466412485082046595124),(386,129359748680723983330164806),(387,484618917385840316845448570179328858570756),(388,4685981958111276752969),(389,124807187562548),(390,2535593389368748322620184807596057),(392,881489780646695517812570234948),(393,16710942744),(397,1459208065542299657),(398,124805576818740),(399,77380587620358628872519732),(400,15237582622516214161430),(403,1026932878649892996),(406,3579060206902842753046),(408,12987016787981569875985),(410,279807395833728110513388732462),(411,262474119257666047147497807878),(412,14020088513050473963612),(413,8781695141206379520040),(414,14020088508101261893661),(417,108203546837467422681391177),(418,5030631862445306834899754472079400),(419,4685981958111478079561),(421,7727890247903465320234632484626505),(423,108202919607636519708975187),(424,309521584181288440345229762577),(425,1080990362527146008),(426,1117018615159128116),(429,990910128676118580),(430,136905372803112),(431,136904835899432),(432,136352931709028),(433,14020088509751603200059),(434,132506789388328),(435,15053020595190753755202),(437,128108608659496),(439,564567156582745544206926979124),(440,132506789404712),(441,128108608430120),(442,29962188664695962781048854723855458150402406686738),(443,1148536115768320150),(444,107602515179684354985713700),(445,125908712800453),(447,8560320698773867495464),(449,940940819941250617650820399181),(451,111225344864159681416372293),(454,8892362092100639424552),(455,9298167940976811319452),(456,1044961022799651021),(457,1134993975838253089),(459,1026930679424852100),(460,1148557006959288372),(462,1148557007965921332),(463,124807187431476),(464,2251609936497299083896645445173292),(465,138551351017497),(466,77380661380308377942892584),(467,12618104419007622406166),(468,81922609283096),(469,1139542110049198132),(471,1121531563320287272),(472,123615026459538941398024208),(473,77379554359468629039489064),(474,140204444622888),(475,90169886793780),(476,9445602249538486280244),(477,136902150586440),(478,9335137974920974434356),(479,1693421087977554024),(480,2576168112700828914875934930763838),(483,111225344855152483705151561),(485,77378632022200064992854032),(486,262469585527588075255755751428),(488,99135754586070623149301765),(494,77078356138407532808126516),(495,1085494515534463016),(497,127558717841460),(499,99136086640974748803342353),(501,9445872513898734166068),(503,1071984270166769830),(508,77078356160951921304895650),(509,1148538315932745878),(512,77380587593332631518183569),(518,9335178538107838930996),(519,139101174472756),(520,77380661308229888955785268),(521,1540282755446259734),(523,63144982739655388234294234751724757062),(524,6937198167393267421107041014636569),(531,14093884496543895789647),(535,1139536614974398628),(537,99136086636478846428848196),(538,107598678099293235598630948),(539,8855504620655411175476),(540,309521886338924840862301519904),(541,77378373754334913722835089),(542,124825649627337670324174911),(545,135802303709236),(547,124826276857168573766492182),(551,272378244514564324466885181462),(554,1153060605781114932),(556,6653244428708837631189820144926745),(574,8523364123394603802664),(576,1711436585126035516),(577,13245293703767703994390),(584,38388006895683748143300637),(585,1008928926440464542),(594,1080973869852729368),(596,15436906723),(601,107599010140684363212816420),(602,126035128867289459990233148),(603,1080990367828746281),(604,18777454991821119596703364190488895496),(609,140754468184116),(610,14020088513050675093573),(611,13208377720715449483311),(612,4612122919273859915805),(613,12885893144),(614,279805582297442758076450619465),(615,12618126954048994861126),(616,135802303840308),(617,4605441480993011562074790314869793722334437401),(618,68177841807384),(619,140204444623077),(620,2576175540341064595613143198580774),(621,13208440776058035019846),(625,8449626711987856973876),(630,8855473093258928529472),(631,12986944728737325260817),(635,136352327082009),(636,1139516820543406132),(637,42208019498000275269252580970942939168),(638,126036604683381498423582780),(640,9335174025162362724404),(641,1135039063399112893),(642,1085494519158644788),(643,77380587498725151291490356),(644,77380587498735597725696160),(645,983027758150590121552694681609),(646,61313034909718964674179545319371620356),(647,15033376864),(648,38388007003775639711572030),(649,9445746381769193807924),(651,574460399773021121163970379816),(652,9076883578784056729640),(653,9445602264931716177960),(654,8892344059557907259444),(655,9076816018191838306356),(656,139104864624664),(657,77380587633858429014261812),(658,74357129229057803783757959),(659,1080944184649654312),(660,138001326964788),(661,139103053660364),(662,74357129229057803179843719),(665,38387232159456451411697686),(668,12617670708),(670,8276163990502839726534314276036674),(671,137999716352052),(672,13577312605488242360365),(675,12987070831177568067609),(678,5192928283521803565767378060279970),(681,1044961020249145396),(684,1134989028707237940),(687,347130056145635724750898549684899993485344),(688,74959230689865670297845857),(690,1080994217999302828),(691,1135039063399170220),(701,136352327729177),(702,9408947487359112798260),(704,15385147571205036466236),(711,9408965512752537133215),(713,210015244632123),(716,12618144967897949855766),(717,8560320682279046381620),(720,8449626720784554164388),(721,77078208478886550144565408),(723,1044926384022028328),(725,1139547611097530597),(732,1148539965200187542),(734,15237582613719651172374),(736,77380624270623805621510302),(737,8892235973167118614568),(738,1540282755446104086),(742,1572985),(743,29319919527919614054105110),(744,129359564235807841105625138),(752,131948912115776),(753,15033172009),(760,1080973871396036632),(773,15090976935049859096580),(783,31133566534276588088115231),(784,869283249305419806),(786,135800693096500),(793,314474553079800153585719427120),(795,38387564200851428121821215),(797,12987079838376688607261),(798,12987070831176628543513),(799,14093884491595690663998),(803,309521886338924833163572387865),(805,140202094755926),(806,136903559790678),(818,1148555905367113890),(822,1153061708313116862),(823,77378189223827284806606873),(826,12987210442765882810399),(838,16912449657),(840,1117019159009239113),(843,12885893185),(846,14362001461),(847,1751936540138848260),(848,99135754586083817758990406),(849,1022563257273840241868556894227),(850,1135012671898640540),(851,633901471333153050184327233708),(852,14942159953224739758086),(853,3514697),(854,3547417),(855,1751958533056086060),(856,9445602257235269116061),(857,15100477493),(862,314474553190431071833931874336),(863,14499618272979467206722),(864,13024261573393068515350),(865,13209409045030117236743),(871,3547423),(875,14020097521898996146268),(876,3350821),(877,14942340130748496445506),(878,126035128804232467466305562),(879,1783483730447679532),(880,1819512527466643500),(881,279805582297411222430007156761),(882,126035018231867610875183154),(883,106390084321065883868045337),(885,12986944728737727979552),(887,257520848017045989605989679112),(889,3547447),(891,36574286151886229029330966),(893,3252549),(895,74357461301979076927676551),(896,1540298698364862486),(899,314470925933311840535187865622),(900,3481929),(901,2924887),(903,127243944051482240049889330),(905,14610298737421724516418),(911,16710811720),(915,67),(919,120960709066900),(925,3514721),(928,8376934782860333102630762527137855),(930,9445818460804647608401),(931,3449189),(933,138552827412601),(934,38388006967746293205008422),(936,3449191),(937,3481959),(944,12885237784),(948,279807698323500492044639010848),(949,124825428261900238379884582),(950,75264044977215658114842756),(952,1022575349041176426090307510311),(953,36574286151890077655572502),(954,29319661219447290621902879),(956,1153061709319733421),(959,299617157098894249323277975569),(963,111225787599526599590420497),(964,9408956492909435781240),(966,14020376745076497219676),(972,1693419988130267223),(973,138553766912117),(982,5172638443557316751253578446143660),(983,9408970012502665863330),(984,9224480049372071608498),(988,9445881489758954578080),(992,12987016787982040137801),(999,12986944727638752878617),(1002,16107118704),(1020,38388006895649661806395414),(1021,16107044917),(1023,139104932995301),(1037,16644964464),(1039,131954348261448),(1048,1135037413527888044),(1049,138003474841748),(1050,1139536064412590180),(1053,13208332683068834390057),(1054,138555176222816),(1064,871568124268118714406713032728),(1065,126035128867289459990429732),(1066,99136086640987943144554504),(1067,77078356174462170833584300),(1069,114861087508177387602190381),(1071,14020097521897922011165),(1073,37783433336941040001228877),(1076,1724930340168450070),(1077,9445818463007429746864),(1080,12618036865012607426579),(1082,12618104424505784590358),(1086,68626588210679803741823939762308300822),(1088,12618144960200965808201),(1089,126035128889807458127282244),(1090,17046683689),(1096,106113879220276),(1105,77380587498732848208527522),(1122,14093884494344469831742),(1124,123314603042287727034376258),(1128,3023129),(1132,1116972980930379896),(1134,314474553264218049228617269280),(1136,12987079838376621506589),(1151,74357129229057799958372487),(1192,12618036870511105556559),(1193,309521886338924839761984585760),(1197,3416421),(1198,2353039321721917269672125079879748),(1199,12618009843414641926169),(1201,3383639),(1202,2810185),(1203,1720444885033295903),(1204,3416445),(1205,3121505),(1206,13023964333070359560284),(1207,309521886338974382107604516896),(1208,37783433323428041827393568),(1209,314474553264218049226603929629),(1210,14093884498193834369086),(1213,3383679),(1216,1148557009912430812),(1217,1157562001754161216),(1218,15237479035876493942854),(1219,869299742987010207),(1224,16710696984),(1225,8053653528),(1226,4686036011203080994878),(1227,314473646385435442613838397520),(1228,9150310206077084893214),(1229,1157565308677881920),(1230,1157562001888608320),(1236,3137889),(1237,314473646385412920766806753312),(1240,31133566520765789206003734),(1241,107598678058756989319151652),(1247,9408965514403885097150),(1252,3023207),(1254,262470492037476332793191841836),(1258,74357830281905344559308966),(1260,9408852893621573304462),(1263,9076843046387410083975),(1264,1080989263015518232),(1265,140204713124072),(1266,8855464099249048592480),(1268,3383655),(1269,9150490359409638965264),(1272,2576175540341064627155385100779568),(1277,4686036011203080978492),(1280,15033172033),(1282,15033958496),(1283,3449175),(1285,869298643609600157),(1286,3449161),(1293,279805582297442755326731616278),(1297,99136086640987943144570948),(1302,279807093712985204193264795680),(1306,2109568691251538281200733216997384),(1309,864776896871931929),(1314,3579082729299630088221),(1317,1035953272983052388),(1318,9445602263832338882705),(1319,1540278906820042759),(1321,10330847735215691055112),(1329,1139516821281816738),(1331,9408965512753745240223),(1332,886468440103921425847780302921),(1333,77379554359460933263442077),(1335,13208332683068834390054),(1336,2353026940507877404993407586697224),(1339,77078097884006443927306402),(1342,1720444885033213983),(1343,287236245327382478658266857508),(1346,1144046262788145329),(1358,16643334168),(1359,2031657),(1360,1843241),(1362,8855401035659521876039),(1366,99136086640974748669059080),(1369,1153060609606557853),(1372,886400735498763035596462563366),(1373,62871263855894124295159943),(1375,9445881521099733713007),(1376,108203214782563847118823462),(1378,12986944728737324965905),(1381,16643981353),(1382,16643981365),(1383,14020097521898996146236),(1386,1157565304919687264),(1387,14093884498194169970750),(1391,1711436585663029340),(1392,14020088509750529450013),(1393,9408965508355497582782),(1397,9445881514501254660255),(1399,3969690555134157295794631275832246199942234148),(1402,1139547059999326328),(1404,3088741),(1407,12617996332616364138518),(1408,107598678058756989990314020),(1410,309519165702428384634584989728),(1413,62871263855893024783581320),(1416,12618036865013211799574),(1426,1144031963700273247),(1428,126035128849273411609174061),(1431,484618917385847745090257904261781719908374),(1436,1035953266741813272),(1438,122408425186410819356295234),(1439,119688342092277903713206338),(1441,111225787599528250737033264),(1442,869283245211238428),(1443,12987016787982040014877),(1446,140204712665245),(1454,16644751479),(1455,314473646569911886701293961248),(1463,4686036011203080937503),(1464,16710811672),(1465,107599010100150317097787465),(1466,1067478469435760772),(1467,108203214755541699263078479),(1472,1148557009912447198),(1473,309521886338974382107604000793),(1474,1720444885033271361),(1478,2576175539736601708340871393149008),(1481,9445872513900143747292),(1482,107598678058758090038738980),(1483,13577312602188096593959),(1487,299617157098894243277373513760),(1490,13872514559911377379401),(1491,111225344855152483302244369),(1492,1080990362527146057),(1494,279807698175895011507852148768),(1495,12618104421206980812825),(1496,12986944728737324982289),(1497,2576128491667288936085707345477676),(1499,20771581045703950444968154482511970326),(1500,567521727064997912),(1501,9335178527112722612397),(1502,1035953272043544681),(1504,12987016787982039588881),(1508,12986944724889504325663),(1510,1153058410315260133),(1511,8053768216),(1514,14093884498192559169598),(1521,9298059812248247607377),(1523,140204444549313),(1526,1135039063399170237),(1528,279805884528888644087987830792),(1531,14093884489945752133694),(1533,1153061705090981983),(1539,262470492037476332790507159556),(1547,12987503185538090344480),(1555,9150337241971252297848),(1556,1139547611433074881),(1560,2150175607069896720337864199553028),(1563,124523639573898044044517412),(1569,9408965514402811355295),(1573,29961965646353279914391515904291907012083186728964),(1574,1112516666678870180),(1575,309520979644560129890420490272),(1576,107600485893726007131431013),(1577,12987016787981905371153),(1584,17046683701),(1586,9335174030108284944436),(1587,9150666049822886010953),(1588,591773726674721567951861547040),(1591,12987079847173117173777),(1592,12885336088),(1598,17046683769),(1603,9150485859658302169097),(1606,10603913239),(1608,126036604642849102045700197),(1610,591802740230241978953385951254),(1612,1035913683048079393),(1615,12986944719391476154397),(1616,702640713216827416),(1617,124826276812127629019258942),(1619,1153027620231053345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29dc16d82b305f1 0x33c2e6822f0d06 0x2c13480490c1e 0x12405e84ca819f) (w 0x9cc21080cf04ea 0x33e1bd872e8093 0x121c00683990b99 0x9a434680490916)) (q (w 0x26c3dc80928527 0xf9403f81530082 0x8bc3e68bb10f4e 0x2743e540418d06) (w 0x2e7c3be813112b6 0x1f3425285f9174a 0xd2424784630fd6 0x12424582930bd2))) (q (q (w 0x1fe13a85cd04d2 0x112c13a80410f95 0x18543c2873b0936 0x6f45de85f9025e) (w 0x118c03f8017017a 0xa4c2f48349091e 0x1242458487001a 0x5e00582690b9a)) (q (w 0x5c024847f0a1d 0x108c3ee401784e6 0xa5a00bc275002e 0x1e0c146877b12f6) (w 0x12623782108083 0x3203fc5df0ca1 0x16bc2ed85890722 0x3fc3c440938b6e)))) (q (q (q (w 0x26e005860f07f2 0x2763f284eb0fb9 0x1a44270836111e1 0xdac25d40ff925a) (w 0xa4e1af86188423 0x24e5c985550125 0xa5e2fd856d0781 0x1672101c2030cd9)) (q (w 0x18a404942bf91a2 0xa9c1178b9306ca 0x2b32049c00b012a 0x184437f42f3884a) (w 0x15544358af4861f 0x254117809306ca 0x114c006409385c6 0x2bd404d409588ba))) (q (q (w 0x2c16a409b81da 0x70600581c081db 0x1ac216ac00b130d 0x2c33243258016) (w 0xae600582b8867f 0x282a114c00b0451 0x2c52643618016 0x39600580e48717)) (q (w 0x40a1c8c00b14c5 0x2c45141038016 0x89e00582268733 0xf720dec00b0379) (w 0x2c03e43c18016 0x6be00581ae80fb 0x141a1eec00b14d5 0x2c15343ed8016))))) (q (q (q (q (w 0xfe60058508854f 0x148a1fec00b0a25 0x2c16e44538016 0x7e600581f885bb) (w 0xef222ec00b0f5d 0x2c01b43bd8016 0xc0e0058302806f 0xca0d4c00b0351)) (q (w 0x2c1dc40338016 0x2600580088773 0x95223fc00b0a39 0x2c02e42558016) (w 0x121e00585a280bb 0x153221dc00b0875 0x2c00844898016 0xece00583b28023))) (q (q (w 0xb1200ac00b0029 0x2c0ef42c58016 0x122e005851683bf 0x1042009c00b0025) (w 0xb5417d400b8016 0x1046192814d0446 0x28b2258c67f0525 0xd2c5c644e9840e)) (q (w 0x151436b856d0bf6 0x141e13c83128697 0x65e0d281970359 0x1f14643813901e9) (w 0x172412089508a13 0x11ac199815d060a 0xe141c0895c8a27 0xccc23b815c8703)))) (q (q (q (w 0xe241c043338c3a 0x1d8c1c384328703 0xf3c3aa89e90d56 0x57412084ce870b) (w 0x940f8415d860a 0x846253821083e3 0xbd410b82ef0731 0x217c4b587c085df)) (q (w 0x85c1b042f58896 0x702182c3250822 0x313c5db43258446 0xbfc10b839086c3) (w 0x160439a42fb85f6 0xe1e1ea8497099a 0xcbc27881b70215 0x1daa031c3d700c6))) (q (q (w 0x1324172410b89e2 0x24b2172c1410896 0x68c1b581870e0e 0x88c0764389835a) (w 0x11d407e86dc8723 0x252401a88b481fb 0x24bc1a3894c8733 0x6c48289450372)) (q (w 0x12ec11185668373 0x112c4a943cf835a 0xc4a23ac5ef0546 0xd1c400449784ce) (w 0x132640688091026 0x238a266c2670fc1 0x2404483880305ea 0x20b40668a1a85eb)))))) (q (q (q (q (q (w 0x251c1c388f4899f 0xa8c22584911262 0x6c17982f50992 0x11d228ac5ef159a) (w 0x240440188e307aa 0x241417a846b0c3a 0x4a44a242f5920e 0x2b3400d846b0a2a)) (q (w 0x4a663082f305ea 0xd1c121c2670485 0x1fec56682f302d2 0x145613387dc88eb) (w 0x133a23acc6108ea 0xaec16a44cf964a 0x133217dc2fb0716 0x4f417a447588ea))) (q (q (w 0x4a217ac8030fbe 0xd1c3f8412988ea 0x32643f587dd0a2f 0xbd42648129027a) (w 0x11d4566801b05e6 0x5d445c4129899a 0x310c13387cc85eb 0x11d6313846308da)) (q (w 0x258c4f48a69137d 0x1274646873305b6 0x125c27584751436 0x1223ac3d50c4e) (w 0x84c4b189e9141a 0x1f5c3998737041e 0x10fc133849f175a 0xf545c0805d0ad6)))) (q (q (q (w 0x34c638420f89d6 0x90c10784631436 0x2b340b487fb08ea 0xbea107c12905e6) (w 0x32843eb87cd04ca 0x4bc09e81410262 0x4a45668673041e 0x1ccc60b805c841f)) (q (w 0x181c50d887d08c6 0x13ac19786270ce6 0x2034109c0d300bb 0x5a400d88090f96) (w 0xbea121cacd05e6 0x5143f987a904e2 0x90c0978a3b0266 0x2b34339820f0f96))) (q (q (w 0x83e26685150252 0x12c2121c2f30d39 0xa8c225809704ca 0x25e30382670fde) (w 0x2b3404b826718e1 0xe1c2318486812f 0x17bc151844b05b6 0xc4c3f787d70f9a)) (q (w 0x4bc09e81410262 0x83c1218129012e 0x146a04bc7fb159a 0x19fc3f987a905b6) (w 0x4bc51d8133028a 0x1840568a348253 0x25c13387ca841f 0x10ac06484cd0a2a))))) (q (q (q (q (w 0xb6c1014097959a 0x31464689d9090a 0x25ec21e89748193 0x95c4ba42438ada) (w 0x18044f4897b1572 0x5a448242a38ada 0x38c36082f882d3 0x11ac41282ef019a)) (q (w 0x1a2c498830507f2 0xf5415e845f169a 0x23a44978313115a 0xbbe0b4801b1216) (w 0xfe4184847b0c41 0x20f44c182bd08be 0x26aa1c3c169068e 0x4bc0a9861b02de))) (q (q (w 0x117c34583f90c9e 0x2394479846b057a 0x133a0a9c169070e 0x117c1fc8305025e) (w 0x1fc44ce88f5057a 0x5a40a98917129a 0xbd4454415385de 0x54e0b4801b02a6)) (q (w 0x23cc41583930dc5 0x2d34182883d0fde 0xb7455f42f59336 0x4cc3b1881d0b3a) (w 0xf54303805d10fa 0x1f5c0698627065e 0x117c4c087790a86 0x22a445288b709da)))) (q (q (q (w 0xbbc0a9899b05ea 0x2b340b480970036 0x176566842d05e6 0x1720a9cacd0a0e) (w 0x2d343f8427984f2 0x1f843ee87ef068e 0x5a404b815304f2 0x1f5a0a9c2f3159a)) (q (w 0x1740a9827984e2 0x45a02ecacd085a 0x209c097816f019a 0xaf418283f9035e) (w 0x251c23582710d16 0x1a2c5598b4d0c56 0x25141a4832f08be 0x178448888b30fd6))) (q (q (w 0x25c00d805d1256 0x98c1798acd02d2 0x1314053405d8d66 0x1874219859d03b2) (w 0x11cc275832f0ada 0x1c0c3c5830908ee 0x1b400c40a78ec6 0x34c50d407180e2)) (q (w 0x51c4e483c6819b 0x19fc03e415389d6 0x2b343f887d70f9a 0x11b4235846304c6) (w 0x99c3f080970fbe 0x25a442d407d85e6 0x1c845a1821512b6 0x14340c586e9026a))))))) (q (q (q (q (q (q (w 0x187c35f8a1b0826 0x2ac18c831701ae 0x151414087cd02a6 0x19fc3f183050946) (w 0x1f9c39387d70962 0x181c30083d5065e 0x6c3f283470fe2 0x6c4c9809d04c6)) (q (w 0x1f7c2f78097159a 0xbcc13387e100ba 0x994566842d00fa 0x2b3421582670fd6) (w 0x1f630384b080bb 0x329a04bc14f05f5 0xf940064135858e 0x6be24b8acc801b))) (q (q (w 0x25ca0ecc2b11799 0x1fbc09ac491026a 0x8bc01987cb03b2 0x2b3402e835d0fae) (w 0xbcc13387df08d6 0x2b3434a87d6842b 0x1daa158c26700ba 0x45c3998ca304be)) (q (w 0x4bc3d383d7158a 0x11ac1978255012e 0x4d43f780330f96 0x139411780330f96) (w 0xac410a87e30fae 0x2b3402e87f108d6 0x99c3ef81af0c02 0xb40c2403385e6)))) (q (q (q (w 0x6940d581d903a6 0x9844b381870fde 0x1ca412086f30f46 0x8e464682d10826) (w 0x6c3eb8695045e 0x18043e6805d06ba 0x2b343f8846b0626 0xcbc17982670fbe)) (q (w 0x99c3ef83130066 0x9941318acd05e6 0xb6566805d076a 0x1ce41618bfb0931) (w 0xd64381870913d2 0x17c3d3844b07ae 0xd2401b814f0f96 0xce097832f09e2))) (q (q (w 0x7ba016c2650059 0x264a01bc46508d2 0x22a016c267005a 0x9a40168acd04ce) (w 0x15cc2378658805b 0x16c012885480bb 0xaec16a843a80b7 0x149202fc38b055a)) (q (w 0xd4453408b891a 0x85c1924097920a 0x1a1416d8aea826b 0x6be01a87ee830b) (w 0x241a0e9c2270f4d 0xf448a41d98c96 0x2cf437586da842b 0x14aa113cc9f11c2))))) (q (q (q (q (w 0x2fec085423988b6 0x23da085c9e91572 0x172c5774097812e 0x25e01e809684ab) (w 0x11040f3832b03e9 0x4fc11341e7887e 0x704016851e827f 0x2dc28c838d06f6)) (q (w 0xb430884a70a0a 0x7d61db8018816f 0x6940d680450ab2 0x5e41b2822f07c6) (w 0x277c00c4227805a 0xe545f683cf0a72 0xdac10880a906fe 0xb40bc8611094e))) (q (q (w 0x986347845484bf 0x1504370813f0391 0x25ec2b682a10b26 0xa343c2873b0ef6) (w 0x75a09fc3d50f06 0x19143d841c986d6 0x1ba131c23f049e 0xb4131406f831e)) (q (w 0x98c0eb817e84c7 0x2ea430884a70422 0xb41fb817909be 0x98e10b81c083af) (w 0x9960c989df0b4d 0x86c0c7806b004d 0xb41304027805a 0x2eec131834484c3)))) (q (q (q (w 0x100c06e841f0a4a 0x82c4d587cd08c6 0x9441d484d107ee 0x103c124823d0bbe) (w 0x5e413087eb07aa 0xb43f284230fba 0x100c5dd82d484c7 0x4c411687cd05ee)) (q (w 0x57c3e5812f1942 0x5e412485df04a2 0xefa133c02d081e 0x184c3f28263027e) (w 0x57c3e587e70e4e 0xb8c00b87f10be6 0x5e413081d70fd6 0xb413384230fba))) (q (q (w 0xc2c26883a90392 0xb4207817904a2 0x132c0d787e104e6 0x10c47f41af8d1a) (w 0x63c3b481a308c6 0x1fc0e08543042e 0x8f42ef84d11776 0xb40bc840f0492)) (q (w 0x9d40d740438806 0x1fe346803d022a 0x10a0d7c409179e 0x1a44068894b0ada) (w 0x250c1ea83f7125a 0x236421188f104c2 0x93c21282510182 0x10e0168179081e)))))) (q (q (q (q (q (w 0x2642068c35f0b55 0x1fc406887eb068e 0xd7c21589e30fc2 0x22d20e4c01b0fca) (w 0x4f413682710086 0x1fb44a4815f101e 0x244a021c02d00fe 0x9b402188b5006a)) (q (w 0x10e03f89490fda 0x9b413880931169 0x24e03f89490fda 0x75e48980350af5) (w 0x14e4268826511b1 0x24c21788b5086e 0xdac10880a904da 0x1fb42538acb02f2))) (q (q (w 0x24e016807f1292 0x24c02184950861 0x75c016807f06aa 0x10e03f87ed1292) (w 0x9b44a28227116d 0x10b40b488f3068e 0x24bc41e87ef084a 0x1fbc13880430036)) (q (w 0x10c03e83a28127 0x9c4049894d0fde 0x7240b440938fde 0x2a60498043035e) (w 0x1ffc4c983090fd5 0x1a2c212801d08d6 0x1f8400d87e500fe 0xb402180930856)))) (q (q (q (w 0x2ee203fc0a90ec2 0xb4054807f04d6 0x103c2688c2880ff 0x5d445440a9805a) (w 0xc00d826d02eb 0x10b40b489e30152 0x5e4212835f01a2 0x1fc02180930856)) (q (w 0xe03f8271005a 0xaa021c4cb0fd9 0x10dc1e784d113be 0xdac108837f072a) (w 0x2fc0f3402b894e 0x5841c187cb039e 0x11ac288810d0236 0x25a42f487e70c3a))) (q (q (w 0x1cec3bd897b0efa 0x74a03fc02d0f0a 0xba41038101174e 0x10fc22082fd023a) (w 0x73c05f81d1029a 0x1a6c13e82c70f96 0x1444086811b00ba 0x1c9c31a849508d6)) (q (w 0xb8c2ff861d0caa 0x29f43e687ed0fce 0x12f202ec02d0fd6 0x18d41b582110a06) (w 0x24e01681790006 0x63c054c3a903e9 0x8bc0cb83e3034a 0xb40bc80b706ca))))) (q (q (q (q (w 0x1c9c09f8ba4816f 0x10843f040d18bfe 0x97c25287e501a2 0x108c3ee80b70fd6) (w 0x1f2c3f380030c6a 0x2de01681791122 0x6940d680450151 0x5e41b2822f07c6)) (q (w 0x18d401540a9805a 0xb405481790006 0x1e64151877a8057 0x4343f084290fba) (w 0x1fac01587e506a6 0x1f2c05b87df0152 0x9bc2e681791122 0x1f9c3f685e904e6))) (q (q (w 0x2de01687270006 0x3f2068c4290fb9 0xb0207ec3f3088a 0x92a080c0d7026e) (w 0xbdc14a822903c6 0x19d43e682db029e 0x1e1411689690e76 0x112c30a81650efa)) (q (w 0x5c3ef85e90e4e 0x1d208dc02d0f96 0x17241ac8021082e 0x1aac07e843308f2) (w 0x17c43b986f712d2 0x3243be87850f9a 0xcbc3cc83fd0016 0x1f8406886850852)))) (q (q (q (w 0x1f941a987cb0236 0xac3ef88910fd6 0x173400b81790152 0x1fc42f482730bf2) (w 0x12ac05b87e70fda 0x8601687270006 0x2bc1b380b10339 0x1d611f80828057)) (q (w 0x301a041c02d1121 0x119c0ad40a9815e 0x26ac21389750b3a 0x2de393861d0ada) (w 0xca4026807908b1 0x20a416d848f06ee 0x23c434880c50196 0x1d60168074809b))) (q (q (w 0xf8c0d68c270349 0x5e403a8365045e 0x277c1e74079805a 0xdfc0bf839509a2) (w 0x129c1b582110126 0x5e403a80030c6a 0xa3405b4093805a 0x1ce43e2820d12f6)) (q (w 0x37c1dc8bad0e66 0x4f4225856107aa 0x24dc31a89130d36 0x250c2b68655101e) (w 0x20c0018421005a 0x23c44a1869102f2 0x1e4049892d06aa 0x9d4138826d116a)))))))) (q (q (q (q (q (q (q (w 0xbda05bc02d0042 0x13641e182c70606 0x68c2df8187014e 0x8b410083b90712) (w 0x11ec22c88291332 0xcbc1a383090e06 0x2dc48180d30546 0x1d449b87270006)) (q (w 0x23c44a1869102f2 0x24c496860306aa 0x9c413688b500f2 0x29e016802104ea) (w 0x94418e8437097d 0x1bbc07a8315015a 0x7f457140b7805a 0x94429f822905b2))) (q (q (w 0x14429640c5805a 0x68c06280c111b2 0x2dc02a8c87045a 0xfdc34880750f12) (w 0x1ab41ea844b0c1e 0x1cdc506804d0e7e 0x1084489813d01be 0x23c40bc8083101e)) (q (w 0x1e44a180930006 0x252c138826d116a 0x8413a8355014e 0x168406740b7805a) (w 0xc8c1b68369063a 0x138c0e040c5805a 0x63c114830b0afa 0x236402a822d0346)))) (q (q (q (w 0x2b406080f50a12 0x13405b8323018a 0x1cfc39b86ad141a 0x183c489813d01be) (w 0x23c400183f70842 0x250c03a809306aa 0x5e4041880f00f2 0x252c138826d116a)) (q (w 0xb40108275014e 0x1c042df8276809b 0x25a44b18a0d1622 0x37c39a87330e6e) (w 0x94205bc32f0306 0x1c0c05684d30566 0x321c22c83d9146a 0xff400588290f8a))) (q (q (w 0x24dc05b89130d0a 0x31601688f1065e 0x2e01686850015 0x4e409e87c51226) (w 0x13448180d3018a 0x203c30180a71296 0x20c4a18691125a 0x22d40bc80790126)) (q (w 0x9b4138835511e2 0xc393802104ea 0x11400c4021805a 0x8bc0d681a507c6) (w 0xb40bc807506ca 0xc8c5f684ba808b 0xc31a859b063a 0xaa4245404d805a))))) (q (q (q (q (w 0x85c245407985e2 0x154c049c2a90452 0x1d445383e30032 0x840bc842506be) (w 0x8f424440a7805a 0x7440be81210a52 0x8433f80bf1122 0x9c02640c9805a)) (q (w 0x4ec0a180bf0572 0xf8c0bc80750032 0x9e016802106be 0xae4157821b0915) (w 0x6dc39940cf805a 0x1143eb411d8f82 0x1f7403e8516826f 0x84189842d0fae))) (q (q (w 0x56e4c880208287 0x1f6459807d128d 0x22a20b0c42d0041 0xf8c21580190126) (w 0x5e41af80750aa6 0x462049c02d0042 0x1f2a08cc021084a 0x11ac3f582e5019e)) (q (w 0x13a20b2c32f068e 0x130422581970a86 0x2741ea87cb0d4a 0x1343f580bf080a) (w 0x1f740b287f1076a 0xc17186350fca 0x464216801b0c0a 0x9c1f180750032)))) (q (q (q (w 0x841af81790aa6 0x9ac136802d092a 0x9c45b88020804f 0x1faa04ec027014e) (w 0x27401381370286 0x32344348966814f 0x1e9c34a83b90f9a 0xcbc23580630fae)) (q (w 0x3c26b80690fe2 0x8418980030b2e 0x1ccc428400f805a 0x1f3416d84870216) (w 0x112c08e846308da 0x1f5c33f80c90f96 0xf541a387f10c0e 0x58425b815b0fd6))) (q (q (w 0xc4c0538189001e 0x27430280270006 0x173a007c0210036 0x34c23580638896) (w 0x22e451d87fd065e 0x135c0678069115a 0x6c0018597008a 0x10b404e800f004e)) (q (w 0x5e403a80190aa6 0xb4010835f07c6 0x18e09e8062808b 0x2a9440680d308d6) (w 0x6c001892b00fa 0x2740078409004e 0x11402680bf085a 0x840bc835f0aa6)))))) (q (q (q (q (q (w 0xb403c4069805a 0x1ff406980b680f3 0x22bc27688ad1476 0xa4c0348079114a) (w 0x13405f8405189a 0x154c1f18019008a 0x5e41af842d00ea 0x181401387270006)) (q (w 0x27400780210036 0xe0078271005a 0xc010842b1401 0x24c55085e2801f) (w 0x2732001c003001e 0x4cc105400f839a 0x1f1c1dc882a8043 0xb41244027805a))) (q (q (w 0x136016824c808b 0xaa2034c02d0241 0xb41594075805a 0x1f6016825080f3) (w 0x2e2049c02d017d 0xb4060409d805a 0x2e6016823e814f 0x8f205fc02d02e1)) (q (w 0xb412340c1805a 0x33e016840e8193 0x8a2085c02d0571 0xb41734119805a) (w 0x40e0168102823b 0xc7a090c02d0615 0xb41ad4137805a 0x56e016836e8287)))) (q (q (q (w 0xeaa0b0c02d0739 0xb41e54165805a 0x5e601681bc82e3 0xfaa0bec02d0781) (w 0xb4206417f805a 0x6f60168442835f 0x31920e4c02d0985 0xb426841cf805a)) (q (w 0x3e601680f883a7 0x14020ebc02d1771 0xb405a41e3805a 0x79e01683ec816b) (w 0x114a0b1c02d02c5 0xb40af41f5805a 0x7f6016853882bf 0xea2000c02d0001))) (q (q (w 0xb414e420b805a 0x846016853e841b 0xc0a10dc02d0779 0xb40514227805a) (w 0x8a601682b68147 0xee2086c02d0219 0xb40e8423d805a 0x26016800883a3)) (q (w 0x69a11fc02d08fd 0xb42be41a7805a 0x9260168624848f 0x13e20f2c02d03c9) (w 0xb400e424b805a 0x936016839e803b 0x5da127c02d0a51 0xb40b94177805a))))) (q (q (q (q (w 0x46016801082e7 0x892128c02d0589 0xb40ef4225805a 0x97e016848a83bf) (w 0xd1204fc02d013d 0x744034402d805a 0x99641e894884c7 0xc02133c64d1205)) (q (w 0x7440aa83b30722 0x163419f42698d0a 0x9be076866d0cd6 0x3604c83e10019) (w 0x10c13682751169 0x274053801884ef 0x29c0bb804c813b 0x12744d4827c809b))) (q (q (w 0x53416a82f68527 0x275459c414d83a2 0xb444ca84df13c2 0x63c0a687cd08e2) (w 0x6406081c1042e 0x1a40de824d0fde 0x57c0b9817703fa 0xc049808303a2)) (q (w 0x19443478564853b 0xa8600180cf02fe 0x88e11181730345 0x18ec30d843f02fd) (w 0x25ec39d868f0cba 0x2e7c3bd87850fd6 0x108c10e87dd0c2a 0x1f3423882d10262)))) (q (q (q (w 0x1f2c3f185eb0be6 0x2732098c003053a 0x18fc46281c30082 0xb1c16a83d5168e) (w 0x8b410d82f70fd6 0x9f456287a7029e 0x25ec06787e70e4e 0x18543c2873b0ef6)) (q (w 0xc2f987e30bd6 0x8bc34782f88083 0x5cc16a41c3819e 0x1f2130c2610386) (w 0xa8e00c827d82ee 0x1f92105c1fd0416 0x10409f8463061e 0x8743ee87eb0c2a))) (q (q (w 0x82c098842304c2 0x1c9c2f987ef019e 0x1f8c2f583f70fce 0xc14e87cb05c6) (w 0x1b40c785c28083 0x153c23381ec8263 0x11f431c81cb0fca 0x25ec105814f045a)) (q (w 0xa6c3d3896913d2 0x1df43bd8295054a 0x1f7430a89fb06a2 0x3a43e68423043a) (w 0x1f2c020861d0896 0x1f8c3f385eb053a 0x10600185f30e4e 0x5cc34d822f0299))))))) (q (q (q (q (q (q (w 0x5cc0cb413f8822 0xa7616b82d50397 0x29e00c80a704f9 0x10613b82750081) (w 0x4fe04181d1027d 0x98a13ec1fd0545 0x7f405342638126 0x9cc020850e814f)) (q (w 0x1b40c985c28083 0x70c018829c8547 0x10408a429d845e 0x30409881c08083) (w 0x744131827d02e6 0xe5a08ac0930106 0x108c0a1811f02ee 0x3dc21f80930106))) (q (q (w 0x32c16887f911ba 0x17fc3f6813308e2 0x20a207bc00303a2 0x244c32a80f7027e) (w 0x25b40ca411f9292 0x1422098c5ed0a9e 0x1b840a786a904b2 0xb3c2a886ad05ee)) (q (w 0x25bc39f82c7059a 0x24dc46b854711ba 0x17fc49085ed0c3a 0xe422587ed027a) (w 0x80455d41958006 0x9f61e183d70f8a 0x119c18781ed1259 0x24dc46b819508c6)))) (q (q (q (w 0x4f422588f10262 0xc490861d0fda 0x118c63483ee8263 0x24b41a0830f0326) (w 0x25ec09884df09ca 0x1ccc152829b13d2 0x29c13e863d0c8e 0x24842f6861d03fa)) (q (w 0x112c3f6813d0bfe 0x4c600188f107ee 0x24401480db0255 0xf5c23187c5029e) (w 0x191c21c82d70786 0x4c414a811900ea 0x17b430e842311e2 0x4f42b0822f1242))) (q (q (w 0x47c407844b0fda 0x250c00189491226 0x3dc18288288053 0x1e5439d8c5280eb) (w 0x112c11e83390f8a 0x1a6c03a880f0ac2 0x248432a80290b2e 0x244c4a4861d0fda)) (q (w 0x1fb448182710006 0x2c2a014c2770082 0x21c1e187c5045a 0x1cec09380e318de) (w 0x19743d287a30d9e 0x1d63f680cb05a2 0x2ca043c15f0051 0x7ec2b581e7087e))))) (q (q (q (q (w 0xfa417081ab0b6a 0x8bc32a803100e6 0x70c16382610d1e 0x11441f0808e8167) (w 0x32047c23908b6 0x194c0ff8629010a 0x1ac04782a702fe 0x33c05382e1000e)) (q (w 0x9840e1868f045e 0x1954130821b02b2 0x197446280ba810b 0x256c4bd84a10242) (w 0x18441a0819309ba 0x15d449687350e66 0x38c02482930ad6 0x319c1ea84fb0042))) (q (q (w 0x17fc168842311e2 0x248446b8655014e 0x1fb4407813d019e 0x20a423880851286) (w 0x22a010c0031226 0xfdc2018239037a 0x15d42b9800e8093 0xc5c2a18769095e)) (q (w 0x171c31183110ca2 0x1cd44ad861b0b76 0xf5424e8739051a 0x23e0568508801f) (w 0x64c26e824d04b2 0x15ac308834108fa 0x19744d58659125a 0x1ccc356897b001e)))) (q (q (q (w 0x235c24e82930e7e 0xf5409e8921126e 0x29c024842311e2 0xd3407a400f8006) (w 0x1ab44f480c709b6 0x1dbc3b180ad167e 0x167439783170632 0x19442a18b7512ba)) (q (w 0x128c1ea861b0b76 0x107a05dc0030ada 0x174c09a808b005a 0x150c19a86510506) (w 0xb618780dd019e 0x1d8c4f482571581 0x6cc016859d052e 0xc3c496856d0176))) (q (q (w 0x3c231846708de 0x23c463383d50092 0xfdc0538423000e 0x33c490893711ae) (w 0x17fc4a187ed027a 0x244c04280210006 0x203c13b80291206 0x1fb41388041010e)) (q (w 0x3e21280078082 0x31c5294021820e 0xc6435681bd0dbe 0x1cfc14a82a50536) (w 0x18424f86470dde 0x208411e87bd07ae 0x200c225813d01d2 0xebc2ec82630366)))))) (q (q (q (q (q (w 0xeec48084e50d2a 0x99c45f80210fbe 0x23dc30e88fd0c26 0x23e400381690bda) (w 0x20a014c003001e 0x1d94401895b18a2 0xf541a5859d0896 0x13842b685450e3e)) (q (w 0x23e447b85ed0052 0x84007816904ce 0x1e00180070c26 0x1c00782710fbd) (w 0x3e29087ee800f 0x1db40b280c90349 0x193c118840100ee 0x13bc21f83c30f4e))) (q (q (w 0x328c399849b093a 0x264c02687e50276 0x174c2eb85d90596 0xd740618687039e) (w 0x1c309801b08d6 0x1fbc3f5800302be 0x9b40e7402184ee 0xa413688b28053)) (q (w 0x8613b80210746 0x2e143f1803b0fc9 0xc00d800708d6 0xa601082770fae) (w 0x2f5412e83cd0ba1 0x1c243d18b7307a2 0x1c84392824112b6 0x26c429981bf031a)))) (q (q (q (w 0x10b445284e5065e 0x22bc45685ed0946 0xa4069826d1156 0x6c003846b0bfa) (w 0x1c9c010861d04ee 0xf445b40218006 0x1d840104029916a 0x82016c02109ee)) (q (w 0x73c45b403b84d6 0x106016803b1166 0x5b4440860b06cd 0x1d0c4d882410d42) (w 0x6dc0c487550e06 0x139c251846b1076 0x6ec2bb8049865e 0x22bc450842d114a))) (q (q (w 0x6c45684e70bda 0x10401d80031156 0x860168021000e 0xa7410d80b302b1) (w 0x2522016c00708d6 0xa8c016403b8e96 0x33c34780a70cde 0x102408a822f0076)) (q (w 0x722016c007001e 0x9c400740418d1e 0x841a4881f005a 0x1c2048431000e) (w 0xf7c0398ca0805b 0x82c14a81190d7a 0x112c0868b390546 0x1f9c17181150f96))))) (q (q (q (q (w 0x1dea039c0030bd2 0x7a403f89950e82 0x17a403987dd043a 0x17f43f687e30fd6) (w 0xc39382e308d6 0xa1415283a080e7 0x25c446e8b5f0b9e 0x4f4225818306c2)) (q (w 0x17b430e846b0bfa 0x1fe08a843080ef 0x248403b8943101e 0x1cc0698275126e) (w 0xb400384090e4e 0x2a74016c0030042 0x1f2016c02d04e2 0x62430f407382e6))) (q (q (w 0x17c0f187cd06ba 0x2b1424d87a7087e 0xbe41638ca30e66 0x86c05187cb025e) (w 0xc4c23580cf0082 0x10600186950fc6 0xd7435381b10395 0x15ac2bb8049045e)) (q (w 0x1043f785ed0376 0x13943f387270036 0xc34a87e30626 0x6f2020c3bb0fd6) (w 0xd7406781e30806 0x247c4918049875e 0x1d14227405f8006 0xcbc25184e5022e)))) (q (q (q (w 0x92a042c92f0726 0x45a043c1e30806 0xcbc09e823d17c6 0x21c4978811010a) (w 0x8bc1ae85d904c6 0xd2400d8695075e 0x1e8c14781ae810b 0x95c2e78241087e)) (q (w 0x2a944d8813d037e 0x25140af892b101a 0x17f4204805f010a 0xeec1a4801b08d6) (w 0x104138804101a6 0x2160ee844e80bf 0x84016805f000d 0x201c197806280bf))) (q (q (w 0x26c2031c0031232 0xcbc25184e5010a 0x1dc40440858006 0x98c0318085124e) (w 0xebc117835d0bb2 0x18d400d846b0d2a 0x2dcc1e883cc80c7 0x8dc4ad87090dca)) (q (w 0x63413187210e4a 0x26c440681bf0a66 0x17b455284a309ca 0x24cc48f892b00ee) (w 0xd2423585fd0812 0xc30e872701a6 0x21c1388062810f 0x10406983bb0036))))))))) (q (q (q (q (q (q (q (q (w 0x84016805f0e4e 0x20d44914021800e 0x264a016c0031242 0x843098007068e) (w 0x10613b801b0fca 0x104136842d02e9 0x6c0108597000e 0xd1c3f2404184ee)) (q (w 0x17e309801b1326 0x18e27085fd02b9 0x6aa043c42d0331 0xa7c5ca408b8432) (w 0x281c3a885991582 0x17f418882330f3e 0x1d0c270856d08d6 0xc6c07a40a3888e))) (q (q (w 0x1bec11680a30046 0x11245e087130f8a 0x1b14399806d087e 0x144c22388f10442) (w 0x11ac1a3856d09c2 0x24dc46b80cf014e 0x4f42fe80d30306 0x8e01e815f101e)) (q (w 0xda4315843f0541 0x15ac54281350442 0x1b419d81ab0446 0x28e0c9865506e6) (w 0x166402d83191365 0x258c5068307082a 0x1cd4399873712b6 0x23c41ea8c67093a)))) (q (q (q (w 0x34c011892d0146 0x29c2cb846b0bfa 0x203c09e8937019e 0xec001803d02be) (w 0x1c204800f005a 0x6e2011c0410042 0xb62cb84090caa 0xbe402981ff02c5)) (q (w 0x61c21f83290346 0x18c116852701c2 0x132409186370c76 0x10b40b888e70f76) (w 0x1a2c0af80a703fa 0x1ccc5e0802d019e 0x102432a8347088e 0x34c00d859708d6))) (q (q (w 0x952016c00300be 0x10542cc82cf00b6 0x258c2de8a0d060e 0x1cd4399873712b6) (w 0xf54196849d0526 0x30a40c188e909be 0x4dc4048c99085a 0x249c067868b02be)) (q (w 0x34c016892f1232 0x165c23585fd0e4e 0x8c001805f0036 0x9c40208021000e) (w 0x3e003800f0047 0x84007802300bd 0xa3402e400f800e 0x1dec3c1896912f6))))) (q (q (q (q (w 0x1f8c12d84f30efa 0xc2cb85fd0fda 0x1c409980748047 0x74409f80b51052) (w 0x24dc4908077101e 0x11ac2fe865504ea 0x8c069861d0c6a 0x1c9c0038021001e)) (q (w 0x102421880030082 0x3c0118271000e 0x8e00380210082 0x24641a3842d11cd) (w 0xec2016c0030036 0x1e2c1ed853d038e 0x6cc22389970c66 0x202c404819b09c2))) (q (q (w 0x1514393861d08d6 0x16e2238c3680a7 0xf544b389a901c5 0x53402d88e9104a) (w 0x5cc060842d026a 0x14c041826302d6 0xb42f685451706 0x34c00d861d08d6)) (q (w 0x17c13882e300be 0x84003800f0046 0x86500800f8082 0x8445482710091) (w 0x244c48a87e11222 0x8e0078007042a 0xd9c1e888710339 0xe1401c86ab0482)))) (q (q (q (w 0x29c23b84730eaa 0x6641848343065e 0x4dc30c842d11ca 0x844548983019e) (w 0x8c2cb856d09c2 0x244c00d890b0946 0x1f844848215122a 0x3c48688c3000e)) (q (w 0x3c50240238006 0x3c2878912805b 0x3cc0ee8a6e8083 0xc272832f13d2) (w 0x16dc41884068093 0x2b41e18315023a 0x1c0c07a835906ae 0x4e403080490d8a))) (q (q (w 0x2014411823d0f7e 0x1764042826308f6 0xebc117835d0bae 0x18d43f080d304e2) (w 0xcbc48886950046 0x6c48584e5000e 0x1041dd800f1212 0x143a016c003005a)) (q (w 0x102c3b84041801e 0x90c1908ac112ea 0x18742fe89e912f6 0x15b425180230bda) (w 0x244c00d890b09c2 0x34c01689090082 0xc003800f0fc2 0x201422282888093)))))) (q (q (q (q (q (w 0xa2c1c0816b0106 0x1d8c36b8acf086a 0x22a4024878b0e86 0x243446181b30042) (w 0xccc2a285ed0c3a 0x15b42518023000e 0x244c00d890b09c2 0xb400789090082)) (q (w 0xc3f140078006 0x10ac490400f84ea 0x860018007001e 0xf72011c0790b81) (w 0x1a640aa81d1043e 0x74481402d845e 0x5442108006803b 0x872020c0070856))) (q (q (w 0xea024c0030852 0x102424a803b812e 0x16e214800680a7 0x10a02ec5e502b5) (w 0x10ac021c2e304da 0x2dbc3e6405f800e 0x1c2e68049047e 0x12600387ed00a6)) (q (w 0x14c014803504c9 0xaac3724029892a 0x63407e83d116e6 0x1c84381874304a6) (w 0x106426989b10a66 0x1c25184e5065e 0x17b430e85fd0812 0x23c406989370042)))) (q (q (q (w 0x1a2010c04108f6 0x1e9406086ad011e 0x160c33181190382 0x77c35381570ad6) (w 0xb44010892d06e2 0x203c414802308f6 0xb411f822f00b6 0x9d445a80d30d32)) (q (w 0x195401486350c3a 0x1c9c0038aa10bfa 0xc020805f0092 0x98a010c0070856) (w 0xc0e8845700ba 0x86010881a8047 0x84014c42b000d 0x1abc36980be8043))) (q (q (w 0x102024c025006b 0x1c029827f09aa 0x2fda029c6130082 0x17602080210ae6) (w 0x2d14011c4290045 0x9ec53e87d70f96 0x10400384950fce 0x25ec010872700a6)) (q (w 0xb8c34b40638ef6 0x43c08881c480eb 0x185203bc0410042 0x554011406380c6) (w 0x17f413a80628047 0x13cc02985e90082 0x14e0108075001e 0x14c003842b0731))))) (q (q (q (q (w 0xb4c0248a7e80c7 0x69a024c0210ada 0xa5c3ce8863050e 0x81c17b82c712ea) (w 0xa6c15289990092 0x1c24a829500ee 0x17b445a89370e4e 0x128c02083330a8a)) (q (w 0x8449084e10366 0x14c02f80630c3a 0xd3c38740498006 0x1e2c3c8825d13d2) (w 0x2b3c0a5819b0e9a 0x15b427084a30092 0x187402085fd0042 0x18c02989210bda))) (q (q (w 0xafa024c00300be 0x1f141ec85090ad6 0x80405688f109ba 0x4840e98071008e) (w 0x840b9822300fa 0x12e2023c19300a6 0xcec19488f1190e 0x1f140c9802107de)) (q (w 0x2ecc32c407580a6 0x256c0d3897b1602 0x167c16787650ec6 0x67c03a856b13e2) (w 0x1a402280ad02d6 0x4d43e280c10272 0xb5417b8207045a 0x24dc30e85fd008e)))) (q (q (q (w 0x15142f6804101a6 0xc01080531242 0x21621488f080eb 0x20a403a808f89ea) (w 0xa9405381fd1332 0x125414a80770536 0x1fb403187270042 0x203c024892d1242)) (q (w 0x1c02f88b50046 0xb5203ac00300a6 0x29c0fe82f7008e 0x14c0038023101e) (w 0xc5c18c80a8808f 0x321c556850900ae 0x2443e2842911e2 0x1742b58473040a))) (q (q (w 0x17f40038ad717aa 0x248449b80210082 0x15e001819100a6 0xc1c04880b10a11) (w 0x842b58657040a 0x23c449089370bfa 0x176001804100a6 0x89c04880a50401)) (q (w 0x118c1e183d90f8a 0x23c402e86590b3a 0xb5c072805700b6 0x11c08c80790322) (w 0x151430e80410bfa 0x8c40780211242 0x11e0018053000e 0x16943e283d90109))))))) (q (q (q (q (q (q (w 0x1c0238207045a 0x8402989210a8a 0x2664414808f0006 0x28343a3828d14fa) (w 0x1e4c356896312f6 0x2b3c3cb878b0f22 0x203c024892d00ea 0x8400384950046)) (q (w 0x34c49080630e4e 0x14c45a80410fda 0x2a84014800300be 0x5c3f84007800e) (w 0x2bba010c0070fbe 0x172c42a8b97003e 0x3ec18c87750b7e 0x49418385c5082a))) (q (q (w 0x256c4b18a0d051a 0x1ccc39b87390d9e 0xcb40c1873f0e6a 0x35c164846d1792) (w 0x7e0a083d50c0a 0x215a011c0070fe1 0xa600183b500e6 0x39c33482390abd)) (q (w 0x189c30382df0b1e 0x100c01440418ce6 0x1f34020810303ea 0x4ec5e783d5003e) (w 0x57c33987e10f96 0x1f9c309842b0c4e 0x1fac00d87e509c2 0x10b43ee87e3076a)))) (q (q (q (w 0x25200fc0030086 0x70420380298b1e 0x1a40b985e50182 0x106303824f00fa) (w 0xa61088029013d 0x1d3c3b287870009 0x5ac09687050e42 0x10414a810b0052)) (q (w 0x8ac14087cb062a 0x2dc4080832f0f9a 0x6c3f284e10946 0x1c9c00f87ef0fc6) (w 0x10b43ee87e107aa 0x8c1da87eb0c0e 0x1f2a002c0030086 0x1f8400280930456))) (q (q (w 0x7c3f7842d0fba 0x8c1da87eb0e4e 0x10ac00187e30086 0x63c04540058086) (w 0x5cc0bb81c10032 0x70200cc0c10172 0x169c0d6818f03aa 0x30400c807d03e6)) (q (w 0x1200cc01b041a 0xed448f400584da 0x7e0038003124a 0x8e0038c7d1295) (w 0x7dc0a381f10869 0x89411a40298a8a 0x94410582f900da 0x8bc34187dd0062))))) (q (q (q (q (w 0x178401185cd04ea 0x8940764041800a 0x94405382f900da 0x23c4341822f0062) (w 0x142f08041116a 0x9d401040318046 0x5ac2368b2e8043 0x256c4b187cd191a)) (q (w 0x1df43bd80110106 0x278412d85450236 0x1d2c3cd85970fc6 0x10e0018017007a) (w 0x5ac07c81050965 0x98c04180930bca 0x9d4021404789e6 0x5c5ae85cd0042))) (q (q (w 0x582021c0310046 0x1264a482290806 0xc00288b50046 0x256c4f4802880a7) (w 0xdcc39a8733125a 0x63c3e281ab0662 0x3b40e082990292 0x4cc1868071026a)) (q (w 0x2e406080a702e6 0x98c0e880831052 0x22d449b80230022 0x15142f680050fda) (w 0x24842cb88f100a6 0x407a40298006 0x28b434f86ad0412 0x232401c80ad0e7e)))) (q (q (q (w 0x1b64053807d01e2 0x2fc01a82950da6 0xcf4240802502d6 0x25a4441885315c2) (w 0x151409e82990896 0x89c17b40018bda 0x8b40a7823d05b6 0xf0c3e289eb1052)) (q (w 0x8c31e82b50f9e 0x112c00287ed116a 0x6ac1e9802e804b 0xcec0c983370ad6) (w 0xe9c053803900da 0x3fc2e48701052a 0xce424084df09c2 0x25a40008963051a))) (q (q (w 0x9439a87330e72 0x203c09e844b0532 0x14c2f685450052 0x108c5ae890301a6) (w 0x24dc49087ed11e2 0x1c9c01885970086 0x5c21840258006 0xa61a484950046)) (q (w 0x177c017c1730911 0xc613181d10106 0xb6c0d4807905f1 0x1e2201ac22f0d06) (w 0xfec2dc800d0102 0x88c028804f0096 0x29c0b3806b0382 0x2f42548247045e)))))) (q (q (q (q (q (w 0x8c3078005116a 0x232006c00307ee 0x106c20e806b031e 0x2dd4418872f013a) (w 0x1e2402683e50026 0x161c0c081f90bbe 0x564006811900f2 0x12a41238031006a)) (q (w 0xfdc04d80bd0c1e 0x22d401181790d06 0x70a006c003000a 0xdc4c2401382fa) (w 0x1c14381807b13d2 0x1f1464383d706b2 0xcbc49084e50692 0x7ba01ac003000e))) (q (q (w 0x1ccc5b98499078a 0x258c4ad80fd0ea6 0x11b44af87210e4a 0xd40a78829006f) (w 0x248425184e5065e 0xc003844b025e 0x5cc12f80a6806b 0xdc43d681b500f2)) (q (w 0x4c4a48035125a 0x34481807f101e 0x22d44a18179045e 0x8c00280290fda) (w 0xc1a484950e4e 0x4e0148024801b 0xc9c0ed836d0211 0x3b421f81490286)))) (q (q (q (w 0x5cc0bb8133160a 0x20a405c80c102d6 0x74404180931292 0x8c5a6801104c6) (w 0x22d43f689210692 0x22d2008c003000a 0x69a014c0030092 0x1ce4594828d03d6)) (q (w 0x1b9c2258a2d0e6a 0x4f40148545006b 0xf540118011101e 0x165c6338921126e) (w 0x10c400180050fda 0x941a4800d0026 0x11e43b9400d892a 0x1fc488401183de))) (q (q (w 0x42009c02304d2 0x1f9464680fd00f6 0x1f8c3e587cd0f4e 0x9d400180070e4e) (w 0x18543be877b13d2 0x2c11f83a5177a 0x7641a48b5d0a1e 0x1c0118ad5002e)) (q (w 0x1d2c00987d50006 0xf43cd80410b9a 0x34011801703b2 0x7ba008c0070006) (w 0x27a40798985075a 0x4e003832f09ca 0x6740c68089007d 0xf240f783670eaa))))) (q (q (q (q (w 0x14241e88359015e 0x1ec00986c50e06 0x32c3e2893701fa 0xcbc49084e5190e) (w 0x96001800711e2 0xb0c5bb818b06e9 0xd645d7887114de 0x9438287210e9e)) (q (w 0x10842728903065e 0x180c21488f1190e 0x2664407892d0946 0x2c1cc802d074a) (w 0x250c4898ad502f2 0x4449087ed116a 0x343938023000a 0x69a008c003000e))) (q (q (w 0x1f2012c969067a 0x11a014c29502d6 0x24244f2861515f2 0x2d34134879b0e96) (w 0xc01180170b2e 0xf6006850e805b 0xf601e827501a1 0x2bfa01fc29b06c5)) (q (w 0x323401f89cd08f2 0x940c284450f9a 0x167442d82090ad6 0x1e9c2f8877f00f6) (w 0x1f9c3f087cb0016 0x256c1a485970e4e 0x1dec4b1877d12d2 0x3c2a28783051a)))) (q (q (q (w 0x842f484ff0f32 0xbfc22e8014801f 0x121416d818514ce 0xec13a800e802b) (w 0x2d7401e85cd005a 0x340118005002e 0x214489400f8022 0x31200bc00f001a)) (q (w 0xcbc22c87051922 0x4e449085450bda 0x1f142cb8c670692 0xac07a40218006) (w 0x1ab44b18a4f074e 0x12b438687030b96 0x34c030813901de 0x8ec1fa86a28057))) (q (q (w 0x1b2419587091896 0x24dc2848a350d8a 0x1841a481391242 0xb600180d30f8a) (w 0x10fc08984fd013d 0xa4240403b815a 0x25a42a2803b10a6 0x1e41374029815a)) (q (w 0xe406c80a708c6 0xd9c381819d12c6 0x116201dc60d1896 0x11e4195830712ca) (w 0xc6401680af0076 0x17b449b80fd0056 0x165c63383490a8a 0x84496806107b2)))))))) (q (q (q (q (w 0x143f688b501a6 0x248403d895b0046 0x52015c0030f8a 0x244c34288291332) (w 0x560118005116a 0x2c418b832b0075 0x3bc1f38baf015e 0x1b1c382872101ea)) (q (w 0x24b430680150056 0x2d7448180d30042 0x319c1ec80610842 0x1f144078139002e) (w 0x1a14005839904d2 0x24843f688b51226 0x442cb800f126e 0x8c0028727001a))) (q (q (w 0x36216800b8006 0x743eb8a3b0425 0x267445b842502be 0x22cc00d88ad0c26) (w 0x229400588b9076a 0x2a007c007000a 0x1c2c21a4011884a 0x27c1f8816b1622)) (q (w 0x6c45688ab080e 0x2c45c83b51166 0x560018007000a 0x5e0a2806117e1) (w 0x1d8c21a81cd03c1 0x6430b887d0e86 0x2e400b87b50a4e 0x5421f820d0bbe)))) (q (q (q (w 0x1c4c37480d50fae 0xc5418b83190d7e 0xcbc0a980ab0502 0x22840498011114e) (w 0x13842518607115e 0x22941ea801b115a 0x3c45585450bda 0xed445988a9001a)) (q (w 0x1c002800b1172 0x28ec05b40158006 0xc6438980d50fae 0x54c0558281062e) (w 0x1ff400888a7065e 0x3c2f68545002a 0x138425188af1142 0x6c45686031156))) (w 0x22cc00688a507aa 0x22a400588b9076a 0x10ac0018007000a 0xf8016)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,312047864818375145049775386977829020059002931203219478),(1,229),(2,532520),(3,127),(4,1153061705292710033),(5,2031656),(6,1646632),(7,1572904),(9,68623667167318067716285915816639610902),(11,279805884528888644087987773457),(13,2040039),(15,136896714670120),(18,69288544861295685584007347698428870685),(19,9445867978956581617680),(20,1032501234741363248462093852693),(23,5192928283521803565767378060222504),(24,77380661402805482741276712),(25,1569466269516460806493684238010883819649326208279436927000),(26,11419241680770992919084042862284475974919592845337),(27,51839671343989210765291280860127647605428888276358014165466718233),(34,12617924772),(44,14647043593583743614985),(50,8053940326),(51,17047003262),(52,12617924756),(53,79723788034088),(55,6494042134049565507593),(61,126035128835749417312296977),(62,12617810068),(65,12953354397),(67,9187559540726467166249),(78,1220742),(80,1072080858845255452864521863187),(85,37783211994024354503123024),(91,93546884623889502896665540454506870348872936702812182),(96,1532083),(100,12684927125),(102,279805582297442755326731616281),(103,16980123837),(111,106390084321065883868069917),(117,9408965514402811355326),(118,140200686117036),(140,12953559214),(148,631424681423635973018361233433),(154,106115355779112),(169,34156139364759488244080713),(176,140204712886465),(183,1080973871396167761),(184,9445633791772468690960),(185,11611185192),(188,140203907358880),(189,6494042134049633394728),(191,1153060609606779073),(199,96218475716648),(203,8560325174884228694056),(206,1842008532686258180),(208,128104178720808),(210,1044931881714614312),(235,69277554573336),(236,117656200806486),(242,9408979023552828678292),(257,77380661375804228358357135),(261,103363085926424),(263,3022336546653480184462232327995409),(264,16845668500),(267,106114751782952),(273,869289846979493928),(278,106114751537192),(279,132504104607784),(286,140750441668753),(290,115156272266314690425823330),(291,1148553160078016699),(292,16577233044),(295,16845865108),(305,12953469085),(306,138546787582048),(316,12885426217),(328,309519165702428384634585186336),(352,279805582297411222430007156758),(374,2353026940507877404997256078737476),(393,16710942744),(430,136905372803112),(435,15053020595190753755202),(444,107602515179684354985713700),(455,9298167940976811319452),(471,1121531563320287272),(474,140204444622888),(477,136902150586440),(499,99136086640974748803342353),(577,13245293703767703994390),(585,1008928926440464542),(596,15436906723),(602,126035128867289459990233148),(611,13208377720715449483311),(645,983027758150590121552694681609),(783,31133566534276588088115231),(865,13209409045030117236743),(883,106390084321065883868045337),(896,1540298698364862486),(905,14610298737421724516418),(915,67),(966,14020376745076497219676),(999,12986944727638752878617),(1049,138003474841748),(1082,12618104424505784590358),(1086,68626588210679803741823939762308300822),(1090,17046683689),(1197,3416421),(1201,3383639),(1204,3416445),(1218,15237479035876493942854),(1224,16710696984),(1230,1157562001888608320),(1247,9408965514403885097150),(1268,3383655),(1297,99136086640987943144570948),(1306,2109568691251538281200733216997384),(1314,3579082729299630088221),(1317,1035953272983052388),(1335,13208332683068834390054),(1336,2353026940507877404993407586697224),(1358,16643334168),(1359,2031657),(1360,1843241),(1362,8855401035659521876039),(1391,1711436585663029340),(1416,12618036865013211799574),(1464,16710811672),(1523,140204444549313),(1560,2150175607069896720337864199553028),(1569,9408965514402811355295),(1577,12987016787981905371153),(1610,591802740230241978953385951254),(1612,1035913683048079393),(1619,1153027620231053345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x65c0d2818f0139 0xd741d7822f0492 0x46007800b0036 0x11420185df02fd) (w 0x26744a680cf00fa 0x19c007800b000a 0x27a42634015800e 0x6639a8733004a)) (q (w 0x251c00a844b01be 0x1394251893f0022 0x4f400d8931124a 0x3c03380831026) (w 0xc003800b0fe2 0x1c006891711ea 0x58420181e48023 0xc007800b0c0e))) (q (q (w 0x98c0608030802b 0x2c007867f0c0e 0x93c060802e803b 0x19fc303806900fa) (w 0x26fa010c00b001e 0x2f9c26f80eb192a 0x4a011c00f0016 0x1c0c03d896310ea)) (q (w 0x5bc03083590e0a 0x4e06986030f86 0x4c11e8037104d 0x74406813d0896) (w 0x7645528015128a 0x24ac48884a3084a 0x6c1dd801f0fd6 0x137c33f83b5001a)))) (q (q (q (w 0x3c005801117ce 0x2da009c0070e4e 0x201c48c80d3027a 0x239c4848a4b11f2) (w 0x6c48d87e31246 0x1c9c5f384df001a 0x54005800f084a 0x7e0018011003a)) (q (w 0x1cd43e78c5302e1 0x2004069844b0002 0x239447188eb11e6 0x137c33f800d0fba) (w 0x3c212872717ce 0x4400e80150016 0xb6c3e64001803e 0xfd409a8a4505f2))) (q (q (w 0xe41ff819d048e 0x6c254820b0042 0x10943ef867f0c0e 0x743e5844b0016) (w 0x1c007800503ae 0x85c653400d8006 0xa5408c829105b2 0xc5c18c8367001a)) (q (w 0x112c0a980ab05da 0x17b42a2832f0946 0x1f7c3f383130f96 0x137c33f800503ae) (w 0x3c212872717ce 0x1c1ea801d0016 0x3b40c38222800b 0x4d401382f90c3e))))) (q (q (q (q (w 0x28d4123805500c2 0x12a401080ad07fe 0x2f9c26f867f0c0e 0x34c00d892f065e) (w 0x2c0078425120a 0x7400a8811027a 0xde4588400d8006 0x1c14381895b12c6)) (q (w 0x84418a816b1446 0x2c5f384df080e 0x962ee832f001e 0x274064806f1469) (w 0x2c5f384df015a 0x9e0078119042e 0x27a44c286c31861 0x1c0c05780b112c6))) (q (q (w 0xf5403083e7146a 0xae09e80d3065e 0x8f404c84930405 0xdf41cd802b0f8e) (w 0x940d08461071e 0x8c31680270422 0x3408c82d9042e 0xcbc06984a3027a)) (q (w 0x2414497893b1022 0x137c33f83b50036 0x3c212872717ce 0xf5400e80150016) (w 0x4400f8001000a 0x112c00c86e6801b 0x2f9c26f88fd1006 0x66251800f0016)))) (q (q (q (w 0x310c3d4820f0049 0xb0423187f3047a 0x2f9c26f867f019a 0xf5400e800f0016) (w 0x4a40054025865e 0x8f400b87a8804f 0xb0401287f3087e 0x2f9c26f867f004e)) (q (w 0xcbc00e800f0016 0x1cd44b48ade802f 0x4f422586e7016e 0x2c5f384df002e) (w 0x34c30085ed001e 0x2c21287270032 0xd200bc005003a 0x5c03288091932))) (q (q (w 0xf54002800d0a8a 0x2f9c26f86130036 0x4400e800f0016 0x1c12002c001003e) (w 0x1841f38a350052 0x20cc1758022801b 0x28200bc00f0042 0x164394823b07ea)) (q (w 0x5c0568a350a16 0x1efc11e80091046 0x19fc1768315001a 0x744028be709be) (w 0xcbc25187e101a6 0x242c007842511ee 0x9942a285ed0036 0x4400a800b0c26)))))) (q (q (q (q (w 0x29c4390850a801b 0x5c14a8315096a 0x2c5f384df0042 0x17b419784a3001e) (w 0x8dc2418a6e802f 0x5cc1118045030e 0x19fc17c82c701da 0x66301800b001e)) (q (w 0x6408c80c902f5 0x5c00cc09d00d6 0xf643df822d0012 0x19fc0a98713001a) (w 0x34c00d890b121a 0x3c3f0842511ee 0x1134222843f0a8a 0x184c132801d100a))) (q (q (w 0x3600880150016 0xc54056883310f9 0xf9c1768a350e06 0xcbc25183d900c2) (w 0x4e400487be802f 0x2c008867f025e 0x1e32012c00f0fc2 0x25a44b180210e02)) (q (w 0x5c38287030806 0x137c33f860707ce 0xcbc007800b17ce 0x190200bc5450bda) (w 0x8c30d8211048a 0x137c010829505d6 0x128c005800f17ce 0x8b400480190bda)))) (q (q (q (w 0x9400680170f7e 0x2014069832f0a8a 0x242c3f088f704ca 0x7400f8001000a) (w 0x184c00d8425002a 0x2c00780110cfe 0x2c21580130e4e 0x2002ca9d0003)) (q (w 0x2644002400984d6 0x2212002c00104e2 0x2005c001000e 0xb6c019400d84e6) (w 0x5e45b8861f0f9a 0x1f840eb87d70312 0x343f6867b0626 0x2400580050fc6))) (q (q (w 0x9c400180070002 0x9c43f540058002 0x45508001000a 0x1e54f8000800b) (w 0x26000800904f1 0x142cb808717cd 0xc00380090036 0xb0002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h76 h91 h106 h108 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1170 85),(R u108 (R u106 Z2154 106) 108),(R u57 Z3013 57)⟩,⟨⟨Z289,Z4032,Z289,Z289⟩,(R u28 Z1414 28),Z2416,Z3298⟩,⟨⟨Z647,Z4129,Z647,Z647⟩,(R Z1658 u92 92),Z2666,Z3645⟩,⟨Z930,(R u37 Z1907 37),Z2838,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1218,(R u108 (R u106 Z2250 106) 108),(R u57 Z3112 57)⟩,⟨⟨Z429,Z4065,Z429,Z429⟩,Z1518,Z2488,Z3318⟩,⟨⟨Z723,Z4145,Z723,Z723⟩,(R u106 Z1752 106),Z2689,Z3718⟩,⟨Z1031,(R u37 Z1959 37),(R Z2883 u64 64),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1282 u91 91),Z2332,Z3183⟩,⟨⟨(R u106 Z505 106),Z4084,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1544,(R Z2593 u122 122),Z3410⟩,⟨⟨Z793,Z4161,Z793,Z793⟩,Z1811,(R u101 (R u85 Z2746 85) 101),Z3773⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2009,(R u57 Z2919 57),Z3913⟩⟩,⟨⟨⟨Z159,Z4014,Z159,Z159⟩,(R u27 Z1367 27),Z2379,(R Z3236 u64 64)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4102,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R Z1605 u91 91),Z2648,Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 Z1864 108),Z2797,Z3825⟩,⟨(R u85 Z1112 85),Z2047,(R u121 Z2942 121),(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1192,Z2170,(R u121 Z3027 121)⟩,⟨⟨Z305,Z4037,Z305,Z305⟩,(R u85 Z1475 85),Z2424,Z3302⟩,⟨⟨(R Z670 u69 69),Z4133,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2676,Z3656⟩,⟨(R u27 Z945 27),(R u37 Z1913 37),Z2842,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,(R u108 (R u106 Z2260 106) 108),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z449 65),Z4070,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1527,Z2537,Z3325⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,Z1765,Z2693,Z3724⟩,⟨(R Z1039 u92 92),(R u37 Z1970 37),Z2889,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1336 u92 92) u122 122),Z2344,Z3200⟩,⟨⟨Z516,Z4088,Z516,Z516⟩,(R u27 Z1559 27),Z2618,Z3436⟩,⟨⟨Z797,Z4165,Z797,Z797⟩,Z1818,Z2766,Z3780⟩,⟨(R u21 Z1080 21),Z2018,(R u57 Z2924 57),Z3917⟩⟩,⟨⟨⟨Z164,Z4019,Z164,Z164⟩,(R u28 (R u27 Z1398 27) 28),Z2387,Z3259⟩,⟨⟨Z570,Z4107,Z570,Z570⟩,Z1634,Z2652,Z3546⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2804,Z3829⟩,⟨(R u21 Z1132 21),Z2056,(R u57 Z2947 57),(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,(R Z2191 u44 44),(R u121 Z3039 121)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,(R u85 Z1493 85),Z2428,Z3306⟩,⟨⟨Z687,Z4137,Z687,Z687⟩,(R u101 (R u65 Z1703 65) 101),Z2681,Z3663⟩,⟨Z969,(R u101 Z1934 101),Z2855,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1227,(R u108 (R Z2274 u76 76) 108),(R u121 Z3150 121)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,Z1533,Z2565,Z3331⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,Z1774,Z2700,Z3756⟩,⟨(R u85 Z1060 85),Z1983,Z2908,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1340 u92 92) u122 122),(R u106 Z2361 106),(R Z3209 u122 122)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,(R u27 Z1572 27),Z2639,Z3475⟩,⟨Z813,Z1831,Z2771,Z3787⟩,⟨Z1102,Z2024,(R u57 Z2929 57),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z183,Z4024,Z183,Z183⟩,(R u28 (R u27 Z1402 27) 28),Z2392,Z3263⟩,⟨⟨(R u28 Z579 28),Z4111,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1647,Z2657,Z3572⟩,⟨Z904,(R u101 Z1894 101),Z2813,Z3833⟩,⟨(R u21 Z1144 21),Z2064,Z2999,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1214,(R Z2195 u44 44),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,Z1507,(R Z2457 u44 44),Z3310⟩,⟨⟨Z718,Z4141,Z718,Z718⟩,Z1728,Z2685,Z3670⟩,⟨Z989,(R u101 Z1939 101),Z2862,Z3880⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2291 37),(R Z3179 u64 64)⟩,⟨⟨(R u106 Z495 106),Z4078,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1540,(R Z2588 u122 122),Z3347⟩,⟨⟨Z788,Z4157,Z788,Z788⟩,Z1797,(R u37 (R u21 Z2720 21) 37),Z3761⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R u57 Z2914 57),Z3905⟩⟩,⟨⟨⟨Z150,Z4010,Z150,Z150⟩,(R u28 (R u27 Z1347 27) 28),Z2369,(R Z3232 u64 64)⟩,⟨⟨(R u27 Z532 27),Z4098,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1588,Z2644,Z3496⟩,⟨(R Z825 u76 76),(R Z1843 u44 44),Z2792,Z3810⟩,⟨(R u85 Z1107 85),Z2030,(R u121 Z2938 121),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z259,Z4028,Z259,Z259⟩,(R u28 Z1408 28),Z2400,Z3294⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,(R Z1654 u92 92),Z2661,Z3618⟩,⟨Z924,(R u101 Z1901 101),Z2824,Z3854⟩,⟨(R u85 Z1159 85),(R u121 (R u106 Z2100 106) 121),(R u57 (R u27 Z3003 27) 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1171 85),(R u108 (R u106 Z2156 106) 108),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z296 u69 69),Z4033,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1447,Z2417,Z3299⟩,⟨⟨Z650,Z4130,Z650,Z650⟩,Z1659,Z2667,Z3652⟩,⟨Z932,(R u37 Z1908 37),Z2839,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1219,(R u108 (R u106 Z2251 106) 108),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1519,(R u57 Z2490 57),Z3319⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,(R u106 Z1755 106),Z2690,Z3719⟩,⟨(R Z1036 u92 92),(R u37 Z1960 37),(R Z2884 u64 64),Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,Z2333,(R Z3184 u64 64)⟩,⟨⟨(R Z506 u76 76),Z4085,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1545,Z2594,Z3412⟩,⟨⟨Z794,Z4162,Z794,Z794⟩,Z1813,Z2753,Z3775⟩,⟨Z1076,Z2011,(R u57 Z2921 57),Z3914⟩⟩,⟨⟨⟨Z160,Z4015,Z160,Z160⟩,(R u28 (R u27 Z1395 27) 28),Z2382,Z3237⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4104,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1606,Z2649,Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),Z1867,Z2798,Z3826⟩,⟨Z1129,Z2049,(R u121 Z2943 121),(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1197,Z2181,(R u121 Z3028 121)⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,(R u85 Z1478 85),Z2425,Z3303⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,(R u37 (R u1 Z1678 1) 37),Z2677,Z3658⟩,⟨(R u27 Z954 27),Z1931,Z2849,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1224,(R u108 (R u106 Z2261 106) 108),(R u121 Z3138 121)⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1529,Z2541,Z3327⟩,⟨⟨Z775,Z4150,Z775,Z775⟩,Z1770,Z2694,Z3735⟩,⟨(R Z1040 u92 92),(R u37 Z1971 37),Z2897,Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1337 u92 92) u122 122),Z2345,(R Z3205 u122 122)⟩,⟨⟨(R u27 Z518 27),Z4089,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1560 27),Z2619,Z3437⟩,⟨⟨Z798,Z4166,Z798,Z798⟩,Z1819,Z2767,Z3782⟩,⟨(R u21 Z1081 21),Z2019,(R u57 Z2926 57),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z173,Z4020,Z173,Z173⟩,(R u28 (R u27 Z1399 27) 28),Z2388,Z3260⟩,⟨⟨(R u28 Z571 28),Z4108,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1635,Z2653,Z3547⟩,⟨Z883,(R u101 Z1890 101),Z2806,Z3830⟩,⟨(R u21 Z1133 21),Z2058,(R u57 Z2948 57),(R Z3936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1202,(R Z2192 u44 44),Z3052⟩,⟨⟨(R Z352 u69 69),Z4043,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1496,Z2430,Z3307⟩,⟨⟨Z690,Z4138,Z690,Z690⟩,(R u101 (R u65 Z1704 65) 101),Z2682,Z3665⟩,⟨Z972,(R u101 Z1935 101),Z2856,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1228,(R u37 Z2278 37),Z3155⟩,⟨⟨(R Z481 u42 42),Z4075,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1537,Z2567,Z3333⟩,⟨⟨Z784,Z4154,Z784,Z784⟩,Z1782,(R u37 (R u21 Z2710 21) 37),Z3758⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),Z2909,Z3901⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,(R u28 (R u27 Z1343 27) 28),(R u106 Z2362 106),(R Z3210 u122 122)⟩,⟨⟨(R u27 Z522 27),Z4095,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1582,Z2641,Z3488⟩,⟨Z817,(R Z1839 u44 44),Z2776,Z3789⟩,⟨(R u85 Z1103 85),Z2025,(R u121 Z2935 121),(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z186,Z4025,Z186,Z186⟩,(R u28 (R u27 Z1403 27) 28),Z2394,Z3291⟩,⟨⟨(R u28 Z582 28),Z4112,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1648,Z2658,Z3579⟩,⟨Z920,(R u101 Z1895 101),Z2814,Z3835⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R u57 Z3000 57),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z1215,(R u108 Z2201 108),Z3105⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,Z1510,(R (R Z2458 u44 44) u64 64),Z3311⟩,⟨⟨Z719,Z4142,Z719,Z719⟩,(R Z1734 u42 42),Z2686,Z3672⟩,⟨(R u28 Z1006 28),(R u101 Z1940 101),Z2863,Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3991,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2299,(R Z3180 u64 64)⟩,⟨⟨Z502,Z4079,Z502,Z502⟩,Z1541,(R Z2589 u122 122),Z3352⟩,⟨⟨Z789,Z4158,Z789,Z789⟩,Z1801,(R u101 (R u85 Z2736 85) 101),Z3762⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),(R u57 Z2915 57),Z3906⟩⟩,⟨⟨⟨Z156,Z4011,Z156,Z156⟩,(R u28 (R u27 Z1349 27) 28),(R u106 Z2372 106),(R Z3233 u64 64)⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,Z1589,Z2645,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1844 u44 44),Z2793,Z3820⟩,⟨(R u85 Z1108 85),Z2031,(R u121 Z2939 121),(R Z3927 u76 76)⟩⟩,⟨⟨⟨Z262,Z4029,Z262,Z262⟩,(R u28 Z1410 28),Z2401,Z3295⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,(R Z1655 u92 92),Z2662,Z3620⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),Z2829,Z3858⟩,⟨(R u85 Z1166 85),(R u121 Z2102 121),(R u57 Z3010 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1180,(R u108 (R u106 Z2158 106) 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1449 21),Z2418,Z3300⟩,⟨⟨Z656,Z4131,Z656,Z656⟩,(R u37 (R u1 Z1666 1) 37),Z2674,Z3653⟩,⟨Z934,(R u37 Z1910 37),Z2840,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3974,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1221,(R u108 (R u106 Z2252 106) 108),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),Z4067,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1520,Z2511,Z3321⟩,⟨⟨Z747,Z4147,Z747,Z747⟩,(R u106 Z1758 106),Z2691,Z3721⟩,⟨(R Z1037 u92 92),(R u37 Z1961 37),(R Z2885 u64 64),Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1313,Z2339,Z3193⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,Z1550,Z2615,Z3432⟩,⟨⟨Z795,Z4163,Z795,Z795⟩,Z1814,Z2764,Z3776⟩,⟨(R u21 Z1077 21),Z2016,(R u57 Z2922 57),Z3915⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,(R u28 (R u27 Z1396 27) 28),Z2383,Z3241⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4105,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u28 Z1617 28),Z2650,Z3531⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),Z2802,Z3827⟩,⟨(R u21 Z1130 21),Z2053,(R u121 Z2944 121),(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1198,Z2183,(R u121 Z3036 121)⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R u85 Z1482 85),Z2426,Z3304⟩,⟨⟨Z674,Z4135,Z674,Z674⟩,(R u101 (R u65 Z1692 65) 101),Z2678,Z3660⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),Z2850,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1225,(R u108 (R u106 Z2263 106) 108),(R u121 Z3143 121)⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,Z1530,Z2562,Z3328⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,Z1771,Z2696,Z3737⟩,⟨(R Z1041 u92 92),(R u37 Z1972 37),Z2906,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1338 u92 92) u122 122),Z2349,(R Z3206 u122 122)⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R u27 Z1566 27),Z2630,Z3439⟩,⟨⟨Z806,Z4167,Z806,Z806⟩,Z1822,Z2768,Z3784⟩,⟨(R u21 Z1083 21),Z2022,(R u57 Z2927 57),(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z177,Z4021,Z177,Z177⟩,(R u28 (R u27 Z1400 27) 28),Z2389,Z3261⟩,⟨⟨(R u28 Z573 28),Z4109,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1641,Z2654,Z3551⟩,⟨Z899,(R u101 Z1891 101),Z2811,Z3831⟩,⟨(R u21 Z1140 21),Z2062,(R u57 Z2951 57),(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1203,(R Z2193 u44 44),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z370,Z4044,Z370,Z370⟩,Z1500,Z2435,Z3308⟩,⟨⟨Z698,Z4139,Z698,Z698⟩,Z1712,Z2683,Z3666⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),Z2858,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1231,(R u37 Z2281 37),Z3158⟩,⟨⟨Z491,Z4076,Z491,Z491⟩,Z1538,Z2577,Z3339⟩,⟨⟨Z786,Z4155,Z786,Z786⟩,Z1785,(R u37 (R u21 Z2716 21) 37),Z3759⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z2910,Z3903⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R u28 (R u27 Z1344 27) 28),(R u106 Z2367 106),Z3211⟩,⟨⟨(R u27 Z528 27),Z4096,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1583,Z2642,Z3489⟩,⟨Z819,(R Z1840 u44 44),Z2790,Z3791⟩,⟨(R u85 Z1104 85),Z2028,(R u121 Z2936 121),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4026,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u28 (R u27 Z1404 27) 28),Z2395,Z3292⟩,⟨⟨(R Z587 u44 44),Z4113,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1652,Z2659,Z3598⟩,⟨Z922,(R u101 Z1896 101),Z2815,Z3837⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R u57 Z3001 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1216,(R u108 Z2203 108),(R u57 Z3106 57)⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,Z1513,(R (R Z2460 u44 44) u64 64),Z3314⟩,⟨⟨Z720,Z4143,Z720,Z720⟩,(R Z1737 u42 42),Z2687,Z3680⟩,⟨Z1016,(R u101 Z1941 101),(R Z2880 u64 64),Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3992,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R Z3181 u64 64)⟩,⟨⟨(R u106 Z503 106),Z4080,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1542,(R Z2591 u122 122),Z3372⟩,⟨⟨Z790,Z4159,Z790,Z790⟩,Z1808,(R u101 (R u85 Z2742 85) 101),Z3763⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),(R u57 Z2916 57),Z3908⟩⟩,⟨⟨⟨Z157,Z4012,Z157,Z157⟩,(R u27 Z1352 27),(R u106 Z2373 106),(R Z3234 u64 64)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,Z1595,Z2646,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z1858 108),Z2794,Z3821⟩,⟨(R u85 Z1109 85),Z2043,(R u121 Z2940 121),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4030,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u28 Z1411 28),Z2411,Z3296⟩,⟨⟨Z622,Z4127,Z622,Z622⟩,Z1656,Z2663,Z3632⟩,⟨Z927,Z1905,Z2830,Z3859⟩,⟨(R u85 Z1168 85),(R u108 (R u106 Z2145 106) 108),(R u57 Z3011 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R (R u106 Z2168 106) u122 122),(R u121 Z3026 121)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u21 Z1456 21),Z2420,Z3301⟩,⟨⟨(R Z669 u69 69),Z4132,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2675,Z3654⟩,⟨Z936,(R u37 Z1911 37),Z2841,Z3866⟩⟩,⟨⟨⟨Z61,Z3977,Z61,Z61⟩,Z1222,(R u108 Z2255 108),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1521,(R u121 Z2516 121),Z3322⟩,⟨⟨Z749,Z4148,Z749,Z749⟩,Z1761,Z2692,Z3722⟩,⟨Z1038,(R u37 Z1969 37),Z2887,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1331,Z2343,Z3199⟩,⟨⟨(R u27 Z515 27),Z4087,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1553,Z2616,Z3433⟩,⟨⟨Z796,Z4164,Z796,Z796⟩,Z1817,Z2765,Z3778⟩,⟨(R u21 Z1078 21),Z2017,(R u57 Z2923 57),Z3916⟩⟩,⟨⟨⟨Z162,Z4017,Z162,Z162⟩,(R u28 (R u27 Z1397 27) 28),Z2385,Z3258⟩,⟨⟨(R u28 Z568 28),Z4106,(R u28 Z568 28),(R u28 Z568 28)⟩,(R Z1630 u64 64),Z2651,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),Z2803,Z3828⟩,⟨(R u21 Z1131 21),Z2054,(R (R u121 Z2945 121) u122 122),(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2185,(R u121 Z3037 121)⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R u85 Z1484 85),Z2427,Z3305⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,(R u101 (R u65 Z1698 65) 101),Z2680,Z3661⟩,⟨Z968,(R u101 Z1933 101),Z2852,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1226,(R u108 Z2266 108),(R u121 Z3144 121)⟩,⟨⟨Z460,Z4073,Z460,Z460⟩,Z1532,Z2563,Z3330⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1773,Z2697,Z3746⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),Z2907,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1339 u122 122),(R Z2354 u42 42),(R Z3207 u122 122)⟩,⟨⟨(R u27 Z520 27),Z4092,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u27 Z1571 27),Z2636,Z3467⟩,⟨Z811,Z1825,Z2770,Z3786⟩,⟨(R u21 Z1085 21),Z2023,(R u57 Z2928 57),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z179,Z4022,Z179,Z179⟩,(R u28 (R u27 Z1401 27) 28),Z2390,Z3262⟩,⟨⟨(R u28 Z577 28),Z4110,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1646,Z2655,Z3570⟩,⟨Z900,(R u101 Z1892 101),Z2812,Z3832⟩,⟨(R u21 Z1142 21),Z2063,(R u57 Z2953 57),(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1213,(R Z2194 u44 44),(R u108 Z3095 108)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1503,(R (R Z2456 u44 44) u64 64),Z3309⟩,⟨⟨Z700,Z4140,Z700,Z700⟩,Z1724,Z2684,Z3668⟩,⟨(R Z988 u91 91),(R u101 Z1938 101),Z2859,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R u37 Z2285 37),Z3178⟩,⟨⟨(R u106 Z492 106),Z4077,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1539,Z2586,Z3341⟩,⟨⟨Z787,Z4156,Z787,Z787⟩,Z1788,(R u37 (R u21 Z2719 21) 37),Z3760⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),Z2911,Z3904⟩⟩,⟨⟨⟨Z148,Z4009,Z148,Z148⟩,(R u28 (R u27 Z1346 27) 28),(R u106 Z2368 106),Z3231⟩,⟨⟨(R u27 Z531 27),Z4097,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1587,Z2643,Z3491⟩,⟨Z823,(R Z1842 u44 44),Z2791,Z3792⟩,⟨(R u85 Z1106 85),Z2029,(R u121 Z2937 121),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4027,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u28 Z1406 28),Z2399,Z3293⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,(R Z1653 u92 92),Z2660,Z3613⟩,⟨Z923,(R u101 Z1898 101),Z2823,Z3840⟩,⟨(R u85 Z1158 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z3002 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3969,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1217,Z2222,(R u57 Z3111 57)⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,Z1516,(R (R Z2461 u44 44) u64 64),Z3317⟩,⟨⟨Z722,Z4144,Z722,Z722⟩,Z1750,Z2688,Z3716⟩,⟨Z1028,Z1958,(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨Z113,Z3993,Z113,Z113⟩,(R u121 Z1271 121),Z2329,(R Z3182 u64 64)⟩,⟨⟨(R u106 Z504 106),Z4083,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1543,(R Z2592 u122 122),Z3401⟩,⟨⟨Z792,Z4160,Z792,Z792⟩,Z1809,(R u101 (R u85 Z2745 85) 101),Z3764⟩,⟨(R u85 Z1073 85),(R u101 Z2000 101),(R u57 Z2917 57),Z3909⟩⟩,⟨⟨⟨Z158,Z4013,Z158,Z158⟩,(R u27 Z1358 27),(R u106 Z2374 106),(R Z3235 u64 64)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4101,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1599,Z2647,Z3521⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 Z1859 108),Z2796,Z3823⟩,⟨(R u85 Z1111 85),Z2045,(R u121 Z2941 121),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z288,Z4031,Z288,Z288⟩,(R u28 Z1413 28),Z2414,Z3297⟩,⟨⟨Z645,Z4128,Z645,Z645⟩,(R Z1657 u92 92),Z2664,Z3635⟩,⟨Z929,(R u37 Z1906 37),Z2837,Z3860⟩,⟨(R u85 Z1169 85),(R u108 (R u106 Z2147 106) 108),(R u57 (R u27 Z3012 27) 57),Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
