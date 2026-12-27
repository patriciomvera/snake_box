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
private def s2723896 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274879016) (lf 155653) (lf 155653)) (lf 11879686309) (lf 62128917192721) (lf 2072701)) (node (node (lf 918828892453707908) (lf 16107044936) (lf 918828892453707908) (lf 918828892453707908)) (lf 93091568025196665124454420) (lf 139652943790286) (lf 3326235)) (node (lf 1269787) (lf 139100905906333) (lf 132506789404901) (lf 3506533)) (node (lf 10805813393) (lf 126457663250626) (lf 141303419363561) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 12080382004) (lf 4630814725) (lf 4630814725)) (lf 7449468943) (lf 1613973) (lf 1139548160517701820)) (node (node (lf 82209907429036952849072136) (lf 16912449632) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 991285) (lf 1876069) (lf 3375413)) (node (lf 1286173) (lf 140200686117039) (lf 68727060930661) (lf 3441009)) (node (lf 99517413531813) (lf 1925325) (lf 1007667) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 12885778496) (lf 10134560903) (lf 10134560903)) (lf 62125695672337) (lf 14832853147) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 983147) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824091) (lf 61029942616163) (lf 3408201)) (node (lf 8117288054694580748428) (lf 141300197728417) (lf 8855504637150434525356) (lf 3375485)) (node (lf 127005338443943) (lf 15906480325) (lf 8121131109) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 1925187) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 14832738461) (lf 3375365)) (node (lf 1482901) (lf 95507501207548606221221916) (lf 57731273498697) (lf 3539287)) (node (lf 8191210140627843072142) (lf 1613893) (lf 140203907735759) (lf 98965710602256)) (node (lf 10994736881380318609442) (lf 16040730831) (lf 17114783975) (lf 15436374118)))) (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 114912791199888) (lf 14020088513050675347548)) (node (node (lf 9961593105863934074886) (lf 786518) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103366241173652) (lf 53332555735073) (lf 3227941)) (node (lf 10404369013426501156891) (lf 4362592315) (lf 131957033582820) (lf 3424615)) (node (lf 1335331) (lf 57729796874311) (lf 9445818464107209818288) (lf 10469572636))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 52232641372183) (lf 14093884496544902529086)) (node (node (lf 7674638247921714299016) (lf 131956697071716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8120705077) (lf 107598382910851810972958756) (lf 3522871)) (node (lf 51129505521685) (lf 864796144299262110) (lf 68727060930605) (lf 3359091)) (node (lf 125905424130181) (lf 1794243) (lf 2056439) (lf 10603790366))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 16846119067) (lf 141304224686273)) (node (node (lf 1243022086335799314) (lf 17046683755) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 35738222026781) (lf 108203214782563847118569510) (lf 3162443)) (node (lf 1302559) (lf 9445602264933595480224) (lf 69826572574823) (lf 3473789)) (node (lf 1035923583015338118) (lf 15906480269) (lf 7852564533) (lf 1597475))) (node (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 8855234388183685070992) (lf 53332690034775) (lf 3547567)) (node (lf 1237015) (lf 103916399665309) (lf 66527500755017) (lf 3375457)) (node (lf 53328528793617) (lf 15369609413) (lf 140203773452463) (lf 9664266256)) (node (lf 1532079) (lf 13893165199) (lf 2056315) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 11275272232) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 6107619411) (lf 114852565098911132447113276)) (node (node (lf 96217938927759) (lf 983126) (lf 96217938927759) (lf 96217938927759)) (lf 417815) (lf 12986944728738600452128) (lf 3162411)) (node (lf 120407194837147) (lf 4228341791) (lf 909419) (lf 3342701)) (node (lf 1351843) (lf 12101532526851584983048) (lf 1007733) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 12618104419007622332438) (lf 141304358985967)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 4094124083) (lf 130307766132901) (lf 3375425)) (node (lf 85837127663780156267462668) (lf 11806208975238779502624) (lf 110016382146554406048989228) (lf 3408249)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 2056419) (lf 126454441230366))) (node (node (node (lf 13356032135) (lf 704579) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 53332555816989) (lf 3162371)) (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (lf 68723570860061) (lf 9076870068535266394278) (lf 3293515)) (node (lf 122606352326799) (lf 565315) (lf 69826572574767) (lf 3408255)) (node (lf 97318121808009) (lf 6376005711) (lf 8121147479) (lf 1335368))) (node (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 434227) (lf 53332690001951) (lf 3326221)) (node (lf 10671546515) (lf 106115557138589) (lf 62129454227497) (lf 3490145)) (node (lf 53330676293661) (lf 1630279) (lf 9372026984762365821102) (lf 15771762704)) (node (lf 1417261) (lf 53331750412361) (lf 8523833435) (lf 16912449571)))) (node (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 1728709) (lf 139104127525053)) (node (node (lf 113811198697607) (lf 15435874400) (lf 113811198697607) (lf 113811198697607)) (lf 4228177943) (lf 6913040483) (lf 3309867)) (node (lf 981871590655615122) (lf 8523341855) (lf 1958123) (lf 3309935)) (node (lf 1351717) (lf 12175328519692063703106) (lf 974931) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 12885606464) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 6241869851) (lf 9445881521099734106302)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 12685107355) (lf 1062977070778040484) (lf 3547567)) (node (lf 121508719730843) (lf 141300197744817) (lf 139104396091565) (lf 3506553)) (node (lf 6912598055) (lf 14027432133) (lf 1859763) (lf 138549069316126))) (node (node (node (lf 40134925950981) (lf 15301640259) (lf 40134925950981) (lf 40134925950981)) (lf 132503030833321) (lf 12839492372788972978204) (lf 3252619)) (node (lf 12147990677) (lf 33538661785629) (lf 9076870067985174806694) (lf 3408215)) (node (lf 7010483411371519295630) (lf 1614019) (lf 110621361578709332567638062) (lf 85771570872336)) (node (lf 1044931881915957412) (lf 7449731087) (lf 1040503) (lf 1335392))) (node (node (node (lf 95118293049477) (lf 786504) (lf 95118293049477) (lf 95118293049477)) (lf 12550824083) (lf 69825364418639) (lf 3178773)) (node (lf 1237129) (lf 139101174472861) (lf 66528037642313) (lf 3375461)) (node (lf 106113677910173) (lf 47833655336967) (lf 13577312605488510795824) (lf 139647641436176)) (node (lf 4094009381) (lf 62127843418185) (lf 16980598971) (lf 98967321215016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274993704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 132505178595473) (lf 68727732019261)) (node (node (lf 1171471) (lf 983112) (lf 1171471) (lf 1171471)) (lf 103915996995749) (lf 122610177917086) (lf 3391773)) (node (lf 17044376608787) (lf 9298023808194401697964) (lf 128108608659625) (lf 3539301)) (node (lf 12953329821) (lf 113263053914246) (lf 141303419314385) (lf 105563585773596))) (node (node (node (lf 78582687194285503361908741) (lf 125356405981236) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702695) (lf 120960373522580) (lf 1153060608667254972)) (node (node (lf 82209907429036952849055752) (lf 17046683744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 532521) (lf 59930162274341) (lf 3522869)) (node (lf 33537319477275) (lf 140200686117023) (lf 62129722662989) (lf 3457393)) (node (lf 125905692598437) (lf 1695939) (lf 811091) (lf 105563719991326))) (node (node (node (lf 11208302727) (lf 15772155968) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 16846151899) (lf 141304359002353)) (node (node (lf 1220629) (lf 1925240) (lf 1220629) (lf 1220629)) (lf 16845856923) (lf 108203214782563847118798918) (lf 3424585)) (node (lf 8117414157133615939732) (lf 869299194305052832) (lf 9298240007368015970476) (lf 3391869)) (node (lf 127004935774343) (lf 13758931085) (lf 8121131061) (lf 12080930868))) (node (node (node (lf 11342520455) (lf 1597547) (lf 11342520455) (lf 11342520455)) (lf 132504104607913) (lf 16980353181) (lf 3391749)) (node (lf 99516339626117) (lf 106115557187765) (lf 57731273498665) (lf 3440987)) (node (lf 1318945) (lf 55530505183301) (lf 140203907735727) (lf 105562780467216)) (node (lf 1433773) (lf 14027448463) (lf 17047675110) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 131955422773392) (lf 14020088513050675347516)) (node (node (lf 87420906365063) (lf 15301640278) (lf 87420906365063) (lf 87420906365063)) (lf 99517749035156) (lf 1585320401457348688) (lf 3326245)) (node (lf 10404369013426501148690) (lf 4362592287) (lf 131957033582760) (lf 3457383)) (node (lf 303139) (lf 57729259986953) (lf 9445818464106941382832) (lf 10469687324))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 12618104422856248672326) (lf 14093884496544902398014)) (node (node (lf 7674638256168252850316) (lf 15301804132) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8120606761) (lf 107598678058756990325784612) (lf 3178813)) (node (lf 51131384602653) (lf 1144019321196232862) (lf 68726792429645) (lf 3391859)) (node (lf 99517413499013) (lf 1925339) (lf 2023651) (lf 10603905054))) (node (node (node (lf 13355835527) (lf 139650862661696) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 9224371956933029675162) (lf 141304291885296)) (node (node (lf 10537312403) (lf 17047576702) (lf 10537312403) (lf 10537312403)) (lf 68723839311931) (lf 131407277777123) (lf 3195211)) (node (lf 86441664234464075638292494) (lf 1153027620231053472) (lf 62129856897103) (lf 3506557)) (node (lf 1384489) (lf 8707854109071898083468) (lf 2023543) (lf 1335363))) (node (node (node (lf 11342585993) (lf 983107) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497287824) (lf 69825498701915) (lf 3383707)) (node (lf 5838659603) (lf 139100906021045) (lf 57731273269289) (lf 3408225)) (node (lf 53330676293663) (lf 13758931077) (lf 131407143362735) (lf 9664462864)) (node (lf 1925295) (lf 16040845519) (lf 8523849851) (lf 16107462768)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 5839151123) (lf 14020088509751603462204)) (node (node (lf 113810124972175) (lf 16912449622) (lf 113810124972175) (lf 113810124972175)) (lf 516135) (lf 1585320401457250336) (lf 3195179)) (node (lf 102814874558611) (lf 8523341883) (lf 876643) (lf 3211631)) (node (lf 1368227) (lf 12101532530700077023240) (lf 958563) (lf 131951865233436))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 12618104422856248573974) (lf 141304358985951)) (node (node (lf 1812111379) (lf 15772467302) (lf 1812111379) (lf 1812111379)) (lf 8254890043) (lf 128108474179749) (lf 3440961)) (node (lf 85837127663781805736230924) (lf 106115691421873) (lf 139104396091621) (lf 3424633)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 2056403) (lf 15771877406))) (node (node (node (lf 7305658333200028598407) (lf 1597526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 68725987057741) (lf 3187075)) (node (node (lf 10537312403) (lf 16912449656) (lf 10537312403) (lf 10537312403)) (lf 68723839311925) (lf 8781695141208057757862) (lf 3342667)) (node (lf 87421577519247) (lf 581699) (lf 69826438291535) (lf 3441023)) (node (lf 128104984289445) (lf 7449747535) (lf 991351) (lf 704547))) (node (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 69825498701903) (lf 3326223)) (node (lf 10671546503) (lf 139101174472885) (lf 66527500738633) (lf 3514795)) (node (lf 53330676293649) (lf 47834058006599) (lf 1974385) (lf 131951059927056)) (node (lf 3288703013) (lf 62127843434569) (lf 8523833403) (lf 16912769148)))) (node (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 3154436111) (lf 1728661) (lf 1153060609606910172)) (node (node (lf 113811198828687) (lf 1925216) (lf 113811198828687) (lf 113811198828687)) (lf 11437512784544167936022) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 981886983952629915) (lf 106115691405471) (lf 1925347) (lf 3342703)) (node (lf 55528894341157) (lf 1695949) (lf 974899) (lf 10603487262))) (node (node (node (lf 2617434119) (lf 12885688384) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 104576584825608357357961242) (lf 9445881521099733975230)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 16845873339) (lf 1044961022799544484) (lf 3178821)) (node (lf 103914654638221) (lf 141300197744801) (lf 139104127590605) (lf 3539321)) (node (lf 6912532487) (lf 14832771277) (lf 1728691) (lf 139648580960286))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766673) (lf 16980353243) (lf 3293443)) (node (lf 1286293) (lf 68723570810925) (lf 1908841) (lf 3424599)) (node (lf 8191075032088930599054) (lf 1630403) (lf 110621361574202983892762670) (lf 9663963152)) (node (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 7986798679) (lf 15301640227))) (node (node (node (lf 112710479093893) (lf 15301640264) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 69825364418591) (lf 3227925)) (node (lf 1319061) (lf 103915996946589) (lf 66528037642281) (lf 3391845)) (node (lf 10805829777) (lf 56630687948871) (lf 13577312605488242360368) (lf 86871887822876)) (node (lf 7315234853) (lf 62128917192777) (lf 17114816731) (lf 105564391079976))))) (node (node (node (node (node (lf 1106053) (lf 11275075624) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 132505178579089) (lf 68727329366109)) (node (node (lf 25840603766799) (lf 16912449608) (lf 25840603766799) (lf 25840603766799)) (lf 99517816152213) (lf 53332690051105) (lf 3522845)) (node (lf 32437673631771) (lf 9298023808194401632412) (lf 132506789404841) (lf 3359079)) (node (lf 106113677893777) (lf 57729259987013) (lf 9445818464107210014896) (lf 10469531676))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 52232641470535) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 991297) (lf 107598678076773038304280644) (lf 3359031)) (node (lf 51129505521691) (lf 140200551866527) (lf 62129722662957) (lf 3482023)) (node (lf 99517145063557) (lf 1794255) (lf 679987) (lf 10603749406))) (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 14967070875) (lf 141304359002305)) (node (node (lf 29139004465157) (lf 16912449643) (lf 29139004465157) (lf 29139004465157)) (lf 9224227824150620029082) (lf 108203214782563847118798886) (lf 3457353)) (node (lf 8117414157133615939724) (lf 1153027620231151792) (lf 9298226494919463764140) (lf 3416479)) (node (lf 127005338427527) (lf 15906611405) (lf 8389566565) (lf 12885426211))) (node (node (node (lf 9731907717) (lf 1925315) (lf 9731907717) (lf 9731907717)) (lf 132503030800529) (lf 1135028616763637916) (lf 3416479)) (node (lf 12147990677) (lf 106115557187741) (lf 66528037642343) (lf 3277149)) (node (lf 18144022470673) (lf 55530236715013) (lf 132507191861423) (lf 9664225296)) (node (lf 1532077) (lf 14966972615) (lf 8121131113) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 131955422757008) (lf 14020088513050675216444)) (node (node (lf 96216999387271) (lf 1925206) (lf 96216999387271) (lf 96216999387271)) (lf 846776247694688404) (lf 12986944728738600452128) (lf 3211559)) (node (lf 87421711769747) (lf 8523358271) (lf 131957033566376) (lf 3506535)) (node (lf 319523) (lf 12101532530700077023300) (lf 9445818463007429755056) (lf 125354795368476))) (node (node (node (lf 10000375941) (lf 12080578612) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 12617996332616565440534) (lf 14093884496544365527102)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1531963) (lf 107598678076773038304034852) (lf 3326269)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 68726792429613) (lf 3252619)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 2023635) (lf 10603986974))) (node (node (node (lf 11208417415) (lf 589891) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 1810525) (lf 141304291786944)) (node (node (lf 12147925139) (lf 16107110512) (lf 12147925139) (lf 12147925139)) (lf 33539064504349) (lf 131407277777095) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 1153027620096835744) (lf 62129856897071) (lf 3359103)) (node (lf 97318121824421) (lf 1695823) (lf 8523817079) (lf 1597603))) (node (node (node (lf 756683911430455428) (lf 1597560) (lf 756683911430455428) (lf 756683911430455428)) (lf 8855301943827363070096) (lf 53332690001999) (lf 3178761)) (node (lf 5838725143) (lf 139100906021021) (lf 66528037642341) (lf 3440993)) (node (lf 35736342732817) (lf 15369543813) (lf 140203773255855) (lf 125353990062096)) (node (lf 1532067) (lf 16040714383) (lf 8389615707) (lf 983075)))) (node (node (node (node (lf 873787397950718084) (lf 139649252048936) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 1794259) (lf 141304224653501)) (node (node (lf 96217938911367) (lf 17046683734) (lf 96217938911367) (lf 96217938911367)) (lf 516119) (lf 1585320401323032608) (lf 3244331)) (node (lf 102815008776339) (lf 4228243487) (lf 1007723) (lf 3244399)) (node (lf 1466531) (lf 12101532530700077006856) (lf 958547) (lf 10469965852))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 103367511432038389123694614) (lf 141304358953199)) (node (node (lf 82814444134824463330082835) (lf 131956831289446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 130307497435301) (lf 3506497)) (node (lf 103914386186389) (lf 106115691421857) (lf 132507057823917) (lf 3449251)) (node (lf 1368103) (lf 7315497029) (lf 2056371) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 786499) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 53332555702301) (lf 3195139)) (node (node (lf 12147925139) (lf 17046683768) (lf 12147925139) (lf 12147925139)) (lf 35738221912093) (lf 9076843046387410583718) (lf 3359055)) (node (lf 105014032031895) (lf 680003) (lf 69826438291503) (lf 3506559)) (node (lf 128104447385737) (lf 7449731143) (lf 8523800679) (lf 1335382))) (node (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 69825498701855) (lf 3522833)) (node (lf 86871553228934) (lf 106115557073053) (lf 66527500738601) (lf 3539297)) (node (lf 10805829789) (lf 56630151028807) (lf 62129856946257) (lf 9664659472)) (node (lf 4094042157) (lf 62128917192783) (lf 17114833147) (lf 17046683683)))) (node (node (node (node (lf 2483134469) (lf 12080185396) (lf 2483134469) (lf 2483134469)) (lf 7449468967) (lf 1810629) (lf 1153060609606910140)) (node (node (lf 927837190414786694) (lf 16107044960) (lf 927837190414786694) (lf 927837190414786694)) (lf 532533) (lf 15504023779) (lf 3178801)) (node (lf 981886983818403986) (lf 140200686117051) (lf 2056427) (lf 3375473)) (node (lf 55528894275589) (lf 1679555) (lf 1007715) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 125357211287616) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 14967087323) (lf 9445881521099197104318)) (node (node (lf 12013756563) (lf 16107044971) (lf 12013756563) (lf 12013756563)) (lf 12819325083) (lf 1062975421309026468) (lf 3227973)) (node (lf 121508719730829) (lf 106115557105825) (lf 139104127590573) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 1126035161941164210) (lf 11274616867))) (node (node (node (lf 9740061023700435124228) (lf 15435874371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132504104607917) (lf 14832853149) (lf 3326211)) (node (lf 12147925125) (lf 68723570810909) (lf 62129454243941) (lf 3473751)) (node (lf 8191210140627843104918) (lf 1728707) (lf 140203907735783) (lf 10939924496)) (node (lf 1044931881915957384) (lf 14027448519) (lf 974951) (lf 15302156388))) (node (node (node (lf 918828891648401540) (lf 15435874376) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557072917) (lf 140202699612319) (lf 3326229)) (node (lf 1319049) (lf 139100905971885) (lf 62129453998121) (lf 3424613)) (node (lf 12953329823) (lf 56630687883271) (lf 13577312604388730732592) (lf 10940022812)) (node (lf 7315365933) (lf 53331750363153) (lf 17114816699) (lf 11274838056))))) (node (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 131955422773452) (lf 68726792364093)) (node (node (lf 43432789811215) (lf 17046683720) (lf 43432789811215) (lf 43432789811215)) (lf 103366241173668) (lf 53332689952801) (lf 3522847)) (node (lf 50029859676187) (lf 1564735) (lf 132506789388457) (lf 3408231)) (node (lf 12953329809) (lf 40136939708425) (lf 8892402629997261095088) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 47834326425623) (lf 14093884496544902529118)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 991273) (lf 107598678076773038304280612) (lf 3473719)) (node (lf 51131384569883) (lf 140200551768223) (lf 68727060930637) (lf 3506545)) (node (lf 125906229469349) (lf 1925327) (lf 111830139851395718072385586) (lf 13087522846))) (node (node (node (lf 10134610055) (lf 12885884992) (lf 10134610055) (lf 10134610055)) (lf 91880723694654925561987088) (lf 14698569883) (lf 141304358904001)) (node (node (lf 1243008891726479364) (lf 16913358972) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1548349) (lf 108203214755541699262988326) (lf 3490121)) (node (lf 8117414157133615890572) (lf 1153027620231151776) (lf 1957999) (lf 3441021)) (node (lf 783718705347707014) (lf 14832738445) (lf 8389566517) (lf 12886237248))) (node (node (node (lf 92918464454789) (lf 16107044931) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607889) (lf 1826911) (lf 3514795)) (node (lf 12147925125) (lf 139101174472891) (lf 62129454243913) (lf 3318163)) (node (lf 53328528793629) (lf 11953940561512599404548) (lf 140203773452495) (lf 13087408144)) (node (lf 1433763) (lf 16040714439) (lf 1693419988264583272) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 1728595) (lf 14020088513050138345532)) (node (node (lf 113809185431687) (lf 16107044950) (lf 113809185431687) (lf 113809185431687)) (lf 103366241058964) (lf 1585320401457348640) (lf 3309863)) (node (lf 102815008792731) (lf 69823350956063) (lf 893035) (lf 3539303)) (node (lf 811043) (lf 12101424440460528091144) (lf 974965) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 12618104422856248672278) (lf 14093884494345342271550)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228358203) (lf 128108474425509) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 35738221944865) (lf 68726792233005) (lf 3375481)) (node (lf 125906229436549) (lf 1679437) (lf 2023603) (lf 125354929586206))) (node (node (node (lf 13355901063) (lf 1597512) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 68725987057755) (lf 141304157569216)) (node (node (lf 1220755) (lf 138554572243056) (lf 1220755) (lf 1220755)) (lf 68723570860085) (lf 9076870068535266394310) (lf 3260747)) (node (lf 86441664369572614550765582) (lf 1597507) (lf 69826572574799) (lf 3383707)) (node (lf 92919941079177) (lf 5436465223) (lf 8121147495) (lf 589859))) (node (node (node (lf 15944059559941) (lf 16912449603) (lf 15944059559941) (lf 15944059559941)) (lf 1466419) (lf 69825498701911) (lf 3211529)) (node (lf 5838659591) (lf 106115557138605) (lf 62129454227529) (lf 3473761)) (node (lf 53328528777233) (lf 1026932878448541828) (lf 8855513644349823500462) (lf 126453501706256)) (node (lf 1053944579064430754) (lf 1712209) (lf 8389615675) (lf 1335416)))) (node (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 1728659) (lf 141304224522429)) (node (node (lf 113810124955783) (lf 15301640288) (lf 113810124955783) (lf 113810124955783)) (lf 319511) (lf 1859683) (lf 3260715)) (node (lf 120407194820755) (lf 8523341871) (lf 1941739) (lf 3285391)) (node (lf 1859747) (lf 647245) (lf 1007735) (lf 138548935098396))) (node (node (node (lf 7231862348606289805445) (lf 12885491776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 1794139) (lf 9445881521099734106334)) (node (node (lf 10403094675) (lf 15436021862) (lf 10403094675) (lf 10403094675)) (lf 12685107379) (lf 1062977070778040516) (lf 3522881)) (node (lf 121506572230797) (lf 141300197744829) (lf 139104396091597) (lf 3473785)) (node (lf 6912548903) (lf 7315496973) (lf 1859795) (lf 10604183582))) (node (node (node (lf 40133315338245) (lf 1597536) (lf 40133315338245) (lf 40133315338245)) (lf 97318390276241) (lf 68725987057693) (lf 3227907)) (node (node (lf 10537312389) (lf 139654889193596) (lf 10537312389) (lf 10537312389)) (lf 68723839311901) (lf 9076870068535266164902) (lf 3359063)) (node (lf 122606218043535) (lf 811075) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 792726454291169416) (lf 5302181903) (lf 8523800663) (lf 786467))) (node (node (node (lf 112710479126669) (lf 704584) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 69825364451415) (lf 3391763)) (node (lf 1319063) (lf 139101174472877) (lf 57731139051561) (lf 3309923)) (node (lf 88521357631633) (lf 56630687899719) (lf 13577312605488510992464) (lf 138548129792016)) (node (lf 7315267629) (lf 53331750395977) (lf 16980599003) (lf 17046986878)))) (node (node (node (node (lf 2483200005) (lf 12080300084) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 1810581) (lf 1153060609606779068)) (node (node (lf 26940249612297) (lf 983136) (lf 26940249612297) (lf 26940249612297)) (lf 434217) (lf 8634112179769926238370) (lf 3326257)) (node (lf 981886983952621714) (lf 106115691307167) (lf 1941613) (lf 3408241)) (node (lf 88253503491431971867082756) (lf 1794253) (lf 1007699) (lf 92369580261406))) (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 62126769446957) (lf 16846135515) (lf 9445881518900173848766)) (node (node (lf 14161240211) (lf 16108052592) (lf 14161240211) (lf 14161240211)) (lf 16845889723) (lf 1892455) (lf 3375433)) (node (lf 6936696433977169445004) (lf 141300197728433) (lf 130307497500845) (lf 3219847)) (node (lf 96218610196615) (lf 14027432077) (lf 8389599349) (lf 11275624488))) (node (node (node (lf 9731907719) (lf 15436636262) (lf 9731907719) (lf 9731907719)) (lf 132503030833297) (lf 16980353229) (lf 3350935)) (node (lf 1220741) (lf 68723570745373) (lf 66527500755045) (lf 3490135)) (node (lf 8191210140627843104910) (lf 1859779) (lf 132507192058031) (lf 92368640737296)) (node (lf 1044931881915941000) (lf 14966989007) (lf 974935) (lf 15435874339))) (node (node (node (lf 918828892453732493) (lf 1925192) (lf 918828892453732493) (lf 918828892453732493)) (lf 7852171285) (lf 140202699514015) (lf 3277083)) (node (lf 87970997764232) (lf 139100905971869) (lf 66527500509225) (lf 3457381)) (node (lf 106113677910161) (lf 127007486173319) (lf 132507192107185) (lf 92369446043676)) (node (lf 7315234829) (lf 62127843385361) (lf 9372081034554964132026) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3a46cc3770855 0x236e07181ab05f6 0x237607181a5051d 0xc6446fc5eb0c55) (w 0xc840f748e18bb2 0x167c315431d863a 0x1d1437d48e38b32 0x10cc2cc842c8df7)) (q (w 0x10ce1e1807c885b 0x1b5a472c2f10511 0x23a635f88e78e9e 0x1d0a475c47511c1) (w 0x23be37588ed8e8a 0x23ce24788f18c12 0x134204ec2330139 0x10ba47ac5af0b72))) (q (q (w 0x186a2cdc59b0b4a 0x1d3c3a648f78bea 0x18ac47dc74111f3 0x17ac2eb847b0c1a) (w 0x23fe076843091fb 0x240618d831f03dd 0x1a0a481c4990985 0x1cba341c6eb0e8a)) (q (w 0x187a482c74d0e9e 0x23da483c5f50c8a 0x2426422883d0a66 0x562485c73f0d95) (w 0x17d430f490d8646 0x24461798906921f 0x1d34489c74f0dd1 0x169a48bc493122b)))) (q (q (q (w 0x15ea394c66b0e52 0x1914423491989ca 0x1b7248dc8d311aa 0x1b5a48ec70b0e4a) (w 0x2486215891f9226 0x1ad4378c6f30de1 0x189a491c3310926 0x249e21589258b3e)) (q (w 0x1d52486c17d1219 0xa5431546678cce 0x24ae2fa861c9253 0x6840d388a703dd) (w 0xc34315492d8322 0x24c60df81ee925f 0x7ba499c17502b1 0x3843c049358342))) (q (q (w 0x24e612a81ee926f 0x56a49dc2630699 0xf24310493d82ea 0x250607087f8927f) (w 0x20b24a1c74f0e39 0x1b9c368494581c2 0x251e0f083990d32 0x252628c856303dd)) (q (w 0xa224a5c2e705ee 0x253e06a894d84ee 0xf5e1eb83d9124d 0x1612493c2630689) (w 0xbcc30f49518ac6 0x5f4191834a92a7 0x78432f869a92ab 0x255e18e83448d37))))) (q (q (q (q (w 0x23524acc2ff0c3d 0x17e40f7495b8bae 0x124448a88e092bb 0x24de06d893692bf) (w 0x524b0c20103dd 0x77a436c7ef10da 0x76a4b1c1a704c6 0x1cca4b2c1910326)) (q (w 0x1d3c38249678e6a 0x25a62f8862a8e0b 0x1d3234cc69903c1 0x18bc48c89439286) (w 0x70c0ee49198a92 0x9540d081de92d7 0x25be471842e92db 0x1ba433586d70e9a))) (q (q (w 0x9240ee466b8926 0x9d407a81ef009a 0x1d364b689650176 0x1e9e3ce87a70029) (w 0x19aa4b8c20b0b09 0xbe41a6466b88de 0x1cd43a349738306 0x25de22b860c92eb)) (q (w 0x17fa4bcc16f0921 0x7ac0f484430c66 0x25ee47d860a8887 0x25f611482230685) (w 0xf944bfc4450901 0x1c4a4c0c16102b2 0x242e2ab83991216 0x1d4c36dc7350db5)))) (q (q (q (w 0x1cd436149838856 0xe4c4c3c6ed130b 0x18da4c5c4931313 0x82c2a1498d8bea) (w 0x77a4c7c4b70976 0x26462a182050416 0x108a4c9c2fd03dd 0xa2c14785bb0c2e)) (q (w 0x264e17589928c2f 0x1832478c8f10915 0x1832332c6650e86 0x265624a874391de) (w 0xa6c24989130d49 0x1a960b5830b08e2 0x1b32489c9350515 0x167425349358e5a))) (q (q (w 0x175c237842a932f 0x266e13a81ee9333 0xbb6176830103dd 0x124c180c9150c55) (w 0x1972187c30f08ea 0x9dc060465d8cbe 0x2676378848a8cbf 0x267e47584750eaa)) (q (w 0x25324d0c6f30dbd 0x17ac30640d181a2 0x268e4778494929b 0x123a490c921091d) (w 0x17f40f749a58e86 0x1b1e37986c6934f 0x2402379c51f0b09 0x5e41a6834b05ea)))))) (q (q (q (q (q (w 0x26ae20084929353 0x195e32c86570005 0x196611482230689 0x16142c583bd0a89) (w 0x26be087815c935b 0x26c643d85211101 0x7ba354c6690d51 0x13f41c949b38382)) (q (w 0x43c0a249b587f6 0x19a633486a2936f 0x1252351c51f0c11 0xfec40749b9930e) (w 0x26f61fd838c9377 0x129234ac69503c1 0x1b341cc49bf8b3a 0x270617181ee8d9b))) (q (q (w 0x270e17d82e903dd 0x14742da82bb1225 0x1c8e39287229227 0x12542be89c58dde) (w 0x11f4088844a938f 0x1bec360444b8bf6 0x272e10382889393 0x51a362c7250d89)) (q (w 0x14f425c49cd80e6 0x194c3288002939f 0x194e086815c8ca3 0x199e36f86670c4d) (w 0xd0a36fc51d134d 0x17d431c49a782fe 0x71e0c981c693a3 0xdb425d49d380a2)))) (q (q (q (w 0x275e22b899e93ab 0x115c2e2831911f9 0x276e086814293b3 0x2776216891f0925) (w 0x11bc40a49df88e2 0x43406049e19006 0x2796192864093c7 0x2940568077080d)) (q (w 0x19405349e78302 0x27a607480fe80cb 0x2b405283bf080d 0x27b603580ac93d7) (w 0x18224f7c1110285 0xb042de49f18a42 0xb6c30542c18586 0xfdc24542c38a52))) (q (q (w 0x27d648f848a93e7 0x27de074805501fd 0x2792181c2b90605 0x91419849e58bfa) (w 0x270617789c093f3 0x27b2103c2070609 0xf0425c49ed84ca 0x1d3c37c49fb8976)) (q (w 0x162c1de858493fb 0x28062d184c293ff 0x93c4e04a038862 0xc72502c34b068e) (w 0x281e1a3834d04b6 0x18742da8201050d 0x26c0af4a09840a 0x283604880ac9417))))) (q (q (q (q (w 0x251a507c5490c4d 0x15ea508c105020e 0x1cd43a94a139286 0x285e03a8146942b) (w 0x1bf250cc56903dd 0x105408e4a1b92ea 0xbcc46389c0943b 0xb9417a81ee943f)) (q (w 0x9d40d882869443 0x6641474a2383ca 0x154c2aa8946944b 0x28a62d184c6944f) (w 0x2382390c7350e41 0x169421a4a2b88f6 0x10d635386dd0536 0x10d22d2c2510695))) (q (q (w 0x10d618c80ed08f6 0x1bf2353c0e10515 0x286c25346fd8e6a 0x285650a8708945b) (w 0xd1c1a6825d1201 0x1c2e392870a945f 0x182a508c0851421 0x1c9437f4a318a42)) (q (w 0xa2415a82068dff 0x38414442078516 0x28ce06c828e8e4b 0x1b0a51ac04f09b1) (w 0xffc1ca857d0e42 0x88c1a546c380b6 0x28de17789c11202 0xd1c1a6825b1201)))) (q (q (q (w 0x93c04882349473 0xbbc4e08a371202 0x16d41444a379472 0x18344ba87329477) (w 0x16fc2f589758bce 0x28fe5148430947b 0x10b4520c8e70e5d 0x179a521c3770bce)) (q (w 0x29042174905920a 0x43c1624a418bce 0x173448288de948b 0x29261b084aa948f) (w 0x292e0138029051d 0x1b5a526c5330c39 0x230a36bc4ab13fa 0x8944b049fd854e))) (q (q (w 0xa24147827512c3 0xac25d4a4f869a 0x13642d8863894a3 0x16e41434a538bc2) (w 0x295e1ff839494ab 0x18e252cc5b90515 0x9dc1454a5b844e 0x197632e800294bb)) (q (w 0x9441a582310b11 0x298607687b494bf 0xc12264c3770991 0x6bc1454a6383d2) (w 0x299e151884694cb 0xa2a534c4990989 0x1c8439949cb9396 0x1c00280f48e43))))))) (q (q (q (q (q (q (w 0x28961638a248e67 0x211a535c5470c81 0x1ada536c2a3054e 0xbc0a346b78d72) (w 0x29c624c84c694df 0x18e2539c5db06ee 0x1cd43844a758dbe 0x6440ca86a68e13)) (q (w 0xbdc17381ee8e6b 0x291e2df8a4694ef 0x29e61b884d9116d 0x237a343c6b90d0d) (w 0xa9c416497b92f6 0x17444ad4a7b853e 0x18ec2b186de92b7 0x24d435e4a7d8c7e))) (q (q (w 0x13ec44049358732 0x3b43dc4a7f89fe 0xbbc12e834c9503 0x2a162d884bc9507) (w 0x1b7c0f783250c75 0x16d428b861c950f 0xbcc1a38289149e 0x18f42d4863e949f)) (q (w 0x18fe07687b08c7b 0x237a544c27701e9 0x8240d84a8b88f6 0xfb404e4a8d805e) (w 0x10ce0188432813b 0x17fa546c1911519 0x14642b745ff8a3a 0xe061ad83808adf)))) (q (q (q (w 0xe0a24fc35f093d 0xd641b7438386b6 0x7260c981c886df 0x15022b8c5190ae1) (w 0x145c2a145418a2e 0x151628b85448a87 0x6ca0d8c1910361 0x6444b041b38322)) (q (w 0x239606c88e492c3 0xa22298c50f0a61 0x6340de4a8f8b5e 0xd9e1a88366837b) (w 0x15620cfc18b033d 0x14442ad45598a22 0x155e28885568ab7 0x29ca24dc5130935))) (q (q (w 0x176c46c4a7389c2 0x24be2ec892e91b3 0x28f2504c2fd1411 0x176421a4a3d8b9a) (w 0x2a2e2eb8a8a886b 0x288a4c8c5171321 0x5fc51c41ed83da 0x24662e789189447)) (q (w 0x19aa1ebc47907ad 0x176c521466b8ba2 0x1b0e12186c29473 0x28da513c511144d) (w 0x177c3524a3782fe 0x196e32d80028d4b 0x8a001c6550005 0x198401146558cc6))))) (q (q (q (q (w 0x2d633b80b48047 0x782330c69103c1 0x1a5c0f046638d26 0x19de364839883c3) (w 0xe62348c6cb0731 0x1b441cc46938d9e 0xe6636983988d2f 0x10ea1edc6d507b5)) (q (w 0x1bdc24d443b8dc6 0x169e39585a68937 0x19521edc74f07b5 0x1d1405a46558e8a) (w 0x169e3a285a6816b 0x19d2342c6b90d09 0x1cf433046758d72 0x19de39e86768cc3))) (q (q (w 0x198a001c73f0005 0x1cfc34846638e7e 0x19ee396867a8d23 0x1af2344c72d0d11) (w 0x1c5c0f046b98e5a 0x1a4e38b869283c3 0x1a5a32dc6e70cb5 0x1abc33946978dce)) (q (w 0x1a2e357868a8ce7 0x19f2340c6af0d01 0x1abc356467d8d5e 0x19c635786708d5b) (w 0x5234fc6af0d3d 0xe8c00a46af90ca 0xd761ae80148747 0x521acc3590029)))) (q (q (q (w 0x218c00a46bd8f92 0xd3e1a780148d93 0x521adc35b0029 0xe7400a435f86be) (w 0xea61d48014873b 0x52365c7ff0029 0x213c00a46cf90b6 0x1b4e41a80148da3)) (q (w 0x5236ac8710029 0x21a400a46e390ea 0x1bde42980148dcf 0x5238bc85f0029) (w 0x206c00a472b90ae 0x1cf63b380148e5b 0xeb200ac7870029 0x1f341d640138026))) (q (q (w 0x2e00583ac8e7f 0x1cfa008c0110759 0x1f9c35743ad8fce 0x127e0cb849e8d5f) (w 0x1b2235ec1890d79 0x1f2c1a746c98fca 0xd7e0cb835e869f 0x1b2a24dc18f0935)) (q (w 0x1f7436746cb8f7e 0x1b463e886d08d9f 0x1b52369c7c70da5 0x1fdc37146d58fe6) (w 0x1b9e3f586e68dc7 0x1c5a37bc7d50ded 0x1f6439547178fc2 0x1cb63e1872c8e57)))))) (q (q (q (q (q (w 0x5239ec75d0e79 0x175c1eb40158efa 0xc3e0b5830e87af 0x1b0a39fc4e91471) (w 0x3b435246c389fa 0x272c01481b08d4b 0x4c43647458516 0x1d3e461800b0022)) (q (w 0xc123aec5c51461 0xa2c25c82750a6a 0x141c0d38a59051e 0x1d7409386088ecf) (w 0x1d4434388ed029a 0x11ec18c8a2b0eae 0xa22093c5210bd6 0x16d42fe89cb060a))) (q (q (w 0x1e1e0d38a5c8efb 0x1f2640e83771049 0x1f36282855d0b09 0x263431d82310651) (w 0xde432b43298bea 0x1f56217842d0826 0x208a3eec1a50515 0x1ea23f2c82b09da)) (q (w 0x21ea3f3c7af09e6 0x233a3ffc4ed09f2 0x22b240dc8ad09da 0x208a41ac5bf0b82) (w 0x208a2e1c5c10b86 0x2212427c81d09e6 0x49a429c8ad09e6 0x28440a741278b8a)))) (q (q (q (w 0x21e0a78087029a 0xffc2f387210af9 0xc841a5472189f2 0x216e1b0842290af) (w 0x9d442fc033050d 0x8940f781ed83da 0x293c1a683471412 0xa3c546814690c7)) (q (w 0x129c2ce860890cb 0x21a62e286fb11da 0xe52438c3fb0729 0x82c2a048759372) (w 0xa1c4c6c3c5115b 0x16a42d7861d0c3e 0x187c102895c9373 0x17d431d42058c46))) (q (q (w 0x218e179886292bb 0xa24019820b0361 0x188c30f85b5050e 0x9d40f682888067) (w 0x96c12781ee83db 0x11ae235896884b7 0x29124b4c1b714d1 0x17a430f4a1184ea)) (q (w 0x28ae245862b089a 0x1fbc461825b0ee9 0x13ec27888aa9463 0x28e611381ee89e3) (w 0x131a521c2010361 0x11d43174a5d836e 0x116c3a74a918632 0x17d4495861f078a))))) (q (q (q (q (w 0x4400986d29527 0xc8c1a44a958016 0x22c03a80a48693 0x63c25387da952f) (w 0x14842524a998316 0xd5c42c886f1537 0x17ac3ae4a9d86a2 0x1aae35582e0953f)) (q (w 0x182428a82b30cc2 0xc41b742b38c26 0x18321e1c3c30a2b 0x18ba550c2d10bde) (w 0x24aa551c2170432 0x191c1a44aa58c8a 0x2a9e28984a68693 0x64c28c822d1325))) (q (q (w 0x2aae0fa86129553 0x131a1a4c17f0691 0x1bfc39b403d807a 0xbcc1788796955b) (w 0xf601d803c955f 0x231442089111191 0x190c3228844918b 0x212c32488d09193)) (q (w 0x191c46b4ab19192 0x235e55888cf1092 0x29c201ec4990079 0x143c5534a718b9e) (w 0x14b40fa860a954f 0x2ace1f883929563 0x2ac255ac03506b1 0x6c2558c52d132e)))) (q (q (q (w 0x443674ab78a72 0x2aaa55cc00b0026 0x1b1c39c41f783ee 0x1fcc50f4aab872a) (w 0xc1c31547f385e6 0x2ad60c88ab4943f 0x155a54ac8431529 0x1c2c39b4abb8e2a)) (q (w 0xbf429c892a957b 0x24c20180aa957f 0x243e321890e9583 0x2afa561c71b0aad) (w 0x4437b4ac58c86 0x2b1e44680130016 0x124c4c3c9870729 0x2b2e2d886409593))) (q (q (w 0x18b24c4c9890929 0x25a2316c62f0b2e 0xc7453e462f8bba 0xc7453a49698c8e) (w 0x191c12e825114eb 0x2b3e22f874e959b 0x222568c8f90c55 0x7b2044c14f0ce6)) (q (w 0x17e430e42bb8576 0x264c29c861c8ce7 0xd841c84ad383de 0x2b5e2f589a495ab) (w 0x2c1b74ad988ea 0x1c3e354870e95b7 0x15f2254c5930951 0xf9c3204add8a42)))))))) (q (q (q (q (q (q (q (w 0x2b861ee840695bf 0x28dc50282311381 0x7ba511c17f1446 0xa1a12ec25d04a2) (w 0xc7251bc1950322 0x16d41454abf957e 0x2b9612e834495c7 0x270418e85690c79)) (q (w 0x261c2454ae785de 0x3940738014930f 0x2bae178828e95d3 0x2972576c2670699) (w 0x443734a5d8bba 0x1242577c8bf0026 0x2ba2578c57d138a 0x8b40e34ae981aa))) (q (q (w 0x127a0e3c4d5099e 0x18cc2de449f8a36 0x217e42f828895e7 0x189a57ac2310add) (w 0x28b43094af78bd6 0x2be603b8146945b 0x14de29b845f11ed 0x2bee12980910155)) (q (w 0x2bf62b183270c71 0x2bfe07289c30511 0xa1a572c1ed15c9 0x16bc30e885f156e) (w 0x14ac252485f8b52 0xdba55bc5c506c6 0x1c4c2ac4b018782 0x2b401280aa9607)))) (q (q (q (w 0x16642cf8974960b 0x165c4b385e68b33 0x25d624789a50dda 0x13c583c3e50705) (w 0x2c2e05c811e9613 0x3a421883771001 0x191c1f78a5e961b 0xddc274850b0726)) (q (w 0x1543a28801096e 0x270425f80ff083a 0x1efc40680e10512 0x123c238879e94bf) (w 0x2c3452f816302fa 0x1834309859f0a3e 0x16fc0708289058e 0x1ce252fc44d1026))) (q (q (w 0xbcc1444b0d8de2 0x9ec22b88131282 0x2c3e2d788e50efe 0x2ac05680250101) (w 0x49e0768126804b 0x7bc29982bf0c39 0xd341128a0904d2 0x2c463df880d05e6)) (q (w 0x186a589c4670855 0xa944084b158a66 0x2c661ee8382962f 0x2b362f0855d1599) (w 0x10b42d18297098d 0x2c6e47387050856 0x10ba58ec3fd0ebd 0x247c2174b1f8b3e))))) (q (q (q (q (w 0x2772591c48f1643 0x2c342494b2586e6 0x15fc5524b278bce 0x27442b18a77068a) (w 0x2ca632289d08aff 0x2c9a595c4f90bcd 0x10ba593c4f907f6 0x177c47388f91252)) (q (w 0x2cbe200857c965b 0x914598c401138d 0x152c1ba84c29667 0x15ec4e2849486eb) (w 0x2a0c18e8346966b 0x8dc598875e966f 0xd1c1a28163030e 0x18242cb85e69663))) (q (q (w 0x1bac37688ed12ce 0xbcc4a688129673 0x217c4dc4b3b858e 0xd425981b090bf) (w 0x286e50d8612967b 0x1354238873f1011 0x13c02688030f3e 0x2c8a59fc0e901e6)) (q (w 0x2d0e4d28b418b3e 0x2552584cb0914a5 0x268c3094b458c8e 0x108a5a3c4011347) (w 0x16445684b49882a 0x2c342454ad18dd2 0x28a651488d89697 0x28bc12889c10ff1)))) (q (q (q (w 0x20440be89550542 0x191c40184710f3e 0x2d3640287bf101a 0x1bc452f885b0719) (w 0x1ce447688e70d8e 0x16fc2f387310e5e 0x250414482f31026 0x13a41bb82a10ff2)) (q (w 0x16bc2f088091022 0x20041fd85ab0b5a 0x297e40185df100a 0x184c2948527128d) (w 0x179c39888ed1542 0x1dfc10985bf08ae 0xbcc17889c11026 0x1ff43de880d058e))) (q (q (w 0x19025a7c7bf1016 0x8042da82751472 0x2d3c1a18289051e 0x13e415087f901c2) (w 0x200440287bf101a 0x204452f88030bbe 0x11a43cf817d0646 0x2014401847108da)) (q (w 0x28e65a6880f08ce 0x297e29a81ad0971 0x27864028a3913c1 0x1ba451cc5951659) (w 0xff40b7848b134a 0x2aa5a6c5eb08ae 0xe6c1ef80070102 0x5642228481023a)))))) (q (q (q (q (q (w 0x93c480809102c2 0x2c8c2ca89a4969f 0x2d3c3cf80ed02ce 0x17ac4018b4d0ebe) (w 0x1efc40688150bb2 0x1dfc22b89e11002 0x13e44074b4d900a 0x191c5a8c811169f)) (q (w 0xd2c12e8b5096a7 0x1efc406831d16a6 0x2441f780ac96a3 0x1bc43cf875f0916) (w 0x1d2c0b3816f04a2 0x13e459d89a5101e 0x17ac07c88110b7e 0x20045a88815169a))) (q (q (w 0x270417782c713c2 0x115c17187bf101a 0xbc43bf82f31026 0x28f44084b3b900a) (w 0xbcc4098457058e 0x2d3640282f10efe 0x281424586471375 0x5bc39c875f0de2)) (q (w 0x174c2df89750bce 0x2d3440a831d1022 0x204c3bf84571676 0x203417982ef05e2) (w 0x278440088050f7e 0xa8440849bb858e 0x26ec5a6c7f91677 0xbcc4eb88129377)))) (q (q (q (w 0x60c3bf8b3b0ff2 0x1d7c1fe817d0f3e 0x201440089bb030e 0x136c4a8880e93af) (w 0x184c4ba8b270a3e 0x20424a8c8110b7e 0x23b44a84b518ba6 0x204c22b848d0dd6)) (q (w 0x2cec3fc82f31382 0x1d7c1fe89d7102a 0x61c1a0833d0efe 0xb1c4dd81630306) (w 0x200440287bf101a 0x2c9a4a8cb5113c2 0x26ee40788110b7e 0x1efc406834504ba))) (q (q (w 0x26ea4ebc32103d2 0x157453a49bb8c8e 0x201c40481ad0bc2 0x3ec27984e9051e) (w 0x203c4b38b370bce 0x16fc2478b270dda 0x26ec4eb87bf101a 0x1e7a07dcb511022)) (q (w 0x281c191875f02d2 0x58c3df880d068e 0x179c1fd8b4a9377 0x26ec3238b53101e) (w 0x2d4407d88110b7e 0x13cc299880681f7 0x275e59385e7101e 0x14f4407831d1661))))) (q (q (q (q (w 0x17042f288070a66 0x123c376896713ae 0x26ec5a887bf101a 0x19142fa861d0a3e) (w 0x20044f080fb1026 0x3ee4088951100a 0x1d7c407818715d9 0xd1a2f2c3fd07f6)) (q (w 0x275c30e49bb9622 0x18ac40985e90b22 0x5f43cf8319133e 0x259c37488f902c6) (w 0x179a4ebc48b0dda 0x218c4dd8267169e 0x237c31588130b22 0x275c1a3834d060e))) (q (q (w 0x1ba437688f912ce 0x20342f288110916 0x278440088050f7e 0x3ec40a895116a2) (w 0x165459688028bcb 0x1bb44b385e70b22 0xfec27c848b0dd2 0x2014324880f1022)) (q (w 0x218e5a889e11002 0x1c6c29883970aad 0x13cc274869b0e22 0x179c0fe8313062e) (w 0x259c30688df0c4e 0x1ba437688ed11f2 0x17ac24588f10dd6 0x59c17043978b7e)))) (q (q (q (w 0x240435682ad0f3e 0x6b42af871103de 0x7f425c85870a62 0x1834247849d0a3e) (w 0x1bc440388090c12 0x136c27984e911da 0x237c52387510eaa 0x1d7c1338343060e)) (q (w 0xe5c1f783fd07ee 0x204432585bf0ae6 0x1efc40587bd101a 0x17ac13d832d100a) (w 0xe5a170c8151026 0xb842b98187163a 0x218c40988110c96 0x1ef407d88150bca))) (q (q (w 0x278440088051016 0x3fa07dc95116a2 0x2cf4219805f167e 0x16ec13b84230d96) (w 0x82401782890b72 0x60c0a385bf051e 0x115c3bf88111282 0xb86587844d04f6)) (q (w 0x108c01a84b51601 0xa242da85bb0c42 0x9ec4a0828f072f 0x113440082e11026) (w 0x2d344a8880501f6 0x3ec58b87fa81f7 0x5ac238849281f7 0x12d624e84b885c3))))))) (q (q (q (q (q (q (w 0x237a298c8e7085d 0x167c29845578bae 0x175c249830f0dd2 0x14c655f857e861f) (w 0x10b22bfc3ef0b11 0x13b459c45e586ee 0x241a356c5210b8a 0x123a388c2f908c6)) (q (w 0xf5c1ed43018602 0x23e4473854f06e6 0xf6e48e84c287af 0x1754507475f885a) (w 0x12642e28a9a8eff 0x1efe4a185768f3f 0x201e0bf825b0685 0x280a404c19910d1))) (q (q (w 0x18a2405c8e70e0a 0x13742534629942a 0x11b459248638932 0x250e2088b229283) (w 0x219a4a8c44f08d2 0x2ab42f349bb89da 0x21642768a9d13af 0x280e24e85bc93c3)) (q (w 0xa3c14482771569 0x3941788a0f8846 0x2de05b834e942b 0x58253ac5630c79) (w 0x2a7631e8a9b8466 0x26aa05bc0df016d 0x6bc2a04aad82d2 0xa3c13b820b069e)))) (q (q (q (w 0x3741a74ab58512 0x18843248ab5019a 0xa8440c82f30c3e 0x21bc2208449073e) (w 0x2ad615088188893 0x28f42d7896910e5 0x115c01a84f30516 0xdbc16382ef109a)) (q (w 0x28542118a0f0f0a 0x216443087cb016e 0x174c1cf89e110ce 0x110422485bf0c02) (w 0xa8440c8447088a 0x11c40b38b2292d3 0x1e94576c0ed13c3 0x214422b834f022e))) (q (q (w 0x2854211878506da 0x174c1aa8969016e 0x206422384410892 0x258c43344478542) (w 0x13e402a87fd10b2 0xe3c26d84ff09e6 0x11261a88353071a 0x111e435844710a9)) (q (w 0xd441a984f91379 0xd541a988fe92c7 0x25a6152883291ff 0xa3a223c86b088e) (w 0x157431b4b0f834e 0x13fc3fe4b118bc2 0x3fc02a806b0722 0x11241fe8765030e))))) (q (q (q (q (w 0x47258bc35106a6 0x1ff258ec2b905e2 0x2c7414781a5054e 0x216258ec0b7069e) (w 0xa9c07d84f3034e 0x2c5c36387390bce 0x21bc2df8855109a 0x2f4145828905e6)) (q (w 0x2dc2e98b1d0172 0x21545768850816f 0x2f622685d306aa 0x2c7642884711241) (w 0x151c2ae84c310b9 0x119c19186470c7a 0x13fc43988670f4a 0x26644b188ff0856))) (q (q (w 0xd4c42a8851109a 0x239c2e9835706aa 0x1ce4363872f0e0a 0x2cc61318954964b) (w 0x21cc43387a50c8e 0x21344cc896311fe 0x2c943fe885510a2 0x239c2e9835506a6)) (q (w 0x2c9639c86c70e5e 0xa3c13b81a5069d 0x2dc40c4b398512 0x2de4b484470542) (w 0x111e2b0847f0c79 0x187259dc4630c41 0x2cf629e85f505ee 0x10c259fc6690e05)))) (q (q (q (w 0x2d2e1aa83530bbe 0x2d360bd806b01fd 0x21aa5a8c5eb125d 0x14cc25c40b7816e) (w 0x18dc57a863a96a7 0x2d562378b5095eb 0xd0a5abc06303b9 0x137c42c4b599202)) (q (w 0x77c0e181a710ba 0x2064031826303ba 0xa9c15084db0ffa 0x3fa42ec5d30bce) (w 0x2064031817d01c2 0xa9415087fd1066 0x2b25adc0f3054e 0xff41318765030e))) (q (q (w 0x1124433804707de 0x3844268963162e 0xa8407d881900c6 0xa943628833054e) (w 0x2d6c3d288ff0dba 0x21ac2e980b710a2 0x21641798b0e816f 0x11262df85c110de)) (q (w 0x163205bc0b710a9 0x14cc339476584c6 0x219e10885428ce7 0x23fe1ef83e10c79) (w 0x258e12283ff0af5 0x18b2107c20f0a85 0x1dc0574543922e 0xf842c24917880a)))))) (q (q (q (q (q (w 0x2f43d24b178b1a 0x3841798b3916b6 0xa843fe88331032 0x1e1443582a7054a) (w 0x105c32f40bd88c6 0x18c034834e96b7 0x1e94076885096bb 0xa9441980ff02fa)) (q (w 0x21ac150881901c2 0x2d6c5ae4b5f81d2 0x1ff405b80e916be 0xa8440c80e1054e) (w 0x11c42474b5b90d6 0x1e943748b5f82ce 0x2d2c078878511ce 0x9dc428865f11ca))) (q (q (w 0x38442a80b7082e 0x2d2c26d86d6816f 0x9240df885103ba 0x69c4e0834f10b2) (w 0xa2c1448199034a 0xd5c1a888610f96 0xa0c0ef435196ba 0xc740be82490686)) (q (w 0x136c4b6874d03de 0x1cbc2f585e710e6 0x2d2c36c88e70b4e 0xd5c1aa88610f96) (w 0x9bc43585bf0ba6 0x16fc1a8885104ea 0x2d7407080bd10de 0xa8440c8b5b016e)))) (q (q (q (w 0x1ff422682a51066 0x1e9205ec86b054e 0x3fc0b1817d163a 0x2d6c05b8b5d017a) (w 0x1ff4419881901c2 0xd4c15382a50542 0x21ac2e9885506aa 0x23fc2c440b7889a)) (q (w 0x77c3c38b5c817b 0x13cc4264351834e 0x24c41a746d790d6 0x2d744ea827503b6) (w 0x1e1c52c828b0406 0x21640d38b0f06a2 0x21843e580e10dae 0x13fc426435189b6))) (q (q (w 0xd4643583510ffa 0x174c2f38b2512d1 0x21bc1a8886b0b7e 0x20621a8c86b156a) (w 0x1b5e43582a101c2 0x21642f3885d1375 0x1b5c58784491672 0x21cc4cc88e70e5e)) (q (w 0x20cc40c891105e6 0xa9c15282a10ffa 0x2dc2e9835506a6 0x2144435885506a2) (w 0xd460668786816f 0x17d429986430c35 0x29c455e85e68893 0x1b5e08a82c48c37))))) (q (q (q (q (w 0x28423a6c4210975 0x89c2b84785864a 0x69c13a82868ae3 0x1f2e12489388f4b) (w 0x1ff60e0824d03b9 0x135a426c5e1099d 0x251a428c55d0bc2 0x1e0a42ac313062e)) (q (w 0x275c252485985fe 0xdd242ec5c10a42 0x35432f437589ce 0xaf408e4861882e) (w 0x13a427c88b490df 0x22d615a81ee90e7 0x24c645f800b15dd 0x189446b84571139))) (q (q (w 0x56e437815a9273 0x21be2f582dd12ed 0x25a61fe81690925 0x15ba29fc53f0979) (w 0x1af22b7c23307da 0x5ec07f496d84ee 0x1a43c386bc92ef 0x247421649bb80c6)) (q (w 0x2692508c37714e6 0x1af2538c45705ae 0xfec4c440d581aa 0x176c1bb84c6956b) (w 0x28f2577c18f031a 0xa241638423089a 0x39c3ee4b1d81c2 0x131655e84c48fbb)))) (q (q (q (w 0x2af606680dd0d79 0x179c29088690e61 0x152426285e6964b 0x2496492842e898b) (w 0x17ac54c85330fe1 0x293a59cc51f0b22 0x14cc25a4b4b81c2 0x13a43ed87df034e)) (q (w 0xa2a5adc4db09e6 0xa943e24b5d8b76 0x13e45ad87e896c3 0x2d6c27f87bc96b7) (w 0x2d8e2378a1096b7 0x24025b2c17d068d 0x5f41a683471412 0x2d9e17987e30312))) (q (q (w 0x2da62ae85e113a1 0xd14526826315c9 0x2afc3f1818905e6 0x2d842fa87e30312) (w 0x179a572c7ed0fea 0x1f3c5ad896915a2 0x1e6c3ad830708ea 0x98c5b38187068a)) (q (w 0x1f143de82f31276 0x2b942e982a5054e 0x1872568c7d70fda 0xc6431585e91672) (w 0xbcc5b3879b08ea 0x1fb43eb8ae50ba6 0x1cbc47c87310df6 0x1fb415287c516b6))))))))) (q (q (q (q (q (q (q (q (w 0x2c3a568cad10f9e 0x1ef42e087db01c2 0x2d6c3e74ae5854e 0xfec3e74b398fda) (w 0x1e6c18c84751456 0x1bc439788f916ce 0x2b443f485e70e72 0x2b942e98b390fae)) (q (w 0x1fb415287c505e6 0x2cf43e589569457 0x24ac28f8a990f4a 0x1cc437d8a2b0fea) (w 0xbcc59c8ae50bce 0xa9415387c50f7a 0x1f8c0c487ed0ba6 0x28ae0708b4c92af))) (q (q (w 0xa3c14481a11335 0x1fb24cdc7e30312 0x2d6e3e28ad1854a 0x1fb25b0c9570c8a) (w 0x63432487e9098a 0x266a262cb5b031e 0x2af60e081c3157a 0x122a5b3c8f50e49)) (q (w 0x16d42378621089a 0x147c07082890fa6 0x140c3e78a9907f6 0x2af45b38b6b8fae) (w 0x26aa5b3c2a70f7a 0x151c5b34b6d82de 0x1ce437887310df6 0x1f1432487e905e6)))) (q (q (q (w 0x1f7c3f685e7054a 0x255c5b087f5098a 0x15ec200875a96cf 0x1ef23adc23704c2) (w 0x1d6e3ad8b6f854e 0x2af45b581a103b1 0x62448082a70f7a 0x1bc439886fb0fc6)) (q (w 0x2a443cd82f30e72 0x2d9c3ad872f11f2 0xa943e286490fd2 0x1fb42f387370e46) (w 0x2d843fa84c50fbe 0xd0a262c7d712ae 0x1e6c3ad84c502fa 0x19243f48b671522))) (q (q (w 0x1c8c15287c505e6 0x179c397873711f2 0x1f5c5b087f50fda 0x2b943f644c592ae) (w 0x13165ad84c505e6 0x13123adcb2d0dd1 0x174c3f644c59672 0x11bc31344c5898a)) (q (w 0x1e940f7479b8bd6 0x70429a87d79382 0x12740d381d90972 0x1fa43ed87bd04c6) (w 0x136c27c84f309fe 0x1f143f687e30312 0x7043eb44ff95a2 0x624131853503b2))))) (q (q (q (q (w 0x12e456887c50fc6 0x1f5e281849d034e 0x27041438a4b12d9 0x7640ef81c30382) (w 0x2b443e287e30312 0x25b61fe849492af 0x26423facb1d0fe9 0x12e425d89bb0782)) (q (w 0x131424e8503034e 0x26463f682a70f7a 0x26443ed85211531 0x179c39886fb01c2) (w 0x1fc42df85d30fd2 0x264627f87ed098a 0x1f8c0c489c11335 0xa9c3de8ad10f8a))) (q (q (w 0x105c3fa499b8fda 0x23d42c286bd0c8e 0x266c0e0855f16ae 0x147c1b08957034a) (w 0x63c0c58a990956 0x13fc26287f10b7e 0x141456887c504c6 0x1ef44c887d70fb6)) (q (w 0x1bec07087ed054e 0x174c27f85e70e62 0x1fb426287f10b7e 0x13fe0be8b588317) (w 0x1e920c5c18b0f9d 0x2bbc3e947bd85c6 0x1fb4272872f0e0a 0x174c2f3818b0fbe)))) (q (q (q (w 0x139426287f10b7e 0x1f3c0c587df0fda 0x296452886bc8faf 0x7640ef80430f0e) (w 0x1f2c3eb87e90a0e 0x1f143f181890f7a 0x35235ec1a715a2 0x76402186bd004e)) (q (w 0x1f5c3f4850703be 0x6240d387bd0f96 0x2dbc56887c50fc6 0xc742d240278fda) (w 0x35659b8a831382 0x1fc42df85d30bcd 0x9c3ed84df098a 0x6263f6818b0fbe))) (q (q (w 0x131c3e983770f9d 0x137c0c4872f0e0a 0x62c3ef80270fb6 0x63c0c687ed0ba6) (w 0x98c28281dc804f 0x9c15087c08313 0x8442a040278fda 0x16cc211418b8792)) (q (w 0x63e1ab849a831b 0x2cf2108c3c910cd 0x190c5b443c98c8a 0xd2613383488937) (w 0x1df2262c5050ff9 0x171c43744c78bea 0x16662ca85988b4b 0x2afa06ac64701a9)))))) (q (q (q (q (q (w 0x176c40546bd8c8e 0x1e1e276885c8efb 0x2c6a0f9c1f31561 0x11e41eb47c18bba) (w 0x1f162eb892487af 0xc3a3e7c5bf12e9 0x191c298430f88de 0x9ac0f1826c8a63)) (q (w 0x10341cd840a84d7 0x134c2d584d684db 0x1036271862e8817 0x7ca269c5d70f35) (w 0xfcc1eb41f38b8a 0x1db426f876e87af 0xbfc51d895887e7 0x51a26bc46301ca))) (q (q (w 0x127c2de418b8316 0xfec29089a289c7 0x1d14031835c8c5f 0x1dbe0c885bb0052) (w 0x1e6e2e885db116d 0x1264261c3770985 0xe34207885a8fa7 0x1b1c39788e70856)) (q (w 0x229c55c47d78e72 0x179c58684948fb7 0x1cfc23888a28fbf 0x225426c88bb110e) (w 0x1eec07f80e9009e 0x170403181bf0462 0x22bc37181ef1202 0x69c0d281a1050a)))) (q (q (q (w 0x16e42d787f71196 0xa3a142c27504ee 0xa161a1828501c2 0x1f8e2ed83770861) (w 0x16541b185230949 0x179c44f47e98b46 0x222453987050e5e 0x70426d88990bba)) (q (w 0x17140eb81df036a 0x228443c89c10f96 0x1a4004889b112e 0x69414782f304ea) (w 0x1fa3f6c7dd01c2 0x1fe20e8037078e 0x20d43f8c45715b1 0x1e2c44987ab112a))) (q (q (w 0x10d43d747f59122 0x1b143868a73115e 0x10d61bb838d0d8e 0x1ea43f8c5c50fe1) (w 0x22143c4888710f6 0x22943f887b08ffb 0x10d43c788b91176 0x16241f787f50ffa)) (q (w 0x70411686390a12 0x1f7a21ac4db036a 0x115c2e987b187fa 0x1e4446187710b8a) (w 0x27043f988a710fe 0xdb41b58545086a 0x136c03f842306c2 0xcf41a081d703be))))) (q (q (q (q (w 0x58c0c3817d066a 0x16d42d780690012 0xbc417982ef058e 0x16ec07081a5051e) (w 0x1ab44d5407f8fba 0x22fc237845702de 0x1e44461888d0ee2 0x98c46587f3114e)) (q (w 0x18e412482610f96 0x224221ac2f10696 0x17ac51e89a508de 0x1e2c5b1878e8d5b) (w 0x115c35647f18f12 0x11bc39f46ad8b8a 0x224c45c880b906a 0x1fc242dc8d3110a))) (q (q (w 0x202c45246ad8d5a 0x202e43d888b1156 0x115c0b78a3d0ee9 0x216c40587f10d5a) (w 0x5bc2e287de8d5b 0x22ec2ee845707fa 0x22bc46b88d5110e 0x2bec35687990ef2)) (q (w 0x15cc28285830392 0x1ab626d81b50c96 0x20d42e9816f164d 0x2ac43f87910ee2) (w 0x24c4203800b0e9e 0x119c23f847d02ae 0x77c35686410c8e 0xcb421a833f03ae)))) (q (q (q (w 0xb1c0d280050012 0x1ccc07482f105e6 0x136c22b8a3c82af 0x231c3c888c31196) (w 0xc8c199890103be 0x8b40eb46ad858e 0x8b628c89c10f96 0x16bc01b836b02ad)) (q (w 0x1ab413a822d0b6a 0xbcc17887dd0e66 0x240d2828f05de 0x2704115815e82af) (w 0x11941d5843d0882 0x55c0188423078e 0x16bc21a833f03ae 0x9d411685bb0b6a))) (q (q (w 0xbc43ee87330d5a 0x69414782ef05e6 0x141c10840098012 0xdb44ea84bd006e) (w 0x1fc00480fe82af 0x296417981570fda 0x38403481a5051e 0x1fe23284228013)) (q (w 0x55e1ce83a906b2 0x75c0ed82630a11 0x55c026804f09b2 0x6542dd8277045a) (w 0xbcc1458a590b5e 0x108a1b5c2f105c6 0xe7c21f843586de 0xbcc28e80d50bfe))))))) (q (q (q (q (q (q (w 0x11c439f443f85c6 0x22343d988b30b8a 0x229c43f88c71186 0x10fc2de85e301aa) (w 0x2c9a2ffc2f30a0a 0x1e643dd86ad82ce 0x22523eeca4711a2 0x1eea3f6c47508e2)) (q (w 0x1fc63f687ab08de 0x1f7652387dd110d 0x1e5c3dc86ad1109 0x1ab641a87dd119e) (w 0x23544488167024d 0x233446987951156 0xc1c3f886ad0f6e 0x172c2f0864b0696))) (q (q (w 0x15a4325834a824f 0x16f426c89130462 0x74c2ff8509024e 0x64417882f309b6) (w 0x11c459341278506 0x5942e5c5d303a7 0x22343d988bf0b8a 0x1dc443f87911186)) (q (w 0x1f2c13187f3125a 0xbc4171824904c2 0x174c35645ff8322 0x23544ec88908d5b) (w 0x234c3ca88ab0fbb 0xc743f886ad0f6e 0x13142658235060e 0x49c28d849f1382)))) (q (q (q (w 0x13c2ff8b5709b6 0xb1c079804d008e 0x3a417882f305de 0x3e41b5819101ee) (w 0x268a093c0e10012 0x14840b384570b8a 0x1e54455888307f6 0x127e3db88cd11a6)) (q (w 0x222c447862f10ed 0x59c22b87cf08e2 0x129c2d1842e8997 0x1cc439786fb11ce) (w 0x177c23885210bce 0x132c3c6878b0f26 0x177c22b8b248997 0x1ebc3d5877b0f6a))) (q (q (w 0x59c2e544cb8996 0x1e5c3dc88851126 0x13cc440451b919e 0x132c2e5c7ff1152) (w 0x132e24f88350a36 0x13a449681c11149 0x59c3fe451b89e6 0x21fc3c4879781aa)) (q (w 0x136c3f381dd0a36 0xbc417182f3058e 0x1e5c3d4451b8322 0xbcc163887f0f12) (w 0x223406a479785e2 0x1e3a3d5c7ed08e2 0x1e2c4e0873f098a 0x1f3a3c5c2f10f22))))) (q (q (q (q (w 0x1e2c0b387ed88ae 0x1eea3ffc2c70f56 0x1ecc22b80d5147a 0xbc416387ff0ef6) (w 0x13142f184e28fff 0xbcc46387f301aa 0x20d428d87fe89c7 0x146e0c8879705e6)) (q (w 0x1e5445580d50fb9 0x146c3db88c30bc7 0x17fc265843f09c6 0xb1c093815701e2) (w 0x3dc07482f105e6 0xdac14181990322 0x49e070800901f2 0x1edc46185e311a5))) (q (q (w 0x10fe17882f3058e 0x224c45c87ab0e7d 0x10fc41a851b0f72 0x17fc5ab87970a0a) (w 0xd74079804d0996 0x6440cc8127082e 0xb1c00480e106d6 0x3dc07482f105e6)) (q (w 0x16fc39f412781f2 0x230c44688b30fe2 0x1f2c3f9863910fe 0x1364124833f0666) (w 0x3cc026804f03ae 0x6542dd822d02ae 0xa2c52c85af0b6a 0x3e40938351034e)))) (q (q (q (w 0xbcc00480e101d2 0x230a093c2f105c6 0x27043f987910fda 0x77c3f881bf09b6) (w 0xcf41a0863903ae 0x8b40b1817d066a 0x16ec0ab806301fe 0xa2c2d785b5032a)) (q (w 0x240708351034e 0xbc417182f3058e 0x10242c44333824e 0x27041d083a70a2e) (w 0x77c0e181bf0a12 0x61c19e834103ae 0x55c03180ff045a 0xa2c0ca85bb04ee))) (q (q (w 0xb8c179800901c2 0xd0431c422d85e2 0x232c3b780ff066a 0x108c51e85ad082e) (w 0xdbc23284f308ae 0x21fc46387911186 0x14641d083ab114e 0xbcc16380e10a3a)) (q (w 0x3b43c5436b85e2 0xb1c3e784570ef6 0x1cfc45c43a785e2 0xbcc41a83a71502) (w 0xff44cf43a78fe2 0x1dd446a8457087f 0xe9c3db88d30f2a 0x12c26c8509074f)))))) (q (q (q (q (q (w 0x18e411a87f50ffa 0x6fc17882f3058e 0xf9c1c044e389b6 0x138c1198053099a) (w 0x16dc1ae81bf16ae 0x14a271c5ad0b66 0x8cc2b2851b8702 0xe7c21e84348a3b)) (q (w 0xe9c3fe45e38906 0x2642f1863d0fea 0xb1c284851d046a 0x136c0df82f105e6) (w 0x256c5938a608133 0x20d43f887f50ffa 0x294c1f285e2874f 0x132c1d385690c7a))) (q (q (w 0x2d5c04c84c5093e 0xb1c2718157037e 0x27040cc82f105e6 0xb8c004836b0f96) (w 0x58c199822d0322 0xd0419a817d030e 0x266070812701fe 0x46c1cf84410869)) (q (w 0x26408dc41710c2 0x2407080ff02fa 0xccc09382f105c6 0x3843b781568133) (w 0xdbc03f43a78322 0x10d62b4840a80ff 0x127e31a86310b79 0x1f7c1fd83fd0ee5)))) (q (q (q (w 0x2d1c3b444cb90e6 0x132c44288811362 0x171431744e3906a 0x234c45588830bff) (w 0x174c271462f919a 0x275c43144e38c5e 0x1e4c3c784f30a42 0xbc43c68aaf0f12)) (q (w 0x1dca317c2f3106a 0x1db41f98777164a 0x20d42e9862f02de 0x5bc3ba43f385e6) (w 0x138c1f987950c63 0xbcc163864b086a 0x120454d43f385e2 0xfcc271c6470b0e))) (q (q (w 0xd2c22683c50776 0x18bc3ca43bb8736 0x115c3bb462f85e2 0x2aac2f346358eb2) (w 0x22141fd88350ba6 0x115c49c88d31036 0x1e542e9862e8eb3 0x192c1f984350eb2)) (q (w 0xd841e083b909c6 0xe6c1c183bb0846 0x45c480834b00fe 0xe9c20b88610236) (w 0x7540e7806b00c6 0x1f2c04c805501fa 0x6440cc836b1382 0xbc40938333045a))))) (q (q (q (q (w 0x38417782f305c6 0x1e9a04cc009065a 0x1cf4265890102d2 0x174c26a85c10686) (w 0x21b407e806b089a 0x283c1ad86cf0da2 0x28dc5878b5703ba 0x9dc2dd85b90b5e)) (q (w 0x38414781a10512 0x132a093c24903d6 0x21b422685d30b82 0x61c50786cf0da2) (w 0x25f40df81c102c6 0xa2413b85bb161e 0x15a4320433381c2 0xdae23387f106b7))) (q (q (w 0x222c3d780ed1645 0x259c2f385950b82 0x19721d3c48f0dda 0x1fa41cc84ab06ca) (w 0x16542d184110826 0xfec01c842f1282 0x22ac441889101da 0x23043db88cd10da)) (q (w 0x1bac37d80b7074e 0x9c24786e911ce 0x174c2ef88908777 0x1fc418e836a87e7) (w 0xdae0f583f30776 0xd0c07a82311469 0xd6c32544cb81fe 0xf041cd86210bc6)))) (q (q (q (w 0xdac226842306de 0x13fc26581630676 0x49c26d81d50a12 0x240f582490666) (w 0x16d42d78a37161e 0xa2413b85bb0b72 0x26414781a10332 0x3cc3d941eb81c2)) (q (w 0x122c0b1847101fe 0x1ce422686f10fbe 0x18c1fd85e70846 0x22fc27985c106de) (w 0x21fc461888d0d5e 0x7ac0f7892d0742 0x16ec51b8b0f0012 0x684144827504ee))) (q (q (w 0x38404c83f3051e 0x1714290872083d7 0x1dc443f88c3117e 0x9843e588c7125a) (w 0xd3452782370492 0x187403f4333851e 0xdae1d083ab0a2e 0x1ab43ca845711a5)) (q (w 0x136c1dd844d12a6 0xc1c18e81270fe2 0x1f2c0f783450cb2 0x58c0c1817d06d6) (w 0x28dc58780090666 0x9d413b85bb0b6a 0xa3c0d081990512 0x7ac070809907e6)))))))) (q (q (q (q (q (q (q (w 0x24ec0c1836a824f 0x16ec2da8b0f0012 0xd0a0f5c0e10512 0x60c2f5846f143e) (w 0x191c46384651196 0x1cbc47c81eb0c92 0x13cc2e084230bce 0x21fc461888d06de)) (q (w 0x241d083ab114e 0xfcc14485bb161e 0x49c13180e10132 0x27b42c181dc83d7) (w 0x291c42d433380d6 0xdae1a18307050a 0x1dd4469843f11a9 0x267a1d0c7b71106))) (q (q (w 0x136c3f3858707de 0x5a41d343ab948e 0xeac3dc88530eee 0x108c22683a1050a) (w 0x16ec587836f0a8a 0xfcc14781a10512 0x191c3f8864901c2 0xa161318343060e)) (q (w 0xddc1fe816913b9 0x220c44888b70eea 0x136c074836b0f6e 0x18c5ab84c501fe) (w 0x8bc1998285073a 0x2c3c1a1897d0462 0x3841448277146e 0x191c3f8864904c6)))) (q (q (q (w 0xcce22b8794850b 0x1e221b5c8d30742 0x124c1fe888508ae 0x179c31a87390de2) (w 0x136c1b58835074e 0x61c0ab81bf16ae 0x1fc414281630306 0x2c3c00486490c8e)) (q (w 0x7bc1f982770b76 0x7ac27f828904ea 0xa3c0d0812704c6 0xa1604c8a3701c2) (w 0xdae1cd83a500fd 0x55e0ab80530702 0x10b21d0c7f1074d 0x3b41bb848d123e))) (q (q (w 0x224445b877507fa 0x11341d087b71106 0x1fc426d815712a6 0xc7411781dd098a) (w 0x60c0c380f701fa 0x24ec1a2865902c6 0x7ac0f784ff050a 0x6841f9812704c6)) (q (w 0x16d42dd827704ea 0x2c3c1448a37051e 0x26600480e10132 0x131425384991131) (w 0x1b6428f85410df6 0x10b44a9861d08be 0x11ec52383711142 0xc7411788a300a6))))) (q (q (q (q (w 0x1f6444d83070676 0x49e0df88970b82 0x3b423d831912dd 0x8d402584d882af) (w 0x228c32385090ad2 0x1cbc47388f902ae 0x13cc2e883450bce 0x227c44b85c110f2)) (q (w 0x1924265850883d7 0x3dc09342858676 0x291c4508285069a 0xc1c18e88a308f6) (w 0x13fc3d680ed03d6 0x7bc03181bf16ae 0x684279872b0f96 0x16e413b82750332))) (q (q (w 0xa3c44b85af0b6a 0x240708b0f0512 0x22243ec88791136 0x291a093c099113e) (w 0x120a0f5c47b0632 0x18e431d84150ada 0x29f428442858b7a 0x178a1d0c2ef15ce)) (q (w 0x16dc142436b86d6 0xbcc1d0836b0b66 0x18f2142c9c105e2 0x17841b585090a3a) (w 0x7ac45182850b5a 0x13cc39581bf16ae 0x8b444b811b0506 0x222443c800901c2)))) (q (q (q (w 0x22844e082f1113e 0x226c17187cb05e6 0xcd404c87ad0fb2 0x3de07e80f7024e) (w 0x69c39581bf03ad 0x2407e80f706a2 0x49c17187cb1382 0x3de04c87d91136)) (q (w 0x13cc0ec81a7112d 0x8a445181eb09b6 0x21e407b834b063a 0x2704177889f1112) (w 0xb8c3e582f31142 0x1eb43ec889b024e 0x265c3ae40f78132 0x23b444e852101fb))) (q (q (w 0x228c39880d50df6 0x136c44b81eb0bce 0x75c0ee8199034e 0x16fc2e887d91136) (w 0x1cac1a8811a845b 0x46e07080f900c6 0x13a41bb861b112d 0x704395889906a2)) (q (w 0x46c11681b5037e 0x243d680f70682 0xb1c44485d110f2 0xb8c3e589c105e2) (w 0x22842df87d91136 0x26444f812705e6 0x1a9c0e780fe81ef 0x6fc395827701e2)))))) (q (q (q (q (q (w 0x138c44e411b81c2 0x129c1f783ff0a3e 0x22241bb84990726 0x10d42af864a845b) (w 0x1b1c11688990816 0x1cc439c83830df6 0x13cc03f85e70736 0x225c08b819903aa)) (q (w 0x105c1a888610d4e 0x18c3b5872b04ee 0x38402a80f900d6 0xbc444485d110f2) (w 0x227c17988a10b7e 0x1f2c17789010696 0x3dc0be811b05c6 0x226c3ec81271382))) (q (q (w 0x1caa03fc0090132 0x1fc07f80f301e2 0x38404c80f702fa 0x286c43140098012) (w 0x26628c8a1880ff 0x15ea07bc5e109b2 0x282a08dc215043a 0x83445a4127864e)) (q (w 0x24f40a08143045e 0x284c316421582ba 0xed42928946845b 0xa1601384ab094e) (w 0xcd62f884770c4d 0x289a1b5c5b70845 0x9c32843a1804e 0xe0138002874f)))) (q (q (q (w 0x195a1d5c0270cb9 0x9c32d43bb804e 0x10fe0138698886b 0x1a6a043c027010d) (w 0x9c34a447b804e 0x138e01386608997 0x78228bc0270cc5 0x9c3ea41e1804e)) (q (w 0xace01382b28a33 0x215228ec027128d 0x35c4364027804e 0x1a4c37240cb8196) (w 0x178e1dd87148b6f 0x4c00580110e55 0xeac1cc461b9136 0xfc41b9838c8c5f))) (q (q (w 0x19460c989b28c6b 0x2fc50e46578816 0x189c1e88576817f 0x1c8c39788f90a9e) (w 0x11a436646598e6e 0x175c235465b88da 0x198607384228cbb 0x1342331c0450705)) (q (w 0x14426746938a02 0x14a428e469589a2 0x1a6e06d80fe8d33 0x18e2356c3770719) (w 0x17ac30446af8bc2 0x1b9620985a68d9f 0x10ba38ac36d0979 0x1784594472181d6))))) (q (q (q (q (w 0x1cf615288c28e57 0x129a3acca490845 0x50a0fcc1f903fa 0x76a016c145005a) (w 0x28a20a2c069034a 0x3bc51f476b86ee 0x1cf4421437d86fa 0x1db622b8af08e7b)) (q (w 0x1a260cf86890995 0x1dae47387050ed5 0xe823b7c5eb0c15 0x26743864771889e) (w 0x23642d184c28eef 0x134c3a986db0e12 0x122a3c5c5d508de 0x1e461fd878f88de))) (q (q (w 0x1e5e25289c90719 0x1eae29285230a39 0x1eb62ea89830efd 0x1d4c2d187090985) (w 0x15242ea877f0f5a 0x154c31344c386ee 0x104c1dd477f88e6 0x1ebe2a884ca8f5b)) (q (w 0x145e0de85170d19 0x2032346c44d0285 0x20a439e89fd0012 0x1ece07783ba8e7b) (w 0x1cf21bec1bb06f9 0x75a39ec8c30542 0x7f42be47b98332 0x1f561fd848a8f9f)))) (q (q (q (w 0x21623ecc0ef0755 0x6d426a47dd85e6 0x1ff62f7860a8feb 0x15f23ffc1f50af9) (w 0xbc4432480b848a 0xb2c3fe480d81b2 0x1ff60c1880c8597 0x14042ae849d1099)) (q (w 0xddc34b818e901b 0x186425e418f86e6 0x20a646288269037 0x20aa421c9091091) (w 0x20c4411882f0892 0x1fce3f9828e8893 0x214e0b083ed0c81 0x1a4a42ac0eb0861))) (q (q (w 0x1a4e2f0849d0aba 0x216624e8501096d 0x7ba18ec73d0639 0x1cf448041ef8e7a) (w 0x217639e89a890b7 0xbb2433c73d1359 0x1cf44e142ed8e7a 0x21de39e898e90df)) (q (w 0x288243cc73d1381 0x1cf4517487b8e7a 0x221639e896090ff 0x264a443c73d14ed) (w 0x1cf454348898e7a 0x223639e8a049117 0x281a005c73d0015 0x1cf4102488f8e7a))))))) (q (q (q (q (q (q (w 0x96e39e825a840b 0x4a008c73d0021 0x1cf456940138e7a 0x225639e8ada9127) (w 0x14c244bc73d15fd 0x1cf451145318e7a 0x97639e825c9133 0x1af206ac73d01a9)) (q (w 0x1cf456646bd8e7a 0x201e39e88069137 0x8523e5c73d0f95 0x1cf427f42158e7a) (w 0x195e39e865689ff 0x156a328c73d0ca1 0x2c396473d8432 0x21a451286129143))) (q (q (w 0x1aae27186aa9147 0x179c39888ed1145 0x2cc441548a38a42 0x147c3e648a58f42) (w 0x229e2f786aa8f9b 0x228600980111141 0xd1c1a682550639 0x68c29a84b8915f)) (q (w 0x64414545358a0e 0x1f2c1a148b3832a 0xb9c3e548b590b6 0x1e840be8955115e) (w 0x249a45cc6450f86 0x4c36546bd8d7a 0x1f2c1a546cb8016 0xbdc173831d1177)))) (q (q (q (w 0x1af245fc645115e 0x1af61798a370c8a 0x230e27f81a303bd 0x29d2462cafd1115) (w 0x232e44488c7864e 0x2b1446285af0512 0xc9c0f748c58bea 0x25c0ad81609203)) (q (w 0x2524320415b81e6 0x2312484c5b504ea 0xc9c4ae48c58c86 0x18f42b781609227) (w 0x222c0f785e1064a 0x24961938a9c9117 0x188403a80770a81 0xc9c1ad4541828e))) (q (q (w 0x2494445435b8bc2 0x190c465890e9117 0x249605c81429197 0x7ba493c0910149) (w 0x51c0a18075021e 0x69c2a042ed85da 0xbfc144828f0b6a 0x27441f584828a83)) (q (w 0x11fc54a492d92ba 0x254029493988fa 0x4400a493b837e 0x129a00ac00b0026) (w 0x434396493d8332 0x85403480631283 0x24ea10ac7c301fe 0x16c407b493b80c6))))) (q (q (q (q (w 0x251e0f7865106b6 0x24fa365c0110d95 0x15040d0807d0b6a 0x237414781470512) (w 0x22d608788b48a83 0xd0c12a88dd8286 0xf1c130807c927f 0x216c46e813f0686)) (q (w 0x28ec4a948b5916a 0x3cc07f48dd85e6 0x95442d494980c6 0x75a4a9cb65069a) (w 0x6ca4abc1bf00c6 0x25660eb81dd0a0e 0x1b42089c1130181 0xfbc249496180c6))) (q (q (w 0x260e4e2857a92eb 0x1aaa4c7c1670f6d 0x1aae10f81fd83fa 0x81a4c8c46714d5) (w 0x273a4c9c2891112 0x3cc43649978346 0x157c268499b81e2 0x7bc36f8784933b)) (q (w 0x25b60b9896c8f0b 0xa1a4d4cb190b15 0x18c43641cd839a 0x26c623e874e935b) (w 0x2a5a4d9c47d0239 0x141c25c49bb80c2 0xbfc51949c18a66 0x29544e781ee9387)))) (q (q (q (w 0x77c11188890f4a 0x16bc48947a583b6 0x244e147828b1112 0x27c24e2c1850685) (w 0x21bc14749bf937e 0x244c19440d981b2 0xa3c17582f31166 0x2bb2194c28b0b5e)) (q (w 0x247c4cc49138bbe 0x25943d2491f8f22 0x6840f747a5834e 0x2726144828f04ea) (w 0x1a624ddc2571375 0x3c439646998a4e 0x1e0417c881693a3 0x27662b6864093af))) (q (q (w 0x2704034806306bd 0x69c1a885070f4a 0x26c623f89b09383 0xe0a4fec0630dcd) (w 0x15bc3204a058ace 0xde43174a0782c2 0x24f637e893c8c5f 0x722314c62914d1)) (q (w 0x5540a14a0b8446 0xfec4fa88d882ab 0x23642ce83da93eb 0x26ba1edc4c306ee) (w 0x23ec5aa49af864a 0x8bc1a548fb929a 0x22be43d88ae929b 0x284e0c1887b0699)))))) (q (q (q (q (w 0xd2a457c183115d 0x22be45783210492 0x28660c8819303b1 0xe42457c183115d) (w 0x92c0f743918032 0x11bc44f425784ae 0x136250dc6011236 0x3b43db4a1d8706)) (q (w 0xb9c42d88ba943f 0x22ee0be895305ee 0x812510c2c7028d 0x288e4b982f90492) (w 0x1b4a4d5c1731355 0xf6a512c0f101e6 0x8121edc5d70a92 0x12c1c14205844a))) (q (q (w 0x289e02d8a568a93 0x26d2514c3c90639 0xfac4ae4a2f80b6 0x1d8a519c5f50c72) (w 0x14e418e4a3592d2 0x126e24d892b1477 0x233251fc5510a39 0x1352524c8ab09de)) (q (w 0xaac07d4a51809a 0x200653f88008557 0x29864b287cb03b9 0x24b2395c5690e55) (w 0x28a4483895d087a 0x15a4268443d8bc2 0xf745ab838294d3 0x221c2af858b0cae)))) (q (q (q (w 0xbdc32882631432 0x217c2984a6b85ce 0xbdc18e872a90bf 0x19cc12e472b910e) (w 0x7bc3288a688ce7 0x14e40f74a698bc2 0x29f619281ee94ef 0x2402506c2531419)) (q (w 0x140425a4901864a 0x35e06b89cc896b 0x32e0a180f30195 0x26c04a82331439) (w 0x49e23f81268137 0x1fa219ac5d70669 0x173457b47e989de 0x1b3e2df86ce939b))) (w 0x2caa3e9c5db0fa5 0x171c1614a1d8b7e 0x587 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(4,12953493673),(5,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(17,124521868339641412000743429),(18,515044718053547161499015979150),(19,314468809833471633322033012780),(22,8117414157133615939717),(25,77380587534779238151790760),(30,108203214755541699463929863),(50,7674566190327676371077),(63,2535588436701712375976671587041316),(67,3189150858733424164177580376726053472253952017),(68,556749474090244277097970156648469169831942),(76,9408915964908889538722),(77,74357461319971482251813007),(78,131401304367238),(90,126033542186047456325828627),(91,67),(94,633902378027517763353822347440),(95,116010960257179),(101,544750442702763470776633057400),(104,103366241001619),(106,9408924951217087725728),(107,8117414157133615865989),(108,815247201072857245),(123,631419243840446821342454792354),(125,1376296),(126,63145550647122476797166260155119534116),(137,63475505413778654446649491),(141,13577312602188096593959),(147,9408771818932743168154),(162,1044934630695026821),(170,544751350430150354575589302420),(171,14094852773213566066719),(173,549711271537550549223010877575),(196,8892371081156141301896),(197,594282856124500891624589729940),(198,138003474841748),(199,2150183035919168982243682177048642),(207,10773132750418941878276),(216,1026915284316102788),(217,1026919682631049348),(222,10847144907794660253702),(227,74357498236005667501834374),(228,126455515504774),(230,6936791021115759992999),(233,2454463750954141640924395534024735),(240,1806001728584532012),(245,4686036011203080937503),(246,1026924081684324520),(247,102266259734690),(249,114861087508177387602190381),(251,14020088509750529368109),(252,107598678058756990325727277),(254,269902967459890680502558244892),(258,77380587498734498214191266),(259,76169411045732989051043988),(263,1135039063399170237),(264,138554573168781),(266,36890539458853716002863793613917290548),(278,314470926191642825358326612016),(299,837766848812695697),(301,869296994543485073),(302,1085473625552068770),(309,1080969475564830864),(310,16107839632),(322,32519705027659348935003224510071125509804759826468),(341,11275280437),(345,63140865388218693927560816063139905564),(349,1130528863346401448),(352,1108009767241474203),(353,14020088513050473570349),(357,14020088509751603241019),(368,12986944724889504325663),(374,5131994375935408803559223275454609),(384,314473646569853338256736239648),(385,9298023808193998979227),(391,314466089639706037113791438870),(398,1148524020670759074),(404,77380661434346622715986068),(409,702630269400391773),(410,1720444884026613847),(420,9408924951217557463185),(423,80273342496835),(424,125906229469331),(428,887298196832829572),(429,9408965504507206557855),(430,950348591616016516),(431,124804368744580),(435,1459221259950268420),(437,124809335308436),(439,125358017388676),(442,108203214796074095909396553),(446,108211478959937666016796679),(448,15436726471),(449,13826056326),(456,99135754459968184181366789),(459,9335043396581295693972),(460,15053020595190753755202),(462,923326993851793540),(464,314470321470415540720478142508),(465,932334193106534532),(467,1751936540138848260),(468,986377388634980484),(469,1842008532686258180),(470,119860593524899),(477,1787965337157812228),(481,15302434957),(484,1148557008569901229),(491,15237582624165011775561),(493,314470925970277392874654548041),(505,119),(517,1071984270166769830),(518,1612349146651205673),(534,1540282755446259734),(537,108313439240333),(538,1823994134176776196),(541,126941712488478997090025498),(542,5192928284427944690288474153304222),(543,1819512527466643500),(545,1157563659545469103),(547,9445881516149314142367),(548,66497561474192870334038068),(549,9408830389920510238877),(565,14093884494344469831742),(573,1842030525603495980),(589,633902378470253129172015087778),(591,9482775003198496850098),(596,107598714970261185723138084),(602,1085497268072390820),(609,314473646385417427664969064521),(610,1085494515534733448),(611,9408969986663605567636),(612,886400735498763035596462563366),(613,1783483730447679532),(617,14093884498193632993367),(619,140754468380829),(625,1751958533056086060),(632,125351909728297),(639,7121289985950399873183),(650,125358017388685),(651,262474118076930293647676858374),(652,8052963399303364416785811996065796),(653,69520835434079556927029383),(654,262470492037476332793191841836),(664,77078356160951919358419106),(666,1085493419445690537),(667,1153061709319905485),(671,8449626711987856973988),(672,5132043907440586469611377580548244),(673,38387453493361538668937248),(674,1135037413527748780),(676,13826056335),(683,14093884498192559169598),(684,13503584177088541343790),(685,13503584176538181550126),(695,131957436235919),(696,1144046262788145329),(703,9445818464107209556049),(716,4612231011163079073852),(717,1540282755446104086),(722,14020097521897922011165),(723,126035018231867610875183154),(731,12876304794493026664514),(737,125356406153333),(741,131956697145449),(753,1652857348336697348),(754,12618036868861838041110),(767,309519165702428384634585186336),(779,9482765972356721836180),(781,119860593524832),(788,2576168112700718207387145928687654),(790,1720444884026638398),(791,17614096576439607659686152916426702852),(792,648584323548848157),(794,99135754568063921825587268),(798,1153061708313116862),(799,1035914782559625239),(808,1040433780048076967),(809,67102393472023290916814995),(810,126033025614159698469126149),(811,71939646596761015184359593),(812,933445177517486532621052477519),(813,119687567288493311217205314),(814,14093884482799195054142),(815,7748447747163028619411),(816,990907379897245829),(817,13826056329),(818,15385147574505182036028),(819,12655038458795557503070),(820,3547445),(821,314473343563590139808772784150),(824,3350797),(825,633901773564567400001813487778),(826,3547409),(827,14352044320389790793794),(829,3252501),(830,3350805),(832,3350811),(833,2892061),(834,3547421),(835,3547423),(836,262460819671553603842240454660),(837,3350821),(838,6936696433977169444957),(840,14499618272979467206722),(841,1148550411634647206),(842,9076870068535266394247),(843,14942340130748496445506),(844,2535581007852476998544656895000622),(845,87971467542664),(847,3350833),(849,14020592917858611003484),(850,29319661219447290621902879),(851,12148162724),(852,3547447),(853,2251617368972795316747496375877660),(854,99135754595085519656919108),(855,9445881521099197178046),(859,3547457),(860,3252549),(862,9408979020801700700329),(865,4169450589554852831249),(866,3481929),(867,3514697),(868,80273342496875),(869,981897982156013608),(870,14610298737421724516418),(871,14020097521899533074524),(872,80273342496840),(873,864771401797632064),(874,1134987379439861884),(875,75564874335441879278280851),(877,3449175),(879,1148555905367113890),(881,1143994578694602878),(882,1032478869355459468289835941907),(883,1080944183911415920),(888,3514721),(889,9445818464106941120621),(891,80273342496854),(893,3416421),(894,3449189),(895,3481957),(898,3383655),(900,3449191),(901,3481959),(903,2941239),(904,140204712665245),(906,1062975421308764293),(907,1035908187637710950),(912,12618104422856248672275),(913,3481969),(914,12617949362),(916,124826092412252981700476978),(917,9408979015304142626978),(918,810728206269186100),(921,10604437637),(922,1482915),(926,13503584176538181550129),(927,36574286151890077655572502),(929,13023964333070359429180),(930,8412530547011919970441),(934,1044961022799282325),(935,119860593524856),(940,7221082575991346526734764930252836),(941,13023973340268137734226),(942,14020088513050473963580),(943,2393596711475411674350242536931350),(946,77380144848956864553558185),(947,623994626029937016361509421204),(949,1022574139598789428403421913126),(950,20771479613851007288923743741341335581),(951,14020097521899197530172),(952,21104030009139818081447655068085469228),(955,1616845598848942160),(958,124825649627337670324174870),(959,115457101795695841048797263),(962,631406246227570903356657623197),(963,37783396506509884636545092),(965,314474552969101674194794111049),(967,12987079838376689066064),(968,106390158108042179981795401),(971,2353026940507877404997256078737476),(973,15436013655),(975,107599010140684363347304516),(978,9335097462316812542088),(979,711649014467035166),(981,2292182188181463838263381710028846),(982,14647106653327127003140),(983,119688342123810798424244268),(984,2454463750953809599533817541165073),(985,14647106643978392584196),(988,792726454290939941),(990,1031430430090764457),(991,14130714927699797540944),(992,15237479035876493942854),(994,115465033918161135642271766),(996,1035926876180766772),(997,869296994543542434),(998,77380661380308374654361709),(999,111225344837124888237309997),(1001,108202919607636520111628361),(1002,12987016787982040137801),(1003,62644331797942882655582522572473442374),(1004,15089828501747421822980),(1005,1026940575633997924),(1006,1139514621720789020),(1007,299617157098853710880593018912),(1009,12618036865013211799574),(1010,8855464075059792781364),(1011,1026907584580100126),(1012,13134590742770001485897),(1014,309521583664748079433830891549),(1016,139648580722783),(1017,7121258459652959666300),(1018,9076843046387410583591),(1022,8412706195644597207197),(1023,111225344855152482161500205),(1024,1080956277666685000),(1027,58337681405932862709162129),(1028,126036604683378749644513372),(1029,111225344855152482161532945),(1030,1148550411634647238),(1037,76473007717346079250292900),(1044,8117134914162153488436),(1050,138553766912117),(1057,633902377252547285096134901824),(1062,9408911461862038323398),(1063,1026919679208005684),(1064,9408924972660920205478),(1065,5172633493307947841262007134445718),(1066,12618104419007622332435),(1067,9445881489758954578080),(1068,1085497268072390852),(1069,869299742987010207),(1070,9445602257235269116061),(1071,42540468506036745180498728690660999330),(1072,99516138307731),(1073,107598678099293235598630948),(1074,564567155771003225575670390932),(1075,633901471333153050184327233708),(1076,126035128867289459990429732),(1078,80273342496888),(1079,851279847053607069),(1080,99136086640987943144554504),(1081,1080990362527146057),(1082,257520848017045989605989679112),(1083,76171182117838041390874820),(1084,869298644079460514),(1085,869298643609600157),(1087,77380144655277888233537695),(1090,105015844151461),(1091,1139516821281816738),(1092,1139514621721690274),(1093,5192928280498603478425379494158486),(1094,77378373754332164943773841),(1095,77380661164111952100982929),(1097,633901773896662832675353378978),(1098,1026940575633998021),(1099,815249400767201437),(1100,9445602259984048185489),(1101,9408924972108614082722),(1104,981897982156111924),(1105,30076785510776646253013871270965321820),(1106,633902376256369086659301900318),(1107,2535605765745018684318307206922268),(1110,1080994217999302821),(1111,9445881489758484709533),(1113,12148039828),(1114,32071438917219038555359323304420868228),(1116,77078355922227602391466014),(1117,9445872482559229968543),(1119,9408978994411810865312),(1121,4706086062922787807425692590923912),(1122,631425893485965107655808901268),(1123,9445881516150320652447),(1124,1157565308946219072),(1125,631425893485965129097560735903),(1131,1157494381789184064),(1132,12618036868861838114889),(1133,99517413433477),(1134,9445872497404247711892),(1135,14093884498194169839678),(1136,1720444885033271327),(1137,1720444882952806462),(1138,106115020243101),(1139,3383639),(1140,2810185),(1141,1720444885033295903),(1142,3416445),(1143,3121505),(1144,309521886338974382107604516944),(1145,309521886338974382107604516896),(1146,1071984270166614182),(1147,1153061709319864540),(1148,3383679),(1149,314474553190431071833931915324),(1150,314474553190408551085338230815),(1151,1153061706366836926),(1152,1148522919883980959),(1153,108203214782563847118823494),(1154,1724945185656176744),(1155,1148557007965921468),(1156,5172623588276476207135381280620706),(1157,2271904730338006202848682145497134),(1158,9408708759741464232078),(1159,1148557009375428796),(1160,1148557007965921461),(1161,3579082729299630088221),(1162,3137889),(1163,72845344589573134576918664),(1164,314473344153958015459305963568),(1165,1157494381789249600),(1166,2941271),(1167,314470925711973432398193434694),(1168,292183169190877664491053039648),(1169,240188780329896536974230421536),(1170,66497856775238581576958099),(1171,53199193144132843315757192),(1172,14093884496544902397975),(1173,1153061709319864508),(1174,77380661434359819338760350),(1175,1720444884831944769),(1176,1080983771162443888),(1177,7010478906672380297358),(1178,11990861078954968186946),(1179,9999646748),(1180,9408843892471847182400),(1181,7305698876043176362119),(1182,127245530462460982172885090),(1183,36557684859612731954942076035150356628),(1184,54407528654424115141181492),(1185,292183169190877666690411528214),(1186,10000203828),(1187,5172586444332014540822760685584543),(1188,761196308627357831),(1189,77078356138432821710004386),(1190,9445602257236141539471),(1191,12617949331),(1192,37783285731457754636484630),(1193,77378373745318368619266207),(1194,1153061705292841119),(1195,792729753027379335),(1196,596741507091464576815783280772),(1197,17046626391),(1198,9445881522749001416894),(1199,314474552489441286233616810015),(1200,761188610569437256),(1201,111225344864159680946511889),(1202,127554691555464),(1203,3449209),(1204,12986944728737324982289),(1205,8560329678483520290951),(1206,12986944727637813633041),(1207,945889557857612051978509598742),(1208,77380144857964061660651685),(1209,1153060605781213341),(1210,1585381974309847072),(1211,716154814057291912),(1212,106389051217826614903808017),(1213,2576175541550174941234547688718396),(1214,869298093920936096),(1215,139652943691931),(1216,76774132205442189797539982),(1217,13023910283276955811888),(1218,3449161),(1219,257520848090887012944982867976),(1220,257520848017045989606123896840),(1221,257520848090832965900962103304),(1222,1080994217999442085),(1223,711634718332035101),(1224,9408965512751395758175),(1225,475426707971995715189270085780),(1226,309521886338924839761984585760),(1227,9335097462319832473769),(1228,12618144956902162448454),(1229,87421308928120),(1230,74357830281905344559308966),(1231,4686035998008136040479),(1232,3514711),(1233,309520072655047512638869700640),(1234,309521886338924840862301519904),(1235,7121298999746992791697),(1236,77380144857964063204180102),(1237,12987016787982039916561),(1238,761188610569437304),(1239,77077212197062438848536726),(1240,1148540514217484408),(1241,77077249086046436683112594),(1242,99136086609449551411879944),(1243,66497856896837421320347788),(1244,77380587620358628872519861),(1245,52292277418492987725455495),(1246,99136086640987943144570948),(1247,63145550647122476797166260155119796292),(1248,1139543212245295273),(1249,139100368961693),(1250,7121298999746992775313),(1251,279807093712985204193264795680),(1252,6936791018916199809172),(1253,99517749108884),(1254,14093884498194371297374),(1255,9335097462319832473764),(1256,6641544021898312056884),(1257,109413085282471),(1258,1044961022799282309),(1259,9334903780586948034588),(1260,77078245480477032680243375),(1261,66497856775239681491239059),(1262,29319919505397767626555414),(1263,29319661219450038192955414),(1264,292183169117068167445876023318),(1265,63475173286816934754680979),(1266,9408947493956987871391),(1267,72543150028155974629572744),(1268,87970863448087),(1269,72543150028157623897014408),(1270,8892267485169968095374),(1271,66499000599473590939918484),(1272,114852565098911132782731356),(1273,12986944728738600427593),(1274,279805582297442758076450619465),(1275,87970862522377),(1276,96718234826099057001496593),(1277,1044961022799618212),(1278,8855198343991154212976),(1279,9445818464106941358256),(1280,108203214782563847118676038),(1281,9224480049372071608498),(1282,1148549312122773638),(1283,42374213577184149730500987348122329238),(1284,1153060604975915181),(1285,126455716831366),(1286,72845455265533977341075592),(1287,8117513251720191443078),(1288,31133566520765789206003734),(1289,9445602257236074447005),(1290,8117513254468970586246),(1291,66497856833787026402869393),(1292,127555161366691),(1293,9482765930569507987520),(1294,13872514559911377379401),(1295,86869472370711),(1296,8117288054694178029629),(1297,77380587498735596450627741),(1298,864778549764063296),(1299,99136086640974748669255697),(1300,9408979014204631015586),(1301,815244451958145169),(1302,2535588435190407518496946920063012),(1303,99136086609449551411879953),(1304,869296994543140880),(1305,9445881522749001294014),(1306,871567821409348409803521130527),(1307,12617949347),(1308,15237582629114827489367),(1309,77078356138431722198392994),(1310,4686036011203080978492),(1311,21103786620225480697445307646606786604),(1312,299617157098853709230990049302),(1313,1026918033095172228),(1314,75564874335441879278280861),(1315,4686036011203080994878),(1316,1080989262948409417),(1317,103366240837765),(1318,9445872513900143747260),(1319,77380587377131808972079252),(1320,74357498236005667501695111),(1321,77380661366797577248817318),(1322,124807187701924),(1323,99136086640974748669059080),(1324,124806717800596),(1325,77380661420849018577494191),(1326,13208337187768711561257),(1327,8892375604550803300525),(1328,8560158547195238596744),(1329,9298023808193663434908),(1330,1031423832416747653),(1331,12885884969),(1332,631419546256495266526410383522),(1333,633901773564580931691752169641),(1334,1572905),(1335,66497856797758229383905413),(1336,309521886338924840860489351197),(1337,13208332683068834390054),(1338,9445881516150320775343),(1339,9335137999111840972962),(1340,74357719574383563295735879),(1341,1474601),(1342,9408699760789754757279),(1343,131949516365865),(1346,1130533264211607716),(1348,815249949449183366),(1349,14093884498192089202719),(1350,125355601207437),(1351,135802303979668),(1353,9445881522746316783736),(1354,981897982156210240),(1359,14020097521898996146236),(1360,14020088509750529450013),(1361,14093884494344268161071),(1362,1148557009039663292),(1363,13134604256868827963428),(1364,1139542110049312935),(1366,12987016787982039638033),(1369,99135754568059523376398344),(1370,279805884528888644087987830792),(1371,107599010100150317097787465),(1373,14610325770565971460142),(1376,72845418376549429549342860),(1377,15053047628335000698926),(1378,1148557009375109293),(1379,119860593524822),(1380,257520848090832965900827885576),(1381,9408947493957323702462),(1383,1139532216391024760),(1386,12101951378659562012680),(1387,314474553190431072933779046432),(1390,111225787599528250737033264),(1391,77078245480477032680317118),(1392,131955422757063),(1393,138000857333908),(1396,99515802632220),(1397,869294244891959444),(1401,77682892857727284460273842),(1402,633902378359595187678180262094),(1403,14093884498194169970782),(1404,66498484090639526938181777),(1405,72845455265533977341075596),(1408,130307430326404),(1409,14462814868921438027822),(1410,7674638256168252850309),(1411,14966907014),(1412,633902377916805766566206816407),(1413,981886983952621719),(1415,1031427680908943508),(1416,9445881521099398504670),(1417,12618577314011262107718),(1418,9445872513900143747292),(1419,9445818463007429746864),(1423,12618126954048994861078),(1424,13023932792477858807830),(1425,292183169190877664491052728342),(1427,299617157098894243277373513760),(1430,15237582629113283928146),(1431,111225344855152483302244369),(1433,279807093712985204192258031633),(1434,279807698175895011507852148768),(1437,1139548160517439645),(1439,2924853),(1440,304568916554973918433837842454),(1441,20771581045703950444968154482511970326),(1442,1148550409084076191),(1444,120960977502356),(1445,9445872482560035274912),(1446,761195758267564177),(1447,8855193826645483528232),(1448,1720444885033271361),(1449,9335137996365948010660),(1450,14093884498192760496193),(1454,116010624778388),(1455,12986944727638752878621),(1462,12987016787982039621649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2723896,get4 s2723896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2723896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c23bfc5d50efd 0x21bc3c24a818b82 0x27c62e289f08f0b 0x2ab2513c4fd144d) (w 0x28dc4e44a8388ea 0xc3e0b5830e9393 0x1daa0abc5d702ad 0x177c1be476b8bb6)) (q (w 0x63e1ab818e86fb 0x56a1abc5af1211 0x5f44a9400d801a 0x24260b98b3282b7) (w 0x1eaa34cc50f0d31 0x8ac04d47ab8a1e 0x1d7e2ed875e8137 0x130a4a9c5d11481))) (q (q (w 0x22cc4c944c389ce 0x150617f85409167 0x24fa1edc4e707b5 0x5e445a493f82f2) (w 0x21e0b28086916b 0x8520b2c5c11145 0x2a9c142421582ea 0xa3c2318396850b)) (q (w 0x1f4a17fc2ff01ca 0x5dc4dd439789c2 0x63e289818e8fa7 0x321abc19506ad) (w 0x13b40b2400d874a 0x188c2fc8a7682cb 0x4d449945138c3e 0x11fc19389d8826b)))) (q (q (q (w 0x24ce23f88a09147 0x8e611f823908f5 0x200211fc8891391 0x2092400ca7f169e) (w 0x195a4c9c82309be 0x7a42af84c50cc6 0x26ee07989d0898b 0x21f644084e510f9)) (q (w 0x2b52440c41713c5 0x117c36549c986e2 0x260c24949d188b6 0x276639589069307) (w 0x24c0b083df0159 0x14ec1b484bc93c7 0xd1c102834c9483 0x29de22d8ace840b))) (q (q (w 0x15da53fc22503dd 0x6a44ea43f987f2 0xb5421f4a87893a 0x17c421d42c98592) (w 0xfe216ac4770822 0xcd619a83990a46 0xfe616682d9087d 0x146420887e90d99)) (q (w 0x11bc1eb85f1885e 0x34c4ed4a9191ce 0xf9c008838281a7 0x19441b484d509a2) (w 0x16cc2fc85f70846 0xf9e281849d0b52 0xeb4008801306b1 0x108a4edc36d06d2))))) (q (q (q (q (w 0x2c44a801306ba 0x18ba44ac3ad0022 0x18be1ca839306c6 0x1f1428c83d51575) (w 0xd9a54bc5d7085a 0x1ba44ba4a998d76 0x10bc10f88e292eb 0x2a5e2eb8a970f8a)) (q (w 0x2a5a4b7c5d712dd 0x10ba54bc8e711f2 0xe7c2414a9b88e2 0xac0534a9d8736) (w 0x10ba015c36f0062 0x11de23b80a78822 0x14a390c4130e41 0x2a9e1bf84d907da))) (q (q (w 0x2b0a4d6c0691359 0x1cac24d4aab88f6 0x2a9451d83448937 0x241c4a5863c9477) (w 0x14dc36589d108fa 0x1232365c323088e 0x15fe22686190afe 0x116c30c80bd0905)) (q (w 0x2c1c26c40bd8c7a 0x2c440078193032e 0x17842fa849b0aba 0x65e0db876a8327) (w 0x120e20785a30eb1 0x278c0ac897f02c1 0xd942f146198122 0x20c149814e8bc7)))) (q (q (q (w 0x6d437082350d0e 0x3b41bb8a11085a 0x2f4224881d0107 0x7bc23881670ac6) (w 0x1e04412831d04ba 0xbdc17387c30f42 0x64c388860105e6 0x1fcc15387f88893)) (q (w 0xb1408c80070362 0x94412e892d0b5e 0x180451d831d04c6 0x2a9429c85f5149a) (w 0x79c3f987c2800f 0x107c30080070322 0x1c44224890708b6 0x241538814800f))) (q (q (w 0x20c41b41199062 0xa9c3fd824d0ac6 0x20e3e388890f46 0x147c2ac85e30949) (w 0x53447b83d90206 0x1be4343857f029e 0x1f040dd86e10dd2 0xddc508842d0ebe)) (q (w 0x1264076816708e2 0x9340418307106e 0x170426f82a70ff6 0x1e0c0b384711066) (w 0x158c10987a309ae 0x21143e388171112 0x93415387fa8107 0x20da05ec563017a)))))) (q (q (q (q (q (w 0x15fc37488e70bca 0x20c42180bd044a 0x1e0c0b384710c02 0x158c3d180ed09ae) (w 0x21143e388171112 0x195c1f284c48107 0x2c4415387fb0a0a 0x22242b18083107e)) (q (w 0x211456287c705d6 0x1f02041c8170bea 0x129c37c883706ee 0x1264070828f0332) (w 0x1704495851f09be 0x205c2fa8a4d107a 0x162c2dc81cc817b 0x1fec282884d0816))) (q (q (w 0x2c441f283df054e 0x2a542b080bd107e 0x17d4041890f08b6 0x205c23888450a6e) (w 0x11f446340838f46 0xb9c3e188a103de 0xc8c22382f305ee 0x1af415386ca817b)) (q (w 0x241c22d88a1075a 0xc8c29b8447017a 0xbcc25089b8817b 0x1ef4153880e8207) (w 0x40c45483c903de 0x11fc519863d0ada 0x244422d845f1262 0xc8c05e882b0fd6)))) (q (q (q (w 0x2a541928446817b 0xa8c40841039126 0x18ba0f3c847039b 0x26140a68721020e) (w 0x1bb400b868711ce 0x13dc0d886f50dd2 0x16c4558539091a 0x293430e83cd07fa)) (q (w 0x220c18c80ed0eea 0x61c2da844d14ee 0x293c14488dd051e 0x1fbc460886b01c2) (w 0x135c3ca816708e2 0x41e3db881105e6 0x8960f181e50655 0x1872175c17d1695))) (q (q (w 0xc9614785b5115a 0x231a1e4c1b714e5 0x165424143d988fe 0x11261508820883f) (w 0x2362241c8870a25 0xa8440b44a78822 0x108c28a814089af 0x145615388048a27)) (q (w 0x15ac0e2837f09b1 0x1566439887c8a73 0x6fc030808d00a5 0x108a2b0c1ef0752) (w 0x140c534457f8b5a 0xeb61d6835c8bc7 0x221a30ec2f310bd 0x2f4003465784a2))))) (q (q (q (q (w 0x111c1ec8a7c800f 0xf6614c88e2817b 0x232a223c2a701f5 0x24443e380831272) (w 0x1af629b827b0ae6 0x40a003c573000d 0x20c22d8939118e 0x14dc2fa85730d7a)) (q (w 0x40e13d80070f8e 0x1af6055820d0049 0x10aa365c25303dd 0x275a1a9c35306aa) (w 0xfec41b43558fba 0x130c2cf83da8eb3 0x130e51b87c287b7 0x1c923dec0e10845))) (q (q (w 0x108a192c0e1064a 0x51c59d85b30786 0x36c0c183c38316 0x11623e0c2f908c6) (w 0x17c07f44598b6e 0x1641b288708b6f 0x62e0c58b3a80b3 0x1e3641e87c10f19)) (q (w 0x1f620c5c4630315 0x240a3ecc3530e42 0x1b8a3eec54b06f6 0xac02f8423082e) (w 0x24403b8073015a 0x36c176825315f6 0x1fdc3dd877908c6 0x100c44a402b8f32)))) (q (q (q (w 0x5cc3bc802b080a 0x118c170849302c6 0x144a129c79901b6 0x58c1cf84150222) (w 0xb8424982530f76 0x4463cc80db08c6 0x2362129c4130861 0x157c24142ed91c6)) (q (w 0xf6439f45138b16 0x23e4473876b11b2 0xfbc226851287b3 0x144e3248493091e) (w 0x46632480070231 0x1de63cc81670f75 0x212a3ddc0df0e59 0xfbc01540838106))) (q (q (w 0x212c0b881730222 0x2894515402b82c6 0x4463d188170ec6 0x5bc3288505028a) (w 0x1e0c0f181e9107e 0x38417f823f07b2 0x1f1c41e88170b82 0xdcc2f84145888e)) (q (w 0x1d922f8c0e907b3 0x70444347658c92 0x15023f9c8c303ba 0x15063c9882b08c6) (w 0x3d60e180b901e9 0x141c2998765106d 0x2408c882a8fef 0x23e40ab88d70106))))))) (q (q (q (q (q (q (w 0x10bc2ca85e70e5e 0x1744300814901da 0x20e15282a1088e 0x1f0c41586491175) (w 0x27b208cc0090f42 0x38411f817b0122 0x1e8c3e388450ec6 0x20f23fdc119102e)) (q (w 0x170c2e088058012 0xfbc1fe87fa901f 0x239c37880830926 0x179c593872f0e72) (w 0x174415082a5101e 0x235c0814815888e 0x4640a288170056 0x205430085730106))) (q (q (w 0x1bc439788e70542 0xa9440785e70e72 0x20a2015c5d1088e 0xdcc2458459089a) (w 0x10b41fd87e90822 0x20c0ab878d085e 0x2dc300816701da 0x1cc437d82a1102a)) (q (w 0x1bc439788f911ce 0xa9440785e70e72 0x40e01585d1088e 0x3c41d580170e59) (w 0x1f5c4a48b4d06f2 0xefc5704145816e 0x70c05680a500a6 0x33c396808b01e6)))) (q (q (q (w 0x20941cc814501be 0x98441883db07ae 0x20ac3b088b900d6 0x2dc40b87a1104e) (w 0x5c2f841458e5e 0x1d8c08887d7169a 0x20f442087a3108a 0x11440a2800901c2)) (q (w 0x58c05b816f08aa 0x1cbc47387310df6 0x1ce4378848b089a 0x243e087808223) (w 0x205c17f8782828b 0xfec3fd4145828a 0x5140b7811107de 0x239c390802b0206))) (q (q (w 0xa9440785e70e5e 0x205422385d10542 0x239c4ba87648057 0x14cc4e08083102e) (w 0xa8422385730a0e 0x2c842494083854a 0x174459383fb0b2a 0x2114004882a8207)) (q (w 0x111c07680830206 0x20e15282a10056 0x15cc4e08119102d 0x16543ad84928223) (w 0x2c9c1fd88310b22 0x174400481191172 0x212a0a2c2a1088e 0x1dac596883f0bc6))))) (q (q (q (q (w 0x165424982970dd2 0x29640f181e90b22 0x8fc59383fb0206 0x205c42281a701c2) (w 0x20c08881450f8e 0x111c2e882a1054a 0x23e417640838056 0xe944f3410391ce)) (q (w 0xaf4396811f008e 0x192407f83430172 0x50c06b806b04c2 0x1e043b084631446) (w 0xd5458784c3102e 0x5240b38169126e 0x464422414582c6 0x1ac13087f2852f))) (q (q (w 0x22d43c042ed8a06 0x1d840b7893706aa 0x140c543899705da 0x20c41ed8825093a) (w 0x1e8440b87c31172 0x4460a28111052e 0x1b4c1b6881b0cc1 0xa2c52c89490b76)) (q (w 0x3841a88b0f0f46 0x5140888009034e 0x58c22382a1054a 0x2072015c02b0106) (w 0x111c041c8370012 0xae15282a10056 0x1eca088c0e912a5 0x22e4418414581d6)))) (q (q (q (w 0x15fc32043558012 0xe342a3844d06c2 0xfec1bb8397092a 0xd6c1938297107e) (w 0x38411f85f5118a 0x205c41e884b0f46 0x1bc415083550f8e 0x1cbc39c87050d8e)) (q (w 0x111c2e8880f0bce 0xac238846f08ce 0x14441cb88b0852f 0x1a4410e8b0288b3) (w 0x130e22c839714e6 0xd9a14bc2a5052d 0x15fe1c9838d0036 0xd641c08a251275))) (q (q (w 0x185c1ad88a306da 0xa2c194823f0b5e 0x69c07083510bea 0x205c3e3884b0f46) (w 0xca61508355054a 0x11bc2338447052e 0x1e8a14bc02b08e2 0x94a2f1c79d117e)) (q (w 0xd8c32d83bb028a 0xddc1be838d06ca 0x1b1c397870511ce 0x191445d42538e72) (w 0x1dea2f8c83f0fc2 0x178c3d0817105fe 0xd6c2f845e382c6 0x179c0708253047e)))))) (q (q (q (q (q (w 0x20f440b87c71082 0x119c05b85d1101e 0x11bc1aa85f5090e 0x11c414b82a10bc6) (w 0x8fe15284470056 0x19bc001841310a9 0xe341c9801b00ba 0xe05b837706fa)) (q (w 0x119c2238329047d 0x8fe015847108de 0x212c17f81710f31 0x8fc15083551062) (w 0xac238846f088e 0xa84041402b852e 0xac129c447047f 0x15b411a402b854a))) (q (q (w 0xca62e085e6852f 0xd5600c801b0959 0x1e31282a1000d 0x1c1bec2a11055) (w 0x178e01584e51192 0x1fda2f8c2a11061 0xa84335899307de 0x12fc223831901da)) (q (w 0x22ec3d4802b09d2 0x192401584e9088e 0x17c401584e90fa2 0x13941be45e38bc6) (w 0x13942f1883689cb 0x1a272c02b09d2 0xa843f240078c8a 0x22ec2ac872b087a)))) (q (q (q (w 0x1c322802b088e 0x10f427c87d0887b 0x1e003802b06fa 0x46221ec2a11049) (w 0x17c422381570542 0x144c37488e711f2 0x286445d87f1087a 0x136c2b982630c92)) (q (w 0x1c1be84470056 0x13e4129400789ca 0x20da003c0070056 0x1c26b411989f2) (w 0xef41dc84b6800f 0x1e152800684a7 0xa941bec9c11009 0xef601584df088e))) (q (q (w 0x20a272c009107d 0x111c041c37d09e6 0xdf6003827b0056 0x144e47388f912dd) (w 0x21121bec2a506f9 0xac00481198232 0x1e1be8007088e 0xdf61a889fd0f49)) (q (w 0x13e41a889610f49 0x1a1bec4db06fa 0x137c41e4007854a 0x13a411f45e3907e) (w 0x8fe21e802b088e 0x111c11f83bd09c9 0x20f42798836847f 0x20e13d8082877b))))) (q (q (q (q (w 0x98c3248a6b0699 0x20c0b184db09ae 0x8fc223802b000e 0x15640154083854a) (w 0x20c2e5423f8106 0xbb43da443d8056 0x1ea226bc7eb0ee6 0x13e43e8876905da)) (q (w 0xbb60b3816f09ae 0x135e3c484f90f25 0x3fc46180f503b9 0x1f4035826112ca) (w 0x51c0a18b3b0a76 0x118c06d82f907ce 0x265c08c82ed09ae 0x8fc21e849d150e))) (q (q (w 0x58c01584db088e 0x207207ac083000e 0x36c154854109f2 0x172c543837d09ae) (w 0x15640b8816309b6 0xac041800701ea 0x13a440e4007888e 0x1c28a402b904a)) (q (w 0x3d620a844a8107 0x1c41d80090891 0x16e40e340078106 0x9844d340838b5e) (w 0x8fe1ec842c8233 0x1c52003c2a5000d 0x192442342ed835e 0xf661ed884486fb)))) (q (q (q (w 0x22dc4668a1b07b5 0xdf4300891b1106 0x20fc1ec883687cf 0x29ec07d43d988de) (w 0xf6e23783da887b 0x2352224c4e30d39 0x1fbc175861d020e 0x1c0f34107800e)) (q (w 0x227c0838a6683cf 0x1c21e88110bb6 0xc9422f803285d7 0x2044536803385e6) (w 0xbae21e82eb000e 0x1c17581cd07cd 0x20420e6c007116e 0x41a175c00714f6))) (q (q (w 0xbac0f3819312b6 0xcc53d4107839a 0x1c44f81071022 0xce003881114da) (w 0x204430082a31235 0x24a45484107800e 0x1ba42cf86fb11f2 0xdc43c8891f0dd6)) (q (w 0x5c5078083089a 0x16ec23785d7000a 0x1641d583348107 0x261439185470e42) (w 0x1bbc26788e711f2 0xf341bf86e90dda 0x18842268a770f22 0x21b40d880390416)))))))) (q (q (q (q (q (q (q (w 0x22ac27b88c110d6 0x11bc2eb80071022 0x16d42dc82770106 0x25143928a8f051e) (w 0x1c45588c110d6 0x189432682f304f6 0x1c44f88cd020e 0x20440e6850d14f6)) (q (w 0xe601980071106 0xcc01c864914d9 0x1952019c0071022 0xd94062806f00ae) (w 0xc4c3154039833a 0x39c53240598be6 0x3161db80708107 0x17fa083c1730925))) (q (q (w 0x6e4314419388ae 0x133a0dcc5d9062e 0x29120e6c4d113a6 0x18420f3c5a90b5e) (w 0x1c41c42eb8de6 0x183c2c88612864b 0x3d622e80f4866b 0x21321dbc4e70d59)) (q (w 0xee42038ae107c2 0x18842fa864c8773 0x179c44143e18c46 0x10f617b885a87cf) (w 0xb9e2fc82e70dad 0x7960f281e904d1 0x14640680510d25 0x9a60d78a5913a9)))) (q (q (q (w 0xe6208ac1150609 0x229c304444b889e 0x24dc14444d7866a 0x138e13d82c705ae) (w 0x1a62272c06d01fd 0x2a8430684f78bda 0x17bc27b451588ae 0x14ee55b851c89ef)) (q (w 0x207a100c2010689 0xfec4ee4541800e 0x1a9c3e145a986ee 0xa6614c873e8b97) (w 0x12fc2f585ed0985 0x17e615087ee8be7 0x172a2ffc7350f85 0x6560c881950bf2))) (q (q (w 0x91a2e5c9051399 0x1a7c12344498892 0x17e6150872c848f 0x17e2307c2ab0e59) (w 0x182a308c86d0e6a 0x185e28f82111442 0xd3230ec5270c11 0x21b2311c347110a)) (q (w 0xc8c08c4629800e 0x115c57484228233 0x113c30d464d889a 0xfec234848a8cab) (w 0x1bc432a861b0cc3 0x1c36a8a1d0e72 0xe741d18ac70ba2 0x1b4443681950752))))) (q (q (q (q (w 0x7bc0d6860e8cab 0x16f434c85fd0426 0x140c2f0826f0562 0x10940c787170e52) (w 0x12f435c857f06ee 0x1b8c236865b10ee 0x122c3ed851f0a4e 0x2a0430686090f22)) (q (w 0xd3c364835f0ae6 0x13e42df835d06b2 0x1b1c39888ed0e5e 0x1b5450e87390de2) (w 0xe8c56385d1000e 0x21b40ca83a9073a 0xac636883fb0caa 0x115c00a80db0845))) (q (q (w 0xd741ac82b1089a 0xe8c56380070daa 0x21b40ca83a9073a 0xea41ce83a30c36) (w 0x140c38b4015832a 0x1ae42bf83770556 0x149c3ed865b10ee 0xd7c2b983350a42)) (q (w 0x13e41ac834f0d92 0x122c363873111da 0x287439c86f107f6 0x21b42e880070daa) (w 0xea41ce83a3158e 0xd0a155c6d1032a 0x15f454a82370646 0xaac163860305a6)))) (q (q (q (w 0x122c0b184710f4e 0x1bc427c83fb092a 0x287439b87230e72 0x17ac37186d10ba2) (w 0x21b400386d5002a 0xea41ce83a3158e 0xe741d1861b032a 0x135a155c1950752)) (q (w 0x15f40fb8219065e 0x1e120fbc6030aee 0x1f6c10984bd035a 0xcd428f852109ee) (w 0x11b423887a703ee 0xfec24a848b0242 0x384211861b08ca 0x1b241af82ab0e5a))) (q (q (w 0x16fc1ae8359069e 0x1bc439888ed09f2 0x287439b87230e72 0x17ac37186d10ba2) (w 0x21b400386d5002a 0xea41ce83a3158e 0x1ef42fc4015832a 0xd744368015089a)) (q (w 0x10c200ac19506b2 0x23320fbc5970b3e 0xc8418242ab89fa 0x179a158c2b503c6) (w 0x1844b542b589ea 0xfdc229849480c3 0x2bc1f180a4865f 0x11c42d4434f830a)))))) (q (q (q (q (q (w 0x11b41f889dc86bf 0xf8e2d0875c8747 0x71a212c2a511a9 0x110408f44d794a2) (w 0xb7c2948334823f 0x16fc22b87b08a53 0x50418181468bf3 0x235400485f08607)) (q (w 0x123a212c4251096 0x111a2f8c45702ce 0x17e2212c8d5084a 0x97432545f982de) (w 0x1d241f182808c07 0x218c38186ff0cd2 0x83a1f1c5210b8e 0xe94232460f85e6))) (q (q (w 0x48c306461b8736 0x123c20885ed0876 0x10ee22b865b0d9a 0x19561bc80ef0859) (w 0xb1c16b8349102d 0x184c0ff80708693 0x19c40858349025e 0xe643d088310d02)) (q (w 0x11a4238846f090e 0x17e43b083bb0caa 0x1cbc473873b0d0a 0xfec41584571542) (w 0x1ce437883f10876 0x179c4b3873111da 0x209c2a0882f0ba2 0x42c09840719032)))) (q (q (q (w 0xe6400f801d0d02 0x761b286350956 0x17cc3238b111049 0x5c4233846d102e) (w 0x15cc40c84950916 0x1c200fc5e908ae 0x764138819003a 0x1c609980b3025d)) (q (w 0x31403884870e41 0x2d7c00e40018002 0xfc41cc86710002 0x14b4290882b003e) (w 0x184c2ce85ed0a56 0x1b1c3788aa10c1a 0x1bec47688e70e0a 0x1cc439787390d0a))) (q (q (w 0x17e441885e70e76 0x20642e8884f147a 0x115c41185c5104e 0x762378ad68003) (w 0x6ca00fc6f10e01 0x1d0c245407184aa 0x60c42b8a128167 0x42e20288a0818b)) (q (w 0x4be12888870ce5 0x24da098c93701fd 0xa9440b41338242 0x207427c882a8693) (w 0x203402883828877 0x8ec120853a80a3 0x15f42ce85ed0bde 0x23b437d85211502))))) (q (q (q (q (w 0x8ee39b87230e62 0x20b2120c47512bd 0x10044bc4487854a 0x14ee2a0882e8a57) (w 0x1af2097c649025d 0x17be127817f0122 0x22822f9c5b90181 0x190c29b46138126)) (q (w 0x182435589cc8a6f 0x1cbc15788ed11f2 0x179c5238a3d0e62 0x246231ac5cd0bd6) (w 0x20ac3b084750802 0x98c13087a1060e 0x56c1a38831046e 0x1f0c43d88af1426))) (q (q (w 0x834040466b905a 0x1b1c1f780028cdf 0x98405688e70e0a 0x179c3b0872f0e72) (w 0xac41785bf0bf2 0x72c40e881f0a82 0x174c0e188250092 0x1260318821105a)) (q (w 0x18c3c081830261 0x17e429d4671809a 0x174c416881d0056 0x1240c38761105a) (w 0x12641081c30ce2 0x1e844178475148d 0x21744b984db060e 0x7a41248a610696)))) (q (q (q (w 0x1f0c457866b1062 0x60c0248063105a 0x23414b89e68cd7 0x25a4238881e811b) (w 0xc84378808d0ec2 0x180450e864b0e72 0x14ec415881d105a 0x20b441285cf0f02)) (q (w 0x25409a84fe811b 0x1e844dd8949063e 0x78c1248959011a 0x12403180050f86) (w 0x1e04412866b0306 0x60c49b8948811b 0xd7c40f41358f02 0x5a449b80ff01d2))) (q (q (w 0x20ac3b081350f42 0x18c1a1826304c2 0x23443d88250306 0x4d640e87810f86) (w 0xc7415f8b3b0c95 0x141c25881a303de 0x4d419c81dd03ae 0x2094335804900c6)) (q (w 0x1e043e1808d10f6 0x77403881da826b 0x24dc4a487a080e3 0x20c41838a4708ea) (w 0x19243238343105e 0x4d4038850904c6 0x12403180050056 0x2094335882d0306))))))) (q (q (q (q (q (q (w 0x1e043e1808d10f6 0x16fc0b481d280e3 0x207c2a085d1105e 0x20b40ee82610ec2) (w 0x18c02481891056 0x1e1c1b2823e811b 0x1cbc2d186fb11ce 0x20bc19489530e62)) (q (w 0x150441185c308e2 0x2341f98503103e 0x20743d080e909f2 0x20ac49b894901fe) (w 0x209c40c80710312 0x60c0248063105a 0x10ea038c8210f02 0x20b426d81dd04c6))) (q (q (w 0x2072046c04900c6 0x15042e8882f0bf2 0x9843b08135903e 0x124031882d03ba) (w 0x17e441741d380e2 0xa5e40f85410ba2 0x98439887b910d1 0x1d84194852108ae)) (q (w 0x150414b85d1105e 0x140c411881d103e 0x20b40c4882b03a6 0x234038804900c6) (w 0xd342c180ae83a7 0x40d982c70412 0x1504417881f0a12 0xfec0014001905a)))) (q (q (q (w 0x75c00085071056 0xa5c3b0826103ba 0x12403180050396 0x1cbc38288e700e2) (w 0x16fc2f387390d8e 0x74c41285cf011a 0x20b440f8541105e 0x20b2000c821103a)) (q (w 0x61c3b0808d026a 0x603880011042 0x1b32024c6490905 0x11bc2a988d90f5a) (w 0x61c13380ae80e3 0x4d62df876e811b 0x93c12d887b136d 0x8262fd8af483a7))) (q (q (w 0x127a136c26d0795 0x46432540bb8176 0xaf453f411982b6 0x2b40c0808082b7) (w 0x13bc4b140a98152 0xafe25f84c2852f 0x1c219cc17114e1 0x10b41b28411007a)) (q (w 0x1c2455b84ab11b2 0x1d443a986fb0db6 0x12642e2846f0baa 0xf6270878b06ee) (w 0x104403883650721 0xe5c2168ab70076 0xf42708a7311b2 0x1d4437d846f06ee))))) (q (q (q (q (w 0x1d4c38489850db6 0x137c441403b8932 0x259c2eb85c507ce 0x116401d403d8ea6) (w 0x1c2405b84bf007a 0x13cc2f3403b8ea6 0xe0c1f28ade807b 0xe4600a86e680e3)) (q (w 0x14fa1e5c5fd01ed 0x276c25b43e7835a 0x2044155888288b3 0x37c43642ab9002) (w 0xabc0fe4483819e 0xe6c1cf848083fb 0x120607985b6855f 0x6bc14482770029))) (q (q (w 0x87c57b4015851e 0x43c0af44ab8aae 0x137e2818a868987 0x1c8229dc18101ad) (w 0x39c134453f8bbe 0x9a618d82e681cf 0x126a02cc5d900b1 0x176c3ee42e78c8a)) (q (w 0xca627683288637 0xf2a15ac5c10569 0x143c0fe43cb8b62 0x126e2888aaa83fb) (w 0x1f62287c1951115 0xdcc1d145b78bbe 0x74e0c281d28747 0x131228cc3530a31)))) (q (q (q (w 0xd4c11f44c583c6 0xe2ed8002847f 0x16c436f822309a1 0x2c1c843538bc2) (w 0x173e0f18a628b87 0x175623a83190a85 0x126a335c5eb13e1 0xe8410f857507a6)) (q (w 0xe8652389cd0916 0xa1a2bac0dd051d 0x16d41e588790402 0x18f431d84cd0ad2) (w 0xece1d9861c8403 0xf2e1e983d11399 0x71a038c07101ed 0x12c11a41c78706))) (q (q (w 0xf4628081c50816 0x204a1e9c2a511a5 0xf4c4248009054e 0x146426543d391a6) (w 0x13360bd84808997 0x16542c7846f085d 0xb1c0cc807e8a33 0x1fe29082890516)) (q (w 0x1bec29681f90269 0x48c31a41f991da 0x113c16a848f147a 0x11bc39c86f112ce) (w 0x122c4c8857a8247 0x1cdc39187390de2 0x20ac1fd881c85ab 0x1cdc391882b0afa)))))) (q (q (q (q (q (w 0x18d61b98ab28c3b 0x64a12fc25f0d95 0x19920c9c17105ae 0x29ec3fc46658b3e) (w 0xfc41b9898a8ce3 0x1b3c0fe860c8ce7 0x8d20fec5eb0b7e 0x2c4c32046818ad2)) (q (w 0x193a2d9c5b3081e 0xfc424945f58bea 0x122c1d886088d0b 0x6a428543b188a6) (w 0x25a2349c4b7097a 0x61c3d0876108ea 0xddc2ad469d82fa 0x1a5c35c87190afe))) (q (q (w 0x1a7e23684690cb6 0x4d2085c4030215 0xec434c80270ffe 0x23b41eb86f10e46) (w 0x1cdc0918313062e 0x291c398872f0e72 0x20ac21d83fb143a 0x20742e98819104e)) (q (w 0xa942f585bf08de 0xa643b54135905a 0x58c22b81308533 0x18d402a84930f1e) (w 0xdcc21680e90d8e 0x4d42b982991216 0x23b41d882a50246 0x17ac39c86f10e62)))) (q (q (q (w 0x291c18b88f909a6 0x239c40e88271032 0x16fc2e985e70e5e 0x207c2378541105e) (w 0x242c1f8882d1042 0x1bc41d884d30532 0x48c18b88ed11f2 0x291c398872f0e72)) (q (w 0x174c40c88270bce 0x17ac2df846f103a 0x20bc09a8573054a 0x208440f882d0a82) (w 0x1b6c14a842c8263 0x161c22786a28533 0x1d4c26985471216 0x11bc18b82990e8e))) (q (q (w 0x161e2b985eb0b7e 0x33c07f86f10d39 0x1ac216872d01d2 0x1d4c3aa86db00c2) (w 0xe243b085870aae 0xfbc1fe83f707e2 0x98c2378819104e 0x136c1528817026a)) (q (w 0x20bc42784df09d2 0x2074410881f0a82 0x20b4098802b0ce2 0xe3c4fb842c80c3) (w 0xa4421385a68713 0x16bc08981ee8523 0x62426a821301f2 0x166c14d81b5037a))))) (q (q (q (q (w 0x63c34b868f0522 0xe241b8837306f2 0x105c211878106c2 0x11342278457019e) (w 0x41d8878f0e5a 0x1b6c4c286f10d3a 0x1d4c3aa86a911da 0x1f0c2ab87570ea2)) (q (w 0x72c2e98819104e 0x205c2f585bf08de 0x13a427984db054a 0xac24e853509be) (w 0x2074098884f0ce2 0x20b42a0882f026a 0x44e0308821103e 0x19e41d580c90045))) (q (q (w 0xe6422b81fb03fe 0x183430580270cee 0x23e447686f10762 0x206441387510eaa) (w 0x8e2f5882d0b7e 0x126c229852f11e1 0x209c01184d31216 0x20b42df846f1032)) (q (w 0x8e18b83130bd6 0x113c208875b0915 0xb1c39680b10046 0x11bc3e184ff0002) (w 0x205c13185730bd6 0x14d426f84e9054a 0x213c338802b093a 0x20b42a0882f026a)))) (q (q (q (w 0xc643d080611042 0x207c1bc83730226 0x2074098838b070a 0x13fc262887a8047) (w 0x242c3c083cd04c6 0xec4269844f08ae 0x1d1c37687530f1e 0xc5c3d080230532)) (q (w 0x14d403081130632 0x213c01584e9093a 0x4d42b9813109b6 0x16fc2f582a5102e) (w 0x207c2a0846f105e 0x206441387c3103a 0x8e338882d1042 0x174c015c43b0bcd))) (q (q (w 0x186416872f0b7e 0x229406285f10f01 0x1842b982630c8e 0x1f0c37482a5102e) (w 0x20bc01188310ce2 0x2084236882d0a82 0x23c43e6882480c3 0x115c1e7837b0b3e)) (q (w 0x3b43c0842d085e 0x98c32388a5018a 0x20c42e987c30ae6 0x150441785bf0046) (w 0x239c410846d105a 0xaa058c67100c2 0x174c24586ed12ce 0x20b42a0882f0b7e))))))))) (q (q (q (q (q (q (q (q (w 0x208441583f508da 0x3fc02a86348057 0x10b439c80e90d8e 0x207421d8373143a) (w 0x115c3c089370306 0x174c058882b0056 0x11b44168541105e 0xd2403088e71042)) (q (w 0x1dc309402b905a 0x99403580af015a 0x191c457406182ea 0x19c43e183490163) (w 0x115c3c080231062 0x20b42a0882f1042 0x7dc3ae857e8193 0xdc44a387c88227))) (q (q (w 0xbd417280e90226 0xc8c49f8215058e 0x23b447386c70f42 0x1cbc39c846708e2) (w 0x28741fd8b270e62 0xa9440b881d0876 0x174c3e180c91056 0x16fc01188310ce2)) (q (w 0x115c49b8781089a 0x206422986770d76 0x20bc410844f104e 0x326015882d0a82) (w 0x1cb40d182790ca1 0x12e426784d5093e 0x140c24e8001115e 0x1d741528823102e)))) (q (q (q (w 0x10bc2cf840f0c2e 0x16fc33885d30f86 0x115c49b8781089a 0x1cc4476882b02c6) (w 0x5c01188310bc2 0x1cbc473853f0756 0x114c1cc80c9090a 0x15044178821089e)) (q (w 0x20640158827105a 0x7042f980708227 0xb942218417021a 0x85439682f510f6) (w 0x44578323127e 0x113433887c3102e 0x208422b89370f02 0x17844168541105e))) (q (q (w 0x1e8407480231062 0x1dc499407181da 0x502098c3030a1e 0x4c403a87d31282) (w 0xcb40b9864f0ec2 0x3b43d080f500e2 0x8c418867101d2 0x115c49b8781089a)) (q (w 0x20b42a0882f1042 0x15da038c0c902c6 0x44c303861d0e7a 0xddc1d5801700e2) (w 0x8c1b887c906f2 0x114c34b87190732 0x209c0158819089e 0x1cdc39184f90912))))) (q (q (q (q (w 0x287439788e70a7e 0x20ac2e98541105e 0x20840648485105a 0xe4c00d85b680e3) (w 0x1b1c038842d071a 0x13e4397873911ce 0x114c1cc85d3143a 0x20b42a0882f089e)) (q (w 0x12140158819104e 0x20ac41080c90912 0x3d408580608037 0x5ac0b987a10ec2) (w 0x207400d80b1102e 0x1f0c22b87810192 0x8c41886711042 0x6e4168541105e))) (q (q (w 0x167c41287cd11e5 0x11c44f081670e7e 0x2c4452878101da 0x174c3e182630c8e) (w 0x16fc01188310ce2 0x20844168541105e 0x205a030c5730036 0x18640e8061090e)) (q (w 0x15407f80cf0f75 0xfec24584290726 0x20ac416881d0876 0x5f407486f10d8e) (w 0x6c41080ed0f42 0x121c40b800100c2 0x1cb2038c7390ce2 0x1a7a058c9bb0ca6)))) (q (q (q (w 0xedc0fb854d0766 0x137c41287c90efa 0x5bc41187810162 0xac40c88270476) (w 0x58c03886710002 0x23b427c85bf0fbe 0x1b1c39788e70e62 0x11c43d0832308ce)) (q (w 0x287439c86f10916 0x6c2a0882f0ba6 0x20b4030882b07f6 0x205c01188311042) (w 0x85c14d4001890e 0x17a427b82d50236 0x178430683350b42 0xc08c8825058e))) (q (q (w 0x1e8419180010ec2 0x1bc4391848b08e2 0x23b447387050d8e 0x1ce439b80710d52) (w 0x13e439d87310e5e 0x20643e183fb143a 0x16fc01188310ba6 0x20844168541105e)) (q (w 0x184415801b0056 0x19c40e58487102e 0x822000c81f103a 0x43c403401b874a) (w 0xf7c0064023827e 0x2b405283bf080e 0x972006c08b00be 0x98c179812f03da)))))) (q (q (q (q (q (w 0x17e06a80008057 0x157424e85010399 0x21e400040618bc2 0x2c6179800080e3) (w 0x216c43c81ad051d 0x1d3414740c9863e 0x74c49340d594aa 0x11744f7410b90f6)) (q (w 0x46626380008227 0xae179802b0699 0xc02097c5eb12f5 0x4c62378b230b3e) (w 0xa3a09ac0071199 0xbcc5528911131a 0x63e00388ce8313 0xe820dec2730dc9))) (q (q (w 0x23e437886cf0762 0x1cbc39c812311da 0x179c16f82d10e62 0x17ac2df85cd147a) (w 0x6ac2ba412388ae 0x72e12883448357 0x134a0e6c4530ee1 0x165c5a041d38f7e)) (q (w 0x1920ffc4570672 0x21a438f4065830e 0x1bec47680fc8413 0x219a07ec5210b8a) (w 0x11a4053421592e2 0x1bec47689be814f 0x2baa10bc5210b8a 0x2ca072c00101ca)))) (q (q (q (w 0x15e211dc44f0bda 0x352139c343046e 0x59c18040d5834e 0xa462ec84750632) (w 0xa6623880ed047d 0x2168c8610001 0x38400042898512 0xb560e280f681c3)) (q (w 0xb5216fc00b0759 0x3c43782fb05d2 0x4c00885c2801f 0xb962a7854285ab) (w 0x23c2179c93d0e8d 0xbee234844f0bda 0xb7a17fc2ff0001 0x11444a142df8022))) (q (q (w 0x153c013430188d2 0x15f41da83668607 0x13f43628723144e 0x2a621a4c24307fe) (w 0x97c58243678cee 0xbc6178800084bf 0xe1629085270afd 0x122a1c4c4dd0f3d)) (q (w 0x21c5c3f508da 0x11fc429438f8c9a 0xeb608d85168743 0xece1a58657068d) (w 0x1a1203fc07f0001 0x9dc00043bf88da 0x17b422789a484ef 0x6860d08000879f))))) (q (q (q (q (w 0x21fac8e50001 0xa2c0004287850e 0x104646d80008517 0x2171c2e30001) (w 0xa3400042ef85de 0xa3e1478000851b 0x2071c0e30001 0x37400040cd819a)) (q (w 0x6960d2800081bb 0x2141c2830001 0xba4000427584ea 0x69e0d3800085d3) (w 0x20d6c1ad0001 0x9ec0d941af835e 0x9ee17e80008367 0x217ec86f0001))) (q (q (w 0x282400044279496 0x110e4e580008877 0x2103c2070001 0x299400044759112) (w 0x121e4468000890b 0x2244ca590001 0x2a2400041ed83da 0x13163b38000893f)) (q (w 0x2263c7450001 0x2aa400044d3958a 0x13a644b800089bf 0x2279c5310001) (w 0x2194000450f9132 0x14c658780008a5f 0x229aca150001 0x197c00045418d4e)))) (q (q (q (w 0xd461a880008a9f 0x22bcca8f0001 0x1ff400040098012 0x5960b280008b0f) (w 0x21abc3570001 0x231400045979196 0x169e3c280008b43 0x22dbc8b30001)) (q (w 0x36400040d181a2 0x170e4e1800081b3 0x22e9c7250001 0x138c00042ed85da) (w 0x39e073800089c7 0x22f6c7bd0001 0x253c00045f18c1e 0xaee15d80008be7))) (q (q (w 0x21f3c3e70001 0x54000460794be 0x20e0418000802b 0x2100c2010001) (w 0x2b8c00043d387a6 0x184e5ae80008c1f 0x22bac5750001 0x324000402b8056)) (q (w 0x6ae0d580008193 0x206ac0d50001 0x3c00041898312 0x3e15080088003) (w 0x187622e846105a9 0x178432085f50c79 0x172e2e685ca8beb 0x16f62fe82750b79))))))) (q (q (q (q (q (q (w 0x14bc147844d1011 0x14bc16380fc8a5f 0xba4146452f8a42 0x17bc038428d84ea) (w 0x19bc1788a6c85d3 0x142c24e82ed051e 0x173630082111022 0x95c43680470151)) (q (w 0xadc176807d0ac2 0x12244d6820d0702 0xd4429885030516 0x180410887ef0b9a) (w 0x122425c407d8e9e 0x2a62e385c51156 0xd6c12bc07114d9 0x235423384710f6e))) (q (q (w 0x1afc47389990856 0x16542c787ef071a 0x10c07f43818b8e 0x21d426c8163009a) (w 0x1b0c2bd86050a8e 0x1361fd824300b6 0x13343db80ed1535 0x239c393804d0eea)) (q (w 0x16542c786bf0d8e 0x1362e288ab093a 0x211c0b18a31015d 0x239c37482e10926) (w 0x1edc0768471085e 0xe543ba8055099a 0xe041b8804d144e 0xbb425e886d06c2)))) (q (q (q (w 0x16bc13b82b7041e 0x1f4145860f051e 0x224430085950b1e 0x101c466889f07f6) (w 0x171c24e888309b6 0x171445585031022 0x28c0378348809b 0x1bbc36686750d72)) (q (w 0x125429383730dea 0x16c0b789c7156a 0x21b426687750486 0x244c3db899b05a2) (w 0x113430e84410f2a 0x1340d784b31692 0x21ac46085031022 0x22442e288ab0b2a))) (q (q (w 0x10dc466889f07f6 0x171c441874f09b6 0x236447483b6809b 0x6c25e846706c2) (w 0x1224327820f0b5e 0x2429888d50516 0x22dc28583db034e 0x171c3008595009a)) (q (w 0xfec44885c51156 0x1d3c466889f1106 0x35410780a88037 0x22ac2e38601034e) (w 0x5ec3db404d8b8a 0x1dd423880e901fe 0x28bc46c87e300aa 0x1c3436389a10726))))) (q (q (q (q (w 0xfec2ca859314ba 0x27ea037c37709ce 0x171c0d3804d0912 0xcd2026c5c51156) (w 0x15a447682fd0666 0x74c2bb88d50e3e 0xd7416386950a8e 0x16b42dd84170ba6)) (q (w 0x12dc28f83c50846 0x1f61b480e70fde 0x94218806d13d1 0x1afc1a0853511ce) (w 0xf941c6863d0bea 0x276c1b882290456 0xd4c267869509a2 0x7bc50185690bf6))) (q (q (w 0x83c05481ad0506 0x39c2ca858f0fde 0x1f443b83b906c2 0x16f430083fb0556) (w 0x22dc24e85e10b8e 0x233444f881100de 0x262012c5c51156 0x541478695035a)) (q (w 0x107420c85bd004a 0x18043f7807d10ee 0x127415583fb0b8e 0x22dc2f085c51156) (w 0x224444f881100de 0x95a012c8cd1106 0xa3c13b886d0a72 0x1fbc1b684b30516)))) (q (q (q (w 0x1aba036c5e1093a 0x1b7c038864f0b6e 0x17841bf85390002 0xfd453640018ace) (w 0x21b420b84230c36 0x12f40d682830002 0x18043f7820f05da 0x9d40f74001893a)) (q (w 0xa3c1448539035a 0x6c0368001002a 0x22ac24e85c70fde 0x1bc45b85e10b8a) (w 0x23344418891113e 0x243413582348003 0x12c3db84cd1202 0x47407b8913009e))) (q (q (w 0x18742b481c50f2a 0x9d421181ef089a 0x5414485f30b76 0x127446685950fde) (w 0x6e2e385c51156 0xa0c21183c50979 0x802036c3690b76 0xc1415884670682)) (q (w 0x163c226861d1242 0x58c0f485e10b2a 0xac419e823480fb 0x9b204cc1e9060a) (w 0x1f404c813b0302 0x198c027804b01fe 0x15a40e280f706e2 0x95a025c39b03d2)))))) (q (q (q (q (q (w 0x18cc0b0407d8fde 0x1edc4cd817d12aa 0x18743ca83051226 0x8ac2118a03071e) (w 0x136420b82230452 0x15a4025838310da 0x12c403e808303d2 0xf9c00d806d0516)) (q (w 0x41cd839f06d2 0x16543f785031022 0x127444f88910c02 0x17842e385c51156) (w 0x402680248003 0x5f456084e48003 0x204182874f04a2 0xae4086811703de))) (q (q (w 0x21b43f7899b0a9e 0x6bc1b484190037 0x151c25a885907a2 0x2364313851f116e) (w 0x23b447388f9066a 0x11bc3c786eb0dd2 0x1c402f825111aa 0x24064817d05de)) (q (w 0x16542c8858f0fde 0x22442e288ab0c02 0xb1c2e389451106 0x1845aa88d48097) (w 0xddc2758a5c809b 0x164c408804d116e 0x23e426285c51156 0x5c424a86e90e0a)))) (q (q (q (w 0x115c02588470b9e 0x171445586010f2a 0x171c4a288831122 0x16542cf83388097) (w 0x18615288aa809b 0xf203ec2a51079 0x84344403d8b82 0x23b443482171542)) (q (w 0xcec32040218a42 0x61c02f40818c6e 0x3b42388a108107 0x28e2d7828a8133) (w 0x2a640182a71121 0x61c1a140d58012 0x191c0e5411d849e 0x72e06a88388277))) (q (q (w 0x19241d9843d10fd 0x7a613b888083a7 0x72e44882a50395 0x20e4448800f0151) (w 0x105c20a82de801f 0x8062d58aca8153 0x85e47388f90f89 0x10aa114c5951685)) (q (w 0xdec47387051402 0x4b2115c46d0a96 0x11bc3e2412d8d06 0x48a127c8f911ce) (w 0xff4083425788de 0x10d402c843e820f 0x9b61fd854284d7 0x224204bc09700a5))))) (q (q (q (q (w 0x32158c8830bca 0x1ac01942b782f6 0x134450284d485bf 0xcee0b789a285db) (w 0xcf6200816f0929 0x202a1a4c0b10511 0x24223435387fe 0xe06153889e86d3)) (q (w 0x6221cac00901f5 0x77c07d418989e6 0xe7e30786388737 0x3ea1d9c5b90511) (w 0x9dc14543b9834e 0xbbc0d543c5819a 0xae324802a8357 0x1e4c3da829111a1))) (q (q (w 0x6be0d7857487a3 0x69c28389ad03bd 0x9d444241df86a2 0x3941fa834d068e) (w 0x1c3c14d43518306 0x13dc382837487cb 0x12544d1859d0dd2 0x17743db8167132a)) (q (w 0xd042b488b7140e 0x84c163863b0c82 0xdd646683fb08ae 0x108c45b85390c39) (w 0x261c3748361032e 0xf9e46684fd0916 0x11340a384330bd9 0x119c441805b07ce)))) (q (q (q (w 0x233432584010c82 0x4741288a31044e 0x7bc06a889f0686 0xf9e0c181330fde) (w 0x1b6c21682b114f1 0x1fc454580ed0ea6 0xc7c11888d50f6e 0x25f41f383070642)) (q (w 0x16ec13a81ad03de 0x21b42d785b50b72 0xfd40c180e506a2 0x34444f81af01aa) (w 0x1362068c6010fde 0x178424e80e5838a 0xdc41bb8547116e 0x115c0b78ab5166a))) (q (q (w 0x90c27e805b0f2a 0x255a0e2c40101a2 0x71407d81a70492 0x3540d785f310da) (w 0x15f41c78208834f 0x6c401a8243000a 0xa3c07d85bb0332 0x14844a280090ba6)) (q (w 0x10040d388ab1492 0x1fbc18e811d0eea 0xc7409d8883119a 0x58201ac7ef03de) (w 0xba412f82af1336 0x1c404882e305e2 0x5f43f784870c96 0x39c00d411d8162)))))))) (q (q (q (q (q (q (w 0x100c20285830152 0x77c4a28481023a 0x1dd451884870c96 0x1fbc171885b02fa) (w 0x12c00e401b8162 0x115c163888307fa 0xbc406a879502de 0x1832025c0b111a6)) (q (w 0x1bac37488ed1472 0x11bc02588cd0a56 0x23542f582c701aa 0x234c178879508ae) (w 0x1714059404b8162 0x6c08e88ab07de 0x17ac22b804b0eea 0xbbc469879510b6))) (q (q (w 0x1fbc16380b105e2 0x6e46a80d508de 0x12e24085f310d9 0x99c27f81ab128a) (w 0xca073c7ef02fa 0x25140048481002a 0x143c07388cd0c96 0x6c06a817d0fde)) (q (w 0x7bc11184d881cf 0x6b42a3837109fe 0xcc4c1898b116e 0x13f4121805b07b6) (w 0x100407d888302de 0x2334004879504ea 0x1fbc0e982ff0692 0xecc2bc828f02fa)))) (q (q (q (w 0x1dd406a88d508de 0x160426a405b81ce 0x11402188b709b2 0x22ac31580ff0076) (w 0x6b4183899b10da 0x97427f83430356 0x174c13a86230c96 0xa3c0be87ef0be6)) (q (w 0x11bc4ad83b30af2 0x16c46985eb01aa 0xa9c022c89f11aa 0x64427f81a101f6) (w 0x16e1478a43051e 0x9d412e80070c95 0x32414484ff068e 0x3540be805b035a))) (q (q (w 0x16e004828f0322 0xd1c00381ed0c05 0x6ac0d7885b09fe 0x2406a817d00b6) (w 0x116022828f0322 0x17cc48689b302c1 0x79400a803f01a2 0x266c0258a4301fe)) (q (w 0xf4c1a1800901f6 0x233419183470c8a 0x6440be804500be 0x54c032404b851e) (w 0xfbc13a82bb058a 0xcf42be87751462 0x115c43486eb0e3e 0x13c40be8343046e))))) (q (q (q (q (w 0x6bc455852101f6 0x1c7c597877480b7 0x16c3ca852f0046 0x22ac27880ff0a42) (w 0x12c0d78427005e 0x3ec0cc889f119a 0xa3c0c8805f0012 0x19141e98343046e)) (q (w 0x1140be8323068e 0x12e2da82888047 0xc740f78a5b0689 0xf4c290876c80b7) (w 0x22ac27884010486 0x6b43ca87750312 0x16c0b18183030e 0x1edc23882750c46))) (q (q (w 0x3ec44f80d50046 0x6442bc804b0012 0x1bac2474065851e 0x11c40b3845710d2) (w 0x3ec278889f01aa 0x32645585210012 0x60c09f811f0b0d 0x66454680c90f2a)) (q (w 0x2401187b7051e 0x3240d680348193 0x9dc44f80651236 0xa3c312832d04ea) (w 0xf9420640358ba6 0x151c2ae88b7036e 0x2a741ef840880cb 0x3ec03280810b12)))) (q (q (q (w 0x82c0d083071156 0x3b402d8345035a 0x17c041864704ba 0x8c3db88cd07e6) (w 0x644025857901aa 0x9d41378035051e 0x2407d82a70ba6 0xd600380d48047)) (q (w 0x151c1b880e503dd 0x17544ee81ad002a 0xf6c1fd8033116e 0x11bc0c883b30af2) (w 0x1e540b3888301da 0x9d4004889f0f6e 0x8c21280350692 0x23341e980d5051e))) (q (q (w 0xf4200ac3d3006a 0x22743c985eb08ae 0x23843db403391a2 0x1bc41998790806b) (w 0x35423780350eaa 0xcc212889f1106 0x561b480150046 0x541a880230c95)) (q (w 0x8c022801505fe 0xce0118044802b 0x22da01ac2a71105 0x1162168377054e) (w 0x236427585a314b9 0xd4022863f06ee 0x237c3a986db0e12 0x267201ac95b0fe2)))))) (q (q (q (q (w 0x25f41c080350a02 0xc1c112832b0362 0x3ec13a825d0686 0x15e400485d3084a) (w 0xac1e980230766 0xa401980150322 0x135a014c0d5051e 0x89401a81b10a02)) (q (w 0x9740278343060e 0x9d424f87330702 0x242e9842501f6 0xf4c019802901fe) (w 0xecc2bc80d50056 0x54011828f0322 0x1e5422b82908053 0xa9c015c5eb0f6e))) (q (q (w 0x109400480fb0702 0xa40be81830067 0x3b409840358046 0xc1c003889f0f6e) (w 0x109430f8345089a 0x97401a83d30c92 0xa3c0c8804b04ea 0xa40be8163002a)) (q (w 0x174c06a802312b6 0x8e1c08394802b 0x162c014c8ff0811 0xc74041856313fe) (w 0x97400a82ef00e2 0xd600a82e3032a 0xe7a014ca9d0051 0x16242a284b10146)))) (q (q (q (w 0x158c53a8a9d0052 0xbbc038831d0106 0x255401a80150162 0x17fc00a82e304ba) (w 0xac41d1855a8053 0xaac441871b166a 0x149c043831108f6 0x23b447383350a52)) (q (w 0x1bd437586e90d0e 0x3b420082430a56 0x1dd4466845708e2 0x227c46087950f6e) (w 0x61c00480fb06d2 0x2dc4aa834b02c6 0xf4c17882c701aa 0xbbc18e86250162))) (w 0x17fc03882130052 0x35802a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,77077876478000876644925557),(1,59489890207579535826670932936966340624),(3,16979533911),(4,12953395252),(5,119860593524869),(6,72542043151455058268397703),(7,704576),(8,119860593524871),(9,119860593524883),(10,106115489759284),(13,76773910840009153282056244),(14,314474553190431071833931874336),(15,2924897),(16,38091780377421361216578730962790555272452992466973),(17,12952797236),(18,631421964144766754259915964533),(19,314468809833471633322033012780),(20,9445881516148374274100),(21,5829873758661466062945),(22,8117414157133615939717),(25,9371815271044423327796),(26,9445881489758954356788),(28,126034243265919892595023877),(29,115759333264102050753159255),(30,1693419988264460361),(36,9335137989766461898914),(37,138001326964788),(38,4612122919273859915805),(40,1148550411634647246),(44,210015244501051),(48,15301640257),(54,69219342024600676442734644),(55,3002093762315125365822824471142441),(56,869298643609600052),(62,125357211459684),(63,3610635377484837824569632715669556),(68,556749474090244277097970156648469169831942),(70,8892267498363100954760),(75,62569216823395208158838919),(76,31133566534276588088115231),(77,9076838540035581272207),(78,131401304367238),(81,135800693096500),(83,12618104424505784590358),(84,14161658060),(88,139101174472756),(89,309521886338924840862301683772),(90,126033542186047456325828627),(91,67),(93,77682892826202086195781779),(94,77380661380295180246335647),(95,116010960257179),(98,9445881489758954471581),(101,544750442702763470776633057400),(102,10000425012),(105,8117414157133750182035),(106,12952715316),(107,8117414157133615865989),(108,783716505988866100),(110,10000310324),(112,1220660),(113,86321663090740),(122,140202430685341),(123,631419243840446821342454792354),(125,1376296),(126,126035128889807458127020068),(129,124826276812127629019258942),(131,12986944728737325260817),(133,36557684857128993526488914619855372424),(136,45641414324992826745217106),(137,8080520668986331078804),(138,623979815212817127169307402387),(140,9408969986661927780404),(141,13577312602188096593959),(145,1416267481396878667904937543216394284772524061),(147,9408771818932743168154),(150,106691098052134158999961620),(151,314474553264303625318252920892),(152,314472436869247950683319304214),(153,10537312308),(154,139104327958615),(162,1787976885251268612),(170,544751350430150354575589302420),(171,1720563082667417631),(173,860284847150874779),(178,366468035024979071254777266228),(197,626473226597592412882832957588),(198,138003474841748),(199,1080932088410931287),(201,37783101282034713646080029),(202,163),(203,124825428261900238379884585),(207,10773132750418941878276),(208,95119098552372),(210,92919806599220),(217,1026915284114505781),(220,38387896273771601955954735),(222,1032478869355459468289835966483),(227,74357498236005668038705286),(228,126455515504774),(229,704564),(230,2576175538225075449395465035399212),(233,9335137974920974434463),(240,1806001728584532012),(243,9113547359708362563741),(244,5866771763054439981108),(245,4686036011203080937503),(247,102266259734690),(249,114861087508177387602190381),(251,1540298698364862486),(252,8458079279276121550873565743300653),(254,63140905975324750946952262498361131036),(255,2535588431865492516606701746757654),(256,1148548762098712766),(258,77380587498735597725696160),(259,76169411045731338307141684),(263,1135039063399170237),(264,138554573168781),(266,633901471333153050184327233701),(267,15237582622516214161430),(274,139650795937950),(276,20771580998661322183949496572465905686),(277,1022574139930835330278294741071),(278,314470926191642825358326612016),(284,15089945617330784911409),(285,37783211944483109334548540),(287,484618917385840316845448570179328858570756),(288,38388006895682650443612191),(291,123615026459538941398024208),(295,15237582622516415488022),(297,1044961022799651021),(299,172884214037704915515739414656665107464221),(301,869296994543485073),(308,9334921798841399500947),(309,63473212927221097213739597996503384068),(310,314470926191611300160465256480),(313,7464404636429892000903370294263888),(314,12550823988),(315,12013690932),(317,139100905906228),(321,103915862663220),(322,3969690555134157295794631275832246199942234148),(323,103366039732276),(325,97867541938228),(326,842263300809064500),(327,103365100077108),(331,111225344864158031679070225),(332,484618917385840316845448583690127740755972),(341,16107503721),(344,1540297050171359254),(345,63140865388218693927560816063139905564),(346,1693419988264460329),(347,8855229876336646561927),(351,487305287043602413890328299680920874065986),(352,1108009767241474203),(353,14020088513050473570349),(356,14905446628856040898589),(357,14020088509751603241019),(360,84672462872628),(362,131956026753228),(367,1139536059782209623),(368,12986944724889504325663),(369,106115557187636),(370,314470925711982435748956061728),(371,9408979020804250935458),(373,517271737904341625835206092883825506615356),(374,77078097843478997297840262),(375,106115557072948),(376,106115556941876),(377,115156272266314690425823330),(381,37783211994024354503123024),(382,851275997957562420),(383,16979828788),(384,35666890756857257301090326),(385,2576145827664243249198766473338924),(391,38386973832971928358608918),(397,108203030288100962368938063),(398,1148524020670759074),(402,139101106806848),(404,1693419988264558693),(407,12987070831176427577376),(410,1711436585126035516),(412,37783433390982036237852701),(413,2535588435190149223537620587618321),(414,12987016787981905403921),(423,62569032400989367489888392),(425,111225344855152481691770897),(426,107598678076773038303551493),(427,77077913330979720786182196),(428,887298196832829572),(429,9408965504507206557855),(430,950348591616016516),(431,279805582297411222430007156758),(435,262473514794756239832709087236),(436,12953002036),(437,124809335308436),(439,125358017388676),(442,104913471240852880362624313466021469849666584284658095110102728733),(446,1157564208629350464),(449,13826056326),(450,6653432572926306143540192479879238),(452,13134644792563942072388),(453,12987016787981905879119),(456,131951194325124),(459,13208364209366677250121),(460,15053020595190753755202),(461,1044931881580167208),(462,923326993851793540),(464,631424986976000288374280937622),(465,3579060206902842753046),(467,1751936540138848260),(468,986377388634980484),(469,1842008532686258180),(470,500914421603254820500600752907684732526598),(472,940940819941250617650820399181),(473,124807187431476),(475,99136086636478846428848196),(476,125905154768936),(477,1787965337157812228),(478,1026926276277772352),(479,12986944724889437282336),(481,626470203840285489743847989396),(482,11007057972),(484,13208332683068834390057),(485,14093884498194371059791),(487,37783211944483109334384672),(489,16912449588),(491,15237582624165011775561),(492,72544035543912610829885504),(493,4685981958111478079561),(496,9335133494964739637436),(497,309519165776233357734404456468),(505,119),(508,14905446626656480772125),(517,1071984270166769830),(520,95118292983860),(527,107602515179684354985713700),(534,1540282755446259734),(537,108313439240333),(538,1823994134176776196),(541,1153060604707446836),(543,1819512527466643500),(545,97868145918004),(548,262462633281657466569179332624),(549,1010196854899879905402200621122),(556,8707908163813708087502),(565,14093884494344469831742),(570,1139514621251829812),(571,12618144968447303016470),(577,10000318584),(578,1031422181135917108),(579,77378373754321719448969268),(580,124805576818740),(589,33854018585804027250196524),(595,12618036868862106591305),(596,107598714970261185723138084),(597,115457101809206639326847023),(609,67102393593621030745907342),(611,8412517030714137452596),(612,886400735498763035596462563366),(613,465525886210949822538314573037903972319236),(614,87421107708039),(617,1148557009375043636),(623,1139542110049198132),(625,801709457511260212),(628,801736402056486964),(632,125351909728297),(647,9445602249538486280244),(649,15237582613719651172374),(650,517249969260299925194123394567616422330397),(651,262474118076930293647676858374),(652,12618144967897949855766),(653,69520835434079556927029383),(654,262470492037476332793191841836),(661,106389641527148872808505361),(667,140204713058509),(669,990895282651799685),(671,188022797295635),(672,11946721332),(673,38387453493361538668937248),(676,13826056335),(683,14093884498192559169598),(684,131956831363177),(685,13503584176538181550126),(695,131957436235919),(696,1144046262788145329),(700,135802303709236),(703,812186592599971416576866459718),(715,631425893485965129096285642804),(716,4612231011163079073852),(717,1540282755446104086),(720,631425893485965097210247020596),(722,14020097521897922011165),(723,77075441242078467832651828),(724,279805582297442755326731616278),(729,6937215508226626335772921383542854),(737,139099228053556),(741,38388007003782237653893214),(745,12617924660),(753,8486529200182671515712),(758,120960373522484),(760,8855504620655411175476),(761,12617670708),(762,77077876509571710279221438),(764,309521584181288440345229762577),(767,1335348),(771,8892375604550803234868),(775,137999716352052),(776,89619996655748),(777,116009483796532),(779,517271073270058844266171789271034418380916),(780,5152202509741645876319907145195656),(781,138553297854620),(788,1139490979067232343),(790,1720444884026638398),(791,29961965646353279914391515904291907012083186728964),(792,648584323548848157),(798,1153061708313116862),(810,1540282755446284295),(812,933445177517486532621052477519),(813,119687567288493311217205314),(814,14093884482799195054142),(816,106389641527147773230243913),(818,15385147571205036466236),(819,12655038458795557503070),(820,3547445),(821,14020097521898996146268),(825,257520848090864494397089906696),(826,3547409),(829,3252501),(830,3350805),(832,77077544251975361669415054),(835,3547423),(837,3350821),(838,6936696433977169444957),(840,14499618272979467206722),(841,72544257076034364935536773),(843,14942340130748496445506),(844,309519165997544756919495245870),(845,87971467542664),(850,29319661219447290621902879),(852,3547447),(859,3547457),(860,3252549),(866,3481929),(867,3514697),(870,14610298737421724516418),(873,864771401797632064),(874,1134987379439861884),(877,3449175),(879,1148555905367113890),(888,3514721),(891,80273342496854),(893,3416421),(894,3449189),(898,3383655),(901,3481959),(904,140204712665245),(907,1035908187637710950),(913,3481969),(921,10604437637),(927,36574286151890077655572502),(935,119860593524856),(940,864753257372328000),(942,14020088513050473963580),(943,272378244514564324466885181462),(955,1616845598848942160),(956,9371657643955940237345),(958,124825649627337670324174870),(959,14093884496543895789647),(967,12987079838376689066064),(968,106390158108042179981795401),(971,2353026940507877404997256078737476),(973,15436013655),(981,279807395833728110513388732462),(983,119688342123810798424244268),(997,869296994543542434),(999,111225344837124888237309997),(1002,12987016787982040137801),(1003,62644331797942882655582522572473442374),(1007,299617157098853710880593018912),(1009,12618036865013211799574),(1011,1026907584580100126),(1012,13134590742770001485897),(1014,309521583664748079433830891549),(1016,139648580722783),(1018,9076843046387410583591),(1030,1148550411634647238),(1050,138553766912117),(1062,9408911461862038323398),(1064,9408924972660920205478),(1069,869299742987010207),(1070,9445602257235269116061),(1073,107598678099293235598630948),(1078,80273342496888),(1080,99136086640987943144554504),(1082,257520848017045989605989679112),(1085,869298643609600157),(1091,1139516821281816738),(1095,77380661164111952100982929),(1101,9408924972108614082722),(1105,9408965512752537133215),(1135,14093884498194169839678),(1136,1720444885033271327),(1137,1720444882952806462),(1139,3383639),(1141,1720444885033295903),(1142,3416445),(1143,3121505),(1146,1071984270166614182),(1148,3383679),(1149,314474553190431071833931915324),(1150,314474553190408551085338230815),(1152,1148522919883980959),(1155,1148557007965921468),(1156,34156139369260889183625233),(1157,2271904730338006202848682145497134),(1158,9408708759741464232078),(1162,3137889),(1163,72845344589573134576918664),(1165,1157494381789249600),(1166,2941271),(1168,292183169190877664491053039648),(1169,240188780329896536974230421536),(1170,66497856775238581576958099),(1171,53199193144132843315757192),(1175,1720444884831944769),(1178,11990861078954968186946),(1186,10000203828),(1190,9445602257236141539471),(1192,37783285731457754636484630),(1194,1153061705292841119),(1197,17046626391),(1198,9445881522749001416894),(1204,12986944728737324982289),(1206,12986944727637813633041),(1207,115465033918152339079282710),(1209,1153060605781213341),(1211,716154814057291912),(1216,76774132205442189797539982),(1217,279807698175895012607363776544),(1218,3449161),(1220,257520848017045989606123896840),(1223,711634718332035101),(1226,309521886338924839761984585760),(1229,87421308928120),(1231,4686035998008136040479),(1232,3514711),(1236,77380144857964063204180102),(1237,12987016787982039916561),(1239,77077212197062438848536726),(1240,1148540514217484408),(1242,99136086609449551411879944),(1246,99136086640987943144570948),(1250,7121298999746992775313),(1252,12101960436988187844616),(1255,9335097462319832473764),(1258,1044961022799282309),(1260,9408979015305954599074),(1261,125908712800453),(1262,29319919505397767626555414),(1263,29319661219450038192955414),(1264,292183169117068167445876023318),(1266,9408947493956987871391),(1268,87970863448087),(1269,72543150028157623897014408),(1272,14020088513050473963612),(1273,12986944728738600427593),(1274,279805582297442758076450619465),(1276,96718234826099057001496593),(1285,126455716831366),(1286,72845455265533977341075592),(1291,66497856833787026402869393),(1295,86869472370711),(1298,864778549764063296),(1300,9408979014204631015586),(1302,2535588435190407518496946920063012),(1303,99136086609449551411879953),(1305,9445881522749001294014),(1306,871567821409348409803521130527),(1311,21103786620225480697445307646606786604),(1312,1139536614974398628),(1314,75564874335441879278280861),(1315,4686036011203080994878),(1316,1080989262948409417),(1321,77380661366797577248817318),(1323,99136086640974748669059080),(1326,13208337187768711561257),(1331,12885884969),(1334,1572905),(1335,66497856797758229383905413),(1337,13208332683068834390054),(1339,139103053660280),(1345,12987079847173117173777),(1346,1130533264211607716),(1350,125355601207437),(1353,9445881522746316783736),(1355,68623971425745345577507974570825662468),(1358,14966956190),(1359,14020097521898996146236),(1361,14093884494344268161071),(1363,609136323133350497794323972231),(1366,12987016787982039638033),(1371,107599010100150317097787465),(1380,257520848090832965900827885576),(1390,111225787599528250737033264),(1401,77682892857727284460273842),(1403,14093884498194169970782),(1404,66498484090639526938181777),(1408,130307430326404),(1412,633902377916805766566206816407),(1413,981886983952621719),(1418,9445872513900143747292),(1419,9445818463007429746864),(1423,12618126954048994861078),(1434,279807698175895011507852148768),(1439,2924853),(1442,1148550409084076191),(1448,1720444885033271361),(1449,9335137996365948010660),(1450,14093884498192760496193),(1462,12987016787982039621649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2723896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c19a838b0a29 0x22dc0008514808b 0x2cd40cb8a2f07aa 0x261419a82ab1106) (w 0x1bac37486ed11da 0x115c200816f0a56 0x227c3ca8775119a 0xb1c06a80b7054e)) (q (w 0x84c05883d305e2 0x96c01480fb046e 0x18f423382e30f96 0xc740388035044e) (w 0x600a82ef0bfe 0xa62df84fb0fbd 0x235400d82410f6d 0xfcc200816f0052))) (q (q (w 0xa605883d308ae 0xa601482a70ee9 0x3ec01482a70f29 0x401182f10012) (w 0x291c0154029802a 0x1de43f688d4806b 0xb1c15580350f32 0xc1c05883d305e2)) (q (w 0x143c3f88187090e 0x8c0048573032a 0xa600080150052 0x48c00dc01b113d) (w 0x22f43c9846f0556 0x1f2c12888d1113a 0x17fc038885b0696 0x35405b832d02fa)))) (q (q (q (w 0xf4c17182ef05e2 0xa400080150162 0xf4c17880328053 0xa400080150162) (w 0x59c11489e08003 0x1e5423880ed08ae 0x3541f983690f6e 0x2c41e982f1058e)) (q (w 0x28b2014c023002a 0x143445580250a42 0x1dda019c2ab119a 0xddc1ba8a5d08ce) (w 0x12bc45b899b004a 0xfec019849d090a 0x12240cc88830556 0x16ac2d885b9092e))) (q (q (w 0xcdc16380d5016e 0x17fc038800901f6 0xf4c178879508ae 0x6c32388cd0162) (w 0xda400080150052 0x58405f8af2804b 0xce2f0809b02b2 0x1b1447686ef0089)) (q (w 0x1bc1bb89b50d82 0x3fc02a8033116e 0x2dc24288831336 0x1dd2019c7950426) (w 0xcf42f0809b014a 0x3f403f86eb116e 0x22ac54684c70b8a 0x664141803309e2))))) (q (q (q (q (w 0x1e5422b80fb058e 0x14340e388b68067 0x1dd4441800d0792 0x1d2c38286f1067a) (w 0x22ac29083350e82 0x1e5422b80fb058e 0xcc051860f1146 0x2432388cd004a)) (q (w 0x419f83370682 0xbc417180b107a6 0x6c2ff807101aa 0x36014801506d2) (w 0x26c425c835b0a15 0x1504006806d0be2 0x35401280330c1e 0x2c41e982e305e2))) (q (q (w 0x241a08337067e 0x191c46685ff00e2 0x400a80290036 0xf2c3eb400186d2) (w 0x2639788f908f2 0x3ea000c0010045 0x384000400d80c6 0xb7422b83348003)) (q (w 0x6e1508000802b 0x42011c1db01f5 0x162a012c45f08b6 0x1574028889b07ba) (w 0xa62808647101a 0xce46a826d1199 0xd627384f9116d 0x13e0b8816b0ef5)))) (q (q (q (w 0x1bda028c61106b1 0x9a202dc6d50c52 0x137418d405f84f2 0x1962e8803c80c7) (w 0x172a036c5d70955 0xb4c271406f8b7e 0x1fe2aa81b880e3 0x242a040c5c103f1)) (q (w 0x11b433940838a22 0x2962ed822a810f 0x16ca058c5e105d9 0x175c09840bf8b5a) (w 0x3460bf810a8193 0x3ea06ac6010c2d 0x96407d40e584aa 0x42e0d080fa81cf))) (q (q (w 0x3ea08ec24901f5 0x98c07d411f84c2 0x4c628380fa8247 0x3ea09dc50301f5) (w 0x99407d413f8a0a 0x62612680fa82ff 0x3ea0cbc24b01f5 0x1ac07d41a183a2)) (q (w 0x1a603480fa80d7 0x3ea033c06701f5 0x6fc07d41a5834a 0x6ae0e080fa834f) (w 0x3ea0d6c1c301f5 0x6a407d41a38346 0x6be0ea80fa8353 0x3ea0d8c1cf01f5)))))) (q (q (q (q (q (w 0x75c07d41b783b2 0x3ee0ee80fa8373 0x22010c5c50041 0x78c0e440098ba2) (w 0xa9436941bf897e 0x6fc0d981c18002 0x9d42748464837f 0x16c30082a90bda)) (q (w 0xea41ce835d00a2 0x1b4a028c19103de 0x42a00dc0510036 0x6ac00d40518542) (w 0xee40df401b80a2 0x21b400d87170542 0x14615081c08037 0x16e16e84570675))) (q (q (w 0x23ea028c05110d9 0x15a42fa419185ae 0x228c2d341bf864e 0x38e07184110c1e) (w 0xfe057803f0155 0x2ae07980f100a1 0x4ec24e81a913a9 0x3740d2828e815f)) (q (w 0xe6c50580228383 0x39e073839a8387 0xa9415080011075 0x4fc07d41c5913e) (w 0x6bc1e28050838f 0x25ca0d7c00d00d2 0x42c1cd41c98246 0x10e0d3804303de)))) (q (q (q (w 0x2c008801300a1 0x7042f986d28017 0x4e02181b68023 0x10e29e81a30971) (w 0x340dbc06900a1 0x74611c8398839f 0x3620eac1f50f9d 0x6dc1cd41d78216)) (q (w 0x36414681890026 0xee41e281310266 0x1dc04782d48027 0x27201fc03f015a) (w 0x24c005407781e6 0x24e0eb85a6811f 0x39a0dbc05714ad 0x47c4e240e78216))) (q (q (w 0x76613a828683af 0x4fc0c481ab01f5 0x76e2388aac8313 0x8d20eec0db13d1) (w 0x6ac1938091032e 0xf0410740918ad2 0x6060c08af883bf 0x27aa0f2c45b0015)) (q (w 0x1044f54185830a 0x36c0c04041808e 0x60632481c8808f 0x5dc48b808f0159) (w 0x726035817f011f 0x74e0ca817d03a5 0x245c04784030015 0xbe41a1408f82fe))))) (q (q (q (q (w 0x7d60c1834283db 0x28fc0fcc47305c9 0x5dc04742098a86 0xfc42a98542811f) (w 0x7243ba417788e6 0x2a0e4c3ef07fa 0x16142d8856504a6 0xd4441420b8b1a)) (q (w 0x88e09d84b8841f 0x82e58a85330415 0x82a114c197124d 0x48c58a81310bee) (w 0x82e0ca837d0092 0x237a10dc21b0a2d 0x23e41618af70606 0x17ac37586e911da))) (q (q (w 0x19c068422b8bb2 0x6540bc80d700e6 0x14cc58b8a7680cf 0xdf4091820b0262) (w 0x11740054073865a 0x65418e40d188c2 0x7be0ca81ee81af 0x2172105c19510b5)) (q (w 0x65436f4231832a 0x8e60ca82fc846b 0x221a120c19510f5 0x65423a4243832a) (w 0x92e0ca888e8493 0x13a2126c19506b9 0x65407b4251832a 0x94e0ca859681ef)))) (q (q (q (w 0x36212ac1950b41 0x65417340d9832a 0x96e0ca8a2884b3 0x12212ec19513b1) (w 0x6541024049832a 0x3160ca80c4840b 0x56a12fc1951201 0x654014415b832a)) (q (w 0x2f60ca80bc8053 0x24a009c1950025 0x6540714093832a 0x656105834681c7) (w 0xd2a130c6470189 0xbdc121820b023a 0x3940ca4205840a 0x8fa0cac23102f2))) (q (q (w 0x1d043a388e70dfa 0x9961c18a5284c7 0x88a133c11f01f5 0x9041a14223893a) (w 0x16e404d417982f2 0x474121834684d3 0x19144aa817d0646 0x7bc02f839084db)) (q (w 0x102c4e781ab035a 0x17e09d80af093a 0x17c455819d047d 0x233444888c10332) (w 0x266c0d880fe8507 0x4ec057805f0816 0x2924142428782fa 0x30c14382899156))))))) (q (q (q (q (q (q (w 0x55c3db82830502 0x151c2a885a30626 0x11dc28c842f12de 0x239c47c82170b36) (w 0x1bac37486690df6 0x277424983710dea 0x256c1ed846f116e 0x23341fd886b11aa)) (q (w 0xa3644188910746 0x29240f881050759 0x96c06b814d0536 0xfcc2cd8a33060e) (w 0x1a1c473872314ee 0x1bbc12e85e10d52 0x22dc1bc86f50dd2 0x11c41af89dd0926))) (q (q (w 0x191413687950f6e 0x234c460828d0e22 0x233444183fb1122 0x1eda12dc847053e) (w 0x11bc23888d504da 0x9b44c7879484bb 0x6b400d428d8e22 0x17c143840b019e)) (q (w 0x9ca02fc0af0276 0x1462139c51f0c2a 0x66414085910cce 0x113410282730972) (w 0x1a84374871d0f22 0x82c02f8547049e 0xfec09d849d0086 0xf6c45b88d304ba)))) (q (q (q (w 0x132a102c8cd1122 0xa12139c19b033a 0x168c1398281167e 0x11dc21780590aa2) (w 0x9c447388f9042e 0x10e408442738b92 0x10d420980b5024a 0x2d60f0843f0cfe)) (q (w 0x154418b8aa30459 0x26843aa8059016a 0x66c0ce823f0db2 0x1ba437c82810f22) (w 0x29242e482730d42 0x230443582051156 0x9740b188cd07f6 0x234c146895b11aa))) (q (q (w 0xdcc1b882710292 0x1e5205ac89106f2 0x1dd40ac816f021a 0x73c006806b013a) (w 0x266c02180ff0416 0x4ec057849d00be 0x7b43ca410982c6 0x1e442be8129046e)) (q (w 0x1c0437d86f10e3e 0x1eac2d18307050a 0x10bc4b780590aa2 0x239c47c821708ee) (w 0x4960b183fb10d6 0x4a43ca82f90785 0x4943748791089a 0x9fc08488ab1492))))) (q (q (q (q (w 0xdcc05a80c304fa 0x256c12e816306e2 0xa3446a83db116e 0x220c466889111a6) (w 0x26041f48548816b 0x8140618108824b 0x266c021820b024a 0x58c09d80af093a)) (q (w 0x23541ed88b712b6 0x233444888d3051a 0x27c22441099106 0x128c2bb857d0aa2) (w 0xbe40c541498336 0x30c094818d0f2a 0x26f41b081490502 0x22ac52485c90726))) (q (q (w 0x1e4402c844d0212 0x1b1439186e90eaa 0x1b7447389a10cd2 0x9c405a842d0dc2) (w 0x233444183fb1182 0x2354448825d02c6 0x211c469825b051a 0x21b41d28040816b)) (q (w 0x3fc15e80b91616 0x1ac29d811f03ae 0x36c17c84630286 0x59c0b487950eea) (w 0x234c42380b50f6e 0x2d614f825b02c6 0x1ac0c3894d0159 0x124c024877507de)))) (q (q (q (w 0x324374844d12d2 0x59c12e81230a26 0x74c3db81810f2a 0x1edc1be83191106) (w 0x126448884703a6 0x277438583f7057d 0xe8c1bb83010dba 0x224443588830562)) (q (w 0x96445b879b015b 0x1e540b3804911aa 0x60412e87b71156 0x224442381d300e6) (w 0x2d414f80498ae6 0x60c015407391a6 0x98c54f402b82fa 0x230400b80af1156))) (q (q (w 0x23bc3ea40b58bae 0x99a05cc4570b4a 0x22ac3ba81b50276 0x1aa42908a830536) (w 0x114c3ab812f0456 0x1edc4cf88e10632 0x230443580ff1336 0x2d42e3823b0bae)) (q (w 0x1e5406d83db116e 0x11bc44183fb0172 0x2d6448802b04e2 0x654084c11d0481) (w 0x24544b441298462 0x2d4035877511c2 0x1edc448846f1106 0x192c05c87950252)))))) (q (q (q (q (q (w 0x2244300862508de 0x57a05ac8cd1106 0xf1c2b7874f0882 0x1a4c1b582010c36) (w 0x6a41b680370422 0x70c17980148293 0x22ac28485210932 0x180400280df0292)) (q (w 0x233410788b70b8e 0x4b419e40058f2a 0xe44045877502de 0x58406180cf0202) (w 0x144cd80ff02ba 0x16466879508ae 0x4f409b82c503dd 0x16ac2dc836b1146))) (q (q (w 0x1ec54286930e9e 0xdb401b821100f2 0x31a01bc0f50352 0x1b6433d87e30826) (w 0xd8c07e83e30cb6 0x12640e187970332 0xdc45585090a42 0x3fc4cd80f3002e)) (q (w 0x21ac002812101b6 0xfec2e386011182 0x83c23887b708ce 0x224445b8377119a) (w 0x1143ca40379106 0x1df4377810d0a9a 0x1afc362815d11da 0x73c1c980f10d82)))) (q (q (q (w 0xfec2e3886b00aa 0xdc441889106ee 0x119c46688b7041e 0xde44884710f6e) (w 0x7bc38d81f1048d 0x151c10c89e50ab6 0x244391857715ba 0x16c00a87750e92)) (q (w 0x171c4558a490a42 0x11b423388cd07f6 0x12fc44884710f6e 0x7ba00ac8d50bc2) (w 0xb0404d84bb0346 0x5740b0841b0842 0x2bc24e899b01fe 0x6ac34040458276))) (q (q (w 0x3940f7405b823a 0x54c087805b02f2 0x16c404d405b8646 0x7ba03cc5e106b6) (w 0x75c072809d13ca 0x57c03c824102f2 0x36c07f80f300b6 0x220c02280150f2a)) (q (w 0x1edc191817d08ce 0x1784423889108e2 0x17a44ca401591aa 0x1e54320845702de) (w 0x5740b0810d013a 0x3403580f10eea 0x5600a85c7039e 0x220c1fd80370bc2))))) (q (q (q (q (w 0xc8c0be8467119a 0x235444884710f6e 0xde4238073016a 0x15ec1c2854b1269) (w 0x19c4cd40458afa 0x19042b6804080cf 0x108c2d68417049a 0xf7c01f4041831a)) (q (w 0x105420b824d0152 0x9040208a9d0846 0x36c07f806703ea 0xcdc50b80d6807f) (w 0x104399803e8083 0x27c062877500ce 0x36c07f8045046e 0x113422984570f2a))) (q (q (w 0xe4c245836100aa 0x1b1439186e9076e 0xac40b186dd11ce 0x22dc10785a906ee) (w 0x2d446a88c110d6 0x233444183fb0476 0x183201fc5c71122 0x1ba447688e7163e)) (q (w 0x1d3a020c7d50dd6 0x504120807b024e 0x5f402d899b005a 0x243413480c0805b) (w 0x105c069810d0482 0x3d401680ff039e 0xb606d85e102fa 0x21340d680bb0035)))) (q (q (q (w 0x4ec24e84d50972 0x103c3ae80d51156 0x239c1b8842f0b3e 0x1bac37489dd11da) (w 0x17841fd896902d2 0x115c3ca80db089a 0x6ca00dc8cd0082 0x6ac0dc80fb0276)) (q (w 0x47c0eb824105ea 0xd2c0848346808b 0x3fc02287750036 0x115c3ca818301b6) (w 0x171c46683f30082 0x6c3ba40459122 0x3940a380c500ea 0x11419080d70482))) (q (q (w 0x36c22680ff0e66 0x10422b87950306 0x22442e388cd07e6 0x6c425c401b8f6e) (w 0x22ac09d849d0162 0x10bc2cf875d01aa 0x1bac37488ed11ce 0x34035877512d2)) (q (w 0xb40c187b70036 0x113422b879501b6 0x171c01f83f30082 0x23544488883119a) (w 0x1cc4238037016a 0xf544f980828037 0xac4216847700da 0x239c47c824f0de2)))))))) (q (q (q (q (q (q (q (w 0x115c2d287410e96 0x11bc4ad888310d6 0x6f201bc89111aa 0xa04063857f0982) (w 0x14b40fd867d0d72 0x1dfc01383990d9a 0x1d54305855715ee 0x268433488ed0d8a)) (q (w 0xac437086d90dba 0x171c460886b06ee 0x17ac448846f1106 0x904537403f84e2) (w 0x22dc09f81890736 0x19c3ba83fd007e 0x220c226844f08a6 0x5c448895b11aa))) (q (q (w 0x1e5406d80ff1336 0x15cc0918b45006e 0xac454b403f82fa 0xfc306874111ce) (w 0x21ac07f899b002e 0x11bc0be88830b8e 0x36c46a85eb1122 0x48c5a280370f2a)) (q (w 0xbd4219403f8ae6 0x105c06984230282 0x11340594041821a 0x1ac3ba83fd0082) (w 0x171c06d803f039e 0x2244237817d1106 0xdc3ca88d50bd6 0xfe2b98123168a)))) (q (q (q (w 0x157401482150735 0xa63238123027e 0x2341a5820d01ad 0xff43ba81870496) (w 0x239c374848d07de 0x48c01488b70562 0xbaa014c6471106 0x22dc2cf813f0aba)) (q (w 0x23b447382b1085e 0xff424686eb0dd2 0xa4035877507e6 0x115c0b380370c8e) (w 0x48c2b985c70c02 0xfc3db84711106 0x1d5447540299122 0x249443640379342))) (q (q (w 0x3ec3998241035a 0xac445b813f0312 0x1edc2388123006e 0x22440c180db01fe) (w 0x7d409e834e806f 0x23f40b483070eea 0xdc22680d1003a 0x763db88910246)) (q (w 0x20a01bc12304c1 0xddc47c824f00da 0xe8c4ee86e908a6 0x5a44b4823b132a) (w 0x1162f5847107fa 0x1143ba806b0039 0xa43ca803711aa 0x21ac441803f0f6e))))) (q (q (q (q (w 0x6c2b985c71122 0x6e14f8073108e 0x76469826d143d 0xd1c1a5811d0485) (w 0x56422284588053 0x1854119856b02c2 0x58201fc49d0486 0xd0c2b883ed07d6)) (q (w 0x49402f8029007e 0x127409d80430416 0x1ac30c402982fa 0x18bc1c384a4807f) (w 0x164215859d0f56 0x2614471862b0cba 0xe447388f907ae 0x1ba437682950df6))) (q (q (w 0xfc3ba8b6d0dd6 0x21ac1a182430426 0x234c12e80e91182 0xfec00e895b11aa) (w 0x1edc0be80eb1106 0xfe2e4889101da 0x10d42be8525087d 0x260c01c87230aa2)) (q (w 0x5bc15686eb0dde 0x3943ba81ef16da 0x21ac11b811f023a 0x10e44183fb1182) (w 0x1ac15b848301fd 0x23e42a8826a808b 0x1bac37485430072 0x1143ba8b6d02de)))) (q (q (q (w 0xfc183820b03e2 0x230443587950086 0x3bc07583fb04ba 0xa452488ab02fa) (w 0xf6c45b80ed0f6e 0x224400e88cd11aa 0xfe44180e911a6 0x34c02dc1cf01fd)) (q (w 0xfc17c846301b6 0x224407687b702fa 0x287a01fc8d301d2 0x211c469803f03a6) (w 0x1e5201fc8910036 0x192c23780b90252 0x2244466860111aa 0x1ac318898880cf))) (q (q (w 0x115c002806d80aa 0xc8c1fd817d0f2a 0xddc466803500ce 0x22442338883116e) (w 0x4340e7869a800b 0x5f4233815d000a 0x1644180670646 0x122c4fa86650dd5)) (q (w 0x1ac020407387f6 0x1e5406d80ff039e 0x1060be844d08ae 0x220c45b800500e5) (w 0x224446680410b8e 0x5f42338014800b 0xc8c31288cd07f6 0x220c01f80670bc2)))))) (q (q (q (q (q (w 0x45c0ae4015908e 0x5c22c839108fa 0x1b3426a8145035a 0xdc41b9849d0276) (w 0x149c1d0842b1156 0x17a42cf851f0a42 0x23b4473860d066a 0x8ec24586eb0dd2)) (q (w 0xc8c00285e1002a 0x21ac46683fb00ce 0x5f42e388831182 0x211c074803f0082) (w 0x16448801b07e6 0x1d0447c82950aad 0x235423785eb0c1a 0x22440028123168a))) (q (q (w 0x3a401f80410b8e 0x224450f88470036 0x1ba2002c29f0036 0x1144249869707ae) (w 0x11bc09583f908aa 0xc5c104401587f6 0x54095845508a2 0xfec23782cd05b2)) (q (w 0xc40c6818a802b 0x16a00bc147015e 0x6e06d80d31336 0x2c2c11783a50309) (w 0x1d407f82bd03de 0x60c035811f03ae 0x1dd43748a828063 0xc6401880ed0a26)))) (q (q (q (w 0x50c00b801b0f6e 0x1e540c180db028e 0x2304435844d002a 0x11bc00282c7108e) (w 0x224446683db116e 0xa2200ac88311aa 0x168c1b8828300be 0x10bc21683170a8e)) (q (w 0x144c1278519014e 0xf5c1ed88b710d6 0x11bc02c8883119a 0x224447c81570f6e) (w 0x5143d7403f91ce 0x1dd418380390c5a 0x1e5402180450686 0x14fc16388c110d6))) (q (q (w 0x5f423780590caa 0xa452481d51156 0x1bac37d803f01d2 0x23e40ab87b712b6) (w 0xf6c45b86e911ce 0x1c8c00283fb108e 0x233400a87910dde 0xa644888d51106)) (q (w 0x118c06d80170035 0x55c3db817d0052 0x1e4437488e711f2 0x141638847002a) (w 0x224446683db116e 0x267a00ac88311aa 0x8940ad80db0d1a 0xd1c1a687950f6e))))) (q (q (q (q (w 0x192c16e802b00ce 0x23341fd801511a6 0x220c00282c7108e 0x287c024401591aa) (w 0x5e423889103a6 0x1e3c22681550081 0x1e5406d81130392 0x155c3aa86f105ba)) (q (w 0x48c0158343060e 0x11bc00282c7108e 0x220c00a801711a6 0x71a00dc89111aa) (w 0x1dd40da88b700d6 0x3b44b4829b0562 0x1b6c378801b0f6e 0x1d5c3a987550d52))) (q (q (w 0xac1a183070aae 0x54091801711a6 0x14163884704e2 0x2354237895b1106) (w 0x53a00ac29f1122 0x28cc183829b0436 0x1bd42f086a90d0e 0x16a42488379116e)) (q (w 0xa3412e87b713ba 0x234c460826d003a 0x220c466829f07f6 0xb344488907089a) (w 0xfcc388879505b2 0x189448d8a9304e2 0x211c4698005058e 0xa7c00b401b802a)))) (q (q (q (w 0x10200bc8d30036 0x60c163844d0196 0x211c00282dd0f2a 0x190403b84c28037) (w 0x344016401d935e 0x239c0ee82b1116e 0x119c23f87d50dd2 0x9e40e7801b003a)) (q (w 0x7bc0878a4503ce 0x75c08e80e5046a 0x220c16383230686 0xb743ca8183002a) (w 0x6e4238005002e 0x147434380850295 0x5a40ed83a30dea 0x51c08080310eea))) (q (q (w 0x113c22980db0286 0x220c460886b089a 0x1edc23888cd0306 0x12743fa829a803b) (w 0x1a6445583150276 0xdcc2f0860913e2 0x10b445b859f06e2 0x239c15880a7085e)) (q (w 0x1bac37486a911da 0x3b400e87d50dea 0x211c43583f304e2 0x171c00a8883058e) (w 0xb743ca82db059e 0x1edc2388005002e 0xa7c44888cd0036 0x6c14f80368037))))))) (q (q (q (q (q (q (w 0x5400b82dd0f2a 0x1614e8005108e 0x5c422b804d1241 0x3d4035808e802b) (w 0x16002889e802f 0xf3a00dc71d0af9 0x11b415f401d88d2 0xa84002402988d2)) (q (w 0xae2278660800b 0x134420589c906d5 0xc62a384c8805b 0x114c1c683b50669) (w 0x117c0f2403787ee 0xfe229844a8073 0x25da004c3730011 0x12245a9404180d6))) (q (q (w 0x10e00283b90262 0x72a024c00114d9 0x13600283d3000e 0x151c09d81ab11e9) (w 0xf6c1868543116e 0x6e202fc3fb08de 0x137c11384b9035e 0x26c44ae86410c2a)) (q (w 0x92413d83b904be 0x3dc45b4067800a 0x27742d481b506e2 0x1edc07684710d4a) (w 0xfec02f88d500ce 0x9ec13a826f02e2 0xee42e187950492 0x220c466889f000a)))) (q (q (q (w 0x28c244860f1482 0xee4021828b051e 0x2244024800501c2 0xf4c0268847000a) (w 0x20ea021c0050002 0x181c182404987b2 0x4e00281310026 0x12ea026c00503d1)) (q (w 0x180409d822303be 0x17e00283b90086 0x220c46683db116d 0x4c02f8049054a) (w 0xa2c0e581c504ea 0x29b41dc8489051e 0x10c30080e10002 0x3442f64049800a))) (q (q (w 0xd9a033c8a313b6 0xc01b839300ae 0x2dc1bb80a5076e 0xac1fd870511ce) (w 0x1ce447686c70de2 0x362015c7310e5e 0x184c05180f500ce 0xde00280e10c1e)) (q (w 0x211441f802b0bcd 0xa942ac88371082 0xae00280010b7e 0x19e076816b06bd) (w 0x6d431b87050061 0x12540dc84670dd2 0x115c03680150406 0xdc3ca830502e2))))) (q (q (q (q (w 0xfec1bb80670f6e 0x235446688b7006a 0x17c0158883108e 0x9d416380130c9e) (w 0x28c24483f3038a 0x72c145860f051e 0x3840008a6d0772 0x12402186010942)) (q (w 0x141e24013800a 0x14403481c28057 0x9240ec81ee8063 0xe6c011843b034e) (w 0x92201ac005001a 0x1a40e080230356 0xf1401a80510062 0x141454023800a))) (q (q (w 0xd6002828e8063 0x33201bc0050265 0x1406e4043800a 0x17e00282768093) (w 0x9d2036c005033d 0x144a24073800a 0x1de002823880eb 0x81a03cc0050885)) (q (w 0x14124407b800a 0x22e0028118810b 0x942046c00509a5 0x14168408f800a) (w 0x27600285788137 0xd5a04fc00502c9 0x1412940a3800a 0x29e0028254814b)))) (q (q (q (w 0xbfa054c0050565 0x142e940af800a 0x2ce00285ec8163 0x38205ac0050be5) (w 0x140fe40b9800a 0x30600283d28177 0x82061c00504ad 0x140004021800a)) (q (w 0x31600283b28003 0x692025c0050095 0x1408540c7800a 0x33600281c08197) (w 0x39a049c0050125 0x1400840cf800a 0x1600280e28023 0x27e2068c07303dd))) (q (q (w 0xa9446640d382da 0xa9444840d5908a 0x12b206cc83901af 0x12402840db8952) (w 0x31c01840438086 0x147c06d40318092 0x36e4bb87748093 0x245402c40dd80aa)) (q (w 0x31c01a40598926 0x2d605a80b900a2 0x7e55b801f065d 0x22aa06cc00101b1) (w 0x22203ec01300fa 0x8740dd83990d0e 0x5dc1fe86e10ebe 0xac41bb84e10132)))))) (q (q (q (q (q (w 0x114422a830f1106 0x230424c80b708de 0x211c186879502e2 0x32406c87b701da) (w 0x5c403e87b701da 0x211c18680af0f2a 0x2d2044c0d9000e 0x5ec2668a0d010a)) (q (w 0x41c1f7877505be 0x220c08186e90926 0x211c0b8830d0112 0x2e405780070f2a) (w 0x30400980d908de 0x1e5422b81908113 0x36401d8b548133 0x2040e680ba8077))) (q (q (w 0x1fc398831311da 0x179c52380c300de 0x175c42088470bc6 0x12fc05b80d908de) (w 0x4c2e285eb0932 0x1f4044803b00ff 0x1cc058403b81aa 0x624067808503de)) (q (w 0xf341c14081827e 0x157c11e840b0936 0x150c49182130356 0xff4163808500b2) (w 0x343ba80b51106 0xc3409f808105be 0x1e5442388b702e2 0xec23780af000e)))) (q (q (q (w 0x4d4060801301b2 0x23a044c0d90182 0x4fc0c480cf01a2 0x7ac02687a2811f) (w 0x3402883bd01f2 0x4c05c808f00d2 0x1e0c1de80c28193 0xa94420883f0192)) (q (w 0x1dd2064c013016e 0x23c0358883020e 0x2d443aa86f10132 0x11bc0648847116e) (w 0x2242e280d501b2 0x299a01dc03b00fa 0x36401d80c1000e 0x211c00388488113))) (q (q (w 0x20c00488368133 0x1bc41d880b900fe 0x11342e085eb0e72 0x1cc447680bb089e) (w 0x291c10f85d7056a 0x13d4061846f00de 0xa8c4238841107a 0x22406c80b70076)) (q (w 0x63c46640098026 0x2600080088077 0x36406080071105 0x12941b181d080df) (w 0x16442ce87ab0afa 0x23e4391892f08d6 0x1bac37486ef0df6 0x7e424980590aa2))))) (q (q (q (q (w 0x1bc1fd84ef0066 0x2bc460879502e2 0x1894060807d000e 0x242b9846f0bae) (w 0x36404c830d016e 0x2a7c3ac81d48067 0x114c4768723004e 0x1cc439b8659089e)) (q (w 0x13b4523809f1082 0x11bc2eb82a50652 0x148405c80b70bd6 0x2cc023836e804f) (w 0x3342dd844d0eea 0xb1c038866b1356 0x4bc3ca88ed0de2 0xc3419c87510eaa))) (q (q (w 0x1484013884716a2 0x11bc2eb807d0b8a 0x2406c80130bd6 0x3ea004ca6d0066) (w 0x40044027832e 0x45404d4009838a 0x2d4021805100f2 0x43d140338062)) (q (w 0x11e00088468087 0x2b202cc01300c1 0x714027879508e2 0x1c3db80ed015e) (w 0x16425f80d70f36 0x220a027c0090182 0x1c3db81c500ce 0x13e060804f01ae)))) (q (q (q (w 0x235405385371361 0x228c28d40618012 0x32c0f78095034e 0xd4079800d00e6) (w 0x1be05a80b1013a 0x8a41cd802f1335 0x1dd40bd82df008a 0x1840578237048a)) (q (w 0xbe009800700ea 0xd8422680bf0845 0xe5c1db84950a8e 0x239c38289850de2) (w 0xfec35886b30d6a 0x1eac00d404586ee 0x29cc1d183010e0a 0xcc414982950612))) (q (q (w 0x84c193802f008a 0xfec03782c7010a 0xec26e88830a12 0x7143ca817100c2) (w 0x1d446a80af0116 0x13c06b879b000e 0x16405b84bf065a 0x6e00480130182)) (q (w 0xe4005847d0149 0x14dc321808d017a 0xafc01484a68017 0x266c06381c2805f) (w 0xdec00a403981e6 0x12c037403b88da 0xdc026805a808b 0x119c051403782ea))))))))) (q (q (q (q (q (q (w 0x7243ba817313ba 0x24c19381e3002e 0x142400488d501ea 0x3e44cd80390062) (w 0x4c441803701d2 0xac448e82be802f 0x19c4a883a3003e 0x1264076816b08e2)) (q (w 0x220c27084bf0f36 0x3a402040398012 0x18344b681f70eea 0x1c3447689a10de2) (w 0x7400f82bf0e0e 0x115c01d81710326 0x5c0228795058e 0x126405b80390f6e))) (q (q (w 0x12fc3cd801b0b8a 0xddc02c84e111aa 0xa9405c80d71106 0xb200bc1c50012) (w 0xdc09c87a90fce 0x1dc07c809b0356 0x1a400680b500a2 0x4fc2ae808f00aa)) (q (w 0x6e00985e10172 0x15a40d58b09037d 0x760498037064e 0x2ac028805f0065) (w 0x277a00fc069001a 0x21443db837101da 0x5cc1fe81b1006e 0x1443ba802b01f2)))) (q (q (q (w 0x23c034800d00d6 0x22dc441813f11aa 0x2406b82a5002e 0x5440d680528057) (w 0x5407f803306e2 0x279401884671336 0x62406781ef00e6 0x178400588d3003e)) (q (w 0x157409f80b90bbe 0xcb400b88b711aa 0xa94015879501ae 0x26a4428400b8012) (w 0x8c00681b10342 0x157409f86430102 0x234c2e281fe802b 0x1edc0768471002a))) (q (q (w 0xac3ca81710016 0x5c45b88d51156 0x4c00482a501ae 0x2b743f481d08017) (w 0x239c39182cb085e 0x1ba437786fb11da 0x5ac17083a30dd6 0xbec2ef80ed08e2)) (q (w 0x562e283fb0a42 0x193c00a801d0f6d 0x2dc19680af11a6 0x22dc46a88ab1182) (w 0x292406b88cd002e 0x4c152800b1106 0x6414240158012 0x16542d188710236))))) (q (q (q (q (w 0x10bc08283650d4a 0x1c8c0a6823f0b36 0x1a1c37d88e7130a 0x1bac37486ed0dde) (w 0xb841d183010dea 0x177c076830b08e2 0x37200cc17107f6 0x133405a401d836e)) (q (w 0x24241ad8775010a 0xebc22a85231362 0x5c45b88d51156 0x7e00980090172) (w 0x188437d81990091 0xe3404286c1006a 0x8e233842906b6 0x2b2402a805701b5))) (q (q (w 0x235445583650046 0x8e009800901d2 0x26f41a984a3083d 0x239c4c287230856) (w 0x1bb4377805d0df6 0xdcc04386eb0dd2 0x19b41cc865b077e 0x8c1d383ab0776)) (q (w 0x5c45b844d08a2 0x7c0b883fb0bbe 0x2dc46080190f6e 0x22c455819311a6) (w 0x1e5446a80b9065a 0x23344418a49002a 0xa9407580ef0016 0x8e004801301ae)))) (q (q (q (w 0x22ac1b2801d10e9 0xfec24a86ed130a 0x25c012401d8026 0x147c05a83e1035a) (w 0x1740698909058e 0xb22015c32d00aa 0x34c14b80a10442 0xb7c4bb402d848a)) (q (w 0x92018c0130172 0xac05a83e106fe 0x242401682c70a3e 0x19b4018877501a6) (w 0x1c8c00e83a7086a 0x1bd437786b70cea 0x3ac14a8023092a 0x22dc19680e901de))) (q (q (w 0x5c41fd80b9002e 0x643db819311a6 0x220c52480150f2a 0x22ac06b800b119a) (w 0x4c15280b71182 0x16ec58080b2803b 0x4c06680b10c42 0x119c12289828047)) (q (w 0x2440df855b0eea 0x22dc46a832d0426 0xae00488cd002e 0x6b40068aa70049) (w 0x2d406280231336 0x1c4c0158085019a 0x741d183010d22 0x234c00c87b7003e)))))) (q (q (q (q (q (w 0x1e5404581710326 0x220c52483fb002a 0xcb405c800b119a 0x178445588c1016e) (w 0x177c46a8017116e 0x2400982a501ae 0x9a005c2a5113e 0x31c0f78051034e)) (q (w 0x36039805f0196 0x2400580011095 0x40058836802b 0x1ac2388a34802f) (w 0x66005808f0036 0x3a407680370085 0x126455b80290e7e 0x1c41a8019107e))) (q (q (w 0xef441e8845001e 0x2dc00980090016 0x1cc437d800f0132 0x1bc4363872f0e0a) (w 0x2c41e803d0e72 0x66009801507e6 0xc55b83f1005d 0x442001c0090932)) (q (w 0x19042cc809b08ce 0x14403d82c70572 0x6b4063800d0022 0x33c07d839b03de) (w 0x62409f85e10aba 0x1ac0458003107e 0x3c00388350172 0x1e0c22b83bd107a)))) (q (q (q (w 0x2c422876302fe 0x643c185f90026 0x1bec47387050d8e 0xf4398872f0e72) (w 0x2dc41e8099077a 0x2c00a800f07e6 0x2c02380010026 0xd94345806c8007)) (q (w 0x18c1c48863007e 0x1413240078a42 0x3cc19381ab018e 0x2c01b8093144a) (w 0xd5443840058bc2 0x262e084f906ca 0x2a40038005107d 0x1c142e080b70242))) (q (q (w 0x23b456e81f30432 0x1cdc39185770a8e 0xa643d184f907f6 0x148439c86c70012) (w 0x1cc437d872f11ce 0x20e441e884100ca 0x82002c0130016 0x7cc002878308ae)) (q (w 0x1c8c56e85770432 0x1cc439b86fb11da 0xc9432780650a42 0x20e441e88410132) (w 0x13e41fd85730016 0x541f980170006 0x2c02380010026 0x4005883a8007))))) (q (w 0x8a6d0006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u106 (R u76 Z2253 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2262 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2264 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2265 76) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2723896 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),Z2031,Z3158⟩,⟨⟨(R Z298 u69 69),(R Z4110 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1313,(R (R Z2429 u107 107) u112 112),Z3449⟩,⟨Z618,Z1546,Z2674,Z3782⟩,⟨(R u76 Z814 76),(R (R Z1812 u100 100) u107 107),Z2890,Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4041 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1145 21),(R u108 (R u106 Z2158 106) 108),(R Z3209 u122 122)⟩,⟨⟨Z378,(R Z4139 u112 112),Z378,Z378⟩,(R u28 (R u27 Z1398 27) 28),Z2541,Z3563⟩,⟨Z671,Z1588,Z2764,Z3828⟩,⟨Z920,(R u101 Z1892 101),(R u57 Z2925 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4073,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1198,(R u101 Z2311 101),Z3263⟩,⟨⟨Z455,(R Z4156 u124 124),Z455,Z455⟩,(R u85 Z1490 85),Z2595,Z3653⟩,⟨Z719,Z1648,Z2802,Z3873⟩,⟨Z969,(R u101 Z1937 101),(R u57 Z2948 57),Z3983⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,Z1225,(R u106 Z2373 106),Z3329⟩,⟨(R u106 (R u76 Z501 76) 106),Z1521,Z2650,Z3724⟩,⟨Z775,Z1712,Z2840,Z3901⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u121 Z3036 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R (R Z2059 u100 100) u112 112),(R Z3179 u64 64)⟩,⟨⟨(R Z323 u5 5),(R (R Z4124 u107 107) u112 112),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1337 u92 92) u122 122),Z2450,Z3491⟩,⟨(R Z642 u5 5),(R u27 Z1554 27),(R (R Z2694 u100 100) u124 124),Z3787⟩,⟨Z830,Z1824,Z2909,(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2188,(R Z3233 u64 64)⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,(R u28 Z1407 28),Z2564,Z3579⟩,⟨Z684,(R Z1600 u91 91),Z2768,Z3833⟩,⟨Z925,(R u101 Z1898 101),(R u121 Z2935 121),(R Z3969 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R u101 Z2322 101),Z3305⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4160,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,Z1503,Z2619,Z3661⟩,⟨Z724,Z1656,Z2811,Z3877⟩,⟨(R Z988 u91 91),(R u101 Z1941 101),(R u57 Z2955 57),Z3990⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4096,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1231,Z2383,Z3339⟩,⟨Z512,Z1532,Z2655,Z3758⟩,⟨Z786,(R u106 Z1755 106),Z2850,(R Z3906 u100 100)⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),Z3105,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4031 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u57 Z2076 57),Z3183⟩,⟨⟨Z334,(R (R Z4130 u107 107) u124 124),Z334,Z334⟩,(R u28 (R u27 Z1344 27) 28),(R Z2459 u64 64),Z3517⟩,⟨Z648,(R u27 Z1565 27),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1842 u44 44),(R u57 Z2915 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4049,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R Z2194 u44 44),Z3239⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R u21 Z1452 21),Z2580,Z3614⟩,⟨Z696,(R Z1630 u64 64),Z2776,Z3859⟩,⟨Z932,(R u37 Z1908 37),(R u121 Z2939 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,Z2333,Z3317⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,Z1510,Z2642,Z3668⟩,⟨Z759,(R u37 (R u1 Z1666 1) 37),Z2815,Z3882⟩,⟨Z1027,(R u37 Z1960 37),(R u57 Z3002 57),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 (R u27 Z1239 27) 57),Z2389,Z3380⟩,⟨(R u76 Z539 76),Z1538,Z2660,Z3762⟩,⟨Z793,Z1765,Z2856,Z3913⟩,⟨Z1076,Z2016,(R u57 Z3117 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R u108 (R u106 Z2145 106) 108),Z3204⟩,⟨⟨Z345,(R Z4134 u112 112),Z345,Z345⟩,(R u27 Z1358 27),(R u57 Z2490 57),Z3524⟩,⟨(R Z666 u69 69),(R u27 Z1572 27),(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3960⟩⟩,⟨⟨⟨Z88,(R Z4069 u107 107),Z88,Z88⟩,Z1191,(R u37 Z2285 37),Z3259⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1481 85),(R Z2589 u122 122),Z3620⟩,⟨Z707,Z1641,Z2794,Z3863⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),(R u121 Z2943 121),Z3979⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,Z1221,(R Z2354 u42 42),Z3322⟩,⟨(R u76 Z497 76),Z1517,Z2646,Z3718⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),Z2830,Z3896⟩,⟨(R Z1037 u92 92),(R u37 Z1974 37),(R u57 (R u27 Z3012 27) 57),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z290,(R (R Z4105 u100 100) u112 112),Z290,Z290⟩,(R u121 Z1280 121),Z2399,Z3412⟩,⟨(R u108 (R u76 Z600 76) 108),Z1542,Z2664,Z3775⟩,⟨Z806,Z1774,(R Z2883 u64 64),Z3917⟩,⟨(R u21 Z1081 21),Z2023,(R u121 Z3138 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4024 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),Z2047,Z3167⟩,⟨⟨Z300,(R (R Z4111 u100 100) u124 124),Z300,Z300⟩,Z1319,(R (R Z2430 u107 107) u112 112),Z3452⟩,⟨Z619,Z1548,Z2677,Z3783⟩,⟨(R u76 Z815 76),(R (R Z1813 u100 100) u107 107),Z2902,Z3946⟩⟩,⟨⟨⟨Z61,Z4042,Z61,Z61⟩,(R u85 Z1156 85),(R (R u106 Z2168 106) u122 122),(R Z3210 u122 122)⟩,⟨⟨Z379,(R Z4140 u112 112),Z379,Z379⟩,(R u28 (R u27 Z1399 27) 28),Z2560,Z3570⟩,⟨Z674,Z1589,Z2765,Z3829⟩,⟨Z922,(R u101 Z1894 101),(R u57 Z2926 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R u101 Z2316 101),Z3292⟩,⟨⟨Z459,(R Z4157 u124 124),Z459,Z459⟩,(R u85 Z1493 85),Z2615,Z3654⟩,⟨Z720,(R Z1653 u92 92),Z2803,Z3874⟩,⟨Z972,(R u101 Z1938 101),(R u57 Z2950 57),Z3984⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4093,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1226,(R u106 Z2374 106),Z3330⟩,⟨Z502,Z1527,Z2651,Z3737⟩,⟨Z777,Z1724,Z2841,Z3903⟩,⟨(R u85 Z1060 85),(R u101 Z1988 101),(R (R (R Z3050 u91 91) u107 107) u124 124),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R (R Z2062 u100 100) u112 112),(R Z3180 u64 64)⟩,⟨⟨Z331,(R Z4125 u107 107),Z331,Z331⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3496⟩,⟨(R Z644 u5 5),(R u27 Z1559 27),(R (R Z2698 u100 100) u124 124),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),Z1828,Z2910,(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R Z2191 u44 44),(R Z3234 u64 64)⟩,⟨⟨Z403,(R Z4145 u124 124),Z403,Z403⟩,(R u28 Z1409 28),Z2565,Z3598⟩,⟨Z687,(R Z1605 u91 91),Z2770,Z3835⟩,⟨Z926,(R u101 Z1901 101),(R u121 Z2936 121),(R Z3971 u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,Z2325,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u76 Z486 76),Z4161,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1504,Z2621,Z3663⟩,⟨Z746,(R Z1657 u92 92),Z2812,Z3878⟩,⟨Z989,Z1957,Z2999,Z3991⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4097 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1233,Z2385,Z3341⟩,⟨(R u27 Z528 27),Z1533,Z2657,Z3759⟩,⟨Z787,(R u106 Z1756 106),Z2851,(R Z3909 u112 112)⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z3106 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u57 Z2080 57),(R Z3184 u64 64)⟩,⟨⟨Z335,(R Z4131 u107 107),Z335,Z335⟩,(R u28 (R u27 Z1346 27) 28),(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨Z650,(R u27 Z1566 27),(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1843 u44 44),(R u57 Z2916 57),Z3957⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R Z2195 u44 44),Z3240⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1456 21),Z2583,Z3616⟩,⟨Z697,Z1634,Z2790,Z3860⟩,⟨Z934,(R u37 Z1910 37),(R u121 Z2940 121),Z3976⟩⟩,⟨⟨⟨Z139,(R Z4084 u107 107),Z139,Z139⟩,Z1218,Z2343,Z3318⟩,⟨⟨(R u106 Z492 106),(R Z4165 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1513,Z2643,Z3670⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),Z2823,Z3883⟩,⟨Z1028,(R u37 Z1961 37),(R u57 (R u27 Z3003 27) 57),(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z284,Z4101,Z284,Z284⟩,(R u57 Z1245 57),Z2390,Z3390⟩,⟨(R u76 Z543 76),Z1539,Z2661,Z3763⟩,⟨Z797,Z1770,Z2859,Z3914⟩,⟨(R u21 Z1077 21),Z2017,(R u57 Z3118 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1141 21),(R u108 (R u106 Z2147 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z346,(R Z4136 u112 112),Z346,Z346⟩,(R u27 Z1367 27),Z2511,Z3525⟩,⟨(R Z668 u69 69),Z1582,(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z901,(R u101 Z1889 101),(R u57 Z2922 57),Z3961⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4070 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,Z2299,Z3260⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1482 85),(R Z2591 u122 122),Z3632⟩,⟨Z711,Z1642,Z2796,Z3864⟩,⟨(R u27 Z956 27),(R u101 Z1933 101),(R u121 Z2944 121),Z3980⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,Z1222,(R u106 Z2361 106),Z3325⟩,⟨(R u106 (R u76 Z498 76) 106),Z1518,Z2647,Z3719⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z2832,Z3898⟩,⟨(R Z1039 u92 92),Z1983,(R u57 Z3013 57),Z4001⟩⟩,⟨⟨⟨Z291,(R Z4106 u100 100),Z291,Z291⟩,Z1288,Z2401,Z3415⟩,⟨(R u108 (R u76 Z604 76) 108),Z1543,Z2665,Z3776⟩,⟨(R u76 Z808 76),Z1782,(R Z2884 u64 64),Z3940⟩,⟨(R u21 Z1083 21),Z2028,(R u121 Z3143 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4025 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z2053,Z3175⟩,⟨⟨Z308,(R Z4112 u100 100),Z308,Z308⟩,Z1322,Z2439,Z3458⟩,⟨Z621,Z1550,Z2680,Z3784⟩,⟨Z817,Z1821,Z2907,Z3947⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),Z2181,Z3211⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R u28 (R u27 Z1401 27) 28),Z2562,Z3572⟩,⟨Z675,Z1595,Z2766,Z3830⟩,⟨Z923,(R u101 Z1895 101),(R u57 Z2928 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,(R u101 Z2317 101),Z3294⟩,⟨⟨Z476,Z4158,Z476,Z476⟩,Z1496,Z2616,Z3656⟩,⟨Z721,(R Z1654 u92 92),Z2804,Z3875⟩,⟨Z981,(R u101 Z1939 101),(R u57 Z2951 57),Z3987⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4094,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1227,(R Z2379 u112 112),Z3331⟩,⟨(R u106 Z504 106),Z1529,Z2652,Z3746⟩,⟨Z779,Z1728,Z2842,Z3904⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u28 Z3067 28),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R (R Z2063 u100 100) u112 112),(R Z3181 u64 64)⟩,⟨⟨Z332,(R Z4128 u107 107),Z332,Z332⟩,(R Z1339 u122 122),(R Z2457 u44 44),Z3500⟩,⟨Z645,(R u27 Z1560 27),(R (R Z2699 u100 100) u124 124),Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1839 u44 44),Z2911,Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),(R Z2192 u44 44),(R Z3235 u64 64)⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,Z1447,Z2567,Z3604⟩,⟨Z694,Z1606,Z2771,Z3854⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4079 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,Z2329,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u76 Z488 76),(R Z4162 u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1506,Z2626,Z3665⟩,⟨Z747,(R Z1658 u92 92),Z2813,Z3880⟩,⟨Z1016,Z1958,(R u57 Z3000 57),Z3992⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4098 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1234,Z2387,Z3351⟩,⟨(R u27 Z531 27),Z1536,Z2658,Z3760⟩,⟨Z791,(R u106 Z1758 106),Z2852,Z3910⟩,⟨(R u85 Z1069 85),(R u101 Z2000 101),(R u57 Z3111 57),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4033,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3199⟩,⟨⟨Z343,(R Z4132 u107 107),Z343,Z343⟩,(R u28 (R u27 Z1347 27) 28),(R (R Z2461 u44 44) u64 64),Z3521⟩,⟨Z656,(R u27 Z1570 27),(R u37 (R u21 Z2720 21) 37),Z3821⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1844 u44 44),(R u57 Z2917 57),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,Z2196,Z3242⟩,⟨⟨Z429,Z4150,Z429,Z429⟩,(R u85 Z1475 85),Z2586,Z3618⟩,⟨Z703,Z1635,Z2792,Z3861⟩,⟨Z936,(R u37 Z1911 37),(R u121 Z2941 121),Z3977⟩⟩,⟨⟨⟨Z141,(R Z4085 u112 112),Z141,Z141⟩,Z1219,Z2344,Z3319⟩,⟨⟨(R u106 Z495 106),(R Z4166 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1514,Z2644,Z3680⟩,⟨Z762,(R u37 (R u1 Z1677 1) 37),Z2824,Z3885⟩,⟨Z1031,(R u37 Z1970 37),(R u57 Z3010 57),(R Z3998 u107 107)⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,(R u121 Z1268 121),Z2392,Z3399⟩,⟨(R (R Z564 u91 91) u107 107),Z1540,Z2662,Z3764⟩,⟨(R u76 Z804 76),Z1771,Z2862,(R Z3915 u124 124)⟩,⟨(R u21 Z1078 21),Z2019,(R u121 Z3132 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4038 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1142 21),(R u108 (R u106 Z2154 106) 108),(R Z3206 u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4137 u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 (R u27 Z1395 27) 28),(R u121 Z2516 121),Z3545⟩,⟨(R Z669 u69 69),Z1583,(R u101 (R u85 Z2746 85) 101),Z3826⟩,⟨Z903,(R u101 Z1890 101),(R u57 Z2923 57),Z3962⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4071,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,(R u101 Z2304 101),Z3261⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1487 85),(R Z2592 u122 122),Z3635⟩,⟨Z717,Z1646,Z2797,Z3866⟩,⟨Z959,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122),Z3981⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4089,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1223,(R u106 Z2362 106),Z3327⟩,⟨(R u76 Z499 76),Z1519,Z2648,Z3721⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),Z2837,Z3899⟩,⟨(R Z1040 u92 92),(R u101 Z1985 101),(R u57 (R u27 Z3014 27) 57),Z4002⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4107 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u28 Z1302 28),Z2424,Z3420⟩,⟨(R u108 (R u76 Z609 76) 108),Z1544,Z2666,Z3778⟩,⟨(R u76 Z809 76),Z1785,(R Z2885 u64 64),Z3942⟩,⟨(R u21 Z1085 21),Z2029,(R u121 Z3144 121),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R (R Z2058 u100 100) u112 112),Z3178⟩,⟨⟨Z309,(R Z4113 u100 100),Z309,Z309⟩,(R (R Z1336 u92 92) u122 122),Z2444,Z3467⟩,⟨Z622,Z1553,Z2686,Z3786⟩,⟨(R u76 Z820 76),Z1822,Z2908,Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2185,(R Z3232 u64 64)⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u28 (R u27 Z1403 27) 28),Z2563,Z3577⟩,⟨Z681,Z1599,Z2767,Z3831⟩,⟨Z924,(R u101 Z1896 101),(R u57 Z2929 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4076 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1203,(R u101 Z2320 101),Z3299⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4159,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1500,Z2618,Z3658⟩,⟨Z723,(R Z1655 u92 92),Z2806,Z3876⟩,⟨(R Z983 u91 91),(R u101 Z1940 101),(R u57 Z2953 57),Z3988⟩⟩,⟨⟨⟨Z179,Z4095,Z179,Z179⟩,Z1228,Z2382,Z3337⟩,⟨(R u106 Z505 106),Z1530,Z2653,Z3756⟩,⟨Z781,(R Z1737 u42 42),Z2849,Z3905⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),(R (R Z3073 u44 44) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),Z2064,(R Z3182 u64 64)⟩,⟨⟨Z333,(R Z4129 u107 107),Z333,Z333⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3505⟩,⟨Z647,Z1563,(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1840 u44 44),(R u57 Z2914 57),Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),(R Z2193 u44 44),(R Z3236 u64 64)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R u21 Z1449 21),Z2571,Z3613⟩,⟨Z695,Z1620,Z2773,Z3858⟩,⟨Z929,Z1905,(R u121 Z2938 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4080 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,Z2332,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4163,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1507,Z2641,Z3666⟩,⟨Z749,Z1659,Z2814,Z3881⟩,⟨Z1018,(R u37 Z1959 37),(R u57 Z3001 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨Z258,Z4099,Z258,Z258⟩,Z1235,Z2388,Z3352⟩,⟨(R u27 Z532 27),Z1537,Z2659,Z3761⟩,⟨Z792,(R Z1761 u100 100),Z2855,Z3911⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u57 Z3112 57),(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z3200⟩,⟨⟨Z344,(R Z4133 u112 112),Z344,Z344⟩,(R u28 (R u27 Z1349 27) 28),Z2488,Z3522⟩,⟨Z657,(R u27 Z1571 27),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),(R u57 Z2919 57),Z3959⟩⟩,⟨⟨⟨Z87,(R Z4067 u100 100),Z87,Z87⟩,Z1182,Z2276,Z3258⟩,⟨⟨(R u65 Z437 65),(R Z4151 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1478 85),(R Z2588 u122 122),Z3619⟩,⟨Z706,Z1636,Z2793,Z3862⟩,⟨(R u27 Z945 27),(R u37 Z1915 37),(R u121 Z2942 121),(R Z3978 u124 124)⟩⟩,⟨⟨⟨Z154,(R Z4086 u112 112),Z154,Z154⟩,Z1220,Z2345,Z3321⟩,⟨⟨(R u76 Z496 76),Z4167,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1516,Z2645,Z3716⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),Z2829,Z3886⟩,⟨(R Z1036 u92 92),(R u37 Z1971 37),(R u57 Z3011 57),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z288,(R (R Z4104 u100 100) u107 107),Z288,Z288⟩,(R u121 Z1271 121),Z2394,Z3403⟩,⟨(R u108 (R u76 Z598 76) 108),Z1541,Z2663,Z3773⟩,⟨Z805,Z1773,(R Z2880 u64 64),Z3916⟩,⟨(R u21 Z1080 21),Z2022,(R u121 Z3137 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4040 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u108 (R u106 Z2156 106) 108),(R Z3207 u122 122)⟩,⟨⟨Z370,(R (R Z4138 u112 112) u124 124),Z370,Z370⟩,(R u28 (R u27 Z1396 27) 28),Z2537,Z3551⟩,⟨(R Z670 u69 69),Z1587,Z2753,Z3827⟩,⟨Z904,(R u101 Z1891 101),(R u57 Z2924 57),Z3963⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1197,(R u101 Z2310 101),Z3262⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1488 85),Z2594,Z3652⟩,⟨Z718,Z1647,Z2798,Z3868⟩,⟨Z968,(R u101 Z1935 101),(R u57 Z2947 57),Z3982⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4090,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1224,(R u106 Z2372 106),Z3328⟩,⟨(R u106 (R u76 Z500 76) 106),Z1520,Z2649,Z3722⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),Z2839,Z3900⟩,⟨(R Z1041 u92 92),(R u101 Z1986 101),(R u57 (R u27 Z3015 27) 57),Z4003⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4109 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1304 28),Z2428,Z3446⟩,⟨(R (R u76 Z612 76) u92 92),Z1545,Z2667,Z3780⟩,⟨Z811,Z1810,Z2889,Z3943⟩,⟨(R u21 Z1086 21),Z2030,Z3155,Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
