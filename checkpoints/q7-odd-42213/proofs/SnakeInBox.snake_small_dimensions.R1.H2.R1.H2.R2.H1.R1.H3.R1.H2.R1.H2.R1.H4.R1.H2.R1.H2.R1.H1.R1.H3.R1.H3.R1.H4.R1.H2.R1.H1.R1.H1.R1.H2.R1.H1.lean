import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 136353804124246) (lf 141838207991812) (lf 141838207991812)) (lf 8560081976655523119240) (lf 5302181903) (lf 16712130743)) (node (lf 9961593105864873598982) (lf 3691421747) (lf 53332287348761) (lf 3227943)) (node (lf 118208171532435) (lf 12550824091) (lf 1044961022799544484) (lf 3228003)) (node (lf 106113677910169) (lf 125907571875973) (lf 139104396091565) (lf 92369446043676))) (node (node (node (lf 10000375941) (lf 138554572243056) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 53331750363153) (lf 139105000063164)) (node (lf 7674638256168252833928) (lf 11363716799950764670996) (lf 16846119067) (lf 3326257)) (node (lf 10268893321) (lf 106115557187741) (lf 1908841) (lf 3211631)) (node (lf 29139809902597) (lf 118210990497927) (lf 7584194609) (lf 126454441230366))) (node (node (lf 11208302727) (lf 11745419407) (lf 1728595) (lf 3162371)) (node (lf 10182836931262867980292) (lf 12953510069) (lf 122610245099679) (lf 3408193)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 66528037642313) (lf 3187075)) (node (lf 1026919682362613892) (lf 128106595131529) (lf 974899) (lf 125356405981236))) (node (node (lf 84122371432583) (lf 132503030849705) (lf 48934106488855) (lf 3244301)) (node (lf 30238650343447) (lf 12953395353) (lf 6913040483) (lf 3342667)) (node (lf 1318945) (lf 4362592305) (lf 136904835899561) (lf 138548129792016)) (node (lf 127005875364007) (lf 7315529805) (lf 1126035161941164210) (lf 126456722931776)))) (node (node (node (node (lf 9798992004) (lf 131956428636256) (lf 9798992004) (lf 9798992004)) (lf 1532077) (lf 16040730831) (lf 2039929)) (node (lf 113810124972175) (lf 3691405331) (lf 66526963769417) (lf 3457321)) (node (lf 118209782145159) (lf 35738222026781) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 123708011454623) (lf 1630279) (lf 1135039063399170220) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 123709085573265) (lf 8389599345)) (node (lf 12013707411) (lf 103915996881045) (lf 12839492372788972978204) (lf 3506485)) (node (lf 10404369013426501148690) (lf 139100906021021) (lf 57731273498665) (lf 3342703)) (node (lf 55528894275589) (lf 127008023044231) (lf 1085498367919587536) (lf 105564391079976))) (node (node (lf 11208417415) (lf 1450033) (lf 1761491) (lf 3252619)) (node (lf 10537345173) (lf 12953510057) (lf 1843297) (lf 3227973)) (node (lf 846763051944411276) (lf 34638307647519) (lf 132506789404901) (lf 3178881)) (node (lf 56628003282983) (lf 1044945627757707400) (lf 811059) (lf 109963377180726))) (node (node (lf 110510650499205) (lf 106114751766697) (lf 103367511432038939215151126) (lf 3277077)) (node (lf 47832447000599) (lf 864791196094234776) (lf 1876069) (lf 3490135)) (node (lf 18144022437905) (lf 12953460897) (lf 132506789159081) (lf 98966247473176)) (node (lf 1384489) (lf 14027432133) (lf 8389566565) (lf 1572928)))) (node (node (node (node (lf 1409392645) (lf 126459138850916) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 13893165199) (lf 8255135803)) (node (lf 1187857) (lf 1482805) (lf 1794139) (lf 3244331)) (node (lf 18143619768341) (lf 35738221977629) (lf 128108608413863) (lf 3539303)) (node (lf 123708011454621) (lf 56630687948871) (lf 1648379043718479918) (lf 136349911810076))) (node (node (lf 1543577607) (lf 7449485359) (lf 132506252353741) (lf 8389533761)) (node (lf 1220629) (lf 34638307581975) (lf 53332690001951) (lf 3473719)) (node (lf 120409073901723) (lf 106115557073053) (lf 66527500755017) (lf 3252619)) (node (lf 125905424130181) (lf 1646665) (lf 1085498367650955440) (lf 125355600674856))) (node (node (lf 22541666164743) (lf 35737416605737) (lf 14430134419) (lf 3326211)) (node (lf 12147990677) (lf 16711606441) (lf 123710025113761) (lf 3342663)) (node (lf 86441664369572614550798358) (lf 106115691372719) (lf 132506789404873) (lf 86871082516496)) (node (lf 56628540203047) (lf 745549) (lf 2023651) (lf 126456051843126))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 1108007568553951430) (lf 3473689)) (node (lf 84023517438318590189256710) (lf 1116998272919339160) (lf 107598678058756990325784612) (lf 3162463)) (node (lf 35736342732825) (lf 55530236715013) (lf 1941613) (lf 117657945423896)) (node (lf 26940786647049) (lf 15906480269) (lf 8121147495) (lf 131954818023496)))) (node (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 53331750412361) (lf 138555311210682)) (node (lf 7674566190327676371080) (lf 11363464594523139899412) (lf 6376087579) (lf 3178801)) (node (lf 10330573011789929414664) (lf 68723570810925) (lf 8781695141208057757862) (lf 3260781)) (node (lf 7084274890716363292816) (lf 118211393167559) (lf 131407143362735) (lf 105563719991326))) (node (node (lf 4764917767) (lf 11879702695) (lf 123709085524113) (lf 8120967233)) (node (lf 15944596496389) (lf 11437512780695877238806) (lf 123710025195679) (lf 3326269)) (node (lf 51129237020685) (lf 139100905971869) (lf 62129454227497) (lf 3449251)) (node (lf 125906229436549) (lf 99135754527527676485877768) (lf 958547) (lf 1376296))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 14094467220) (lf 3482023)) (node (lf 17044108140563) (lf 16711688373) (lf 123709957996704) (lf 3539273)) (node (lf 7010483411371519295630) (lf 105015642808479) (lf 136905372803301) (lf 109960827043856)) (node (lf 127005338443943) (lf 1794253) (lf 2056371) (lf 109964048269376))) (node (node (lf 9887797121271134789636) (lf 7084346957107568115856) (lf 1108007568553853078) (lf 3522845)) (node (lf 100615582834823) (lf 94905178124558541550665754) (lf 128108474179749) (lf 3318163)) (node (lf 53330676293657) (lf 13758963909) (lf 139104396091621) (lf 131951596797976)) (node (lf 10920940892388331913224) (lf 6376005711) (lf 7986798647) (lf 123159664394326))))) (node (node (node (node (node (lf 1106053) (lf 1753174) (lf 1106053) (lf 1106053)) (lf 483373) (lf 7449862223) (lf 16577781975)) (node (lf 87420906365063) (lf 3959857203) (lf 66526426882121) (lf 3309863)) (node (lf 118209782145171) (lf 16845856923) (lf 1062975421309026468) (lf 3375461)) (node (lf 123705863954585) (lf 15369609413) (lf 139104127590605) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 1966192) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 123709085573321) (lf 16980590780)) (node (lf 1543675923) (lf 12685058213) (lf 1126021967331868826) (lf 3375413)) (node (lf 10805780629) (lf 139101174472891) (lf 62129454243941) (lf 3244399)) (node (lf 55528894308389) (lf 127007083520135) (lf 62129722499121) (lf 138549069316126))) (node (node (lf 13355786375) (lf 16040452263) (lf 6107619411) (lf 3187075)) (node (lf 10268876947) (lf 12282405033) (lf 122609976598687) (lf 3506497)) (node (lf 720662262378037388) (lf 35738356211759) (lf 66528037642281) (lf 3219847)) (node (lf 1026919682631049348) (lf 1044949476249747652) (lf 1007715) (lf 126455917625396))) (node (node (lf 110510650499207) (lf 106114751783057) (lf 52232641372183) (lf 3260687)) (node (lf 47830836387863) (lf 16711688361) (lf 194620404039779) (lf 3359063)) (node (lf 18144022470681) (lf 11806208975238779502624) (lf 128108474212521) (lf 1179664)) (node (lf 127005338427527) (lf 6241755205) (lf 8389599349) (lf 131954281152576)))) (node (node (node (node (lf 1089541) (lf 136354475212896) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 14027448463) (lf 13872496543863466164312)) (node (lf 96217938911367) (lf 12550840499) (lf 53332287234073) (lf 3506473)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 123705863938201) (lf 56630687899719) (lf 1135037413527748780) (lf 125354795368476))) (node (node (lf 13221798021) (lf 1433647) (lf 132505178595473) (lf 8389599329)) (node (lf 14161191059) (lf 846776247694688404) (lf 1826911) (lf 3522869)) (node (lf 87421711769747) (lf 106115557138605) (lf 66528037642343) (lf 3482023)) (node (lf 10773348923201055662084) (lf 963883583378350214) (lf 1085498367919587504) (lf 109962437656616))) (node (node (lf 13355901063) (lf 35737416622121) (lf 1794259) (lf 3260675)) (node (lf 10268876933) (lf 12953510041) (lf 6510338129) (lf 3293509)) (node (lf 846764701413179532) (lf 11732417495893935505438) (lf 136904835916005) (lf 3211649)) (node (lf 30239321546759) (lf 1044949476249747592) (lf 679987) (lf 117659958689846))) (node (node (lf 110511187370117) (lf 132503030833321) (lf 103367511405016791359471638) (lf 3277079)) (node (lf 47832446984211) (lf 1116998272919437480) (lf 59930162274341) (lf 3539287)) (node (lf 35736342749209) (lf 869299194305052832) (lf 136904835670185) (lf 100065759117336)) (node (lf 26940786663461) (lf 15906513101) (lf 8389566517) (lf 117661166649416)))) (node (node (node (node (lf 2483200005) (lf 131956697071716) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 16040845519) (lf 16980599003)) (node (lf 82209907356971112272592904) (lf 33538661834789) (lf 8255152219) (lf 3260715)) (node (lf 18143619751945) (lf 68723839311925) (lf 131407143526599) (lf 3178861)) (node (lf 123705863905425) (lf 56630687883271) (lf 132507192058063) (lf 1277980))) (node (node (lf 2617319431) (lf 4228243495) (lf 123709085556881) (lf 8389402689)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 12913153249393756454942) (lf 3506487)) (node (lf 837756402579759250) (lf 139101174472877) (lf 66527500754985) (lf 3375481)) (node (lf 99517413499013) (lf 40136939708425) (lf 1085497268139327664) (lf 126455112319016))) (node (node (lf 40133852209159) (lf 26941055115281) (lf 14161584277) (lf 3350935)) (node (lf 12147925125) (lf 16711606425) (lf 15101313232) (lf 3408201)) (node (lf 122606352326807) (lf 106115691372703) (lf 132506789404841) (lf 92368640737296)) (node (lf 56628540137479) (lf 745551) (lf 2023635) (lf 131953610063926))) (node (node (lf 6198790635083801870468) (lf 132504104607913) (lf 999917328870719638) (lf 3490073)) (node (lf 100615582834835) (lf 1116998272785121432) (lf 107598678076773038304034852) (lf 3211615)) (node (lf 53328528777241) (lf 55530505150469) (lf 68727060930661) (lf 123155503644696)) (node (lf 10920940892388331929636) (lf 1062963875027648652) (lf 8121147479) (lf 136352864600136)))) (node (node (node (node (lf 10000343173) (lf 136354877866086) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 53331750412305) (lf 2072701)) (node (lf 7674638247921714299016) (lf 11363716799950764785700) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 10330573015638421454856) (lf 68723570810909) (lf 9076843046387410583718) (lf 3309933)) (node (lf 1351717) (lf 127007486189767) (lf 131407076245678) (lf 109961766567966))) (node (node (lf 4765048839) (lf 12819243183) (lf 132505178546321) (lf 7584096321)) (node (lf 29139004497941) (lf 11437512784544503480342) (lf 123710025162959) (lf 3277119)) (node (lf 85837127663781805736280076) (lf 139100905906333) (lf 66527500738633) (lf 3473785)) (node (lf 810742502202318980) (lf 99135754527527676485861384) (lf 958515) (lf 100067638165556))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 14094467220) (lf 3514795)) (node (lf 30238247673875) (lf 12148088985) (lf 123709957996704) (lf 3162443)) (node (lf 8191210140627843104918) (lf 864796144299262110) (lf 132506789388489) (lf 125353990062096)) (node (lf 127005875314855) (lf 1794255) (lf 1859795) (lf 117660629778496))) (node (node (lf 112710479093893) (lf 8855301943827497320616) (lf 9076798001593970114710) (lf 3359007)) (node (lf 118207768879239) (lf 12819341499) (lf 130307497435301) (lf 3342687)) (node (lf 88521357631633) (lf 125907840344261) (lf 132507057823949) (lf 136349643374616)) (node (lf 11342766217) (lf 7449747535) (lf 7986667575) (lf 125358687682646))))) (node (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 163831125229612) (lf 14027448519) (lf 16577781943)) (node (lf 96216999387271) (lf 3557187603) (lf 48934106505241) (lf 3375401)) (node (lf 100615985488007) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3391845)) (node (lf 106113677910161) (lf 15369543813) (lf 139104127590573) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 132505178595529) (lf 139105000063164)) (node (lf 10134659219) (lf 12685058197) (lf 53332555816989) (lf 3391797)) (node (lf 720660063086346376) (lf 103916399665309) (lf 66527500755045) (lf 3285391)) (node (lf 55528088969221) (lf 127008023109831) (lf 132507057856721) (lf 1294366))) (node (node (lf 10134610055) (lf 16040452239) (lf 5839151123) (lf 3195139)) (node (lf 10537312403) (lf 12282405017) (lf 1008928926708908190) (lf 3522881)) (node (lf 846764701413228692) (lf 35738356211743) (lf 62129453998121) (lf 3416479)) (node (lf 1368103) (lf 936859236700815496) (lf 1007699) (lf 1474612))) (node (node (lf 110511187370119) (lf 132504104607919) (lf 103367511432038939215151174) (lf 3326223)) (node (lf 30238247673863) (lf 16711688345) (lf 15504023779) (lf 3408215)) (node (lf 35736342749213) (lf 12953559217) (lf 136905372803273) (lf 86871619387416)) (node (lf 1035923583082487942) (lf 7315497029) (lf 8121131109) (lf 136352327729216)))) (node (node (node (node (lf 1409359877) (lf 138553498501216) (lf 1409359877) (lf 1409359877)) (lf 12483674284) (lf 14966972615) (lf 16712130793)) (node (lf 113811198828687) (lf 12550856883) (lf 66526963769369) (lf 3522857)) (node (lf 7895918115861830975622) (lf 68723570860085) (lf 108203214755541699262988326) (lf 3408231)) (node (lf 106113677893777) (lf 47833655336967) (lf 1957999) (lf 126454307012636))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 123709085556937) (lf 8389599297)) (node (lf 14161240211) (lf 1499191) (lf 53332690034775) (lf 3359031)) (node (lf 102815008792731) (lf 106115557138589) (lf 62129454243913) (lf 3359091)) (node (lf 95119098552453) (lf 1035941177416278150) (lf 8892402629997261095088) (lf 117659019165736))) (node (node (lf 1122313) (lf 26941189333009) (lf 1728659) (lf 3285391)) (node (lf 12147957909) (lf 16711688375) (lf 6510338081) (lf 3342661)) (node (lf 1302559) (lf 106115691405495) (lf 128108608659625) (lf 83572547584016)) (node (lf 56628540153895) (lf 1044949476249731208) (lf 111830139851395718072385586) (lf 123157516910646))) (node (node (lf 110512261111941) (lf 106114751766673) (lf 103367511432038939215052822) (lf 3375385)) (node (lf 47832447049751) (lf 1116998272919437464) (lf 107598678076773038304280644) (lf 3391835)) (node (lf 53328528793625) (lf 1613893) (lf 8855486620552901755048) (lf 105563317338136)) (node (lf 22542605918217) (lf 15906480325) (lf 7852564533) (lf 125357748158536)))) (node (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 14966972559) (lf 16980598971)) (node (lf 114910844690577) (lf 33538661834773) (lf 6241869851) (lf 3309867)) (node (lf 10330320810210796666888) (lf 35738221912093) (lf 9076870068535266394310) (lf 3195245)) (node (lf 123708011454617) (lf 12027736546106405347334) (lf 132507192058031) (lf 92369580261406))) (node (node (lf 4764803079) (lf 7449468967) (lf 132505178579089) (lf 8121098337)) (node (lf 29138736029715) (lf 11437512784544503578662) (lf 12913148743045081579550) (lf 3522871)) (node (lf 981886983818403986) (lf 139101174472861) (lf 57731273269289) (lf 3408249)) (node (lf 125906229502117) (lf 57729259986953) (lf 974965) (lf 131952670539816))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 1720516) (lf 3391749)) (node (lf 6641530511650192507012) (lf 12953493673) (lf 123709957996704) (lf 3457353)) (node (lf 87421577519247) (lf 106115691307167) (lf 136904835915977) (lf 100065222246416)) (node (lf 10847144907794660253702) (lf 181425459019852) (lf 2056419) (lf 136351656640566))) (node (node (lf 7379454317793297612932) (lf 132503030800529) (lf 1108007568553951382) (lf 3522841)) (node (lf 118207768879251) (lf 4228358203) (lf 130307766132933) (lf 3244383)) (node (lf 35736342700049) (lf 1459208065542299652) (lf 68726792429645) (lf 125354526933016)) (node (lf 10920940888539839889416) (lf 1695823) (lf 8121147447) (lf 138551887888456)))) (node (node (node (node (lf 11074084997) (lf 1884262) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 53331750395921) (lf 139105067180221)) (node (lf 7674638256168252850316) (lf 11363716799950764785684) (lf 16846151899) (lf 3244337)) (node (lf 10330573015638421438472) (lf 95509714830349899516968988) (lf 9076870068535266164902) (lf 3342701)) (node (lf 29140078370853) (lf 113812943986823) (lf 1974385) (lf 117658348077086))) (node (node (lf 9597689991) (lf 16040468655) (lf 132506252353681) (lf 1729450434148171840)) (node (lf 29138736029701) (lf 12819292327) (lf 123710025162911) (lf 3350935)) (node (lf 88521223397525) (lf 7084401006900703232156) (lf 66527500738601) (lf 3506553)) (node (lf 1026919682631073957) (lf 128106595147913) (lf 974947) (lf 105565196386356))) (node (node (lf 40134926016521) (lf 91882494649641645491191824) (lf 1605780) (lf 3547567)) (node (lf 47830433718291) (lf 16711590057) (lf 15101198496) (lf 3195211)) (node (lf 8191210140627843072142) (lf 1581121) (lf 132506789388457) (lf 126453501706256)) (node (lf 127004935774343) (lf 14631420108) (lf 1859763) (lf 123158187999296))) (node (node (lf 918828891648401540) (lf 8855301943827497320592) (lf 53332287348809) (lf 3227941)) (node (lf 118209782161559) (lf 12685107355) (lf 1062977070778040516) (lf 3490145)) (node (lf 106113677910173) (lf 15369576645) (lf 132507057823917) (lf 1245208)) (node (lf 11342749833) (lf 6375989319) (lf 16712130791) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 14966989007) (lf 16577650871)) (node (lf 96217938927759) (lf 3959873587) (lf 66526426882073) (lf 3408169)) (node (lf 118208171532423) (lf 1548349) (lf 1892455) (lf 3457381)) (node (lf 123705863954577) (lf 1026932878649892996) (lf 1080994217999302828) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 2031736) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 132506252353743) (lf 16980476092)) (node (lf 10403094675) (lf 12148056213) (lf 53332555702301) (lf 3473717)) (node (lf 17044376608787) (lf 139100906021045) (lf 57731273498697) (lf 3309935)) (node (lf 55528894341157) (lf 127007486173319) (lf 132507057856689) (lf 100066832859176))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 6107586579) (lf 3227907)) (node (lf 12147925139) (lf 16711606453) (lf 1004422578034032798) (lf 3547567)) (node (lf 846764701413228684) (lf 34638576148511) (lf 66527500509225) (lf 3383707)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 811091) (lf 105565330604086))) (node (node (lf 110512261111943) (lf 132503030849681) (lf 103366625961301253300994070) (lf 3522833)) (node (lf 47830433718279) (lf 16711491737) (lf 15436906723) (lf 3473751)) (node (lf 53328528793629) (lf 12953559201) (lf 136905372803241) (lf 92369177608216)) (node (lf 1035927981531652230) (lf 7315628109) (lf 8121131061) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 16040714439) (lf 16712122600)) (node (lf 927837191354310790) (lf 12282388627) (lf 66526426767385) (lf 3162411)) (node (lf 1253401) (lf 35738221977645) (lf 108203214782563847118569510) (lf 3457383)) (node (lf 123705863938193) (lf 56629748359175) (lf 62129856897103) (lf 131951865233436))) (node (node (lf 1105927) (lf 4228259887) (lf 132505178579145) (lf 8389533793)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 53332690001999) (lf 3408183)) (node (lf 120407194837147) (lf 139101174472885) (lf 62129454243881) (lf 3539315)) (node (lf 125905692598437) (lf 1035945575865442438) (lf 1085498367919390896) (lf 123156577386536))) (node (node (lf 22541129293831) (lf 62125695688745) (lf 14698602707) (lf 3293443)) (node (lf 10537312389) (lf 12282306713) (lf 106389051217826615441096736) (lf 3227975)) (node (lf 52231030448159) (lf 106115691405471) (lf 136905372803303) (lf 85771570872336)) (node (lf 56627600613383) (lf 647245) (lf 2056439) (lf 125356540198966))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 135804653068439) (lf 3408153)) (node (lf 47832446984199) (lf 1116992775226982552) (lf 107598678076773038304280612) (lf 3277149)) (node (lf 18143888220177) (lf 55530505183301) (lf 9150634525732254580904) (lf 109961363914776)) (node (lf 26940786663433) (lf 13758931085) (lf 2023543) (lf 126457259802696)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1867876) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267629) (lf 1712209) (lf 16846119099)) (node (lf 6493974569610265067656) (lf 33538661720085) (lf 6376087635) (lf 3326251)) (node (lf 10330573015638421454868) (lf 33538661785629) (lf 9076870068535266394278) (lf 3244397)) (node (lf 123708011454609) (lf 12027736550504854511622) (lf 132507191861423) (lf 100066161770526))) (node (node (lf 2617434119) (lf 7449600047) (lf 132506252353737) (lf 8121098305)) (node (lf 29139004465171) (lf 11437512784544503578646) (lf 123710025195735) (lf 3440955)) (node (lf 981886983952621714) (lf 139100905971885) (lf 66528037642341) (lf 3424633)) (node (lf 125905692565637) (lf 99135754527523827993837576) (lf 958563) (lf 136350717116456))) (node (node (lf 40133852209157) (lf 35737416572945) (lf 1720468) (lf 3416479)) (node (lf 1237015) (lf 12953493657) (lf 15101313184) (lf 3490121)) (node (lf 122606218076311) (lf 105015911309471) (lf 136904835915945) (lf 105562780467216)) (node (lf 10847144912193109417990) (lf 1695949) (lf 2056403) (lf 1490998))) (node (node (lf 1155085) (lf 132504104607889) (lf 1108003719927611542) (lf 3244315)) (node (lf 118208171548823) (lf 4228341787) (lf 130307766132901) (lf 3277151)) (node (lf 53328528744465) (lf 1459221259950268420) (lf 13429788193594314162220) (lf 126454038577176)) (node (lf 10920940892388331929608) (lf 5436465223) (lf 7986798679) (lf 1638472)))) (node (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 62128917192777) (lf 16980590828)) (node (lf 7674638256168252850312) (lf 11363716796102272647188) (lf 14967070875) (lf 3260721)) (node (lf 10805780631) (lf 106115557187765) (lf 9076870067985174806694) (lf 3162479)) (node (lf 55528357437477) (lf 127008023060679) (lf 7584211053) (lf 123155906297886))) (node (node (lf 10134560903) (lf 12819226791) (lf 8855378520966094717072) (lf 14167657960940944228416)) (node (lf 29139004465157) (lf 9076653868811560468630) (lf 123710025097375) (lf 3375425)) (node (lf 103914654638229) (lf 1564735) (lf 57731139051561) (lf 3539321)) (node (lf 1026915284316102788) (lf 128107132035269) (lf 974931) (lf 109963242962996))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 1761367) (lf 3383707)) (node (lf 17044108140551) (lf 16711590041) (lf 1859683) (lf 3244363)) (node (lf 8191210140077751713934) (lf 4362592317) (lf 136904835899593) (lf 131951059927056)) (node (lf 100617059360903) (lf 5436448837) (lf 1728691) (lf 125357211287616))) (node (node (lf 918828892453707908) (lf 1466419) (lf 66526963769431) (lf 3211559)) (node (lf 100615985488019) (lf 12819325083) (lf 1062977070778040484) (lf 3514795)) (node (lf 123705863954589) (lf 13490495621) (lf 139104396091597) (lf 86871887822876)) (node (lf 15637749925) (lf 7449731143) (lf 16712130775) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ae1c5847d08c9 0x119a382c7450e09 0x1b8c233c46d0b7e 0x46c236c66d0cbe) (w 0x20b625884810b7f 0x119a417c3ef00f9 0x1b8a418c4b10902 0x172415c46e38e8e)) (q (w 0x196c38786b30a1a 0x119c37386e90cb2 0x17ec1c58535039a 0x196e3a386ac8cb3) (w 0x45c15b88338cda 0xa41c348358502 0x187c22a84570af2 0x4ca41bc44b0c26))) (q (q (w 0x19b209ec13d014e 0x20ee23488398dc6 0x20f62e085cb08d1 0x187c41fc5d708ad) (w 0x3b414082b69083 0x11cc2e984789087 0x11e625d839908e7 0xc44422c0bb0539)) (q (w 0x20c2423c5cb0b72 0xb9c3d4483181c6 0x173c30f48498fca 0xd3c1aa820c9097) (w 0xd562708508869f 0x2122426c0cd08ad 0x1d0c36e484f85ca 0x213c17087b690a3)))) (q (q (q (w 0x1c9438c48499092 0x6043cf46ef8dde 0x10dc2694719832a 0x197c39685cc909f) (w 0x17f42aa860e8e5b 0x1c3c39586e68aab 0x214e32d86a28dcf 0x1bf242ac56309f9)) (q (w 0x1a9414f46fd8dfe 0xe7c23b48578cae 0x1db4171877a90b3 0x1152424c8490ece) (w 0xe84239485b86f2 0x1936326866290bb 0x832331c65b0d7d 0x1ab415a426984d2))) (q (q (w 0x218621b84dc90bf 0xa62431c281053d 0x200a14cc2a10b76 0x15e431342a18bfe) (w 0x219e06687c490cb 0x188a434c0c70011 0x194c34b486b865e 0x1d1439a4697840a)) (q (w 0x112422b486d8d4a 0x21c62e484f090df 0x832439c3390c45 0x1d1435248758c2a) (w 0x21e62bf862690ef 0x11da43dc6ff0d51 0x189a43ec5cf0742 0x1ce439b487f8ae2))))) (q (q (q (q (w 0x1ce60c581248e6f 0x1c0c440c7470e15 0x184c25148838a1a 0x1a5634a8204910b) (w 0x16a2443c40f0b35 0x195c357488987da 0x218c14086a5056e 0x2232bc5f50bce)) (q (w 0x3ce3eb80f901e6 0x11d207cc0d310d1 0xb1c3b548698892 0xb7c3dd488b8ed2) (w 0x183a445c88b05a6 0x1446288888d8bfa 0x223e35287450d0d 0x1d32448c37d0a01))) (q (q (w 0x1cc4323474d80ba 0x225600086911127 0x13f428082230b11 0xc9c19b820c912f) (w 0x444986de864f 0xa0414d489387aa 0x226e09784a29133 0x83244ec2810569)) (q (w 0x194219dc3290676 0x1bfc37446518ca6 0x68c0f946538d66 0x16c410e85a88dd3) (w 0x22863298466913f 0x162a421c5fb1085 0xae244fc5a9113e 0x38c41646538ca6)))) (q (q (q (w 0x1b5e37f86d6905b 0x46a33ac65d0ce9 0x191c00048a381ae 0x197c42f46478c92) (w 0x217e02c87628c93 0x8fe11f823906d5 0x16ac2d883eb0b15 0x229e29f83b6914b)) (q (w 0x229a454c0590235 0x197434648a780be 0x1ad632e86b48d1b 0x1aaa455c1d90419) (w 0x2254102465d8cba 0x1a4634882048d57 0xeda44ac5c90569 0x1b7c1ea48ad80be))) (q (q (w 0xc7e18f820c8dbf 0x1a9635287450cdd 0x1c1436948af823a 0x22ce38286869163) (w 0x1b5245ac01d00e9 0x22de33886d58e56 0x13fa45cc27f0555 0x5cc3c248bb8b0a)) (q (w 0x190400048bd82f2 0x1cac34446418c86 0x11aa344c6710c87 0x5b441646538ca6) (w 0xaec2e082b2905b 0x1f6c16687ca8567 0x1f6e07187968577 0xcf245fc63b1045)))))) (q (q (q (q (q (w 0x1a9414f48c1844e 0x231614082b89187 0x1402463c0b108ad 0x2f408e48c9870a) (w 0x68c29f81f49197 0x197c35682b8919b 0x19cc43d829c8cbf 0x46a2dac5b510f7)) (q (w 0x2c422d48b7916e 0x234602f88cc919f 0x234e226828f0bc1 0x2be062812b015d) (w 0x1ab4095c7470d09 0x194e2fd86528d5b 0x178246ac3451139 0x1bca180c3030602))) (q (q (w 0x214625a83d510a2 0xa7218fc32b063d 0xdb422e432b90a6 0x236634681f291af) (w 0x13ba46dc44908b1 0x16aa46ec29f0b92 0x7da46fc5b107d6 0x1422470c54500be)) (q (w 0xd6a471c46b0b8e 0x432472c2070412 0x11c2086c0050006 0x12dc23848e78976) (w 0x114423b48e9889e 0x23b6303810311d7 0x22477c44908ed 0x112c09a48f18206)))) (q (q (q (w 0x17c02c875891e7 0xc84198820c8eb3 0x22c645883b68643 0x1c3a47ac42d09b9) (w 0x109c26d470f8e56 0x109c25d84da91ef 0x23ee25b84d691f3 0x1c1a095c12b0e15)) (q (w 0x4b40a247078e56 0x151c29987ee8e17 0x23f62bc86208e57 0x16c247fc0430a35) (w 0x2480c55b086e 0x12dc23946518ca2 0x150c29e88129207 0x20e041809e920b))) (q (q (w 0x1d7a483c4e10a15 0x1b123afc25904ae 0x138428646c58d8e 0x242e2fb838b1213) (w 0x243640c825b0eb9 0x1d6a487c4850fe5 0x832488c81304b6 0x1192489c3330646)) (q (w 0x13d430f49158716 0x24662f98826922f 0x208248dc6371045 0x1fc248ec62d0c6e) (w 0x140a48fc5470a86 0x20a2490c61f0baa 0x8840df49238c52 0x9441749258046))))) (q (q (q (q (w 0x249e2ff860e905f 0x242a431c5e710c5 0x17dc415490b8a4e 0x193e32780009057) (w 0x2322c6450001 0x195400b40018c96 0x192e3478204802f 0xbe2102c6930409)) (q (w 0x1b6c1ea42f98d6e 0x1a3e36e83d48cab 0x126a1eac6e107a9 0x1c04271449b8dda) (w 0x173639785cc89c7 0x5a33dc7470cf5 0x1d1424d40178e8a 0x19ce37f86728937))) (q (q (w 0x199a33cc6c70cf1 0x1d0437846678d8e 0x1ade3a0871e8d27 0x1952325c7410c95) (w 0x1d0c38a46558e82 0x19163a186448d8f 0x19f2347c7430d1d 0x1cc4340467d8e62)) (q (w 0x1b2639886c88d03 0x138a367c7310d9d 0x1c9434f44e38e62 0x639280008d3f) (w 0x1b2a102c7250409 0x1be432746cb8df2 0x199635e86648c9f 0x1a8235cc6bd0d71)))) (q (q (q (w 0xf6441b46a18d7a 0x1b6e0d188dc8d7b 0xd14421866306c5 0x1b760d184f28cc7) (w 0x1b860d188710535 0x1bb614282830d55 0x1bc614c829d0342 0x10dc2ad837d0799)) (q (w 0x21dc38286e08df3 0xe041e646e18bda 0xada1c0c55b086e 0x146a37fc34501da) (w 0x1c560ed87018c0a 0x1c7e2c382270c45 0x115c22e83ed0bae 0x21b414e47259082))) (q (q (w 0x10dc2b483ca8e5f 0x1efc1c587c28e63 0x11141c686468e83 0x1f5a3a1c46908ce) (w 0x14dc4114745868a 0x14ec40b4747902e 0x14ec3e448378fee 0x18b441448dd8f9e)) (q (w 0x1c7e38f861e8c5b 0x24a62f185e51029 0x1f02495c42709a5 0x198a3e0c5e50bce) (w 0xcac42146638622 0x13ba496c3450502 0x116a497c6a70e0e 0x9fc15b493186da))))))) (q (q (q (q (q (q (w 0x24d606b84769267 0x189c311821d10e9 0x7240e786aa90eb 0x9b4131820c8393) (w 0x24de06d864684db 0x7da49cc1cd120d 0x224a49dc11b0562 0x19d449d489381b6)) (q (w 0x24cc155493b8d1a 0x1942499c0b10222 0xa2415b493d81ca 0x1cea4a0c0db127f) (w 0xd4c3d249438c86 0x172c15b49458fae 0x252630a8622928f 0x1fa4a5c0010cd1))) (q (q (w 0x6941ba494d87de 0x253e2f284ed09de 0x25463ab817b0f09 0x115a4a9c02b070d) (w 0x255e224895581a2 0x256606d80b3022d 0x209a4adc1cd0a19 0x72c15c495d8c6a)) (q (w 0x24de072893692bf 0x24f242ec10710b9 0x4744ac811b0172 0x25661b688ce927b) (w 0x55604b81550281 0xbd41a582050d75 0x258619f836a840b 0x116c1f78025070d)))) (q (q (q (w 0x1e124b1c0d10296 0x23c24b2c44912aa 0xdc0fa48f18212 0x1a3433a80510236) (w 0x15dc363869a92cf 0x25a610b83e104ba 0x195632a87130aed 0x8b44b5c05503e9)) (q (w 0x1a84365825d06ea 0xf942bb871d0e36 0xdaa275c21709d6 0x85c32a46a1869e) (w 0x97432586988cab 0x1c6e00a84f28c97 0x13cc2e481eb0569 0x1c1439f86b509da))) (q (q (w 0x85c2bb496d8e6a 0xdd432886cc92df 0x1e4a4b9c01512e3 0x24f44aac44912aa) (w 0xae249ec5770e3a 0x19d435a811b03de 0x25de00a811c92eb 0x19140d2805509e6)) (q (w 0xaca4bcc0db01ca 0xad24bdc22f045a 0x252c060497d845e 0x207430188689297) (w 0xe601c850c92ff 0x26063eb82c10fd1 0x260e118822d120d 0xa1c32280e512e9))))) (q (q (q (q (w 0x261612e864b0d36 0x13bc4c3c7070e75 0x17942f884e10c16 0x241c4b781eb1313) (w 0x260c25a859107a2 0x179430587331102 0x100c284498b8be2 0x1a4c35b898b07fa)) (q (w 0x97434d86990d8e 0x182c39988811306 0x1a4e2f285f109c2 0x191c0d2837309e1) (w 0xdce25a86f510a2 0xdca34cc96f12d9 0xacc15a80e50b92 0x974117822d1282))) (q (q (w 0x1ad425a86f70d3e 0xdce39a87050e7e 0x1b1c4ba896f12f1 0x974325869b050e) (w 0x253a34fc3d10cea 0x1c741cb896f0772 0x69432886cd0da2 0x17c275439783e2)) (q (w 0x1b4627784f103ea 0xad407285c9072e 0x8bc11689410566 0x1c1439f868d0d6a) (w 0x182c39e86d70e6a 0xf4434f85e50bea 0x1c1439f869306e6 0x17942fa860b0e6a)))) (q (q (q (w 0x4741dc897286e7 0x19140d2805509e6 0x25d44b780e501b6 0x192c34d82870d8e) (w 0x1a621cbc67504ba 0xee432889730e3a 0x19d40f881a5023a 0x1ad44a0873d0dae)) (q (w 0x3942e486d10e7e 0x8bc11682b3056a 0xdcc1e783fd072e 0x1ad434687050dae) (w 0x182c39f87350e7a 0xdce2f289810bea 0x1b3408e805f06e9 0x25da1cbc6511296))) (q (q (w 0x4ec1cb469380aa 0x126634983d10932 0x12d409d83cf072d 0x1bec33b84990252) (w 0x36c34986510c8e 0x13bc27985c912ea 0x19d433c89670e0a 0x17d4305873f0e6a)) (q (w 0x85410882131302 0xa441b98203042e 0x28c32841298bca 0x7c40d2811d0236) (w 0x85616087d68277 0x7c427884eb09dd 0x1c1408d85c900be 0x1cd433a868d12ea)))))) (q (q (q (q (q (w 0x17d4070860b0e7e 0x179424681291302 0x18e431584cb099a 0xdc01c412992ba) (w 0x4404080928073 0x1bcc37b86450c9a 0x1c8c4c5897e86e7 0xdcc25586470e2e)) (q (w 0x17d4305873f0cce 0x1c7224cc24d0bca 0x24c2bb80810cca 0x69400a801109e6) (w 0xdcc25a83d10932 0x1cfc333824d04a6 0x17d430587350e0a 0x24e44bf40118bca))) (q (q (w 0x39406d80110806 0x220408d811d01ae 0x182c39f87330cea 0x12ac2f289810bea) (w 0x19d439f401180b2 0xdce305811b0103 0x444c085f501c2 0x1334265812900b2)) (q (w 0x18e42f2848d12ba 0x5cc4aa40118c56 0x17244b484ee8253 0x46c4ba897b03e2) (w 0xdd2201c6750d6a 0xf844b7449987be 0x1c5c366849909e6 0x1540f886470ca2)))) (q (q (q (w 0x182c39a870500be 0x20a21f0c5e50bea 0x22e415a44998c56 0x191c34e825d045e) (w 0x66c10881eb034a 0x1e940c286a083d7 0x2614107825d8ec6 0x8b44b484f30d26)) (q (w 0x20a419781eb03ea 0x1a3435a82490fd2 0x1c1420180db01ca 0x2c431c862b0e6a) (w 0x182c39f8675023a 0xf842f2848d0bea 0x4a420180db01ca 0x182c39f87350e0a))) (q (q (w 0x179431c862b0bea 0x138427641eb891a 0x1a4417b849a87c3 0x170c2e3864707aa) (w 0x25b427681a50276 0x36c4b9893d09e6 0x107408d811d01ca 0x94c12684210836)) (q (w 0x4a426781eb00b2 0x1cf433a87050dfa 0x17d4305873f0e6a 0x18e42f2848d1302) (w 0x69438d41eb8c56 0x190409d896a849b 0x100a09dc7130e3a 0x1bf408d84cf00b2))))) (q (q (q (q (w 0x1cd439e86750e0a 0x17d4070860b0e7e 0x440f5816d1302 0x12344ae86390c56) (w 0xf9c27940118bca 0x224c4ba41eb87c6 0x13bc27985c90d26 0x19d44b381eb0caa)) (q (w 0x1e609c807884a7 0x188a17bc581069d 0xcbc1f1c2ab0bb2 0x25bc34b871c87cf) (w 0x30625280c08807 0x191c049866100f1 0x28c33380e5130a 0x1e633a811b023a))) (q (q (w 0x252a20dc5c909d9 0x19a406083d5094e 0x36c07286510002 0x1cfc33a811b023a) (w 0x30624685f50c16 0x2c43f483e71051 0x182c39f8675023a 0x66c0f889810bea)) (q (w 0x21ba072c5e5091a 0x25cc27841f18162 0x45c2e4828900be 0x259c33a89750236) (w 0x1ae418e441d83d6 0x25bc201871d05f2 0x2e424a8493042e 0x1cdc0608253049a)))) (q (q (q (w 0x8b433a811d03d6 0x1a340fa82af0562 0x1cfc39a8705083a 0x12342f285f50c16) (w 0x20a4197825c8183 0x10040498079041e 0xe5c20c83b90272 0x1c5c4b784f312e6)) (q (w 0x199c12482910c8e 0x38406d81eb12ce 0x8b433a811d083a 0x12a203cc68d03ea) (w 0x93405c896f0dde 0x47406083d300f2 0x1cf436b86750522 0x1cd438287e903d6))) (q (q (w 0x1794246860b0e7e 0x80c4c240798bea 0x172415a822f0696 0x4ec35d896f09de) (w 0x15402c81ef0002 0x107406d80e100f2 0x1a344b3870503d6 0x1cfc39a86b50cea)) (q (w 0x3944c085f50c16 0x442f2848d0252 0x138401c401192ba 0x137c27740798be2) (w 0x3062f889088127 0xee2008c6390021 0x17c08e40db80be 0x46315801081cb)))))))) (q (q (q (q (q (q (q (w 0x205a09cc01303e9 0x1540fc40118022 0x34c004413b834a 0x7be32181f683d7) (w 0x80e08e868903f1 0x10ec13b81850105 0x20843b081eb0f46 0x182a041c32f0fea)) (q (w 0x1c1439d84f10b7a 0x7ae0fc86870c86 0x7aa09bc17d026d 0x18e43f441eb8bca) (w 0x94e0cd84f2849b 0x20a4311887d0011 0x38404184490fee 0x1cfc33a811701ae))) (q (q (w 0x16410a85f50c16 0x34c058848d009a 0x20e315886f018e 0x1cf430585f50429) (w 0x20c08e82af8ce6 0x1794246886f0162 0x66c1f188288107 0x2c446d836d03d6)) (q (w 0x7ae2f282af023a 0x18ac0f5832f1051 0x934041805f091a 0x2592008c95d0022) (w 0x42041c17302f2 0x9dc41140118252 0x38415c41298ec6 0x182c387873a83d7)))) (q (q (q (w 0x460088816855f 0xad61b582f70b65 0x4417bc53d102d 0x16540f085168023) (w 0x46008880285f3 0x11d218ec08f0135 0x11da1a5c60711e2 0xe5e30383a10212)) (q (w 0x209a1e9c0c708ad 0x17e449c40118022 0x100e09581f68803 0x106633886d50775) (w 0x7d220ec5d708a9 0x13840e684f11166 0x124e0e681f48843 0x125613b818506d5))) (q (q (w 0x9dc21d81850569 0x24e41ff850c856b 0x7342fc84e10a52 0x1454121820c87ff) (w 0x16042ea86150a36 0xf7224dc6270c46 0x216a217c425085e 0x185431044a58892)) (q (w 0x12a602f87f6894f 0x4425ac2c70fad 0x137e35a8710899f 0x13ae08d88330565) (w 0x11522bbc6490d09 0x19061b685c38892 0x229c08d83891269 0x24ec34586d90ce6))))) (q (q (q (q (w 0x1fdc29f844903ee 0x472324c5ff06c2 0x229c36c867503e2 0x112423b83890fee) (w 0x190432484eb01ae 0x7c640b80110bfe 0x734493854f1039 0x12a43f4801103e2)) (q (w 0x100c28641f1899e 0x14a427085f9039a 0x7c424587f68807 0x133e344811a83e3) (w 0x1fa20f8c1f11045 0x8320f8c1f10c76 0x7c2320c26f04ca 0x11da0f8c01105b2))) (q (q (w 0xb6404146498752 0xf72041c01103e2 0x17e44ad41f18732 0xf2c00f83c28c9b) (w 0x199606384588cc3 0x199e31d86331041 0x199c3f3862f0fc5 0x19a645f87e88ccf)) (q (w 0x20c2ff860f0aca 0x114400440838022 0x4416c80828cef 0x99c043809c8023) (w 0x19e633a88a28107 0xaaa008c0111005 0x115a2efc9250bbe 0x183a344c623054a)))) (q (q (q (w 0x3843ce468b8542 0x1a661f683868d27 0x193c49b81d30571 0x142234dc6950d22) (w 0xaca1fdc3fb07ee 0x1a6a34ec0e1068a 0x144428b469b8bf2 0xdf40df45118a2a)) (q (w 0x1a8627d845a8d3f 0x27404f801900fd 0x27e21184da8033 0x11404746b9897e) (w 0x1b4620683ae8d77 0x23fa377c5790c3d 0x14dc3da40418082 0x19400445378f62))) (q (q (w 0x11d420683ac80cb 0x17fc22886f388ee 0x1eac29887b288a3 0xac27c81be8def) (w 0x1a7e1bf869e8df7 0x13fa37ec44b08b5 0x1ed2389c57d036a 0x139427f47178a82)) (q (w 0x1c761c584668e37 0x1cde06e80e70ca1 0xf5636f83d50e86 0x143239dc5d90c3d) (w 0x8c04b46e78dce 0x1e761be84548ec3 0x1e8e371888111c5 0x23ba3fac4370b65)))))) (q (q (q (q (q (w 0x55c0a148338212 0x108c269414382a6 0x136a0abc4bb02a7 0x3a42354851886e) (w 0x224e32d873290fb 0x228e22a802908ad 0x45a459c19509ad 0x5e408b48b98176)) (q (w 0x33c1bf845c91c7 0x242621e84d891ff 0x13c249ac39b0a29 0x11da49bc60b130e) (w 0x88c0dd49398c06 0x24f619a86269277 0x188a42cc60310b1 0x1a843134941866a))) (q (q (w 0x253e1be84588d43 0x1c224aac83f0c45 0x10a426d48d991b2 0x257632e870892b7) (w 0x259623a840d08ed 0x210a4b3c5ff08e9 0x1a1c0fc49698d6a 0x25b636a83b692d7)) (q (w 0x25d62fe854f0c1d 0x11c24bbc54b1119 0x12c23a49798892 0xfb42c3447188e2) (w 0x17fc224847092ff 0x26162bc84fe9303 0x134a4c3c3070c45 0x183a4c5c4170956)))) (q (q (q (w 0x210422e85d309ea 0x263e22b8725131b 0x26462bc857f070d 0xa724c9c05b0235) (w 0x115a4cac2810bd6 0x266622489978192 0x11c24cdc5470c15 0x21724cec5cf0bae)) (q (w 0xa0414e485d897a 0x268613985b2933f 0x21324d1c4490f39 0xdf422e49a58892) (w 0x182a4d4c0cd134f 0x17d430549ab8a7a 0x26be2268456935b 0x129a4d8c44910b1))) (q (q (w 0x17d44d544a78af2 0xe0603583809357 0x13524d9c44d129d 0x175c30f49b5897e) (w 0xfac4dcc455136f 0x60c26349bb87d2 0x26fe2b28926937b 0x27062d984090b55)) (q (w 0x16aa4e1c99d0945 0x7a42b749c58b2e 0x271e06b82b88adf 0x21a24e4c44f08e9) (w 0x13f207ec60701fa 0x21a62ed85011276 0x26ca4e5c4370799 0x181c15f49cd8186))))) (q (q (q (q (w 0x8d611a8590939f 0xf124e8c2210375 0x18c4412406980d2 0xae24e9c81f0fca) (w 0xea433b49d5907a 0x19de301847308ea 0xeba134c25f04d1 0xf0c1e6840f0086)) (q (w 0x146430183aa93af 0xac0dd49d98a2e 0x277627e821f13b7 0x187c2ea89df89fe) (w 0xf724f0c57910ca 0x20624f1c423085a 0x182a4f2c5310a82 0x20f415b49e78bce))) (q (q (w 0x1b8c32d80e90bf6 0x27ae0b188b893d3 0x6aa376c6ed0539 0x193c33e80ef12be) (w 0x182a0d5c6950d22 0x20b233ec1170102 0x13ba416c05f0716 0x20408e49ed8ae6)) (q (w 0x27be1b688da8103 0x27c6358870f0a15 0x13724f9c8930571 0x6d445d49f5887a) (w 0x27e62dc846893ef 0x276628c840513b1 0xeaa4fdc16f0239 0x1c5638a8517081e)))) (q (q (q (w 0x27f621b819109b9 0x21fa4ffc3eb09f9 0x8a42c3487f860e 0x175c22d4a0187e2) (w 0x235e05888d69407 0x137242bc8570d0d 0x6544598a05880e 0x16cc204859a940f)) (q (w 0x10c42d94a098b56 0xcd443c4a0b8afe 0x283e32f86a2941b 0x3024b3c44912cd) (w 0x149403c40c18a4a 0x28462fe851080f3 0x20ca4d5c5e51355 0x17ec37f48338c0e))) (q (q (w 0x1b762f686dc8dff 0x26220b2c1650cc5 0x1c22846638a4a 0x21f62fd887c88a3) (w 0x1b6a3d1c5f70f45 0x14a421046db8bda 0x26262fd89d48843 0x146628c85d10a39)) (q (w 0xf4a200c5290801 0x15644f043d3889a 0x14cc29e88108a3b 0x23ae05288ea93ab) (w 0x13840d185ed09e1 0x34441f887293c3 0x1bde39586f690e7 0x1cae3ac874d0edd))))))) (q (q (q (q (q (q (w 0x189c3a6ca010295 0x179c39789e68eb3 0x28c01c86aa8e5f 0xa7c14d822f05ea) (w 0x197444e82b903e6 0x17e414086b50d1a 0x84c14d42f5839a 0x1a3432e82f503e6)) (q (w 0x7ca109c1cd0502 0x14a44c182370aee 0x8de20081cd0bf2 0x5401c80a30c9d) (w 0x196c14f84f10572 0x1a1c34288770e0a 0x17e427082810bda 0x560e685290346))) (q (q (w 0x1974109800d053d 0xf941ba40398502 0x13c4277800f0766 0x540fa80390e12) (w 0x14342f686950d96 0x13842fc81cd0a52 0x28e0d18281046e 0x84e30884470b99)) (q (w 0xf9436f86c906e9 0xbd4109897085eb 0xecc1f282170146 0xe438484f109de) (w 0xd40f983ff0bda 0x734294850d03ea 0xa7a051c4e10bf2 0x1440fa42138352)))) (q (q (q (w 0xfb43134217839e 0x196c371898885eb 0x15de41c887c888f 0x121422280dd08d5) (w 0x13c22e6c5f70716 0x18462f6829f12ba 0x8c411788950a15 0x13841c58508845f)) (q (w 0x142607481188463 0x189a355c9231045 0x2219bc581066e 0x1ee207ac0fb01ea) (w 0x18d441146c98a7a 0x17dc1c5846a8d97 0x242c26f82b89073 0xa2415c48958bf6))) (q (q (w 0x111c399428981d6 0x25c624380e91356 0x12c63d284b11005 0x1f5a410c6351041) (w 0x18ac41049838bea 0x17cc2fa87ca9043 0x1f542fd88009313 0x281426b49899312)) (q (w 0x281621884d89403 0x11ca509c7050db5 0x19da50ac03f0086 0x285e00284bd0202) (w 0x23a6301839f11d1 0xf72034c37f00d1 0x187a50cc4330852 0x46a50dc71f0b0a))))) (q (q (q (q (w 0x16ca50ec0e302d6 0xdfc1e44a1f882e 0x193c34181d49443 0x288e32387228d07) (w 0x28963fd81a30f59 0x16b611182190b59 0x203a513c5fd1039 0x17242854a29917e)) (q (w 0x1ad4285c8810572 0xa7a515c73f0e66 0x5bc3bf4a2d8346 0x17c440e4a2f82d2) (w 0x1372519c72f1463 0x89c0a54a35832a 0x22c42764a378452 0x2b605688f29163))) (q (q (w 0x23ce33b83ad08e5 0x28e6103820b0679 0x180c0ee83a90a35 0x18dc31487e683bb) (w 0xdfc065845c8c6f 0x117400d83c48fcf 0x3a415b4a3b86fe 0x7e251ec2810bf6)) (q (w 0x1b3c1ca4a3f8346 0x250c0fb43958dbe 0x73444e46cf8c16 0x250e0b4811a8dbf) (w 0x13ba4b8c1cd12e1 0x19cc4f548d991b2 0x65c26e4a418d52 0xae42e5887c9487)))) (q (q (q (w 0x291e0758468948b 0x292601480a70011 0x1ad4074894710f9 0x251e39986e30e7e) (w 0xaca525c4491145 0xa140e4446388c6 0x18043074a4d8506 0x294602f81f8949f)) (q (w 0x294e374812b120d 0x196252ac38708a9 0x17b414d4a57890a 0x11c1d64a598346) (w 0x13840d189ec94b7 0x2d434d49ed8bd6 0x297e141829a94bb 0x7e20e4c1c90a19))) (q (q (w 0x2ba128c19f04a2 0x2be226828f01fe 0x73e0e783930181 0x191a147c05f0775) (w 0x29120e5c6910396 0xeee07480350066 0x462522c43d0b5d 0x19f2530c05101ce)) (q (w 0x298e2f9816b01c6 0x1cdc328839308d5 0x29960c384dc8727 0x7d40fc822d03ad) (w 0x8b601d81f483af 0x1e7e0be81910f3d 0xce643283390f25 0x299e18781a70531)))))) (q (q (q (q (q (w 0x173c43a823f057d 0xf0a11fc62306d6 0x94a534c551086e 0x94e31383e30ae2) (w 0x75a09cc00d0271 0x165428f43e38cfe 0x1e0c19a87c694d7 0x29be16587d694db)) (q (w 0x1a42538c77d0fd2 0x297a127c255049e 0x12e41ee4255861a 0x29ce10a87c494bf) (w 0xf72537ca6f0ef9 0xd41164a758c26 0xdc01881f4845b 0x2742018c22d08d6))) (q (q (w 0x2746281822d8046 0x29de0ce83170531 0x13f253cc5d509f9 0x152427e4a7b8ba2) (w 0x3ae075893e94fb 0x6ea49fc00f03e9 0x139453e4a7f8b0a 0x1dcc0c4876494fb)) (q (w 0x5f43a747198e32 0x16c23b9c951030a 0x15a44e549518b1a 0x6243bf4a8180e2) (w 0x1cfa3cfc79f0f12 0xf44259496992d2 0x138427743cf879e 0x1cc6038873087a3)))) (q (q (q (w 0x13c2541c1750e9d 0x15a43fa4a8589c2 0x2a1e2b984f28feb 0x2a26130826b0419) (w 0x1e5a545c0e313d5 0x58c33e4a8d8312 0x2a462f98a8f81c6 0xd5e1ac83570419)) (q (w 0x16c2549c21f0c4d 0xa6a54ac4370ad2 0x832187c30f034e 0x15c4277434d869a) (w 0x1f3654687cc952f 0xf721a6c3510699 0x2a3625c8351897e 0x1bbc2ae857914f1))) (q (q (w 0x2a66320836a94f3 0x145a54dc1af1175 0x10cc1ee4a9d8b2a 0x1b9e373887c8867) (w 0x16ba54fc0e9022d 0x16141064aa18b2e 0x13744de84d29547 0x187c1eb83d907d6)) (q (w 0x106c15b49bd8e3e 0x106e28c881a856f 0x1f5a20cc4190235 0x18cc4144aa585a6) (w 0x2aa63528116954f 0x812555c1c50571 0xe2c4b64aad8466 0x2abe21884dc92db))))) (q (q (q (q (w 0x208a558c16b022d 0x17ec3e84ab38c62 0xeac28f4ab58bee 0x2ade12f88748757) (w 0xca419d8a891389 0x129c54489c08653 0xca62ae85790652 0x28a4e0c0e31561)) (q (w 0x29b43114ab19102 0x1f3a55cc5cf0c02 0x2ac255dc7c90abe 0x13bc38487030d1a) (w 0x2ac614084e10346 0x22a2127c647049d 0x29dc378417782ee 0xa62454c65d0de3))) (q (q (w 0x21fc36d4abd8cba 0x157c30746db8532 0x2afe352811890ff 0x13fc199832f13b5) (w 0x87c0dd4ac189fa 0x13f453f85009587 0xf7421285b294ff 0x13f4309864106f6)) (q (w 0x14de482853686f7 0xdea482c91f0f55 0x15e447e84a70baa 0x1b26364881686f7) (w 0x2b163dc85431045 0x14f42d58579102d 0x190448987b90b2a 0xbda563c3230a42)))) (q (q (q (w 0x14843fb87b906f6 0xdee2ad837a85ef 0x16ec2db89f10571 0x16ee1a78a988b6f) (w 0xdaa4f8c16106d5 0x38c3e64a99956e 0xdec3fb47cd81d2 0x5844b0437b902e)) (q (w 0x2ade2ca8a9492c3 0xa6255ecabd0e7d 0x129c3204ac98d4a 0x2b362bf85b29597) (w 0x2844567c5950419 0x2b462c085d50c2a 0x832569c59307b9 0x164c49a4ad58b02))) (q (q (w 0x2b5e11c85aa926b 0xf4256cc57f07b9 0x90c56b43d18a52 0x17444ef88fc8487) (w 0x277e2ac85790b9e 0x72614282830391 0x1f5c40e82810145 0x152438d4ad78346)) (q (w 0x2b6e2aa87f08e37 0xc1c2b8892f0535 0x2b7e25f84d295bb 0x185455144238846) (w 0x2b861f5871e9547 0xcec3118aa30c4d 0x24562fb89149547 0x187a17dc2fb0679))))))))) (q (q (q (q (q (q (q (q (w 0x2a4c45d4ae195c2 0x27a433648bb8b0a 0x2a4e0ce829a93d3 0x23404582450755) (w 0x2536012894c8757 0xa224f0c52913c1 0x179c4d642898bf6 0x3ae2fd80ea935b)) (q (w 0xbe24cfc5e7133d 0x154449a42f98c0a 0x84e2f68212926b 0x1422118c5f70461) (w 0x179c4cd4ae3890e 0x1b7e2fc86de9337 0xc3a4f6c52313d9 0x17a4543430f8bda))) (q (q (w 0x2b462a78ad0950f 0x298a4a3c5fb128d 0x17e42db4a63890e 0x90612083aa8b6f) (w 0x294a117c1d1045d 0x17ec1dd43ab8a52 0x294e05d8a908777 0x28a548c5291561)) (q (w 0x17dc1c940a38346 0xf5624283d48727 0x8c20d5c5fb0355 0x17e411742318a4e) (w 0x294e2438a52845f 0x2b12548c5ed1521 0x17c2844ab185aa 0x2b962e7860e8a13)))) (q (q (q (w 0x2062573c4b909a5 0x2b52574c5450a6a 0x2bae31186270c2a 0x165c2d84aed8676) (w 0x16c08e4aef884a 0x157c40b4af182ea 0x184c4de4af38fee 0x220432180a295eb)) (q (w 0xacc230850c95ef 0x2be62fb86af0e1a 0x2bee2e785d9057d 0x1432072c0e50f6d) (w 0x4c418244df89be 0xc1629781f28263 0xa7a32fc65f0cd9 0x17243294afd8342))) (q (q (w 0x1b9e07485fb0dce 0x14461ee85990a21 0x137426b84311519 0x1eca57fc183151b) (w 0x1ec64ea87b10a4a 0x27563dc85331039 0x1c5e48f87171209 0x173c309893507b9)) (q (w 0x247e25c84d6920b 0x1c6a54ec5cf1539 0x20724eec4e513ba 0x2182580c8170a4a) (w 0x4140044b038306 0xc9c4a4820c820b 0x14ec29287ee864f 0x1fb429888108a77))))) (q (q (q (q (w 0x1754311453b8a76 0x1fc429587ee9293 0x2704071883a960b 0x21dc38286da9077) (w 0x11b408b46db8346 0xa640d486ec88db 0x284a533c5ed14ce 0x3144d74a1390ee)) (q (w 0x105c1b8828e935f 0x37433f84dd0c8a 0x47408c81d702c2 0x19bc34386d314c2) (w 0x121402f81a30db6 0x3763ee87d90fbe 0x75e3dd82cd0f79 0x244c33fc5950b61))) (q (q (w 0x117215ac2b504ee 0xe144648b07804e 0xdac13188749613 0x10ec2a882b49617) (w 0x299215ac7631046 0x1e943fb87630872 0x14f45094439901e 0x12fc044815c94cb)) (q (w 0x160c1c185028113 0x2c3e06a8456961b 0x38c3ca80590ea1 0x2b4656886228ea3) (w 0x1c560ed86050e29 0x2c4627281b11191 0x2bb413a843d0cfd 0xc2418a86948cff)))) (q (q (q (w 0xc2c18b86948613 0xa640d386ec862b 0x84c1b88870834f 0xfa41c346ed8352) (w 0x2c4e00784f090e3 0x26de2bf89b710b5 0x175c226894101a9 0x2c561be879d08ba)) (q (w 0xf72516c5ed1459 0x280426e8b179376 0x1d9438c891f1633 0x103c1ee47198992) (w 0x22ac1c1851b0a2e 0x175c30a861308b6 0x145e2a684e50b9e 0x24222a6c487121d))) (q (q (w 0x95c0fc48ab831e 0x243e1c183dc9213 0x188c3ac85850a2d 0xf8a28bc93d0322) (w 0xd3458543e38c8a 0xcd40a58a37105e 0x64449e86231406 0x112c44d4759866a)) (q (w 0x110422b482f8c26 0x68c0ce81aa946f 0x145e19a85168357 0x24f2585c9770e49) (w 0x2c2a58dc33515a2 0x15141474b0b92ea 0x203c3ac87d6963b 0xa040d54b1f8f26)))))) (q (q (q (q (q (w 0x203c28b82ee8357 0x145e58f82ad0f26 0x1ee43b185530cfd 0x1f6a33fc05f00b6) (w 0x111452347db81d2 0x187c14688c0948f 0x230657d82bf0c46 0x2c7e06180cb0011)) (q (w 0x257a042c085012d 0x10c41ee495f81de 0x218426e8a010d7a 0x1b6c4ac86e09643) (w 0x235e46b829892b3 0x189c30a85810b75 0x2fc32745bb8c46 0x175c52a4b23816e))) (q (q (w 0x152c26e89bd1376 0x183c2aa80cb0246 0x26f64ba85fd1616 0x223e0fc888f0531) (w 0x296218acb230629 0x25d456d4b0b8502 0x2c8e23f882695b7 0x1dbc172863b0fb1)) (q (w 0x1204591855515b6 0x112c22b4adb88fa 0x2c9e172877c964b 0x12045918b298fd2) (w 0x2be41b086e89657 0x73435388770c86 0x28a45954af989c2 0xb9c3dc4b2b8992)))) (q (q (q (w 0x2962597c77d165b 0x14a457c87930622 0x1f5c40b89970502 0x2ca41ae82e9103a) (w 0x180459781e913be 0x2cac2b2860f0ba6 0x2c8c56d82910902 0x1f124efc47d0fee)) (q (w 0x2be63be8adb85be 0x277e24089df1646 0x2362109c0bf0425 0x68c2f683ab0b3e) (w 0x112c22a43ab89c2 0x2c8e36588268b3f 0x111a595c3170409 0x197c08b4b31839a))) (q (q (w 0x197e0748281039a 0x28f415c83171559 0x19b443b865b133e 0x3a414081170cde) (w 0x28a556c0bb0be6 0x190c3878a2d017e 0xa0435786b110ee 0x28de0588a36817f)) (q (w 0x20ec3378877108d 0x16ba423c0bb1516 0x1a944cf4407880e 0x7344f989e69667) (w 0xa724f9c2810a66 0x19b443b86e313f2 0x5cc05d81170cde 0x4d24fcc28101d2))))) (q (q (q (q (w 0x22c0ae8159093e 0x228c22b80c30012 0x56614882ee826b 0x11a441e85b90539) (w 0x19bc33688770dc6 0x16e4415415d822e 0x19b443b86e30de2 0x2ec02f811d0cde)) (q (w 0x15244ee449f82e6 0x5f42dd482b8af2 0x38c05d815c93bb 0x2cde170877c966b) (w 0xcd43c98167166a 0x1e9422f84b1060e 0x1494298837a9673 0x25a64b489ac9677))) (q (q (w 0x1f6c0b688c70cf9 0x188c164877d0bae 0x179c59c8b3b05c2 0x3b45984b398f4a) (w 0x11a451b829c9663 0xb2c3be4a37907a 0x1e4c59eca531677 0x1ccc59887d7066a)) (q (w 0x1ee42f389d50c16 0x12c43d2881d1672 0x179c59e4b3f88be 0xf4259ec9d50f4a) (w 0x15c451b8817052e 0x38c0b6867d10ca 0x2cf43c98a71127a 0x1b8c59887d7167e)))) (q (q (q (w 0x1cd4399865d0e0a 0x1ee44ea860b0e7e 0xd744ef881d1672 0x1e9422f84b10bce) (w 0x1b8432e88d6852f 0x205c39f87350346 0x1ee4563882b0c16 0x59c59a877d05c2)) (q (w 0x277c18383350f26 0x117c25885e70522 0x126a0b3c2970f4a 0x20c41c486230b9e) (w 0x2cdc545866d0dc6 0x76454e449b8aa6 0x1e4c57686231292 0xbda24dc5530936))) (q (q (w 0x2c436d42f78a8e 0x21942eb881708ae 0xbdc30587350c46 0x59c24d87b905ef) (w 0x179c4ef87a5052e 0xa5e16487d682cf 0x126e3c98173155a 0x20c60a6835d066a)) (q (w 0x1df441889dd0935 0x126e0a6835d05c2 0x20c605d80e70de1 0xa043778a59102d) (w 0xb2c09a87d70bae 0x35c418877d0302 0x126c3dc85e7146e 0x1e4c191830713be))))))) (q (q (q (q (q (q (w 0x59c199834f066a 0x1cfc32e89130456 0x19f209ac7330dc6 0x1cfc32e80bb1062) (w 0x2102199c5e70c16 0x296405888170af2 0xb2c3eb8281133e 0x4d426683330efa)) (q (w 0x2754305873f0cba 0x59c24d87b90bce 0xcd43c9830713be 0x29ba1a7c9130456) (w 0x133414d83330502 0x1cfc09a81a30cba 0x2b1c415860b102e 0x244c3c9822b069e))) (q (q (w 0x179c1488307066a 0x277c0b3849b0f72 0x1ee42f382f6826b 0x59c09a89df0936) (w 0x4d648c8b23104e 0x4d40b3c24d104d 0x2ec0b9865e826b 0xbde36d866e849b)) (q (w 0xa0407688a10dfd 0x26ac59887328667 0xd3c32c837a869f 0x173c535434f81da) (w 0x21ac19b8949064e 0xb543dc437b865e 0xdea1a7c32f069e 0x111c23381c50712)))) (q (q (q (w 0x1f144d587330dc6 0x16ac4fb8ace86f7 0x13942a48acb094e 0x1ee41bd88170af2) (w 0x3b41a7881d05aa 0x1e9453987c5065e 0x277c22f8b230962 0xdc4322434f826a)) (q (w 0xd3e1a7816686f7 0x126e2db8a2b0c15 0x5da253c2d70f89 0x19d4253877d01d2) (w 0x1ee43b189ab0e7e 0x1f1419782d5092a 0x25c4253877c899b 0x1ad444080c108c6))) (q (q (w 0x7344d5873f0e66 0x133419f82d50f72 0x219440b44638f8a 0x1f141978463099b) (w 0x46c15a84a888c7 0x1df4074817702e6 0x26ac39f867505ae 0x118c40e84cd0f72)) (q (w 0xb544398793065e 0x277c5918a730f8a 0x59c1a78635026a 0x1a8c52c4135904e) (w 0x160028698856b 0xd3e2c0821b0b5d 0x118e3e383110f05 0x12a63c089f90ecd))))) (q (q (q (q (w 0x13363c689f90eed 0x16de07680e90ec9 0x191630784f50b3d 0x197e3b6863b0ef1) (w 0x57408b85c10b69 0x1e2c22382b482bb 0x12a44fc81cd01d2 0x160c1ee42b58502)) (q (w 0x228c34c84548953 0xad43be45b58c3e 0x12c41838335099a 0x4e451642b588be) (w 0xf44384868d0cba 0x17b429481a31522 0x188a09cc1cd0502 0x17f42f785cf056a))) (q (q (w 0x29b405d815c856b 0x5b431184cd860e 0xad43cb876b01c6 0x12c41ae85cf0c02) (w 0x9343c942b588be 0x1d963be86ff8bf6 0x27ac3b3c6a51459 0xa043c9878b8176)) (q (w 0x1d9c08d482b81d2 0x1dfc02f80bb02e6 0x3a4140882b0f36 0x20742aa877d102e) (w 0x205a3b2c7b90eca 0x1ee43b3c81d0272 0x1d9458d893d0ae2 0x1dfe16687a68ecb)))) (q (q (q (w 0x20f2415c2cd0ed5 0x38c336878b0dc6 0xb343c1478b9516 0xb343cb47838f16) (w 0x1e0e22f84b10f06 0x20ac3c182cd0f9d 0x183a3c1c7650efe 0x20b43e4478b8aca)) (q (w 0x1e2c16687d10f2e 0x1e0c58d877f1056 0xb9428e82b50eca 0x1c1c2b88092856b) (w 0x165435385ab1422 0xc1c48983650536 0x28b2049c54f0bda 0x153e05d81731552))) (q (q (w 0x189a3b2c8110f1a 0x1e1c29f809315a2 0x205c2aa81a30a9e 0x1df407486ff0eca) (w 0x16ea049c2810f72 0x24c37fc17d066a 0x1d9616687d68127 0x147417282b50126)) (q (w 0x24e09a89df0f8a 0x197436f835f14b1 0x1ba215ac2810d6a 0x1c9c363801512de) (w 0x8dc1f285910e42 0x1c444f0840107fe 0xa043f482b50e12 0x4e429481a3039a)))))) (q (q (q (q (q (w 0x4d416987d70c36 0x5428e8816802b 0x167409a8975103a 0xba200ac0930f72) (w 0x8de00a8093055a 0x1e943be882d0fed 0x127c1258202856b 0x14a40d183110176)) (q (w 0x5e41c585bf01ce 0x2b7431140e780be 0xafc57d827f0e76 0x4ac466424b8bda) (w 0xd64125412b9216 0x39c06b879315da 0x14a427081a30b7e 0x4ac0e2838b02f2))) (q (q (w 0xdbc32a40e780be 0x1c140fc89e107a2 0x36c36c86d30d1a 0x39c26584af095a) (w 0x1df43fb838b00be 0x16744ef861b0fd2 0xad429481a30bda 0x39e09a86010f16)) (q (w 0x183a095c6d501b5 0xd7e40b82b58ab2 0x1f5c30087b901ce 0x24c00a8135046e) (w 0x24e564811c802b 0x2072073c3110176 0x4d400a823792ea 0x3a444a40158f8a)))) (q (q (q (w 0x1f5c3be87f70502 0xc3c1a08a5c87ff 0x19d432e8a3d11c6 0x16fc37580570d6a) (w 0x3a40bc828108ce 0x1a94471430f8716 0xd0618880bb14ce 0x127e2e785d30b69)) (q (w 0x1d821dcc8b70771 0x1d8c0e1817b010e 0xee4026805b0402 0x1e4c576820704c2) (w 0xc3c26584b10682 0xe2c0e281d303a2 0x117c3fb83ff0a4e 0x1fa40bc88170ace))) (q (q (w 0x1f5c173877d01d2 0x5416889df05c6 0xc1c0ae417b826a 0x5e422b86230162) (w 0x21ec47141d181d2 0x74e14083110176 0x20bc1308aef07b9 0x12c40e9879315da)) (q (w 0x174c42d81d10956 0x3a40bd878b0b9e 0x159c22f87e90efa 0x17b417382d10fae) (w 0x4d400a82e3102e 0x29d4377417b93be 0x16ac2d984350812 0x16fc02d876304ea))))) (q (q (q (q (w 0x74607481790af2 0x74c47185b90aed 0x29e20e9c0e90176 0x1e4c194882f121e) (w 0x74425584b103a6 0x1e2a0e8c45f0716 0x1fda0e9c37d14f6 0x7463f4877d03a2)) (q (w 0x1bbc53c8613121d 0x15e40e981d0861f 0xb8c3eb856702f6 0x5417382d113be) (w 0x1f1409a8237026a 0x4e42d083aa802b 0x171c26f417b839a 0x4d20e8c6530572))) (q (q (w 0x132400a8a291652 0x173c579860e8653 0x1e4c0e889410716 0x14bc12681cd02f6) (w 0xa042fd813513be 0xbdc284424d81d2 0x5841b6841885ef 0xbdc058874d08b6)) (q (w 0xcd449e89410bae 0xa0440b854f0f26 0x107c02f854501d2 0x2aac28d42f79046) (w 0xee433683890cb6 0x17ec05d81730a12 0xd0602f80e90502 0x25042c186130a21)))) (q (q (q (w 0xd043c9893d1546 0x107c17b84e50a96 0x289c2aa87f70a8a 0x4d44ef824d103a) (w 0x5451487e91046 0x1684509424d8992 0xca4126876485ef 0x28a409a87e90f72)) (q (w 0x19c2126c4c9002a 0xb8c3f4412b8256 0x132451481350653 0x5600a87c5049a) (w 0xee2126c2df0ef9 0xe2c02f86590996 0xd840f7434181d2 0xd8608d84eb0ce2))) (q (q (w 0xeae37385cb03a1 0x1d8c21d83cb0712 0x1fa41b0804d00b2 0xd043fb856505b2) (w 0xd060e680e90bf6 0x205c3fb857903a5 0xd0429085290a6a 0x1e4c0b9813513be)) (q (w 0x4d411b801510e6 0x5412687b9096a 0xb643f441d3826a 0x13240e98a29049b) (w 0x5416e8135002a 0x1d643c94015826a 0x1a6209ac0b10176 0x1154451836710c2)))))))) (q (q (q (q (q (q (q (w 0x173c2e9861f0c46 0x1e4c52987a483a7 0x6540c881890efa 0x203c36487c11642) (w 0x1bc21a0c8270f8a 0x1cfc33a865d14c2 0xffe1b38b2086c3 0x107e2bc880f0c4e)) (q (w 0xd02256c1951641 0x1b721a0c015083e 0x175c2b8845b06da 0x107e18386230c4e) (w 0x175c2e48a970c3d 0x68c382895914b2 0x1c1436d80b1083e 0x1cfc39a865d083f))) (q (q (w 0x12c64ae8298895f 0xdb42b880b10dba 0x112c2cf861f08ae 0x16ba25ac1a30c26) (w 0x190455044cb8826 0x203a26fc3231226 0x48c22b44eb802a 0xbce1798b210a23)) (q (w 0xc1c3dc84b5102d 0x174c17944b58d92 0x138446c81c50496 0x59440e87d701e6) (w 0x1d8c2d882570aa2 0x28e417d879304f2 0x64c20987e70f4a 0x1df43fb81830316)))) (q (q (q (w 0x121c2418b2109a6 0x109c2f984af0c16 0x1b243dc81a30fd2 0x160425a83dd102e) (w 0x3ce3e085710afe 0xcf41ee8413069d 0x62c1bc8437109e 0x2c8422a877d0fee)) (q (w 0x12bc30584870906 0x1b242eb86150c26 0x17cc30f87b9102e 0x13ac1a080f30f82) (w 0x21dc20f40f38f8a 0x1534072424b8bda 0x3cc41340e58fe6 0x1c2418888a881e7))) (q (q (w 0x2436e8793005e 0x2c4061836d132e 0x115c22a88a30efa 0x12bc115860b090e) (w 0x205c3f486c9041a 0x209c3e087c50f72 0x15c42c085d70c2a 0x3cc31386231232)) (q (w 0x175c17940f38682 0xd0427580f30dde 0xbce0e6890a81e7 0x5840b185bb0f49) (w 0x24143fb805f0236 0x19d44408401103a 0x182c2c8873f0e66 0x3a41fa822b0d6e))))) (q (q (q (q (w 0xc9c2f28749090e 0x18f43eb877d07ba 0x1ee440b86c90f26 0x21cc2ce80150c36) (w 0x252419b82c106ba 0xd064358613065e 0x175c197893104a5 0x121c547425390d6)) (q (w 0x246416b8340883f 0x3cc19786270afe 0x196c15b4341904e 0xd8c36286bf0e12) (w 0x179412b80ed068a 0x205c36487630f4a 0xdb418385710fd2 0x21040b081930306))) (q (q (w 0x334590845d12aa 0x3cc3dc877d0be6 0x1f5a15bc34109d6 0x3cc15b877d058a) (w 0x43c15682f0856f 0x12ac42787f6895f 0x12d608d846900be 0x2b6404684bf02bd)) (q (w 0x35c07187a506ae 0x112c056861f096a 0x2b610585d70882 0x17c105c0590871) (w 0x115c0588a63023a 0x1ccc33a86e3015a 0x5c4193860b0e7e 0x1ee436487930fae)))) (q (q (q (w 0x12bc40b85e50fd2 0x121c2f9833710e6 0x3cc2758015056e 0x1b62056c8270682) (w 0xbc41db8afb0cf2 0x152440e82b78716 0x16bc2d482390476 0xdb448784270b2e)) (q (w 0x1fdc426877d08b6 0x25b2178c5d70f3a 0x2484338881d06da 0x2c4154811d0e36) (w 0x5c42a3805f05e2 0x1df43fb8327090e 0xcdc19c87e90f72 0x219419786130af2))) (q (q (w 0x1bbc2eb879d109a 0xbc627580f3015a 0x14842a482b71035 0x16bc2d482390476) (w 0xdb448784270b2e 0x1fcc02f854d08b6 0x21343bd87b70f3a 0x14844b642398bae)) (q (w 0x13fc338881b06da 0xaa4072871b1242 0x153402f82390162 0x1dec3f9832702e2) (w 0xbc43db87e50f22 0x184c197884d0f3a 0x1bbc43285d50bae 0x13ac19b80ad0af2)))))) (q (q (q (q (q (w 0x2baa056c0f310e6 0x258433e40e59226 0x1cfc35a80e9147a 0x3ce2f9848713ce) (w 0x2a6c54489c50419 0x15742bc85d50c2a 0x9cc4e289128473 0xc1c05d872e8477)) (q (w 0xade4a086230f26 0x2ec5298b2b1465 0x283450587930aa6 0x28f415b861307ba) (w 0xd74305873f0d6a 0x1df424385f304e6 0x20da178c281095a 0xa5a19ccb01156e))) (q (q (w 0xbc6072822b05e2 0x21ac313861315b1 0xce417887c5065e 0x39413988170bca) (w 0x121c157823085e3 0x1df43fb881d0bca 0x16c42908553102e 0x109c2cb8591152a)) (q (w 0x1d2435b82f107ea 0x167400a861b0c7a 0x17cc256827306ba 0x264a157c0e50456) (w 0x2ec4cf42f182de 0x2b415784ea8683 0x121c241876e855f 0xabe157882686af)))) (q (q (q (w 0x210221ccad90c4d 0x182a257c6bd15b2 0x267c43b8735106e 0x10e418384af0162) (w 0x10e62f987c10d7a 0xe243f483330f49 0x213c2558b030e62 0x24b2199c4390efa)) (q (w 0x112c1888439918e 0x1fa41ee87930f4a 0x62c0c18a8106f2 0x120c3fb877d1642) (w 0xcce3e287c10666 0x1f5a25ac43109a5 0xccc3be84ff859e 0x146e4db83dc8667))) (q (q (w 0x207228ec05b1439 0x119c33f85278716 0x38c2a7ca1d0f26 0x12ac25c87a514a6) (w 0x1ccc371873f0cea 0x15de2f984870c16 0x22ac3d2851d0ec5 0x128c17e833d025e)) (q (w 0x187c31185810aee 0x1f143f486130896 0x121c305873f0cea 0x8c440e451d8be6) (w 0x282c2d785530b1a 0x187c30a8a890463 0x14741ee857f0862 0x20dc30587331102))))) (q (q (q (q (w 0x1f042f988170fee 0x57228ec333090e 0xc1c058857781c6 0x2b9c31184570f4a) (w 0x1f1428d86130896 0x218442781610956 0xccc243851d086e 0x33606684ae8667)) (q (w 0x172427086830571 0xeec22d836d09da 0x46c05880b90166 0x19d435a80e90cfa) (w 0x1b8c39a87050e7e 0x17942f9860b0e66 0x2cc16187d68167 0x184c225861f0ae2))) (q (q (w 0x21cc3c9822b03d2 0x205c3fb8483106e 0x15fc21882308167 0x1ccc44080b307ba) (w 0x3343be81710c16 0x20dc3c985e50906 0x17cc40b87e90fee 0xcdc193826110e6)) (q (w 0x1df40588a628167 0x179442684570f4a 0x1fa419c844b15ce 0x15a450583dd102e) (w 0xc9c13080b3086e 0x1442059c333066e 0x2e60c184c70896 0x1b8c51b80ed09fd)))) (q (q (q (w 0x182c39f87330cba 0x1f1425583110906 0x1e4c3f487f7106e 0x60c0c584d30f4a) (w 0x1f0421385f31642 0x38c423854e819b 0x8c625584bf0f4a 0x1e4c02d88ab0ec5)) (q (w 0x1cfc33a8a53143a 0x2bc2161c5f30c16 0x61c3c987630176 0x23dc16187a502fe) (w 0x1ccc33a86e30462 0x20dc3e2860b0e7e 0x1f042f987e90fee 0x33606683570efa))) (q (q (w 0x1cdc1c984970e85 0x1c8439487230d1e 0xd541b8836f0b22 0x1b8c44084ed0b9a) (w 0x182c39a87330e0a 0x20742f284e10716 0x154c40b87f70efa 0x16bc2d885710a42)) (q (w 0xc9c11582610b2e 0x109c1fa85f30b3a 0x33416d8357066e 0x21d419d8198819b) (w 0x2a54398826104ea 0x213c2118413081a 0x2952066c0cd10c2 0x33405942319146))))))) (q (q (q (q (q (q (w 0xabc05684eb104e 0x9d4037831c8167 0x28e406a8199000e 0x2e609f84370172) (w 0x2cc3778239061d 0x3a41d540ad815a 0x2ca066c1cd0167 0x2c5a059c1cd0716)) (q (w 0x8e60ca84dd15ea 0x1072157ca750e3d 0xb0e197886b05ea 0x1e4c28b875915ad) (w 0x1b6c05880bb017a 0x1f12199c77d0522 0x220415783330586 0x1cfc39a87330d1a))) (q (q (w 0x1ee440b85e50c16 0x8e429b85f3002a 0xb0e22f80ad09d6 0x8e416184870ef9) (w 0xb0e27580ad08be 0x21219cc91b0fd1 0x30c136800900c2 0x25341918913087e)) (q (w 0x286c3ce88a308ae 0x112c2cf86231282 0x13744dd83dd0c26 0x279a030c339032a) (w 0x8ac05d85e706c2 0xc1c48987930f8a 0x17cc311894110d6 0xaa45614085890e)))) (q (q (q (w 0x160c58680270c4e 0x184c48783dd08b6 0x1df404285d50bae 0xb0c03087b9158a) (w 0x9b627580ad0672 0x107c284820b15c5 0x1e4c16080b10fae 0xccc3e2887304a6)) (q (w 0x19d434687051102 0x182c39f87350e66 0x205c3be85e5090e 0x14dc19c8a070f72) (w 0x13ac2f980ad002a 0xab4177420b84da 0x58406b823e84a7 0xf9a11fc11d0232))) (q (q (w 0xaa631185d70d42 0x16640f183a70a3d 0x197441881188587 0x179c4f3873f0cea) (w 0x1e4c3e2822b0176 0xc1c19a832f1226 0x8fa191c4870be6 0x94c3eb834d026a)) (q (w 0x1f144f3873f0cea 0x16142ec84870be6 0x1fdc02f83230c4e 0x1df404285d70f3a) (w 0x33410a41358f72 0x24161881d0716 0x4d415480d3018e 0xc8c3138585041a))))) (q (q (q (q (w 0x18543ce87f700be 0x121c2e785d50bae 0x1ee4562877d010a 0x9b41058339140e) (w 0x2162f984eb015a 0x8e209ac9e51609 0x2ec3c9406180c2 0xc1c19a872f0417)) (q (w 0xbd446780f2842b 0x175c30a8269042a 0x121c2f982af056e 0x1843be82810bce) (w 0x2b4275808508be 0x8fe16a87c48473 0x21414b80850472 0x189a11cc0ad0e8e))) (q (q (w 0xadc10a86130952 0x17cc3e282970502 0x117c030877d090e 0x21411c82d5015a) (w 0x2c4458a425389d6 0x150429587f7103a 0x94c136c5211046 0x117c030823905aa)) (q (w 0x18604284eb015a 0x2a6405d81910f25 0x28f4134833f01e6 0xadc10a86b50c2a) (w 0x279c14b82810e7e 0x121c2f987c50bce 0xb540308a070efa 0x9b2079c4eb010a)))) (q (q (q (w 0x281c07987471562 0x21427580ad00c2 0x116a030c0ad0672 0x29406a40858ba6) (w 0x3ce2c38626815b 0x28f210ac42d09a5 0x18441342398656 0x4de09b814880c3)) (q (w 0x39a129c8c30a11 0x1f72073c1710346 0x17dc06642699452 0x3b41408894819b) (w 0xb9438c876f0ed2 0x92c38682f284db 0x73413687bd0fb2 0x1f82136c6091092))) (q (q (w 0x20aa14bc777095a 0xb4c3e342a985ca 0x9b2154c2a90eda 0xaa44ba8297049a) (w 0x15b44de877c84db 0x183c22f826d052f 0x175c118426d893e 0x189c311857f0553)) (q (w 0xd9c26e42b787fe 0xbce3118ae10587 0x11544dd82c305e9 0xadc17985d70462) (w 0x85c1bd88a6856f 0x1b943a5838b0b9a 0x18fc3f086870da6 0x186c2ce89750496)))))) (q (q (q (q (w 0x68c0308609002a 0x2c406e42c3890a 0xb0c2b687250a0e 0x1ef43ec82e9055a) (w 0x183c00a82b70f52 0x13ac136810f093e 0x1a6420e40dd80c2 0x34c136c6270c46)) (q (w 0x93406e42c3854a 0x2a443dc40dd80c2 0x95c0b242f38f8a 0x1f0c3d0875d0f1a) (w 0x1a6400582f30f66 0x48c420845d0ae2 0x2c840c181930316 0x25d41ae82ad05d2))) (q (q (w 0x95c360836285e7 0x1e5c3aa824b0e8a 0x64c0c587a708c6 0x2c8416981610306) (w 0x261c14c418b86ba 0x8c438485d70cba 0x17b42b8857f07a2 0x1c1c4f041938346)) (q (w 0xc8e22a86a706da 0xbcc445818b0ef9 0xa5c06e806109d6 0x13ac24f860f08be) (w 0x26c3a9418b80c2 0x7c012841500b6 0xdb434c84d31162 0x117421385710b4e)))) (q (q (q (w 0xa5e3d584af1082 0x12ac25f883b0f29 0x8c41ee84d30882 0x121435e857f0b4a) (w 0x166c2d742f38f56 0xcf41eb89bb0436 0x175c30a8a390462 0xbcc313861f027e)) (q (w 0x12141c582970162 0x17dc1ae8b210f56 0x29340fa429789c2 0x1974395829b04a2) (w 0xc1c20a87090136 0xf44005801f004a 0x169c34c862309a6 0x11742eb84270ae2))) (q (w 0x183c22b84af1082 0x1a1c0d185ed093e 0xc8c14c42518496 0x189c30f83070bae) (w 0x68c12880b10326 0x43c24f860f052e 0xc9c5ed12ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(2,1067478469435760787),(8,8412530502476195242009),(10,16979337303),(11,126033025614159698469126149),(12,515044718053547161499015979150),(24,56830500705233119050761780671291883527),(28,589428544812893830389098058355097890750473),(32,9076843046387410083975),(48,16980574295),(50,905307647540011140),(52,936859236700397701),(60,13208413748962577801223),(64,13909241365938074451976),(65,72845455265533977341075596),(66,16577495188),(68,68009715161141307633746065),(73,217895582757038166813528195080),(79,1013431975842226336),(81,7261835529744121302002566739337220),(86,6641530511650326749316),(87,100615985537171),(89,2393581855892155343009932246327321),(92,1477494086755402909935396888743658195646283977938424660100),(95,93997782959210404992327709),(96,13208413748962578186278),(102,257522661258232982507327135769),(109,812120101089506725772310945817),(110,626466576029574744364517351488),(114,139104395731118),(115,250090486701993780275893706760),(117,1396163717401862163),(121,9335133490565619351724),(122,118207768879236),(124,12147925126),(126,122060220588185),(130,824246153117843588),(134,963857191877664901),(148,106114751266832),(149,695753737396680979931793268761),(152,75565944255605904046964895),(154,1080990367828877417),(155,4422043195277604745055464609431692),(156,3984960646211910934569),(157,89464348029139843910148101),(158,837758051981418645),(161,8227964015537009361036),(169,123709957988553),(170,31240428001224638872843214172353298568),(171,123709488226505),(172,1116992774421545013),(174,1906764406486521671394827677384724),(178,26296534901074886576562205),(179,16644571233),(187,84628386437713650757320721),(189,292188005263140551772613287977),(197,5132014190834719315923921531494424),(201,1551071833293430570346605419318152052215968902864938901529),(211,6247269390541419492073832160739332),(213,51509349549918677013035279974718914564),(228,487303957653347351237809644871129435021316),(229,143617668984422448746939432964),(231,108203325431501441642864647),(232,19608222563468536569923854163635388438),(233,9335165022911447441601),(235,1121495267557163060),(238,8560329705974398263431),(245,93696104699460626340372505),(247,15680200863405396246536),(248,981902929958609095),(257,2109588490735310581555671108583432),(258,2361467001749538963486),(261,85765463941141),(265,11363649242107862032389),(266,123709957972169),(267,89464348038143194538647559),(278,98967322140813),(279,108210298305266000844955695),(280,125358420099272),(282,1648379043718479911),(283,16712081510),(284,2352974934330993486388430870093844),(285,626470506366942352223598256297),(287,12953395252),(288,609136323133382041685091147919),(289,1085497268139057319),(293,15385724025360873857065),(294,16711589952),(295,34154294447124747430969348),(297,157905641524019472509724351905037805625364),(298,11363757363134139375652),(302,7121289985950398791696),(308,131956429291616),(310,1139536063473614980),(324,1396163716931960851),(327,812120101089506725772176728089),(332,1387141674136010772),(336,16712130646),(340,138004011778248),(343,1139542662422577356),(345,1396149973036613654),(346,136905708413157),(347,1139536065151434945),(349,1121513960731312182),(353,1139536063473557653),(376,84628054328759732505067537),(378,139101979844796),(379,1032476148755788922574353014804),(380,8892375605650314944687),(381,7084410015749225414812),(384,1108009767241474203),(386,89464680079540369936924708),(388,1819489987679600669),(391,1139543212245500073),(394,2250741493063529701382),(398,4219251282054889266484086431613062),(399,106115557138606),(400,106115557081245),(403,139100369043628),(404,16711491648),(411,139104395632813),(412,16107700345),(416,93091752492638501932867609),(421,999917328870596740),(422,106115691372716),(423,9335137999663073304749),(424,1013432526336262303),(426,108203214782563847118823494),(427,900803496478711895),(431,136905708413028),(441,2454463750953809558968432324689928),(448,8892362091551219982469),(458,30830929165428868883472390),(459,968389382095954055),(476,2109588500407897883215809248149512),(477,846844681869239042170750574599),(487,1576312652513779742),(488,107598678076772488547999780),(489,1482899),(490,56826890376898315890425389822840610820),(496,107598678076773038438522948),(497,49183545467196757096742478844696510468),(509,108203214755541699263078479),(512,13208364209366676987945),(513,31133566412661804285370376),(515,8892402629996657107120),(524,2109588500407897874208609993408520),(525,74962182511230070920511590),(526,2056388),(528,287233222680611878381157646344),(529,123708951306399),(535,132505782591689),(537,1013429776953229457),(540,519969878558654775493979971615),(547,124825059259460919339827222),(552,9187514494832574906515),(563,12617996333166656798742),(566,232759326963731751916120752148),(568,1108007568553951367),(569,122060220711062),(572,1013428127551529110),(585,89464348038150891455676424),(586,8892199942722308792465),(588,16912425057),(589,2454463749140420897131271312162838),(591,139104798671048),(594,14430085321),(595,12953264180),(596,1139541013222342862),(599,1139543210701947028),(600,1607818055877165076),(602,132506252460237),(613,8892393615649570152624),(614,2821301551325359725395969450504709330975268886),(615,10957762314144546209800),(623,76473450484232698465886397),(625,218259904036963),(629,16980377687),(644,693273021577906737622934560788),(645,8377402724799867251619418779992086),(648,14094180505),(652,1071984270166769830),(659,126449676263495),(669,1035953272043544681),(678,1117002664724062233),(682,16711999689),(695,9150634525732254580777),(699,1906764406486521671394828080062484),(719,1794244),(726,8892402627796626940069),(730,1139548159980749000),(731,711652309847171095),(735,232759326963731751916120752136),(737,1761476),(742,12618036865012607426579),(751,68916557090809215412502669),(776,257522057164172478927826354196),(790,16912425025),(795,138551350993009),(800,132504104681649),(801,3481897),(802,1121531563052146907),(803,218254266122244),(804,9076838533990616055943),(805,33852284393686771224117264),(806,108202698242201285109932073),(807,222652312633348),(808,224851335888900),(811,36572293687334791498874900),(813,3383607),(814,3547445),(815,1080969473886527512),(816,1044949476249747589),(817,4464598511229095051300),(818,115461875736723),(819,138554572800097),(820,16107700321),(825,3514649),(826,3547417),(827,1040453574142902404),(829,3383583),(830,2454463750953809558968432324689940),(832,3252519),(833,30829305680793252013326340),(836,139104999850165),(837,16712007766),(838,3547433),(840,217707194990636),(841,7895918079571503816727),(842,222105241501740),(843,224854020571180),(844,1067478469435760772),(845,51509674068472335329081600336944316420),(846,11437274089914821238809),(847,905331838540906661),(850,2531609),(853,16913399929),(854,2548009),(858,3547447),(860,1013423729102028959),(861,927837191354376335),(862,139104395944136),(868,125355600846953),(869,16107118689),(871,2454463750953809558977229491585032),(872,1035950524204638342),(874,3481929),(875,3514697),(877,126039851215756278637076500),(878,107598382910851808959569961),(880,126034354072493372836585513),(881,3383639),(884,89464348029142593159110694),(886,7221300425026880611669835067326469),(887,139105000104165),(889,74357424376962982666748038),(891,1035937876733272169),(892,1085493419378811016),(893,1049447026616762533),(894,14698446996),(895,1139543209829195933),(896,8560329705973257527462),(898,3416421),(899,3481957),(901,6936818032816711508116),(903,3481959),(905,8892375604550803300525),(906,574474002033391393988452622470),(907,1080973873006977129),(909,1085497268072390820),(910,103366958029716727928528918),(911,1139548160786202828),(914,139104328908948),(917,900803498021822473),(918,124826092412252981700476978),(919,299617156656059775173943246868),(924,8301741982433502462088),(925,16980476083),(928,8486403092793753395252),(930,100059920719903),(931,131956697145449),(936,50780714243507894331039753),(943,1080943079768596521),(946,16711688246),(947,8486529153998753538089),(953,725166955476254736),(965,136905708413129),(974,15369650377),(975,869283245211238428),(977,1022571721747150195846537592854),(984,1035953269896061033),(998,58337386136381010359820311),(1005,819741999438700567),(1011,13490135173),(1018,8892393616748611764393),(1040,138554572218465),(1049,118210789040263),(1050,2393542229418190921537392270819348),(1051,125357748330601),(1052,103366958002694580072947734),(1054,12617996333166656643094),(1055,2056340),(1056,16980476052),(1057,11437373172956055117855),(1058,93091568025196665124397081),(1061,16980566252),(1063,132506252460233),(1064,1085491220154228896),(1065,2548021),(1066,8707894651363880632489),(1067,10957888426480662511636),(1068,1040449725517078678),(1069,14094541001),(1070,1013428127148531847),(1071,79167588868105),(1072,132506252288160),(1073,11363739315200122454036),(1074,139104396026044),(1075,10268876852),(1076,70126147096801536703266948),(1077,139104999710901),(1078,3088693),(1079,1761428),(1080,1026935627428962436),(1081,16980025501),(1083,3416373),(1084,139104395829436),(1086,103366404595866019574505497),(1087,136905708314825),(1088,3383655),(1089,107900983300638041969311782),(1090,1139532766213980314),(1091,131407076188334),(1092,8892402627796627202245),(1094,16712007911),(1095,257509664014224383754369138696),(1096,1044961022799585444),(1097,3088695),(1099,76171182117838041390874820),(1100,11363716799950899028004),(1101,9224371956382669463709),(1102,11437512784544503603238),(1103,76171219038349435975893196),(1105,1720453),(1106,76171219038349435975631020),(1109,1085491220153868433),(1110,812120101089475198925517692953),(1111,11400484171913575432200),(1113,123709957873817),(1114,7379454324941129851014),(1116,84628054238689389493559318),(1117,1139538264443338925),(1118,864776896871931929),(1119,16106922049),(1120,5132058754258650952861813956640918),(1122,11437512780696078565398),(1123,1720341),(1124,1044961022799282309),(1125,84628054238689389224984581),(1126,89464237222577360865640456),(1128,89464237222577360865640473),(1129,1126035161940942995),(1130,93696104744499372399837215),(1132,2353026940507877404979661744947236),(1133,14430011540),(1134,8412616117600708796470),(1135,1085498367650930864),(1136,89464679944432381115809817),(1138,105565935476894),(1139,9076811512392852299974),(1140,1040455223679312073),(1141,1108003719121903763),(1142,118210789040275),(1143,135254360244374),(1144,118209782145156),(1145,67103316016415098771914884),(1146,123708817088672),(1148,1085491219684516000),(1149,123709756727456),(1150,1139548160853319868),(1151,13490167941),(1152,8892402626148500578480),(1153,1013430327111630998),(1154,76473819441644816452649161),(1155,108203214782563847118823462),(1156,89464347867006408698503176),(1158,8855473062466562695209),(1159,125908712800453),(1160,8855464055267173736489),(1161,139101174472878),(1162,103366958029716727928602697),(1163,1139548160316448965),(1164,16643973207),(1166,138554572218433),(1167,123709756276895),(1169,16912425073),(1170,125355601207437),(1171,16712007895),(1172,138553766912117),(1173,132506252460239),(1175,93393799696301145501483044),(1177,51511398377854841122684939789886758933),(1178,9076883578784056991945),(1179,2454463750953809617551515592458276),(1180,1040449725517054102),(1181,1067452079008948356),(1182,139104060186781),(1183,89464347885020807342358533),(1184,139104999710877),(1185,84628054139606348930883592),(1186,106115690315806),(1187,113944505517487427246546969),(1189,1918587496001439842308),(1190,108313439338637),(1191,125908175888532),(1192,1085495067505197167),(1193,1026932878649893029),(1194,16980082836),(1195,14429888669),(1197,1013431975841890449),(1198,2924853),(1199,93696104843578564000686087),(1201,68916520251368112685056157),(1202,1108003719927685270),(1203,136904097587350),(1204,299612924825390811113144623135),(1205,15348159470078624301064),(1209,2804229396311583113222),(1210,16712081639),(1211,16711999717),(1212,135254830145734),(1213,1396146124343336982),(1214,93696104699460627078701094),(1215,1080994217999245484),(1216,136904097587335),(1217,12214804599),(1218,9335137996365948010660),(1220,136353804632183),(1221,15100272721),(1222,1139547610292052116),(1223,139104932987028),(1224,9335137999112780685444),(1226,11363757332347545362452),(1227,14094147737),(1228,14429692057),(1229,113643491687314119574593577),(1230,138003609215111),(1231,11363739317949035880468),(1232,8892393620597372362921),(1233,15369691337),(1234,14429888665),(1235,15369576596),(1236,125907571744921),(1237,13872496534515737878569),(1238,13872496536165005320245),(1239,1286291),(1240,127008023060630),(1241,125907571474579),(1242,1013424279260496031),(1244,16980476100),(1245,16980254925),(1247,136905372655817),(1248,84628054391829918900232212),(1249,8191340775257029165191),(1251,11437661434118532382758),(1252,1108007568822427798),(1253,8892375602350102446216),(1254,125907571515539),(1255,7932955736241568268438),(1256,71335072983970160288530573),(1257,1135043461646909560),(1258,126455112474729),(1259,72241878047169870420320452),(1260,589329584920792349826102902918),(1261,887308094182588581),(1264,13134545706772720951337),(1265,123709689569481),(1267,13872496543862660726837),(1268,84930507212178157044424729),(1270,107599010140683813456879657),(1271,14429618245),(1272,869299194305052705),(1273,299617156619166284277745000470),(1274,132506251952273),(1277,84628054130599149541924872),(1278,1085491218744877213),(1279,8560320698774741164228),(1280,15101190304),(1281,16845930644),(1282,1085491220154261664),(1283,123708951240857),(1284,8892393620598848618670),(1286,1139543210634780829),(1287,11400619292548458135574),(1289,126034501659974902867107860),(1290,122060220211335),(1291,1040455223410417811),(1292,123709689569425),(1294,84628054391829918900232200),(1295,1085497268139065425),(1296,1044945627757215877),(1297,201761591705604),(1298,8412679160296561352741),(1299,16712130662),(1300,16107962433),(1302,11363649242107862130708),(1303,711654505246302225),(1304,15436030071),(1306,123709018349721),(1308,864795044384989340),(1309,114362699792517),(1310,11437373172956055117849),(1311,89464348029142593159110664),(1312,93392766430894901254365206),(1313,123709018349713),(1314,8892402629996791070865),(1315,103367511432038939214929939),(1316,108312298430598),(1317,1761413),(1318,31131795439656287464644612),(1319,16712007863),(1320,89464347903039054343864345),(1321,299616552193145460409961259033),(1322,1026936177453236356),(1323,255044061059611542252406644758),(1324,11363649245956354228265),(1325,1035941177416278159),(1327,1013432525530955935),(1330,126034981293335217824931860),(1332,8892371098750475092164),(1334,9334903781686459678748),(1335,12952453144),(1336,4295409688),(1337,12952453172),(1339,11363433064927097757716),(1342,1085497268072390852),(1343,626467786025566774630070681732),(1345,5756032705080064180249),(1346,107598678058758090038738980),(1347,107599010140684363212816420),(1349,84628054391823321830498329),(1350,132506251952287),(1353,93091568025196665124528169),(1359,84628054391824421409202196),(1362,16711360566),(1363,16912228417),(1367,132506252320928),(1369,16107151425),(1370,126456051982423),(1372,9335174033398229811228),(1373,9187527987482803634230),(1374,1697890048424574996),(1375,11400484168065083408392),(1376,626468995062080380993931813032),(1378,131952670613609),(1381,9335137994714264338609),(1382,9335137996364538552496),(1385,1085498917339742412),(1386,1139543212782207150),(1389,16711360564),(1391,123709018464415),(1392,1139548160786202833),(1394,16846364904),(1396,1080990361453142057),(1398,139104395575453),(1399,8892375592454497632431),(1401,136904834842696),(1403,8621046651157975999391358970568708),(1404,16710533144),(1406,93091567993669817861308421),(1407,132506251944089),(1408,126459139006569),(1411,13154689157),(1412,127558718603397),(1413,11363649245956488470569),(1415,7748443244663047078020),(1417,881448370657337264746679836677),(1420,139103322194080),(1422,812122821172600858687819816985),(1423,10268876934),(1424,139104395993248),(1425,16644964449),(1426,1794196),(1427,16711688216),(1428,16710631448),(1430,16711360552),(1431,16710434840),(1433,10367615137968720093204),(1437,12953509912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c0bf89f50eb9 0x1e3450e81f90f42 0x92c073866f0d0e 0x1ecc242805f0346) (w 0x1f144ba81930fde 0x18427580dd0316 0x1d7c39581f88327 0x13740c384c68497)) (q (w 0x184c1eb89bb09a6 0xc72128c5b50462 0x35413d80030036 0x13740c3818f1472) (w 0x2b8411383f107ae 0x1134311861f0e3e 0x94639282510bae 0x68c36d86870495))) (q (q (w 0x9443e2810f0f72 0x43c0c987250162 0xd74275845f0316 0x109c56f418b81ba) (w 0x92e20a809a8327 0x25342698199003e 0x28040c985a70d32 0x12bc420845d084e)) (q (w 0xb7c1618725066e 0x3741ae818b10e6 0x184275849f0c1e 0x26ec154401f902e) (w 0x149c23640dd95c2 0x1f5c07487f7090a 0x137425581610efa 0x1c9405880dd09a6)))) (q (q (q (w 0xb4417385670aae 0x13ac24f860f003e 0x2b94377401f80c2 0x263422b418b8ab2) (w 0x1e9412c81648327 0x1ee443388230f26 0x1f5c53f890f0972 0x32c0c5860f0ba2)) (q (w 0x135c50082d30192 0x13ac03081930246 0x184c322861e82cb 0x1fa40b2860d07ba) (w 0x48c26e8a011376 0x13ac00f819305ca 0x295c3fb416580c2 0x58c2664251944e))) (q (q (w 0x2ae43e48797090a 0xb343be87db04a2 0x188c1b384d70956 0x295a128c60f0b9e) (w 0x1efc3b487c301d2 0x12e43dc825103ae 0x135c50083dd0956 0x188c30f83670b06)) (q (w 0x75e4bb860f0b9e 0x94630989170b3d 0x189c31184f50839 0x9ec1b38b1884f7) (w 0x26e20ebc1d704a2 0x1e6214bc90f0952 0x280425f81610aee 0x105c09542c38956))))) (q (q (q (q (w 0xb0c0b084d3023a 0x9ec18382971402 0x17c1c5860f04a2 0x1ef43f08601090a) (w 0xba43b687a90fb2 0x64c058897703ae 0x119c0ae87408257 0x19b437187a501c6)) (q (w 0x1ee4242805f023a 0x12ac25f877d0fee 0x1b5429380da82bb 0x121402f811d0ce2) (w 0x105c3be87f70f72 0x28040b0815d09a6 0x94413d8307052e 0xd7417486010c1e))) (q (q (w 0x2c44bb81650256 0x184275801f0326 0x188c13d8ae48257 0xd144f489c082bb) (w 0x12fc25c890e82cb 0x59625581650f4a 0x79c100809504f9 0x35420c8007009a)) (q (w 0x58409f84171472 0x12140b284d709a6 0x1df43eb87f701d2 0x11541b684fb0fd2) (w 0x174c30f8b091176 0xb8c30785cf0ba2 0x4ac2b082d105ce 0x64c058815d054a)))) (q (q (q (w 0x13ac00f89770316 0x14bc3f7401f80c2 0x1eca04acae90fe2 0x2543da87ab0a5a) (w 0x1f6429687e0812b 0x57c0cc412b8fc6 0x221414b84290816 0x35417d80a7014a)) (q (w 0x59426b84d3027e 0x1df43eb87f7090a 0x25417382e30256 0x115c34484550162) (w 0x1bbc3118b091176 0x17442e98601093e 0x1484446860f0b9e 0x7e03084eb003e))) (q (q (w 0x21840e9812305d1 0x115c42d86890e3e 0x2562e785d30c02 0x137438f83bf0839) (w 0x1640f740a791ea 0xae43ad89110d62 0x1f140e682810272 0x59602c896a82bf)) (q (w 0x64e36d81a304b6 0x1f3c3e987bb0eaa 0x1b6c0d1816483a7 0x20443e1875d121a) (w 0x1f343dc81d302be 0x2ad431385710efa 0xb3416c8367032e 0x29c09180b10aaa)))))) (q (q (q (q (q (w 0x2543c587250c1e 0xc1d78a3a82bf 0x234c09f83d701aa 0x59627386230e3e) (w 0x74e0f2835b1181 0x74c1038a3901e5 0x1c05283dd0846 0x1d5a079c72501aa)) (q (w 0x1f7c3de87e30326 0x236409d8a4c8327 0x17b40d186870c22 0x1f1440e86db09c2) (w 0x83c0c9875f102e 0x63c31385710b0e 0x228c1b680f3027e 0x1854309885b08aa))) (q (q (w 0x117c26881650bae 0x1df43dc82e90162 0x48c00a815f0aaa 0x1e2c392860f014e) (w 0x18400f84eb012a 0x54c10a82ae81e7 0x7c04a878b01e6 0x662079c06109d6)) (q (w 0xf7421184150136 0xf0410e822909a6 0x216c22a8587077e 0x189c31185d70c26) (w 0x57c0798873054a 0x183c0538123002a 0x7c04a878b0e4a 0x183c290806109d6)))) (q (q (q (w 0x7c2758061012a 0x9d4037824a802b 0x4fc21b81990172 0x2542118a5e812b) (w 0x2184427813f00fe 0x216c45182270e3e 0x174c311861f08ae 0xb74171860f0b9e)) (q (w 0x117c00a82e70ad6 0x5600f806109d6 0x543ce85d310fd 0x20e200ac061003e) (w 0x17ec059401f8b96 0xcdc1934061890a 0x25629a806080ff 0x2182053c53902f5))) (q (q (w 0x254448340b3832a 0x17602e89088173 0x6604e82250031 0x1bbc43285d51581) (w 0x99c10640f38af2 0x57e20e862282a7 0x5964b185df0295 0xdf403885630799)) (q (w 0x5ee56985b080e3 0x2c4a0c9c0e91171 0x22420d4c8cb0352 0x3fc08241d38ac6) (w 0x207429887f681ff 0x75e1c588ac820b 0x21a20f2c64f0611 0x219c3be41e78196))))) (q (q (q (q (w 0x8762438a9e83df 0x143a112c0bb0cf9 0x89e44087a30562 0x92e07181630235) (w 0x135a040c0810c15 0x71c0e5425b8322 0x99e25c84d48397 0x79e22e81e708a9)) (q (w 0xfec1fc85c708c9 0xc4455e860a84eb 0x130c1d6427d8bce 0x10fa157c47508ee) (w 0xac61ec83db0d7a 0xac421b879d15c1 0x61c269844b0c26 0xbf409e42b189ae))) (q (q (w 0x184c22584570946 0xac426b86130c46 0xac60b78080827b 0x294a09ec4b70279) (w 0xd9c31142c38bce 0x5409e880285e7 0x11245258b0e85f7 0x7c447680088613)) (q (w 0x292c15b84a5072e 0x5440182fb0892 0xd2c25d8296863b 0xbec40184491496) (w 0x16ba17dc015063a 0x24bc516431d881e 0x1cd44f385c10b7a 0x8403e432394ca)))) (q (q (q (w 0x1e6a010c147028a 0x46402f878702c6 0x182c33e873f0cea 0x27e25d809e828f) (w 0x2272193c0591285 0x10141ee432b9126 0x2c844dd843e8667 0x135c50084b70866)) (q (w 0x256a19bc195146a 0x23d41ee433b8976 0x65419b809f027a 0x55e0ab83dc813f) (w 0xcde412862f1015 0x45a1a0c31b0681 0x282006c11b001a 0x11521a5c43b04e2))) (q (q (w 0xc645494361921e 0xcc01a850c86df 0x1372019c0790236 0x140203cc33b0866) (w 0xa0411c433b8a96 0xdee2bc871a8473 0x1a9a1c9c5330c15 0xe9e14086a315ee)) (q (w 0x25e2053c5f9014d 0x4fc13643ab8976 0x1c9406e80d509ba 0xeb62af889684db) (w 0x179c2b981a30645 0x12ec23843bf8a86 0xf9e25b84708783 0x225a1fcc545103d))))))) (q (q (q (q (q (q (w 0x10f452143fb93fe 0x3ac51e894a87ff 0x1f5c140861081d7 0x107600a88288833) (w 0x1f1220fc62f1051 0x10a6413842385ba 0x20a4216c62f1045 0x10fe00a8aa68867)) (q (w 0x119616c84638fd2 0x183a0fcc4cf03f1 0x11240da84590df6 0x1ee440182a10022) (w 0x2b4c21285ac88db 0x10ec3b1449787ba 0x13402c849f879a 0x207403087f68953))) (q (q (w 0x183c29089750f16 0x8641118a0880c3 0x119423644ad840e 0x1f1456d877d054e) (w 0x26d2232c8270852 0x2494097890f1432 0x34422e814b028a 0x5d43c987a50ec6)) (q (w 0x9340b0817102d6 0x73427088d8825f 0x17c24281f8849b 0x7e412c882283f3) (w 0x112440180e900c2 0x186290819b08ae 0x20a42f485730499 0x2074411898f04b2)))) (q (q (q (w 0x1fdc57985550aca 0xa9c30687d700c2 0x1ee40cd8521058e 0x18616c87e9025e) (w 0xa9c30785d308ad 0x289a030c77d00c2 0x203a097c2a1012a 0x10a4151846500c2)) (q (w 0x18641387c515b6 0x152c0e0802b08b9 0x11244018095103a 0x4bc148860f08ae) (w 0x17ac42b41f98f72 0x189c0e6882903ea 0x152c27b821f103a 0x2c401381c10376))) (q (q (w 0x4bc30781f90a42 0x17c148819b0502 0x964447412f8f72 0x1fa441488230626) (w 0xb3431385210ab2 0x88c10f86010c1e 0x2c401381c10376 0x7e63dc82910336)) (q (w 0x117401584f90381 0x1f5c30081f90c1e 0x1ee4148805f025e 0x269c01581c0825f) (w 0x21a43ce41f988ba 0x9c0e0855f06fa 0x62435c41f983f2 0x4bc0fc87f6849b))))) (q (q (q (q (w 0x2312097c77d0522 0xa0412941f9839a 0x4be097882684a7 0x21a2151c02b160d) (w 0x1564256442986fa 0x1074319880e88cb 0x2842058096883b 0x1a9408d418d831a)) (q (w 0x253a236c0e91132 0x189c41444298852 0x20fc31044af8626 0x226405885eb1052) (w 0x87c257819b0532 0x1fa414881bb0446 0x96418244af85ca 0x1a9c32184651046))) (q (q (w 0x25dc40e81cd095e 0xb943f487b90336 0xc1614881bb0382 0x17ec0e6838b03a1) (w 0x1196318882883a3 0x4bc55282a30609 0x209c173812f904e 0x12b42918822860b)) (q (w 0x205c0e184e10c22 0xa440cd836d06fa 0x12be0ff860e895b 0xca20bcc1790651) (w 0x12e450c876302ea 0x203c0b084d709ba 0xac256417982f2 0x20a43fb8ab31396)))) (q (q (q (w 0x17f45138485101e 0x12bc0c9843f002a 0x249c3eb88030502 0x19cc0ff82d103fa) (w 0x1fa418882990d52 0x5e40cd80bb05c6 0x2a3455941798efa 0x54407882902fe)) (q (w 0x7fc4938803087e 0x5e60bc87930652 0x341dd80b50d05 0x17ec23681170572) (w 0x220c9c28101d2 0x1162080c101020e 0x1124083c02b004e 0x4bc0bc88268653))) (q (q (w 0x249a0bcc061060a 0x5440141ff83fe 0x4bc41381ff060b 0x2264429884288db) (w 0xb4440187d70e8a 0xb8c3f4831303fe 0x66c23688290bd6 0x5e43d2812f104e)) (q (w 0x384520406180c2 0x1ee2097c0bb10c6 0x4142a384e503ba 0x28c20bcc7f70a42) (w 0xd820eec5ef0c92 0x7fe22484bb096e 0x5e43dc81b10011 0x18b20bcc7f70a8e)))))) (q (q (q (q (q (w 0x11b63f4833910ca 0x18ac59188651051 0x109c47944ad8c12 0x35405686ab000e) (w 0x134c27d81910c4e 0x203c0ff845509ae 0x9c224846d095a 0x11cc20288f288db)) (q (w 0x4fc06a80ad000e 0x12b60ff84d709a6 0x15e4187855d0475 0x59c3158b231052) (w 0x6ec30484ad101e 0xa9c013846d043e 0x1fa211dc9a300c2 0x203c244827d0596))) (q (q (w 0x11240ee80fd03fe 0xce4377862c81fb 0x267426b81950fd2 0x26b4244880f03fe) (w 0x1f5c43188770e6a 0x5e4004879301fa 0x30c07a88670192 0x66c05880270476)) (q (w 0x21bc4d187f700c2 0x5e6315880e81fb 0x46a11dc05f0925 0x70213ec053006e) (w 0x112422f8011020e 0x41c07a446d8f72 0x11b6224846d0efa 0x124e30183a511cd)))) (q (q (q (w 0x1fdc058848f028d 0x112442d845712ae 0x23a452a414781ae 0x1df44c1814707ba) (w 0x3d408088f10382 0x11b440784930546 0x1b2440b85e50892 0x270c004446d8f72)) (q (w 0x115c4ab80a50266 0x12b60808449096e 0x11402c809b0ec5 0x2421089e3142a) (w 0x1154052836d070e 0x1df440b844908ae 0x12ec47887d701ea 0x8640a384ad07ba))) (q (q (w 0x7040df877d0412 0x17940cd80f50202 0x1ee43648925102e 0x41c2368a31103a) (w 0x443be40458892 0x203c19480f50382 0x1163dc845f008a 0x443be82d702cd)) (q (w 0x1ee422f86090382 0x41e194806101fa 0x1fdc3eb805f0841 0x11d41d0881d0c0e) (w 0x2020a3c4730cee 0x1fdc194c05f091e 0x1e941ee816310b6 0x51c25d84bd096e))))) (q (q (q (q (w 0x31c3c9800903ba 0x66c05881ef01a2 0x1ee440b85e50892 0x704148836d0d92) (w 0x41c40785c30056 0x115c07e8061008a 0x126440740458892 0x28c42708936820f)) (q (w 0xd6a0a3c5e5103a 0x1f5c0ed89cf0592 0x1e4c1038209025e 0x2a43e281c30efa) (w 0x2407c80c3018a 0x66c30184770752 0x1e94437802b0892 0x51e580814683b7))) (q (q (w 0xdb440b819b03b6 0xde425b81f083b7 0x123c24687f7101e 0x774167877c83bb) (w 0x1124303847708ea 0xf72167c061008a 0xd6e1d084791206 0x243fb880f06f2)) (q (w 0x7bc063848f091a 0x184437802b0f8a 0xb3c2708418818f 0xdb440b819b103a) (w 0x31c07e886f0162 0x24061877c818f 0x19dc23b83a903ba 0x31a0eec4490c06)))) (q (q (q (w 0x76c063c1dd1602 0x3f4022886f0056 0x51c40b41db80c2 0x1b2c2a989a0828f) (w 0x285c1c3880f07d2 0x7761b681471362 0xac07e80c710dd 0x7740b340c780c2)) (q (w 0x12f41d4880f0012 0x26c433b84770d32 0x76c06381470c06 0xdb422486090336) (w 0x18407e80450056 0x51e2708610818f 0x1a040f581d50a4a 0x1a8c10786910cb6))) (q (q (w 0xa040e183470692 0x66c148865710c6 0x75415387c483ab 0x1df43d28009005e) (w 0x40405287d71306 0x31c06b88f101ea 0xdb4015886f0162 0x7a407e881700c2)) (q (w 0x1fa2022c5c3008a 0x1c543dc40c78c5a 0x1fdc082854709ca 0x148400480a51366) (w 0x406272870081fb 0x12c08082c913a9 0x4c2024c5210092 0x8341ee828d0c2e)))))))) (q (q (q (q (q (q (q (w 0x1fdc17c89350af6 0x151c272860514fa 0x1ee456289d5069a 0xac0d881b7021a) (w 0x1484087804901fa 0x12416486c88093 0x1d8c3b981548093 0xdcc11280590f26)) (q (w 0xd2c411404b81ae 0x44c3fb8763077e 0x1660b0805f00b2 0x2ec07ec14b0f25) (w 0x12c0b080590232 0x178c3dc81bd0432 0x279c39f867501ae 0xa62025c8170f8a))) (q (q (w 0x12a02cc0bb0636 0x8ac10681b7035a 0x193c0a08695025a 0x2c0118027021a) (w 0x58402c8793021e 0xc6414182850cfa 0x11ac01a804d0532 0x20a42f1829f0b96)) (q (w 0x1b8c0cd865d002a 0x19d406b81190e66 0x121c3e289e70e7e 0x1aea01ac8030be6) (w 0x8641108097031a 0xb240dd404b840e 0x5a43b1804b0227 0x13401a80ff0f4a)))) (q (q (q (w 0x178c33e811902c2 0x1e4c33a80d706ba 0x279c39f865d00b2 0x1f142f984870092) (w 0x66c40180151052 0x52c0c88178806b 0x1643c981130442 0x1244f3873f0cba)) (q (w 0x5441485f3090e 0xd4058819b1006 0x5f40a5404b8f8a 0x2c40258023021a) (w 0x197402c8793006a 0x66c02489e70e7e 0x43c00a88290be6 0x8e3e28803090e))) (q (q (w 0xddc3fb8417051d 0x203c1e789fd09b2 0x1bd4366862b0d56 0xc427486470ca2) (w 0x12ac16487b9037a 0x172c142883d02fa 0x1b5c02c829b0f26 0x1cf4346865d0dc6)) (q (w 0x66c4f3873f0e66 0x5441485e30be6 0x1f1406b8803090e 0xb04011821f060e) (w 0x4340a6800b00c2 0x1fda018c10f008a 0x1ee40de85470df2 0x18ac355880f0592))))) (q (q (q (q (w 0x5400e80311052 0xb04011821f1006 0x87c0898061008a 0x18402282c10046) (w 0x9fc04282be8047 0x19740fa829b038a 0x151c4cd873f0d1a 0x9c37c87f700be)) (q (w 0x6f40dd89db003a 0x87c1a682c90f72 0x1f142f1819b060e 0x7402080728063) (w 0x1b2437c860509ca 0x1fdc29089d5092a 0x266c4f387a5128a 0x21dc33987351516))) (q (q (w 0x17cc0cd80590d52 0x121c08780151052 0x251201ac7b9055a 0x19d41b5811901c6) (w 0x266c0dd873f0432 0x1fdc058802700be 0x1e4c4fe81910296 0x17cc3dc822d006a)) (q (w 0xb243e282ad090e 0x18ac355880f0062 0x121c00a88290be6 0x18401182c11006) (w 0x11343324023808a 0x1e4c4fe81788063 0xd600a88290636 0x88c31587f5101d)))) (q (q (q (w 0x1d1c13982a30386 0x10600a8829106e 0x1a0c3fb89f104f9 0xc64186869b006a) (w 0x8cc05a80bd060e 0xae44318899067e 0x1ad433a865d147a 0x5441485e30be6)) (q (w 0xa040f480e9090e 0x10f403e403584e6 0x8342ca85b111be 0x2c40a5814505fe) (w 0x6441b5833f0cae 0x126183831b0f26 0x1654025c9d90b61 0x1e4c3418321005e))) (q (q (w 0x71405d80b5017a 0x1a0c222887c810b 0x4641dd8057076a 0x64c0b0836b010a) (w 0x28f415c833f0466 0x1a8c354865b0ce6 0x14c427280491132 0x178c2f987f7020a)) (q (w 0x3a424380151052 0x1be2024c5210502 0x18ac407804903fa 0x66c13980350dd6) (w 0x6c40f480151052 0x5402086ab035e 0x53c23340358f8a 0x1a0c1dd803b06e6)))))) (q (q (q (q (q (w 0xc6418682050d36 0x226411980b5017a 0x1b8c51e82b910c6 0x1cfc39986b50cba) (w 0x1f14140803513ce 0x17cc0cd81e905aa 0x121c00a88290bc6 0x11440180e906ba)) (q (w 0xd603080230fae 0x2d405e830d0395 0xae4431889906de 0xa042f186b50cba) (w 0x29f400e893a8083 0x1b24407837d0df2 0x279c31587f70d56 0x2074020873f1336))) (q (q (w 0x17cc0cd87c513e6 0x3a424380151052 0x3e437e40418f72 0x15ec1cd83a307ba) (w 0x13941be84fd14d2 0x151c364880f0fee 0x18ac355852113aa 0x20a42f185f30c16)) (q (w 0xf72024c7b9002a 0xe6c0b087a504ce 0x12a4534811b0496 0x203c4fe84370f26) (w 0x121c00a88290c56 0xe8c03183c6810b 0x2162bd808480c7 0x1fdc272837d09fa)))) (q (q (q (w 0x27542a386c9158a 0x19d43dc80e90a42 0x121c02080490e7e 0x4361be803081ff) (w 0x25ec02a8a230b21 0xa240f981f50936 0x17cc06681cd0722 0x18a02ac0e9090e)) (q (w 0x21453e40638876 0x240178055103a 0x6e42ad837d021a 0x167440180e90336) (w 0x5dc534880e810b 0xe8c2a880630ec6 0x11ac1fe839480c7 0x15d424880cd88d2))) (q (q (w 0x13c427984970b8e 0x6fc031836d06f2 0x1ee40cd8003005e 0x154428388170762) (w 0x12444af80cc80c7 0x125c2e485c70aea 0x1a7c1bc84f109e6 0x141c1d8819b06da)) (q (w 0xc400440cd8aa2 0x272c407410d8366 0x6fc00e849f02ee 0x154403180cd021a) (w 0x5441485e30be6 0x21440b870501d2 0x1cd439986e301fe 0x1cfc35a86750d1a))))) (q (q (q (q (w 0x200c02084870092 0x73c02a401d8f72 0x21440b801d103a 0x19d435a87b90336) (w 0x1ccc440873f0d1a 0x3fc24380410092 0x59200ec59d1006 0x1fdc1788793065a)) (q (w 0x10d437e83dc80ab 0x18e04b80a10816 0x10ac21a8b2507b9 0x249445a803d013a) (w 0x18c21a8952807b 0x1543b1803d0142 0xa3a01ec10f124a 0x15241b684fb143e))) (q (q (w 0x200c00a810680ab 0x1bf421e817a80c7 0x15ec2a4876300c6 0xcb40a5408594fa) (w 0x244178807d0f26 0x15453e857b010a 0x58401e81b50372 0x20741b982490162)) (q (w 0x25402f8a510a12 0x17cc0cd801d0fee 0x3a400a88290bc6 0x1cfc34686750f72) (w 0x104024873d0dae 0x1aac40180ff090e 0x5401187d7006a 0x7603080451006)))) (q (q (q (w 0x2b143fb837d14f9 0x8e0f489d50a8e 0x1b2201ac54714a1 0x31a011c7b90046) (w 0x1144018015003a 0xa640f7401d80c2 0xf600e819b0162 0x27341c080650df1)) (q (w 0x200c00a862c8083 0x1fa2024c061008a 0x743be804905c2 0x184022806280ab) (w 0x12425387e880c7 0x1fda03ec01d0efa 0x182c41184830082 0x20a42f185f30c52))) (q (q (w 0xc6c07e4041802a 0x10439f865d1132 0x87c01182cb0fae 0x66c0e081bb0446) (w 0x65400a88290bc6 0x200c1518291045a 0xf44368040810b 0x1e4c111831b0046)) (q (w 0x9c06481c10376 0x18c03e8291010a 0x1df402487e900aa 0x200c00a8829003a) (w 0x49200ec061008a 0x8e02681ed138e 0xada013c1a3028d 0x1144136403d852e))))))) (q (q (q (q (q (q (w 0xba449385670aae 0x1d2020ca4b05da 0x23c04d82bf03f6 0x66410d88e5000e) (w 0x4fc19e83091472 0x189c39d84dd0c2a 0x292c34c84570c3e 0x8c41f783e907ae)) (q (w 0x181c23a84bd0b86 0x10622482b70082 0xcea022c4b71391 0x176c22a404989ca) (w 0x742ad889100ab 0x734441406186fa 0x18e29484e113c2 0x1204413843f1651))) (q (q (w 0x26fc175407588fe 0xa4403a880306ba 0x484510407d855a 0xe7c2a8885901ea) (w 0x220401c40858892 0x278421087090e06 0x209c36488db06da 0x7a42f6807d1652)) (q (w 0x2074270810f0346 0x205c03a8803010a 0x190c49f403980c2 0x28b401386a7074e) (w 0x73401c85290162 0x1d44018085103a 0xa0403088170346 0x9c4df82ee804f)))) (q (q (q (w 0xa4403a8803055a 0x26fc413402783d2 0xe603a8803091a 0x59a03ec9970f25) (w 0xe43be82cb05a6 0x1f2013c0270fae 0xb9c0b340398622 0x1f601387b905c2)) (q (w 0x1df42468927104d 0x9c3dc856900fa 0x1df2013c0751006 0xb7416d8827091a) (w 0xb5c16f816680fb 0x1f43dc80110efa 0x18403a80270f8a 0x18c1b883a6804f))) (q (q (w 0x18e2fc828114b2 0x2203ac559124d 0x18c061881d0752 0xe2403a881708ae) (w 0x1f5c3fb80f508ee 0xe417387b905a6 0x18e22482df0f8a 0x205c52c83a7046d)) (q (w 0x2c0658459070a 0x1f14140803900c6 0xb9c16f87d70f72 0x112459482a105a6) (w 0x122c40188270efa 0x9c3fb847d0912 0x9e064845c8017 0x75a01cc3451085))))) (q (q (q (q (w 0x10142394063890a 0x12ec50084d3023e 0x216c1be83ac80fb 0x11da042c5d30ba2) (w 0x10d4566408f83e2 0x25e00180d48123 0x115445186991279 0x314056409d8892)) (q (w 0x292c020898f04da 0x2861c783b68083 0x32e2d482650b35 0x452066c32106d5) (w 0x32c2d940f58162 0x3f605889ee8197 0xc8419885951149 0x1784250861881ff))) (q (q (w 0x244c565410d8602 0x12742f0411384ca 0x2a605280a908ea 0x14e02b80530c8d) (w 0x47e2ff80f71391 0x62090c5ff12f1 0x661318185010e 0x24e2032c06b00c9)) (q (w 0x9dc522406b8752 0x49612b8402810f 0x22096c0c90e71 0x4c64c08967014a) (w 0x128a04bc007012d 0x21ba0a0c4551492 0x4c622488a30262 0xfca0a2c3f704e9)))) (q (q (q (w 0x2464401414793a2 0x3e0078374829b 0x36606c80df0c8d 0x2206fc8c90011) (w 0x1faa06fc0df0372 0x15344008357091e 0x18dc48e87e2829f 0x18a4406415593a6)) (q (w 0x207a0b2c8211012 0xfe43f94177866e 0x27ea0bcc7170f6e 0x8d41aa417b8176) (w 0x3aa060c5f10182 0x874159800d0076 0x19d435a80e9128e 0x18240a6400d8e7e))) (q (q (w 0x3ae260811e8077 0x22208fc10f029d 0x17ec5234089830e 0x53e22783e6829b) (w 0xe4a0c2c5fb12bd 0x17ac1b7418d8be2 0x18e29a80628327 0x2412051c2810145)) (q (w 0x17dc0a241ad8baa 0x6c629a823a828b 0x89a0d9c5ed0dd9 0x14d40e841b58bf2) (w 0x6a62f681a88373 0xca0dec5e50645 0x65442840338a4a 0x706444889e837f)))))) (q (q (q (q (q (w 0x20743dc89e1102d 0x20144f088068387 0x7464be81f2839f 0x7562f5831b1089) (w 0x21e20ebc4bd09ad 0x102418741db860e 0x14842bc89a10b56 0x4d437b82730a76)) (q (w 0x77625e8130826b 0x13720f6c53f147d 0x1ab415941f38246 0x11241b041fb91c2) (w 0x28b405e80a283fb 0x1c3c32186af10ee 0xb643e240a38d62 0x83e05182b8840b))) (q (q (w 0x94a10cc44b07b9 0x112c3ce421b890a 0x14640238246843b 0x218a023c54903c6) (w 0x78e2f38899062a 0x87e11483f10b15 0x36a0a9c27102a5 0x62443040db8a8e)) (q (w 0x16c0b483728443 0x8962088a5a82d3 0x71c35a868d03a1 0x89e18f87c483a3) (w 0x2502116c32b1359 0xcbc3e242339406 0x53c1e083dc846b 0x13942a48712846f)))) (q (q (q (w 0x94e03580088477 0x1aa12bc0c30011 0x314004426381f6 0x7341074267819e) (w 0xae40518816841f 0xa0407481cd1122 0x200c40e87b9003a 0x1e2c2e885ef0fae)) (q (w 0xb3417185650aaa 0x159449382051046 0xd9407f40a39046 0x754352817a81ff) (w 0x2c9c05187f684db 0xa042fc820e8147 0x9c625c889a841f 0x284a13ac2c10f89))) (q (q (w 0x1e4c3dc88170176 0x12941ee42778efa 0xeaa13ec84f096e 0x9f6303827d0732) (w 0x85610a8221098d 0xa0e13e83d707b2 0xebc00d85511395 0xc21b8a3b08ba)) (q (w 0xe6c534401b86fe 0x182c13b8734851f 0x200c3be8929090e 0x88c01680d30f8a) (w 0xef42b8821f0b16 0x16c42d789010a42 0x103c0df84db06d2 0xec00184370da2))))) (q (q (q (q (w 0xa3c16482fb11fe 0x1d3a069c37f0036 0x38c125811b145e 0x182c39f86750f4a) (w 0xd74538804d090e 0x24a4401803b055a 0x14842ad824d05f6 0x34c3308069078a)) (q (w 0x10dc47f837f0036 0x6e411827d0506 0x1e4c243824b0f49 0x121c305873f0cea) (w 0x156c02689290be6 0xbec1e183c50a42 0x9d2034c9fd086e 0x182c39a87050386))) (q (q (w 0x24a429085690aa2 0x1a41b6837d0382 0x136c35c8413081a 0x121c2f9843705f6) (w 0x45c3a8808080d3 0x121c305873f0cea 0xc9c3c040d38be6 0x2ec3cf874f01c6)) (q (w 0x19d406982c10f8a 0x14842b4860b0e7e 0x6fe0b084870be6 0x70644f85930f61) (w 0x1f1405d80d30852 0x70e21b82fb0582 0x1be41e1839d00e5 0x2c406981c106fa)))) (q (q (q (w 0x10dc17d87930386 0x178c0df8161021e 0x13244fe8189032e 0x1a441483dd0592) (w 0x1df2034c3dd05f6 0x2c3a034c0690166 0xf2c03980070582 0x144c469800880e7)) (q (w 0x112c4fe80730746 0x227c302884f093a 0xffc10e82c905f6 0x162a039c4370166) (w 0x1cc2cd80cb040e 0xf6c21b82fb113e 0x6fc3be4073843a 0x8841ff892900e6))) (q (q (w 0x1a4059821d09ba 0x27f421b82fb0992 0x1a600d88231006 0x40c476804503e1) (w 0x11e41ee40738c0e 0x2ce3038109029e 0x1a405980730011 0x129410a401b8036)) (q (w 0x208c00d83d707b2 0x1409b401b8fee 0x175c250830308b6 0xc8438540058292) (w 0x1a60be82650c82 0xe5c0f888eb0011 0x175c309886f1146 0x15fc18286230b9e))))))))) (q (q (q (q (q (q (q (q (w 0x2ce41187f70c4e 0x1e341f2821712e5 0x172414280bb09de 0x68c52c86e10532) (w 0x1c1439f865d0d1a 0x6a40d340cb8e6a 0x13840b980bb0066 0x220406587b30f02)) (q (w 0x1ccc33a865d0e0a 0x1234305873f0e6a 0x109426f40338bce 0xdb42b8859f07ba) (w 0x129438381cf07a2 0x68c05d82990d4e 0x1ebc40387f90f12 0x1ec440b8033002a))) (q (q (w 0xcd418385e71462 0xc12019c9130456 0x16540f08519073e 0x2cec48980330aa2) (w 0x208c05987f70036 0x156c079403384ea 0xb2441187f70066 0x2ce2ab888c8067)) (q (w 0x47410182f70cdd 0x34e31887e88197 0x102079c7d7059a 0x40e163855505a6) (w 0x1b6c12c868714a1 0x1fec3b88a250fd6 0x1f1408187ad0576 0x5416385210162)))) (q (q (q (w 0xb4c2aa860f131e 0x25dc2fe80f31052 0x1ffa079c0b30fae 0x1f8a081c0150206) (w 0x40c41482cd1566 0x3ce3eb897701e6 0x228c081c8f104a5 0x39c3c74137935e)) (q (w 0x115c245805f018a 0x23c408188590fe2 0x1f8c40984491496 0x52600a86668207) (w 0xb343bc81030ffe 0x1ed416387c505a6 0x1f5c05989771012 0x52415d410381e6))) (q (q (w 0x1f5c16681030c76 0xb34169865e8293 0x112409b417d8fae 0x122c02f80ca826f) (w 0x1e143ec81a30176 0x18ec45e87a90fbe 0x4dc49385550a42 0xb3408180b312ee)) (q (w 0x5243eb82c70f8a 0x22bc51640b382fa 0x4600887c48197 0x3cc05982cd04d1) (w 0x1f12059c9750fae 0x1ec0a140f3858e 0x9c40bf83dd140a 0x40e3c587ec80f7))))) (q (q (q (q (w 0x4de40789750cd1 0x263c0a1cab31051 0x50a0bec9750293 0x49c0f241a7802a) (w 0x1b0c0a8813b06c6 0x19cc0e3867b0c86 0x4540fd866d0ce2 0x243c06b8345102e)) (q (w 0x53c03584ab0f4a 0x200c09881dd0926 0x17c0178171034e 0x3440f780090f26) (w 0x5f405884530052 0xf4c3dc854504b2 0x2cc2fe829105ba 0x208c3f485550fee))) (q (q (w 0x102014c13712ea 0xfa4318882903e6 0x124c25b890f07ba 0x208c3f485550262) (w 0x114c014813712ea 0x200c00a84648053 0x208c3f48029005f 0x25d43f4814912ea)) (q (w 0x294412a824e8053 0x1ad4346865d030a 0x86c38480b5017a 0x15cc14081a30dba) (w 0x2ca441487c50bd6 0x25dc40b801505b2 0x1fdc2a2835d0166 0xa41b688230aaa)))) (q (q (q (w 0x1ee4171802880d7 0x203a035c97500d6 0x20a458e80410916 0x7b42798a870b46) (w 0x1a9c32186d50e0e 0x17b40d18281145a 0x1ee440b87c500be 0x25dc29082d91652)) (q (w 0x2cc44682e305ca 0x208c1ae85550fee 0x200c43780b112ea 0xa61b6802900d6) (w 0x86a035c4850a11 0x2ca405887c50346 0x1fdc059845d05b2 0x20a42f487b906ba))) (q (q (w 0x15542e18803002a 0xa4024881705c6 0x69c3f44049803a 0x200a024c9750092) (w 0xa601480490b86 0x126077838d08cd 0x1372059c123131d 0x1a4a059c0b301ba)) (q (w 0x3443e240dd81d2 0x3be02f80ca81a3 0x196c51681110571 0x2334343868510ee) (w 0x1e2088c05f0502 0x6240eb4079832e 0x4de05187d8824f 0x4ee08b86a51329)))))) (q (q (q (q (q (w 0x52605d8abf03a9 0x1fc20a7c1630275 0x5c454141518c62 0x5c619687c482c7) (w 0x4620becaaf07b9 0x5a20c2c057017a 0x79a0d3c5f501c2 0x12ec49541a986fa)) (q (w 0x70607681b8837f 0x3520e1c2ab0f89 0xa943e240d58522 0x73e14587c4838f) (w 0xba20ebc3250f89 0xa440dd41dd8522 0x79649987c48377 0x1f120f3c3d30f89))) (q (q (w 0x21ac3e241ed9352 0x7c64d287c483df 0x28e207cc0f90f89 0x1fc3e241f38522) (w 0x2b614880ac80ff 0x102018c0310f89 0x37c3e240418522 0x51e148814681bf)) (q (w 0x1f1204bc291012d 0x8ec3e241fb858a 0x6a614881a88407 0x3c41a383490d29) (w 0x6000864f0cd6 0x2bf2078c05b02f5 0x257402c40bd817a 0x73c0eb81c280b3)))) (q (q (q (w 0x37c2ed894e82f7 0xf0c1e6804301f2 0x6411340318062 0x112445180088033) (w 0x3e6224839701bf 0x1ce07c84a500e5 0xf7207cc6ab104d 0x228c05684790282)) (q (w 0x50625284490b9e 0x8dc0858045011d 0x25fc31280f8808b 0x23e099820905fa) (w 0x213c04784a302ad 0x1154004835b08de 0x1142e785ff1146 0x129403989a30892))) (q (q (w 0x12dc0a089c8808b 0x79c052847907ba 0x37a003c4a5000e 0x1e003804510ba) (w 0x30c00480fb06b5 0xce2022c4a50fce 0xd6c237882704b6 0x11400385ff094a)) (q (w 0x12941ad846f109e 0x1c06288ff0012 0x8dc0044073808a 0x23fc0628073011f) (w 0x12942248045000e 0x170a003c44908ae 0x1c3138a4b1322 0x140c114802c808b))))) (q (q (q (q (w 0x74281402d836e 0xc142ed802d0b12 0xe7458f80090892 0xf342ad83d7078a) (w 0xb61be89cd00ca 0x2032039c35d02a9 0x20840aa8629146a 0x65447a40a59046)) (q (w 0x1f94412862f1016 0x160c0398823014a 0xb41ee81ed028e 0x1c41e6855f0ab6) (w 0x19422585db06fa 0x156c0bb402d939a 0xb44f181a90abe 0xfac2c440718896))) (q (q (w 0x74c42a81af085e 0xb422585db06fa 0x156c0b2407180e2 0x112c01689e30352) (w 0xfac199407180e2 0xdf42b188550792 0x2734032844b0bb6 0x1124182402d805a)) (q (w 0x202a016c02d00e2 0xb40f640659646 0x3743e5402d8f3a 0x3a409d40718fb6) (w 0x7140e6841a80e7 0x30e0038304814b 0x1ee40bc89e70149 0xae40e2824704be)))) (q (q (q (w 0x19cc19f865b0e7a 0x83408b88350cda 0x161430a8989023e 0x9ec0ae8865014b) (w 0x1c41b386270c46 0x12ec20a8413081a 0x58414080c3055a 0x292062ca010312)) (q (w 0x189c311827b02ba 0xd9c14080c3055a 0x6240b082ad00e2 0x3760568472814b) (w 0x102420280a51496 0x31426984270816 0x2c45008191140e 0x3162eb82f2814b))) (q (q (w 0xf5c06180a50462 0x31422b40a59402 0x372052ca01014a 0x96c2698457080a) (w 0x1dc425d8a4b0892 0x29650380a5002a 0x5f2062c2e10f71 0x4f401e40dd91f6)) (q (w 0xf605280c3060a 0x292c17a81e7011d 0x173c2eb83050b86 0xf601e823503de) (w 0xaa2047c1831641 0x2960af862305ea 0x273a061c3471085 0x37e08481df06b2))))))) (q (q (q (q (q (q (w 0x193207cc5730271 0x3b422340fb8b8e 0x262401487fc8217 0x1fda08bc2ad0bf2) (w 0x1234247880f000e 0x4ce2b487b8823f 0x45a09dc2e30f71 0x17d446241178bf6)) (q (w 0x21603080848283 0x11a06dc48f01b5 0x2ac05440478b2a 0x2ae2fa822c8153) (w 0x6203cc13d00f1 0x1494060401982e2 0x51e24781a68183 0x1020aac1a10355))) (q (q (w 0x121c0064041800e 0x55e2478168801b 0x1ee2002c0050295 0x9ac3dc415d8ace) (w 0x59613987b882bf 0x1ee20b4c5610f71 0x15743dc41778ad6 0x69e2a987b882f3)) (q (w 0x1ee20d4c2d10f71 0x8fc3dc41ab8592 0x6de13087b8835f 0x1ee2037c06f0f71) (w 0x7643dc406780ce 0x1b603687b883a7 0x1ee20ebc4230f71 0x7a40dd41d98402)))) (q (q (q (w 0x77e0f482788377 0x5620f6c1e90ad9 0x7a40ee415983d2 0x7ac143864a83bb) (w 0x1cfc35a81470d3a 0x6ea0f4c48f0c16 0x7ae27e85010446 0xb63ef802d0fb1)) (q (w 0x7be39f865d1131 0x56a100c15d124d 0xb943f0415b8972 0x832104c0290eee) (w 0x26520afc15f036e 0xe0c28242158626 0x5e42d942178af6 0x86e218857b02ca))) (q (q (w 0xe1c39684e909c5 0x1a441f780250882 0xc1c186814b08ae 0x5c026812c8443) (w 0xa54149807701ae 0xc1c110814b107a 0x9c1b680c90dc6 0x293401b83e2802f)) (q (w 0x28b40d98119050a 0x1c1432e86750346 0x1a34468805f0e6a 0x5dc49340278e7e) (w 0x14602881f6806f 0x193203bc3051051 0x196c44082b908c2 0x2c2c35181cd0bee))))) (q (q (q (q (w 0x4b629484e10502 0x11c20a5c0e9041d 0x101a0bbc4491096 0x44c0bb84c50826) (w 0x176c0f541778af2 0x2bb439d80de8367 0xe1c1f68097098a 0x260422a845712ca)) (q (w 0x11242ff80030212 0xe35e89270ab2 0x1bca06fc26710dd 0x10c47741098892) (w 0xa422482af03d7 0xfc0f541f78bfe 0x14e2e68052807f 0x157c1be81b308a9))) (q (q (w 0x7ae202831c8367 0x192a107c4cb08f5 0x72c37481f5009e 0xc5c18581e3016e) (w 0x2c2c0d18a2d03a2 0xa0432e82130d1a 0x179c0f789ac809f 0x26ac027873e83a3)) (q (w 0x173c084404f8a7a 0xd9c0c088fd02ee 0x2820bbc0610d7a 0x8c46d800106da) (w 0x2c405b8013033a 0xdac183899f03a2 0xcfc0fc80d702ee 0x2ac35a865d0dae)))) (q (q (q (w 0x6340e6873f0e7a 0x18440e81050fee 0x13c40b811306f6 0x43c00e89990f26) (w 0x1f5c14089830bce 0x5400587e9094e 0x1fa40838305018a 0xb2c40786350c72)) (q (w 0x640786390fd2 0x28c4065837b102d 0x151c2f383290b82 0x94002401380be) (w 0x24f411985790d32 0x2ec3c98941066a 0x1bfc3d240058162 0x8e0b9816d0f26))) (q (q (w 0x6f440e81ad0009 0x205c29e81a30cc6 0x283449e85710af2 0x18e43f4800b1282) (w 0x203c000877d020e 0x260c0278816804b 0x1fdc01980610fae 0x943c980bb0026)) (q (w 0x8c00e800b0c6a 0x1fa408380010efa 0x42012c80f0c72 0x1fa4012823510ca) (w 0x1df408380150c72 0x1f5a012c80f0002 0x7640d58521135a 0x13e0d589828067)))))) (q (q (q (q (q (w 0x1f5a050c623020d 0x2ec39782810356 0x74c2bc8b008157 0x47205bc5210486) (w 0x6ac02687d71666 0x2ac29080b703b2 0x2841838913009e 0x2c4a087930176)) (q (w 0x940d781650046 0x18e43f48107003a 0x13e40780010efa 0x20dc58084a50359) (w 0x2862ea8521130a 0xf7456983a50a29 0x237c2ca80e4816f 0x3c43b140b7816e))) (q (q (w 0x283404887f70f26 0x10ac05c40cb894a 0x16c0ec8763038a 0x1fdc0028081009a) (w 0x182c399888102ca 0x2b542d940b98bce 0xf7405c842515de 0x182c39f86750196)) (q (w 0x205c05b881d1462 0x594011800b130a 0x1df401281af0bce 0x184c2ea85cf0002) (w 0x7402780a10c2a 0x41c31c87e9060a 0x7ac10740b7901e 0x36439180c08173)))) (q (q (q (w 0x18741f0825d0766 0x10ac05c85710b02 0x35c02b85cf07ea 0x2aa02bc05b0ec6) (w 0x28343138793060e 0x220402b83dd0afe 0x19f439a87330e0a 0x1fdc002860b0102)) (q (w 0x4cc40b881d1462 0x28405b8179034e 0x6bc2f3804f0c26 0x1124011802502ca) (w 0xc140058635003a 0x1df408386390fd2 0x18d4411880f0002 0x77c2d74001901e))) (q (q (w 0x1f42011c59b069e 0x17c42fa87e105f6 0xf417d87d6804b 0x57a027c0010672) (w 0x15e2d485af0ade 0x26a015c02b0375 0x79c0cc8009007e 0x9140f9823d03e2)) (q (w 0x4fc30a80570b36 0xfbc425861f097a 0x1a6443884b5155e 0x1140df890f0462) (w 0x21bc22486090672 0x4f42e18a4b000e 0xfe00080151006 0x15e224826304ad))))) (q (q (q (q (w 0x69c2ca801300fd 0x54c048811f0b5e 0x7402b81990efa 0x13c11880b10fee) (w 0x58434c861f0c2a 0x21bc05284dd027e 0x243c43884d3097a 0x4f4224803f0926)) (q (w 0x200c2e18a4b000e 0xac2009c001002a 0x11411a8a6d0bce 0x2c409a8025009e) (w 0x16c247835d10de 0x1c3e480790eaa 0x27c01e82fb0ed6 0x400a88030026))) (q (q (w 0x17945178080804b 0x23743e78127141a 0x243c1ee804f1306 0x123c02d80250926) (w 0x1e43b587c90eaa 0x4c01e809f05f6 0x1c2e180b1027a 0x54401844910de)) (q (w 0x5606380138002 0x332012c0130d55 0x4c414403f8322 0x1df41a08792809f) (w 0x1cfc32e804f0fae 0x28c408285e70c16 0x54000825b00af 0x12ec25b817c80f3)))) (q (q (q (w 0x2074074871c80ff 0x1b8c03f88030fae 0x1e439981910956 0x1df424789e700ae) (w 0x28c43fb8001018a 0x24600a8025020a 0x22cc3be848f00f1 0x1e63fb80150002)) (q (w 0x20741c580fb1229 0x26b439986e31102 0x26e08287f70906 0x65402b848f0ef9) (w 0x26c401807f0322 0x9400a80010122 0x1e425587d70fee 0x8440f487a480af))) (q (q (w 0x1b3c0d88127045e 0x1ad434688811006 0x1cfc3998095039a 0x13c2f1860b103a) (w 0x942ce800100be 0x1fdc24781051462 0x5402b84a70efa 0x5402b81af0fae)) (q (w 0x1e647c80dc80af 0x15c1568a6f0029 0x15c0d5801480ff 0x110c05e83d48123) (w 0x136204dc9150b96 0x105c0a2809b0956 0xe2c03180db07be 0x9400080791006)))))))) (q (q (q (q (q (w 0x1cfc32e881d0bce 0x1b5c39988810dc6 0x123c08289e70e7a 0x24451887f700fe) (w 0x644105832880c7 0x1fc048806302c2 0x1fdc00a80010bce 0x15c13a81051462)) (q (w 0x247c1a84057802a 0x78c00b879280c7 0x5540e585c503a2 0x5340c984690692) (w 0x25a408580c30092 0x151c2f3828101da 0x1cfc32e86b50e6a 0x120c4cd87330dc6))) (q (q (w 0x18c3d280c514de 0x2abc25588030076 0x65402788b300f2 0x9400a80010efa) (w 0x5e02b85070fee 0x16540e980470095 0xfa023c4e5034e 0x139408082f9057a)) (q (w 0x33c03d40498a92 0x17742ed8009057e 0x904046808b0baa 0xfc2ca81e1048e) (w 0x12e1a98605015e 0xdac01f804701fd 0x28f40ea833f0f26 0x5940d386b50cba)))) (q (q (q (w 0x7140a040638502 0x1a8c026865b03b2 0x1ee14083410292 0xfe0b28047007d) (w 0x276428c80430065 0x123c2ca81d30b62 0x15c0d387f7002e 0xce00a802502ca)) (q (w 0xc8417f83ff0041 0x1e4c01f8033041a 0x139438d857d00f6 0x1cfc4f388370436) (w 0x7440180e900c6 0x123c009800100f2 0x69c02780170fee 0x54012816500ae))) (q (q (w 0x9b2010c7d71306 0x65c3c9876300b6 0x1f5c14080210322 0x1fdc24780150002) (w 0x540d5804f002e 0x43c30481588043 0x205a019c021002e 0xe341f181a30092)) (q (w 0x22ac25584670712 0x4640ab80b50ec6 0x12c3d280e3030a 0x179c02b8507002a) (w 0xcc156805f0a8e 0x1cfc34686751006 0xec4cd87330dc6 0x123c000802500f2))))) (q (q (q (q (w 0xfe01087f7002e 0x8641ee810d02b5 0x2242a484e5042e 0x1d8c13f881701ae) (w 0x9c08c89450f4a 0xb0c07881d514ee 0x197401f87930176 0xec4cd873f0cea)) (q (w 0x403c801d1006 0x123c01280150026 0x8402f8547009e 0x181415680170fee) (w 0x1e92013c0570066 0x4640ab80b100d2 0xafc07880d70f26 0x1b3c39f81c50cea))) (q (q (w 0xa3403c803b1336 0x9bc3208129069a 0x5400080270492 0x123c2f380250b3a) (w 0x1fdc010805f0a8e 0x15c0198605002e 0x9b42e08080804f 0x65c3c987630176)) (q (w 0x17c01381610322 0x123c02780210a8e 0x5400085e7002e 0x540d780178fee) (w 0x403c80248043 0x740f2800c804f 0xcfc013880300d6 0x1f5c3c9817106d6)))) (q (q (q (w 0x182c39f86750d6a 0x13c2f182751306 0x1df424780210a8e 0x1fdc00a8017094e) (w 0x85c00c825c801b 0x1d8c3d285490406 0xdac19f81e48033 0x20c10f8086804f)) (q (w 0x6401382270b2a 0x46c3d28763087a 0x3a4125806b05e2 0x3400e80791006) (w 0x1f5c02f80570026 0x182c39f86750d6a 0x178c01282751306 0x40108547009e))) (q (q (w 0x5c253877d091e 0x5ea006c7f7002a 0xd40cd864101a2 0x182c39f868d0492) (w 0x129c3be848f1306 0x1fdc2f180210a8e 0x94006801704ea 0x70a00cc04f002a)) (q (w 0x1e4c0b783290162 0x89c0e7819b0032 0x9943208129006a 0x1cfc346800d0492) (w 0x167413a89830c16 0x842a3848f004a 0x5c253877d0fee 0x3602785e3002a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835129),(1,42041886283444080460970945118194425909),(2,76473450322094855207198741),(3,15101255881),(5,16174030937),(6,13423083641),(7,1459208065542299657),(8,8412152194057900466201),(9,2072697),(10,1572985),(11,13422764085),(13,8301904128510815764552),(14,165),(15,103366958002694579468787734),(16,13422764072),(17,344405803104580927367215368200774678085673),(20,2040039),(21,887303695665373225),(22,864775247806136384),(23,14362222657),(24,8560320688878599569460),(27,136903627710504),(28,11437373174605322559519),(30,139103321989175),(32,626472924366137529570195341365),(34,1139543211977138364),(39,1015929),(40,89464347790445215167488007),(41,119998505633616958197014537),(42,1859780),(44,13171538247721515458585),(46,89464347903048400192700433),(48,16175112393),(50,136355549806712),(51,110510113611816),(53,84628017435285879810891796),(54,110510113595432),(55,110510650499112),(56,963870386418819095),(57,2535519104199723463555937063870484),(58,136905372770519),(59,1753212),(60,132506252402848),(61,2587126029067574139495741293155989289584238614),(62,123709488226457),(66,1135044011872788681),(71,1139543211976679577),(73,217895582757038166813528195080),(74,3800421132487614603289),(75,702645114753835061),(78,9335079440222996930717),(81,136902150586440),(83,4169428086949006450729),(84,9076816018191837995155),(86,5756068781163868618805),(89,76473745650163272652488857),(95,93997782959210404992327709),(105,12885926001),(106,5756068780064155664437),(111,14429692038),(115,250090486701993780275893706760),(117,1121516718168203417),(119,2048741269480584727788373781192724),(120,84628054328772926913060881),(121,16711606324),(122,10330847735215691055112),(124,37783101291044110716018729),(126,14428971029),(129,9187586566722142634056),(132,9076834030390317596806),(136,2393574419183758345369718553321497),(139,14362271799),(144,136904097587398),(146,255046176052570540550318596104),(149,8855473093258928529472),(150,255046176753645897292802596905),(151,299608087904474107049022824473),(152,16711925975),(153,132506789158952),(155,1121506265894813760),(156,3984960646211910934569),(157,16711688232),(158,139103322202327),(161,16913399873),(163,299616552193082411114689667089),(165,31133566489222998286213145),(167,20770972434753861260879126160298131476),(168,1080973870120894529),(174,136905372803112),(177,702640711069343769),(178,132504104607784),(179,16644571233),(180,136904835899432),(197,139104932995301),(212,16711606312),(215,12952436776),(217,9187509983531801944105),(218,8376907544552654404374835960995895),(219,132503030849576),(220,255042247670882120309248696342),(224,255042247670882120309248696351),(227,12684795956),(228,487303957653347351237809644871129435021316),(235,16710533160),(236,8560081975006121230376),(237,139104395829309),(238,864791194214244393),(246,8855486620552901754921),(249,864795044049289269),(251,9187446932589075677321),(252,93696104915636158239940630),(253,12282175540),(254,125908712874190),(255,125909182701783),(256,136905372655656),(258,16711688244),(260,136896043286552),(266,11363757335096324431892),(270,15369724105),(274,126457260597391),(282,139101174472756),(284,287228385538451353318900047892),(296,139103859155163),(307,10537312390),(308,131956429291616),(310,309511608144956658305802051592),(314,12953509940),(324,1396163716931960851),(332,1387141674136010772),(345,1396149973036613654),(346,136905708413157),(381,139103321989303),(386,2072790),(431,136905708413028),(441,2454463750953809558968432324689928),(476,2109588500407897883215809248149512),(509,76171182117838041390915780),(512,13208364209366676987945),(526,15033098305),(527,16912359521),(528,287233222680611878381157646344),(534,16107151457),(537,16913399905),(540,519969878558654775493979971615),(543,6510272577),(561,12885696599),(562,16912359489),(563,12617996333166656798742),(594,14430085321),(595,12953264180),(600,1607818055877165076),(645,8377402724799867251619418779992086),(648,14094180505),(731,711652309847171095),(735,232759326963731751916120752136),(737,1761476),(801,3481897),(807,222652312633348),(813,3383607),(820,16107700321),(825,3514649),(837,16712007766),(842,222105241501740),(843,224854020571180),(846,11437274089914821238809),(853,16913399929),(858,3547447),(881,3383639),(887,139105000104165),(946,16711688246),(947,8486529153998753538089),(965,136905708413129),(998,58337386136381010359820311),(1049,118210789040263),(1052,103366958002694580072947734),(1056,16980476052),(1065,2548021),(1069,14094541001),(1071,79167588868105),(1072,132506252288160),(1074,139104396026044),(1079,1761428),(1083,3416373),(1084,139104395829436),(1087,136905708314825),(1088,3383655),(1091,131407076188334),(1096,1044961022799585444),(1103,76171219038349435975893196),(1105,1720453),(1119,16106922049),(1123,1720341),(1130,93696104744499372399837215),(1143,135254360244374),(1151,13490167941),(1159,125908712800453),(1167,123709756276895),(1169,16912425073),(1171,16712007895),(1172,138553766912117),(1182,139104060186781),(1194,16980082836),(1202,1108003719927685270),(1218,9335137996365948010660),(1221,15100272721),(1226,11363757332347545362452),(1227,14094147737),(1228,14429692057),(1233,15369691337),(1239,1286291),(1245,16980254925),(1247,136905372655817),(1259,72241878047169870420320452),(1264,13134545706772720951337),(1265,123709689569481),(1270,107599010140683813456879657),(1274,132506251952273),(1287,11400619292548458135574),(1292,123709689569425),(1300,16107962433),(1319,16712007863),(1337,12952453172),(1346,107598678058758090038738980),(1350,132506251952287),(1362,16711360566),(1363,16912228417),(1369,16107151425),(1370,126456051982423),(1373,9187527987482803634230),(1389,16711360564),(1398,139104395575453),(1404,16710533144),(1407,132506251944089),(1413,11363649245956488470569),(1424,139104395993248),(1428,16710631448),(1430,16711360552),(1431,16710434840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1e943b1814714e5 0x178c0068189032e 0x1df40108547009e 0x43fb8017094e) (w 0x2184355400d802a 0x5e00680010026 0x1aac099816500f5 0x20a400e879300e2)) (q (w 0x1f5c0038803090e 0x341d889230036 0x6440c481950efa 0x4c00a8001002e) (w 0x1e4c40b812f0346 0x18440184870f4a 0x1df400d87d7000e 0x6240ca86ab1246))) (q (q (w 0x4c00080170322 0x5e00683b1002a 0x6600b81af0029 0x5840cb885f06e5) (w 0x205c074853d09ba 0x6c24389290fae 0x248c3be843700c2 0x200c2f980190d56)) (q (w 0xec400b84a7000e 0x40098015001a 0x361ae81668003 0x2a2009c8bf0402) (w 0x12944d183dd09ce 0x25c06a810912ca 0x278200ac449015a 0x207200bc1a30962)))) (q (q (q (w 0x6e00680198052 0x5c18388791051 0x2c42ac8387102e 0x228c3c5892706da) (w 0x17fc22485c310de 0x261401584fc8043 0x37a012c6ef0baa 0x8445f40038006)) (q (w 0x6c0098633001a 0xe4df8002801b 0x112443788a30029 0x92009c5ff0052) (w 0x11200ac5590af2 0x6e4378079027e 0x76c00b4021900a 0x228c1b683870162))) (q (q (w 0x26fc22485c310de 0x845768207002a 0x8045768207002a 0x20ca00ac029103a) (w 0x9440ee81fd081a 0x86014892703da 0x84012c007101d 0xd74098886f04ce)) (q (w 0x5a430740219332 0x10451440278bfe 0x540108999004e 0x1d440b4015801a) (w 0x63c02e875c8043 0x1e432187ef0a42 0x201c35389bf124e 0x840d180170532))))) (q (q (q (q (w 0x170c437836d0162 0x8610083130052 0x50a00bc017102d 0x54010c8290042) (w 0xae0098015801a 0x170c003890f0165 0x5a019c07d027a 0x12dc1b680b1121e)) (q (w 0x4c42e1886f0976 0xa43c9881d0622 0x540158b2d101e 0x1d9a006c827001a) (w 0x24f43eb857109ea 0x170c0098927059a 0xbec3ea40158052 0x4ec4134017807a))) (q (q (w 0x3401ac7e90057 0xee0ff8130801b 0x137201ec2e50fd1 0xac334403f9432) (w 0x5600a86688057 0x107a021c1ed0c1d 0x209c0158823002a 0x9c0208268802b)) (q (w 0x9e00a88270276 0x208c414813b01a5 0x209a013c027104e 0x10c00a880f0076) (w 0x209c01480270bfe 0x9a41728668802b 0xcc232402785ca 0x9c4138015007a)))) (q (q (q (w 0x564118827002a 0x205a013c827006e 0x21fc015c81d014e 0x9c41385ff0052) (w 0x19a2013c0151046 0x209c01380250eca 0x2740094015802a 0x3ba012c827102a)) (q (w 0x122c0888829000a 0x734140859d0146 0x54012877d0bf2 0x3ba002c00d104e) (w 0x17c088842101fa 0x17e40e682810916 0x205c3be80258346 0x28c00c80050bd6))) (q (q (w 0x5441385590b3a 0x1d944134005801a 0x164138927000a 0x203c03c81910025) (w 0x1fa400a8827000a 0x1e4c0018aa6800b 0x17b401280e70fae 0x1fdc005881700be)) (q (w 0x80403a8029103a 0x142648827002a 0x2e00d80128007 0x2c0098021104d) (w 0x144138015101e 0x544df877d0006 0x2640114003904e 0x115431383ef03e6)))))) (q (q (q (q (q (w 0xa42bf89bb0246 0x2a9c22b80c905ca 0x7dc4b2822507ba 0x17fc014844911de) (w 0x3ac07b8b2d007a 0x73405f88d4800b 0x1e9440b87930bf2 0xb4c2ac881d0fae)) (q (w 0x11240148997124e 0x160028b2d007a 0x203c224851100f1 0x5400189bf000a) (w 0x2ec0a74003904e 0x67444081c8800b 0x24c33685c90342 0x17c0b780f104da))) (q (q (w 0x2e18d80bb0a6a 0xa72002c31b0009 0x19b443b86e3003e 0xc12006c1190cde) (w 0x10cc40740138006 0xb943ef40158026 0xc03b401b8eea 0x860018802803f)) (q (w 0x1bd4221858f0965 0x20e40da800508ce 0x12141c5800d00a6 0x3a43ec812b0fc2) (w 0x1a8c37185eb0472 0x4ec18d80bb132a 0x163eb84c90052 0x19cc0fc806b0fdd)))) (q (q (q (w 0x265435186a90cb6 0x247c01f402381d2 0x2c3e680710eaa 0x121402f838b001a) (w 0x8c3e487d10f8e 0x2ad405d84c90006 0x17ac41380290042 0x4ec3f1400b8636)) (q (w 0x209c00f800b000a 0x209a002c0150042 0x363f4800b859a 0x2ca44134005800a) (w 0x7a002c005002b 0x1600280239566 0xac012c08510fd 0x9e30d80290fa2))) (q (q (w 0x7344ca80e9141d 0x214307402b8502 0xce1d88abb0f9e 0xcc0d1805913d9) (w 0x186c05d80270056 0x9e0148ab50636 0x1dac07c80250035 0x1f1a00dc2090c36)) (q (w 0x6c172802d014e 0x841d880270412 0x344118827006a 0x1e4c011801f000a) (w 0x3647f81b2800b 0x2603680670011 0xd200dc2810381 0x209a011c01f0c62))))) (q (q (q (q (w 0x2543fb40198032 0x8c0108019004b 0x96012881c804f 0x209c015c7650fd1) (w 0x9e00f8631004e 0x6c2db82e50f31 0x2ca2016c2810372 0x209c00f80270c62)) (q (w 0x20442b98766804f 0x205a019c00d0052 0x3400f803301f2 0x209c00280270046) (w 0x7c31888270056 0x262c2df40059046 0x1074010400d8772 0x27d43b14023806a))) (q (q (w 0x2c4039816102ea 0x57430785d308ae 0xc4c0108827000a 0x8c0098829006a) (w 0x7640db88868027 0x26bc0b140278796 0x1340378009022a 0x19cc15c81c5004e)) (q (w 0x85435186a90cb6 0x10dc42d889f118e 0x174c00e87f71122 0x140ae860f0ba2) (w 0x209c0148ab5006a 0x121407482810046 0x7c30d80210026 0x2641381a90fae)))) (q (q (q (w 0x1f5a009c0a303b9 0x240108019012a 0x1fdc0308816803b 0x8c0a587d68047) (w 0x24002801d0042 0x5fc546401d8032 0x2e005801c804f 0x1fa2015c2b50205)) (q (w 0x8421f800b8016 0x74300835e8067 0x3201ac827000a 0x9c3d280e302d6) (w 0xd4073880f0f26 0xcc02f800b000a 0x641c580090a6a 0x1e2c3fb40098042))) (q (q (w 0x7430080090017 0x2a004c827000a 0x2401084850c02 0x264138005003a) (w 0x200c21f800d802a 0x2a943be40158006 0x1e2c30081dc803b 0x167405180090ede)) (q (w 0x2cba010c827000a 0x1db2013c8270012 0xb454681830312 0xc00488030412) (w 0x1e92016c005104e 0x6400d81dd15fe 0x200c156802d06ba 0x1df200dc0050006))))))) (q (q (q (q (q (w 0x6c552802d8012 0x544078027104e 0xce42980388037 0xa440887a11616) (w 0x4e40018803104e 0x174c2b883070056 0x48c22b884112aa 0x62c047800d1642)) (q (w 0x203c00288290042 0x4a010c027104e 0x4e41380050b3a 0x1e92011c0230009) (w 0xc4c0118b0b0066 0x840098aff001a 0x203c4018005004e 0xab400d8003002a))) (q (q (w 0x264138009003a 0xd7c3d285d30871 0x9c0048019025a 0x3418985eb1006) (w 0x203c016801f15fe 0x209c0028003002a 0x209c01682d30fae 0x441340038002)) (q (w 0x2603a8668800b 0x1d4004803b04d1 0x8d44324009800a 0x5c032400d8006) (w 0x44148009001a 0x1dc0018009040a 0x3600182748013 0x2062009c0750009)))) (q (q (q (w 0x4c55940158c62 0x75c00240138012 0x4c40140178006 0x1410287e88027) (w 0x4e00980198006 0x157c018821d13c5 0x6e001800506fa 0x760018af90009)) (q (w 0x5c00e80610049 0x7e00280290026 0x157c018805507f5 0x14004861b06fa) (w 0x196c28540218006 0x2401081508047 0x4c00e8095003e 0x2400f8015002e))) (q (q (w 0x563eb80050052 0x1f8200fc2050ed9 0x5c09b8095040a 0x14014859d00c2) (w 0xc009801d002a 0x8421680088043 0x1456d801e8013 0x6c3ee401f8006)) (q (w 0x1404a82050fb2 0x2400b8013003e 0xa440e8003002a 0x8143e34009800a) (w 0xc00280150012 0x2407980048013 0xc10240098006 0x5600181c68027))))) (q (q (q (q (w 0x4200dc00301e5 0xc0fd40118006 0xe00184a6803f 0x2a1200ac0150c45) (w 0x193c0d281f5001e 0x3e34b86950d9a 0x118a00ac01508ad 0x4400088270146)) (q (w 0x860048017003a 0xd0c1248051001d 0xae415985b3050e 0x67c2b885750512) (w 0x1c0c54284ed0d6a 0x8c1b687110d0a 0x17a42c689d70802 0x5442d8829113e))) (q (q (w 0x174c29484e1039a 0x159440e87e90b9e 0x209c01480a30016 0x1f5c08b80e90002) (w 0x208c21b8817003a 0x8440780071006 0x2e00480170fee 0x3e000801b104d)) (q (w 0x10fc008400b8016 0x5c407801d002b 0xa4002401b8012 0xc3be8011004a) (w 0xec43eb801b0fd2 0xe00b8009101e 0x2400f80150ef9 0x343f44011802e)))) (q (q (q (w 0x2c40780030022 0x21bc33980f48007 0x1e9434e80e10d66 0x1f5c014881d039a) (w 0x492006c01702c2 0x61c09087630712 0x200c03c800d097a 0x209c014881d004a)) (q (w 0x17c1d887d70002 0x3c0048017102e 0x6400e80030016 0x1c01740019046) (w 0xe000801b0fee 0x167401481ed0d15 0xec40008009002e 0x1f5a003c0050006))) (q (w 0xa40f68025149e 0x740038009002e 0x167400183b1000a 0x1400987e90002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h63 h64 h92 h106 h108 h110 h122 h127
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4130,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1038,(R u37 Z1971 37),(R u121 Z3029 121)⟩,⟨(R Z326 u5 5),(R u57 Z1239 57),Z2230,Z3501⟩,⟨Z551,(R u85 Z1490 85),(R Z2591 u122 122),Z3769⟩,⟨Z809,Z1754,Z2794,Z3943⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4163,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),Z2029,(R (R Z3206 u122 122) u128 128)⟩,⟨Z405,(R Z1314 u28 28),(R u101 Z2322 101),Z3551⟩,⟨(R u92 Z599 92),Z1529,Z2647,Z3820⟩,⟨Z897,Z1800,(R u64 Z2874 64),Z3974⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),Z2064,Z3317⟩,⟨(R Z484 u42 42),(R u92 Z1421 92),Z2421,Z3615⟩,⟨Z718,Z1554,Z2664,Z3866⟩,⟨(R Z933 u81 81),Z1860,(R u57 Z2922 57),Z4042⟩⟩,⟨⟨Z172,Z1215,Z2179,Z3375⟩,⟨Z518,(R u92 Z1437 92),(R u57 Z2490 57),Z3670⟩,⟨Z777,(R u64 Z1615 64),Z2688,Z3916⟩,⟨Z980,(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4137,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z3052⟩,⟨Z335,(R u57 Z1251 57),Z2240,Z3512⟩,⟨Z558,Z1503,Z2615,Z3783⟩,⟨Z813,Z1765,(R Z2803 u117 117),Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4167 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),Z2046,(R u64 Z3275 64)⟩,⟨(R u65 Z440 65),Z1331,(R Z2354 u42 42),Z3569⟩,⟨(R Z644 u5 5),Z1536,Z2651,Z3825⟩,⟨Z903,Z1811,(R Z2906 u128 128),Z4019⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u121 (R u106 Z2093 106) 121),Z3322⟩,⟨(R u106 Z498 106),(R u92 Z1425 92),Z2435,Z3635⟩,⟨(R Z722 u110 110),Z1570,Z2674,Z3887⟩,⟨Z943,(R Z1868 u108 108),(R u57 Z2927 57),Z4053⟩⟩,⟨⟨Z180,Z1219,Z2193,Z3417⟩,⟨Z522,(R u92 Z1441 92),Z2541,Z3722⟩,⟨Z782,(R u92 Z1649 92),Z2692,Z3923⟩,⟨Z989,(R u101 Z1932 101),(R u57 Z2951 57),(R (R Z4078 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4141,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u57 Z3124 57)⟩,⟨Z353,Z1288,Z2276,Z3521⟩,⟨Z566,Z1512,Z2630,Z3792⟩,⟨Z819,Z1782,(R (R Z2830 u53 53) u63 63),Z3958⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),Z2051,(R u64 Z3279 64)⟩,⟨Z459,Z1358,Z2389,Z3577⟩,⟨Z660,Z1540,Z2655,Z3854⟩,⟨Z925,Z1818,(R Z2910 u128 128),Z4026⟩⟩,⟨⟨Z149,Z1193,(R u121 Z2106 121),Z3327⟩,⟨(R u106 Z504 106),(R u92 Z1429 92),Z2470,Z3651⟩,⟨Z747,Z1584,Z2679,Z3897⟩,⟨Z954,(R u37 Z1875 37),(R u121 Z2936 121),Z4058⟩⟩,⟨⟨Z187,Z1224,(R Z2217 u108 108),Z3436⟩,⟨Z534,(R u92 Z1445 92),Z2565,Z3750⟩,⟨Z789,Z1728,Z2753,Z3930⟩,⟨Z1001,(R u101 Z1941 101),(R u57 Z3001 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4150,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2016,(R (R Z3155 u117 117) u127 127)⟩,⟨Z401,(R Z1309 u28 28),(R u37 Z2291 37),Z3545⟩,⟨(R Z589 u28 28),Z1518,Z2643,Z3814⟩,⟨Z824,Z1796,Z2851,Z3966⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1156 85),Z2055,(R u64 Z3283 64)⟩,⟨Z470,(R Z1365 u28 28),Z2412,Z3604⟩,⟨Z689,Z1545,Z2660,Z3861⟩,⟨Z929,Z1843,(R u57 Z2917 57),(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨Z158,Z1200,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3335⟩,⟨Z513,(R u92 Z1433 92),(R (R Z2485 u110 110) u128 128),Z3660⟩,⟨Z771,Z1596,Z2684,Z3906⟩,⟨Z969,(R u101 Z1891 101),(R u121 Z2941 121),Z4067⟩⟩,⟨⟨(R Z272 u5 5),Z1229,(R Z2221 u108 108),Z3458⟩,⟨Z546,Z1470,Z2583,Z3756⟩,⟨Z796,(R u106 Z1749 106),Z2790,Z3936⟩,⟨(R Z1015 u28 28),(R u37 Z1960 37),(R u57 Z3014 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4132 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u37 Z1972 37),(R u121 Z3039 121)⟩,⟨Z331,(R u57 Z1242 57),Z2231,Z3505⟩,⟨Z554,(R u85 Z1493 85),(R Z2592 u122 122),Z3775⟩,⟨Z810,(R u106 Z1755 106),Z2796,Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4164 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),Z2042,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u1 Z408 1),(R u92 Z1325 92),(R Z2325 u110 110),Z3563⟩,⟨(R u92 Z603 92),Z1530,Z2648,Z3821⟩,⟨Z898,Z1801,Z2875,Z3979⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R u57 Z2076 57),Z3318⟩,⟨(R u106 Z489 106),(R u92 Z1422 92),Z2426,Z3618⟩,⟨(R Z719 u110 110),Z1558,Z2665,Z3868⟩,⟨(R Z934 u81 81),(R Z1865 u108 108),(R u57 Z2923 57),Z4043⟩⟩,⟨⟨Z174,Z1216,Z2188,Z3386⟩,⟨Z519,(R u92 Z1438 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3716⟩,⟨Z778,(R Z1627 u28 28),Z2689,(R (R Z3917 u63 63) u127 127)⟩,⟨Z981,(R u37 Z1910 37),(R u57 Z2947 57),Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,Z4138,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R Z3076 u28 28)⟩,⟨Z343,(R u121 Z1268 121),Z2241,Z3514⟩,⟨Z559,Z1506,Z2616,Z3784⟩,⟨Z816,Z1773,(R Z2804 u117 117),Z3953⟩⟩,⟨⟨(R u65 Z71 65),Z1129,Z2047,(R u64 Z3276 64)⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),Z2382,Z3570⟩,⟨Z645,Z1537,Z2652,Z3830⟩,⟨(R Z906 u17 17),(R Z1813 u97 97),(R Z2907 u128 128),Z4022⟩⟩,⟨⟨(R u65 Z129 65),Z1187,(R u121 (R u106 Z2096 106) 121),Z3323⟩,⟨(R u106 Z500 106),(R u92 Z1426 92),(R u64 Z2443 64),Z3639⟩,⟨(R Z723 u110 110),(R Z1577 u63 63),Z2675,Z3888⟩,⟨Z944,(R Z1869 u108 108),(R u57 Z2928 57),Z4055⟩⟩,⟨⟨Z182,Z1221,Z2194,Z3427⟩,⟨Z528,(R u92 Z1442 92),Z2560,Z3724⟩,⟨Z783,(R Z1656 u128 128),Z2693,Z3924⟩,⟨Z990,(R u101 Z1934 101),(R u57 Z2953 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4144,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨Z375,Z1293,(R u37 Z2284 37),Z3522⟩,⟨Z576,Z1513,Z2632,Z3810⟩,⟨Z821,Z1785,Z2838,(R (R Z3960 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),Z2052,(R u64 Z3280 64)⟩,⟨Z460,(R Z1362 u28 28),(R Z2406 u63 63),Z3578⟩,⟨(R Z665 u69 69),Z1541,Z2656,Z3858⟩,⟨Z926,Z1822,(R Z2911 u128 128),Z4027⟩⟩,⟨⟨Z150,Z1194,(R u106 Z2152 106),Z3328⟩,⟨(R u106 Z505 106),(R u92 Z1430 92),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3653⟩,⟨Z757,Z1585,Z2680,Z3900⟩,⟨Z956,(R u37 Z1879 37),(R u121 Z2937 121),Z4061⟩⟩,⟨⟨Z188,Z1226,(R Z2218 u108 108),Z3437⟩,⟨Z541,(R u92 Z1446 92),Z2567,Z3752⟩,⟨Z790,Z1731,Z2764,Z3931⟩,⟨(R Z1011 u28 28),(R Z1957 u110 110),(R u57 Z3002 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),Z2020,Z3158⟩,⟨Z402,(R Z1310 u28 28),Z2299,Z3546⟩,⟨(R Z590 u28 28),Z1519,Z2644,Z3816⟩,⟨Z883,Z1797,(R (R Z2858 u117 117) u127 127),Z3969⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1157 85),Z2056,(R u64 Z3284 64)⟩,⟨Z471,(R Z1366 u28 28),Z2413,Z3610⟩,⟨Z695,Z1546,Z2661,Z3862⟩,⟨(R Z930 u81 81),Z1844,(R u57 Z2918 57),Z4034⟩⟩,⟨⟨Z159,Z1201,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3337⟩,⟨Z515,(R u92 Z1434 92),(R (R Z2486 u108 108) u128 128),Z3661⟩,⟨Z773,(R Z1603 u127 127),Z2685,Z3910⟩,⟨Z971,(R u101 Z1895 101),(R u121 Z2942 121),Z4069⟩⟩,⟨⟨Z291,Z1230,Z2222,Z3460⟩,⟨Z547,(R u85 Z1475 85),Z2586,Z3757⟩,⟨Z805,Z1750,Z2791,Z3937⟩,⟨(R u92 Z1023 92),(R u37 Z1961 37),(R u57 Z3015 57),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),(R u121 Z3040 121)⟩,⟨Z332,(R u57 Z1245 57),Z2232,Z3508⟩,⟨Z555,Z1496,(R Z2593 u122 122),Z3776⟩,⟨Z811,(R u106 Z1758 106),Z2797,Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4165,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z2043,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u65 Z434 65),(R u92 Z1326 92),Z2333,Z3564⟩,⟨(R Z613 u108 108),Z1532,Z2649,Z3823⟩,⟨Z899,Z1808,Z2897,(R (R Z3980 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1171 85),(R u57 Z2080 57),Z3319⟩,⟨(R u106 Z492 106),(R u92 Z1423 92),(R Z2432 u127 127),Z3619⟩,⟨(R Z720 u110 110),Z1559,Z2666,Z3875⟩,⟨Z936,(R Z1866 u108 108),(R u57 Z2924 57),(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨Z176,Z1217,Z2191,Z3390⟩,⟨Z520,(R u92 Z1439 92),(R u121 Z2516 121),Z3718⟩,⟨Z780,(R u92 Z1643 92),Z2690,Z3919⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R u57 Z2948 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4139,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),(R u92 Z3087 92)⟩,⟨Z346,(R u121 Z1274 121),Z2242,Z3515⟩,⟨Z560,Z1507,Z2618,Z3786⟩,⟨Z817,Z1774,Z2806,Z3954⟩⟩,⟨⟨Z87,(R u21 Z1130 21),Z2048,(R u64 Z3277 64)⟩,⟨(R u65 Z450 65),Z1341,Z2383,Z3572⟩,⟨Z647,Z1538,Z2653,Z3833⟩,⟨Z921,(R Z1814 u97 97),Z2908,Z4024⟩⟩,⟨⟨Z141,Z1188,(R u121 (R u106 Z2100 106) 121),Z3324⟩,⟨(R u106 Z501 106),(R u92 Z1427 92),(R u64 Z2445 64),Z3641⟩,⟨Z724,Z1580,Z2677,Z3895⟩,⟨Z945,(R Z1870 u108 108),(R u57 Z2929 57),Z4056⟩⟩,⟨⟨Z183,Z1222,Z2195,Z3432⟩,⟨Z531,(R u92 Z1443 92),Z2562,Z3735⟩,⟨Z784,Z1712,Z2696,Z3925⟩,⟨Z992,(R u101 Z1937 101),(R u57 Z2955 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨Z399,Z1294,(R u37 Z2285 37),Z3524⟩,⟨(R Z586 u28 28),Z1514,Z2641,Z3811⟩,⟨Z822,(R Z1788 u33 33),Z2839,Z3963⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),Z2053,(R u64 Z3281 64)⟩,⟨Z462,(R Z1363 u28 28),(R Z2408 u63 63),Z3579⟩,⟨(R Z669 u69 69),Z1542,Z2657,Z3859⟩,⟨Z927,Z1828,(R u57 Z2914 57),Z4030⟩⟩,⟨⟨Z155,Z1195,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3330⟩,⟨Z506,(R u92 Z1431 92),(R (R Z2483 u108 108) u110 110),Z3656⟩,⟨Z761,Z1587,Z2681,Z3902⟩,⟨(R Z959 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2939 121),Z4062⟩⟩,⟨⟨Z191,Z1227,(R Z2219 u108 108),Z3439⟩,⟨Z542,(R u21 Z1449 21),Z2579,Z3753⟩,⟨Z794,(R (R Z1734 u33 33) u42 42),Z2770,Z3932⟩,⟨(R Z1013 u28 28),Z1958,(R u57 Z3003 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4153 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),Z2026,Z3193⟩,⟨Z403,(R Z1311 u28 28),(R u101 Z2316 101),Z3547⟩,⟨(R Z591 u28 28),Z1526,Z2645,Z3817⟩,⟨Z894,Z1798,Z2859,Z3971⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1159 85),Z2057,(R u64 (R Z3288 u63 63) 64)⟩,⟨Z473,(R u92 Z1372 92),Z2415,Z3613⟩,⟨Z698,Z1547,Z2662,Z3863⟩,⟨(R Z931 u81 81),Z1854,(R u57 Z2920 57),Z4035⟩⟩,⟨⟨Z160,Z1206,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3339⟩,⟨Z516,(R u92 Z1435 92),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3663⟩,⟨Z775,Z1606,Z2686,Z3911⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2943 121),Z4070⟩⟩,⟨⟨(R Z296 u69 69),Z1232,Z2228,Z3491⟩,⟨Z548,(R u85 Z1481 85),(R Z2588 u122 122),Z3762⟩,⟨Z806,(R u106 Z1752 106),Z2792,(R (R Z3939 u63 63) u127 127)⟩,⟨(R u92 Z1029 92),(R u37 Z1969 37),(R u121 Z3027 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z3041 121)⟩,⟨Z334,(R u57 Z1248 57),Z2233,Z3509⟩,⟨Z556,Z1500,Z2594,Z3780⟩,⟨Z812,(R Z1761 u97 97),(R Z2802 u117 117),Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4166 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),Z2045,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z437 65),(R u92 Z1328 92),Z2344,Z3568⟩,⟨Z619,Z1533,Z2650,Z3824⟩,⟨Z901,Z1810,Z2898,Z4018⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R u57 Z2083 57),Z3321⟩,⟨(R u106 Z495 106),(R u92 Z1424 92),(R Z2434 u127 127),Z3620⟩,⟨(R Z721 u110 110),Z1565,Z2667,Z3881⟩,⟨Z941,Z1867,(R u57 Z2926 57),Z4050⟩⟩,⟨⟨Z177,Z1218,Z2192,Z3399⟩,⟨Z521,(R u92 Z1440 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3721⟩,⟨Z781,(R u92 Z1644 92),Z2691,Z3922⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),(R u57 Z2950 57),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4140 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1996 101),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨(R Z352 u69 69),(R u121 Z1277 121),Z2243,Z3517⟩,⟨Z565,Z1511,Z2619,Z3789⟩,⟨Z818,Z1775,Z2812,Z3957⟩⟩,⟨⟨Z88,(R u21 Z1131 21),Z2049,(R u64 Z3278 64)⟩,⟨Z455,Z1355,Z2387,Z3574⟩,⟨Z648,Z1539,Z2654,Z3841⟩,⟨Z922,(R Z1817 u97 97),(R Z2909 u128 128),Z4025⟩⟩,⟨⟨Z147,Z1189,(R u121 Z2102 121),Z3325⟩,⟨(R u106 Z503 106),(R u92 Z1428 92),Z2457,Z3645⟩,⟨Z734,Z1582,Z2678,Z3896⟩,⟨Z946,(R u37 Z1873 37),(R u121 Z2935 121),Z4057⟩⟩,⟨⟨Z186,Z1223,Z2215,Z3433⟩,⟨Z532,(R u92 Z1444 92),Z2563,Z3746⟩,⟨Z788,Z1724,Z2697,Z3928⟩,⟨Z995,(R u101 Z1938 101),Z2999,Z4107⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z4147 u63 63) u127 127),Z61,Z61⟩,(R u21 Z1080 21),Z2011,(R u121 Z3150 121)⟩,⟨Z400,Z1305,(R u37 Z2287 37),Z3525⟩,⟨(R Z588 u28 28),Z1517,Z2642,Z3813⟩,⟨Z823,(R Z1791 u33 33),Z2842,Z3965⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1144 21),Z2054,(R u64 Z3282 64)⟩,⟨Z465,(R Z1364 u28 28),Z2409,Z3593⟩,⟨(R Z670 u69 69),Z1544,Z2658,Z3860⟩,⟨Z928,Z1842,(R u57 Z2916 57),Z4031⟩⟩,⟨⟨Z156,Z1199,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3331⟩,⟨Z512,(R u92 Z1432 92),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3658⟩,⟨Z763,Z1591,Z2682,Z3903⟩,⟨(R Z962 u17 17),(R u101 Z1889 101),(R u121 Z2940 121),(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨Z247,Z1228,(R Z2220 u108 108),Z3445⟩,⟨Z545,(R u21 Z1461 21),Z2580,Z3754⟩,⟨Z795,(R (R Z1737 u33 33) u42 42),(R Z2777 u53 53),Z3933⟩,⟨(R Z1014 u28 28),(R u37 Z1959 37),(R u57 Z3013 57),(R (R Z4113 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4162,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),Z2028,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z404,(R Z1312 u28 28),(R u101 Z2317 101),Z3548⟩,⟨(R u92 Z597 92),Z1527,Z2646,Z3818⟩,⟨Z896,Z1799,(R u64 Z2861 64),Z3972⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),Z2060,(R u64 Z3290 64)⟩,⟨Z476,Z1393,Z2417,Z3614⟩,⟨Z709,Z1553,Z2663,Z3864⟩,⟨(R Z932 u81 81),Z1856,(R u57 Z2921 57),Z4038⟩⟩,⟨⟨Z161,Z1213,Z2170,Z3341⟩,⟨Z517,(R u92 Z1436 92),Z2488,Z3665⟩,⟨Z776,(R u64 Z1610 64),Z2687,Z3914⟩,⟨Z979,(R u37 Z1906 37),(R u121 Z2944 121),Z4071⟩⟩,⟨⟨(R Z298 u69 69),Z1235,Z2229,Z3500⟩,⟨Z550,(R u85 Z1487 85),(R Z2589 u122 122),Z3763⟩,⟨Z807,(R u106 Z1753 106),Z2793,Z3940⟩,⟨(R u92 Z1030 92),(R u37 Z1970 37),(R u121 Z3028 121),Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
