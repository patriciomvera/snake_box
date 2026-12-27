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
private def s2742652 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 62125695672361) (lf 1794205) (lf 3227973)) (node (lf 6493974569610265067656) (lf 1116998272919339160) (lf 62129454243913) (lf 85771570872336)) (node (lf 10805780631) (lf 56630687948871) (lf 958547) (lf 126458199326806)) (node (lf 56628540153895) (lf 1712209) (lf 8121098337) (lf 56628540153895))) (node (node (lf 11074117765) (lf 3959873587) (lf 123710025162959) (lf 3473751)) (node (lf 29139004497941) (lf 106115557187765) (lf 128108608659657) (lf 86871887822876)) (node (lf 53328528793629) (lf 1035945575865442438) (lf 2056419) (lf 138554572243056)) (node (lf 10920940892388331929636) (lf 132506252353737) (lf 3547567) (lf 10920940892388331929636))) (node (node (lf 1122313) (lf 11437260579116744491030) (lf 15504023779) (lf 3457381)) (node (lf 30238247673875) (lf 106115691405495) (lf 1941613) (lf 123155906297886)) (node (lf 106113677893777) (lf 1044949476249747592) (lf 8121147447) (lf 106113677893777)) (node (lf 1417261) (lf 48934106488855) (lf 3211559) (lf 1417261))) (node (node (lf 110512261177481) (lf 12282306713) (lf 1892455) (lf 3342703)) (node (lf 118209782161559) (lf 55530505150469) (lf 1648379043718479918) (lf 126456051843126)) (node (lf 125905692598437) (lf 1679557) (lf 8255135803) (lf 125905692598437)) (node (lf 1433647) (lf 66526426882121) (lf 3260721) (lf 1433647)))) (node (node (node (lf 9798992004) (lf 91882494649641645491191824) (lf 2072781) (lf 3227975)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 57731273269289) (lf 138548129792016)) (node (lf 10404369013426501148690) (lf 12027736550504854511622) (lf 974931) (lf 126458870415456)) (node (lf 10847144907794660253702) (lf 62128917192777) (lf 3187075) (lf 10847144907794660253702))) (node (node (lf 1105927) (lf 12550856883) (lf 122609976598687) (lf 3162463)) (node (lf 10268876947) (lf 106115557138605) (lf 136904835915977) (lf 109961632350236)) (node (lf 35736342732825) (lf 44535120453641) (lf 1859763) (lf 2064508)) (node (lf 92919941079177) (lf 6107619411) (lf 3326223) (lf 92919941079177))) (node (node (lf 22541666164741) (lf 11437512784544503480342) (lf 107598678076773038304280644) (lf 3457383)) (node (lf 47830836387863) (lf 106115691307167) (lf 13429788193594314162220) (lf 105564391079976)) (node (lf 123708011454609) (lf 745551) (lf 16712130791) (lf 123708011454609)) (node (lf 7315267629) (lf 103367511432038939215151126) (lf 3408169) (lf 7315267629))) (node (node (lf 9887797121270329483268) (lf 12953493657) (lf 108203214782563847118569510) (lf 3252619)) (node (lf 118209782210711) (lf 125907840344261) (lf 131407076245678) (lf 117660629778496)) (node (lf 125906229502117) (lf 1695823) (lf 2072701) (lf 125906229502117)) (node (lf 4228243495) (lf 53332287234073) (lf 3473717) (lf 4228243495)))) (node (node (node (lf 1409392645) (lf 132503030849681) (lf 1826911) (lf 3490121)) (node (lf 10403111059) (lf 33539064504349) (lf 66527500738601) (lf 100065759117336)) (node (lf 10478020867438799962124) (lf 127008023060679) (lf 811091) (lf 1835104)) (node (lf 127004935774343) (lf 132505178595529) (lf 3260675) (lf 127004935774343))) (node (node (lf 2617434119) (lf 11363716799950764785684) (lf 6510338129) (lf 3318163)) (node (lf 10537345173) (lf 139101174472877) (lf 132506789388489) (lf 131951865233436)) (node (lf 53328528744465) (lf 99135754527527676485861384) (lf 8121131109) (lf 53328528744465)) (node (lf 11879653513) (lf 1794259) (lf 3375385) (lf 11879653513))) (node (node (lf 40134926016521) (lf 100617327796375) (lf 125909316706469) (lf 3244397)) (node (lf 47832446984211) (lf 4362592305) (lf 139104396091597) (lf 131952670539816)) (node (lf 29140078370853) (lf 14631420108) (lf 16577781943) (lf 29140078370853)) (node (lf 11879686309) (lf 999917328870719638) (lf 3162411) (lf 11879686309))) (node (node (lf 9961593105864873598982) (lf 16711590041) (lf 8781695141208057757862) (lf 3506553)) (node (lf 1253401) (lf 15369609413) (lf 62129722499121) (lf 131954281152576)) (node (lf 1026919682631073957) (lf 7449862223) (lf 16980484285) (lf 1026919682631073957)) (node (lf 16040468655) (lf 6376087579) (lf 3408183) (lf 16040468655)))) (node (node (node (lf 9463472261) (lf 1466419) (lf 12913153249393756454942) (lf 3244363)) (node (lf 15944596496403) (lf 68723839311925) (lf 62129453998121) (lf 126454038577176)) (node (lf 8191210140627843104918) (lf 118211393151111) (lf 2056439) (lf 1867876)) (node (lf 26940786663461) (lf 123709085556937) (lf 3350935) (lf 26940786663461))) (node (node (lf 10134560903) (lf 12148056213) (lf 123709957996704) (lf 3539297)) (node (lf 12147925125) (lf 35738356211743) (lf 136905372803273) (lf 100066161770526)) (node (lf 123705863954585) (lf 1044949476249747652) (lf 7852564533) (lf 123705863954585)) (node (lf 1433773) (lf 1728709) (lf 3522841) (lf 1433773))) (node (node (lf 110512261111943) (lf 16711606453) (lf 1062977070778040484) (lf 3211631)) (node (lf 118207768879251) (lf 869299194305052832) (lf 1135039063399170220) (lf 109963377180726)) (node (lf 55528088969221) (lf 7315497029) (lf 16712130793) (lf 55528088969221)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 3326251) (lf 15906218149))) (node (node (lf 113810124972175) (lf 16711491737) (lf 1908841) (lf 3391869)) (node (lf 10330573015638421454868) (lf 47834058006599) (lf 1085498367919390896) (lf 131954818023496)) (node (lf 1368103) (lf 14027448463) (lf 8389599297) (lf 1368103)) (node (lf 35737416622121) (lf 1794203) (lf 3277119) (lf 35737416622121))))) (node (node (node (node (lf 1106053) (lf 35737416572945) (lf 1843405) (lf 3293509)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 62129454243881) (lf 86871082516496)) (node (lf 10268893321) (lf 56630687883271) (lf 958515) (lf 131955757547606)) (node (lf 56627600613383) (lf 53331750412361) (lf 8120967233) (lf 56627600613383))) (node (node (lf 11074183301) (lf 3691405331) (lf 123710025162911) (lf 3490135)) (node (lf 29138736029701) (lf 106115557187741) (lf 136905372803303) (lf 92369446043676)) (node (lf 18144022437905) (lf 1646665) (lf 2056403) (lf 1966192)) (node (lf 10920940888539839889416) (lf 132505178546321) (lf 3383707) (lf 10920940888539839889416))) (node (node (lf 22541129293831) (lf 11437512784544503578662) (lf 15436906723) (lf 3539301)) (node (lf 47830433718291) (lf 106115691405471) (lf 68727060930661) (lf 138549069316126)) (node (lf 123708011454621) (lf 1044949476249731208) (lf 7986798679) (lf 123708011454621)) (node (lf 3288703013) (lf 52232641372183) (lf 3227943) (lf 3288703013))) (node (node (lf 110512261243017) (lf 16711606441) (lf 108203214782563847118798918) (lf 3482023)) (node (lf 118208171532435) (lf 1459208065542299652) (lf 132507192058063) (lf 136351656640566)) (node (lf 125906229469349) (lf 15906480325) (lf 16980599003) (lf 125906229469349)) (node (lf 3288719399) (lf 48934106505241) (lf 3326257) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 132503030849705) (lf 1679517) (lf 3342663)) (node (lf 1543675923) (lf 16845856923) (lf 66528037642341) (lf 1179664)) (node (lf 981871590655615122) (lf 118211393167559) (lf 974899) (lf 131956428636256)) (node (lf 10847144912193109417990) (lf 53331750363153) (lf 3195139) (lf 10847144912193109417990))) (node (node (lf 1543577607) (lf 1482805) (lf 1008928926708908190) (lf 3211615)) (node (lf 99516339626131) (lf 106115557138589) (lf 136904835915945) (lf 123155772080156)) (node (lf 53328528777241) (lf 57729259986953) (lf 1728691) (lf 53328528777241)) (node (lf 97318121808009) (lf 5839151123) (lf 3522833) (lf 97318121808009))) (node (node (lf 40133852209157) (lf 12282388631) (lf 107598678076773038304280612) (lf 3539303)) (node (lf 30238247673863) (lf 864796144299262110) (lf 139104396091621) (lf 123156577386536)) (node (lf 7084274890716363292816) (lf 181425459019852) (lf 16712130775) (lf 7084274890716363292816)) (node (lf 7315234853) (lf 103367511405016791359471638) (lf 3457321) (lf 7315234853))) (node (node (lf 86321394720901) (lf 16711688373) (lf 128108608413863) (lf 3375481)) (node (lf 118209782145159) (lf 15369576645) (lf 1974385) (lf 123158187999296)) (node (lf 125905692565637) (lf 7449747535) (lf 14020088513050675347516) (lf 125905692565637)) (node (lf 7449468967) (lf 66526963769369) (lf 3506485) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 132504104607917) (lf 53332690034775) (lf 3539273)) (node (lf 12013723795) (lf 68723570860085) (lf 57731139051561) (lf 105563317338136)) (node (lf 1302559) (lf 118210990497927) (lf 811059) (lf 126459138850916)) (node (lf 127005875364007) (lf 132506252353743) (lf 3285391) (lf 127005875364007))) (node (node (lf 4764917767) (lf 11363716796102272647188) (lf 6510338081) (lf 3342687)) (node (lf 10268876933) (lf 139101174472861) (lf 132506789388457) (lf 138548935098396)) (node (lf 53330676293657) (lf 128107132035271) (lf 8121131061) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 1728659) (lf 3408153) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 9076653868811560468630) (lf 128108474179749) (lf 3309933)) (node (lf 47832447049751) (lf 12953559217) (lf 139104396091565) (lf 1376296)) (node (lf 55528357437477) (lf 5436448837) (lf 16577650871) (lf 55528357437477)) (node (lf 15906250925) (lf 1108007568553951382) (lf 3244331) (lf 15906250925))) (node (node (lf 87420906365063) (lf 12953395353) (lf 9076843046387410583718) (lf 3539321)) (node (lf 18143619768341) (lf 15369543813) (lf 1085498367919587536) (lf 138551351017536)) (node (lf 1026915284316102788) (lf 14027448519) (lf 139105000063164) (lf 1026915284316102788)) (node (lf 16040452263) (lf 12765696389844703002650) (lf 3473719) (lf 16040452263)))) (node (node (node (lf 10000343173) (lf 3691421747) (lf 12913148743045081579550) (lf 3342667)) (node (lf 29138736029715) (lf 33538661785629) (lf 66527500509225) (lf 131951596797976)) (node (lf 8191210140627843072142) (lf 127008023044231) (lf 2023651) (lf 131956831289446)) (node (lf 22542605918217) (lf 132505178579145) (lf 3416479) (lf 22542605918217))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 1859683) (lf 3309923)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 136905372803241) (lf 105563719991326)) (node (lf 106113677910161) (lf 936859236700815496) (lf 2023543) (lf 106113677910161)) (node (lf 1532077) (lf 1613973) (lf 3244315) (lf 1532077))) (node (node (lf 110510650499205) (lf 12953510057) (lf 1044961022799544484) (lf 3244399)) (node (lf 87421443301511) (lf 1613893) (lf 1135037413527748780) (lf 117659958689846)) (node (lf 55528894341157) (lf 14027432133) (lf 16712122600) (lf 55528894341157)) (node (lf 12684992653) (lf 53332287348809) (lf 3178801) (lf 12684992653))) (node (node (lf 113811198713999) (lf 864791196094234776) (lf 62129454243941) (lf 3416479)) (node (lf 10330573011789929414664) (lf 56630687899719) (lf 1085498367650955440) (lf 138551887888456)) (node (lf 30239724216359) (lf 14966972615) (lf 8389533793) (lf 30239724216359)) (node (lf 26941189333009) (lf 16846119067) (lf 3350935) (lf 26941189333009))))) (node (node (node (node (lf 1204357) (lf 62126769446953) (lf 2072801) (lf 3342661)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 66527500755017) (lf 100065222246416)) (node (lf 10805780629) (lf 12027664488512367419398) (lf 1007735) (lf 136353804124246)) (node (lf 56628540203047) (lf 53331750412305) (lf 7584096321) (lf 56628540203047))) (node (node (lf 13221798021) (lf 12550840499) (lf 123710025097375) (lf 3539287)) (node (lf 29139004465157) (lf 139101174472891) (lf 132506789404873) (lf 100066027552796)) (node (lf 53328528793625) (lf 44535120453701) (lf 2056371) (lf 138555109113976)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 3178765) (lf 10920940892388331929608))) (node (node (lf 22541666164743) (lf 11437512784544503578646) (lf 1876069) (lf 3359079)) (node (lf 17044108140551) (lf 106115691372719) (lf 68726792429645) (lf 1294366)) (node (lf 106113677861009) (lf 647245) (lf 7986798647) (lf 106113677861009)) (node (lf 4094042157) (lf 103367511432038939215151174) (lf 3309863) (lf 4094042157))) (node (node (lf 6198790635083801870468) (lf 16711606425) (lf 108203214782563847118798886) (lf 3391859)) (node (lf 118209782145171) (lf 1459221259950268420) (lf 132507192058031) (lf 1490998)) (node (lf 125905424130181) (lf 1941709) (lf 16980598971) (lf 125905424130181)) (node (lf 4228259887) (lf 66526426882073) (lf 3375413) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 106114751783057) (lf 2072733) (lf 3408201)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 62129454227497) (lf 85772107743256)) (node (lf 981886983818403986) (lf 127007486189767) (lf 1007715) (lf 136354475212896)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 3227907) (lf 127005338443943))) (node (node (lf 2617319431) (lf 11363464594523139899412) (lf 1004422578034032798) (lf 3244383)) (node (lf 10537312403) (lf 139101174472885) (lf 128108608430249) (lf 125354795368476)) (node (lf 53328528777233) (lf 99135754527523827993837576) (lf 1126035161941164210) (lf 53328528777233)) (node (lf 11342749833) (lf 6107586579) (lf 3277077) (lf 11342749833))) (node (node (lf 22541666230281) (lf 12819292311) (lf 107598678058756990325784612) (lf 3178861)) (node (lf 47830433718279) (lf 1581121) (lf 132507057823949) (lf 125355600674856)) (node (lf 8264866511433774596240) (lf 1695949) (lf 16712130743) (lf 8264866511433774596240)) (node (lf 7315365933) (lf 103367511432038939215052822) (lf 3506473) (lf 7315365933))) (node (node (lf 95118293082253) (lf 12148088985) (lf 9076870068535266394310) (lf 3408249)) (node (lf 6715326495144419672198) (lf 13490495621) (lf 7584211053) (lf 125357211287616)) (node (lf 125906229436549) (lf 6375989319) (lf 16980599021) (lf 125906229436549)) (node (lf 7449600047) (lf 66526426767385) (lf 3522869) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 132504104607913) (lf 53332690001999) (lf 3162443)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 66528037642313) (lf 109961363914776)) (node (lf 52231030448159) (lf 127007083520135) (lf 679987) (lf 131956697071716)) (node (lf 819750800968704134) (lf 123709085573265) (lf 3293443) (lf 819750800968704134))) (node (node (lf 4765048839) (lf 93091568025196665124454420) (lf 12986944728738332016672) (lf 3490145)) (node (lf 12147957909) (lf 1564735) (lf 136904835899593) (lf 1277980)) (node (lf 106113677910173) (lf 114912455614601) (lf 8389566565) (lf 106113677910173)) (node (lf 483373) (lf 14698602707) (lf 3473689) (lf 483373))) (node (node (lf 110510650499207) (lf 12953510069) (lf 130307497435301) (lf 3342701)) (node (lf 47832446984199) (lf 12953559201) (lf 132507057627309) (lf 1474612)) (node (lf 29139809902597) (lf 7315529805) (lf 2039929) (lf 29139809902597)) (node (lf 12684992677) (lf 1108003719927611542) (lf 3260715) (lf 12684992677))) (node (node (lf 96216999387271) (lf 16711688361) (lf 9076870068535266164902) (lf 3187075)) (node (lf 13745439023113) (lf 1026932878649892996) (lf 1085498367919587504) (lf 1572928)) (node (lf 1026919682362613892) (lf 14966989007) (lf 8389599345) (lf 1026919682362613892)) (node (lf 8781505959783715618958) (lf 1827035) (lf 3506487) (lf 8781505959783715618958)))) (node (node (node (lf 11074084997) (lf 3959857203) (lf 123710025195735) (lf 3211601)) (node (lf 29139004465171) (lf 68723570810925) (lf 132506789404901) (lf 138548666662936)) (node (lf 1318945) (lf 963883583378350214) (lf 2023635) (lf 1884262)) (node (lf 26940786663433) (lf 123709085556881) (lf 3482023) (lf 26940786663433))) (node (node (lf 13355786375) (lf 1499191) (lf 6913040483) (lf 3375461)) (node (lf 1237015) (lf 34638307647519) (lf 132506789159081) (lf 109961766567966)) (node (lf 123705863954577) (lf 8560226109437932765320) (lf 8121147495) (lf 123705863954577)) (node (lf 1532079) (lf 14094467220) (lf 3522845) (lf 1532079))) (node (node (lf 110511187370117) (lf 12953510041) (lf 1062975421309026468) (lf 3285391)) (node (lf 118208171548823) (lf 55530505183301) (lf 1957999) (lf 123157516910646)) (node (lf 55528894275589) (lf 1712333) (lf 8389615707) (lf 55528894275589)) (node (lf 15906349229) (lf 66526963769431) (lf 3211569) (lf 15906349229))) (node (node (lf 113810124955783) (lf 1116998272919437480) (lf 66527500755045) (lf 3539325)) (node (lf 10330573015638421454856) (lf 47833655336967) (lf 1085497268139327664) (lf 1638472)) (node (lf 56628003282983) (lf 16040714439) (lf 8389533761) (lf 56628003282983)) (node (lf 62125695688745) (lf 1843419) (lf 3547567) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 62125695639569) (lf 1843357) (lf 3211591)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 66527500754985) (lf 105562780467216)) (node (lf 720660063086346376) (lf 12027736546106405347334) (lf 974947) (lf 1753174)) (node (lf 56628540137479) (lf 53331750395921) (lf 3162371) (lf 56628540137479))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 122610245099679) (lf 3391835)) (node (lf 10182836931262867980292) (lf 103916399665309) (lf 132506789404841) (lf 105563585773596)) (node (lf 18143888220177) (lf 40136939708425) (lf 1859795) (lf 2031736)) (node (lf 10920940892388331913224) (lf 8855446076609906966672) (lf 3260687) (lf 10920940892388331913224))) (node (node (lf 40133852209159) (lf 11437512780695877238806) (lf 59930162274341) (lf 3408231)) (node (lf 30238650343447) (lf 106115691372703) (lf 13429734148748914294828) (lf 100066832859176)) (node (lf 123708011454617) (lf 745549) (lf 7986667575) (lf 123708011454617)) (node (lf 3288702989) (lf 103366625961301253300994070) (lf 3375401) (lf 3288702989))) (node (node (lf 7379454317793297612932) (lf 12953493673) (lf 108203214755541699262988326) (lf 3539315)) (node (lf 118208171532423) (lf 13758963909) (lf 132507191861423) (lf 109964048269376)) (node (lf 99517413499013) (lf 15906480269) (lf 138555311210682) (lf 99517413499013)) (node (lf 7449485359) (lf 66526963769417) (lf 3391797) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 132504104607919) (lf 1135030266031079580) (lf 3457353)) (node (lf 12013707411) (lf 1548349) (lf 66527500738633) (lf 86871619387416)) (node (lf 10477894764999764770828) (lf 113812943986823) (lf 1007667) (lf 138553498501216)) (node (lf 127005875314855) (lf 123709085573321) (lf 3252619) (lf 127005875314855))) (node (node (lf 4764803079) (lf 11363716799950764785700) (lf 1843297) (lf 3277151)) (node (lf 12147925139) (lf 106115557073053) (lf 136905372803301) (lf 126454307012636)) (node (lf 35736342700049) (lf 99135754527527676485877768) (lf 8389599349) (lf 35736342700049)) (node (lf 15637749925) (lf 1761491) (lf 3277079) (lf 15637749925))) (node (node (lf 40133852274697) (lf 12282290327) (lf 107598678076773038304034852) (lf 3195245)) (node (lf 47832447000599) (lf 4362592317) (lf 132507057823917) (lf 126455112319016)) (node (lf 1351717) (lf 1794255) (lf 16577781975) (lf 1351717)) (node (lf 7315234829) (lf 1108007568553951430) (lf 3522857) (lf 7315234829))) (node (node (lf 918828892453707908) (lf 16711590057) (lf 9076870068535266394278) (lf 3473785)) (node (lf 7896026205551422750854) (lf 125907571875973) (lf 7584194609) (lf 126456722931776)) (node (lf 810742502202318980) (lf 7449731143) (lf 139105067180221) (lf 810742502202318980)) (node (lf 11879702695) (lf 1794139) (lf 3359031) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 132504104607889) (lf 53332690001951) (lf 3195211)) (node (lf 1220629) (lf 35738221977629) (lf 66528037642281) (lf 125354526933016)) (node (lf 8191075032088930599054) (lf 127008023109831) (lf 111830139851395718072385586) (lf 138553766936676)) (node (lf 1384489) (lf 132505178595473) (lf 3326211) (lf 1384489))) (node (node (lf 9597689991) (lf 11363716799950764670996) (lf 15101321377) (lf 3514795)) (node (lf 12147990677) (lf 35738356211759) (lf 128108474212521) (lf 92369580261406)) (node (lf 106113677910169) (lf 128106595147913) (lf 8389566517) (lf 106113677910169)) (node (lf 163831125229612) (lf 14430134419) (lf 3490073) (lf 163831125229612))) (node (node (lf 110511187370119) (lf 12282405017) (lf 1062977070778040516) (lf 3162479)) (node (lf 84023517438318590189256710) (lf 12953460897) (lf 139104127590573) (lf 105565330604086)) (node (lf 55528894308389) (lf 5436448781) (lf 13872496543863466164312) (lf 55528894308389)) (node (lf 11611185293) (lf 1108007568553853078) (lf 3309867) (lf 11611185293))) (node (node (lf 96217938927759) (lf 16711688345) (lf 9076870067985174806694) (lf 3219847)) (node (lf 10330320810210796666888) (lf 1630279) (lf 8892402629997261095088) (lf 126457259802696)) (node (lf 1026919682631049348) (lf 16040730831) (lf 8389599329) (lf 1026919682631049348)) (node (lf 1450033) (lf 2056411) (lf 3522871) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 3557187603) (lf 123710025195679) (lf 3359063)) (node (lf 15944596496389) (lf 68723570810909) (lf 136904835916005) (lf 1245208)) (node (lf 18144022470681) (lf 1035941177416278150) (lf 2023603) (lf 136355548954736)) (node (lf 26940786647049) (lf 132505178579089) (lf 3514795) (lf 26940786647049))) (node (node (lf 13355901063) (lf 34638307581975) (lf 194620404039779) (lf 3391845)) (node (lf 17044108140563) (lf 11732417495893935505438) (lf 136904835670185) (lf 117658348077086)) (node (lf 123708011454623) (lf 1044945627757707400) (lf 8121147479) (lf 123708011454623)) (node (lf 12483674284) (lf 1761367) (lf 3227941) (lf 12483674284))) (node (node (lf 110512261111941) (lf 16711688375) (lf 1062977070777794724) (lf 3309935)) (node (lf 118207768879239) (lf 55530236715013) (lf 62129856897103) (lf 125356540198966)) (node (lf 10773348923201055662084) (lf 15906513101) (lf 8389615675) (lf 10773348923201055662084)) (node (lf 15906218125) (lf 53332287348761) (lf 3244337) (lf 15906218125))) (node (node (lf 82209907356971112272592904) (lf 1116992775226982552) (lf 57731273498665) (lf 3383707)) (node (lf 10330573015638421438472) (lf 56629748359175) (lf 958563) (lf 123159664394326)) (node (lf 30239321546759) (lf 16040845519) (lf 8389402689) (lf 30239321546759)) (node (lf 26941055115281) (lf 2072795) (lf 3178821) (lf 26941055115281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae17d83db0789 0xf1a31fc67b0c7d 0x187c1e3c3cd0a12 0xf3607e85b10b46) (w 0x91a284c67f0c3d 0x19242fa84670a26 0x1884311859d0b3e 0xbec2448181078e)) (q (w 0x19fc2f7459d8a8e 0x19e230fc5b10b3f 0x14242d846798cf6 0x142c28a83c88e5b) (w 0x34c10d82448e5f 0x1cce0d6823a8e63 0xf461e8851d07ad 0xef21ebc4210616))) (q (q (w 0x1cde05c873585da 0xa5c39cc0a10461 0x6fa39dc5150a02 0x118a161c2c30592) (w 0x19dc30b473d887a 0x1524254855a8c2f 0x192433186208e7f 0x1d062cf85e48c43)) (q (w 0x18d23a1c4b708ad 0x179c11946358c6e 0xc441ea47458b36 0x1d2621183d28e8f) (w 0x169a3a5c31307a1 0x17bc12145938b26 0x1d3610d82328b4f 0x8b611b85030459)))) (q (q (q (w 0x1b5211bc54b0e0d 0x2bc004474f816a 0x6dc2cc85d88ea3 0x179c33d866c8bb3) (w 0x1d56289844c8ea7 0x17aa3abc67b0bcd 0x19fc32247598c6e 0x1d76233863d0eb7)) (q (w 0x13a22ebc5d7036d 0xd8c279475f86fa 0x1d8e1b083508ec3 0x1d9621c837b07ea) (w 0x179c122859b0be1 0x1504299874d0436 0x1d4605c87508b37 0xf4a3b3c2f30779))) (q (q (w 0x15242ad4769875e 0x1722235c46b0ed7 0x116a3b6c5e70cf6 0x19a42c6476f85d6) (w 0x13623b8c0010ba6 0x1dce22b845b03b2 0x90a3bac21b045d 0x16642cb47778436)) (q (w 0x17d431b86228b2f 0x188e0ab81a08b33 0x74e27d81d309e5 0x136a398c5470e61) (w 0x91a0e9c4f303a6 0x18dc30845998b32 0x16e62d085b88c23 0x16362c7858d0001))))) (q (q (q (q (w 0x1a2a2c7c5a30b4d 0x124c19645a7809a 0x1dee1c084fa8ef3 0x1de23bec04d01f9) (w 0x16842e7477980a6 0x17de2d085f68b9f 0x6da2d0c5a10bd9 0x174c0db45ed8ee2)) (q (w 0x1dc628982428ba7 0xd2a3bfc0530659 0xa840df46198c32 0x179c33d85b28543) (w 0x17223c0c0ff0bcf 0x7403347838c7e 0x183e331860e80cf 0x86411d47858b6a))) (q (q (w 0x135e26b84588f0f 0x1e26099812b0d4d 0x161e2c485870001 0x16d42c4c6630b95) (w 0x16662cc83ca8b97 0xa323c5c0cb01f9 0x142c12042298452 0x97c36d42418492)) (q (w 0x32435c42498dd2 0x1ba62c28722851b 0x91a3c6c5e70465 0xbcc22d478f8436) (w 0x1e4e05180fe8f23 0x1e560ab84930345 0x168e2d185ef048d 0x17be2db87590461)))) (q (q (q (w 0x1e523acc78501f9 0x19fc2e3478580a6 0x16662a385988cff 0x14b23cbc2b90eed) (w 0x18aa144c28b0512 0xa2e20d834b0c2e 0x8c2150c2a90541 0x101c35a42a98e82)) (q (w 0x1e662e781a08c2f 0x112a3cdc3af0779 0x1e7e119879d8a26 0x1e860d285cb01fd) (w 0x1e8e1e5851108c5 0xf523d2c421079d 0x1e9e2a980e5076e 0xa8e15182af037d))) (q (q (w 0x15aa157c51108cd 0x198c32447a989da 0x1eae1c984388c93 0x10e23d6c4230871) (w 0x19123d7c3930842 0x198c32046458cfe 0x198e26585728c83 0xef233fc03d08e5)) (q (w 0xe8427d40b5816a 0x165c00047b18962 0x1ece20e83d08b2f 0x12743dac54f08e5) (w 0x14419847b78882 0x1c8c103868a8f73 0x1eee21e8464840f 0x3be002800301dd)))))) (q (q (q (q (q (w 0x6fa3dec43d08cd 0x11b2158c2b1054a 0xbec1e247bf8882 0x1f0e29f87268f83) (w 0x5ca3e2c5750e51 0x156a010c02103ae 0x14cc3a641d78a96 0x1cae2a1872a8e9b)) (q (w 0x22cac5950001 0x1644000458b8b16 0x16462e881b68003 0xd2a0dbc5d5036d) (w 0x186c1a545d18c2a 0xfce31383f28697 0x145a21fc63b087d 0x199c28b45d58cca))) (q (q (w 0xfce33d83f28a2f 0x16da2eac67b0ba9 0x17f42de45b78c6e 0x16ae2fe85aa8b7b) (w 0x195a2fec6750c51 0x19d42c846158cea 0x174633a85d08b23 0x162a30dc6770c9d)) (q (w 0x19a42df458b8cee 0x170e33485c28b7f 0x1822300c6690c01 0x19742f046098cd2) (w 0x632e80008bc3 0x180a0dbc65d036d 0x18c42ca46038c62 0x16a62fd85a88b2b)))) (q (q (q (w 0x1e7a2f1c5fb0bc5 0x55c22745fb82ae 0x55c3aa822e8c4f 0x87c10e85ec8c53) (w 0x8b411881550c63 0x12c417583428c6f 0x18fc314463b8742 0x112a314c5390eae)) (q (w 0xbbc1a1464f8c7e 0x91232bc4b10742 0x8c232ec2b901a6 0xb6c1de46658ea6) (w 0xe8425e83408ccf 0x19d615c86e48cd3 0x122e38c848b0e45 0x123e37e848f0e31))) (q (q (w 0x1c5a33bc5790e51 0x1cc233dc52f0a62 0x1e7e15c821b0552 0xf523e3c2190489) (w 0xe2419847c9817a 0x5f40c185ec8f97 0x69c020808882fb 0x1f360cb814f0042)) (q (w 0xf523e7c0c10b19 0x6043dd47d18a46 0x3f411f81a48fa7 0x8ea3eac5cf0b72) (w 0x1f1e04b80f30f8e 0x9123ebc0cb0b2d 0x1f6e06087d98446 0x1b123eec5890cdd))))) (q (q (q (q (w 0x912163c6e5058e 0x42d647df8a2a 0x112c0ac82e28b5b 0xbd23f0c5310892) (w 0x26407c47e3804a 0x60423340998182 0x1f9e187833a8fcb 0x91a3f4c5810e4d)) (q (w 0x16c04447eb82fe 0x32c3e747ed80d6 0x1d2e073874a8f9f 0x26407e809f0fad) (w 0x6dc2fc409f81fe 0xef20dbc283057e 0x15ec39242bf812e 0x3f401881a28bf3))) (q (q (w 0x1f5e2e785b9008a 0x824264861b0bb9 0x13223f7c1c906aa 0x68a2e8c5d10c9a) (w 0x82417181e30092 0x195432985e30c06 0x72422383590992 0x1fc616182d88bc7)) (q (w 0x176a2e8c1c90ba1 0x90a2c8c2090b22 0x112422785130332 0x19b431f86730bee) (w 0x153c18883ce8fe7 0x1fde0e484c88feb 0x1fe617185970c09 0x103435a47fb802a)))) (q (q (q (w 0x132432a809f0ffb 0x3f40ce8246813f 0x3fa0cec5b90bee 0x12422787ff802a) (w 0x304065858b02b2 0x200e0a787869003 0x20160f281e30481 0x29a403c1e50485)) (q (w 0x153c3b440a78b5a 0xcc23345ad8e3a 0x1b9412a86f48067 0x79c0f187ba9013) (w 0x162c065819c9017 0x8242c885dd0442 0x19be320866e901b 0x14f421e85570896))) (q (q (w 0x1eec3fb81990a62 0x202c20d84e1068e 0x14c42ab866b0eb6 0xdc4231480f8a7a) (w 0x17f430a880f06da 0x8242ee85db0c36 0x155c335875b1016 0x118e298853d087a)) (q (w 0x16340ac82e10899 0xa2e20d862d0516 0xa2a170c7f70fe5 0x90412180cb0a26) (w 0x8240f281e30fb6 0x17dc20d862f0bc2 0xa2e336863f0ce6 0x186c0ce87f71001))))))) (q (q (q (q (q (q (w 0x8242c885dd0442 0x1f822edc3470b72 0x195418487f7065e 0x5642cb86050c16) (w 0x14c2f145e1833e 0x17f6225844d0346 0x90c06585130bc2 0x7940f187db0482)) (q (w 0x18fc33985cf0bee 0x155c33886110cda 0xd1c2ed85310a82 0x18fc33984630516) (w 0x14c42a085570cda 0x3fc19787fa8517 0x162c0ac8049089e 0x6743fb80cb0182))) (q (q (w 0x16442ee82210c36 0xb82231c5b90412 0xcbc2cb87fb0caa 0x16e40cf815901fe) (w 0x17dc3ed86710c22 0x32c28985fd0ce6 0x7940f182410486 0xa2c1a2836d08c6)) (q (w 0x17dc2e7863f0c22 0x155c339866d0ce2 0xa2e29888090a82 0x181407f805305c5) (w 0x1ffa170c597014e 0x44417044638092 0x176e231834707e2 0x106c088834505c1)))) (q (q (q (w 0x18cc2dd85db0212 0x30423185970b1a 0x112c2278513033a 0x16e42de87d70c7e) (w 0x15042ab86730cda 0x71c0e181c51012 0x8ac14581b50392 0x22c2cb41c78a62)) (q (w 0x67c0ac80ff01fa 0xb8612a86e48517 0x176e15682ab0d65 0x67c22685e30895) (w 0x18fc07e851300a6 0x19b42dc85cf033a 0x150406385570ce6 0x14c41f581c71012))) (q (q (w 0x160c2bb84310866 0xc401941c78fd2 0x44038807e8067 0x18ac317858b0b26) (w 0x196c40785ac8b27 0x164c208858d0ca2 0x15042ab86730b56 0x19522eec1fb0a62)) (q (w 0x1fc26480710b52 0x56400a8011089e 0x164c20d83470bba 0x19cc2d581fb03fe) (w 0x15042ab866d0c7e 0x1f4c2d640118a62 0x32c060801106e2 0x1d6c07e80ff017a))))) (q (q (q (q (w 0x155c339866b0b72 0x104429888090a82 0x16e43394011809a 0x1fe2ab80fd00e3) (w 0x444048541018e 0x10cc21881c7009a 0x160c29883eb0fd2 0x1ff439440118aee)) (q (w 0x112a2c9c12b038f 0x20140cf85130fde 0x16e42fb80fd033a 0x16a61a982e2833b) (w 0x16a422783550fed 0x16342cb86510c0a 0x18fc0298049033e 0x14c42a085570cda))) (q (q (w 0x16ae2bb8728833f 0x8240f287870485 0x6640ac858d0bbe 0x1fc20ccc14f0386) (w 0x82634586c50276 0x113c231880d0382 0x6640d181e30fde 0x7dc37a8729055a)) (q (w 0x30406585cf0bee 0x15dc336863f033a 0x16e407f80970b06 0xfac2a085570ce6) (w 0x304065819f0a62 0x19b431f8593033a 0x15dc2a085570ce6 0x6661f585310b06)))) (q (q (q (w 0x1c7425283110f69 0x11220cfc7230dfa 0xa141f94463887a 0x14442c6834b0ba6) (w 0x11240ac828b0a1a 0x1ca404f844f0fe6 0x3fc06580c10ff6 0xe2c1c2838701fa)) (q (w 0x66402681ff03f6 0x18fc31a8593086a 0x19cc33686710b72 0xfac40485410aae) (w 0x27e2bb85830a62 0x32e1a483470719 0x3f421a804d0339 0x19c42dc863f0c6a))) (q (q (w 0x31c2ab86730cda 0x27c09288090a82 0x1fa42c185770022 0xb0a008c53107d6) (w 0x10f4019409f89a6 0x10ec22541998a7a 0x7ee29e87bc833b 0x1e2a0ffc053065d)) (q (w 0x4c0d1428b808a 0x460088718870b 0xe1e0ac8049034d 0x69a1f9c5890349) (w 0x19c22c9c0ff0b96 0x1d400445dd8c22 0x1d61128227037e 0x2406380730d85)))))) (q (q (q (q (q (w 0x8ec04b80ab01f2 0x21c044806d00ea 0xe8c10b87ed0f9a 0x1c8435986890282) (w 0x1b602680410bb6 0x1c8a039c5830de9 0x91a03ac68b042e 0x1b437d40ab818e)) (q (w 0x16b2036c2e10ffa 0x1f842898247017a 0x15040d081530992 0x4420a0c64d0bfe) (w 0x6d40e681cf0212 0x5040cd844f0992 0x161c2c6864d0b76 0x17dc02280490132))) (q (q (w 0x19cc2de85cf0b72 0x15042ab866d0c7e 0xdc417187d30a62 0x1d6c20883450692) (w 0x2642c385ff0cd6 0x15042ab86730b72 0x6d602480450a62 0x4420a0c1fb0281)) (q (w 0x113c26481cd039e 0xfc417181410336 0x6d4182841b068e 0x181c31585ff0c9a) (w 0x1b404c858b0b0e 0x173c2de863f0eb6 0x19b433585f70b72 0xb842a085570ce6)))) (q (q (q (w 0x11402485310822 0x43c14281088223 0x144c123824301ea 0x1a426487e101eb) (w 0x13402481a102a6 0x1a61a483450a82 0x426226843b033d 0x1f4c03481790336)) (q (w 0x18fc2de85f706d6 0x1694335875b0cda 0x16a42c685bb0c9a 0x16e404c85870bfe) (w 0x155c33985cf008a 0x1a602485310a82 0x113c224819b01e9 0xe34065835506ae))) (q (q (w 0x17fc2dd85a900d2 0x162c2c3858d0c3a 0x18d421a806d0132 0x16e42e785bd0c7e) (w 0x19cc33686710bee 0x44417085410aae 0xfac0248045009a 0x14a40cf40698a62)) (q (w 0x60439482ad0476 0x69404b814f02f2 0x16e42e780ff034e 0xb842a085570ce6) (w 0x14c41f5807300d2 0x200c05540698aee 0x604084406d8342 0xb6c03681790336))))) (q (q (q (q (w 0x1ca415683af077a 0x25c31f85410a62 0x16e42e780fd01f2 0x155c339866d0bee) (w 0x1cc1708541018e 0x15dc29883eb00d2 0xffc18b835080d3 0x1de2036c3d90e3a)) (q (w 0x10d41c183090cce 0x15cc1b2806d0822 0x8ec28f85250a56 0x162c3038729055a) (w 0x2f404b814f0302 0xe1c0d381a50fb6 0x18d414580fd01fe 0x16e42e787d50c22))) (q (q (w 0x155c33986710bee 0x14c41f588090a82 0x15dc034807300a6 0x4600887e90b06) (w 0x440958577038d 0x1a0420686888023 0x46008871880d3 0x1b616c809f09f9)) (q (w 0x4404cc4910e31 0x13940c9846e8023 0x1c9c0088706813f 0x32e2a287d28023) (w 0x15aa07ac6450349 0x43e22581098a1a 0x60422687830345 0x6040d14111887a)))) (q (q (q (w 0x85c09d82d88283 0xe8c09d806c833f 0xdbc233406d842e 0x151421e847f0fa6) (w 0xebc3fa41b58302 0xe441cd8350839b 0xef41b082f4839f 0xa1600280af0487)) (q (w 0x1bf2145c5650ae5 0x134c2b9430980a6 0xf3c01f80ec868b 0xebc142834787a6) (w 0xb6c19643498a96 0x16d405c860f077a 0x39c17b80fd0012 0xa141e983cf017a))) (q (q (w 0xef21abc54b075e 0x964372436b8ec6 0xd5a1b8c01106df 0xd2438c86fd0926) (w 0x192a1a4c23d01e2 0x187c12043578bee 0xd24008438381fa 0x171a1a4c3710612)) (q (w 0xb443d043878b1e 0xe361d783bd012e 0x1ca41f8c40906a1 0xf541fa857f06f6) (w 0xe341c180bd075e 0x75a1c6c2db0a96 0x1f221c6c38d08f2 0x16dc3bc80fd05ee)))))))) (q (q (q (q (q (q (q (w 0x6943ea85cd0c26 0xb4437e8493075e 0x25c121441b8a96 0x1de430985b901fe) (w 0xdec18f80030dfa 0x75c1ea84a305ee 0x106c1c180bd075e 0x1c64008854b071a)) (q (w 0x75c251871c871b 0x1bd4008838d0302 0xd261a483710612 0xdc6213842906a1) (w 0x15140c080f508cd 0x3da07ac47f087a 0xfa437e438d8b6e 0x172c07e43498692))) (q (q (w 0xd261a487228837 0xd261a485850de9 0x1326109820f037d 0xd26008826b0691) (w 0x20a2c3c31b07a9 0x1ac00f807906e6 0xdc417a8351079e 0x2dc1de83610802)) (q (w 0x1aec343854b075e 0x4cc08e826b0f12 0x1122035c131024a 0x1ac1a440838c7e) (w 0xc2c1a8406b8022 0xd262a287e4824b 0xdc61858429079d 0x10a61a0801f0671)))) (q (q (q (w 0x1c822c7c0af0779 0x1bc22d2c5850afe 0x16962d286f30af6 0x12e42d4c6e90de9) (w 0x44035854b0ab6 0x16b61db800880d7 0x46008826b00d5 0x1ae10880770109)) (q (w 0x8ea008c0110e0d 0x31c35f42118776 0xd8e1b182f48b77 0x91a2dec6030ca5) (w 0x174c2ca87cf030e 0xae412041878bae 0x15140c345cb818e 0x11b4235846e830f))) (q (q (w 0x1736175817288d7 0x214043801900dd 0x10941c784388033 0x21e1bd832080df) (w 0x19fa2edc0dd0e91 0x133427e403b8076 0x178602b80088bbf 0xf541e9837b063d)) (q (w 0x17f62a583b70bc7 0x17fe012845302e5 0x1caa2e6c2ed0b99 0x5a422c42af855e) (w 0x110422c44cf899e 0x18561c084f88c17 0x1e8a30ec62108cd 0x13f230fc5090eb6))))) (q (q (q (q (w 0xe8421c46218742 0x18be06783ca8c57 0x3e2319c59f0cd5 0x4cc07c464d8142) (w 0x194e186846c8ca3 0x19562ab866f0899 0x5ba333c54f07a9 0x153c3a3466f83b2)) (q (w 0x1a1e17583bc8cff 0x190a344c7990c85 0xdec1ea46b38b42 0x152c1e946bf87a6) (w 0x1bce2fb87308d87 0x156a1b0c3610779 0x1daa37dc5490946 0xebc1e74747893e))) (q (q (w 0xf3c01f83d28e93 0xc6618c83d0807f 0x1d8e2a583af007d 0x3f23bcc4cb08b1) (w 0x14dc1184783809e 0x126c2ab47878436 0x1d2e211874a8f17 0x13f23ccc21b0461)) (q (w 0x12442ab47a1842a 0x1ed62a085568f47 0xa2a3dec3af0cfd 0x15043d1428b8996) (w 0x1f2606f83188f47 0x1a1a32bc05d0cad 0x51c21c47cd8766 0x1f5625c81d68fa7)))) (q (q (q (w 0x12c43ebc2eb0671 0xcea3edc30b0722 0x37c1e8805706ea 0x1d9e05987668fc3) (w 0x91a18fc31f079d 0xed41e947e5817a 0x154c07087688fd3 0x1fb6293845681c3)) (q (w 0x149c22d866f08ad 0x1fc61d083428fdf 0x94a3e6c0a90f99 0x7ac27042538aa6) (w 0x16e02d833a83d7 0x16b23f9c72f048d 0x153c1e883d30636 0xdf401e83208b5b))) (q (q (w 0xc723fac3390686 0xc7623784710a9e 0x115c0ea802502dd 0x4323ffc45908df) (w 0xe641a8410d850e 0x14cc2ab4287871e 0x200608f864c8733 0x45a318c6310461)) (q (w 0x1fac0af410d821a 0x174c2ca85bf01aa 0x1c42ab41178bae 0x130c225415f81f2) (w 0x1c603880fe8b7f 0x3fa401c2db0f35 0x19242324809809a 0x18cc123480d8be6)))))) (q (q (q (q (q (w 0x156c28e8686901f 0x135e0b484d69023 0xc72409c3af0d0d 0x3fa18ec47106e6) (w 0xd7c22b4815824e 0x1d163a285c8902f 0x13d427e837709d1 0x206e2d185e49033)) (q (w 0x7ea361c3af0d85 0x11f40cc41fb88fa 0x11ae2a4846a8333 0x19723d1c5310f45) (w 0x14e4313465d8a8e 0x17f600385fc8c4f 0x187a317c5470c5d 0x14e42fd461f8a86))) (q (q (w 0x44623f81108bf7 0x11d23f9c5470fe5 0x32a238c4710a36 0xecc14240cb88fe) (w 0x121c2488712850b 0x55c29c844c88eb 0x19941cc481d887a 0xcc2f646658a66)) (q (w 0x8bc0f282830116 0x1ddc12381a10466 0x86c2fb85cf0b42 0x8ba141c1810a8a) (w 0x168414181a1038a 0x7160c0821b0b9e 0x202c0f683870341 0x32c0c0854508fe)))) (q (q (q (w 0xcc04585948507 0x8cc2268247002a 0x171c3ab863f0b3e 0x10f410d85390b92) (w 0x60423f81570a8a 0x7140068232802b 0xb8a019c21b0b42 0x112c007832706b2)) (q (w 0x68c0198643089a 0x14e42eb8603002a 0x15140c0847f08ce 0x55c10d8283087a) (w 0x15841d685168117 0x186430082e2838b 0x7143fc438786b2 0xd640e4808b070e))) (q (q (w 0x190c226844b064e 0x6840da85390066 0x11fc23381a3005e 0x22e21e85450302) (w 0x68a0e2c15d0465 0x11aa1c3c183008a 0xffc1a843ad89c6 0x138c2b0c4090a2f)) (q (w 0x167c28487f28bdb 0x180e396862e8c03 0xf8c1d580c30795 0x1132061c54305f6) (w 0x1cb629c82330d66 0x79c0f2877108c9 0x9422982f483cf 0x1dc606780fa88a7))))) (q (q (q (q (w 0x223f9c7c50e45 0x1b4a3fcc0df01b2 0x1604391480b8922 0x150c17d83ca903f) (w 0x34411182469043 0x1e8c300866a8447 0x1c1a411c3e5019e 0x1c8220bc6c5082e)) (q (w 0x150437247218b02 0x1c862bb8720904b 0x209e29f85410db5 0x209c37185470e09) (w 0x17ee31f85fa8dc7 0x1c1601c803d07a1 0x1421180e30b59 0x16e176805a904f))) (q (q (w 0xcfa414c38109f9 0x17140c4482b85da 0x163432d45c58b2a 0xc441278470905b) (w 0x13da254c4a90f7a 0x1c7227bc1d903a2 0x1ba4388482f8a92 0x91c28984648dd3)) (q (w 0x19ac2fb84658eb6 0x3941e948318ce6 0x8ca1dbc3b70aa6 0xd7419d483382ae) (w 0x20d617383610036 0x1a821e2c3e10789 0x1c7241bc123024e 0x20ee33288398a7a)))) (q (q (q (w 0x153c0c8831b08e5 0x151c06782448323 0x65423b483d8436 0x20fe0ab81a688ef) (w 0xc1e30c8609060d 0x18262ab87dd0349 0x15ca30cc1810eed 0x48c07e47dd855a)) (q (w 0x1d8c1d7831e9083 0x604411431f8a96 0x1a26344844a8ec7 0x208e2f585b71001) (w 0x86c0d3876d045d 0x18ba421c53902ae 0x20fa422c2470a2a 0x3441e4484780a2))) (q (q (w 0x33c3ef862e9093 0x19ac28486730bee 0x212e1e182408fbf 0x213610e821f02f9) (w 0x69a157c2fb055d 0x1d6c157484f80a6 0x176433042af8a12 0x19143dd466189c2)) (q (w 0x14e411746458c46 0x55c2df485182ae 0x8ba2dfc537087a 0x5f42334853843a) (w 0x60c18181fa82fb 0xc0e02983308307 0x5fe2e9817f0b19 0x33c017802d1089))))))) (q (q (q (q (q (q (w 0x21561d284f8908b 0x62a42bc051065d 0x62e0d181a703c6 0x4d609a81430d81) (w 0x78e25283a10671 0x62a1c2c00d0709 0x974372418b8b82 0x1a7c360c6f50b83)) (q (w 0x8040fe85d290b3 0x806149885283fb 0xa562af82950ad5 0x1b520f2c1e50349) (w 0x170434f42e185c2 0x54414d822c90a7 0x21760c0846890b7 0x115a42fc51b08ad))) (q (q (w 0x3443ec4861893a 0x1f6600781a281a3 0x13ea430c44110c1 0x12f43f8486389ba) (w 0x4fc350486580c6 0x19ca09ac1350d56 0x10f422546f38de6 0x1f4086811a90cf)) (q (w 0x18c334407d81b6 0x436097868081b7 0x1882434c43d0899 0x130c227486b897a) (w 0x21be064880090db 0x57a438c13f0d71 0x21ce29f80c9023e 0x21d61d084bd09f5)))) (q (q (q (w 0x6fa2aec55d0ba9 0x21c436e45d58582 0x12f43fa88748dbb 0xb142ea4871842a) (w 0x21d626482d88bab 0x3e230ec61d0c5d 0x139c27c4877819e 0x132c259845890f3)) (q (w 0x21f613286e490f7 0x117a327c64f0b65 0x1ca243fc4cd05d2 0xdcc19048818afe) (w 0x116a441c33f0686 0x179c07c48858a36 0x22260bc8246910f 0x2192445c1e9036d))) (q (q (w 0x36e1d080db0eca 0x1c8a3b2c39b09f9 0x151c37048658afa 0x1d6c045488d8a86) (w 0x1b6425a86de911f 0x18f42e7888e9123 0x10f40ab844b0c86 0x16340fe488f8436)) (q (w 0x1df6098877c83fb 0x18da404c1311011 0x1684116463790b6 0x225625a855a9127) (w 0x3ea44bc4e308e1 0x138c27d48998bce 0xbbc0b6845a9137 0xd441c884fc85df))))) (q (q (q (q (w 0x115c2b184c905d2 0x132c331828b0a42 0x202e4058718913b 0x125e36984970e45) (w 0x124427a84cb0e31 0x132415886d309ca 0x26244fc2a508f2 0x11e437e86d3113a)) (q (w 0x228601181748133 0x91a44ec4b11139 0x13fe28184ff101a 0x140e06780c90db9) (w 0x1b7638c889d0df9 0x8b2406c8930ce5 0xa2c26448938bce 0x225e18688969147))) (q (q (w 0xeb244dc3911135 0x138c1a843ad8a42 0x229e26981be914b 0x13d2329c4e30ca5) (w 0x11fc43348a983de 0x7ce0f988a890cf 0x146428d87ff0cc5 0x5f23ffc4af0996)) (q (w 0x6fa0bec21f043a 0x27e2908565013e 0x1b9438e821b0115 0x1274305421d82ae) (w 0x22a639f86f88c17 0x8ba3e0c5430f81 0x12c443f48ab82a2 0x225e252889690ff)))) (q (q (q (w 0x88a40ec47f1039 0x14cc3da42238a8e 0x3462a380d08f6b 0x194a3ccc5330f31) (w 0x14e40e24653894a 0x1e2e299878a838b 0xf1230cc5450c31 0x151442e43c58a7e)) (q (w 0x16fe23d85be90bb 0xaba436c53510d9 0x151c3ef42af8a86 0x1f6003807c8fbf) (w 0x79a27fc54509fd 0x11fc3224185830a 0x19162a3884483cf 0x223a422c0a110e5))) (q (q (w 0x55c045487388fe 0x45e2a381168117 0x61203ec34f00f9 0xf9442241858a8a) (w 0x21ce29c8872908b 0x1ba3b8c0530ee1 0x139c27d488f8272 0x58c43d48ad8722)) (q (w 0x1bf425a871890f7 0x1d6c2c4808a915f 0x9041e084669163 0x191e2a185f10c8e) (w 0x682459c35708cd 0x4a407c48b58906 0x168e2d185b0916f 0x225c44d81ef0329)))))) (q (q (q (q (q (w 0x144c2cc4195894a 0x7be06785470c3a 0x11d4366847d0d9d 0x1b4c243871c88eb) (w 0x1b3632983508c3b 0x182a45cc5190ac6 0x1c72237c44108de 0x1c9a45dc71908fa)) (q (w 0x1d5c2fd48bd8ab6 0xac427284fa8bf7 0x1c32036c06d042e 0x129403648bf880a) (w 0x1b634587230746 0x1e621280790235 0x46e22084a10edd 0x32435b804d0d05))) (q (q (w 0xa4414d85d68943 0x8b40ad86308d07 0x71416f875482b7 0x3c226463182ba) (w 0x1d5629c88328d6f 0x62a419c2f106a1 0x54408b418b8b16 0x1264181411782ae)) (q (w 0x45e10d81169183 0x2122146c0cf0519 0x3543f548498756 0x27405285948fd7) (w 0x69c3b6822c9187 0x1a0e46186828edb 0x22a2461c21b10a1 0xf7439348a98df6)))) (q (q (q (w 0x9dc2c286e6918b 0x231439f88a90d2a 0x1a7a34ac3db07be 0x231e37a88a984ee) (w 0x188a464c3df118a 0x1d5c2c4864705a2 0x191e21e81810bd2 0x232621786e91191)) (q (w 0x1a7c465c2790da5 0x1ad414b8850919b 0x103410d847f0c8e 0x231c38e86e50e32) (w 0x153446681970ffe 0xf7c46484b90ab6 0x1bf446286950456 0x1fb4343464787b6))) (q (q (w 0x1a5626582eb0962 0x1a7c3f6c2710da9 0xf7c32388c51193 0x231605281c48c8f) (w 0x14e40f384ed0d11 0x1c9a0f3c43d02ae 0x60430044ed903e 0x6042d180f8919f)) (q (w 0x222a2d1c0cf0436 0x1e6441e82470536 0x16cc2d887570b3e 0x14fc067821b01f2) (w 0x294045488b8142 0x1d5c2c486490eaa 0x29610d85f10be6 0x1e62468c37509f1))))) (q (q (q (q (w 0x203c1cc48d38bce 0x203e10d84870302 0x18562b886150869 0x8c246ac22b04fd) (w 0x14241e4872f0a02 0x235e2d985b10eae 0x3e20fac24f03e9 0x1404395424f91ae)) (q (w 0x16c43ab85090c6e 0x28402980ff0b66 0x1274237472b8256 0xe2c21a446f8996) (w 0xdcc03e847691af 0x13e428c852106ea 0xb0c16484d30ae6 0x138c12e813705b2))) (q (q (w 0x324050824e8593 0x11de139869e849f 0xacc35a8121049e 0x1b141df8417051e) (w 0x11f424286dc91b3 0x1bce37987b491b7 0x1b14299884508ed 0x236646c87fd11b6)) (q (w 0xd42467c0d3119d 0xffc204861509ce 0x237612e869e8c2b 0x18743628533108a) (w 0x19ac46786e50ffa 0x2364369861d0aae 0x105c29986470e3a 0x185246cc6c5077e)))) (q (q (q (w 0x227c2ab86710c6a 0x484127869f04e6 0xa9415886b50992 0x14cc323828f0566) (w 0x236436283bf082e 0x10d4452877a849f 0x18e43bdc3ff0812 0x11dc090886f0b72)) (q (w 0x18e63fe84a7042a 0xf1204cc49b0131 0x189c22583250a22 0x130437e871902ae) (w 0x1dec27c84a5093a 0x10241ff88a50a66 0xc9632384350702 0x1bf43118179112d))) (q (q (w 0x1d4451838b0e32 0x10d41a8832503ee 0x13ac32383ff0812 0xc9409086b4864b) (w 0x18fc2848635081a 0x19b433586710b9e 0x1b4c04c85570ce6 0x1b1446c824f0c72)) (q (w 0x14cc32383bf082e 0x222c12d86e4849f 0x1a7c20686b50256 0xe0608982cd04e6) (w 0xf1605080cd0c6d 0x139c345839709f1 0x15c430a8351025a 0xac432383ff0812))))))))) (q (q (q (q (q (q (q (q (w 0xa9426482b30d6a 0x215a30ac6710c6a 0xe4434586fd05f6 0xd4427384f9072e) (w 0x15c61ff84090ae2 0x168405083c502bd 0xf1629985570ce6 0x184430a84310ae1)) (q (w 0x1c7430e85570ce2 0x93c1c086d30a66 0xac415284c90c8e 0xf1410d88528ae3) (w 0x55c2d08433045e 0x155c38c86730c2a 0x7842b8889f08de 0xa3c15982b10d6a))) (q (q (w 0xe0436985330456 0x1a2a1e2c647049e 0x222c40482c7033e 0x44e08982cd0142) (w 0x1b7416c81f70c45 0x60430c82af056a 0xabe09b825d0dca 0xabc34f812b0225)) (q (w 0x19ac2fb85b90b9e 0x1c7430e85570ce6 0xb22157c6d30a66 0x4ac096869f00ea) (w 0xffc204832506a2 0x173c31f85090c6a 0x19cc336866b0ce2 0x13ac15780990aae)))) (q (q (q (w 0x191c1c086d30a66 0x93c1e2840d0d6a 0x7ec4518718825b 0x91c15a83c305b2) (w 0x1b9410d81810c32 0x44c34f813704ba 0x19ac2fb85b90eb6 0x1c7430e85570ce6)) (q (w 0x1bf2157c6d30a66 0x228c0ca8719108e 0xb2403e81f700ea 0x1a7c1a8813704ba) (w 0x173c08983ff0812 0x2642ab86730b72 0x4b42088433055e 0x1b4c1e2840d0d6a))) (q (q (w 0x1c9c299824f0702 0x1f0c27684eb0c8e 0x1ce039872680fb 0x4ac2d1407d80fa) (w 0x233c33540998142 0x167436e41138f46 0x1b4a089c0d30226 0x44e156811304ce)) (q (w 0x1a2c34f814505b1 0xca446b80fd00ea 0x10d41a888970dfa 0x91415a83ff0812) (w 0x18d41e3872f02f2 0x17dc2dc85090c02 0x1e8c339866b0ce2 0x4b636a82ad0a7e))))) (q (q (q (q (w 0x13d426b84e5037d 0x110424e88a30516 0x1b4c09687190996 0x34c089871d04ce) (w 0x103435a8121055a 0x105c36282e10daa 0x1f432383bf09da 0x155a089c0730b02)) (q (w 0x1b52090c4ff1062 0x33c3be412d84d2 0x19cc2dc812d0d3e 0x67c369868b0f46) (w 0x65636a82ad04ce 0x212c3b1812d0d3d 0x19ac2fb875b03f6 0x1b4c0c087a30ce6))) (q (q (w 0x1b540ca82b504ce 0x184c2dc877c832b 0x14434f832f019e 0x67c34582690716) (w 0x846108845c848b 0x1b4c12282c302d2 0xbec290852510f6 0x1c6436e84cb0cc6)) (q (w 0x1b5415688db032a 0x3f40368308832b 0x1a7c067877d0256 0x1e8c33985b904d2) (w 0x17b427a406d8da6 0x1c64265849d1146 0xab40ca871d00da 0x1b54133840d0d6a)))) (q (q (q (w 0x1f432384ed05c2 0x1c9c03981130b02 0x34c067868e80db 0x1a4c2c2869a80fb) (w 0x16841c287548227 0x21cc43386430b9e 0x86c29c847f02ae 0x26435a41958302)) (q (w 0x93e34f82458a8e 0x2004145c5e70ea9 0x86c35a82af8142 0xa2c07e42c9819e) (w 0x1a8402980a10256 0x33c10d82c90d7a 0x1c7439f869f0e32 0x93e20686d3049e))) (q (q (w 0x1a42145c25f0d8d 0x142439742c984be 0x21bc06485b1055e 0xabc12f86a4855f) (w 0xabc12f86b8855f 0x1b7a157c3bf082e 0xa2c16482af04be 0x12e42ad424f849e)) (q (w 0x93e206824e8517 0xabe25787ff0ab5 0x672127c277049e 0x13d423586410982) (w 0xb4c11784e50bd2 0x128c29c828f0562 0x4ac4438754833b 0x1c4c357822f8142)))))) (q (q (q (q (q (w 0x1df421d864e8593 0x67c271806908d6 0x130426982c30ac2 0x1aa424984a30ad2) (w 0xeb42b040698e7e 0x124c0ce80690ae6 0x14e40ab822f0d52 0xb2438c873f0946)) (q (w 0x1b4c34f80cf048a 0x1b92034c40d0436 0x93c034819d84be 0x191c36a82af04ee) (w 0xb3c428406980da 0x86c2fb85a10c32 0x543fb8622848b 0x138432c865f0c36))) (q (q (w 0x32c0da828306b2 0x914321864b103a 0x55c0c0821b0dea 0x1b942b4819508fe) (w 0x1c6200ac06d04ca 0x1bec38e8015055e 0x1a436984eb00da 0x1a411e827a802b)) (q (w 0x7e42c94245802a 0x55c14b80a10e56 0xbec1e680cd08fe 0x3363fe80530266) (w 0x207443382dd0ba1 0x18342e7863f034e 0x105420981ff0c26 0xbec02980cd0862)))) (q (q (q (w 0x15a437a869f0dfa 0x55c29c84eb0c8e 0x1b42a6828b08fe 0x1c64257855a819b) (w 0x153436980cd03f3 0x5403682450dca 0x224c07f401580d2 0x33614b80a100d3)) (q (w 0x54122c6fb0e39 0xcba00ac6d500da 0x17bc328424f8eb2 0xa0e10d82970142) (w 0x1bd434f80cf0ffa 0x14e413c82630dca 0x1b400a82750e32 0x140430142af8c8e))) (q (q (w 0x33c05082830ca2 0xa2a141c2fb0ffa 0x1bf2161c2eb10be 0xb0c37a869f0506) (w 0x1b9425d82af0996 0x9e4131864704ea 0x1b4122806d002a 0x13bc0f340158daa)) (q (w 0x22ca0f3c181032a 0xa0e2cc82470a22 0x5437488c700d9 0x2643fe42af885e) (w 0x1ff2164c5470c8e 0x33c10d8719045e 0x167c4448472859f 0x1dc412785b105ee))))) (q (q (q (q (w 0x86c2a380a10256 0x127c3fe8053019e 0x12641c482cf0882 0x1c74417873f0dfa) (w 0x1c8c03686470592 0x13bc2fd42c9802a 0xabc164819c859f 0x1ba403686f50da6)) (q (w 0x1bd2157c42f002a 0x1ba403682c984ea 0x5436a82af085e 0xabe138869e802b) (w 0x14c2ce8431049d 0xfca127c0cf05f6 0x3f41c185b505a2 0x7bc28a828285a3))) (q (q (w 0xe8c1a082f703df 0xb44020804d0d16 0x1bf425c826b0dea 0x6040678547049e) (w 0x1bf426582c2849f 0x11e423f84890e32 0x4ac0368647049e 0x91400a840d0d6a)) (q (w 0xabc369836f00da 0x1bd2127c06d002a 0x93c37482af84d6 0x9bc0368015085e) (w 0x1c4200ac06d002a 0x5600a806d880a 0x21e2127c37f09f1 0xa9615282b10992)))) (q (q (q (w 0x1e62161c1270f05 0x33c0f742d18142 0x7ba169c18103df 0x1ad20f7c18105f6) (w 0x99c36a42dd8142 0xc9604680ba8613 0x1dc2154c2a91079 0x55c06643298f1a)) (q (w 0x1ba4375436f8252 0xb4e2a182d28703 0x13e21c1c28b0dd1 0x1204377438589d2) (w 0x20821c4c6f10dce 0x151c0f743ad8a2a 0x179c3b841ef87c6 0xf1624481ee8787))) (q (q (w 0x36a0f3c48d03cd 0x218c3dd40db828e 0xfce252889a879b 0x6604281db0031) (w 0x19320edc8a509f5 0xbac19e4413819e 0x57435b4415896e 0x12dc3b744178f26)) (q (w 0x1c8c24a86fc8863 0xd741bb83508867 0x8543d084f507fe 0x121437e43778996) (w 0xbec3bf44358e3a 0xd0c01e83388877 0x11be3a7869e88d7 0x57a239c3e510ed))))))) (q (q (q (q (q (q (w 0x8fc23444818142 0x3f211fc75b0c3e 0x8a2234c0c9023e 0x1c42ab42298582) (w 0x123627187be80e3 0x1ddc0bfc17b02fd 0x131a24ac5050abe 0x20342ab44a386b2)) (q (w 0x1dca25bc533052e 0x31c0af44c78a36 0x13be299884489af 0x13e227fc30b079d) (w 0x108427f450186fa 0x1416026884089ff 0xd4228ac6330eed 0x14643e8455f86e6))) (q (q (w 0x166600180ec8ae3 0x1676392857b0e19 0x168e07580e50011 0x3e2168c29f05a1) (w 0x22aa006c0fd001a 0xbc23345b5853a 0xb60cc80fd005a 0xbe28f852b079d)) (q (w 0xaa20ccc49f08b5 0x1cec41042a98436 0x16cc2d887570a12 0x116e1f180a1116e) (w 0x54c43381c90341 0x19b431f86730b9e 0x14ae265860a8393 0x712243c4870aad)))) (q (q (q (w 0x14e43ab863f0f3a 0x22c42f4415d82ba 0x79a0e2c21b0bca 0x10843a445d18a8a) (w 0x17be05e80f68bdb 0xfa300c4b50ee5 0x107401f46038842 0x183640b87728c17)) (q (w 0x22309c0b30779 0xf4c01f80d90ece 0x29a01fc5270a36 0x2192053c0d1107a) (w 0x74c43240d18972 0x153413d87510d0e 0x15a4166855b0a3a 0xd44187837d01a2))) (q (q (w 0x18561fe8403050e 0x114e1b084530779 0x186e372821b0e59 0x187e212835d06a1) (w 0x2174233850d0f51 0x17242e386790eb6 0x1c7417d8181034a 0xa7c42187190e8e)) (q (w 0x14420287290a6e 0x1bf424c868b040e 0x1462a38723050e 0x81e1ca839d06a1) (w 0x187c38380dd0d85 0x99436a86e500a2 0x81c20386b504e2 0xe5600a872880a3))))) (q (q (q (q (w 0x1b521cec57b0e51 0x1436393846784de 0x1ca430fc57b0e45 0x18d600a88808c67) (w 0x18e613586378dea 0x12320d3c41b034d 0x17fc2ad441b862e 0x441d78169077a)) (q (w 0x5a63698707046e 0x13da246c0410681 0x17fe1a888a50722 0x191e1a183a30d15) (w 0xa2c38e81ef0df9 0x7be2ad84790df6 0x6e40e881d91031 0x8e431c81688c9b))) (q (q (w 0x143436a87ed0d3e 0x4a430b41698e4e 0x10f434442af855e 0xf8c0d346398302) (w 0x81439141a780a6 0x1c1c06781ef034e 0x53c1918453075e 0x130c31c41a788f2)) (q (w 0x101410287290a6a 0x1cfc25c871d0e46 0x1b940d386fd115e 0x11e412c82390ab2) (w 0x1bd415786d3029e 0xa1c24641a784d6 0x185438c85350222 0x1a1c39482db07fa)))) (q (q (q (w 0x14744178405077a 0x8e4372855b0da6 0x9ac37a814f04b2 0x20ba0f7c69f034e) (w 0x156c157c237078a 0x7bc37e82590dca 0x1b4c0b48711034e 0x1b543f6869f0a1a)) (q (w 0xf0c11a41698e4e 0x101c35a80a1053e 0xf8c20287290a6e 0x156c22983af0e0e) (w 0xabc10d8323029e 0x14dc3a241a78da6 0x10140c087290346 0x8c0ba849f0e3a))) (q (q (w 0x156c0d38479012e 0x8ac0a7821b055e 0x1db20d3c6d300a6 0x1ca43918299040a) (w 0x101423c84af0dea 0x5d42a6855b04be 0x8ac0a780970046 0x4a406641ef8da6)) (q (w 0xf8c20386b5019b 0x114c37a83af0e0e 0x15340f7855b04be 0xc8c02981a70dca) (w 0x5d20d3c6d3029e 0x185419c842905d6 0x1ca41fe828701a2 0x1a7c0d386fd080a)))))) (q (q (q (q (q (w 0x4fc03740d18456 0x60405586c503df 0x1b9438e821b0a8a 0x179412f873f0b3e) (w 0x34414f86f5045a 0xd4435a87290142 0x100c1fe8407080a 0x1b4c0a781a70dfa)) (q (w 0x79c39140d18d3e 0x8dc0eb828b115e 0x60412380cf0e0e 0x1b9438e821b0a8a) (w 0xc8c369825f0e7e 0x1c644578810834f 0x8cc04b80a3043a 0x86c3ab85890c92))) (q (q (w 0x69c37285f10be6 0x53c29b825f0e7e 0x69e191869f0da6 0x151404cc3df0131) (w 0x1b1405280aa83cf 0xebc0eb8371115e 0x6040f38707046e 0x1b9438e821b0a8a)) (q (w 0x97c39f86b506a2 0x1ca420683ff0812 0x1a7c36986f5034e 0x69e19180d10e22) (w 0x1b920f3c0d10705 0x153411b882f0132 0x1b4c35a81e70a76 0x26606887110d3e)))) (q (q (q (w 0x22020f3c1810f1d 0x69c04c821d881a 0x1bd204cc0d10e22 0x1ad20d3c72704be) (w 0x69c066821d843a 0xfa43698053029e 0x1c4434f80990dfa 0x1c8a066c72701a2)) (q (w 0x1ca42bd82338df6 0x1bf41e2871d002a 0x228211ac6d30d3e 0xdc62ad8453095e) (w 0x2ec192849f0bf9 0x114c206802302ea 0x1c8c2bd855b0e52 0x8d438383af06e2))) (q (q (w 0x1bf406686e5055e 0x1a7c369822b0132 0x26639380d10e22 0x1fba066c21b0651) (w 0x12bc32640d185d6 0xe542bf8710846b 0x193445284f48653 0x3f21b8c1d903a2)) (q (w 0xe0e06787750bce 0x22bc068c0d10d0d 0x71a1cac4450dfa 0x156a0e3c299052e) (w 0x15cc28c852308a6 0x14dc1ca87290646 0x53c1168775012e 0x7640ea81c702ea))))) (q (q (q (q (w 0x9dc37a822b02de 0x1c8c10288b4872b 0xe542f48589046a 0x53c3a3871d0302) (w 0x5d413b86f50da6 0x994372822b02de 0x60417d8282840b 0x18d438342358a8e)) (q (w 0x2cc01283bd075e 0x81613b86f5040a 0xe4c028428380da 0xff41a884250872) (w 0x197436281390806 0xa643ba85e50b3e 0x86c14187290a6e 0x9dc37a86d3029e))) (q (q (w 0x2192028c2050e22 0x167c30c871d0df6 0x1dd436285e50cea 0x14dc14c83af0bb6) (w 0x1443948707046e 0x1c4443e823d0506 0x26413b86f5040a 0x146393814f0da6)) (q (w 0x1c8a04cc72704f2 0x10f4396864d08f6 0xb6c175871902ee 0x156a102c22b029e) (w 0x4cc1644283835e 0x1ad409482c88267 0x4ce0998711080e 0x21943f880250409)))) (q (q (q (w 0xf8c38887290dfa 0x18d400a8549105e 0x1c1c10d82830826 0x98c0d681d70dca) (w 0x8b42f585b7035e 0x28413a86f5052e 0x4ce34f8133029e 0x18d4102c4070e21)) (q (w 0xb240d781d70e0e 0x1712099c1330d6a 0x91c00686450136 0x33c2a3838301f2) (w 0x39c00441af8436 0x8c1de40e781c6 0xb261d78283804a 0x26402881330e4d))) (q (q (w 0x31c411405182d2 0x3b204cc0a10e9a 0x39c04685530072 0xa1c1eb84ff0676) (w 0x100c1fe812506a2 0x6443694133875e 0x11e421a849b0882 0x161c41c41698dfa)) (q (w 0x100c1a841918a76 0xe56210841d0707 0x5a436981650011 0x15820b2c6fd0936) (w 0x13b40b4c7290fb6 0xf5a1e1c5550aee 0x4cc1fe83510ff2 0xf0c38841338806)))))))) (q (q (q (q (q (q (q (w 0x204c17580230266 0x86c41d43c380a2 0x16b414f86e5086a 0x2ec1928729076e) (w 0xe5420384050d6a 0x1bf434f83ed012e 0xc9435f43b78daa 0x1024206851906a2)) (q (w 0x13b4394866307fe 0x15541db87110aee 0xdda209c023075e 0x15dc27687290966) (w 0x5bc1db871100e6 0x8c2aa841303aa 0xede1e180510472 0xf9c25b825d0de9))) (q (q (w 0x64407083950e22 0x100c2af40e1875e 0x19da0c8c43907fa 0x51c37a8413880a) (w 0x1c441ca83d10322 0x1d5c33687b507ce 0x1ad407086e50e9a 0x1d3c05881650012)) (q (w 0x8c1db80a90ff2 0x1bf4028814f012e 0x104c02840e18786 0xedc3e986f4876f) (w 0xe541fe83d10abe 0xef401287f906c2 0x1c721dbc0e1075e 0x60417b87230f6e)))) (q (q (q (w 0x68c19687cb02f2 0x19cc33885cf0c22 0x1b4c36a849b0f16 0x9a402086e5104a) (w 0xf9c083825d04e6 0x13b41bb8728888b 0x1ed21bbc5550aee 0x1b9424d87b90bba)) (q (w 0x9a412e86d30daa 0x514345838b04e6 0x1fe416d814f088a 0xf9c1d783bd004a) (w 0xf0c07080730dfa 0xedc38880510aaa 0xfd41bd8832828b 0x153c1d785ad07aa))) (q (q (w 0xfdc20d88328717 0x153c1c580930a5a 0xebc21a843302ca 0xf3a049c451004a) (w 0x5962a7846d06fe 0xdfc38884f3103d 0x114c028839506ea 0x3841de84550786)) (q (w 0x1f740b743b7875e 0x15dc32683770e52 0x114c028855500e6 0xef422a80250786) (w 0x1b4a1fbc0e1075e 0x1fc0b1c16300a6 0x26408f852f0daa 0x101c20286b50e52))))) (q (q (q (q (w 0x13b220dc3ed029e 0xedc1e7851907ee 0x1c44228855502ca 0x168c37288250836) (w 0x2f401280e70d8a 0x1a7c1de84530126 0xf0c37e80e1028a 0x1c420b2c051075e)) (q (w 0x209420d83b78aee 0x24c05e85a30dca 0x1441e186fd08a6 0xef401280e70d8a) (w 0x51434f80e1075e 0xdcc27984ec87ef 0xffc419816506fa 0x106c38883f70e52))) (q (q (w 0x168c36286e5104a 0x1bf42aa80bd01ce 0x115401281450d3e 0xebc1de84530126) (w 0x59602883c301c2 0x15cc27e83730ae1 0xffc15688331146 0x19341bb872902de)) (q (w 0x1554039857709da 0x114c012838b08aa 0xef40b280510786 0x1b521bbc0e1075e) (w 0x1844168832d02c6 0x155c33986710b42 0x154c17b852f0dca 0x1da41e886b50e52)))) (q (q (q (w 0x1c441ca8407080a 0x5941c5883906ee 0x114c16d80250126 0xfb407083af077a) (w 0x51434f83c30dfa 0x14c0a0409380a2 0x44141817481c3 0x50636983af077e)) (q (w 0x50434f82830ff1 0x8c3cd4141875e 0x153c18b87a4828b 0x5961fe835082c7) (w 0x1c440b183778806 0x1bf20a0c3af0282 0xeec0af813307da 0x5240444133812e))) (q (q (w 0xa04020804d0d16 0xef414382db0222 0x1ad408f81330486 0x1b940e883fd080e) (w 0x168c0b9869f0d8a 0x15540a787f901ce 0x8438c8531075e 0x1c7436980bd1016)) (q (w 0xebc14181411072 0x5d4008869e809b 0x13438882c90ff2 0x1ca026c6d3077e) (w 0x5d4008869f04d2 0x24c36983bf0aaa 0xc62099c2c900a2 0x2bc1a880090842)))))) (q (q (q (q (q (w 0x5d41de840307fa 0x4420a0c3af028a 0x154c37e86e500a6 0x16b41e983130e3a) (w 0xfb4038414587a2 0xe540a241d180a6 0x53c23780af0012 0x1b4c38c8531075e)) (q (w 0x940ba822b05b6 0x13409987110282 0xd420a2c09300a2 0x90c1fe828387ae) (w 0x940a282c986c2 0x13409987110282 0x13604983af00a2 0x4ce01283af0591))) (q (q (w 0x1ed41f5847700e5 0x50637285550daa 0x9b434f83eb0aad 0xc2c1ea85530282) (w 0x22ec41c87190a62 0x25400441418cfe 0xf441e983130a3e 0xd4404ac3f507f2)) (q (w 0x113431f866d0282 0xb9c38e88bb087a 0x14c41d7814f0cfe 0x1c4401282db0e32) (w 0x941d782430266 0x50601282428267 0xffc0a2c5ab0e21 0x136c43542c987fa)))) (q (q (q (w 0x12f433483710356 0xfac38884050fe6 0x113431f866d0aae 0x53c38e88bb087a) (w 0x11c218cc7190a62 0xdd41bf83410352 0xd4418c81cd095a 0x50417382c9024a)) (q (w 0x168c3fc88250d3e 0x9416d83af0266 0x20e421e86548267 0xb2a0a0c5310e3a) (w 0x1b940c7825304b6 0x1ad40dc81bb0132 0x23c36a81770d3e 0x243a880a9015a))) (q (q (w 0x53c2a783d50636 0x1b140998025075e 0x50645d8140831f 0xb6c38c814f031e) (w 0xb9c20e8124831f 0xfb41f586fd0e22 0x6a4130869e8353 0xebc2a983d507a6)) (q (w 0xd420ddc051009a 0xb9c18983d70f66 0xfac00486fd0e22 0x1b5423780af07da) (w 0x24c0268133004a 0x10f430d425380a2 0x1c640a7871d0376 0x134099809705b6))))) (q (q (q (q (w 0x6ee12980510126 0x6a400480a90d3d 0x153c2d683d50636 0x22ec0dd41a9875e) (w 0x940c781a98352 0x144049804d0266 0x5060a08718831f 0xd6c40f84a70f41)) (q (w 0x1ef441382f50e22 0x4ca0ddc2db0282 0x13401280930352 0x6ec03941a980a2) (w 0x108c18d87110012 0x1ef42d683d506c6 0x63c0d481410a9e 0xb6c1d78555029e))) (q (q (w 0x144049804d004a 0x63e21e872c8283 0x170c055818908fa 0x17940e085d30b3e) (w 0x86c0bb82bb057a 0x53c115859b0e9a 0x6a611c86d48313 0x1b1400480290312)) (q (w 0x23437288250d3e 0x2f42d187f901ce 0x9409980970282 0x24c38c805105b6) (w 0xd42012c04d032e 0xce41c8839b07ea 0x122c45d8311039a 0x252099c479091e)))) (q (q (q (w 0x1fc03880bd012e 0xd4438883eb0262 0xe441d0839b104a 0x2561d783390f4e) (w 0x4c60dc875f09ed 0xcd4098858f02ed 0x1a2c00480950622 0x18c03080590d3e)) (q (w 0x14c41d78041003a 0x18e25e81330e32 0x1c441a883ff0b55 0x1fc4185839b012b) (w 0x12f4031833f0686 0x144049804d004a 0x1014276871080c7 0x155403181318fe6))) (q (q (w 0x1554098406380a2 0x13c15f80708263 0x52434f868b07da 0xdda0a0c11d028e) (w 0x1c440a081778f5e 0xebc2bc85770dea 0x18c37e81310a62 0x24c38c80250266)) (q (w 0x1d34184414180a2 0x25c0a7825b0dca 0x14c42ab86730b42 0x13401281330e32) (w 0xf9c03980510126 0x1ca420283bd0e22 0x1bf41d785550282 0x18e028802500c6))))))) (q (q (q (q (q (w 0x10242d186bf06a1 0xebc1ff83bd0046 0x4ce33b86f48127 0x14ec412825b0126) (w 0x144026802500c6 0x28414f822c804b 0x1ad420383b6809b 0x1684026861680c7)) (q (w 0x18ec37e878b0ce6 0x1b4c0b8816f003a 0x1b540a781d504b6 0x7401d80648127) (w 0x202c31d85510882 0x1bf423c861d033e 0x1e2c1cc86c5058e 0x1d5c2db866d10de))) (q (q (w 0x14fc0a7804d0bd6 0xf9407880150e52 0x1b5430b86d3047a 0x1fcc388809304b6) (w 0x54394853f0aee 0x14412a870707ca 0xecc2c7403b804a 0x1ca414f80628127)) (q (w 0xddc3884063802a 0x54394889b0aee 0x123c24588bb042a 0x18c3ba414188f2) (w 0x54394852f0b42 0x5c614f861680c7 0xa4272831d09f5 0x28c35a85c50546)))) (q (q (q (w 0x6260bc80a10136 0xcac2e283ab0c5d 0x62407d86450096 0x7a40d7811d05b2) (w 0x16dc41e8247056a 0x1dd42f285eb0b3e 0x10d4242844102e2 0x1ca4297853f0dfa)) (q (w 0x86c06783e5002a 0x6b431d418988f2 0x18942bb87110312 0x1ca40a7821500c6) (w 0x5043f98197002a 0xf1a031c6d5002a 0x191401a807f022a 0xa4c0db81870b8a))) (q (q (w 0x7a404d80a3053a 0x20f4123874d0eea 0x19ac2fb85a10a12 0x86c03183990ce6) (w 0x53c0cb82670daa 0x54394852f0a7e 0x1c1c06782cd07ca 0x14401d86e5004a)) (q (w 0x28c149817e80c7 0x1d343ba85b50136 0x14bc2fb85a1048e 0x7433741158436) (w 0x1c44175863b10c2 0x15dc37e87f31016 0x454339878b0732 0x53c36a880f0e3a))))) (q (q (q (w 0xf9400a87290a7e 0x59208ac6d3019e 0x78c2668141861a 0x1bf422082eb08ae) (w 0x187424d880b0e22 0x155c2bb87f308f2 0x54394852f0a7e 0x5040f141878da6)) (q (w 0x5439485770e22 0xc5402a833c8283 0x50626681408313 0x1bf422082eb08ae) (w 0x187424d880b092e 0x24a0cfc6d308f2 0x20b427041af85d6 0x68c09088050092))) (w 0x60418082230342 0x33c1f2853f05a6 0x93 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(6,10330573015638421454853),(8,8412530502476195242009),(10,2072663),(12,515044718533180521813973803150),(16,125355601207437),(18,1761445),(22,3992214526894900011516717763042365766096855047),(23,122060220711091),(25,589428544812893830389098058355097890750473),(29,106115154354201),(31,1031449124137525401),(36,3457018420201526301723899753748622353511948294),(38,11363757328497979400217),(40,1351800),(45,936859236700397701),(49,106114214830105),(51,7379454324941129851014),(52,217895582757038166813528195080),(53,72845455265533977341075596),(54,2072672),(55,1013423729102028959),(56,2454463750953809558968432324673544),(57,16644571233),(58,106114751266832),(60,68009715161141307633746065),(62,711652309847171095),(63,2454463750953809558968432324689928),(65,126034796825896133218549828),(67,1035950524204638342),(69,7261835529744121302002566739337220),(73,13154820243),(74,123159128408185),(76,299608087904474107049022824473),(79,626473529050466816413817823404),(82,93997782959210404992327709),(83,6287762397439232959580875475959812),(85,93696104699460626340372505),(90,115461875736729),(97,12618036865012607426579),(101,13208364209366676987945),(102,19275591006350033265347205977769975828),(104,70126147051756743531069572),(109,8892344063958034227353),(112,732891939128613175295111102489),(115,118208171532420),(119,963870386419851397),(122,31133566412661804285370376),(132,14020088509751603519548),(134,5756032705080064180249),(135,7708197100478817945883887129821220),(136,287233222680611878381157646344),(137,1080969473886527512),(138,54407860731827544079654937),(139,51509349549918677013035279974718914564),(141,127008962584740),(144,2454463749140420897131271312162838),(146,981902929958609095),(150,12953264180),(152,1966201),(153,16913006713),(154,869283245211238428),(160,596758736313792656162532827223),(162,16913268857),(173,6247269390541419492073832160739332),(174,126034501659974902866935813),(175,2454463750953809558968432324689940),(177,1040455223410835663),(178,15101182156),(180,1085493418707722364),(184,123703447232565),(187,132506252402848),(190,487303957653347351237809644871129435021316),(191,17531453724441157293981700),(193,108203325431501441642864647),(194,108210298305266000844955695),(195,1693445826988933207),(196,70126220870269782511984775),(197,49183545467196757096742478844696510468),(199,257522661737762750684671016980),(200,123709957922976),(202,3984960646211910934569),(204,9187519006130528878756),(206,16711688246),(207,92367097765975),(211,12281905216),(212,11074183220),(215,125907571744915),(218,13208332683068297371689),(226,93393320049403090404974596),(227,4362575925),(228,933441852307332245141569478694),(230,127008492937417),(231,132505782591689),(232,2454463750953809491419386186244116),(233,76171219038349435975893196),(235,16712007895),(237,72846340961482983658324144),(241,8892371098750475092164),(242,89464347858002508314361864),(243,93696104915636158239940630),(245,1648379043718479911),(247,1013423729102299295),(249,1085497268139057319),(250,71938096854073946101964942),(252,136905708413028),(253,13208413748962578186278),(254,34154294447124747430969348),(255,812120101089506725772310945817),(256,11363757363134139375652),(258,1286240),(259,123709689569425),(260,7121289985950398791696),(264,71335072983965762309210276),(270,6510092316),(273,1396163716931960851),(276,9224241334949502181530),(278,1387141674136010772),(279,2048763556934763688188181169250326),(281,16711999600),(282,2109625641027444606210823382442006),(283,16712130646),(287,68623788879107757350288349883804409911),(288,1396149973036613654),(289,1026936177184374916),(290,16712081510),(292,1121513960731312182),(295,8892393615649570152624),(321,8302016736099256836246),(322,125357748822163),(323,123709689569481),(324,1108009767241474203),(325,136905708413129),(326,819741999438700567),(330,14020088509751603191837),(336,106115557138606),(338,76473450484232698465886397),(340,287228385538451353318900047892),(343,9187590977951182954521),(344,139101174472878),(353,84628054328759732505067537),(355,106115690315806),(359,1032476148755788922574353014804),(360,93091900341310668878880793),(361,257522661258232982507327135769),(366,85765463941141),(368,12952453172),(375,8560320698774204096645),(385,812120101089506725772176728089),(387,30830929165428868883472390),(388,12953395252),(399,9187514498681872695496),(402,6641530511650326749316),(404,15033098305),(418,1139548160852983981),(419,609133602644441514852582883474),(420,108202698242201285109932073),(421,224306412503116),(427,2941239),(437,119860861976724),(439,250090486701993780275893706760),(443,1843406),(448,131956429291616),(449,15101280462),(450,72846488530926476014780590),(451,89464348038143194538647559),(452,8855473093258928529472),(454,15827450544176243048456),(458,15101321431),(460,13872496543862660726837),(462,16912359521),(470,103366958002694579468787734),(482,3800421132487614603289),(483,12617996333166656798742),(486,59487841446556514229839341388693282854),(488,122060220711062),(491,1013428127551529110),(504,16980328654),(505,1085494517682479280),(521,15100485697),(522,8449545644995675234440),(523,484608615828285880108155105958748060065797),(532,1044949476249747589),(536,1031448572972048548),(538,126457259958377),(541,6652887872659006132038855888805913),(543,222108194734179),(557,255041944922882352690147565590),(561,107598678076773038438522948),(562,8377402724799867251619418779992086),(563,16711491636),(564,84628054391811227068342280),(565,1044949476249731207),(567,9999646744),(568,1071984270166769830),(569,84629271876933286239608852),(570,1035953269896061033),(576,20106967047813607907163977044795269142),(579,113643491687329514750935081),(583,125357748330601),(586,51510120442417936577613654449975345156),(587,131952670613609),(592,50780714243507894331039753),(593,13429734148748914237484),(596,9187550532426693943479),(611,76171440408285519812329668),(612,132504104681649),(615,8892375604550803300525),(619,20106967047813607907172984244184227860),(631,36573843357952170841579545),(639,9076811512392852299977),(640,8892393607403165769904),(641,58337386136381010359820311),(642,84628054184645643940839441),(644,3383639),(650,13909376490421583519782),(651,16980230348),(661,1139543212379906212),(686,1032479776049824179261985669170),(688,2072782),(708,3481897),(709,216055242866692),(710,218254266122244),(712,33852284393686771224117264),(713,2109588490735310581555671108583432),(714,222652312633348),(715,224851335888900),(716,6715326495144419672197),(718,1135043460572577905),(719,3383607),(720,3547445),(721,118209782145156),(722,138554572800097),(723,79167588868105),(724,16107700321),(730,93091900318791571029205033),(731,3514649),(732,3547417),(733,7895918079571503816727),(734,2990405),(735,107599010140683813456879657),(736,12953264182),(741,11437274089914821238809),(742,905331838540906661),(743,3547433),(744,4169428086949006450729),(746,106115691372716),(747,222105241501740),(748,224854020571180),(751,8892375604549595537584),(752,905307647540011140),(753,74357424376962982666748038),(755,2531609),(758,1108009217821368518),(759,10330856742414945779720),(763,3547447),(764,1135043453593198689),(765,126034501659974902867107860),(767,596757225156468599929766781093),(768,623997044287571273169042481348),(769,9076811512392852299911),(772,2454463750953809558977229491585032),(773,9076811514592211124359),(774,76171182117838041390915780),(775,3481929),(776,3514697),(777,115461875507333),(779,1843228),(780,11437445230550093045801),(782,126455112474729),(783,16107151457),(784,8892393620598513279152),(785,89464348029142593159110694),(787,107598382910851808959569961),(788,126034354072493372836585513),(789,1085491220154228896),(792,7221300425026880611669835067326469),(793,16913399905),(794,6510272577),(795,12885696599),(797,1085493419378811016),(799,3416421),(800,3481957),(803,8892375589155626876944),(804,3481959),(809,9076883578784056991945),(811,8892362091551219982469),(816,4132570614954423861292),(817,1139548160853319868),(818,299617156656059775173943246868),(819,1040449725517054102),(820,8892344063958369771656),(827,16912425025),(828,3416445),(829,138553766912117),(831,1040449725517078678),(833,2250741493063529701382),(835,125908175888532),(842,1139543212245459092),(857,2924853),(863,1108003719927685270),(864,10268180534),(865,136904097587350),(870,74357830277398995616235721),(881,136353804632183),(884,16107962433),(889,299612924825390811113144623135),(893,16712081639),(898,122060220211335),(912,138554572218465),(920,11437373172956055117855),(921,6936791021115222950025),(922,115462211010693),(923,115462211281029),(924,93091568025196665124397081),(926,108203214782563847118823494),(927,16711999689),(928,2548021),(929,8707894651363880632489),(931,16711999717),(932,135254830145734),(933,1013428127148531847),(934,11363739315200122454036),(936,12147925126),(937,3088693),(938,11363649242107862130708),(939,3416373),(941,3383655),(942,107900983300638041969311782),(943,131407076188334),(944,8892402627796627202245),(946,8892393620597171101872),(948,135254830145686),(949,16712007911),(951,1044961022799585444),(952,693273021577906737622934560788),(954,11363716799950899028004),(956,9335137996365948010660),(958,84628386437713650757320721),(960,11400484171913575432200),(962,89464237222577360865640473),(963,11363757332347545362452),(964,864776896871931929),(965,113643491687314119574593577),(967,11437512780696078565398),(968,1044961022799282309),(970,89464237222577360865640456),(971,93696104744499372399837215),(972,11363739317949035880468),(973,14430011540),(975,287228385649131817761157406740),(977,13872496534515737878569),(979,118210789040275),(981,1085491220154278048),(982,1013428127618302111),(983,1085491219684516000),(984,8892402626148500578480),(986,13872496536165005320245),(990,127008023060630),(992,103366958029716727928602697),(993,16643973207),(994,16912425073),(995,51511398377854841122684939789886758933),(996,999917328669024391),(998,125907571515539),(999,1787959290313760772),(1001,1013431975909269657),(1002,136905372655817),(1003,1044961021591625926),(1004,89464347885020807342358533),(1005,1085493418707771593),(1007,113944505517487427246546969),(1008,64987400661665223802036359),(1009,1026932878649893029),(1010,11437661434118532382758),(1011,7674777890300112208007),(1012,1108007568822427798),(1013,93696104843578564000686087),(1014,16711360564),(1015,70126147096801536703266948),(1016,8892375602350102446216),(1017,16913399929),(1018,72241878047169870420320452),(1020,118207768879236),(1021,2804229396311583113222),(1022,2072604),(1025,14429618245),(1027,93696104699460627078701094),(1029,125355600846953),(1033,125908511432852),(1034,84628054130599149541924872),(1037,11400619292548458135574),(1038,13134545706772720951337),(1040,103366958002694580072947734),(1042,12214804599),(1044,1085497268139065425),(1045,1044945627757215877),(1047,16712130662),(1050,945868635180155013),(1051,711654505246302225),(1052,15436030071),(1055,89464348029142593159110664),(1060,103367511432038939214929939),(1062,31131795439656287464644612),(1063,89464347903039054343864345),(1064,11363649245956354228265),(1065,12952453144),(1066,8892402629996791070865),(1068,4295409688),(1069,11363433064927097757716),(1072,1085497268072390852),(1074,16107151425),(1075,107598678076772488547999780),(1076,107598678058758090038738980),(1077,8892393616748611764393),(1078,107599010140684363212816420),(1080,4888630234908097343743416488960169),(1082,8892199942722309013664),(1086,16711360566),(1087,1085493418036633764),(1088,16912228417),(1089,70126184003803232857030790),(1090,1112516666678870180),(1094,126456051982423),(1095,1013423729102020761),(1096,9187527987482803634230),(1098,136905708314825),(1100,11400484168065083408392),(1102,9335137994714801250492),(1105,9335137994714264338609),(1106,1085498917339742412),(1107,1139543212782207150),(1108,16711688216),(1110,8892375592454497632431),(1116,76473819441644816452649161),(1117,126459139006569),(1118,16510681208),(1119,139104864895072),(1120,812122821172600858687819816985),(1121,11363649245956488470569),(1122,11363649242107862032389),(1123,16710631448),(1124,16710533144),(1125,16711360552),(1126,16710434840),(1128,8892402629996657107120),(1129,10367615137968720093204),(1130,1116992774421545013),(1134,12953509912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21820c4c3a30311 0xa4024871d0282 0x5b417581af0012 0x5062758707029e) (w 0x1a2c3be81e30e21 0x62618a84a50312 0xf241e5836d060d 0x144426283ef035f)) (q (w 0xb9c226844f0bfe 0xa40b9818905b6 0xc8c369814f0006 0xa625284610e32) (w 0x13141f787eb035d 0x113c2ff85130a22 0xb6c2e682e7089a 0x12942308323029e))) (q (q (w 0x59c04980088313 0x1df43f8871082cf 0x59c0b9801d0c8e 0x14fc25280290312) (w 0x33c00a87290a5e 0x67c0a087190c7e 0x173c336866b0a12 0x61c33985f70b72)) (q (w 0x1b4c383811507ca 0x1c740c180488053 0x53c0a087190052 0x19cc2e785f70da6) (w 0x4540c3866b0eb6 0x13ac383819f07ca 0x12610286b48053 0x1b4c08ac2c30efa)))) (q (q (q (w 0xec41de41418dfa 0x2241bc839f06a2 0xec412140818102 0x2141cb839f06a2) (w 0x8400e8067006e 0x2041cf87e2806f 0x50434580370112 0xc0a010c0f10042)) (q (w 0x127416d84551052 0x1c1c00a8144806f 0xff41d281da80cf 0x133424e868b00ce) (w 0x8401b811510c2 0x1fc0fb8097023a 0x14c42787710e3a 0x53c01486fd078a))) (q (q (w 0x54394852f0a7e 0x173c2dc86d3019e 0x61c33886110ce6 0x1fcc383819f07ca) (w 0x5401d86e500c6 0x8602880250e0e 0x125c37e82eb10c1 0xa60cb861d0936)) (q (w 0x202a01bc49b109d 0x4ca014c6d30052 0x9438380150042 0x8b4237402180a2) (w 0xee010814f012e 0x1f3432b85e10c75 0x1c1c00a867680c7 0x1bd2040c051004a))))) (q (q (q (q (w 0x8434f808104e6 0x1440128066810b 0x20409686f480cf 0x1bf2044c0210d3e) (w 0x1c8c1f0811580c6 0x14bc29f85750aae 0x1dd20a0c0150e52 0x50433985a102e2)) (q (w 0x764014825d0dca 0x14bc0a7817502de 0x59e11580150e52 0x3bc21287ab0fe5) (w 0x741bb810704ba 0x51c383801502ce 0xec3a9814081df 0x1ad40ec829f0052))) (q (q (w 0x8c058817502de 0x19c044822b01de 0x1a7c04086f5010a 0x1c1c00a87290042) (w 0x1702010c051004a 0x9633985a10f32 0x1c8c0a0849b0229 0x5439486d30aea)) (q (w 0xee3f383508053 0x15c1d083fd0776 0x202c2ab83e10dfa 0x15d439180290806) (w 0x2435a829f004a 0x25c23780a90162 0x1ca4297853f01e2 0x2941234025802a)))) (q (q (q (w 0x19e10d818100a3 0x86c0c080d300a1 0x74c252871d10b2 0xd44447837f0d8a) (w 0x1bf41d0862b07fa 0x202c2ab840307c2 0x15d401487230e32 0x14bc29f86d301e2)) (q (w 0x51c16680150e52 0x1c6403187f28053 0x1b4c360821b10a2 0x66c3f2810680a3) (w 0x12743f740638082 0xbec1de871d0fe6 0x54198832f05b6 0x206369849b07c2))) (q (q (w 0x792042c35305c9 0xa5424a811702fe 0x55414f83550ad6 0xd2c1d4855c8113) (w 0xbec17c843f0112 0x18c0408085065a 0x1c642ca85970c0a 0x21443f58155013a)) (q (w 0x86c3ba87990b6a 0xa7c115852f0a7e 0xf8433c80150e52 0x184430b86d30936) (w 0x19c42fb85cf0b42 0x126c3da86730cda 0x942e086d307c2 0x16840284025828e)))))) (q (q (q (q (q (w 0x1ad414f80290ce6 0x1ca401286fd080e 0x4cc09682cd002a 0x5dc3f94025802a) (w 0x104c37a8405028e 0x63a012c0250e0e 0x10743f4402982ae 0x206220819880a3)) (q (w 0x22f2044c2ed0c25 0xfd401f869f07d6 0x146c43f87db06a2 0xfe01084b10ede) (w 0xfc38383dd1179 0x84258876f0a36 0x20740c0875c807f 0x231a077c47f087a))) (q (q (w 0xf741ef87270c6a 0xb343ea827c820f 0x8f411581070e0e 0x1fe4081882a822b) (w 0xebc18884a50cfe 0x18f43ad80328207 0xb6c40e81110c86 0x231c393880b0f36)) (q (w 0x55c0cb8539022a 0x40c38e843d01e2 0xfc38c81070e0e 0x7142c487d88067) (w 0x25c3aa80290bd2 0x1c740c0803308fe 0x55c08387070206 0xa610d803f0e32)))) (q (q (q (w 0x8f401487d504fd 0x65c11581070e0e 0xfac3ea87268053 0x1ca019c1070e0e) (w 0xcc34f825d04ca 0x1ca014c0290dca 0xa4369827304f2 0x40e0eb87268067)) (q (w 0x12f4019869f07d6 0x41c38380290da6 0x1c9c1f5869e8053 0x1ca019c26f04da) (w 0x4434f826904e2 0xa436a80330da6 0x712014c03f020e 0x86c42880ef05be))) (q (q (w 0x12bc0eb40338a8a 0x1c7418d8008807f 0x1c6412180330152 0x1fe41ea82f7007e) (w 0x1b4c13286e50dfa 0x9c436a81c704f2 0x7141224033875e 0xef4179871910a2)) (q (w 0x71c019800b0166 0x1b9436986d50436 0x8dc132827904e2 0x1c9c34f83af118e) (w 0xf6c1f383e90e0e 0x1cc2005c0290dfa 0x13543b240298572 0x3be1f1843a8067))))) (q (q (q (q (w 0x41e1a6834f081d 0x180208ac4b50fad 0x50628d840305d6 0x109c0b3c12507a9) (w 0x3a41d784090ed2 0x5c600180ba81d3 0xcb20b9c3250485 0x25c401417585fe)) (q (w 0x14b41fd85668307 0xe6c2ef41878512 0x83c15888a28313 0x12c023858c831f) (w 0x6662a58748808f 0x66e1a7841d063d 0x83409d80770031 0x17602e85e08033))) (q (q (w 0x105203bc31b0ccd 0x215209dc059061e 0x80c07a419f842e 0x1e003817081eb) (w 0x2120b8c7c30e0d 0x72c22384a30b7a 0x3c1714017802e 0x2fc062858c801f)) (q (w 0x2be057823a810b 0x2205fc7910011 0x1c3a05fc0bf02da 0x316390870b0aea) (w 0x1a0b6c59d0e3d 0x6be1d883bd0802 0x6de05480b30011 0x1cf20ddc0a11029)))) (q (q (q (w 0x70629e81fb03d6 0x9040068035014d 0x17dc06787df08e6 0x5c2006c6730b72) (w 0x4f403c40358aaa 0x29e2a3884880f3 0x6220b8c3b50c15 0x151c3f541898962)) (q (w 0x71e29e8486838b 0x22a077c48901dd 0x146404f408b8436 0x72e29088b8813f) (w 0x3820e4c47f0391 0x151409040e18912 0x75629c86308243 0x8fa0edc5330901))) (q (q (w 0x122411a41e58a8a 0x7ae29c841683d3 0x18aa016c47d0059 0x1d840e941fb828e) (w 0x1b4c40e87188407 0x201c0d042058e3a 0x14dc14f87388343 0x85e1ae87ac841b)) (q (w 0x13a2012c0250d3d 0x21ac1bf84db0372 0x19a408a81b103a6 0x12ec20183a10df6) (w 0x8d61c685ea822b 0xe0a11bc493107d 0x8e621c841f084a 0x1d5c3aa80a30115))))))) (q (q (q (q (q (q (w 0x17cc32485890be2 0x8fe13586d48117 0x332122c08b048d 0xff414340cd87c6) (w 0x9861bf835084a7 0x14cc3ba86830e99 0x77c1b384da84cf 0x9b61be81d284d3)) (q (w 0x1dba13ec01b0f35 0x9fe29387ef003a 0x1fa0ffc49b03fd 0x682091c04f0246) (w 0x5ee0bd85f70b9e 0x1ed20d0c2a10da9 0xe8443842898a2a 0xa5615686d48527))) (q (q (w 0xa760b8860306a1 0xa86220849d099d 0x1ca203bc0770011 0x60412242a3880a) (w 0x91c0458718848b 0x86c06781810ede 0x1c1c38e86d30042 0xa2c28d853b0dca)) (q (w 0x97c13a84b90e7e 0x12e40eb823f0e46 0x179c0dd408b8e46 0x22c37e42ad841a) (w 0x1514122408b9152 0xc3c19c42458436 0x3a62a980e8857f 0x17ea164c2550da9)))) (q (q (q (w 0x1ad436987190142 0xc2c2f642cb8d3e 0xb8e2a9837705bf 0x78a109c2130065) (w 0xb2c33641e3861a 0x1a7c33d83e50aae 0x9c05c86d50e0e 0x130413484db03b2)) (q (w 0x13e43d88479066e 0x7ec21c82d709f6 0xc1d0808706fa 0x96c2028407006a) (w 0x78e176816503c6 0x11a407e88370d01 0x19cc2dc86c50192 0x216402083e50aae))) (q (q (w 0x1c1c01a823d059a 0x12c40f784050cf6 0x10a402d833b08f2 0x101c176816503c6) (w 0xfd421c405b8742 0xb8c201805a83c7 0x11a4362405b8e46 0x19cc2dc86b507ca)) (q (w 0x19ec29f83e50aae 0xcec23c84b10082 0x101c1d084050672 0x18fc10282c883df) (w 0x12f425285570cda 0xbac101867b08f2 0xdfc1bd81ef05b6 0xe84202843900de))))) (q (q (q (q (w 0x1c2037c3e50a7e 0x19cc2dc80f90942 0x7be29f83e50aae 0x1a0406485050d45) (w 0x95436a80a1026a 0x155c33985b903de 0xf9429f8479097a 0x138c23a40c9823a)) (q (w 0x7bc06881fb83a6 0x101412a86d50142 0xc3c03242058742 0x7ec175863b0672) (w 0x1ad4102809703de 0x47407883a1080a 0x4fc0a4852f0192 0xd4412d842f080e))) (q (q (w 0xd44202806f0e52 0x9406d869e80df 0x1c8c38383fd00de 0x144092402580b6) (w 0x1462a980e50f4e 0x154c07581710505 0x1bc028800880df 0xe12012c05b004a)) (q (w 0x175416284c909aa 0x9202dc34d0582 0x16a012c6fd0806 0xce1cd8033094a) (w 0x5412681670e0d 0x146416084c90066 0x134c2b985630a46 0x5438340338baa)))) (q (q (q (w 0x1c8c01986fc80b7 0x22019c2c50562 0x132427c406f8036 0x14b41bf85650ada) (w 0x1afc185824b079e 0x154c1d785610722 0x1c8c37e889d0886 0x36e00a86fe8193)) (q (w 0x42a064c0c900b5 0x1ef420680e90122 0x246114805b07f2 0x2460488345037d) (w 0x24404f82130395 0x1c8c37e80c9094a 0x139c0fa86be8123 0x154c1d7856100f6))) (q (q (w 0x1c8c107803300b6 0x3a4206814c80f7 0x974012807b00b6 0xcc04881bd10ea) (w 0x1fea019c7230dfa 0x112c3578359070e 0x8b4289821f0142 0x173c0ab88510c52)) (q (w 0x19b431f86730b42 0xb40f5815a80f7 0x1a8c21e812b0142 0x18fc3ad807b0d9e) (w 0x19b433585b90b42 0x14cc1f585570ce6 0xd441c882a4805b 0x190443384c107fe)))))) (q (q (q (q (q (w 0x28411685e90812 0x1b2c38486ab02ae 0x20e423a8719005a 0x784159828f0a66) (w 0xc4402d402d8562 0x1294272819308e2 0x9446e82b1005a 0xb2439180330dfa)) (q (w 0x6244568516805b 0x83c37e802d0962 0x96c39180330562 0xce255876a805b) (w 0x3fc2c982cf0b65 0x2462be86f480f7 0x27e15186e504be 0x1ca412f88650de1))) (q (q (w 0x27e372809f080a 0x982064c5a300ed 0x734254883507ea 0x1692072c3af0622) (w 0x14c1b786b1081a 0x1c5407286f907d2 0xdbc35840e58de2 0x90c1f48053015a)) (q (w 0x168c064867f0df2 0x1bc438a83af01ca 0x39600a85a48193 0x97c34d80c90e06) (w 0x1b4412c86d504ca 0x1b9401987470e16 0x39412440c9813e 0x1b9412f80c90b0a)))) (q (q (q (w 0x97c132811281cb 0x14c03d40e98dca 0x1b9c0ab80a107d2 0x1e2436486ed0d4e) (w 0x75c39f84790b0a 0x3240198747081a 0x1b9412c86d504be 0x97c2d280e901ca)) (q (w 0x1e043aa40338dca 0x32600886d480f7 0x27c019825f0701 0x1b52019c6fb0dca) (w 0x77426d409f84b2 0x2be11380ae81cb 0x3a600a88650e51 0x714427820103f9))) (q (q (w 0x28c2fb85cf0b42 0x189c06686430136 0x14dc261821b02ae 0x9ac46387290daa) (w 0xcc3a38719002a 0x1cfc37e8499059a 0x10141f487108137 0x21b427887291182)) (q (w 0x183c3208237089e 0x86c3aa85e90b12 0x1b54029853902ae 0x9ac46386d30e32) (w 0x1dac13a874708f2 0xb3439f86fd0066 0xdaa051c6fb0e46 0x1dc2075c3fd02c6))))) (q (q (q (q (w 0xb6c051410b87c6 0x1ca420286e88147 0x53637a811390ca 0x532051c6fb0146) (w 0xe74388414d8df6 0x1ad4075815b881a 0x1b5404d80a10e0e 0x534166826b118e)) (q (w 0x1c8c3b584ab0da6 0xee41dd80a30df6 0x101c0ad409b85b6 0x130c14f810e8147) (w 0x2f411740eb8a72 0xd4438886bf07d2 0x1ca41ff84050812 0x190433e83af01d6))) (q (q (w 0x3342f485a10e0e 0x14e40ab80a10eaa 0x9ac46386d50436 0xcc2a480a30d6a) (w 0x9d43698493059a 0x20438c873f0dfa 0x28e11980210136 0x1bec05180e90de9)) (q (w 0x24201829c819b 0x4404980b90e22 0xebc11e80f104f6 0x1da008c6d30e0e) (w 0x1a7c05480b30ff2 0x1e6c0eb84ab0022 0x28c0668707075e 0x26c04080330a92)))) (q (q (q (w 0xbf41e340118042 0x15f4394403381aa 0x20605e86be80ef 0xe9a04dc0cf0b75) (w 0xce419f835d00aa 0x28e05b86d480ab 0x2a62fa85b701f5 0x91a059c05300f5)) (q (w 0x1d5c2cf875501e6 0x86c3ca85c90b8e 0x22c37340b780a6 0x3e42f387868173) (w 0x28444c820c819b 0x3a608f80cc81ab 0x1b92075c57d0df1 0x219437a40f384c6))) (q (q (w 0x10143948275021f 0x6e426d8620823f 0x6c43f8414d83e2 0x56e1d084fb0406) (w 0x18ec0ad814d09d1 0x21c1bd840300b2 0x4420281d7022a 0x45637e811f0976)) (q (w 0xd0a0a6c2790d3d 0x56e37e84bf04a6 0xff4202826d06a1 0x47c25f83a10cd2) (w 0x1bf40ad82e705d6 0x33c3618706823f 0x1e1c151415b817a 0x56c07b85b30eae)))))))) (q (q (q (q (q (q (q (w 0x101c35a82970142 0x1a2c097826f0daa 0x45408f804100c2 0x1bf413a86f5029a) (w 0x4a408640f381e6 0x220c00180d0821b 0x12d4008805d04e2 0x1b5208ac7cd05d6)) (q (w 0x6440cc411f8556 0x4be2a582de8253 0x48a0a6c54109ad 0x1f82091c541018e) (w 0x34c0f4415b8616 0x59e11d86d481a7 0x1b5205dc22b0175 0x89436a41718e66))) (q (q (w 0x64615386d48313 0x5ba0c9c22b04f5 0x2d436a416f8456 0x6c63e386d4816b) (w 0x1b520dcc2850da9 0x8ac3f741bd8e6e 0x7163a886d4837f 0x1b520e6c2ef0da9)) (q (w 0x24c36a41dd8422 0x5ce11581728127 0x6ba05fc0bf0da9 0x8ac00341af8456) (w 0x786115827e800f 0x1b520f5c2570da9 0x8ac06840af815e 0x7be15086d481a3)))) (q (q (q (w 0x35c15d82bd0bad 0x600085950b5e 0x91a06bc04f0375 0x1acc02640a98152) (w 0x6240c881668377 0x2fc29386868323 0xce41a1803d038a 0x640d0403d8126)) (q (w 0x2fe3f987268033 0x1ad4020823505a1 0x10e408e86d30cd2 0x1ca434f82dd048a) (w 0x71639386e50e32 0x10e20f8c21510d5 0x5c407281f10296 0x714017866900c2))) (q (q (w 0xe3c21080bd01c6 0x204c2038125025e 0xd441eb80d9011a 0x1014201805107fa) (w 0xb5401080ae805f 0x71401782810872 0xe3c21080bd01b2 0x101c0288125025e)) (q (w 0xd441eb808d1026 0xbe202840307fa 0x1c72028c2d50871 0xff41a88163005e) (w 0x4bc05f83af0806 0x100c1fe840506a2 0xcec382806e805f 0x4bc05f406f8776))))) (q (q (q (q (w 0x100c1fe840506a2 0xebc0b1871c811b 0x59c0288280815f 0x1c6401086d3048a) (w 0x19a434f83a10dca 0xbc076803900de 0x2343ed87d50742 0xc2c21083d7017a)) (q (w 0xebc27f85530a3e 0x1cd40044039815e 0x14618583af00de 0xe8401780390e96) (w 0x14201cc421011a 0xbc21080390f92 0xbe1bb808d0742 0xba426684b108ad))) (q (q (w 0x8c0ec816e8073 0x14744428457077a 0x1462ad80238a36 0x1be25881cf0685) (w 0x9a046c0b10d0d 0x9e0b5845d03be 0x1364057c02108b9 0xebc02d8527004e)) (q (w 0xcec18781b70012 0x1741a184b1069a 0x41a013c2eb0f9a 0xd94057405d802a) (w 0xec4013835105d6 0xd7420740278a4e 0xec40138287015f 0x73c1af84d8817f)))) (q (q (q (w 0xbac218874302c2 0x36601383b10a4e 0x2c408a81cf02d9 0xec40138287017e) (w 0x312058c0d9075e 0xd741a88391050e 0x9e05880270762 0x9e01383af00b5)) (q (w 0xff420182870075 0x1f34004805705d6 0x2ba01dc0270112 0xf4419d856107ea) (w 0x15c06f831302b6 0x1c1c00a80c4815f 0x1f34004803b015e 0xbac013808d0112))) (q (q (w 0x131c44a87268163 0xbac19983730ac2 0x17e205fc35d0162 0x31638f870d0ac2) (w 0x2fc19f84b500ba 0x2bc058870700ae 0x2243e680090076 0x1761758027011a)) (q (w 0xcec25a830f0189 0xec058805d0686 0xbac3e6800900ae 0xd0a01dc0270112) (w 0x9e402840578bc2 0xec2588027016a 0x252028c72705d6 0x15c1c883a106ba)))))) (q (q (q (q (q (w 0xec3e680890962 0x9e175802700a2 0xee25881ad0edd 0x146c0a2828b0e4d) (w 0x1a1c00d80650076 0xe441a883b107fe 0xce41ae83a10746 0x12c401382eb067e)) (q (w 0xc84010811a8077 0xec1df8015020e 0x15dc0b44051885e 0x36a028c0510e0e) (w 0x1443884057880a 0x6ac1be84fa80bb 0x740ec816f06a2 0xbac28d888508ae))) (q (q (w 0x100c1fe83a10962 0x6c032401d8c76 0x10e40f081490d0e 0x9c17580870526) (w 0x19631d83a10962 0x4ca043c4410d99 0x15c00e808700ca 0x1741fe840300a2)) (q (w 0x784343401d8076 0x6e175805f0036 0x7402bc02f0e21 0x12c4081401d80a2) (w 0x743934051803a 0x3cc011828a803b 0x8e25882eb0646 0x8c08384cb09e5)))) (q (q (q (w 0x220c190833506fa 0xec028801d0022 0x103a00ec4b105d6 0x149c02c80390c76) (w 0x6bc343869501a2 0xbac00e8003000e 0x4ea001c4b1004e 0xd440df80090722)) (q (w 0x1e25882eb0766 0x761a88391057d 0x1c34380ad0011 0xc2058401003a) (w 0x1ba003c2eb0962 0xc20080070036 0x22001c4b105d6 0x1e17580030126))) (q (q (w 0x6e00e839b08d5 0x760e685270379 0x74175801b000d 0x1c9a003c4b10006) (w 0x1c1ff83fd028a 0xa3404d86da8037 0x146c2ad801a803b 0x6a43b7401b8962)) (q (w 0x1c1d886870036 0xd42001c4b10006 0x33c06640078762 0x8e008819a8037) (w 0x1b4a002c0050b31 0x141c041403984e6 0x14615d87308077 0x48202cc3570691))))) (q (q (q (q (w 0x130c0ca405d8302 0x196288834880bf 0x151437180110e01 0x12f4369406f847a) (w 0x21e13a86d28107 0x1e3a037c54700dd 0xc0a040898a82 0x2561f681fe811b)) (q (w 0x6204dc5410511 0x11f40e04019823e 0x2be1f68122815b 0x32058c155022d) (w 0x12ec369400d87ca 0x2fe10a86d2816b 0x1b4a062c4bf0da5 0x129c36940cd8966))) (q (q (w 0x36613186d281a3 0x1b4a06dc25b0da5 0x82c36940df8612 0x18603086d281c7) (w 0x1b4a072c18d0da5 0x6cc36940ed88ce 0x40e0cb88d481e7 0x164208ac1970325)) (q (w 0x2bc2e580ab0442 0xfb42ab86730bee 0x1bb401386e68157 0x19cc2d08774804f) (w 0x46e05a81d6822f 0x462090c3050159 0x9dc3774119883e 0x1e1a091c0110d32)))) (q (q (q (w 0xbc422f41258532 0x10340a2412f899a 0x2134018818a8277 0x1d540ea80fb043e) (w 0x18fc2d085b902ae 0x173c3c280530cda 0x3140eb40318ce6 0x11602281a4818b)) (q (w 0xd220a0c05b0e51 0x167c3ad82470782 0x230c2f281810a86 0x52e23f843d0436) (w 0x15820adc0cf0489 0xdfc46841618f92 0x132c0c781610856 0x16602c861882c3))) (q (q (w 0x9f20b1c3af0bc5 0x30c023401f803e 0x30e1b98500808f 0x16420b4c24f07b1) (w 0x5fc31181a30086 0xa6c1488267013a 0x230c0ab875502f6 0x86c2d088c50b9e)) (q (w 0x14cc08b87b48087 0x1e8c0218672822f 0x14640b140438922 0xb5409b866302c2) (w 0x5d209bc00307fe 0x18c3cd800105b6 0x25c04e801302a2 0xb641478799022e))))))) (q (q (q (q (q (q (w 0xad40f380bd026e 0x26c2fb85a10c22 0x71c0c086730ce2 0xc38e84350dfa) (w 0x10c38c818f0a56 0x3c4010840d0d6a 0x1b9410d88250a66 0x5400586f5025a)) (q (w 0x1bd40a2805b0072 0x97438885810b06 0x638885830dea 0x20e403d852b0e31) (w 0x126c29981d10a16 0x2843fe401380a6 0x1ee09587fc80c7 0x1b9441280430e31))) (q (q (w 0x4c37e802d0006 0x160409d86b50142 0x1a7c03d80210016 0x160c37a81450002) (w 0x14940ee40138e22 0x32433184cb0a42 0x160c37a8013052a 0x434f8145002a)) (q (w 0x1b92009c7110042 0x3cc06d84790f6a 0x94404486e4805b 0x167c338802d02f2) (w 0x2f407c85b10b6e 0x23c05d801f0d7e 0x1a7c35a80a1075e 0xec0ed401f8a3e)))) (q (q (q (w 0xbb407c848f0b66 0x1afc3cd80bd05b6 0xb60508533075e 0xb201dc0db1049) (w 0x532016c6b50016 0x194c37286c51176 0x1afc12185a301ce 0x147c294801f005a)) (q (w 0x14cc05f83af0016 0xd4434f86b50142 0x123c1f988ba803f 0x35c3038120805b) (w 0x1f3c104858b0cb6 0x1c74372814d0182 0x284299854f0aa6 0x13ec1ba83d8811f))) (q (q (w 0x110c06888a5062e 0x5743ad808f0a5a 0x19cc336866b0b72 0x76c2ab802b017a) (w 0x7c01d802d00e2 0x13441ff835106d2 0x15cc38c84c109a6 0x5400585810cc6)) (q (w 0x14cc05f807b075e 0x1a7c20686b50142 0x8400980df0002 0x160c37a814500b6) (w 0x36c37240158e22 0x7e05086650436 0x7cc07284cb1175 0x234c07f402b88f2))))) (q (q (q (q (w 0x3cc06d80410dca 0xec00f84790056 0x28400a828f0562 0x1ec005840d0d6a) (w 0x8400980df017e 0x1a7c2c186f5028a 0x72a00ac7110002 0x1de424788bb0812)) (q (w 0x11b200fc52108f2 0x10241a888a5062e 0x5e41cb83cc8057 0x10402780f30d16) (w 0x2fc37e806300e2 0x14cc2ab866b0eb6 0x22b445384fc805b 0x10241a8802d0722))) (q (q (w 0x1c64015871d1072 0x2fc03d800b0ef2 0x434f801301be 0x15942b185210a32) (w 0x16c0108015003e 0x1c440a285830dea 0xb606181688057 0xc9c042865b0159)) (q (w 0x134c2b784630412 0xda41cb802d0982 0x1a2c05e804b0a32 0x18fc3ad83f1009e) (w 0x1c40af866d0cd6 0x20e437e80630aae 0x34404187190e3a 0x158c00f802b019a)))) (q (q (q (w 0x2fc06f8533002a 0x841d7807b0026 0x1bd402d800b0b02 0x434f81450b06) (w 0x1c442c087230e22 0x4cc009c4050003 0x7e0098728802b 0x1b9434f82d10d69)) (q (w 0x155c33985a1003e 0x101c41c84350a66 0xae34f83ed0002 0xb600a86fd0072) (w 0x1f4c201839302c9 0xff43d783508077 0xaa025c13f042e 0x4c400a80010076))) (q (q (w 0x1943e0402b8dfa 0x14243ad871d05f6 0x1bf41f087b50cd6 0xe543834065886a) (w 0x1b94000802d00ca 0x1982015c02b0822 0x2ac362402d8442 0x38402581850386)) (q (w 0x173c3ad87070c12 0x19ac1e281810bee 0x14bc2ab871d0ce6 0x13ac0008053003e) (w 0xfb421a88390262 0xac096869f0dfa 0xac06f86e5002a 0x214c00a402b802a)))))) (q (q (q (q (q (w 0x52032c02b047a 0x15aa03dc02b01b6 0x834026850f002e 0x25420386b5053e) (w 0x5dc38382fb01de 0x14cc09884eb0002 0x19cc2d0801f0e3a 0x19c4308866d0cf2)) (q (w 0x1941f684350732 0x5e03d88390dfa 0x4740a182dd03a1 0x14cc032807b002e) (w 0x20e437e80150002 0x5401582c9086a 0xff42128350802f 0x2c413386168057))) (q (q (w 0x14401980a7057a 0x16842fb849b0de6 0x1e2c33585090ce6 0x1b1401c885307c2) (w 0x104438380350056 0x51c01d81770806 0x4c400a80010d3e 0x5e404440338dfa)) (q (w 0x1794020859f01e6 0xe610d82d101aa 0x8438380cf0c2e 0x1bf41f6800102ee) (w 0x5c068801f0066 0x1b9400a8131017e 0x1a2c02782ac8077 0xec0a181490d6a)))) (q (q (q (w 0x5400086e50436 0x7c01986fd07da 0x40a01dc01501b6 0xec01980f10aaa) (w 0x1462038000809f 0x1c1a881870231 0x1e424e8441025e 0x1a2c10c8719017a)) (q (w 0xc407d82c70d8a 0x13bc06b820d10b6 0x168402886b50142 0xd43c586730b72) (w 0x40bb80210e0e 0xfb409880150026 0xec029849b003e 0x154411e80330dfa))) (q (q (w 0x1c2003c017009e 0x1a2c05082ad0a16 0x4740a181490d6a 0xec24d8053000e) (w 0x14cc01983ed003e 0x1e37e80150002 0x4c2018c01501be 0x32019c00102ee)) (q (w 0x1c1c08580210362 0x47c16c82b50066 0x16e42fb86e50d6a 0xb2441285570ce6) (w 0xc424d801f0a5e 0x1c096869f07da 0x822006c6fd002a 0x12740f7812f0032))))) (q (q (q (q (w 0x6c200cc68b0d8a 0x67a019c2d9056a 0x684272806b04d2 0x1a2c1d280190066) (w 0x42c16180fd0d8a 0x5dc38380cf08d2 0x5c009800d0042 0x16e42fb86e500a6)) (q (w 0xb2441285570ce6 0x126c00f852f0262 0x1a7c1f680010062 0x1bf400a8007025a) (w 0x13240518190801b 0x173c0fb8037029e 0xfb441285570ce6 0xc424d812d0d3e))) (q (q (w 0x1c16486fd0a5e 0x7c00a8131001a 0x74404b8166802f 0x53c00b86b5024e) (w 0x1d401b81a10312 0x340fb820f0992 0x20942ab86730b9e 0xfb409884eb0592)) (q (w 0x1a7c37e80310936 0x14bc00a8007025a 0x2bc170400d803e 0x4fc0a486c50d16) (w 0x126c00f852f001a 0x1c096869f0062 0x1e00a80010dfa 0x982006c2530871)))) (q (q (q (w 0x13ec201800d03c6 0xe8400a8083017e 0x1c00080130fe6 0xa7c0a58042802f) (w 0x1ca435a87190e3a 0xd441bf81d3094a 0x101c001870703c6 0x5c0178403001a)) (q (w 0xe8401288250dca 0x4c00087f30f8a 0x1c1918015059a 0x1a640338696802f) (w 0x2fc01c40198d1a 0x1ad400e87f30106 0x1c1c1f287290042 0x1f1401286e5005e))) (q (q (w 0x51c34f80070646 0x400b8143027e 0x2640ab8013002a 0xf9436286b50e32) (w 0x1b9401780030e0e 0x1fcc3e2869f004a 0x5c0a1813f028e 0xc8c00a80130002)) (q (w 0x37c00a4017800e 0x7b4016401f802e 0x6d40e48241048e 0x19ec29f818100ba) (w 0x19cc2fb8491019e 0x1c643d1866b0eb6 0x9437287f30006 0xf9419180130f8a))))))))) (q (q (q (q (q (q (q (w 0x5400b812d0d3e 0x4003802f0e0e 0xdfc216402d803e 0x10e40f181d30056) (w 0x169c03f40318806 0x1294018811d0292 0x33c248802d0e3a 0xf9433d86e50e32)) (q (w 0x1a7c1d08003004a 0x14fc00f87f30f8a 0x5c096802f0e0e 0x4c00a80070646) (w 0x140b940018002 0x1e05e80a8800b 0xa7c05082350f0d 0x1c9a00ac0c70027))) (q (q (w 0x1a00bc5a9010e 0x158435a86bf0142 0x86c2a28181081a 0x16a412f871d0dca) (w 0xfa4008854b075e 0x1a7c391839d00a6 0x1e37e8727002e 0x21c00bc4050701)) (q (w 0x24200fc0070e4e 0x1c9c3918729010e 0x4c09a401f803e 0x1b0c09480bd023a) (w 0x9621083828027 0x4a408e80150d69 0x1c9c01284070026 0x4e029823d022a)))) (q (q (q (w 0x4c372825f021d 0x1b439487110046 0x1a7c00f8727000e 0x9dc2d440078dfa) (w 0x1bd2009c2770702 0x101403b401584ee 0x4c3938007002a 0x1e3918727000e)) (q (w 0x1c62009c727018a 0x225400fc71d0ba2 0x4c393854b0022 0x16a2009c0070e46) (w 0x1c9c0098057033a 0x1c9c08d8007800e 0x96008871c8027 0x2841a880810151))) (q (q (w 0x10341ff86ad0812 0x1a5c38b83e900a6 0x1c275808b0a96 0x1c9c1d780130436) (w 0x1ca403180b2805b 0x13ac04583e9016e 0xc62a281810436 0x102400c808106a1)) (q (w 0xc434e840d07fe 0x1c2a58011005a 0x4c0c08727075e 0x60c05940198a8a) (w 0xfa402980b70222 0x55c2a281810436 0x6429b87190d3e 0x12bc275808b004a))))) (q (q (q (q (w 0x4e00980070e4e 0x75c009819d0e4d 0x1436140138e4e 0x12c0bb8143086e) (w 0x12bc12f8711075e 0x1c393801303ae 0x16dc2f740058dea 0x872009c5eb0d86)) (q (w 0x2c38c805306de 0x1c08d803f0dfa 0x132002c0050e4e 0x1ad421b80a10026) (w 0x55c08e8729080e 0x1c640298177080a 0x46c01f86fd0e22 0x160028727000e))) (q (q (w 0x1a7a005c6bf06d5 0x1c9c00387d5000a 0x1afc2b08880800b 0x37400a854b075e) (w 0x60405287968027 0x1b1438c86b50a8a 0x994257871d0dca 0x2204008840d03ae)) (q (w 0x4e00988cb002a 0x5dc08081050015 0x1c441d7854b0046 0x1c00287d50026) (w 0x28407440058e4e 0x5443ad817c800f 0x1a42d8851302aa 0x14c09380d7055a)))) (q (q (q (w 0x2e14f80a10912 0x8c2003c29f000d 0x16c43ab8509075a 0x16a009c0fb0b66) (w 0x18cc3884015800a 0x9dc3764015802a 0x140a040198d2e 0xb600287068047)) (q (w 0x18b41d484df0831 0x20840f28007078e 0xf8c17d8013008e 0x33c37383890dde) (w 0x179428485370552 0x21c14f80a10f0e 0x1e372842f0022 0x16dc0f3810b0ded))) (q (q (w 0x1e1c2f285eb0b3e 0x81c11c4031819e 0x140c00e868507fa 0x14c17d80130016) (w 0x1b6437086d707c6 0x28421780050062 0x1c9c008802d111a 0x1bc2005c29f0a6e)) (q (w 0x8c0058007010e 0x1e00a802d0e4e 0x1a005c25f0e4d 0x231c3934007834e) (w 0x8a003c0070027 0x1e003801d90ca 0xc639380870de9 0x7c019c08d1129)))))) (q (q (q (q (q (w 0x7e2b480110dc2 0x6043c380cf1035 0x2342ad40358436 0xde19188910dbe) (w 0xdc0ab81bb0b7d 0x15a4050801f006a 0x7e008888d053e 0x1a4402f80330031)) (q (w 0x1b5a00cc1230ad2 0x6413b80270ba2 0xb4191801f0246 0x69c39187270062) (w 0x740118015000e 0x86c06940078d6a 0x1c741e286fc8033 0x1f413b86ba803b))) (q (q (w 0x7e10d81e90032 0x1e00384070029 0x5601883290059 0x185a013c3df0e21) (w 0x2d42ad882f08b6 0xb40678727000e 0x185a019c0150062 0xac00640358142)) (q (w 0x6c3cf811d0d8a 0xb437e8403006a 0x8c01882990a6e 0x1d7a006c0150066) (w 0x6e1a080f301c6 0x18407b84070219 0x91c0bc801b0082 0x17942f5859f0b6e)))) (q (q (q (w 0x100c0e98035024a 0x8437e876f0742 0x1c05a855b0a36 0x1c9c008888d0062) (w 0xf8c067821b002a 0x8c2b4802d001a 0x3639380d90dca 0xff401587ab06a1)) (q (w 0x22c08a40158806 0x9601287268037 0xb401283c50dc9 0xc38c402b801a) (w 0x56c37240318dfa 0x1c015802d0062 0x2c015c025001a 0xb431a800b8dea))) (q (q (w 0xac2a681f88067 0x12201ac727000e 0x14c005803506de 0x1bf2005c00d0066) (w 0x1534005800d8516 0x2e39380070056 0xb41f1854d0019 0x1c9c003802b0016)) (q (w 0x18d4006c0130017 0x1a7a009c0050e0e 0x2c466402b90fa 0x4fc349402d8e4e) (w 0x48c00f80150272 0x1c9c002800b0e0e 0x4e400a401f800e 0x6408a86c5002b))))) (q (q (q (q (w 0x8f400f82cd004a 0x6600380050e0e 0x21f400fc00b0d3d 0x1c4401687270032) (w 0x1d0401440198026 0x1c275801a8067 0xc4003401b8e4e 0x230c01986c48063)) (q (w 0x5400682990062 0x1c01680230036 0x1400987110e0e 0x2c015823d0032) (w 0x19e4084400b8e4e 0xae426085f100b2 0x146c25784590052 0x7e438c80210d8a))) (q (q (w 0x940a582fb0912 0x14dc383802d0016 0x8c00a800d0532 0x140098711003e) (w 0x9943728727000e 0xc2003c727003e 0x2c38380250296 0xa640038005005a)) (q (w 0x994372800d0046 0x16000801f0e4e 0x1ca40008073117d 0x5c01f85a8800f) (w 0x1e3948007007e 0x8fc005c0010e4d 0x1e0a08005000e 0x14164400d8afe)))) (q (q (q (w 0x5601f800a8027 0x219200bc57d0e35 0x2a00ac007002a 0x1c1a00cc00501da) (w 0x8fc37a4015802a 0x5400dc0050016 0x12d4129803c802b 0x7e002800b05d6)) (q (w 0x8600288c90015 0x6401080030039 0x8e0058011002a 0x2408382f700a9) (w 0x1a1c0de82d30146 0x9c38585270906 0xf400f80930c1a 0x1c2b482eb096a))) (q (q (w 0x1192004c0050016 0x2407540258b3e 0xf140118007001a 0x5c00c80150042) (w 0x2c00880070046 0x8fc34940098dca 0xf1411f86ee801b 0x13ac00180190172)) (q (w 0x84004800b0022 0x1a001c005002a 0x32001c0030c3e 0x1e002800b0fda) (w 0x8fc373801f0dd5 0x54003800b078a 0x1400480030032 0xe00580110e3a))))))) (q (q (q (q (w 0x24001823f0dad 0x2a001c0050016 0xe0028003013e 0x27a003c005047d) (w 0x140dc4009800a 0x5600280c8801b 0x4b200bc00503d5 0x3c4344005800a)) (q (w 0x18142ca81590346 0x18da007c5d90bae 0x5400087270116 0x7e00180190042) (w 0xadc0fb8045001d 0x91c12084fd0442 0x54c26084c50446 0x18f443484490bee))) (q (q (w 0x9416d864b0b8e 0x14d426e87f50196 0x1014201872903a6 0x1bd423f843d0302) (w 0x4404584b90e3a 0x1bc06780010e4e 0xe8438c80210dca 0x1c4401787070e46)) (q (w 0xc00c86fd003e 0x40048726801f 0x52007c00f0013 0x1c44010801f8c6a) (w 0x2a011c0030032 0x1a7c00a801d0022 0x1b9401186f5000a 0x6400187110646)))) (q (q (w 0x5c00f869e800b 0x1bd200ac0190006 0x1c4400280150026 0x10dc1a34005801e) (w 0x3d2009c3af01e2 0x4f40cc868b05ee 0x1c1c0bb80130846 0xabc38e801d001a)) (q (w 0x1b9400087270022 0x6438c80530646 0x1400780090006 0x6391801b0042) (w 0x1bd400084eb0225 0xb000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1195,(R u110 (R u106 Z2362 106) 110),Z3635⟩,⟨Z400,(R u92 Z1445 92),Z2653,Z3896⟩,⟨(R u92 Z597 92),Z1782,(R u57 Z2917 57),Z4126⟩,⟨Z945,Z2011,(R u64 Z3281 64),Z945⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1248 57),Z2413,Z3721⟩,⟨Z471,Z1527,Z2676,Z3940⟩,⟨Z781,(R Z1817 u97 97),(R u121 Z2939 121),Z4163⟩,⟨(R Z1011 u28 28),Z2054,Z3339,(R Z1011 u28 28)⟩⟩,⟨⟨Z141,(R Z1362 u28 28),(R u121 Z2516 121),Z3780⟩,⟨Z515,Z1580,Z2753,Z3972⟩,⟨Z817,(R Z1869 u108 108),(R u57 Z3003 57),Z817⟩,⟨Z1076,Z2179,Z3500,Z1076⟩⟩,⟨⟨Z186,(R u92 Z1428 92),Z2594,Z3825⟩,⟨Z548,Z1731,(R (R Z2830 u53 53) u63 63),Z4058⟩,⟨Z922,(R u110 (R u101 Z1936 101) 110),(R u57 Z3124 57),Z922⟩,⟨Z1129,Z2231,Z3548,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1206,(R u110 (R u106 Z2372 106) 110),Z3645⟩,⟨Z405,(R u85 Z1490 85),Z2657,Z3916⟩,⟨(R Z644 u5 5),(R Z1791 u33 33),(R u57 Z2921 57),Z4134⟩,⟨(R Z959 u17 17),Z2028,Z3318,(R Z959 u17 17)⟩⟩,⟨⟨Z88,(R u121 Z1274 121),Z2426,Z3750⟩,⟨(R u106 Z489 106),Z1537,Z2681,Z3949⟩,⟨Z789,Z1825,(R u121 Z2943 121),(R (R Z4167 u63 63) u127 127)⟩,⟨Z1018,(R u57 Z2076 57),Z3390,Z1018⟩⟩,⟨⟨Z155,(R Z1366 u28 28),Z2562,Z3789⟩,⟨Z519,Z1587,(R Z2777 u53 53),Z4019⟩,⟨Z823,(R u37 Z1879 37),(R u121 Z3027 121),Z823⟩,⟨(R u21 Z1080 21),Z2193,Z3509,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1432 92),Z2619,Z3854⟩,⟨Z557,Z1750,(R (R Z2858 u117 117) u127 127),Z4069⟩,⟨Z927,Z1958,Z3158,Z927⟩,⟨(R u21 Z1140 21),Z2241,Z3568,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1218,Z2382,Z3658⟩,⟨(R u65 Z443 65),Z1506,Z2662,Z3924⟩,⟨(R Z695 u46 46),Z1799,(R u57 Z2926 57),(R (R Z4140 u63 63) u127 127)⟩,⟨Z972,Z2043,Z3323,Z972⟩⟩,⟨⟨(R u1 Z102 1),(R Z1311 u28 28),(R u64 Z2443 64),Z3756⟩,⟨(R u106 Z498 106),Z1541,Z2685,Z3957⟩,⟨Z795,Z1844,(R u57 Z2948 57),Z795⟩,⟨(R u92 Z1032 92),(R u121 (R u106 Z2096 106) 121),Z3432,(R u92 Z1032 92)⟩⟩,⟨⟨Z160,Z1381,Z2577,Z3813⟩,⟨Z528,(R u64 Z1615 64),Z2793,Z4030⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3040 121),Z894⟩,⟨(R u85 Z1103 85),(R Z2218 u108 108),Z3517,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1436 92),Z2643,Z3863⟩,⟨Z565,(R u106 Z1755 106),Z2875,Z4075⟩,⟨(R Z931 u81 81),(R u37 Z1972 37),(R u110 Z3204 110),(R Z931 u81 81)⟩,⟨(R u85 Z1159 85),(R u37 Z2291 37),Z3574,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1235,(R Z2406 u63 63),Z3665⟩,⟨Z460,Z1513,Z2666,Z3933⟩,⟨Z773,Z1809,(R u121 Z2935 121),(R (R Z4147 u63 63) u127 127)⟩,⟨Z990,Z2048,Z3328,Z990⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1328 92),(R (R Z2486 u108 108) u128 128),Z3764⟩,⟨(R u106 Z505 106),Z1559,Z2690,Z3965⟩,⟨Z810,(R Z1865 u108 108),(R u57 Z2955 57),Z810⟩,⟨(R u85 Z1060 85),(R u110 (R u106 Z2148 106) 110),Z3439,(R u85 Z1060 85)⟩⟩,⟨⟨Z177,(R u92 Z1424 92),(R Z2589 u122 122),Z3820⟩,⟨Z542,(R Z1656 u128 128),(R Z2803 u117 117),Z4053⟩,⟨Z899,(R u37 Z1911 37),(R u92 Z3087 92),Z899⟩,⟨(R u85 Z1109 85),Z2222,Z3525,(R u85 Z1109 85)⟩⟩,⟨⟨Z335,(R u92 Z1440 92),Z2647,Z3874⟩,⟨(R Z588 u28 28),Z1770,(R Z2909 u128 128),Z4110⟩,⟨Z936,(R u101 Z1988 101),(R u64 Z3277 64),Z936⟩,⟨Z1187,(R u110 (R u101 Z2311 101) 110),Z3610,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1199,(R u110 (R u106 Z2366 106) 110),Z3639⟩,⟨Z401,(R u21 Z1449 21),Z2654,Z3897⟩,⟨(R u92 Z599 92),Z1785,(R u57 Z2918 57),Z4129⟩,⟨Z946,Z2016,(R u64 Z3283 64),Z946⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1251 57),Z2415,Z3722⟩,⟨Z473,Z1529,Z2678,Z3943⟩,⟨Z782,Z1818,(R u121 Z2940 121),(R (R Z4164 u63 63) u127 127)⟩,⟨(R Z1013 u28 28),Z2056,Z3341,(R Z1013 u28 28)⟩⟩,⟨⟨Z147,(R Z1363 u28 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3783⟩,⟨Z516,Z1582,Z2764,Z3979⟩,⟨Z819,(R Z1870 u108 108),(R u57 Z3013 57),Z819⟩,⟨(R u21 Z1077 21),Z2188,Z3501,(R u21 Z1077 21)⟩⟩,⟨⟨Z187,(R u92 Z1429 92),Z2615,Z3830⟩,⟨Z551,(R (R Z1734 u33 33) u42 42),Z2838,Z4062⟩,⟨Z924,(R u101 Z1937 101),(R u121 Z3137 121),Z924⟩,⟨(R u21 Z1130 21),Z2232,Z3551,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,Z1215,(R u110 (R u106 Z2373 106) 110),Z3651⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),Z2658,(R (R Z3917 u63 63) u127 127)⟩,⟨(R Z666 u69 69),Z1796,(R u57 Z2922 57),Z4137⟩,⟨(R Z962 u17 17),Z2029,Z3319,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R Z2432 u127 127),Z3752⟩,⟨Z491,Z1538,Z2682,Z3952⟩,⟨Z790,Z1828,(R u121 Z2944 121),Z790⟩,⟨Z1027,(R u57 Z2080 57),Z3399,Z1027⟩⟩,⟨⟨Z156,(R u92 Z1370 92),Z2563,Z3792⟩,⟨Z520,(R Z1603 u127 127),Z2790,Z4025⟩,⟨Z824,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3028 121),Z824⟩,⟨(R u21 Z1083 21),Z2194,Z3512,(R u21 Z1083 21)⟩⟩,⟨⟨Z284,(R u92 Z1433 92),Z2630,Z3858⟩,⟨Z558,(R u106 Z1752 106),Z2859,Z4070⟩,⟨Z928,(R u37 Z1961 37),(R Z3183 u46 46),Z928⟩,⟨(R u21 Z1142 21),Z2242,Z3569,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1223,Z2383,Z3660⟩,⟨(R u65 Z446 65),Z1507,Z2663,Z3925⟩,⟨Z724,Z1800,(R u57 Z2927 57),Z4141⟩,⟨Z980,Z2045,Z3324,Z980⟩⟩,⟨⟨(R u1 Z103 1),(R Z1312 u28 28),(R u64 Z2445 64),Z3757⟩,⟨(R u106 Z500 106),Z1542,Z2686,Z3959⟩,⟨Z796,Z1850,(R u57 Z2950 57),Z796⟩,⟨Z1038,(R u121 (R u106 Z2100 106) 121),Z3433,Z1038⟩⟩,⟨⟨Z161,Z1393,Z2583,Z3816⟩,⟨Z531,(R u92 Z1643 92),Z2794,(R (R Z4033 u63 63) u127 127)⟩,⟨Z896,(R u37 Z1906 37),(R u121 Z3041 121),Z896⟩,⟨(R u85 Z1106 85),(R Z2219 u108 108),Z3521,(R u85 Z1106 85)⟩⟩,⟨⟨Z331,(R u92 Z1437 92),Z2644,Z3864⟩,⟨Z566,(R u106 Z1758 106),(R Z2906 u128 128),Z4077⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),(R (R Z3206 u122 122) u128 128),(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),(R Z2299 u46 46),Z3577,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1239 57),(R Z2408 u63 63),Z3670⟩,⟨Z462,Z1517,Z2667,Z3936⟩,⟨Z775,Z1811,(R u121 Z2936 121),Z4150⟩,⟨Z992,Z2049,Z3331,Z992⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),Z2488,Z3773⟩,⟨Z506,Z1565,Z2691,Z3966⟩,⟨Z811,(R Z1866 u108 108),Z2999,Z811⟩,⟨(R u85 Z1062 85),(R u110 (R u106 Z2161 106) 110),Z3445,(R u85 Z1062 85)⟩⟩,⟨⟨Z180,(R u92 Z1425 92),(R Z2591 u122 122),Z3821⟩,⟨Z543,Z1712,(R Z2804 u117 117),Z4055⟩,⟨Z901,(R u101 Z1932 101),(R (R (R Z3099 u108 108) u122 122) u128 128),Z901⟩,⟨(R u85 Z1110 85),Z2228,Z3545,(R u85 Z1110 85)⟩⟩,⟨⟨Z336,(R u92 Z1441 92),Z2648,Z3875⟩,⟨(R Z589 u28 28),Z1773,(R Z2910 u128 128),Z4112⟩,⟨Z941,(R u101 Z1995 101),(R u64 Z3278 64),Z941⟩,⟨Z1188,(R u101 Z2322 101),Z3613,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1200,(R u110 (R u106 Z2367 106) 110),Z3641⟩,⟨Z403,(R u21 Z1461 21),Z2655,Z3902⟩,⟨(R u92 Z603 92),(R Z1787 u33 33),(R u57 Z2919 57),Z4130⟩,⟨Z954,Z2020,(R u64 Z3284 64),Z954⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2417,Z3724⟩,⟨Z476,Z1530,Z2679,Z3945⟩,⟨Z784,Z1819,(R u121 Z2941 121),Z4165⟩,⟨(R Z1014 u28 28),Z2057,Z3372,(R Z1014 u28 28)⟩⟩,⟨⟨Z149,(R Z1364 u28 28),Z2541,Z3784⟩,⟨Z517,Z1584,Z2770,(R (R Z3980 u63 63) u127 127)⟩,⟨Z820,(R u37 Z1873 37),(R u57 Z3014 57),Z820⟩,⟨(R u21 Z1078 21),Z2191,Z3505,(R u21 Z1078 21)⟩⟩,⟨⟨Z188,(R u92 Z1430 92),Z2616,Z3835⟩,⟨Z554,(R (R Z1737 u33 33) u42 42),Z2839,(R (R Z4064 u63 63) u127 127)⟩,⟨Z925,(R u110 (R u101 Z1939 101) 110),(R u121 Z3138 121),Z925⟩,⟨(R u21 Z1131 21),Z2233,Z3563,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1216,(R u110 (R u106 Z2374 106) 110),Z3653⟩,⟨(R u65 Z434 65),Z1496,Z2660,Z3918⟩,⟨(R Z669 u69 69),Z1797,(R u57 Z2923 57),Z4138⟩,⟨Z969,Z2034,Z3321,Z969⟩⟩,⟨⟨(R u1 Z91 1),(R Z1309 u28 28),(R Z2434 u127 127),Z3753⟩,⟨(R u106 Z492 106),Z1539,Z2683,Z3953⟩,⟨Z792,Z1842,(R (R u121 Z2945 121) u122 122),Z792⟩,⟨(R u92 Z1029 92),(R u57 Z2083 57),Z3417,(R u92 Z1029 92)⟩⟩,⟨⟨Z158,(R u92 Z1373 92),Z2565,Z3810⟩,⟨Z521,Z1606,Z2791,Z4026⟩,⟨Z825,(R u101 Z1889 101),(R u121 Z3029 121),Z825⟩,⟨(R u21 Z1085 21),Z2195,Z3514,(R u21 Z1085 21)⟩⟩,⟨⟨Z287,(R u92 Z1434 92),Z2641,Z3859⟩,⟨Z559,(R u106 Z1753 106),(R u64 Z2861 64),Z4071⟩,⟨Z929,(R u37 Z1969 37),(R u110 Z3192 110),Z929⟩,⟨(R u21 Z1144 21),Z2243,Z3570,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1226,Z2387,Z3661⟩,⟨Z455,Z1510,Z2664,Z3928⟩,⟨Z734,Z1801,(R u57 Z2928 57),Z4144⟩,⟨(R Z983 u81 81),Z2046,Z3325,(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),Z1313,(R Z2457 u46 46),Z3762⟩,⟨(R u106 Z501 106),Z1553,Z2687,(R (R Z3960 u63 63) u127 127)⟩,⟨Z806,Z1851,(R u57 Z2951 57),Z806⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),Z3436,(R u21 Z1046 21)⟩⟩,⟨⟨Z174,(R u92 Z1421 92),Z2586,Z3817⟩,⟨Z532,(R u92 Z1644 92),Z2795,(R (R Z4049 u63 63) u127 127)⟩,⟨Z897,(R u37 Z1908 37),Z3052,Z897⟩,⟨(R u85 Z1107 85),(R Z2220 u108 108),Z3522,(R u85 Z1107 85)⟩⟩,⟨⟨Z332,(R u92 Z1438 92),Z2645,Z3866⟩,⟨Z567,(R Z1761 u97 97),(R Z2907 u128 128),(R (R Z4078 u63 63) u127 127)⟩,⟨(R Z933 u81 81),(R u101 Z1986 101),(R u64 Z3275 64),(R Z933 u81 81)⟩,⟨Z1180,(R u110 (R u101 Z2304 101) 110),Z3578,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2409,Z3690⟩,⟨Z465,Z1518,Z2674,Z3938⟩,⟨Z777,(R Z1813 u97 97),(R u121 Z2937 121),(R (R Z4153 u63 63) u127 127)⟩,⟨Z995,Z2052,Z3335,Z995⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R u57 Z2490 57),Z3775⟩,⟨Z512,Z1570,Z2692,Z3969⟩,⟨Z812,Z1867,(R u57 Z3001 57),Z812⟩,⟨(R u85 Z1066 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3458,(R u85 Z1066 85)⟩⟩,⟨⟨Z182,(R u92 Z1426 92),(R Z2592 u122 122),Z3823⟩,⟨Z545,Z1724,Z2806,Z4056⟩,⟨Z903,(R u110 (R u101 Z1933 101) 110),(R u57 Z3111 57),Z903⟩,⟨(R u85 Z1111 85),Z2229,Z3546,(R u85 Z1111 85)⟩⟩,⟨⟨Z344,(R u92 Z1442 92),Z2649,Z3879⟩,⟨(R Z590 u28 28),Z1774,(R Z2911 u128 128),(R (R Z4113 u63 63) u127 127)⟩,⟨Z943,(R u101 Z1996 101),(R u64 Z3279 64),Z943⟩,⟨Z1189,(R u110 (R u106 Z2356 106) 110),Z3620,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1201,(R u110 (R u106 Z2368 106) 110),Z3644⟩,⟨Z404,(R u85 Z1487 85),Z2656,Z3903⟩,⟨(R Z613 u108 108),(R Z1788 u33 33),(R u57 Z2920 57),(R (R Z4132 u63 63) u127 127)⟩,⟨Z956,Z2026,Z3317,Z956⟩⟩,⟨⟨Z87,(R u121 Z1271 121),Z2421,Z3735⟩,⟨(R Z484 u42 42),Z1532,Z2680,Z3946⟩,⟨Z788,Z1822,(R u121 Z2942 121),(R (R Z4166 u63 63) u127 127)⟩,⟨(R Z1015 u28 28),Z2061,Z3386,(R Z1015 u28 28)⟩⟩,⟨⟨Z150,(R Z1365 u28 28),Z2560,Z3786⟩,⟨Z518,Z1585,(R Z2776 u53 53),Z4018⟩,⟨Z822,(R u37 Z1875 37),(R u57 Z3015 57),Z822⟩,⟨(R u21 Z1079 21),Z2192,Z3508,(R u21 Z1079 21)⟩⟩,⟨⟨Z191,(R u92 Z1431 92),Z2618,Z3841⟩,⟨Z556,(R u106 Z1749 106),Z2842,Z4067⟩,⟨Z926,(R u101 Z1941 101),(R (R Z3155 u117 117) u127 127),Z926⟩,⟨(R u21 Z1133 21),Z2240,Z3564,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1217,(R u110 Z2379 110),Z3656⟩,⟨(R u65 Z440 65),Z1500,Z2661,Z3919⟩,⟨(R Z693 u46 46),Z1798,(R u57 Z2925 57),Z4139⟩,⟨Z971,Z2042,Z3322,Z971⟩⟩,⟨⟨(R u1 Z92 1),(R Z1310 u28 28),Z2435,Z3754⟩,⟨(R u106 Z495 106),Z1540,Z2684,Z3954⟩,⟨Z794,Z1843,(R u57 Z2947 57),Z794⟩,⟨(R u92 Z1030 92),(R u121 (R u106 Z2093 106) 121),Z3427,(R u92 Z1030 92)⟩⟩,⟨⟨Z159,(R u92 Z1375 92),Z2567,Z3811⟩,⟨Z522,(R u64 Z1610 64),Z2792,Z4027⟩,⟨Z883,(R u101 Z1895 101),(R u121 Z3039 121),Z883⟩,⟨(R u21 Z1086 21),(R Z2217 u108 108),Z3515,(R u21 Z1086 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1435 92),Z2642,Z3862⟩,⟨Z564,Z1754,(R u64 Z2874 64),Z4072⟩,⟨(R Z930 u81 81),(R u37 Z1970 37),Z3193,(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),Z2276,Z3572,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1228,Z2389,Z3663⟩,⟨Z459,Z1512,Z2665,Z3932⟩,⟨Z772,Z1808,(R u57 Z2929 57),Z4146⟩,⟨Z989,Z2047,Z3327,Z989⟩⟩,⟨⟨(R u65 Z115 65),(R Z1314 u28 28),(R u110 Z2465 110),Z3763⟩,⟨(R u106 Z504 106),Z1558,Z2689,Z3963⟩,⟨Z809,Z1854,(R u57 Z2953 57),Z809⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2106 121),Z3437,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z176,(R u92 Z1423 92),(R Z2588 u122 122),Z3818⟩,⟨Z534,(R u92 Z1649 92),Z2797,Z4050⟩,⟨Z898,(R u37 Z1909 37),(R Z3076 u28 28),Z898⟩,⟨(R u85 Z1108 85),(R Z2221 u108 108),Z3524,(R u85 Z1108 85)⟩⟩,⟨⟨Z334,(R u92 Z1439 92),Z2646,Z3868⟩,⟨(R Z586 u28 28),Z1765,Z2908,Z4107⟩,⟨(R Z934 u81 81),(R u101 Z1987 101),(R u64 Z3276 64),(R Z934 u81 81)⟩,⟨Z1182,(R u110 (R u101 Z2310 101) 110),Z3579,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2412,Z3716⟩,⟨Z470,Z1519,Z2675,(R (R Z3939 u63 63) u127 127)⟩,⟨Z778,(R Z1814 u97 97),(R u121 Z2938 121),Z4162⟩,⟨Z1001,Z2053,Z3337,Z1001⟩⟩,⟨⟨(R u65 Z129 65),Z1358,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3776⟩,⟨Z513,(R Z1577 u63 63),Z2693,Z3971⟩,⟨Z813,(R Z1868 u108 108),(R u57 Z3002 57),Z813⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3491,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z183,(R u92 Z1427 92),(R Z2593 u122 122),Z3824⟩,⟨Z547,Z1728,Z2812,Z4057⟩,⟨(R Z906 u17 17),(R u101 Z1934 101),(R u57 Z3112 57),(R Z906 u17 17)⟩,⟨(R u85 Z1112 85),Z2230,Z3547,(R u85 Z1112 85)⟩⟩,⟨⟨Z375,(R u92 Z1444 92),Z2651,Z3881⟩,⟨(R Z591 u28 28),Z1775,(R u57 Z2916 57),Z4124⟩,⟨Z944,(R u101 Z1998 101),(R u64 Z3280 64),Z944⟩,⟨Z1194,(R u110 (R u106 Z2361 106) 110),Z3632,Z1194⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
