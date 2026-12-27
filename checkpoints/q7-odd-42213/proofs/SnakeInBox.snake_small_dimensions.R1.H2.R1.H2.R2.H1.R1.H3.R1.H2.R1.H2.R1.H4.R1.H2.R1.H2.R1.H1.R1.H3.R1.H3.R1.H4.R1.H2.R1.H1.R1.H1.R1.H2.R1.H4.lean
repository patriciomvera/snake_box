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
private def s2695053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663963152) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 40136939708425) (lf 132507057627309)) (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 62128917192777) (lf 8121147447)) (node (node (lf 12147925125) (lf 125356540198966) (lf 12147925125) (lf 12147925125)) (lf 12819292327) (lf 1794205) (lf 3482023)) (node (node (lf 88521357582479) (lf 136354743648356) (lf 88521357582479) (lf 88521357582479)) (lf 4228309023) (lf 9076843046387410583718) (lf 3539273))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 1044949476249731208) (lf 62129856946225)) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 132505178546321) (lf 1024123)) (node (node (lf 118207768879251) (lf 131954281152576) (lf 118207768879251) (lf 118207768879251)) (lf 12953395353) (lf 6510338127) (lf 3522841)) (node (lf 18143888220177) (lf 106115557105825) (lf 66527500738633) (lf 3440993))) (node (node (node (lf 2617368583) (lf 138548666662936) (lf 2617368583) (lf 2617368583)) (lf 10994736881380318609442) (lf 5167947789) (lf 958515)) (node (node (lf 44533509529617) (lf 105564391079976) (lf 44533509529617) (lf 44533509529617)) (lf 132504104607889) (lf 103367511432038939215151174) (lf 778303)) (node (node (lf 48929945346057) (lf 16107724912) (lf 48929945346057) (lf 48929945346057)) (lf 35738222026805) (lf 1004422578034032798) (lf 3522857)) (node (lf 106113677893777) (lf 11953940561512599404548) (lf 132506789388489) (lf 3178861))) (node (node (node (lf 22541129293831) (lf 131951865233436) (lf 22541129293831) (lf 22541129293831)) (lf 7315365933) (lf 5302181903) (lf 2056403)) (node (node (lf 15944596496403) (lf 13087703092) (lf 15944596496403) (lf 15944596496403)) (lf 11363464594523139899412) (lf 48934106505241) (lf 8389533793)) (node (node (lf 87421711769747) (lf 14362173526) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 1062977070778040516) (lf 3424567)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 1958123) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 100065222246416) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 99135754527523827993837576) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468943) (lf 123709085573321) (lf 7986798679)) (node (node (lf 30238247673875) (lf 131953610063926) (lf 30238247673875) (lf 30238247673875)) (lf 12953510069) (lf 15101173917) (lf 3490055)) (node (node (lf 8191210140627843104910) (lf 131956831289446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691372719) (lf 62129454243941) (lf 3342667))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 1679555) (lf 132507192107185)) (node (node (lf 9961593105863934074886) (lf 15436374118) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 5839151123) (lf 16980598971)) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (lf 864791196094234776) (lf 6376054863) (lf 3440925)) (node (lf 53330676293661) (lf 565315) (lf 62129453998121) (lf 3375461))) (node (node (node (lf 4765048839) (lf 92369446043676) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 1712333) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 117659019165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 103367511432038939215052822) (lf 1024113)) (node (node (lf 10330573015638421454856) (lf 16913031292) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738221977629) (lf 15101321377) (lf 3309867)) (node (lf 123708011454609) (lf 13490495621) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 98966650126366) (lf 22541129293829) (lf 22541129293829)) (lf 11879686285) (lf 14027448463) (lf 1728691)) (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 11363716799950764670996) (lf 66526426767385) (lf 8120967233)) (node (node (lf 33537051025429) (lf 138552827412566) (lf 33537051025429) (lf 33537051025429)) (lf 139101174472861) (lf 1062977070777794724) (lf 3375425)) (node (lf 55528894308389) (lf 113812943986823) (lf 68727060930661) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 109960827043856) (lf 1597575) (lf 1597575)) (lf 56627600613383) (lf 128107132035271) (lf 7449927727)) (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (lf 11745419407) (lf 132505178595473) (lf 16712130775)) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (lf 16711688375) (lf 2072733) (lf 3293455)) (node (node (lf 18144022470681) (lf 16108052592) (lf 18144022470681) (lf 18144022470681)) (lf 1581121) (lf 66528037642343) (lf 3473751))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929636) (lf 1794255) (lf 1085498367919587504)) (node (node (lf 96217938927759) (lf 16107044899) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 1728659) (lf 8389500989)) (node (node (lf 118208171532423) (lf 15033983072) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 123710025195679) (lf 3490079)) (node (lf 53330676293649) (lf 1614019) (lf 128108608659657) (lf 3506533))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 1941709) (lf 811059)) (node (node (lf 1204243) (lf 11275165736) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 1108007568553951382) (lf 991329)) (node (node (lf 10805780629) (lf 126457259802696) (lf 10805780629) (lf 10805780629)) (lf 68723570810909) (lf 6913040483) (lf 3178801)) (node (lf 303139) (lf 8412634141899923931268) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 109961766567966) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 16040845519) (lf 8121131061)) (node (node (lf 10268876947) (lf 136351522422836) (lf 10268876947) (lf 10268876947)) (lf 34638307581975) (lf 1827035) (lf 3187075)) (node (node (lf 10478020867438799912972) (lf 15772418144) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 1564735) (lf 108203214782563847118798886) (lf 3162439)) (node (lf 55528894275589) (lf 127008023109831) (lf 59930162339885) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 936859236700815496) (lf 132507191861423)) (node (node (lf 95117487743109) (lf 13423108168) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715618958) (lf 123709085556881) (lf 16577650871)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 12953493657) (lf 6510338139) (lf 3408153)) (node (node (lf 18144022437905) (lf 16913358972) (lf 18144022437905) (lf 18144022437905)) (lf 12953575613) (lf 66527500754985) (lf 3211609))) (node (node (node (lf 7231862348606289805445) (lf 10201423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879653543) (lf 1053962173398220994) (lf 1085497268139327664)) (node (node (lf 113810124955783) (lf 16912449571) (lf 113810124955783) (lf 113810124955783)) (lf 132503030833321) (lf 14094467220) (lf 16980484285)) (node (node (lf 7896026205551489900690) (lf 15436636262) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8254873627) (lf 122610245099679) (lf 3375401)) (node (lf 106113677910161) (lf 1613893) (lf 136904835915977) (lf 3424615))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 5436465223) (lf 2023651)) (node (node (lf 10134659219) (lf 138549740404776) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 53332287348809) (lf 794689)) (node (node (lf 17044376608787) (lf 138551887888456) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 107598678076773038304280644) (lf 3506485)) (node (lf 1351843) (lf 47833655336967) (lf 1925227) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 126454441230366) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 53331750412361) (lf 2023543)) (node (node (lf 10537345173) (lf 13087719478) (lf 10537345173) (lf 10537345173)) (lf 11437512780695877238806) (lf 1843419) (lf 3260675)) (node (node (lf 17044242358287) (lf 126459138850916) (lf 17044242358287) (lf 17044242358287)) (lf 4362592287) (lf 128108608413863) (lf 3408201)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 132507057823949) (lf 3342721))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 57729259986953) (lf 139104127590573)) (node (node (lf 110512261177481) (lf 11274616867) (lf 110512261177481) (lf 110512261177481)) (lf 3154436111) (lf 53331750363153) (lf 974951)) (node (node (lf 6641530511650192507012) (lf 126456051843126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292311) (lf 1843405) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 138553766936676) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228243487) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 647245) (lf 7584210993)) (node (node (lf 17043571204103) (lf 15301640227) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605737) (lf 132506252353681) (lf 8389615707)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 16711688361) (lf 6510338079) (lf 3244315)) (node (lf 35736342732825) (lf 12953460897) (lf 66527500738601) (lf 3490145))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (lf 1433773) (lf 7315496973) (lf 1007735)) (node (node (lf 82209907356971112272592904) (lf 11274838056) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7084346957107568115856) (lf 103366625961301253300994070) (lf 7449862207)) (node (node (lf 10330320810210796666888) (lf 16643981379) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33539064504349) (lf 1843297) (lf 3162411)) (node (lf 123708011454621) (lf 13758963909) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 136349911810076) (lf 22541666164743) (lf 22541666164743)) (lf 7315234829) (lf 14027448519) (lf 2056371)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 11363716799950764785700) (lf 66526426882073) (lf 8389533761)) (node (node (lf 981871590655615122) (lf 15772336214) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 1062977070778040484) (lf 3473719)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 1925347) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 99135754527527676485877768) (lf 7584211047)) (node (node (lf 7379454317793297612932) (lf 12214255651) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 91277957943850287122137102) (lf 132505178595529) (lf 7986798647)) (node (node (lf 47830433718291) (lf 136351656640566) (lf 47830433718291) (lf 47830433718291)) (lf 16711606453) (lf 16980385949) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 136354877866086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372703) (lf 66527500755045) (lf 3391821))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 1794253) (lf 132507057856689)) (node (node (lf 9961593105864873598982) (lf 1925155) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62126769446953) (lf 6107586579) (lf 16846119099)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 1116992775226982552) (lf 6376054815) (lf 3490077)) (node (lf 35736342700049) (lf 581699) (lf 66527500509225) (lf 3391845))) (node (node (node (lf 79187223900077411688054791) (lf 98966515908636) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532079) (lf 15906513101) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 123156577386536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 103367511432038389123694614) (lf 1024097)) (node (node (lf 10330573015638421438472) (lf 117661166649416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723839311925) (lf 15101206689) (lf 3326251)) (node (lf 7084274890716363292816) (lf 125907571875973) (lf 136905372803273) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 100066161770526) (lf 22541666164741) (lf 22541666164741)) (lf 15906250925) (lf 14966972615) (lf 1126035161941164210)) (node (node (lf 29138736029701) (lf 126455917625396) (lf 29138736029701) (lf 29138736029701)) (lf 12148056213) (lf 12691900407449987498056) (lf 7584096321)) (node (node (lf 33537319477269) (lf 125359358771296) (lf 33537319477269) (lf 33537319477269)) (lf 139100905971885) (lf 1892455) (lf 3227973)) (node (lf 55528088969221) (lf 127008023060679) (lf 62129722662989) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 114912455614601) (lf 110620845065368920025317422)) (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 123709085556937) (lf 16712130743)) (node (node (lf 30238247673863) (lf 109964048269376) (lf 30238247673863) (lf 30238247673863)) (lf 16711606441) (lf 1135030266031079580) (lf 3457297)) (node (node (lf 18144022470673) (lf 16643981419) (lf 18144022470673) (lf 18144022470673)) (lf 4362592317) (lf 62129454243913) (lf 3490135))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 113810124972175) (lf 16107462768) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 14698602707) (lf 14020088513050675347516)) (node (node (lf 118209782210711) (lf 15301640259) (lf 118209782210711) (lf 118209782210711)) (lf 4094124083) (lf 123710025162959) (lf 3178789)) (node (lf 106113677910173) (lf 1630403) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 1679501) (lf 679987)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 1108003719927611542) (lf 991297)) (node (node (lf 10268876937) (lf 15772221512) (lf 10268876937) (lf 10268876937)) (lf 68723570745373) (lf 15504023779) (lf 3375413)) (node (lf 319523) (lf 1630279) (lf 9150666052579048063144) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 117658348077086) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 14966972559) (lf 8389566565)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 1794203) (lf 3195139)) (node (node (lf 10537361549) (lf 131956428636256) (lf 10537361549) (lf 10537361549)) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3211591)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3441023)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 1076488969238724782)) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 132505178579089) (lf 2039929)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 16711688373) (lf 53332690001999) (lf 3424537)) (node (node (lf 35736342749209) (lf 136355548954736) (lf 35736342749209) (lf 35736342749209)) (lf 12953575601) (lf 57731273269289) (lf 3391835))) (node (node (node (lf 1006706695) (lf 15771828248) (lf 1006706695) (lf 1006706695)) (lf 97318121808009) (lf 1679437) (lf 974965)) (node (node (lf 113811198828687) (lf 16912769148) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607917) (lf 1761367) (lf 139105000063164)) (node (node (lf 7896026205551489900678) (lf 1925187) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819325083) (lf 122609976598687) (lf 3408169)) (node (lf 123705863954577) (lf 55530505183301) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 6376005711) (lf 2023635)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 66526963769431) (lf 8389599345)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 1368227) (lf 56629748359175) (lf 893035) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 15771877406) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 53331750395977) (lf 991351)) (node (node (lf 10268876933) (lf 109963377180726) (lf 10268876933) (lf 10268876933)) (lf 11437512784544503480342) (lf 16980386011) (lf 3293443)) (node (node (lf 86440483642843358226989070) (lf 15301697636) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 4228341815) (lf 9076870068535266394310) (lf 3424585)) (node (lf 125906229469349) (lf 8486466154191170060422) (lf 132507057823917) (lf 83572547584016))))) (node (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 99135754527527676485877828) (lf 9298240007368015970476)) (node (node (lf 110512261243017) (lf 11275624488) (lf 110512261243017) (lf 110512261243017)) (lf 4228243471) (lf 62127843385361) (lf 974935)) (node (node (lf 1237015) (lf 12214689846) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 2072801) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 15435915366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405495) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 7584194609)) (node (node (lf 25840603766799) (lf 15302156388) (lf 25840603766799) (lf 25840603766799)) (lf 26941055115281) (lf 8265082710607389065360) (lf 8255135803)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 16711688345) (lf 6376087639) (lf 3277083)) (node (lf 53328528777241) (lf 869299194305052832) (lf 57731139051561) (lf 3514795))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 12249124497688531337228) (lf 974931)) (node (node (lf 82209907429036952849072136) (lf 13087604776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497320616) (lf 103367511432038939215151126) (lf 14093861976347205419070)) (node (node (lf 10330573015638421454868) (lf 16644595832) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723570860085) (lf 6510338129) (lf 3195179)) (node (lf 123705863905425) (lf 125907840344261) (lf 136904835899593) (lf 3342701))) (node (node (node (lf 40133852209159) (lf 138548935098396) (lf 40133852209159) (lf 40133852209159)) (lf 90673421238059478307602444) (lf 14966989007) (lf 1859795)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 11363716799950764785684) (lf 53332287234073) (lf 8389402689)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557073053) (lf 1044961022799544484) (lf 3506487)) (node (lf 55528357437477) (lf 118211393167559) (lf 2056427) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 30239321546759) (lf 99135754527527676485861384) (lf 62129856897071)) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 132506252353743) (lf 7986667575)) (node (node (lf 17044108140551) (lf 138550679928886) (lf 17044108140551) (lf 17044108140551)) (lf 12953510057) (lf 2072781) (lf 3178765)) (node (node (lf 8191210140077751713934) (lf 138553901154406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691307167) (lf 57731273498697) (lf 3178833))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 1925325) (lf 132506789224625)) (node (node (lf 87420906365063) (lf 1335403) (lf 87420906365063) (lf 87420906365063)) (lf 62125695639569) (lf 1761491) (lf 1135045110511911098)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 1116998272919339160) (lf 6375989279) (lf 3359007)) (node (lf 53328528744465) (lf 680003) (lf 132506789404901) (lf 3424613))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 1679557) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 125355600674856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 1108007568553951430) (lf 1024065)) (node (node (lf 10268893333) (lf 123158724870216) (lf 10268893333) (lf 10268893333)) (lf 33538661785629) (lf 123709957996704) (lf 3391789)) (node (lf 8264866511433774596240) (lf 15369609413) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 105563719991326) (lf 40133852209157) (lf 40133852209157)) (lf 12684992677) (lf 16040714439) (lf 8389599349)) (node (node (lf 29139004465157) (lf 15772057652) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 8255135771) (lf 14167657960940944228416)) (node (node (lf 85835946946058649289785356) (lf 126458870415456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905906333) (lf 57731273252903) (lf 3293509)) (node (lf 55528894341157) (lf 118210990497927) (lf 68726792429645) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 128106595147913) (lf 132507192058063)) (node (node (lf 9887797121270329483268) (lf 1597603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 132505178579145) (lf 16577781975)) (node (node (lf 47830433718279) (lf 117660629778496) (lf 47830433718279) (lf 47830433718279)) (lf 16711606425) (lf 1826911) (lf 3277077)) (node (node (lf 35736342749213) (lf 16644923512) (lf 35736342749213) (lf 35736342749213)) (lf 4362592305) (lf 62129454243881) (lf 3539287))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 1794243) (lf 1085498367919390896)) (node (node (lf 113811198713999) (lf 16643981347) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 14430134419) (lf 16980599021)) (node (node (lf 118209782145159) (lf 15302418532) (lf 118209782145159) (lf 118209782145159)) (lf 4228341787) (lf 123710025162911) (lf 3211559)) (node (lf 106113677910169) (lf 1728707) (lf 132506789404873) (lf 3359079))) (node (node (node (lf 11208351879) (lf 109961632350236) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 15906480269) (lf 111830139851395718072385586)) (node (node (lf 1812111379) (lf 131952670539816) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 1108007568553853078) (lf 925793)) (node (node (lf 720660063086346376) (lf 131954818023496) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557187765) (lf 8634112179769926238370) (lf 3391797)) (node (lf 417827) (lf 47834058006599) (lf 8855486620552901755048) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 123155906297886) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 8781650092566125265038) (lf 8389566517)) (node (node (lf 10537312403) (lf 105565330604086) (lf 10537312403) (lf 10537312403)) (lf 11437512784544503578662) (lf 14967070931) (lf 3227907)) (node (node (lf 10537312397) (lf 136354475212896) (lf 10537312397) (lf 10537312397)) (lf 35738356211743) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 110016824881924623630434348) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 86871619387416) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1044945627757707400) (lf 1974385)) (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 132506252353737) (lf 13872496543863466164312)) (node (node (lf 47832446984199) (lf 12885778496) (lf 47832446984199) (lf 47832446984199)) (lf 16711590057) (lf 6510338135) (lf 3473689)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 12953559217) (lf 62129454227529) (lf 3318163))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (lf 11342749833) (lf 5436448837) (lf 958563)) (node (node (lf 927828394321764486) (lf 98967321215016) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030833297) (lf 48934106488855) (lf 909407)) (node (node (lf 1253401) (lf 1597547) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 1008928926708973774) (lf 3424553)) (node (lf 123708011454623) (lf 55530236715013) (lf 128108608430249) (lf 3506535))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 7449747535) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 53332287348761) (lf 8389599329)) (node (node (lf 50029859676187) (lf 125358687682646) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 1466531) (lf 56630687948871) (lf 909419) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 131951999451166) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 44535388905489) (lf 8121147495)) (node (node (lf 12147957909) (lf 117659958689846) (lf 12147957909) (lf 12147957909)) (lf 93696104730988573316399126) (lf 15101288605) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 15772450916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638307647519) (lf 9076870068535266394278) (lf 3457353)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 139104396091597) (lf 85771570872336))))) (node (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 99135754491495030974873608) (lf 9298226494919463764140)) (node (node (lf 6198790635083801870468) (lf 12080021539) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 101553901350691461298487312) (lf 974903)) (node (node (lf 17044108140563) (lf 15772074038) (lf 17044108140563) (lf 17044108140563)) (lf 9076653868811560468630) (lf 1843357) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 15772467302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 1908841) (lf 3293515))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1695949) (lf 132507192107217)) (node (node (lf 43432789811215) (lf 15435874339) (lf 43432789811215) (lf 43432789811215)) (lf 62125695672361) (lf 6107619411) (lf 16980599003)) (node (node (lf 118207768879239) (lf 13422362691) (lf 118207768879239) (lf 118207768879239)) (lf 16711491737) (lf 6376087583) (lf 3391773)) (node (lf 53328528777233) (lf 1597507) (lf 66528037642281) (lf 3539297))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 14027432133) (lf 974899)) (node (node (lf 7674566190327676371080) (lf 109962437656616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 103367511405016791359471638) (lf 1024121)) (node (node (lf 10330573011789929414664) (lf 16912449603) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 68723570860061) (lf 12986944728738332016672) (lf 3244331)) (node (lf 123708011454617) (lf 15369576645) (lf 136904835899561) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 92369580261406) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 16040730831) (lf 1859763)) (node (node (lf 15944596496389) (lf 123157382692916) (lf 15944596496389) (lf 15944596496389)) (lf 11363716796102272647188) (lf 66526963769369) (lf 8121098337)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 1062975421309026468) (lf 3522871)) (node (lf 29139809902597) (lf 127007486189767) (lf 1941613) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 128106595147973) (lf 7449927759)) (node (node (lf 15944059559941) (lf 12885426211) (lf 15944059559941) (lf 15944059559941)) (lf 16040468655) (lf 123709085573265) (lf 16712130791)) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (lf 12953510041) (lf 1679517) (lf 3211535)) (node (node (lf 1318945) (lf 16107044971) (lf 1318945) (lf 1318945)) (lf 105015642808479) (lf 57731273498665) (lf 3359063))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 1695939) (lf 1085498367919587536)) (node (node (lf 113809185431687) (lf 1925283) (lf 113809185431687) (lf 113809185431687)) (lf 91882494649641645491191824) (lf 1794259) (lf 2072701)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 1116998272785121432) (lf 123710025195735) (lf 3440927)) (node (lf 53330676293657) (lf 811075) (lf 136904835916005) (lf 3457381))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 15906480325) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 126455112319016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 999917328870719638) (lf 991345)) (node (node (lf 10805780631) (lf 125357748158536) (lf 10805780631) (lf 10805780631)) (lf 68723570810925) (lf 1859683) (lf 3457327)) (node (lf 8265006124671624773784) (lf 15369543813) (lf 132506789159081) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 10603749406) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 13893165199) (lf 8121131109)) (node (node (lf 10182836931262867980292) (lf 131953475846196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499191) (lf 12765696389844703002650) (lf 3162371)) (node (node (lf 10478020867438799962132) (lf 15033262176) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 7084401006900703232156) (lf 108203214782563847118798918) (lf 3342661)) (node (lf 55528357404677) (lf 127007083520135) (lf 68726792429613) (lf 3359103)))) (node (node (node (node (lf 873787397950718084) (lf 136349106503696) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 1044949476249747652) (lf 132507192058031)) (node (node (lf 86321394720901) (lf 13422362659) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 132506252353741) (lf 16577781943)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 12953493673) (lf 53332690034775) (lf 3375385)) (node (node (lf 53328528793629) (lf 16912449643) (lf 53328528793629) (lf 53328528793629)) (lf 11806208975238779502624) (lf 66527500755017) (lf 3178841))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331913224) (lf 1925339) (lf 1085498367650955440)) (node (node (lf 96217938911367) (lf 16644333688) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 1613973) (lf 16980598973)) (node (node (lf 6715326495144419672198) (lf 15435874371) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8254906427) (lf 123710025097375) (lf 3309863)) (node (lf 123705863954585) (lf 1859779) (lf 132506789404841) (lf 3408231))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 1695823) (lf 2056439)) (node (node (lf 5570207763) (lf 136350717116456) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 9076798001593970114710) (lf 925761)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 1876069) (lf 3473717)) (node (lf 811043) (lf 56630687899719) (lf 9150634525732254580904) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 125354929586206) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 1712209) (lf 7852564533)) (node (node (lf 12147925139) (lf 12214362166) (lf 12147925139) (lf 12147925139)) (lf 11437512784544503578646) (lf 14967070875) (lf 3252619)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 4362592311) (lf 108203214782563297027211302) (lf 3375433)) (node (lf 88255274414894044026257412) (lf 7896134315035445444742) (lf 139104396091621) (lf 3211649)))) (node (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 1044949476249747592) (lf 7584211053)) (node (node (lf 918828892453707908) (lf 15033172003) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189333009) (lf 123709085524113) (lf 16712122600)) (node (node (lf 87421443301523) (lf 15772155968) (lf 87421443301523) (lf 87421443301523)) (lf 16711590041) (lf 53332690001951) (lf 3490073)) (node (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 12953559201) (lf 62129454227497) (lf 3375457))) (node (node (node (lf 4764803079) (lf 136349643374616) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 7315497029) (lf 958547)) (node (node (lf 44533509398541) (lf 100066832859176) (lf 44533509398541) (lf 44533509398541)) (lf 132504104607913) (lf 52232641470535) (lf 909375)) (node (node (lf 18143619768341) (lf 16107044931) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 1008928926708908190) (lf 3457321)) (node (lf 123705863938201) (lf 11953832472922519257092) (lf 136905372803301) (lf 3539303))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 7449731143) (lf 2056419)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 66526426882121) (lf 8389599297)) (node (node (lf 10404369013426501148690) (lf 126458199326806) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138605) (lf 107598678076771388835266596) (lf 3408183)) (node (lf 1859747) (lf 56630687883271) (lf 1941739) (lf 3539321))) (node (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 53331750395921) (lf 8121147479)) (node (node (lf 12147990677) (lf 123157516910646) (lf 12147990677) (lf 12147990677)) (lf 12282388631) (lf 2072795) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 131956697071716) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228309039) (lf 8781695141208057757862) (lf 3490121)) (node (lf 125905692565637) (lf 1646665) (lf 139104396091565) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26861eb84d90981 0x1eaa4d1c7db0f41 0x191426147ab8fd2 0x1c1c3c784c38992) (w 0x19160a487170993 0x1ddc3c7c7f10f1d 0x15cc32882f8934b 0x1c0438187bb0eca)) (q (w 0x83c26187910f26 0x1c0634683d70b36 0x1c5c4d3c7f10eb9 0xb240a282f71353) (w 0x1f9e3f487e69357 0x9041bf820905e9 0x1bdc399874703ea 0xc37786f50de2))) (q (q (w 0x2bc06441f58d0e 0x1c5a4d6c439013e 0x5244d7c4c50f1e 0x10e24d8c07109c2) (w 0x13124d9c5370a62 0xbda4dac6470ca6 0x26e608d89b78592 0xbb23f7c7f10fdd)) (q (w 0x196c26a49bb847a 0x14cc1f284cf899e 0x26f61e484b889ab 0x3a417249bf8202) (w 0x18fc4e1c3491383 0xc9c46049c58ca6 0x6f444049c79246 0x94a4e4c977124a)))) (q (q (q (w 0x15ba1c3c387071a 0x1fa439349cb8aa2 0x21fc0de89228e4f 0xc944e349cd92ea) (w 0x273c19088d6939f 0x6d443a49c7938e 0x1f3c32a49cf838e 0x16e434f47cf8e0e)) (q (w 0x1e424e9c68f13a3 0x1d4a4eac7bb0f9a 0x276617a89d7934e 0x1e8a4edc5c90ac1) (w 0xce40af47a38f4a 0xfac269433989da 0x20a4191883e89db 0x13424eec9c71046))) (q (q (w 0xfb426749df8a6a 0x278e2c5896a93c3 0x1da24f2c49d083d 0xa0c17a4769934e) (w 0x1d7417a4283850a 0x27a616482e693cf 0xb86174864105c1 0x1caa174c6630d75)) (q (w 0x1e743c347038e06 0x1cae12084250e92 0x1d2a4f5c0f7002d 0x27a23a5c2410dfe) (w 0x1fa43ec49d993b2 0x1a044ec49ed8eaa 0x19442ae49d98592 0x1074223841e93df))))) (q (q (q (q (w 0x27ce3f4875493e3 0x251645b8945002d 0x27724fac7a50eb1 0x14d426749f78db2) (w 0x27ee3f887b493f3 0x27fe2b989fd8f52 0x25d23a4c7490481 0x18ba500c8cb064e)) (q (w 0x113421c4a03889e 0x28162a6846b09e2 0x27aa3f5c7db0fd5 0x12b426849eb8202) (w 0x28261bb82f4940f 0x15e4505c68f0d3d 0x1d543f4873a8af3 0x167c1718231141b))) (q (q (w 0x14f2507c1e90556 0x1c143ca453d89ee 0x1592508c7670996 0x7a441a8a13878e) (w 0xa6c1174a1583c2 0x67e0cf881c845f 0x1d823bdc7db0ef5 0x1fea3b0c7f30fb6)) (q (w 0x1f5437a4a1780e6 0x286e00187471433 0x15842b2826f0c09 0xd6c1b58252943b) (w 0xc50c878486b7 0xb24171436b884a 0x1a1428e84c09433 0x288616482f4943f)))) (q (q (q (w 0xdb41294a238d0e 0x7a42ae436d86ba 0x1bf637f86fc944b 0x1e0a37fc2d701b9) (w 0x289e212870d0fc2 0x1d943c9c7a50f25 0x28ae0f482309453 0xddc5114a2d8b3e)) (q (w 0x7a42d2855c9447 0x28c619f83a4945f 0x9ae31b826b0c5d 0x26e2519ca290985) (w 0x9ac30349b98d1a 0x8e41124a358c5e 0x28a417c4a37851a 0x1dfe3d2877e9473))) (q (q (w 0xa390c7050e41 0x279a37ac6f70dea 0x112c30346f78e0e 0x10224f3c6310c6e) (w 0x1bc0a44a3b8b4a 0x28ee03a8a3a947b 0x1d0239ec9a30e79 0x1c143b347418e0a)) (q (w 0x12042d4840a8ecf 0x1c143ad49a380ea 0x1d6e50d82408e0b 0xbd23a3c7470481) (w 0x1d42044a1b8ca2 0x1e163c28424947f 0x1c621aac35504a5 0x52c3aac7550fd2)))))) (q (q (q (q (q (w 0x28b61558a2c9483 0x2822521c7ab0e75 0x1f343be4a098d0e 0x52c522c71d0efb) (w 0x1d40388804948f 0x292e30185629493 0x2936343810f05f5 0x293e0d781a5109d)) (q (w 0x1bbe37886ef0005 0x1cfa378c3811499 0x294638e873f8f9a 0xb24529ca39098d) (w 0x1c6a52ac68d022e 0xb6419e471b8fb6 0x28de0ed8a36867b 0xbce17d864705e5))) (q (q (w 0xbee48a831111f9 0xb9a52bc11110d5 0x1b544904a598eaa 0x297616482f894b7) (w 0x52a52fc3cf0ac9 0x16941194a6181d6 0x1d7417c4a6383d2 0x27d417247078e0e)) (q (w 0x1c624fac63b0e3e 0x522532c16f0e4e 0x1d45314a45948a 0x29a628e88c894cf) (w 0x29ae07a816101b9 0x1ce2536c7f10eed 0x1a345294a6f8fe2 0xd561af835494a7)))) (q (q (q (w 0x25ca1afc9d705c9 0x1d041184a718dc6 0x29d625684b894e7 0x1d763ae87f10f51) (w 0x29de17386510ab5 0x29e631b844b0c61 0x8d253dca510295 0x23ba53ec5a900ea)) (q (w 0x14ac2614a7f8d92 0x15ba540c4e107ae 0x332541c4c70c9e 0x5743954a858162) (w 0x1b244cf4a8782b6 0x2a2e364899a9513 0x1a3c2d785530b01 0x1eb63f587ac951b))) (q (q (w 0x13323f5c5330999 0x134a547c4b30a5e 0x2a4634c812f096a 0x2512549c4ad09a5) (w 0x1bc4084a95825e 0x26641aa4a9780ea 0xd941294a9986c6 0x193c2b9435786ae)) (q (w 0x27ae1d989ea86cb 0x132a54dc64f0995 0x1d8c3c882fd0ca6 0x1b1432682fc953b) (w 0x1f6c3e687f30ec6 0x2a7217ec7b90f76 0x1ee61c0811b0a56 0x156a17ec2fd0ae1))))) (q (q (q (q (w 0x17bc0f286b30f5a 0x172c4c847ad8ce6 0x1e943d847db92a6 0x254e2f386ba8fe7) (w 0x238447689b310d1 0x1eee3e687ba9367 0x153254ec48d0a99 0xd4c3d64a9f8a6a)) (q (w 0x1234299854c8f5b 0x29be53787b49543 0x56405180a50eb5 0x64c0be817f02b6) (w 0x25a429588809547 0x1ebe3e687ae954b 0xa62553c02f0971 0x1b1c4204aa98162))) (q (q (w 0x2ab62fb86ba9557 0x17942ef86bb1331 0x3f607e84b8955f 0x2ac62e0849d0c6d) (w 0x2a1a37ec6fd0005 0x64c0b781710122 0x29454383531567 0x1cbc0bf817d014e)) (q (w 0x248a052c1930e52 0x15442b840a78d9a 0x1cbe36789208e53 0x2ad615582a91029) (w 0xf5c55bc5510ae5 0xab44ce4ab98d12 0x1fcc38f4abb9032 0x2af627089568fe7)))) (q (q (q (w 0x4e609d800d0271 0x4ee3da8a6d0811 0x1ed61b3835904a5 0x1302536c5530af5) (w 0xab44904abf87ae 0x17943564ac19016 0x186e2f0861a8d5b 0xfe21fec3b307f9)) (q (w 0xedc2aa43f98766 0xfde1d983f68aab 0x8921e8c3b107a1 0xecc1fd422583b6) (w 0x18162ef860487f7 0x812303c5df0c0d 0x764101420583b2 0x2b0e348869e8407))) (q (q (w 0x17ca2fac5db0be9 0x74c10b45f38bb6 0x86e0e9821a842f 0xf0210cc1d30431) (w 0xeac1f043c18752 0xf8e1d583e287c3 0xefa0f9c1d103e5 0x177430943bf8752)) (q (w 0x7de0e881f68c27 0x2ae24f4c67113d1 0x1a244d04ab98b1a 0x276633889d89343) (w 0x268a517c677145d 0x44454049a389ca 0x1ee634387b89503 0xbf2502c3b11409))))))) (q (q (q (q (q (q (w 0x444d642fd8d16 0x7d60e881f4935b 0xa37dc6fb0005 0x1be400146f38de6) (w 0x12e384804a8007 0x90237cc7430481 0x1d3413242418e8a 0xa2e3a7828a84cb)) (q (w 0x1092384c7830849 0x1e2421247438f0e 0x11163c58444884b 0x1952277c79b09dd) (w 0x1f4c32a47458fa2 0x1cb63f8872c8cab 0x1112132c7e904c9 0x1fa427744458fd2))) (q (q (w 0x1d163f4874489df 0xa2a389c7cd0e25 0x1e9438f428b8f9a 0x1cc63d287308e3f) (w 0x1dc2025c7a50095 0x1f8437c474d8fc2 0x1c263f087088df3 0x902379c7e30de5)) (q (w 0x1f543b542418fc6 0xe3e480028e9f 0x1db2388c79d0e21 0x1e7437d476b8f3a) (w 0x1d0e3ce87428df7 0x5a217c42f002d 0xec400b43b5876a 0x1db649e80168763)))) (q (q (q (w 0x5a1d3c3a7002d 0xedc00b43b38766 0x10a62148016876f 0x5a21ac435002d) (w 0x24d400b4771918a 0x1e1e49480168f07 0x5a3c4c911002d 0x250400b478b9292)) (q (w 0x1e7649680168f37 0x5a3d2c8f9002d 0x20b400b47c99272 0x1f4649880168f9b) (w 0x5a3e9c8e1002d 0x214c00b47d5901e 0x5600a8438802f 0x10e23f0c8950871))) (q (q (w 0x4421c400b8016 0x10e645787e08023 0x1db22aac1df0aa9 0x224c1d3476d915a) (w 0xede0ef83b6874f 0x1e0a3b8c8850ee1 0x22643c34783914a 0x1e2644887888f0f)) (q (w 0x1e6a3c5c8bb0f15 0x22743ce479b9166 0x1e9644687a48f3b 0x1f323e4c8a90f91) (w 0x22843e847cd9042 0x1f4e44487d28fa3 0x5a3eac8030fa9 0x19dc5074017908e))))) (q (q (q (q (w 0x1f8e00289ac8fc3 0xe5a3f4c1e914ed 0xe5e1ba89b90ed2 0x1da60f489ef05c5) (w 0x1fc616682cb0eb5 0x200e17082e503ce 0x12742e083c70841 0x27cc3d58768901f)) (q (w 0x544a247698cee 0x20b64ca800b0022 0x1602429c7ab0ab5 0xe044dc48938d2e) (w 0x22b64f682e4912b 0x22be24e85cf083d 0x176c12d843f0e55 0x1bd2462c55b0aba))) (q (q (w 0x131426184a907b2 0x24c23e844491c3 0x260a222c5ed0776 0x256223ec66d0cde) (w 0xe5a47cc9830b42 0xd7c4dc43978692 0x120420649118592 0x82c108875a9253)) (q (w 0x24c608486f4925b 0x231632882cf1189 0x1544305820f0ae1 0x24e633084d2926b) (w 0x8c249ec20f0e51 0x3724a0c1d303a2 0xb5c4a4c4b5025a 0x1bf2079c0f302c2)))) (q (q (q (w 0x18c37e41618226 0x42417b49ad80d6 0x8243a586fd059e 0x8d40f581e5041a) (w 0xb4417b49ed846e 0x27b253bc109141f 0x242a4d6ca77135a 0x194c17b49ed8612)) (q (w 0x1c560018714958b 0x2b1e08480e10289 0x1544564c20f0ae5 0x2b361f484189597) (w 0x20b249ac6871269 0x14e44164acf889a 0x4cc2688ad18a76 0x2b4e256850d0d32))) (q (q (w 0x20b256ac0e10df5 0x13341f28ad789fe 0x2b66256850d15a2 0x2c00880150f11) (w 0x2b7610682f895b7 0x2b7e2a8860b0add 0x7440eb855b1145 0x24c6089893095c3)) (q (w 0x2782571c0750291 0x39c0b049e18262 0x5860a58ac70292 0x41426b850d15a1) (w 0x2b644ab80750292 0x17a42ac4ac7895a 0xea41d78933128e 0x2b961b883a495b3)))))) (q (q (q (q (q (w 0x20b2573c53b099d 0x37c25c4ae98a02 0x2bb602f814295d7 0x2bbe09681311289) (w 0x267a54ac1351529 0x1be43a84af18dc2 0x1c243c642af855e 0x1a541f584cc8e13)) (q (w 0x17d612d85f48ea3 0x1e361df86fd0edd 0x2aa2579c3a9004a 0x4cc503438f871e) (w 0x1bf43ba4aa98d32 0x2bde328857295eb 0x2be613e827b05e5 0x8ca57dc27d05e9))) (q (q (w 0x3ba57ec1d303a2 0x11c2b940ef8e2a 0x9fc13d8728808f 0x11e02280468e2b) (w 0x52457fc7210fbd 0x15442ac4b018d3a 0x2c1603a82329607 0x1f12583c5ff070d)) (q (w 0x17d62ed85f50e96 0x1f1633e8551008d 0x2ada584c54f0ab5 0x1d42054ab78cfa) (w 0x2c3601b83b09617 0x812587c4830819 0x8c1194b118bfe 0x5400887829627)))) (q (q (q (w 0x1ac11b4b158016 0x19f43944b1783d6 0x2c6e080878a9633 0x8da58ec73f0469) (w 0x1f7258fc14b14a2 0x22ec54c4b218efe 0x7645864a9986c6 0x2b6e48f8ada961b)) (q (w 0x2c8e37486dd1249 0x32a592c10f05f1 0x14ec248818502e6 0x5ce09880ad0022) (w 0x2c9e05984910195 0x2ca63fe85111031 0x17ca595c0150765 0x18e23e1c7430f86))) (q (q (w 0x15f2583c3a5160e 0x1e72596c6170442 0x258c00a800b0022 0x1a6454a84d0965f) (w 0xfb409a84d29663 0xf945674b338d32 0x37454884b909ee 0x2ccc4a2812f01ee)) (q (w 0x12b44df82d31662 0x13de38780a885a7 0x133a169c2d31215 0x248a598caef15a2) (w 0x2cd63688b338db2 0x8d259bc68b1279 0x19243594b3994de 0x290c1194b3b8ab6))))) (q (q (q (q (w 0x2cf62a8820f0aba 0x24f44c583f115ad 0x10943bb843b13f6 0x218c1e981610816) (w 0x22d4256851109ae 0x26042d289431326 0x8ca0b0c95700ea 0x784107893d14de)) (q (w 0x197434a82ed1316 0x16940a580df02c2 0x5864ab80751302 0x10341de83bb06d5) (w 0x44c0b0871d0efa 0x264c45a81050212 0x1d44c085a51286 0x1904462416192ae))) (q (q (w 0xbcc17b8af90452 0x1c6438b87ab134e 0x1b0435e81610292 0x16942728943116a) (w 0x14644f6868700ea 0x267c1b185150a42 0x259c59a89570d96 0x20b2114c6d11302)) (q (w 0x175c30a836b8a1a 0x1aec31c86350d4e 0x6e41d283870bfe 0x11dc24188170baf) (w 0x22dc113829b0452 0x267c1b18957132a 0x1b544cd8b350d96 0x8a6368852310fe)))) (q (q (q (w 0x26b420683bb0849 0x1c744d3873f0efa 0x1af40b081490e2e 0x250c4c988b50d82) (w 0x1d44c085a509ca 0x1464290851512ae 0x27b411485450d0e 0x1b2c4cf836312ce)) (q (w 0x8ca0b0c6d1166a 0x262c0f08229841e 0x2b1c32e869505da 0x37c08783d310fe) (w 0x1dec0a581490816 0x1e9c3d087210e82 0x1d42d284e50a8e 0x1c443e58612881b))) (q (q (w 0x82432680a90d8a 0x1bc417b8041041e 0x1cb44d387ef02fe 0xe0408781490e2e) (w 0x175c43f40418d0e 0x11e440b82c10082 0x242c20684770906 0x267c1b181610612)) (q (w 0x255c27280750d96 0x26044ca88b7044e 0x1b54368899b12ce 0x6e41d24041966a) (w 0x13cc56741618582 0x251407b80dd0972 0x133c32e83e507da 0x12b44df8aef140e)))))))) (q (q (q (q (q (q (q (w 0x12840dc8b0681bb 0x37443f440d8582 0x1b444b385150a46 0x117c2b945198082) (w 0x1a2c2a8858f127a 0xdf43ad445f841e 0x2c9417982cf05a2 0x96c2ad437d821e)) (q (w 0xdf432081e50462 0x1d9c3a087ab164a 0x1d421bec7bf0f6e 0x2c441764521895a) (w 0x195c32e84b70d76 0x20b41f284cd0832 0x267c1b1850d09fe 0x89c25689bf0d96))) (q (q (w 0x1bc40b84a100be 0x1b4459a89671336 0x262a2a2c0410daa 0x1bc22ebc58f0a42) (w 0x20b23bdc1491352 0x43c3bd47a18c2a 0x35457a83e08ef7 0x5fc0be81eb0086)) (q (w 0x1cc411985730286 0x183c39f87bb0e3e 0x1bc417e87630eca 0x43c4c58551041e) (w 0x37443f85210702 0xffc4b38943116a 0xb4c2a285d70d0e 0x10436889671302)))) (q (q (q (w 0xfac20f40d58a32 0x17fc04f40dd8b6a 0x11c423986350192 0x144456884ff0a7e) (w 0x26fc365899f0a1a 0xb044b38543095a 0x2cd402f80d50942 0x1b444cd806f102e)) (q (w 0x1b122a2c0410daa 0x160c32685d78c12 0x269c3f7820705ee 0x21fc38b83810ef6) (w 0x134c0828aef0292 0x1a5434384ad137e 0x1254416464d87d6 0x16d432647cb8916))) (q (q (w 0x1fbe365899e8c9b 0x1dec43f8ad10a1a 0x1514326898b041e 0x10428c80d505a6) (w 0x1b444b386d51336 0x6e422980ce8a8b 0x56437940cf95a2 0x14440be877310c6)) (q (w 0x15cc4cf873107c2 0xdf4365876508be 0x33c43f83810de2 0x262c2c78551041e) (w 0x205c16084a101ba 0x1ac031806f0282 0x250c4c988b500be 0x33e4b3868707fe))))) (q (q (q (q (w 0x13431b82c1010d 0x1f2c29f80dd08e2 0x2bbc365899f09fe 0x1a542da83eb09a6) (w 0x12b44df8543027a 0x56c021875a8283 0x5fc0f581e501c2 0x8cc2b9814302fa)) (q (w 0x1cfc3dd871f0e62 0xbf43b187650c22 0x21fc1c0810f0de2 0x14342888ad110c6) (w 0x154410786cb133e 0x33c0a0898b0b1e 0x35416986870a8a 0x89c59a80410a32))) (q (q (w 0x26044a18993116a 0x1b54368899b12ce 0x33e2878ae88083 0x124421780970195) (w 0x143c28081730166 0x3cc4ca88b7019e 0x248c43f88170582 0x6bc0ce81ad10c6)) (q (w 0x266c020818f034a 0x10636a86d112ce 0x12e4067c44d07a1 0x3ce00380f701ab) (w 0x244a0a0c6a90d75 0xb4e03a81738db2 0x1aea1bec7f30295 0x94c1ad85198bfe)))) (q (q (q (w 0x133402d813686b7 0x12b4079854589a2 0xee4204464d8d22 0x1c74080877d0972) (w 0x4c41e981490766 0x3cc26884cd020a 0x2c32462c691095a 0x2c1e849ad8022)) (q (w 0x2b3e36c88f4958f 0x2b5e25c844d158d 0x2ba6020830b159d 0xbca57ac7670f7d) (w 0x19324d4c1491352 0x224448985a5118a 0x10409e86d91232 0x193657482ef05a6))) (q (q (w 0x157237bc6f70e71 0x7440eb8afd1486 0x2be62c38ac2918b 0x2b6a583c5b31585) (w 0x21b429c853b0a1a 0x16cc48d820f0ef6 0x1b643658ac3124a 0x193457482d30082)) (q (w 0x14e429d8ada85a7 0x83c59c85728c9b 0x2c462c785510d16 0x1d9459cc71f0285) (w 0xb4c2728172967f 0x2946528814885a7 0xb4c5a0c6d91241 0xad412942d38daa)))))) (q (q (q (q (q (w 0xc6c1694b438576 0x118c06342d38082 0x133404b802f0166 0x140432683d115b6) (w 0x12b407f84b9089a 0x293c436880b0d22 0x6740d7818f0636 0x25e02082d3035a)) (q (w 0xb4e1f283ed1655 0x1e6a595c68b1591 0x2d164c880150022 0x13325a3c4ad137d) (w 0x8925a4c3e50a76 0x2d2e2c0857b0526 0x15525a6c4a1083d 0xbc20b45558bc6))) (q (q (w 0x3dc25c4b4f883e 0xfb420783b316a3 0x2672207cb47095a 0x24825a9c6eb0dca) (w 0x2d4e5a989250dc2 0x2d4a5aac6cb1339 0x104348869f0b96 0xcfc4a94b57812e)) (q (w 0x23d4375890892a7 0x1d9c378886c96b3 0x24d426687bf0c9a 0x248448d840f041e) (w 0x143436c89191122 0xbca207c587095a 0x103c574464d95ea 0x1a7c2e585b916ae)))) (q (q (q (w 0x25e02080970d22 0x25a207c4b50769 0x32a04bc0410636 0x2452574c2b70162) (w 0xbb204bc0970db2 0x43c4394b57896e 0x10418d809696b7 0x2c3e0388b0e8083)) (q (w 0x2d7627384e512ad 0xbe25afc44f07a1 0x1d1c37d8931042a 0x11642b74b618e92) (w 0x1014493445d88ba 0x7ca5b1c3ab0752 0xdd417941f384be 0x1a2c5b04b65821e))) (q (q (w 0x15ec2bc857c96c3 0x36400583b28af3 0x16c25c850309f2 0x334014809e96cf) (w 0x12242a640298196 0x27a5b5c53716d3 0x9a4018845302ea 0xff2018c0c7019a)) (q (w 0x1b5c46a417588d6 0x114e36688c084d3 0x23625b6c5f90c71 0x179c2ac4b6f8d8e) (w 0x289c04a4b718aa2 0x2dce03c83b4944f 0x134c268846b07f1 0x2dde34884b516eb))))) (q (q (q (q (w 0x158a5bcc3651341 0x158a5bdc5fb03fa 0x1e3c2624b7d8aa6 0x2e0623b863496ff) (w 0xf5c2614b838bce 0x16bc2a98578970b 0x45437e4b878d1e 0x1e1421288e10216)) (q (w 0x27564ea857291c3 0x2a0e3c789fb1505 0x156a5c4c49d0c71 0x15322c4c5510b12) (w 0x45c2634b8b893a 0x2e3e4d387d6971b 0x5125c8c5530cd5 0x2e560d28b9381d2))) (q (q (w 0x173449b8ac91185 0x1014240893f0b66 0xebc1d483ab0b0e 0x2142202c7bb0efa) (w 0xf9c2bd4b978692 0x2e6e369890e9733 0xe9a5cec505128d 0x12345cfc0150016)) (q (w 0x2e8e368892e9743 0x251a5d2c69509a5 0x80a5d3c5050d8e 0x1a542764ba984de) (w 0xebc1d58ac889db 0x2e8624b8ba09593 0x24ba5d5c3c70971 0xea45124bad8db2)))) (q (q (q (w 0x29cc3d94a25875e 0x2ebe247854c94e7 0xb9c5d8c7050f65 0x134423584d29767) (w 0x2ede34884d0976b 0x2ee63e7875305c9 0x2eee164810f05ed 0x2b225dec44d0971)) (q (w 0x2e825dfc68b0b36 0x19cc56c4ba19276 0xc944874bc19266 0x2f162d9869e9787) (w 0x16bc5054bc78d1e 0xeac08b84ca9793 0xe045dd4bcb875a 0x2f3e5058936979b))) (q (q (w 0x2f46074850710a1 0x2ece51281e91765 0x13425e9c4ad0999 0x243a5eac4cd00b6) (w 0x16bc49b4bd78dae 0x2f6e4fd8ade97b3 0x4c41f9c3f3099d 0x1a442568bd497bb)) (q (w 0x2f86398876497bf 0x133c23284b30021 0x1a4420f89f109a6 0x158a027c04f00b2) (w 0x26945c64be38bee 0x16a403a84e10812 0xc7418f88c31056 0x1a341d483ad0756))))))) (q (q (q (q (q (q (w 0x2f960388148934b 0x29525f3c6d7127d 0x20ac46184dd041e 0xc6c192832311be) (w 0x243a52ac3ad0756 0x2e3252aca550db2 0x1a341d683ab09ba 0xb2433a82e497d3)) (q (w 0x2fb62d5869c97d7 0x2f860be8be105ed 0xb925f7c53513c1 0x445d04bf18592) (w 0x2fce2d1869c9743 0x13b25fac6810d39 0x445cf4bf7895a 0x5062fb8140973f))) (q (q (w 0x2e86246893b1741 0x2e7a5f9c68117e5 0x1b344a34b9f9276 0x49c1f94bf98a0a) (w 0x2fee2588baa87e7 0x2ff62978533173d 0x1d7a5ffc3e7082d 0x284444a4c018e8a)) (q (w 0x71c2a64a118236 0x249c5df89369807 0x24ca602c5cb0b66 0x1a2c5644bd997b2) (w 0x243c3718b9c9593 0x70c1944c078636 0x2f0c4154c09837e 0x141c42880e90692)))) (q (q (q (w 0x1ecc5d9870505c6 0xb24517867703d2 0x249c4998c0711be 0x2b2449b85b90b5e) (w 0x250c47b83af0752 0x2ece2c389fb174e 0x24dc499868b15bd 0x2ecc46185bb0b8e)) (q (w 0x2e9c4a188f70756 0xbda56fc58713f6 0x45c5d9c2c906ee 0xc8c41588df121e) (w 0x230c5e1c327063a 0x24dc3058577041e 0x19e4348868f1256 0x1a7c2bbc3af0756))) (q (q (w 0x269c4fd8adf180f 0x2b7e5d3894311ee 0x302e5d38a0b1285 0x1d143b387b70aed) (w 0xeb433a86a10caa 0x2e742bbc2c9075e 0x250c34f88f70d16 0x302e6058937174e)) (q (w 0x303646f831b17ad 0x302e5d389431816 0x2b64172850b172d 0x243c499867717a2) (w 0xc9c19185c71056 0x250c56f87a90ea6 0xb246058587174e 0x2a7c4954ad991ee))))) (q (q (q (q (w 0x20ac4378117037a 0x288417c83250702 0x230c36b820f121e 0x2e9c4a182c915b2) (w 0x182c2b787bf0ece 0x1a2c1d58c0b0b0e 0x250c60683af11ee 0x4dc5db4ad9974e)) (q (w 0x2f7c25680f30376 0x15342038485101a 0x24ac4158bfd00ea 0x28bc46f89a5063e) (w 0x16ec49389331186 0x2b6449b85b90b5e 0x1ddc3d48c0b0b0e 0xebc1d483ab15be))) (q (q (w 0x140c5d3894311ee 0x2696508886e890b 0x14541d683ab0a62 0x2e7c29b89a49423) (w 0x14541d683ab1422 0xbca1d6cbfd1256 0x1e543b389a586ee 0x243c10781171796)) (q (w 0xc7c18d88c31056 0x24ac1d688df063a 0xeb6345851517fa 0xc6c508cbf9121d) (w 0x2c940878b3e95b3 0x203443780e900de 0x83c0e481bd10a2 0x1a2c46183291812)))) (q (q (q (w 0x23dc46f82c9031e 0xc8c50848519056 0x21465d3894310a2 0x250c42883251421) (w 0xeb42a68ad9174e 0x121449f8bc7126e 0x23dc5d389430a06 0x12161398604875b)) (q (w 0x81c49b8a8d1781 0x1eac4fd8235177e 0x1e043bc87770e82 0x16a41568073080e) (w 0x118c49f8927101a 0x2e7c5d08489091e 0x1abc23b83a90756 0x2e9c4a183ad09f2))) (q (q (w 0x1a7a156cb9d11ee 0x101e5d389430b9a 0x101c1918be7121d 0xab44618ba71286) (w 0x1dde5ed8776880f 0x2d8c27083271055 0x164c2b787bd0efe 0x19e41d783ab07fe)) (q (w 0x24dc30586911256 0x13ec4a347818d1e 0x122446f8b9f0aee 0x23dc3c08927063a) (w 0xab446183ad08ee 0x2e9c4a184070cf2 0x24fc27c8ba0855b 0xeb422483ad055a)))))) (q (q (q (q (q (w 0x2efc5178bd8855b 0xc9c18f88c311be 0x12045b184e51056 0x23dc1d783a907fe) (w 0x1df42c382ad125e 0x24da1d6c7bb0f5e 0x17442dc88c31592 0x23dc3dd83ad124e)) (q (w 0x19dc51243ad8b0e 0x20ac5f48040880f 0xab449788f7063e 0x1eac20388df09f7) (w 0x24dc4998ac90f6e 0x17442dc85c51186 0xeb43c8858711ee 0xeb43c884fa880f))) (q (q (w 0x268c18f882a875b 0x24dc5df87bd0efe 0x23dc1d583ad0b5e 0xab44978407124e) (w 0x13ee1928bd6875b 0x15de3bf89a31056 0x249c1d58bbf0f7a 0x23dc156892f080e)) (q (w 0x28bc2bb87b08f03 0x1e0449b85af1266 0xea41d583ad11be 0x24bc2038927075e) (w 0x1ddc5b143ad855a 0xeac193882b09ca 0x101c49384810b0e 0x171c49982ad125e)))) (q (q (q (w 0x230c2dd89370d16 0x301c1d6c8f7075a 0x1e443b387bb11ee 0x13ec4158be90f2a) (w 0xebe47b82ad125e 0xebc203cac31255 0xd2c17143ad875a 0x120625a84ec875f)) (q (w 0x1a445a5804f0b01 0x13e2a985b907d6 0x24fc27dc5cb1585 0x1a3c49b4577875a) (w 0x24bc47b869f14aa 0x15dc49585cb055a 0x2eb22bbc3ad127e 0x1dde192890f055a))) (q (q (w 0x2fa43ca87671785 0x24bc3bb882b0d1a 0x2f3a3c0c8f7055a 0x10143c088c3177e) (w 0x1a345f487910f76 0x1ddc41584e511ee 0xab44978577124e 0x4ec6024405880e)) (q (w 0xeac03a84050b0e 0xeb449f88f70752 0x249c3bb882b09ca 0x4ee156892f0aee) (w 0x4ec46185cd0809 0x18c209dc3ad127e 0x2e8a1d4c63908ce 0x4ee09d8943055a))))) (q (q (q (q (w 0x1704156c3c7082d 0x18c21d6c3e50916 0x119420c44058c32 0x101e09384cf00f2) (w 0x13422bbc3f90999 0x19942b047778966 0x15945d485608f03 0x1082406c6650f63)) (q (w 0x3c45fd4851893a 0x23de3ec869c90df 0x4ea493c699060d 0xc5409d4933861e) (w 0x250c4998b9a926f 0x1eac47b4933926e 0x1f603e841891ef 0x266c49186e3133d))) (q (q (w 0x23d408b89dc926f 0x268e4da82f8927f 0x133c26883f5081d 0x1441fe440f8d2a) (w 0x284620b842108da 0x15f42bf869507ed 0xdec1bf872a944b 0x295601b8202945f)) (q (w 0x158c564c56104da 0x67e0d7819e95b3 0x2b7e320863b05ed 0x2c00880150f99) (w 0x3dc37f4b639076 0xcec0b246ff8962 0x122424980108677 0x2e6e338869c972f)))) (q (q (q (w 0x1a345cec9b505ed 0x2e7e3c789a7022e 0x3a45d0c51110c1 0x26440058b449747) (w 0x2e9e0c88b92968b 0x6123f8c7f105c9 0x27444534ba98676 0xc2c44586790d16)) (q (w 0x2eb64d38a0893a3 0xaac4a08bbf8e72 0x74c2c385cb1162 0x2d344004bc183aa) (w 0xaa402f83d31162 0x25041198573126a 0x163c3b1873f0f76 0x1a7c34788a71412))) (q (q (w 0x7540e989d11782 0xc6c44781d703a2 0xc74441830b1116 0x7440ea83ae9003) (w 0x2bfc34e43af8cea 0x29bc2b849d1828a 0x2f0637188b0969b 0x74c34483d70ae5)) (q (w 0x290c5704bc383ae 0xaac33985e91282 0x16ec2d788831146 0x74c5824a438b0e) (w 0x1b1c45a4b0583a2 0x2f3e36f888e9797 0x22d25e8c6d11169 0x52a5ebc30b0da6))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c45c4aff95fe 0x2f6e037814a97b3 0x2f5e5eb8309111d 0x2f9e3b187bb0ae1) (w 0x2fa644b85cb1161 0x2eaa5fcc11705f1 0x51406f869f0cb6 0x45c17c87650e3e)) (q (w 0x6bc0ea81d309ba 0xc7c40f831b111e 0x200445188a70d16 0x2f5c4458505113e) (w 0x2ff6561889a9003 0x2efc11948019002 0x200444b859b00ea 0x7440ea81d3114e))) (q (q (w 0xc6c447831f103e 0x2f5c445831d1106 0x188c2b848019416 0x16e42e588a71162) (w 0x8cc4a08075112e 0xbe43b1873f0f76 0x7440ea81d3022e 0x161c18e888303ae)) (q (w 0x2f5c445868d1002 0x2efc18f881e977f 0x30163058570977f 0x25c2df86eb1161) (w 0xc7c18d881f111e 0xc744418801177e 0x2eaa04bc505113e 0x18fc2624801895a)))) (q (q (q (w 0x1414368889e977f 0x25e04b88b5180f 0x22e418d86e5111d 0x290c4584c09812e) (w 0x1a7c18d85b3111e 0x222c33c868b114e 0x290e04b88b917ae 0x2eb60ea81d31759)) (q (w 0x250403a82ab17d1 0x2eb439c823317d3 0x7440e9869f0b0e 0x220c3488bd71116) (w 0x207c18d888f063a 0x2d3457e4bad863e 0x220c45380750c16 0x75c0e985c70b5e))) (q (q (w 0xbac5d54b4d8b0e 0x163c44b88a31426 0x279444b4c0b8b36 0x2bf45e183d300be) (w 0x1b5c4588c0b0ae6 0x196432d868f114e 0xc7444181d70d3e 0x1eec39f831b111e)) (q (w 0x207c08b82f90ec6 0x290c5d6889b063e 0x7540e98bd71116 0x161c5f48afc93cb) (w 0xbe43b1873f13ca 0x220c447881f022e 0x74c18e831b063e 0x290c5eb888b03aa))))) (q (q (q (q (w 0x227a4f2cbad1136 0x227a4f2c9e51812 0x25c5ec4a438dc2 0x289204bc9e5116a) (w 0x52a4f2c57f08c6 0x1b2c44f4a258342 0xb8c1a888450a0e 0x221c33a89f303a2)) (q (w 0x22c257ec1d5012e 0x17344518ae10bd2 0x221c33a85870b8e 0xc445e54ae1812e) (w 0x172c5828896975b 0x1b8c458869f0b0e 0x22d418986931106 0x1cec5d6888f0dbe))) (q (q (w 0x2fe44454bad95fa 0x1d7c0ea81d3175a 0x288c4474bad95fa 0x1d7c4458097110e) (w 0x2f2a57ec1d315fa 0x2eb440f8afd064a 0xc3c5e788b495fb 0x2eb440f8afd062a)) (q (w 0x2eb6225856095fb 0x2f0e0ea81d317f1 0x2f3e57e85051171 0x3a45ebc5111089) (w 0x1474262863f05ce 0x25c44381d103aa 0x1e4c26e8afd1172 0x45c3af876513e6)))) (q (q (q (w 0xc94445881f1786 0x2f0e5e7889f0622 0x223c5e786d9113d 0x141444f4bc39786) (w 0x2f66193881e979f 0x22e25f4c325111d 0x2f0c45a8afd180e 0x1a2c44548b58d0a)) (q (w 0x207c20083150ae6 0x1ebc1198b050aba 0x1d4c3ab89fb0e7e 0x19dc0eb81d103a6) (w 0x2f5a57ec097110e 0xebc17188b90692 0x225c453867715fa 0x16fc2e585b31146))) (q (q (w 0x7440ea8ac30b0e 0x22d444d8097110e 0x2f0e2e68ac2875f 0x22d444d83af1106) (w 0x22d45e1889a875f 0xb9c1dc8aea97af 0x1d433b8afd118a 0x207c4518897114e)) (q (w 0x161c2df85cb0b66 0x220c2568ac3064a 0x7541d7888f17ae 0x226c04b888703a2) (w 0x290c45c43af916a 0x3a442285110a0e 0xebc4588097110e 0x17145a68896918b)))))) (q (q (q (q (q (w 0xb9c31d86771146 0x7440ea8ac3118a 0xebc45888b51136 0x24f2462c097110e) (w 0x19dc2c4868b0c42 0x16e444588a3114e 0x74456183110b8a 0x22d444d8097110e)) (q (w 0xebc45882ab111e 0x27ec4a08b05112e 0x1d5c3d7873f0ea6 0xc145464621918a) (w 0x229c5fb83eb009e 0x16a42ca88a3112e 0x22ac11386210b3e 0xebc45888b51136))) (q (q (w 0x22d457c889a809f 0x222e45a8bfc8c43 0x22e428286d5113d 0x15c43db87ab15c2) (w 0x16ec453860b0d06 0x13c44186211116 0xebc45881d703a6 0x3012310cbd9009f)) (q (w 0x16bc17188a70c76 0x1cfc45189fb0eae 0xd244a087e10e72 0x220c192888f0556) (w 0x74c28888450c42 0x221c0eb81d103aa 0x207c1d788b1012e 0x2f0204bc587009e)))) (q (q (q (w 0x2fa404b88b9075e 0x226c561804f103e 0x484240404f916a 0x18e4233861a812f) (w 0x128c54f41d18c62 0x2f3c0278bd083a7 0x75e251854c83ab 0x2f2a0eac1d51171)) (q (w 0x20aa027c1d5009e 0x12b45db41d59266 0xebe2c58ab68557 0x1f12240c58b1631) (w 0x1a3c2bc46218b16 0x1f163378bf28af3 0x24d23f0c69113bd 0x6541cb481f8b2a))) (q (q (w 0x20ae2728b0e872f 0x2e32422c00d16ed 0x1a2454148838d1a 0x1fa633b87e8910f) (w 0x268a445c58f1679 0x19642c1488f8d1a 0x163c59b457f8afe 0x3ce25880f28b07)) (q (w 0x225e2cc85a312f1 0x15440f486770ab9 0x13c0738ad49137 0x228e00a89ac913f) (w 0x229e54b8a17105d 0x19f42c588f71135 0x19c44568b9a9157 0x34c023875a915b))))) (q (q (q (q (w 0xb9c171827d0662 0x1c1451082f90462 0x1a2c16487670e82 0xb8a3adc04f041e) (w 0x1c143ad823104b2 0x1d6e10782c90e82 0x1c5414386f70461 0x160c107868b0b1e)) (q (w 0x11c06986fa8def 0xb9c2ae82f9004a 0x1ce44f987ab134e 0x4ec16486770e76) (w 0x7a4345855105de 0x11e027820f0b1e 0x1c143ad801b05cd 0x1d6e177813b0592))) (q (q (w 0x7c200843f077d 0x1d6c3d9855d0ab6 0x1d243b580470466 0x83c2c785730cee) (w 0xb2437b85510d16 0x13c2c185dd03d2 0x1a9425586548ed7 0x1e143a783be8957)) (q (w 0x12ac3c64655887e 0x10fc12d876b0caa 0x1ecc2ae855b0802 0xbbc09d86770eb6) (w 0x8c42c185dd08be 0x163c2b98233007e 0x13c2a8868b041e 0x12ae0f882e68803)))) (q (q (q (w 0x177610880630465 0xaf62ff82bd0c71 0x15e232ac20f05f1 0x141448b46a58c2a) (w 0x1d6e18f88290082 0x191408b830b11e9 0x141448b8a4f0a3a 0x16fc3ad83d70a22)) (q (w 0x244c03a85b31236 0x20a42e688c10b96 0x1d6c18f882909c2 0x16fc2e588c11226) (w 0x13fc56d475b8b9a 0x81c2bf86150a1a 0x1c5c4d3878f111e 0x19140a4891b07a6))) (q (q (w 0x144452780750e02 0x141448b84dd0a3a 0x23d45618915022e 0x223a3c6c75b0616) (w 0xbb2447c9a70f1e 0x18bc5d582050d72 0x107c405846d057a 0x51402f806f01be)) (q (w 0x83c44787170292 0x2b6c4df891b0916 0x13fc32d865d0d1e 0x1e34489869f0a1a) (w 0x14742888a4f1182 0x45c282891709ba 0x23d44148ac3122a 0xc7c18e875b0616))))))) (q (q (q (q (q (q (w 0x156c14d8b82840b 0x1df43d782370816 0x2ec42ae475b8e7e 0xbd23c6c67705ce) (w 0x15c2458c3310666 0x9f613f827d1436 0x9fe33f86891315 0x232a2b7c3d70add)) (q (w 0x22d647f896d0b06 0x51a45cc5510add 0x1b1c4ce48c5822e 0x1b444b548f78d9e) (w 0x24d64be8b149267 0x2bca49ec03d042d 0x13c0a5814901a6 0x250608584c481a7))) (q (q (w 0x268e34483d7098d 0x26b608c82d105f1 0x1f5a0fbc25703ed 0x138c08b87c5111e) (w 0x148c28e887293bf 0x1b9e373899c90e7 0x1b9a50bca891335 0x1a0447e46e78dba)) (q (w 0x1a344b34a1b8cfe 0x25ca50dca1b1216 0x1b1c4bb4a438d9e 0x1fa63d587e89507) (w 0x2ade0268051099d 0x2a3e34a83eb151d 0x2b561c0811b05e5 0xf8a03ec3c900f9)))) (q (q (q (w 0x14a439543e38eea 0x2a3bac04f0a4a 0x2a8a570c499091e 0x13c5434aa3809e) (w 0x29602780a4950f 0x200a559c04f1565 0x13c4964803809e 0x1bbe02786ee925b)) (q (w 0x1bca001c04f0005 0x13c37e46f3809e 0x1bd602786f48dfb 0x1d2237dc04f0df5) (w 0x13c3a54749809e 0x1d1e02787468e97 0x90237cc04f0df1 0x13c3954241809e))) (q (q (w 0xabe02782ae8e57 0x3ba575c04f15e5 0x13c2fa40ef809e 0x24c602789308beb) (w 0x2382579c04f16c1 0x13c51748e1809e 0x13e02787f0945f 0x240a3f8cac31191)) (q (w 0xf2420e4af98d1e 0x1bec39b821895fb 0x2c16278853e8e6f 0x2fdc1f583050afd) (w 0x25740f488c8961f 0x2c3e2dc8b0e962b 0x18ce13782670c65 0x1de03b86ef0e15))))) (q (q (q (q (w 0x1c2e36b86d912e5 0x5400580110fa1 0x1bf42124b1992e2 0xbe43288570966f) (w 0x1f5c3b38b3d93f6 0x7a41734b4d8fbe 0xac224841896c3 0x210a5bbc3c3177a)) (q (w 0x22b25c1c1990342 0x1b244cc4b8d8cf6 0x1a3408b82f69763 0x4442624bb78592) (w 0x16125e0c6850a56 0x179435d4585844a 0x1b1c4cc4bcb8bbe 0x2f460f48236979f))) (q (q (w 0x17842be805d0af5 0x2f2c5e7405d8bc6 0x83c5104bcf932a 0x29361078a4c97af) (w 0x15842b1831b14a9 0x178c2ef82490b7e 0x2fa60cc814897b3 0x2f3e5ec839d179d)) (q (w 0x1a445ef84ad0aed 0x2f3c36489908aef 0x1b5458c4bd992fa 0x10dc219842d17e7) (w 0x2f644cc8bf98a0a 0x2f3e4be8bcf1322 0x8d25ecc20f13bd 0x14144cc4bfd841e)))) (q (q (q (w 0x25c4603c6c7180b 0x2c62605c6d11813 0xd143a44c0d8da2 0x156c02386f704c2) (w 0x27cc3d589fb05c6 0x7a4118873b0e72 0x83c16489990cee 0xc6c4838bcb11da)) (q (w 0x176414d8311073a 0x234c5e7858f0aa2 0xdec130876a808f 0x1a0c1648bd705c6) (w 0x1ce44fd89a713e6 0x7a439d87ab0ab6 0x265237bc58f0aa2 0x156a023cc0b008e))) (q (q (w 0x2a645e54a7394e6 0x2e9a54cc24d1332 0x1bdc1184bcf8e3e 0xafc5fc89909817) (w 0x19aa5fcc0471332 0x178c2f284ad0d32 0x26443648bf88bcb 0x28da023c047057e)) (q (w 0x2f2c5d84a378622 0x283411b4bb1873a 0x16cc5d8899097f3 0x28da5d8c047130e) (w 0x17845d8857d00ba 0x11c4c3868f0bc6 0x28de08b888e808f 0xf8a5d8c1170985)))))) (q (q (q (q (q (w 0x301c4ca43e38dfa 0x11c4ca8c0d008e 0x11e2168433086e 0x1582216c02f07a1) (w 0x924219c56314aa 0x159a21bc5e30bbe 0x4642624c07879e 0x11c369891e981f)) (q (w 0x15f2609c9951823 0x178c2f085bb0472 0x15e211ccc130d1e 0x304c11c82c50b66) (w 0x178c12685e10492 0xd2c5574239808e 0x2b144414aaf867e 0x1f7c3b38117158b))) (q (q (w 0x2652609c7d70f1e 0x9842ad4c158da6 0x1b644b8425d84ba 0x2f2c285836e982f) (w 0x1b344b88999063a 0x247c12882490db2 0x9460238c11132a 0x83c0f486771815)) (q (w 0x128c60b436f8b1e 0xb0c2ef85e10c5e 0x247c1268249058a 0xb344964c0b808e) (w 0x1a4c34f4c118596 0x9461288c0a982f 0xbd25bcc3d716f1 0x183c4704af795ee)))) (q (q (q (w 0x22e425383bd0776 0x1eac4fd84c10aba 0x1d6c39d87390f22 0x1d433b81e9046e) (w 0xc54185883b11da 0xa6c49d85d90bc2 0x154446986830b0e 0x1f6c1eb85bf12fa)) (q (w 0x11c12482c50c3a 0x8e44c38251049a 0x1d418f883a8bb3 0xa6c1b78b1111da) (w 0x21ea3adc239130e 0x1454295854d0376 0xc5441d84e10bb2 0xb0c469875b120e))) (q (q (w 0xf5c2df897d0c5a 0x924162861d0fb6 0x261c128824d008e 0x1b6448f42c38472) (w 0xb0c4b885d9808e 0xdbc18a89068587 0x261c14d831f11da 0x16fc4be88d30472)) (q (w 0x9441268249058a 0xb1c171462d808e 0x1cec4f98aaf0bca 0x19dc0f48907046e) (w 0x8e44c3829b06de 0x258c2df897d0b0e 0x20ec03a891f0586 0x18743ed88d30c5a))))) (q (q (q (q (w 0x9340238249058a 0x4144fc45e584a2 0x269c52682f310f6 0x2c4411a83d30e72) (w 0xc2c483820f06ee 0x20ec03a85e511da 0x258c2ec89710c5a 0x16fc3ed897d0586)) (q (w 0x92446982c50c3a 0x11c48f829b049a 0x9442c38239130e 0x173436b89908473) (w 0x944023891f0472 0x92603a82368473 0x11c48f82391829 0x1e3c4fd8b78808f))) (q (q (w 0x28ac53787288473 0x15f402e822484a3 0x207c4c3805d8d1e 0x7a4170875313f6) (w 0x20ec42f897d01d2 0xda4476843711a6 0x93454c8323064a 0x11c31889910bc6)) (q (w 0x305c48385df0bc2 0xb0e4cc8bcb067e 0x264416186d7123d 0x177c2f080470c62) (w 0x9342f0805c8587 0x27ec2c1405d8bc6 0x162453986230f52 0x25f40f485e90aa2)))) (q (q (q (w 0x261c1078595086e 0x23b4469867500ba 0x176483831b0646 0xb0c02e86e3123d) (w 0x178402386311322 0x268a023cc170bbe 0x275c171405d8f1e 0x7a433b82e2849b)) (q (w 0x83c37b8a628587 0xc4447689070cee 0x15c1fc42c58636 0x7a433b824c886f) (w 0x234c16287da849b 0x25f42d989870b9a 0xb1602389910b7e 0x1b342c4cc0512e1))) (q (q (w 0x1d4162891f0db2 0x26442e688d30fb6 0xb2412642c5808e 0xddc3458bd7155e) (w 0xc7c48f890711da 0xb1441d8325062a 0x16fc469898712fa 0x11c4c885cd0b66)) (q (w 0x1b543648588808f 0x1b444ca4047808e 0x24c43a3424d808e 0x162601a8202858b) (w 0x102a2ecc51d1761 0x7cc2ac45df9642 0xb2c17141f38aba 0x178e37c87c08bc3)))))))) (q (q (q (q (q (q (q (w 0x8da2f2c92d0ae5 0x121a311c1e50546 0x4ac53544878e12 0x1bd2095c4b105b6) (w 0xb9a16dc747041a 0x45437e462d936a 0x90439a47098216 0x30244ca42198432)) (q (w 0x128c31a4047808e 0x192632485708eb7 0x86a023c24d008d 0x936119823704f6) (w 0x1f060d981c310e9 0x7de11981f70469 0x1f6e0f4834905c1 0x20ee2da849d082d))) (q (q (w 0x1e2a42fc2cf0e91 0x6c589487b80f2 0x93639a824c91a7 0xb8214fc29f0e8d) (w 0x7d2476c1e304b2 0x7d60f482c903c6 0x241e36986c71249 0x247e426836911e9)) (q (w 0x15a214fc2a5053d 0x1782498c5f70b82 0x1ae42b345e1868a 0x2ae14280aa9277) (w 0xa1617a83370f9d 0x8d23e7c51f1101 0xd34170496380be 0x83c2ba497183c6)))) (q (q (q (w 0x261e236862e92fb 0x15824c8c65f0ac1 0x16b42b049958cb2 0x46608c8a0e9333) (w 0x1bf4013801f0465 0x180c1014a0f935a 0x26662a9899894d7 0x1f8a129c04704a5)) (q (w 0x11c50247e3808e 0xe1e0238386940b 0xdb24f3c04713cd 0x11c50e436d808e) (w 0xd560238354943b 0x28d21abc04706ad 0x11c3da4a35808e 0x2e023800a8f6b))) (q (q (w 0x52008c0470021 0x11c2064015808e 0xd6e023835a881b 0x2b1a54cc04715ad) (w 0x11c5a14aaf808e 0x2b5e0238b66958f 0x2e5a169c04705a5 0x11c5704b13808e)) (q (w 0x11e02388a295c3 0x2072142c2cf0509 0x228e4e78833037a 0x1e92590c00b0fa5) (w 0x1e2a5a1c00b002a 0x2c4c0058b67802a 0x1f225cbc4930912 0x2ec600580150022))))) (q (q (q (q (w 0x2f2e49081b310c1 0x75a602c0830831 0x6f442141d78392 0x2c823e0c7c110b2) (w 0x302600a8b218022 0x302e00580150ee1 0x62a60ac5510ab5 0x2e609180b91752)) (q (w 0x48e005801116cd 0x2e225b3c5510ab9 0xae41294ba98b9e 0x4445d342b98562) (w 0x30660de886a982f 0x19fc088819113a1 0x5400880169837 0x1a8c2774c1d8016))) (q (q (w 0x12742e7863689df 0x302e0088c0a8d47 0x94a5a1c0111685 0x306447f4c1f870a) (w 0x173c50886a29833 0xe2460f4c21857e 0x26462fb8990983f 0xe92611c48b0c35)) (q (w 0x7e45254c25958e 0x27564ea88829497 0x20b2613c1170289 0x186431a4c298a6e) (w 0x30b630285689857 0x15c630682130ae1 0x183627e85090029 0x2b7a617c57f1315)))) (q (q (q (w 0x1c62618c7950ece 0x1b244b9485390a6 0x2c8261ac9771867 0xff2306c4fd0c1a) (w 0x2c8620e842108c6 0x51261bc6590ac9 0x178c2f94c398eaa 0x17ce24a86388bc7)) (q (w 0x30ee344868d1205 0x30f61ef83dd166d 0x101261fc0b30199 0xd761ae836d0572) (w 0xd740a082b90751 0x28c21aec5c30bee 0x120c205436d86e2 0x3106189813a9463))) (q (q (w 0x7d2621c9fb0801 0x28e426241f583ce 0x1ea43a08c429473 0x15440f4855b0f66) (w 0x269c1424c438592 0x28f60d68a3c850b 0x200a0d6c1ad17b5 0xc4446d480392e2)) (q (w 0x171434f4bdb8636 0x15be344856e988b 0xb9a623c6150afd 0x1d540a34c4983ea) (w 0xd9c1b18a549897 0x17dc55685610ac6 0x196432b8835107a 0x31360de886694ab)))))) (q (q (q (q (q (w 0x2372136c26d0405 0x185431b4c4f840a 0x1584535856498a3 0xf2c100856494d7) (w 0x314e02c85808797 0xf14023848b0c71 0x158c2b086a7158e 0x232c2d1896a808f)) (q (w 0x50432f804698ab 0x2604023c5f7155a 0x22dc2ca858f1336 0x24c5594c578b0e) (w 0x68458f4ab382e2 0x1bc5124c5980de 0x11e2e0804698b7 0x190431e8be705f1))) (q (q (w 0x2f9e023896a8c7b 0xe9262ec973129a 0x44460c4c5f831e 0x63c5724c61822e) (w 0x318e3aa82e095cb 0x311a632c141158d 0x122c6284c4787ce 0x1a9632f86a498a3)) (q (w 0x319e2d985b512ad 0x2e6215bc2b71509 0xa343184a858c2a 0x30562c78c149733) (w 0xa4c5cc4c698f5e 0x196456c8aac8527 0x2b662df85f70cae 0x158a5ccc1a310b1)))) (q (q (q (w 0x1792133c43304ce 0x15fa2f2c2cd0596 0x2cb41294c6b840e 0x2df2636c65f0d52) (w 0x274c4aa4b7d8b5a 0x28a651484c498df 0x2afa638c0630291 0xee45354abf8d12)) (q (w 0x31d65cf871698e7 0x311a63bc1e305c5 0x163c44d4c478b6a 0x26b634689ac9137) (w 0x4625fac67117e9 0x1a1c5d941198d1a 0x2fc63388bf09767 0x2a12596c6971659))) (q (q (w 0x96c2fa4a858b6a 0x22ae33788aa8beb 0x22e2255c6770955 0x138c46248b98d12) (w 0x2ff62cc8bfc98f3 0x2f5a5f6c67117d9 0xeac1f14bd78d16 0x25f6345897c87c7)) (q (w 0x15c22ecc4dd0bb1 0x1a2411c45718d16 0x304e3468c128473 0x30f205cc00d0171) (w 0x1a2c31e43ab8756 0x9f6109827c8c7b 0x9425bcc68916f1 0x3a460d42518b1e))))) (q (q (q (q (w 0x30f62c78c429837 0x100251cc68d1471 0x1384470440183d2 0x22e62c688b891c3) (w 0x2e237bc6770ded 0x1a2c13e40b98862 0x306e2718c1a84fb 0x30f2621c67b1735)) (q (w 0x1d44624c3d8cee 0x31ee0db8b6a918b 0x262211cc2070471 0x18da63ec5a90b36) (w 0x1d5a63fc48b0c32 0xdc45eb4c6998d2 0x320e4eb8bd69903 0x32164fd873f0801))) (q (q (w 0x1edc17c84bd12f9 0x15ca643c20f0ebe 0x1d7c3db82f3097a 0x14c461444bd8d12) (w 0x322603c841e9853 0x512645caf50ae5 0x1c1c38b4c8d8346 0x314414682248e0f)) (q (w 0x132a647c5b5188e 0x6bc40d4c9187be 0x194452941a98352 0x275608b868d13aa) (w 0x1936107864d103d 0x2b5240fc6090b05 0x1a34295811b1452 0x1d9c3dd8af69453)))) (q (q (q (w 0x233a3c8c7950f22 0x225e44b88cd0b16 0x2bde465859912d9 0x2b262a98ac916f9) (w 0x20da4f1c9e312d9 0xeda649c8350b16 0x325600880150016 0x325e2da869f116d)) (q (w 0x51264cc69f107d 0x42e254810b135e 0x266a3f4c9f30fd1 0x143460549af8d3e) (w 0xf343d04c9b89fe 0x1584133863109fe 0x99e2a985ad0bee 0x1c5c4f9878f0c59))) (q (q (w 0x14144ba462d8e32 0x327628888468f43 0x327e29b80b30315 0x32862a985b11425) (w 0x2cc0c584650199 0xdae27f836a9947 0x307627f850d1839 0x32961a1834d0e91)) (q (w 0x13e17081ed009d 0x7c425583bd13dd 0x329e22383d093df 0xb92654c01f0ab9) (w 0x12a439b4cab8596 0x2e7c44784c506fe 0xbbc09d868d0f1e 0x19dc5b04cad822e))))))) (q (q (q (q (q (q (w 0x1c5c4d38bb296c3 0x12a46244caf822e 0x14741bd84c50c7e 0xbe410682ef0276) (w 0x2edc624c2c90d1a 0x1c5c4f989a70f1e 0x13744c981170e32 0x10240028c729963)) (q (w 0xf4c23683f70b52 0x2f1c54689af0afa 0x1a3c4b585530b5e 0x274c4a649af87fe) (w 0x2af62718abc951b 0x10e400880150761 0xf8a639c3cf079a 0x1bcc1264cb3807e))) (q (q (w 0x45608a8c70849b 0x1762638c51110b1 0x1e3c4478cad0092 0x130a65ac51d022e) (w 0x45c4478cad0092 0x1c5c0a44cad8f1e 0x131c28d8cb2996f 0x45c52b451b898a)) (q (w 0x13fc2868c0894af 0x32e625384c49967 0x2882607c4a9181d 0x1f4265dc37f0412) (w 0x31a65ec0f101f6 0x119c00840ad815a 0x47456e40c7888e 0x32fe0f4855a95bb)))) (q (q (q (w 0x330607280ed0df5 0x3292506ca0d05c1 0xb241614cc19982 0x31be5e38c6e9987) (w 0x32261f38c89191d 0x331627f836b0f96 0x319c4ee8227061e 0x20fc4cd89571246)) (q (w 0x137436c86d518de 0x1daa637c4d909b6 0x31fc1b549fd93fa 0x321c35f84bc998f) (w 0x163c2a882c313e6 0x1ed2643c20f0592 0x11c1ac8ac7198e 0x2d82663c5c1116e))) (q (q (w 0x1c1465d8add1982 0xd0c3b587bf0ece 0x321c12c851110c6 0x264c48582c906de) (w 0x1ae41d08c2a9993 0xc3c66443a18f6a 0x248c4ee8cc71302 0x137441f81d50db2)) (q (w 0x136c4c584d912ae 0x266a0eacc6f04fe 0x136c0ea827f8daa 0x332636a88d483ab) (w 0x332e41e83251241 0x1c2c26e81d50daa 0x1eac60a4ccd8a86 0x1dac35d87b70bce))))) (q (q (q (q (w 0x321c1a68343067e 0x2464427867703d2 0xc94288891b11ea 0x33464fd876a999f) (w 0x206c60a834313f9 0xcfc35d85110bce 0x19dc1b78c8704b2 0x20a450a8a55104e)) (q (w 0x196432b8ccf106e 0x89c34f86930cf2 0x27dc1138ad90db2 0x333430e85cb0d3e) (w 0x31bc16e84db09ba 0xc940b949f783aa 0x13740ea89f7105e 0x1e045d5417389b2))) (q (q (w 0x7562fb83c70b82 0x20fc47883191665 0x136e0b984db09ba 0x1e06192831f11b9) (w 0x20f24fbc6d511dd 0x1b643c049fd8daa 0x295618f88e2942b 0xc6c599c6d91051)) (q (w 0x5cc26d8a15104a 0x3b4255417389ba 0x94430f8a7289b7 0x187e2a881e90cee) (w 0x223a13fc6d104fd 0x1c1c0a24a73841e 0x31be08b82c9041e 0x1eec5b080ed0801)))) (q (q (q (w 0x1d7c3b189f30e7e 0x1cfc5074c878592 0x3b4255878d0eae 0x321c56e89ad0de6) (w 0xb240f4858f0aa2 0x14444314a0f841e 0x333e2328634999b 0x334e0a2875517e1)) (q (w 0x2e0635c8b810a8d 0x333266ac3b91605 0x33365cf8717182e 0x255c66bccc71301) (w 0x321c4314cd9990e 0x255c66385111302 0xe0446b8bd70e02 0x333441f83210236))) (q (q (w 0x9fc0b9887f0702 0xb9266dc98b0a3a 0x1c5c4f9878f177e 0x69407481450e32) (w 0xbe25dfc2c9022e 0x83c164870119b2 0x11940c54cd991ae 0x1ae430c80bb0c6a)) (q (w 0x33640828cdd86d6 0x2efc41f81b50642 0x1ed44318387158e 0xcfc1b4836706b2) (w 0x336628e88b70d0a 0x23c23f80ab0185 0x2bcc395871100ce 0x8541ee84a7194a)))))) (q (q (q (q (q (w 0x1c4c26184c506fe 0x269c3c78b9f111e 0x42c0a287170e3a 0x2efc074834d0686) (w 0x6cc0dc8863102e 0x14744c98943031e 0x2ae08b81770592 0x2e7c43187171729)) (q (w 0x2ac1d283710a22 0xc8415f883f022e 0xb7419540ab8a3a 0x26021eec2ef0187) (w 0x22dc14d8c6506de 0x255c2cd8b788e23 0x1eec3c98981198e 0x2f5c3b18765190e))) (q (q (w 0x218c38883a506e2 0x83c1ee81b50a22 0x336c66c80ab11ae 0x1474342827f02e6) (w 0x18fc17240ab9316 0x27cc3c784c5136a 0x2e9c1eec7190e2e 0x20fc388c11101d2)) (q (w 0xa6411c895696f3 0x11a4245879f0b0e 0x18641d08b810c62 0x2b1c3da836b0d72) (w 0x335a11cc8b706b2 0x2a044da895716c2 0x1c6438b89f30f1e 0x44446b80e9174e)))) (q (q (q (w 0x1444431830f107e 0x262c28e887f061a 0xc1618282988743 0x8e405d861919ba) (w 0x2b1c3da838b06d6 0x51211cc8b706b2 0x18fc4d043dd87ba 0x1c5c4f9878f1006)) (q (w 0x3a403a814b0e32 0x69411c4469834a 0xc3c1b48863107e 0xb2c38a85f48473) (w 0x7a43f48b6118b2 0x255c6638c571302 0x1e9c2a3848308fe 0x1c5c39089f313f6))) (q (q (w 0x187435781ad0e32 0x218c0d280e911ae 0xc340b088170a22 0xe2c187883f0472) (w 0x262c055890b0742 0x1474342827f02e6 0x1d943d18b808157 0x8e628e83811372)) (q (w 0x8e41d0c30f1215 0x1a1443f819716f2 0xda4431833f0a3a 0x1ed430b8359158e) (w 0x2efc4854239916e 0x11fe190830d107e 0x1d6440b871f0359 0x7a411082e1071e))))) (q (q (q (q (w 0x2efc07489811216 0x185c16e883f04ce 0x6221c7c47f11ae 0x18d408f846502ca) (w 0xdac35c8cdd0176 0x16b4564411f89fe 0x120c2a341898bee 0xe3c0da811e8e2b)) (q (w 0x2b1c30b8239070e 0xd9c1ac87b510c6 0x22dc342833f06d2 0xe04666411f8a3a) (w 0xc3448542398a3a 0xc8443f883f0472 0x19dc0f4862c8473 0x4440748981182e))) (q (q (w 0x235c16e883f04ce 0x9040768970871f 0xa2430987c70de6 0x1184021864b0d8a) (w 0x1fd40bf84c3098a 0x56c4f987310f26 0x1d7c3b2876702b2 0xe0408d89b917c2)) (q (w 0xe3c1d082898592 0x218c0cb823911ae 0x1a1430e887f0a22 0x15ac28e89931286) (w 0x41bf82188473 0x1c5c65a8b9f111e 0x6941a68343028a 0x14744c9847f01d2)))) (q (q (w 0x242c08b82270ad6 0x6190883f061a 0x86608b8cb10289 0xdac103822f18a1) (w 0x255c6338105060e 0x2d8438a82c7136a 0x27cc3c7873f0f4e 0x1c6438b871d0e42)) (q (w 0x58440b806f035a 0x86448586970716 0x3a40d2898103d2 0x218c16e883f04ce) (w 0x10cc8d70a22 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,337598493358872758711677015293733963735069),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,515044718053547161499015979150),(24,7674566192526900969608),(32,8412530502476195242009),(35,76473450452703651844030626),(37,129659876868988179732037639),(39,419247152002720570091537204958547650068484),(46,124825391300854247923982358),(59,178283314408939000453610389508),(62,936859236700397701),(75,1040449724912705683),(82,4683326650489069007793946632492502229574647825),(83,136352327770232),(85,626472621765590060719472828469),(86,62870046294216368882516103),(92,67103020661321796974485639),(97,1116992774421545013),(99,1076480171736342663),(103,125357748953220),(105,5679292589441629160224149253193734),(106,1026936177184374916),(110,8892371093253386739848),(119,19949194611137382822494212),(121,125357748822163),(126,115461875736729),(133,292182262275129476396125159443),(138,84628054391816724827807751),(140,1396163717401862163),(143,344406966280491758532841744749116470779957),(145,1135026966690889852),(149,100615985537171),(156,963870386419859607),(157,1491011),(160,1139543212245352635),(176,8892199942722308792465),(185,139094731202647),(186,1035950524204638342),(196,76473450461726243993059496),(207,711652310518341665),(212,702645111263600673),(214,84628386437713650757304337),(232,8892393620598848618670),(233,8892344071652400947345),(234,1139543212245459092),(235,1085491220154163345),(249,59156568563266547544185103954687098884),(250,51509734935509093791522631834990166022),(251,6004316231099598000573751083728900),(257,810742502202318980),(258,9335174030108285902912),(267,10846928735012546469894),(268,1551071085004625664483972043681245651144991080905330843701),(269,10847144912193109417990),(274,819750800968704134),(276,89464348038150891455676424),(284,344406966280491758531698046616546478579765),(288,1769972931565568044),(292,89464347903039054343864345),(294,402911604467305548626650698080924291088388),(296,292187098531873319065309487142),(297,102266259734690),(302,107598678058756990325727277),(306,126034501461787381667758092),(308,131952670154792),(309,1085498367650955437),(310,851279296895164548),(318,108210298305266000844955695),(319,16644964449),(321,11437512780695877312527),(322,1022574140041488761575365337126),(324,88308314614523493374662035981101088864276693966381085),(325,128452426897000134244352014),(329,1085497268139057319),(335,14610298719827592028177),(341,136904097587350),(342,1044961021591625926),(343,277330607695589446404865884176),(347,72845455265533977341075592),(348,1085469776657326242),(350,9335137996364538290321),(353,11363649245956354228265),(354,2150098843603716468584700197396484),(361,65894390187793823386845316),(365,17613609726801645310645872814238875652),(368,1387141674136010772),(372,139104060145843),(377,1396149973036613654),(381,1121513960731312182),(382,2231322579063310946018978504687638),(386,71938096854073946101964942),(412,1270082716897075218),(413,981889732597473426),(414,9224227824150620070042),(426,869298644079460514),(427,869298643609600157),(429,76473782548131927001776290),(430,76473450452706948768088221),(431,11474397264393022095380),(434,108203214755541698256355366),(437,139104865599608),(438,869291495843684413),(439,3800484172986658979881),(446,13171371602989692387336),(451,869299742987010207),(459,26296534901074886576562205),(467,80273342496835),(468,1085497268139319472),(469,262474421489161483201370275844),(470,1085493418707771593),(471,13208413748962578186278),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(479,1459208065542299652),(480,1459221259950268420),(485,8560320698774204096645),(488,1026932878649892996),(494,19608019702233995647002548966812467220),(496,12027664488512367419398),(497,30830486416546749686530052),(505,999917328669024391),(507,963883583378350214),(508,1035941177416278150),(509,1035945575462789254),(510,1035945575865442438),(512,7261835529744121302002566739337220),(514,8892393620597305114799),(515,64987400661665223802036359),(518,5132046386947922168615372374401169),(519,8523395679379461947524),(530,15053020595190753755202),(532,923326993851793540),(534,1026932878649893001),(535,932334193106534532),(537,71335183677961894102401192),(538,986377388634980484),(539,1035941177416278159),(540,119860593524899),(546,126035128835749417312296977),(553,105564391579688),(558,108203214755541699263078479),(559,13208332683068297371689),(564,649855191938885089577013401336388083683108384293920120838),(574,138553766912117),(576,13208413752811003355174),(578,1135039063399170237),(579,2271892347914856037619194541916176),(597,11363649242107861958661),(606,8437739917780722073242583626604582),(609,12617996333166656798742),(612,15237433991633413128214),(615,122060220711062),(618,1013428127551529110),(621,11363649242107862032389),(630,1040449725517078678),(631,15385147559110341443610),(635,14462598659849064669190),(637,136905372655817),(652,1139548160852983981),(653,3813588059175547798050338205386086438236397572),(656,127008492937417),(670,1008928926440472731),(674,609133602644441514852582883474),(682,15436906723),(695,108202919607636519910301769),(696,108203030288100962167349295),(699,9187514498681872695496),(700,1121527164670107874),(703,1071984270166769830),(705,13208364209366676987945),(706,4990062091780815668180820811907206),(708,810742502202318997),(747,14094388899703167893566),(748,12618009843414642122777),(750,89464348038143194538647559),(751,113945095817806883876028424),(752,11363757363134139375652),(753,277331515939669825596911108140),(754,32702415023542671729326757736682542253991788879876),(761,8892393620597171101872),(762,37480832969660160073408558),(770,1135039063399170220),(771,1135037413527748780),(774,8301962686854803464244),(781,131407076245678),(783,2393604139115647400120148207935526),(784,13208413748962577801223),(785,89464348029149190027550728),(793,8892402627796626940069),(798,35365138975855109248172054),(802,232759326963731751916120752136),(804,108203399286036679835312166),(806,34155954888290109269286934),(810,93696104915636158038614038),(849,8892402623947866505385),(850,9261387053816132460751),(854,138555311210682),(883,138554572218465),(887,1751936540138848260),(888,1396146123605008409),(889,1769950938648330244),(890,1787965337157812228),(891,10957829906074121445417),(892,1751958533056086060),(893,1823994134176776196),(894,1842008532686258180),(895,99516138307731),(896,255044061096568090691153240086),(897,3514653),(898,3547445),(899,10367601624420723245078),(900,15089828501747556081668),(901,16107962433),(904,2393557092557860796753240773599257),(905,3481873),(906,106389051217824415410814993),(909,3449113),(911,3514649),(912,3547417),(915,3416349),(916,108203214782563847118823462),(917,262470492037476332793191841836),(918,3383583),(919,131954281226304),(920,3514655),(923,252559716987521837668862312452),(926,2892073),(927,3481897),(928,3547433),(929,14942340130748496445506),(930,126035018231867610875183154),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,3187015),(935,3252549),(936,1040453574143393993),(938,2531609),(941,8892402629996791070865),(942,2924855),(944,3137847),(947,3547447),(948,126034354072493372836585513),(949,886396201694690895436865437737),(950,80273342496875),(952,756685010740740136),(954,262472003526792244406432153644),(955,1108007568822427798),(957,26598397344524330000916488),(958,3481929),(959,3514697),(960,136899465838644),(961,1026900988382969956),(962,14610298737421724516418),(963,900800198816596040),(964,864771401797632064),(965,1134987379439861884),(966,257522057164172478927826354196),(967,3383639),(968,849262534098836176721727119398),(969,3514711),(973,1080944183911415920),(974,963850593599782998),(976,139104864895072),(978,819735405523927094),(981,3416421),(982,309521885896220999687650746397),(983,3481957),(984,70126147164355531113824388),(986,1139516821281816738),(988,15643230826159879274527),(989,3481959),(992,869283245211238428),(993,2271899778577775274351287710793772),(994,13872496534515737878569),(996,1035908187637710950),(997,9150670547930928717944),(998,684627416702812184),(999,9297870650066969813079),(1000,1008886589873487968),(1001,810728206269186100),(1002,657604719426961424),(1005,93091014645392451370721300),(1008,9187491976835109216406),(1009,4422080338314117699579800034803847),(1011,3416445),(1012,126034501659974902867107860),(1013,9076811512392852299974),(1015,138555109081185),(1016,1121523861839069224),(1017,2924825),(1024,125908511432852),(1025,419247152002633912475140212972383449022470),(1030,70126147096801536703266948),(1031,1085493419378811016),(1039,13208945173718607781929),(1045,99135754568056224505602065),(1046,1117012568181407864),(1053,8892371098750475092164),(1058,9187514494832574906515),(1064,8892375602350102446216),(1065,84931318958998741278539812),(1071,14905446623357811671084),(1079,125907571515539),(1081,117658348167263),(1085,76169742915970285777748092),(1089,103366404595866019574505497),(1091,1022571721747150195846537592854),(1093,287233222680611878381157646344),(1095,124825059259460919339827222),(1097,8560329705973257527462),(1098,1396163716932083743),(1099,1035953269896061033),(1101,13134545706772720951337),(1103,14942159953224739758086),(1105,869283245211238424),(1107,900803498021822473),(1109,36573806527533662142373929),(1110,299617156656059775173943246868),(1111,8892344063958369771656),(1112,11437512783995016241190),(1114,886434589627921210525738639456),(1116,13208364209366677250121),(1122,693273021577906737622934560788),(1129,10920940888539839766533),(1136,3813588059840100953665745196412329075820142596),(1142,11363433067126389547028),(1147,16913399929),(1148,9298185943824139755625),(1155,16913006713),(1160,287228385538451353318900097044),(1167,9334903781686459678748),(1171,7932955736241568268438),(1172,812122821762973238486863740936),(1174,2150190453584585897409895756611588),(1176,9335137994714801275044),(1177,125359358943332),(1178,1026940575633997924),(1179,1135043461646909560),(1180,1130538760830238870),(1181,9335083949869669785764),(1182,10846928735012546469897),(1183,58035154496824818998247447),(1184,846786653651262990050518048787),(1186,1116972980930379896),(1188,7932901679850289528979),(1193,139104999022653),(1201,10921089541962830520358),(1208,11363433064927097757716),(1214,108202919607636518030991401),(1219,8892393620597372477639),(1224,9335183037310225391812),(1226,1112518865903722692),(1228,1085497268072390852),(1233,103366958002694580072947734),(1234,1396151622304055318),(1235,3383607),(1236,217896187293743957622208512008),(1237,2393542229418190921537392270819348),(1238,1396163716931960851),(1239,16472666025487030271735660093073206624962457079615995014094856),(1240,2393557092255444932944096265420817),(1241,8302039248048467902494),(1242,12617996333166656643094),(1243,11437512784544503603222),(1244,11437373172956055117855),(1245,6936791021115222950025),(1246,115462211010693),(1247,115462211281029),(1248,93091568025196665124397081),(1249,93091568047714663261249561),(1250,11363568183911840456729),(1251,84120693112872),(1252,9297884160865784561694),(1253,108203214782563847118823494),(1254,9150310206077084893214),(1255,869283249036984350),(1256,2454463750953809558968432324689940),(1257,16711999689),(1258,2109625641027444646751466701504537),(1259,2548021),(1260,36572293687334791633207316),(1261,8707894651363880632489),(1262,65974992961560),(1263,299612018352387025176547868697),(1264,999917328266420359),(1265,8486529217774857560160),(1266,589329584920792349826102902918),(1267,76171219038349435975631020),(1268,11363739315200122454036),(1269,896315842521899142),(1270,1116998822607650870),(1271,7221300425026880611669835067326469),(1272,1044947826982305928),(1273,3416373),(1274,10367606130769331109908),(1275,131953475723316),(1276,1013428126947205270),(1277,3383655),(1278,131951596675096),(1279,107900983300638041969311782),(1280,1008890437224366120),(1281,8892402627796627202245),(1282,1013424278723928224),(1283,135254830145686),(1284,1396151622304153638),(1285,16712007911),(1286,1337602078234935316),(1287,556767253001527639625914131648641593843741),(1288,72241878047169870420320452),(1289,1044961022799585444),(1290,136899466108980),(1291,138555110064248),(1292,11363716799950899028004),(1293,136353804632183),(1294,76171182117838041390874820),(1295,12618009843965539008582),(1296,11437512784544503603238),(1297,1396151622304178214),(1298,84628054130599149541924872),(1299,2150158270771006118234128973406212),(1300,3247018815224130355231),(1301,89464348029142593159110694),(1302,89464680070542517336350758),(1303,262470492037476332793527459884),(1304,812120101421584147896101642248),(1305,11474298200596664598550),(1306,76171219038349435975893196),(1307,124825059259460919339827225),(1308,232759326963785807757710770198),(1309,812119194395110487953636663321),(1310,84628386437713650757320721),(1311,812120101089475198925517692953),(1312,11400484171913575432200),(1313,131956428709984),(1314,12138353934861957513224),(1315,12138353934861957496840),(1316,756683907134595081),(1317,9335097462319832473769),(1318,93695551328666361425813529),(1319,864776896871931929),(1320,10957762314144546209800),(1321,217903744076384856869003640854),(1322,1121506268646277172),(1323,819741999438700567),(1324,10367592616121956859924),(1325,131954281029696),(1326,11437512780696078565398),(1327,1044961022799282309),(1328,84628054238689389224984581),(1329,89464237222577360865640456),(1330,10367340402996542652436),(1331,89464237222577360865640473),(1332,963862685744357416),(1333,626467786025566774630070681732),(1334,9076870068535266418886),(1335,2941225),(1336,1080987064260624449),(1337,1022569605757963434224976732182),(1338,14430011540),(1339,11437512784544503373843),(1340,1085498367650930864),(1341,10957762314144546193416),(1342,89464679944432381115809817),(1343,131953475952692),(1344,12618036865012607475737),(1345,138553498476640),(1346,9076883578784056991945),(1347,2150128559605231334346751075393563),(1348,138555109081201),(1349,136355548995704),(1350,1121523315841433672),(1351,1040455223679312073),(1352,118210789040275),(1353,135254360244374),(1354,9150553435095270719608),(1355,900799093062967305),(1356,8412697197792869286036),(1357,103367511454560235886788630),(1358,1085491220154278048),(1359,1013428127618302111),(1360,1085491219684516000),(1361,389300641935207681905832873525591345864708),(1362,1135024764445753439),(1363,115458654150789),(1364,122060220588191),(1365,138548666638360),(1366,1139548160853319868),(1367,8412697195593711812805),(1368,8892402626148500578480),(1369,386578382675321619935310031556661039235089),(1370,1080943079768596521),(1371,122060220211335),(1372,13208332683068834390054),(1373,9298239956233342033961),(1374,1117002664724062233),(1375,103366958029716727928602697),(1376,8855301925678172479529),(1377,16712007895),(1378,56830784658962734433899197080849817622),(1379,1085473625552068770),(1381,886400735277397602011667947561),(1382,7674777890300112208007),(1383,105565330874422),(1384,9150589481488032718968),(1385,9335169512214403211384),(1386,1396163716931960863),(1387,68009825913684786888851607),(1388,76473745681695617137934504),(1389,981897982156210240),(1390,93696104843578564000686087),(1391,1396180210076278806),(1392,1013429776952729733),(1393,84628054328766330044620822),(1394,869298093987192865),(1395,968387732626989206),(1396,72845455265533977341075596),(1397,2804229396311583113222),(1398,10330793692020162609172),(1399,9150553421901131186296),(1400,1135043453593198689),(1401,3456759802610970293228846808983953707041439748),(1402,2941239),(1403,8486511172590022500448),(1404,1121532109115932726),(1405,93696104699460627078701094),(1406,1044945627757215877),(1407,13909241365938074451976),(1408,2454463750953809558968432324689928),(1409,107598678076773038438522948),(1410,123160269275294),(1411,136905372786903),(1412,107602773289988398068310052),(1413,812120101089506725772310945817),(1414,108312969494662),(1415,9187550532426693943479),(1416,31133566412661804285370376),(1417,1013429776953188487),(1418,8412679160296561352741),(1419,89464348029139843910148101),(1420,1008926177124515936),(1421,9297974246605583335548),(1422,15680200863405396246536),(1423,2109588490735310581555671108583432),(1424,70126184003803232857030790),(1425,138551350992993),(1426,93696104699460626340372505),(1427,72845418376549429549342860),(1428,79173158928400),(1429,108202698242201285109932073),(1430,8892375605650314944687),(1431,981902380337037398),(1432,74961333834901890245099640),(1433,105563317608472),(1434,16644571233),(1435,262470492037476332790507159556),(1436,15827450544176243048456),(1437,7708197100478817945883887129821220),(1438,8377402724799867251619418779992086),(1439,11474018942780788867080),(1440,131954281152609),(1441,981897982156128310),(1442,1080983771162443888),(1443,118210990350469),(1444,9076766473647598149791),(1445,609136625549358428175966994566),(1446,933442456991607486040481513494),(1447,1044949476249747589),(1448,115461875736723),(1449,138554572800097),(1450,138554572144737),(1451,887312492833161380),(1452,1080969475899793462),(1453,7895918079571503816727),(1454,1117002665260949529),(1455,1067478469435760772),(1456,11363649242107862130708),(1457,981897982155882520),(1458,11437274089914821238809),(1459,107598678058758090038738980),(1460,1013431975842226336),(1461,1013423729102028959),(1462,8892375604549595537584),(1463,138549740380200),(1464,107603142224867673168977988),(1465,63778253305456582278062212),(1466,74357424376962982666748038),(1467,945868635180155013),(1469,8892375604550803300525),(1470,1085497268072390820),(1471,124825944730198607066185750),(1473,711654505246302225),(1474,103366958029716727928528918),(1475,136905171460325),(1476,8892393620598513279152),(1477,1085491220154228896),(1478,36573843362459620236214292),(1479,3088695),(1480,9224480049372071608498),(1481,84628054238689389493559318),(1483,9298172442926567202940),(1484,8264843959344669401113),(1485,13872496543862660726837),(1486,6937351642940008283642415571984406),(1487,124825059259460919809728537),(1488,139104327958556),(1489,9335133426783810166805),(1490,1040449725517054102),(1491,84628054238688839737745430),(1492,8892393616748611764393),(1493,125908175888532),(1494,8560320698774741164228),(1495,1013431975841890449),(1496,1035947774888738918),(1497,1396151622304178198),(1498,1108003719927685270),(1499,11437373172956055117849),(1500,2474746160557239841457292339200020),(1501,93696104730988573517668377),(1502,14094540948),(1503,19608080564318390301049005588619698201),(1504,12617969311018800898073),(1505,136905372655785),(1506,136905708413159),(1507,16712081639),(1508,16711999717),(1509,8855162322339282550812),(1510,11437512780696078508057),(1511,129660541019333776495550486),(1512,89464348029142593159110664),(1513,135254830145734),(1514,1108007568553951367),(1515,11437445230550093045801),(1516,299612623073582792313586130969),(1517,136902150111284),(1518,999917328669073543),(1519,136904097587335),(1520,2393557084698662332589892580884502),(1521,9335137996365948010660),(1522,84628054328761381772509201),(1523,5132046384530070529386114024505440),(1524,84628054139606348930883592),(1525,11363757332347545362452),(1526,113643491687314119574593577),(1527,1013428127148531847),(1528,11363739317949035880468),(1529,1008926177124515953),(1530,13872496536165005320245),(1531,127008023060630),(1532,11400556238304780255240),(1533,125907571474579),(1534,89464975227449398050234376),(1535,8560329696078257004740),(1536,93998484012079937745469490),(1537,1013431975909269657),(1538,7674750867053080813713),(1539,1062975421308764293),(1540,981897982156111924),(1541,981897982156013608),(1542,1008926177124515961),(1543,103367511432038939214929939),(1544,2150190453584401461496005454520324),(1545,113944505517487427246546969),(1546,107598678076772488547999780),(1547,84628054391823321830498329),(1548,7121262956101197283358),(1549,299616552193145460409961259033),(1550,139102046617628),(1551,869299743725289634),(1552,4888630234908097343743416488960169),(1553,8892407130296810021038),(1554,72844901930781155439952032),(1555,84628054391824421409202196),(1556,9150598493085333971064),(1557,8892393607403165581487),(1558,623994323909329222978881552548),(1559,74962182511230070920511590),(1560,1544798997779505174),(1561,131956428742752),(1562,138554573062240),(1563,1112516666678870180),(1564,11400484171913575448596),(1565,126456051982423),(1566,32644797613767974375989252),(1567,62871780364728738858016904),(1568,16711491651),(1569,1693419987324829749),(1570,136905708314825),(1571,1085494517682479270),(1572,31243054532699312408342673755423673990523025276948),(1573,11400484168065083408392),(1574,8301904120267162320926),(1575,9335174030108284944436),(1576,8892375605649040023728),(1577,74357498236005667501695111),(1578,8412724196295184293984),(1581,84628054184644544429195281),(1582,5132004285199079969444100850843720),(1583,869299194305052705),(1584,58337386136381010359820311),(1585,1265544484197007380),(1586,76473450452699253461885090),(1587,1085495618804056136),(1588,93393799696300595745202212),(1589,1071984270166769703),(1590,5132071149981424160061995609325730),(1591,19608202243920428327568928703250636820),(1592,139103254085660),(1593,125908712800453),(1594,84930507212178157044424729),(1595,93091568025196665124528169),(1596,84629271876933285769805832),(1597,1013423729102020761),(1598,1080990361453142057),(1599,8892375592454497632431),(1600,11437841569857290018857),(1601,11400551742402673942569),(1602,8621046651157975999391358970568708),(1603,93997782959210404992327709),(1604,4888635188481421849253974765797529),(1605,93998336375069806460190758),(1606,84628054292730935486103572),(1607,72846303959899097588367494),(1608,846786653983331404975054176263),(1609,8486529178192438960152),(1610,124809201172684),(1611,9076883578782378909816),(1612,1108013061883494424),(1613,139102046715944),(1614,16979877916),(1615,68009715161141307633746065),(1616,127008962584740),(1617,512564606734553706001419346056),(1618,14905446626656480772125),(1619,1026935627428962436),(1620,881448370657337264746679836677),(1621,11363716799951167463444),(1622,8376887734489157882410459524702212),(1623,10367462018330168565785),(1625,139102046814260),(1626,8376887735395852247121431405731844),(1627,15200513451097743081480),(1628,103367511432040588549742614),(1629,11437512780696078639145),(1630,1008890439170834528),(1631,881448370804924729788666912809),(1632,262463237855265752723526688774),(1633,11363649245956488470569),(1634,42041866001036895251240063838943649912),(1636,131952670416936),(1637,1121528256127303704),(1639,8892402629996657107120),(1640,1022569606016082725675769102377),(1641,2454389457624683023001919437324308),(1642,107601666485343975495229541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695053,get4 s2695053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119423180b90b09 0x1aec31a86570cbe 0xe941c3838d0bfe 0x8be30a830f036a) (w 0x1cc11b873d0a8d 0x33144ab85a50906 0x69c35d81e90c56 0x319440b86a91302)) (q (w 0x8bc14d82c1158e 0x235c10c830f06d6 0x8e428888630002 0x22dc28e80ab023e) (w 0x6342827f02e6 0x2055c11b14e5 0x1d92000cb350da2 0x47e08d8bb7179e))) (q (q (w 0x69e07481a518dd 0xe0408d8a331371 0x14740cb82888433 0x60c29e818a845f) (w 0x2e7211cc0b11946 0x1f7c3eb87670f1e 0x168c133c67f0d3a 0x2d3434e42898cde)) (q (w 0x45c51e438f8c7a 0x11865ab85668743 0x11fe40b807112ad 0x5fc308860f09ed) (w 0x1cc43fa86c50de6 0x12a4035806300de 0x1dec3b287670c96 0xe041078a4d1452)))) (q (q (q (w 0x250c4f684f78222 0x14f641f88d710fe 0x255c6338c5106d5 0x52440b80750582) (w 0xe045cf8717147a 0x144443181970a3e 0x14f44c589ed0222 0x147c46b8319107e)) (q (w 0x1444431887f032e 0x1a1413f8b35062e 0x436888f102e6 0x6e41608c3e8a7b) (w 0x28f40a4881700be 0x223c4ab87170f96 0x10c408b820f0e02 0x1c843d385468b0b))) (q (q (w 0x122c24888a70292 0x1c52307c11708ee 0x52440b87210f4e 0x319c1c3807502c2) (w 0x22dc31a86370bfe 0x31ac4474613834a 0x191438b862b07a6 0x1aa40378a3d0d76)) (q (w 0x184c1608ac7102e 0x16144c586150c1e 0x694184890b022e 0x147446b8319107e) (w 0x2cd418b836306d6 0x1444431853d04fe 0x436888b711e2 0x2efc411400182e6))))) (q (q (q (q (w 0x2e7c65b453d9092 0x46c08b881c8b0b 0x20a4375883c8c1f 0x51432389f48c27) (w 0x321c56a43dd87ba 0x47e1c0811e8c57 0x1d0438288d316c1 0x7a461e8c150f66)) (q (w 0x83c16486770b1e 0x247c07483dc8c5b 0x25ec117463d867e 0x47c411464790b6) (w 0x206a39ec8671092 0x18ae107881d0c56 0x69c421819d09ed 0x4ec34684bb10e6))) (q (q (w 0x18ac41a479f85de 0x2614117462b8f3e 0x4ec346887910ba 0x8bc40d479f85de) (w 0x4ec3468839103a 0x1d545b0422f85de 0x1f1e0748ba70f47 0x21541c080750b09)) (q (w 0x45c164819d0f8e 0x6943d181488b0b 0x21c4421807501d2 0xb2425d88730b0a) (w 0x191c43b4585822e 0x1e7c4e9822f0b0a 0x4ec346873d0c56 0x8be30e851105de)))) (q (q (q (w 0x287a2c2c311117d 0xc44413462b8ca6 0x1f1c3c789b48c8f 0x1cf660b81110e2e) (w 0x1cf43cfc3111099 0x1e3c3158b608e7b 0x52c38c871713e6 0x21aa315c3d700ea)) (q (w 0x12ec439873d0622 0x1e8e18889008e7b 0x8bc2c286470e7a 0x1cf62e5869e845f) (w 0x1a7a117c511045d 0x8bc3e3c5bf15b2 0x2bcc65a422f864a 0x223c5cf84ab0502))) (q (q (w 0x1c6438b89f3134e 0xd0c08b810b028a 0x14f407481a5069a 0x234442488cd1046) (w 0xb2434684bb14d2 0x1bd229ec2ef0276 0xdec3a382af00d2 0x26b456e8cbb04b6)) (q (w 0x321c3168a210466 0x83c37b836f0b1e 0xbbc09d82c90d1a 0x179c584406983d2) (w 0x1d5c31885790f5e 0x1ed41ce82e30c2e 0x21ce2d98677067e 0x20dc2d9868f1931)))))) (q (q (q (q (q (w 0x20e440d883500d2 0x20e61c8861d0d36 0x1eec119806b0801 0x1d8c37b81e90b1e) (w 0x83c0d382f910b6 0x247e08b82c90d1a 0x3a40d28c3916c1 0x26864bc885d130b)) (q (w 0x15e451e854f10a5 0x30740b086151652 0x1abc2f385ff070e 0x21542d288470b66) (w 0x1a9460e457993a6 0x169443985790d76 0x7a44c2884710aa 0x15e64e985b30cee))) (q (q (w 0x269c3c78c49173d 0x1a9638c871713e6 0x147407481a5028a 0x26842bc897b10b6) (w 0x14f441c8117123e 0x8e229ec5110592 0x6b402f8809073e 0x4143ac871f0296)) (q (w 0x18f41708387158e 0xcfc1b383590f6a 0x22341c885430976 0x8e60d280e90a3a) (w 0x1c640b081ad1011 0x179c2ff87e9070e 0x213407482390d76 0x7a432b8693111a)))) (q (q (q (w 0x18ac47d41ad8b1e 0x1cf418881a501d2 0x1e8c2c281ad0f3e 0x2be20d6c53d0c8e) (w 0x9ec15742398d26 0x23b411987150596 0x27cc39f87a716c2 0x2c7c38c871d0e42)) (q (w 0x14742d280750296 0x694074890511f6 0xe4430e831103d2 0x1cf43cf87a30c8e) (w 0x14f42c281ad0472 0x1f1c192822f0a22 0x8be1928000835b 0x274c0a4807511c5))) (q (q (w 0x13dc5cf88eb0e2e 0x44434288df0702 0x40b9819d17b6 0xa5c01444f78a3a) (w 0x103431b83690f6a 0x6e416084a1057a 0x172c51e88070a1a 0x1c0444788e30e2e)) (q (w 0xa5e08b8889041e 0x201c30b87b502c1 0xdc410387150afe 0x1c845cf888f0f4e) (w 0x19140a483d30e2e 0x238c4258075034a 0x23ac2d989d30a22 0x2f6c4448117052e))))) (q (q (q (q (w 0x8bc41284f710d2 0x5cc0d688bd0a3a 0x1b6446041ad8002 0x18b44a982c2845f) (w 0x1b6448c42978592 0x103636c891a857b 0x1c145eb83930585 0x213a1c9c2c90ece)) (q (w 0x176c36c80690a22 0x418a8acf0c5a 0x13dc3e382bc89ef 0x18740008bc7081a) (w 0xca227bc1ad045e 0x14f627b81ad05de 0x15e655c8a6f14c5 0x1bec4f987ab13dd))) (q (q (w 0x42c0a58ca50e32 0x213c52780e908d2 0x24742c786770d12 0x15e41058211121e) (w 0x20a4489851100ea 0x1cf40b986d90a3a 0x1a7a105c0010d26 0x82c15e82118b7e)) (q (w 0x14f45678693045e 0x82e0d684f70002 0x3a4234cc630295 0x2f1c20644f78692) (w 0x6b4000820b081b 0x14f636c88dc8417 0x102a0d6c1ad0416 0xdfc579420b948a)))) (q (q (q (w 0x27cc4d38b9f0956 0xd341a187190e2e 0x3a45df81450216 0xb24346884f149e) (w 0x144408b891d0a3a 0x310415e86d91052 0xc4c0b98323159e 0x42e00081ad064e)) (q (w 0xaf61e389950e79 0x14444278a4f1725 0xf5c2ec87950e42 0x1b644148913022e) (w 0x173408585f7057a 0xc4c0b98323159e 0x103400081ad064e 0x14f400081ad0646))) (q (q (w 0x42e00081ad0646 0x83c31686250c3d 0xbe43278c8a835b 0x18943f442bd94a6) (w 0x1036192883c8817 0x23120d3c1a71741 0x15e608b851d0d4a 0x26244e989551746)) (q (w 0x263c3428ccb034e 0xc4448441a791aa 0x1b5449081a70b0b 0x42c385800102e6) (w 0xc8c49041738a86 0x1c2c4fb81730daa 0x42e00085430216 0x26a438e83951639))))))) (q (q (q (q (q (q (w 0x194c15e41738292 0x2bd42c141a793aa 0x81618d8204872b 0x1b54102831b1241) (w 0x608580010db2 0x23fc085c30f1065 0xb8c17082c901d2 0x27a456e8cc08c3f)) (q (w 0x189634282c91976 0x122c34e84df1299 0x18644f986350fb2 0xe7435c87b50c3e) (w 0x18ae33888a1067e 0x1d9c38286250c3d 0x187e338896f125e 0x253424585b51911))) (q (q (w 0x187c3ef869d09be 0xc3c47f806912da 0x25bc34283910c3a 0x1a646581e90ce2) (w 0x1c840b08c5b1025 0x1a7443a87df0716 0x20cc2718c1b01d2 0x2c6431580690656)) (q (w 0x144427f850d10b2 0x25ac62a867103d2 0x447389751196 0x2d82034c5050d0a) (w 0x14ac388462582d2 0x1cc2ef869c8c57 0x253440984df07ae 0x18d423b848b0922)))) (q (q (q (w 0x13fc2868b190c32 0xe743da896d15ee 0x232c45085f70312 0x25b20c4c8e70ce2) (w 0x273c5be83a51902 0x23fc30f889503c2 0x317a2efc767061e 0x1d443a814b0716)) (q (w 0xcac41980e91836 0x1a743ef87210bbe 0x317463284df0b56 0x155c342861d0312) (w 0x144442c88cb1142 0x239c4ba86710bee 0xcae23886348313 0xd643da8ac71855))) (q (q (w 0x1a4282818886b3 0x1b4c48b40698002 0x1a400089750313 0x83c55c40698a0a) (w 0x22d435e8bd88bbf 0x187e47f88cb12da 0x21d4409838702c1 0x18f645081910342)) (q (w 0x122c64782c10fc5 0x1d4037894d1026 0x45c31e814900be 0x232c18488ff0c3e) (w 0x2c641b1851110b2 0x1f5c4fd87df0e42 0xc6441984e30d3a 0x25ac33786d3122e))))) (q (q (q (q (w 0x1a9633f800118aa 0x1d440981a10291 0x2a1431a894d0922 0x23fc30f81170c2a) (w 0xd6c32b865f0612 0x90c12382bb0bfe 0x1f5c39089fb0d4a 0x20cc271869d0fbe)) (q (w 0x13fc2868b190632 0x144442c88cb1142 0x25ac3378c550cfe 0x25d403486d3122e) (w 0xf5c10542478002 0x45c2d6847712da 0x186447f86310c6a 0x228431e82530612))) (q (q (w 0x20cc03a846103fa 0x1a9c2868b190632 0x137c2d5865f0cc6 0x31745568c650282) (w 0x2164450861d06c6 0x6242fb85570a22 0x44ba88cb048e 0xe04133406980d2)) (q (w 0x1a2123c11b0a56 0x19fc31540698a0a 0xc3447f461f89c6 0x278c628894c8c57) (w 0x18f64b585870b42 0x23fc24086bf176d 0x81c10f821d12da 0x18641c680bb0532)))) (q (q (q (w 0x2b944e8421d857e 0x1f7c3b38117176e 0x18ac33f84e31736 0x1d9c4fd821d0f6a) (w 0x306c3ef87d710ea 0x20cc27180e91736 0x19fc45088e70642 0x144442c896b0cde)) (q (w 0x143427f8b190c7a 0x1a418b8001057e 0x107a10ec00112ea 0x8740c444818916) (w 0x2c6210ec00112ea 0x94a315c4ff0a1a 0x1aa452582b9080a 0xae62e185f70cbe))) (q (q (w 0x101615f84050f69 0x18ac15c8aad0312 0x25d410e85f70b86 0x1a603480011142) (w 0x2fc210ec1a117c9 0x137c417463d81d2 0x14ac10c46a589c6 0x5740ac8b368433)) (q (w 0x1a628280688e03 0x15be55f864f0add 0x25d20d3c117034d 0x1a603480011486) (w 0x69a388c20f034d 0x20f238ac20f07ae 0x1b4c39747958d9e 0x1e7e06c81028e5f)))))) (q (q (q (q (q (w 0x1a21afc35f176d 0x2f1c4b640698a0a 0x20e618888fe8fc7 0x25b41c987bf0bbd) (w 0x1a418f8bc711ce 0x130a1c9c0011196 0x1eec1eb88b90d7a 0x1f8c3b287930ec6)) (q (w 0x138403488e7176e 0xddc0008833022e 0x3a46578144908f 0x25b2429c1170346) (w 0x2f1c46588e7141e 0x1fdc4978327063e 0x23123fbc68d0ff2 0x7a407487f994b2))) (q (q (w 0x21ce47386770592 0xc8c27088cb040a 0x245c4b587f71066 0x1abc48b86ed1072) (w 0x187400080690d36 0x1a419383928ddb 0xeec51782f68727 0x220c51d8653094e)) (q (w 0x1854311857f07a6 0x1e3c39f877d0b66 0x1c5c38e896d134e 0x5cc0a48207041e) (w 0x25bc497806900ea 0x45c270868d08ae 0xeee00083931066 0x20cc270885311cd)))) (q (q (q (w 0x232c18e80010726 0xe4c41981a30776 0x144442c862b00d2 0x7a427b43938002) (w 0xc2c47343bb8346 0x20cc03a84e10776 0x23fc18983151196 0x25ac03486ed0726)) (q (w 0xe4e000851110b2 0x25ac465831b10e5 0x4034832309c2 0x1a419288331072) (w 0x44a6851110b2 0x1bb638589168c47 0x44a683930c46 0x81610287c68727))) (q (q (w 0x81415c84051559 0x17dc45089170c56 0x83c3f142058b7e 0x68c03a811702e6) (w 0xc2c41988ff09c2 0x144442c87c7063e 0xe4c102894d1196 0x239a0b9c00100d2)) (q (w 0x138415cc853063a 0x23fc1ae883310b2 0x5cc189862b064e 0x25344508069040a) (w 0x20ca0b9c3930002 0x26bc4b64205864a 0x1df417c8207041e 0x12ec38b871d134e))))) (q (q (q (q (w 0xb2434688cb0d36 0x138408b88c511ce 0x3a441c88cb00ea 0x239c102851110b2) (w 0xe4c2ab894d00d2 0x1a2438842058002 0x1a418d82048727 0x245c1918001122e)) (q (w 0x5cc385800100d2 0xa5c4eb8a2282e7 0x1cf41928657122e 0x239c10781ad12e6) (w 0xc5418f88cb11fe 0x321c6384205864e 0x45c164820f05f2 0x232c18d88e70d12))) (q (q (w 0xc4447f89d312da 0xa6c4b144058646 0x18ac2458637083e 0x1ca42b9860907a6) (w 0xbcc3b1873f0f76 0x83c2a885cb06ee 0x245c46581170e16 0x1a241028833080a)) (q (w 0x5cc4b589d312da 0x1c2a311c00100d2 0x188c47f86930e7a 0x8144198405122e) (w 0x25ac4e9896d0d12 0x188e000806902e6 0x27cc28889c310b1 0x19dc1648bb30ebe)))) (q (q (q (w 0x23fc4738711822e 0x245c3118313063a 0x25ac1028833080a 0x5cc4e9896d0d12) (w 0x245a102c00100d2 0x80c38584058646 0xd42fb860305d6 0x30dc301c5611756)) (q (w 0x171434f86590cb6 0x40b98205078e 0x211c48b417380d2 0xc8c193831d11fe) (w 0x16944b988cb0626 0x5cc03480010b3a 0x188e5e38972840b 0x232c2cd85a912da))) (q (q (w 0x18aa202c4050e53 0x1ca438588a106ba 0xd7415c885886bb 0xc9c41984e1080a) (w 0x25ac394831311fe 0x5cc0348001040a 0x239c3888916840b 0x280418e83231066)) (q (w 0x23fc34d858f1196 0xae62c3869f0d26 0x25ac1e386031425 0x25b432c865b0572) (w 0x8144a68a8d0d3e 0x1a400081730b0e 0x1a619286468003 0x20a40b9c31511e9)))))))) (q (q (q (q (q (q (q (w 0xae63dd87b8840b 0x23ba1aec61b0c69 0x1b5c4aa44058dae 0x191e21c83b48c07) (w 0x31f44aa859512a1 0x19361c0864c8e23 0x2134c2691181 0x14dc2a640018a0a)) (q (w 0x194c4d14729891a 0x138434687148fc7 0x1e3c1e98ac48e2b 0x81c38b857f134e) (w 0x45c34689a90292 0x1c562cd87148fef 0xa5a0d6c59f0359 0x69441b42979906))) (q (q (w 0x179c60a484790ba 0x21ce2da8c5090a7 0xa2441c3c31631 0x309a444c0cb04e2) (w 0xedc49d4895834a 0x440058c73002a 0xe3a45ac50d09fe 0x1c221c7c60b041e)) (q (w 0x3294172470980d6 0x237e08b8b929173 0x23b607580e30df9 0x247e2e483c70835) (w 0x7c653081f11951 0x158249dc5c91425 0x130a223c44b088e 0x15b63c7888f0ada)))) (q (q (q (w 0x28fa4a9c00b0769 0x3134460496387ae 0x265608b8bb292f7 0x26862108051082d) (w 0x27424d7c4e3184d 0x125400549c381d2 0x12a44a049d58916 0x221c17885749283)) (q (w 0x6440a442f193f6 0xcf24fac11113db 0x804603433d870a 0x265c282896e9403) (w 0x287e36386d1141f 0x247436686d9141d 0x283e50f89930622 0x29b250fcaff0d39))) (q (q (w 0x283c4824a238c2a 0xb6e10482da941f 0x256204ac4430129 0x110e4bb8983101e) (w 0x117422d864f0981 0x134c29d83f888b7 0x1a1c5e6445d89a2 0x28a632c8a1c8983)) (q (w 0x19aa519c10f13a1 0x306a51dc1dd03be 0x444e4a3f8ce2 0x292e1f284cc948b) (w 0x1d4531827b046d 0x11b431a427b83d2 0x292e2998a4a94a7 0x2e0c3fe8ba70ffd))))) (q (q (q (q (w 0x1a743ef872113a2 0x29662998b688fff 0x222a534c06f17d1 0x441fc488b83d2) (w 0x14cc5d74a6d88c6 0x24e632b893894df 0x1fba539c005026d 0x1b844ba4a8d8002)) (q (w 0xd4431e4ac5933e 0x52400d81448c7b 0x8541ef81a69593 0x7bc2ad41a78d1a) (w 0x3360e480cc83df 0xcea567c34f18ed 0x15ca19dc4f30a0e 0x18840a4803d007e))) (q (q (w 0x197433484cc807f 0xecc1da84cc8c43 0x129c2928abe95bb 0xd7e164835e957f) (w 0x27cc3c789c51345 0x3a464687190e2e 0x1c2c52d49a389c2 0x447249c58a86)) (q (w 0x1ec62df87b094b7 0x2284572c5051175 0x22ca57bc6d10d8e 0x1b343c44af98dc6) (w 0x2bfe00780090026 0x2b0a584c6d71165 0xc543d24b1d8b8a 0x3c00480131653)))) (q (q (q (w 0xddc6418a18966f 0x2f5c6438c9c969b 0x2f1c2df87c90f06 0xc9c3b88b091586) (w 0x2bfc45d831f0fa6 0x4c3c48b3706ee 0x177a584c00f0012 0x1daa2efcbd715ea)) (q (w 0x1d8c15183410f76 0x7a45eb836f169a 0x4c33b83270ee2 0x2cdc1bb800f0012) (w 0x3c18f87d30f12 0x325a1a0c0130012 0xfdc45488b70d1e 0x16cc2c0857d0c2a))) (q (q (w 0x76c1a088a90d1e 0x3c45b8b0903be 0x17dc36688ba83b7 0x76c45285bf0ac6) (w 0x22dc3c481df03b2 0x76e0098009001e 0x2be41a0c0011175 0x22dc584889d03b6)) (q (w 0x2400987891042 0x17dc5be41db801e 0x1606369878887ef 0x1dc6009800f0012) (w 0x77c0ec85f70acd 0x76e3b881da8fa7 0x77c0ec85c11425 0x208419281da8ee3)))))) (q (q (q (q (q (w 0x229457b8944914b 0x229600780130012 0xfe257cc6c71175 0x1b444a24b0988c6) (w 0x2d361ea84c2966f 0x15dc51d84310d59 0x2d5e256824f0d22 0x1d5a5b4c76f077d)) (q (w 0x2de61648753190a 0x22ea0d6c68b0359 0x1b5445085050d92 0x2d5c29786ac9703) (w 0x1a442568a3b049e 0x1ab60de8a9e849f 0x134426681371612 0x2d5e2998bd29477))) (q (q (w 0x10e25c9c1050285 0xc1a21cc50309f2 0x2e5634c81330716 0x1332554c5351551) (w 0x4944fc4b9d8d22 0x2e8624f8c0493f3 0x2b6a5d3c6cf1289 0x10d421786d70622)) (q (w 0x4da5d9cb810852 0x2e7429a84d3064a 0x1b5c56d83b50766 0x2e042148435085e) (w 0x10bc5f98bb30d22 0x2e9c5c084350852 0x4364878a974f 0x10a42178ba7165e)))) (q (q (q (w 0x2872597cb81086a 0x14cc5ea4ba78b8a 0x2efe2978bd49767 0x1b345e6c001133d) (w 0x24de0008936979f 0x2eb620b8bad1439 0x3ba5eac0fb0971 0xbbc09d8119176e)) (q (w 0x2d140058b2e81df 0x124c589801517cb 0x2fce1f88a2297d3 0x2daa27bc1a309ed) (w 0x83c52e4c05837a 0x1fe616487f8980f 0x11a260dc3c71019 0x158260ec1af0696))) (q (q (w 0x2eaa613c5bf0bf2 0x14e43bb4c1b9836 0x83c1eb82bc9857 0x1c1c0a442bd8d1a) (w 0x2252032c065042a 0xd4535470789ba 0x13e42818a6c912b 0x11c42674c398a9a)) (q (w 0x1d41144c3d88da 0x2d2e6298b4a8453 0x294603a8a5114c5 0x30fe28785010015) (w 0x1fae34a83f10fd5 0x140c620c4f90015 0x1d42748a1e9893 0x31462748b9a989b))))) (q (q (q (q (w 0xb82449c5531125 0x2d42629c0e906a2 0x279431b4b518962 0x3ac1a282da93cb) (w 0x27a450c8acf01c6 0x19b43b3870505f2 0xf1c5a840e38592 0x31562d582488cdb)) (q (w 0xb241078c8705f1 0xf0621e83c098af 0x2b8a62cc52f0eed 0xf245ea4ae389ca) (w 0x226c10789fe97ab 0x2de24ffc58f0aa2 0xb2416189ff077a 0x16fc56149ff8d16))) (q (q (w 0x12161b1848498b7 0x1e443dd83650995 0x2364107859b0f72 0xf5c08d852b0d0a) (w 0x1ee636b899c86cb 0x258a2f9c6010be5 0x484269496389c2 0x109c218851298bb)) (q (w 0xab62e282ac98bf 0xb4e16983e50015 0x23723c0c6cd0f01 0x44794c638d9a) (w 0x140c1e38ba698cf 0x53c26a4ba78cb2 0x1e044794c6b94b2 0x140c60447818a0a)))) (q (q (q (w 0x26b42548c0098df 0x193447549ad85a2 0x16e445e810f11d2 0x20941918bdb0b8a) (w 0x23bc34883250d3e 0xb4c269464d89f6 0x143450385391803 0x101263bc133095a)) (q (w 0x238c19486930e7a 0x1b64473440591ba 0x101620288dd0f02 0x19344348b491965) (w 0x238c4798691095a 0x1016479840514b6 0x238c20285d11585 0x27da202c8f314b6))) (q (q (w 0x193663388e51786 0x103c098812d15b9 0x296e002810291bb 0x2ed442283f91532) (w 0x2116256869109a6 0xac09981cf0061 0x29d446d8bdb0f3e 0xee4107846f100e)) (q (w 0x10242b983f90906 0xf4c02d8b091616 0x161c03a84e50a86 0x23a42a886831586) (w 0x1df438b89fb11d6 0x21140828ae30e3a 0x27dc5e387c709fe 0x212c0d283ff027a))))))) (q (q (q (q (q (q (w 0x239432688bd080a 0x14f2018c8f318ce 0x1c00281370622 0x73e3cf80d480b7) (w 0x73c02d853b1965 0x13fc4228031099a 0x12b44fb8bc70f8e 0x10141ff88f3027a)) (q (w 0x193463388e50d22 0xc450a88248063 0x16e2d78ac28063 0xc6018851111e5) (w 0x101624684971811 0xc4204c50511cd 0x2c242a6403191e6 0x1a442998bb3173a))) (q (q (w 0x16be0c8877a8a7b 0x183655085090c19 0x3022326cc630061 0x29d4256844d176a) (w 0x644087814301be 0x316420286ad10d2 0x10163488781104a 0x14cc5d980071475)) (q (w 0x16fc27c8c0907a2 0x12b4561844d178e 0x20940a180df14ea 0x11361ff86910f02) (w 0x68443481d3100d 0x414226818f0322 0x74e3c08825080a 0x31ba202c1c30c19)))) (q (q (q (w 0x2932226c4f91542 0x2f1c475860d8702 0x269c22681bd10d2 0x101442581d30e2e) (w 0x209419188bd00ea 0x19345ed83110f02 0x1016364803083a7 0x238a1cac3951499)) (q (w 0x101447785cb03a6 0x2f6a0e9c6910d3e 0x172c45e88e30e2a 0x29fc3c088250b9a) (w 0x74c472803111d6 0x2eac1358588880b 0x1fd436286091426 0xe0429586f10ece))) (q (q (w 0x26cc1e28c2684d7 0x9ac43481bd1716 0x209401886a1093a 0x196c32c8bdb0f02) (w 0x1a0c6228ba7188a 0x238c10780310d5e 0x22f42028bdb0e2a 0x23944758781104a)) (q (w 0x2e2a135c32303a6 0x2b5443489b3037a 0x18242c187bf0ece 0x23bc24e8503146a) (w 0x238c13588e90d92 0x22f45ed820f0e2a 0x74c47284050646 0xc43c086af104a))))) (q (q (q (q (w 0xd5c1d241d391d6 0x101616782da84d7 0x113647886cb0061 0xc43648bc511dd) (w 0x113447381d30d1e 0x12545b641d391e2 0xad43da8c64889b 0x193634a8bf28b13)) (q (w 0x31cc3c0c5f91331 0x1f1e53684ce8f3f 0x201e099869909ad 0x318a412c69517a5) (w 0x4943bb41d383a6 0x1a445e947778d22 0x21a62fd89989097 0x22f6218852f0aed))) (q (q (w 0xacc0dc80b11111 0x222603f8b728567 0x1abc01886d111e1 0x16b432644098812) (w 0x27e138809e8c9b 0x247a138c3f51749 0x1d6a1fac07b07d2 0x1b1c0e9475b8582)) (q (w 0x2a9a0e9c40911e6 0x3641d9440981f6 0x236e4258bdf0556 0x2102471c00d14b5) (w 0x116a473c8d9064e 0x3a442b445988b2 0x2396472845b9062 0x2672474c01f077d)))) (q (q (q (w 0x43437a48eb8886 0x27ac5d54107820e 0x3114156865b07d2 0x1e2c0ab86fe821b) (w 0x4e405080af02f6 0xf4c03e884b08ea 0x1cc42c185730c12 0x43c3b187650f76)) (q (w 0x2204492837516ca 0x15240c781bb0392 0x140c27c81230a96 0x2434345820f0aa2) (w 0x263446c858f0616 0xc7418f884113a6 0x25a408b89a48143 0x1ce41e989a71096))) (q (q (w 0x83c15482351622 0x210440c806f0b1e 0x2bc18d8924815f 0x243446c831f0142) (w 0x26342a4830b063a 0xb2459240a193a6 0x2434107868b190e 0x71c18888d91082)) (q (w 0x150c49289c90646 0x1bc5fc87da815f 0x4e615481e901d2 0x2204635839712d1) (w 0x210418a8c7b121a 0x26342c782a90272 0xddc1af413993a6 0x2b0c473896901d2)))))) (q (q (q (q (q (w 0x236418985d1121a 0x1104380417b8692 0x226c0b8816f0042 0x1cfc3d787030bba) (w 0x3a43ed87570eb2 0x7140dd88411102 0x163c0f481391032 0x19dc057834902f6)) (q (w 0x274c050898d11e6 0x21940c78947132e 0x13e409184570a0e 0xfdc45940218a06) (w 0x2512050c1d91702 0x297c1d840af8d8e 0x2cbc3cd41398aca 0x4e609c820102f7))) (q (q (w 0x252a154cb811165 0x2af44b386a509d2 0x1cbc49b896686eb 0xfde0cd8842872f) (w 0x322220cab51581 0x25da064c0b3091e 0x152e37389730db6 0x1582352cac51335)) (q (w 0x140447146db98e6 0x10ba37fc4af0972 0x302a078c0f101f6 0xf1c43447018a06) (w 0x1e6e0e48a6e8e5f 0x158a421c0e91449 0x77c0ec85f70b82 0x3ba0eccb811166)))) (q (q (q (w 0x26bc1798ac90092 0x1c843b381171826 0x140c41640ef8fbe 0xa4411241df89f2) (w 0x15fc23a869700aa 0x1f4c15440558af6 0x15ee3b882a88523 0x252315c5050c55)) (q (w 0x14e43bb409584c6 0xdd609e837484c7 0x303a3b8c1bb193d 0x16b451147778d1a) (w 0x21a62598bbe8fa7 0x3172226c5c10899 0x19d456744b5896a 0x237634a88dc9167))) (q (q (w 0xe82477c59b12c5 0xb2420043a189ba 0x23c632b8c6c8803 0x11623c8c68b0f21) (w 0x166c11444598d12 0x247e34689ac8453 0x270a49bc67713dd 0x1a2c17849638ce2)) (q (w 0xaf62cd82bc85e3 0x1921c7c595071d 0x64c55940658226 0x7c633b81f08327) (w 0x263201fc58b007d 0x260a4ccc9590b2e 0x26724d2c98d0b16 0x26322d3c8d90b4e))))) (q (q (q (q (w 0x2e2a2c8c99d0b22 0xf143c049ad838e 0x260c2d188d88f03 0x26ce5018a34935f) (w 0x236223ac48d08e9 0x25b24e1c9590b56 0x1e8a4f7c96b1136 0x95c2ad47a3822e)) (q (w 0x27de57d823084af 0x270633a83511381 0x280e09081270fa1 0xcc6199833105ed) (w 0x2de400f801b0f19 0x83c37b8a190466 0x6e0f485510592 0x249a199c449153d))) (q (q (w 0x446c478d826a 0x285627c8122924f 0x13044b485351101 0x90c30d4a23932a) (w 0x28d45d484710c0e 0x2f1c45782ad047e 0x28962e68503093a 0x203c32585d71365)) (q (w 0x5d402884cb10a2 0x145424e8a2507a6 0x1d9c3fa87650f26 0x132e2e68bc70976) (w 0x132c4ac84e11709 0x1b5c4ce8bc7131a 0x1454343811706ee 0x267c19487650f26)))) (q (q (q (w 0x288c1778391120e 0x28b2265c84111e6 0x23644c686f7041e 0x17142e885b91306) (w 0x175e59c87588b73 0x2aec4c6820f14f9 0x260c62d8bc9133a 0x11242a64a2383d2)) (q (w 0x1f863f08880945b 0xc8c4928bc30f71 0x1b5c4924a3b91b2 0x219252dc8d90646) (w 0x268e4d18a6f8a0e 0x260c475823d1275 0x268c4ac8b8b0042 0x282c32c898d0996))) (q (q (w 0xc8c49283270d3e 0x25a408b831d11e6 0xc4c48688e71476 0x296c4ce85cd0a86) (w 0x2f1c3dc402191b2 0x22041b284cb931a 0x239e1bb8021044e 0x132a4d1c5a517a1)) (q (w 0x177e1bb80210bbe 0x14dc51dc5030245 0x239e47385318a62 0x132a52dc1a310c9) (w 0x12344ce44cb8e2a 0x15d4281860b0246 0x6dc3dd84f90a9a 0xd945eb88810ec6))))))))) (q (q (q (q (q (q (q (q (w 0x2634107859b07ae 0x89c2ef89831792 0xddc473868d0042 0x21021b2c31f11e6) (w 0xd9601083650996 0xccc54f84630245 0x132e0db89f904c6 0xc9448683651249)) (q (w 0x2e5c4ac8575862a 0x132e27c84cb12d2 0x6dc26585310a99 0x23ac0a98baa8997) (w 0x234a0a9c9591306 0x54c5b084010b1e 0x1b5c4ce873d0cb6 0x1eec4e9898d041e))) (q (q (w 0x1d7c3b189f30e7e 0x25a42ba89b912b2 0xc9449280210a86 0xb2426588810702) (w 0xc7c4798315121a 0x13ec2dc899c82a7 0x14f40a78bb48997 0x13e428181230fd6)) (q (w 0x24342568ac30996 0x23cc1928925062a 0x54e0a98691063e 0x2104082810f0fc1) (w 0x13e451d44cb82a6 0x13ec45e81228a63 0x26745e385031542 0x4342388a348a7b)))) (q (q (q (w 0x12745c584f90246 0x25a41b289590b96 0x1b5c4ce85030a7a 0xbbc1c883291176) (w 0x14f6010822702a6 0x15cc1e985491095 0x154417987630f76 0x16fc4c68983041e)) (q (w 0x1b5c2c3899d178e 0x25a425684cb1586 0x14f4343837706ca 0x182451a43658042) (w 0x2852265c5570b06 0x1eec2658983021a 0x83c28182f30ec6 0x172c24e898d06ee))) (q (q (w 0x45c36b899d178e 0x256419488411176 0x54c177839106ca 0x1ee2086c021044e) (w 0x2564086896909f6 0xccc3e3410d86ca 0x22044e485350d5a 0x150c082810f18b2)) (q (w 0x22f451d4365924a 0x1cfc1148a230f36 0xb241b282f90ec6 0x25a4348831b11e6) (w 0x54c42083ff0e2a 0x1a2c2b5810d124a 0x10021b2c021041e 0x1d8c03584cb8f76))))) (q (q (q (q (w 0x7a437b82f90466 0x260c164853d8b1e 0x15ce18d8c4511e6 0x27cc5b080eb0801) (w 0x1d8c3dd873f0ebe 0xc618d80308aeb 0x24940a985731081 0x84107868b021a)) (q (w 0xc22b9c36512b2 0x43449282f90592 0x16e6010820f0d16 0xd944ac861d174d) (w 0xb242ba89830ae6 0x249418d88f30b72 0x840a98841021a 0xf1c01587b08bbf))) (q (q (w 0x260c4ac88eb1756 0xb242ba85df133a 0x196c2dc831b11e6 0x89c2a185730cb2) (w 0x24940a988410042 0x1ab22b9c365021a 0x22043488c59172e 0x41408b810f12d2)) (q (w 0x21041b289590ae6 0xd96086892502a6 0x15ce1b289d31319 0x1fe22dcc0e914dd) (w 0x13e457045df89c2 0x220429a88dd0d5a 0x2aec2ef89690982 0x1d5c4d3873f046e)))) (q (q (q (w 0x2f1c2dc8b610ea6 0xb242d281e90cee 0x22ec5e480311306 0xd944c6810d124a) (w 0x842b9895900ea 0x2432086c1531082 0x23ca11bc10d0616 0x54c42082370b72)) (q (w 0xd961888924846f 0xc2c47983bb14dd 0x260c0a9884100ea 0x24341b289590042) (w 0x4142eb4573821a 0x1d443288450fb6 0x23cc4c1884112b2 0x2f1c18588bd0a0e))) (q (q (w 0x66c010899d046e 0x13844b48aa91102 0x24341b289590ae6 0x1b5c0a98841021a) (w 0x86086890d06ca 0x43448686d706c9 0x54c108899c82a7 0x43448686930042)) (q (w 0x8de50288508043 0x2434349873d1339 0x860a98021021a 0x2562086c3cf14e9) (w 0x1d120a9c4e9137e 0xb3c06b8a77066e 0x7cc39986f90dde 0x2d9c581802304be)))))) (q (q (q (q (q (w 0xfea06bc7ab0aa2 0xcb20f9c00d17f6 0xbb412fc5c1090a 0x8041e58a011276) (w 0xfa4074878b11e6 0x19a4332812310ca 0x7cc5d584f90a0e 0x8409e80df0a06)) (q (w 0xbb412f856683e7 0x19a43328a131276 0x1e2c4f589bf0402 0x8061e38b511176) (w 0x16442e4839311b1 0x138c2b5880f0842 0x267c27c8b97078e 0x1b044db425f8042))) (q (q (w 0x1e3c10084c311e6 0xff438b8427134e 0x97c02f805118f2 0x1a242b5813d03e6) (w 0x267c271811705de 0x7ce1e989690042 0x80644386c30985 0x1a743eb8c130f1e)) (q (w 0xf4c0f9847d134a 0x138c08b86890ad6 0x7ce4b48021133e 0x1e3c08b82011825) (w 0x15ac4d2869d0fae 0x267c344847d09c6 0x13e45cb42018042 0xa14143874884bf)))) (q (q (q (w 0x160c0f284bf05e6 0x23642ae8bd9041e 0x17c20c88af0772 0x21944e88b01113e) (w 0x265c2a68507031e 0x260c2a88117128e 0x1eac3ef8767034e 0x1a743eb89fb0fb2)) (q (w 0x11f4271856b134a 0x804010899f0d12 0x89c06b428584be 0x106420f83b90ba6) (w 0x2744580896300be 0x1f7c3b387d90ad6 0x63c2a640d78d3a 0x265c283886501ae))) (q (q (w 0x97c0d38117128e 0x1544142899d0ae2 0x1a743eb89fb1306 0x2694344847d09c6) (w 0x35e2b58021133e 0xeac20c85eb19a9 0x1c845808ac900be 0x1a743ec87ab0fbe)) (q (w 0x31e20d3c68909c6 0x17ac1d5801d0046 0x1c842a8855d0ab2 0x1a743ec87ab0fbe) (w 0x29ba011c68909c6 0xee45d088190342 0x8044cb81a70046 0x1314253877704be))))) (q (q (q (q (w 0x1a743eb878f022e 0x11f4271856b134a 0x14545ec88d90d12 0x260c010899f01ae) (w 0x26cc23881228047 0x26742e784170786 0x14545ec88d90046 0x260c12f84f901ae)) (q (w 0x2672011c021133e 0x17242e088d9071e 0xf1c27c8b97082e 0x267c27181f30046) (w 0x25a408b86890042 0x190428e8a388047 0xc5c59140d78c7e 0x23cc06b820f11b2))) (q (q (w 0x25da06bc9770ce2 0x1a2c12841a78da2 0x1fc43d41f3841e 0x94636c89248403) (w 0x18fc5bf425f8632 0xa1e3738976850b 0x1f74262863f0d39 0x15c14c43378f1e)) (q (w 0x88e2d682230afe 0x19c450c8cc113d1 0x12bc01a8baa86cb 0x122c1f781230f16) (w 0x21bc1008421083a 0x8063c083c71942 0x169c4e1849d034d 0x1aac2578b9087df)))) (q (q (q (w 0x2a14129812305b2 0x154c45d8697165a 0x48a16cc7810e5e 0x1b444bb84f917fe) (w 0x161c1e3878107de 0x26344e189af0b4e 0x2d2a1f7c8d90b32 0xfac2a98bf705b2)) (q (w 0x1ce411943fb8d2a 0x106c28a805f111e 0x122c30a8055040e 0x13e40d34055988e) (w 0x45c02a841b8246 0x1e040f0884109c6 0x25a465083c70402 0x236416c890d07f6))) (q (q (w 0x106a02ac55307de 0x15602a83e70f02 0xf1c2b084511439 0x241a02ac0550aa6) (w 0x25dc010899f0632 0x1474262420184be 0xb6631f863b04bf 0xfee0a287090295)) (q (w 0x9d613a84550c0d 0x34c1fd876f11d1 0x29d2069c11515d6 0xb4509441b8056) (w 0x2c2a228c665101a 0x44426144558b56 0x15660928154890b 0x256a21bc46f086d))))))) (q (q (q (q (q (q (w 0x1d044fb446f8d96 0x1aea2b3c2090ece 0x14144ad457186b2 0x74a2c8c9690ae7) (w 0x1b1c2c8435586aa 0x1b444ad45918da2 0x127461045a78a0a 0xa9404882648b73)) (q (w 0x1eac2f7825d03ca 0xa96363896884cb 0x25da1b1c36303a5 0x174e0e481b90f9e) (w 0x177e27c8b970831 0x24322f5c0f71635 0x2b7c34e463b8612 0x1c5c38f89a70fba))) (q (q (w 0x54c42046418d02 0x10fc06941538402 0x97a069c55d0ab6 0x15212fc1170d02) (w 0x12fc12f40558b62 0x190212fc78f146e 0x1e3c26284bf8d82 0x2c040a4863f0e2e)) (q (w 0x1c5c3c782d88cd3 0x1a0403a8ae31602 0x97c3eb42d9822e 0x83c1c980d70d3a) (w 0x35e4bb81170d02 0x193c17c822b01a5 0x97e1c0864081a7 0x15743b78423077d)))) (q (q (q (w 0x8ac32786fd07c6 0x2f6426287770986 0x1d408b868113be 0x2dea1c9c06b00c6) (w 0x69a1dfc5530b5a 0x1c5a1f1c8650a0e 0x138c0a48b01050a 0x17c03a88ea850b)) (q (w 0x1b4436782850512 0x43c34084e30a56 0x13a41c742898702 0x29644ce898d12b2) (w 0x140c0918aa10fd6 0x1a04100884109f2 0x2004020438f895a 0x1fac09144238976))) (q (q (w 0x1aae25684f90a06 0x1544ac825f15c5 0x1aac4bb84e70082 0x22040c8810f0976) (w 0xfbc1f182011082 0x25a2355c8d90c76 0x22040c886ab0512 0xfbc1f182011082)) (q (w 0x35a355c8d90c76 0x138c38a89590046 0x43c1c7402392d2 0x69c10088411102) (w 0x2104355898d0046 0x236431d83ef0402 0x256406f842281af 0x139c3208ae3028a))))) (q (q (q (q (w 0x15321c7c2011082 0x20641c9849f0a2a 0x1f5c03787ab0f1e 0x11f43e28b010fb2) (w 0x23644a380551306 0x138c08b868107de 0x256403a86688847 0x138c08b86810846)) (q (w 0xfbc011898d12d2 0x236410088410c76 0x35c29b8bae8847 0xf8c21181a11032) (w 0x108e29882011082 0x1e3c28d865301a5 0x3843b387210f56 0x1f7c3ec87d700d6))) (q (q (w 0x11f43e28b0113a2 0xb644ac80551306 0x26342118977034a 0x25a4011811709c6) (w 0x80442088d9128e 0xf8c31d868107de 0x10dc2f5880081a7 0x19b461c405780ae)) (q (w 0x15c0c581850676 0x14d450384cf0d2a 0x1e2c2f5810c80af 0x15e02b812d0262) (w 0x2ff440c829b0191 0x2c043a0898d0342 0x2abc03a87df0fd6 0x1f1427c802f0066)))) (q (q (q (w 0x54c53a8bbd12b2 0x4c43c585eb168e 0x8044208105025a 0x11f44c184ad0d02) (w 0x23dc5c589588067 0x27ec3eb869d09d2 0xf4c4c6820f075e 0xcc50384cf0d2a)) (q (w 0x14d402b898308fa 0x236406b80d3034e 0x1a041f782011082 0x14c2019c3e30c76) (w 0x2c04274895909aa 0x724087881900de 0x12ec02089771392 0x1a0410088410722))) (q (q (w 0xe4a02bc47d031e 0x1eac3c788190ba6 0x2c043ec87d700de 0x251c08b84e30f8a) (w 0x11f44c1818f0d02 0x1484306898c8193 0x2a8a069c7670a92 0x1cc460a825503d6)) (q (w 0x18d43b285e70c0e 0xe0437886bd093a 0x83c2c1860911ee 0x11f44c18947132e) (w 0x1fac547812282a7 0x1ecc3df8153131a 0x13a44ac850301a6 0x72440c806f1602)))))) (q (q (q (q (q (w 0x15c4bb89c9020a 0x3244b48041095a 0x804420839108fa 0x177a02bc18f0d02) (w 0x17ac1698549156e 0x200427c83c70a06 0x97c10e40c99176 0x2724064895909d2)) (q (w 0x80442083910a86 0xcc1d18057034e 0x236431d83ef07c6 0x22041c0838e8193) (w 0x20640e481b912ee 0xfbc019818f0192 0x2722064c8d90c76 0xe44064810f0da2))) (q (q (w 0x18ec01982011082 0xb6414489c88193 0x138c4c6805512b2 0x15c06489690046) (w 0xf8c019818f0746 0x236431d839107de 0x267a011c2011082 0x5ea011c0230636)) (q (w 0x49c138403384e2 0x15e168840480ab 0x74a064c31f03a5 0x141401040d38636) (w 0x1d7c4f989c102a7 0x45c164820f05f2 0x69e4e98988830b 0x616430883d030a)))) (q (q (q (w 0x235419280d30b0a 0x141c34289550646 0x616346818484bf 0x296427c85031689) (w 0x97e4aa825f12ca 0x32ec144c06f055d 0x15d445882610466 0x18b400d86f706de)) (q (w 0xc4448482c9041e 0x263c1c8858f0d06 0x69c46a81e90cee 0x1a44622897f0646) (w 0x284c44a8bac84c3 0x17641e983c71756 0x171462286590cb6 0x1d942ba879312fe))) (q (q (w 0x235416e820f05f2 0x69c08b868d0592 0x9844b283111212 0x97c4b98323107a) (w 0x97e069832512aa 0x260a130c20f0a79 0x1072168c6cb0002 0xf1c5d587b10056)) (q (w 0x1b2c4c642d98b96 0xe3e42e833b8a22 0xb6416889850aea 0x1d943c985d907a6) (w 0x196c32c89d305ba 0xb4608b82c90e7a 0x45c1648985071d 0x284c01a87b085b3))))) (q (q (q (q (w 0xe3e2e583c71756 0xb24168c2d10ca9 0x274c48089790f46 0x196432d838f0cf2) (w 0xb421c9c2dd0e7a 0x1cf433c82c9022e 0x1b2c000890c85a3 0x97c191831105a2)) (q (w 0xb6411c42d181a6 0x274c39e839305a2 0x34c12f83230622 0xb4636589268473) (w 0x6a11cc3230472 0x15d4510829b06da 0xb24107836f0b1e 0x232417d895f0cee))) (q (q (w 0x19e41c7823912ba 0x274c39e86590cb6 0x97c19182dd0722 0x22c4144423981a6) (w 0x8cc2ed825b1976 0xdbc37b85750036 0x1a0c0f4858f0c5a 0x308a144c20f0592)) (q (w 0xe6c3188639052a 0xb242ba8bd6852b 0x172c561823885b3 0x17ec0e8423984be) (w 0x7461cd8387071a 0x210a1b6cac31295 0xa221cdc9c10eaa 0x25444a783af8cee)))) (q (q (q (w 0x2b0c1f1c5b30b7e 0x231c202c0011296 0x23ec36589590646 0x34c1c882390622) (w 0xf8c463423984be 0x2b0c18885cd11f6 0x97c06983911296 0x1a7c348895e8847)) (q (w 0xe441d7449f93a6 0x13742e587f1093e 0x196c1c7895c893f 0x172c39e8ac30cb2) (w 0x127c56182fa8a37 0x108c2e583230a36 0xb741c8823909ba 0xe9211cc25f01a6))) (q (q (w 0x179c14d833f052a 0x163c316836f0036 0xc8c41189d3106e 0x19dc2e58311104e) (w 0x196432d838e852b 0xb7441a836f8422 0x8e4417832301a6 0x20ba28dc25f064a)) (q (w 0xc9411c851b052a 0x20d211cc25f01a6 0xa5432c865b071e 0x20bc19182dd0e7a) (w 0x5d40288850852b 0x28d228dc49d140a 0x11c42358505055a 0x2e2c27885031686)))))))) (q (q (q (q (q (q (w 0xc442e588ff093a 0x2ec229ec25f0472 0x11c460589350512 0x105c15686751366) (w 0x274c282851b0042 0x2e2c24e84f10b96 0xab628183230722 0xab228dc1990285)) (q (w 0x25aa156c5cb1586 0x83c17c857506de 0x45c46582c905ba 0x15d44e9896c8aeb) (w 0x15d634384fb12b6 0xa54191853d055a 0xc94069825f0472 0x27042838854855b))) (q (q (w 0x83c17c875f13e6 0x2f1c000895112b2 0x231c34382c9022e 0xa54156894d0646) (w 0x34c12f83250472 0x34c12f82950846 0x23ea11cc2ad064a 0xab411c825f8622)) (q (w 0x231c1c883e28473 0xa5618888fb0646 0x3a44e0810f0bad 0x72442a8871114e) (w 0xb240c781c3037a 0xf8e4d384c0855b 0x108e16489c10ea6 0x1c5a29ec3a106d9)))) (q (q (q (w 0x204429e83e387c6 0x14f621188550382 0x229c1cd84dd06d9 0x6cc0dc88551022) (w 0xab44a6853d10e2 0xc4447d82c9052a 0xc9411c8323118e 0x231c1c88404852b)) (q (w 0x97c14a89590646 0x217408b898484bf 0x15d4316849f12be 0xbea14ac4fb0592) (w 0x13ec1c882950002 0xdb626e8392852b 0x274c14a896b12ba 0xa56288831109f6))) (q (q (w 0xa5446582d10fe1 0x195c35d85e70a0a 0xa562e5873d073e 0xa540ec839f008d) (w 0xb461c0835e852b 0xdbe12f82dd06dd 0x21342f38c6918a5 0xe4e0f481c31712)) (q (w 0x2172202c57511fd 0x216c424884d0512 0x14f63658404893f 0xd4424fc49f0386) (w 0xc444e983910cea 0x26341d7890c8aeb 0x10122c2c8d91306 0x130443c86cb037a))))) (q (q (q (q (w 0xa241618753134e 0x174e16486750722 0x1d7c42d89f31381 0x83c20282f90386) (w 0x25743d1897906da 0x1cf433c82c90ba6 0x172c1888ac313a6 0xe4c29e436d8aea)) (q (w 0xe8c1b689011206 0x19d42e5831113a6 0x274c1c8849e86db 0x10121c9c3110cea) (w 0xe0438f897b0e0e 0x3a44e0835f0eb2 0x22fc46482c90726 0x161433a857506da))) (q (q (w 0xdbc4e98ac30622 0x172c11c8391052a 0x6a12fc32304be 0xa56316858f0d62) (w 0x196432d838f106a 0x19d44e9873d106e 0xc44413882305ba 0xc9412f882f0646)) (q (w 0xdb4000884086db 0x20c21b6c32504be 0x20bc2e5836d1586 0x97e069832504be) (w 0xc8c46a81c30309 0x2704000899c830b 0xb2446f871913e6 0x69a1b6c83d03a6)))) (q (q (q (w 0x147c1d087170156 0x2f2c0e0887d102a 0x25cc26e836d10c2 0x23540c78391030a) (w 0x74c18889090646 0x2554192883d0636 0x982055c25f0472 0x26220c2c2c90d16)) (q (w 0x25fc33b89d30512 0x23540558965163a 0x74c18889090646 0x97c4aa883d0636) (w 0xa2a055c391064a 0xa0c308821304fa 0x14144b941a786fe 0x38a0e0c8f70da2))) (q (q (w 0x266a071c68103d2 0x8e605581c18382 0x31da130c3e9082d 0x11cc0c1427d8d32) (w 0xc240e94183830e 0xa0e47b899a830f 0xa2e09a812f02f5 0xc262da83eb169d)) (q (w 0x1fa21b6c5090015 0xf945ab436f81d2 0xe4e34c8c49071f 0x20ea1d0c2bb0be5) (w 0x1b1c440440587ce 0x138c3ff8111093f 0x74c1528aab08fa 0x9bc01c80df0202)))))) (q (q (q (q (w 0x161c20a82750c0e 0xe8c31b86351562 0x26b42a681bd0392 0x1424e817508da) (w 0x101428285070cf6 0x1ff201cc3c91882 0x4444fa81491706 0x1a743ef8721093e)) (q (w 0x19ec555805f09c6 0x3014282847d0b22 0x10642c385c100fe 0x310401c8b4f00fa) (w 0xe624e85070792 0xe2152c4f10a99 0xe611c83930a06 0x48a1c9cc1703a5))) (q (q (w 0x105628284058d8e 0x35c440839310c9 0x1a743ef87210d8e 0x16e42c385c108fa) (w 0x1274282883b082e 0xe4e271867f0a0e 0x26344c188ab03a5 0x16d436380d711b2)) (q (w 0xee41e389b30b9e 0x2dac238846b0726 0x138c24e85050a9a 0x28fc1e389a481af) (w 0x1a8c43981d31422 0x127415f85cf062e 0x74a1c9c50710ca 0xe4c31d83ef147e)))) (q (q (w 0x35c36389c910ca 0x14142a182ef0722 0x210206bc4150a0e 0x14143638393861e) (w 0x8e42c884f901ae 0x2a4462c82d281af 0x421f7c699025e 0x1a6409a886909aa)) (w 0x26b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,287233524986002379870711488553),(16,138555177050236),(17,1135013221117526140),(20,515044718053547161499015979150),(24,136902150684724),(25,72544072541029182968316036),(28,557133773322124203129974947912),(31,487330874865100098759794080912630209519623),(32,8412530502476195242009),(35,76473450452703651844030626),(37,129659876868988179732037639),(39,419247152002720570091537204958547650068484),(42,1040449725516685447),(43,262463237633895815541051154436),(45,136904701681879),(46,124825391300854247923982358),(50,2393579375478051402244477753171975),(52,136902150111256),(59,178283314408939000453610389508),(62,936859236700397701),(74,1207024624592855044),(75,1040449724912705683),(79,918838238302544004),(80,139103724937379),(82,4683326650489069007793946632492502229574647825),(83,136352327770232),(85,136902150586440),(86,62870046294216368882516103),(87,1116972980930379901),(92,67103020661321796974485639),(97,1116992774421545013),(99,1076480171736342663),(100,16711360564),(102,68009752068149049088393352),(103,125357748953220),(105,16711688244),(106,1026936177184374916),(107,4564072060821073248904849031823432),(110,8892371093253386739848),(113,589389831148933593887071727187271079895062),(119,7646768028665764856098722242854937),(120,932334193576419462),(121,125357748822163),(126,115461875736729),(131,14647012049144898576388),(133,1008912431684780056),(134,125908510998661),(138,84628054391816724827807751),(140,1396163717401862163),(143,26599578012717785949642777),(145,1135026966690889852),(149,100615985537171),(154,8302003219252859297927),(156,594281345004146879235148103814),(157,1491011),(160,1139543212245352635),(169,16711950460),(176,8892199942722308792465),(185,1121501870599700534),(186,1035950524204638342),(189,131951194325124),(193,7637807818416556556438),(194,31133566345106709893292054),(195,12953509940),(196,123158188204128),(201,47189743978921096183509524786616369169),(207,711652310518341665),(211,8620910540316193182620555850170415),(212,702645111263600673),(214,4169428086949006450729),(224,16644964464),(231,564564133899171536574528807044),(232,596757225119624645330263621791),(233,1474612),(234,1139543212245459092),(235,1085491220154163345),(236,139103590490275),(237,12886237208),(239,136354543026296),(247,881448370804924729788666847237),(248,59156325144639835976200670332001132549),(249,33249260523575288963399721),(250,51509734935509093791522631834990166022),(251,6004316231099598000573751083728900),(256,138550613057660),(257,810742502202318980),(258,1121501864626929688),(261,2109588500407897883215809248149512),(264,136905708413157),(267,10846928735012546469894),(268,3247018808627060711455),(269,10847144912193109417990),(270,84628054328759732505067537),(273,596759038545247553771170816135),(274,819750800968704134),(276,89464311009554755215458329),(279,105564391350312),(283,596757224935062633399576690824),(284,131954348261448),(288,1769972931565568044),(291,36574286156390378747912223),(292,89464347903039054343864345),(294,402911604467305548626650698080924291088388),(295,76171514150221969146577059),(296,138551351017569),(297,102266259734690),(299,881448370804924729788666880045),(302,107598678058756990325727277),(303,1121528811319328840),(304,8560226112736668975239),(305,1121516718168203417),(306,69288544868722721246115820953237954577),(307,2454458795566506023752210066104342),(308,131954281611304),(309,58337681351883070110957725),(310,851279296895164548),(312,1040449725516660871),(314,138554371768461),(317,732891939054826197901163962393),(318,9335020885730118615199),(319,16644964449),(321,138555110064240),(322,2454463747326663160739470982168584),(323,1135039062526099577),(324,2353036843725960079999665409695769),(325,1080982120351064196),(328,139103590449315),(329,1085497268139057319),(330,37783211971508552973328425),(331,626473221542612510257459929129),(335,14610298719827592028177),(338,123709756670112),(340,1966243),(341,136904097587350),(342,306287364843642956155075181799184739409945),(343,277330607695589446404865884176),(345,515044718680813029445344657553),(347,72845455265533977341075592),(348,13245154096577637564447),(350,255042247670882120309248696342),(353,11363649245956354228265),(354,2150098843603716468584700197396484),(360,287228385464641857924936966164),(361,8043748802220925706402),(364,31133566376633007601950745),(365,2150098843603716459575852614696964),(368,1387141674136010772),(372,139104060145843),(376,8376907544552654404374835960995895),(377,1396149973036613654),(381,1121513960731312182),(382,2231322579063310946018978504687638),(386,71938096854073946101964942),(388,8892371093253386739845),(405,8892393615649570152624),(408,11437512783995016241174),(409,1013428127416975519),(411,8681893885409724608926462415396886),(412,1270082716897075218),(413,126454374121569),(414,9224241334949502181530),(416,10939760727),(426,869298643609600052),(427,869298643609600157),(428,626470506366834265832541364386),(429,76473782548131927001776290),(430,72846488530926476014780590),(431,287228385538451353318900047892),(433,139101174472756),(434,51177732271744540592822693277680771078),(437,139104865599608),(438,1013429776751501445),(439,1032474637598514404287347662873),(442,1117010368754556953),(446,13171371602989692387336),(451,869299742987010207),(455,1108009217821368521),(457,1135013221251383320),(458,272377942209160293484603891737),(459,136355549724864),(461,309511608144956658305802051592),(464,8892375591354986143917),(467,80273342496835),(468,1085497268139319472),(469,262474421489161483201370275844),(470,1085493418707771593),(471,277329702366310821784260517913),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(477,250090486701993780275893706760),(479,1085494519158710445),(480,1459221260285812740),(485,8560320698774204096645),(488,1026932878649892996),(494,1906764406486521671394827677384724),(496,12027664488512367419398),(497,1265541735417896985),(503,68010010372119423368839315),(505,999917328669024391),(506,8449545648294411444359),(507,5829873724570430832665),(508,1035941177416278150),(509,8296198800915111078599154133573652),(510,1035945575865442438),(512,886454532439467932373360123908),(514,1135026966690889849),(515,64987400661665223802036359),(516,115458989695109),(517,1032476148755788922574353014804),(518,1121528261563514904),(519,8523395679379461947524),(525,118210654445701),(529,4611933745546032029721),(530,15053020595190753755202),(532,923326993851793540),(534,1026932878649893001),(535,932334193106534532),(537,71335183677961894102401192),(538,986377388634980484),(539,126457260597391),(540,15101182115),(544,1080969473349263401),(545,76171218578922891765350472),(546,126035128835749417312296977),(547,1044961022799651021),(550,1085493418036633776),(552,574473397017020715468198314121),(553,105564391579688),(554,812125239024240087946303447065),(556,886468435123296014099766976591),(557,7895909108658213396501),(558,609136020496080754006604038278),(559,13208332683068297371689),(560,71335072983965762309210276),(564,217895582757038166813528195080),(567,123159664631894),(570,72846562295392469364818062),(575,9150485859658302169097),(576,8892375592454497812616),(578,103366625961301252495368217),(579,2271892347914856037619194541916176),(597,11363649242107861958661),(602,1108003719121936531),(606,8437739917780722073242583626604582),(607,84931503408420131189481494),(608,1396146124611641369),(609,12617996333166656798742),(612,15237433991633413128214),(613,1052338497703708889209842769924),(615,122060220711062),(618,1013428127551529110),(621,11363649242107862032389),(630,1040449725517078678),(631,15385147559110341443610),(635,26598766346961997491544072),(637,136905372655817),(652,1139548160852983981),(653,84625951183758698876117000),(656,127008492937417),(664,138553566281852),(674,609133602644441514852582883474),(677,138554573062265),(682,15436906723),(684,7932820615056929751176),(691,1072091741169988442425332670500),(694,1022570210552941657016003649558),(695,7261949422343466637973225424478281),(696,626473226634521940825541714082),(697,139102582997078),(699,9187514498681872695496),(700,17614238555785433272282474879794749460),(701,15369576611),(703,1071984270166769830),(704,864771401797632121),(705,13208364209366676987945),(708,9335137994714264248482),(712,14362288214),(723,139102583201878),(727,26598397344523780110884872),(732,596756620472179847682552504489),(747,11400231966485950660616),(748,12618009843414642122777),(750,89464348038143194538647559),(752,11363757363134139375652),(753,277331515939669825596911108140),(754,32702415023542671729326757736682542253991788879876),(761,8892375591354986004653),(762,37480832969660160073408558),(769,131954817695809),(770,1135039063399170220),(771,1135037413527748780),(775,711652309847171095),(777,1080969473886527512),(781,131407076245678),(783,36573216047056474777821209),(784,122060220711091),(785,1121523315841564768),(786,762601591827481013987880181787),(789,16980230240),(790,3984960646211910934569),(793,8892402627796626940069),(798,93091900341310668878880793),(800,84931503408416281153953814),(802,232759326963731751916120752136),(803,65894242622850078675615876),(804,108203399286036679835312166),(806,1085494519158989007),(849,8892402623947866505385),(850,1135043461647171704),(877,8707908163813708087502),(886,131956429291616),(887,1751936540138848260),(888,1396146123605008409),(889,1769950938648330244),(890,1787965337157812228),(891,10957829906074121445417),(893,1823994134176776196),(894,1842008532686258180),(895,986396082614501511),(896,1013429776751591464),(897,3514653),(898,3547445),(901,16107962433),(904,1080990367828746281),(905,3481873),(906,3800421132487614603289),(909,3449113),(911,3514649),(912,3547417),(915,3416349),(916,1085491219147260063),(917,262470492037476332793191841836),(918,3383583),(920,3514655),(923,252559716987521837668862312452),(926,136905708413129),(927,3481897),(928,3547433),(929,14942340130748496445506),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,3187015),(935,3252549),(936,1040453574143393993),(938,2531609),(941,8892402629996791210129),(942,2924855),(944,3137847),(947,3547447),(948,126034354072493372836585513),(949,886396201694690895436865437737),(950,80273342496875),(952,8301967182756440096913),(954,262472003526792244406432153644),(957,26598397344524330000916488),(958,3481929),(959,3514697),(961,1026900988382969956),(962,14610298737421724516418),(963,900800198816596040),(964,864771401797632064),(965,1134987379439861884),(966,7932955736241568268423),(967,3383639),(968,103669226418631032005124134),(969,3514711),(970,131951596871704),(973,1013428127551463569),(974,963850593599782998),(975,8892371100950639263949),(976,139104864895072),(978,819735405523927094),(981,3416421),(982,309521885896220999687650746397),(983,3481957),(984,616566985794377865346520776836),(986,1139516821281816738),(989,3481959),(992,869283245211238428),(993,2271899778577775274351287710793772),(994,13872496534515737878569),(996,1035908187637710950),(997,9150670547930928717944),(998,684627416702812184),(1000,1008886589873487968),(1001,9076883578784258318534),(1002,657604719426961424),(1005,93091014645392451370721300),(1009,103366958002694579468787734),(1011,3416445),(1013,1040455223410835663),(1015,138555109081185),(1017,2924825),(1019,39549238965584192134316546891953938440),(1024,125908511432852),(1025,419247152002633912475140212972383449022470),(1027,8191322758108935544991),(1030,70126147096801536703266948),(1031,1085493419378811016),(1039,13208945173718607781929),(1042,127008492937414),(1045,99135754568056224505602065),(1046,1117012568181407864),(1052,1121519465470361654),(1057,84628054238687739957616648),(1059,8486204919017993150497),(1061,136904097587398),(1064,8892375602350102446216),(1065,107603142224867123278454820),(1071,14905446623357811671084),(1079,125907571515539),(1081,1085494517682479280),(1089,8265123243003834048608),(1092,7785431311701242953865),(1093,287233222680611878381962993672),(1097,8560329707622524969126),(1099,1035953269896061033),(1101,13134545706772720951337),(1103,14942159953224739758086),(1105,869283245211238424),(1106,1335320),(1110,299617156656059775173943246868),(1111,8892344063958369771656),(1113,11363757328498919055401),(1114,1139536613632090276),(1116,8194856086002234362810171000070164),(1118,9187514500331408646344),(1122,693273021577906737622934560788),(1129,10920940888539839766533),(1133,9187478466033005797508),(1135,693273021577825671729526317081),(1136,3813588059840100953665745196412329075820142596),(1137,810733705035423879),(1138,7896017197252722999317),(1140,1459208065542299657),(1142,15089733919008555704326),(1143,99135717629532080812924953),(1144,626473528865958842727098843298),(1147,16913399929),(1148,9298185943824139755625),(1155,16913006713),(1160,287228385538451353318900097044),(1167,36876517584271886373928979),(1172,812122821762973238486863740936),(1174,2150190453584585897409895756611588),(1176,9335137994714801275044),(1177,125359358943332),(1179,881506399096678753204311326725),(1180,138003139313814),(1181,1031448572972048548),(1182,10846928735012546469897),(1183,58035154496824818998247447),(1184,103367511432038939214684179),(1186,1116972980930379896),(1188,7932901679850289528979),(1193,65894242622850079749456006),(1208,11363433064927097757716),(1213,8301791526421677801502),(1214,108202919607636518030991401),(1218,2048763556934763688188181169250326),(1219,8892393620597372477639),(1224,9335183037310225391812),(1226,11437373174605322559513),(1228,9298194951023394496617),(1232,1044949476249731207),(1233,89464237222577361335427080),(1235,3383607),(1236,217896187293743957622208512008),(1237,2393542229418190921537392270819348),(1240,2393557092255444932944096265420817),(1241,76171219038349435975893189),(1242,12617996333166656643094),(1243,11437512784544503603222),(1244,11437373172956055117855),(1245,6936791021115222950025),(1246,115462211010693),(1247,115462211281029),(1248,11363757328498918924313),(1250,16107700321),(1251,84120693112872),(1252,9297884160865784561694),(1253,108203214782563847118823494),(1254,9150310206077084893214),(1255,869283249036984350),(1257,16711999689),(1258,1085487370991116421),(1259,2548021),(1260,36572293687334791633207316),(1261,8707894651363880632489),(1262,65974992961560),(1264,999917328266420359),(1265,8486529217774857560160),(1266,4888650044064973364516164249895046),(1267,76171219038349435975631020),(1269,896315842521899142),(1270,84628054139608548155506696),(1271,881482829618542753614930550825),(1272,1044947826982305928),(1273,3416373),(1274,84628054391811227068342280),(1276,1013428126947205273),(1277,3383655),(1278,131951596675096),(1279,255046176163273525740431646761),(1280,1062975421308903557),(1281,8265109703064537825376),(1283,135254830145686),(1284,1396151622304153638),(1285,16712007911),(1286,1337602078234935316),(1287,876598),(1288,72241878047169870420320452),(1289,1044961022799585444),(1290,1135030814981587068),(1291,138555110064248),(1293,136353804632183),(1294,76171182117838041390874820),(1295,2454463750953809558968432324673544),(1296,11437512784544503603238),(1298,623997044324446745268483309737),(1299,2150158270771006118234128973406212),(1300,76171440408285519812329668),(1301,89464348029142593159110694),(1302,123709957972128),(1303,262470492037476332793527459884),(1304,812120101421584147896101642248),(1305,20106967047813607907172984244184227860),(1306,76171219038349435975893196),(1307,124825059259460919339827225),(1309,1135030815786909820),(1310,84628386437713650757320721),(1311,36573843357952170841579545),(1312,11400484171913575432200),(1313,131956428709984),(1314,16980295843),(1315,12138353934861957496840),(1316,756683907134595081),(1317,9076811512392852299977),(1318,93695551328666361425813529),(1319,864776896871931929),(1320,2048741269480584687254327867416598),(1321,8892393607403165769904),(1322,1121506268646277172),(1323,819741999438700567),(1325,9297861642865567080473),(1326,11437512780696078565398),(1327,1044961022799282309),(1328,84628054238689389224984581),(1329,89464237222577360865640456),(1330,10367340402996542652436),(1331,89464237222577360865640473),(1332,84628054184645643940839441),(1333,626467786025566774630070681732),(1334,8486484173537817460935),(1336,1080987064260624449),(1337,6715326495144419672197),(1338,14430011540),(1339,11437512784544503373843),(1340,1085498367650930864),(1341,10957762314144546193416),(1344,12618036865012607475737),(1345,138553498476640),(1346,9076883578784056991945),(1347,2150128559605231334346751075393563),(1348,138555109081201),(1349,136355548995704),(1350,136347495702615),(1353,135254360244374),(1354,9150553435095270719608),(1355,900799093062967305),(1356,8412697197792869286036),(1357,103367511454560235886788630),(1358,1085491220154278048),(1359,1013428127618302111),(1360,1085491219684516000),(1361,389300641935207681905832873525591345864708),(1362,1135024764445753439),(1365,138548666638360),(1366,1139548160853319868),(1367,8412697195593711812805),(1371,122060220211335),(1372,13208332683068834390054),(1374,1117002664724062233),(1375,12618036867212637823049),(1377,16712007895),(1379,1085473625552068770),(1380,10330573015638421454853),(1381,886400735277397602011667947561),(1382,7674777890300112208007),(1384,9150589481488032718968),(1385,9335169512214403211384),(1386,1396163716931960863),(1387,68009825913684786888851607),(1388,76473745681695617137934504),(1389,981897982156210240),(1393,84628386370159656816549910),(1394,15100829820),(1395,968387732626989206),(1396,72845455265533977341075596),(1397,2804229396311583113222),(1398,10330793692020162609172),(1399,9150553421901131186296),(1400,1135043453593198689),(1401,3456759802610970293228846808983953707041439748),(1402,2941239),(1403,1335417),(1404,16912769145),(1406,1044945627757215877),(1407,12886237309),(1408,2454463750953809558968432324689928),(1409,107598678076773038438522948),(1410,123160269275294),(1411,136905372786903),(1412,1035942826683719814),(1414,108312969494662),(1415,9187550532426693943479),(1416,31133566412661804285370376),(1417,1013429776953188487),(1418,8412679160296561352741),(1419,89464348029139843910148101),(1420,1008926177124515936),(1422,136904567349449),(1423,2109588490735310581555671108583432),(1424,70126184003803232857030790),(1427,72845418376549429549342860),(1428,9187167679723686887478),(1429,108202698242201285109932073),(1430,8892375605650314944687),(1431,80273342496881),(1432,74961333834901890245099640),(1433,105563317608472),(1434,16644571233),(1435,1116972980930379873),(1437,7708197100478817945883887129821220),(1438,8377402724799867251619418779992086),(1439,11474018942780788867080),(1440,131954281152609),(1442,1080983771162443888),(1443,118210990350469),(1446,103366625961301253099692054),(1447,1044949476249747589),(1448,13154820243),(1449,138554572800097),(1450,138554572144737),(1452,1080969475899793462),(1453,7895918079571503816727),(1454,1117002665260949529),(1455,1067478469435760772),(1456,11363649242107862130708),(1457,981897982155882520),(1458,11437274089914821238809),(1459,107598678058758090038738980),(1460,1837510434241421316),(1461,1013423729102028959),(1463,138549740380200),(1464,107603142224867673168977988),(1466,74357424376962982666748038),(1467,945868635180155013),(1468,93393320049403090404974596),(1470,1085497268072390820),(1475,136905171460325),(1476,8892393620598513279152),(1477,1085491220154228896),(1478,36573843362459620236214292),(1479,3088695),(1481,10330856742414945779720),(1482,7932969247040450379935),(1484,8264843959344669401113),(1485,13872496543862660726837),(1487,124825059259460919809728537),(1489,9335133426783810166805),(1492,8892393616748611764393),(1493,125908175888532),(1498,1108003719927685270),(1499,11437373172956055117849),(1500,2474746160557239841457292339200020),(1501,93696104730988573517668377),(1502,14094540948),(1504,12617969311018800898073),(1505,136905372655785),(1506,136905708413159),(1507,16712081639),(1508,16711999717),(1510,136347764326487),(1511,136347495620673),(1513,135254830145734),(1514,115462211051653),(1515,11437445230550093045801),(1518,999917328669073543),(1519,136904097587335),(1520,2393557084698662332589892580884502),(1521,9335137996365948010660),(1522,8855419053362740609158),(1523,5132046384530070529386114024505440),(1524,8855450585157538005193),(1525,11363757332347545362452),(1526,113643491687314119574593577),(1527,1013428127148531847),(1528,11363739317949035880468),(1530,13872496536165005320245),(1531,127008023060630),(1536,609132393718621912320921845910),(1537,1013431975909269657),(1539,93696104915636158239940630),(1541,981897982156013608),(1542,1008926177124515961),(1544,2150190453584401461496005454520324),(1546,107598678076772488547999780),(1548,7121262956101197283358),(1549,70126147051756743531069572),(1550,2535541387422846513728734063919112),(1551,869299743725289634),(1554,72844901930781155439952032),(1556,9150598493085333971064),(1557,1108005919286091926),(1558,623994323909329222978881552548),(1559,74962182511230070920511590),(1560,1544798997779505174),(1561,131956428742752),(1562,138554573062240),(1563,1112516666678870180),(1564,8486515705881766191264),(1565,126456051982423),(1566,131406069620886),(1567,13825712261),(1569,1693419987324829749),(1570,136905708314825),(1571,1085494517682479270),(1573,11400484168065083408392),(1574,2454463750953809491419386186244116),(1575,9335174030108284944436),(1576,113643491687322915667615769),(1577,11363757328497979400217),(1578,89464975092337560468619289),(1579,292184982837694851586086641686),(1581,136905372770519),(1583,138553499181212),(1584,58337386136381010359820311),(1592,139103254085660),(1593,125908712800453),(1594,84930507212178157044424729),(1596,84629271876933285769805832),(1599,8892375592454497632431),(1603,93997782959210404992327709),(1608,846786653983331404975054176263),(1609,8486529178192438960152),(1610,124809201172684),(1613,139102046715944),(1614,16979877916),(1616,127008962584740),(1619,1026935627428962436),(1621,11363716799951167463444),(1622,8376887734489157882410459524702212),(1628,103367511432040588549742614),(1629,11437512780696078639145),(1630,1008890439170834528),(1631,881448370804924729788666912809),(1633,11363649245956488470569),(1636,131952670416936),(1637,1121528256127303704),(1639,8892402629996657107120),(1640,1022569606016082725675769102377),(1641,2454389457624683023001919437324308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695053 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14141f786c70f15 0x292c21c4135826a 0x35c34c8135095a 0x18041ae40398072) (w 0xe1460f8389158e 0xb0406640d7884e 0xe62818038819b 0x141409ac6c712b1)) (q (w 0x1b444a640398072 0xd6c0e9435d8072 0x17dc2c4863886b7 0x80442044158b5a) (w 0x17cc2da80d688fb 0x30042c840d7892a 0x2b1c06b80010606 0x1a9c3308657070a))) (q (q (w 0x35e60f85ff0d76 0xd72181c0010b4d 0x228206bc23901ae 0x1ed406b43858da2) (w 0x35e01c8389070a 0x18d21c4c02b085d 0x11c435486b5158e 0xf9417f84cd0cd6)) (q (w 0x12b4315848b176a 0x11c2aa86d10d32 0x256a17fc23906ba 0xbfc181449f8002) (w 0x9f406d816285ff 0xc0c2798bf70a22 0x146412940db867a 0xe8460640db81b6)))) (q (q (q (w 0x197c35388f1150a 0xbfc2da869701b6 0x36e11c835d0072 0x60402984a10179) (w 0x199c14c8637060e 0x2cb430b822110e6 0x32fa05ec5b50d2e 0x232c4b5896d0aa2)) (q (w 0x1a743ec87ab0da2 0x58e44b867b0ce2 0x2d430c83051769 0x58c27384ad0c56) (w 0x1b4441940b58d32 0xe418180b502c7 0xc3c11c82b501ae 0x1b4431540b5830e))) (q (q (w 0x2d42f386350c32 0xd7415a80bd0942 0x2d611c80d7061a 0xc0c13e85110399) (w 0x30941878039016a 0x11c06b80db0496 0x2baa05ac23906ba 0x156c42e843f0bba)) (q (w 0xb8432882cd01d2 0x1d040f482c30ed2 0x1f643d587df0e0a 0xfc0f8804e817b) (w 0x21242a881a501d2 0x2f446888c3119e 0x1c8438287ab13f6 0x1a743ef87d90fae))))) (q (q (q (q (w 0xd6201fc67109ce 0x179c27f8b190916 0x1d5c28687af182a 0x21640f480e905c2) (w 0x24cc01f88cb12da 0xcfc338867b112e 0xfe3da827906d2 0x8842bf83eb0605)) (q (w 0x1ed401f85b50c2e 0xfc1878162807f 0x8e405a835d0072 0x13fc005403f830e) (w 0xc0c3c6812f076e 0xa4c32c8667060e 0x17dc2268c7f0866 0xb741ae803f0b82))) (q (q (w 0xad41b380d7030e 0xc3411c80b50f6a 0x25da01fc039070a 0x29c448b404f8042) (w 0x2f63668916816b 0x35e07485111099 0x282a06dcb5911fd 0x1b24484412f8b76)) (q (w 0x60628288fe82c7 0x102c38c41cd8082 0x6940f8c14b163e 0x144447f884d09ca) (w 0x74c28281e901ae 0x23ec0008075039a 0x4bc45f859f13a6 0x24345e489011212)))) (q (q (q (w 0x141406d40d782c6 0x242447a86e3121a 0x35e06b8827064a 0x54a06dc13104e1) (w 0x1b3449041538d92 0x14140108311039b 0xca125c0d702a6 0x11c45a240338516)) (q (w 0x14845878b7709e2 0x2d4a13ec4ad07d6 0x1d41dd88610a22 0x25fc13e895509ca) (w 0xeec430427d9242 0x354272807501ea 0xa2c01984ed12aa 0x24844bf84ad04fa))) (q (q (w 0x9f60008b528067 0xc4441e803312ca 0x235418581d3062a 0x35c0978bc912e6) (w 0x9f417d40338496 0x35c18880330dd6 0xc4418a861284fb 0x1d40f8428b81ae)) (q (w 0x244c0f480e909ca 0x293c4608919109e 0x2b0c4e985870dd6 0xcc0978bc90a22) (w 0x35c18581d30622 0xc445a9828b04fa 0x29045b0403381ae 0x9f602081d283e3)))))) (q (q (q (q (q (w 0x2564440819d15c5 0x25a428888e48517 0xb0e07488648527 0x1bb217fc00112ed) (w 0x35c12580330622 0xc2c0e94033978e 0x92e27e836c81af 0x15fa11bc49d046d)) (q (w 0x181a182c61507e2 0x145c65c427384e6 0x185c5c389e6860f 0x2312185c5b30486) (w 0xd4459d433d89c2 0x23821aec6770bd2 0xf642614367969a 0x31c20f411d823a))) (q (q (w 0x1032063c41d0afe 0x1a3c34f85b30d92 0xc94282883286db 0xbca1b6c36d009e) (w 0xbbc09d82f700ae 0xe16364892080af 0x1b8c02743a1978e 0x245c5e3870a8817)) (q (w 0x1b34027440d86da 0x1034226c5050867 0xe861b683a109bb 0x13741d085051249) (w 0x27141b6c36d081a 0x1b2c49243a1978e 0x1376364887c881b 0xe8228bc12515cd)))) (q (q (q (w 0x1b2c42043a1864a 0x14661b683a10002 0x147e1f8853b1095 0xdb229ec1051769) (w 0x2c1c1d0883d0daa 0xdb61d085191062 0x254a1d0c11716b5 0x124e24984891626)) (q (w 0x31a28cc00b0c8d 0x25ca02cc04d00b2 0x31e5a989170816 0x15564ad80010865) (w 0x102a1c2c6cd0709 0x2f1c1c2440b8a86 0x14142a18575809e 0x167e0088be48b0b))) (q (q (w 0x1bb22c2c31b0b09 0x31c00082690082 0xc741b6831b0b0a 0x1060e98bc71792) (w 0x74a063c0150b3d 0x4428c40ff81fe 0x29843aa84aa84d3 0x1c7c0a344ab80da)) (q (w 0x1d40f845198eca 0x12ae07584aa83e3 0x269c5b0813f05f1 0x298c39d873913e6) (w 0x2d8209fc0750592 0x16ec19445859896 0x4f401982ef1416 0x167e02082dd06da))))) (q (q (q (q (w 0xdb40d286d510c1 0x143406345a7978e 0x177628f85d389fe 0x43c4c245df978e) (w 0x218443e88d509ca 0x104164836d0156 0x2f1c2ef86d50066 0x13940f845df8646)) (q (w 0x177c4a582931192 0xcc164832313a6 0x10416e80010d5e 0x14442d3836d027a) (w 0x177443a42938b3e 0x2d843a989a70982 0x256c465885901d2 0xb2419185110a0a))) (q (q (w 0xdb402080010066 0xa4e149859f178e 0x2f242cfc50512d5 0x2f2436a897e8b4f) (w 0xa4e14985a7178e 0x169e36686cb122d 0xa4c5e38b530169 0x17760558912816b)) (q (w 0x1b84372809500e2 0x1c9438683390d66 0x44c00c80030dde 0x5c40b7810f0212) (w 0x1c0c3f6814b028a 0xd443ac87050e3e 0xbbc09d86751382 0x3a44e980330592)))) (q (q (q (w 0xe1b681a50082 0x13e42818c73155d 0x1a3c5e98a0715ae 0x1fac5e382a913a6) (w 0x130426e4019895a 0xdb401980190a6a 0x259200ccbc70082 0x1d4c4d380190d92)) (q (w 0xdb401982c91382 0xd7200ccbc70082 0x1fb43ab87af03d2 0x10416489c10e0a) (w 0x2d204ac36d0066 0x167404a88cb0646 0x274c4a68293009e 0x2545e4896a812b))) (q (q (w 0xa4c02780190c46 0x2f1c37089548033 0x274c1b6800309ca 0x1b545e3899c8007) (w 0xe14980190006 0x30fc5da851f026d 0xbbc3478007000a 0x12b41b6813d0066)) (q (w 0x7c409788d88033 0x1e2c06d8881033a 0x260c06a80df01ea 0x139401980410592) (w 0xdb414989d312b2 0x21945e48019095a 0x150c05a40958526 0x9c205ac003012a))))))) (q (q (q (q (q (q (w 0x3d42c2817b020a 0x139403a80d501be 0x8e44bf88d50032 0xcc02082c910c2) (w 0x2f1c25689d306da 0x16c04a86e10646 0x21d202dc003016a 0x1d4c06d89a70982)) (q (w 0x37c07a8b610fa2 0x6419180d51196 0xb2442c896b095a 0x274c1b680330082) (w 0x1b2443040199792 0x642838bc7012b 0x15d200cc293009e 0xc02d80190526))) (q (q (w 0x6428388568033 0x1b2c4b440038006 0x64001895b0526 0x66283884e8007) (w 0x16e0748c4b1381 0xa4c36486d5009d 0x22041f1828a816b 0x140430a812281b7)) (q (w 0xd9c1e9843b0afe 0x28dc18385d9040e 0x1a34177813b0f1e 0x14742728997022e) (w 0x26c5938122825f 0x58428083870a1e 0x2064160830b06ae 0x6cc0978717147a)))) (q (q (q (w 0x3ac074886501b6 0x249419188d90af2 0x267427285b30db2 0x13c45d8959132e) (w 0x45c4e982930082 0x2d4019836d0006 0x16cc2dd88d48137 0x1b2c04d40db816a)) (q (w 0x16c2838860825f 0x16cc06d897300ea 0x10416484e11416 0xcc1b68003022e) (w 0xe097809b016a 0x1a3c0018bc512a9 0x244a001c0b513a6 0x10605580338d9a))) (q (q (w 0x8204dc31d03a5 0x8419181cd0d92 0x36e3018912816b 0x2e2205ac5050169) (w 0x4be14782430c0e 0x18dc4d9823f10a1 0x4bc30d41cd893a 0x140c03d880f039a)) (q (w 0x2b0c512817508d6 0x2d42e680030a0a 0x736282804e825f 0x244c11fc5430899) (w 0x2d430e80ab025e 0x7341918032816b 0xc9c41440338a86 0xe12097c323047e))))) (q (q (q (q (w 0x261c45742438646 0x50c359805f0bce 0x1d64382871f0fda 0xb241a880e91382) (w 0x23d4427893f15b6 0x74c33a86cd122a 0x140c0c7850709f2 0x90c5c5849d063a)) (q (w 0xc8c113869b0d42 0x17445618313025e 0x150c0e680b50066 0x2c840028c1a8067) (w 0xc25c8889063e 0x2d643783c70b8a 0x4be4028a491461 0xd620e6c36103a5))) (q (q (w 0x1b2c46542438922 0xf4c0b0812e84e3 0x14ec172884b067e 0x1c7409b89f30efa) (w 0x1c00283710e32 0x4140e789ab028a 0xb240748c9b176a 0x13940d288bf0cee)) (q (w 0x2124188831b0062 0xc9428884ad1046 0xffc00088c90d22 0x155c46c88cb0d06) (w 0x97c00188cf0b1a 0x119c64d412f8c3a 0x17dc2c486390c62 0x236409788cd0b7e)))) (q (q (q (w 0x1414097c271110a 0x140c3948c0a84e3 0xe44433897b09f2 0x13f455087008517) (w 0x2a0442488c90386 0x1d944f987931382 0x236414584c10ebe 0x22fc0e982c904e2)) (q (w 0xe4418889dd0636 0x97c00188cf0d36 0x2362097c12f0c3a 0x30e442542718d92) (w 0x1a441c7428b8006 0x23542828270851f 0x33244654271825e 0x51a097c12f04e2))) (q (q (w 0x28ca138c06d01d6 0x14145b742938d02 0xf9428b42a991ae 0x2eec4eb863c860f) (w 0xc6e1f284068617 0x236218ec12f08a5 0xaa6154831d0a0a 0xc7615486d11195)) (q (w 0xc7446b812f045d 0x74a097c2a91196 0x46c15e422f85ae 0xb5e18c81d28553) (w 0x74a18cc12717ed 0xb7408142ed85da 0x3de07b81d28207 0x74a080c10103a5)))))) (q (q (q (q (q (w 0xc5c0e942eb85d6 0xc764dd81d2862f 0x74a16ac2d503a5 0x7f40e941fb83f6) (w 0xc7e16e832e83fb 0x80a194c2dd0651 0x3f40e9420385ba 0x3ce07981d281fb)) (q (w 0x2032197c9bf03a5 0x2d1c0e9433985ba 0xd764f581d286af 0x2b621b0c2dd14d5) (w 0xf2c0e9436785ba 0xe3e23081d286db 0x1ec21e5ca0103a5 0xb7413643e385ba))) (q (q (w 0x101e5a881d284db 0x74a0e7c2dd039d 0xb7437f41398272 0x118616e88e288a7) (w 0x1142100c20103a5 0x11f40e9445185ba 0xb7616e8c1a88cf 0x74a011c02303a5)) (q (w 0x78c17041d3877e 0x11ae0388842877f 0x15a42df86d512c9 0x1ae41648b6112ba) (w 0x14144ad82e103c2 0xcd4157447d867e 0x288411a89291056 0x269c39f877d02de)))) (q (q (q (w 0x1c6438b871d0e4e 0x166c03a84e50296 0x11f41dc83c71296 0x9e4282895b034a) (w 0x22744b0833f0f6a 0xc4af820f0d16 0x2d844ae885712e2 0xbec164813d08b6)) (q (w 0xc8c46480d30722 0x16fc1b3869e866b 0x1394523892886cf 0xd9c4b28573034a) (w 0xc4af859b00ea 0xee419188c901a6 0xbe465d82c488fb 0xf1c4a544918592))) (q (q (w 0x2d844ae885708fa 0xbec164813d08b6 0xc8c46480d30722 0x16fc4c88aac88fb) (w 0x141436a895a89bb 0x11f426e851d92ca 0x116c5b0895d066a 0xbec06982c9027a)) (q (w 0xcd619188c90722 0x116e3af851113e6 0x8cc153806b0921 0x144419a447d8462) (w 0x13761bd81f4866b 0x8a4055859508f9 0x7d419a87570e7e 0xbe41bd81090226))))) (q (q (q (q (w 0x24ac4b0845b1442 0x83c34580d30592 0xc8c464839105f6 0x2bca0fac00312be) (w 0xa9c150806b06f6 0x2ac2ca82310466 0x1cfc49589610452 0xbe40848a210eae)) (q (w 0x34c1648753134e 0xc8c464820f0d16 0xe4417d800312be 0xbe4084811309ba) (w 0x25843a989a71442 0x1a2c06982c91256 0x23241c882fb041e 0x1ae001895f0646))) (q (q (w 0x2bca118c21112c9 0x13741bd82e701d6 0x1a2c1648a211976 0x44e0898109041e) (w 0xe942f3833f0d65 0x8d40f0829b0ac6 0x1d8c3f3873f0452 0x74435081130ebe)) (q (w 0x25842df82310cb2 0x19d4107892b113a 0x257c2cd89651166 0x232405580750006) (w 0x215c1d081b30646 0x7d44b4806b1382 0xe4417d80d30592 0x178466887388227)))) (q (q (q (w 0x83c4ae8b1514ce 0x232416488b30cea 0x74633a86b28367 0x51c272850712b5) (w 0x1a842f381d105be 0x270442b86590ac6 0x1d7c3f389650b7e 0x1d8c39f822903c2)) (q (w 0xbe43b2871f00ea 0x44c107868b0592 0x7d44b4806b0366 0xc4af839105f6) (w 0xc8c46480ab01a6 0x259405581b30422 0xbec035800312be 0xc8c0fa89690722))) (q (q (w 0x146417c406b81a6 0x7d436489688227 0xdec24841b380d6 0x7460f381e31442) (w 0xbb20fac48917d1 0x8c635981e1067e 0xd7409c86651755 0x101c20b842100a2)) (q (w 0x4e6159835480a3 0xbda150c6430c91 0x7a4164855d0eba 0xec5518076854f) (w 0xb940a1817f069a 0x269c526403b89b6 0xace29981de80ef 0xb7e27884491059)))))))) (q (q (q (q (q (q (q (w 0x2a2217dc6cd133d 0xa0e141833591ee 0x1e5222dc6c71219 0xe041538823115e) (w 0x209c40e86710aa2 0x15ac41f8c93106a 0x1c7c57688ae854f 0x614074876511b2)) (q (w 0x210443284c10322 0xc2a23ec6c71102 0x216c41a89830702 0xc2e22d847d10ee) (w 0x218c43f8423133d 0xc2e185883f1216 0x18c1f0c3e11655 0x1e5c46b85870e9a))) (q (q (w 0x17c27588af083e 0xffc2a18143028a 0x1d9438f87630f76 0x19cc118855e80c7) (w 0x235a118c7e70f56 0x2a8c35e8583062e 0x1b34491879b102e 0x1eec398806301ce)) (q (w 0x115c25d87630eca 0x264c26a81050912 0x17bc1c081910aa2 0x1cac29384ee80c7) (w 0x194c1678213150e 0x17b403182f70de2 0x115c09d82310bde 0x12e41dc830b0c42)))) (q (q (q (w 0x12b40828a4b0cf2 0x20fc4c982d30a66 0x154428388630242 0x1a8406c88011302) (w 0x21fc1c08505133e 0xa3c48584d5025a 0x140c1f784f9002a 0x1bcc3cc40638026)) (q (w 0x5240a184eb01ce 0x85446b88af00be 0x1d7c38c86f1149a 0xffc25d854300c6) (w 0x41409d82d301a2 0x20fc28388630322 0x4b443f83810242 0x54147890b09aa))) (q (q (w 0x4c28183ef09f2 0x34615f8ba880c7 0x9cc06881cb0a99 0x18844578083063a) (w 0x4b452586790616 0x122429984ad020a 0x200428382d3051e 0x5426a812101b2)) (q (w 0x140c00983ef09f2 0x1b1c01140d18a0a 0x19e418580d1065a 0x41409681211496) (w 0xfbc169828f095a 0x200403185070026 0x13e400a84d501b2 0x1532031c5050a06))))) (q (q (q (q (w 0x1b344c640d1873e 0x2634363898a8397 0xa3c28280630427 0x140c27c80150fd6) (w 0x541478283095a 0x18e28184f90a0a 0x12dc20c8ab70711 0x9ce36389828463)) (q (w 0xa0a185c2391241 0x13e428280c7051e 0x141410942838a06 0x12b43f5828309f6) (w 0x61401189068427 0x116c13986c711b2 0x235c1c083948047 0x8c485898110fe))) (q (q (w 0xa9c36384668047 0x22bc1dc8023107e 0x141409b804d0832 0xeb427d849d00c6) (w 0xf9426a81050506 0x12b452586990cf2 0x26f421740238426 0x4de1f284ad0462)) (q (w 0x2fbc09b850515f1 0x18c24e85330046 0x2fbc09b88b70506 0x13ec24e80630046) (w 0x22da011c5330506 0x11d4029813715ee 0x127403180230c12 0xf9429984d509f6)))) (q (q (q (w 0x229409b40238506 0x14cc011813d07e6 0x8e141849d00c6 0x13ec011840503bd) (w 0x141427c85030506 0x14e12d82568047 0x245c4a68be712ed 0x8c48b40639142)) (q (w 0x1fe03f8afc826f 0xf142fc85c10ac1 0xd413782028427 0x196c61b85610972) (w 0x95e34f82318cb2 0x6ce0d983251061 0x96e2e089d50841 0x25a2139c6d712c9))) (q (q (w 0xd241a588570a16 0x8cc00f889a8507 0x1d5c5bc873f0f5e 0x163c10782831986) (w 0x7c18a88fc803f 0xc4af88c9162a 0x3244b3832712ba 0x6cc48a401f92ce)) (q (w 0x7e4b3801f0507 0x9ca147c1b312cd 0x1b344b4427386ce 0xa3c48a80c904e6) (w 0x259c1938967003e 0x9ce36c895a803f 0x94200401f803e 0x961648b611136)))))) (q (q (q (q (q (w 0x7e4b3801f0505 0x259a147c0f91755 0xcd418182a78002 0x170425683ff0472) (w 0x21bc44484210b8a 0x17041cb857b078e 0x22241e384210b8a 0x8e62bd84ad10de)) (q (w 0x144a18ec00118bd 0x8e424983358892 0xd9e2bd886f095e 0x7e43e5844b0c09) (w 0xf1c49d832713b6 0xe2611c84af0cca 0x3e405a87cb0d49 0x15ec11c849306ce))) (q (q (w 0xe24256886f095e 0x15ec249854a816b 0x12bc22482690916 0x2d605a823910de) (w 0x12b41818001003d 0x9fc4ba40b5816a 0x2c4c56680c681f3 0x1e41e384f90a06)) (q (w 0x2d45ea886f02f6 0x174c2788334818f 0xfb418d84cf0832 0x152a11cc079024e) (w 0x31c11c85910002 0xa3c5ea886f02f6 0x25d2181c3c7016a 0x28a4622831b8fde)))) (q (q (q (w 0x31c20884630ba6 0xcd62248303078e 0x266c4ba85d315e1 0x10742e2831d06cf) (w 0xc0c00f8079066a 0x21bc0bd80c70472 0xf1c05a828f17aa 0x17141f483668473)) (q (w 0xc0c11c84210832 0x21bc0bd8079018e 0x31e05a8bd5078e 0x108420b80790765) (w 0x107404283e28473 0x15ec1d98945076e 0x2f541e380fd10de 0xc0e06385c1016a))) (q (q (w 0x2d407e832704ad 0xc6c1e380c70b82 0x1124181801109fe 0x170411c848b093a) (w 0xf1c43780b517aa 0x110a12bc0c70af6 0x4427f86d10d8e 0x11241ff855700f2)) (q (w 0x2f542e082390916 0x95c063857b10de 0xd8203cc3c7016a 0xedc20e8513010a) (w 0x127403c83b3086a 0x31c2e082390892 0x2d407e828f17aa 0x1e61e3857b10de))))) (q (q (q (q (w 0x144c64a85f70db5 0x170411e8a12810b 0x31e39e87ee816b 0x25d44bb825f0179) (w 0x127430e83ff018e 0x8e63688a82818f 0x21c05a8659018e 0x12bc27f8bab0056)) (q (w 0x1274250848b010a 0xf1c20e84170892 0x21205ac5c100f2 0xeb42e0850d09fe) (w 0x95e282849e818f 0xa3e368825f9506 0x5411d846d0c6d 0xb413781030406))) (q (q (w 0x196c61b85611756 0x170403c83c70cb2 0x203c28184f9093a 0x2eac01580868607) (w 0x16e42a684510392 0x170403c83c702ea 0xeca0bac80f093a 0x3284542802d002a)) (q (w 0x241a016c57b0aa6 0x95c181802d02ea 0x203c27c85030da2 0x2eaa016c0b5051e) (w 0xf1c040802b08a2 0x8c0638a828103 0xc6a016c6d1005a 0x31c01185c11586)))) (q (q (q (w 0x1a8a063c02d0046 0x11b431982030476 0xff4209808118be 0x2d42e083c71642) (w 0x1b2c4ba423b818e 0x267c11d83e703be 0x259c000802d016a 0x29a11dc0c7005a)) (q (w 0xff44cf8c5f02ea 0xf1c11d8ca11262 0xb6063802d016a 0xffc01982310e79) (w 0x18ba019c5c1078e 0x11b40198c5f0bee 0xc59083fd0826 0xf1c05a80c7005a))) (q (q (w 0x203c289402d8b82 0xb74332807b0426 0x11842298bab03aa 0x1e41e3802d000a) (w 0x122c1fa402d8b82 0x12c41348339076a 0xce2e083c70af6 0x1ee008848b04c1)) (q (w 0x284c250823d010d 0xecc1db841d082e 0x15ec0198bab01ea 0x143c280807b00f2) (w 0xce1e385c1005a 0x1404019808104b5 0xb62e083c7005a 0x9a403d836d085d))))))) (q (q (q (q (q (q (w 0x143c5d585010cca 0x101c2e0857b01fe 0x212019c3c7005a 0x10a42178417093a) (w 0x101c2e0857b0766 0xce01983c7005a 0x1ee03d84951341 0x2061b68665065d)) (q (w 0x2041e3807b0065 0xc6a019c5c1005a 0xcc27f84f90472 0x295c1d088fc80f7) (w 0x196434f807a8103 0xbac509407b8b82 0xcc2578bab00f6 0x30ba016c5c1005a))) (q (q (w 0x218a019c207041e 0xb4545407b8a0e 0x9fa042c7a1133e 0x2a22042c085005a) (w 0x2d64cd80878a0a 0x20041ab80f702f5 0x45447640c7805a 0x14b421240f587f6)) (q (w 0xc45e41158a4e 0x1e0038a7282eb 0x2da20eac321025d 0xe044d542318dfa) (w 0x676343819d021e 0x9ca11dc6cd1081 0x29ec114423d8a0a 0x1ac48a425780ea)))) (q (q (q (w 0x7c418861d047a 0x5c2035c51d0d36 0x275420c408d811a 0x7ee0fd812e847b) (w 0x251212dcaf51655 0x25aa090c121024e 0xb44a6426180f2 0x23fc4ff896a84d3)) (q (w 0x7a450689a284e7 0xa3e15c8ab884ff 0x4215cc5fb0c69 0xbb216ec50d09fe) (w 0x1aa4563430386ba 0x25aa18ec6390d76 0x13a44fd82691396 0x3a45f888ad0ea6))) (q (q (w 0xcbe47f82c90cf6 0x4bc00d826912d5 0x20cc47f86710642 0x22d41394335865e) (w 0x14190826d025e 0x20cc19a83ff07f2 0x21641b1833f065e 0x25b430c860906d2)) (q (w 0xf4c45087b50c2e 0x165c13489e284db 0x1ed430b896d04da 0x19445b042699142) (w 0x21641dc80e90aba 0x7a425685110972 0x27c458c426d8cee 0x199427a8889150a))))) (q (q (q (q (w 0xf82139c5b51142 0x2f5a190c55108be 0x245c16b832f8702 0x43c419875f0da6) (w 0xcd41c082f2866b 0x2c6219ac75f041e 0x278419cc53b0a72 0x19bc4b5850d018e)) (q (w 0xb4a063c49f0ce2 0x9da1b0c50d09fe 0xac430d42778576 0x2072158c62f0c72) (w 0x206a0cac1a3032a 0x20ca0cac19507ee 0x66e0cf88750336 0x20ca099c1290266))) (q (q (w 0x204a0cfc1a91732 0x20ca0d1c7fb035e 0x2b20d4c1ab0362 0x2e3c628409d813a) (w 0x128c31b40ad9776 0x6be36887d08357 0xc12741b18a0a 0x22a400180ae849f)) (q (w 0xec409787870e2a 0xd9e23884388577 0xcb41ce80d10c6a 0x77463c80df05da) (w 0x1a6c24e813d05de 0x1d6c1b381d681a3 0x34403787d5065a 0x1f143ef872101c6)))) (q (q (q (w 0x15ec1e187830c0e 0x1db40bd869b09c6 0x914586812f074e 0x1abc09e82ef0762) (w 0x3463ce82bb022e 0x34445b80ab15fd 0x2cbc3ce82bb07fe 0x93c05740d18762)) (q (w 0x2b9401183b10d5e 0xc4445b40e38762 0xec4068888d0d8e 0x34607185050f16) (w 0x1e2c0688323015d 0x2bfc1d888a50a0a 0x38c3ce83410762 0x3460d780af8762))) (q (q (w 0x33a071cbc302f5 0x34445b817b09f6 0x4ba0d7c79d0762 0x1b743c540e381c6) (w 0x7764a281d78002 0xec441081db064a 0x9160d780af0fa2 0x1f4459780ab03b9)) (q (w 0x7761ff81af015e 0x774127c6d91121 0x77605787d10762 0x22343d5889b01ad) (w 0x1f2447787150ef2 0x1e0c1d883b90006 0x2512122c245035e 0x43c582450dba)))))) (q (q (q (q (q (w 0x2bc3e881dd0f0e 0x75c3e841dd835e 0xac20d7c1af015e 0xf446538b5f084e) (w 0x774097817b0b9a 0xec40d788b70006 0xffc055824e83af 0x2bc3e88b2f03ae)) (q (w 0x6be1d881af116e 0xc8c3d28715025d 0x1e7437287890622 0x1f442bd87871586) (w 0x1f241d888a5015e 0x16fc5f1878b0006 0x5ec1db8b0d035e 0x2bc0688944815f))) (q (q (w 0x1d41dd8c9c815f 0x14143e8827d09ca 0x1e0c0ed84bb1122 0xc7a068c0af0522) (w 0x9f4068889909f6 0x5ec25d85050fa2 0xa4409781db027a 0x43ce40d1815e)) (q (w 0x3463c580d1035f 0x5ec2c08bc3116d 0x3463c58a4501a2 0x14143e88323166d) (w 0x29d2068c78b01a2 0x4f40b380af0206 0xa44000879d04fa 0x14143e8812f015e)))) (q (q (q (w 0x1e2c0688c9d114a 0x59e0d8878a81a3 0x6ba0d8c5110f15 0x75e3c580af14ea) (w 0x6c40eb810301a5 0x10bc09e8167105a 0x6c60688429086a 0x2d8c19281671289)) (q (w 0x10a421a842f0362 0x534269416781a2 0x1ba44a2414d8d22 0x1f4453a814d0363) (w 0xed41d980af0a0a 0x59c3c4878b01a2 0x1e2a0a6c78b035e 0x144408141af8002))) (q (q (w 0x9f409741d78972 0x2b0c2df85cd03ae 0xed40a687cd0362 0x14143e8817b01a2) (w 0x1e2c05781670f12 0x4ba068c1af0f3a 0xc8c097414d8b9e 0x6c624e81f4835f)) (q (w 0x2a320edc00100d5 0x14ec5ee41dd8da2 0x91623282de83eb 0x68a127c5350671) (w 0xc2bb41a38352 0x11e0ec80468353 0x3320ecc681136d 0x28420a40cd8946))))) (q (q (q (q (w 0xa46213879e8143 0x9ea158c68114b9 0x13a422a427b8b4a 0x88e30b82228577) (w 0x178a145c0230515 0x176c3e142df8bb6 0x4e60e68138863f 0x1920e6c3d7051d)) (q (w 0x163c00d40658d16 0xa1633f82848037 0x3ba132c67304c9 0x1a0c0d340ef89c6) (w 0xa3e156882e834f 0x4ba156c327025d 0xafc09743238b9a 0xc9e2e3812e857f))) (q (q (w 0x4ba19cc5d1025d 0x172409743418b86 0xda62db812e86cf 0x4ba1b6c5bd025d) (w 0xc3409743138626 0xc5e18b812e861b 0x4ba041c083025d 0x7e4097421f843e)) (q (w 0x26e04d812e83f3 0x80a097c2270449 0x89c1964203844e 0xcb611385d4844b) (w 0x22a044c2270111 0x89c061408b844e 0x89e11383288187 0x40a194c6c701a1)))) (q (q (q (w 0x25121c4ca750a0e 0x9bc10143958652 0x244a101c5610aca 0x762137c91900f2) (w 0xab44a241d98702 0xdcc5eb43978652 0x17bc4d389fb0ed6 0x1e0c661862d0ea6)) (q (w 0x3243d282030696 0xedc05780d1062a 0xc943c480030f92 0xdce1cb8329128a) (w 0x22941da80af01f9 0x6c59440fd827a 0x1e0c33980030f92 0xd2c0bd83730b7e))) (q (q (w 0x1e241cb80fd01a2 0x3f61948945064a 0xe221b9c5bf0405 0x1e1a1c4c0fd015e) (w 0x139c272894509f6 0x1f340bd83890fa2 0xc8c561438981fa 0x83c09f8256872f)) (q (w 0x1e2418887a50d16 0x172c3c38075183a 0xdcc3c181e91586 0x40c28387d101c6) (w 0xc53a87c901be 0xedc057817b01a2 0xe541c480fd0f9a 0x1a7c38a832281c7))))))))) (q (q (q (q (q (q (q (q (w 0xc443e4865b0f4a 0x2cbc00184b90156 0x5ec07e87cd015e 0x3f42838103072a) (w 0x13da09fc0e30f3a 0x1e0c0f4807509c2 0x1cf42df83230f0e 0x251425c865b0d3e)) (q (w 0x34408180170dbe 0x3f43e680af02f6 0x4fc3c480e30f3a 0x268c15f40178a0e) (w 0x1b2c06840af8536 0x34200bc0170fa2 0x251406987890d9a 0x38e19480d1802e))) (q (q (w 0x206207ec2750c69 0x185410e86370582 0x141c0918865091a 0x296c492850309f2) (w 0xe0461841038a0e 0x4fe31f81171782 0x185416080fd164d 0x87409185ad1032)) (q (w 0x219428184f90206 0x2852081c18f0a0e 0x25dc081848d092e 0x13a44c68881124a) (w 0x153423981228207 0x7240668503054a 0x127402f806f1032 0x27245b585308247)))) (q (q (q (w 0x1c8409189f51102 0x260c43287c50fbe 0x138c1c8802d0a0e 0x48e4bb804f133e) (w 0x63c0de8aa50509 0x1d42d58977022e 0x61c486812312b2 0x267c18b846712d2)) (q (w 0x644440417b809e 0x145429b8865050a 0x12340bd854d0a0e 0x1d42d58977022e) (w 0x61c486812312b2 0x13c4cf831712d2 0x28ec4bb412388ce 0x48e4bb812309f2))) (q (q (w 0x138c14284bf0291 0x12fc081417b822e 0x13c4cf84e30a56 0xcda13ac969022e) (w 0xa1633f87170e3e 0x4fc36986d10205 0x1c54271867f0d3a 0x4fe4b486cf133a)) (q (w 0xe041bb81dd0205 0x267409f87d7173e 0xa1434d87150d9e 0x1f5a09fc96909c6) (w 0x19fc6288271195a 0x132219bc4e3050a 0x314419b87d707ae 0x19fc09f8907062e))))) (q (q (q (q (w 0x1cda09fc96909c6 0x12602483d704e2 0x3ac0a3801d05cd 0x265c1bd8748803b) (w 0x1c14338801d0df6 0x138c33f8b9b0fbe 0x30b2075c94712d2 0xb421d83c706ce)) (q (w 0x1244c183ab12b2 0x9540f181ed0e6e 0x7844b48997128e 0x12407582668093) (w 0x1c1433889b5003a 0x250426284a70fbe 0x2e6c3eb878f0986 0x25a427182850cfe))) (q (q (w 0x7b6283828681d7 0xf5c4c18959005a 0x3ac10b821b03d2 0x251c37987350986) (w 0x1e3c4da801d1282 0x1f7c38286710fae 0x138c142867f1736 0x3ae074886512d2)) (q (w 0x260c5b3843f0ab5 0xeac4ac81ed005a 0x7b64b4899707ae 0xb41e3850f1439) (w 0x9242a989590b62 0x1d1c12e82591306 0x263439b821b0662 0xb8c074886503da)))) (q (q (q (w 0x1d043b3899705ce 0x193c26187d90f56 0x1cd437a84c5094e 0x744a089470de6) (w 0x19c43eb878f136a 0x19fc5cd87df0e0a 0x7b64b484e3050a 0x22b4198822b1279)) (q (w 0x1240758749028e 0x130c3b3899703da 0x1cd437d84c5094e 0x744a089470de6) (w 0x19c43eb878f136a 0x19fc5cd87df0e0a 0x764b484e3050a 0x14c2024c5fb16f9))) (q (q (w 0x2ce0dd80cb0166 0x32e4c980ab1239 0x24e44c588530ae1 0x2144c088b717ee) (w 0xac026816681d7 0xee453a841901b2 0x7a44cf80eb1136 0x20dc192891a8057)) (q (w 0x2c068404d8006 0x2e2c0ba80150022 0x36634d8a2d1542 0x3ae2fc83cd0ad1) (w 0x59e282830f11fd 0x41409481d911fd 0x12cc58284cc8253 0x5dc184848b13aa)))))) (q (q (q (q (q (w 0x76652183eb0d2a 0x280c2768273081d 0xfac04b8a4303b2 0x2a4a0ecc8a10d2a) (w 0x75448b41ed9406 0x1b1c4bb82970da6 0x24e40ec896d12d6 0x1a6447f83811406)) (q (w 0xfc48b41ed83da 0x18741ff82390da6 0x37c1368238842f 0x1eac4f985a316c2) (w 0x144411c421b8ebe 0x6640a180e910b2 0x107c02f80831026 0x1d9438f821b029a))) (q (q (w 0x41441988750982 0x532115c8ff0592 0xc245a7896d030a 0x8ac096813101c6) (w 0x25ac082821711fe 0xddc16c42179066 0x85c549422b8512 0x2c6425987508493)) (q (w 0x92424a848b049e 0xb2410d84c110ea 0x1874115896d0d2a 0xfac4b5866f1066) (w 0x19bc30e822b12da 0x86e521883312d6 0xb3460880450499 0x7a45b08937028e)))) (q (q (q (w 0x1f643d587050e42 0x1f7c3a08a6700ea 0x315458b82308457 0x101c3e842318b46) (w 0x122c58c424986ae 0x9763dd802484ab 0x13a133c3391585 0x2cfc5b2426d83b6)) (q (w 0x245a139c20f021e 0x207c0a6428581a6 0x1f42143c6390c6a 0xb664f084cf025a) (w 0x9043798053162d 0x56c0ac83210ee6 0x2cac0bf817d0086 0x184439f87bb0e62))) (q (q (w 0xbf43b187650f56 0x43c0c886f1066a 0x145412788750702 0x15444ad896f125e) (w 0x1062021c20f0cde 0x2c0c1dc8249156e 0x18ac2f387ab0916 0x195c43a86bb066a)) (q (w 0x10c1b084cd05b2 0x14441b1850d10b2 0x278c33783170472 0x61c01688ff12d6) (w 0x15ac48b88a112e6 0x13a44a68357095a 0xa144ba84e312b6 0x252427988828087))))) (q (q (q (q (w 0x9241f2835d045e 0x22844f082d90fa2 0x1b3c021405386ae 0x25d2021c28512ea) (w 0xb6600182858d9e 0x21cc02c828d025d 0x2c1418b8431188e 0x25cc2da852107d6)) (q (w 0x245c5fb818705b2 0x13a44a684e312b6 0x10c4b6800312ea 0x138c4ad8521049e) (w 0xc4ba84e9129a 0x922097c04312da 0x4bc21583c300b2 0xfac16c89730b6a))) (q (q (w 0x13a44ad894d17ee 0x25b4001897509c6 0x93c58240438086 0x85c24a848b00b3) (w 0x4f45fb83eb0a42 0x18740558975005a 0x4be021891707fe 0x2ac4ba803f0471)) (q (w 0x8e210bc3ff0c3a 0x1fcc0a142498a1a 0x3a40d081051606 0x18e442c8c3d0bce) (w 0x1b1c4bb85110c6e 0xee402f80831026 0xb4c2458417083e 0x25ac33b88a11632)))) (q (q (q (w 0x4f410d82bf029a 0x278c10b88ff0492 0x25d4097896d005a 0x245c1ff861d0156) (w 0x13fc11c412f8086 0x18740558975025e 0x25da097c3ff122e 0x4bc4b986c909fe)) (q (w 0x4140c2896a842f 0x25b45da8c4511fe 0xc3488311035e 0x143458c8285122e) (w 0x25cc10b8c3312ee 0x4be02184ad025e 0x85e08b8185035d 0x30dc01a8203035d))) (q (q (w 0x25ac1e385c51756 0x196c34988ff042e 0xc4b680430cb2 0x4bc4ad84e312ea) (w 0x31144ba4035922e 0x85c41c420389c6 0x25b401a820312d6 0x256c27189750006)) (q (w 0xd60218917025e 0xc4447f86f70451 0x25d4001896d03d2 0x6bc4b5894d09d2) (w 0x4be4a684e912ea 0x14ec362838110e9 0xa841e9884b0a2a 0x1d9c3dd87f512fa))))))) (q (q (q (q (q (q (w 0x2ed408282f90ec6 0x23fc2e9820f0592 0x30d434f8311064e 0x8444b985930c16) (w 0x12b44b68683025e 0x25d44ad80030d22 0xd44a684e909c2 0xa1201ac9170086)) (q (w 0x245c01a8833064a 0x4be124824e8087 0x42a021c04312e5 0x5f2085c917006a) (w 0x5a40b584cd0a2a 0x330c5b0869507e2 0x1d944b589ef0e62 0x4145018129079e))) (q (q (w 0x1d4c1dc84ad0592 0x27ba0b4c3810f52 0x195c34a839f155a 0x75416b8bb502aa) (w 0x4940b488748407 0x17dc1218aac82d3 0x1a5420489ef0112 0x5a45da82030cae)) (q (w 0xee402188a10f52 0x216465e862b0972 0x42c47f82390a22 0x25d425681d505ae) (w 0xd44198917064a 0x21d41e985168113 0x2f5c35f838112fa 0x245c01a883305ae)))) (q (q (q (w 0x21d20b4c10b11fe 0x2ed428b82038252 0x5a44b6869507e2 0x18ac04489a713f6) (w 0x16ac25682d70472 0x20cc192897503aa 0x2264a68917006a 0x21d40fa82dd0471)) (q (w 0x20cc19289750112 0xb720b4c917006a 0x11c466741f587e6 0x17dc2c481f50a7e) (w 0x944b5823909fe 0x27cc3d5873f0f76 0x7545eb875f0ec6 0x25b40b481770702))) (q (q (w 0x2284256808900aa 0xb5c08588ff0086 0xd4419832512ea 0x4bc43a4089922e) (w 0x25d416b807903da 0x133c0028917064a 0x20cc093808907da 0x30ac4ea4127806a)) (q (w 0x21d40718b4f024a 0x25c1f586950b6a 0x20cc192897503b2 0x2240218917006a) (w 0x273c2ac412f824e 0x1fc419416990ea 0x75203fc089006a 0x25ac3638977052e))))) (q (q (q (q (w 0x42c47f838100f2 0x245c192897505ae 0x24e4097896d0112 0xd4419807f1406) (w 0x25ac1dc888a80f3 0x27c4109841700be 0x21d40ea824f092a 0x133c25a865900f2)) (q (w 0x19c403f8a030fa2 0xb5c08588ff0086 0xd4419832512ea 0x25b40938089122e) (w 0x234c2654079825e 0xe045eb89d90ec6 0x8cc02f8cbd02d2 0x83c4b581e90dee))) (q (q (w 0x10c2c3814d0b82 0x25d416b810b11fe 0x245c01a8833064a 0x4bc4b681270112) (w 0x76612d8bd680ff 0xb5c2c5855103aa 0x25d408588ff04c2 0x245c01a8833064a)) (q (w 0xf4c097896d0112 0x18c20f6c07f00f2 0x11c2fb858904d2 0x1e402188a10472) (w 0x25d4044810b00fe 0x245c01a8833064a 0x8cc02f81688087 0x25ac0f486f7197a)))) (q (q (q (w 0x7542cc820f0086 0x4bc4b681ed0702 0xb5c08588ff024e 0xd4419832512ea) (w 0xc944ba825f122e 0xd648b80351066 0x228458c82d30901 0x11e63889768087)) (q (w 0xd203cc6d30069 0x1c2c01a407f8d9a 0x27cc3d5825c8113 0x25ac3af87630dee) (w 0x2b0c06485bf17ae 0xc5447f837703b6 0x42e001896d006a 0x25d44bb80350e16))) (q (q (w 0x1e44ba82ad00f2 0x1e601a83910b4e 0x8a416781eb0589 0x1d9c3a08a0905e6) (w 0x2cac14e82a30f7e 0x1d41bb85511622 0x3aa093c20f0b36 0xf4c093896b0b7e)) (q (w 0x21d412781311526 0x3fc068819f04e6 0xbac08080f711b6 0x25bc450892f01be) (w 0x13844ad8691006a 0x26c03a800312da 0x34641984e912ea 0x3de348821112d5)))))) (q (q (q (q (q (w 0x13a44ba84e112b6 0x93c00340ff9066 0x3541e98a93099a 0x2ef407f8557024e) (w 0x35c47f809b01a2 0x1a4401a896f125e 0x25b4270895b095a 0x253427489750006)) (q (w 0xd2044c0891066 0x13ec38540d18aaa 0x22406880ff806a 0x1b4c4ba410180f2) (w 0x25d2080c0350202 0x3fe01a86d301fe 0x256c27180d112e9 0x34603c883301fe))) (q (q (w 0x49e56182270645 0x49a097c5a712ed 0xd4080839105de 0x13a44ba84e112b6) (w 0x1e441980d1129a 0x93c24d809c824f 0x67c099845d0556 0xd40c7819b0346)) (q (w 0x13a44ba86910006 0x2534270895b095a 0x23fc03c883301a2 0x33c0eb409d824e) (w 0x16fc256800d000a 0x2ed4315400d9586 0x1d6438f8143020a 0x144442c80e90fb6)))) (q (q (q (w 0x16fc191896b00ea 0x27403f89771586 0x12b434880350202 0x13a44ba84e112b6) (w 0x1e441980d1129a 0x1fe2568b7480f3 0x1e601a80790e15 0x22c017c02f0835)) (q (w 0xc8c0858089001a 0x3fc4ba89771586 0xe4436985a70e16 0x4bc24f8079006a) (w 0x2f2006c0350722 0x97a01ac2ff064a 0xd601a89750976 0x8e203cc3451955))) (q (q (w 0x16429040898002 0x164401689e310e6 0x161c31c844f0112 0x1663698917057e) (w 0x25b44b580a10471 0x1b4c48b85990b46 0x278c1f584168113 0x16411c849f0bee)) (q (w 0x245c04482bf0c72 0x1aea02cc5870da6 0x22631386170f6a 0x164245862b0471) (w 0x2c64353808880b3 0x17dc32684470c62 0x154c11c849f0142 0x168415f896d12d6))))) (q (q (q (q (w 0x1644a685ab0b2e 0x1b4c48b85871142 0x293418b40599486 0x1a0434e87df0ece) (w 0x52403a81fa8113 0x197c3318191071e 0x14442fb8aad10b2 0x34337896b00c6)) (q (w 0x13fc36d408b8d5e 0x17dc2a985ad0c9a 0x156c2f88230813b 0x78402b822d0aba) (w 0x37c01e82ed062e 0x6441498ac91602 0x25bc497851110b2 0x1eac3a0864106c6))) (q (q (w 0x19441638a770fb2 0x1a743ef876705ee 0x25ac0878681001a 0x25b43b386f1013a) (w 0x22c34e80890fbe 0x341c0810f0c82 0xd8c340849f0722 0x2b1c143896c807b)) (q (w 0x1aec18e86a90b6a 0xe441ff80631142 0x952031c3630d5e 0x1aec03186a7092a) (w 0x93c029406386c6 0x1f5c4fd80630bfa 0x127c00680c70d3a 0x14e01e88750d02)))) (q (q (q (w 0x18ac0b280bb0319 0xb54117835b09fe 0x19aa031c5110cc6 0x25b42a786b50d2a) (w 0xc5c0f082290ab6 0x41406f806305da 0x1c410e81a1143e 0x25ac1c381611026)) (q (w 0x22842f385f70bfe 0x216424f84ad06c6 0x1f7c3a087210a22 0x1a0434e87d90f56) (w 0x118c5294063801a 0x18ac56384cd00e3 0x18c35d86570d52 0x127c25683631142))) (q (q (w 0x4c4096832880c7 0x195c32f84d70796 0x1624556862b00e2 0x18c337896b0bee) (w 0xf443a83631142 0x127c2568053129a 0x14c286824e80a7 0xf601e8875093e)) (q (w 0x133458c8ac700e1 0x195c33086a70d52 0x93c029c8a10d76 0x13fc02140638a1a) (w 0x210c4a6805f029a 0x2d840b0881308d6 0x17fc2fe896b070e 0x2fc419f80630bee)))))))) (q (q (q (q (q (w 0x21d4288885901d2 0x1d9c39087050982 0xf462182c90fbe 0x290c02c800d1142) (w 0x11411a403d893e 0xb2c1578803028e 0xb9413c807512e2 0x58419f87b5061a)) (q (w 0x1d04382846b1026 0x310c07487df0e42 0xe2c288803f10b2 0x34450896f125e) (w 0x10e33883910c3a 0xc32022c32b09ad 0x19c40c880e9189a 0x31c433d804310ea))) (q (q (w 0x23fc30e803f11fe 0x61c01e8a4300b2 0x59a01ec03d11fe 0x93c101403f85de) (w 0x14343158053176a 0x195c2fb82d7093e 0x1f7c3b38aad0cc2 0x8cc03082ae8087)) (q (w 0xd9407282db1456 0x2d842b3834d0686 0x136c3a08cc303d2 0x21640ea82c90e0a) (w 0x1f7c021896b0a22 0x19ec01f88ff17ea 0x164006896f125e 0xb5c1c88a430c3a)))) (q (q (q (w 0x2f4a01fc03d1066 0x18ac038857108ca 0xad424f86b90d6e 0x133a021c8a10f6a) (w 0x145c23288750252 0x1ae4315807106b2 0x23fc5fa87df0ece 0x1ed415a80430d32)) (q (w 0xf441982d7007e 0x16400688a1093e 0xf60c482391486 0x1aea01fc0710089) (w 0x1b4401e404386c6 0x4400a80e2807b 0x141401e400b8016 0x2b200ac9070023))) (q (q (w 0x210448688810cfa 0x1c544864045931a 0x47400e4053931a 0x2edc14087d70f1e) (w 0x1f7c3b381170562 0x23da00ec4df17ea 0x70c13540598022 0x24007801680c3)) (q (w 0x1b1c4cc40638026 0x4409a40898022 0x243419788808117 0x58440c40a1931a) (w 0x2e342358881067e 0x219426082c901d2 0x54008890d1082 0x1c843b3808b00b2))))) (q (q (q (q (w 0x224338869d0fbe 0xf428386c70cf6 0x2f60088aaa815b 0x14bc063c5030015) (w 0x13a405640cf8a66 0x22c0ea80bd015b 0x13e400540d1802a 0x3966018503091a)) (q (w 0xccc27c8aa10015 0x1b1c02240ff837a 0x116044808b0022 0x3fc2c88bb708b5) (w 0x2e6c3ef8767008a 0x4401e80bd09d2 0x19ec0458059002a 0x116a022c3710112))) (q (q (w 0x11405641018022 0x5401e80e5017a 0x15ba056c08b00b2 0x1b1c4c68bd70d7e) (w 0x1f5c3b3878f13f6 0x4426f8bf50fbe 0x1642085c0890116 0xf4068810b019e)) (q (w 0x34605685150202 0x33c2c8810b03a9 0x2b428a80d1008a 0x1160808015007a) (w 0xe0408786410439 0x21942d78880815b 0x83c2c8850701fe 0x4401e898d00a6)))) (q (q (q (w 0x1d408084e900b2 0x11416b80bd0116 0x11418b86c7002a 0xe4c00a4045802a) (w 0x31a067c011008a 0x3132068caa109f2 0xf40c781c30586 0x42e33880150022)) (q (w 0x31544d181e70781 0x121c07a874f0182 0x10f422c84250f0a 0xf5c55f88ef0576) (w 0x1d408580d10b22 0x1e3c4fd877f061a 0x1f5c3ee87210e82 0x33c2748b9b0fbe))) (q (w 0x150c4a38997131a 0x187400a8011007a 0x22433d808b00b2 0x1140c386c7008a) (w 0x45802a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,2040039),(3,819742003801809029),(5,14631420108),(6,15033172057),(8,2072697),(10,1572985),(11,80273342496821),(12,123707943551004),(13,35062649252999981638787113),(14,343040185220511621448535665445588989026329),(15,117658012811350),(16,138555177050236),(17,15101255881),(18,7261984144513478249273217291558953),(20,515044718053547161499015979150),(21,17878706158315057058497514496363940800569881797872771534331945),(22,16175112393),(23,14429528197),(24,136902150684724),(25,614090199131996715687700930599),(26,123155570753623),(28,8301904128510815764552),(29,69664075223289610520500923970706688307282865135611185081255175610047324651538),(30,1835129),(31,4990069520931802880668626459164822),(32,1121506266767556680),(33,1139548160517480500),(34,15436677241),(35,123153624596508),(36,1085494519158644900),(37,129659876868988179732037639),(38,136896043286552),(39,138555176222816),(40,594281345004065825439253545012),(41,623991299749632836744430034969),(42,1040449725516685447),(43,6287839163020111044943508718927876),(44,1966201),(45,309511608144956658305802092552),(46,124825391300854247923982358),(48,68009198652316040866054301),(49,1335349),(50,255042247154292218702101422087),(52,136902150111256),(53,139104932773974),(56,1085497266461532336),(59,124825391183743062674497561),(60,11363757363134139375636),(61,136354542321692),(62,936859236700397701),(63,9076834030390317596806),(64,963870386418819095),(65,110510650499112),(66,136354811420792),(67,136354542321777),(69,13422764104),(70,10478385674401981112340),(74,131951865339932),(75,1040449724912705683),(77,16710533160),(78,1139543212379906263),(79,918838238302544004),(80,767598995169893507983779209257),(82,4683326650489069007793946632492502229574647825),(83,136352327770232),(85,136902150586440),(86,2454429080169084984266423743488017),(87,732933348158817309264225673224),(89,623989789551823237058732851324),(90,136355549814904),(92,67103020661321796974485639),(94,10201538584),(97,1116992773346992169),(99,15101280462),(100,16711360564),(101,540493535116853312),(102,8892344059556766269576),(104,132506252402848),(105,16711688244),(106,1026936177184374916),(107,16711606324),(108,9187564039927511048352),(109,131954818678856),(110,8892371093253386739848),(113,9798992004),(114,1085491220154163353),(117,1085495068914720932),(119,933443362837232792047550955545),(120,932334193576419462),(121,125357748543540),(123,9187564039377284530272),(124,136355549806712),(126,76171219038347235610198157),(127,1085491219684401311),(128,12214804534),(129,25579088875238623127223793874539959619266195693590),(131,14647012049144898576388),(133,3265774991892021655922107406950425),(134,125908510998661),(137,2393542227302386202213211216969736),(138,15053020597939398524959),(140,1396163717401862163),(143,26599578012717785949642777),(144,9150553418602596302968),(145,76171218930241597462020148),(149,100615985537171),(155,968384433688936512),(156,515044718680813022298518986804),(157,1491011),(159,343040185220511621448535602385297124565014),(160,1139543212245352635),(166,132506789158952),(169,16711950449),(176,8892199942722308792465),(177,131953610170422),(185,1121501870599700534),(186,1121520016971981000),(189,36573843357953270420283400),(192,139100435513398),(193,7637807818416556556438),(194,31133566345106709893292054),(195,12953509940),(201,47189743978921096183509524786616369169),(202,711654513232584737),(206,29319698000338849011802132),(207,1008892088639037473),(211,1052357243690878499665100554287),(212,1121518367436030152),(213,8892402627797767815313),(214,4169428086949006450729),(215,16711688232),(216,123709689569481),(217,136903560536150),(224,16644964464),(229,138553900974145),(230,31133566489232894025056287),(231,564564133899063447984381394997),(232,51509978423461958606037370452352213017),(233,1085494519158644788),(234,12953264168),(236,257522661627091298389806456873),(237,16980582614),(238,16643792983),(239,136354543026296),(247,881448370804924729788666847237),(248,2048741269480584727788373781192724),(249,33249260523575288963399721),(251,6004316231099598000573751083728900),(252,125905692565544),(254,125905692565556),(256,138548733771828),(258,1121501864626929688),(261,2109588500407897883215809248149512),(268,3247018808627060711455),(270,84628054328759732505067537),(271,127005338427432),(273,72846304058972241673969799),(274,1116998272919207977),(275,864791194214244393),(277,34437814410679170060790814943956289813362000470036),(283,72846340934452039440924808),(285,138548666179608),(286,72845824317529935047622789),(287,16711950401),(288,1769972931565568044),(290,136354408833144),(291,36574286156390378747912223),(293,123708883837061),(294,402911604467305548626650698080924291088388),(296,138551351017569),(297,102266259734690),(299,2089306088687961815077417696567316),(305,1121516718168203417),(306,8458074321168365905515481684746257),(307,136903627710504),(310,136903559970912),(311,864775247806136384),(312,84628054328772926644600837),(314,23021338319060455129677749655524807247829766774809),(315,72846488364282292471103628),(317,89464237222577361268318233),(318,8412152194057900466201),(319,250085953045702788528489005064),(321,136903559659584),(324,2353036843725960079999665409695769),(325,1121520017173307552),(327,37388594341265009296273825903220793385),(328,1085494519159013581),(330,37783211971508552973328425),(335,14610298719827592028177),(336,13208422760010325221414),(338,123709756670112),(339,139104865665144),(340,255042247670882120309248696351),(341,136904097587350),(342,16711360552),(345,1117016417613045880),(347,72845455265533977341075592),(348,8892402626147359522989),(350,255042247670882120309248696342),(351,132504104607784),(360,287228385464641857924936966164),(361,8043748802220925706402),(363,12953264180),(366,16980230279),(367,33853944789819433645621292),(368,1387141674136010772),(372,139104060145843),(376,8376907544552654404374835960995895),(377,1396149973036613654),(381,138555109081153),(382,2231322579063310946018978504687638),(383,123153624596567),(385,60150996303330420731199540),(386,8892375605649576943782),(387,968387732828315801),(388,8892371093253386739845),(389,131948912115776),(390,12953509928),(393,16711606312),(395,12952436776),(396,1040449724912705671),(397,138555109933176),(399,277331515718263861816842534956),(401,136905372803112),(403,136904835899432),(406,8855486620552901754921),(409,1013428127416975519),(413,126454374121569),(414,84628017435285879810891796),(416,132506789388328),(426,869298643609600052),(430,896305396288897076),(431,287228385538451353318900047892),(432,1139528916715233442),(433,139101174472756),(436,132506789404712),(437,139104865599608),(438,128108608430120),(439,1032474637598514404287347662873),(442,1117010368754556953),(446,13171371602989692387336),(450,16107700349),(451,869299742987010207),(455,71335072983965762107768884),(459,136905372655656),(461,309511608144956658305802051592),(468,1085497268139319472),(471,277329702366310821784260517913),(477,250090486701993780275893706760),(479,11363464594522804396052),(485,1062975421308510260),(494,1906764406486521671394827677384724),(517,1135044010395443265),(518,138551350796352),(530,15053020595190753755202),(534,1026932878649893001),(537,138555175993409),(539,126457260597391),(544,1080969473349263401),(546,126035128835749417312296977),(550,136904297939009),(563,138546787024920),(564,217895582757038166813528195080),(565,84628054328772926913060881),(567,123159664631894),(575,9150485859658302169097),(578,103366625961301252495368217),(597,250090486997141690403250184197),(606,8437739917780722073242583626604582),(608,1396146124611641369),(615,122060220711062),(637,136905372655817),(651,968387732626989209),(653,84625951183758698876117000),(656,127008492937417),(670,1108003719927685143),(674,609133602644441514852582883474),(694,1022570210552941657016003649558),(703,1071984270166769830),(705,13208364209366676987945),(708,9335137994714264248482),(712,14362288214),(719,139103522553952),(723,15033958525),(745,16980508878),(747,11400231966485950660616),(750,1121506265894813760),(754,32702415023542671729326757736682542253991788879876),(762,37480832969660160073408558),(775,711652309847171095),(783,36573216047056474777821209),(786,762601591827481013987880181787),(800,84931503408416281153953814),(802,232759326963731751916120752136),(806,1085494519158989007),(886,131956429291616),(887,1751936540138848260),(888,1396146123605008409),(890,1787965337157812228),(893,1823994134176776196),(894,1842008532686258180),(897,3514653),(898,3547445),(901,16107962433),(904,1080990367828746281),(905,3481873),(906,3800421132487614603289),(909,3449113),(911,3514649),(912,3547417),(915,3416349),(918,3383583),(920,3514655),(926,136905708413129),(927,3481897),(928,3547433),(929,14942340130748496445506),(932,1819512527466643500),(933,1842030525603495980),(941,8892402629996791210129),(944,3137847),(947,3547447),(948,126034354072493372836585513),(952,8301967182756440096913),(954,262472003526792244406432153644),(957,26598397344524330000916488),(967,3383639),(968,103669226418631032005124134),(969,3514711),(973,1013428127551463569),(976,139104864895072),(981,3416421),(982,309521885896220999687650746397),(986,1139516821281816738),(989,3481959),(992,869283245211238428),(997,9150670547930928717944),(1001,9076883578784258318534),(1009,103366958002694579468787734),(1011,3416445),(1013,1040455223410835663),(1015,138555109081185),(1019,39549238965584192134316546891953938440),(1027,8191322758108935544991),(1042,127008492937414),(1046,1117012568181407864),(1059,8486204919017993150497),(1071,14905446623357811671084),(1097,8560329707622524969126),(1101,13134545706772720951337),(1103,14942159953224739758086),(1105,869283245211238424),(1113,11363757328498919055401),(1116,8194856086002234362810171000070164),(1135,693273021577825671729526317081),(1140,1459208065542299657),(1147,16913399929),(1148,9298185943824139755625),(1160,287228385538451353318900097044),(1167,36876517584271886373928979),(1174,2150190453584585897409895756611588),(1183,58035154496824818998247447),(1184,103367511432038939214684179),(1186,1116972980930379896),(1208,11363433064927097757716),(1218,2048763556934763688188181169250326),(1226,11437373174605322559513),(1233,89464237222577361335427080),(1235,3383607),(1236,217896187293743957622208512008),(1237,2393542229418190921537392270819348),(1240,2393557092255444932944096265420817),(1244,11437373172956055117855),(1248,11363757328498918924313),(1250,16107700321),(1251,84120693112872),(1252,9297884160865784561694),(1254,9150310206077084893214),(1266,4888650044064973364516164249895046),(1270,84628054139608548155506696),(1273,3416373),(1276,1013428126947205273),(1277,3383655),(1278,131951596675096),(1279,255046176163273525740431646761),(1283,135254830145686),(1287,876598),(1288,72241878047169870420320452),(1291,138555110064248),(1293,136353804632183),(1296,11437512784544503603238),(1299,2150158270771006118234128973406212),(1303,262470492037476332793527459884),(1306,76171219038349435975893196),(1307,124825059259460919339827225),(1311,36573843357952170841579545),(1318,93695551328666361425813529),(1319,864776896871931929),(1320,2048741269480584687254327867416598),(1322,1121506268646277172),(1327,1044961022799282309),(1330,10367340402996542652436),(1331,89464237222577360865640473),(1332,84628054184645643940839441),(1334,8486484173537817460935),(1338,14430011540),(1340,1085498367650930864),(1349,136355548995704),(1350,136347495702615),(1354,9150553435095270719608),(1355,900799093062967305),(1356,8412697197792869286036),(1357,103367511454560235886788630),(1358,1085491220154278048),(1359,1013428127618302111),(1360,1085491219684516000),(1361,389300641935207681905832873525591345864708),(1366,1139548160853319868),(1374,1117002664724062233),(1377,16712007895),(1381,886400735277397602011667947561),(1384,9150589481488032718968),(1385,9335169512214403211384),(1386,1396163716931960863),(1396,72845455265533977341075596),(1399,9150553421901131186296),(1401,3456759802610970293228846808983953707041439748),(1409,107598678076773038438522948),(1412,1035942826683719814),(1416,31133566412661804285370376),(1422,136904567349449),(1423,2109588490735310581555671108583432),(1427,72845418376549429549342860),(1430,8892375605650314944687),(1432,74961333834901890245099640),(1433,105563317608472),(1434,16644571233),(1438,8377402724799867251619418779992086),(1440,131954281152609),(1447,1044949476249747589),(1450,138554572144737),(1454,1117002665260949529),(1459,107598678058758090038738980),(1461,1013423729102028959),(1464,107603142224867673168977988),(1470,1085497268072390820),(1481,10330856742414945779720),(1482,7932969247040450379935),(1487,124825059259460919809728537),(1489,9335133426783810166805),(1498,1108003719927685270),(1499,11437373172956055117849),(1500,2474746160557239841457292339200020),(1504,12617969311018800898073),(1510,136347764326487),(1511,136347495620673),(1513,135254830145734),(1514,115462211051653),(1515,11437445230550093045801),(1519,136904097587335),(1520,2393557084698662332589892580884502),(1525,11363757332347545362452),(1526,113643491687314119574593577),(1528,11363739317949035880468),(1530,13872496536165005320245),(1539,93696104915636158239940630),(1544,2150190453584401461496005454520324),(1546,107598678076772488547999780),(1548,7121262956101197283358),(1556,9150598493085333971064),(1562,138554573062240),(1565,126456051982423),(1566,131406069620886),(1570,136905708314825),(1575,9335174030108284944436),(1577,11363757328497979400217),(1578,89464975092337560468619289),(1579,292184982837694851586086641686),(1581,136905372770519),(1584,58337386136381010359820311),(1592,139103254085660),(1594,84930507212178157044424729),(1603,93997782959210404992327709),(1608,846786653983331404975054176263),(1622,8376887734489157882410459524702212),(1633,11363649245956488470569),(1637,1121528256127303704),(1641,2454389457624683023001919437324308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695053 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a044c1d50029 0x2432060c4f90a6e 0x3044408247061e 0x164426f80890b56) (w 0x4407280d10a06 0x71c338808b00b2 0x22601e8015017a 0x2a8427e85090015)) (q (w 0x1b1c04440cf838e 0x3bc32088de8113 0x745fa86c104ea 0x541c8803d0a86) (w 0x13a4022856b00b2 0x164408b80110116 0x87c2bf401d8112 0x21941e980610c2e))) (q (q (w 0x18c01e861f0432 0x44044808b09d2 0x16415f804506d2 0x88c4f240ef802a) (w 0x154c1b48617043e 0x1d6438f810281eb 0x21940748bf119a6 0xcfc07780f500c2)) (q (w 0x15ac1c88543074a 0x22c2748063008a 0x2242c88117057e 0x44068801d11f2) (w 0x3be00a803d00b2 0x66430481ab1031 0x100c32581490d8a 0x45c10c852b1782)))) (q (q (q (w 0x1fd43b287930e3e 0x12207acbb70ece 0x3d4440838703f2 0x7447c80ef06e2) (w 0x18c01e80d10b22 0x19ec044808b09d2 0xafc02283690022 0x26aa024c01500b2)) (q (w 0x2194087838101d2 0x1240c781c31392 0x541c8803d0a86 0x19ec045808909d2) (w 0xc3448640498022 0x12600880150092 0x224c596830100c1 0x7a44c185ad0aa6))) (q (q (w 0xf4c1ec82c1049a 0x219413889411032 0x4442958a69090a 0x1142b58015147e) (w 0x164403a894700c6 0x1e3c3ef87410e42 0x24342748bed0fae 0x22408580d1003a)) (q (w 0x16ac01e80590cf6 0x3be008808b0092 0x2ec05b824b002d 0x18430b82210532) (w 0x5e1c580630256 0x154c0758a5f013d 0x78425180b30b5a 0x8ac17088191306))))) (q (q (q (q (w 0x2194074846b12e2 0x251c1d2833f002e 0x1f7c3828721132e 0x15f200bc90d0716) (w 0x16b42a98b7d0c52 0x8d44c181e1040e 0x5c14d80af18aa 0x243434b80ef1102)) (q (w 0x3443ef801d0e82 0x16ac03a810b17da 0x4401e867b0092 0x13a40228059002a) (w 0x5e36380890116 0x4fa00ec015062e 0x164408b817b04ea 0x15ac02c83910a86))) (q (q (w 0x1d42d5803d008a 0xb5c05e808b003a 0x3440088015002e 0xf402c81870202) (w 0x61a022c015002e 0x402024c015002e 0x219440c8049015a 0x1140e181c91392)) (q (w 0x13a41c880110a86 0x5400b82d7017a 0x22c00e85ab007a 0x13e40d840178d8e) (w 0x2a022c54d003b 0x140c02282a508e2 0x540a682bf0c6e 0xf400888f7093a)))) (q (q (q (w 0x321c4c14049802e 0x1b1c43280a1131a 0x2c2388a350b6a 0x141c01682a50182) (w 0x4040248503008a 0x23dc367849d0072 0xffc00a8011007a 0x315c41a4049802e)) (q (w 0x219202cc81b106e 0x138c3638881023e 0xe408080230b22 0x6f40e386cf017a) (w 0x4401e80490386 0xe600b83ff002a 0x1502024c7671499 0xa9451a80c108e2))) (q (q (w 0x48a030c5030a9a 0xe401188f70d8e 0x150c0088015002e 0xd44ad4011807a) (w 0xb5c41340159066 0xb24459401791ea 0xe627f800a806b 0x4c004800f01c5)) (q (w 0x3e00381ce8013 0x11a009c10f13d9 0x105a01ec34b0692 0x11e1e183eb0892) (w 0x20b2031c3911669 0x266c044c64d0522 0x22e2d285a91302 0x1a7a04fc50b12d9)))))) (q (q (q (q (q (w 0x2a050c691064e 0x5b2056c48f0932 0x1b5c4cd40af82be 0x2de0df80d08167) (w 0x2d5205dc50505f5 0xd3c1df40bd8daa 0x226c03a837c81c7 0x62c24d8ad081d7)) (q (w 0x242a077c0b1056e 0x8c4ab40f5861a 0x40e0e180d08203 0x2c7411a80731225) (w 0x288448c87630e7e 0x1a0c10781f30702 0x21b4039c60b0b2a 0x2b42085c80b0882))) (q (q (w 0x11e290836d008e 0xcfc3da808d15d1 0x120c40b81610372 0x1c9c3d3854708ee) (w 0x26ac38c87210d82 0x67443f81a5028a 0xdaa046c00901d2 0xafc1a085f70752)) (q (w 0x27ec0d388b8823b 0x1c5c38e89f3134e 0x1ed208fc2c90e32 0x17c0b081b901de) (w 0x47c235814b102e 0x23408281090df6 0x21fc34589431326 0x69403280e9033a)))) (q (q (q (w 0x135a032c0090592 0x1aec56880710cae 0x17fc082850d06d6 0xe341c389ab0f6a) (w 0x23600484ad06e2 0x255c255858d00c9 0x4744c086770592 0x1a2c0ce887f011a)) (q (w 0xafc43181a501d2 0x1f2c5a78b3080cb 0x534077c4ff06c2 0x67443f80650a1a) (w 0x1fbc004886301d2 0x2428680ee80cb 0x1cc40ac803a81df 0x1d945f089f30e3e))) (q (q (w 0x130429183810ebe 0x19dc16480e9034a 0x264c077887f021e 0xb44c0814d1286) (w 0x2d7427287ef0077 0x3d4431868b00ca 0x3e441f89751316 0xa6405884a480cb)) (q (w 0x185c1828a790c6e 0x44a058c369043e 0xc1426b8207020a 0xdac23f8ad107e2) (w 0x2c43da81610a1a 0xda434a84ad011a 0xc3448586870592 0x244ba8b5d057e))))) (q (q (q (q (w 0x11c0748975034a 0x3e4032883f10c6 0x2d74272803a808f 0xc344858687033a) (w 0x3a44ba804710fe 0x1fbc07c883f10c6 0x2cd418d851112ea 0xd84267403b92ea)) (q (w 0x261443f810515a2 0x260407482c9033a 0x11e004850d010a 0x242c29082891315) (w 0x260433b8ad315a2 0xdaa032c50d010a 0x43c4858699176a 0x236256883f020a))) (q (q (w 0xb4c5da807d1529 0x242c34c84ff06d6 0x128406e898b030a 0x50c02f806f102e) (w 0x83c0e8825680fb 0x262c40386831216 0xdac0448ad100e2 0x17dc2c484ff0a1a)) (q (w 0x1c5c4d389431326 0x2425680750296 0x81c5ca890a8163 0x7c453382c70592) (w 0x1c7439f80b11302 0x289a058c0750296 0x5bc0b881e702ba 0x27cc4b8872708d2)))) (q (q (q (w 0x376074814b0e32 0x94c0ff809904ed 0xdac01f8619152a 0x12b42fb86350282) (w 0xfe00482c10d32 0xdbc13d85f51345 0xd0c01f89810b4a 0x120c40b80dd067e)) (q (w 0x242c23b847b08f2 0x21fc291819d0a8e 0x18744a189930162 0x1e9c38e873f0e32) (w 0x69403a814b0e42 0x255c3f786af01d2 0xf24017823c807f 0xdac1698bb5152a))) (q (q (w 0x11c485869909fe 0x25d441f84ad0a1a 0x2443180f90076 0x3e44318923007e) (w 0x1fbc41f89750076 0xbe4ba806312ea 0xac54a83091315 0x1a641f2848b176a)) (q (w 0x269c260890b06d6 0x12b438c87170f56 0x1abc04289810cee 0x19443f808d00fa) (w 0x3e430e803b0a1a 0x12b443180e9034a 0xbc5ae80851302 0x24491883f12ea))))))) (q (q (q (q (q (q (w 0x5e414f80c48057 0x1bc0478143020e 0xac3f7402f82b6 0x14444ba806312ea) (w 0x77a015c9750fde 0x175c5f5403b8f36 0xaa01fc35101d2 0x94a023c99b010e)) (q (w 0x241c340658012 0x21e004835480fb 0x1622046c00906b9 0x2407840998012) (w 0x14600480508163 0xc0a062c0090271 0x1bc28d40098012 0x3be087803e81bb))) (q (q (w 0x150c26089cd01a1 0x27043a989a7008e 0xac282899f0592 0x40c43140f1907e) (w 0xac491804701e2 0x218a078c92301ea 0x21fc0c781c301de 0x267c41f80ff01a2)) (q (w 0xac49180470a0a 0x20fc07880751216 0xe0c2968aa28207 0x23c04982df063e) (w 0x38c03c86b302ba 0x1f9c396816f02e2 0x1c6438b872713e6 0xd4407486750286)))) (q (q (q (w 0xacc50340798d42 0x264c2ab8079020a 0x1874282899f1286 0x1a6441f80f100ea) (w 0x63c07f887f0206 0x70c431803b102e 0xac491804701a2 0x5c405f802e80f3)) (q (w 0x1c4c38f870302de 0x9fc62987570eb2 0xd44074807503d2 0xbc03c8980805f) (w 0x63c0e1881710c6 0x3fc068803b10fe 0x267c41f89431326 0xac49180470a0a))) (q (q (w 0xac011895701e2 0xbc05d802a805f 0x12b45da85d28057 0x11e07d810c805f) (w 0xaa03cc0b501f1 0xe64556408f938e 0x195c4ff818b1302 0x133c26883d3086e)) (q (w 0x494256898b12ae 0x10b2049c02b036a 0xcfc53a8155155a 0x24c05c80b10cae) (w 0x4940da8ad109a2 0x24e01584ad00f2 0x30f426782450c69 0x2642fb812100e2))))) (q (q (q (q (w 0x2f5c6438981008e 0x20b4049887f0702 0x218c27f808f0a1a 0x262c485892300f2) (w 0x11e4ba87ef0056 0x1d7c4f986250ed1 0x65c1c08be105ee 0x29d428a887f0772)) (q (w 0x2c44128517020a 0x1a1c1b583f1176a 0x22402a808b1302 0x218c01584ad09fe) (w 0x1a54164895700f2 0x242c023808f0636 0xc3c015404792ea 0x342023c923008e))) (q (q (w 0xac4918047038e 0x156031804780f2 0x1544ba80bb008d 0xe04183887e808f) (w 0x26046438bd706d6 0x1e4431802b005a 0x23c4c5890b008e 0x6c016898080ab)) (q (w 0x1544cf83510cea 0x11c03c88631216 0xac187808f1316 0x6e4ba80631246) (w 0xc642568bd51289 0xac023801b012e 0x1fba00dc0470046 0x11e4ba801b0a22)))) (q (q (q (w 0x11c28280cf142d 0x248a02ac02b0036 0x11c05b80550166 0x6bc00dc02b0036) (w 0x414017402b938a 0x1a0c164820f0226 0x242418889c4805f 0x1d42728691005e)) (q (w 0x1b545d180031312 0x6c01589fd017a 0xac36a89548057 0xbe28286ec8057) (w 0x11e015801b035e 0xe1202ac6c9009d 0xac00d804f035e 0x3a46384047808e))) (q (q (w 0x44c29e85d280c7 0xc4447f82c9041e 0x25b400684ad0d22 0x1a0c37680630006) (w 0x1e6282800312da 0x1f02044c075186a 0xa2c082818f007e 0x14cc063408b8556)) (q (w 0x63c0778094811f 0x23c283808b0516 0x1d417782270036 0x58c18883848117) (w 0x13c04481750116 0x1d400d802b00f2 0x141402a4079808e 0xac03c883d1066)))))) (q (q (q (q (q (w 0xa3c14540558036 0x23ec2828959011e 0x253406d81750622 0x6c023802b00aa) (w 0x11e19289c48057 0x15600d82ad0055 0x11e19280470dd9 0x1ce405844100e5)) (q (w 0x246c0db81c50215 0x29b203cc3250006 0x2264fc8a9f0666 0x14542a680ad00e5) (w 0x1eec3fa82a10d8a 0xe045eb87630ece 0x83c03c808910da 0x1a0c305831511ea))) (q (q (w 0xc38883251236 0x1414205407382ea 0x2260db808880f3 0xac02a807900e5) (w 0x6c01580470036 0x25cc1928b40808f 0x1b34282899c80ab 0x6c01583251242)) (q (w 0x6c015804700aa 0x11e00d82670057 0x14144b681ad12d5 0x311436a86c9009e) (w 0x11c00d86910006 0x11e01583ff0616 0x15649283111219 0x1ce1ff86d50615)))) (q (q (q (w 0x4da03cc181009d 0x1ce03980790622 0x1e61ff86c90615 0xac00d804700e6) (w 0x11a039c6d9008f 0x8c4b940478dae 0xae039802b008e 0x7c2023c01b072e)) (q (w 0x1394423885d01d2 0xc02689790676 0xb242df861d0156 0x2c29e811280e7) (w 0x13fc42d850d01d2 0x260c27280750a22 0x18740558691106a 0x12b402382c90056))) (q (q (w 0x1874144408b8036 0x14f4005408f8cee 0x144427f850d00b2 0xc045808f1082) (w 0x6c256802b0d22 0x1b2c3458047041e 0xac00d85bf00e6 0x24b45284059808e)) (q (w 0xd0c1a682cd020a 0x11a40f88bb5077a 0x694074800b01d6 0x144427f884d0a1a) (w 0x4ec2568a0f0d22 0x1d427280031206 0xac30e80ab104e 0x6c188890103d2))))) (q (q (q (q (w 0x1b2c02a4073808e 0xac00d85bf00e6 0x1cfc533405580b2 0xef412c871d1822) (w 0x11a458f814b03e2 0x16603a81e901d6 0x15600d80551585 0xaaa039c3af12d5)) (q (w 0x3440e18549001e 0x20ca007c4ad01fe 0x3c4b688ff00e6 0x16fc30e80030622) (w 0xac00d80551586 0x3a402c400f808e 0x2474487884f149e 0x103202ac4e50b36))) (q (q (w 0x246c48c80550a22 0x244c41480470006 0x6c62d801b001e 0x3a400c40558056) (w 0xaac38f8b9280e7 0x213c62985490eb2 0x141c4148073031e 0x7a40688505009e)) (q (w 0x15448b8c5b1232 0x3c489882900ea 0x3e023802b0036 0xeec42e40478db2) (w 0x31c202ac979013e 0x22e2cf83bb0a0a 0x10cc04585050019 0x2532045c01b00ea)))) (q (q (q (w 0xe5c62d808b089a 0x11c007801b0056 0x23e5da8a988117 0x11c41985050475) (w 0xac27d800f0116 0xb74206400f8036 0x1a44256807f176a 0x11e09283250006)) (q (w 0x1eec2df80251231 0x2b0c4f987ab0e7e 0xe0417a875f0ec6 0x246c34182c9041e) (w 0x11c43681730006 0x11e36c8325055a 0x22613180030111 0x1fc5da82dd0865))) (q (q (w 0x4943488003095a 0xc940238089122e 0x53c0a8808e80ff 0x1a440ba8c5b01a2) (w 0x330c07b4089895a 0x23fc5eb875f13e6 0x245c18a8379007a 0xc044896d10ea)) (q (w 0x11c03f82ad064a 0x6c015800f09f6 0x3c5468966801f 0x6c05a89748037) (w 0xf65e689668057 0x194c02e4047801e 0x3c153405d8e2e 0x16c02e814680ff)))))))) (q (q (q (q (q (q (q (w 0x259c074830d00ea 0x20fc007837512ae 0xbc202ec90b00f6 0x1d4c35f86c10ada) (w 0x3a41a889c106be 0x1ec044c2c90cea 0x255c1eb883f06ea 0x3c4b381dd12ea)) (q (w 0x248c0ee897500ba 0x259c4c5807f133e 0x1b04656405d801e 0x16c1af875300da) (w 0xb2433a83511382 0x15ac1ba895700f6 0x3c4b38001133e 0x1ea036c83f1216))) (q (q (w 0x30c036883f01d2 0xf4c3e981de80db 0x194c0f484c71302 0xac41f89c118a6) (w 0x3c4b38001133e 0x1c5c3c7871913e6 0x141c43180e9028e 0x1a5c342830d00ea)) (q (w 0x17400d897500da 0xdd44ab892312ce 0x179202ec83f001e 0x19440f381e313f6) (w 0x11ac1cd84690e2e 0x3a42cd80750342 0x2994235406d86a2 0x60c40b81570342)))) (q (q (q (w 0x77c41f80e90ee2 0x267c283886306a2 0x6c4ba89cd0a0a 0x4141ba895702ee) (w 0x17408b890b0716 0x248c0078967107e 0x1274016806080bb 0x27345b581de80c3)) (q (w 0x5dc02e801b12ea 0xd4429583dc80bb 0x21fc08880e90322 0x267c007896700ba) (w 0x20fc00d89750a0a 0x1ee00d897500f6 0x17443f82d101e9 0x218c1a880e90cea))) (q (q (w 0x20fc00789670a0e 0x6c4ba8505133e 0x11cc0ef407f9246 0x3340e480450117) (w 0x50c06e805f102e 0x7a462987590e3e 0x218c074819100fe 0x2af401685071302)) (q (w 0x25d4282899f00f6 0x17443f81110036 0x20fc00789671246 0x1b34023405d8056) (w 0xb9202ec05d008f 0x1c5c4f9878f0fc6 0x17202fc1470e32 0x11e023892303aa))))) (q (q (q (q (w 0x128c15c808b0051 0x260440b86090582 0x330c01a8aa30d8a 0x3b44f987310fea) (w 0x24443af87650ece 0x21fc08d83811372 0x1a841a885151852 0x140c4cf80e50cea)) (q (w 0x264c4a181c70a0a 0x25d4023800f12ce 0xa6431805d0036 0x25d401480bb1245) (w 0x3c50d85070036 0x6c4ba802b1216 0xa65e789228037 0x267c366830f1245))) (q (q (w 0x17400789670002 0x45c481401b8036 0x76a015c003009a 0x30d201ac01b001e) (w 0x2672023c035017a 0xc94492405d8daa 0x3c136407b9082 0x6ca045c01b00ff)) (q (w 0x3c48a801b001e 0x1fe2a1807e811f 0x2542049c01b008e 0x269c38f8c07067a) (w 0x45c5f587530eb2 0x25e28180c0812b 0x202427c80ad0a9a 0x17c0368c610102)))) (q (q (q (w 0x23d4270807507ae 0x25448288fb1206 0x4ec0748543001e 0x6c001808f1876) (w 0x248202fc3510cea 0x24c02f86c9035e 0x6a02fc0470036 0x54c00d406d8622)) (q (w 0x2541888920812b 0x17e023801b00be 0x20c203fc07f0035 0x254023401f803e) (w 0x17e00d805f1996 0x1fe02386cd00fd 0x1fc049807900be 0x1414364886480bf))) (q (q (w 0x17e02f8861008e 0x2492035c06b12d1 0xb241544079806a 0x246c188890280ff) (w 0xc9443640938006 0xb2415e807f0c1e 0x21b4192881c80ff 0x17c2838046812b)) (q (w 0x23c366806a808f 0x243202fc00f0036 0x23e00d800f03b6 0x1e600d81af00f1) (w 0x169c04fc1af0035 0x22400c40ad80f2 0x2ba044c4e107ae 0x1bd457987230122)))))) (q (q (q (q (q (w 0x3a40d0803f00ce 0x1c0c3a989a706a2 0xfe16489c10eb2 0x20c0dd8237083d) (w 0xbe410a803f1016 0xdfc25384a9134e 0x2ee43a9886d06f6 0xd444e082d106be)) (q (w 0x2474487867501d2 0x127416486a10d12 0x19e3b086c4807f 0x24642a8803f0031) (w 0x23d40448913005a 0x246c34f8693127e 0xc03c80ad013e 0x6c023832300be))) (q (q (w 0x514288819e807f 0x10cc0068063027a 0x26543b2871f0db2 0x17c08b803f0036) (w 0x23fc372808f00c7 0xfa031c03f00c6 0x6c282804f0d9a 0x10ca01fc0630a86)) (q (w 0xc4c01f4063806a 0x76c029403f8036 0xfc00d8003001e 0x246203cc6cb00be) (w 0x23d408b8185005a 0x1e405589131236 0x11c30e801b0006 0x25b203cc03f00be)))) (q (q (q (w 0x20e00d80030a0a 0x17c04187150301 0x141c42e4083807e 0x240c01582c900b6) (w 0x14c03a84e112da 0xc02f80790106 0x1532015c03f0036 0x145429584771832)) (q (w 0x1d427086450416 0x1c5447f83d70b36 0x30454e800a80b7 0x204041c50309f2) (w 0x23fc007805b18c2 0x11c02f803f0e2a 0x644283884c80b7 0x16c0c7808310d6))) (q (q (w 0xac38a88f511fe 0x1e402f803f008e 0x16e05582268057 0x11c30e801b0056) (w 0x89a015c03f027a 0x4f401f802b0722 0xac17780928057 0x20636c80798036)) (q (w 0x1a7c2df80550395 0x138403a80790102 0xfc02f80470006 0x15600d802b0d26) (w 0xc02a873d12a1 0x6c0158693008e 0x1b6036802a80ab 0x16201ac035081a))))) (q (q (q (q (w 0x243c2cd84e100e6 0x64400c4059923a 0x1640c7808310da 0x245c34f85bf1232) (w 0x17c023803500da 0x6c0158693007e 0x18c00d401980aa 0x244a00cc0190db2)) (q (w 0x2ac01586930e7a 0x6c023861d0032 0x6403186d90033 0x64442740198036) (w 0x1b2c0ed807a8057 0xd600780190036 0x2ac102403f8db2 0x113441440558c3a))) (q (q (w 0x6400a82ad035e 0x20a202cc01b001e 0x1fc04181b7037a 0x3c00c801f009a) (w 0x20a02fc0470036 0x1b3402f406d836e 0x1a4366820480bf 0x22c02f801b0032)) (q (w 0x6401f801500b2 0x18c4144059801e 0x18740558019055a 0x16a02fc01b008e) (w 0x16e00d80470c3a 0x2ac026829504dd 0x19d400d80470c3a 0x1b3400c82ef00b6)))) (q (q (q (w 0x16401f805f0116 0x16c226805480b7 0x6401f801500b2 0xfe023801b001e) (w 0x15604a88a30105 0xe040ec87911535 0x46c10786890a56 0x54034805500b3)) (q (w 0x6bc26c83d70b36 0x11c30e88290156 0x13401f800f003e 0xab402dc0190036) (w 0x166c02c405f8036 0x1eec012826f07ae 0x1d8c4f987ab0e7e 0x83c04a8ad50ebe))) (q (q (w 0x13400f820500da 0x11c00d805b064a 0x3c00c8035002a 0x1b64006400f80be) (w 0x3a00ac00f007e 0x6c00a8543089a 0x562868038801f 0x11200cc02312a9)) (q (w 0x44007401b812e 0x2cd400fc0c9001f 0x14144ba800f05ae 0x3c1008011003e) (w 0xd60078316804b 0x267c01cc6d9009d 0x267a01fc9250022 0xfc00780110062))))))) (q (q (q (q (q (q (w 0xd40508b348063 0xc400880a10f42 0x4459a87a0807f 0x316c4e240458062) (w 0xc40228c5b005e 0x135c577887e805f 0x18d410782450ef6 0x1940c386191216)) (q (w 0x6941e5838f03fa 0x218c32b865f00e2 0x10c174898b002a 0x27404c85110282) (w 0x1d41b184ad0bee 0x14144ba8b5d12ae 0x3e2021c00f010a 0x9441f80430a0a))) (q (q (w 0x44018802f007e 0xbe007802f01a6 0xc601780110079 0xc401c80351249) (w 0xc401c8924807b 0xc4402980aa8073 0xe402e80030c3a 0x94420804f007a)) (q (w 0x76c017803100d6 0x1b34012c02f0062 0xc63658024805f 0x248a01cc011107d) (w 0xe201ec02f0022 0xe6007803d05ae 0xbcc17b820910bd 0x6600c8964807b)))) (q (q (q (w 0xfe008803112e9 0xbc021c0351245 0x141c01f40458022 0x11e0088863007f) (w 0x1bbc05183db0095 0x38407381f70e66 0x1d9439f871f0286 0x63c08786f10ec6)) (q (w 0xec068887f102e 0x1d4177813b01fe 0x2a2c007859b041e 0x155c4ab86cd1246) (w 0x2140228039004a 0x259c0188975008e 0x1fac0ef40478022 0xc44ba80471316))) (q (q (w 0x11e0088967095a 0x205c25180c502c1 0x14ac63a80128097 0xf4c01940138702) (w 0x1fdc3608645146e 0x18540ef4033822e 0x874019871680a7 0x262c08b80750342)) (q (w 0x25d4029804b0e2a 0x4c43f807d0d96 0x16b4366892303a6 0x1c544c5803f10c6) (w 0x255c03a8047157a 0x9401c8045010a 0x25d4281800f0022 0xce00880250d96))))) (q (q (q (q (w 0x4ec3a18a2f0079 0xcc545403985de 0x61a019c011004a 0xfe491803d801e) (w 0xcc008890b005e 0xca022cc5b0067 0x2452023c00f0136 0xbc019804501a6)) (q (w 0x34c1c24045801e 0x1140078033004a 0x171400e8050808b 0x760078033078e) (w 0x20a2025c9a71679 0x34c48d405181a6 0x32402840538e2a 0x11c029800f0066))) (q (q (w 0xc30e802d0bba 0x92016c00f0066 0xb40198ccb0d92 0x244c00e891680a3) (w 0xb4019871501a6 0xc4023804500a2 0x262200ec00f005e 0x94016801d0d92)) (q (w 0xbc02280330006 0x7406988f4803b 0x760078033005e 0x3c00e80d70065) (w 0x9600780d2803b 0x21a016c00f01ad 0x3c079402f801e 0xce007827c8063)))) (q (q (q (w 0x232022c00f189d 0x3c52a4047801e 0x14e007846680a3 0xb5a02cc00f0135) (w 0x3c004405b801e 0x3e00780168013 0x5e4b3871512ad 0x146417805112ad)) (q (w 0x20a2027c04f133d 0x262a02ec83f004a 0x25d202fc91b004a 0x19659a80638022) (w 0x1a61a983470e95 0x20fc019803500c9 0x19402d801112ea 0x1b602c8065803a))) (q (q (w 0x2cca035c46f00d5 0x1b4032801f0066 0xce0328025003a 0x19401985110865) (w 0x192038c033122e 0x2ed400a4073803e 0x26a40828691095a 0x25dc27d894d00ea)) (q (w 0x341bb820f0d9a 0x194001896d12e6 0x1cc4198071033e 0x360368033122e) (w 0xcc006802d11fd 0x36032802500ca 0x36006861d0e15 0xcc0068025122d)))))) (q (q (q (q (q (w 0x36032806b00ca 0x4006401583ba 0x52019c6cb04a2 0x23d200ac033004a) (w 0xbfc00640338d9a 0x18a006c5a7002a 0x360068025002a 0x744c180158a0a)) (q (w 0x94366891880c7 0x7403180111302 0x8e011800c80c7 0x56366801500a5) (w 0x7425680310a89 0x16c00f89228063 0x5600a801100ba 0x248a00cc3ff0031))) (q (q (w 0x14140274045808a 0x17600685430022 0x172032c5070019 0x1a40c9406b8d9a) (w 0x1bc429681150412 0x1c9c22289a7014a 0x50c38c87170e36 0x43c03a82ef0276)) (q (w 0xe7c00440698702 0x1c01884cf0cba 0x3541598037000a 0x63c03480df14ea) (w 0xec0688863102e 0xbbc09e84ad0a0e 0x18c01a800d1326 0x248c00e887f12ae)))) (q (q (q (w 0x5402e802300d6 0x1ac49180ff0022 0x17a002c011001a 0x50c366871700ee) (w 0x21b2003c10f0702 0x10403a80070d9a 0xc42998a9901be 0x4400a813d095a)) (q (w 0x9434882ef00ba 0x3427d817500b2 0x1e00e80050006 0x1c0ca802b10d9) (w 0x9400a813d00ca 0x2dc431a4007800a 0x2c443db829b0f56 0xee4366805f1596))) (q (q (w 0x11b40238b0914ea 0x2f4c5ef81a907a6 0x1a4400186870ce6 0x6ec54b805909f6) (w 0x164003853501b2 0x18c006800509f6 0x1602e8011002a 0x4448586cd007d)) (q (w 0xca003c00500ba 0x1740038025005a 0x1b340214005800a 0x1c2d28100800f) (w 0x18c02e8011001a 0x142c38ac3000a 0x259c0358282800b 0x266a002c0050022))))) (q (q (q (q (w 0x1e002801100b2 0x1a4434f80190659 0x1c00e800312ca 0x14008899b001a) (w 0x248c05d800c800b 0x13a003c011006a 0x1b3400685430002 0x2d9a004c0050022)) (q (w 0x1bec0f5823311d2 0x563a587490ede 0x4029805b014d 0x6008883f000a) (w 0x4f400383910449 0x37405440198002 0x9043a4870f113e 0x5f40bf83df02b6))) (q (q (w 0x1eec38f87311596 0xbf43b187650c22 0x15441078a4d0f5a 0x16d4005898b08ae) (w 0x18428182a50b0e 0x264c34284bb00c6 0x267c35081171286 0xe04002852b0a0a)) (q (w 0x141c43181911216 0x12740008011000e 0x9c551400b801a 0x9943988b03182a) (w 0x293425e87650f56 0x179c4c58551041e 0x18dc31a85870b6a 0x19cc08b89431326)))) (q (q (q (w 0x1fd2011c99f0746 0x1854362898b0092 0x18c0ef80230c12 0x267c35080010d0a) (w 0xe04002852b0a0a 0x1c28388631216 0x2c0e48817093a 0x64491800d10fe)) (q (w 0x205c03780130022 0x4002800b0392 0x141c431887f1216 0x3400380191246) (w 0x1d4009400b8022 0x218c0058abd12ae 0x1c002800d0a0e 0x4443f890b0002))) (q (q (w 0x15c30480668017 0x1acc2f385ef0eb6 0x52440b80e702d6 0x1f9438b821d067a) (w 0x45c4c98685173e 0x267c33986a11216 0x1455e80630a0a 0x255c03a850710c6)) (q (w 0x248c00581bd0036 0x4008800d0032 0x17bc0f74013800e 0xbdc01c86fd0ca2) (w 0x11144d384250232 0x1c6438b820d0f56 0x45c0d0821d1352 0x8e03a85a50ce6))))))))) (q (q (q (q (w 0x77c593861501f9 0x8c40b84a30582 0x18c00985290a4a 0x267c4a189930d0a) (w 0x218c4ab8abd0a0a 0x6c00b898b0a0e 0x64491800b037a 0x4003890b001a)) (q (w 0x7400880050976 0x11141328a2e8027 0x1c6432784a707aa 0x68410e89b10c8a) (w 0x169400281170d0a 0x2ba2011c07500c6 0x584017861701fa 0x740de84a30582))) (q (q (w 0x205c3608022804f 0x262c0098371004e 0x2af44ab801710c6 0x1c25d801b0a0e) (w 0x448589431326 0x6f4282899f000a 0x4400c89230016 0xf40144001801a)) (q (w 0x600880050002 0x8fc000400780b2 0x2ac414400b801a 0x20a2008c3ff003e) (w 0x14400f81cd00aa 0x1403185430022 0x134107800d0d36 0x2c00780070002)))) (q (q (q (w 0x1dd46488014801f 0x17b41bf837b0ca6 0x2c0c17982f903ca 0x1ea43b3879316ce) (w 0xee43df87bd0e72 0x182450885830096 0x28d43508673123e 0x15442c7820f022e)) (q (w 0x246c47a85030042 0x172c05580cb008a 0x12ec03183ff093a 0x1a6c00180050d0a) (w 0x2c007813b000e 0x3600e800d0002 0xc38a80251235 0xc01288f48007))) (q (w 0x4002800d0bba 0xb4005800f000e 0xe0e080018002 0xc00480251241) (w 0x1b2402e40018002 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h64 h92 h106 h108 h110 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have good : Claims4 f s2695053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3898,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,Z1822,Z2795⟩,⟨⟨Z183,Z3979,Z183,Z183⟩,(R u21 Z1140 21),Z2028,(R u57 Z3003 57)⟩,⟨⟨(R u106 Z505 106),Z4057,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1372 92),(R u110 (R u106 Z2362 106) 110),Z3335⟩,⟨⟨Z755,Z4145,Z755,Z755⟩,(R u63 Z1572 63),Z2644,Z3660⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3921,(R u1 Z42 1),(R u1 Z42 1)⟩,Z980,(R Z1870 u108 108),Z2863⟩,⟨⟨Z300,Z4000,Z300,Z300⟩,Z1189,Z2056,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z542,Z4075,Z542,Z542⟩,(R u92 Z1437 92),(R u63 Z2390 63),Z3439⟩,⟨Z788,Z1646,Z2661,Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),(R u57 Z2918 57)⟩,⟨⟨Z373,Z4019,Z373,Z373⟩,Z1228,Z2191,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z574,Z4096,Z574,Z574⟩,Z1501,(R Z2434 u127 127),Z3515⟩,⟨Z817,(R Z1737 u42 42),Z2685,Z3810⟩⟩,⟨⟨⟨Z147,Z3957,Z147,Z147⟩,(R u21 Z1085 21),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,(R Z1309 u28 28),Z2232,(R u64 Z3278 64)⟩,⟨⟨Z645,Z4127,Z645,Z645⟩,Z1538,(R Z2588 u122 122),Z3575⟩,⟨Z883,Z1787,(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z941,Z1842,Z2806⟩,⟨⟨Z190,Z3984,Z190,Z190⟩,(R u21 Z1145 21),Z2042,(R u57 Z3013 57)⟩,⟨⟨Z515,Z4061,Z515,Z515⟩,(R u92 Z1421 92),(R u110 Z2370 110),Z3347⟩,⟨⟨Z774,Z4150,Z774,Z774⟩,Z1584,Z2648,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3925,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u101 Z1890 101),Z2889⟩,⟨⟨(R Z323 u5 5),Z4004,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨Z548,Z4080,Z548,Z548⟩,(R u92 Z1441 92),(R u63 Z2399 63),Z3454⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),Z2666,Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3943,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u110 (R u101 Z1933 101) 110),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4024,Z402,Z402⟩,(R u57 Z1239 57),Z2195,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R Z590 u28 28),Z4100,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1512,(R u110 Z2465 110),Z3524⟩,⟨Z823,(R u106 Z1753 106),Z2689,Z3823⟩⟩,⟨⟨⟨Z153,Z3964,Z153,Z153⟩,(R u85 Z1105 85),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z471,Z4042,Z471,Z471⟩,(R Z1314 u28 28),Z2243,(R u64 Z3283 64)⟩,⟨⟨Z677,Z4131,Z677,Z677⟩,Z1542,(R Z2593 u122 122),Z3614⟩,⟨Z898,Z1798,Z2764,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z946,Z1850,(R u63 Z2824 63)⟩,⟨⟨Z261,Z3988,Z261,Z261⟩,(R u85 Z1167 85),Z2047,(R u121 Z3028 121)⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,(R u92 Z1427 92),(R u110 (R u106 Z2374 106) 110),Z3388⟩,⟨⟨Z778,Z4155,Z778,Z778⟩,Z1606,Z2652,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3930,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R Z2907 u128 128)⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1215,(R u121 (R u106 Z2100 106) 121),(R u64 Z3173 64)⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,(R u21 Z1449 21),Z2412,Z3465⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2676,Z3782⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u110 (R u101 Z1939 101) 110),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R u57 Z1251 57),(R Z2219 u108 108),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u92 Z603 92),Z4107,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1519,(R u57 Z2490 57),Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,Z2693,Z3835⟩⟩,⟨⟨⟨Z159,Z3969,Z159,Z159⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R u57 Z2950 57)⟩,⟨⟨(R u106 Z489 106),Z4047,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1358,(R u110 (R u101 Z2304 101) 110),Z3318⟩,⟨⟨(R Z697 u46 46),Z4136,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1553,Z2616,Z3642⟩,⟨Z903,Z1808,Z2772,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,Z959,(R Z1866 u108 108),Z2842⟩,⟨⟨Z285,Z3994,Z285,Z285⟩,Z1180,Z2052,(R u121 Z3041 121)⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,(R u92 Z1432 92),(R u63 Z2385 63),Z3433⟩,⟨⟨Z782,Z4159,Z782,Z782⟩,(R u92 Z1633 92),Z2656,Z3726⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,(R u92 Z1020 92),(R u101 (R Z1904 u69 69) 101),(R Z2911 u128 128)⟩,⟨⟨Z344,Z4013,Z344,Z344⟩,Z1221,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u110 Z3204 110)⟩,⟨⟨Z561,Z4090,Z561,Z561⟩,(R u21 Z1467 21),Z2421,Z3508⟩,⟨Z811,Z1712,Z2681,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2228,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z619,Z4112,Z619,Z619⟩,Z1530,Z2562,Z3569⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,Z2700,Z3859⟩⟩,⟨⟨⟨Z176,Z3974,Z176,Z176⟩,Z1129,Z2016,Z2999⟩,⟨⟨(R u106 Z498 106),Z4052,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1365 u28 28),(R u110 (R u106 Z2356 106) 110),Z3323⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,(R u63 Z1563 63),Z2630,Z3653⟩,⟨Z922,Z1814,Z2791,Z3892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z930,Z1828,Z2797⟩,⟨⟨Z186,Z3981,Z186,Z186⟩,(R u21 Z1141 21),Z2029,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,(R u92 Z1373 92),(R u110 (R u106 Z2366 106) 110),Z3337⟩,⟨⟨Z771,Z4146,Z771,Z771⟩,(R u63 Z1573 63),Z2645,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R u37 Z1873 37),(R u64 Z2868 64)⟩,⟨⟨Z305,Z4001,Z305,Z305⟩,Z1193,Z2057,(R u57 Z3111 57)⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,(R u92 Z1438 92),(R u63 Z2392 63),Z3445⟩,⟨Z789,(R u92 Z1649 92),Z2662,Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3940,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1060 85),(R u37 Z1915 37),(R u57 Z2919 57)⟩,⟨⟨Z375,Z4020,Z375,Z375⟩,Z1229,Z2192,(R u63 Z3231 63)⟩,⟨⟨(R Z586 u28 28),Z4097,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1506,Z2435,Z3517⟩,⟨Z819,(R u106 Z1749 106),Z2686,Z3816⟩⟩,⟨⟨⟨Z149,Z3958,Z149,Z149⟩,(R u21 Z1086 21),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z462,Z4038,Z462,Z462⟩,(R Z1310 u28 28),Z2233,(R u64 Z3279 64)⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1539,(R Z2589 u122 122),Z3577⟩,⟨Z894,Z1788,(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z1843,(R u63 Z2811 63)⟩,⟨⟨Z191,Z3985,Z191,Z191⟩,Z1154,Z2043,(R u57 Z3014 57)⟩,⟨⟨Z516,Z4062,Z516,Z516⟩,(R u92 Z1424 92),(R u110 Z2371 110),Z3351⟩,⟨⟨Z775,Z4151,Z775,Z775⟩,Z1585,Z2649,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1891 101),Z2898⟩,⟨⟨(R Z326 u5 5),Z4006,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1200,(R u57 Z2083 57),(R u121 Z3150 121)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,(R u92 Z1444 92),(R u63 Z2401 63),Z3456⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2667,Z3776⟩⟩,⟨⟨⟨Z113,Z3944,Z113,Z113⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,(R u57 Z1242 57),Z2196,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R Z591 u28 28),Z4104,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1513,(R u110 Z2476 110),Z3525⟩,⟨Z824,Z1754,Z2690,Z3824⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z473,Z4043,Z473,Z473⟩,(R u92 Z1328 92),(R Z2244 u42 42),(R u64 Z3284 64)⟩,⟨⟨Z683,Z4133,Z683,Z683⟩,Z1544,Z2594,Z3635⟩,⟨Z899,Z1799,Z2765,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,Z1851,Z2829⟩,⟨⟨Z262,Z3991,Z262,Z262⟩,(R u85 Z1168 85),Z2048,(R u121 Z3029 121)⟩,⟨⟨Z520,Z4067,Z520,Z520⟩,(R u92 Z1429 92),(R u110 Z2379 110),Z3395⟩,⟨⟨Z779,Z4156,Z779,Z779⟩,(R u64 Z1610 64),Z2653,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),(R u101 Z1896 101),Z2908⟩,⟨⟨Z335,Z4010,Z335,Z335⟩,Z1216,(R u121 Z2102 121),(R Z3183 u46 46)⟩,⟨⟨Z557,Z4087,Z557,Z557⟩,(R u21 Z1452 21),Z2413,Z3488⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),Z2678,Z3783⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3948,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u110 (R u101 Z1940 101) 110),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R Z2220 u108 108),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u92 Z605 92),Z4109,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1520,(R u121 Z2516 121),Z3563⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2695,Z3841⟩⟩,⟨⟨⟨Z160,Z3971,Z160,Z160⟩,(R u85 Z1111 85),(R u101 Z1999 101),(R u57 Z2951 57)⟩,⟨⟨Z491,Z4048,Z491,Z491⟩,(R Z1362 u28 28),(R u110 (R u101 Z2311 101) 110),Z3319⟩,⟨⟨(R u110 Z706 110),Z4137,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1554,Z2618,Z3644⟩,⟨Z904,Z1809,Z2776,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3918,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,Z1867,(R Z2858 u127 127)⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,Z1182,Z2053,Z3052⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,(R u92 Z1433 92),Z2387,Z3434⟩,⟨⟨Z783,Z4162,Z783,Z783⟩,(R u92 Z1637 92),Z2657,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3935,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1027,Z1905,(R u57 Z2914 57)⟩,⟨⟨Z346,Z4014,Z346,Z346⟩,Z1223,Z2170,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z563,Z4092,Z563,Z563⟩,(R u85 Z1487 85),Z2426,Z3509⟩,⟨Z812,Z1724,Z2682,Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z4034,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),Z2229,(R u64 Z3275 64)⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,Z1533,Z2563,Z3570⟩,⟨(R u85 (R u65 Z868 65) 85),Z1775,(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨Z177,Z3976,Z177,Z177⟩,(R u21 Z1130 21),Z2022,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u106 Z500 106),Z4053,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1366 u28 28),(R u110 Z2358 110),Z3325⟩,⟨⟨Z745,Z4142,Z745,Z745⟩,(R u63 Z1566 63),Z2641,Z3654⟩,⟨Z924,Z1815,Z2792,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1839,Z2803⟩,⟨⟨Z187,Z3982,Z187,Z187⟩,(R u21 Z1143 21),Z2030,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R u92 Z1375 92),(R u110 (R u106 Z2367 106) 110),Z3339⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1580,Z2646,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,Z983,(R u37 (R Z1888 u5 5) 37),(R u64 Z2874 64)⟩,⟨⟨Z308,Z4002,Z308,Z308⟩,Z1194,Z2059,(R u57 Z3124 57)⟩,⟨⟨Z545,Z4077,Z545,Z545⟩,(R u92 Z1439 92),(R u63 Z2394 63),Z3446⟩,⟨Z790,(R Z1656 u128 128),Z2663,Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R Z1931 u46 46),(R u57 Z2921 57)⟩,⟨⟨Z378,Z4021,Z378,Z378⟩,Z1230,Z2193,(R u63 Z3237 63)⟩,⟨⟨(R Z588 u28 28),Z4098,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1507,(R u64 Z2443 64),Z3519⟩,⟨Z821,Z1750,Z2687,Z3817⟩⟩,⟨⟨⟨Z150,Z3959,Z150,Z150⟩,Z1102,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z465,Z4040,Z465,Z465⟩,(R Z1311 u28 28),Z2241,(R u64 Z3280 64)⟩,⟨⟨(R Z669 u69 69),Z4129,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1540,(R Z2591 u122 122),Z3578⟩,⟨Z896,Z1796,(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,Z1844,Z2813⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,(R u85 Z1156 85),Z2045,(R u57 Z3015 57)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,(R u92 Z1425 92),(R u110 (R u106 Z2372 106) 110),Z3372⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,Z1587,Z2650,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3927,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u101 Z1892 101),Z2904⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,Z1201,(R u121 (R u106 Z2093 106) 121),(R Z3155 u127 127)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,(R u92 Z1445 92),(R u63 Z2402 63),Z3460⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2674,Z3778⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4026,Z404,Z404⟩,(R u57 Z1245 57),(R Z2217 u108 108),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u92 Z594 92),Z4105,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1517,(R (R Z2486 u108 108) u128 128),Z3528⟩,⟨Z825,(R u106 Z1755 106),Z2691,Z3830⟩⟩,⟨⟨⟨Z156,Z3966,Z156,Z156⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R u57 Z2947 57)⟩,⟨⟨Z476,Z4045,Z476,Z476⟩,(R Z1339 u122 122),(R u37 Z2296 37),(R u64 Z3290 64)⟩,⟨⟨Z692,Z4134,Z692,Z692⟩,Z1546,Z2604,Z3639⟩,⟨Z901,Z1800,Z2770,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,Z1854,Z2838⟩,⟨⟨(R Z270 u5 5),Z3992,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),Z2049,(R u121 Z3039 121)⟩,⟨⟨Z521,Z4069,Z521,Z521⟩,(R u92 Z1430 92),Z2382,Z3417⟩,⟨⟨Z780,Z4157,Z780,Z780⟩,(R u64 Z1615 64),Z2654,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R u101 Z1898 101),(R Z2909 u128 128)⟩,⟨⟨Z336,Z4011,Z336,Z336⟩,Z1217,(R u121 Z2106 121),(R u110 Z3192 110)⟩,⟨⟨Z558,Z4088,Z558,Z558⟩,(R u21 Z1461 21),Z2415,Z3500⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),Z2679,Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u101 Z1941 101),(R u57 Z2929 57)⟩,⟨⟨(R u1 Z411 1),Z4030,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R Z2221 u108 108),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z613 u108 108),Z4110,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1527,Z2537,Z3564⟩,⟨(R u21 (R u1 Z847 1) 21),Z1770,Z2696,Z3854⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,(R u85 Z1112 85),Z2009,(R u57 Z2953 57)⟩,⟨⟨(R u106 Z492 106),Z4050,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1363 u28 28),(R u101 Z2313 101),Z3321⟩,⟨⟨(R u110 Z715 110),Z4138,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1559,Z2619,Z3651⟩,⟨Z906,Z1811,Z2777,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3919,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,(R Z1868 u108 108),Z2859⟩,⟨⟨Z288,Z3998,Z288,Z288⟩,Z1187,Z2054,(R Z3076 u28 28)⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,(R u92 Z1435 92),(R u63 Z2388 63),Z3436⟩,⟨⟨Z784,Z4163,Z784,Z784⟩,(R u92 Z1643 92),Z2659,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3936,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1029 92),(R u37 Z1906 37),(R u57 Z2916 57)⟩,⟨⟨(R Z348 u69 69),Z4017,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1224,Z2179,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z565,Z4093,Z565,Z565⟩,Z1496,(R Z2429 u127 127),Z3510⟩,⟨Z813,Z1728,Z2683,Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1288,Z2230,(R u64 Z3276 64)⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1536,Z2565,Z3572⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R u37 (R u21 Z2716 21) 37),Z3863⟩⟩,⟨⟨⟨Z180,Z3977,Z180,Z180⟩,(R u21 Z1131 21),Z2024,(R u57 Z3001 57)⟩,⟨⟨(R u106 Z501 106),Z4055,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1367,(R u110 Z2359 110),Z3327⟩,⟨⟨Z747,Z4143,Z747,Z747⟩,Z1570,Z2642,Z3656⟩,⟨Z927,Z1817,Z2793,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1841,Z2804⟩,⟨⟨Z188,Z3983,Z188,Z188⟩,(R u21 Z1144 21),Z2035,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z513,Z4060,Z513,Z513⟩,Z1393,(R u110 (R u106 Z2368 106) 110),Z3341⟩,⟨⟨Z773,Z4149,Z773,Z773⟩,Z1582,Z2647,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u101 Z1889 101),Z2888⟩,⟨⟨Z309,Z4003,Z309,Z309⟩,Z1195,(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨Z547,Z4079,Z547,Z547⟩,(R u92 Z1440 92),(R u63 Z2398 63),Z3452⟩,⟨Z792,Z1659,Z2665,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨⟨Z401,Z4022,Z401,Z401⟩,Z1235,Z2194,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z589 u28 28),Z4099,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1510,(R Z2457 u46 46),Z3521⟩,⟨Z822,(R u106 Z1752 106),Z2688,Z3820⟩⟩,⟨⟨⟨Z152,Z3963,Z152,Z152⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z470,Z4041,Z470,Z470⟩,(R Z1312 u28 28),Z2242,(R u64 Z3281 64)⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,Z1541,(R Z2592 u122 122),Z3579⟩,⟨Z897,Z1797,Z2753,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,Z1847,(R u63 Z2823 63)⟩,⟨⟨Z258,Z3987,Z258,Z258⟩,(R u85 Z1159 85),Z2046,(R u121 Z3027 121)⟩,⟨⟨Z518,Z4065,Z518,Z518⟩,(R u92 Z1426 92),(R u110 (R u106 Z2373 106) 110),Z3384⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,Z1596,Z2651,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3928,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),(R u101 Z1894 101),(R Z2906 u128 128)⟩,⟨⟨Z333,Z4008,Z333,Z333⟩,Z1206,(R u121 (R u106 Z2096 106) 121),Z3158⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,(R u92 Z1446 92),Z2409,Z3463⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),Z2675,Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4027,Z405,Z405⟩,(R u57 Z1248 57),(R Z2218 u108 108),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u92 Z597 92),Z4106,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1518,Z2488,Z3540⟩,⟨Z826,(R u106 Z1758 106),Z2692,Z3833⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u57 Z2948 57)⟩,⟨⟨(R Z484 u42 42),Z4046,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1341,(R Z2299 u46 46),Z3317⟩,⟨⟨(R Z694 u46 46),Z4135,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1547,Z2615,Z3641⟩,⟨Z902,Z1801,Z2771,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,(R Z1865 u108 108),Z2839⟩,⟨⟨Z284,Z3993,Z284,Z284⟩,(R u85 Z1171 85),Z2051,(R u121 Z3040 121)⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,(R u92 Z1431 92),Z2383,Z3432⟩,⟨⟨Z781,Z4158,Z781,Z781⟩,(R Z1627 u28 28),Z2655,Z3725⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3933,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1015 u28 28),(R u101 Z1901 101),(R Z2910 u128 128)⟩,⟨⟨Z343,Z4012,Z343,Z343⟩,Z1218,(R u110 (R u106 Z2161 106) 110),(R u110 Z3194 110)⟩,⟨⟨Z559,Z4089,Z559,Z559⟩,(R u21 Z1462 21),Z2417,Z3505⟩,⟨Z810,(R u101 (R u65 Z1704 65) 101),Z2680,Z3786⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z415 1),Z4031,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),Z2222,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,Z1529,Z2541,Z3568⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2697,Z3858⟩⟩,⟨⟨⟨Z164,Z3973,Z164,Z164⟩,Z1128,Z2011,(R u57 Z2955 57)⟩,⟨⟨(R u106 Z495 106),Z4051,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1364 u28 28),(R u101 Z2317 101),Z3322⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,(R u63 Z1560 63),Z2620,Z3652⟩,⟨Z908,Z1813,Z2790,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R Z1869 u108 108),(R u64 Z2861 64)⟩,⟨⟨(R Z298 u69 69),Z3999,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1188,Z2055,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z539,Z4074,Z539,Z539⟩,(R u92 Z1436 92),Z2389,Z3437⟩,⟨⟨Z787,Z4165,Z787,Z787⟩,(R u92 Z1644 92),Z2660,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3937,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1032 92),(R u37 Z1911 37),(R u57 Z2917 57)⟩,⟨⟨Z369,Z4018,Z369,Z369⟩,Z1226,Z2181,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z566,Z4095,Z566,Z566⟩,Z1500,(R Z2432 u127 127),Z3512⟩,⟨Z816,(R Z1734 u42 42),Z2684,Z3792⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,Z1305,Z2231,(R u64 Z3277 64)⟩,⟨⟨(R Z644 u5 5),Z4126,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1537,Z2566,Z3574⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,(R u101 (R u85 Z2736 85) 101),Z3864⟩⟩,⟨⟨⟨Z182,Z3978,Z182,Z182⟩,(R u21 Z1133 21),Z2026,(R u57 Z3002 57)⟩,⟨⟨(R u106 Z504 106),Z4056,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1370 92),(R u110 (R u106 Z2361 106) 110),Z3328⟩,⟨⟨Z749,Z4144,Z749,Z749⟩,(R u63 Z1571 63),Z2643,Z3658⟩,⟨Z928,Z1818,Z2794,Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
