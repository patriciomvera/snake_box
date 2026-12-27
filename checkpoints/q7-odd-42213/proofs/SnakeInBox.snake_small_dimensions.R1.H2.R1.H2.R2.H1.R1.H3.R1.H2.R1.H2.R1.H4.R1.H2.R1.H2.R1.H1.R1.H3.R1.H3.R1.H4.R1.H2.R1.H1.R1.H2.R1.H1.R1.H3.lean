import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115288719513) (lf 66528037642341) (lf 3391869)) (node (lf 99516071190675) (lf 12953559217) (lf 1085498367650955440) (lf 12885426211)) (node (lf 1351717) (lf 16040730831) (lf 139105000063164) (lf 15302418532)) (node (lf 3288719399) (lf 16980353181) (lf 3506485) (lf 3288719399))) (node (node (lf 11074084997) (lf 8254873627) (lf 136905372803301) (lf 138548129792016)) (node (lf 6715326495144419672198) (lf 125907840344261) (lf 2023603) (lf 13087604776)) (node (lf 30239724216359) (lf 132506252353741) (lf 8389599345) (lf 136352864600136)) (node (lf 106114751783081) (lf 140202699612375) (lf 3424585) (lf 106114751783081))) (node (node (lf 1122313) (lf 139100906021045) (lf 1941613) (lf 1245291)) (node (lf 33537319477269) (lf 40136939708425) (lf 8121147479) (lf 15772057652)) (node (lf 10920940892388331929608) (lf 1761367) (lf 3326211) (lf 138553498501216)) (node (lf 12148170899) (lf 107598678076773038304280644) (lf 3490145) (lf 12148170899))) (node (node (lf 9961593105863934074886) (lf 12953510047) (lf 132507192058063) (lf 92369580261406)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 2039929) (lf 13087801408)) (node (lf 1925295) (lf 2040033) (lf 3375401) (lf 16912449643)) (node (lf 846776247694688404) (lf 108203214755541699262988326) (lf 3285391) (lf 846776247694688404)))) (node (node (node (lf 1204359) (lf 106115288703145) (lf 57731139051561) (lf 3441023)) (node (lf 99516071190661) (lf 106115557171377) (lf 958515) (lf 14362001443)) (node (lf 55528894341157) (lf 16040714383) (lf 14093884496544902529118) (lf 16107724912)) (node (lf 11879702695) (lf 53332690034775) (lf 3473719) (lf 11879702695))) (node (node (lf 11074183301) (lf 1532083) (lf 136905372803241) (lf 1245219)) (node (lf 10805780617) (lf 1630279) (lf 1859795) (lf 125355600674856)) (node (lf 56628540137479) (lf 6107619411) (lf 8389533761) (lf 126458199326806)) (node (lf 132503030833321) (lf 140202699514015) (lf 3293515) (lf 132503030833321))) (node (node (lf 92918464454791) (lf 139101174472885) (lf 139104396091597) (lf 16912679036)) (node (lf 103914386137229) (lf 12101532530700077006856) (lf 7986798679) (lf 139650057355316)) (node (lf 101716705222821) (lf 12617996332616565440534) (lf 3482023) (lf 15772450916)) (node (lf 11363464594523139899412) (lf 107598678076773038304034852) (lf 3391845) (lf 11363464594523139899412))) (node (node (lf 7674638247921714299016) (lf 17114341535) (lf 132507191861423) (lf 13087522846)) (node (lf 106113677893785) (lf 15906513101) (lf 8255135803) (lf 125357211287616)) (node (lf 7315267629) (lf 2039961) (lf 3522857) (lf 136355548954736)) (node (lf 1396180759362289702) (lf 9076870068535266394278) (lf 3539315) (lf 1396180759362289702)))) (node (node (node (lf 1089541) (lf 136901614280873) (lf 132506789404901) (lf 85771570872336)) (node (lf 6641530511650192507012) (lf 1614019) (lf 1007699) (lf 1925155)) (node (lf 125906229469349) (lf 53331750395921) (lf 8523849841) (lf 16913031292)) (node (lf 1433743) (lf 69825498701855) (lf 3375425) (lf 1433743))) (node (node (lf 4764803079) (lf 35738221977645) (lf 9150634525732254580904) (lf 12886147136)) (node (lf 17044376608787) (lf 56630687883271) (lf 8389599349) (lf 136350717116456)) (node (lf 127005875314855) (lf 1728659) (lf 8120967233) (lf 138552827412566)) (node (lf 132504104607889) (lf 1843297) (lf 3473751) (lf 132504104607889))) (node (node (lf 110512261243017) (lf 139100905971885) (lf 139104127590573) (lf 100066027552796)) (node (lf 10551960966121102950414) (lf 1679555) (lf 16712130791) (lf 123157516910646)) (node (lf 8560081976655523119240) (lf 9076798001593970114710) (lf 3293455) (lf 139653278580836)) (node (lf 11363716799950764670996) (lf 1062977070778040516) (lf 3359079) (lf 11363716799950764670996))) (node (node (lf 1543675923) (lf 17114259615) (lf 7584211053) (lf 126454441230366)) (node (lf 123708011454609) (lf 13758931085) (lf 16980598971) (lf 131954281152576)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3260715) (lf 139654620758136)) (node (lf 11437512780695877238806) (lf 9076870067985174806694) (lf 3424633) (lf 11437512780695877238806)))) (node (node (node (lf 4630683653) (lf 136902151184537) (lf 132506789404873) (lf 105562780467216)) (node (lf 47830836371463) (lf 1613893) (lf 111830139851395718072385586) (lf 17046683683)) (node (lf 810742502202318980) (lf 62128917192721) (lf 8523817025) (lf 125357748158536)) (node (lf 35737416605737) (lf 140202833862875) (lf 3227973) (lf 35737416605737))) (node (node (lf 11208302727) (lf 68723570810909) (lf 1941739) (lf 14362542166)) (node (lf 981886983952629915) (lf 7896134315035445444742) (lf 8389566517) (lf 13087703092)) (node (lf 1384489) (lf 1810581) (lf 3195139) (lf 15033262176)) (node (lf 3959873587) (lf 6913040483) (lf 3375457) (lf 3959873587))) (node (node (lf 918828892453707908) (lf 12953542839) (lf 69826438291535) (lf 126454307012636)) (node (lf 35736342749213) (lf 1794255) (lf 17114783927) (lf 136351656640566)) (node (lf 10994736881380318609442) (lf 1761433) (lf 3490077) (lf 139653412798566)) (node (lf 103915996881045) (lf 1062977070777794724) (lf 3539303) (lf 103915996881045))) (node (node (lf 1220629) (lf 1581121) (lf 132507057856689) (lf 139648580960286)) (node (lf 303139) (lf 7449731143) (lf 114852565098911132447113276) (lf 13423370312)) (node (lf 15906349229) (lf 16980353243) (lf 3244337) (lf 15906349229)) (node (lf 101717107974313) (lf 57731273498665) (lf 3539321) (lf 101717107974313))))) (node (node (node (node (lf 1106053) (lf 136902151184567) (lf 62129454227497) (lf 3416479)) (node (lf 10537312403) (lf 12953559201) (lf 1085497268139327664) (lf 548899)) (node (lf 29140078370853) (lf 14966972615) (lf 139104999932092) (lf 876611)) (node (lf 3288719375) (lf 139103053652125) (lf 3522869) (lf 3288719375))) (node (node (lf 13221568645) (lf 1548475) (lf 132506789388489) (lf 139647641436176)) (node (lf 7896026205551422750854) (lf 15369609413) (lf 2056419) (lf 109962437656616)) (node (lf 30239321546759) (lf 132506252353737) (lf 8389599329) (lf 138551887888456)) (node (lf 132503030849705) (lf 140202699612319) (lf 3457353) (lf 132503030849705))) (node (node (lf 40133315338247) (lf 139100906021021) (lf 110016824881924623630434348) (lf 1925272)) (node (lf 85837127663781805736280084) (lf 12101532530700077023300) (lf 8121147447) (lf 131953475846196)) (node (lf 10920940892388331913224) (lf 52232641470487) (lf 3350935) (lf 139653010145376)) (node (lf 12550856883) (lf 107598678076773038304280612) (lf 3514795) (lf 12550856883))) (node (node (lf 113809185431687) (lf 17114341559) (lf 132507192058031) (lf 98966650126366)) (node (lf 53330676293661) (lf 1679437) (lf 1693419988264583272) (lf 109964048269376)) (node (lf 128655344124076) (lf 1843353) (lf 3408169) (lf 16913358972)) (node (lf 846777897163456660) (lf 128108608413863) (lf 3342703) (lf 846777897163456660)))) (node (node (node (lf 1597575) (lf 106115288703129) (lf 66528037642313) (lf 3506559)) (node (lf 12147957909) (lf 106115557105825) (lf 974931) (lf 15033172003)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 17114718431) (lf 16643981379)) (node (lf 1450159) (lf 53332690001999) (lf 3506487) (lf 1450159))) (node (node (lf 13221798021) (lf 1532059) (lf 132506789159081) (lf 11275534376)) (node (lf 12416458905) (lf 56630687899719) (lf 1859763) (lf 126455112319016)) (node (lf 88858040197222780681601030) (lf 5839151123) (lf 8389402689) (lf 15772336214)) (node (lf 106114751766673) (lf 8265145767599913156766) (lf 3342667) (lf 106114751766673))) (node (node (lf 92919001325703) (lf 106115557073053) (lf 139104396091565) (lf 17046896766)) (node (lf 8117414157133615890572) (lf 14027399365) (lf 7986798647) (lf 105565330604086)) (node (lf 128105521160357) (lf 12618104422856248672278) (lf 3514795) (lf 131956697071716)) (node (lf 11363716799950764785700) (lf 130307766132901) (lf 3457381) (lf 11363716799950764785700))) (node (node (lf 7674638256168252850316) (lf 17114292407) (lf 140203773452495) (lf 117658348077086)) (node (lf 123708011454621) (lf 14027432077) (lf 114248139091603012690067514) (lf 126456722931776)) (node (lf 11879686309) (lf 16711753881) (lf 3162411) (lf 138554572243056)) (node (lf 1396180759362289686) (lf 8781695141208057757862) (lf 3252619) (lf 1396180759362289686)))) (node (node (node (lf 1409359877) (lf 136901614280857) (lf 136904835916005) (lf 86871082516496)) (node (lf 1237015) (lf 1630403) (lf 811091) (lf 16107044899)) (node (lf 99517413499013) (lf 62128917192777) (lf 8523849825) (lf 17046683715)) (node (lf 1958063) (lf 52232909938719) (lf 3408193) (lf 1958063))) (node (node (lf 4764852231) (lf 35738221977629) (lf 893035) (lf 1245251)) (node (lf 32437673631771) (lf 127007486189767) (lf 8121131109) (lf 138549740404776)) (node (lf 127004935774343) (lf 14698602707) (lf 7584096321) (lf 139652339056726)) (node (lf 1466419) (lf 12986944728738600452128) (lf 3490135) (lf 1466419))) (node (node (lf 24740957888517) (lf 139100905971869) (lf 8855504637150434525356) (lf 105563585773596)) (node (lf 8191075032088930599054) (lf 1794253) (lf 16712130743) (lf 126456051843126)) (node (lf 8560118005452542083208) (lf 1843415) (lf 3326223) (lf 15772467302)) (node (lf 101716973740181) (lf 1062977070778040484) (lf 3424615) (lf 101716973740181))) (node (node (lf 82814444134824463330082835) (lf 17114194079) (lf 7584194609) (lf 131951999451166)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 17114816731) (lf 136352327729216)) (node (lf 11611185293) (lf 1810525) (lf 3309867) (lf 139654889193596)) (node (lf 12416639143) (lf 1908841) (lf 3449251) (lf 12416639143)))) (node (node (node (lf 78582687194285503361908741) (lf 136901614182553) (lf 132506789404841) (lf 123154966773776)) (node (lf 47832447049751) (lf 55530505183301) (lf 2056439) (lf 98967321215016)) (node (lf 1026915284316102788) (lf 132505178595529) (lf 8523751521) (lf 126457259802696)) (node (lf 35737416572945) (lf 140202833862871) (lf 3293509) (lf 35737416572945))) (node (node (lf 13355786375) (lf 106115557187765) (lf 1958123) (lf 15033630816)) (node (lf 981886983818403986) (lf 8486466154191170060422) (lf 7852564533) (lf 117659824472116)) (node (lf 10920940892388331929636) (lf 1613973) (lf 3227907) (lf 15772418144)) (node (lf 3691405331) (lf 15504023779) (lf 3408225) (lf 3691405331))) (node (node (lf 17043571204103) (lf 12953542815) (lf 110620845065368920025317422) (lf 136349911810076)) (node (lf 53328528793629) (lf 1925327) (lf 16577781975) (lf 138550679928886)) (node (lf 1433773) (lf 16711950551) (lf 3490079) (lf 16108052592)) (node (lf 846777897163571364) (lf 1892455) (lf 3244397) (lf 846777897163571364))) (node (node (lf 29139004465171) (lf 4362575921) (lf 1085498367919587536) (lf 11274616867)) (node (lf 319523) (lf 5302181903) (lf 139105067180221) (lf 14362894422)) (node (lf 15906218125) (lf 16980386013) (lf 3375413) (lf 15906218125)) (node (lf 101717107974297) (lf 66527500755017) (lf 3187075) (lf 101717107974297))))) (node (node (node (node (lf 1204357) (lf 136901614297257) (lf 66527500738633) (lf 3359103)) (node (lf 12147925139) (lf 12953526433) (lf 974965) (lf 1597475)) (node (lf 55528894308389) (lf 16040714439) (lf 139104060407996) (lf 1925187)) (node (lf 7449485359) (lf 9298167940976811278492) (lf 3359031) (lf 7449485359))) (node (node (lf 11074117765) (lf 12685107379) (lf 132506789388457) (lf 10470227996)) (node (lf 88520954929289) (lf 15369543813) (lf 2056403) (lf 117659019165736)) (node (lf 56628540153895) (lf 8265082710607389065360) (lf 8389599297) (lf 139651399532616)) (node (lf 132504104607919) (lf 140202699579599) (lf 3490121) (lf 132504104607919))) (node (node (lf 40133315338245) (lf 106115557138605) (lf 139104396091621) (lf 16107372656)) (node (lf 85837127663781805736230924) (lf 12101532526851584983048) (lf 8523800679) (lf 136351522422836)) (node (lf 97318121824421) (lf 52232641372183) (lf 3375365) (lf 126459138850916)) (node (lf 837769598330101906) (lf 107598382910851810972958756) (lf 3539297) (lf 837769598330101906))) (node (node (lf 113810124955783) (lf 12953444511) (lf 140203907735759) (lf 100066161770526)) (node (lf 106113677910169) (lf 7315497029) (lf 136905708339384) (lf 117660629778496)) (node (lf 1417261) (lf 2040009) (lf 3424553) (lf 17046683755)) (node (lf 1499191) (lf 131407143297191) (lf 3482023) (lf 1499191)))) (node (node (node (lf 1597587) (lf 136902151184565) (lf 66528037642281) (lf 3539327)) (node (lf 12147990677) (lf 869298094524989600) (lf 974899) (lf 15301640227)) (node (lf 125905692598437) (lf 1712209) (lf 1148555360443678942) (lf 16644595832)) (node (lf 1433767) (lf 69825498701911) (lf 3522871) (lf 1433767))) (node (node (lf 7231862348606289805445) (lf 1548349) (lf 9150666052579048063176) (lf 12080840756)) (node (lf 12416393353) (lf 47833655336967) (lf 1728691) (lf 15771959336)) (node (lf 96218610196615) (lf 6107586579) (lf 8121098337) (lf 131955757547606)) (node (lf 132504104607917) (lf 9371954918371161194654) (lf 3359063) (lf 132504104607917))) (node (node (lf 92919001325701) (lf 139101174472877) (lf 132507057627309) (lf 86871887822876)) (node (lf 1302559) (lf 12175328519692063703106) (lf 7986667575) (lf 13087719478)) (node (lf 6789194545579406164104) (lf 12618104419007622332438) (lf 3547567) (lf 136354743648356)) (node (lf 11363716799950764785684) (lf 128108474179749) (lf 3506533) (lf 11363716799950764785684))) (node (node (lf 7674638256168252850312) (lf 17114292383) (lf 140203773452463) (lf 123155906297886)) (node (lf 106113677861009) (lf 14832738501) (lf 17114833147) (lf 12885778496)) (node (lf 12685025453) (lf 1117015867253129368) (lf 3195179) (lf 139654083887216)) (node (lf 11437512780695877238806) (lf 9076843046387410583718) (lf 3375481) (lf 11437512780695877238806)))) (node (node (node (lf 4630585349) (lf 106115288604825) (lf 128108608659625) (lf 9663963152)) (node (lf 47830836371475) (lf 1728707) (lf 811059) (lf 16643981347)) (node (lf 125906229502117) (lf 53331750363153) (lf 8523817073) (lf 17047249022)) (node (lf 1450033) (lf 52232641437727) (lf 3522881) (lf 1450033))) (node (node (lf 2617434119) (lf 35738221912093) (lf 909419) (lf 1597592)) (node (lf 50029859676187) (lf 127007486173319) (lf 8121131061) (lf 139649252048936)) (node (lf 819750800968704134) (lf 1810643) (lf 3162371) (lf 125359358771296)) (node (lf 3691421747) (lf 1013431976714698912) (lf 3539287) (lf 3691421747))) (node (node (lf 918820095555379332) (lf 139100905906333) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 1318945) (lf 1925325) (lf 17114783975) (lf 15772074038)) (node (lf 8560118009301034123400) (lf 1761481) (lf 3490067) (lf 136354877866086)) (node (lf 103915996995749) (lf 1044961022799544484) (lf 3457383) (lf 103915996995749))) (node (node (lf 12013707411) (lf 864793395251757214) (lf 132507192107241) (lf 136350046027806)) (node (lf 8264866511433774596240) (lf 15906480269) (lf 17114816699) (lf 138551351017536)) (node (lf 15906218149) (lf 53332555702301) (lf 3326251) (lf 15906218149)) (node (lf 9076626847213796245654) (lf 66527500755045) (lf 3473785) (lf 9076626847213796245654)))) (node (node (node (lf 9463472261) (lf 7084382990303170461848) (lf 136904835915977) (lf 126453501706256)) (node (lf 47832446984199) (lf 55530236715013) (lf 2023651) (lf 100066832859176)) (node (lf 1026919682631049348) (lf 132506252353743) (lf 8523751489) (lf 15772221512)) (node (lf 62126769446953) (lf 140202833862863) (lf 3342661) (lf 62126769446953))) (node (node (lf 13356032135) (lf 106115557187741) (lf 1925347) (lf 15302066276)) (node (lf 1286173) (lf 1646665) (lf 2023543) (lf 123157382692916)) (node (lf 89464347790445215167578120) (lf 14832672917) (lf 3252619) (lf 131956428636256)) (node (lf 12282405043) (lf 1053968771944571074) (lf 3440993) (lf 12282405043))) (node (node (lf 25840603766799) (lf 17114341563) (lf 110621361578709332567638062) (lf 138548935098396)) (node (lf 53328528793617) (lf 1794243) (lf 16577781943) (lf 139650191573046)) (node (lf 1532077) (lf 15101255833) (lf 3522847) (lf 16643981419)) (node (lf 846777897163571348) (lf 108203214782563847118798918) (lf 3211631) (lf 846777897163571348))) (node (node (lf 29139004465157) (lf 1441187618913386528) (lf 1085498367919587504) (lf 12080021539)) (node (lf 417827) (lf 14027448519) (lf 139104127525053) (lf 15033172035)) (node (lf 8707709976289488437388) (lf 139103322218653) (lf 3391797) (lf 8707709976289488437388)) (node (lf 136901614297269) (lf 66527500754985) (lf 3219847) (lf 136901614297269))))) (node (node (node (node (lf 1597573) (lf 136901614297241) (lf 66527500738601) (lf 3383707)) (node (lf 10537345173) (lf 12953460897) (lf 958547) (lf 13422362659)) (node (lf 55528088969221) (lf 14966972559) (lf 2089087) (lf 16107044931)) (node (lf 7449468943) (lf 1826911) (lf 3408183) (lf 7449468943))) (node (node (lf 13221601413) (lf 12685107355) (lf 136905372803273) (lf 10604445726)) (node (lf 10805780631) (lf 8412634141899923931268) (lf 2056371) (lf 123156577386536)) (node (lf 56628540203047) (lf 1728595) (lf 8389533793) (lf 123159664394326)) (node (lf 106114751766697) (lf 140202699579551) (lf 3244363) (lf 106114751766697))) (node (node (lf 40134926016521) (lf 106115557138589) (lf 132507057823917) (lf 16644243576)) (node (lf 103914654638229) (lf 12101532530700077023240) (lf 8523800663) (lf 138550545711156)) (node (lf 101716705222823) (lf 12618104422856248672326) (lf 3416479) (lf 15301697636)) (node (lf 1482805) (lf 107598678058756990325784612) (lf 3375461) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 17114341551) (lf 140203907735727) (lf 105563719991326)) (node (lf 123708011454623) (lf 14832771277) (lf 2056315) (lf 123158187999296)) (node (lf 3288702989) (lf 1646745) (lf 3457321) (lf 17047576702)) (node (lf 1396146124410372118) (lf 9076870068535266394310) (lf 3359091) (lf 1396146124410372118)))) (node (node (node (lf 106662426886276) (lf 101716973658265) (lf 66527500509225) (lf 10201726992)) (node (lf 12147925125) (lf 565315) (lf 1007715) (lf 15435874339)) (node (lf 99517145063557) (lf 53331750395977) (lf 8523849849) (lf 16912449603)) (node (lf 16040452263) (lf 53332690001951) (lf 3350935) (lf 16040452263))) (node (node (lf 1105927) (lf 33539064504349) (lf 8855486620552901755048) (lf 12215058486)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 1126035161941164210) (lf 131952670539816)) (node (lf 127005338443943) (lf 1794259) (lf 8121098305) (lf 136353804124246)) (node (lf 132504104607913) (lf 9371954918370892693662) (lf 3408215) (lf 132504104607913))) (node (node (lf 92919001391241) (lf 139101174472861) (lf 139104127590605) (lf 92369446043676)) (node (lf 10551960966121102983190) (lf 1695949) (lf 17114800375) (lf 117659958689846)) (node (lf 8560118009301034123428) (lf 12618104422856248573974) (lf 3383707) (lf 138553766936676)) (node (lf 11363716796102272647188) (lf 130307497435301) (lf 3539301) (lf 11363716796102272647188))) (node (node (lf 7674638256168252833928) (lf 17114259631) (lf 1974385) (lf 125354929586206)) (node (lf 123708011454617) (lf 15906480325) (lf 16980599003) (lf 15772155968)) (node (lf 15906250925) (lf 14832853147) (lf 3244331) (lf 138555109113976)) (node (lf 1396180759362191382) (lf 9076870068535266164902) (lf 3408249) (lf 1396180759362191382)))) (node (node (node (lf 2483200005) (lf 136902151184553) (lf 136905372803303) (lf 92368640737296)) (node (lf 47832446984211) (lf 1859779) (lf 679987) (lf 16912449571)) (node (lf 125906229436549) (lf 62127843385361) (lf 8523817057) (lf 123158724870216)) (node (lf 35737416622121) (lf 69825364418591) (lf 3547567) (lf 35737416622121))) (node (node (lf 4764917767) (lf 33538661785629) (lf 1007723) (lf 13423018056)) (node (lf 837756402579759250) (lf 8486466157489772093634) (lf 8389566565) (lf 105565196386356)) (node (lf 1035927981531652230) (lf 1810629) (lf 3187075) (lf 126458870415456)) (node (lf 3557187603) (lf 1859683) (lf 3318163) (lf 3557187603))) (node (node (lf 918828892453732493) (lf 7084401006900703232156) (lf 1957999) (lf 125354795368476)) (node (lf 18144022470673) (lf 1695939) (lf 17114783959) (lf 131953610063926)) (node (lf 8560118009301034107016) (lf 2040023) (lf 3178773) (lf 138553901154406)) (node (lf 103916265447573) (lf 1062975421309026468) (lf 3506535) (lf 103916265447573))) (node (node (lf 7748434236364146507923) (lf 1144016572148727966) (lf 132507057856721) (lf 138549069316126)) (node (lf 8265006124671624773784) (lf 1695823) (lf 2072701) (lf 139650862661696)) (node (lf 12684992653) (lf 68725987057693) (lf 3178801) (lf 12684992653)) (node (lf 106115288719541) (lf 57731273498697) (lf 3506553) (lf 106115288719541)))) (node (node (node (lf 10000343173) (lf 9150449853405433495704) (lf 136904835915945) (lf 136349106503696)) (node (lf 87421443301511) (lf 11953832472922519257092) (lf 2023635) (lf 105564391079976)) (node (lf 1368103) (lf 132505178595473) (lf 8523620417) (lf 131954818023496)) (node (lf 91882494582086001678942224) (lf 123710025097375) (lf 3375433) (lf 91882494582086001678942224))) (node (node (lf 7305658333200028598407) (lf 139101174472891) (lf 2056427) (lf 15436284006)) (node (lf 33537051025429) (lf 44535120453701) (lf 8121147495) (lf 125356405981236)) (node (lf 10920940888539839889416) (lf 120960373522580) (lf 3293443) (lf 136354475212896)) (node (lf 12550840499) (lf 1876069) (lf 3473761) (lf 12550840499))) (node (node (lf 43432789811215) (lf 12953510063) (lf 140203907735783) (lf 139648446742556)) (node (lf 53330676293663) (lf 1925339) (lf 9372063017957162926262) (lf 12885450816)) (node (lf 1532079) (lf 1843401) (lf 3227943) (lf 16644923512)) (node (lf 828761849185206420) (lf 108203214782563847118798886) (lf 3244399) (lf 828761849185206420))) (node (node (lf 1243008891726479364) (lf 12953559225) (lf 1085498367919390896) (lf 12214255651)) (node (lf 811043) (lf 14966989007) (lf 139105000063196) (lf 15033983072)) (node (lf 1433647) (lf 16980353229) (lf 3473717) (lf 1433647)) (node (lf 106115288719529) (lf 57731273269289) (lf 3277179) (lf 106115288719529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a21bc43709d5 0xe2c1a344eb8556 0xe0432d42af855e 0x1dde2f985bc8eeb) (w 0x1de612e826702c5 0xd222e4c6030b91 0x7721a4c34f0916 0x181c2d6434f8416)) (q (w 0xf8424a81ec8917 0x15242a585d50b16 0x4941a485b10b66 0x152626682ab07fe) (w 0x18023bdc6070b09 0x12ac1f446018c06 0x18c034477d8942 0x1432031c2e100b2))) (q (q (w 0xd2a24fc49f094a 0x7aa3bfc48d092e 0x13fa3c0c09b036a 0x181c302478389da) (w 0x1bcc10d869e8c0b 0x1e1e24d84fe8f0b 0x1e26107820b0d3d 0x1e2e12d826502c5)) (q (w 0x1c823c6c3b907b9 0x18da3c7c36906ce 0x1e3c323879186ca 0x1e5627685028f27) (w 0x1e0a3cbc2190f09 0x1bc43748799888a 0x1e5c10a86b08f37 0x39433647858f0a)))) (q (q (q (w 0xd8c353479781de 0x1e7e12487948f3b 0x181c2dc47a18c96 0x153c2f384988f47) (w 0x83c10986b08bcf 0x1e9e13981628f4b 0xd8c3d4c3670e2d 0x17542f285b08f57)) (q (w 0x1ebe3bd857a8f5b 0x1b8a3d8c2630cf1 0x1e8c2d647b386ce 0x17062e185c08b5b) (w 0x18ac31882170c8d 0x82431847a38f0a 0x1b123c4c7890c56 0x1a6e3d2869b0436))) (q (q (w 0x1cd23d2c4ed0a01 0x1dec2c847b587ea 0x1ee625081dc8f6f 0xa323ddc1a702c5) (w 0x16140f447bd835e 0x1efe0da81ce8b0b 0x7260e884890391 0x14120e8c08b0d89)) (q (w 0x152c2ac4489888a 0x15cc2db85a88a97 0x7722acc159059a 0x140a2d4c0850382) (w 0x150c2ba47c18492 0x42c3bc457582b2 0x1f1624a83c68f87 0x1dc23e3c2530a05))))) (q (q (q (q (w 0x5ac0b147c9898e 0x1f36301857c8f97 0x1412386c70d001d 0x58a1c1c3830892) (w 0x133c272426b84d6 0x1f460d781568f9f 0x17c23e9c4410a09 0x181c2e845f18be6)) (q (w 0x15ce2b981588fab 0x1f5e22581a90905 0x15f40f585470b0d 0x130c25a87bf036a) (w 0x19a6334800e8a8f 0x5523ecc17508f9 0xa323edc42b035e 0x158a3eec0e9049e))) (q (q (w 0x72c09d857d0c06 0x15f6082819d0806 0x14322d0c5f30b41 0x192c324860389da) (w 0x1f7e268851f0a56 0x80c3f0c18d0269 0x1f7c3d186310272 0x11c30747df89c2)) (q (w 0x15bc2f5853a8fc7 0x9440b147e58002 0x6d40e547e78482 0xc0c3ef84e48fd3) (w 0xa4c1b283570572 0xf941f1803d09a2 0x1fae0da81e88fbf 0x1fb6121825502c5)))) (q (q (q (w 0x1da2a0c5430a81 0x170c2d940778382 0x4ea2d9c58b0a87 0x100e20187ef820a) (w 0xb823f8c4ef095d 0x120423e82fd089a 0x5bc23d47f38526 0x16cc1a447f58902)) (q (w 0x1e0626687808fef 0x11523fcc229095d 0xae23fac47b0fea 0x51c09a47fb86ca) (w 0x13d40b147fd8312 0x16ce2d981ec89eb 0x11f22d2c5c30b49 0x14ec00047ff8882))) (q (q (w 0x153c2c2453b8a7a 0x120417484548a7b 0xc34240445588fa 0x16160de81da8a9f) (w 0x15a22b2c7770ac9 0x15342c645698a9a 0x1dde09781628b1b 0x5622a6c54d0b05)) (q (w 0x15bc0ac45838fca 0x169e2d382cc8adf 0x100a3f2c23b02c5 0xa40ee419d833a) (w 0x200e0b881dc9003 0x16122d1c5e50b45 0x11441e9480583fa 0x14dc29a8000900f)))))) (q (q (q (q (q (w 0x14de2f285668a6b 0x13d22b3c5b30699 0x13340f744f5887e 0x7bc24681e68b67) (w 0xd5c14987fa83cf 0x12360fe84e483df 0x1fee0828409027d 0x159a303c6070ac1)) (q (w 0x9143f24567899a 0x1f7e1b487de8fcb 0x1f82404c30303dd 0x14a437347e1807a) (w 0xd8439e480b86c2 0x202c1b08740901b 0x13b427a87f3101a 0x73227ac43f09e6))) (q (q (w 0x202428647f38f5e 0x4bc01e87fd09ea 0xf943ef87e1042e 0x13940f984d107c6) (w 0x1d0a0f9c3e309a2 0x7ce3ef81f306c2 0xf0a1f1c5690275 0x13d60e783e5892a)) (q (w 0xba624082e908f9 0x1f861ee848f0a11 0x20261a6849307b9 0x6ae14681ab0ef1) (w 0x1404253816b03b5 0x2d42ac480b82de 0x11d40be480d8166 0x17cc304480f835a)))) (q (q (q (w 0x204e20b84e49023 0x2004402481589a2 0x5ac0f14801837a 0x1d8c3f24817851a) (w 0x92c0b148198492 0x46c0ed423d847a 0xa32125c15d037e 0x124c1f040eb81d6)) (q (w 0xa3412f823c9037 0x207e12c8162903b 0x2074410c1ad034a 0x208e04581de903b) (w 0x204628488110ba5 0x6b43c5482587ba 0x17942ea4827851a 0x174630385d08bab))) (q (q (w 0x160a303c05d1019 0x2cc058805b00ba 0x160e06b80cf01a2 0x20a608f809303e9) (w 0x7722e5c5e50b95 0x129c0ee45e58116 0x2086410828c9057 0x192a1a6c81b0699)) (q (w 0x122c2f6482d8a1e 0x143c324482f8692 0x20ce1bd85049063 0x78a416c82d0c8d) (w 0x192a41ac01f0042 0xff438d48319062 0x11142804837881e 0x20ee28087629073))))) (q (q (q (q (w 0x1f2a41ec43f0872 0x91440b47cb8316 0x78c0df87ca902f 0xf5241fc28d03ba) (w 0x12ac0ed43d58046 0x210e25581de9083 0x2422c1c103bd 0x14443b845418a82)) (q (w 0x211e02382c88a23 0xf7a135c26f04d5 0x200c0ef48498772 0x1400180a29007) (w 0x16562cb85948147 0xaac425c3b907c1 0x9bc3f3484d8992 0x21461b08646909f))) (q (q (w 0x183a2e9c5f30ba5 0x8fc0b14317862e 0x165c2ae45f3849a 0x165e26087c88abb) (w 0x1b6a3d3c26d0f4d 0xa323e4c6770136 0xf5a429c245035a 0x58a42ac4ff0946)) (q (w 0x10e4280485784da 0x9240ee883f094e 0x940b9811a907f 0xade14982b682e7) (w 0xae21dec2970779 0xa4415342b98526 0xaee14982ba854f 0x1232229c43908a5)))) (q (q (q (w 0x10cc221448d89a6 0x4ae07d812a8887 0xa7a22ec43508b9 0x10d422d428f851e) (w 0x116e25a87be853f 0x21323dfc1fd1001 0x1324275480187ee 0xabe26482ae89d7)) (q (w 0x202a2d9c09b0b65 0x13143f0480b84a2 0x18e0058062898b 0x229fc53f0001) (w 0x151400d40018a72 0x1ce2aa80728037 0x56229cc56b02b1 0x15c40ac45458ada))) (q (q (w 0xb362d582cc82b3 0x10da24cc5e90931 0x170c2ad44378bfe 0x1ce2e180728aab) (w 0x229cc5fb0a71 0x17f42a240018bfa 0x156e2f5855e8a8b 0x5622afc5eb0b31)) (q (w 0x16dc2a841598bc2 0x15ae2db859a8aa3 0x154a29fc5b70a7d 0xb5c00745538b1e) (w 0xa5614a800e85af 0x3a148c291001d 0xa4c007456d8d0a 0xa5e14b800e8527))))))) (q (q (q (q (q (q (w 0x3a168c2d1001d 0x1a8400742dd85ba 0x163e380800e8ae3 0x3a2ccc6f9001d) (w 0x1c44007459b8dc2 0x16de38a800e8b57 0x3a2e1c709001d 0x1b3400745e18df6)) (q (w 0x17ae31a800e8bd3 0x3a2fdc6ff001d 0x34170400f8d72 0x1e00382e0801b) (w 0x15f2005c00b05c1 0xc03142e18976 0x13d608284f480c7 0x15f63c087b704f9))) (q (q (w 0x72a1e4c1050791 0x1c622fec1050f8a 0x46a2ffc40f080e 0x18d60ef88030042) (w 0x12ec3e685c90bf9 0x2c006870c8bfb 0xf0a342c75f000e 0x26c0f546a18b92)) (q (w 0x4c426e83ec8d73 0xe641ce800a8d9b 0x1be60bc85028dc3 0x156237dc1111089) (w 0xf1c219816905ca 0x117c23e44338786 0x64c13a45598836 0xab429d46ff8c06)))) (q (q (q (w 0x1c061a583490656 0x1c62384c10f03bd 0x1d3a388c4010816 0x1afa38ac4b10966) (w 0x1df235fc4b3096a 0x3423dbc45f0836 0x34402f80cf0c0e 0x15f6119857c8c0f)) (q (w 0x1f160da87f30f01 0xcfa3f0c25f0be5 0x64403347f38532 0xa40ed48458316) (w 0x92e12581bf109b 0xa34405818b02c6 0x144c3b8480b907e 0xbcc0ba845290b3))) (q (q (w 0x140428181db10b7 0x202a42ec49b0942 0x5d408d480b8492 0x129c0ed81dd0052) (w 0x77242fc5050a06 0x2122125c1bf0496 0xe1c2864861824a 0x6ec0f5486388ae)) (q (w 0x1b7413486648377 0x199413087b08ccb 0x1ec61d086848ccb 0x46a432c4f10a05) (w 0xbc402c486782d6 0x21a609283e085e3 0x1a12435c2f30a05 0x1e9428182f306f2))))) (q (q (q (q (w 0x342cd42f389da 0x7b2436c0070016 0x2c2db41238246 0x1a32437c767000e) (w 0x3fe07c80ff0786 0x1e92438c5270edd 0x21d63bc88738896 0x167229cc5390aed)) (q (w 0x7722bbc28f0a82 0xf822cec1bd03ee 0x9a433b4877892a 0x3ec07c813e90f3) (w 0xde01b83e090f7 0x6060c281811091 0x138c1e185cb0be9 0x17d625984bf0772))) (q (q (w 0x21d243ec81903c5 0x9242ce487f8492 0xd601a80369103 0x120201bc53b0af1) (w 0x9242c2457988be 0x98c340488383ee 0x129c28148858d32 0x60c068488783c2)) (q (w 0x1a643cf86808307 0xedc1e148898d2e 0x212e25f884a9117 0x46a446c02b0521) (w 0x145c3a8488f8896 0x224e00b813e9123 0x1c006800b0b1d 0x225625f88488b1f)))) (q (q (q (w 0x17da44bc5170ded 0x1bbc43648998b4a 0x14c429186f490db 0x188c0d8876c9137) (w 0x227e2328602913b 0xde426b886d074a 0x94443948a186fe 0x65c0cc85729147)) (q (w 0x1c00585e0832f 0x3420ccc72b001a 0x132c430472b8aaa 0x229e1348674914b) (w 0x1a12454c1ad0ef1 0xbe41f048ab86fe 0x132c1dc83f910c2 0x117c17442f9824a))) (q (q (w 0x218645482e98832 0xfb41f3818f02c5 0x140c22584a309e2 0x115c28443ed8a0a) (w 0x22be289876e915b 0x215a458c4f10a01 0x22ce45186030326 0x7f42c287bf0235)) (q (w 0x1efe23183ee8b0b 0x58c3f3844b0a01 0x2236005888c916b 0xfa245bc007054d) (w 0x105c22f850d0946 0x143425183e69173 0x105c45c845f0fbe 0x22ee2c685d89173)))))) (q (q (q (q (q (w 0x14f42b048bd83d2 0x1d9c006886e8a7b 0x22fe08f81f490df 0x58a460c37f0015) (w 0x21a20d2c1ad034a 0x2c2e148698996 0xef2461c75b001a 0x21340ee43bd887a)) (q (w 0x14cc295876a887b 0x1bd429386f0909b 0x21ac3d248c5909a 0x11241bf878290d7) (w 0x6f4401826a918f 0x161642785849193 0x161428081751009 0x7822c2c4ed109e))) (q (q (w 0x223c0ed433d867a 0x126c2508501087a 0x223e19c81e2887b 0x67a465c2ef054d) (w 0x49c0f445398a72 0x177422e48cd8996 0xf9c0f983e8919f 0xcfa0f9c4cf0a0e)) (q (w 0x7402c48d1879e 0x1de200ec06b00da 0x111427f4059902e 0x1f863f0882080db) (w 0x217240bc8530ef1 0x200c08d443d887a 0xcfa410c1df1007 0x206c2754853865e)))) (q (q (q (w 0x217626884e49037 0x1f7e1f387df07d1 0x1392469c3bb07a5 0xeec1e848d58842) (w 0xc3423f48d78826 0x236e155834891b3 0x237612783810f29 0x134420983bb0fbd)) (q (w 0xd243d683dc91bf 0x11143c388d491c3 0x46c41a80688f0f 0xaac16348358322) (w 0x122c3ea880891c7 0x3ec07e81e89013 0x207e12f881e91cb 0x1c4a3dec2090f79))) (q (q (w 0x239e2f9851704ce 0xf9a474c5ed09c5 0x117c28648eb8566 0x226427148ed89aa) (w 0x23be12785049133 0x23c6088820903c5 0x1402479c5ef09c5 0x23d622884ed049a)) (q (w 0x2ea1f1c3e30b9d 0x8340ee40bb8456 0x23de2c687808457 0x55247cc5550b15) (w 0x1c4a47dc04b042a 0x103c27148fd8a2e 0x33c47c81ea91ff 0x24060da81cc91f3))))) (q (q (q (q (w 0x138a481c3630c65 0x11144584905880e 0x241626189049163 0xdc2483c18b08fd) (w 0x18ca1b8c39909e6 0x834272463386d2 0x23f438288749213 0x18cc38589030dfa)) (q (w 0x1bf4382870f11ce 0x1b7c319870b1206 0x1c2c48186fd0a46 0x1a0c29c47058c66) (w 0x14c438245398e06 0x18cc38589030dfa 0x1a0c29687068d07 0x18cc38589030dfa))) (q (q (w 0x1a0e234847c8c67 0x7d2381c37b0f05 0x22c44047058262 0x44404081de8e0f) (w 0x227e1ce889e8103 0x7b20fcc1f903b9 0x6fc0ed48e78efe 0x6843dd48fd8222)) (q (w 0x118c0d1847c8f77 0x552481c5050fda 0xf9a485c12f0346 0x136c15c490d89aa) (w 0xfba26dc3e907d6 0x462487c45f09aa 0xf440b889118056 0x128c48ac3d31227)))) (q (q (q (w 0x245e222848909fe 0x1c005800d0bd5 0x21403b49198c86 0x1dfc0f5491b8662) (w 0x5e41118162923b 0x230a48fc50309fe 0x712461c75b000e 0x34a03ac07503a6)) (q (w 0xd8434540bb8176 0x20043d6834881a7 0x97c0b141d38556 0x140c28284f102ea) (w 0x220412488830672 0xaa41a447ad8d22 0xd8428f868a9243 0x9bc34086991247))) (q (q (w 0x42c2c2492584be 0x24943f381db04d6 0x249e0fe81bd0d22 0x1a02494c0850ad9) (w 0x249c34c87ad1246 0x1a6428e86808f5b 0x1a4c0b1826b04b2 0x76c3d688d5022a)) (q (w 0x6f434889250fce 0x1a2a0fec1fd09a6 0x7f434b83610a56 0x1a6428980d28a3b) (w 0x1a040fe869704c6 0xda431440d38a3a 0x1476047870883fb 0x1a02384c5230d15)))))))) (q (q (q (q (q (q (q (w 0x14b434947ad8a62 0x249628c86989247 0x3fe2e4844101fd 0x1a5a492c9250d01) (w 0x145434949278a4a 0x97c13789249257 0x1a32492c0d30d2a 0x12c42598697088a)) (q (w 0x1f9c4938680925b 0x34c34a86910fca 0x7ec2f240d3924a 0x34e31480d3037a) (w 0x234a492c08b107d 0x1a343478111088a 0x249e1f9840507f6 0x13fa497c4c311c9))) (q (q (w 0x249c349493186f6 0x103c33d49278816 0x249e1af8687124e 0x1a64349892d0f05) (w 0x249c27185190a5e 0x24bc3bd85ed06f6 0x24b6069867f0986 0x138c2fc858d11c9)) (q (w 0x19fc499c4c3125f 0x24ac444493581a6 0x1a341bd8833088a 0x92427b89350966) (w 0x2226493892d0d02 0x222644483610d29 0x249e2ec858d03e1 0x21fa495c115100d)))) (q (q (q (w 0x1a2c34c87ad0d22 0x145c0fe86951112 0x7f434a88890d16 0x1a2c0fe86951246) (w 0x10a427247ad9112 0x7f429286949113 0x1852491c7ad0d2e 0x10402380af01da)) (q (w 0x15a40f6887b0126 0x130c07e80fb0b1a 0x19fc49186810416 0x22c0fe869501a6) (w 0x23f40b146158bf2 0x4bc223887b8fca 0x824088814f07a6 0x1a3433d81af0776))) (q (q (w 0x102c202840f0d26 0x7f434a869107e6 0x21ea496c9230d02 0x6bc223814f025e) (w 0x248c34082090d22 0x10541dd811107a6 0x21ee496892e882b 0x1a5a3dfc12f0f7d)) (q (w 0x7f434a87ad0a42 0x1fd249ac693125f 0x1a2c22f82e90646 0x1a4428785230d32) (w 0x7f434a87ad0d2e 0x106c4918681035e 0x21ec34342e9882a 0x34c33f84c305d2))))) (q (q (q (q (w 0x1a5c0fe86950962 0x185431442e98f5a 0x19fc261892d09c6 0x7f434a84b101a6) (w 0x18a220ac7ad0d2e 0x19ec20a868706ce 0x136a174c93505d2 0x115220ac3eb05fa)) (q (w 0x8ec47e44db88be 0xf542b646158412 0x55c01c86fb1086 0x24bc3498425029e) (w 0x82434886150f76 0xf5608889230d02 0xe41ea801f1251 0x1a4c2128157029e))) (q (q (w 0x44430a87bb125e 0x248c34086910412 0xf563bd88e8803f 0x1eb434b84b11265) (w 0xff4069c0d30cfe 0xba4347801f0cf6 0x138a00fc1fd0d2a 0xfd4069456d8986)) (q (w 0xba4347801f0d1a 0x1c2200fc1fd0d2a 0x18a41b4869506c6 0xba61b1868a81a7) (w 0x221230ac45f03e5 0x1f4a343c5310a2e 0xcdc46b46fb845a 0x72c3e688f28e13)))) (q (q (q (w 0x1a6443a86928f5b 0x14c434085170a5a 0x72c11683630d16 0x3f447285870f9a) (w 0x34c34b80f90d22 0x19f40fe8695096a 0x19fa069c629003e 0x7f434a80d30d0e)) (q (w 0x19fa069c62905d2 0x131c34c84cd04c6 0x3fc3d240f981a6 0x67411686970ac6) (w 0x1a3433d82e10a52 0x3ec1f98413083e 0x121400f867d01fa 0x204c34980f90d02))) (q (q (w 0x131c34c84c10d2a 0x34c25e84c90d1e 0x130434a84bd09ca 0x81c314401f81a6) (w 0x19fc2608695003e 0x185200fc0d3099a 0xd6434440d3882e 0x112c282401f803e)) (q (w 0x1124190848281f3 0x7e00f862881f7 0x207207ec24f0705 0x133c48440ff8402) (w 0x7f626a8812833b 0x2252103c3f51095 0x135445c42e187ea 0xe0e26887de85d3)))))) (q (q (q (q (q (w 0x242a242c4b31209 0x83c04044bd8836 0x14a620d87be8103 0xf2230ac4cd0d71) (w 0x3642be43c98976 0x17d61fa85f48afb 0x2022314c4ed10d5 0x12ec27a467b8992)) (q (w 0x19f626688e689eb 0xeba33fc41b1205 0xfba1d6c3ad05b2 0x23521d7c3eb093a) (w 0x70404043eb899e 0xfbe1fc88a48103 0x245a340c2d510c1 0x135c45946878842))) (q (q (w 0xff420387448d13 0x1a3608588828d17 0x141444384a511a1 0x23412983810a06) (w 0x1a46006888c8d1f 0x524165848108d2 0x46c22982a70296 0x7740b1802b05de)) (q (w 0x13c42778175067e 0x141421f84a5094e 0x23412987c7110e 0x1f8c31b408d8702) (w 0x52e2c687ea8293 0x4ea129c1250996 0x132c1fc81810a7a 0x1c429f4181824a)))) (q (q (q (w 0xf1c0f68019006a 0x1f342e4877b039e 0x6d425d85630ac2 0x41426583b90c66) (w 0x6600f812507f2 0x5416082e5051d 0x94c2e783c70786 0x15cc2b58019027e)) (q (w 0x4941fc83e10976 0x6d40c083b90996 0x7c1f78435020a 0x13a41968498802b) (w 0x169c2af828e8033 0x642bb403585ca 0xb940b48015006a 0x173c1e383c30582))) (q (q (w 0xbe431984bb04a6 0xc409d83ef086a 0x4941fc83e1027e 0x5600f83b90996) (w 0x66269820509c9 0x12ba018c4610705 0xbbc2824035877a 0x1dec245867c80e3)) (q (w 0x4fe1b486308277 0xda00cc4290031 0xde00f819f0a72 0x8431a804b0529) (w 0x13243aa4169895a 0xaac1ee41818982 0x224439a419f8772 0xa3e3a4858e84a7))))) (q (q (q (q (w 0xb0627684d9095d 0xb9622582510a09 0x1db2177c4070d69 0xd6439942f98a5a) (w 0x17342e083b3071e 0x11043a883b90786 0x40425385011072 0x82c04581e303ba)) (q (w 0x1bdc124852d0eda 0x192c29187730a62 0x106c3118759062a 0x14b43b688fb01da) (w 0x1e2c33c864b01aa 0x4b43dd8209051a 0x1d9c0df810b02c6 0xcb60e0810f0b6e))) (q (q (w 0xf7604588031045 0x22c087828303c5 0x143c3b344358416 0x9a43c587630ebe) (w 0x1eec0c7814c8933 0x28a274c43b0fca 0x92428e81bd0932 0x2bc08781e3048a)) (q (w 0x1341ac8369086a 0xcfa051c20b0116 0xb741488435870a 0xa9c19f449985a2) (w 0x14f6291875e8a73 0x1cca2afc50f05f1 0x19e21c8c391071e 0xe461c8866b071a)))) (q (q (q (w 0x157c2b1c52d0ed5 0x1da4288876e8abf 0x14b43ad45118abe 0x21c43b4455f8ebe) (w 0x1d2c202871e8ad7 0x148c2b145778e22 0x21622b5c56b0ac7 0x9243af876f102e)) (q (w 0x173628b87728b1f 0x148c335c763102e 0xda4105856b0b1e 0x20622b5c0a70492) (w 0x53409687e50a7a 0x126402580af0516 0x20408881df095a 0xda4051820b0116))) (q (q (w 0x14f62b582470492 0xb6c21c832508fd 0x4b421687e505aa 0xa2c0a681570266) (w 0x12c05784e901da 0x77c25681c10932 0xd9c051820b0116 0x91c11d824906d2)) (q (w 0x2be14180ae89d3 0xe1419f833102d2 0x22c16a82df054e 0x91c12483670416) (w 0x163e29185cc870b 0x22c2b5820b015d 0xb4c1b78538815f 0x1736198891b0172))))))) (q (q (q (q (q (q (w 0x5a604581690931 0x1b3a21ac2a70869 0x173233ec4c10986 0x2bc02581690f16) (w 0x15ac29e84e9070a 0x914124823b048e 0xd9c051820b0116 0x1b64266872e815f)) (q (w 0xde446041698cfa 0xa4c15a85110f82 0x2a40aa842d07e2 0x68414681930ef2) (w 0xda41b38161031a 0x12ac25384a111e2 0x78c08581dd0382 0x58a0d0c20b0116))) (q (q (w 0xda405181a10abe 0x78c08581dd037e 0x686105808b015e 0x1d7c21c85231075) (w 0x2bc10581dd094e 0x10d211dc3690116 0xfc15b82cf05b2 0x12cc19642478932)) (q (w 0xad628b82530e4a 0xade1d985ad0691 0xc5404d832d8556 0x1b6439787550c3e) (w 0xdcc15a86750f1e 0xe441f982470f82 0x1de40c88155097a 0x3a407680a70152)))) (q (q (q (w 0x1e2c3de818d01aa 0x6840d7823b02c6 0x12b40e081bf0216 0x7742ce81e3094e) (w 0x82c04580af11e2 0xda41ac83670146 0xf0c1dc8736815f 0x110422985c9097a)) (q (w 0x1f04280837f0b5e 0x143c15487410692 0x6443a1803f072e 0x1cd4259873b0ef2) (w 0x26c14680a7025a 0x58c025878b0cda 0x42c20285fb0f76 0x7040df86d10202))) (q (q (w 0x16740f18735094e 0x82c04588f103ba 0xd9c38b873b0146 0x2bc39f83590e4e) (w 0x143c3a1403f86d2 0xda439f87790147 0xfc1248741048a 0x1cf201fc0af0e76)) (q (w 0x143c3a040af8a42 0x184c070864c8343 0x36c06e86108477 0xc5438f40dd8476) (w 0x172427a423b8632 0x7e60de81f8848f 0x160a15ac4a9067d 0x7c4064319803e))))) (q (q (q (q (w 0x10b600f8432870b 0x2219c01f0a69 0x7c2a04001803e 0x126600f853a886b) (w 0x15ca274c01f0a7d 0x7c3034511803e 0x14ee00f85748a6b 0x151229ec01f0add)) (q (w 0x7c0ac453f803e 0x150600f870082b3 0x1cba00fc01f032d 0x18e20cbc64706b2) (w 0x157e1ab854586d2 0xda43224197832e 0xda400c862e8ad7 0x15ce24c85de8adf))) (q (q (w 0x15d639183150c41 0x4ae29e855b0255 0x17ea29ec4cf0c05 0x1cec00680070016) (w 0x160e21a82cc8ab7 0x21fa075c23d01d5 0xde448c459d8c86 0xdec296863a8b5b)) (q (w 0x16762ce86450f3e 0x1674323820d111d 0x190c3bc81750f3e 0x189a2cec2490f4a) (w 0x98c134862f0f02 0x1c617680708b9b 0x53a0e7c105039d 0x18da176c1550042)))) (q (q (q (w 0xeba18bc645062e 0x57c12b45df8eee 0xe242d3460782b6 0x61414f438b8716) (w 0x15e0bd8056830b 0xfc22d3c4dd0e09 0x10fc2804611826a 0x98c3b346138872)) (q (w 0x19f6291855a8c9b 0xfa2349c03b0571 0x4140a146958822 0x1a661b386428d2f) (w 0x1d8a35cc1250fd5 0xb5430983630cfa 0x1d7c14082df05b6 0xb6c16a891906d2))) (q (q (w 0x10e4498428185be 0x146c2ad42df887e 0xf8e1f183c2887f 0x184a33ec3690c85) (w 0x5860b087631032 0xf42309c52d0ab5 0xd2a367c3d31222 0x14943b14701812e)) (q (w 0x1c46298875e8e0b 0x1cea0f3c34503cd 0x1494298876305be 0xd1614082df8dde) (w 0xd1438fc3610ebd 0xd1428f873a868b 0x1d2e155881a868b 0xac6158809d0699)))))) (q (q (q (q (q (w 0xa04377867d0e21 0x1c4604d8548869b 0x1c123b1c87703d1 0xa0437784390e06) (w 0x1cec38f834d0e76 0x12840ed434d869a 0xd341a287668e0b 0x1d2a140c2810dde)) (q (w 0x178a1a2c48b0faa 0x1744424434d8a76 0x1ebc0e5453b8fde 0x41425d81ca8ba3) (w 0x1bbe44c82c68bc7 0xb0a014c0290231 0xd8c321471f8536 0x11f43ad473b8e76))) (q (q (w 0x1852205c71d0816 0x1c761c7809b0efe 0xb7e33e82df0ebd 0x1fa0b0c52302c1) (w 0xac203fc4330aae 0x145c32642b18252 0x10ce39d867d0ebe 0x1d222abc04d0299)) (q (w 0x5843af464d8822 0x58616f873b0cfa 0x72c3a981050c99 0x12d42c6854d0d72) (w 0x6d433e875f0986 0x19342fc856c8c9b 0x10cc3ad86d508fa 0xa0421c843b0a5a)))) (q (q (q (w 0x1b0425a82df0e76 0x1ab433e875f02c2 0x47c080814c8c9b 0x16342a687eb0396) (w 0xc94027856d0bf2 0x11f426181b50856 0x10cc3ad86d508fe 0x12d432682150a5a)) (q (w 0x10ec16f81610d82 0xa0421c82db05aa 0xec4321867d0ebe 0x148c41e41618e76) (w 0x8b439d867d0ebe 0x1a64205416182c2 0x1d7c14084390876 0x5860b083f30cfa))) (q (q (w 0x192a140c24910bd 0xb5631686490b3a 0x207a16dc2630db5 0x4c44942df82c2) (w 0x19240fd86da8027 0x82c077883e8817 0x10ce440862f0da2 0x104422f83bb1219)) (q (w 0x9ae0b0826a8873 0x3fa21dc79b0de9 0x197c36e876d01d2 0x78a07fc1610c96) (w 0x82c43e44c38416 0x3fe07f86f68b3b 0x190e36582710ccd 0x40e08182370391))))) (q (q (q (q (w 0x13541dd845f0d29 0x2c404a80728c9b 0x1dcc20588c880e7 0x102e0b086c70db6) (w 0x6ea33ec4a307a1 0x3bc02c4097812e 0x1de202cc1610416 0x5840b141bb82c2)) (q (w 0x18e0b0806282c7 0x1f0a34ac1610f15 0x58422a469982c2 0x1ab60b087ec88ab) (w 0x8f2360c1610fc9 0x584413423d82c2 0x1cee0b087a68dab 0x17ca3a4c1610f95))) (q (q (w 0x5843f345f382c2 0x1d6e0b088568ea7 0x1a3afc161109d 0x584405400782c2) (w 0x6ae0b081aa8ecf 0x32005c1610015 0x584370400d82c2 0x1a260b086888dc3)) (q (w 0x22a21f6c16107d9 0x58445a477982c2 0x1e6e0b088b68f17 0x6923d3c16110fd) (w 0x5842c241a582c2 0x1efe0b088168b0b 0x20723e1c1610fc1 0x58448f47c782c2)))) (q (q (q (w 0x1eee0b087ba8f97 0x1a4233fc1610cfd 0x58426d469182c2 0x3ae0b080ea89b7) (w 0x1dda2efc1610bbd 0x82c317416182c2 0x39c31341f783ee 0x3a073c7970c76)) (q (w 0x10cc35e400f800e 0x342f444338e82 0x9140dd45e9800e 0x1f4e0d381ba8eef) (w 0x3e006800b001d 0x17e23e9c7d30519 0x1a640f147df91ee 0x342b846998492))) (q (q (w 0x9340dd4571800e 0x1eea3e9c7d30fc3 0x17ca12cc28d04b2 0x1d4a12cc25904be) (w 0x228c39d47bb84e6 0x1f961dc83c28fc7 0x1bfa0fcc75f03f1 0x1cea3f3c4a1037e)) (q (w 0x7740f187e70216 0x19405d41f983f2 0x1f8c39e4065813e 0x1eec3ca409f8cda) (w 0x1fb6085826a8177 0x58a3fac6ad0f29 0x18c2401c1a30352 0xea4436480985aa))))))))) (q (q (q (q (q (q (q (q (w 0x9440ed480b8746 0x83c0de826b0fda 0xc8c215848084a3 0x8c408481ca8647) (w 0xdf413987f48463 0xdf635986610c9e 0x106c22f81a908f9 0x15c600585708353)) (q (w 0x1b322f4c00b0bd1 0xf0a327c5a70956 0x20ac3e046cd8882 0x47c0f847ed8492) (w 0xa340d386948feb 0x20361268694834f 0xed2409c42508f9 0x106c32743b5863a))) (q (q (w 0x1094222867c8c9f 0x1a4c0aa467d80da 0x107e20f885c902f 0xfa2086c10d100d) (w 0x4b40aa481988c6 0xe7c1da481b8346 0x13bc2248684873f 0x5140ed481d8a0a)) (q (w 0x209e234847e903f 0x20ae3a984fd0346 0xf4a41dc3a30d09 0x58a41ec445084a) (w 0x1d4c47e8841100e 0x54e0a981570312 0x10d23ddc7bb03c5 0x133415782cd0562)))) (q (q (q (w 0xe2e24c838a855f 0x90412487bb0dfd 0x1eee0ef84a103c6 0x58a0a9c11102a5) (w 0x7740f181bf0216 0x122c3ea82ae900f 0x1f0424d84e4855f 0x13402582969083)) (q (w 0x2042128153107a 0xea441d404d8222 0x44626788888103 0x54e295884d0ee6) (w 0x1df41828803102d 0x4c42d3864f0386 0xc1615685828387 0x169e26484cd0da5))) (q (q (w 0x8f6074823d0519 0x1172327c5330ed1 0x23b43aa878d119a 0x69a369c7710ed2) (w 0x1e920d3c0e5101a 0x112c16f445188a2 0x14a435683ec8efb 0x205e35685028f1b)) (q (w 0x217241dc7d50029 0x107631b863f083a 0x1d1241ec315108d 0x20ea423c4170842) (w 0xf0c2e785c70ad2 0x20ee0da83b9020a 0x10f2424c8f50375 0x13d221ec20d0492))))) (q (q (q (q (w 0xeba0e4c1c90df6 0x112c0dd44f588c2 0x212e126811c8df7 0x1404426c44b0d29) (w 0x1bee37d87a4909f 0x120a42bc4610901 0x69415086910636 0xa861e983d109de)) (q (w 0x1a4635384070e69 0x55402880a50385 0x128c15040a58262 0x4c622288391162) (w 0x1cd20aac2ef0ea1 0xfa20e1c73d0802 0x1a3416f42a188da 0x4c6211813085df))) (q (q (w 0x100639e87170e6a 0x34003800b0b31 0x1d44098872488db 0x166623185f28263) (w 0x21b2346c8b10349 0x20e423e84ef08c2 0xf440b8816b00e2 0x11141dd83d30d9e)) (q (w 0xff437486f10dd6 0xfcc09c8407081a 0x5ae15984f480e3 0xa820d4c44b0351) (w 0xa8626a816302c2 0x58a159c31b10ad 0x13c41c183d388c6 0x21ba206c44b0946)))) (q (q (q (w 0x58a27ac45f08c2 0x112c3ad48578896 0x112c0b6847c8eb7 0x218623088ea90bb) (w 0x1f92435c25504d5 0x112c13547e587f2 0x20e243ac7a510e3 0x111424d849d122a)) (q (w 0x104446948778842 0x13fc25186ce90f7 0xbc601382f08d9f 0x5aa02bc2f500ad) (w 0x12d42b6416b8832 0x25e266809685eb 0x21022b6c2090d31 0x12d44804699841a))) (q (q (w 0x218620c88609083 0x67a1d3c3a70d11 0x12d447f419f8992 0x1ae626586b88d13) (w 0x1ca1a3c4c1068d 0x12ec11840738656 0x69e10a81a68463 0x13212cc1ff04b1)) (q (w 0x105c206404d841e 0xd162648344881b 0x1f9a158c4cd0561 0x2403247e7837a) (w 0x19628f81528013 0x1d2a0a9c4c911c1 0xfe429d474b8992 0x20ee1fc883a8a77)))))) (q (q (q (q (q (w 0x14d200ac1050029 0x83c0fc40d781ae 0x14d620d878c83f3 0x67a046c68f0119) (w 0xb64004419f87ee 0x1a3e25d883a8013 0x9aa0fcc56d03f1 0x11462c2875f08a2)) (q (w 0x140c28284f110ad 0x12022c2c6ad0adb 0xf82356c31b08d2 0x228c13543e19176) (w 0xacc0c481348f1b 0x1f0a0c4c41902d6 0x624003483b8402 0x90412541898006))) (q (q (w 0x215e0c6864c8497 0xeec209846b03e5 0x1f2c0c5848083e7 0x181c11182748827) (w 0x21fe105876690fb 0x17543b1488181de 0x1d8e2da85b10b1a 0x1aaa441c753100d)) (q (w 0x1a2e34586a907ea 0x1aa635383fd0e6d 0x221635a83fd0eb1 0x21ea443c49b1031) (w 0x9aa446c3bb1226 0x1ed439b41a98352 0x19340a285588f6b 0x19b20a2c44510f6)))) (q (q (q (w 0x21940b1488f8fc6 0xfd438d48918ea6 0xfec3a24893880a 0x177a3a2c8930e32) (w 0x57c23184bd0d26 0x225625185029127 0x226629785310e79 0x4143e685c90391)) (q (w 0x91e3e682468393 0x1c2622287090d0d 0x22961bc837f0ae1 0x1e52454c38111dd) (w 0x1be43c148b38fc2 0xa8c1eb46f989da 0x5d408e444f889e 0x22aa08ec14f05da))) (q (q (w 0x103428148ab86f2 0x22d63be8482881b 0x85c20f48b7835e 0x8bc11b85109173) (w 0x8de42688a8845f 0x22ca0e7c4bb039d 0xe0440b451186f6 0x2c0068290902f)) (q (w 0xcfa148c2a50546 0x1c3cd800d052a 0xa6c18242a38016 0x7ba164c2c9058e) (w 0xad417e82a70006 0x206422484450902 0x103447741ef8346 0x14d409781ee860b))))) (q (q (q (q (w 0xd9420b84d10cfe 0x7be1c0858508c6 0xc161c0824f0609 0x205418281ef0439) (w 0x10361d4853c83df 0x14d616782d30755 0x3e1bc837f001d 0x150203fc63300fd)) (q (w 0x1c0204cc4990132 0x4843f5432b8656 0x48e04e81228243 0x126635885e30e99) (w 0x110408283e50bc5 0xf9603684ff0e6a 0x17f42a0c0790fe5 0x4141e1467f8392))) (q (q (w 0x1c0622084450e6a 0x80420d81af0149 0x1e6e4268504814b 0x8bc03d807d09d1) (w 0x2fc3e681ce845f 0x6d43c088f90b0e 0x1dd428144e98136 0x20ea3bac22d0466)) (q (w 0x86437b47f3850e 0x5d40dd42198c96 0x92410587a503c6 0x14cc28d86f30ee2) (w 0x22ee08d81e09033 0x1914299851b1011 0x1e0427485d09183 0x6d41c3867501b6)))) (q (q (q (w 0x5a436c860304d2 0x1f84179826308d6 0x237432d834109aa 0x1f922e8c1050976) (w 0x15842e3840308e6 0x1b64092809b0276 0x1da433a8263071e 0x17443aa81050976)) (q (w 0x11c41f144038e9a 0xee408284bb0a76 0x1da428d877087c7 0x11c428b82f888e3) (w 0x11c6298864e85f3 0x4ea29dc82f05e9 0x1f400a4561824a 0x1f3429b85d5039e))) (q (q (w 0x560da85870b12 0x10da2e3c7e10df5 0x59c2f3822102b2 0x30c0f5827d0686) (w 0x152c2c988cd018a 0x15ec2c087cd0ef6 0x1d7428384f7039a 0x6043aa84ed0eea)) (q (w 0x15cc36940c3836a 0x31624587d50562 0x180c0acc2ff08fd 0x112c0b688ab08ca) (w 0x1364276826b0f96 0x1b64137816790ea 0x13f446c83b28303 0x4142fa422186e6))))))) (q (q (q (q (q (q (w 0x13f40b6815884df 0x11943e5826b0c06 0x56626c84ed10da 0x1443ed443786f2) (w 0x182c284454b842a 0xd240a98543091e 0x63c2a587210556 0x174c0cf448f88ae)) (q (w 0x1424390874d0c12 0x1f5c22b842b084a 0x20a41a4454b88fe 0xaac1f9848b068a) (w 0xecc390847d0b72 0x152c186831b0602 0x126c25384e705be 0x140406a83731156))) (q (q (w 0x1df412c81ff0a0a 0x20ea0ffc38d035e 0x1044446425981ca 0x47c08e454b888a) (w 0x11f42c6844503e2 0x22ac1d984610b8a 0x40a2c0c41b06e6 0x1774000853f00fa)) (q (w 0x12442848187053e 0xd241a582fb0066 0x15542a1860d01a2 0x163405880b30f9a) (w 0x1e0447c85870b16 0x2081c1b50136 0xab42ee8319012a 0x20f41638185053a)))) (q (q (q (w 0x18142d0813d0a12 0x47c08285690aba 0x1d342e285b90b7a 0x104402383b307e2) (w 0x1c8418682fd07e6 0x1184430847f08fa 0x22ac25184e705ee 0x112c282850106e6)) (q (w 0x1b6426e82df02ca 0xe341ed80db0206 0x4f6237870b0eba 0x18420c2c3810f35) (w 0x128c17f82fd0012 0x112c280847f0936 0x964072869504ca 0x15941d9400988c2))) (q (q (w 0xfec09841438286 0x1f7c17a429f87ea 0x22d421587248acb 0x164e0d7830d062a) (w 0x4ac29f88cf07bd 0xcc02e80b30926 0x34406783490696 0xc6c45b412b81b6)) (q (w 0xd1439283df8856 0x4ac04981f5023e 0x16e42ae848b0faa 0xbdc2c983b30b8a) (w 0xdfc24d84a710de 0x14040b2837306f2 0x1b743be82df0a0a 0xa3407686230aca))))) (q (q (q (q (w 0x11bc06d864b042a 0x19e41a083910eca 0x4ae14f81af0272 0xb8229fc09b0ac1) (w 0x35c22b8093117e 0xc54188847f0262 0x126c25383b3061a 0x112c282850106e6)) (q (w 0x3b431182df02ca 0x192c41d82010fe6 0xe44389876501b6 0x35e3ac86790682) (w 0x85423e84450239 0x153a0b0c41b02c2 0xde41bf83b309ea 0x126c1f642e186e6))) (q (q (w 0xd2415482e10a06 0x1e042c585430b82 0xa3405286dd0136 0xd0406d864b042a) (w 0x221a188c41b035e 0x16142818895025e 0x106c188865f0702 0xafc24983468623)) (q (w 0x94c08283c90786 0x106420884410e4a 0x12d41d882e108fe 0x145c1bf837909ea) (w 0xafe1b983b3061a 0x1c943f7811f02d5 0x2274346831504a6 0xecc43782bf032a)))) (q (q (q (w 0xec41b9837906fe 0x197a0b5c51708de 0x5ae1c0816b01b6 0x94a15fc1a70c95) (w 0x147c37942e18bc6 0x14c444b43478ee2 0x16343fa4347868e 0xecc05485c5029a)) (q (w 0x1e4c3d183130fa6 0x5d40da809b0c8e 0x98c22986d902de 0x1e941b9837f1092) (w 0x1da413c87e10f2a 0x36c1c781390b8e 0xfb646e865b0cea 0xd041f6826302d1))) (q (q (w 0x1c4436c43ed84d2 0x171c42484028a9f 0xfb613483ed0d62 0xd2429f82ab0d45) (w 0x1c6a201c48b0136 0x19122b0c61d062a 0x1b5c2b2857706ce 0x171c339884904c6)) (q (w 0xfb61f6852d04d2 0x20ec07f828301ad 0x1b743ea846f04f2 0x1d6435a86790a7e) (w 0x170432583410722 0x17e42f685f70aba 0x35e25a888509c6 0x1b7207fc09b0a75)))))) (q (q (q (q (q (w 0x93407f853b85be 0x197c1fd82ab0256 0x8541b387dd0e4a 0x6bc33c83410722) (w 0x1d642cb80d70c96 0x96435c86dc81af 0x138c2fc858d0c96 0x35c15f86b5110a)) (q (w 0x12d417c85970eb2 0x14ea06bc3ed0a2e 0x152c12985e3036a 0x71c1d8822d049a) (w 0x5aa095c5170d6a 0x1ad433c83410722 0x15041e4416b8a2e 0x110412984a5048e))) (q (q (w 0x5ac28284890a06 0x172424585c10256 0x17b42fb85690a9a 0x103c34485f90bde) (w 0x1ad41d883670e4a 0xbe42cb864b0a2e 0x4ae28b83ed01ae 0x17cc23181610c95)) (q (w 0x6bc188824d047e 0xd041c886790256 0xfb428b82f9038e 0x152c170412b81ae) (w 0x94a0b5c1c7045a 0x227434680470d2e 0xdfc4378009032a 0x5ac0c2879b06f2)))) (q (q (q (w 0x6d42fc85690a9a 0x1c94332840f0d12 0x1ad4066846f06ce 0x35c09582bf0c96) (w 0xbe42cb83b10a2e 0xa0c07c40d787da 0x16fc1d9837305be 0xc5402382c70b46)) (q (w 0x20ec06a80ed0c3e 0x1e3c15583ff0a9e 0x3e61c686b10c8e 0x4ae04d87f70f01) (w 0x1f414e80450035 0x10d4029810900c2 0x2c416683850aa6 0xc3c38f401b816a))) (q (q (w 0x111440940538036 0x131422c80530e9a 0x5fc3ae870b091e 0x16c42ea85a30916) (w 0x34406785430c16 0xaac1a485b50aba 0x1f7432d80db071a 0x11f2029c1af042a)) (q (w 0xfdc3a684450326 0x7c4094805307e6 0x26c1a485b50b1a 0x17cc12f86d9036a) (w 0x1e3c15581af071a 0x122400d874c80a7 0x4a402f837306ea 0x33c06883b3024e))))) (q (q (q (q (w 0x16342ae85b903e2 0xd2418a85b50916 0x3b40da809b0c3e 0x14c0ff828d0db2) (w 0x1f74155865b01b6 0x1d7438582150f1e 0x191c07c81af071a 0x97c36c401b8cea)) (q (w 0x36c0b086b10206 0x17cc32d81a508c6 0x71c127824d047e 0xe343ae870b08de) (w 0x36c08140538eaa 0x9c465405f871a 0x3a4244833f0196 0x196c1c088ef010e))) (q (q (w 0x150c1a5832700be 0x11bc04d87810b16 0x9e1c6875d0e16 0x196c30f82870279) (w 0x1b6441d80e901da 0x14c1b38755004e 0x2192013c6750036 0x9dc0da809b0b02)) (q (w 0x187c25e86d9062a 0x35407680a9014a 0x1ac43c281af051a 0xd043c78053004e) (w 0x19d41c68279038e 0x165c3b8801b0eaa 0x9e406801b8c8e 0x1d8c2c485d50e95)))) (q (q (q (w 0xaac1ff81250d72 0x10240a14053871a 0x38418a8047020a 0x6c4346861f0e9a) (w 0x14c3aa8009032a 0x1e6c32d83731156 0x1ac436c8027030a 0x165c0d3878f04b2)) (q (w 0x191c00d8771071a 0x261f682f901ae 0x178c30384370875 0x13ac365849710d6) (w 0x231c0e384f70806 0x8b4333838f0de2 0x110a00dc48b0d3e 0xf0c04c81650bb6))) (q (q (w 0x6dc14d829d04d6 0x4142fe86cb092a 0x152c37485650bc6 0xd9c3d9801b0dd6) (w 0xe3c36f86f109ee 0x17e42a6822d0cce 0x17b424585ef0b92 0x71c34f807109c6)) (q (w 0x6e31884b50982 0xef412b82250581 0xde419787990df2 0x1b2c435860702b2) (w 0x1bac15583fb01fe 0x9e33388c7038e 0x1b2c029c4050ac9 0x9c0a281a90dd2)))))))) (q (q (q (q (q (q (q (w 0x1ecc31840278cce 0x1bc400d8027010f 0x21a00dc667071e 0x1ba413586cb00a6) (w 0x6c3d288390896 0x6e37884ed0cce 0x5c14d8389055d 0x210416183b30686)) (q (w 0x17040f580970396 0x3842c6854d0b4a 0x17e42f685f70dd2 0xc7c27183d70c32) (w 0xaac1fd849d061a 0x5c43d9860308fe 0x18c4232822d02da 0xcdc225886d0f4a))) (q (q (w 0x58c329837306f2 0x1bac0da88170f96 0x23b4321827304da 0x231c00d80cd1016) (w 0x14b437886ed0dbe 0x13b426084b50a62 0x59a00bc009068e 0x4ac36c886b0c0e)) (q (w 0x19d40e387550556 0x14a43e684988037 0x9d4154858710ae 0x7940da812b0f02) (w 0x88c0c084d50cea 0x9e27686f30eea 0x6e013801b0f25 0x178c18c82ad006d)))) (q (q (q (w 0x1e4c0c1807d0462 0x2cc3e287cd0aaa 0x161c2c5857d0162 0x1e0447c865b0976) (w 0x1d340da809b0256 0x20e40b486d90702 0x37c00d88750a06 0x1c2c1a08675071e)) (q (w 0x13b437987750eba 0x9e27687ca8037 0x25c158829d0ae5 0x1f542d082c30da6) (w 0x16e42de858d0916 0xde155870b0b8a 0x14e385877b0189 0xb0c021829b0715))) (q (q (w 0x1f4029859f058e 0x8841c480c300f6 0x187c25d83b9006e 0xfcc186831f0e9a) (w 0x5c442e847f07ae 0x9b424e816302da 0x13f417b84650c06 0x9c1b988ab066e)) (q (w 0x6d43ae870b0a0e 0xd040b487930556 0x196c07182710db2 0x23b43aa8273102e) (w 0xde27688c70102 0x9cc01b875b0f49 0x1bcc29984710036 0x260048347002e))))) (q (q (q (q (w 0x17b200bc2cb0901 0x230200dc4850a7e 0x114c13381750b3a 0x14b436184f71092) (w 0xdc04588c0806f 0x9243cf87a506fe 0x2427b85c70d86 0x152409840378a5a)) (q (w 0x192a00dc09b0036 0x6c35a8053807e 0x122c48e401b8492 0x2062fc85ed0b1a) (w 0x14a043c4c1090a 0x24ac1e940538762 0x104434688b108fa 0x21c3a884450776))) (q (q (w 0x6c3ac80530d6a 0x1b2412483b10136 0x1b74383864a8037 0xbe41c886790036) (w 0x241a080370d92 0x204271401b8a2e 0x14e1fa80378982 0x199c04d838f0966)) (q (w 0x122c46d86e28103 0x88423e85b90846 0x1ba421d84450316 0x36c1c784f70102) (w 0x199c04d808d0ca6 0x1bc435b875308ce 0x10143d988088103 0x122c2f684b309c6)))) (q (q (q (w 0x106c2ef82a90692 0x215c37480870d3e 0x1d4c23380810dd6 0x228c26084f70482) (w 0x26c35b838f0de2 0x26c02940818cce 0x13b441c86e90966 0x12ac0a3881e80a7)) (q (w 0x25e48683af0902 0xbfc043869f0836 0x14c37588ed0606 0xde4374886d08ca) (w 0x26c04087951072 0xe3c37888c709da 0x1b2a029c6670d6e 0x1bc4451805304d6))) (q (q (w 0x2400d86b7068e 0x6e29685170a62 0x14e104810b03b5 0xb541a283670e49) (w 0x1b24124829f09ee 0x1f5410381e7024a 0x12142fc85ed0b1a 0x129c02986b5024a)) (q (w 0x1a5412d82650f16 0xf5a040c6c90492 0x129c34a8115067a 0x111424488390946) (w 0x1b2412480810ea2 0x1a5425380528103 0x21fa029c249109e 0xefc325809981ca)))))) (q (q (q (q (q (w 0xde41bf84f48187 0x1044244868d08fa 0x1d640618751088a 0x1b2402982490102) (w 0x98436e408184d2 0x2413482f90102 0x1bc2040c01b0a2e 0x20435b83470fc6)) (q (w 0x24298852d0036 0x1842a8801e8037 0xd2405982fb0066 0x150c0cd80cf01a2) (w 0x16442c5827d0aaa 0x26c092853f0b66 0x1dec245871c803f 0x2b417888448067))) (q (q (w 0x186197833f0156 0x20617f80ab0039 0x23404080610d09 0x13b447688a3118e) (w 0x18604581910316 0x1a442184770829 0x232c01180030056 0x22c19f836705e2)) (q (w 0x9423b80688047 0xf74411863507d2 0x18401184ad0952 0x119c451808d0116) (w 0x6340c5885709aa 0x187c32387830322 0x62c13e82210336 0x5fc233801f0eaa)))) (q (q (q (w 0xe3c3ae822d0ea6 0x1644046865b01b6 0x1bcc35880330b72 0x8e33a878d0db2) (w 0x7c22e82350699 0x33c06880b3030e 0x162c2ea855507de 0x26c09285b30b12)) (q (w 0xfc40c68274803f 0x243a012c4ab037e 0x187c03484790ffa 0x6240108721062a) (w 0x7740b9811b0006 0x191a010c30d03c2 0xc0c012802103a2 0x1d5426a88ed060e))) (q (q (w 0xdcc3a683b3003e 0x20e416c82f708ca 0x8c17987a50f2a 0x1d7435880330b72) (w 0x196c33a80db071e 0x11bc2768507011a 0x1e3436c88a3118e 0x232a00fc6f30d8a)) (q (w 0x22c28e833f06ce 0x5a010c1390d36 0x5e19f836d0856 0x8e1a482ab0f1d) (w 0xd9c0ea85571195 0x4e434d833f0042 0xa742c140258116 0x10ac1e287210536))))) (q (q (q (q (w 0x12c40d82f707e6 0x1c343428101005e 0xcc419788230a3a 0x2c405a8025095a) (w 0x16bc2ae85c9019e 0x1e0c22080230b6a 0x23432d875d0e16 0x1e3436c809b118e)) (q (w 0x1a6c12088030ea6 0x1343a683b90272 0x236c39040238d8a 0x20ac2dc831b0916) (w 0x36c1c788ab0442 0x904401808d0cb6 0x940118646804b 0x26c046865b01b6))) (q (q (w 0x634233878d0db2 0x1d4c33a838f003e 0x75c0a740238d8a 0x12a4010801703b2) (w 0x156415087b709fa 0x8c3aa88570836 0x1d4c4018467031a 0x228c1d883410482)) (q (w 0xada00bc01f0d8a 0x1c8430f82ab062a 0x1204025842b00c6 0x43c17f81c10e1a) (w 0x78c0fc81dd0346 0xe3c34d808b100e 0x231c046865b01b6 0x1e3436c809b1146)))) (q (q (q (w 0xbcc23282d90272 0x191c362879506e6 0xc0c17f80968043 0x843aa88ed0836) (w 0x7c00b82f308ca 0x2436286750f4e 0x206200bc4ed0036 0x1b143b488c10116)) (q (w 0x5c27b80090036 0xcac05a82c8802f 0x157424585a1019e 0x17142dc85bd0022) (w 0x112c1d984090236 0xbdc18a80470e9a 0x26c30f88390a02 0x129c1b988ab0e42))) (q (q (w 0xd9c0f186d901da 0x1c1c41f81dd0fda 0x1d74385820b0116 0x23432d80db071e) (w 0x19d432386b10492 0x22ac40e87c08023 0x124031401f8492 0x8e01d80628043)) (q (w 0x704087830b0e1a 0x78c0ad81930322 0xb64167880703ba 0x56c0ae8276804b) (w 0x23c386804900c6 0xb6418f8025010a 0x3d4177801f059e 0xfc0d782090f7a))))))) (q (q (q (q (q (q (w 0xd1c1d682490022 0xd0400b859705f2 0x6c362808d0762 0x9a437940118012) (w 0x6c36287e308e2 0x249200bc0110012 0xd1c32380e50416 0x6c3628011002e)) (q (w 0xa543fc40098012 0x34003800b0dfe 0x4aa008c4ed0756 0x5e33086a30556) (w 0xcfa00dc57b0bc5 0x14041801f9196 0x12bc11281c504ae 0xde419786f90f06))) (q (q (w 0xd941f583bd0022 0x133c276821d102a 0x16b43e54011918e 0xd04008886b0c0e) (w 0x13b446383690762 0xcfc00288ca8023 0x19a012c075038a 0x7bc34980c9018e)) (q (w 0x9425783bd0bbe 0xeac0c88325065e 0x119c0d186ff0902 0x95412187990f06) (w 0xd9443e83810b0a 0x4421480190222 0x231c1b483b10682 0x140a008c4ed099e)))) (q (q (q (w 0x231c27680110b5a 0x5b423f401186d2 0x1d2c38c402b8896 0x1f342ea85430bc6) (w 0x1ae42c385890b16 0x1260da8017024a 0x1aac42380330035 0xfcc0da80490ce2)) (q (w 0x18bc21384170852 0x6e13a818b0902 0x95c1c0879910d6 0xda411682230056) (w 0x119429e82ff070e 0x9ec37140338022 0x17542a181410e96 0x5242c4858b0a6e))) (q (q (w 0x12600b81250d72 0x12e36582330ca1 0x12437582330cb1 0x74114801b0096) (w 0xcd41f98479095e 0x20541b284e5077a 0xe1c26788c7043a 0x119429e82ff060e)) (q (w 0x1e9422588390022 0xcc281838101ee 0xec4004836909da 0x1e94225826b0b8e) (w 0x6e00485c70066 0x9d448782290069 0x120419a81a3028e 0x6c21480190222))))) (q (q (q (q (w 0xbfc01985031072 0x44232853d0606 0x171c00484cf09da 0x6e17f802a8023) (w 0x241b480110c59 0x26c2a487928023 0x18fc2a48636803b 0x18bc31586270136)) (q (w 0x8ec00e86168057 0x162c2e083b30ac2 0x1ac06e86270f02 0x138421787cf050a) (w 0x1e940bd816f1092 0xd940dd82670be6 0xeca00ec8dd06d2 0x1072019c0dd062e))) (q (q (w 0xa141d986450626 0x1704019806b01aa 0xd9431387810b16 0x5bc1b9801d07b6) (w 0x6ec2f987a502f6 0xd041d5830705fe 0x23741b487cb06f2 0xce1d8826709da)) (q (w 0x11ac18483010039 0x14f41b482630c5e 0x18bc48c83730066 0x13b43e5837904c6) (w 0xda413385f30c52 0xce1c78626803b 0xcb200ec369003a 0x191431f86370626)))) (q (q (q (w 0x12604d8626806b 0x354019862f006a 0x85c45c87d306ca 0x99c3e58373003a) (w 0xb541b484ed04c6 0x7628384f706d2 0xce31885330c89 0x21b201ac3690011)) (q (w 0xca025c8c30a66 0x44004801d006a 0x7613980268023 0x712013c4650819) (w 0xa54257826d04e2 0x1c0058297099e 0xde4013800d09da 0x4400488c7003a))) (q (q (w 0x9a41b48032809b 0x460048011009a 0x189431e80150b65 0x18ac026c627024a) (w 0x73a030c24f0c7e 0x173c2b4854d0026 0xfe4082868f0fca 0x4e09281b50976)) (q (w 0x47c1548599075d 0x26c245813b0692 0x195c3a3805e80c7 0x18c2bd85e30ea2) (w 0x18ac31383db082e 0x11bc116824f00c2 0x6d426683410722 0x17c31240618c66)))))) (q (q (q (w 0x1334320864b0c4e 0x136315804d0c66 0x161400b84270d59 0x18f200bc6ab0ae2) (w 0x69400b863f0026 0x140c22084f109de 0xe0418280fd11de 0xe442378061009a)) (q (w 0xa0c3e140178682 0x11fc22b8824809b 0xdfc2738919063e 0x112c282850106f2) (w 0x6c4155804d05be 0x1f0c1b280f50c6e 0x18bc1dc83f90406 0xe441d8864b0c7a))) (w 0x5c31584c90682 0x9b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(4,139104864706647),(5,119860593524871),(6,119860593524883),(7,1139532215585505332),(8,1148557005280780375),(9,3984960646211910934569),(10,93997782959210404992327709),(11,23204159875856983021805916456384112132777943949365),(12,136905372393641),(13,76473450493248144057802925),(14,140204712886431),(15,71637267518371770322288772),(16,4422080338314117699586947598655623),(17,4422080338314966267830386014953607),(18,39383004309274858586264433852937568435),(19,9408979025202968649887),(20,810742502202318997),(21,569512871077627192351627395159),(24,75264524646616316440600673),(25,131954281480289),(26,139098489364567),(27,36574286156393677282795542),(31,1008912431551160473),(36,711652309847171095),(37,8855419053362740985953),(38,190088477703020404914634067610698794413376284926861365),(41,9335137974922249576607),(43,130302598054029),(44,9408852893623049724052),(50,9298280510623241216065),(54,1139548160853319900),(56,76471642451064060195110953),(57,129660504112334830194294803),(59,7748447747163028619411),(63,126112335646474244),(67,36573732709031619284246550),(70,16980025501),(76,76472970675217152016113817),(79,77078356061839736770920478),(81,1144037459044016224),(82,596756922297711796228644413593),(87,1080987064260829280),(93,1148557007965823135),(105,1148554810352263394),(115,106113677393950),(117,8301904129064263073949),(125,9335137996365679403184),(127,299612925046751744395705753631),(134,9335097462319832473769),(136,1148554810351878313),(142,586853704731351957705168593062),(144,11437512780696078639145),(145,93696104843578564000686087),(149,3468379737511575330847),(159,16711680064),(165,1950123513528885286),(169,272378244514564324466885181462),(170,9371972902526926135401),(176,344405803145148217920387532441068703654041),(177,12483674284),(180,136353804632183),(185,125355601207437),(203,983126),(204,981902380337037398),(206,1148554809747972277),(207,13208364209366677250121),(208,1135030259923492960),(210,132504104681649),(211,1139516819939516569),(213,9408708775686396182673),(221,17114341548),(225,8855464099249048592480),(228,1032518465439133596883513319444),(231,11363649242107862130708),(233,31133566520765789206003734),(249,1148554809681158351),(251,106115288703030),(252,631425892784835710467985055892),(254,1148554810352263352),(259,13208413748962578186278),(268,1144051206965936192),(277,9187347846801680384148),(279,262463237855265752723526688774),(283,1139543209829195933),(286,7121271971552024567961),(293,9335079424828760301736),(296,9408978988915058090137),(309,17114259628),(311,4464598511229094764585),(320,76472970796820940098805928),(327,1026940575633997924),(328,125908712800453),(329,109411205955716),(330,116008275722372),(337,68916889267324277317238932),(339,1026932878649892996),(345,8892375605649040023728),(346,124809335308436),(348,963883583378350214),(349,1035945575462789254),(358,15053020595190753755202),(360,112709740839044),(362,869278299422949428),(363,113809252466820),(365,1148556456397602870),(366,120406322233476),(367,12953510060),(370,1139543211641315501),(372,9408961006405741690977),(374,8560118009301034123397),(375,1139516820879220905),(378,1693419987324559413),(401,8892402623947866505385),(405,12618104422856248451091),(418,124825428261900238379884582),(419,139654621298785),(420,1540282755446259734),(423,7121289988699581522068),(440,9408852908469007302810),(446,77077322791938688989511708),(449,9187550532977523703905),(456,1144031963700273247),(463,8892344074404334141599),(467,9408979020803177095327),(471,1071984270166769830),(474,8892344075504718569632),(478,15436906723),(484,107598382910851808959569961),(490,1400686012485501032),(495,76473450353624460041838761),(496,93998336375069806460190758),(497,2393604139115647400120148207935526),(498,32521846089780462233469165787367246117889034854441),(503,13208364209366676987945),(512,626465366845590789093935808584),(513,1022598924939274769736325849119),(517,9297825615172019339316),(521,76473782548160517727027408),(527,136904701313193),(534,3969690553638714945877731433676775144420655140),(537,67706967008232606685118516),(538,1842008532686258180),(540,1148550411634647238),(542,76473745681688467896443048),(543,8265123243004034801777),(551,1139536614974398628),(552,9408979025199076122792),(553,1080994217999302828),(554,76171219038349435975631020),(557,11363739315200122454036),(558,13503584177088541343790),(566,981897982156275784),(578,1693419987123232809),(580,1139543212245614780),(581,3383639),(582,136904768413877),(591,140203706269907),(606,8892371076208741654664),(609,7121289988698641997972),(621,631425591254555267487008948396),(628,160630060596891662065849030975330055348253),(629,12618036868861838114889),(648,140204712927425),(660,9076883578782177681577),(666,1008928926440464542),(668,68916889231294380517785732),(670,1148557009912447198),(673,3514711),(674,16711860310),(675,4464359792956691103764),(676,31133308234815862091358230),(677,76473450461726243993059496),(678,3547445),(684,9408924974859943280809),(685,1008926177124515936),(686,3547423),(687,2039894),(689,138554572218465),(690,4464580488031405252639),(691,26297162157928486757777430),(692,3547433),(693,16712073328),(694,1139543211641372846),(695,136905372278838),(696,981897982156013608),(698,9298059812248247607377),(700,9408924972660920287408),(710,3547447),(711,139654889152609),(714,3547457),(715,139654620700759),(717,864771401797632064),(718,58337349301477045922070652),(722,3514697),(723,126456051982423),(724,103366442524819),(725,1134987379439861884),(726,1139532215585702040),(729,1396163716931960863),(731,1143994578694602878),(737,1080944183911415920),(739,140204713058497),(740,3416421),(741,3481957),(742,11438129849717974818869),(752,963850593599782998),(753,11363649245956354228265),(754,846777897163571353),(756,981897982156128310),(757,83572682702980),(760,3449209),(761,139101174472878),(765,1008886589873487968),(767,1026930674324283433),(768,3416445),(769,1148557009711120606),(770,3383679),(777,8265123243004034752625),(778,1396163716932059167),(788,140204712763580),(793,67),(806,1148550411634647206),(820,711649014467035166),(821,5111763965556616513591693303292001),(829,124825649627337670324174870),(830,9335137994716076343465),(831,8458391268881293148950555974344745),(832,9408924972109419585729),(833,8892393620597305114799),(834,1117012568181407864),(835,76473745654667421699965096),(837,1035953269896061033),(838,9335137994714264338609),(840,8412724196295184293984),(842,12953419935),(844,9335174025162362724533),(848,126034796825896133218549796),(852,8486511172590022500448),(860,1396172513025105961),(863,125356406153333),(864,106115557138606),(870,107603142224867673034735652),(871,626468995062080377694524375208),(874,8892199941622528737439),(880,1148541615004549255),(887,299617157098853701533469032456),(892,140204712886445),(893,1148557009375207612),(896,484604132219430635699125877775287202521129),(897,140204713017569),(898,1112492474403037348),(900,76473745654668521815572648),(902,1116972980930379896),(906,138553766912117),(917,15827729771202034712590),(925,17114169503),(930,1035953272043544681),(932,12483698853),(937,139100905971886),(943,1148557005885464757),(947,76472970675218802156044448),(955,140200686100661),(956,140203907358897),(957,3383607),(958,1139543212782264503),(959,1540282755446104086),(960,1396163716932083743),(961,140204713017564),(962,833250051756654632),(963,9335174030110769250488),(964,101716972797992),(965,9335178533707510620334),(968,16711352392),(969,983112),(970,140204712886460),(971,869283249036984350),(972,1148557009375502556),(973,9335137989766462013599),(974,92369245175848),(975,1148557007965921461),(976,9335043399330074656894),(977,101712879157288),(978,140204713017532),(979,1148557009375207605),(980,123155570753608),(981,10268442696),(982,299617157098853690537010413604),(983,2548021),(984,77078171589914098054824056),(986,8486529217774857560160),(988,1112492474403037332),(989,631425892784817696620036784276),(990,8892199941622327484576),(991,9408924951217289207968),(992,1139548159443738805),(993,9335137974922451017888),(995,8892199939423438373021),(996,9297978755151536250903),(997,139104999932078),(998,3416373),(999,140204444549304),(1000,72846340790327503502999688),(1002,3383655),(1004,8892402627794479456421),(1008,140204712665277),(1009,1148557009375109279),(1011,77078356052838589461323934),(1012,11363716799950899028004),(1013,1396180759362314278),(1014,9335043399330276221076),(1016,9335160511064878760114),(1021,89464237222577360865640456),(1023,1085498367650693229),(1024,13208332683068834390054),(1025,132503634845865),(1026,1121499673590669476),(1028,684616420914888756),(1031,596759340850327303037004316812),(1032,13245334269154263154782),(1034,136905372786872),(1040,68915560935102388437680260),(1043,8892393607403165581487),(1044,9076626847213795205143),(1046,139654620971133),(1048,139654889406585),(1049,139104060448956),(1050,2542568098802359571436761745858609155130138764),(1051,1035937873579024425),(1052,1139548160853319868),(1054,99135754568056224505733137),(1056,11363739317949035880468),(1060,140204712960193),(1061,76472970675221550867980420),(1062,1139543212782264479),(1063,9335178533707980439711),(1064,15100739704),(1065,120960977502356),(1066,9335115476717939490980),(1067,1148550411634647215),(1068,1144050653183541345),(1069,1080994217999442085),(1071,76472970796818191319736488),(1072,9076883578784056991945),(1073,1148555360442638431),(1075,1026918033095172228),(1076,108202698242201285109932073),(1077,1148557005885464733),(1078,981897982156210240),(1080,1148557009375568055),(1081,1148557009375166637),(1083,76473745681695617137934504),(1084,1148556456397602846),(1085,1085497268072390820),(1088,76472970819338938034225305),(1089,9334881263145949929620),(1092,1121531563320213673),(1093,107602773289988398068310052),(1095,77078356138424574566727710),(1096,1139531664151920812),(1097,40047699464041621140919992578110488745),(1100,131956428709953),(1101,138551350992993),(1103,9408979023553701355727),(1104,77078356138422927581773888),(1105,1148557009375109293),(1106,1139532215585407016),(1107,1148554257374314526),(1108,139104060186781),(1109,1139547059999326328),(1110,14094388902452215595102),(1111,1135043454063018081),(1113,140204712886465),(1116,136904701386921),(1117,564557484106178382911016960132),(1118,1616857141103444006),(1120,1080947481774923828),(1122,138554572800097),(1123,140204713058509),(1125,1067478469435760772),(1130,1121531563320582328),(1131,1121526065091354820),(1132,1085498367919128657),(1133,12618036868861838041110),(1134,140204712665245),(1135,1121527164602982497),(1137,99135754595085519656919048),(1142,1148555360108077278),(1143,1139540462862344349),(1151,13872496543863465910313),(1155,1085498367919390895),(1156,1121531562716307637),(1159,9408924972660920205478),(1164,119860593524888),(1168,1540340480276619286),(1171,13245293699919413297174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc31f82031029 0x18ba026c017009a 0xe04477844b05be 0xaa00bc017009a) (w 0x23541b282030e12 0xd041c8801710ee 0x543f5401786d2 0x222a00ac4cd024a)) (q (w 0x11f41c185cb0882 0xa240e584630afe 0x205425d822d0be6 0xc448c402b882e) (w 0x14041bc837f0946 0x1024015884d0a0a 0x5431f84170f26 0x1384312863d020a))) (q (q (w 0xae11b862b036a 0xae01582610c5d 0x120c23e8301000d 0x20e412682890232) (w 0xcdc1e883d90946 0x21dc46a837906fe 0xc634384450842 0xc41b4802b002d)) (q (w 0x5c01a862c802f 0x18c200bc0110012 0xae008864b0a3e 0x140200bc017006a) (w 0x4740a782ed1096 0x20040a585d88063 0x169c270856f0f26 0x18f408f80191172)))) (q (q (q (w 0xda421481af0062 0x6610b88890936 0x11143c3833707a1 0x22e400c863e8063) (w 0x222424e803106d2 0xda431682170852 0xd61b4864a8033 0xaa008c0110012)) (q (w 0x2400b83690032 0x19f42778290802f 0x13bc036401980da 0x235c23083370522) (w 0xf8a015c44511be 0x136092801308e6 0x159c0f6849307c1 0x4428d856a80bf))) (q (q (w 0x18aa008c0170012 0x9c2d6401786d2 0x1864638627003a 0x4d419c80031175) (w 0x18e0c687531122 0x1e5446581d70569 0xae41bc80030f06 0x18c48783031232)) (q (w 0x105c069802b0956 0x152431f82e903fa 0x231c1a081e50136 0xd9431b80171146) (w 0xae1b48061071e 0xda401584510c5d 0x2400883690c96 0xda40e384f71182))))) (q (q (q (q (w 0x3d2015c0090022 0x1e2c2258477106a 0x129c0b98501109e 0x69419c822b03c6) (w 0x10f4125885f1212 0x8341b4808d0ece 0x127401840618492 0x834030842111aa)) (q (w 0xac28f88c1027e 0x241d884f706d2 0x8aa015c011038e 0xc612486990672) (w 0xc4325851f027d 0xda408888890942 0xac00882110852 0xda4460402b8012))) (q (q (w 0x13dc01581c70012 0x9bc39b40098022 0x1af439f86a70e6a 0xae1b1864a8023) (w 0xc600485c70e86 0x153433f84a507c9 0x1862f785c90bf2 0x110419f82990791)) (q (w 0x140c2828063894a 0x72403c8061045a 0x18627185ef0b92 0x19e25a84c70012) (w 0x1a636882010c75 0x1a2035c1cb036a 0x1a9c39a8737002a 0x48c11740158d7a)))) (q (q (q (w 0x131c0da812108b6 0xedc380847a80d3 0xdb4430831b0832 0x1a4368820109ba) (w 0x1724035801508c2 0x17e42f7858d0a9a 0x1bf4263834109c6 0x1cfc25a86910e72)) (q (w 0x1a9c35e8735020a 0x1534034806a802b 0x12d439c86fd0b1a 0x195400a855a80d3) (w 0x19c1c0837906fe 0x1cfc35387350d22 0x5601880090d7a 0x13fa033c3630c55))) (q (q (w 0x178c25284950d9a 0x4142e4837b0cfe 0x20cc031850280eb 0x72403c8075045a) (w 0x18f4031c5c906f6 0x138c2fc85ef0a9a 0xd7c1b186bf0bfe 0x5403383630c8e)) (q (w 0x18b203ac031098e 0x5403a808186c6 0x1d63d78780802b 0x6d433680838396) (w 0x8b43e186d10d2a 0x6d40414097849a 0x1a9c26380608107 0x18600486910e6a)))))) (q (q (q (q (q (w 0x25e0828283012d 0x1b5436887810cd9 0x30427440ab8f86 0xe5c3e681cf015b) (w 0x19b42c381b50106 0x1f0c36a80ab0da2 0x20a055c105098e 0x41426386d109d2)) (q (w 0x2fc0e74083872e 0x24c3bf80cf0396 0x140424d84a703ea 0x1fec08f82df0896) (w 0x15742b48105008e 0x17b424585f90a9a 0xedc26e88608127 0x1a9c22087010022))) (q (q (w 0x1cfc35f86bd0d22 0x694456847e8023 0x4428084e709e2 0x131c04987170636) (w 0x20c076861b072e 0x1afc05580d50f2e 0x1af435387350e7e 0x17b430285ef0b92)) (q (w 0x1afc34884c709c6 0x156c04b863b0e7e 0xe041bc837f0caa 0x1a9c39a86bf00c2) (w 0xc400486bd0e7e 0x15340314011802a 0x5627185f90bde 0x1afc31e8061880e)))) (q (q (q (w 0x19c3238363098e 0xc4008808106c6 0x11a446c82c28023 0x113c1eb855b0532) (w 0x15342d2806b0202 0xaac27185f90bee 0x128c27784230e2e 0x12d4222806d0d9e)) (q (w 0xa24126822d0d7a 0x152c35487370be6 0xaac02386ee80c7 0xc6c18f87170c36) (w 0x156c234847f061a 0x18c035c37906fe 0xa242f987370d52 0x12d435384450a96))) (q (q (w 0x1ae439b40638d7a 0x1b44034810110f6 0x17e431d858d0402 0x18c200840f09c6) (w 0x1a9c1df84c708de 0x12d422288a90caa 0x1b42031c6bd0e7e 0x1a61cb840305be)) (q (w 0x17b403486950cd9 0x131c367842309c6 0x93435e84b5088a 0x1ac2a586a90e6e) (w 0x17cc0d287370d52 0x1a9c263823f0a96 0x1a635e84b5088a 0x104402388e30e6d))))) (q (q (q (q (w 0x11fc23e861b061a 0x142431d845701da 0x39c20784c7072e 0x17b42fb86050b4a) (w 0x103c273828d09c6 0x1a420088390d1a 0x1cfc35384b500c6 0xefc263846f0d7a)) (q (w 0xa419f4063888a 0x694413402987ae 0xa4418e823f0be6 0x128c25284ef0052) (w 0xdec41984ff049a 0xc4008844500c6 0x185433640118012 0x1dec018c01d0053))) (q (q (w 0x1b440da81cb0af6 0x1af408286f904d6 0x9ac00d860280c7 0x1eb200dc46509b2) (w 0x156c00d86d1036a 0x1304116806306f2 0x14643a188c7096a 0x2435e81050dce)) (q (w 0x1dec1d4802880c7 0x72c39b857b11da 0x1b4411981b50026 0xde413586550ab6) (w 0x140c220844b0702 0x1a4408280630f4a 0x1af425a86a70e6a 0x14643a188c709da)))) (q (q (q (w 0x1faa009c0090dce 0x6c368812507aa 0x152c2ad87370d52 0x4c3cc883906f2) (w 0x14643a184ed118e 0x1a9c37384c1096a 0x4400486bd0e7e 0xdf42b2869c8027)) (q (w 0x89c12b80bd10d6 0xdec27b86b506e2 0xd8c31e4029865e 0x1afc2608029002a) (w 0x18e1cc88ec8053 0x13ec01481550d16 0x1842b840298896 0x10c42094061851e))) (q (q (w 0x227c232835f09aa 0x52034c31d06f6 0x1d440aa86b50982 0x1124014806100d2) (w 0xa635f84c109f6 0x1ad43a881550029 0x13041bd878300c3 0x52014c0290d7e)) (q (w 0x5634f86e900e2 0x4c00880290a32 0x4c04086bf0982 0x1ae1b186468053) (w 0x1b22014c0130052 0x1ada030c6bf00c2 0x1afc0308519002a 0xa43ca859700d6))))))) (q (q (q (q (q (q (w 0x56009837b0022 0xa61bd87990055 0x18628c83630c61 0xc7448340298052) (w 0x1aa038c29108d2 0x4400980150052 0x125430a888e8023 0x17bc2c685c90782)) (q (w 0xcfc14c84e30bf2 0x4e25984c10116 0x200200ac09b006d 0x26c0434029824a) (w 0x1f8c476866d070e 0x17b43ea80290e6e 0x13b425984c109c6 0x228c13586d10f56))) (q (q (w 0x18ec35387350d22 0xe5c00a40298e7e 0x264219866d002b 0x1a440e384f70116) (w 0x1b9c31d87350966 0x4401487430a32 0xd3a014c0090e7e 0x129c31d80838116)) (q (w 0x186a049c2491072 0x6540cd847f063e 0x16cc3bd859104fa 0x494139866d01b2) (w 0x215c00d87370da2 0x8b43a9855b08ce 0x231c3cc87a506f2 0x24c37385190e86)))) (q (q (q (w 0x1a9c32a8029088a 0x4404680090e7e 0xa0413c87888053 0x189c073839e8127) (w 0x7dc48c8015012f 0x1f0427788810502 0x112404984070966 0x24e1bd82491066)) (q (w 0x1c006879b0cd1 0x24c31e40998016 0xdec44080090f42 0x220432380290022) (w 0x7a049c0110052 0xd7c05b8005010a 0x1a448c832f06e2 0x13b446387030176))) (q (q (w 0xd8c10f864b0496 0x1840f2837b011a 0x7e04980290022 0xd8c325826b0c5d) (w 0x7c030837b05ca 0x7e04980290022 0x1024083829d078d 0xa400f806a80d3)) (q (w 0x1294038833e803f 0x76419d885480e3 0x1114172889100e2 0x7c036848909de) (w 0x46014837b0022 0x1b4200fc15b0375 0x1eac12f84050aca 0x1af439a81a70cda))))) (q (q (q (q (w 0x1c62f9856c8053 0xa639f863b0052 0x156c18f80210bf5 0x3d42248085011e) (w 0x1ef428287ed09de 0x82401f80530f82 0x56c014808d0492 0xb7a010c1af00e2)) (q (w 0x54368402982b6 0x1d0c3da80290127 0x57c234801f02c2 0x6bc39a84b302b6) (w 0x19b41bf83790ab6 0xacc38b401f834e 0x1cd41f984050f6a 0xd2441488008157))) (q (q (w 0x2c6155848b0faa 0x150c166832909d5 0x81c04a85d7086a 0x29c0fa811f03a6) (w 0xb1c14e829b0086 0x2c42cf82ab0586 0x115c408819e8087 0x1304021830d08fe)) (q (w 0x139c1ef8717072e 0x140439b849b094e 0x54368877d014a 0x12cc39c86fd0682) (w 0x1d0c0d3866d05ee 0xa34076861b0df6 0x7c2f98215035e 0xde42ad80ab0e6a)))) (q (q (q (w 0x2431d81af06fe 0x19b41778092803f 0x7c3d380530e86 0xde41bf855b0156) (w 0x12cc00881af0042 0x7e004873f0e6a 0x138c2fc858d0061 0x860da84b30982)) (q (w 0xc639a84050f51 0x1af413586d10042 0x127a010c6f90e6a 0x12cc0098037070e) (w 0x224423387830882 0x14425e40138df2 0x1cd420287b50e2e 0x27c368809b0026))) (q (q (w 0x8410782511122 0x4e39a846f0df2 0x10ac22e819f0e2d 0x112c000847d0bba) (w 0x58c39b8129024e 0x9b447687eb1006 0x1ec33682730752 0x6d4420861500fa)) (q (w 0x13b426086fd08de 0x8cc3a1846505ee 0x1f542fc854d0b1a 0x6c43940018bda) (w 0x4271402184d6 0x130435e80210da2 0x63a186e70966 0x12540dc842d04f9)))))) (q (q (q (q (q (w 0x1eec30a822d0202 0x16542c685c903f2 0x17e42f783870726 0x12cc26084e3006e) (w 0x26c107888302fe 0x94404f86d101b2 0xbdc01880010116 0xe041bc86550ab6)) (q (w 0x1cd437e846f0026 0x18ec3a188c70dce 0x4400f86e70a32 0x156a000c0090e7e) (w 0x64009c37906fe 0x200c3418162803f 0x111425184f1021a 0x1a0c2f94021884a))) (q (q (w 0x88c4014031835e 0x14643a1846508fa 0x8441c80310dce 0x42228425003e) (w 0x600880090e7e 0xeba00fc5110055 0x12bc26f841b025e 0xc1db81c50572)) (q (w 0xa6415383c1000a 0x8b40e68079067e 0xcbc27f85030882 0x57c1bd82d309de) (w 0x26412780908007 0xdec1518007001a 0xc8423f403186c6 0xc8c00180310892)))) (q (q (q (w 0xd7c0124003835e 0x13fc2578475023a 0x961bd84ef065e 0x18da018c35f0061) (w 0x3ec215863f033e 0xef426f80250062 0xc22b8463031e 0x17b42a685c90faa)) (q (w 0x6d417a85f90bde 0xd8c0d78341002a 0x141c1bd807102be 0x198a001c1e50d7e) (w 0xdec038801504ca 0xc132866e804b 0xdec0388025002a 0xd8c31740038d7e))) (q (q (w 0xdec03880290006 0x13bc13f85028007 0x56c3a2846d1126 0xd04202835f07e6) (w 0x6bc1f980fb06f6 0x1c400183630c7a 0x44000801f06f6 0x5429487448007)) (q (w 0x26419182930966 0x23c14785e90016 0x13bc2248193010a 0x20cc12f87ed0936) (w 0xc12482090f82 0x7c1bd8071035e 0x52001c0110002 0x18bc31e80970966))))) (q (q (q (q (w 0x11a424083f304be 0x1c400f8003063a 0x440d7837b0012 0xd8c323800106c6) (w 0x9cc31340038002 0x89c2c681630c2a 0x138c19783710bf2 0x1e5437c84051232)) (q (w 0x192c31e8637118e 0x1afc260837b06c6 0x56040835f036a 0x192c31786f904d5) (w 0x5600a836306f6 0x2dc00280850a71 0x17aa002c32f06e2 0xa8c005800d0116))) (q (q (w 0x231c05d8005000e 0xb94448815f011a 0x541af802b06f6 0x1594313400580c2) (w 0x6c202862f003a 0x192c31e86370f2a 0x561bd83630c5a 0x64418580230575)) (q (w 0xe7405d83b501e6 0x11a418e82d9059e 0x106c32582e51122 0x22440d184690902) (w 0xd8c172831d0682 0xd7c1bd8015011a 0x4035800500c2 0x62001c0030022)))) (q (q (q (w 0xdec001806d0042 0x1b9a000c0110002 0x178a001c7431166 0x161c2a387cd015a) (w 0xe1c33687810136 0x1354235860304d2 0x4140da804d0e6e 0x1d0c13186d10982)) (q (w 0x1672002c73f0a2a 0x56c0ba863b0116 0x1af412487a508a6 0x237432a84f7000a) (w 0x4c1bf87350386 0x1d0c44c86e70006 0x1cfc000873d0a2a 0x9a433640038012))) (q (q (w 0x9a42b2866c800b 0x1b9c13186d10386 0x1cf428a87431132 0x46004873f0002) (w 0x4435e803f0c75 0x226437380030d4e 0x2124004873f0002 0x226428a86e70e86)) (q (w 0x4004873f0e7a 0x191429786308007 0xc000851106c6 0x191428a864a8023) (w 0x4001801106c6 0x1c2000c00300d6 0xda431d40038052 0xd8400480010023)))))))) (q (q (q (q (q (q (q (w 0x106415940018002 0x4e045833e8013 0xf2c0ba887108a5 0x1d7c40287a50c52) (w 0xf409a4015891a 0x13e200cc3e907ce 0xd4c31c401b8ffe 0x141200ec3630002)) (q (w 0x1cca00fc44b049a 0x8639682630a2a 0x1cbc010837b0005 0xe1a983610002) (w 0x22ba010c4d70c05 0xf432640238002 0x218c1a440258872 0x1aea014c48b0cf6))) (q (q (w 0xff4271402b8002 0xd4c025855a8063 0xb7416882d704f2 0x1454386403788de) (w 0x10e1b0855a807b 0xb4416b835b087d 0x184a01ec03d05ba 0xb5c01e85b70736)) (q (w 0xd5c38682dd05a2 0x9a413180a08097 0xd44296855b06ba 0x135c1ab870d0096) (w 0xdc436803d0b6e 0xb4416b829305ba 0x149c0214037852a 0x42d585210d0a)))) (q (q (q (w 0xb4416b80370332 0x43b7403785ba 0x10e47f8636807b 0x402184b10c91) (w 0x43b940438982 0x13629387728097 0x132029c0350ee1 0x14ac3a1404d8002)) (q (w 0xd5c39983610096 0xaac02f404b8dee 0x1dca030c4cd024a 0xd64325406d8a46) (w 0x4036874280e3 0x1c4399805306c6 0x99c11e40538c96 0x1c61b4862c80db))) (q (q (w 0x148c363407b8d8a 0x10e401282b880fb 0x23628b86bc8103 0x82048c5310d6d) (w 0x1b0c010c465074a 0x24e28b852d0d92 0x1be07681b100dd 0xd5c1a9808d0d89)) (q (w 0x1f2c0c98602811b 0x86c324409589da 0x148432240978d66 0x21604281e08133) (w 0x1fc201bc0370b85 0x1334195409f8666 0xc625f80308143 0x17a030c3ff00c1))))) (q (q (q (q (w 0xfec3ab405f8992 0x26432440a58e46 0x18e27980628133 0x2ae391840f0d65) (w 0x1aca044c0890985 0x9a444d40ad8002 0x111c0dd40b18cee 0x1bd2059c1af0ab2)) (q (w 0xd843a0803f00ca 0xd8c3a04065841e 0x1bd405bc531016b 0xfa032c0650ede) (w 0x1d3a032c06506c6 0x1dcc2f88025090a 0x2ee1d985170b7a 0x17dc1a5848709c5))) (q (q (w 0x20f42cf85a50916 0x2ec1b980130532 0x152429687570ed6 0x12b40de86db0f92) (w 0x4e33b838f0982 0x145c1a281250815 0x2ee15582c70b3e 0x16ac009828303b9)) (q (w 0x18842ba80d50156 0xd9c39186b301da 0x4e1b1874101ca 0xeec016805707ad) (w 0x21a016c2a5022e 0xb7c02bc6db0f92 0xa0c26140bd8226 0x2a4016874f017a)))) (q (q (q (w 0xe3c03286b301da 0xd8c3a080e50cee 0x14b4241876a805b 0xc9442983cd079e) (w 0xa2c16c82d306de 0x77c41082270172 0xcc40e080770b52 0x2ec3ab802d0026)) (q (w 0x15d433b8047071e 0x71c07680e50c42 0x1c8c1b187410d66 0x4e03283670156) (w 0xb6296866b0ed5 0x4e1b187410026 0x4c023c3690edd 0xd8c3a0802d014e))) (q (q (w 0x8bc22d4013808e 0x1dba023c4b50fd2 0x82c10986f50a62 0x2dc3b74065816a) (w 0x3a4016407786d2 0x22c03b86f50026 0x1cc41b4876f016a 0x1ea009c06506b2)) (q (w 0x3c459402d8a46 0x1b2401686c70126 0x1a2007c07b011a 0x7cc040402d8926) (w 0xac007809080cb 0x1af403e80710d8a 0x18b41b180710d8a 0xae1b4872e801f)))))) (q (q (q (q (q (w 0x18e2034c20b0f7d 0x1de393807186c6 0xed203dc72d0a5a 0x1a4007407d873a) (w 0xeec208801880d3 0x1cc200cc4d508be 0x14c429186e50b8e 0x1c603d80710e4e)) (q (w 0x1c4399851700ed 0x1de124800e80e3 0x78a03dc0130c91 0x99434a86c1022a) (w 0x2461d287b0811b 0x4da049c4e10f25 0x432440a7831a 0x1e7c42d81e28157))) (q (q (w 0x1ca205ac2490f4a 0x22205bc4c1097e 0x98c3a140898226 0x2ee00080708173) (w 0x192205ec0010e4d 0x1f6422a40bf86d2 0x134420b89088183 0x2160e080848187)) (q (w 0xd5c3a1804d0e65 0x86440a404d86c2 0x12c13c804d0eda 0x27415683488097) (w 0x138429587a2809b 0x40cb409d8272 0x4e4270809d012e 0x25c1b0863a812f)))) (q (q (q (w 0x4204bc41f0436 0x276293801186c2 0x42062c5130095 0x1ddc0d540c78a26) (w 0x32e29386488193 0x27432280650189 0xaf41b480010c92 0x1922032c0110682)) (q (w 0x2761b48001018e 0xedc22086a10b0d 0x34c22f847d0b9a 0x18c404e804b0ef2) (w 0x432484b70812 0x19431e800f020a 0x12e04b83690c56 0x12c032c5270c89))) (q (q (w 0xda400086490022 0x12c20b80648097 0xda400086490022 0x12c06180648097) (w 0xda431880010c92 0xda43c8855f0022 0x12c29580108097 0x12e045800e8023)) (q (w 0x1924032c0010abd 0x3a008c3690022 0x2294281408b8422 0x1acc27687e10042) (w 0x1ac429685230d5e 0x148c0564097802e 0x5c35880970d4a 0x1e7431540978d6a))))) (q (q (q (q (w 0x14c428b869f012e 0x241a033c0670d4e 0x5c358409788ce 0x82c007401780ce) (w 0x276085800e80cf 0x3a056c1db001d 0x91400740c383ba 0x31e0f0800e818b)) (q (w 0x3a067c1e3001d 0x824007408f811e 0x34e0fd800e81a3 0x3a06ac1bd001d) (w 0x45400740d7837e 0x3763a9800e81b3 0x3a06fc75f001d 0xe9c00740e19146))) (q (q (w 0x39e3d3800e81c7 0x3a01fc03f001d 0x1c1400740f3833a 0x16602c800e81eb) (w 0x3a07bc7e7001d 0x20c00740f98f72 0x5600a800e8107 0x3a07dc4c3001d)) (q (w 0x4c00740fd8bca 0x1ee03d800e8027 0x3a046c08d001d 0x2240074085810a) (w 0x2d605a800e8113 0xfba007c0c9001d 0x3262658125117a 0x1dba081c0010025)))) (q (q (q (w 0x21a2082c0010a56 0x16343ea81e9092a 0x1a2083c5f90bda 0xe84286410981da) (w 0x74a085c4d709e6 0x41a086c09b071e 0xaa083c1250996 0x44631c810f80e2)) (q (w 0x1b9a057c523015d 0x148c32441138a4a 0x163c0518740822b 0x2ec1b381148147) (w 0xd9c1af863b06aa 0x45e05e81a0822b 0x1e4a08cc0230ee1 0x46208dc115057a))) (q (q (w 0x149c01e411d84c6 0x1da2090c73f023f 0x236c397411f823e 0x85400b41238e42) (w 0x19428b8646824f 0x98c32580030c76 0x1924131882c8007 0x144c31d41298006)) (q (w 0x98c325812906c2 0x18da001c0030c92 0x1f42094c3fb022a 0xac31c412f842a) (w 0x43e1ac810e8057 0x5a05ac0e70169 0x314044413182ae 0xa3406b87488113))))))) (q (q (q (q (q (q (w 0x394433828c8277 0x19c04680fb00ce 0x22434a403f807e 0x129c061403f807e) (w 0x36404e842e8113 0x44079836b0376 0x3ec02c810f0242 0x249c1f7408d88de)) (q (w 0x115c22f8755024a 0xbfc1b383248187 0x486286847f0a6a 0x2743a680170186) (w 0x26c0dd80d902ea 0x5a436c8109034a 0xd0401f86750ed2 0x19c04480f9021e))) (q (q (w 0x6cc04680fb00b2 0xfe04180d501ae 0xfa046c2ff0649 0x32439b403f86d2) (w 0x148c39a40c38da2 0x39c29180128193 0x115c22f80c3007e 0x27400b80c90366)) (q (w 0x39c00981bb01b2 0x16401f808301aa 0x6ec0ba812101f6 0x1a408481a501ca) (w 0x22407c810f0682 0x35c07d805900ce 0x2bc00940698106 0x19c0dd80d9016a)))) (q (q (q (w 0x1a401f80fb00b2 0x4c000810e807f 0x1a6287873e80b3 0x1a2041c13b0105) (w 0x40c01f80530a26 0x1d0a01fc369021e 0x3bc041406980d2 0xfe03380fb007e)) (q (w 0x19e01f80c50375 0x1dc2034c36900d1 0x1a41b485130a46 0xd8c01f80770026) (w 0x11fa009c04b00ce 0xde4005403f888e 0xbf4240404b86fe 0x10e422f80810ef2))) (q (q (w 0x43c31d40678822 0x4c31d40698682 0x4439f84050aca 0x1a439382690cda) (w 0x4ba03bc2630da2 0x21c00b863b00a2 0x1b44393866d0136 0x117c23e817504c6)) (q (w 0x1064008873f0376 0x23b40348269070e 0x1de4004855b09e6 0x2603b87170d02) (w 0x2439a80b30031 0x162a004c26704c6 0xe3c3c0809b0e56 0x1de29185fa8033))))) (q (q (q (q (w 0xda040c0010bc1 0x17ea01bc5ab0b8e 0x16dc2d5801d0a2e 0xd5c040401d806e) (w 0xb5c16e801d0d0a 0x1c3200ec5ab05a2 0x42d540378a62 0x17ec1ab80368103)) (q (w 0x178400e859b06a6 0x10ac00b401d8102 0x2060008544806f 0x8a041c01305a9) (w 0x10a400b40238a2e 0x22604e8016810f 0x5a04ec1af002d 0x106c00b40af884a))) (q (q (w 0x2d610280168167 0x5a061c0d1002d 0x14400b404f809e 0x326096801680a3) (w 0x5a068c133002d 0x53c00b408b8116 0x3660a6801681af 0x4d200bc151002d)) (q (w 0x4e421740e58272 0x1b6093806c81cf 0x7600e836300ed 0x1de06a80d301f9) (w 0x17ac00e83690e19 0x138c05d8714803b 0xfc407280b281a7 0x23b422f84a307ce)))) (q (q (q (w 0x441b4863e81ab 0x3be13186d881cb 0x149439e80090dcd 0x8043e340098a42) (w 0x2f4004874081f3 0x3ee226847e8013 0xda439f8341022d 0x1d0c1a0800881fb)) (q (w 0x261b4873f01fa 0x7aa05cc0fd0171 0x17e42c681b50982 0x4c1b4873f05ea) (w 0x40c04d80048207 0x3f43a180b90da2 0x2439b87ab07f6 0x1d0408983690e7e))) (q (q (w 0xd041b4873f017a 0x2604387ce800b 0x1c9c05cc0050c75 0x25a034c069017b) (w 0x18a427f80dd05ce 0x25204bc4ed0892 0x2284463886d0742 0x25206ec02109ae)) (q (w 0x3f626b83a106f2 0x340dd8379003d 0x8400e80dd118e 0x3f44638006803f) (w 0x4038801f0042 0x2a00fc0690a62 0x231c02580950742 0x1c400f802109ae)))))) (q (q (q (q (q (w 0x2240dd401f8002 0x58c04481308097 0x192201cc0c90072 0x3fc16d40c986b2) (w 0x1ec155838f01bb 0x1c8c1fd80c90222 0x148c44d88790236 0x5d401d801680f7)) (q (w 0x34426d847d121e 0x1d5c22f80250166 0x226c291809d00f6 0xe3c1318056802f) (w 0x943a781110077 0x9643c80c9019a 0x20a02bc5230161 0xaac1c783fd01ba))) (q (q (w 0x46c39180c90222 0x5c02b80250eae 0x7c44d85230a2e 0xaac083401780d2) (w 0x9408d8722804b 0xff401882630db6 0xec33b4031896a 0x46c033874f04d2)) (q (w 0x44404180310eae 0x148c00f889b0a2e 0x7c29180c900d2 0x46c052403180d2) (w 0x30c02580ce8077 0x16c3e680468097 0x1e0400c858700ba 0x1c3c08083590222)))) (q (q (q (w 0x9a433b80db0ec2 0x3b4310806d0cba 0x27413186db051a 0x248406a4019824e) (w 0x162c01d854309aa 0x1f241c787810aca 0x1c2023c6db0cee 0x9a4023805786b2)) (q (w 0x226c131852304ce 0x5f4175847e808f 0x144046405b889a 0x36202ec1310902) (w 0x17405980a70152 0x64023850b00b6 0xa3407682630376 0x49c28b8083002e))) (q (q (w 0x226c018809d0c92 0x6600f80690a46 0x169416382ab00ad 0x98c36d82f50bee) (w 0x226c020804f0aea 0x10629187230eae 0x10406c8263026d 0x99c1f980b3006e)) (q (w 0xde44d809d024e 0x14422f803b0081 0x5e401b813108fa 0x226c093809d0a46) (w 0x6ea01bc89b0376 0x20c324803702e2 0x6400b80310a2e 0x1a4291801f1136))))) (q (q (q (q (w 0x28c1ac80ba802f 0x145c00b864b002e 0xd64322401780d2 0x5c00cc5630176) (w 0x1c200bc0690a5a 0x7e00b800106a6 0x5a018c353002d 0x1494055403786c6)) (q (w 0x18c40188071006e 0x3c4007403b806e 0xdc00f8098801f 0x34005801c806f) (w 0x16342e64007800e 0x2dc271800b8bf2 0xec25a803100e2 0x34094863e801b))) (q (q (w 0x35a020c01706c6 0x203c28640398072 0xb12023c0550dc2 0xb3421a829d008a) (w 0x167c1c9839500e6 0x67c01481530bae 0x183c31e82ab0772 0x18fc31b86270c4a)) (q (w 0x115c1f980490c82 0x2bc02382e300b6 0x129c017862f0072 0x1e4047801d0366) (w 0x3d40258085015a 0x31404480eb001e 0x6ec12e826904ce 0x2741b180410186)))) (q (q (q (w 0x18cc01b803b002e 0x32007c03100e2 0x3c41b801706c6 0x76009862e801b) (w 0x10a014c03b001a 0x20dc31f8637004a 0x3c00680130052 0x3601d803100e2)) (q (w 0x34a007c32101f5 0x5a41f983630016 0xd4c2bc803f00e2 0x117c0318007063a) (w 0x5c00681bb035a 0x2e01b803b09c2 0x31c142833900f9 0x23b40ba84a7015a))) (q (q (w 0xc741ce80c508fe 0x6b400780070016 0x34031845f0376 0x98c01b803b002e) (w 0x7c418400b8076 0x45400b800b06c6 0x1600287268017 0x8404b810b000d)) (q (w 0x3e1d18006801b 0x18f200bc01d0d95 0x1a00ec6e90026 0x32c322401f86f2) (w 0x231c04840258c76 0x65a014c4d7012a 0x9a442c402f8682 0x8445580288063))))))))) (q (q (q (q (q (q (w 0xde0da81ce8053 0x1cba01cc52b0c75 0x1cba01dc02f0232 0x1cba01ec02f007a) (w 0x1dba01fc02f023e 0xbc39780010062 0xbc08e872e8063 0x6d4092805e8083)) (q (w 0x19c06081308087 0x11604e80b308be 0x6ac03781770375 0xc3418a861f01da) (w 0x48c24585b90766 0x11639080450eaa 0x1244059845f0035 0x122c091834b0eaa))) (q (q (w 0xecc2dd85b90c02 0x98c30f8169062a 0x36c01d8045009e 0x12e427b864706ee) (w 0x19d41c78721013a 0x6e017872f0062 0x464022c09d00d9 0xbc397801b0cb6)) (q (w 0xd9c323401b8c8e 0x1e1401f801b008f 0x6e01e86f30c8e 0x19c3a680750bc5) (w 0x1cbc0da80610eaa 0x3ba025c721005e 0x1c8415583ff0086 0x3ba021c02f0e5e)))) (q (q (q (w 0x19d401187710096 0x11c017872f0062 0x6e379801b007e 0x1b62011c0310de5) (w 0xbc397809b0082 0x6c37980230cea 0x8e1c788a68037 0x1341a5802d00fd)) (q (w 0x17242a180370142 0x7ac2c3858b0f9a 0x10c3aa80670e9a 0x8c13486750136) (w 0x3e436c8169036a 0x196c074803f008a 0xec01e84b90472 0x191c017872f0e42))) (q (q (w 0x41408d801b0de6 0x1cfa00dc02f0e5e 0x20200dc01b00d6 0x92011c01b005e) (w 0x96011801b06d2 0x9601283610035 0x6d403083690091 0x134c05a84e4805b)) (q (w 0x254232801e8063 0x7e46384cf0a7a 0x144c01bc081017d 0xee017801b006a) (w 0xc61b480310c5d 0x3a01fc7a30011 0xe1c0958627004e 0xbc01588c7003e))))) (q (q (q (q (w 0x1922007c01b004a 0xc4007801f8a56 0xaac01f808706d2 0x6c012803b01ca) (w 0xb2007c02f0056 0xac00d80e504d2 0x18ba012c631005e 0xda431880250006)) (q (w 0xe007801b0076 0xc1b48023003d 0x2f2001c7930036 0xbc001800f86c2) (w 0x164001c00b0036 0x7e005803c8037 0x6c324402386ae 0x8c01b801e8037))) (q (q (w 0x8e0058646803f 0x12012c00b0de5 0x7c1b183410a56 0x65c00180130de6) (w 0x18ea002c0230016 0xd5c00240278066 0x14ac05e402d8222 0xb41a0801f06c2)) (q (w 0x3cc09f402f800a 0x7c2108513006a 0xc60018005005e 0x7c01885270ad5) (w 0x3c002401f800a 0x3e00f802d0682 0x38200fc00301bd 0xc07140318006)))) (q (q (q (w 0xd600180f28067 0x202201bc00301ed 0xc00a403b8006 0xf6001808a802b) (w 0x1da009c0030025 0xc00e403f8006 0x36001800c803b 0x1cfa001c003002d)) (q (w 0x141c1a340178016 0x4c0114041802e 0xd5c020c0410047 0x6a020c0410a8a) (w 0x10e02080010a26 0x102022c36501cd 0xd8c020c0430172 0x199a021c00b0c8e))) (q (q (w 0x10a023c6270026 0x191a020c04106c2 0x2c021c6f30026 0x1da401487708093) (w 0x2c025c0410056 0x27a026c01b0002 0x231c2858007006e 0x1e26b800d0042)) (q (w 0x5a006c0310e75 0xa41a987690a66 0x2c3b8872f0ede 0xcc00340218082) (w 0x1dbc0008020800f 0x14ac00b40018016 0x629580008043 0x191c0008363002d)))))) (q (q (q (q (w 0xa61b480018016 0x9a018c0410c96 0xf4004827906c2 0x601480310002) (w 0x19437a40278092 0x1bc42938001004e 0x9c01e86f70012 0xd8402080010dce)) (q (w 0x1040294029804e 0x2400986448063 0xa40138031007a 0x4293803a8013) (w 0x18ec02080290026 0xd8400480290026 0x24c0264001804e 0x2401080248013))) (q (q (w 0x1eaa004c0930046 0x18da009c0090762 0x26004801306be 0x6a009c0811189) (w 0x14ac00d40238042 0x5c082804b004b 0x1c012401786d2 0x18fc092810d0056)) (q (w 0x189c3238011077a 0x5c31e863b0c5e 0x1e007800104f2 0x3400d83690041) (w 0x1c006801b0072 0x1e01880090016 0xfc1b4801f0045 0x191c00a8024801b)))) (q (q (q (w 0x1c005800d0c76 0x9a402340078062 0x18c4092855f021a 0x10c1b480e50c76) (w 0x24001801d0016 0x3c00080070062 0x10c131813e8007 0xc400180070016)) (q (w 0xc00c873c8007 0x1c1b48768800f 0x2142001c0030c8a 0xc003c00b06c6) (w 0x11bc00986e68007 0x1401683410006 0xd2003c007005e 0x44001846f008a))) (w 0x40078005000e 0x62 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h28 h64 h81 h95 h106 h108 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1426,Z2658,Z3874⟩,⟨Z488,(R u95 Z1634 95),(R Z2910 u128 128),Z3987⟩,⟨Z883,(R u101 Z1987 101),(R (R Z3206 u122 122) u128 128),Z4088⟩,⟨(R u21 Z1130 21),(R u106 Z2374 106),Z3569,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1467 21),Z2684,Z3916⟩,⟨Z559,Z1750,(R u121 Z2938 121),Z4021⟩,⟨Z941,Z2051,(R u64 Z3275 64),Z4111⟩,⟨Z1213,Z2420,Z3654,Z1213⟩⟩,⟨⟨Z141,Z1533,Z2753,(R Z3934 u12 12)⟩,⟨Z683,Z1822,(R u57 Z3002 57),Z4045⟩,⟨(R Z1014 u28 28),Z2170,Z3327,Z4139⟩,⟨(R u121 Z1271 121),Z2562,Z3762,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z323 u5 5),(R u95 Z1585 95),Z2838,Z3963⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),Z3052,Z4066⟩,⟨(R u85 Z1068 85),(R u108 (R u106 Z2261 106) 108),Z3508,Z4158⟩,⟨(R Z1339 u122 122),Z2618,Z3823,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1431,Z2663,Z3883⟩,⟨Z499,Z1643,(R u57 Z2918 57),Z3997⟩,⟨Z901,(R u101 Z2000 101),(R Z3237 u31 31),Z4096⟩,⟨(R u85 Z1156 85),Z2383,Z3577,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u95 (R u85 Z1484 85) 95),Z2691,(R Z3920 u12 12)⟩,⟨(R u108 Z609 108),Z1765,(R u121 Z2942 121),Z4026⟩,⟨Z956,(R u57 Z2076 57),(R u64 Z3279 64),Z4126⟩,⟨Z1221,Z2428,Z3668,Z1221⟩⟩,⟨⟨Z173,Z1539,Z2793,(R Z3938 u12 12)⟩,⟨Z714,(R Z1844 u44 44),(R u57 Z3013 57),Z4049⟩,⟨Z1026,(R Z2192 u44 44),Z3335,Z4143⟩,⟨(R Z1309 u28 28),Z2567,Z3776,(R Z1309 u28 28)⟩⟩,⟨⟨Z402,(R u95 Z1589 95),Z2842,Z3968⟩,⟨Z815,(R u101 Z1934 101),(R u57 Z3124 57),Z4071⟩,⟨(R u21 Z1080 21),(R u108 (R u106 Z2265 106) 108),Z3515,Z4162⟩,⟨(R (R Z1363 u28 28) u31 31),Z2642,Z3841,(R (R Z1363 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨Z35,Z1435,Z2674,Z3896⟩,⟨Z506,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z4006⟩,⟨Z924,Z2026,(R u64 Z3266 64),Z4100⟩,⟨(R u95 (R u85 Z1169 85) 95),Z2392,Z3614,(R u95 (R u85 Z1169 85) 95)⟩⟩,⟨⟨(R u1 Z92 1),Z1511,Z2697,(R Z3925 u12 12)⟩,⟨Z619,Z1785,(R u57 Z2947 57),Z4031⟩,⟨Z971,(R u121 (R u106 Z2100 106) 121),(R u64 Z3283 64),Z4131⟩,⟨Z1228,Z2435,Z3721,Z1228⟩⟩,⟨⟨Z187,Z1544,Z2797,Z3945⟩,⟨(R Z749 u31 31),(R u101 Z1890 101),(R u121 Z3027 121),Z4056⟩,⟨Z1038,Z2222,Z3388,Z4147⟩,⟨(R Z1314 u28 28),(R Z2588 u122 122),Z3784,(R Z1314 u28 28)⟩⟩,⟨⟨(R u1 Z408 1),(R u95 Z1598 95),(R u64 Z2861 64),Z3974⟩,⟨Z823,(R u101 Z1938 101),(R u121 Z3138 121),Z4075⟩,⟨(R u85 Z1107 85),Z2325,Z3522,Z4166⟩,⟨(R Z1367 u31 31),Z2646,Z3860,(R Z1367 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1439,Z2679,Z3903⟩,⟨Z530,Z1712,(R u57 Z2929 57),Z4015⟩,⟨(R Z930 u81 81),Z2031,(R u64 Z3271 64),Z4106⟩,⟨Z1193,Z2411,Z3635,Z1193⟩⟩,⟨⟨(R u65 Z117 65),Z1519,(R u101 (R u85 Z2736 85) 101),(R Z3930 u12 12)⟩,⟨(R Z668 u69 69),Z1813,(R u57 Z2953 57),Z4037⟩,⟨Z989,(R u108 (R u106 Z2156 106) 108),Z3319,Z4135⟩,⟨(R u57 Z1248 57),(R u57 Z2490 57),Z3758,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z298 u69 69),(R u95 Z1580 95),Z2823,Z3954⟩,⟨Z780,(R u101 Z1895 101),(R u121 Z3038 121),Z4062⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 (R u106 Z2253 106) 108),Z3456,Z4153⟩,⟨Z1331,(R Z2593 u122 122),Z3792,Z1331⟩⟩,⟨⟨Z459,Z1606,Z2898,Z3980⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),Z3183,Z4080⟩,⟨(R u85 Z1111 85),(R u106 Z2361 106),Z3547,(R u85 Z1111 85)⟩,⟨Z1422,Z2651,Z3864,Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1427,Z2660,Z3875⟩,⟨(R u106 Z492 106),(R u95 Z1635 95),(R Z2911 u128 128),Z3989⟩,⟨Z894,(R u101 Z1995 101),(R (R Z3207 u122 122) u128 128),Z4091⟩,⟨(R u21 Z1132 21),Z2375,Z3570,(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u95 (R u85 Z1475 85) 95),Z2685,Z3917⟩,⟨Z564,(R u106 Z1755 106),(R u121 Z2939 121),Z4022⟩,⟨Z944,Z2054,(R u64 Z3276 64),Z4112⟩,⟨Z1215,Z2424,Z3656,Z1215⟩⟩,⟨⟨Z148,Z1536,Z2777,(R Z3935 u12 12)⟩,⟨Z694,(R Z1839 u44 44),(R u57 Z3003 57),Z4046⟩,⟨(R Z1015 u28 28),Z2183,Z3328,Z4140⟩,⟨(R u121 Z1274 121),Z2563,Z3763,(R u121 Z1274 121)⟩⟩,⟨⟨Z333,(R u95 Z1586 95),Z2839,Z3964⟩,⟨Z793,Z1905,(R (R Z3076 u28 28) u44 44),Z4067⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 (R u106 Z2262 106) 108),Z3509,Z4159⟩,⟨(R Z1340 u122 122),Z2630,Z3825,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1432,Z2664,Z3885⟩,⟨(R u106 Z501 106),Z1646,(R u57 Z2921 57),Z3999⟩,⟨Z920,Z2009,(R u95 Z3257 95),Z4097⟩,⟨(R u95 (R u85 Z1157 85) 95),Z2387,Z3578,(R u95 (R u85 Z1157 85) 95)⟩⟩,⟨⟨(R u65 Z71 65),(R u95 (R u85 Z1487 85) 95),Z2692,(R Z3922 u12 12)⟩,⟨(R u108 Z610 108),Z1773,(R u121 Z2943 121),Z4027⟩,⟨Z957,(R u57 Z2080 57),(R u64 Z3280 64),Z4128⟩,⟨Z1222,Z2430,Z3670,Z1222⟩⟩,⟨⟨Z175,Z1540,Z2794,(R Z3939 u12 12)⟩,⟨Z723,(R u108 Z1855 108),(R u57 Z3014 57),Z4050⟩,⟨Z1030,(R Z2193 u44 44),Z3337,Z4144⟩,⟨(R Z1310 u28 28),Z2580,Z3780,(R Z1310 u28 28)⟩⟩,⟨⟨Z403,(R u95 Z1592 95),Z2849,Z3971⟩,⟨Z819,(R u101 Z1935 101),Z3129,Z4072⟩,⟨(R u85 Z1103 85),(R u108 Z2269 108),Z3517,Z4163⟩,⟨(R (R Z1364 u28 28) u31 31),Z2643,Z3854,(R (R Z1364 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1436,Z2675,Z3897⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4009⟩,⟨Z926,Z2028,(R u64 Z3267 64),Z4101⟩,⟨(R u95 (R u85 Z1170 85) 95),Z2395,Z3615,(R u95 (R u85 Z1170 85) 95)⟩⟩,⟨⟨(R u1 Z101 1),Z1512,(R u37 (R u21 Z2710 21) 37),(R Z3926 u12 12)⟩,⟨Z621,Z1797,(R u57 Z2948 57),Z4032⟩,⟨Z972,(R u121 Z2102 121),(R u64 Z3284 64),Z4132⟩,⟨Z1235,(R Z2457 u44 44),Z3722,Z1235⟩⟩,⟨⟨Z264,Z1545,Z2802,Z3946⟩,⟨Z772,(R u101 Z1891 101),(R u121 Z3029 121),Z4058⟩,⟨Z1039,(R u108 (R u106 Z2250 106) 108),Z3390,Z4149⟩,⟨Z1317,(R Z2589 u122 122),Z3787,Z1317⟩⟩,⟨⟨Z429,(R u95 Z1599 95),(R u64 Z2874 64),Z3977⟩,⟨Z824,(R u101 Z1939 101),(R u121 Z3143 121),Z4076⟩,⟨(R u85 Z1108 85),Z2329,Z3524,Z4167⟩,⟨(R u95 Z1372 95),Z2647,Z3861,(R u95 Z1372 95)⟩⟩⟩,⟨⟨⟨Z61,Z1440,Z2680,Z3909⟩,⟨Z531,Z1724,(R u121 Z2935 121),Z4017⟩,⟨(R Z932 u81 81),Z2043,(R u64 Z3272 64),Z4107⟩,⟨Z1199,Z2414,Z3639,Z1199⟩⟩,⟨⟨(R u65 Z118 65),Z1527,(R u101 (R u85 Z2742 85) 101),(R Z3931 u12 12)⟩,⟨(R Z669 u69 69),Z1815,(R u57 Z2955 57),Z4040⟩,⟨(R Z1011 u28 28),(R u108 (R u106 Z2158 106) 108),Z3321,Z4136⟩,⟨(R u57 Z1251 57),(R u121 Z2516 121),Z3759,(R u57 Z1251 57)⟩⟩,⟨⟨Z305,(R u95 Z1582 95),Z2829,Z3958⟩,⟨Z781,(R u101 Z1896 101),(R u121 Z3039 121),Z4063⟩,⟨(R u85 Z1060 85),(R u108 Z2255 108),Z3465,Z4155⟩,⟨(R Z1336 u122 122),Z2594,Z3813,(R Z1336 u122 122)⟩⟩,⟨⟨Z465,(R u64 Z1621 64),(R Z2906 u128 128),Z3981⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1971 37),Z3193,Z4084⟩,⟨(R u85 Z1112 85),(R u106 Z2367 106),Z3563,(R u85 Z1112 85)⟩,⟨Z1423,Z2655,Z3866,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1429,Z2661,Z3880⟩,⟨(R u106 Z495 106),(R u95 Z1638 95),(R u57 Z2914 57),Z3990⟩,⟨Z898,(R u101 Z1996 101),(R (R Z3210 u122 122) u128 128),Z4092⟩,⟨(R u21 Z1133 21),Z2379,Z3572,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1478 85),Z2686,(R Z3918 u12 12)⟩,⟨Z596,(R u106 Z1758 106),(R u121 Z2940 121),Z4024⟩,⟨Z945,Z2059,(R u64 Z3277 64),Z4113⟩,⟨Z1217,Z2425,Z3658,Z1217⟩⟩,⟨⟨Z154,Z1537,Z2790,(R Z3936 u12 12)⟩,⟨Z697,(R Z1842 u44 44),(R u57 Z3010 57),Z4047⟩,⟨Z1016,Z2188,Z3329,Z4141⟩,⟨(R Z1282 u81 81),Z2564,Z3764,(R Z1282 u81 81)⟩⟩,⟨⟨Z344,(R u95 Z1587 95),Z2840,Z3965⟩,⟨Z809,(R u37 Z1911 37),(R (R Z3100 u122 122) u128 128),Z4069⟩,⟨Z1076,(R u108 (R u106 Z2263 106) 108),Z3510,Z4160⟩,⟨Z1341,Z2639,Z3830,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1433,Z2665,Z3886⟩,⟨(R u106 Z504 106),(R Z1658 u128 128),(R u57 Z2922 57),Z4001⟩,⟨Z922,Z2011,(R Z3258 u128 128),Z4098⟩,⟨(R u95 (R u85 Z1166 85) 95),Z2388,Z3579,(R u95 (R u85 Z1166 85) 95)⟩⟩,⟨⟨Z87,Z1500,Z2694,(R Z3923 u12 12)⟩,⟨(R u108 Z611 108),Z1774,(R u121 Z2944 121),Z4029⟩,⟨Z968,(R u57 Z2083 57),(R u64 Z3281 64),Z4129⟩,⟨Z1223,Z2431,Z3716,Z1223⟩⟩,⟨⟨Z181,Z1541,Z2795,Z3940⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57),Z4052⟩,⟨Z1036,(R Z2194 u44 44),Z3339,Z4145⟩,⟨(R Z1311 u28 28),Z2583,Z3782,(R Z1311 u28 28)⟩⟩,⟨⟨Z404,(R u95 Z1595 95),Z2850,Z3972⟩,⟨Z820,(R u101 Z1936 101),(R u121 Z3132 121),Z4073⟩,⟨(R u85 Z1104 85),(R u108 Z2274 108),Z3519,Z4164⟩,⟨(R Z1365 u28 28),Z2644,Z3858,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1437,Z2677,Z3898⟩,⟨Z525,(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z4011⟩,⟨Z927,Z2029,(R u64 Z3269 64),Z4102⟩,⟨Z1182,Z2400,Z3619,Z1182⟩⟩,⟨⟨(R u1 Z102 1),Z1514,(R u37 (R u21 Z2716 21) 37),(R Z3927 u12 12)⟩,⟨Z622,Z1810,(R u57 Z2950 57),Z4033⟩,⟨(R Z983 u81 81),(R u108 (R u106 Z2144 106) 108),Z3317,Z4133⟩,⟨(R u57 Z1239 57),(R Z2485 u128 128),Z3724,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z295 u69 69),Z1546,Z2804,Z3952⟩,⟨Z777,(R u101 Z1892 101),(R u121 Z3036 121),Z4060⟩,⟨Z1040,(R u108 (R u106 Z2251 106) 108),Z3408,Z4151⟩,⟨Z1319,(R Z2591 u122 122),Z3789,Z1319⟩⟩,⟨⟨(R u65 Z440 65),(R u95 Z1600 95),Z2886,Z3978⟩,⟨Z825,(R u101 Z1941 101),(R u121 Z3144 121),Z4077⟩,⟨(R u85 Z1109 85),Z2344,Z3525,(R u85 Z1109 85)⟩,⟨Z1391,Z2649,Z3862,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1441,Z2681,Z3911⟩,⟨Z532,Z1728,(R u121 Z2936 121),Z4018⟩,⟨(R Z934 u81 81),Z2045,(R u64 Z3273 64),Z4109⟩,⟨Z1200,Z2416,Z3641,Z1200⟩⟩,⟨⟨(R u65 Z130 65),Z1529,(R u101 (R u85 Z2745 85) 101),(R Z3932 u12 12)⟩,⟨Z671,Z1818,Z2999,Z4041⟩,⟨Z1012,(R u106 Z2161 106),Z3322,Z4137⟩,⟨(R u121 Z1265 121),(R Z2537 u81 81),Z3760,(R u121 Z1265 121)⟩⟩,⟨⟨Z308,(R u95 Z1583 95),Z2830,Z3959⟩,⟨Z786,(R u101 Z1898 101),(R u121 Z3040 121),Z4064⟩,⟨(R u85 Z1062 85),(R u108 Z2256 108),Z3467,Z4156⟩,⟨(R Z1337 u122 122),Z2615,Z3820,(R Z1337 u122 122)⟩⟩,⟨⟨Z476,(R (R Z1627 u28 28) u31 31),(R Z2907 u128 128),Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),Z3204,Z4085⟩,⟨Z1128,Z2371,Z3564,Z1128⟩,⟨Z1424,Z2656,Z3868,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1430,Z2662,Z3881⟩,⟨(R u106 Z498 106),(R u95 Z1640 95),(R u57 Z2917 57),Z3993⟩,⟨Z899,(R u101 Z1999 101),Z3211,Z4095⟩,⟨(R u21 Z1145 21),Z2382,Z3574,(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1481 85),Z2690,(R Z3919 u12 12)⟩,⟨(R u108 Z598 108),Z1761,(R u121 Z2941 121),Z4025⟩,⟨Z954,Z2064,(R u64 Z3278 64),Z4124⟩,⟨Z1219,Z2427,Z3665,Z1219⟩⟩,⟨⟨Z160,Z1538,Z2792,(R Z3937 u12 12)⟩,⟨Z709,(R Z1843 u44 44),(R u57 Z3011 57),Z4048⟩,⟨Z1020,(R Z2191 u44 44),Z3331,Z4142⟩,⟨Z1288,Z2565,Z3775,Z1288⟩⟩,⟨⟨Z400,(R u95 Z1588 95),Z2841,Z3966⟩,⟨Z813,(R u101 Z1933 101),Z3105,Z4070⟩,⟨(R u21 Z1079 21),(R u108 (R u106 Z2264 106) 108),Z3512,Z4161⟩,⟨(R (R Z1362 u28 28) u31 31),Z2641,Z3833,(R (R Z1362 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1434,Z2667,(R Z3895 u12 12)⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z4003⟩,⟨Z923,Z2022,(R u64 Z3265 64),Z4099⟩,⟨(R u85 Z1168 85),Z2389,Z3613,(R u85 Z1168 85)⟩⟩,⟨⟨Z88,Z1506,Z2696,(R Z3924 u12 12)⟩,⟨Z612,Z1782,(R (R u121 Z2945 121) u122 122),Z4030⟩,⟨Z969,(R u121 (R u106 Z2096 106) 121),(R u64 Z3282 64),Z4130⟩,⟨Z1226,Z2433,Z3718,Z1226⟩⟩,⟨⟨Z184,Z1542,Z2796,Z3943⟩,⟨(R Z747 u31 31),(R u101 Z1889 101),(R u121 Z3026 121),Z4055⟩,⟨Z1037,(R Z2195 u44 44),Z3341,Z4146⟩,⟨(R Z1312 u28 28),Z2586,Z3783,(R Z1312 u28 28)⟩⟩,⟨⟨Z405,(R u95 Z1597 95),Z2859,Z3973⟩,⟨Z822,(R u101 Z1937 101),(R u121 Z3137 121),Z4074⟩,⟨(R u85 Z1106 85),(R u101 Z2311 101),Z3521,Z4165⟩,⟨(R (R Z1366 u28 28) u31 31),Z2645,Z3859,(R (R Z1366 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1438,Z2678,Z3900⟩,⟨Z528,(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z4013⟩,⟨Z929,Z2030,(R u64 Z3270 64),Z4105⟩,⟨Z1187,Z2401,Z3620,Z1187⟩⟩,⟨⟨(R u1 Z103 1),Z1517,(R u37 (R u21 Z2720 21) 37),(R Z3928 u12 12)⟩,⟨(R Z665 u69 69),Z1812,(R u57 Z2951 57),Z4035⟩,⟨(R Z988 u81 81),(R u108 (R u106 Z2154 106) 108),Z3318,Z4134⟩,⟨(R u57 Z1245 57),Z2488,Z3756,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z297 u69 69),Z1547,Z2806,Z3953⟩,⟨Z779,(R u101 Z1894 101),(R u121 Z3037 121),Z4061⟩,⟨Z1041,(R u108 (R u106 Z2252 106) 108),Z3412,Z4152⟩,⟨Z1326,(R Z2592 u122 122),Z3791,Z1326⟩⟩,⟨⟨Z455,(R u95 Z1605 95),Z2897,Z3979⟩,⟨Z826,Z1958,Z3158,Z4078⟩,⟨(R u85 Z1110 85),Z2345,Z3545,(R u85 Z1110 85)⟩,⟨Z1421,Z2650,Z3863,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1445,Z2682,Z3915⟩,⟨Z543,(R Z1734 u42 42),(R u121 Z2937 121),Z4019⟩,⟨Z936,Z2047,(R u64 Z3274 64),Z4110⟩,⟨Z1205,Z2417,Z3652,Z1205⟩⟩,⟨⟨Z139,Z1530,(R u101 (R u85 Z2746 85) 101),(R Z3933 u12 12)⟩,⟨Z677,Z1819,(R u57 Z3001 57),Z4042⟩,⟨(R Z1013 u28 28),(R (R u106 Z2168 106) u122 122),Z3325,Z4138⟩,⟨(R u121 Z1268 121),Z2541,Z3761,(R u121 Z1268 121)⟩⟩,⟨⟨Z309,(R u95 Z1584 95),Z2837,Z3960⟩,⟨Z787,(R u101 Z1901 101),Z3050,Z4065⟩,⟨(R u85 Z1066 85),(R u108 (R u106 Z2260 106) 108),Z3501,Z4157⟩,⟨(R Z1338 u122 122),Z2616,Z3821,(R Z1338 u122 122)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R u95 Z1633 95),(R Z2909 u128 128),Z3985⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),(R (R Z3205 u122 122) u128 128),Z4086⟩,⟨Z1129,(R u106 Z2372 106),Z3568,Z1129⟩,⟨Z1425,Z2657,Z3870,Z1425⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
