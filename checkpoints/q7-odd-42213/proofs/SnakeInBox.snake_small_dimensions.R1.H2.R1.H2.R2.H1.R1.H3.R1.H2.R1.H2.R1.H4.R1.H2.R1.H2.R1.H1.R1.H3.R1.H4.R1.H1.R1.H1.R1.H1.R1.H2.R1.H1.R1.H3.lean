import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1872449 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 53332555816989) (lf 125354929586206) (lf 141838207991812)) (node (lf 53328528777241) (lf 66527500509225) (lf 138551887888456) (lf 53328528777241)) (node (lf 136901614280857) (lf 70927023841345) (lf 136901614280857) (lf 136901614280857)) (node (lf 1695949) (lf 3375457) (lf 1695949) (lf 1695949))) (node (node (lf 15944596496403) (lf 53332690034775) (lf 2080894) (lf 15944596496403)) (node (lf 30239321546759) (lf 1957999) (lf 136354475212896) (lf 30239321546759)) (node (lf 35738356211743) (lf 3482023) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709085573321) (lf 3506553) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 30238650343447) (lf 12986944728738600452128) (lf 116560312827956) (lf 30238650343447)) (node (lf 35737416605737) (lf 991285) (lf 35737416605737) (lf 35737416605737)) (node (lf 11806492703664571285536) (lf 3424553) (lf 11806492703664571285536) (lf 11806492703664571285536)) (node (lf 990910679573102740) (lf 1245208) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 1261025489527668744) (lf 1892455) (lf 138550679928886) (lf 1261025489527668744)) (node (lf 1396149973036613654) (lf 16980599003) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 56630151028807) (lf 3227975) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904298930391) (lf 98966515908636) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 40133852209159) (lf 68725987057693) (lf 1376296) (lf 40133852209159)) (node (lf 53330676293657) (lf 136904835915977) (lf 125358553464916) (lf 53330676293657)) (node (lf 7084382990303170461848) (lf 70926889590849) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5436448837) (lf 3539297) (lf 5436448837) (lf 5436448837))) (node (node (lf 46731190542357) (lf 53332690001951) (lf 109962437656616) (lf 46731190542357)) (node (lf 26940786647049) (lf 17114718415) (lf 138553766936676) (lf 26940786647049)) (node (lf 69823216705591) (lf 3244301) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206729) (lf 3359103) (lf 15101206729) (lf 15101206729))) (node (node (lf 47832447000599) (lf 1013431976714764496) (lf 126455917625396) (lf 47832447000599)) (node (lf 105564995911824) (lf 827477) (lf 105564995911824) (lf 105564995911824)) (node (lf 46734412161093) (lf 3309867) (lf 46734412161093) (lf 46734412161093)) (node (lf 188022327394326) (lf 105563317338136) (lf 188022327394326) (lf 188022327394326))) (node (node (lf 7969822190145161576584) (lf 130857454854342) (lf 117660629778496) (lf 7969822190145161576584)) (node (lf 106115288719541) (lf 139105000063196) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211393167559) (lf 3490121) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904298930389) (lf 116558702215196) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 22541666230281) (lf 123709890928845) (lf 1638472) (lf 22541666230281)) (node (lf 123705863954585) (lf 15638241449) (lf 139652204838996) (lf 123705863954585)) (node (lf 68723839311901) (lf 3187075) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449731143) (lf 3309933) (lf 7449731143) (lf 7449731143))) (node (node (lf 117108525703317) (lf 123710025195735) (lf 125355600674856) (lf 117108525703317)) (node (lf 127555698294953) (lf 130857723101360) (lf 139654620758136) (lf 127555698294953)) (node (lf 139650863194294) (lf 3424537) (lf 139650863194294) (lf 139650863194294)) (node (lf 1744981) (lf 3539327) (lf 1744981) (lf 1744981))) (node (node (lf 118208171548823) (lf 1013430876934635680) (lf 105565330604086) (lf 118208171548823)) (node (lf 103366442524820) (lf 206716776947816) (lf 103366442524820) (lf 103366442524820)) (node (lf 125908377215173) (lf 3473719) (lf 125908377215173) (lf 125908377215173)) (node (lf 999917878962176150) (lf 123155503644696) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 103914654638229) (lf 1908841) (lf 136352327729216) (lf 103914654638229)) (node (lf 136902151184567) (lf 1720445434923434078) (lf 136902151184567) (lf 136902151184567)) (node (lf 1646665) (lf 3342667) (lf 1646665) (lf 1646665)) (node (lf 136903762026649) (lf 136349911810076) (lf 136903762026649) (lf 136903762026649)))) (node (node (node (lf 9887797121270329483268) (lf 139103322218653) (lf 1867876) (lf 9887797121270329483268)) (node (lf 123708011454617) (lf 16712016041) (lf 136353804124246) (lf 123708011454617)) (node (lf 139100905971869) (lf 3293443) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040845519) (lf 3252619) (lf 16040845519) (lf 16040845519))) (node (node (lf 116558702772373) (lf 122609976598687) (lf 139649252048936) (lf 116558702772373)) (node (lf 4228243495) (lf 2048210) (lf 4228243495) (lf 4228243495)) (node (lf 70922862567473) (lf 3391773) (lf 70922862567473) (lf 70922862567473)) (node (lf 121510330671253) (lf 100065222246416) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1253401) (lf 129757943210180) (lf 123157516910646) (lf 1253401)) (node (lf 34638307581975) (lf 16711876792) (lf 34638307581975) (lf 34638307581975)) (node (lf 125358554284229) (lf 3440961) (lf 125358554284229) (lf 125358554284229)) (node (lf 119311441764553) (lf 138548666662936) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1318945) (lf 66527500754985) (lf 123158724870216) (lf 1318945)) (node (lf 106115288703129) (lf 140204511707358) (lf 106115288703129) (lf 106115288703129)) (node (lf 128106595147913) (lf 3473751) (lf 128106595147913) (lf 128106595147913)) (node (lf 136903761928345) (lf 100066161770526) (lf 136903761928345) (lf 136903761928345))))) (node (node (node (node (lf 4764803079) (lf 68725987057749) (lf 126454441230366) (lf 4764803079)) (node (lf 53330676293661) (lf 15638257893) (lf 139651399532616) (lf 53330676293661)) (node (lf 136902151184553) (lf 70927023808609) (lf 136902151184553) (lf 136902151184553)) (node (lf 1794253) (lf 3440993) (lf 1794253) (lf 1794253))) (node (node (lf 46730922074131) (lf 69825498701915) (lf 98967321215016) (lf 46730922074131)) (node (lf 56628540153895) (lf 1648378493358686254) (lf 139653010145376) (lf 56628540153895)) (node (lf 69823350956087) (lf 3514795) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101206735) (lf 3539321) (lf 15101206735) (lf 15101206735))) (node (node (lf 47830836387863) (lf 12987084341976450695200) (lf 117659824472116) (lf 47830836387863)) (node (lf 35737416572945) (lf 1024101) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115691421857) (lf 3457321) (lf 106115691421857) (lf 106115691421857)) (node (lf 1761367) (lf 92369177608216) (lf 1761367) (lf 1761367))) (node (node (lf 88520954929301) (lf 61029808136231) (lf 139650191573046) (lf 88520954929301)) (node (lf 12752191671) (lf 17114816731) (lf 12752191671) (lf 12752191671)) (node (lf 56630687899719) (lf 3375433) (lf 56630687899719) (lf 56630687899719)) (node (lf 136903762043081) (lf 100066027552796) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 40134925950983) (lf 123709890978005) (lf 1474612) (lf 40134925950983)) (node (lf 123705863954589) (lf 136904835915945) (lf 126458065109076) (lf 123705863954589)) (node (lf 1548349) (lf 70926889394241) (lf 1548349) (lf 1548349)) (node (lf 6241755205) (lf 3539301) (lf 6241755205) (lf 6241755205))) (node (node (lf 46730922074117) (lf 69825498701903) (lf 116559507521576) (lf 46730922074117)) (node (lf 10920940888539839889416) (lf 140203773452495) (lf 139653278580836) (lf 10920940888539839889416)) (node (lf 106115691372703) (lf 3178773) (lf 106115691372703) (lf 106115691372703)) (node (lf 14027399313) (lf 3383707) (lf 14027399313) (lf 14027399313))) (node (node (lf 47832446984211) (lf 1013431976714764448) (lf 136351522422836) (lf 47832446984211)) (node (lf 1482805) (lf 827445) (lf 1482805) (lf 1482805)) (node (lf 55530505183301) (lf 3326251) (lf 55530505183301) (lf 55530505183301)) (node (lf 1540282755446259734) (lf 109961363914776) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 14631010459) (lf 15973810407) (lf 123158187999296) (lf 14631010459)) (node (lf 101717107974297) (lf 139105000063164) (lf 101717107974297) (lf 101717107974297)) (node (lf 117661570236615) (lf 3539273) (lf 117661570236615) (lf 117661570236615)) (node (lf 123709622493337) (lf 117658213859356) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 40133852274697) (lf 139103322218709) (lf 1736788) (lf 40133852274697)) (node (lf 123705863954577) (lf 136904835899593) (lf 123159664394326) (lf 123705863954577)) (node (lf 106115557138589) (lf 3195139) (lf 106115557138589) (lf 106115557138589)) (node (lf 14966989007) (lf 3244399) (lf 14966989007) (lf 14966989007))) (node (node (lf 117110136316053) (lf 123710025162959) (lf 126455112319016) (lf 117110136316053)) (node (lf 127555161366664) (lf 130857454665904) (lf 139654889193596) (lf 127555161366664)) (node (lf 139650863194270) (lf 3473689) (lf 139650863194270) (lf 139650863194270)) (node (lf 1531274456545656852) (lf 83572547584016) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 118209782161559) (lf 1876069) (lf 109963377180726) (lf 118209782161559)) (node (lf 12349513876) (lf 136904835801273) (lf 12349513876) (lf 12349513876)) (node (lf 125908377247941) (lf 3506487) (lf 125908377247941) (lf 125908377247941)) (node (lf 972895731106496662) (lf 125354526933016) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 121508719763613) (lf 57731273498697) (lf 138551351017536) (lf 121508719763613)) (node (lf 136901614297257) (lf 1720445434923434046) (lf 136901614297257) (lf 136901614297257)) (node (lf 12101532526851584983048) (lf 3391829) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 136904298930377) (lf 138548935098396) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 97317584773257) (lf 139103053717709) (lf 1884262) (lf 97317584773257)) (node (lf 55528357437477) (lf 1639378441399271468) (lf 138552827412566) (lf 55528357437477)) (node (lf 138551351550108) (lf 3326211) (lf 138551351550108) (lf 138551351550108)) (node (lf 1712209) (lf 3375481) (lf 1712209) (lf 1712209))) (node (node (lf 1237015) (lf 140202699579551) (lf 100067638165556) (lf 1237015)) (node (lf 7449600047) (lf 1024121) (lf 7449600047) (lf 7449600047)) (node (lf 11806492703664705601584) (lf 3359007) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 990910679573217476) (lf 109960827043856) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 1261025489527685140) (lf 15839592677) (lf 125356540198966) (lf 1261025489527685140)) (node (lf 170428463505446) (lf 136904768684216) (lf 170428463505446) (lf 170428463505446)) (node (lf 125358554316997) (lf 3506497) (lf 125358554316997) (lf 125358554316997)) (node (lf 136903762043093) (lf 139648178307096) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 18144022470681) (lf 57731273269289) (lf 125357748158536) (lf 18144022470681)) (node (lf 136902151184565) (lf 140204511707326) (lf 136902151184565) (lf 136902151184565)) (node (lf 8560262142083443769540) (lf 3490135) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8265118743802991411352) (lf 109961766567966) (lf 8265118743802991411352) (lf 8265118743802991411352))))) (node (node (node (node (lf 1122313) (lf 53332555767837) (lf 136350046027806) (lf 1122313)) (node (lf 35736342700049) (lf 136904835916005) (lf 117661971955796) (lf 35736342700049)) (node (lf 136902151184537) (lf 70927023808577) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794255) (lf 3490145) (lf 1794255) (lf 1794255))) (node (node (lf 15944596496389) (lf 53332690001999) (lf 100066832859176) (lf 15944596496389)) (node (lf 10847144907794660253702) (lf 17114718439) (lf 126459138850916) (lf 10847144907794660253702)) (node (lf 69823350956079) (lf 3547567) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709085556937) (lf 3219847) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 30238247673863) (lf 12987084341976450596896) (lf 123157382692916) (lf 30238247673863)) (node (lf 12953460905) (lf 1024085) (lf 12953460905) (lf 12953460905)) (node (lf 106115557171361) (lf 3506473) (lf 106115557171361) (lf 106115557171361)) (node (lf 188022797295686) (lf 98966247473176) (lf 188022797295686) (lf 188022797295686))) (node (node (lf 119307280507029) (lf 1612349146718330918) (lf 109964048269376) (lf 119307280507029)) (node (lf 104465954168982) (lf 139654890217690) (lf 104465954168982) (lf 104465954168982)) (node (lf 47833655336967) (lf 3424585) (lf 47833655336967) (lf 47833655336967)) (node (lf 136903762043033) (lf 105563585773596) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 22541666164741) (lf 139103322218715) (lf 1490998) (lf 22541666164741)) (node (lf 88521357598865) (lf 16712016101) (lf 136353669906516) (lf 88521357598865)) (node (lf 35738222026781) (lf 70926620958785) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832738501) (lf 3457383) (lf 14832738501) (lf 14832738501))) (node (node (lf 83417800140907063963435012) (lf 69825364451415) (lf 117659019165736) (lf 83417800140907063963435012)) (node (lf 10920940892388331929608) (lf 15906709713) (lf 138553901154406) (lf 10920940892388331929608)) (node (lf 140200551833759) (lf 3375385) (lf 140200551833759) (lf 140200551833759)) (node (lf 14430150867) (lf 3441023) (lf 14430150867) (lf 14430150867))) (node (node (lf 47832447049751) (lf 1013431976714698912) (lf 138550545711156) (lf 47832447049751)) (node (lf 103916265447573) (lf 696373) (lf 103916265447573) (lf 103916265447573)) (node (lf 55530236715013) (lf 3359031) (lf 55530236715013) (lf 55530236715013)) (node (lf 122610110881991) (lf 116558433779736) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 51131384569883) (lf 15571148998) (lf 125357211287616) (lf 51131384569883)) (node (lf 136901614297269) (lf 139104999932092) (lf 136901614297269) (lf 136901614297269)) (node (lf 126457663258823) (lf 3244363) (lf 126457663258823) (lf 126457663258823)) (node (lf 136903762026697) (lf 125354795368476) (lf 136903762026697) (lf 136903762026697)))) (node (node (node (lf 40134926016521) (lf 123709890928797) (lf 1753174) (lf 40134926016521)) (node (lf 123708011454623) (lf 136904835899561) (lf 125358687682646) (lf 123708011454623)) (node (lf 139101174472885) (lf 3227907) (lf 139101174472885) (lf 139101174472885)) (node (lf 14966972615) (lf 3342703) (lf 14966972615) (lf 14966972615))) (node (node (lf 117110136348821) (lf 140202833862871) (lf 136350717116456) (lf 117110136348821)) (node (lf 163831125229612) (lf 129757943038128) (lf 163831125229612) (lf 163831125229612)) (node (lf 1581121) (lf 3490073) (lf 1581121) (lf 1581121)) (node (lf 121510599237829) (lf 1179664) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 100066162573463) (lf 13134568226422339960868) (lf 116560447045686) (lf 100066162573463)) (node (lf 12617949332) (lf 16712007896) (lf 12617949332) (lf 12617949332)) (node (lf 116561924391109) (lf 3522871) (lf 116561924391109) (lf 116561924391109)) (node (lf 999917878962077846) (lf 126454038577176) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 86441664369572614550798358) (lf 57731273498665) (lf 116561655005256) (lf 86441664369572614550798358)) (node (lf 136901614297241) (lf 1720445434923302974) (lf 136901614297241) (lf 136901614297241)) (node (lf 12101532530700077023240) (lf 3359063) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 123709622395033) (lf 1294366) (lf 123709622395033) (lf 123709622395033)))) (node (node (node (lf 1543675923) (lf 139103053717661) (lf 2031736) (lf 1543675923)) (node (lf 55528088969221) (lf 16980484325) (lf 125359358771296) (lf 55528088969221)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735)) (node (lf 53331750412361) (lf 3424633) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 30238247673875) (lf 140202699514015) (lf 105565196386356) (lf 30238247673875)) (node (lf 1450033) (lf 991333) (lf 1450033) (lf 1450033)) (node (lf 11806492703664705601568) (lf 3211559) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 990910679573217428) (lf 116557896908816) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 1261021641035644936) (lf 15571132612) (lf 126456051843126) (lf 1261021641035644936)) (node (lf 170428463505430) (lf 136904768684216) (lf 170428463505430) (lf 170428463505430)) (node (lf 1630279) (lf 3522881) (lf 1630279) (lf 1630279)) (node (lf 119311441764505) (lf 1277980) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 53330676293663) (lf 66527500738601) (lf 126457259802696) (lf 53330676293663)) (node (lf 101716973658265) (lf 140204511576254) (lf 101716973658265) (lf 101716973658265)) (node (lf 8560262142083443769480) (lf 3539287) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1810525) (lf 116558836432926) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 22541666164743) (lf 53332555702301) (lf 138549069316126) (lf 22541666164743)) (node (lf 53328528744465) (lf 16712016103) (lf 123159530176596) (lf 53328528744465)) (node (lf 136901614182553) (lf 70927023611969) (lf 136901614182553) (lf 136901614182553)) (node (lf 14631420108) (lf 3514795) (lf 14631420108) (lf 14631420108))) (node (node (lf 29139004497941) (lf 69825498701911) (lf 105564391079976) (lf 29139004497941)) (node (lf 1384489) (lf 16040911055) (lf 136354743648356) (lf 1384489)) (node (lf 69823350956063) (lf 3383707) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101206733) (lf 3416479) (lf 15101206733) (lf 15101206733))) (node (node (lf 47830433718279) (lf 12987084341976316379168) (lf 125356405981236) (lf 47830433718279)) (node (lf 11879653521) (lf 1024053) (lf 11879653521) (lf 11879653521)) (node (lf 1613893) (lf 3522857) (lf 1613893) (lf 1613893)) (node (lf 188022797295638) (lf 100065759117336) (lf 188022797295638) (lf 188022797295638))) (node (node (lf 101715631349909) (lf 1612345848116068390) (lf 116561118134336) (lf 101715631349909)) (node (lf 12349530262) (lf 2072701) (lf 12349530262) (lf 12349530262)) (node (lf 12027736550504854511622) (lf 3457353) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123709622493385) (lf 109961632350236) (lf 123709622493385) (lf 123709622493385)))) (node (node (node (lf 40133852209157) (lf 139103053766869) (lf 1572928) (lf 40133852209157)) (node (lf 106113677910169) (lf 15638241481) (lf 138552693194836) (lf 106113677910169)) (node (lf 35738221912093) (lf 3162371) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906480325) (lf 3539303) (lf 15906480325) (lf 15906480325))) (node (node (lf 99516339658901) (lf 69825364418591) (lf 123156577386536) (lf 99516339658901)) (node (lf 10920940892388331913224) (lf 130857723298000) (lf 139653412798566) (lf 10920940892388331913224)) (node (lf 105565935550622) (lf 3408153) (lf 105565935550622) (lf 105565935550622)) (node (lf 14698586323) (lf 3506559) (lf 14698586323) (lf 14698586323))) (node (node (lf 47832446984199) (lf 1013431976446263456) (lf 139650057355316) (lf 47832446984199)) (node (lf 12617973941) (lf 2039929) (lf 12617973941) (lf 12617973941)) (node (lf 117111747322053) (lf 3424567) (lf 117111747322053) (lf 117111747322053)) (node (lf 999917878962176198) (lf 117657945423896) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 85837127663781805736230924) (lf 130857454854342) (lf 126456722931776) (lf 85837127663781805736230924)) (node (lf 106115288719513) (lf 139104060407996) (lf 106115288719513) (lf 106115288719513)) (node (lf 126458200178887) (lf 3293515) (lf 126458200178887) (lf 126458200178887)) (node (lf 119311307448473) (lf 126454307012636) (lf 119311307448473) (lf 119311307448473)))) (node (node (node (lf 40134926082057) (lf 139103322218701) (lf 1835104) (lf 40134926082057)) (node (lf 123708011454621) (lf 16712016073) (lf 126458199326806) (lf 123708011454621)) (node (lf 139101174472861) (lf 3252619) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040714439) (lf 3482023) (lf 16040714439) (lf 16040714439))) (node (node (lf 98966516727957) (lf 123710025097375) (lf 138549740404776) (lf 98966516727957)) (node (lf 7315365933) (lf 2056403) (lf 7315365933) (lf 7315365933)) (node (lf 70922862583857) (lf 3522841) (lf 70922862583857) (lf 70922862583857)) (node (lf 119311307415701) (lf 92368640737296) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 117658348617879) (lf 130307766132933) (lf 117659958689846) (lf 117658348617879)) (node (lf 1499191) (lf 16712007864) (lf 1499191) (lf 1499191)) (node (lf 125358017413317) (lf 3375425) (lf 125358017413317) (lf 125358017413317)) (node (lf 123709622509781) (lf 136349643374616) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 8191210140627843104918) (lf 66527500755017) (lf 117661166649416) (lf 8191210140627843104918)) (node (lf 106115288703145) (lf 14093889002892771967038) (lf 106115288703145) (lf 106115288703145)) (node (lf 12101532530700077006856) (lf 3424599) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904298930329) (lf 92369580261406) (lf 136904298930329) (lf 136904298930329)))) (node (node (node (lf 1220629) (lf 1826911) (lf 2064508) (lf 1220629)) (node (lf 30239724216359) (lf 16980484301) (lf 126458870415456) (lf 30239724216359)) (node (lf 69823350956091) (lf 3449251) (lf 69823350956091) (lf 69823350956091)) (node (lf 53331750395977) (lf 3449251) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 47830433718291) (lf 1843297) (lf 109963242962996) (lf 47830433718291)) (node (lf 35737416622121) (lf 991317) (lf 35737416622121) (lf 35737416622121)) (node (lf 11806492703664705503264) (lf 3309863) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 972894631594852500) (lf 86871619387416) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 1261025489527685128) (lf 15839568068) (lf 136351656640566) (lf 1261025489527685128)) (node (lf 170427993604118) (lf 17114833147) (lf 170427993604118) (lf 170427993604118)) (node (lf 47834058006599) (lf 3547567) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622509769) (lf 92369446043676) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 35736342732825) (lf 57731139051561) (lf 136352864600136) (lf 35736342732825)) (node (lf 136901614280873) (lf 140203706269886) (lf 136901614280873) (lf 136901614280873)) (node (lf 181425459019852) (lf 3318163) (lf 181425459019852) (lf 181425459019852)) (node (lf 53332555817045) (lf 117658348077086) (lf 53332555817045) (lf 53332555817045))))))
set_option maxRecDepth 65536 in
private def p1872449 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a25ac1630389 0x72a25bc331073e 0x17c196832706ea 0x12ee1d583748973) (w 0xde4190838d04cd 0xde61d5834c8643 0x12fe06e84bd865a 0x55a260c04900b5)) (q (w 0xb8417481bb053a 0x12ec19644c3835e 0xbd2263c1c7098b 0xc7e1bb831f075a) (w 0x132617482b70379 0x742265c2df05d1 0xeac1d444cd80a2 0x134618f81c6899f))) (q (q (w 0x756119816903a9 0x11c423281ed08cd 0x7e40fb847889a7 0x12840fa847e89ab) (w 0x7cc1e8447f89aa 0x11fe23f83d70796 0x110219cc3a70671 0xbb20f7c43f03de)) (q (w 0xcc0de443f85be 0x101404a847089ab 0xa7426544718942 0x13661d5838089af) (w 0x136e12283a98752 0xdca26ec30d0489 0xa7412c4373874e 0x136626c8374874f)))) (q (q (q (w 0xe1c1c244df838a 0x138619183ae870b 0xbaa271c14f0375 0x48c17a44e585be) (w 0x13a61bc835689cf 0x942275c29705b9 0xa7417744ed8352 0xd241bf836e89df)) (q (w 0xbb2278c0b502fe 0xc741a544f3822a 0x6b40de434b816a 0x13de08c82ec89eb) (w 0x6f2266c23b0999 0x46406844f9843a 0x13ee07f82d681a3 0x111622280990879))) (q (q (w 0xd641cec39f0739 0x2d61a480b489fb 0x71a1a4c21909ed 0xe041bac32706ea) (w 0x105402883f489ef 0x1406073840c89ff 0x11ea274c4e90279 0x3b41e345038586)) (q (w 0x40421d4505878a 0x36a282c50501ea 0xd5c09e45078246 0x48c27480da8a13) (w 0x142e0a8825c89d3 0xd4c191837b0389 0xc8e091822701b6 0xd921bbc39f06ed))))) (q (q (q (q (w 0x5d41b2c383073e 0xb7c17c4175848a 0xeb41cf834e85f3 0xeca1a7c2f501b6) (w 0xe7c1a04015802a 0x71611381c48683 0xc6a1d9c2c507b1 0xe1c1bd431b863a)) (q (w 0xd3a1bdc353063b 0xb341e6450d8246 0x137e26f82428a1f 0xb52288c4d90485) (w 0x76c16a41cd839a 0xdee1bd80de8a27 0xcda1b4c38706d1 0x14560308337864a))) (q (q (w 0x228bc19b048d 0x5ca18ac317062a 0xe5218bc01704fe 0xc941a3434b8696) (w 0xc961928354868f 0x3b406940db81b6 0xe5600b817286ab 0x12aa1b6c36d02fd)) (q (w 0x46406a45198592 0x147614e825a8a37 0xb5a28fc2c908d9 0xe5c1b345218206) (w 0x141a1b3c0610666 0x4fa283c327069a 0x2041f2452386b2 0x12f402f43e58112)))) (q (q (q (w 0xdce1b9832e897b 0xc3e188830f0001 0xd0a188c37b0391 0x14961998343872e) (w 0x1304293c4c50391 0x81412145298092 0x14b6022805e8a57 0x712198c39f0661)) (q (w 0x110a1cfc2270a22 0x4740704511859a 0xfe602183f88a5f 0x2ec151811f0695) (w 0x18205dc2f105ea 0x7b416d434b801e 0x14ce00b805e8a63 0x37a29ac0ed05ad))) (q (q (w 0x912193c327069a 0x12a21a6c1cb09b2 0x14541c444d98596 0xb6a28ac243003e) (w 0x7e416d453783e2 0x14ee0f882d48a73 0x96a29ec1f305a9 0xbd229fc25d031e)) (q (w 0x14da093c22f024e 0x76c16d4537820a 0x2b429280608a83 0x150e14682d68a4b) (w 0xb622a2c1e105b1 0x138417a454783d2 0xa1c16b44e1866a 0x152e142826c8a93)))))) (q (q (q (q (q (w 0x153600b80110775 0x94216dc29305b5 0x116a0d2c217034a 0xe5c1c6454f851a) (w 0x14e0298500871b 0x9b21cbc03b01cd 0x9e423e426d82ba 0xa7417545518502)) (q (w 0x154e01981be85d7 0x39218dc31b0001 0xa7412f40e58266 0xd761af835c8267) (w 0xf4a133c16304cd 0x35c029435f8592 0x155610981bc80a7 0x7522abc25705d1))) (q (q (w 0x9cc13341d583be 0x9ce18c800084cf 0x5fa000c3130001 0xdc40bf431386de) (w 0xc661d5833a82ff 0x219ac3870669 0xe641b04001874a 0x9ce1bf82728677)) (q (w 0x130a189c37f0625 0xc9406e43618306 0x13f409e436f8762 0xafc15e848886e3) (w 0xe1e0d1824886ff 0xe661fd812108a5 0xe9615e82c1088d 0x74a1d5c2a504d5)))) (q (q (q (w 0xdcc0d944c38076 0x6ce102802900c2 0xbf21b9c1db05b1 0xf418a42fd85be) (w 0x156e11182f48ab3 0x2b22aec02500c1 0xd1c19b805f01b2 0x8c022831a81b3)) (q (w 0x157e030805f0056 0x158600680070635 0x88c2ad83a90485 0xf406e41ff83fe) (w 0x274050831b0ac7 0x158c2b080af015a 0x80411182428ac3 0xc941a385608ac7))) (q (q (w 0x159610d84e28ac3 0x15622b3c02104e5 0x133c17a4045808a 0x15a609682fc8ab3) (w 0x18402f801d0635 0xe8a00ec0a9013a 0x8ec20340a9866e 0x45406744078966)) (q (w 0x352074c0e90ad7 0x2a4168456d822a 0x1e003852c8153 0xe82296c2bd0831) (w 0xa94137456f86d2 0x50427e82d084df 0x30405a44fd861a 0xd428d4571817e))))) (q (q (q (q (w 0x15d615e84948ae7 0xd96122836502ed 0x2d22bbc35d0279 0x14b420e4579821e) (w 0x13c408f82f48af7 0xd9e00f836685eb 0x73a25ec4bd01c1 0xb2423d416982d2)) (q (w 0x15f60c6815688f7 0x10422bfc1bd037e 0xdcc2094581802e 0x161616480ed0b07) (w 0x1062254c2c50951 0xb2422a45858b0a 0x16260a381728b0f 0x16162bd85850819))) (q (q (w 0x106a28fc51f08cd 0xbfc08e80e10146 0x144c143816d0552 0x17c1968379039e) (w 0x6b40ed81d10076 0x108409180dc85ff 0xec02f832d06f2 0xbfc0d681db03a2)) (q (w 0x162e14383aa85ff 0xc4a1c7c325071d 0x2aa2c6c22b0446 0xd1c2b08007003a) (w 0x88c1b64007866e 0x1141a7801d8456 0x12f4183814d0296 0x36c1b5414b8246)))) (q (q (q (w 0x48c13f819f02ee 0x2dc27440db8296 0x2741c582550536 0x5fc1c88045000e) (w 0x88c06d858d003a 0x12f4183827f0456 0x48c1a7814b0246 0xbfc2094007860e)) (q (w 0x16142c0840f0af6 0x36e1648418816f 0xca400c40b7816e 0x62425e806f008a) (w 0x30409b8139013a 0x2ac12082430186 0xce41a18383015a 0xf9c19783330662))) (q (q (w 0x7f400f803500c2 0x6b40ed81bb037e 0x145200cc14708ea 0x76c0dd81bf03fa) (w 0x8ec1fe4045835a 0x4dc292406f8922 0x76c0df8045003e 0x48c090806f035a)) (q (w 0x52c03740ab843e 0x144c143816c8273 0x6b40ed81d3032a 0xec02081390297) (w 0x87c00c80ab097a 0x144c23a4019828e 0x6600c827104fe 0x2ae1cc823b0905))))))) (q (q (q (q (q (q (w 0x6e421f82c3080d 0x6b41b9857f019a 0x4e610f804503b6 0x48c090806f0842) (w 0xc5c1b3857e829b 0x4e40e9848302ba 0x62603781ad03b6 0x6560d681db0379)) (q (w 0x65423a82c3000d 0x184121801f03fa 0x624283832d0702 0x53425e803b0082) (w 0x1e2bd8019043e 0xc5c02f815d0985 0x3641a2836b066a 0x9fc0d681db015a))) (q (q (w 0x48409b80ab00de 0x52c03740ab81ae 0x2ac25e803b0082 0x15ec00c8007060e) (w 0x12ac11d8400800f 0xcb200cc1230242 0x15fc00f80610a0e 0x104200823b0956)) (q (w 0x6b40ed8019097a 0x1e2bd80070912 0xa1c257823b0805 0x48c090806f0a26) (w 0xa1c0e6826e8033 0x144a037c4910916 0x2b623e80ab850e 0x4f4121806d07dd)))) (q (q (q (w 0xd641c1803500ea 0xcb4198857f0632 0x144c020828700be 0x76c0d6821f0272) (w 0x1b405584ae80db 0x2ac252406d8032 0xd8a036c06f00da 0xec417b40758ab2)) (q (w 0xe4c02f83370546 0x59c0e9833b0076 0x1d418b40ab82ba 0x9fc1b2819d0156) (w 0x76c02280ad028e 0x104c10f857b035a 0x6404f80a100da 0x1162bd80070146))) (q (q (w 0x15fc00f84e100c1 0x11424481ad03b6 0x28c00c821f00da 0xae200cc57b000e) (w 0xa1c25784ad05be 0xc1c03781ad0a26 0x1c05180190616 0x16142c0840f0af6)) (q (w 0x104a003c0db016e 0x3ec2c1401981b6 0xb24209404581b6 0x15ec022800680db) (w 0x6fc2be8194800f 0xf940d681db006a 0x147a022c37301f6 0xfb2037c0450112))))) (q (q (q (q (w 0x33c08980758592 0x1bc07d84130102 0x1e2bd8007008a 0x107a022c2c908b5) (w 0xcc4291406f8586 0x28614b82d4813f 0x15ec00380ab83c6 0x90c1d482f0800f)) (q (w 0x2de07d82d8815b 0x36614f821b0995 0x14c2003c0070829 0x6e406a4137852e) (w 0x52e16484848273 0x55a020c04107fd 0x79416c414d831e 0x626041852a82cf))) (q (q (w 0xb620cac1a1049d 0x84c0e041a183ee 0x6fe14e82e88373 0x13dc12141c185c2) (w 0x10a413b8432839b 0x8ee16084228447 0x10a2120c28504b1 0xa14135425583c6)) (q (w 0xfc023831a84ef 0xa6e0bf81c7008f 0x6ea17fc29705ad 0xbba18bc1e702a2) (w 0x6a412743198426 0xca602481c8849f 0x16a0d9c0810365 0x20c1cf432f8112)))) (q (q (q (w 0xc1c0c44331840a 0x7ac26a4189844e 0x6a40ef82488667 0x6b40ee84cc8673) (w 0xd0e2b781728677 0x7421a2c11705dd 0x4140b341d183b6 0xd8e18084e6868f)) (q (w 0xb521b2c28705a9 0xdae0f08367851a 0xb5a1b9c1a704a1 0x87c1244295852a) (w 0xa7414f81568717 0xc8e05183228723 0x15921ccc0a30621 0x13e20ecc1ad03b2))) (q (q (w 0x48c09d40318062 0xea608082d88277 0xc7a1fec4db05ed 0xc7e1138123060e) (w 0xb5a1ffc10505b1 0x464277440181f6 0xb7c08c82ea880f 0x10fe041813c8847)) (q (w 0x13d2248c16d039d 0xb62256c03303ba 0x84c0dd44bd83e2 0x132e01980d28987) (w 0x5ee0bd819702dd 0x372266c1e905a9 0x90a26ac3790092 0x8442714243861a)))))) (q (q (q (q (q (w 0x138611381c689b7 0x1522271c2870801 0x3b416c44e781da 0x87c15082f889d3) (w 0x13de008806089eb 0x9961a8838d04c9 0x3fc1a8c29905ad 0xdee1bd81c6871b)) (q (w 0x12f20b3c10102cd 0x89c28644f98202 0x9ac0cb816a8a0f 0x2860f680a0832f) (w 0x6820fac1f509d9 0xc1c28344ed81ea 0x64e0c982508a0f 0x14360d481e704a1))) (q (q (w 0x155226ec19b09b9 0x74228ac1ad03ae 0xcc20941d1835a 0x147e14485388067) (w 0x14721b0c20f06c1 0x942b34523851a 0x86610c84068a4b 0xf2a111c5510445)) (q (w 0xb5a00ac54d002a 0x63c17740f381e6 0x1742628328880f 0x1316024801702c6) (w 0x16a079c29901e5 0x12402e44c7898e 0x14c60b181c88a57 0x99e133838f01bd)))) (q (q (q (w 0xb6187832b0059 0x71a187c0f90995 0x92a195c04d045e 0x13c01641938326) (w 0x130a016c0490096 0x8b4178404f83ae 0xf5c0ee8498845b 0x76c0f883ce871f)) (q (w 0x7941e6438f871e 0xa3c285454d890a 0xa8c18a83928a17 0x12d40e2819102ca) (w 0xb3c1c7854c8323 0xa8e2bb83b0838b 0x101a1c7c049098d 0xa0c1354393831a))) (q (q (w 0x99e0518266880f 0x1722a6c2cb0831 0x6b42484551866e 0x12e02581c68923) (w 0x1566113831f0395 0x4ea2b0c0eb0995 0x6b4027413b860a 0x12d625d84b4809f)) (q (w 0x33c069802f0235 0x159e044813e8acb 0x124091836f05ed 0x98c1a7456f844e) (w 0x48c2b782270ab2 0xdbc1b142638092 0x16a1a7c1230092 0x3040574363807a))))) (q (q (q (q (w 0x62c123409b8136 0x2d20bbc19f02ee 0xb420c5c125023e 0x3ac068436f86e2) (w 0xa0c137402f805e 0x9be152840681a3 0x2e0b2800b02e5 0x1064210826f0835)) (q (w 0x9be08883de82cb 0x39a1b8c291074d 0x2e4052405780ae 0x8c015831a814b) (w 0x2e60d1824c8047 0x93620583550839 0xca2145c28b05ad 0x8dc05c43218642))) (q (q (w 0x89c18f81c6846f 0xa74148825a86ab 0x101e15f841c874f 0x15441be456f86a2) (w 0x154608e80dc86fb 0x12722bbc04906a9 0xb24253457d8592 0x27e04f805e8b03)) (q (w 0x102c2b780ff080d 0x16060df85808adf 0x93a2b7c2cd0add 0x15a4258424f83e6) (w 0x8a4202821f044e 0xa1c14684a48453 0x114c149845a880b 0xbec0cc82fc8ad3)))) (q (q (q (w 0x7e420842fb85be 0x7e416d458387fe 0x1016164840485b7 0x102a2c2c1150815) (w 0x21c27b458f859a 0xdea25bc4b7010f 0x71a1bdc0490146 0x5742a544f786fa)) (q (w 0x164e144853c8b23 0x102a1bec37d0a61 0x722298c54901f6 0x17419684bb0b22) (w 0x15aa02ec049002e 0x4ac07141c981f6 0x8bc03d84c68257 0x72420540438086))) (q (q (w 0x14f2117c2cd00f7 0x8bc20742938526 0x111e1668446845f 0x96a225c2cd0895) (w 0x10622cac29d0506 0x9c4204827d0a3a 0xafc117841c84fb 0x99613280de845f)) (q (w 0x9f207bc0f70ad5 0xb242234597814e 0x91425b83b4888f 0xaba0cdc19b0356) (w 0x148c22344b78542 0x58c19144478896 0x112e044838e8647 0x98a248c1db0921)))))))) (q (q (q (q (q (q (q (w 0x139c2234263860e 0x147e080851e89cf 0x14620d0c1010341 0x164429445998b16) (w 0x147c25183db0112 0x8bc23184830b26 0x14aa294c58b0b32 0x4042a4452b802e)) (q (w 0x1644194459987b6 0x146402e85988653 0x10242c5852908c6 0x15a02ec44709ce) (w 0x35c126850100ca 0x32c16c80e3025a 0x150c28c406581da 0x70c0768065025b))) (q (q (w 0x7e41d4424d888e 0xcb2280c3db09cf 0x128a193c32f064e 0x28c02483270526) (w 0x140428c8483045e 0x4042a143278906 0x146426283db0947 0x12bc21c8463064e)) (q (w 0xbf41bc8550864f 0xcbc231c21f065a 0x124117849f0896 0xbf41bc852e898b) (w 0xcbc17ec21f065a 0xcbe024822f0896 0x1241bd84f504c9 0xcbc20b42658146)))) (q (q (q (w 0x1292197c4c50146 0x11f414983798592 0x99413a841886f7 0x130417e838e84cb) (w 0x99414983e700fe 0xcbc1a4837b0146 0x103416f822f0092 0xb2421842658782)) (q (w 0xc9c132840885fb 0x996223805d049a 0x7e4197c54308f5 0x111c132810105b2) (w 0xb5c164854e83f3 0x14ac23184f684cb 0xd2620680170092 0xf0408085430831))) (q (q (w 0x102419383490592 0x111c02e824d03f2 0x3b417f847a80bb 0xbfa0fcc0ed0a86) (w 0x7e4223424d81da 0x66c25b80ac83f3 0x46414e84ef03fa 0x89c04482c908b6)) (q (w 0xee20cdc22f060e 0x21c14e82af0356 0x2b41c482a1066e 0x66c1f182050312) (w 0x224164856908b6 0x8bc183822708a6 0xb242b482d6810f 0x21e06580870a0a))))) (q (q (q (q (w 0x21c22c82930089 0x164c2be408788a6 0x626117804906aa 0x6240cdc2890a39) (w 0xd542be4189810e 0x87c12742058092 0xc7426081c700f2 0x28c0708353066a)) (q (w 0x124117812306f2 0x105a070c22f040a 0xa4c117804906aa 0x1044043818901c2) (w 0xb240cd83d281c3 0x40429c41898a3e 0x141c23f82d48337 0xa5c0cd83d50146))) (q (q (w 0x21c0708189045e 0x21e223805d03f2 0x21c1e58101065d 0x111c02e81f901c2) (w 0xd5429e842e810f 0xa5c29a84250092 0x139c1e140e1845e 0x111c043842901c2)) (q (w 0x101429a408780ba 0x3841cb837c81c3 0x148c02240e181da 0x14aa070c01701c2) (w 0x3840918049097e 0xc1c19840e1845e 0x58c164849d07da 0xb640fd802f06f2)))) (q (q (q (w 0x5c42a1822f0386 0x150c02285490362 0xbe07080cb0a0a 0x1414276854306bd) (w 0x99401780e10196 0xbe07080cb0a0a 0xf44191836507a9 0x6260b881c303f6)) (q (w 0x101416483230939 0x4042a1822f05ae 0x38411781b10312 0x6841af402f805e) (w 0xbe29180e1005e 0xbc16485230861 0x15bc223805d010e 0x1760bd82ae805f))) (q (q (w 0x16a017c02f0839 0x934223405b80fe 0xac0168044810f 0x15dc206402b8052) (w 0x8bc20b84210782 0x21404f402d810e 0x99c25740118022 0xd5421c84830956)) (q (w 0x148c1b2802b008a 0xf1a015c22f0196 0xf2c1e183db0312 0x7ec274822f0056) (w 0x127a015c1c30362 0x148c1b2849d04ce 0x10bc22c804908f2 0x7ec274802b07a2)))))) (q (q (q (q (q (w 0x6c40e1802d088e 0x139c223402b805e 0x7c069402d8056 0x7c0698446810b) (w 0x21e01580f5005e 0xde204fc1010259 0x8bc022847b0646 0xbf408085430a92)) (q (w 0x11604f81010a86 0x11408085430af9 0xac0168447010e 0xa41ee402b883a) (w 0x36c211802d8782 0xae0158447005e 0xbc01581010109 0x9aa015c41d088e))) (q (q (w 0x1d2022c2850556 0x68428d835f0052 0x111c015802f003e 0xbc10c802c8053) (w 0x128c01484470056 0x15aa014c4470052 0xa420e402b81f2 0x159c26a83568053)) (q (w 0xa62b78028805b 0xa2017c12309a1 0xeac2104029857e 0x21616584a680eb) (w 0x102a043c4cf0175 0x2ee20c809f8596 0x165405d40db8a46 0x38607885468177)))) (q (q (q (w 0x5c14080a900c1 0x3d6160843a8153 0x103a096c2c10879 0x874209417b8112) (w 0xb041e2418987ba 0x68616584888337 0x15e20e3c2c10815 0x4ac02b410d821a)) (q (w 0x4ae150826a80af 0x7e6113804906e9 0x81619684bb09c1 0x61a10cc2c10839) (w 0x4940c8421d82a6 0x67414d822d0ab6 0x3cc2064191844e 0x5dc0c88244845b))) (q (q (w 0x6461138369070a 0xd92117c1e9082d 0x47c2b8424d83d2 0x99602483f8849f) (w 0xbe2133c28700e9 0xa4209423d847a 0xd840d3818684d7 0x7d40d3c2510326)) (q (w 0x130a0fac1eb0426 0x7c41b2428982ae 0x83c0d781ba8537 0x18425a832c8557) (w 0x1614175852c855f 0xc0c210821905be 0xbe615e846c85d7 0xbae18682eb081d))))) (q (q (q (q (w 0x107209cc13904bd 0x6bc15c42eb85d6 0x40c14a41af830e 0x8f6154823c852b) (w 0x15a17ec1070979 0x148c2a642ff81e2 0x36e06d82ea863b 0x872191c10306a1)) (q (w 0xc9e0df837105c2 0xa9c0da81c10439 0xd9414e82770482 0x7060b18398836b) (w 0x1022120c4f90781 0x104412080490382 0x162c20d41c18142 0x19420641c18382))) (q (q (w 0x1960e082cf0386 0xbac06d81c18842 0x7260e4840e854f 0x36c17582a7060e) (w 0xa9c1c680da854f 0xb0422740db85d6 0xbae04c81f4854f 0x84c0a2850d034d)) (q (w 0x6ee15b81ba834f 0x68c05c81990561 0x6660e3841c8173 0x71e10984d7054d) (w 0x108206dc0db082d 0xcbe10982a789ae 0x4541978305081d 0x84c0cc857b09de)))) (q (q (q (w 0x72a0ccc41d01b6 0x72e0b184bb072e 0xc82198c52700bd 0x58c19043498146) (w 0x2640c943538146 0x58c198409983d6 0xa7c15b82888663 0x69c14fc31905da)) (q (w 0xadc26141a78426 0xd7e066829e86ab 0x536264814d0371 0x84c1af41b98426) (w 0x151c04f81b98372 0x10640cc80db03d2 0xdc614684cc86bf 0xaae17085570555))) (q (q (w 0xc64176825706a9 0xd560f484cd0426 0x66406d837106bd 0xa420981990142) (w 0x66613d835281b7 0x81e0cf8207048d 0xf7209fc0bf027d 0x4fa1afc3c10102)) (q (w 0x45411d4125824a 0x1614277413f89de 0x102a1bac2c1081e 0x103c14e85850272) (w 0x4e629683750582 0x2f41c284dd0561 0xdd616884fd0742 0xf8401884b503dd))))))) (q (q (q (q (q (q (w 0xdd40448083078a 0xe6c26782f10542 0x1654224827905a2 0x6fc15b829d01b6) (w 0xa9c11384ef0216 0xc620480290582 0xa841ba808307b9 0xb441cd84cf05e2)) (q (w 0x15cc13e822701b6 0x13bc08582a70062 0xaa42104031853a 0xe1428b82b083df) (w 0xb4427e83a1017a 0x36c0c381ef04fa 0x86c10781fd053a 0x6220f7c0310216))) (q (q (w 0x1394210421b8106 0xa74014821b03de 0x9a411141ef8062 0xe7c12c815d02a2) (w 0xa841ce82d104e2 0x89c12180ad0706 0xc40fe81ef0436 0xa7406d80290272)) (q (w 0x2b620b80318a5a 0x102a09cc1bb05d9 0x342ae41bb819e 0x43c0608140801b) (w 0x7be069840a821f 0x2c20fec30f0815 0xe9c20c40b1818a 0xba018c2bd0062)))) (q (q (q (w 0x14b2017c049044e 0xb0422240c5874e 0x66c056803103ea 0x4fe09f84268063) (w 0x86e1fd83530805 0x25412f82370439 0xc409f821b025a 0xb441cd84bb0656)) (q (w 0xc5c11182e101b6 0x84c14e82e9056e 0x3d4056852d038e 0x11941a983c88063) (w 0xccc213845108de 0x88c18c8031022a 0xa7417482b7062e 0xc605682130a5a))) (q (q (w 0x2f405c821d0265 0xe8c03c835d0276 0x36c09182d106de 0xba417083190216) (w 0xe52096c213053a 0x4b407a421b828e 0xadc18b8223038e 0x84c296829d05d2)) (q (w 0x2e207ac031015a 0x4ec1b780bd00f2 0xb441d1835d0246 0x4b60b183948173) (w 0x109422e8453078e 0xb441d083690172 0xccc12f8147043a 0x88c01880f5065e))))) (q (q (q (q (w 0x42c15b82e1062e 0x2b4109831905d2 0xc606d852d053a 0xdbc0a08525049d) (w 0xcdc1ae807f00c2 0x392030c2d10746 0x135c264806700c6 0x7d41d28091053a)) (q (w 0x84c175806383d6 0x13bc160858480cf 0x162409940918426 0x2442328163002e) (w 0xda40cd823b074a 0x36c03382d10742 0x19e11180ad0062 0xc403380e905f1))) (q (q (w 0x97c0b1821a8123 0x4fc08a84650792 0xda4048829d09de 0x19c2b082d10742) (w 0x2b4109803101b6 0x18a033c41b0446 0xeda031c1350426 0x5cc11b80130126)) (q (w 0x58c0998147043a 0x10cc21483c307ee 0x24610981bf05c2 0xeea00ac0930029) (w 0x1e404981410186 0x87409683fb046e 0x13bc08580db028e 0x24e10981bf05c2)))) (q (q (q (w 0x8dc030808b07dd 0x11f420180170016 0x97c0a3821d0126 0xb8409380910336) (w 0x13bc0df81c70216 0x133c1b483a5053a 0xe8c1cd83a106ba 0xc406d806305a2)) (q (w 0x19c11180ad0426 0x8dc00a817280c7 0xf2c1ea83bf02c6 0x5c0058060802b) (w 0x54049847d07de 0x49c0a3821d0812 0xcbc08582e104be 0x14b414e84ef037e))) (q (q (w 0xe841ae84cf06d2 0x158416883a30736 0x88c03380630ae6 0x2b4109803101b6) (w 0x544147805c8017 0x79c0d4852d053a 0x2e0e180ad0016 0x5616080f70815)) (q (w 0xd2a005c0c50015 0xcf419f80010a4a 0xc607b840e8003 0x2e29685950015) (w 0x2c042405d883a 0x18e205831d00c3 0x11c0bf820109bd 0xf0a012c2af004a)))))) (q (q (q (q (q (w 0x1422023c43509f2 0x19e07181cb023a 0x22e031824100b9 0x6740cf80250971) (w 0x20422f822902ea 0xfc413a80170692 0x36c25084a7086a 0x18c2b981630016)) (q (w 0x19421c40918116 0x24e024855880cb 0x3b4033810b019d 0x1941138093084a) (w 0x58c06d842f0112 0x941f140658392 0x67c0ce84b90692 0x58c13d822702ea))) (q (q (w 0x39a012c0170112 0x12e401d802501da 0x36c04481c1044e 0x5c031857302c6) (w 0x7240458065082e 0xbd2012c0630122 0x9420d403b833a 0x19608f84f0804b)) (q (w 0x151a012c0250821 0x18c02e81e90372 0x81402f4025804a 0xe040af808680c7) (w 0x89c13f824502ea 0x21e043838080cf 0x22e092810d0279 0x9142b180bf0075)))) (q (q (q (w 0xe14057809b040e 0xd641ad84cf0682 0xee041827f06ae 0x158c189818b0115) (w 0x19c0ce819f010e 0x19e0878083044e 0x22c139831f0095 0x642025c083044e)) (q (w 0xec25d84cf013a 0x89c13f835706b6 0xee03380170106 0xf0400b808900c5) (w 0x116c01d83e280c7 0x5c044803f0092 0x14d413080630782 0xee14380db0176))) (q (q (w 0xbe023802f0849 0x17c001800d0095 0x1240498357065a 0x114c041812303f2) (w 0xbc01d83e70796 0x2ec29a85730016 0x9414380db0a76 0x2ec0e0805d082e)) (q (w 0x2ea001c02500ba 0x9402e80030392 0xc12680248007 0x73a001c00b083a) (w 0x13f2006c1ad03ae 0x6a41b040258186 0x9241708581091a 0xb2424a402f841a))))) (q (q (q (q (w 0xba415682d48077 0x92401782e1041a 0x6fc1bf402f841a 0x834170800b007f) (w 0xb841b0803e808f 0x9240d4820d005e 0x6fc2ba402f841a 0x11e02382e1041a)) (q (w 0xb8402381d7007d 0x78420e802f041a 0x110a01fc231005e 0x2c16084410052) (w 0x12e1668484808f 0x1761eb85470799 0x1054031c00b04d5 0x21e01f841480cf))) (q (q (w 0xfc02c82ff0839 0xf5c175848c8117 0x13b4078805c8123 0x21c014808b0122) (w 0x8342798087008e 0x107201fc2e1007e 0x11e209800b01c2 0x155202ec2cb0929)) (q (w 0x21e0d681d7006e 0x25c1c98193030d 0x13c0438213022e 0x22e20a841303ae) (w 0x22a049c0f10a89 0xfe023803f01d2 0xfc01480e90a21 0x8cc0ef8168808f)))) (q (q (q (w 0x11c049841c8137 0x65201fc03f057e 0x1052023c1df0466 0x9ac20a409380a6) (w 0x14e01f80ef00a6 0x6c4048800b0125 0x3bc276805900a6 0xd1c10c403f807e)) (q (w 0x84c20940538816 0x24e08a81ba8123 0xba015c02b00a5 0x25402a402f8462) (w 0xfc0c3804703aa 0xbe0ef802f0056 0xe4209856d0b1d 0xbc0ec81a5012e))) (q (q (w 0x1da017c1df0056 0x4c403581870472 0xafc209833b041e 0x11e028818d0236) (w 0x464028c2bb083d 0x165c1684047808e 0xd641ce82bb083e 0x1024090807d027a)) (q (w 0x165c0124053861a 0x1cc046811b076a 0x103c085804700f2 0x11e15f8412804b) (w 0x14c1fa8025095a 0x103c20484150216 0xa422a4025881a 0xa1412e405388ae))))))))) (q (q (q (q (q (q (q (q (w 0x1ae2a181a080ab 0xe2039c0070859 0xb1c20f40398226 0xb54146854c80ef) (w 0x1f60f281670816 0x34c2b280290065 0x1f603e84150202 0x1da046c41d013e)) (q (w 0x276146825b053a 0x1f4205808d0832 0x2361e0807d883a 0x142056c1ad0571) (w 0xb7c056406380c6 0x2be09182f2815b 0x132a05cc2e3035d 0x18c04640bf81fa))) (q (q (w 0x1084056841e818b 0x46a070c3050612 0x9420b8213042a 0x154c05f80d501d6) (w 0x102c01984cb095a 0x104c0d681dd0582 0x31415f8025882a 0x5b2019c3c1011a)) (q (w 0x1a40e9823902f2 0x23c082853703a2 0x104c10c81dd035a 0xf0420a84ff059a) (w 0x1a61fa82610066 0x107420c828d0a6d 0xcc1e082c10596 0xa640588032811b)))) (q (q (q (w 0x106416d8410811f 0xf0418882c902c6 0xb1420f40b18146 0x104a062c029017f) (w 0x31420940e3859a 0x1022034c069011a 0xf0401981050162 0xcc082804d011e)) (q (w 0xd1c019404d8782 0x1a402684150782 0x7c41ff8032809b 0x86402684130782) (w 0x150c25e8018809b 0x10341e0803301de 0x102a026c04d0432 0x2fc20940698126))) (q (q (w 0x3e403484cb011b 0x13420583c10066 0x6140c180b8809b 0xae40c282e480d3) (w 0xbca047c1ad0922 0x8c417240938252 0x23e0d682b9011e 0x6ec06980350235)) (q (w 0x82c0c340b18816 0x85c0aa40b98422 0x73a062c2ef04be 0x3ec2a240e583c2) (w 0x39611a80e481cf 0xd32074c0ff0515 0xdca075c225033a 0x163405a40ef8422))))) (q (q (q (q (w 0x7dc1b340b5824a 0x3d614c84cc81e3 0x3de00780090629 0xf62068c16b01a1) (w 0xb4207cc437020e 0x9c1f540fd8502 0x4441f44107879e 0xaec20e410d88ce)) (q (w 0x104a08ac41f0227 0xb142094117880e 0x4762ca841e8237 0x47e08e85350225) (w 0x5c140834301f9 0x47e141811e8243 0x49e1e68029079d 0x4a624680290931))) (q (q (w 0x4b614e828f04b5 0x29606e80a501bd 0x136a012c02500f9 0x83c155407d83ce) (w 0x37e0af80ea81bb 0x312008c0c30021 0x3dc2af40c38632 0x76115801d02fe)) (q (w 0x2418d802306c5 0x2ba007c55f001e 0x8e03f81230546 0x92a03fc3a90815) (w 0x65c2a540c5842a 0x11406840eb850a 0x34626c844c808b 0x102a05bc0b70815)))) (q (q (q (w 0xaf424c4131871a 0x4fe113834e8277 0x12120a0c2bf0909 0xa4254403b8076) (w 0xb34244415f892a 0x13ac0f6803882cf 0x3ec20880cf01a6 0x10da01cc5830816)) (q (w 0x28407140cf81b6 0xa9413b40398072 0xe601c841081f7 0x3120b4c2c5090d) (w 0xb1c20540c5812e 0x2e4118833882d7 0x26e0d6809b030e 0x2e6101820907d1))) (q (q (w 0x5ce0f681e300a5 0x12ca0bac4fb02d5 0xc2c18385230b16 0x107c08f816a82f3) (w 0x102a08fc40d0a46 0x14d42054183800e 0x47c161845a830b 0xc07f80ba8317)) (q (w 0xb5c08f81c300a6 0x11841b28173050e 0x76c2c340538316 0x116c1b2805308ae) (w 0x14d405d4053823e 0x3420b9c053050e 0xa1c29a8173023e 0x14d420582c700a6)))))) (q (q (q (q (q (w 0x27a029c28700a6 0x13ec205409f800e 0x16e024805a81a3 0x5aa074c0e90815) (w 0x2ec07c411f81fe 0xa2c07f80a7023e 0x5ae200816a81f3 0x5ce01482c508e5)) (q (w 0x11a40b9829b08cd 0x5cc0f2836482e7 0x5cc082854882e7 0x62e20080ba82e7) (w 0xa140c5816b07b1 0xf620b5c1730792 0xf4c0b880030586 0x3e40b983cd02d6))) (q (q (w 0x3e401483b281f3 0x144c28740f982e6 0x100420580f9079e 0xe40b983c9050e) (w 0xca07cc1730792 0x10207cc0f9026a 0x44401140418092 0x5ae13784368223)) (q (w 0x14cc232813f0901 0x5ce02481f9065a 0x4461f5811108d1 0x10c20b5c16b084d) (w 0xff20c5c49d000e 0x3c00e817f033a 0x30405a400f83fe 0xd6c04982f70ace)))) (q (q (q (w 0x48c1968335099e 0xf4007401d8112 0x224091801d0a66 0x12741648486801f) (w 0xeb41bb8328803b 0x4ac02980f9015e 0x11ac249858b0842 0xa141b280eb03e6)) (q (w 0xd940f08168807b 0xf601e8523083e 0x761b281e1003a 0x7401e82c902bd) (w 0x14c0918266803b 0x7600e8412807b 0x36c20f830104cd 0x119c24381e1090a))) (q (q (w 0xb14049c01d06ca 0x306291803a816b 0x3040f085230af9 0xd9405a841f01b6) (w 0xd941178093003a 0x1d200ec40b09c6 0x14cc2138437027e 0x124298801d065a)) (q (w 0x108203ac05301f2 0x1d4049c3ab03f2 0x14c2b9854905a6 0x3e402c81c303f6) (w 0x5c400e823f06ca 0x3e400e817b0816 0x3fc06940758a62 0x1640e181fb006a))))) (q (q (q (q (w 0x5c400e823f01f2 0xd603a840b06ca 0x1d61b281db0829 0xa1c29f815500a9) (w 0x1560b8803500ea 0x1c21882c90855 0x3e400e840b00aa 0xd6074803500ea)) (q (w 0x15607c84d500a5 0x14cc19682870125 0x74298803507ca 0x1d602980f90092) (w 0x14c4213803d00a9 0x17c01080f680ab 0xdb402a832d00b6 0x3e4024801d07ca))) (q (q (w 0xf7c298842700a6 0xc2c0674055806a 0x88410081cc8127 0x2400080a4816b) (w 0xcdc02d805f0042 0x1541038389064a 0xf7c04980df016a 0x9840248075084e)) (q (w 0x14c401a83e500a6 0x442000c01d01f2 0x6d4210849b060e 0x11a413b82a1008a) (w 0x14c0fd800100e6 0xd9420580f900b2 0x14c40b8801d047e 0x67c0074001806a)))) (q (q (q (w 0xe1409e8247021a 0x2bc1d883af06ba 0x2609183e50172 0x123c0d98149001d) (w 0x2600b800907e6 0x14c00480fb0841 0xa8407c8531006a 0x76c291801d04ee)) (q (w 0x40e1800706ca 0x5e400e840b01f2 0x3e400081c3000e 0x14c4207801d0816) (w 0x5ac01184208013 0x9dc291858b0542 0xf7c21380f900a6 0x86164818a801f))) (q (q (w 0x14c411f840b001e 0x7401a81c301f2 0x40ed80090856 0x148c010400f86ca) (w 0x10ac007830b086e 0x70c0ed8009084e 0x8fc1b2840b0002 0x3a400e80f90a62)) (q (w 0xacc05e802c8003 0x7407c8053054a 0x9b42ac4009850e 0xef40d580090842) (w 0x1214024803d0022 0x14c215847503c6 0x3a414380f9003a 0xb3c000803909a6))))))) (q (q (q (q (q (q (w 0x6d4001400986ca 0x10840228502801f 0x11dc00781730902 0x240f681db0852) (w 0x3e400e808900a6 0x401c84d301d2 0x11da004c365059e 0x7b40ed848101b6)) (q (w 0x123c06d8006801f 0x108407d800f0856 0x3a4004830b060e 0x102c07c82cf09a6) (w 0x401c801d06ca 0x1cc00382548013 0x741b2840b01f2 0x152407f811d0002))) (q (q (w 0x2420582e70052 0x2ea000c009017e 0x403b80010196 0x133429e84748003) (w 0xa6427d840b059a 0x2607f840a800f 0x151423a802908ed 0x13e4205400f8a8e)) (q (w 0x76080840a8023 0x102a010c0ed0815 0x32c01b402381aa 0xd6066840a805b) (w 0x102a01bc0cb0211 0xc4205403d8232 0x116065808a8063 0x102a029c0cb010d)))) (q (q (q (w 0x4245405581ce 0xa424b405b891a 0x6b403e405f80b6 0xaf420e40738136) (w 0x7dc1b381a080eb 0x12340fb807f091a 0xc641c8804e80ef 0xa420f407d80e6)) (q (w 0x1254008814a80ff 0x3c424c805d0023 0xb340e2405d8932 0xb2c24a828d05aa) (w 0x192043c49900b2 0xc1c21f8125021e 0x150c00840658106 0x4624c8087003a))) (q (q (w 0x76132804108ad 0xa020c2cb0069 0xa40a04083851a 0x21e014805d0362) (w 0x22e017826b0281 0xbc04580390251 0x2dc20e408b82e2 0x15d2049c08b03ce)) (q (w 0x54401780930016 0x79c10985850272 0x18420a40938116 0x22c01781710072) (w 0xbe045850b0126 0x151c16084c70931 0x35c00e8079028a 0x8cc277801d812a))))) (q (q (q (q (w 0xe1c1098193043e 0xe2a030c01f0426 0x6b4176801d0346 0x7c0308289056e) (w 0x84c0c98181005e 0xfc40218470803b 0x10e16084b10932 0x9c083800b07e1)) (q (w 0x51417d85470086 0xadc0d682ed0286 0x64c04b801d037a 0x84c04c8135047e) (w 0x740f48218803b 0x64c0a28354803b 0x84c2a381e9034e 0x31401681bc804f))) (q (q (w 0xf3c11981ad03ae 0x7401383d70016 0x7601782130132 0x21c03b40278a1e) (w 0x7416080270056 0x66414a8408804f 0x9c017800f082a 0x10240cc8474801f)) (q (w 0x3c20a81030052 0x9c00e802f0252 0x3c1b5841c801f 0x16a007c01d02ce) (w 0xb2c00e800f059a 0x664093400f8582 0xa423a805b00ee 0xb8410e825e803b)))) (q (q (q (w 0x74001829d037e 0x105420480290122 0x212013c00f005e 0x9c1918129064e) (w 0x105400780290122 0x10741b5854c801f 0x1052007c2c1001e 0x1f427780310006)) (q (w 0x84c2c2802f026a 0x101a013c413001e 0x3e013800f00aa 0x3c01380290829) (w 0x242a3814a801f 0xae005837e804f 0x151a016c1310251 0xac016841d0012))) (q (q (w 0x1254013813a8057 0x3d420e40278056 0xac135804a8057 0x9e01382c1004e) (w 0x532015c213053d 0x7a40158037006a 0x84c00184990a8e 0x40cc805e805b)) (q (w 0xb409481270076 0x10240b8800f01ae 0xc00e402d804e 0x10240b8802d00ba) (w 0x13420d401d804e 0xb60fe8412804f 0x1642038001004d 0xbe166802d805a)))))) (q (q (q (q (q (w 0xd1c00882fd0105 0x4dc20f8537059e 0x414016806b020a 0xb1c0164011805e) (w 0x2ac2bd40118022 0x8cc0c3402d825a 0x1cc08d40378462 0x6040b680e48077)) (q (w 0x5640ab808f035a 0xec089800106d6 0xb420f803b85ce 0x10e1b58114805b) (w 0x10a025c36b0225 0x1142c240438a3a 0x12c20f80c301ba 0x16412b802d0386))) (q (q (w 0x6c40218283004e 0x574006404583ae 0x11420780e10242 0x10240a38153006e) (w 0x10c14180270522 0xb4208836b083a 0xfc007840c801b 0x10740068046801f)) (q (w 0xb6403a400d86d6 0x1c40128053006a 0xac28a800f01de 0x6c40eb803b083e) (w 0x3420c815902ae 0x1072006c1c3005a 0x2c001801d045a 0x10540a7841100de)))) (q (q (q (w 0x960a98419001a 0x1072015c2c30831 0x107c005802d8142 0x3420a81570056) (w 0x18c20e8371004a 0x552012c00d082a 0x1074146853f0526 0xd60128413057e)) (q (w 0x944064801b02f9 0xe400382b502de 0xa5c0c0818d031e 0x56c0b881a903e6) (w 0x1074000803502b2 0x340128413057e 0x15fc0208392801b 0x107c05582d902ae))) (q (q (w 0x76c0d684190056 0x105400c852d083a 0xcc16581fc8037 0x9600c84190782) (w 0xd600c852d0059 0xb2c01080570161 0x420d8199081a 0x6c0e180190832)) (q (w 0x107c089802500b2 0x29c01a84110006 0x1042010c01b0032 0x31c1da80130142) (w 0x6401280050166 0x107401084090532 0x12419840058a5a 0x2840798411081a))))) (q (q (q (q (w 0x102400c80250036 0x1074000841b0042 0x103c04480050a5a 0x14b420e83510206) (w 0x3420b80210812 0x14740284005804a 0x1502009c271000a 0x106c1318415023e)) (q (w 0x1484207822d0002 0x9c20d827b0812 0x1044009841d0002 0x107c00684170a16) (w 0x6600282710a3a 0x6e002851d0119 0x6a00cc2710032 0x5d4204401b84e2))) (q (q (w 0x6c285841104f6 0x640b28013083a 0x94c138851d083e 0x2740024013800a) (w 0x7bc0db82dc8033 0xc8405184088037 0x6c0c28009081a 0x10540b180270026)) (q (w 0x420d828d0a26 0x64002850b0822 0xa3428e841f0236 0x6608b8009800a) (w 0xd7c20781890689 0x3420b80890102 0x107c14e80190362 0x1408e802700b2)))) (q (q (q (w 0x103c2b180648037 0x42c01e858507ba 0xda41c2802302ee 0xe840b0801f06ba) (w 0x3f409080a90746 0x2b400b84210606 0x19c013841b0812 0x107c08e801b074e)) (q (w 0x142c20882bb0582 0x4c004841d0032 0x51c0068417000a 0x13c04f8416800b) (w 0x4cc20c80330386 0xb40014009800a 0x14099841500ce 0x106403684090012))) (q (q (w 0x2620f80050266 0x107c00281330a59 0x144c07180d0801b 0x24006841d0532) (w 0x8f409782fa801b 0x4e06c8069030e 0x98c20b801d000d 0x106c20680130842)) (q (w 0x1074209800101e6 0x3420a80670052 0x4cc019840f0012 0x1072000c41f000a) (w 0x862003c323002a 0x2004c0310646 0x27a003c41f000e 0x4cc20c81710006)))))))) (q (q (w 0x3c20b8409000a 0x3616081828007 0xc01c841d0016 0x3c20b80050266) (w 0x4410c40038812 0x104c00183c103fa 0xe000841f000e 0x3420e82cb00f5)) (q (w 0x1c0048408800f 0xc03f802f0782 0x4d400281330832 0x107c000800f082e) (w 0x414681128003 0xc002825c8007 0x10056 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872449 : (runProg 5 (evenMask 217) (s1872449,get4 s1872449 0) p1872449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h81 h120 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1872449 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2333,Z3973,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z790,Z2667,Z4112,Z790⟩,⟨Z1436,Z3268,Z1436,Z1436⟩,⟨(R u101 Z1889 101),Z3758,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z460,Z2383,(R u81 Z4016 81),Z460⟩,⟨Z944,Z2806,Z4138,Z944⟩,⟨Z1559,Z3335,Z1559,Z1559⟩,⟨Z2042,Z3863,Z2042,Z2042⟩⟩,⟨⟨Z518,(R Z2457 u44 44),Z4039,Z518⟩,⟨Z1193,(R u58 (R u57 Z2950 57) 58),Z1193,Z1193⟩,⟨(R Z1632 u28 28),Z3510,(R Z1632 u28 28),(R Z1632 u28 28)⟩,⟨(R Z2169 u122 122),(R u81 Z3921 81),(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2594,Z4063,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z3137 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z1771,Z3645,Z1771,Z1771⟩,⟨Z2255,Z3944,Z2255,Z2255⟩⟩⟩,⟨⟨⟨Z150,Z2345,(R u81 Z3982 81),Z150⟩,⟨Z796,Z2681,Z4116,Z796⟩,⟨Z1441,Z3277,Z1441,Z1441⟩,⟨(R u37 Z1906 37),Z3764,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z472,Z2389,Z4022,Z472⟩,⟨Z1001,(R u120 Z2840 120),Z4146,Z1001⟩,⟨Z1566,Z3375,Z1566,Z1566⟩,⟨(R u120 Z2054 120),Z3880,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z522,(R Z2482 u128 128),Z4043,Z522⟩,⟨(R (R Z1229 u86 86) u87 87),(R u58 (R u57 Z2954 57) 58),(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,⟨Z1723,Z3524,Z1723,Z1723⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z3925,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩⟩,⟨⟨Z616,(R (R Z2641 u113 113) u123 123),Z4069,Z616⟩,⟨Z1421,(R (R Z3205 u122 122) u128 128),Z1421,Z1421⟩,⟨Z1796,Z3658,Z1796,Z1796⟩,⟨Z2261,Z3950,Z2261,Z2261⟩⟩⟩,⟨⟨⟨Z158,Z2366,(R u81 Z3994 81),Z158⟩,⟨Z810,(R u120 Z2686 120),Z4123,Z810⟩,⟨Z1516,Z3318,Z1516,Z1516⟩,⟨(R u37 Z1970 37),Z3816,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z498,Z2409,Z4026,Z498⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R u120 Z2909 120) u128 128),Z4166,(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z1601 u87 87) u93 93),Z3434,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2117,Z3886,Z2117,Z2117⟩⟩,⟨⟨Z545,(R Z2487 u128 128),Z4050,Z545⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z3077 u28 28) u44 44) u59 59),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1752,Z3577,Z1752,Z1752⟩,⟨(R Z2219 u123 123),Z3931,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨Z709,Z2647,Z4076,Z709⟩,⟨Z1427,(R (R Z3232 u59 59) u61 61),Z1427,Z1427⟩,⟨Z1818,Z3670,Z1818,Z1818⟩,⟨Z2265,Z3958,Z2265,Z2265⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2371,(R u81 Z4002 81),(R Z270 u5 5)⟩,⟨Z822,(R u120 Z2691 120),Z4130,Z822⟩,⟨Z1545,Z3325,Z1545,Z1545⟩,⟨(R u101 Z1998 101),Z3854,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2426,Z4033,(R (R Z507 u66 66) u73 73)⟩,⟨(R u21 Z1140 21),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1621,Z3452,Z1621,Z1621⟩,⟨Z2161,Z3902,Z2161,Z2161⟩⟩,⟨⟨Z565,(R (R Z2588 u113 113) u122 122),Z4056,Z565⟩,⟨Z1358,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1358,Z1358⟩,⟨(R (R Z1762 u66 66) u97 97),Z3616,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2251,Z3938,Z2251,Z2251⟩⟩,⟨⟨Z777,Z2656,Z4105,Z777⟩,⟨Z1432,(R (R Z3258 u123 123) u128 128),Z1432,Z1432⟩,⟨Z1854,Z3721,Z1854,Z1854⟩,⟨Z2269,Z3965,Z2269,Z2269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z2341,Z3974,(R u1 Z92 1)⟩,⟨Z793,(R u120 Z2674 120),Z4113,Z793⟩,⟨Z1438,Z3270,Z1438,Z1438⟩,⟨(R u101 Z1891 101),Z3760,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z463,Z2385,Z4017,Z463⟩,⟨Z945,(R (R Z2829 u53 53) u56 56),Z4140,Z945⟩,⟨Z1560,Z3337,Z1560,Z1560⟩,⟨(R u120 Z2045 120),Z3864,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨Z519,(R Z2458 u44 44),Z4040,Z519⟩,⟨Z1199,(R u58 (R u57 Z2951 57) 58),Z1199,Z1199⟩,⟨Z1635,Z3512,Z1635,Z1635⟩,⟨Z2170,Z3922,Z2170,Z2170⟩⟩,⟨⟨Z592,Z2613,Z4064,Z592⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),(R u121 Z3143 121),(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨Z1773,Z3652,Z1773,Z1773⟩,⟨Z2257,Z3945,Z2257,Z2257⟩⟩⟩,⟨⟨⟨Z151,Z2356,(R u81 Z3984 81),Z151⟩,⟨Z807,Z2682,Z4117,Z807⟩,⟨Z1500,Z3280,Z1500,Z1500⟩,⟨(R u37 Z1910 37),Z3783,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z474,Z2390,Z4023,Z474⟩,⟨(R Z1013 u28 28),Z2849,Z4147,(R Z1013 u28 28)⟩,⟨Z1585,Z3412,Z1585,Z1585⟩,⟨(R u120 Z2056 120),Z3881,(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩,⟨⟨Z528,(R Z2484 u128 128),Z4047,Z528⟩,⟨Z1288,(R u58 (R u57 Z2955 57) 58),Z1288,Z1288⟩,⟨Z1724,Z3525,Z1724,Z1724⟩,⟨(R (R Z2195 u44 44) u59 59),Z3928,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z2642 u83 83) u113 113) u123 123),Z4070,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨Z1423,(R (R Z3206 u122 122) u128 128),Z1423,Z1423⟩,⟨(R (R Z1813 u67 67) u97 97),Z3660,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2262,Z3951,Z2262,Z2262⟩⟩⟩,⟨⟨⟨Z159,Z2367,(R u81 Z3996 81),Z159⟩,⟨Z812,Z2687,Z4124,Z812⟩,⟨Z1538,Z3319,Z1538,Z1538⟩,⟨(R u101 Z1986 101),Z3821,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z501,Z2413,Z4027,Z501⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R u120 Z2910 120) u128 128),Z4167,(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z1603 u87 87) u93 93),Z3436,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R (R Z2139 u41 41) u44 44),Z3895,(R (R Z2139 u41 41) u44 44),(R (R Z2139 u41 41) u44 44)⟩⟩,⟨⟨Z548,Z2541,Z4053,Z548⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3098,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨Z1755,Z3578,Z1755,Z1755⟩,⟨(R Z2220 u123 123),Z3932,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨Z713,Z2650,Z4077,Z713⟩,⟨Z1429,(R (R Z3233 u59 59) u61 61),Z1429,Z1429⟩,⟨(R Z1842 u44 44),Z3708,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2266,Z3959,Z2266,Z2266⟩⟩⟩,⟨⟨⟨Z396,Z2372,(R u81 Z4004 81),Z396⟩,⟨Z896,(R (R Z2777 u53 53) u56 56),Z4131,Z896⟩,⟨(R (R Z1550 u86 86) u93 93),Z3327,(R (R Z1550 u86 86) u93 93),(R (R Z1550 u86 86) u93 93)⟩,⟨Z2011,Z3858,Z2011,Z2011⟩⟩,⟨⟨Z512,Z2427,Z4034,Z512⟩,⟨(R u21 Z1144 21),(R u58 (R u57 Z2947 57) 58),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R Z1628 u28 28),Z3460,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R Z2164 u122 122),Z3906,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z2589 u82 82) u113 113) u122 122),Z4057,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z3102 u122 122) u123 123),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3618,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2252,Z3939,Z2252,Z2252⟩⟩,⟨⟨Z778,Z2657,Z4106,Z778⟩,⟨Z1433,(R (R Z3259 u123 123) u128 128),Z1433,Z1433⟩,⟨Z1865,Z3722,Z1865,Z1865⟩,⟨Z2271,Z3969,Z2271,Z2271⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z2342,Z3978,Z141⟩,⟨Z794,Z2675,Z4114,Z794⟩,⟨Z1439,Z3271,Z1439,Z1439⟩,⟨(R u101 Z1895 101),Z3762,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z470,Z2387,Z4018,Z470⟩,⟨(R Z959 u17 17),(R u120 Z2837 120),Z4141,(R Z959 u17 17)⟩,⟨Z1562,Z3339,Z1562,Z1562⟩,⟨Z2048,Z3868,Z2048,Z2048⟩⟩,⟨⟨Z520,(R Z2460 u44 44),Z4041,Z520⟩,⟨(R u120 Z1226 120),(R u58 (R u57 Z2952 57) 58),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1644,Z3514,Z1644,Z1644⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z3923,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩⟩,⟨⟨Z595,(R (R Z2616 u49 49) u59 59),Z4067,Z595⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z3155 u93 93) u117 117),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1774,Z3654,Z1774,Z1774⟩,⟨Z2259,Z3946,Z2259,Z2259⟩⟩⟩,⟨⟨⟨Z155,Z2358,(R u81 Z3986 81),Z155⟩,⟨Z808,(R u120 Z2684 120),Z4121,Z808⟩,⟨Z1503,Z3283,Z1503,Z1503⟩,⟨(R u101 Z1936 101),Z3789,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z480,Z2394,Z4024,Z480⟩,⟨(R Z1014 u28 28),(R u120 Z2897 120),Z4152,(R Z1014 u28 28)⟩,⟨Z1598,Z3432,Z1598,Z1598⟩,⟨(R u121 Z2093 121),Z3883,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z531,(R Z2485 u128 128),Z4048,Z531⟩,⟨Z1326,(R u58 (R u57 Z2956 57) 58),Z1326,Z1326⟩,⟨Z1728,Z3572,Z1728,Z1728⟩,⟨Z2201,Z3929,Z2201,Z2201⟩⟩,⟨⟨Z681,(R (R (R Z2644 u83 83) u113 113) u123 123),Z4071,Z681⟩,⟨Z1424,(R (R Z3207 u122 122) u128 128),Z1424,Z1424⟩,⟨(R (R Z1814 u67 67) u97 97),Z3665,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2263,Z3953,Z2263,Z2263⟩⟩⟩,⟨⟨⟨Z160,Z2368,(R u81 Z3998 81),Z160⟩,⟨Z813,Z2688,Z4125,Z813⟩,⟨Z1539,Z3321,Z1539,Z1539⟩,⟨(R u101 Z1995 101),Z3825,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z504,Z2414,Z4031,Z504⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u120 Z2911 120) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1606,Z3437,Z1606,Z1606⟩,⟨Z2154,(R u81 Z3899 81),Z2154,Z2154⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z2564 u49 49),Z4054,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3579,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2221 u123 123),Z3933,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨Z747,Z2651,Z4103,Z747⟩,⟨Z1430,(R (R Z3234 u59 59) u61 61),Z1430,Z1430⟩,⟨(R Z1843 u44 44),Z3716,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2267,(R u81 Z3962 81),Z2267,Z2267⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z2374,(R u81 Z4012 81),(R u1 Z408 1)⟩,⟨Z899,(R u120 Z2790 120),Z4133,Z899⟩,⟨Z1553,Z3328,Z1553,Z1553⟩,⟨Z2016,Z3860,Z2016,Z2016⟩⟩,⟨⟨Z515,Z2428,Z4035,Z515⟩,⟨Z1182,(R u58 (R u57 Z2948 57) 58),Z1182,Z1182⟩,⟨(R Z1629 u28 28),Z3500,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2166 u122 122),Z3907,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z2591 u82 82) u113 113) u122 122),Z4058,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z3104 u122 122) u128 128),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z1765,Z3619,Z1765,Z1765⟩,⟨Z2253,(R u81 Z3942 81),Z2253,Z2253⟩⟩,⟨⟨Z787,Z2662,Z4107,Z787⟩,⟨Z1434,(R (R Z3260 u123 123) u128 128),Z1434,Z1434⟩,⟨Z1869,Z3724,Z1869,Z1869⟩,⟨Z2329,Z3970,Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨Z149,Z2344,Z3979,Z149⟩,⟨Z795,(R u120 Z2678 120),Z4115,Z795⟩,⟨Z1440,Z3274,Z1440,Z1440⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3763,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z471,Z2388,Z4019,Z471⟩,⟨Z989,(R u120 Z2838 120),Z4145,Z989⟩,⟨Z1563,Z3341,Z1563,Z1563⟩,⟨(R u120 Z2051 120),Z3875,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z521,(R Z2461 u44 44),Z4042,Z521⟩,⟨(R u120 Z1227 120),(R u58 (R u57 Z2953 57) 58),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1712,Z3515,Z1712,Z1712⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z3924,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩⟩,⟨⟨Z603,(R (R Z2618 u49 49) u59 59),Z4068,Z603⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),Z3158,(R (R (R Z1391 u83 83) u89 89) u123 123),(R (R (R Z1391 u83 83) u89 89) u123 123)⟩,⟨(R Z1791 u33 33),Z3656,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2260,Z3949,Z2260,Z2260⟩⟩⟩,⟨⟨⟨Z156,Z2361,(R u81 Z3988 81),Z156⟩,⟨Z809,(R u120 Z2685 120),Z4122,Z809⟩,⟨Z1514,Z3317,Z1514,Z1514⟩,⟨(R u101 Z1937 101),Z3792,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z497,Z2401,Z4025,Z497⟩,⟨(R Z1015 u28 28),(R (R u120 Z2906 120) u128 128),Z4153,(R Z1015 u28 28)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3433,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2096 121),Z3885,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z532,(R Z2486 u128 128),Z4049,Z532⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3052,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨Z1749,Z3575,Z1749,Z1749⟩,⟨(R Z2217 u123 123),Z3930,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨Z697,(R (R Z2645 u83 83) u123 123),Z4072,Z697⟩,⟨Z1426,(R (R Z3210 u122 122) u128 128),Z1426,Z1426⟩,⟨(R (R Z1817 u67 67) u97 97),Z3668,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2264,Z3954,Z2264,Z2264⟩⟩⟩,⟨⟨⟨Z161,Z2369,(R u81 Z4000 81),Z161⟩,⟨Z819,(R u120 Z2690 120),Z4126,Z819⟩,⟨Z1542,Z3322,Z1542,Z1542⟩,⟨(R u101 Z1996 101),Z3830,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2417,Z4032,(R (R Z506 u66 66) u73 73)⟩,⟨(R u21 Z1085 21),(R u121 Z2940 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1615,Z3439,Z1615,Z1615⟩,⟨Z2158,Z3900,Z2158,Z2158⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2579,Z4055,(R (R Z560 u67 67) u73 73)⟩,⟨Z1341,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1341,Z1341⟩,⟨(R (R Z1761 u66 66) u97 97),Z3614,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2250,Z3937,Z2250,Z2250⟩⟩,⟨⟨Z773,Z2655,Z4104,Z773⟩,⟨Z1431,(R Z3236 u59 59),Z1431,Z1431⟩,⟨(R Z1844 u44 44),Z3719,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2268,Z3963,Z2268,Z2268⟩⟩⟩,⟨⟨⟨Z459,Z2382,(R u81 Z4014 81),Z459⟩,⟨Z941,(R u120 Z2793 120),Z4134,Z941⟩,⟨Z1557,Z3333,Z1557,Z1557⟩,⟨Z2022,Z3861,Z2022,Z2022⟩⟩,⟨⟨Z516,Z2435,Z4038,Z516⟩,⟨Z1187,(R u58 (R u57 Z2949 57) 58),Z1187,Z1187⟩,⟨(R Z1631 u28 28),Z3505,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R Z2167 u122 122),Z3919,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R Z2592 u82 82) u113 113) u122 122),Z4062,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z3132 121),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z1770,Z3620,Z1770,Z1770⟩,⟨Z2254,Z3943,Z2254,Z2254⟩⟩,⟨⟨Z789,Z2663,Z4111,Z789⟩,⟨Z1435,(R (R Z3262 u123 123) u128 128),Z1435,Z1435⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3756,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2330,Z3971,Z2330,Z2330⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872449 ok1872449)
