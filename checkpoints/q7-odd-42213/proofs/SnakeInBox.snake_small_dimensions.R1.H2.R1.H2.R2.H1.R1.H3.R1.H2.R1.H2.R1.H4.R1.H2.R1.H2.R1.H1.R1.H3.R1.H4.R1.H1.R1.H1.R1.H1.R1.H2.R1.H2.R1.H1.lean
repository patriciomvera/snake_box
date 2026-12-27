import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2745295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (lf 88521357582479) (lf 69823350956063) (lf 140202833862863)) (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 99517413531813) (lf 56629748359175) (lf 1049465172316979368)) (node (lf 46730922074131) (lf 12684992653) (lf 5302181903) (lf 69826438225983)) (node (lf 18143619768341) (lf 170427993604118) (lf 123709622493337) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (lf 35736342749209) (lf 140200551866527) (lf 12987084341976450695248)) (node (node (lf 86321394720901) (lf 1884262) (lf 86321394720901) (lf 86321394720901)) (lf 10846928735012546469894) (lf 1035941177416278150) (lf 1648386740299874350)) (node (lf 117108257235091) (lf 11879702671) (lf 44535388905489) (lf 3252619)) (node (lf 119307817394313) (lf 833265998702641304) (lf 68725718605853) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3309953) (lf 4764917767) (lf 4764917767)) (lf 88521357631633) (lf 106115691389089) (lf 130307766132901)) (node (lf 87420906365063) (lf 57727649128457) (lf 7969930299079227113608) (lf 15906513073)) (node (lf 1237015) (lf 11215908654132681342992) (lf 14027432081) (lf 3326223)) (node (lf 120407194820755) (lf 35738221912093) (lf 123709890928797) (lf 3162439))) (node (node (node (lf 40134925950983) (lf 98966650126366) (lf 40134925950983) (lf 40134925950983)) (lf 123705863905425) (lf 11953940565911115702276) (lf 1908841)) (node (lf 6493974569610265067656) (lf 8560118009301034107016) (lf 7315497029) (lf 2089143)) (node (lf 100615582834835) (lf 1482805) (lf 1761367) (lf 3391773)) (node (lf 103914654638235) (lf 139101174472861) (lf 53332690034719) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 7010483411371519295630) (lf 69823216672799) (lf 140202699612319)) (node (node (lf 110512261111941) (lf 116561655005256) (lf 110512261111941) (lf 110512261111941)) (lf 125906229436549) (lf 12027736546106405347334) (lf 16980484325)) (node (lf 29139004497941) (lf 3288719399) (lf 16040730831) (lf 14093889002892771967038)) (node (lf 1261025489527685140) (lf 106115288719541) (lf 1008925627905638552) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 53330676293663) (lf 9371810785588751548590) (lf 12987084341976450596896)) (node (lf 112711552868493) (lf 127005338443943) (lf 44535120453641) (lf 17114718415)) (node (lf 86321931657349) (lf 16040452263) (lf 12396644407632502292496) (lf 3326211)) (node (lf 7969822190145161576596) (lf 4228341787) (lf 53332555702301) (lf 3522871))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (lf 106113677910169) (lf 869299194305118384) (lf 129757943210148)) (node (lf 113810124972175) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 130857723101360)) (node (lf 30238650343447) (lf 106114751783057) (lf 15101206673) (lf 3211543)) (node (lf 981886983952629915) (lf 95509714816837451367415836) (lf 139103053717709) (lf 3457353))) (node (node (node (lf 40133852209157) (lf 117658348077086) (lf 40133852209157) (lf 40133852209157)) (lf 8264866511433774596240) (lf 117111478853765) (lf 57731139051561)) (node (lf 7674638256168252850312) (lf 1532077) (lf 15906513101) (lf 2072701)) (node (lf 118208171548823) (lf 101716973625493) (lf 188022327394326) (lf 3490079)) (node (lf 103914654638229) (lf 139100905906333) (lf 69825498701903) (lf 3424599)))) (node (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 8191210140627843072142) (lf 106115691405471) (lf 8265145767599913156766)) (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 113812943986823) (lf 16980484269)) (node (lf 46732801155093) (lf 3154436111) (lf 13893165199) (lf 70927023841345)) (node (lf 88520954929301) (lf 106115288719513) (lf 14967087323) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35736342732817) (lf 35738356260913) (lf 123710025179297)) (node (lf 918828892453732493) (lf 100617059360903) (lf 12101532526851584983048) (lf 131407143362735)) (node (lf 117108257235077) (lf 8781505959783715618958) (lf 15101206735) (lf 3449251)) (node (lf 17044376608787) (lf 104466222637210) (lf 123709890978005) (lf 3375425))) (node (node (node (lf 11208417415) (lf 86871619387416) (lf 11208417415) (lf 11208417415)) (lf 123708011454623) (lf 869298094524989600) (lf 1892455)) (node (lf 113811198828687) (lf 101716168319113) (lf 1794255) (lf 1024085)) (node (lf 47832447000599) (lf 11879686313) (lf 121510599237829) (lf 3408153)) (node (lf 33537319477269) (lf 103916399665309) (lf 8265136760400524181660) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 1294366) (lf 40134926082057) (lf 40134926082057)) (lf 29140078370853) (lf 125908377182341) (lf 128108608659657)) (node (lf 1812111379) (lf 4094042157) (lf 13758931085) (lf 16980476124)) (node (lf 118208171532435) (lf 101167217803412) (lf 999917878962077846) (lf 3211559)) (node (lf 8117414157133615939724) (lf 1564735) (lf 69825364418591) (lf 3178845)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 18144022470673) (lf 106115691307167) (lf 1843297)) (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (lf 56628540153895) (lf 118211393151111) (lf 1957999)) (node (lf 83418980732527781374738436) (lf 7449468943) (lf 8781650092566125265038) (lf 3162371)) (node (lf 119309428007063) (lf 101716973658265) (lf 1810525) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (lf 53328528744465) (lf 96718788228421268288176160) (lf 1013431976714698912)) (node (lf 25840603766799) (lf 1035927981531660455) (lf 119311039013061) (lf 16040960209)) (node (lf 117110136348821) (lf 35737416605737) (lf 14027432137) (lf 3383707)) (node (lf 87421711769747) (lf 68723839311931) (lf 121510733455517) (lf 3522881))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (lf 106113677893777) (lf 42336097181701) (lf 1612349146718330950)) (node (lf 82209907356971112272592904) (lf 8560118009301034123428) (lf 6241787981) (lf 696373)) (node (lf 84022336846697872777953286) (lf 12953460905) (lf 120960776315028) (lf 3522841)) (node (lf 85835946946058649289785356) (lf 106115557138589) (lf 9298167940976408625308) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 105565196386356) (lf 92919001325703) (lf 92919001325703)) (lf 55528088969221) (lf 1630279) (lf 15638241481)) (node (lf 84672462880915) (lf 15906250925) (lf 1695823) (lf 139104060407996)) (node (lf 6715326495144419672198) (lf 34638307581975) (lf 123709622509769) (lf 3424553)) (node (lf 86441664369572614550798358) (lf 35738356211759) (lf 123710025195679) (lf 3375457))))) (node (node (node (node (node (lf 141838207991812) (lf 3539297) (lf 141838207991812) (lf 141838207991812)) (lf 105014166282391) (lf 69823216705591) (lf 123710025097375)) (node (node (lf 110510650499205) (lf 1490998) (lf 110510650499205) (lf 110510650499205)) (lf 99517145063557) (lf 56630687948871) (lf 1941613)) (node (lf 29139004465171) (lf 15906349229) (lf 7449862223) (lf 1720445434923434078)) (node (lf 13745439023113) (lf 1396149973036613654) (lf 119311307448473) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 53328528793625) (lf 105015642808479) (lf 12986944728738600452128)) (node (node (lf 112709673787525) (lf 2064508) (lf 112709673787525) (lf 112709673787525)) (lf 10847144907794660253702) (lf 1035945575462789254) (lf 17114718439)) (node (lf 99516339626131) (lf 16040468655) (lf 53331750395921) (lf 3260675)) (node (lf 119309428007049) (lf 864792845495894168) (lf 68725987057749) (lf 3424567))) (node (node (node (lf 79187223900077411688054791) (lf 83572547584016) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106113677910173) (lf 106115691323553) (lf 128108474179749)) (node (lf 96216999387271) (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 130857723298000)) (node (lf 30238247673875) (lf 106114751783081) (lf 15101206729) (lf 3522833)) (node (lf 120409073901723) (lf 68723839311917) (lf 139103322218701) (lf 3227975))) (node (node (node (lf 13745036271621) (lf 100066161770526) (lf 13745036271621) (lf 13745036271621)) (lf 123708011454617) (lf 117111747322053) (lf 57731273498697)) (node (lf 7674566190327676371080) (lf 483373) (lf 100344827939109294114897932) (lf 1892567)) (node (lf 118207768879251) (lf 1387141674136010772) (lf 52232641372183) (lf 3440925)) (node (lf 103914386186381) (lf 103915996946589) (lf 53332690001999) (lf 3424597)))) (node (node (node (node (lf 9798992004) (lf 3539303) (lf 9798992004) (lf 9798992004)) (lf 8191075032088930599054) (lf 69823216607263) (lf 122609976598687)) (node (node (lf 92919001391241) (lf 123158724870216) (lf 92919001391241) (lf 92919001391241)) (lf 810742502202318980) (lf 12027736550504854511622) (lf 15906676941)) (node (lf 46731190542357) (lf 4228259887) (lf 14027448463) (lf 1720444884026638398)) (node (lf 1261021641035644936) (lf 101717107974313) (lf 1008925627905540248) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 18143888220177) (lf 9371810785588751483038) (lf 12987084341976316379168)) (node (lf 112711552966797) (lf 100616656707719) (lf 57729796874249) (lf 17114718383)) (node (lf 99516339658901) (lf 12819226767) (lf 123709085573321) (lf 3350935)) (node (lf 7969822186296669536392) (lf 12819341499) (lf 68725987057693) (lf 3277117))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 123705863954585) (lf 869299194305118368) (lf 127558718357668)) (node (lf 113811198713999) (lf 10920940892388331913224) (lf 181425459019852) (lf 130857454665904)) (node (lf 47830836387863) (lf 12953460911) (lf 8265082710607389065360) (lf 3277079)) (node (lf 981886983818403986) (lf 106115557187765) (lf 121510330736797) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (lf 8265006124671624773784) (lf 125907571875973) (lf 1621353597059760200)) (node (lf 7674638256168252833928) (lf 1532079) (lf 14027432077) (lf 8389369917)) (node (lf 100615582834823) (lf 103915996881045) (lf 1540282755446259734) (lf 3522847)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 69825498701855) (lf 3473751)))) (node (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (lf 8191210140077751713934) (lf 140200686117051) (lf 9371954918371161194654)) (node (node (lf 7379382255801213173892) (lf 1736788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 30239724216359) (lf 127008023060679) (lf 139104127590605)) (node (lf 29139004465157) (lf 7449468967) (lf 16040845519) (lf 70927023611969)) (node (lf 88520954929289) (lf 101717107875993) (lf 14832853147) (lf 3309873))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 53328528777233) (lf 11806208975238779502624) (lf 1013431976714764496)) (node (lf 918828892453707908) (lf 127005875364007) (lf 12101532530700077023240) (lf 140203773255855)) (node (lf 117110136316053) (lf 1450033) (lf 123709085573265) (lf 3482023)) (node (lf 32437673631771) (lf 1548349) (lf 139103322218715) (lf 3408193))) (node (node (node (lf 13355901063) (lf 109961363914776) (lf 13355901063) (lf 13355901063)) (lf 88521223381137) (lf 1613893) (lf 61029942616135)) (node (lf 927837191354310790) (lf 128104447385737) (lf 14631420108) (lf 1024053)) (node (lf 47832446984211) (lf 106114751766673) (lf 121510599237781) (lf 3424537)) (node (lf 51129505521685) (lf 139100906021045) (lf 9298167940976811344028) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 139648580960286) (lf 84122371432583) (lf 84122371432583)) (lf 55528357437477) (lf 954875284611965060) (lf 128108608659625)) (node (lf 1812127763) (lf 7315267629) (lf 15906611405) (lf 16980476092)) (node (lf 100615985488007) (lf 103366241058964) (lf 123709622509781) (lf 3309863)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 105784551419033653416149022) (lf 3277149)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 35736342749213) (lf 140200686117039) (lf 53332690051153)) (node (node (lf 24740957921293) (lf 139652339056726) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613383) (lf 127007486173319) (lf 69826438291535)) (node (lf 83418980840616371454885892) (lf 91277957943850287122137102) (lf 1712209) (lf 3187075)) (node (lf 88520954912905) (lf 106115288604825) (lf 53332555817045) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (lf 53330676293657) (lf 11806492703664705503264) (lf 1013431976446263456)) (node (lf 43432789811215) (lf 1035923583082487942) (lf 119310502109321) (lf 16040960177)) (node (lf 117110136283269) (lf 35737416605713) (lf 114912724066449) (lf 3490055)) (node (lf 102815008792731) (lf 35738221977645) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 123705863938193) (lf 55531042054213) (lf 1612349146718330918)) (node (lf 82209907429036952849072140) (lf 8560081976655523119240) (lf 7315529805) (lf 1675407237814321204)) (node (lf 84023517438318590189256710) (lf 11879653521) (lf 118761551593620) (lf 3244315)) (node (lf 85837127537679366701088780) (lf 139101174472885) (lf 1826911) (lf 3391821))) (node (node (node (lf 110511187370119) (lf 123157382692916) (lf 110511187370119) (lf 110511187370119)) (lf 55528894341157) (lf 47834058006599) (lf 15638241449)) (node (lf 1220629) (lf 12684992677) (lf 5436465223) (lf 2089087)) (node (lf 7895918115861830975622) (lf 1396149973036613654) (lf 123709622509721) (lf 3457321)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 123710025162959) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 105014166282383) (lf 69823216705567) (lf 140202833862815)) (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 56630687883271) (lf 1639378441399468076)) (node (lf 46731190509587) (lf 15906218125) (lf 14027448519) (lf 1720445434923434046)) (node (lf 10330320810210796666888) (lf 1396149973036613654) (lf 123709622395033) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 35736342749201) (lf 140200551768223) (lf 12987084341976450695200)) (node (node (lf 95118293082253) (lf 2080894) (lf 95118293082253) (lf 95118293082253)) (lf 100617059377319) (lf 1035945575865442438) (lf 16040911055)) (node (lf 117108525670547) (lf 12819226791) (lf 53331750363153) (lf 3293443)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 53332555767837) (lf 3473719))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (lf 123705863954589) (lf 106115557171377) (lf 130307497435301)) (node (lf 113809185431687) (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 130857723297968)) (node (lf 47830433718291) (lf 97318524493969) (lf 123709085524113) (lf 3178773)) (node (lf 837756402579759250) (lf 68723839311901) (lf 123709890863261) (lf 3375433))) (node (node (node (lf 40133315338245) (lf 105563719991326) (lf 40133315338245) (lf 40133315338245)) (lf 123708011454609) (lf 125907840344261) (lf 57731273498665)) (node (lf 7674638247921714299016) (lf 163831125229612) (lf 14027432133) (lf 1892535)) (node (lf 87421443301511) (lf 103916265447589) (lf 188022797295686) (lf 3522845)) (node (lf 121506572230797) (lf 139100905971885) (lf 69825498701911) (lf 3539285)))) (node (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (lf 8191210140627843104918) (lf 96114251527134608856825886) (lf 140202699514015)) (node (node (lf 110511187435657) (lf 1638472) (lf 110511187435657) (lf 110511187435657)) (lf 1026915284316102788) (lf 118211393167559) (lf 15906676909)) (node (lf 29138736029701) (lf 7449485359) (lf 14966972615) (lf 140203706269886)) (node (lf 1261025489527685128) (lf 101717107974297) (lf 6376104027) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 35736342732825) (lf 9371806279240076607646) (lf 123710025212121)) (node (lf 774704907479523460) (lf 127005875314855) (lf 12101532530700077023300) (lf 16040714415)) (node (lf 117108525703317) (lf 16040583343) (lf 14027448521) (lf 3375365)) (node (lf 7969822190145161576584) (lf 12685107355) (lf 68725718491165) (lf 3162431))) (node (node (node (lf 10134610055) (lf 1179664) (lf 10134610055) (lf 10134610055)) (lf 106113677910161) (lf 869299194305052832) (lf 129757741613220)) (node (lf 96217938911367) (lf 101716705222821) (lf 1695949) (lf 129757943038128)) (node (lf 30238247673863) (lf 11879702673) (lf 1744981) (lf 3293463)) (node (lf 1286173) (lf 106115557187741) (lf 139103053717661) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 125354929586206) (lf 40133852274697) (lf 40133852274697)) (lf 8265006124671624773776) (lf 125908377247941) (lf 1621353597059760168)) (node (lf 1204243) (lf 12483674284) (lf 14832738501) (lf 14020102025498287898684)) (node (lf 118207768879239) (lf 103366442524836) (lf 1540282755446259734) (lf 3178789)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 69825364451415) (lf 3490135)))) (node (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (lf 1318945) (lf 106115691372719) (lf 9371954918370892693662)) (node (node (lf 7379454313395251101828) (lf 138552693194836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 56628003282983) (lf 118210990497927) (lf 139104127590573)) (node (lf 46731190509573) (lf 4228243471) (lf 14966972559) (lf 70926889394241)) (node (lf 119307817394327) (lf 106115288703145) (lf 14967070875) (lf 3326257))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (lf 53330676293661) (lf 11806492703664705601584) (lf 8302034753247350751392)) (node (lf 1171471) (lf 127005338427527) (lf 12101532530700077006856) (lf 1144045712428351662)) (node (lf 99516339626117) (lf 35737416622121) (lf 14027448465) (lf 3514795)) (node (lf 50029859676187) (lf 35738222026805) (lf 123709890977949) (lf 3440961))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 106113677893785) (lf 46734412161093) (lf 57731273252903)) (node (lf 1187857) (lf 128104984289417) (lf 1679437) (lf 827477)) (node (lf 47832447049751) (lf 12953460909) (lf 121510330671253) (lf 3473689)) (node (lf 33537050976269) (lf 139100906021021) (lf 9298167940976811278492) (lf 3260747))) (node (node (node (lf 92918464454791) (lf 1376296) (lf 92918464454791) (lf 92918464454791)) (lf 29139809902597) (lf 1026932878649892996) (lf 15638257865)) (node (lf 10134659219) (lf 11879686309) (lf 15906480269) (lf 16980345020)) (node (lf 118208171532423) (lf 846777897163456660) (lf 119311441764553) (lf 3326247)) (node (lf 1302559) (lf 35738356244511) (lf 123710025195735) (lf 3211615)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3342703) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53328528793629) (lf 140200686117023) (lf 70925010329681)) (node (node (lf 42333143965709) (lf 1835104) (lf 42333143965709) (lf 42333143965709)) (lf 56628540203047) (lf 1035945575865450695) (lf 69826438291503)) (node (lf 86321931657363) (lf 11879702695) (lf 53331750412361) (lf 3195139)) (node (lf 101715631349909) (lf 864792845495992488) (lf 68725987057755) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3178881) (lf 4764852231) (lf 4764852231)) (lf 53330676293649) (lf 11806492703664571285536) (lf 1013430876934635680)) (node (lf 9961593105863934074886) (lf 1035927981531652230) (lf 128107668971721) (lf 15906709713)) (node (lf 6641530511650192507012) (lf 35737416572945) (lf 15101206733) (lf 3211535)) (node (lf 120407194837147) (lf 35738221977629) (lf 123709890928845) (lf 3178821))) (node (node (node (lf 22541666164743) (lf 116558702215196) (lf 22541666164743) (lf 22541666164743)) (lf 123708011454621) (lf 46734143692805) (lf 1612345848116068390)) (node (lf 82209907429036952849055752) (lf 8560118005452542083208) (lf 5436448781) (lf 2089191)) (node (lf 84023517546408279781031942) (lf 12953460881) (lf 120960574849172) (lf 3293467)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 53332690034775) (lf 3178833))) (node (node (node (lf 110512261111943) (lf 1474612) (lf 110512261111943) (lf 110512261111943)) (lf 10773348923201055662084) (lf 56630687899719) (lf 128108474212521)) (node (lf 15944596496403) (lf 11611185293) (lf 7449747535) (lf 70927023726687)) (node (lf 7896026205551422750854) (lf 170428463505446) (lf 119311441666201) (lf 3506473)) (node (lf 88521357615247) (lf 69823350956087) (lf 140202833862871) (lf 3440993))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 105014032031887) (lf 69823216672815) (lf 122610245099679)) (node (node (lf 110511187370117) (lf 1572928) (lf 110511187370117) (lf 110511187370117)) (lf 125906229502117) (lf 12027664488512367419398) (lf 1639370194458083372)) (node (lf 15944596496389) (lf 1433647) (lf 14966989007) (lf 1720445434923302974)) (node (lf 10330320810210796666888) (lf 855785096552431766) (lf 1008925627905638600) (lf 3260715))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 53328528793617) (lf 7084410014100092207262) (lf 106390194929471084095471648)) (node (lf 112710479126669) (lf 96218610196615) (lf 1646665) (lf 16040911023)) (node (lf 117110136283283) (lf 11745419407) (lf 12396576851988690042896) (lf 3318163)) (node (lf 7969714099905612644488) (lf 4094124059) (lf 68725987057741) (lf 3506487))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (lf 88521357598865) (lf 106115557105825) (lf 129757943210180)) (node (lf 96217938927759) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 1071986469257216176)) (node (lf 17044108140551) (lf 11879702697) (lf 14027399313) (lf 3277077)) (node (lf 981871590655615122) (lf 68723570810909) (lf 139103322218653) (lf 3424585))) (node (node (node (lf 22541666164741) (lf 116558836432926) (lf 22541666164741) (lf 22541666164741)) (lf 7084274890716363292816) (lf 125908377215173) (lf 57731273269289)) (node (lf 7674638256168252850316) (lf 1433773) (lf 14832771277) (lf 1761463)) (node (lf 100615985504407) (lf 103916265447573) (lf 188022797295638) (lf 3359007)) (node (lf 121508719730843) (lf 139100905971869) (lf 53332690001951) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (lf 8191210140627843104910) (lf 106115691405495) (lf 9371954918371161194702)) (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 1026919682631049348) (lf 127007486189767) (lf 16980484301)) (node (lf 46730922074117) (lf 4228243495) (lf 16040714439) (lf 70927023841377)) (node (lf 1261025489527668744) (lf 106115288719529) (lf 6241869851) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 53328528777241) (lf 1581121) (lf 123710025179345)) (node (lf 918828891648401540) (lf 127004935774343) (lf 12101424440460528091144) (lf 140203773452495)) (node (lf 99516071190661) (lf 16040452239) (lf 114912858284177) (lf 3416479)) (node (lf 7969822190145161560200) (lf 12819325083) (lf 105181121517887267174711324) (lf 3350935))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 123705863954577) (lf 869299194036617376) (lf 1062977070777794724)) (node (lf 113810124955783) (lf 97318121808009) (lf 1794253) (lf 1024101)) (node (lf 47830433718279) (lf 106114751766697) (lf 1531274456545656852) (lf 3375385)) (node (lf 51131384569883) (lf 139101174472891) (lf 139103053652125) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 126454441230366) (lf 40134926016521) (lf 40134926016521)) (lf 1351717) (lf 117111747289221) (lf 15638257893)) (node (lf 1543675923) (lf 3288703013) (lf 15906480325) (lf 139104127525053)) (node (lf 100615985488019) (lf 103366442524820) (lf 14967038103) (lf 3195173)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 69825364418639) (lf 3539287)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 18144022470681) (lf 106115691372703) (lf 9371950412022486253726)) (node (node (lf 7379454317793297612932) (lf 1753174) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 30239321546759) (lf 127007083520135) (lf 1135037413527748780)) (node (lf 83417800140907063963435012) (lf 7449600047) (lf 16040714383) (lf 1729453183866994752)) (node (lf 119307280507017) (lf 106115288703129) (lf 122060556427418) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 35736342700049) (lf 11806492703664705601568) (lf 1013431976714764448)) (node (lf 17043571204103) (lf 819750800968704134) (lf 128106595147973) (lf 16040960233)) (node (lf 117108525670533) (lf 35737416622097) (lf 123709085556937) (lf 3547567)) (node (lf 10404369013426501148690) (lf 35738222026781) (lf 139103053766869) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123705863938201) (lf 55530505183301) (lf 61029808136231)) (node (lf 44533509398537) (lf 6789194545579406164104) (lf 5436448837) (lf 827445)) (node (lf 47832446984199) (lf 11879686289) (lf 120960776315076) (lf 3490073)) (node (lf 51131384569877) (lf 106115557138605) (lf 9298154428528259072156) (lf 3293515))) (node (node (node (lf 110510650499207) (lf 100067638165556) (lf 110510650499207) (lf 110510650499207)) (lf 55528894308389) (lf 1026937276964839556) (lf 15638257833)) (node (lf 10403094675) (lf 12685025453) (lf 8707854109071898083468) (lf 139104060407996)) (node (lf 118209782210711) (lf 1499191) (lf 119311441764505) (lf 3375401)) (node (lf 86441664234464075638292494) (lf 69823350956091) (lf 140202833862875) (lf 3318163)))) (node (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 18144022437905) (lf 105015911309471) (lf 53332689952801)) (node (node (lf 24740957888517) (lf 1867876) (lf 24740957888517) (lf 24740957888517)) (lf 56628540137479) (lf 963883583378350214) (lf 1648378493358686254)) (node (lf 99516071190675) (lf 12819243183) (lf 53331750395977) (lf 3227907)) (node (lf 101715094446217) (lf 864792845495992472) (lf 53332555816989) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3211649) (lf 2617434119) (lf 2617434119)) (lf 88521357631641) (lf 106115691421857) (lf 1876069)) (node (lf 9961593105864873598982) (lf 1384489) (lf 8560262142083443769540) (lf 15906709681)) (node (lf 7822122132367603810436) (lf 11215841098488869093392) (lf 123709085556881) (lf 3293455)) (node (lf 102815008776339) (lf 68723839311925) (lf 139103322218709) (lf 3227973))) (node (node (node (lf 40133852209159) (lf 1277980) (lf 40133852209159) (lf 40133852209159)) (lf 106113677861009) (lf 55530236715013) (lf 1071984270166769830)) (node (lf 97317584773257) (lf 8560118009301034123400) (lf 6241755205) (lf 2089175)) (node (lf 87421443301523) (lf 7084346957107568115856) (lf 990910679573102740) (lf 3375389)) (node (lf 85837127663781805736230924) (lf 139101174472877) (lf 69825498701915) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 10773348927599370608644) (lf 47833655336967) (lf 15638012073)) (node (lf 29138736029715) (lf 15906218149) (lf 6375989319) (lf 70927023595583)) (node (lf 1253401) (lf 170428463505430) (lf 123709622493385) (lf 3522857)) (node (lf 105014166282395) (lf 69823350956079) (lf 123710025162911) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229e10d83fb086d 0x217a454c47d0ac9 0x20943fe48ab8b9a 0x1894457c753115b) (w 0x22ce20487069163 0x104e209841b05d9 0x1d3c39c87e70ad5 0x22de2f388b5831a)) (q (w 0x1f9a45cc5e70ad5 0x22f63e288bb906a 0x1fac39988090cb9 0x199c14c856b0e67) (w 0x20d43cf48bf88fa 0xdfc461c74f1183 0x444463c189118b 0x17ac38788b29193))) (q (q (w 0x20b6417882c9197 0x233602e80670005 0xa4e203829306f9 0x392467c1510311) (w 0x234626980b3018a 0x1564344802d08e9 0x1d3a469c6f10aae 0x235e2b388d59176)) (q (w 0x236e03688d9831a 0x1fa439888370e0d 0x237e0aa837e91bb 0x159a470c8351065) (w 0x5542f888e391ba 0x17ec246857091cb 0x23a6234855a91cf 0x52c45c48eb8276)))) (q (q (q (w 0x23b612581ac9173 0x1046208841905d9 0x224a477c2490359 0x215c478c88d0b06) (w 0x22742c2888c91e7 0x1d8247bc85711eb 0x4cc2ac4761905e 0x21c4128888691f3)) (q (w 0x1a2437848fb913a 0x23fe41487d091fb 0x221c480c39b10e9 0x24161ed86f49207) (w 0x20cc483c8350ff1 0x21d2485c6291213 0xf9437a490d8732 0x222c2c1888e921f))) (q (q (w 0x16142c088889117 0x20943cd48899116 0x222e24a80568f37 0x223e404881f0fd5) (w 0x191a488c82f0fc1 0x241c3f349138d12 0x1ffa48ac565120f 0x245e3db87ff9002)) (q (w 0x215a48cc4390c52 0x118c2ab491b9206 0x2436486887c923b 0x1c1a48fc4950ae1) (w 0x20d43d8492187fa 0x5663a481589247 0xdf43a4c8c10f61 0x249e11f8208924b))))) (q (q (q (q (w 0xdf2494c34f05d9 0x157a188c3150622 0xd64228492b88c6 0x24be11f820a925b) (w 0x18f2498c79f06f9 0x4cc44949338a86 0x1a2437c493590fa 0x1c9e393874c926f)) (q (w 0x132c3c487f70fad 0x49c1b7474d85ca 0x24ee1ac84489273 0x153a49ec4950015) (w 0x76c3b187310fc6 0x107422741db8b4a 0xecc37a47318492 0xb94395878a8fc7))) (q (q (w 0x24fe02a82dc8f17 0x22ca4a0c3e70de9 0x1562459c6271212 0xbd417649438b9a) (w 0x1e664178798928b 0x173c4a3c68f0df1 0x252e2e689409293 0x4e44a6c3e706dd)) (q (w 0x25461528386929f 0x10ec419c9231065 0x21ec13188789247 0x254e2fa891e90f3) (w 0x15c24aac257034d 0x20d440249578bfe 0x256e34486c292b3 0xb924aec5c30c65)))) (q (q (q (w 0x16fc37a47898f12 0x92c302863a92bf 0x258e2e3894092c3 0x14342c884ed09a5) (w 0x1b324b2c63b0c7a 0x159a4b3c69106a2 0x1fe44b4c7390fce 0x19fc1ac82de92d7)) (q (w 0x9541f0845092db 0x25c63a4843692df 0xdea4b9c08d034d 0x1b3c42a437b8e92) (w 0x25d61fe837c90ab 0xdf24bbc7b1086d 0x1ed24bcc3fd12e2 0x183a4bdc779104a))) (q (q (w 0x119c325497d8b2a 0x260629c84c892ff 0x8a4428498388c6 0x1cd43f6856490a3) (w 0x17941be87358f4e 0x20943f4498587fa 0x15924c3c8370fd3 0x1f1a4c4c7390fce)) (q (w 0x262e3fe87c7904a 0x263e314898d8966 0x1e8e41b88250f45 0x264e383899186fa) (w 0x1c7a421c06f1085 0xc3c289959046 0x26661f282ec932f 0x26624cdc8250ef1)))))) (q (q (q (q (q (w 0x26543e9499987a6 0x15924cac4cb0006 0x16ec2cb499d8bca 0x1a4c323499f837a) (w 0x268e1fe843a9343 0xf561ea83e905d9 0x18a41f4c9090e0d 0x10a24d2c4010bd6)) (q (w 0x269e108820b075e 0x1fb2394c72b0e51 0x1fb63d3872b9002 0x10da4d4c3fd1325) (w 0x26b631289ab922e 0x1b0a48ac9150c49 0x18924d7c6cb05f2 0x26bc34b49b1920e))) (q (q (w 0x1fb41c049af8d86 0x22de0a588b69367 0x1df43e5c8010f95 0x1d624dac2c90966) (w 0x26de0c787598e6e 0x114422783dd0821 0x1c7c00149b98486 0x1ce449849bb8e42)) (q (w 0x22c6458818e9263 0x1b1436584e90d2d 0x26fe33484b0937b 0x6324e0c1bb0419) (w 0x1c44df49c380d6 0x1de64568778937f 0x1ea23bfc7370efd 0x1ea61be87378e6e)))) (q (q (q (w 0xb92456c2a905d9 0x262c3154997932e 0x1e163c282e4938b 0x132a4e3c0710961) (w 0xf2c17647d38fa6 0xf8c1e882ec9393 0x27360de85969397 0x1a2432449cf8c12)) (q (w 0x274e17d836e93a3 0x23260a484091191 0x1d543e4c81f0f91 0x25d24ebc18f13ab) (w 0x23224ecc7390f3e 0x2840f948c98446 0x1cbc3f0854e93b7 0x1f863da843a8e5f))) (q (q (w 0x63c4eec8af0c55 0x27860a4838293bf 0x278e11d822f10b5 0x1d424f2c8c30319) (w 0x1c6400149e79222 0x10244f047198e36 0x26ce4d985688e37 0x1d543bdc81f0ef5)) (q (w 0x27ae46a856893d3 0x18924f6c5a50c49 0x5340c649ef845e 0x1c7c466800313e3) (w 0x88c45b471f8e42 0x1d4e41287528e43 0x3ec0c448b78f6a 0x27ce1fd8382919b))))) (q (q (q (q (w 0x27d62f289b11339 0x63a431c14b10c5 0x1fe431249f780d2 0x27ee238864a93f3) (w 0x27f621e88b70319 0x63a4ffc0710319 0x19a41634a01821a 0x1e7c1c04a0384ee)) (q (w 0x6e40f747398e72 0x281e05280e6940b 0x28262b589070c51 0x39a4eac9d50319) (w 0x11c42af4a0b86ae 0x280e0388a02941b 0x494507c1b901f1 0x26de4db88029423))) (q (q (w 0x1dda509c07f01c5 0x1e7e3cf8a15906a 0x7ba472c40911c9 0x23fc3fa4a17837a) (w 0x28450947f58996 0xfb61d683ec91ff 0x10f2509c091035d 0x1fb42b44a19867a)) (q (w 0xf5c4e44a1b870a 0x287617d83ee9393 0x1c1a1bdc37b0875 0x286a50fc5f10802) (w 0x13a43624a1b82aa 0x27a40c744e98d96 0x288e03882c89443 0x289623e85f10ad5)))) (q (q (q (w 0x113c22583491391 0x4fe07a813e944f 0x61a17cc2f90de5 0x113a514ca2511aa) (w 0x31c0744a2b8696 0x6cc0da874c945b 0x28c64128836945f 0x10ae17382e90855)) (q (w 0x28ce003800502f5 0x21223f3ca150fcd 0xbb2424c07100d6 0xbb21eec3cd07ba) (w 0xd542284a3586aa 0xba4146836c946f 0x28ee17e81f29473 0x28f634d869d0e99))) (q (q (w 0x6b251fc5430991 0x20dc3854a418092 0x2722521c807104a 0xf5c51b4a458696) (w 0x291e29b863c946f 0x290c32d4a498b86 0x28c651888069487 0x112c22883550821)) (q (w 0x202640f88089497 0x18ea526c5310c75 0x17ec31d4a4f8bfe 0x171431e4a518a62) (w 0x201650a880494a7 0x6c405b80b9132d 0x8640fc81fb0366 0xdbc1d58a1c932f))))))) (q (q (q (q (q (q (w 0xd4c2084a1586e2 0xcc250ec44b08a2 0x105451a4a55818e 0x28d62258451081e) (w 0x159a52bc1bb0761 0x6ec0f74a59930e 0x297634486f294b7 0x156a4a2c31f1289)) (q (w 0x104c5154a5f8266 0x13d627a80b294c3 0x28ba394c7290005 0x8640ee81df0136) (w 0x8662fa85708137 0xd2c227832d0d91 0x299603784b494c7 0x114422784151391))) (q (q (w 0x29a6063821094cf 0xdc2535c0c101d1 0x274c1b84a6d8512 0x1c002817c93a7) (w 0x1ee63dd87b894df 0x108c1c383270421 0x29ce18e838694e3 0x287a53ac47d0cb9)) (q (w 0x1c4452cc5f114b2 0x156c233828c94ef 0x19d42634a7986e2 0x10442274a7b8a86) (w 0x20944034a7d84a2 0x20962df8558900f 0xf3c17684151455 0xf3c1764a2b87be)))) (q (q (q (w 0x942ad4a7f87be 0x1dae3dd876a9503 0x23e224bc49714f5 0x248a53dc5810b7e) (w 0x28d2491ca1f0802 0xdba533ca67148a 0xbf41464a8387b6 0x15e44734a85804e)) (q (w 0x2a1e2bb8a5e91cf 0x29d247fc25311fd 0x52c5124a758cc6 0x27ce0aa89f2944b) (w 0x287217cc3e505f1 0x1c4c4d24a1d849a 0x2a263888978934b 0xa392c7250005))) (q (q (w 0x1c8c001471d8e3a 0x76396801c8007 0xb92021c73b0085 0x1e0c17247238f02) (w 0xb963c382e48e5b 0x132a18dc78d0635 0x1f44265473b8f9e 0x1e0e3ea84ca8f03)) (q (w 0x132a3c3c7d70995 0x1f6c27144cb8fb2 0x1b6e41086da89c7 0x138a3b3c8350ecd) (w 0x207c18d44e3905e 0x1d5e40087568637 0x10a3b4c8010ed1 0x1eec3b240439002))))) (q (q (q (q (w 0x1d0e3dd87428ecb 0x1f023c6c8270f59 0x209c40a47ad904e 0x1c8e41387228f77) (w 0x1dba39dc8270e75 0x20a438e476f9052 0x1cb6414872c8e3b 0x1efa3c0c8290f01)) (q (w 0x208c3e147bf9046 0xe40c80028f83 0x1e0a172c81905c9 0x1fdc39f47839032) (w 0x1d763fb875c8e7f 0x1e1a392c7f70e49 0x1ebc3a047878fee 0x1dd63d787748e83))) (q (q (w 0x287a3cac7af0f29 0x133c46947af8e22 0x1f3e11489a48f87 0x23423e8c7111245) (w 0x1d2421947d5800a 0xa323a4c3fb11be 0x1f5e1b889d30046 0x19e42a1846b0991)) (q (w 0x5ac0b0800a8fb3 0x1fde1fd88de8fb7 0x20ec400c73706fd 0x20661428370902b) (w 0x207e2a1867f098d 0x18ca410c28306e1 0x209e30088238a62 0x1be23a4c3bd0e91)))) (q (q (q (w 0x52443848298b9a 0x1054227482f86fe 0x23464bd82c4906b 0x156a469c6990e09) (w 0xecc21e49238aea 0xc7c19580e0934b 0x2a36015836c9517 0xc7c1768a399472)) (q (w 0x2a0c228844b05f2 0x2a4654281f2951f 0x63c4f3c9e70a9d 0x12d2549c5a50216) (w 0xf6c54749c5938a 0x28e651c836e951f 0x2a561a9834905d9 0x1c1a54bc1431375))) (q (q (w 0x41c0c74a998bbe 0x2a7614c865a9537 0xb222f0c5e10c49 0x267a1bcc18d06f2) (w 0x5c407c499f8c0e 0x2a8609181b9153f 0xde63bf875906f1 0x5743a5c0030e95)) (q (w 0x2a8e0a6872882bb 0x63c0c6810f0202 0x50c0808188954b 0x19c02e8728954f) (w 0x2a965538aa51553 0x2a64553c9090c49 0xdfa555c59b0bbe 0xa5c3948aad8286)))))) (q (q (q (q (q (w 0x2aa416582c904f2 0x1b9c4414297955a 0x2abe2ef86249553 0xe241b64ab18b36) (w 0x3ec13783729567 0xf2417287aa956b 0x63c55a82ca85cb 0xe00187468793)) (q (w 0x2ca3a3c59f155d 0x5240c647ab89e2 0x2ad60178474955f 0x62255bc5cd0de9) (w 0x2ad255cc14301fa 0xa6432e4ab589de 0x2af614b84ca9577 0xa5a55fc4910981))) (q (q (w 0x1562560c7370efe 0x2b162e68ac38272 0x1bd427985b709a5 0x172448e4ac78de6) (w 0x182c30384d29593 0x2b3607e87249597 0x2b3e038845b0969 0x2b46050808301d5)) (q (w 0x1132535c07714d5 0x10143834ad3883a 0x2a5e0a68a96880b 0x2c48fc175123d) (w 0x1564234812715ab 0x2a8a56bc5750aae 0x63c55c818d020e 0x2ae62f588709547)))) (q (q (q (w 0x11d256cc8e10e0d 0x15742788adb8052 0x156256ec13903e6 0x2b8609c8adf8aea) (w 0x29ae5688a6b0015 0x2292568c5b909a5 0x5d40054ab99572 0xc343824ae382e2)) (q (w 0x3ec0c74ae58616 0x2ba634886f295cf 0x234c3644aeb8822 0x1f7639d87dc91a7) (w 0xe241b745278a4e 0x29562118a5495db 0xe0a3cac7950995 0x2b4a577c30b0612))) (q (q (w 0xc08d4af1849a 0xc34184865a8007 0x13fc28186588237 0x140e1ed8aec89ff) (w 0x1f4a351c6a30d95 0xf6c1b64af38a3a 0x3f42d74af58712 0x1e0c4dd87f30202)) (q (w 0x1a442084af78fa6 0x18a427e870295f3 0xfdc21b4afb8bd2 0x2bfe077800295fb) (w 0x63a580c02f0015 0xfd421b4b0380e2 0x149425a43f58772 0x2c1e348828c960b))))) (q (q (q (q (w 0x2b14120857515b9 0x1744f84b0987ce 0x2c2e2ba88ea93e3 0x2c22586c017058d) (w 0x19c1654b098b9a 0x27a41654b0f84f2 0x4e42ae49e9831e 0x2a4654883729623)) (q (w 0xf263ac877f0791 0x39a589c3e515d1 0x182c29a820b03ca 0x7960ba80c109a6) (w 0x2c56064853501cd 0x1a1e3c388130d0d 0x632409c81d0d3d 0x2be43664b17915e))) (q (q (w 0xee457e4b19889a 0xcd419c878895fb 0xe2420b84489637 0x34e06980e4963b) (w 0x262e314898b0969 0xb2256ccad90f61 0x248258fc43b12f6 0x2b8442f4b21954e)) (q (w 0x16642d185ab1126 0x2c8e1e2885e95c3 0x227a592c9091241 0x274c53c4b278d9e) (w 0x2ae253cc8eb024e 0x12542b886df02ea 0x1b9c1d18a790016 0x10da55cc8eb0bb6)))) (q (q (q (w 0x1b544494b298f72 0x1ee44d283c89657 0x26364c6862a8793 0xffc4d2c3c10f11) (w 0x2cb621d843d07ee 0x10da597caa9112d 0x16bc1db8ad995b2 0x1cec3a687f107ee)) (q (w 0x1d64573855c9663 0x18a44c5880308a6 0xb2401f8af695cf 0x266c0c6818f161e) (w 0x16bc59687b50ea6 0x19a439d87870fe2 0xfdc383473b80e2 0x1b9c44b47f18e9a))) (q (q (w 0x1d4c3da843695ef 0x1d34551caa3076e 0x275a587c5a90996 0x224c5488acf01f6) (w 0x217c1f38b090482 0xcd419c884d161e 0x19a444382bf067a 0x275e2cc8071113e)) (q (w 0x2b3c25a84df0e75 0x186c4eb83c90f9a 0x1c444f86691146 0x17a444383fd0e26) (w 0x137e2f588710bbe 0x1d643e98aad0e3d 0x200c22f84570e6e 0x1c4334862b138a)))))))) (q (q (q (q (q (q (q (w 0x217c5848b2a8c37 0xce4426874d1546 0x1c444f833d066a 0x266c14b471f8996) (w 0x10ec3d887b51182 0x186c28f84cb0e3e 0x177c2f5887109be 0x227c33488a30bd2)) (q (w 0x137e44383fd0e26 0x262c573845b1125 0x20ec3ac8aa488b7 0xcd43f884cb1662) (w 0x1cdc417471f8672 0x224c42f883b1612 0x1c7c2cd859f1532 0x1c4c451833d109a))) (q (q (w 0x166e36f88a507fa 0x2a64460899b1579 0x10ec41d87b10f6a 0x136428e859b0792) (w 0x227c334859908b6 0x221c1fe871300e2 0xf2636f88a509be 0x2c8222dc8e11241)) (q (w 0x229438984df0792 0x225c4468b2f0dbe 0x63a1e4cb27110e 0x238438444df916e) (w 0x10ec41987088b37 0x2cac2ba8ab88e3f 0x2b5a39dc2bf02fe 0x73c21b482f9596)))) (q (q (q (w 0x1d4c3b387b503f2 0x21c40a481890e9e 0x16642ac80fb105e 0x2b2442f8b210aea) (w 0xff43898575158a 0xf24597873b1656 0x1b7c45288a3113e 0xf264438897164e)) (q (w 0x1cee5718acb0ae1 0x12d23b3c8c106fd 0x2b72417c7550f92 0x22de1ec82590b96) (w 0x225c4c5c6df1149 0x186c1bc880293af 0xde603886690c56 0x2a461ec813915d9))) (q (q (w 0x122a551c5990de9 0x256454e87c113e2 0x1fe438087d30eb2 0x18ac30d84571006) (w 0x1c4334898d138a 0x1bd2245c5df0bd2 0x2014163461b8b6e 0x9bc14c8a9d100b)) (q (w 0x3ec37183731142 0x1c444f8669031e 0x115c4ca4aa5911a 0x1d543e484b508be) (w 0x19a40a1814d154a 0x2a964468071113e 0x2a9455cc8c50319 0x1c424586ff0dfa))))) (q (q (q (q (w 0x17a42ef8aa91546 0x2c9c45183db13ae 0x227c44b83c9111a 0x2af6575844c8917) (w 0x14944268acf849a 0xf6c44683330916 0x21c41e48b271146 0x132a245c9d70bd6)) (q (w 0x1f2414b84b508ae 0x1d3c3aa88c10ef6 0x1bfc37e8aa5031a 0x1c444f866906f2) (w 0xa5e2ef85e9111a 0x2b04348883b11a5 0x93422683f10822 0x147c42684cb06ba))) (q (q (w 0xa5c28d861d0a4a 0x21c45548aa30916 0x225c2f485df0bd6 0x275c44f888d0cd2) (w 0xf2459388a307b6 0xde614c82c6852f 0x1b8c1b988a104de 0x1d643bf818f01f6)) (q (w 0x1c433486231006 0x10240a48ab88917 0x187456788708c3b 0x122c292884d06ba) (w 0xa5c37388831546 0x275c59388a307b6 0x225c44f888d00e2 0x1b3c45142978792)))) (q (q (q (w 0x18764f283828917 0x9341ae8abd1145 0x3a406389c90d9e 0x21341ae8547049a) (w 0x234e44f805900d6 0x121c13c88050cb9 0xa640a1814d0e52 0xe0c3808a9c890f)) (q (w 0x6343a788c112b2 0x1f0424348058532 0xdf2243c7d30996 0x1cdc4ac8a9d0e02) (w 0xa6431588030ff2 0x2a743d4880a8f83 0x1ea614c86ff0dfa 0x27961ae824d0899))) (q (q (w 0x1ea43e08523109a 0x1a442088805090e 0x166437186f31142 0x1b3c45183db0dea) (w 0x2aa42ef85e9094e 0x275c2f58871112e 0x151c1268b18890f 0x1b8c45047a986ba)) (q (w 0x121c402c6650f83 0x275c2f5887111a6 0xa5c1e48897113e 0x1bcc5838372890f) (w 0x134c24684c10aaa 0xf6c56486f50b6e 0x15d447586cf1146 0x151c02c889f057e)))))) (q (q (q (q (q (w 0x227c595806b109a 0x234e14b83c9112e 0x2a960fd87410179 0x19740a084790ae1) (w 0x1fe43ac8959031a 0x2b843124ab99006 0x230c38d4ac18e1e 0x50443888c3831a)) (q (w 0x134c24685710e76 0xf6c56486f50b6e 0xa6455c8ac11146 0x15d447586e31142) (w 0x2b3e35284d29573 0x2caa461c1491185 0x234c40288971572 0xf2444b889f1552))) (q (q (w 0xf264eb8487052e 0x134a249c493098d 0x2b02402c52d0a72 0x156c45180fb136e) (w 0x2cac2ba84631592 0xa6446188711596 0x227c46986e31142 0xa5c24383c91552)) (q (w 0x232a14bc9d7112e 0x2b421e4c71b0f46 0x121e1ec8add116e 0x14d400580a101cd) (w 0x22dc2dc81e50192 0x2a841ec8add090e 0x121e44f8b2b06ba 0xd74243854714d5)))) (q (q (q (w 0x221c438884d1542 0x8ec111823910be 0x225c14b8215045e 0x156c2768474852f) (w 0x1c09384878ab2 0x175412080e28f47 0x38e26880c90a6a 0x10ea45bcaa70e0d)) (q (w 0xff41bf48c389be 0x1c4c2f587069197 0x26de39b880a91a7 0x29ae2f485df0f0d) (w 0x2a9e2f485df0fa5 0x10ca498c9310eed 0xb1a55cc2c912f6 0x166c3fc4ac19262))) (q (q (w 0x2b5e48b86248b37 0x18921b3c3670de9 0xd2c1764ae18b56 0x2c4c2094aeb86aa) (w 0x2c3e24684d29613 0x1ec258cc34d01cd 0xff43b34b218ece 0x1f863a987e0965b)) (q (w 0x2cc603b8547098d 0x2cce2638025097d 0x10ea59ac477097d 0x2cde1fe8b2d0f62) (w 0x156a59cc7790591 0xa6458f4b3b824e 0x2a36546836e967b 0x26ba59fc7591015))))) (q (q (q (q (w 0x29c0f949af8d52 0x1a3c2e486f09683 0xd3406380e69687 0x4e44e5836e968b) (w 0x17ac200871e968f 0x2d2e0a488689693 0x1bcc5468b0706d9 0x2c125a6c3db160f)) (q (w 0xfec1bf4b0580da 0x13bc23a4b4f8292 0x2d4e23c84ae96a3 0x7ea27fc4ff0c51) (w 0xe025aac14907f6 0x1e143928a97053e 0x13ec32c4b578f12 0x13fe27f8b5989fa))) (q (q (w 0x1a825adc4790959 0x7c0734817902e 0xcec21e4b5d81d2 0x176426785d296bf) (w 0x176629286288ba7 0x7c0594b618472 0x27b200fc0e701d2 0x148c31349ed846a)) (q (w 0x180c295863a8a47 0x21c09781ae8c4f 0x2d962df855e96c7 0x134a515ca2b1469) (w 0x25ac3124a358a7a 0x2da6158838696cf 0x6ba5b5c6910df1 0x5940d64b6d80fe)))) (q (q (q (w 0x28dc209844a96df 0x2dce2cc8b6696e3 0x2dd60d48047035d 0x3aa5bbc9d30519) (w 0xa1c3244b79814a 0x179c3144b7b8d1a 0x1fc0d24b7d8452 0x146c3644b7f8252)) (q (w 0x2e0e23e856a9703 0x26e25c2c291070d 0x2ada1e6c3cd152a 0x166445b49b987c2) (w 0x15ac4478658970f 0xf361e68a1c9713 0x15fc50ec4670aad 0x2e362b985589717))) (q (q (w 0x1b325c7c5bf0df1 0x28c43824b918a86 0x16742ee8b669463 0x2e562a1863a9727) (w 0x24b25cbc1510ad1 0xb42ac492d872a 0x8bc5494b998aae 0x16944f381889527)) (q (w 0x18aa4f3c10b045e 0x4240c44b9b845e 0x2e7e11d8188973b 0x2e8608585a50a9d) (w 0x27b62f2871313d9 0x1c32400c8010fdd 0xcbc1084ba38d56 0x160447c4ba58e1a))))))) (q (q (q (q (q (q (w 0x150c2bc8632974f 0x4dc234855e9753 0x2eb62a486389757 0x1c323ecc0870fb1) (w 0x2ec63548baf8c02 0x71e12a8249038d 0x29725d9c2490351 0x11c42ae4bb587b6)) (q (w 0x2ee6233855a976f 0x2eee354860d0e19 0x1a3c599cb331669 0x2cd65c885430af2) (w 0x2ef634a83df0de5 0x18ea5dfc5bf1731 0x23540c44bc18a66 0x8ec1fd88b691ab))) (q (q (w 0x2f1612389729787 0x2e822b6c8d50ad9 0x156a46ac7b31222 0x1b1a5d0c55909da) (w 0x1aa43864bc78d4e 0x2f2e59084369793 0x2f3638a82290c49 0x15625e7c33d0875)) (q (w 0x1c444904bd18b82 0xfec39a88de97a7 0x2f562de855e8e6b 0x5d424cc4990ae1) (w 0xfec114843a82eb 0x2f663b487a697af 0x5245a783fb03f2 0x2f7629e863c97b7)))) (q (q (q (w 0x2f7e37983650c91 0x6325f0c5bf0de1 0xa644c94be380da 0xa644c24be587fa) (w 0x26ce14c89b2930b 0x248a5f3c5e517a5 0x15d4564492388ce 0x2fae096894297d3)) (q (w 0x88c3124bed8aee 0x2fc61ef86f497df 0x10da5edc22117b5 0x17fc48f4bf3845a) (w 0x14dc23284c0923f 0x9741ec81ee8a6f 0x2fde110843697eb 0x47c07c4bf987f6))) (q (q (w 0x254c2694bfb82c6 0xc94227495391ce 0x12625fec34705b2 0x14dc4a9449982da) (w 0x14de03d816d092a 0x1c324a9c5f70b2d 0x155a5ffc5070a12 0x5444654c0189ca)) (q (w 0x242e48587089807 0x23723ebc0910fad 0x30162f283fd0e26 0x301e2a080a701d5) (w 0x2972604c3e7126d 0x14b43654c0b87ce 0x1b3428486c4981b 0x19e423384be981f))))) (q (q (q (q (w 0x1a02608c48d0a5a 0x8d421b4c13857e 0x305e35486ca982b 0x112a60cc5e70c49) (w 0x15dc2ac4c1b8492 0x4845dc4c1d8266 0x308603d81ac983f 0x16fc2ab4c2382d6)) (q (w 0x309e0998370984b 0x96012802d0355 0x6923ebc7d70355 0xe2c40c4c2984ae) (w 0x133429889ae9857 0x272c2108a56935f 0xd5c1a68c2d85da 0x47c097800a985f))) (q (q (w 0x30ce142836c9863 0x1b12494c3431251 0x1be41ea86a7068e 0xaa41a382de986b) (w 0xb42aa8476986f 0x100c203874c88ef 0x30ee017828a9873 0xa8261ec64705f6)) (q (w 0x30fe32c865d0626 0x310611e8229108d 0x3e2428c23b10a1 0xebc0e54c43824e) (w 0x31160a8837e875f 0xeac1764c479182 0x1bd437883031893 0x313610b8b9c9897)))) (q (q (q (w 0x18a2105c3af0415 0x274a113c525044e 0x2342c343af825e 0x24722c3c1a50352) (w 0x17942b3491d8b7a 0x1e9c3958566989f 0x237c629c15518a3 0x31564708a1e91bf)) (q (w 0x223c2b54c578f62 0x1c82447c47d14ea 0x230a62cc07108fa 0x2082461c06b067a) (w 0x8416e48218276 0x160c4754c5b8506 0x317e2f2870298bb 0x25d2630c06b031d))) (q (q (w 0x16fc60e4c638f3e 0x1e94404865a98cb 0x2f7e3448bde98cf 0x18aa634c4ef08e5) (w 0x8ac0c74c6b8a4a 0x28dc53089c898db 0x119c2ae4a6196e2 0x31be1118c1896e3)) (q (w 0x24ca606c6a91819 0x161450949338b0a 0x306e1cd8c1a9427 0x18f2638c5811049) (w 0x13642d74c738a0e 0x150c2bf863c98eb 0x1b3428486b498ef 0x1641634c798d8a)))))) (q (q (q (q (q (w 0x1a3c29e86cc98f7 0x9842a4863a98fb 0x320619986c498ff 0x247a23bc4ed08ed) (w 0x160c60f491f8af2 0x2bc61ae8af0983f 0x1f62600c4e71801 0x19dc61b47d98b0a)) (q (w 0x30462ba8c10986f 0x20923e1c5b70f85 0x86c3a44c838afe 0x2bf63888afc8e93) (w 0x14da5aac22116a9 0x1c3c62f45378afa 0x299e1c48a6698bf 0x2d22642c5311469))) (q (q (w 0x8dc4614b498452 0x38e26680e29187 0x79261ac6771869 0x134430a41e58482) (w 0x199454e46138c26 0x2a763898b488c2b 0x2d2643a807d0015 0x2b32643c28115e9)) (q (w 0x171c6044acd820e 0x212442188529813 0xc5c49882c49087 0x185414c86650236) (w 0x1a441ab86cc8237 0x214e2dd89409093 0x18f2277c4ef0df1 0x5142b449418a8a)))) (q (q (q (w 0x622645c47d1913 0xc3432d4c8d91ae 0xbc3218474991f 0x324623e86588c87) (w 0x18ca649c1510315 0x159a64ac5430afe 0x11f42b44c97828a 0x1c643a281169933)) (q (w 0x9fe177827e822f 0x6a25b6c12f16d9 0x309a64dc163023e 0x6ba5bbc13316ee) (w 0x157264ec58104c6 0x179c44d4c9f88ea 0x1794439489b8bd6 0x228a434c89b10d2))) (q (q (w 0x20641ed8873964e 0x15a44dc3970266 0x15e19786ad093a 0xdba24ec9070ad5) (w 0x226e1cb81331136 0x10541528195070d 0x241e099836e832b 0x31cc31b4ca1872e)) (q (w 0x14f42e2863898e7 0x105c1c783869947 0x329e2b98c24994b 0x31225afc23716bd) (w 0x7b40f7832b0602 0x56a624c20d125e 0x32a61bf837d007e 0x32ae09388190f45))))) (q (q (q (q (w 0x32b6023804b0ae1 0xe0e20481550705 0x32be2f685ef0e99 0x32c629f853309a5) (w 0x52c659c2210319 0x18a426c8624996b 0x32e62c88610996f 0x2fda65dc51d0e99)) (q (w 0x15dc44b4bf78802 0x10044694cbd90ae 0x1e0e3c187f291a7 0x19e44bf47f398ea) (w 0x32fe594883a98eb 0x8a4389840111a6 0xbfc17a86c691a7 0x1a3c29c86c29983))) (q (q (w 0x10f41f98b1a9987 0x8d45704cc5886e 0x331e12c844c95c3 0xb62277c4ed09dd) (w 0x7ca664c2df0046 0x197a665c3050606 0x12842b848ad915a 0x1c740ac4ccd8dc6)) (q (w 0x333e0a58c8c82b3 0xbac1f54cd18442 0xe2c1b64cd385ce 0x25ce2be897299ab) (w 0x29b208bc0ef022d 0x265266bc12f071a 0x168c5e64cd988aa 0x4c42c1855e8b47)))) (q (q (q (w 0x4ec2ae4bcd88d2 0x3376025849e99b7 0x337e0d680f5035d 0x1e7e1be879f0591) (w 0x2782670c29906f9 0x114c2a749e18532 0x317662e8b7699c7 0x6ba672c7571899)) (q (w 0x54439c4ce78262 0x204e3c5881299d3 0x33ae3248c3b0c8d 0x2a520c0511481) (w 0x2cda07bc02d01ee 0x15aa59bc23b02a2 0x2dda676c5e5180a 0x27643d84b77871a))) (q (q (w 0x23b60b388ec93b3 0x1e2a166c2cd06e5 0x22a2677c3b50776 0x33ce3d88cf19176) (w 0x33d61dc83c30e99 0x10ea67bc69d0f09 0x55445f4cf98476 0x33f60a588b499f7)) (q (w 0x1e2c40e4cff8442 0x25c64b88c449a03 0x5441fe88150e11 0x22ec64c4d038bca) (w 0x30fc39287729a0b 0x33b432b89929a0f 0x5441fe8d030bca 0x20dc3f488a88caf))))))))) (q (q (q (q (q (q (q (q (w 0x317e2f28c5f19db 0x6a2684c5e50c41 0x2b5c21e4d0b825a 0x34364f8872495af) (w 0x2f4a687c4df0879 0x2f4e1fe8151102a 0x128259ec3fd1679 0x2a5c3c24d11809e)) (q (w 0x17a434d87029a27 0x9cc19c82ca9a2b 0x14a63ee852884e7 0x1e423eec16f1421) (w 0xcfc034805f0e3a 0x345e03884b49423 0x34660a2814f0e51 0x12b24f7c5ab13dd))) (q (q (w 0x1cb43b84d1b88ae 0x34761f884368ee3 0x1e223b8c7710545 0x283268fc3ff07ee) (w 0x24440f4a0d826e 0x348e09881aa9a43 0xa3a3a5c74b1951 0x9546854ca98cf6)) (q (w 0x342e11e8bce84ab 0x1e120e8c1d10869 0x9fc1644d258672 0x19e4366427f858e) (w 0xe344a64d278d12 0x11ec4ca494d8256 0x3c5864d2988ba 0x150c33c84be961b)))) (q (q (q (w 0xe943834d2b8b0a 0x1a2433c864e9a5b 0x34c6377864c9a5f 0x34a2699c315017d) (w 0x191a694c45508fe 0x34de3448d358cf2 0x191a5cac5851729 0x1a541454d398cde)) (q (w 0x75c0e984368d2b 0x9bc19982c483a7 0xb1e5c282c69a77 0x2eb25c2c3f90f11) (w 0xd3c2094d3d849e 0x6a269fc44b08a2 0x2c2449d4d418282 0x24a4227493b87b6))) (q (q (w 0xf7c1e784131a87 0x103c4944d3f9a7e 0x20d26a2c4510896 0x35141e78a7f1252) (w 0x35162128ba2906b 0x35261b78d479332 0x8426a5c42505d9 0x33e0b280cf0416)) (q (w 0x1e22105c0a10061 0x34826a6c3b50776 0x1a243274d218b0a 0x10945d24d4f8cf6) (w 0x3546212870c974b 0x211611f82471089 0x211442c8253108d 0x211e6a386f4908b))))) (q (q (q (q (w 0xb7a5d2cba51331 0x3826a9c35b0cfe 0x16c0c64d55818e 0xd1c1a882ec9aaf) (w 0x356e0a58c4c9ab3 0x2946aec1bb05d9 0x357e1ea81f303de 0xbb266ac28519a9)) (q (w 0x1bc26b0c423083e 0xc8c4cc4d638d22 0x330c37986cd1acb 0x3122661c68f0a72) (w 0x18146a44c498372 0x150c33f86ca9acf 0x35ae30288469ad3 0xbb26b6ca7f0891))) (q (q (w 0x13ec265440f881e 0x18a45588cb71a32 0x6062f28181021e 0xf944cc8d6112a1) (w 0x2ac60af8c4889f7 0x306c228834f0821 0x103e20a840e869f 0x306e16b8ca905bd)) (q (w 0x308a624c67b0d89 0x117466c4c238b0a 0xc5e18b869e9953 0xbb234fc5310c71) (w 0x6a266ccd611382 0x2a6b7c1670496 0x215a0b7c17302de 0x22920b9c85f0216)))) (q (q (q (w 0x6042b24d718dc2 0x60639587ff0ace 0xe1a6b9c14b14ed 0xb7418f8b4901ea) (w 0xafc33e8c5b05b2 0x266415282851856 0x228c44f888d19aa 0x354e0478d5298b7)) (q (w 0x57e0af81650015 0x31aa2dac5b509a5 0x1ccc5cb4c6b847a 0x179c1148b669aeb) (w 0x180c2694d7782aa 0x35ee301869e9af3 0xd1c6bec6ad0d91 0x134a6bfc9990dde))) (q (q (w 0x30142b34d818c12 0x1240054c058bca 0x1a2433d86489b07 0x361e18f82109b0b) (w 0x244690867f127d 0x36161428d84927f 0x30ca52cc15514b1 0xb74170831d1332)) (q (w 0x19f614280910cfa 0xdd2619c6dd1141 0x31a26c4c12b1396 0xb63258649005a) (w 0x1b5444f4c6986e2 0x363632f88a09b17 0x6323f0c7e10319 0x96c5d6482f905e)))))) (q (q (q (q (q (w 0x36463e484b29b1f 0x35c26c9c8fd1b15 0x34143a74d958e22 0x52c27d88709a0b) (w 0x35fa6cbc38b0282 0x146c5ad4d998a62 0x366e6c28d8a96b7 0x11f445086730059)) (q (w 0x17142da402d911a 0x1a2c232864e8b6b 0x367630084d28ce7 0x236c4264d9f8bee) (w 0x368646288ce91b7 0x266452e4da3845a 0x36063068d809b4b 0x12926d3c4211ab1))) (q (q (w 0x36a626284c90a0a 0x2a6d5c6d11145 0x17bc6544dad8372 0x18ac48b843c9953) (w 0x196e518865a9b5f 0x237a518c31d0579 0x27026d8c5e707f6 0x14c426949c18842)) (q (w 0x31cc2fc8a349b67 0x113a6dac63d0c6e 0x137c21b4db78656 0x36e6110818889bf) (w 0x26f26ddc1bd03d9 0x120c4ca4dbd865a 0x3240744dbf890a 0x200640085669b83)))) (q (q (q (w 0x146c25484c71119 0x2674314805908f2 0x1d6445d87fb031e 0x16243f287df1222) (w 0x15340bf85610c32 0x16cc2e184d28fbf 0x142628484d28fcb 0x18dc31385b309a5)) (q (w 0x370e44688f71492 0x227444688f71491 0x189c2fc84d29493 0x2e161f98b848c4f) (w 0xf7c1e784111a85 0x370a1a7c249069e 0x350e44e88570496 0x23dc6a18a490c4d))) (q (q (w 0x227442b824b111a 0x29262f28d708c4f 0x11226a1c5f11ae1 0xe3c1ac8691081e) (w 0x36e60a58db89b87 0x269a6e2c3d50de9 0x145e35885130a2e 0x104a358c52514c9)) (q (w 0x8e44e14a65977a 0x2ef611c8c609387 0x191c32483df1875 0x323261dc68914ba) (w 0x371e0a585f1042e 0x20062f884091001 0x104a6e4c6a50cbd 0x2be42244dcb8d22))))) (q (q (q (q (w 0x1a943654af98de6 0x373e36c887c9b9b 0xbb245ec8bd0ac9 0x19c461d4dd1819a) (w 0x20060aa88009877 0x21c26e9c5a510bd 0x1a5432548019002 0xa2432546958c8e)) (q (w 0x24a416f446b88d6 0x375652e8d8a9253 0x373a6ebc62710e1 0x26a6eccdd507b6) (w 0x227a04dc1df013a 0x319c1c04ddb94ba 0x321e643840e98cf 0x349a49dc3951275))) (q (q (w 0x5444714d278a86 0x37666ec88869bbb 0x26826e4c48f1b91 0x14b46e649a188ca) (w 0x134c2dd86f49b9b 0xbb26efc9490d4a 0x378e3488de18842 0x28b26f2c6751119)) (q (w 0x1ab43614a2d869a 0x31ee63d81a49bcf 0xe0e2f88c530705 0x314e67582f50c91) (w 0x352a2ddc5bb0ded 0x11f44c24ceb8842 0x37a6148865e9a97 0x15a42b2814f1951)))) (q (q (q (w 0x19bc32445699a52 0x34a630186329953 0x8dc4f44deb8a56 0xc1c3a649e980d6) (w 0x1f9e3f382c29bdb 0xfaa6f7c05d0319 0x8b46874df18756 0x311c3a74d0f80e2)) (q (w 0x14ec05384f69be7 0x14ee34984650b9e 0x217c42685c71281 0x88410d822511ee) (w 0x250644e888d042a 0x2a094c12913b5 0xa43d549db80e6 0x2efe2b98bbe8f57))) (q (q (w 0x3722339c6790ce5 0x1c545704dc98cea 0x19f61cc867c95c3 0x20d21a7c39b069d) (w 0x240674835871e 0x316e1c58c5a819f 0x2cd228bc6af0a2d 0x1a9c02b46af9a4e)) (q (w 0x2cd614e8c8e80af 0x2cda647c6631921 0x13440674b378e26 0x47608e8ab0819f) (w 0x195a02bc32900ad 0x1c464946578e26 0x114c23c84be9563 0x37d639c874e9927))))))) (q (q (q (q (q (q (w 0x150c3618d650de5 0xfec50d4d659a4e 0x14b435686ca9437 0x8dc036818e9bef) (w 0x35e62fc8d789bf3 0x27d26fdcd451b89 0x1bda649c54f1926 0x20146498dfd8b32)) (q (w 0x1c4c6e783e70b76 0x37fe33c86891bb2 0x151c3ac8bbd1099 0x16944f68c931006) (w 0x19e43ef8dff10be 0x1c4c2f286d5113e 0x22823efcdd90476 0x37fe4548c938dca))) (q (q (w 0x63c3a78e019176 0x220c3ef888d00e2 0x16246ec823b0bca 0x22742a6856110ae) (w 0x34dc4464589914a 0x114c37288a11152 0x227c48888bb0a9e 0x27b436a87fb0ff2)) (q (w 0x373c4a6885f0b4a 0x1f7e6ec88a50bca 0x1ba425386d518b5 0x27d262dc8751b9e) (w 0x335401683e71ba6 0x1b5444f82851856 0x8ec45287130a9a 0x373c6ec87df10ae)))) (q (q (q (w 0x1f7c2c4887518b6 0x217a016c883113a 0x162642b822d12c6 0xd1c3efccc902dd) (w 0xe2c4cc84fb054a 0x258e03d84c689f7 0x19e436183231b49 0x1b5444f8d270d12)) (q (w 0x30ae0168dcf0a86 0x215c2c48b0310e9 0x322c2b484b098b7 0x324c038847d0cce) (w 0x22ec3e48dff0bda 0x21d462d874f0eaa 0x220c4528dcf1bb2 0x215c615888d005a))) (q (q (w 0x23f46cc87e48ad3 0x25145394c5b99aa 0x193429886ad0d92 0x170c2d9847309a6) (w 0x29744cc83d311fa 0x15a41c68cd70fb6 0x1b5444f868918b6 0x220c6e7854d1856)) (q (w 0x29a466c402d805a 0x16246d045699ac2 0x301444e83fd1b9e 0x376442b88a502a2) (w 0x14ec2694589805a 0x22846858dc9109a 0x20ec14882990f72 0xf9c2dd89211326))))) (q (q (q (q (w 0x373c33e887507fa 0x227c344802d0b12 0x229438985e50daa 0x2c944f6453b9bb2) (w 0x1794389853b10be 0x14ee01688a51bb2 0x229429d86271001 0xb42c4817f094e)) (q (w 0xf9c6ef865e8a77 0x11e4450885f0cde 0x1ffc2b288a913da 0x20dc41c82910fd2) (w 0x1b544908993113e 0x223401683fd1b9e 0x17946ec87130a76 0x26622c4c8a5113a))) (q (q (w 0x14f427786c30d4e 0x32a4323828908e6 0x1972277c6890cde 0xa641be867d936e) (w 0x21d4450847d0cce 0x1b5444f8d8509de 0xb41fe8dcf0a9a 0x14ec44688a51bb2)) (q (w 0xdac6a4402d8b12 0x1a2452e8bdf0c92 0x1b744508665113e 0x14ee3308cc31b02) (w 0x1b844418db11bb1 0x16646714589805a 0x1e8447e8d371222 0xa6433289f3113e)))) (q (q (q (w 0x14ec43886dd1142 0xb437088831bb2 0x351229dc88d1b9e 0x297466189991b02) (w 0x25166c588018cf2 0xb42c48a6990e2 0x375a2c4c88d1b9e 0x21c2539c15502a2)) (q (w 0x1b543fb889f1002 0x29cc2b387ef0e6e 0x1b844418dd90b12 0x16264468dcf005a) (w 0x1b84441815514d1 0x2006016888d1b9e 0x21c434c8ceb0e19 0x220c58985e718ce))) (q (q (w 0x1b744508dcf0dc2 0x2232534c02d0bb6 0x34ac44f4945928a 0x16642a784530daa) (w 0x233c42b88f70c66 0x1e9c23c89110eae 0x25044f98a1b0f42 0x22742a1894510e2)) (q (w 0x228414c880114d2 0x14ec2c485db0dba 0x1b844418dd9111a 0x30ca29dcdcf005a) (w 0x1ccc45445898cce 0x1b74450847d0532 0xb437088830b12 0x21c46a38a5c8b13)))))) (q (q (q (q (q (w 0xa6436a8a1b113e 0x176c36e88a108fa 0x220c6ec853b0b12 0xb66e7802d0dc2) (w 0x373c0168d9b10e9 0x14ee1168188805b 0x37246e6831d056d 0xe4451545898cea)) (q (w 0x6bc23b84c08e67 0x1ac11b87e09003 0x7460e8843a8fc3 0xcd419c8d2d05c9) (w 0x8ec3898cf9086e 0x270c120884c85cb 0x1fbc2cc875903e6 0x9ca467c56716ce))) (q (q (w 0x1b943c288a10cca 0x233c0c1814f1376 0x8ec07d889f150a 0x19544fa48cf90ea) (w 0x2c6c37b82c30b32 0x1c4c0c1814f0e4a 0x37f45b342c38476 0x376411d87130bca)) (q (w 0x1c9458d82ca8cab 0x19540c1814f0586 0x40408786e51142 0xff444183f70efa) (w 0x6043db883905ca 0x1ba42f2810b0e26 0xb46ec86890222 0xffc4418871119e)))) (q (q (q (w 0xb941fe840107ee 0x20e41f3837304de 0x60443e87b70efa 0x43c088810b0202) (w 0x3ec374885702e6 0x1c4c2f28875005a 0x2c6c21c41019bb2 0x5643928401080a)) (q (w 0x2d9c3dc88e10082 0xecc40187f913ea 0x4144f682350b4a 0x253442f836f022a) (w 0xb407d8377071a 0x5fc6ec87130bca 0x267419987e68083 0x372424486c70522))) (q (q (w 0x134c3d684f90a2e 0x194433589a1101a 0x19e425386890c7e 0x26443844105900a) (w 0x228414c89850ca6 0x238c0ab8141020a 0x21c411f85e507fa 0x10bc389888311ca)) (q (w 0x41634485bb1bb2 0x134c6e482911325 0xff438985e51342 0x1a242dd86791bb2) (w 0x228414c8ac08217 0x5c00781050216 0xb40e683e7022e 0x238c0ab836102fe))))) (q (q (q (q (w 0x1c4c44185e507fa 0x74200bcdd90082 0x26b43dc83b71636 0x8d42d287251006) (w 0x1c4c2f2811513da 0x173c27881f2820b 0x2284337864708e6 0x1a2400b888d1a96)) (q (w 0x8fc1f380fb0a9a 0x34472887110be 0x5fc0778105022e 0x238c016815706c2) (w 0x1c4c2f2888307fa 0x373c6c58dd90082 0x21d444e88a50202 0x63402c84c2802f))) (q (q (w 0x3be1e98a388083 0x4066168d811aa1 0x2014082c5910e19 0x1b14361888d063e) (w 0x42e35586610cce 0x1b142e8831f0209 0x23f434486791986 0x29744cc86ab1816)) (q (w 0x34c469d86c8820b 0x33c427684e70eee 0x109438685db1b02 0x223423e8a1b10e2) (w 0x228414c810b020a 0x220c4cc86ab0dba 0x1b843448a5d11fa 0x69a082cdd90a9a)))) (q (q (q (w 0x4146c5410b80fe 0x5e00b8dcf10ea 0x1b2a082c5330c71 0x269a08acc4b063e) (w 0x35e452641179b0e 0x92c6da85c30fca 0x9146bc863882b3 0x746604887c8303)) (q (w 0xb442b81730222 0x2e92161cd8b002e 0x18146b386f30332 0x18b453842e58496) (w 0x1f6c1b7899911fa 0x1016125838d19ae 0x220c14c867d12e9 0x11f417288a5080a))) (q (q (w 0x13bc0ac88a10cce 0x3ec2a68dcf0d12 0x129c6c58875005a 0x5c30c86271bb2) (w 0x1c32172c2c302fe 0x14c435486c9063e 0x1bcc3f289990c02 0x3592202c68911fa)) (q (w 0x11ce344888d0cf2 0xccc3f285310d91 0xdbc1d9843311fa 0xe0a244c689071a) (w 0x122444183838532 0x1ee440486590d32 0x11f445487ef0fd6 0x129c27788a10cce)))))))) (q (q (q (q (q (q (q (w 0x22942f8840108e6 0x302442f821b080a 0x5c01680fb0a9a 0x21c41618d8b10ea) (w 0x5e6ec8dcf05ca 0xdba016c75917c5 0x366c00b42c39332 0x32a200bc6d910fa)) (q (w 0x70c2cb42e5987a 0x1a242e38c34880b 0x1226329856488e7 0x22b2277c9990de9) (w 0xbac3538c3719ba 0x159603c800a89e3 0x21f42ddc6d7113d 0x189e37288828ba3))) (q (q (w 0x2d92316c1451919 0x25fc2bf86950056 0x24da32ac67108ce 0x19ae337868905ca) (w 0x1dca338c1251285 0x1a9c365467d8e7e 0x1f0c2368ace8d2b 0x162c3238c530d8a)) (q (w 0x1eb661d866f0d12 0x16ea3f3c5610b76 0x31c53f466b8cd6 0x224636b8890901b) (w 0x180c467c0c90421 0x23de28380e891c7 0xa3a4a0c0c90422 0x251616c8cc905fe)))) (q (q (q (w 0x26462db85c909a5 0x229218fc31f05d9 0x257c449499397ee 0x36443aa49a1802e) (w 0x16fc2e3885c93db 0xd6c2a4869490bb 0xedc4d246959b8a 0x286e2f88968934b)) (q (w 0x2812534c5bf1715 0x16fc34a4a05824a 0x14ec33b884d10be 0x224c443862702a2) (w 0x5c0a8818b00da 0x232c44346958c4e 0x54434a874f1182 0x2e7c44e46958c4e))) (q (q (w 0x5444b44a7182a2 0x2a16538888694e7 0x22ec4658c4f1109 0x1a54542874f1182) (w 0x229234ac62702a2 0xbbc21e48858dba 0x2212542c3bb06c6 0x118c6bc46958d2a)) (q (w 0x15fc2a286350992 0x21c4446884d0cee 0x5c538885d1126 0x16429d8db90d2a) (w 0x62411b82150316 0x22120c5c62702a2 0x1d3c46084639196 0x189c0a8818b0a8b))))) (q (q (q (q (w 0x1a562f28a728317 0x227a0c5c18b110d 0x16fc42ec6d711fa 0x217a538c0171126) (w 0x6241178a739372 0x227400b889302a2 0x1a543a74ac194e2 0x2214538889d1582)) (q (w 0x25c20c5c6270316 0x21f24b8c3fb0442 0x19542dd418b8316 0x1e9c3ab8ab1111a) (w 0x195643a80171126 0x2e7a231c15108c6 0x221c231889d0a8a 0x118e0c5862702a2))) (q (q (w 0x113c2a2c3cf15d5 0xfc420488fb0dea 0x18642178655188a 0x224c2df86dd114a) (w 0x313c4424655802e 0x29c60a8874f1176 0x213442f83cd10e1 0x6244e1822f0446)) (q (w 0xe8432a889d14e2 0x62c0a8837710ea 0x313a0c5c4630c4e 0x62c43e43cd9176) (w 0x337432f418b90ae 0x1a7c36086b905b6 0x134a231c6770c72 0xd1c4a2465588da)))) (q (q (q (w 0x17c23f88b494e3 0x21de372887688ff 0x11fa558c14f1bdd 0x17344e64ac1829e) (w 0x30d41548a70939b 0x11ce33b84731b8a 0x602538c151189d 0x11cc3354ba59b66)) (q (w 0x1e9c3958a71113a 0x217c44385cd1196 0x54400b81091126 0xddc0c5839f10fa) (w 0x29cc44944738c4e 0x11cc0c580170212 0x17944fc418b90fa 0x19ae11b8be288e7))) (q (q (w 0x2c6a4fcc74f0319 0x29c621e843707ee 0x2212431c15110c5 0x133c308418b8316) (w 0x17b42b34611899a 0x1c643a281188acf 0x9046af4119801e 0x18a43a38af28e8b)) (q (w 0x62c42b4a73996e 0x31cc3e18a3495e7 0x16042df89330c7a 0xef462b8436946b) (w 0x221c438885f0802 0x92c1318215114a 0x22745798a3504ae 0x218452c887697bf)))))) (q (q (q (q (q (w 0x21e45798a350496 0x2f7c43f887b146a 0x218600b889315e6 0x264443bca7f0de9) (w 0x123c4b1858890f3 0x16262db8991100a 0xef443dc8ab0de9 0x6742ac487f8766)) (q (w 0x2f346b1828f05c2 0x19fc606899111fa 0x360438648ab8122 0xd644558d3e94b3) (w 0x221c42b891b10ea 0x46e08d86a09157 0x113c228832514fd 0x30266fb899097bf))) (q (q (w 0x6ac0288559057a 0x10b4174828e80a3 0xecc1538a5d0892 0x484098809b0016) (w 0x2e405d805101f6 0x1e9c3b0876903f6 0x10240aa83850f42 0xb8437d83611106)) (q (w 0x217c148834f10e2 0x2f7c12f884d12de 0xd64048867f05be 0x29fc6e186f280a3) (w 0x24416f8051054a 0x246c43a867f06b2 0x23f2028c88710ae 0xf3c5758a7f1812)))) (q (q (q (w 0x156204dc67914ba 0x2da205cc00b0242 0x2e437a8a7f087e 0xe443998bcd0fb6) (w 0x1bbc2238d7c8173 0x1a44207443f94fe 0xe1a3d0c4490d9a 0x71c00481610576)) (q (w 0xd2c57584430762 0x2afa0e3c3910e66 0x2ee4098800b00f6 0xaee60f846717fe) (w 0x119c15d89910aad 0x16dc2ab42bb94ca 0x1a4e34986f094cb 0x188c22985990aad))) (q (q (w 0x22ec3e487f9095a 0x26443494b698fd6 0x1ce2349c60d1b02 0x37d40c44c098532) (w 0x30d60a882991857 0x23f444f866316d1 0x22ec3fc86230b32 0x11f4426856b0a4a)) (q (w 0x22ac69f888d04be 0x5fc21782bf0736 0x217c438821d0bce 0x46c30a48ab9372) (w 0x15ac44f848304ee 0x2234404872b0576 0xe0445f87a50f4e 0x55445588750532))))) (q (q (q (q (w 0x179c45086fb06c2 0x2f244c8411b90e2 0x1b5c44f88fd0d26 0x1b84441811b083a) (w 0x52c46b8d5a8237 0x9f2241c5e70577 0xd8c0ec86d7002a 0x103417183a50752)) (q (w 0x31141c0830f0906 0x1d3c3b087991182 0x54461a81890ea2 0x42411786e11106) (w 0x1e343dd811b10ae 0x217c41f883d0ede 0x1ba421789b90e2e 0x2d3a08dc8a10df6))) (q (q (w 0x9f60a885e718a2 0x227c6a784671119 0xd8c36b826f1932 0x1d3c43a87991176) (w 0x42429d8c350ea2 0x1a3c52c42e382a2 0x371437886ab084a 0xb8c42f830f8b9a)) (q (w 0x8ec43f827d10e2 0xb8e0848cd084fb 0x220a08dc6dd0235 0x221c13e83a58dc2) (w 0x369c362427d9142 0x19ec4c886a90e1a 0x2d0c6c088fd0d12 0x26442cb84d28753)))) (q (q (q (w 0x10365a1870d0d52 0x36c443883a90b75 0x21321d4c11b110e 0xbdc19e86c90a6a) (w 0x1a443d886f30866 0x108467082ed1182 0x1aa438683f1084a 0xea443a885d1322)) (q (w 0x21c46c0887f046a 0x46c44388a11b62 0x2fac42f43a99686 0x46c13e88570752) (w 0x112208dc6dd074a 0x188a13ec6f31b96 0xea62cc86ef1702 0x10960aa8c511889))) (q (q (w 0x22341d4847d0939 0x16644c880510d5a 0x25b2028c8a10bca 0x2e22349c39b0122) (w 0x1a4c446876f88fa 0x306a194c6990652 0x4840cd800b054e 0x113c0288b990ab2)) (q (w 0x10bc1b082bf0736 0x1024212885702aa 0x2bac53f83df0bca 0xf8442f821d079e) (w 0x26c44f419b90e2 0x1a4e36b888d0137 0x66c3c6c875117e 0x21c40aa88a10bca))))))) (q (q (q (q (q (q (w 0xd641cd84488337 0x20f61c188748f77 0x156460d81210ac9 0x66c19280511732) (w 0x10bc1b083df14fe 0x217c10e82bf02aa 0x20f41cd835912de 0x102421288571142)) (q (w 0x21c408d88a50bca 0x109652e85ba8337 0x424646419b8336 0x20f60a8822f0acb) (w 0x34436485070421 0x20fe4c886ef0d5a 0x84410485950395 0x1564090800b019a))) (q (q (w 0x1e340a0883f1732 0x20f442b8249069e 0x29fc42f841115d6 0x17941f083df079e) (w 0x46c0cd8425114a 0x164514419b9142 0x4246a98c1b111a 0x158442b82691466)) (q (w 0x50442f887106c2 0xb5c017855e8397 0x64c0c887db00a2 0x25440a081cb02fe) (w 0xafc41a838f054a 0x29fc450842f0c32 0xf3c57583df081e 0x21c41f0885f043a)))) (q (q (q (w 0x64615d885680a3 0x64e3fc8cf11119 0x1ab421f83a90a5a 0xf3c5758a7f1322) (w 0xaee67887c48397 0x10fe03785250966 0x2e4446847d0cce 0x1ccc12f884d0396)) (q (w 0x87402888750322 0x22842f283e110be 0x201c647405190e2 0x1c2c446889f106e) (w 0x259c34c867f0cf6 0x33c43fc40b98d92 0x14b40c986228323 0xfc420780b90a36))) (q (q (w 0x85422485991322 0x370c41a838f0df2 0x26a05cc5e506b2 0x2894349409b8dae) (w 0x52c626874f1176 0x186c0e3419390ae 0x1124574840e838f 0x217c0c98391038e)) (q (w 0x21c402880b9156e 0x1bc2028c8a1114a 0x5bc1988cc90d6e 0x254410a81cb0402) (w 0x105c41a838f054a 0x64e1e78aeb14fe 0x63c0e3ccf10e9d 0x8bc08480710c37))))) (q (q (q (q (w 0xf8442f88570d26 0x92439946f990ea 0x1c2c0c986f88e17 0x188c29286928327) (w 0x21d45de87591006 0x217c11781090b32 0x24dc2dd46938b9a 0x27944268693100f)) (q (w 0x1c2c42b81930172 0x66c4418051082e 0x46c45285e51142 0x179420488de80a3) (w 0x229443881938c4e 0x215c41e88828337 0x2ef2349c34f0dca 0x29543ce884d0eae))) (q (q (w 0x220c13b82b306c6 0x1eb441e8109113e 0xd8430c856110ae 0xace34988750d4e) (w 0x16ec344866f05c9 0xf8442f819b0d26 0xb9645285e506c2 0x1f9a349c5e50d25)) (q (w 0x2af23cec3610c32 0x1de431147ad8492 0x149403787798596 0x1afc2c4888d0cd2) (w 0x227c11986f304ee 0xccc1ae8a5d109a 0x1c2c37a85990f5a 0x217c34988750f3a)))) (q (q (q (w 0x144172819b156e 0x14608d88a50bca 0x221a0cdc1551811 0x144172c8a50e26) (w 0x72c42e40518236 0x120c48d8d3f04fa 0x217c21785e7043a 0xafc36e88a11372)) (q (w 0x351443c411b86b2 0x2d0c20e8d811776 0x55408d878c8397 0x22840e588710bce) (w 0x46e37086dd1106 0x5546228ce50f4d 0x120e67d888284fb 0x1ccc12f843f1099))) (q (q (w 0x23c423e86670906 0x26c2c5443f802e 0x18642b08875087e 0x65441a409b8bca) (w 0x19400e41958736 0x9ec05e811308be 0x28bc3a08729013e 0x760da81b10996)) (q (w 0x19600e851f1a35 0x19444f86891891 0xc1c19486590d36 0x1fac40487c91176) (w 0x1fbc3b581fb03f2 0x8742f2847d0ad6 0xd641cd896f10be 0x113c19686c480cb)))))) (q (q (q (q (q (w 0x24a444f81a10d12 0xa7c03286610cc6 0x1fbc39b83850522 0x220c20481550ad6) (w 0x17941e78a7f032a 0x23c423e839b06b2 0x7444f4065802e 0x2ec2cc85a9126e)) (q (w 0x7ec311829d053e 0x1dac3fc838503f2 0x14943f788bb0e6e 0x97c0aa884d0ad6) (w 0x2e422883f11106 0x217c10e80650f76 0xe6c478896f08fa 0x26c1ac85e5002e))) (q (q (w 0xf842b2885e803b 0x21c442b82230296 0x102413e887a80cb 0x215c03280b91106) (w 0x21c42f2809b003a 0x740c988a0803b 0x84200ec8a510e2 0x31c4a0820912fa)) (q (w 0x66441f885c80cb 0x29fc2088aeb089e 0x7412483df079e 0x9dc33487788137) (w 0x227c119852500de 0xccc1ae8a5d109a 0x1bd442f85990f5a 0x23c443a809b156e)))) (q (q (q (w 0x22942f28017069e 0x1f7c652409b803a 0x1be4152867f071e 0xacc41e88a11106) (w 0xf3c53f885f15d6 0x109442b83b307c2 0x179400e809b0b16 0x18642b0811b114a)) (q (w 0x1cd41d2401d80a2 0x21c444388a108fa 0x217c2e6885c8137 0x1b7404d88f305c6) (w 0x179c4388887002e 0xeb4206409b90e2 0x27e6b18c4b05da 0xbb417d864d0b75))) (q (q (w 0x15443778bbb0842 0x36046a2809f1322 0x378c5dd40b99686 0x351405c8ac70de6) (w 0xb945a1809b1b02 0x1b2a00ec051003a 0xe5422440518972 0x5444e1409b86b2)) (q (w 0xd641ca8af88173 0x297414640bb87b6 0x10845dd411b85f2 0x27c456681888327) (w 0xe5c0cd88570e9e 0x29744508841160e 0xf6c36e871710ea 0x217c374842f1276))))) (q (q (q (q (w 0x220c0aa86fb1296 0x1cfc58d41958dc2 0x6cc280803d017a 0xcf40fc81fb0ad6) (w 0x1e9c21987690e56 0xa640cd89f30f62 0x1fda01ec3fb02aa 0xf461941999182)) (q (w 0x179c1d98999060e 0x21d44a5885f043a 0x21c43708883110e 0x1a841e08d008343) (w 0x7ec0d98319007a 0x20243b4861503f2 0xa644f987a50f4e 0x227c61983fb02aa))) (q (q (w 0x6845638a5d09f2 0x21c410e85e710ea 0x220c37d894b10be 0xf6443887d0dc2) (w 0x20842ae858316a1 0xafc486813311f2 0x162c33f80508343 0x36e407d855d0ab2)) (q (w 0x14642b8c470e9e 0x21f46c281a10de1 0x22ec5c1888c8343 0xea46bf87f90a5a) (w 0x217c10e85e71322 0x6ce1e98d591296 0x9de426806d1119 0x15840d981a100a1)))) (q (q (q (w 0x1b8444183fb02aa 0xf435583d31ab2 0x266430c8871110e 0x241a028cc3310fa) (w 0x68643e82bf121a 0xa74566881b0d41 0x11f4447847f1712 0x6ce330867f111a)) (q (w 0x6cc36582cd06dd 0x36e431180fb0a36 0x215c623874f0ff2 0x217c10e85e70342) (w 0xfec0aa86fb1296 0x1aa427c86e11106 0x21f437a8599158e 0x1446198a5d113e))) (q (q (w 0x8740ca8887007a 0x21f44a5885f10e2 0x4cc5414051803a 0x1dc3404195872e) (w 0x14d406287a101ca 0x243c14382fd1322 0x2c1ae8449081e 0x299c093813b04d2)) (q (w 0x220c1c4850315ea 0x21c44a586510706 0x13ba062c87507b6 0x373436589910d4e) (w 0xd744468de50a8e 0x270c0c6884d00e2 0x8742048c470e9e 0x189c0a5894b10be)))))))))) (q (q (q (q (w 0x65442b80c51142 0x316438861910ea 0x1f520d0c9911209 0xba421641b38096) (w 0x1d43ea827b85ce 0xdbc093813b0016 0x68426684d10a6a 0x24b404d8269190e)) (q (w 0x31444d8359072a 0x14417288a507b6 0x7443e894b0c32 0x26440c982ec80a3) (w 0x2c4c6c088471a8a 0x7443e809b9686 0xd746e0419380a2 0x6344268059049a))) (q (q (w 0x22343a788051386 0x54414c88bf0e72 0x2a3408d42b389a2 0x2ec1c48af5163a) (w 0x1664482411b87b6 0x6343ac88030c46 0x146c29685351086 0x279446d42cd82a2)) (q (w 0x1b2c3488de50822 0x1ce218cc22f0d92 0x1d3c35f84791bd2 0x1ac4e186f3116a) (w 0xb3418c835d109a 0x54415988a10d4a 0x215c117811b1106 0x6842f28875032a)))) (q (q (q (w 0xb9445280bb07b6 0x252c42f80510326 0x2f6a00ec01d10fa 0x311c4fc405181e2) (w 0xb9c17484268177 0x64e204827c81e3 0x63a05dc0710175 0x2754259419593da)) (q (w 0xace23e89b28343 0x1852166c3f1188d 0x2bac6be4319936e 0x2272194c3cf14fe) (w 0x17441a7c68917c2 0x1a0408a4383803a 0x1aa42bf86dd0e1a 0x14c42df88270c02))) (w 0x22b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389360799403214108672004),(11,16979255381),(14,1139527812370931799),(15,515044718053547161499015979150),(18,7969880750134456926341),(22,15975209148199133691921),(30,5172640910973438561420561382826036),(32,5679649156072255238051612384763926),(33,129659876868988179732037639),(40,28412155085388391460806675),(43,72241213829253783685759111),(50,345764107516461582118808967110381446242440),(77,1148557007496061087),(79,77078356052853984771678382),(92,84628386433217748785111057),(93,215423632019508120476511838230),(98,5131977050517957463707909479997527),(103,67103020661321796974485639),(105,4219251282054889266484086431613062),(113,623989487800123290906336002184),(119,9335079424828760301736),(120,864796144030818462),(123,108312298430598),(128,77077802569445536964010141),(130,8302034753246746378385),(133,65287897906426778783719557),(138,77078356079878331315118248),(139,5152281742740121750094793346826382),(140,25388475337673277540737030),(141,1139516820879220895),(142,67103500276667713489936531),(148,66497856775238581711151237),(159,7822122132367738052740),(172,1139534415279677593),(174,25993897505195122300600324),(175,87421443301508),(183,100615985488004),(185,85772108210197),(186,8191327264457945768071),(192,8302025739450220535965),(197,9335092931777203462169),(200,1589827299619561545),(201,38386604753960420403027993),(202,257515709381291294091886362632),(204,1860034479222349855),(205,15237474523478155927583),(208,257515709381291294091886379016),(217,4422080338314966267830386014953607),(227,1265568126448885833),(229,1148557007496159391),(232,1139536614906896436),(233,96718788354523707256053781),(237,240186059803931909357631078412),(242,4482952329251437458081546318782599),(261,59243416400319521383055493),(268,8302021240249378193558),(275,106390194929471082820001809),(298,65289853441461269392728214),(313,89464348029149190027550728),(315,109960826658825),(317,1144019320927789214),(318,26296424220610443178385433),(319,6004316231099598000573751083728900),(329,1396185707164590121),(331,8412530502476195242009),(345,3800421132487614603286),(349,1481740908562669641),(353,1139511872942620820),(355,6004063715513162776193889242218504),(358,1860091655303389209),(369,28412966787175725985407001),(370,139650862686305),(380,139100369068205),(391,1148557007495880861),(392,170427993677839),(395,1648378493358686271),(396,11474370266437979136041),(397,128452426897000134244352014),(399,105015844151468),(404,9335115465172194959549),(423,139103590588512),(435,1139531664420413589),(444,89464348038150891455676424),(445,316932297389270077608584019990),(449,1139527815793746007),(466,2089014),(471,828761848849571973),(484,38388006895662306659917849),(486,1860056471602651158),(490,139100905914525),(494,106115557081245),(500,1589841045729558590),(502,9298023808193998979227),(506,96718788498638895130607647),(514,999920078253678751),(519,106115691372716),(520,106115691282591),(521,140200686117036),(533,1144019871287582878),(557,15237587135461690187831),(561,322626069863519825506993965585366254911648),(565,1044961021121699973),(569,124524082358800159804678176),(571,125359158239381),(579,8412688192242478907524),(580,12618072903707244871767),(581,2064485),(585,70126220906306276918108296),(587,8523409190730717003911),(588,8191327264457945718919),(590,1589822351347335190),(613,224306412503116),(623,316932297389292586809755336712),(625,126034501605920164077404172),(628,130857454641328),(631,139102986346670),(632,4706091021030469692804887165108393),(634,1067447680156934276),(637,76473118231156443567169695),(639,886471458323293278057397870624),(641,1139516820879220884),(644,131406270963916),(651,591805161882311353947127013526),(657,871548476862227120909902413841),(659,3320778767723590647824),(660,3542180230654153293840),(667,8449622213886123122823),(669,10330469431197724491796),(674,139101174472881),(691,1540300897656692758),(692,549700692145356836058130727057),(694,28412966809682178847457300),(707,4543789653634645879776375574003857),(717,13023977846617617973310),(721,106390084249006641368277023),(730,123709890871453),(733,1867829),(744,1867956),(745,1135030266232471708),(748,106390194929471082820010001),(752,106390194929469984516341791),(776,1008928926440464542),(777,1144037465621446814),(781,255044061059611529606949142536),(782,18740379517029239962648584),(787,1892406),(790,3468379716618840866835),(801,1049450876786745509),(810,1031444175731146949),(811,38387195238940657437827097),(813,38690312196115996344827942),(821,10330505479785952755729),(824,1139529467276009619),(825,125907840344228),(830,2416911),(835,4021840617514677665836),(842,15237582615368918556697),(847,1013431976714690720),(849,1148545463832150192),(855,626467785877943291241995747504),(856,99135754568056224505733137),(877,1819522425890177076),(901,1139516820879040665),(908,213856219611140),(909,11437553313091718209561),(910,216055242866692),(911,316951037510537185169835950112),(912,3579060201952221798408),(913,213858904293420),(914,222652312633348),(915,3318039),(916,224851335888900),(917,3514711),(918,216057927548972),(919,1878051627853185044),(920,9408708773486836048025),(921,1139516820879048857),(923,3547447),(924,227052842434582),(925,7969961825925885845636),(927,3318031),(929,3547409),(930,76472675441731484377055377),(931,106390195064580722116526109),(932,26296534901074886576562205),(933,6287759921559154397826974975311876),(934,3320765255823988736044),(937,3449113),(939,3514649),(940,3547417),(942,3318043),(944,3416349),(946,3547421),(947,227053312335894),(948,3514655),(949,3547423),(951,33249297426092078395891734),(952,30829748429675369062522886),(954,3350823),(957,3481897),(959,3547433),(960,216060075294796),(961,191870819483724),(962,217707194990636),(963,222657145061452),(964,222105241501740),(965,224854020571180),(970,167681563672652),(972,3416373),(973,3449141),(975,31434358953969869062979592),(977,8412688192242479177875),(980,76473118285205137123434641),(981,108313439338637),(983,14093884498192089227295),(988,3547457),(991,3252549),(992,1761382),(993,1139531116745236680),(995,3449161),(996,3481929),(997,3514697),(999,572010484359241759),(1000,38388006850631808615448607),(1001,217709342736460),(1002,4422080338314117699579800034803847),(1003,564565947324812474808181899412),(1004,1031448023216103557),(1005,100615582834820),(1006,959367336615452819),(1008,316932297389238548562029232145),(1009,16980344893),(1010,139103322218702),(1012,3449175),(1014,2810167),(1016,63473233261624183400983841810992709676),(1017,307037240588872628475169177628),(1018,192970331111500),(1019,1396163717603188767),(1023,3514721),(1024,37887480827245477927309364557297950856),(1026,14631444681),(1027,139102986403893),(1028,3481959),(1030,9334921799939635945615),(1033,4095636594410358423596),(1034,210560637919254),(1035,1765480330611507246),(1036,1031425481885687956),(1039,8302007721203017785480),(1041,1013431976714764495),(1042,1139534415280119956),(1043,1148541614803321039),(1044,1139540462392541341),(1046,3416445),(1047,257515709381282286892631638024),(1049,3137857),(1050,1139516820879122592),(1058,725163654659670032),(1059,9408979010358152175775),(1060,1139538263033618577),(1064,711652310518341665),(1065,139102919237789),(1066,125354527137816),(1070,16980344885),(1072,76776124638460728186765399),(1073,819741999438700567),(1076,1144031963700273247),(1081,2064612),(1083,139102986444974),(1090,1892478),(1092,977365238222061640),(1093,64987179143083960426365063),(1095,31133566520765789206003734),(1096,125358553333813),(1101,959372835650085017),(1107,96718788228420168440864797),(1108,1540287703718486089),(1110,71939646596761015184359593),(1111,2892057),(1112,316941969976585239748640145416),(1113,2596462895357311828770837298937887),(1114,28412966809682178847457288),(1115,38690312137563702892675104),(1116,12618009843414641926169),(1117,3383639),(1118,180875971715142),(1119,31133308234815862091358230),(1120,3383607),(1121,38688024583643434395533329),(1122,154485544902678),(1123,2287643980713353723924),(1124,38386973823950984403214361),(1125,1396185707835744278),(1126,1261089811427696662),(1127,67103020796430335752716433),(1128,11843278096073809510436),(1129,572010483352567839),(1130,11843246591219194896409),(1132,3468379716618840883208),(1134,1544805049455853630),(1136,3383679),(1137,68009715161141307633746065),(1138,576530577130709023),(1139,1013428127551529110),(1140,972894630990479493),(1141,972894630990749829),(1142,68010047175525681025196168),(1143,65289115531152180200521864),(1144,119307279958088),(1145,119302649348120),(1146,119307280056392),(1147,67405252188283597323616392),(1148,990910679572979865),(1149,88517129011230),(1150,16980418780),(1151,7674552683927042113669),(1152,106115288473640),(1153,101715093749800),(1154,139102986444981),(1155,959370087072440473),(1156,3137889),(1157,316951037510550711912844738592),(1158,101715093651496),(1159,139102986346669),(1160,3416405),(1161,139103792046276),(1162,38689205319407381590360096),(1163,2892097),(1164,2596388618047743710802222395031584),(1166,1013428677710029001),(1167,1013428127148531847),(1168,14093889002891697987639),(1169,1031442526463664276),(1170,176475777458214),(1171,57429843203460139597349006),(1173,8117540287063462060180),(1175,67101249760377172994998414),(1176,163281637924902),(1177,1013430875927609497),(1178,84122639433780),(1179,139103590645948),(1180,959370087072440467),(1182,968384434159108228),(1183,68009493773195773492797575),(1185,1139529467276009620),(1186,586853704731351957705168593062),(1187,139102986543292),(1188,139101979771037),(1189,139102516584605),(1190,1139511323186667673),(1191,1139527816062607517),(1193,1148541614803345562),(1194,68010047053911997807755400),(1195,8302007728899599098006),(1196,3383655),(1197,1139541563179573456),(1198,9335065933273479381197),(1199,139103322153148),(1200,9408852906269245431961),(1201,70125667467947571359719559),(1202,8302007725051375820960),(1203,1139538263033618601),(1204,227055460081686),(1205,194070111248406),(1206,7416460413525734768776),(1207,9334921797191997825177),(1208,38688836253903923871735833),(1209,64987179116064012466552977),(1210,1396185707835744294),(1211,15200693613227263098912),(1212,38690311993429820635922464),(1213,2629929),(1215,1044961021927170212),(1216,8560262140434176311432),(1217,8560262144832491298952),(1218,314467903397401868480129982505),(1219,3137879),(1220,227055460081734),(1221,1761406),(1222,2596405950115430860254854288506888),(1223,2596405950115504647231149126713352),(1224,139103053717710),(1225,96723437091656268886827033),(1226,3320765255821304053764),(1227,5801001898111737049873366395265028),(1228,139100905971886),(1229,3449129),(1230,1540300898059345990),(1231,1139531116677685405),(1232,139103321948247),(1233,96718788507646094117044256),(1234,1819489987679600669),(1235,5152281742740121736583994464714894),(1236,4722938491703730298918),(1237,13023977812529536008224),(1238,316941969976585257893065359392),(1239,9408974512256620175567),(1240,12655042948649678766112),(1242,257515709381291302889053274120),(1244,139102516682909),(1245,218254266122244),(1246,9298230997419579277484),(1247,99135643779503741924089881),(1248,77077212197062438848536726),(1249,10330613552982870114321),(1250,2596405950115430860254854154289160),(1251,99135754459968184181399577),(1252,106115557138606),(1253,103915996954781),(1254,9335052420825128099997),(1255,1148538865956675741),(1256,139103792046244),(1257,101167217877140),(1259,1032278),(1260,1445725303736819750),(1261,689131017068421252),(1262,10367646683509560049696),(1263,316941969902744220258273493000),(1264,93695551328666361425813529),(1265,864776896871931929),(1266,869299194304913553),(1267,3579051193653321211926),(1268,257511174986999933356833144849),(1269,154487222747158),(1271,106390195055573523063087129),(1272,10330424401798990340103),(1273,11437373174605322436639),(1274,38690312137562603045568544),(1275,10330505461644010881029),(1277,1044961021926867077),(1278,316932297315451567319388700680),(1279,10330505466592283009046),(1280,10330415389651463372805),(1281,89464237222577360865640473),(1282,66498779238544706425299091),(1283,62870636653085369849487502),(1284,316941969976562748141802356758),(1285,7674624745369370738828),(1286,8449599696438547423365),(1287,716158662482231443),(1288,1480737233094692327419541605974025),(1289,68009493773195773224362132),(1290,76169411045734638519812244),(1291,66499000599473590939918484),(1292,96718788228420167501348881),(1293,1860056470931103766),(1294,1031445275444158665),(1295,14093889002891228225567),(1296,1337586683192967176),(1297,89464347903039054343880729),(1298,103367843513964111937658905),(1299,7121298997548305088657),(1301,1139516820946346144),(1302,7674633752569565028488),(1304,1035927981732978822),(1306,1139534415078359193),(1307,869295895300382880),(1308,8412562077158187901096),(1309,66497856833789775383339156),(1310,38387490413869084560539692),(1311,8560302678878136598664),(1312,7969822193993922060423),(1313,38387453524891684802379814),(1314,106115557138609),(1315,8302025743848334500000),(1316,100611824279639),(1317,869298094524858527),(1318,1013431976446255264),(1319,8302007728900270194847),(1320,1013428677844263072),(1321,8302007725051778171037),(1322,71937838568131166416920721),(1323,855787295844065437),(1325,66497856896837421320347796),(1326,16980418748),(1327,972894630655205529),(1328,1148524020201070752),(1329,8707800057628622971040),(1330,1139531116745236676),(1331,106115154485408),(1332,1139536614907355337),(1333,1824027674583752780),(1334,1031425481885515909),(1335,963870386419851397),(1336,1000352270531094908212944904224),(1337,8032705751524030533160342110076957),(1338,13208332683068834390054),(1339,4686035992508765560854),(1340,65289853477490068022427795),(1341,1139534415078531225),(1342,8301904129064263057567),(1343,139101174472878),(1344,972894627433619589),(1345,1139516820946329748),(1346,792374717153412948367394471956),(1347,968391031027835033),(1348,38388006751549868504039456),(1349,7047444454062500708488),(1350,103366442524805),(1351,76472970675218802156044448),(1352,959372835784401053),(1353,3579051193653321211912),(1354,106115355779217),(1355,1787959290313760772),(1356,14093889002891899527230),(1357,10330320812410021150725),(1358,4685968444011913281567),(1359,968361341395042451),(1360,968373436358566035),(1361,16980082781),(1362,556749474090244277097970156648469169831942),(1363,1783495277937418316),(1364,1761334),(1365,38690312137562053155471392),(1366,1396149973036507155),(1367,10330424396851120906248),(1368,10330568516987066195975),(1369,869298094457921700),(1370,1067478469435760805),(1372,2109531549725444853037173026586632),(1373,13208337187766832390185),(1375,65289669037080275546341511),(1376,3468379739159299039239),(1377,990910679572979869),(1378,1139529467276206237),(1380,1139529467276402889),(1381,122609976574111),(1382,1823973793681547270),(1383,131407143452876),(1384,995412629463335069),(1385,9408708775685859311775),(1386,67103352950436193197244548),(1387,316941969976585257892931043360),(1388,38690312124036959078678560),(1389,1026932878649893005),(1390,564567156693426008650593599645),(1391,990910129817329812),(1392,12987070831177568362525),(1393,118208171532420),(1394,1720445434922934319),(1395,299483876182219571348390365634082566774792),(1396,16980082861),(1397,12953534641),(1398,869298094457921684),(1399,1396146124343336982),(1400,1148524020469325969),(1401,1139537711398584407),(1402,1139516820879220900),(1403,1499222),(1405,115465402857555555510771744),(1406,11806488233050628382752),(1407,25389360799404313821626372),(1408,108312969494662),(1409,10330505466592283009044),(1410,99135754568056224505602065),(1412,1148557006153965749),(1413,968391031363379333),(1414,10920940888539839766533),(1415,981902929958609095),(1416,990909029164687517),(1417,16980025517),(1418,7637744768021773295756),(1419,1589788262325731336),(1420,7674633752568625479820),(1421,1819489987478298665),(1422,7121289989799294664863),(1423,2596405940442917354560615908376584),(1424,176475777458198),(1425,85770296107069),(1426,13023977846616543993911),(1427,1867901),(1428,15975456864323064266784),(1429,1736805),(1430,1860056469454905366),(1431,704566),(1432,8560262138234951311495),(1433,574473094970082798742581878982),(1434,13208337187765825708079),(1435,38386973832963681350451225),(1436,13023869716791220813832),(1437,972894630655205523),(1438,21270224056100978138143382098443239432),(1439,2941209),(1440,66498484090639526938181777),(1441,16980287693),(1442,7674633752569565028492),(1443,959367887847800989),(1444,905303798645293096),(1445,7895918079571503816727),(1446,9335079428127295185064),(1447,1396151622303997977),(1448,1067478469435760772),(1449,12101960372664677203976),(1450,86441664383096057816621070),(1451,6287802010311564353210281994895364),(1452,1612345848116158543),(1453,12102005474083973177412),(1454,7674638256168252850309),(1455,96718788228420167769726993),(1456,106390194929471082819952657),(1457,65289410679069454651039877),(1458,9335065929974743072916),(1459,38689205319407381590048790),(1461,139102986404013),(1462,65288783476248604302254213),(1463,65288783381672462371586183),(1464,1031445275242733716),(1465,66797874337091978287906838),(1466,7969822190145161560199),(1467,68916630855267512113897604),(1468,62870636653085369849487496),(1469,127558718234797),(1470,106390194929467234999345183),(1471,55616491367525793297211525),(1473,12618036868861838041110),(1474,1819489987813892140),(1475,66797874472201616846471200),(1476,33249297426092078395867158),(1477,1031448024491663561),(1478,1013430876867567764),(1479,1139540463198052540),(1480,1062977070509400240),(1481,38690238350585758451236886),(1482,1013431975439237273),(1483,1540278906014588953),(1484,120960776315013),(1485,106390194929469983778119705),(1486,10330415389651731947542),(1487,10330613566177009647636),(1488,118761551667348),(1489,140202632265903),(1490,8302025744947778674845),(1491,1013430876733087897),(1492,1013431976714756297),(1493,8117540287063193264261),(1494,1013431976714305681),(1495,1148548761964372158),(1496,140202833731774),(1497,65289115531152180200521876),(1498,139103590424757),(1499,1031445275242299525),(1500,1031443076219478164),(1501,140201625632927),(1503,1139534415213011077),(1504,8302034751047723122833),(1505,2596462895357311828762590961721369),(1506,65289410566464070132859025),(1507,8707908164912011411631),(1509,38688024583653881769361430),(1510,990909029500002437),(1511,96718788228421267012976657),(1512,1013428677709635732),(1513,38388006882169101775986713),(1514,8302007727800557535380),(1515,96718788372538105295929375),(1516,2547999),(1518,1013430876934611104),(1519,9334921797191997907104),(1520,139104060448981),(1521,10330505461644010897425),(1522,38690312164585298844901417),(1523,115457101809195093984813111),(1524,1139528917520589001),(1525,1139529467276009625),(1526,1139528917520195737),(1527,106390194929471084095070233),(1528,139102986444973),(1529,96718788228421268288020505),(1530,68010194790009567702106260),(1531,96718788507646094452449305),(1532,96718788228420168440864793),(1533,968373436022988947),(1534,70124818809619494066225312),(1535,140201759989950),(1536,118761551700173),(1537,11437553330685716389913),(1538,4685909891719199383574),(1539,7563957791726800871560),(1541,139103590326429),(1542,1148545462221480112),(1543,129757943029936),(1544,1031442526463713481),(1545,1049465172316979241),(1546,96718788372538105765789725),(1547,1148545462288638128),(1548,106390194929469984247906335),(1550,990910129817165977),(1551,1031441426146336915),(1552,65289410679057909309161607),(1553,68009493773203469805756551),(1554,1139534415280120004),(1555,959367887847719065),(1556,68008866462291280396451976),(1557,2029313002487754702868),(1558,9408654724793481027741),(1559,9408654726441876037777),(1560,99516071190662),(1561,2089062),(1564,38386715538020300621275180),(1567,886453928013460628651850924038),(1568,711647912471830561),(1569,959366236768223379),(1571,1860034479021023257),(1573,139102986428590),(1578,15237587135461220425759),(1580,31133418915280303409061913),(1582,68916630936333955546546329),(1583,38388006954235494054682697),(1584,10330361346455935025169),(1585,1337638912679927846),(1586,9335065929424987136153),(1588,70126147101307335622434980),(1589,106390194929469983308652561),(1590,10330307299411780313096),(1591,106390194929469984247898137),(1592,1139534415078301844),(1593,1013430876934627488),(1594,125908377215140),(1595,1013430876733251744),(1596,9372008966515296960686),(1597,49185168203596018723410627093334376484),(1598,1139538264174731440),(1599,1013431976445812881),(1600,130857723297841),(1601,1139534415078695060),(1602,15101280465),(1604,1540278906014343187),(1605,12618036865012607426579),(1606,3468379716618840883220),(1607,13208364209366677250121),(1608,13208364209916567281737),(1609,1499238),(1610,1013431976714739913),(1611,1540282755445891091),(1612,1540287703248609302),(1613,65289927187903518518485139),(1614,68009936535594184767340680),(1615,68916889244805179399897220),(1616,959372836119945369),(1617,1013431975707672733),(1619,1139534415213011140),(1620,129757876101284),(1621,65289853472986468395065491),(1622,999917878961578119),(1623,38386900045993434027507756),(1624,123709689569425),(1625,10330469432297236119560),(1626,10330568530181138620424),(1627,12987084341976450572320),(1628,8265145769249180598430),(1629,240187571441019956135555612716),(1630,119311306506264),(1631,14130782456952109105184),(1632,1071984268623061157),(1634,1000352270530815682286933319712),(1635,7121298999746992775313),(1637,8744747577974843482260),(1638,67103352950438944727810182),(1639,3468379716619243560980),(1641,864795044384989340),(1642,1031427681043259561),(1643,1031424932129742981),(1645,990909029164687493),(1647,7969822190145161552008),(1648,1396172513494884393),(1651,65289853400915678338285701),(1652,1860034478551121945),(1653,140200551743647),(1654,1724935288440676425),(1655,1842007985816510510),(1656,1860043277261791305),(1657,1445712111543705673),(1658,37782252628212986168188974),(1659,14610393324560448962604),(1662,28412966809682179250135048),(1663,28412966809700321191993352),(1665,316951037510550708063547351065),(1666,1265568125979009046),(1667,7261360160767892013333686882713604),(1668,106390195064580722184085584),(1669,96718788372538105765634065),(1670,1002816058657857559997156835332),(1671,2596329188160407874007276720431124),(1672,1035941177416278159),(1673,17531453733450004876681220),(1674,14093889002892302229583),(1675,99135754491495030840434713),(1676,1842020078028251140),(1678,11806776465076047544352),(1679,1819524072808636460),(1680,1013420430365892761),(1681,65289853400911829846261893),(1682,14610114072242869878825),(1683,1139536614907257008),(1684,8302025743848535875743),(1687,1139536613296603300),(1689,9961593115210722435078),(1690,129757741654212),(1691,139103590490308),(1692,129757876101316),(1694,1013431976714297489),(1696,7969822190145161560087),(1697,100611689996319),(1698,140202632143007),(1700,77078356052834191414648980),(1701,314467903397401870129397424169),(1702,1819489987679658030),(1706,53199193144132843315757192),(1707,10330320810210796642311),(1710,783720903834050715),(1712,105015642783903),(1713,16980345005),(1716,1071980419862626473),(1717,9408979012007419617439),(1718,9334921800491069735086),(1719,68010047175525681025196180),(1720,1499262),(1721,4686035992508765560857),(1722,31435871731111196889497625),(1723,38689205310397432080031775),(1724,123710025072799),(1725,1013430876330262687),(1726,1062963875161702575),(1728,140202699489439),(1729,91819019935876),(1732,6789217066326187810969),(1733,1867861),(1734,1071984267951915110),(1735,1013431976714281105),(1737,16980344917),(1738,100613972009025),(1739,626454788375702785752282898455),(1742,1148541615004664012),(1743,140202833862860),(1745,215421214167868884620622872596),(1748,574473699433001609407595872390),(1749,2064469),(1750,716158662817661060),(1751,316941969902744238402564390944),(1753,123709689569484),(1755,7121271971552091701391),(1756,10330568530181138620436),(1757,66499000473372251483439244),(1758,76170886951897569451958444),(1759,31133160660864922755940356),(1760,62871780364728738858016904),(1762,139102986289309),(1763,4685864824934183936020),(1764,127007486189734),(1768,837764099362381959),(1770,16980082773),(1773,16980082788),(1774,38690312124049053706543129),(1776,1148522920018280607),(1778,15638257736),(1779,1062977069368598703),(1781,8302025743848468717727),(1782,6456765792650860642348),(1784,7084410015749225414812),(1785,1265559328208117785),(1786,154485075001366),(1788,10330505479785952739345),(1789,9408979010358151995549),(1792,1860087257726902345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745295,get4 s2745295 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745295 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1644680711969 0x2bd41c48a8d0519 0x18346a2439b87b6 0x7600e889c8753) (w 0xf3e46089e11141 0x74206c5bf1209 0x2ad41b844218706 0x16fc412857f0aba)) (q (w 0x84a212c3a317c2 0xe1a109c0d10c06 0x7144a9436786ce 0x45421284d3024e) (w 0x252c5a1809b0dc2 0x4562df84ef05d6 0x5442bf80bb1119 0x5446d140bb87fa))) (q (q (w 0x30c072442587fa 0x10b61a68077084f 0x1eac5648d7904ce 0x10fe2a185bf0aae) (w 0x2ec41280fb0849 0x8b443a80bb9106 0x22944a5885f10ae 0x10964438a7b022a)) (q (w 0x256464786fd1151 0x11f44df87c51176 0x227c22986e51142 0x11fe42b8875111a) (w 0x11fa241c68f0de1 0x16fc412855d0afe 0x109453d8115114a 0x11fe1c1801d0842)))) (q (q (q (w 0x15fc63b843f1929 0x5bc1b3443f8b7e 0x371c43843679ac2 0x4ec00582b106ce) (w 0x109423f80fb024e 0x29ec42b8115114a 0x252c210885f09de 0xe0c00e85bf121e)) (q (w 0x45600e85bf11fa 0x2eba1c1c41d1775 0x8ac5f1441b8836 0x16fc48285d08843) (w 0x14f43194425803a 0x1c0938c9e88ff 0x12e64a981c5838a 0x4840ce893f0015))) (q (q (w 0x15fc5e6828f0ab2 0x14640d984a2833b 0x1a7c133832b0367 0x13343008d6b0e1a) (w 0x13bc356853109a2 0xf541334501921e 0x251435e86388acb 0xeb41f5839f03c2)) (q (w 0x7844a584b883c3 0x3514370870d064a 0xeb42c083470d56 0x17dc4a987c3013e) (w 0x2f8437a8d6309a6 0x134a04fc5bf1686 0x5643e1861708fe 0x7b20acc5bf0b02))))) (q (q (q (q (w 0x323407d855d15b6 0x1f0c2ca885f0c62 0x8840a582e3099e 0x215c2df88710c2e) (w 0x7862ed856102b2 0x16fc0f084831af1 0x311c31388a083c3 0x32d445a874f08fa)) (q (w 0x217c6c7884d00da 0x17c4200814b05c6 0x1a441f5439f8442 0x165c37886f5075a) (w 0x120c26943eb8b7e 0xfae2df83eb08ff 0x12e61228ca309a5 0xe7c43883eb139a))) (q (q (w 0x221c2df887d03c2 0x56442b88a5111a 0x61a0f0c561013e 0x21343b9806d159a) (w 0xec5a7801f0542 0x1d643b581fb016a 0x289444787ef0e6e 0x8b415f86771142)) (q (w 0x2d60a5840110be 0x1a9c45086630edd 0x18bc05a86cb0d32 0x52c26787c30c62) (w 0x221c44f88710c2e 0x56442b88a5111a 0xc1c4a58561013e 0x78448784ef068e)))) (q (q (q (w 0x45400e85bf084a 0x365c44142a18bb6 0x228423e8b8902a2 0x1b2433086770d32) (w 0x1a3c29e8c7d171e 0x22342ed82a11af2 0x158404f815910ae 0x10940f084ef068e)) (q (w 0xa8608a801d0b7e 0x71626981c50b2d 0x19dc34c876f1141 0x14f463e86c90cc2) (w 0x17c40a581c50d1e 0xbac4a5888d10e2 0x7162df84ef068e 0x1b444181510341))) (q (q (w 0x152435e884d09f6 0xff430e439f8a36 0xa44152888302a2 0x7fc426833100da) (w 0x22820fec24f03fa 0xfae23c847d115a 0x2284278836508c5 0xe7c30e86630522)) (q (w 0x220c1f5815107fa 0x1af442684fb00da 0x15840fe8639175a 0x13bc1a382eb111a) (w 0xb4405439f921e 0x198c648884d02a2 0x13ec450824f1106 0x1ae435b86a70c72)))))) (q (q (q (q (q (w 0x1bc437a839f0d32 0x16fc277888d0b2e 0x11fc4a5885f045a 0x215c0f082a1038a) (w 0x158404f88a502b2 0x74443889f0b7e 0x34a016c425022a 0x99c004835b011e)) (q (w 0x150c0ce8cd3027a 0x10fc005409f83d2 0x27c2778ba7024e 0x35e42ac81e90166) (w 0x2e644b386f10d1e 0x31dc37a867f192a 0x16fc016857f0a86 0xb608a801d084a))) (q (q (w 0xec05e867d187d 0x202406a8b4f03f6 0x1fac13387370ed6 0x289405a888f0fde) (w 0x180c43884010296 0x13e426682bf0bb6 0x221c42f822d0a62 0x228423e866110ae)) (q (w 0x32c0d9403b8cee 0x63204fc4d1099a 0x220c0a880b593d6 0x128c02982131ac2) (w 0x1b406881fd0a32 0x1a7c04f884d04ce 0x140423e88a50076 0x8b436586771142)))) (q (q (q (w 0x215c18383470d5a 0x243c53d84ef10be 0x158444685d11296 0x454443889f0b7e) (w 0x740168531084a 0xd1c1ad85648077 0x144c2868d691a42 0x31dc37a8c951bd6)) (q (w 0x1094016803b0afe 0x23f400e85bf022a 0x35d200ec01d0b7e 0x11f46ba402d8532) (w 0x98c639403b8532 0x1acc20d40538b02 0x32e07a813c813f 0x2d2068c03b1119))) (q (q (w 0x2e5a069c14108fa 0xcf43a4411588f2 0x6762988d2882b3 0x6ce1fd8df31b71) (w 0x7600e80171125 0x4520e2c2630e65 0xa443a7865f1176 0x4560a8861d031a)) (q (w 0xea0f0c5f119fd 0x14c4194403b8cce 0x2eec1d48de083d3 0x7f612f873283f7) (w 0x7a109c7871635 0x213a150c2e7069a 0xe7e3128c6f043a 0x13bc66283071349))))) (q (q (q (q (w 0x14742cc859f0f0e 0x8d43148625196e 0x106e4d28cc487d7 0x109628f85a90c55) (w 0xfe421fc3350875 0x160c4b1441b8836 0x11fe1148c1888c7 0x7a21fc3ff087d)) (q (w 0xbb200fc0e70602 0x160c2ab44a3869a 0x4cc2ae44f188ce 0x14063c185ae89f7) (w 0x2a6a286c0730349 0x19c500456580ce 0x16be4708afa8b13 0x2f1a150c0c70541))) (q (q (w 0xce421e460d869a 0x28423a46158782 0x18c62f28cf08c5f 0x1ef218bc3170e05) (w 0x158c020467d8e32 0xd34032456388f2 0x102e20587088d23 0x29d43c08313102d)) (q (w 0x442304693991e 0x2e72350c4b3095a 0x3fc39446b382a2 0x195432346b7821a) (w 0x1afe23e89c68d7b 0x287a379c57f1591 0x2b344d246f9803a 0x132402584be8dfb)))) (q (q (q (w 0x1cce09d800a8e13 0x341a37cc8e10df1 0x218239ac47d1916 0x27dc3924741803a) (w 0xbac2774749959a 0x22ec4ac87348edf 0x18a402f80690ff2 0x1e3a39ac47d131e)) (q (w 0x12c23bcc33f0e46 0x121445a47818f8a 0x245202ec14f00ba 0x41c68c84cb0b3e) (w 0xe5c5a6461b8c36 0xd8404d803c8f07 0x2b5c3568c80807b 0x336c2cc89910dde))) (q (q (w 0x252c42f8235003a 0x2c041768a8d0766 0x141d780ef184e 0x220c5bb838d000e) (w 0xf445285e5130a 0x1a0442b8783110e 0x174443a847d113a 0x147c30d88b4800f)) (q (w 0x220c524898f0a3a 0x1994038802d045e 0x227444f887510be 0x17444a5847d003a) (w 0x1e44688a1000e 0x1c2e88a7b10ad 0x49c158800a81df 0x114c2ae8cdb06ce))))))) (q (q (q (q (q (q (w 0x243c33282bb0d7e 0x22940f0887109de 0xaee23e80710dc2 0x256421d8701191d) (w 0xd9e3e687c50f72 0x132c4d28d1913f9 0x1afc22b845f0f0e 0x34f4426833d06ce)) (q (w 0xaec2ed85ef0bda 0x221c0f0822d10e2 0x220c370839b114a 0xc1c077807101a2) (w 0x16fc00e890f09de 0x17444a5885f000e 0x11f443a889f0cca 0x2362003c88d1142))) (q (q (w 0x220c038822f02a2 0x3143c1811b10ae 0x21d436e88a50bca 0x9ca062c94b10be) (w 0x266c4ce87f10952 0x1ed428e88bb11c2 0x1d1c3148cb70f62 0x13bc1838b2507d6)) (q (w 0x179411a8669003a 0x8d400e83fd170e 0x189c2f2894b10be 0x314443803d114a) (w 0x1c2e88875113e 0x10da01ec89d111a 0x29ec2e840c5934a 0x3be6b8888281a3)))) (q (q (q (w 0x26841d98bf917ee 0x741c287570f6e 0x21d437280ba8237 0x217c42b8887045a) (w 0x2bcc04d88a51296 0x221c08d887101a2 0x1c068885710ea 0x3445798905007a)) (q (w 0xf601e85bf000e 0x348a04dc4030e0d 0x4ec5364087810e 0x84440689e48177) (w 0x8f431440d1882e 0x292c5228a7c8237 0x5c6d542bb946e 0x224c2a187c286cf))) (q (q (w 0xe6e2d986331b26 0x2a3a1d7c32d0851 0x1a1f5c8350712 0x21f444885bf18ee) (w 0x1e41a83eb15e6 0x1f9452e868903d1 0x1e00388fd000e 0x2234036847d1169)) (q (w 0x103457988a114d2 0x52c6a185d110ae 0x215c30c842f11f6 0x1c10a8265109a) (w 0x2bdc44985bf120a 0x7a628786c8800f 0x1c1f5c017112d 0x134a003c1c50dce))))) (q (q (q (q (w 0x17ec5e041c58a0a 0x86610c84d2881b 0x228a1cdc5f50735 0x153a214c01d0e1e) (w 0x1d64087818f0022 0x463fd89111006 0x622087c5b9139d 0x35d2007c18d001e)) (q (w 0x2f2a22fc29f090a 0x27ca242c3fd0e22 0xd401c8b5517b2 0x6342d18003006b) (w 0x1d3c3fc8051001e 0x5442f381990366 0x12a61ef84108073 0x2e322a7c28913f5))) (q (q (w 0xef446945a38272 0x186e04a81a48ba3 0x26b2319c3bf11a5 0x86c2f387150b56) (w 0x1c06292898e8d03 0x22a23c1c2371431 0x341429d478d8bda 0x1a24654478f8212)) (q (w 0x17ce3fa85f28f3b 0x17623d0c3fd0e09 0x141425045d98466 0x1eb62de8a468943) (w 0x157a3ddca6b1a3d 0x139c31b47bd8b82 0x1f9e2d886368fbf 0x8dc63047f58bea)))) (q (q (q (w 0x168e2e085a29017 0x20362bd816912ad 0x28ea40bc5730aad 0xbee665864d05f6) (w 0x1ef2410c5c10ab9 0x92c06747bd8b02 0x8943e840cf8c06 0x20d6098855a8fa3)) (q (w 0x1c7241ec12b1851 0x444667471d81fe 0x2e84321855a907f 0x210e11e8a188c87) (w 0x18aa27fc66509fd 0x31e2427c51f0b4e 0xbd617382f505fe 0x386075850b01c1))) (q (q (w 0x1322285c02f0ab9 0x14745044861900a 0x37d40c648798bc6 0x15c243dc05f053e) (w 0xde2289c50f0a26 0xfc0c6437980e2 0x16f45ee403f80be 0x53c6ab833e90ff)) (q (w 0x1e2439687250f22 0xc2e21e84370616 0x7ca08ec23f0239 0x2baa1f6c1ed07da) (w 0x135c23047899472 0xf14118843c88c3 0x224623488348f23 0x82a455c5b90ab1)))))) (q (q (q (q (q (w 0x4b43de48ad88e2 0x235e09385588f7b 0x2f3a46cc5ff1999 0x11b45ea48db844a) (w 0x243e282857091bf 0x31ba3e8c33d0fa1 0x1ad2488cc470ff2 0x27746fc491b962a)) (q (w 0x1409e49298a4a 0x24b614c8978827b 0x278210bc217155d 0xd2c35a43198632) (w 0x1c1a49dc6cd0d86 0x17946ee4815902a 0xd2c53f8a5c927f 0x19543458d389283))) (q (q (w 0x1a402f89ba928b 0x20d6238883492a3 0x63a459c5eb1165 0x4e03180d90026) (w 0xd2412680c7003d 0x3660b48bc480c7 0x255e2f582230c51 0x1c1a4b1c35d198d)) (q (w 0x14743104317862e 0x4c454046218bd2 0x255609689548e0f 0x2fba4b3c1bf153d) (w 0x2409e497d8bd6 0x155c07b8596827b 0x26162dc8dba81ef 0x29ca4d0c23917c5)))) (q (q (q (w 0xff468549b3954e 0x1c76086871c936f 0xbde1d582f7063d 0xc7e39188110d09) (w 0x28e23780a309ed 0xdca1d5c6d11125 0x2aca342c28707ca 0x1c8e20789c9050e)) (q (w 0x2046425822510d5 0x224a425c6d31145 0x49c39943eb87d6 0x1e4619e87908e67) (w 0x1032043c583010d 0x424636440d84ca 0x159455889ba90d7 0x5960b2850c937f))) (q (q (w 0x143634486790c91 0x1894314859d1975 0x16f426949c7996e 0x6ec10749cf8b62) (w 0x4a6129812893ab 0x363a471c24f11c5 0x15fc48e49dd8b8e 0x25562c08954923b)) (q (w 0x340a20ac4150e45 0x4dc45647238e26 0x1afe33386be826f 0x21e22b4c2410ad1) (w 0x199c1bc487988f6 0x22b619e89e886f3 0x30aa3f0c33d0fc1 0x179c1cf49e182a2))))) (q (q (q (q (w 0x136626c87f2873f 0x24a2340c3c50d01 0x53443d47f38472 0x24a61318b9490f7) (w 0x98c49485911265 0x1226244870293d3 0x14624f5c3c316bd 0x20cc5fb49ed8a62)) (q (w 0x2d9a419c7110f5e 0x7c24fbc23b02a2 0x106420883dd014a 0xff465f87a093f3) (w 0x4942ac49fb845a 0x28061188bce93fb 0x1f7e2ff87df149d 0x92c0d6804b11b1))) (q (q (w 0x12e0b4880d0af6 0x208a406c5491631 0x118425848d98bf6 0x17e43f344618966) (w 0x12fc2768b328963 0x118633e84608fcf 0x2e2a33ec965147d 0x15f406c49658b62)) (q (w 0x1d6440185ae81b3 0xcbc0724a198e9e 0x289619e8b1e865f 0xad432f804f0661) (w 0x16c45d34a298cde 0x28ce3dc8d0a945f 0x30820b2c24702c9 0x298251bc16d0afa)))) (q (q (q (w 0x17345884a39872e 0x291e43486249477 0x22c2400c6791001 0x150c4b048b180e2) (w 0x29a62f28bd294b3 0x157a1dcc3b91795 0x114c35f446f88de 0x128e1ab84a294db)) (q (w 0x22da529c24514a5 0x10041148a7b8bd6 0x20ec3dc89b694fb 0x28ce51988029503) (w 0x1ec43db87ff0b5d 0xf142d58dae8b5f 0x2f9a547c715046a 0x11fa540c7151502))) (q (q (w 0x305224ec5e7093a 0x11ec4c74a9b87fa 0x177448a4a9f8a3a 0x1e1c40d8316955f) (w 0x282e0528a0a9037 0x18a255ac5ab1735 0x52c2b54ab78a3a 0xc1618284f4957b)) (q (w 0x344215ec0490579 0x13ac05944f58a22 0xb9c1a48a8b01d2 0x112c522844e8693) (w 0xf6c4a0878889d7 0x1804526451186b2 0x28e651c887c8f13 0x21f234fc6010d3d)))))))) (q (q (q (q (q (q (q (w 0xf6c43e4a459392 0x27241438374949b 0x2dea4e4c4190822 0x15cc3fa4a8b8cde) (w 0x83c0f18b448feb 0x2f2a0f1c0c70482 0x285a107c7130476 0x1c544fb4a178b72)) (q (w 0x2b1e3a187cc93ef 0x309a237c5bd08dd 0x1ec5b74ac9871a 0x22641b3889495b7) (w 0xf6c2888450912b 0x226654b8aa687b7 0x2d9a10fc21f0309 0x2a8e5518af58bca))) (q (q (w 0x1a7414e8b350635 0x24aa188c4070622 0x1614099831b8b7a 0x24ae24884be880f) (w 0x2be610685150411 0x14621c4c38910f9 0x21f257dc48d0bf6 0x11c1c34a6794ce)) (q (w 0x15fc18d4b018092 0x2a46548887c8637 0x30e15880c30661 0xd2c57583dd14b5) (w 0x8400542b18486 0x10fc6a68a7087bb 0x26c64d8856a94b7 0x21f2538cc97137d)))) (q (q (q (w 0x150c33e4297852e 0xc0e18186968cfb 0x10f2583c12706e5 0x20b43db86ed05e6) (w 0x2c461e187510eae 0x2f2a1dcc3f30771 0x1e8258cc15507f6 0x9341084b1f91c2)) (q (w 0xdbe1b7887c964b 0x17ac204821d116d 0x2cd60a88b4a9667 0x2a22239c69508e5) (w 0x2bd234ac22d078a 0x2fa5a5c1510476 0x52465940bf8e7a 0x24fe387893e969b))) (q (q (w 0x17762ee859f16cd 0x34725a7c1d30311 0x166c3124b558f72 0x10241f489568b37) (w 0x17044fe49578bd6 0x2d7e2df8c9493fb 0x122645d88e10911 0x15625b4c4691b51)) (q (w 0x2d725b7c5b701ee 0x181c2024b778946 0xf661ec887c880b 0x2eca303c6550aad) (w 0x2a3443e4b8182d2 0x113c2a2844a951b 0x5c60b885708a8b 0x21f22a0c54101d5))))) (q (q (q (q (w 0x4e443e45a38b46 0x257629e895c8273 0x2ada557c59d155d 0x4ac43e4b878bc6) (w 0x42e123810a8257 0x11ba4bbccf112ed 0x21f2237c5810262 0xe5c43e4b8b976a)) (q (w 0x8b40848a84872f 0x281c10389f8950b 0x21f21a9c41106a6 0xa0443e43e387c6) (w 0xdb61b6887c8503 0x21f21b8c37110f9 0xf5c43e43cb8796 0x4ce099887c87af))) (q (q (w 0x21f21b9c37310f9 0x4d443e437586ea 0x48e091887c826b 0x21f208fc11f10f9) (w 0x4bc43e4127824e 0x4ee09d887c825f 0x21f21b4c36910f9 0xe6443e4395872a)) (q (w 0xa0e141887c8733 0x21f21c5c38b10f9 0xf4443e438d871a 0xf4e1e9887c87a3) (w 0x21f2142c28510f9 0xa2443e4287850e 0xe861b083a08513 0xa2a1cec3610739)))) (q (q (q (w 0xd84147428b86c2 0xd961b2887c851f 0x21f21b5c36b10f9 0xf9443e43e787ce) (w 0x23e647c887c87cb 0x21f24e5c9cb10f9 0x2a1c43e49f994be 0xbe617c887c940f)) (q (w 0x21f24e9c9d310f9 0x266443e4a15942a 0x289e513887c9333 0x21f252fcac510f9) (w 0x2a0c43e4a879542 0x206640c887c9507 0x21f2281c50310f9 0x2acc43e4aa19626))) (q (q (w 0x2b1658e887c9567 0x21f256ecadd10f9 0x1e8c43e4aed95da 0x29e653c887c8f47) (w 0x21f2475c8eb10f9 0x2d1c43e4905920a 0x2c765b1887c9627 0x21f2530ca6110f9)) (q (w 0x2fd443e4b099612 0x2d8e5d3887c968f 0x21f25c6cbfb10f9 0x30c443e4b8f98ca) (w 0x2e6e605887c972b 0x21f25cecc2710f9 0x310c43e47d78fae 0x2c2e585887c974f)))))) (q (q (q (q (q (w 0x21f25d7cc1d10f9 0x214c43e4bb3985e 0x226e44d887c90a7 0x21f25dacc9b10f9) (w 0x252c43e4b6d96da 0x2ef6655887c9297 0x21f25e0ccdb10f9 0x253443e4bc599ae)) (q (w 0x211e423887c929b 0x21f25e3cd4910f9 0x335443e4bc9985a 0x2f4e6c4887c979f) (w 0x21f25eacc6910f9 0x35ac43e494f929e 0x406080887c97b3 0x21f2235c46b10f9))) (q (q (w 0xd840c54bdb9942 0x13be277887c8317 0x21f25eec3611be1 0xd843a042c38586) (w 0x2f8662e887c8e83 0x21f23b7c76f10f9 0xaec43e454f8a9e 0x2bce1b08af28577)) (q (w 0x21f2065c3610195 0x241c43e483d907a 0x235e46b887c920f 0x21f21f6c36107d9) (w 0x2cec43e44fb89f6 0x24e649c887c9677 0x21f220ac41510f9 0x1a1443e4b7b96f6)))) (q (q (q (w 0x1cce399887c8d0b 0x21f209ec3610279 0x28bc43e40bb8176 0x28be51d887c86c3) (w 0x21f251dcac910f9 0x13ac43e43db87b6 0x27264e4887c89d7 0x21f2564cb0710f9)) (q (w 0x101c43e45118a22 0x2a2e545887c880f 0x225a43ecac310f9 0x20042634ac386ce) (w 0x200613185431266 0x344a435c06d10d5 0x193a149c3810526 0x24ce34586cd09ca))) (q (q (w 0x9c41be84030525 0x15e4249427184ea 0xa4e1e8837284eb 0x181a0e4c5930391) (w 0x18c52243d18ae6 0x124e4ac8aba80c7 0xd2c1248b150c35 0xbb405983ef09a6)) (q (w 0x3e41d681b90382 0xa24236800b02be 0x1a646548d391452 0x22a438186831142) (w 0x20b445d88e10dda 0x179468487fb0ff2 0x29841a588a50e1e 0x272412483d7148a))))) (q (q (q (q (w 0x227c37483971136 0x24d44798cbd0d9e 0x224c42b85830da6 0x22921a5c3b30da2) (w 0x1b9444186dd17ce 0x267455d80ee8c0f 0x181c450847d0cce 0xe6440c40ef90ea)) (q (w 0x22ec4ac88e101de 0x1c5411a862b0ff2 0x217c2d5834b110e 0x224c65e86cf113e) (w 0x1b4c42b893511e6 0x16045e840ef8da2 0x21c452a88828697 0x287c49082c3068e))) (q (q (w 0x1a4c01e82910d32 0x213431f8a75191e 0x167c3c385250db6 0x24545c38629084a) (w 0x8d457088a3003a 0x202423e84a70a9a 0x20e445d87f90fd6 0x2f143ed42c38e56)) (q (w 0x103c3678387113e 0xa4428189d31146 0x199c55d865d1106 0xb0c443889b10ea) (w 0x1fac404847d113a 0xe66581888c8587 0x181e2c884e709a5 0x29c230dc2991511)))) (q (q (q (w 0x1ec43da88bb0ea6 0x305430a8d1e8cbb 0x8d43c387d30cba 0x16a42cf85e50e26) (w 0x26ec566862c8db7 0xfdc68f87851562 0x305430a843f0aca 0x8d436d85af1432)) (q (w 0x1fc22d7c5e50e26 0x23844018747196e 0x18543a787591432 0x18b236dc713087e) (w 0x13fc619462d81fa 0xecc25387830a4e 0x23f437a889f007a 0x742b083eb057e))) (q (q (w 0x18a465b85990b3e 0x2b84451801d0c4a 0x1b6c4ac8803114a 0x19744df874f0eb2) (w 0x27dc1d244ff8c5a 0x5bc50f88708cbb 0x3dc26946db91c2 0x15e45cc80cb11ce)) (q (w 0x239c10c40cb923a 0x325207bc4950af2 0x2c10cc0f70ade 0x15be48e85791732) (w 0x239c26985f50195 0x15e400488d701ea 0x3da004c56f123a 0x2f34090800b02da))))))) (q (q (q (q (q (q (w 0x247410c40cb923a 0x4942bc8bab0016 0x15e42ac80cb0012 0x3d44918b268013) (w 0x134c47385bf1146 0x32e00485bd0b62 0x15542608cad07b9 0x21d4204831881eb)) (q (w 0x2294441889f10e2 0x5e4023881f10ae 0x239c60886df0196 0x1f043738579091a) (w 0x3d4474800a808f 0x11c48f80f5891a 0x150c06580090af2 0x13407a40478bf6))) (q (q (w 0x24023869913da 0x17ec47385430196 0x3d2023c48d0af2 0x15e42fd80470932) (w 0x273c2a180cb0012 0x170c58740098012 0x16342f940478b66 0x914651404d8b5a)) (q (w 0x3d612f8a388197 0x3de0aa85e7111d 0x2bda0bcc26116d9 0x31ca10cc88306ce) (w 0xc6626684d10bae 0xf7652887e50c79 0x1306232868b1a69 0x1ec2be816d034d)))) (q (q (q (w 0x15561de8bca89a3 0x292a2b7c67910c1 0x26da254c5450952 0xdba2c6c713124a) (w 0x33822d9c3e70256 0x11c45e045d79182 0x16042df88f88be7 0xaee12882ba8e07)) (q (w 0x2a297c52f157d 0x1ce2264c4c900f6 0x16dc425473982aa 0x139c4fc84d30fe3) (w 0x19e4264852d09e2 0x119c60f85831122 0x175434486bc8993 0x150c29687f109e3))) (q (q (w 0x19e423384bf09ce 0x2fa453284f0897f 0x139e608867908ce 0xa2a010c0211771) (w 0x139c42544f1859e 0x13c436344e78012 0xac2878da91982 0x1a244c8818b100a)) (q (w 0x119c4258a651772 0x132442b84bf0cf2 0x212a0c5c4e7112e 0x62e233818b1a5e) (w 0x13240c5813d1771 0x24aa09ec4670aae 0x2a0c5c4d30a5a 0x16e40c58bb9024a))))) (q (q (q (q (w 0x19e409e8a1d0b96 0x842b7412588ce 0x4f450e85b9024a 0x4e45dc402188ce) (w 0x2cec00541258042 0x1c2209ec4670042 0x119c09e818b0a72 0x4f633c802108d6)) (q (w 0x62e4318b351101 0x229444384130e19 0x277c25fc4290e2a 0x1312273c85700d6) (w 0x139a262c495195a 0x213443a8897045e 0x217c42b88a3113a 0x85422889e289cf))) (q (q (w 0x1ae426284e689e3 0x25fc3238b7b050a 0x1644384851b0a8e 0x2ee42ab80fb0b32) (w 0x4f44b28a650016 0x8459d812508d6 0x8633c84c908ce 0x49634682870c9d)) (q (w 0x175209ec4671a6d 0x2f2426083b10386 0x15fc6a282ed148a 0x119c33c81250042) (w 0xda435d844888d7 0xe62d58038898b 0x1d64562880b110d 0x188c37088030c26)))) (q (q (q (w 0x217c2d584e70bb6 0x1ba407d813906d6 0x23cc426823910ea 0x221a273c89d0a9a) (w 0x1bb41d983c515da 0x18ac287c7fb105a 0x181c2dc84bf10be 0x1ae42738b710b32)) (q (w 0x8e432386830d82 0x151c2968805109a 0x129c47984c90a36 0x225c2bf889d0a9a) (w 0x19e409280210aea 0x12fe63a828508ce 0x10a42f2850f13dd 0x16e442f86e1114a))) (q (q (w 0x122416544e78b32 0x325c218872500ce 0x1dfc2f288b71a3e 0x1d6455887f91176) (w 0x1bb41e1823b1006 0x35c438a87fb105a 0x1892218c26f112e 0x8ec21884899492)) (q (w 0x175454888870e2a 0x23cc2cc855309ce 0x15fc44e854d094e 0x139e3748575112e) (w 0x8ec2ba8489112d 0x22742a684a711e6 0x23cc21880210afe 0x191c341854d094e)))))) (q (q (q (q (q (w 0x21d437288a10aea 0x119c33c8c75050a 0x842bf889d0e2a 0x217c09c8b708863) (w 0x227421884898b56 0x191c34184e70afe 0x21d437288a10982 0x19e40108c75050a)) (q (w 0x24e46c1443188ce 0x11e41d983870986 0x2d9c4fa86ed0282 0x17944f787fb105a) (w 0x35c42d5822f0852 0x2a4420a838910be 0x191c3418431110e 0x129c479867908ce))) (q (q (w 0xa242bf889d0a9a 0x842ba889718ea 0xe46bb4415897e 0x21c442880398e2a) (w 0x22942098ceb110e 0x10c647983f1127e 0x122201cc23b0071 0x15fc44e84898b32)) (q (w 0x130408044bf8042 0xe44388bc90d56 0x22942338679024a 0x225c20a888314d2) (w 0x153425388f30aea 0xe6010857f113a 0x3c2b18c890e49 0x1d6445d841b13e2)))) (q (q (q (w 0x1bb4418882b0f72 0x19741e286470d06 0x229425f803910be 0x54438a823b14d2) (w 0x31d4142887511e6 0x119c33c84151106 0x15fc44e8575112e 0xe6253854d0042)) (q (w 0x191c5b88a450989 0x22942358d450e1a 0x176c2f385e510e2 0x220c63a84310dd2) (w 0x119c33c8125082a 0x15fc44e8575112e 0x129c2a684c90042 0x11e43ac80408203))) (q (q (w 0x10631289b11006 0x1294027830501c9 0x130c35186cd181a 0x634426805906ba) (w 0x13e44b81510172 0x1d3c67482991865 0x10a4452804f01cb 0x73411785ab0082)) (q (w 0x13e44b81510cf2 0x229442680e51385 0x3960a8842912c6 0x544020859916e1) (w 0x217c1ec80e50272 0x221c0808289009e 0x19e409284310072 0x105444184c908ce))))) (q (q (q (q (w 0x225c63a828510ea 0x23cc2bf889d0aea 0x106010854d094e 0x39614882991b19) (w 0x10411c89631099 0x404027885f07b2 0x23cc1448039110e 0x31d414288750862)) (q (w 0x19e409284151106 0x22742ba889708ce 0x153426480210afe 0x1c544434039894e) (w 0x146c311862b0202 0x270c3ac88030472 0x21d401c8547109a 0x220c0a88c75050a))) (q (q (w 0x22742ba8897082a 0x153425388f30afe 0x15fc44e84890042 0x379c4cc40218042) (w 0x8448988a28073 0x212a010c67908ce 0x14ba010c021027a 0x541b1404180ee)) (q (w 0x563b0879903b2 0x1dc2027c28706e5 0x149408d410196ae 0x2ecc0508b148237) (w 0x4f62e58b40824b 0x7661fd81550aa9 0x10563d78401197d 0x4d6050813503e5)))) (q (q (q (w 0x2a6a218c2490951 0x170c4a3446791aa 0x122636c889288d7 0x62c10a8c8d112d) (w 0x176c2fd825106ee 0x16fc41185bf18e6 0x42442f44a581f6 0x16fc2528558897f)) (q (w 0x27c53f895e894b 0x231c47d8409114a 0x974128818b097e 0xddc2178619042a) (w 0x18e204fc4a50ae6 0x22941f8860117fe 0x21c20c5c19304fa 0x225c42f818b1af6))) (q (q (w 0x27c25285730b7e 0x4163018104813f 0x225a04fc9b9013d 0x215a0c5c88d1706) (w 0x12242df8053013e 0x14c3f2885c80a7 0x27e2fa84d280a7 0x224c2df80531209)) (q (w 0x14c5268dd48327 0x257c1f540538326 0x21c45ec88a48327 0x2fe41fe83eb0b7e) (w 0x1fdc438427d97e6 0x12962df88c117b2 0x5442528b2d1149 0xecc13e87b11126))))))))) (q (q (q (q (q (q (q (q (w 0x217c42b8017003a 0x14c443819307ce 0x1c0c1f54017912e 0x209c2694017802e) (w 0x28d20c9c5bf1686 0x1e3c42f427d8496 0x215c29e8a5302a2 0x21c40ce827d09a6)) (q (w 0x22943a088e51142 0x129c30c87c30326 0x21c20c9c01d0b7e 0xecc6cf89711a8a) (w 0x67600e895f1686 0x15ac42685db1a79 0x1e9c3a7872b0cd6 0x2394601876710e2))) (q (q (w 0x37140ce88a507fa 0x5443c7847d10be 0x160457988571142 0x225c2df801d0326) (w 0xfac0298887002e 0x64e34786c8802f 0x1ec20cec21b03b1 0x141c47f41d988b6)) (q (w 0x6f40dc860f0016 0xf222dc2090422 0x296a01ec08b011a 0x2a252c5890e4a) (w 0x12fe43a808100ea 0x1a82260c773187d 0x130e3e985290f7e 0x2892262cbcf10e9)))) (q (q (q (w 0x53438c44e780de 0x29dc44b41438286 0xecc4bc450f8af6 0x1c451083788a5f) (w 0x1a454b89b28a73 0x1ffc0c78189084a 0x1c4c54d45558eae 0x15ae2648be08ac7)) (q (w 0xdc22b7c3971136 0x4cc1cb8487005e 0x225c2b78a070aee 0xf2c0e48b8c8adf) (w 0x2ebc1b7800b07b2 0x4cc1cb85771702 0xdbc52685d48b73 0x9541318cad0b22))) (q (q (w 0xe5c0b68b750356 0x281c27685770266 0x11c42b74255975e 0x225c50382550b72) (w 0xb86170887489db 0x228a2b7ca4d1b55 0x4bc54185918756 0x2a276c4ed072e)) (q (w 0x98c2bd85c3976a 0xf641ba45d5872e 0x13b42ea889c8c27 0x9bc1b644ed912e) (w 0xd661ac88748bab 0x298a323c28510e9 0x2914642863d09e6 0x1984371893a8cbb))))) (q (q (q (q (w 0xa6449882ca8d43 0x1b8c1b688a104de 0x18f419984f30d42 0x22942048c8508a2) (w 0x21d402c888310e2 0x17f42fd84d30cba 0x1e465685ff0bea 0x15ec0b681ad0dce)) (q (w 0x13b444e839704c6 0x47c1b844ed912e 0x1694599821889e7 0x29345ed8b2a8433) (w 0x2294276870f1146 0x1c3c4518a4d1bb6 0x21c22fec8a509da 0x25bc124885f0432))) (q (q (w 0x13b41cb851107b6 0x2f6c44985fd114a 0x19765ed83aa8433 0x170e2be8a370b85) (w 0x228a350c11f06dd 0x16e210cc2190cba 0x293445183ab04aa 0x2e042bb83aa84ab)) (q (w 0x19765b6884c8b73 0xe5c2dc8b3310e1 0x217c12a812f0b56 0x86452683d91146) (w 0x13b444b86e71106 0x2a10cc5fd114a 0x224a0b1c16302da 0x1b7c10c42559b16)))) (q (q (q (w 0x14d42694219912e 0x2ecc5bc8bc889db 0x289c42645b9945a 0x17f620883970492) (w 0x14940778d4116cd 0x10a42f2817f111a 0x3be42f82330b56 0x29e456d8b1d0015)) (q (w 0x24d444d80ef0b06 0xe5c10c82491126 0x1b4452688a307b2 0x17f452688a3114a) (w 0x1dac4cb40ef87ae 0x17f61cb836e8467 0x21c442f85ab1665 0x2294351c70f1106))) (q (q (w 0xd9c10c46b9913a 0x28e418c86168d77 0x15841cb817d14f2 0x98c1ec8a4d0432) (w 0xaec4f489290b0a 0x2dd42fe81a9072e 0x16141cb82631426 0x1954299801e8633)) (q (w 0x2e74146855b1742 0x224a0bcc17906c2 0xcac0bc85339586 0x15845228a95144e) (w 0xf2c1eb83d90432 0x5e613183970bfa 0x160430bc6bb1125 0x2dd404a417982f2)))))) (q (q (q (q (q (w 0xe5c64e85810e0e 0x1584299409584c6 0x5e404a86168a67 0x36f422740958632) (w 0xa1416982cf148a 0x29120bcc3d7149a 0x2ef4449428597fa 0x8642b0839702fa)) (q (w 0xa1416a844f0822 0x2dd40d781a902f2 0x1aec13183d7072e 0x2562fe8319012a) (w 0x1aec04a85811125 0x5e62b785fc812b 0x2ffc2a580211125 0x1aac4de84e90d96))) (q (q (w 0xf5c522841301ea 0x5e404a85fd149a 0x5f62fe83cb15d6 0x152c25e88f91125) (w 0xa163088bff1972 0x1b2434b864106e1 0x1aac5d18611050a 0x1584522841301ea)) (q (w 0x17f452683d70432 0x1cc40be8179012a 0x17f41e58aeb072e 0x3be077889c81eb) (w 0xf5c1cb841109d5 0x1ae20bec2490bfa 0x17f452688a307b2 0x2560be80f5012a)))) (q (q (q (w 0x223207ac1791125 0xe5c07a889b0ad6 0x21a4161899c82f3 0x158437088a501de) (w 0x228423e83d910be 0xe5c2fe80f50dca 0x227410c8179012a 0x3bc1318a6681df)) (q (w 0x8641b38935012a 0x1e603c8874812b 0xd2a077c2991369 0xb7443a40f5825a) (w 0x5f64b6887482f3 0x12545f48b6f161d 0xfdc19c878a8433 0x10fc6778437087a))) (q (q (w 0x8340608dac850b 0x104c22642c38422 0xb4e36a8866859f 0x2a16ac6cf10d9) (w 0x8a442c42dd8cba 0x86c4384319846a 0x8c4426434b90be 0x36aa1cbc07310be)) (q (w 0x694099893507d6 0x33c611804b072e 0xd2c0b3838d042a 0xe345ca81a48097) (w 0x274c1f740cf82ce 0xfac07c81bf0d42 0x15ec2c0842f0016 0x3584163439780fe))))) (q (q (q (q (w 0xb1e1b889d304de 0x217c11883971099 0x12c0678b951ade 0xe3410a834b02ce) (w 0x2c044e98d608097 0x8e0118370819f 0x20f450780cf0016 0x12c095838d02ce)) (q (w 0x17c467687ae8697 0x21c445288f51142 0x1b942bd8619112e 0xe3437082150352) (w 0x12c4a688a30256 0x89416e43978696 0x5840cb821510e2 0xd2c1c6839702d6))) (q (q (w 0x21c428788a482c3 0x5840d281af0282 0x253409588a30696 0xe3437082150096) (w 0x586114889c8097 0x65e0b388710096 0x692112cc411021 0xe3410a812f0046)) (q (w 0x283c0054023832e 0x12c44e42dd819e 0x8d4095885e8697 0xd2c11a885e872f) (w 0x108c063845a8797 0x2c4c438884d019e 0x69411e804b0aee 0xd2c1cb82150352)))) (q (q (q (w 0xf2c370838d032e 0xe343738586819f 0xf5c16e822487af 0xe5c0d283cb019e) (w 0x12c1c682150696 0x12c0b08023032e 0x21c411088568047 0x33e01188568097)) (q (w 0x58642f822d10ad 0x16d40f841978046 0xd5c5058b15040e 0x108c6b089cb014a) (w 0x2d1417641f18a92 0x35e45058a57014e 0x2c0b782c30182 0x4d60f88549026a))) (q (q (w 0x31c40680a71af1 0x31e2a489cb03c6 0x3240b789d516ed 0x17142da8d7911c6) (w 0x48c0f741e38a92 0x31c0f181350372 0x822063c84d03e2 0x85406341238182)) (q (w 0x22740678237032e 0x8c02580cf0476 0x150c33c895a8047 0x33e2008a7a818f) (w 0x215a09ac67f10e9 0x182c0ba4197812a 0x78e283860682eb 0x2dfa0f8c58514b1))))))) (q (q (q (q (q (q (w 0x14ac57d420784a6 0x88626689448413 0x412112c57f0f59 0x1c4c4db4105849e) (w 0xb763538a288587 0x1aba1a5c7131695 0x1c4c53e43978012 0x83e1fe820e8797)) (q (w 0xd221ebc5e3153d 0x1c5453e432b8656 0xfbe38884148693 0x18a00ac1130029) (w 0x1bbc01c406387b2 0xd461a888748073 0x21d2140c28110e9 0x19ec43a43438686))) (q (q (w 0x113633b8874882b 0x21d21c7c38f10e9 0xd6c43a4395872a 0xd1e1a3887486b7) (w 0x21d21a2c34510e9 0x23c43a408b8116 0x2460488874811f 0x21d2042c08510e9)) (q (w 0x1d443a40818102 0x1f603e887480eb 0x21d2141c28310e9 0xe2c43a43938726) (w 0xa9615288748717 0x21d2153c2a710e9 0xabc43a42a98552 0xab61568874855f)))) (q (q (q (w 0x21d2044c08910e9 0xaac43a42d185a2 0xb6616c88748557 0x21d216bc2d710e9) (w 0xb6c43a42df85be 0xae615f82b885b7 0xa3215bc2bf056d 0xafc145428d857e)) (q (w 0xd7e15f835e8517 0x25a1d1c2bf0745 0xafc1d04097857e 0xafe15f839c8743) (w 0x17821cec23b09fd 0xd6416f444f8b3a 0x12561c6890688b7 0x36fa25ecae50ef1))) (q (q (w 0xe3c22d44e9996e 0xe4c048817888b7 0x9d62a1827489d7 0x112227fc35b0a81) (w 0x17ac5e14507872a 0x14ae1a882e08a1f 0x15061a8834705d9 0x152e002858316d1)) (q (w 0x15ae0488135098d 0x223444b847d1579 0x27e2fd809e8adf 0x161e345846d0c9d) (w 0x1af22cec4cf0441 0x133c26686610d16 0xd6420a86cc8b6b 0x2b22e2c53d0d16))))) (q (q (q (q (w 0x1934013828b1522 0x21ac59f8658804f 0x1b2442f8ab30d32 0xd5405582fd0602) (w 0x213429e84f7004e 0xec441847d0b6a 0x22342c088570b8a 0x205c44b88a10afe)) (q (w 0x9e34585bd08da 0x2a4326828b14cd 0x99429f80a309ee 0xec441868b004e) (w 0x11b440b88970b8a 0x22342c088570b7a 0x130a013c8a10afe 0x77c25985a116b2))) (q (q (w 0x1d844ac87c9078a 0x1d443a787551146 0x3ec1b5818f08d6 0x1c423e861909aa) (w 0x18fc2a6828b0aba 0x215c01388870b6a 0x22842bf888d0b02 0x16f42368817112e)) (q (w 0x2a40b0885f0c9a 0x28c27b8099014e 0x9c44385bd08da 0x26629f80d50b02) (w 0xb2c14d801b08c1 0x1fa44cd8c8b1446 0x1f1c35f807108fa 0x26634580988037)))) (q (q (q (w 0xefc42f81391041 0xecc23588a30f22 0x365445140a38f06 0x6c3da80a3003a) (w 0x220c04c884d067a 0x16d431f854d0076 0x225c450858110ae 0x22342de846d102e)) (q (w 0x9e01388870afe 0x133434584150d79 0x15a2013c027099e 0x326444185db0282) (w 0x26623e8b971152 0x116075804501cd 0x184a013c59d004d 0x5ac00540a38272))) (q (q (w 0x157a054ccdf035a 0x28ea055c5cb08da 0x22c13640ad8506 0x348a06ac1ab0352) (w 0x19e44c040e7810a 0x11c4503416b88ca 0x2a667380a8835b 0x4be097828306e9)) (q (w 0x5e214dc64706e1 0x2a165c2e11462 0x8440dc81bb1ba2 0x113416f4211841a) (w 0x2e141be42ad855a 0x1a7438242fd8672 0x14140f4435587fe 0xd64480896e83d3)))))) (q (q (q (q (q (w 0x4d4155845a86d7 0xa04170446180fa 0x1196153804905da 0x1144224824904f5) (w 0xe541b643df87be 0x304c2a044b3949a 0x1bc2267c6c30d92 0xd4436644f796a2)) (q (w 0x2a1a8c4150d1a 0xd7a282c7d90a6e 0xa9c04943218642 0x14de23282d886bf) (w 0x14f62d885f70c71 0x134a29fc87f09a5 0x9443ef84b114a2 0x1fd429f42518ae6))) (q (q (w 0x18ea29fc57314a2 0x8942a1853d1b3a 0x21400542258afe 0xdb22cec0790abf) (w 0xdb61c583e50502 0x134a1f2ccef0995 0x157c17045a1980e 0x2f4c14983470a6e)) (q (w 0x243427984150256 0x32426944f38c8e 0x134c2988c168a6f 0x157e20a86471266) (w 0xb2a295c2810a55 0x200202ac17900aa 0x24042c282630cfa 0xb7a2d8c1350122)))) (q (q (q (w 0x16d622683470552 0xbb4162826f0525 0x13a2dec291064a 0x1db413f404f87c6) (w 0x50e58681430306 0x496092807f0b41 0xb6a0c1c06d1421 0x13fa2d0c647082a)) (q (w 0x4c400544ff814e 0x17861298c068b8b 0x17de2bb81331741 0x17f609a80911305) (w 0xc6442d821d10c9 0x301c29b80e88c0f 0x240421845378482 0x301c27685368863))) (q (q (w 0xa9453f461186b6 0x187c14284ca8c27 0x1d3230bc5df0a3e 0x2be2205ca3d0816) (w 0x33ac108461f8376 0x184231cc0a1014a 0x213402c86118482 0x242a320cdf9031e)) (q (w 0x19362f4851d0d36 0x193e1ea8937113d 0x213413b852515cd 0x842dd4659911a) (w 0x1fe44708d148cbb 0x19de28e85e90c52 0x8d42b185550f6d 0x19f613789d08cf7))))) (q (q (q (q (w 0x2e6456582190e75 0x158a10cc57517d2 0x227a0ecc3bd03b2 0xfc0058a03176e) (w 0x3ec07f815d0066 0x1d4c2c489ff031e 0xfe03885611336 0x16263dc87590949)) (q (w 0x2a33fc6df05c9 0x25ca345c165040e 0xc7415c469d84a6 0x91434f84b8863b) (w 0x13fe04584fe8973 0x27a34fc42b17b9 0x236426944838906 0x120c357c95d0736))) (q (q (w 0xd146aa44838af6 0x1ae62cc885c868b 0x63235dc95710e1 0x1c0235ec951152e) (w 0x1b06446884d04ee 0x23da35cc6b91095 0x1c44146d58a2a 0x17ec1e8400780a6)) (q (w 0x1c42543d18bea 0x2642380c8870beb 0x23f420a8689181e 0x1c162dd870386b2) (w 0x117622e80691525 0x1c1642587050911 0xe3c1c386130891 0xa942078d6c8893)))) (q (q (q (w 0x151c047845b1092 0xe3e1c78359026a 0x277a207c5cb15a1 0x223442682770a4a) (w 0x184e58a84d288b7 0x221c1de867b1315 0x19fc42b885f0212 0x189421287ba8e13)) (q (w 0x1edc4018a85182a 0x1d443ab87590f32 0x12f2386c3bd0476 0x2a1460a843d07ee) (w 0x1d84470879b0f66 0x3cc0ee875f0ec6 0x63c01b806902ba 0x8ec2e8870d0a76))) (q (q (w 0x262c08487f3077a 0x221c33f86b90ac2 0x215c382885f0e12 0xf9201bc88d113a) (w 0x18ac31083090a3e 0x25d454c84371346 0x230447087b71006 0x8ec3a787570eb2)) (q (w 0x147c315415d87fa 0x2a5c3db8aa70ffe 0x8ec5e58437135a 0x37b43a2430987fa) (w 0x188442685df0a3e 0xf9663586250c56 0x25d4572814d0201 0x1cdc47089a31196)))))))) (q (q (q (q (q (q (q (w 0xf9440187f90f72 0x3fc18483bb076a 0x267c32080fb021a 0x57436988a30b9a) (w 0x8ec35c850f10e2 0x40644e88871316 0x574438899f0c81 0x44411d86b91192)) (q (w 0x224c4c586d11146 0x223444e88870202 0xdc554889d0cfe 0x122201bc8570e0a) (w 0xde01b81018cba 0x12a41d0817701a1 0x1c344388887049a 0x200c45288a312fa))) (q (q (w 0x176c3ac86df0da6 0x116c03888b1031e 0x8bc01b86b9111a 0x197442b8109113a) (w 0x26e442540d190be 0x5de44380d10223 0x1b7c28e86171149 0x1d643db88030c56)) (q (w 0x1c4458818f0eae 0x93611d86b9111a 0x1b4c45185cd0431 0x5dc32e824c8433) (w 0x5de01b889d10ae 0x25f2088c111110d 0xf92126c223162e 0xeec1da87b70ffe)))) (q (q (q (w 0x57418489f1094a 0x185a0aec88d0476 0x1ff4312862b0c42 0x220c3ee803f0f6a) (w 0x1b7c2e688a502ba 0x7d4446823b0d72 0x51c2c4403f9096 0x8ec4be824d1006)) (q (w 0x1c401f88711316 0x21c201fc6b9111a 0x229445182190c66 0xfc2ba86df1286) (w 0x3ec08680ff0222 0x227442b80d102ee 0x14e201fc489006e 0x1b9c441829904e2))) (q (q (w 0x1d3c46086e31142 0x1b7c4528071031e 0x4044468109045e 0x215c44e803710be) (w 0x346217867e806f 0xdc1f085cd100d 0x344244884b110e 0x18f201bc03f113a)) (q (w 0x10343fa89cf1962 0x87a01fc2650ae6 0xf44357406b80d6 0x1224086c5730b7e) (w 0xde2dd884b006e 0xe6c63e8b0f072d 0x11c3f341478af2 0x5de090859c82bb))))) (q (q (q (q (w 0x227a10cc5930ded 0x172436b855708da 0x15c40f186c8843f 0x58c0f486f10a26) (w 0x227c41a89410d12 0x1f0c10f84d30dae 0x5fc4498cbd110e 0x7a64258561006e)) (q (w 0xb5c53f802b0655 0x2f7c2a28451034a 0xae1ac825f0116 0x2fc20f4c6d903d1) (w 0x19f41b1421f9322 0xef42b187b30f32 0x40c089874a849b 0x227c20a824c8207))) (q (q (w 0xa7c46081030dae 0xff42b189790f62 0x1b7c45282e50ba2 0x10bc01b817f0ac2) (w 0x40e42f8235077a 0x40c45282e51259 0x10bc36988a30dbe 0x7a442f8235077a)) (q (w 0x44e2df84828207 0x2274244884b006e 0x1b8c55488a10206 0x212a081c4890cba) (w 0x1224081803717da 0x40e38a88a2806f 0x15f4296848d0ad5 0x2a64291840a83d3)))) (q (q (q (w 0x1edc34d88e10ffe 0xcf446d8a9d0f62 0x93620085eb0452 0x9c614a8ae50591) (w 0xa5616c82bd05c1 0x1b0215ec02711bd 0xfaa16bc84d0472 0x1adc646432b8cba)) (q (w 0xe5e56088790996 0xe8601b856d112d 0x22941c18b4309a5 0x42411783a10bca) (w 0x22742c5885f0f86 0xdc44b80071372 0x35721d0c88710ae 0x5bc0058af90186))) (q (q (w 0x14d40648a0b16ba 0x11f41d0884a8187 0x223401b88971142 0x133429881808743) (w 0x26844578b608303 0xf86579884a87a3 0xe841f2c037112e 0xd6422443a18912)) (q (w 0x220c20b81411096 0x221c42b83a102a2 0x23f2206c037112e 0x21344f283291322) (w 0x227c28d85250d12 0x42411786d7032a 0x220c20b89b910be 0x11f444383a102a2)))))) (q (q (q (q (q (w 0x215c0388037112e 0x2234450840d0cce 0x2272194c3e51096 0x221c19483a18bea) (w 0x1b64449865d0912 0x1e1c25584c08653 0x109443c8a090bba 0x26521f2c47d003a)) (q (w 0x6d40d884dd0a3a 0x16ac0ee81df0c46 0x1a41f288a3078e 0x424359818700be) (w 0x179c42b82230296 0xdc44b832910e2 0x61c088885e830f 0x1fe41b38c591126))) (q (q (w 0x22ec3ac87651012 0x22842b787ef0fd6 0xca443885e710ae 0xf8401b888d112e) (w 0x4460808037112e 0x44608887011139 0x1b143668c010a11 0x64453941878f86)) (q (w 0x17940e3818f12a2 0x1e3c0a281090476 0x544441801d1ae2 0x215c44681110f1e) (w 0x6464258037112e 0xe1c02b82d113a1 0x108c15280cd0662 0x2834327816f0016)))) (q (q (q (w 0x1734338863f082a 0x18bc532405787d6 0x12fc29b80eb180e 0xb5c39a82410a36) (w 0x11f402b889f0cc6 0x19c444b801d111a 0x295a02bc88307d6 0xd1c2a083d5083e)) (q (w 0x195c2f2888300ae 0x37ea02bc23b112e 0x22945a180cd9b02 0x228c1f585cd00ae) (w 0x164308827680af 0x162c36980568363 0x64442f8111006e 0x184202bc857113a))) (q (q (w 0x15c45041b5897e 0x7e418a80bc80af 0x32dc280858f03ee 0x228c00e8879093a) (w 0x32dc1cb40bd8bce 0x1cf405e87151726 0x1b438e876b0ff2 0x20fc2b687ef1176)) (q (w 0xb8c45c87211582 0x15c438814b0bce 0x223444b88a108fa 0x44444e823b006e) (w 0xdc44b83e110ae 0x132c35b88b080af 0x1fba05ec51f09b2 0x51405e878d0b12))))) (q (q (q (q (w 0x179456088b5131e 0x199c1eb847d06ce 0x6446b8823b00e2 0x2bcc450803b1106) (w 0x44444b88a3003a 0x227442b8037111a 0x5202bc6d300ae 0xfdc3ae8725036e)) (q (w 0x2a144528d1f0bda 0x220c3cc87b70dc2 0x53c0a287510eae 0x1e3c43584df02a2) (w 0x7444683bd0212 0x7d444b8af31142 0x34f4426823704ee 0xdc1f585bf0bb6))) (q (q (w 0x56088885700ae 0x217c4e680cb1749 0xdc1f585bf002a 0x220a00ac5db00ae) (w 0x17c445286e1002e 0x15c446801510e2 0x5601b88971146 0x35e205ec9890e9d)) (q (w 0x34f451686b50326 0x93c2a4810506b6 0x21ac0c7884d00b2 0x54444186e1017a) (w 0x217c0b081090f1e 0xfac2df88570222 0x2bcc450847d00ae 0x223401b88971146)))) (q (q (q (w 0x273426940cb802a 0x4160c08b431af2 0x15c1f585bf0196 0x264a065c0371146) (w 0x1c941838d9f1a9a 0x277412d835b180e 0x1a407f8dc50f72 0x217c3f7805904ee)) (q (w 0x15bc56088b50ada 0x21c4025814b05c6 0x7442b81110196 0x11f402b83eb0b7e) (w 0x225c4518af31142 0x32e00a888d006e 0x58408480bd031d 0x44401b889710be))) (q (q (w 0x16fc08240bd90ae 0x21c40258cfc81ff 0x32c03880bd01fe 0xfac450847d002a) (w 0x44444b88a315e6 0x15c42b8037111a 0x43c25c40158da6 0x2d7c1f540578b82)) (q (w 0x32e01b832a817b 0x112a00ac84b002a 0x92420e834314fe 0xacc61940ff8e62) (w 0x225c44686e11106 0x3fc4384105806e 0x3fe2f285e7114a 0x22c09487db0349))))))) (q (q (q (q (q (w 0x6bc098815e8213 0x3a2088c24911de 0x146c045825f1b6e 0x89c3148877109a) (w 0x25a457a87f90b32 0x87407f8359003a 0x10c4438836b10be 0x4a64438903111a)) (q (w 0xf7c1478a6f01cd 0x152c17a828e8263 0x4d41708131055a 0x1bec09485830122) (w 0x10c41ac8903112e 0xfac4438703002a 0x147c3494129806e 0x17743f58a091012))) (q (q (w 0x22340c5887908fa 0x87c1474131912e 0x4d460682e10a96 0x1b7445081310122) (w 0x217c10e8129114a 0xdac07f8871113e 0x240c1ac84310e06 0x225c00e8887002a)) (q (w 0x21da094c03707d6 0x1b140c386a70aa2 0x25043448d390cde 0x64645085bb0303) (w 0xdc44b83eb117e 0x25ac1134193911a 0x1c2c0fe8871109a 0x5444681931106)))) (q (q (q (w 0xdc44b85e5003a 0x8408240cb8196 0x32c45286d7113e 0xdc45183eb0252) (w 0x23c408840cb910e 0x1b4c06541059126 0x4462ce81a48197 0x220c1138e010ff1)) (q (w 0x21c40158155109a 0x7407f843106d6 0x32c0a088871146 0x225c44680151206) (w 0x220a015c6d3006e 0x4840aa800b08c2 0x41404381ab10e2 0x228c1b383eb11e2))) (q (q (w 0x129c0a08037112e 0xac36980150122 0x32c44380151206 0x3fe03287448057) (w 0xfac3fc8cf10321 0x223401b88971146 0x27940328a7e820b 0x14d46e0412986ba)) (q (w 0xfac0948411043e 0x114c3c0412986ba 0x156c330847d19e2 0x1a240c081871142) (w 0x1640d1819f007a 0x1764426835d0252 0x92445285e5020a 0x225c446801d002a))))) (q (q (q (q (w 0xfac4dc885f0c32 0x5040e580371146 0xe44441815510e2 0xfac0658015110e) (w 0x197401b88971146 0x1b4c01b88a307d6 0x924254884a820b 0x225c0aa8871002a)) (q (w 0x199c4c74129806e 0x1494649818188fa 0x7f410a884d00de 0x179444388a31456) (w 0x5436988a50852 0x220c01b8897111a 0x32c01581050252 0x4a444186e1110e))) (q (q (w 0x40408280cb110e 0x32e20882108057 0x2b4c1c1840f0561 0x4a62f281d8820b) (w 0x61e11e89ab0235 0x1f141b18119095d 0x46623e8cf10f2e 0x203c33688bd0959)) (q (w 0x11e44d482a30eea 0x9bc08c88a10cbe 0x11d431f841505b6 0x28428d855d08a6) (w 0xd1451683af064a 0x22c07f82eb060e 0x21341ad874509fe 0xddc2f2817f030e)))) (q (w 0x54c0a0836707fa 0x4b42e68c0502ae 0x217c11f88a307d6 0x2394438888d0252) (w 0xb9401b88970c32 0x54452802b085e 0x1ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,25389360799403214108672004),(3,16980385985),(4,123709488275657),(7,1261025489527685125),(8,13023815693936053395461),(9,693328631907169929454030012421),(10,1245237),(11,1139534415144755255),(13,69952732903825852033677450749531201561),(14,16979599447),(15,515044718533180521813973803150),(16,15369674953),(17,100609676443681),(18,7969880750134456926341),(19,1031448024290336973),(21,6510084149),(22,31435871731111196889522201),(26,232759023920552554471440326663),(27,1761333),(28,76473118375285377283366964),(29,3800421132487614603289),(30,76472970765273749857050711),(31,1013428127954116753),(32,7969925795479465107591),(33,129659876868988179732037639),(34,7674638256168252833927),(35,9335065932723656401095),(37,86871619674145),(38,309514027546316075879368998941),(39,1031419432960950324),(40,28412155085388391460806675),(41,139103321989175),(42,574473698805677192465142054952),(43,9408852909568115859613),(46,31133308234798268361678855),(49,62871669760841433184608308),(50,345764107516461582118808967110381446242440),(53,84626320145663420233056273),(58,79723788034088),(60,84121834545192),(62,110510113611816),(64,79723788017704),(66,84121834528808),(67,7859218300090709098629),(68,110510113595432),(69,84122371432488),(71,110510650499112),(72,110511187370024),(74,12953264180),(75,7379382251952721133609),(76,6937009983882979716203756388950041),(77,14093889002891697938487),(79,123710025162956),(81,7859182271294428389428),(84,65289853400928323191906440),(85,8449581680390233628820),(86,7859137218253643218984),(90,3210048738393241862152),(92,84628386433217748785111057),(93,1031441425005322292),(94,1139534415682781385),(95,14462598659850004193286),(97,39548731803861732893332468178619613329),(98,1000352270530815683385840893981),(99,1139541562978214089),(101,549703714459905872631067492484),(102,9408979009257566625949),(103,38690312137562601568862239),(104,118206157824065),(105,45640750111584737416126472),(106,37222765357876624705280241754222788648),(108,7933005262641651941521),(112,7637744768020833730696),(113,623989487800123290906336002184),(114,8781695123054638997543),(115,65289853400911829846237224),(119,2109625638609076444636702149255176),(120,864796144030818462),(122,123709353599129),(123,255046177048793809618980880415),(127,628933990823183323540354408488),(128,1646645),(129,138547122937921),(130,631413802456728396355540852884),(132,36557583432707921735826959539698278440),(133,65287861012938631364616325),(134,1139536614907371733),(135,1148538315798208669),(136,55616491349509745386078248),(137,1139534415213011097),(138,4827787959666002072814074915397640),(139,5152281742740121750094793346826382),(141,106390194929471082820280337),(142,8191345248066774179987),(143,84122639949876),(145,57429880105955486069825671),(146,42373564366741046240971477182202290228),(147,117107988783156),(148,316951037030890314055526293533),(149,86321931657268),(151,6936804518167793008680),(152,291314939380678368912351523513056968810518),(153,117108257234996),(154,15638011944),(155,69218862224589580804358277),(156,117108525670452),(157,117107988668468),(158,64382863906313925882445969),(159,7822122132367738052740),(161,49183545462245299576906760018397945877),(163,9335097460120071250096),(172,215421213909605466986906886161),(174,42041541450294679814041758599604732105),(175,87421443301508),(176,85772108046369),(177,118207768879236),(178,6789117975588439728263),(181,1031443075682607240),(183,100615985488004),(184,8191327264457341788307),(185,85772108210197),(186,972895730904850567),(187,959350843269783592),(188,8560118003803140194344),(190,7416460413525533196328),(192,21269737260936610676733093577981427720),(193,180754056774254434499455762441),(197,12618536826695666352150),(202,257515709381291294091886362632),(203,12952436760),(204,1860034479222349855),(205,15237474523478155927583),(206,38688836253901174958448669),(208,257515709381291294091886379016),(214,8449577176787116400692),(216,65893836582785428941381641),(217,3210026233039891406868),(218,8043496574799578275880),(226,119860794851527),(228,995397782834741403),(232,1139536614906896436),(233,96718788354523707256053781),(237,240186059803931909357631078412),(240,38386604821521011883319304),(241,14967087313),(242,4482952329251437458081546318782599),(244,968387732828266536),(248,1148541613527785625),(253,140201625485471),(259,6789108968389319204997),(260,8781663607213298098318),(261,59243416400319521383055493),(263,38386973733881740769042454),(264,549702807765541161659186462852),(265,27203708975713964821717033),(267,10330424396301230874632),(268,1139540462795194523),(272,1040457422635442381),(274,1148541614333436064),(281,8782516109848532602193612334309380),(294,174245675447281956184165753481068242264081),(296,1013428127954116767),(298,1867988),(312,7748613367788507216164435339321352),(313,89464348029149190027550728),(314,8560329705424642711688),(315,109960826658825),(317,1144019320927789214),(318,1139534415078351001),(319,6004316231099598000573751083728900),(320,95118829191208),(321,90718635196456),(322,1012731670923948710961466384416),(323,125905692565556),(324,125905155432500),(325,774709854475821097),(326,1026915284114505769),(327,1026915284114505781),(329,842263300809064500),(330,574473698252265859756737200168),(331,8412152194057900466201),(333,1031425479670136872),(336,62871669679760696973426833),(338,100617059360808),(339,96218475716648),(340,127005338427432),(341,100616522227752),(343,127004801294376),(347,819750800901324841),(348,1035927981531652137),(349,1013416031379775540),(350,1031448024021835924),(351,864792845494951977),(353,96718751479049957876768785),(355,49185168260543073919267541683194372104),(357,574473698252265853157117050920),(358,1860091655303389209),(359,9408708775685859410080),(361,116558836572190),(362,125354929791006),(364,8560118009300832780328),(366,8523427190833897922695),(367,8560118009300832550952),(368,8560118009300698333224),(370,139650862686305),(379,12819341489),(380,139100100599860),(381,69219120623130597913763988),(382,122112945055167462204842022),(385,1135037413527748797),(386,130302598029444),(388,21270224038766493337337065793260822532),(389,29233155025184881187793360481370160312323022143492),(391,1148557007495880861),(392,1052357243690982083009507156015),(395,115465919366389619713884238),(396,711654509541597217),(397,1013427027905683604),(398,1035927981732978729),(399,4575283477618826264620),(400,7084346956006177234985),(407,72240992360238507778736264),(419,11879702568),(420,4686035998008135917599),(421,38386973855493774786355225),(423,139103590588512),(424,125908041441320),(425,544756488549490769625015885969),(426,14093889002892301967407),(428,12953460776),(429,11879456808),(431,495228912380657396922425835560),(432,1013430326977044532),(434,103916265316404),(435,712789),(436,101715899752500),(438,1139511322648936488),(439,103366442254388),(440,101166076821556),(441,103365100077108),(442,846777896022474804),(444,89464311009554755215458329),(445,316932297389270077608584019990),(450,84632186462502430510931993),(452,106115288719412),(453,101717106917416),(454,101717107744820),(455,9334957830937288777768),(457,101717107744808),(458,106115287646248),(460,10331077423744959062036),(461,1139534415481471191),(462,982953711112097327789247799321),(463,871556941372259396559292784671),(464,12952797237),(465,864792845495762985),(466,2089014),(468,140201625510047),(469,1736829),(476,38690238206452976041852950),(484,38388006895662306659917849),(485,572010485164548127),(486,1860056471602651158),(487,124830076656737784900608025),(488,38689205319396932068753425),(489,139100906020916),(492,106115556941876),(493,1139516820946157620),(494,9335065929974877388960),(497,103915459944500),(499,139100905775156),(500,1589841045729558590),(501,16980295892),(502,5111711971772292256281481385705525),(503,38388006850631809420754975),(506,96718788498638895130607647),(514,990912328974688415),(515,8301994212603360124980),(517,519972726879247594550935319446246039846943),(519,121510330744989),(520,106115691282591),(521,140200686117036),(522,15638241320),(525,1000352270530815679537214652445),(528,10330505459994743455761),(530,106390194929461736971173917),(531,62870636662084321626095751),(532,70927023611991),(533,1144019871287582878),(534,7674750854405274304647),(543,96718788507646093580116000),(550,15638257704),(551,106390195055573522861785119),(558,3579051196402100281349),(559,3837386685925652897799),(561,70125556787483129102409863),(562,574460400068223072287630721064),(563,21270224038764377532685299455109603353),(565,139103322087612),(567,1013427027905290373),(569,316951037030912844148290879513),(571,125359158239381),(575,106390194929469984248176671),(578,38388006751549868503990294),(579,8412688192242478907524),(580,1736757),(581,2064485),(585,15237479035874883067945),(586,959370087005102132),(587,8523409190730717003911),(588,8191327264457945718919),(592,1035942826683719814),(593,12483698833),(600,8302021240249243664543),(601,1139516819603095592),(609,446467747392695140026935415505866210197520),(610,1031427681042202664),(612,125908377215129),(613,224306412503116),(615,71939794166226499384443066),(616,7933005263191407755399),(620,37480131907821365780660252),(623,316932297389292586809755336712),(625,126034501605920164077404172),(627,2596405942860879737304711298285585),(628,479138842361942293167218892346047156338692),(629,70125113953016125653721128),(630,119860794851473),(631,139102986289204),(632,56826302716425999160188953),(633,1031410636598706216),(634,126457260597391),(635,9335079442971776032900),(637,990909029164458036),(640,37480131907821365579317276),(641,1139516820878950452),(642,8449622213886123122834),(643,7121298999746991915048),(645,990909027084042373),(646,139103590490276),(647,316951037030912832053662965785),(648,1139516820946296884),(649,1076479072627450006),(651,591805161882311353947127013526),(659,3320778767723590647824),(660,3542180230654153293840),(661,8560118007649551155240),(663,57126467915266988645335072),(665,1736791),(667,65894131807252909323853960),(668,255037713018322819097787834388),(670,9408852907918848819360),(671,123709488275616),(672,12483698728),(679,1044961021926613044),(682,71282447736861470221365513772794585108),(687,77077470622648143599534120),(689,96718751479049958212427805),(690,10330361346456203501573),(691,1540300897656692758),(692,67102135271649454511538321),(707,1044961021927202980),(710,314466088827968227580324397073),(712,2064596),(717,316951037510550711913650044960),(718,84122438541352),(720,8449401510561984184360),(721,1013428127953821748),(727,2576106208142118839890548996939801),(728,1013420430030217256),(729,1139511871331835956),(730,1040432680737505320),(732,631412290081838163164841181236),(734,49185310210178036726575789556455833641),(737,64987179224154252015337524),(738,959350843269857414),(744,4685909879623765975069),(745,1135030266232471708),(746,103366441467941),(747,1860043275114045481),(750,38689205305893830237855766),(752,7563957790077264994440),(761,1031445275242176564),(763,968391031631585332),(766,7969952819276588195880),(771,864778000343506977),(774,8707908164912011403409),(776,8043496574799511093288),(777,65893984233300869537472652),(778,96718788228411921164140573),(781,314474552710671593135073992736),(782,18740379517029239962648584),(783,62568921770066171340759190),(787,1892406),(790,3468379716619109343251),(792,15237582618668124790857),(793,4686035998006323879967),(796,631416521322206814367288270989),(801,8597155632979574562964),(803,125905154768936),(806,316951037252296286634104045600),(810,1031444175731146949),(811,38387195238940657437827097),(812,36558090532550306077148142095686696985),(813,38690312196115996344827942),(814,14295834677),(821,10330505479785952755729),(825,125907840344228),(827,38690312164586949052014624),(829,21270224038760750644523470376667389972),(832,37782510923156367232720925),(834,1139536611417161780),(835,4021840617514677665836),(837,455609995051316395033664569489),(840,42207532655818064186526380050776989832),(842,38388006751547118584045593),(846,64987179102553213584441489),(847,76773873955544700342730805),(848,846777895284269108),(849,6715326497341832142945),(855,9335065933273747882199),(856,99135754568056224505733137),(861,47757292813271206405267481),(862,983009018693437312647097892868),(863,99135717629532080812924953),(864,4056838486151111861644931981639705),(874,8228180198765087563912),(877,1022593786377482732139784626241),(889,1139534415078727881),(892,15238150085414641737759),(894,19647295278696244109811718),(898,12952444968),(899,972894627769163909),(908,213856219611140),(909,11437553313091718209561),(911,316951037510537185169835950112),(912,3579060201952221798408),(913,38387453493357689371549721),(914,222652312633348),(915,3318039),(916,224851335888900),(918,216057927548972),(919,1878051627853185044),(921,117107988676660),(923,3547447),(924,1860034478551121951),(925,7969961825925885845636),(927,3318031),(928,9372085527150213128245),(929,3547409),(930,76472675441731484377055377),(931,106390195064580722116526109),(932,1002816059321899812604786917382),(934,3320765255823988736044),(937,3449113),(939,3514649),(940,3547417),(947,227053312335894),(948,3514655),(949,3547423),(951,139102986395700),(952,30829748429675369062522886),(957,3481897),(959,3547433),(962,217707194990636),(963,222657145061452),(964,1148541614534811808),(966,12618144960200965808201),(968,96718788498638893922623505),(970,167681563672652),(974,139103724937380),(975,31434358953969869062979592),(976,14093889002892771729463),(977,8412688192242478899252),(980,76473118285205137123434641),(981,108313439338637),(983,14093884498192089227295),(988,3547457),(990,1013427027301343385),(992,1761382),(995,3449161),(996,3481929),(997,3514697),(999,572010484359241759),(1000,38388006850631808145678353),(1002,4422080338314117699579800034803847),(1003,564565947324812459414817767476),(1005,100615582834820),(1006,959367336615452819),(1008,38688024583643434395549713),(1009,16980344893),(1010,139103322218702),(1014,2810167),(1019,1396163717603188767),(1023,3514721),(1028,3481959),(1033,4095636594410358423596),(1034,4722938491703528972310),(1037,945824880326190611723826348108),(1042,1139534415280119956),(1044,1139540462392541341),(1046,3416445),(1047,257515709381282286892631638024),(1049,38388006850631809420746777),(1057,96718788372538105631416337),(1058,725163654659670032),(1059,9408979010358151995444),(1061,2064437),(1063,106390195055573521922596896),(1065,139102919041076),(1066,125354527137816),(1081,2064612),(1084,38689205287875036433350678),(1085,3800358072195683131399),(1086,990910679572783156),(1087,1013428677710028960),(1090,1892478),(1092,977365238222061640),(1093,64987179143083960426365063),(1098,138552828133500),(1100,314466089934835922396606816260),(1107,96718788228420168440864797),(1109,986407079945412756),(1110,31434469571377318393446417),(1112,2596388618048186468677241691906068),(1113,316951037030912840300000182303),(1114,28412966809682178847457288),(1117,3383639),(1120,3383607),(1121,38688024583643434395533329),(1122,154485544902678),(1125,1396185707835744278),(1126,1261089811427696662),(1127,67103020796430335752716433),(1128,11843278096073809510436),(1129,572010483352567839),(1131,990910679572701236),(1134,1544805049455853630),(1135,8449622214436684669076),(1136,3383679),(1137,8301967182756440096913),(1138,576530577130709023),(1139,1013428127551529110),(1141,972894630990356532),(1142,68010047175525681025196168),(1144,119307279958088),(1145,119302649348120),(1148,990910679572750388),(1149,88517129011230),(1150,16980418780),(1154,139102986444852),(1155,959370087072210996),(1156,3137889),(1157,316951037510550711912844738592),(1158,101715093651496),(1159,8191327264458080379030),(1160,316941969902775761950352859161),(1162,38689205319407381590360096),(1163,2892097),(1164,2596388618047743710802222395031584),(1165,5152323844186031364923433679986828),(1168,14093889002891697987639),(1170,176475777458214),(1171,57429843203460139597349006),(1175,67101249760377172994998414),(1178,84122639433780),(1180,959370087072161844),(1182,968384434159108228),(1188,139101979771037),(1189,139102516387892),(1190,1139511321576022068),(1191,1139527816062410804),(1193,1148541614803345562),(1194,8301994186211859808392),(1196,3383655),(1198,1139534415682797773),(1200,9408852906269245431961),(1203,968376734893375635),(1204,227055460081686),(1210,1396185707835744294),(1211,2596403473328473425812999538966560),(1212,38690311993429820635922464),(1213,2629929),(1218,66196547657539709675143308),(1219,3137879),(1221,1761406),(1222,2596405950115430860254854288506888),(1224,139103053717710),(1228,139100905914420),(1229,3449129),(1230,1540300898059345990),(1231,1139531116677685405),(1232,10330613570575056158737),(1233,96718788507646094117044256),(1234,1819489987679600669),(1235,5152281742740121736583994464714894),(1238,316941969976585257893065359392),(1239,9408974512256620175567),(1241,8032705751524030533150446505426973),(1245,218254266122244),(1248,77077212197062438848536726),(1250,2596405950115430860254854154289160),(1251,58488628272479895562369179901885775904),(1253,103915527053364),(1255,123709890928846),(1256,139103792046244),(1257,101166680801332),(1259,1032278),(1260,1445725303736819750),(1261,689131017068421252),(1264,3209981187697835974676),(1266,869299194304913553),(1267,3579051193653321211926),(1269,96718788498638894191026193),(1270,8781663611061588770958),(1271,106390195055573523063087129),(1273,11437373174605322436639),(1276,972894630654976052),(1277,316951037510406578031393218585),(1278,1013428677709635731),(1279,10330505466592283009046),(1280,96718788228421267012952081),(1282,66498779238544706425299091),(1283,968391031027605556),(1285,7674624745370176069774),(1287,716158662482231443),(1290,76169411045734636842025012),(1291,66196547783641049131622548),(1293,1860056470931103766),(1301,1139516820946346144),(1302,7674633752569565028488),(1303,1139527816867717172),(1305,106692426384358796456960017),(1306,1139534415078359193),(1309,959367336950964276),(1310,38387490413869084560539692),(1311,8560302678878136598664),(1312,7969822193993922060423),(1313,38387453524891684802379814),(1314,106115557081140),(1315,871586562342371345145644417056),(1318,139101174472756),(1319,8302007728900270194847),(1323,855787295844065437),(1326,16980418748),(1327,1139529467276009524),(1331,106115154313268),(1332,38388006895679900658098201),(1333,1824027674583752780),(1334,99139185689483229163495449),(1337,8032705751524030533160342110076957),(1344,314474552489409746191140593681),(1347,968361341596360756),(1349,127008962355252),(1350,103366442131508),(1351,4612122911576070422557),(1352,959372835784204340),(1353,3579051193653321211912),(1355,1787959290313760772),(1356,14093889002891899527230),(1360,16979959860),(1361,626454484114862800024641994774),(1362,556749474090244277097970156648469169831942),(1363,1783495277937418316),(1364,1761334),(1365,38690312137562053155471392),(1366,1396149973036507155),(1367,38690238350585758451548192),(1368,10330568516987066195975),(1370,106390195055573522123563033),(1371,106390194929471083222999072),(1372,2109531549725444853037173026586632),(1376,3468379739159299039239),(1378,7121289989798958981172),(1379,2695441),(1380,959370085729984564),(1381,122609976574111),(1382,1823973793681547270),(1383,131407143452876),(1386,67103352950436193197244548),(1387,316941969976585257892931043360),(1388,38690312124036959078678560),(1389,65289410679057909711839367),(1390,564567156693426008649184288820),(1391,990910129817329812),(1392,12987070831177568362525),(1393,118208171532420),(1394,1720445434922934319),(1396,16980082861),(1397,12953534641),(1399,1396146124343336982),(1400,1148524020469325969),(1402,38690312137562603045257238),(1406,11806488233050628382752),(1407,25389360799404313821626372),(1408,855785096552194183),(1410,99135754568056224505602065),(1412,1148557006153965620),(1413,968391031362986036),(1415,981902929958609095),(1416,84931761757411104486957088),(1417,959367887377899572),(1418,7637744768021773295756),(1420,38688836253903923871744031),(1421,1819489987478298665),(1422,65289410679057909309022260),(1423,15237587135462763929655),(1424,176475777458198),(1425,85770296107069),(1426,67102504287595721525436558),(1427,1867901),(1428,15975456864323064266784),(1429,1736805),(1430,1860056469454905366),(1431,704566),(1432,8560262138234951311495),(1435,38386973832963681350451225),(1436,13023869716791220813832),(1438,21270224056100978138143382098443239432),(1441,16980287693),(1443,68010194789996373361197108),(1444,905303798645293096),(1446,10330469445491778330632),(1447,53174799223026417364590348497332674582),(1448,1067478469435760772),(1449,12101960372664677203976),(1450,15975740625734406209568),(1452,1612345848116158543),(1453,12102005474083973177412),(1454,7674638256168252850309),(1457,1013430876732858420),(1458,9335065929974743072916),(1461,139102986404013),(1465,66797874337091978287906838),(1469,127558718169140),(1470,106390194929467234999345183),(1475,106390194929467234932301856),(1476,33249297426092078395867158),(1477,139103590424628),(1478,968358592548855860),(1479,9335065929424986906676),(1480,1062977070509400240),(1481,38690238350585758451236886),(1484,120960776315013),(1485,139103590129716),(1487,10330613566177009647636),(1491,959351393092788276),(1492,1013431976714756297),(1494,1013431976714305681),(1495,990910129816936500),(1496,140202833731774),(1497,9408636702147627589684),(1499,1031445275242299525),(1501,140201625632927),(1503,1139534415213011077),(1506,1031424930250530868),(1507,77078356052834189938163764),(1509,38688024583653881769361430),(1510,990909029500002437),(1514,70126147101307335622295604),(1515,96718788372538105295929375),(1522,38690312164585298844901417),(1523,115457101809195093984813111),(1524,1139528917520589001),(1525,1139529467276009625),(1526,1139528917520195737),(1532,96718788228420168440864793),(1538,4685909891719199383574),(1539,7563957791726800871560),(1542,1148545462221480112),(1545,1049465172316979241),(1546,96718788372538105765789725),(1554,1139534415280120004),(1561,2089062),(1564,38386715538020300621275180),(1567,886453928013460628651850924038),(1573,139102986428590),(1578,15237587135461220425759),(1583,38388006954235494054682697),(1585,1337638912679927846),(1589,106390194929469983308652561),(1592,1139534415078301844),(1593,1013430876934627488),(1595,1013430876733251744),(1597,49185168203596018723410627093334376484),(1598,1139538264174731440),(1599,1013431976445812881),(1601,1139534415078695060),(1602,15101280465),(1609,1499238),(1610,1013431976714739913),(1619,1139534415213011140),(1623,38386900045993434027507756),(1627,12987084341976450572320),(1630,119311306506264),(1652,1860034478551121945),(1656,1860043277261791305),(1657,1445712111543705673),(1658,37782252628212986168188974),(1659,14610393324560448962604),(1670,1002816058657857559997156835332),(1671,2596329188160407874007276720431124),(1674,14093889002892302229583),(1675,99135754491495030840434713),(1679,1819524072808636460),(1682,14610114072242869878825),(1683,1139536614907257008),(1689,9961593115210722435078),(1694,1013431976714297489),(1698,140202632143007),(1701,314467903397401870129397424169),(1712,105015642783903),(1713,16980345005),(1719,68010047175525681025196180),(1720,1499262),(1721,4686035992508765560857),(1722,31435871731111196889497625),(1723,38689205310397432080031775),(1724,123710025072799),(1725,1013430876330262687),(1726,1062963875161702575),(1728,140202699489439),(1729,91819019935876),(1733,1867861),(1735,1013431976714281105),(1743,140202833862860),(1749,2064469),(1753,123709689569484),(1756,10330568530181138620436),(1764,127007486189734),(1778,15638257736),(1785,1265559328208117785),(1786,154485075001366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745295 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec4ba83370ee1 0x1fe43dc873719e2 0x213411e811b1006 0x281450b859d0c22) (w 0x3fc1d983bb076a 0x30140ab83fd0bca 0x228c1f5812d0b9a 0x2234094885f047e)) (q (w 0xdc44b88e510e2 0x2294015842f05ca 0xa2c3ce40ff802a 0x1d14103803d05ce) (w 0x8fc09681a50b9a 0x2134519811a8233 0x352c15f88a10232 0x21c4094885f01fe))) (q (q (w 0x223460288e50282 0x179421782e5002a 0xac1fe8377112e 0xdc45183eb114a) (w 0xdc45183eb0cba 0x33cc60a40ff8da6 0x4842e241198bca 0x3a40d280c10253)) (q (w 0x213428d82470116 0x10e408d86290666 0xb9467887b10ff2 0x223445285e5085e) (w 0x22c09481a481d3 0x1fe408d884d048e 0xfc41c382ab19e2 0x59c37288a101d2)))) (q (q (q (w 0x17441b388711126 0x10bc1728235077a 0x223445285e50056 0x220c1c98037112e) (w 0x442074c01501fe 0xe4c0b3823f0fba 0x94c0844111825a 0x1fe42e6811b109a)) (q (w 0x234c62a88a30766 0x4b408888710c66 0x10bc17283671126 0x223445285e50056) (w 0x220c1c98037112e 0x3a442f801501fe 0x1bc292818081d3 0x225c318888c8213))) (q (q (w 0x132a088c8a5006e 0xa142128747170e 0x54e11a87b10ff2 0x55e08d89171085) (w 0x10943a38b871035 0x54c47082350bca 0xc5c23d899c8303 0x2384142881d0bca)) (q (w 0x60440187b91176 0x223407481530222 0xac11a842f05ca 0x44601b8897114a) (w 0x103a0a9c07f13b5 0x301c30940e381c6 0x4b44c283ed06ae 0x108c3484181802a))))) (q (q (q (q (w 0x6462e68744830f 0x10bc30c80e30301 0x6ec49340e38056 0x2c6b082ed0182) (w 0x64407180a1014a 0x4b43ee8153030e 0x21140b383671126 0x234c0ab8871109a)) (q (w 0x179421782e5002a 0x223407f8883114a 0x3a430c8037112e 0x55e088885f0056) (w 0x4220c0c0ff0c4d 0x108c0324187847a 0x6ec0c881530946 0x59c11f8a0503de))) (q (q (w 0x1961f5812d0b9a 0x13643c689871531 0x19343fc8a4716fa 0x21c4114840118aa) (w 0x22840c3884d00ca 0xefc45183670302 0x44442f81570766 0x186400a888d01d2)) (q (w 0x1794015842f05ca 0x220c01b8897114a 0x165a032c10101fe 0x2eec17684d3075a) (w 0x2d0c37a8c4b1ac6 0x2d5440140e99a8a 0x16644c88c6b1776 0x7408140ff81d2)))) (q (q (q (w 0x40e00f8ae88203 0x26444d683f11775 0x2d0c6c080e90b32 0xd5c08141119096) (w 0x91c0fd85350192 0x3fc074884d1322 0x176c42588931686 0x8d40e68065002a)) (q (w 0x22340808367077a 0x4440158037112e 0x40403283671126 0xef411a8037112e) (w 0x16ac48a40e98056 0x6741d240ff846a 0x40403280e910e2 0x3a601b88970056))) (q (q (w 0xecc0668b1910e1 0xfac2e68b430dea 0x22c30840cd912e 0x217c066884a8117) (w 0x19444b810101d2 0x3360158883006e 0x54045810f0a65 0x3a442f889700ca)) (q (w 0x21c411e884d006e 0x22e01580cd0452 0x4742518b15081d 0x4b431c868b1382) (w 0x1fc05080e28207 0x8f44268215002a 0xac1148871061e 0x1fe03280e910be)))))) (q (q (q (q (q (w 0x360405385cb03d9 0x57c00581030372 0x54096816500fe 0x854074885f00ca) (w 0x8a4438823d109a 0x10bc04582bf019a 0xdc44b85330056 0xac37080648057)) (q (w 0xe84015c4890cba 0x367a03fc88700cb 0x22e31b863d09ca 0x258443f84b11b65) (w 0x212a053c24b0b02 0x54015889d04fa 0x67400e884a819b 0xdc44b80cd10e2))) (q (q (w 0x18d2066c88300fe 0xa46bc89851b66 0x170412b858108de 0x1672014c12d0f7a) (w 0xa40af895513fa 0x54015889d0b02 0x1ebc04588a48053 0x21c43fb87371076)) (q (w 0x1ef451a88a30052 0x33442f82570b82 0x5401b88970b02 0x1fc441802b113a) (w 0x5dc05440298912 0x16041c9824b1ade 0x1054235847480ff 0xe1c16f8c250d3e)))) (q (q (q (w 0x39c0d581290556 0xe4c054825700fe 0x8cc3f7408b8b02 0x5043ed818b001a) (w 0x10e4199833b0116 0x17c44508cf10f62 0x1b8445287410802 0x21c401b8897003a)) (q (w 0x984426821500fe 0x2a412b885f077a 0x227401485810726 0x1c1444380150056) (w 0x212a03fc84b111a 0x1fc2ce8121104a 0x54015889d0b02 0x1fe01b88970a66))) (q (q (w 0x13ac1c3842b051d 0x224c01081290556 0x23b401b889706ce 0xe4c01281ab0b62) (w 0x2442c28a3f0052 0x4d4015889d002a 0x22e01486e100fe 0x22c3ed84690a65)) (q (w 0x16140488135147e 0xdc44b802900fe 0xa6015889d002a 0x213203fc47d01dd) (w 0x92c130887102b2 0x227400a8037112e 0x212a045c0290056 0x221c04580a9946a))))) (q (q (q (q (w 0x227400a885f00ca 0x227444180f50056 0x225c29980150056 0x199c03f4065806e) (w 0x228c37c87b080ff 0x10043e8833d0866 0x221c438884d077a 0x854131824b04c2)) (q (w 0xa400a8037112e 0x224a014c02b113a 0x54045c3670152 0xdc44b802b113a) (w 0xa642f88a50052 0x225a054c21b07dd 0x16fc1f5408b8116 0x1943708028819b))) (q (q (w 0xdc12b808a8053 0x54015889d0052 0x228c0038886802b 0xae0448b488053) (w 0xde2d3851f1319 0x22d200dc01b0f69 0x1b12032c14b0be2 0xd5c34680a51236)) (q (w 0x8bc2aa408985ce 0x38e54b875a8117 0x1b60368239031d 0x13da073c22109a5) (w 0x329c2df8bbf021a 0x15cc2df86ae81d3 0x113c427840a81df 0x40e68a82230bd6)))) (q (q (q (w 0x1e1a088cd7b09a5 0x10943a38a6b156e 0x1bb2090c235023b 0x147c2d384ad09c2) (w 0x3ec2cc8ade8253 0x233a096c1890c4a 0x181402b41578c16 0x5d40b8800a80af)) (q (w 0x26442348b0f0c16 0x15d456f855b0b6e 0x187c176415997d2 0x32429a8a0b1ac2) (w 0x285c09e84d282cf 0x3584091800a82e3 0x6f44c280a50142 0xbec2b440a18fba))) (q (q (w 0x284207860f0caa 0x21fc29e84d28143 0x38420741238f12 0x296052835703e6) (w 0x160413085490245 0x191c20a89d081c3 0xa844d34177802a 0x191c48683708303)) (q (w 0x2f5a0c8c0150266 0x14d4363833311a2 0x9341378643109a 0xecc1e083b706e6) (w 0x2234333829912f2 0x56a0c9c015046a 0xccc1bd8b3d00c2 0xdcc39386430d8e))))))) (q (q (q (q (q (q (w 0x199c14c83b3134a 0xc1c4bc801507fa 0x2c076896705da 0x21c439d81750942) (w 0xa642b082350326 0x1a1444388a1111a 0x58c44182e50a26 0x1a2436f885f114a)) (q (w 0x132404a813302fe 0x6442cc8bed0bee 0x6b45d789910dc6 0x2e3c44e80150aee) (w 0x18645186e7002a 0x3b600a83e71051 0x200c40987b9087d 0x189427c83c1076e))) (q (q (w 0x16644c889ad0b36 0xecc56c415b846a 0x8d41fe85e5003a 0x3b442f815b0dee) (w 0x741fe86890bca 0x5dc264888d1a96 0x1ddc02c82c682b7 0x21c41238cf1034a)) (q (w 0x1f6c1c681190802 0x61c4268667178a 0x542f286e51142 0x125442f83b30233) (w 0x22340ad8883129a 0x5dc00e84c90266 0xea4438415b802a 0x26642cc89911aee)))) (q (q (q (w 0x1b8452e88fd1106 0x540ad801d114a 0x31c444e415b912e 0x221c00a813302b6) (w 0x5404a88a300c2 0xa9c03a85a080c3 0x297a0adc015068e 0x545c54175802a)) (q (w 0x67600a84b28327 0x228a0cfc06110ad 0x43444e41a382ee 0x14e437e8978821b) (w 0x2cf419a837504de 0xa6430e814d0cce 0x5403883fd0476 0x3ec2ea8538834b))) (q (q (w 0x69600a823b034a 0x19ec2b1897b0285 0x253c42f81a50766 0xa641fe83a30c3a) (w 0x1c4030863f06ee 0x22940cf88870476 0x228433386df05ca 0x8444688a30dc6)) (q (w 0x43455480150346 0x64c451410d9146 0x347c56c410d821a 0x10fc0c787490dfa) (w 0x200c3dc87590c2a 0x2b041ce862d14e6 0x67e11d80710bca 0x1b84441803b1865))))) (q (q (q (q (w 0x3b442f819f114a 0x74010888d0d12 0x43444b806110ae 0xd3c0d188871146) (w 0x18645181931146 0x3b600a83d314b9 0xa54170826506bd 0xd6429f854f05b2)) (q (w 0x8432386e3082a 0x43600a83950322 0x21320d2c19110ad 0x69c07c823d02a6) (w 0xecc0f581e70c36 0x15dc5d7813306e6 0x8d430d41a7802a 0x78c48741b9878a))) (q (q (w 0x69c32186450d86 0x1a640dc885f081e 0x228414c86670cb6 0x4cc44681630dc6) (w 0x2ebc1fe870f0992 0x1842bb81ad140e 0x221c0d28897002a 0x21340c08870834f)) (q (w 0x186c10a82310436 0x217c0e284f5078a 0x22842d183610ae2 0x1b8c44e809f02c6) (w 0xddc2bb85f7035a 0x5403084c90df6 0x221c0d381a5112e 0x69e2f084ec8303)))) (q (q (q (w 0x269c08b81bd145a 0x295a08bc247125e 0xccc251865f0b7a 0x5c428b86d50936) (w 0x6b600a866f1516 0x28b42298b5b0cbd 0x272c32586a7056a 0x30408b81ad06ca)) (q (w 0x1a2c12384c9111a 0x19bc0998a0f02a6 0xa2409b41ad802a 0x3944ba4137802a) (w 0xddc0b885170936 0x197c28d8b528377 0xad451682c108a6 0x272c21a864b0d4e))) (q (q (w 0x6b40dd83b306ca 0x1bec38783770cde 0x132444683fd00c2 0x4dc005868b048e) (w 0x540998a0f02a6 0x352c57088a110be 0x1cdc3bf87c70ffe 0x21c442681410f72)) (q (w 0x20ec41b8839111a 0xff45f38a81102a 0x1c3c26488e50bca 0x18ea09bc88700c2) (w 0x2a4438824b1af2 0x18407a885f078a 0x237c1b084d30a62 0x4dc44e85810266)))))) (q (q (q (q (q (w 0x17046394137802a 0x221a0d6c58104ae 0x215c0d28181026e 0x180c2fc80e6826f) (w 0x541ec817081cf 0x540cb813682e3 0x1cc0d385b8826f 0x4940af8a0f0016)) (q (w 0x43c11f81331766 0x1b7c44b4073802a 0x2e1c109843a821f 0x1ec43fc8cb707ea) (w 0x6642f382291726 0xfec0aa889d0e2a 0xa643338ab8824b 0x22841e2806f067a))) (q (q (w 0x1b7442f884d042a 0x367c0d68c7f0f12 0x16041b082bd09a6 0x4cc03083fb024a) (w 0x25444384c9111a 0x1fa092c015114a 0x1fe292806f067a 0x60614c89251829)) (q (w 0x69623e86670925 0x1f1430a81290e99 0xfcc0d287b11056 0x2abc2f1818107f2) (w 0x217c1e2823501fe 0x11f403f884d00e6 0x221c38a88a50cce 0x153a039c015012a)))) (q (q (q (w 0x1cc619407f802a 0x2294446806100e7 0x132444e812510e2 0x43c0928871014e) (w 0x215c09b8191114a 0x11c4040820a81ff 0x224176815b0016 0x4e454382930482)) (q (w 0x20600a84150c8e 0x22626581070e51 0x28a092c12706e1 0x2ca2051c015072a) (w 0x2c144e287cd0dd6 0x14940368aff0032 0x21c4040884d04ee 0x1c3c37d854d0292))) (q (q (w 0x21ec42f83fd00c2 0x1b8c450888d0476 0x4a600a80ff0042 0x1ffc41d810310e1) (w 0x1e9c39b83c30102 0xee44658bcb04ee 0x844468129031a 0x1c3c37d86e31142)) (q (w 0xff407f823b00c2 0x213c67a410390be 0xc44094ca99086e 0x256447087b71006) (w 0x1d543ab87591182 0x19dc1fe81030e9e 0x223437188a10476 0x8407f80610e1e))))) (q (q (q (q (w 0xcdc39680be8207 0x268c57e89eb0026 0x1e82009c7b90e86 0x1f3441d84af0ca6) (w 0x1b457f80190026 0x20442682770a4a 0x15340a4814d10e2 0x228411d86770df6)) (q (w 0x184387888d0dc6 0x40c42f802101fe 0x20435d4013802a 0x3fc44682770956) (w 0x1c3c37d86e30042 0x4c0c6406d80c2 0x40c03680ff0476 0xd54094401390be))) (q (q (w 0x1d6447087b71006 0x1c3c33b874f0eae 0x19ec083830880db 0x1b400985ab078a) (w 0x3fc446823b07fa 0x1c3c37188a10042 0x24a009c89d00c2 0xc9c5718acb164a)) (q (w 0x1a8c175841908ca 0xa5416c854f05c2 0x221c1ca80a306b2 0x5fc1bb80610026) (w 0x161c01080ff113a 0x543718647082a 0x9dc1ad85a08027 0x262a040c01500b2)))) (q (q (q (w 0x13437640138026 0x1840a486490d06 0x1ecc41684850c32 0x27ec21b8ad90d36) (w 0x191c20a83fd0e22 0xf1407f817f02c2 0x1841bb810d110e 0x228400985a310be)) (q (w 0x262c00a88970dc6 0x1a40014013912e 0x1c840d980511582 0x13600a823b0bce) (w 0x13443881b10169 0x153442f81391156 0x8ec0bf85610b16 0x5444e888d02a2))) (q (q (w 0xdc588874c809b 0xa4414e8081031a 0x21e45c983b91aea 0x11f40a8823b0e2a) (w 0xbcc3764069911a 0x1fec3dc882d0616 0x3f455a8a8f1006 0x6340078b9f0956)) (q (w 0x54438a823b0772 0x1a1a040c3c50b56 0x20b440186ed109e 0x2043a887591622) (w 0x1342d583c500d2 0x18fc36e88a108fa 0x21e45c98a69114a 0x54411d80610e2a)))))))) (q (q (q (q (q (q (q (w 0x8444680ff0026 0x54092404d913a 0xb846c182d880d3 0x1a420a83590a9e) (w 0x221c00a8647072a 0x6c2026c04d0103 0x10dc0c683b3142e 0x1d9c12287b10e9e)) (q (w 0x54447283fd10e2 0x19aa049c0150272 0x21c442683fb118a 0x22946cf80571b1e) (w 0x54444685c10126 0x70c5bd82ec80af 0x35144e784d312a6 0x22944388d9f1762))) (q (q (w 0x541f883fd07f6 0x15c5918bca8127 0x285c0da405782a2 0x28e00a81391592) (w 0xf8c1bf87ed0131 0x85402581610146 0x19ac426817f00ae 0x54444687670e9e)) (q (w 0x23341b9404b802a 0x2eb44a983ad042a 0x367c2af82ed139e 0x1b2c45286ab0d52) (w 0x1524025871106a2 0x1d3c335884d06b6 0x54444680610ece 0x24c07f80210026)))) (q (q (q (w 0x13420a86470b0e 0x170469e404b802a 0x15c11b8161109a 0x205447285db10e2) (w 0x228436e88a50e22 0x10542c380930096 0x544323817f00c2 0x13407f80210026)) (q (w 0x50a009c081002a 0x1b430e818f18c6 0x8ec03882990cce 0x18fc3e0801507fa) (w 0x168c44e888d00c2 0x5407f80130042 0xd4c0ab404b9316 0xd7409e817103ca))) (q (q (w 0x1ac425a884d0a36 0x3400c87cb0016 0x15340a18aff0efa 0xa642d1889d00e2) (w 0x4e450b8a870cce 0x50442f83d90486 0x271a00cc015029a 0xbbc2018c390bbe)) (q (w 0x9c4164884f06fa 0x2304470877b1006 0x63c3a787550eb2 0xa6403886770a72) (w 0x1042026c70f0cce 0x32429a81571416 0x13411c884d02e2 0x90c09c81410032))))) (q (q (q (q (w 0x227414c83c910e2 0x6600a885f0b46 0x32a026c2991be9 0x14d45058b5d15c6) (w 0x4f40b88acb0192 0x1344d0884d06ba 0xf2443882430032 0xf642d1889d0272)) (q (w 0x262c00a829910be 0x18fc02588870f82 0x217c446801300c2 0x262a00cc02101fe) (w 0x2a9c4f7404b8372 0x2a5c3be87ff109e 0x1c40c785650286 0x1c3c3338299045e))) (q (q (w 0x1e4c1a0404d802a 0x18ac08e82ef0a4a 0x200c13883790592 0x1d543ac88e10ef6) (w 0xa6411780710e9e 0x1340c640578cce 0x8bc038870f00ae 0x18fc025898b0b56)) (q (w 0x223407f801900c2 0x225c3e080130042 0x13614c86948097 0x1c6405b84810085) (w 0x3f4083827f0eda 0x1e9c3bd8757030a 0x8540a4871b0f4a 0xfc29f8871109a)))) (q (q (q (w 0x199c14c807104a2 0x22340268887002a 0x3fc030863f1316 0x227400c80210026) (w 0x225c3e088970096 0x12424d865e8033 0x14d429b403f812e 0x21c41e8884d06ba)) (q (w 0x1c3c47285e5110e 0xfc442815114d2 0x18433786a500fe 0x2234009803b1142) (w 0x162c05588ab09a6 0x5fc00c85610c32 0x5409c802101fe 0x1d3c34c8b1e807f))) (q (q (w 0xff40a8818d022a 0x2c4c322860c8087 0x19bc09c83710aba 0x1f844268549002a) (w 0x10bc1fe87110746 0x5440bf837700c2 0x227436e88a50b82 0x6401d88a1007e)) (q (w 0x84446801301fe 0x1b2c2ca8ace8093 0x2bc1ae85491b1e 0xf6412e8b4703e6) (w 0x19bc03f8049110e 0x6401d88a11516 0x84446801301fe 0xfc44e82bd0b82)))))) (q (q (q (q (q (w 0x10a01fc0150272 0x11ca021c22d0e22 0x12611785ab0e1e 0x2c1768aeb05b9) (w 0x134c2cb81c10386 0x39c337807f139e 0x12e00a8a8b0822 0xe04005849b01c9)) (q (w 0x111457583b1037e 0x12c29886a50d96 0x227415d807f02a2 0x239443884110092) (w 0x19bc02188871516 0xec450803f10be 0x8444680710032 0x230403080ff0026))) (q (q (w 0x2792026c0150e9e 0x15e426854900c6 0x22740a8804d0842 0x239443884110092) (w 0x19bc02188871516 0xec450803f10be 0x8444680710032 0x5403080ff0026)) (q (w 0x9e013887e809b 0x10c47288fb009a 0x19bc024889d00e2 0xec450803f10be) (w 0x64010888d0026 0x85a026c06101fe 0x392031c4091be6 0x1bfc45a8ce908f2)))) (q (q (q (w 0x12a036c151022a 0x1b43a7404b8d4a 0x544038822b0842 0x12c02b803b1142) (w 0x10440268049113a 0x221c545806310e2 0xfc42f866f0086 0x1c400c803b1142)) (q (w 0x3fc0098021111a 0x23ec013801500c2 0x10c024889d00c6 0xfc42f807100c2) (w 0x6401d88a10cde 0x84446801301fe 0x6401d88a1110a 0x84446801301fe))) (q (q (w 0x5e417b8b008027 0x54155838b05b2 0x283c3454019882a 0x4640c3885f109a) (w 0x2284010888d0bca 0xa6c5e287db0dca 0xfbc4388711071a 0x12541d98061114a)) (q (w 0x4cc37086e7112e 0x220c04a88870046 0x35ba013c0150026 0x21c4013889d0b02) (w 0xecc1c6806107de 0x221c01188a5092a 0x1b843738897012a 0x215c00988830266))))) (q (q (q (q (w 0x640054027802a 0xe2c26280690176 0x5400988830c8e 0xfe0098b2e8033) (w 0x35840b3834d0185 0x4e40278a0f0142 0x1a6442f81410482 0x317c0cf88b50d82)) (q (w 0x158433386fb0bca 0x18438a86190046 0x228423e872110e2 0xfc00988830dca) (w 0x84446801900e2 0xe92021c015004e 0x10e02188a50026 0x9142e085f30421))) (q (q (w 0x35846bc80d3002a 0x228409c804f057a 0x223400c80710dca 0x8c0138021007e) (w 0x10c44e80131106 0x70c2694049802a 0xcf400d87908097 0x238c025401b8cce)) (q (w 0x12e6bc824f041a 0x20b42d684db0dd9 0x1d442f785ed0a52 0x1360c688b50342) (w 0x12e6b0804b05d9 0x3ac4e78bb7012d 0x7c18080c10192 0x12c143835706e6)))) (q (q (q (w 0x220c01082bd0542 0x1524013817f0026 0x1afa00fc015049e 0x1e345ac84c308b2) (w 0x22ec4ac87c90e4a 0x1d3c3aa83f71636 0x63c26f8d0f032a 0x5140a7801f01f6)) (q (w 0x6c426804d0282 0x21c4024885f078a 0x153431f871103c2 0x64333807100c2) (w 0x223401f847d004e 0x8c37288a10042 0x10c44e80131106 0x4c4418d71002a))) (q (q (w 0x18b404488b08037 0x19dc557803700ba 0x8bc2d5870f0bca 0x7e23e866700e2) (w 0x299c438821500c9 0x227400a83890576 0x640388061003e 0x223401f847d004e)) (q (w 0x217c37288a10042 0x220c00d88871522 0x220c6b880150026 0x170443e40138026) (w 0x1ce43fc4019802a 0x243442b401b873e 0x1014136401f802a 0x134c59885411482))))))) (q (q (q (q (q (q (w 0x15417081790596 0x7a437180910ce6 0x5427984150c8e 0x13cc2e98bd50afa) (w 0x10bc20a86470026 0x5dc42b80150c32 0x1642010c897003e 0x48420d40278026)) (q (w 0x27641614037846a 0x58c34e803f909a 0x10e00a850d0512 0x24f4587821901f1) (w 0x2342a3816b098e 0xfc33c857d0d12 0xa241b4836502c6 0x1b8c45082990a1a))) (q (q (w 0xdca01fc015114a 0x12600a812b07ce 0x12e3dc87ff006d 0x1e1c3fd84550e5d) (w 0x2aac2d2841b006e 0x2764026c3fd046a 0x541b9404f81f6 0x1934027852f00ab)) (q (w 0xff4024885f046a 0x223414c80131126 0x1bdc2cc83ca8093 0x17611e84e680af) (w 0x3042e78acb022d 0x2a1c00586f702a6 0xd94344805710e2 0x2134024828902c6)))) (q (q (q (w 0x228414c866700ba 0x22941fe888d0dc6 0x5421782e51106 0x115428f84e280af) (w 0x1e1c18f87fb03aa 0xdc21f804d076e 0x16942b1841b0c2a 0xde1fe82351556)) (q (w 0x1ffc162812105f9 0x1ed43db88c11336 0x8d432680370f62 0x124137805710be) (w 0x223445082990cce 0x22941fe803f0dc6 0x9c37488931106 0x84009863f05ca))) (q (q (w 0x2ce4635403f885e 0xfa026c06f067a 0x4c1d5403f8dbe 0x2294095804280af) (w 0x1b7c37188a10532 0x1a8449e4043802a 0x2342a383b3098e 0x18640fa826d12f2)) (q (w 0x5410a857d085e 0x91c2c6884c80bb 0xa64021805d10e2 0xa241fe88a10b86) (w 0x1b7c28688a50dc6 0x5433c80571146 0x17600a85b28087 0x1ed4123899b18f5))))) (q (q (q (q (w 0x13c438884d02c6 0x1341378289006e 0x199c024864d0796 0x1ba4446863f0532) (w 0x169436f88a507fa 0x217c11a80131126 0x9c3e0801500ba 0xfc44180d10086)) (q (w 0x8642b88970042 0x8442b8095110d 0x4c2994021802a 0x545cd40218042) (w 0x21c201bc0571146 0x8e4111884d15e2 0x1b4428688a2807f 0x5400988930c8e))) (q (q (w 0x6dc03380e28087 0x279c23383a701e6 0x137426b81db1526 0x189431585e90a4e) (w 0x8bc55585a50a1e 0x3432024c3fd1186 0x1cdc3ac841b155a 0x12440180110f72)) (q (w 0xff411784a70086 0x4600988930b4a 0x2b943c28a971195 0x20e41e083b71346) (w 0x155433d87b70f4e 0x224c008888d08ba 0x43a008c22f0026 0x10e009889306ce)))) (q (q (q (w 0x460088049914a 0x10bc008804305c9 0x221c0c980268023 0x5cc42f88830022) (w 0x224c010817f006e 0x20c00540118026 0x4c449402180ee 0xde00a8370804f)) (q (w 0xe22021c01506dd 0x541ba404d802a 0x17600a8138809f 0x49a030c015023d) (w 0x5409d4063802a 0x19e00a83d280cb 0xf9a034c0151499 0x5447c406d802a))) (q (q (w 0x20600a893480ff 0x27e2041c0151489 0x545034089802a 0x24e00a82f8811b) (w 0x285204bc01513a5 0x544cc4099802a 0x28e00a85028143 0x2b12055c0151541)) (q (w 0x5456e40af802a 0x2de00a87a2816b 0x241205dc01511d5 0x5400140bf802a) (w 0x30600a8afe8007 0x2c72061c015052d 0x5454640c9802a 0x34600a8b088197)))))) (q (q (q (q (q (w 0x1f5a069c0151719 0x545d340e3802a 0x39e00a8b0a81cb 0x742075c015175d) (w 0x5442940f3802a 0x3f600a894a81f3 0x253207fc015032d 0x544234103802a)) (q (w 0x45600a8bc6821b 0x1dba08bc01509dd 0x544834119802a 0x47e00a88d6823b) (w 0x24e2092c01509f5 0x543424127802a 0x4ae00a87328253 0x28ea09bc015145d))) (q (q (w 0x541ed4139802a 0x4f600a8ac88277 0x101a0a1c0150a21 0x545484145802a) (w 0x54e00a894e829f 0xe320abc01506c1 0x54099415b802a 0x58e00a83d88267)) (q (w 0xe20b3c0150575 0x5404a4039802a 0x5ae00a890c812b 0xa0a0b8c0150729) (w 0x540114177802a 0x5e600a8b628047 0xa020c0c0150715 0x5424a4185802a)))) (q (q (q (w 0x4be00a812e830f 0xdb20c8c0150a0d 0x542954193802a 0x2b600a80ac832b) (w 0xbb200ac0150bed 0x3b419180610252 0x227469380c70a0a 0x9842a483dc8253)) (q (w 0x1bc3cf41978af6 0x199c0cb884d067a 0xff4094889d111a 0x9c1b388970532) (w 0x221c0d188a30022 0x1b440248857012a 0x1840d4406f804e 0x2b6c064815f0016))) (q (q (w 0x46008889c80c3 0x9c1b387c1112d 0x14c401c402780de 0x105447e8a5d0fca) (w 0x1be02b80111146 0x349c049832305d9 0x1d3a049c0ed018e 0x58404983990bae)) (q (w 0x224c45180f302e6 0x1f041fe817f0026 0x4403780570092 0xfac44a4027804e) (w 0x9e01380570026 0x9c44380531b55 0x4600880131126 0x9e44b803b1119))))) (q (q (q (q (w 0x225c37380111105 0x1f52008c0130a66 0x9b415c831d05ce 0x4e268807b1116) (w 0xba41d6828d0279 0x4407580d30392 0x126428a80128077 0x14b401d800b02da)) (q (w 0x4e00a813301ce 0x220a00ac5350071 0x15201dc51b1166 0x304c2cc803b0072) (w 0xbc43880110ca2 0x16dc4c88013090e 0x4cc075808d02d6 0x194430386fb05ca))) (q (q (w 0x14d4267403b8022 0x19c377826d0d5a 0x1c1c09781af0142 0x264409981e9090e) (w 0x9b2024c01101d6 0x1c1c01c81af0a6a 0x4c2438c130086 0x3ac2db89910092)) (q (w 0xb52009c0110266 0x12644383490022 0x16642e680579146 0x15dc01d406781d6) (w 0xb94067886e8077 0x181c07585990df6 0x15c01d88870dc6 0x215c075859900ce)))) (q (q (q (w 0x3ac2cc80488077 0x1b8c00940499146 0x215c2bb804917d6 0x224c44e88970076) (w 0xee0088b268027 0x144446805f0005 0x3c0c4812d03ae 0x1d3c5fc850f169a)) (q (w 0x17ac1f48b2d0f62 0x220c43883fd0292 0x221c44b88930476 0x227400986fb05ca) (w 0x39c2ba8ad48027 0x9407184868093 0x4cc046857702d2 0x42c24340258022))) (q (q (w 0x1ec4161884d01b2 0x5ac37188a10bae 0x32f40998169004a 0x220c449885707fa) (w 0x11a401840258022 0x91c0af80b102ee 0x1840d58195047e 0x160c04881350bfa)) (q (w 0x9444b40318266 0x2b2c0244025910e 0x122c0ac8be900c6 0x302024c011113e) (w 0x13540c78475001a 0x1f34280814d0eb2 0x177c2f489c5105e 0x213432c8525160a))))))))) (q (q (q (q (q (q (q (w 0x2d40d884530482 0x7342e6899f026e 0x3600888a3111a 0x1d240c68001152d) (w 0x2b944d281830f0a 0xbc439b8759155a 0xff421b83b71346 0x48457289a48003)) (q (w 0x10dc4d180011006 0x2bba000c3fd0476 0x74c4d286251132 0x22c0908425020e) (w 0x20ec41c87370ffe 0x2234006885f0002 0xecc4d1803b0092 0x61fe823b086e))) (q (q (w 0x227c02bc6630f81 0x40088049111a 0x228c036800c8003 0x41c35e89b2801b) (w 0x17e3ff808b084a 0x17c42f80570019 0x1edc4608753155a 0xec00087b10f6a)) (q (w 0x227c1fe8049111a 0x30c37d82e51106 0x4400980250476 0x2d2000c8971126) (w 0x4443400d8b9a 0x44036800c8003 0x6000889c801b 0x4e09380cb0015)))) (q (q (q (w 0x960328177006d 0x4a000c6e70001 0xde15282ab0142 0x6040c98d61070e) (w 0x600088968093 0x34ca02fc16b01a9 0x16e06e80db00b6 0x18a421d80d70319)) (q (w 0x2cb41f487b10e9e 0x26a030c23b07fa 0x2031c6291212 0x5f2000c0111b16) (w 0xd640c8406582e2 0x614208406780d2 0x13a037c19d00ce 0x49c095800b02ee))) (q (q (w 0x10440c2829480f7 0x174021408b8832 0x192046c17102c6 0x22a032c07d055e) (w 0x5c41ac8067026a 0x24e00888728117 0x24c00880fd04a9 0x45c2cc859a8137)) (q (w 0xb7c36583250d32 0x5c409a808f0a8e 0x23e03383f106b2 0x17242db85350fa9) (w 0x9ec03a80bf1322 0x5c403486e700f6 0x2cac037806706b2 0x1bec037813b04d2))))) (q (q (q (q (w 0x440b88095113e 0x26c0008093112e 0x25444e88570186 0x227a000c0110002) (w 0x124400540758022 0x1fe2c1807e8137 0xa7c265876b1549 0x14943f78b890626)) (q (w 0x11f433180f70c9a 0x1f3c03f888d0316 0x15842cc859f0b52 0x217c11a84290bca) (w 0x21c40aa888707fa 0x21c40aa8af50002 0x217c11a80750852 0x4443801f02a6))) (q (q (w 0x28b4050807a8163 0x213401e824702ca 0x1fe4314811b0a36 0x2c4018888d19e2) (w 0x54c42f8887046a 0x7c21485e50266 0x224c42b80110002 0x1b3c00088a306ce)) (q (w 0x195c443403180ea 0x472018c0010062 0x127a058c5b50142 0xcec32f881309f2) (w 0x246418382a90d4e 0xecc05080631216 0x213403d888d0a4a 0x2c401e80790122)))) (q (q (q (w 0x228411a83fd089a 0x15840a9885f110e 0x7c01884290bca 0x224c42b80110002) (w 0x1b3c00083671146 0x13f43ca401f80ea 0x18a419f8cb70ace 0xbc418683e911ba)) (q (w 0xff411d820f00c2 0x17944438b370e46 0x400f81510852 0x10044bb88f0803f) (w 0x1b94438805f1142 0x61c3ed83b30092 0x220c0818023015a 0x221c42b88930102))) (q (q (w 0x10a42f288a306ce 0xc601d801f0002 0x45c1a3832d0d95 0xd6c022403d826a) (w 0x198c00587ab0d82 0x223405b855708fa 0x5fc1c3803d0b16 0xfac0128153113e)) (q (w 0x440c081930ac2 0xde0c080368017 0x2bd428d85990015 0x21c4135814b0f9e) (w 0x5fc21485e50092 0x6040a988870476 0x42b083eb006e 0x47c25d855c8017)))))) (q (q (q (q (q (w 0xb7c03e802b0256 0xae09a8117068e 0x1dcc4048033187d 0x198c09087eb02f6) (w 0x22340c580b708fa 0x18942cc802b0b16 0x50436d816f0ff2 0x5fc21485e50016)) (q (w 0x94443823b113e 0xdc0c0815310be 0x220c000856107d6 0x228c4418c930022) (w 0x445938031003e 0x154173828c8017 0x14b42318039056e 0x2ec4c88dc9091e))) (q (q (w 0x379400fc0110ab2 0x129c2c18be51142 0x8fc006403186ee 0x20ec0258838801b) (w 0x2234006885f1242 0x179447288710062 0x41b380810852 0x2f340a08b72801b)) (q (w 0x544c84031810e 0x424609884d024a 0x4444681870ca2 0xa3401780311926) (w 0x56c0118139012e 0x215c040800d1106 0x2c2f288a3110e 0x4400083670852)))) (q (q (q (w 0x1d3c5a7885e801b 0x8ec1a583fd0f62 0x221c4518b2d02a6 0x10a41bb81510746) (w 0xfdc692401582fe 0x16bc18389ad15ae 0x8ec2f283b30142 0x17941ce8b6b005f)) (q (w 0x142c14640318852 0x2b5a018c0110062 0x179419c83c10b5e 0xedc67b40338476) (w 0x166401bc9ad0b36 0x17941ce823b0062 0x1e12018c4290066 0xc401cc3ff07ee))) (q (q (w 0xe7401780550066 0x10a42f280fd10be 0x1e1419a871e805f 0x16bc2cf83b7147a) (w 0xdc11d85e50b52 0xe4019823b0bca 0x17442f839d0066 0x324c21485e5005e)) (q (w 0x221c45188830002 0x2c000800d002a 0xec00083671126 0x4ec04782688017) (w 0x25400085e50116 0x9a4032838f02e2 0x4ec037807b09e2 0x2341ac88a300d2))))) (q (q (q (q (w 0x25442b842902e2 0x41c274400d8002 0x54431685dd13c2 0xf3401687f9045e) (w 0x217c45086650532 0x179445180fd113e 0x25442b81510852 0x1ea442640158022)) (q (w 0x2e4451806910e2 0x5433a89690e9e 0x10a42f2815111ca 0x10200ac09510ae) (w 0x9a44c884770aa6 0x2fc05180af0026 0x228c034813b0286 0x54441804d029e))) (q (q (w 0x40058095001a 0x52c551400d8022 0x217c037822f10e2 0x5c4451806902a6) (w 0x4e04a88570852 0x21343a782cd13c9 0x21c411783d113fe 0x1a407e885f111a)) (q (w 0x23940a885e51146 0x56214809510ae 0x1664438814b15e9 0x2fc0a180af042a) (w 0x13445180691456 0x3400980151106 0x10a4005809510ae 0x14cc0088b270002)))) (q (q (q (w 0x2ea2000c89d0002 0x15e42a1813502ba 0x462005c01101de 0x2c2a085fb0fca) (w 0x2140af400b828e 0x35f2006c1a9035e 0x2843f286ef0a62 0x40898b2a8027)) (q (w 0x1d436780751146 0x2841a68012802b 0x225c00a88568027 0x171c07c8110802b) (w 0xbe0958c82805b 0x13da005c1350015 0x2c5df8ca70b7e 0xc64518b2b0022))) (q (q (w 0x1b44a4809f1751 0x4fc2b840338b8e 0x27c58780430196 0x15e41cd800908d6) (w 0x290a01bc8a30066 0x228436482990d32 0x176c04f86750d1e 0x4c1a68ba9028e)) (q (w 0xcc13380370142 0x15e42a183a307ba 0x4451805306ee 0x4c0748b2a8027) (w 0x228c1fe803103ea 0x822009c00102fe 0x32c10080a10d5a 0x1f94023873b11ce))))))) (q (q (q (q (q (q (w 0x293c2ff8ba912ba 0x15e42a183a310e2 0xde451805306ee 0xe645180e905a5) (w 0xe42ff80ef1655 0x1d40188013006e 0x4451801502fe 0x44518053110e)) (q (w 0x37c13a40139552 0x19940fa82671142 0xdc0a3803307ba 0x1c2bc85430016) (w 0x2232005c8a30cc2 0x40bf800b00ae 0x1d444b80131552 0x2e03a86cf002a))) (q (q (w 0x92c2c081330019 0x4e1e280a8801b 0x1bc45cc807f16a1 0x4cc2c080cd16ca) (w 0x4c45140158022 0x3442f8871002a 0x5ac2b0800101ea 0x2cac42b8095110e)) (q (w 0xb2006c0750016 0xcba009c06d1292 0x1f46bc8267060a 0x31dc5c886cb000a) (w 0x4d4379802f017a 0x3f444683470a86 0x3341f58017022e 0xb60c0888302e2)))) (q (q (q (w 0x2c2b0817f0126 0xaa018c00d0002 0xae08b802f054e 0x312019c16f0091) (w 0x2b043d8874f0e92 0x52c20089690c5a 0x9401988710be2 0xac44680171106)) (q (w 0x3f4183885f02c2 0x741f58887022e 0x44518007019a 0xc401d817f0ac2) (w 0x4a006c00b001a 0x1340b34013848a 0x3340bc83ea804b 0x2c04985610002))) (q (q (w 0x2cc216403190ae 0x31dc5cc8d7904ce 0x15fc379802f017a 0x358c07e888d0a86) (w 0x3341f58017022e 0x4217848b0067 0x220c0bf856100ea 0x122a01bc00b0062)) (q (w 0xdc4438007800e 0x109a01bc0750002 0x99c1a680b30042 0x45c6b1811f000a) (w 0x334379802f0c7a 0xf1441940058a86 0x1642f80051146 0x15fc0ba8d731145))))) (q (q (q (q (w 0xe142bf80050002 0x15840008a1b0e9e 0x221c438814b02fe 0xc0c6be40058a66) (w 0x860088083088e 0x1d400080070009 0x16018800d0016 0x122c3798d790179)) (q (w 0x14005856100ea 0x29b42ae40078002 0x3ec3e386e51142 0xbe50088c30f6a) (w 0xa8463e86e51825 0x4c2a4824f069a 0x9e445640398022 0x1e1468f89bb159a))) (q (q (w 0x25ec30a403d87ee 0x2b0401e404184e6 0x1d4334800b0c5a 0x345c563805a807b) (w 0x32bc2908457013a 0x347c39f803d0bde 0xcf401783f70082 0xc1c42f8039109a)) (q (w 0x33400e81170026 0x8c0fa800b0ac2 0x40028025110e 0x1c403a8669006e) (w 0x340188007111a 0x2c29980750916 0x16066802a8003 0x275a003c0ff110d)))) (q (q (q (w 0x264403f400b8002 0x6bc136835b181a 0x4c409a80910b06 0x227418c885f0bce) (w 0x21c400a815502a6 0x220c0b58081114a 0x2c2b08857003a 0x15344518075085e)) (q (w 0x2d0c6c0400d8002 0x20400088a5022a 0x1534006885702d6 0x2cac03a400d9146) (w 0x1824086400d801a 0x2ac0fd899109a6 0x1ec40e940139686 0xfec48881990366))) (q (q (w 0x22740168004802b 0x3f4438885f002a 0x74452817f0026 0x16000856107d6) (w 0x1d3c028800f0005 0x179c00a81990366 0x32001c23b02a2 0x228c0058883000a)) (q (w 0xc0098870800b 0x5c331845f113a 0x741f58005111a 0x228c005856106ce) (w 0x1d400688a51106 0x35c403a86cf0002 0x44528c330002 0x228c3f188a6800b)))))) (q (q (q (q (q (w 0x35dc34087b10b32 0x3608083fb0332 0x3e43880130915 0x6643a780351699) (w 0x2292001c5e70006 0x34403340158002 0x5400288870126 0x229c0e7847e800b)) (q (w 0x1da43ff87b103f2 0x5542f387a71182 0x8d443883fb13e6 0x221c00e885f0026) (w 0x227407f8299112e 0x5e00288a30dbe 0x22840998675003d 0x5c42b88f3111a))) (q (q (w 0x1400a88a301fa 0x5e449803b1106 0x58c02e82430209 0x543708016803f) (w 0x1b241908518802f 0x3c40448697096e 0x7c45d886a9135e 0x18042a1809501c2)) (q (w 0x140ab814509a6 0x1b8409988250022 0x5c30c8889111a 0x15fc00c4017802a) (w 0x224c00b88568033 0x1400880c2802f 0x404001800e8047 0x5c00a8023113e)))) (q (q (q (w 0x294167400f8022 0x213402c825906ba 0x1740a880b9031a 0x960028163007e) (w 0x943a7819b1865 0x7e002801f10e2 0x228443882990035 0x2fc36e80130b32)) (q (w 0x1444388a30e2e 0x2b34420803b0002 0x5440bf8ab10312 0x221c00f885f045e) (w 0x6e0028017002a 0x4c2cc839f10e1 0x200c24580bf003a 0x221c00f801b0eb2))) (q (q (w 0x5c011817f001e 0x220c0088015113e 0x1b8400a400f913a 0x225a007c00f0037) (w 0x2ec04d401d8012 0x8140ff89ed01ca 0x273c5d886a90406 0x8942bf8605192a)) (q (w 0x273c04c8bb0803f 0x9618d8d9f192a 0x1dc3a78497079d 0x9407d812b1b72) (w 0x7c438826707f6 0x6400e88830066 0x5c0bf82250746 0x3c2bf8009002a))))) (q (q (q (q (w 0x13a00cc005085e 0x110422186c905fe 0x2ec435480210826 0xc6c6cf8c95139e) (w 0x1aa00ec2250a86 0xa6400e80fb1bea 0x1b7413288a1109a 0xa444381510dd2)) (q (w 0x225c112888311f6 0x186400a80170032 0x1b84002800f0012 0x26449888d002a) (w 0x4444f80fd0915 0x217c006800a801f 0x3c44e888310e2 0x220c03988968017))) (q (q (w 0x4c45186df113a 0x228c42a8001000a 0x54004800b0026 0x600a86e10022) (w 0x220c43881010005 0x227400880050186 0x4c04940018002 0x5437080150002)) (q (w 0x9c6194001800e 0x129c00285611106 0x24000889d0046 0x224c00a86e1002a) (w 0xf1459084328003 0xcf40aa83fb10be 0x2134438821504ae 0x321409188831146)))) (q (q (w 0x160407080a7104a 0x215c002813302ae 0x400a8893021e 0x2282000c0070036) (w 0x142538883004e 0x2400a86df0dba 0x446c5801b0002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h120 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2745295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,Z755,Z1563,Z2416⟩,⟨⟨Z179,Z4055,Z179,Z179⟩,Z920,Z1775,(R Z2697 u124 124)⟩,⟨Z463,(R u85 Z1110 85),(R u37 Z1971 37),Z3231⟩,⟨Z566,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2262,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,Z783,Z1595,(R Z2456 u44 44)⟩,⟨⟨Z284,(R (R Z4151 u60 60) u124 124),Z284,Z284⟩,(R Z957 u17 17),(R Z1814 u97 97),(R (R Z2830 u53 53) u56 56)⟩,⟨Z489,(R u85 Z1158 85),Z2024,Z3322⟩,⟨Z609,(R Z1444 u124 124),Z2339,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3891,(R u1 Z103 1),(R u1 Z103 1)⟩,Z805,Z1638,Z2580⟩,⟨Z331,Z1008,Z1866,(R u120 Z2901 120)⟩,⟨Z512,(R Z1206 u56 56),(R u120 Z2053 120),Z3390⟩,⟨Z657,Z1514,Z2368,Z3642⟩⟩,⟨⟨⟨Z151,Z3964,Z151,Z151⟩,Z821,(R Z1737 u33 33),Z2647⟩,⟨Z400,Z1041,(R u37 Z1911 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z541,Z1288,Z2170,Z3452⟩,⟨Z700,Z1542,Z2386,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z771,Z1572,Z2424⟩,⟨⟨Z183,Z4103,Z183,Z183⟩,Z929,(R Z1788 u33 33),(R u120 Z2790 120)⟩,⟨Z471,(R u21 Z1130 21),(R u101 Z1987 101),(R Z3236 u59 59)⟩,⟨(R (R Z588 u28 28) u44 44),Z1421,(R Z2272 u124 124),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z787,Z1601,(R Z2460 u44 44)⟩,⟨Z289,Z969,Z1825,(R u120 Z2840 120)⟩,⟨Z496,(R u85 Z1168 85),(R Z2035 u56 56),Z3327⟩,⟨Z614,(R u21 Z1461 21),Z2344,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,Z809,(R Z1654 u128 128),(R (R Z2589 u113 113) u122 122)⟩,⟨Z335,(R Z1014 u28 28),Z1870,(R (R u120 Z2909 120) u128 128)⟩,⟨Z518,Z1216,(R u120 Z2057 120),Z3424⟩,⟨(R Z668 u69 69),Z1525,Z2372,Z3656⟩⟩,⟨⟨⟨Z156,Z3971,Z156,Z156⟩,Z825,Z1753,Z2663⟩,⟨Z404,(R u85 Z1062 85),(R u101 Z1934 101),Z3158⟩,⟨Z545,Z1328,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3465⟩,⟨Z709,Z1546,Z2390,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,Z775,Z1582,Z2430⟩,⟨⟨Z187,Z4116,Z187,Z187⟩,Z936,Z1798,(R u120 Z2794 120)⟩,⟨Z475,(R u21 Z1141 21),(R u101 Z1997 101),Z3268⟩,⟨Z592,Z1426,(R u101 Z2304 101),Z3546⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,Z791,Z1608,Z2468⟩,⟨(R Z297 u69 69),Z979,(R Z1842 u44 44),Z2851⟩,⟨Z500,Z1180,(R u120 Z2045 120),Z3333⟩,⟨Z619,(R (R Z1496 u89 89) u125 125),Z2356,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3919,(R u65 Z128 65),(R u65 Z128 65)⟩,Z813,(R Z1658 u128 128),Z2594⟩,⟨Z346,Z1029,(R u101 Z1895 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨Z522,(R u120 Z1221 120),Z2154,Z3433⟩,⟨Z683,Z1532,Z2377,Z3663⟩⟩,⟨⟨⟨Z161,(R (R Z3978 u60 60) u124 124),Z161,Z161⟩,Z894,Z1758,Z2676⟩,⟨(R u1 Z411 1),(R u21 Z1078 21),(R u101 Z1938 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z551,(R (R Z1338 u89 89) u122 122),(R Z2218 u105 105),Z3500⟩,⟨Z721,Z1553,Z2401,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z779,Z1587,Z2435⟩,⟨⟨Z247,Z4131,Z247,Z247⟩,Z945,Z1809,Z2806⟩,⟨Z481,(R u21 Z1145 21),Z2009,Z3317⟩,⟨Z601,Z1434,Z2329,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,Z795,Z1630,(R Z2485 u128 128)⟩,⟨Z308,(R Z984 u81 81),Z1855,(R u120 Z2888 120)⟩,⟨Z504,Z1193,(R u120 Z2049 120),Z3341⟩,⟨Z645,Z1504,Z2362,Z3619⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,Z817,Z1725,(R (R Z2615 u49 49) u59 59)⟩,⟨Z375,Z1037,(R u37 Z1907 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z533,(R u120 Z1226 120),(R (R Z2166 u105 105) u122 122),Z3439⟩,⟨Z692,Z1538,Z2381,Z3670⟩⟩,⟨⟨⟨Z175,Z4035,Z175,Z175⟩,Z899,Z1765,(R u120 Z2685 120)⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1106 85),Z1958,(R (R Z3210 u122 122) u128 128)⟩,⟨Z559,Z1358,Z2254,Z3510⟩,⟨Z747,Z1558,Z2412,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3764,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z756,Z1566,Z2417⟩,⟨⟨Z180,(R (R Z4062 u60 60) u124 124),Z180,Z180⟩,Z923,Z1782,Z2753⟩,⟨Z465,(R u85 Z1111 85),(R u37 Z1972 37),(R (R Z3232 u59 59) u61 61)⟩,⟨Z567,(R (R Z1366 u28 28) u59 59),Z2264,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z784,Z1596,(R Z2457 u44 44)⟩,⟨⟨Z286,(R (R Z4165 u60 60) u124 124),Z286,Z286⟩,(R Z959 u17 17),(R Z1815 u97 97),(R u120 Z2837 120)⟩,⟨Z491,(R u85 Z1159 85),Z2026,Z3323⟩,⟨Z611,(R Z1445 u124 124),Z2341,Z3575⟩⟩,⟨⟨⟨Z113,Z3895,Z113,Z113⟩,Z806,Z1640,Z2583⟩,⟨Z332,(R Z1010 u28 28),Z1867,(R (R u120 Z2906 120) u128 128)⟩,⟨Z515,Z1213,(R u120 Z2054 120),Z3399⟩,⟨Z660,Z1515,Z2369,Z3645⟩⟩,⟨⟨⟨Z152,Z3965,Z152,Z152⟩,Z822,Z1749,Z2650⟩,⟨Z401,(R u21 Z1046 21),Z1931,(R u123 (R u121 Z3039 121) 123)⟩,⟨Z542,(R (R Z1309 u25 25) u28 28),Z2188,Z3454⟩,⟨Z705,Z1543,Z2387,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3792,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z772,Z1573,Z2426⟩,⟨⟨Z184,Z4105,Z184,Z184⟩,(R Z930 u81 81),(R Z1791 u33 33),(R u120 Z2791 120)⟩,⟨Z472,(R u21 Z1131 21),(R u101 Z1988 101),(R (R Z3237 u59 59) u61 61)⟩,⟨(R (R Z589 u28 28) u44 44),Z1422,(R Z2274 u124 124),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,Z788,Z1603,(R Z2461 u44 44)⟩,⟨Z293,Z970,Z1837,(R u120 Z2841 120)⟩,⟨Z497,(R u85 Z1169 85),Z2042,Z3328⟩,⟨Z615,(R u85 Z1475 85),Z2345,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,Z810,(R Z1655 u128 128),(R (R Z2591 u113 113) u122 122)⟩,⟨Z336,(R Z1015 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u120 Z2910 120) u128 128)⟩,⟨Z519,(R u120 Z1217 120),Z2059,Z3427⟩,⟨(R Z669 u69 69),Z1527,Z2373,Z3658⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z826,Z1754,(R (R Z2668 u56 56) u60 60)⟩,⟨Z405,(R u85 Z1066 85),(R u101 Z1935 101),(R u58 Z3177 58)⟩,⟨Z546,Z1331,(R (R Z2195 u44 44) u59 59),Z3467⟩,⟨Z713,Z1547,Z2392,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,Z776,Z1583,Z2431⟩,⟨⟨Z189,(R (R Z4121 u60 60) u124 124),Z189,Z189⟩,Z941,Z1799,Z2796⟩,⟨Z476,(R u21 Z1142 21),(R u101 Z1998 101),Z3274⟩,⟨Z596,Z1428,(R u101 Z2311 101),Z3550⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,Z792,(R Z1627 u28 28),(R Z2482 u128 128)⟩,⟨(R Z298 u69 69),Z980,(R Z1843 u44 44),Z2852⟩,⟨Z501,Z1182,Z2046,Z3335⟩,⟨Z621,Z1500,Z2358,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,Z814,Z1712,Z2600⟩,⟨(R Z352 u69 69),Z1031,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z528,Z1222,Z2156,Z3434⟩,⟨Z684,Z1533,Z2378,Z3665⟩⟩,⟨⟨⟨Z172,Z3980,Z172,Z172⟩,Z896,(R Z1760 u97 97),Z2677⟩,⟨(R u1 Z417 1),(R u21 Z1080 21),(R u101 Z1939 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z555,(R (R Z1339 u89 89) u122 122),Z2250,Z3505⟩,⟨Z723,Z1554,Z2404,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,Z780,Z1588,Z2437⟩,⟨⟨Z261,Z4132,Z261,Z261⟩,Z946,Z1810,Z2823⟩,⟨Z484,Z1154,Z2011,Z3318⟩,⟨Z602,Z1437,Z2330,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,Z796,(R Z1631 u28 28),(R Z2486 u128 128)⟩,⟨Z309,(R Z985 u81 81),Z1859,(R u120 Z2889 120)⟩,⟨Z505,Z1196,Z2050,Z3347⟩,⟨Z647,Z1511,Z2365,Z3620⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,Z818,Z1726,(R (R Z2616 u49 49) u59 59)⟩,⟨Z377,Z1038,(R u37 Z1908 37),(R (R u58 Z2972 58) u60 60)⟩,⟨Z534,(R u120 Z1227 120),(R (R Z2167 u105 105) u122 122),Z3445⟩,⟨Z693,Z1539,Z2382,Z3672⟩⟩,⟨⟨⟨Z176,Z4041,Z176,Z176⟩,Z901,Z1770,(R u120 Z2686 120)⟩,⟨Z459,(R u85 Z1107 85),(R u37 Z1959 37),Z3211⟩,⟨Z560,(R (R Z1362 u25 25) u28 28),Z2256,Z3512⟩,⟨Z749,Z1559,Z2413,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z758,Z1569,Z2418⟩,⟨⟨Z181,Z4070,Z181,Z181⟩,Z924,Z1785,(R (R Z2775 u53 53) u56 56)⟩,⟨Z466,(R u85 Z1112 85),(R u101 Z1985 101),(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z586 u28 28),(R (R Z1367 u25 25) u59 59),Z2267,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z785,Z1599,(R Z2458 u44 44)⟩,⟨⟨Z287,(R (R Z4166 u60 60) u124 124),Z287,Z287⟩,Z967,(R Z1817 u97 97),(R u120 Z2838 120)⟩,⟨Z492,(R u85 Z1166 85),Z2029,Z3325⟩,⟨Z612,(R u21 Z1449 21),Z2342,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3896,(R u65 Z115 65),(R u65 Z115 65)⟩,Z807,Z1643,Z2586⟩,⟨Z333,(R Z1011 u28 28),Z1868,(R (R u120 Z2907 120) u128 128)⟩,⟨Z516,Z1214,Z2055,Z3412⟩,⟨(R Z665 u69 69),Z1516,Z2370,Z3652⟩⟩,⟨⟨⟨Z154,Z3966,Z154,Z154⟩,Z823,Z1750,Z2651⟩,⟨Z402,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z543,Z1325,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3458⟩,⟨Z706,Z1544,Z2388,Z3715⟩⟩⟩,⟨⟨⟨⟨Z35,Z3793,Z35,Z35⟩,Z773,Z1577,Z2428⟩,⟨⟨Z185,(R (R Z4111 u60 60) u124 124),Z185,Z185⟩,(R Z932 u81 81),Z1796,(R u120 Z2792 120)⟩,⟨Z473,(R u21 Z1133 21),(R u101 Z1995 101),(R (R Z3261 u125 125) u128 128)⟩,⟨(R (R Z590 u28 28) u44 44),Z1423,(R u37 Z2278 37),Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,Z789,Z1605,Z2462⟩,⟨(R Z294 u69 69),Z971,(R Z1839 u44 44),(R u120 Z2842 120)⟩,⟨Z498,(R u85 Z1170 85),(R u120 Z2043 120),Z3329⟩,⟨Z616,(R u85 Z1481 85),Z2349,Z3606⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3915 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z811,(R Z1656 u128 128),(R (R Z2592 u113 113) u122 122)⟩,⟨Z343,Z1026,(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128)⟩,⟨Z520,(R u120 Z1218 120),Z2117,Z3428⟩,⟨Z671,Z1529,Z2374,Z3660⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,Z827,Z1755,(R (R Z2669 u56 56) u60 60)⟩,⟨Z406,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),(R Z3182 u61 61)⟩,⟨Z547,(R (R Z1336 u89 89) u122 122),(R (R Z2196 u41 41) u59 59),Z3488⟩,⟨Z719,Z1548,Z2394,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,Z777,Z1584,Z2433⟩,⟨⟨Z190,Z4122,Z190,Z190⟩,Z943,Z1800,Z2797⟩,⟨Z477,(R u21 Z1143 21),(R u101 Z1999 101),Z3280⟩,⟨Z598,Z1431,(R u101 Z2317 101),Z3551⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,Z793,(R Z1628 u28 28),Z2483⟩,⟨Z300,Z981,(R Z1844 u44 44),(R Z2858 u117 117)⟩,⟨Z502,Z1187,(R u120 Z2047 120),Z3337⟩,⟨Z622,Z1501,Z2359,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,Z815,Z1723,Z2604⟩,⟨Z353,Z1034,Z1905,(R u58 (R u57 Z2954 57) 58)⟩,⟨Z531,(R u120 Z1223 120),Z2161,Z3436⟩,⟨Z688,Z1536,Z2379,Z3666⟩⟩,⟨⟨⟨Z173,(R (R Z4031 u60 60) u124 124),Z173,Z173⟩,Z897,(R Z1761 u97 97),(R u120 Z2679 120)⟩,⟨(R u65 Z434 65),(R u85 Z1103 85),(R u101 Z1941 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z556,(R Z1340 u122 122),Z2251,Z3506⟩,⟨Z724,Z1556,Z2409,Z3752⟩⟩⟩,⟨⟨⟨⟨Z61,Z3825,Z61,Z61⟩,Z781,Z1589,Z2443⟩,⟨⟨Z262,(R (R Z4138 u60 60) u124 124),Z262,Z262⟩,Z954,(R Z1812 u97 97),Z2824⟩,⟨Z486,(R u85 Z1156 85),Z2016,Z3319⟩,⟨Z603,(R Z1442 u124 124),Z2332,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3887,(R u1 Z101 1),(R u1 Z101 1)⟩,Z797,(R Z1632 u28 28),(R Z2487 u128 128)⟩,⟨(R Z323 u5 5),(R Z988 u81 81),Z1861,(R u120 Z2897 120)⟩,⟨Z506,Z1199,(R u120 Z2051 120),Z3384⟩,⟨Z648,Z1512,Z2366,Z3632⟩⟩,⟨⟨⟨Z149,Z3950,Z149,Z149⟩,Z819,Z1727,(R (R Z2618 u49 49) u59 59)⟩,⟨Z379,Z1039,(R u37 Z1909 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z538,(R u120 Z1228 120),(R (R Z2168 u105 105) u122 122),Z3447⟩,⟨Z694,Z1540,Z2383,Z3689⟩⟩,⟨⟨⟨Z177,(R (R Z4047 u60 60) u124 124),Z177,Z177⟩,(R Z906 u17 17),Z1773,Z2689⟩,⟨Z460,(R u85 Z1108 85),(R u37 Z1961 37),Z3219⟩,⟨Z564,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2258,Z3514⟩,⟨Z752,Z1560,Z2414,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z764,Z1571,Z2421⟩,⟨⟨Z182,(R (R Z4076 u60 60) u124 124),Z182,Z182⟩,Z927,(R Z1787 u33 33),(R (R Z2776 u53 53) u56 56)⟩,⟨Z470,Z1129,(R u101 Z1986 101),(R (R Z3234 u59 59) u61 61)⟩,⟨(R Z587 u44 44),(R Z1388 u89 89),(R Z2270 u124 124),Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z786,Z1600,Z2459⟩,⟨Z288,Z968,Z1818,(R u120 Z2839 120)⟩,⟨Z495,(R u85 Z1167 85),(R Z2034 u56 56),Z3326⟩,⟨Z613,(R u21 Z1455 21),Z2343,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3897,(R u65 Z116 65),(R u65 Z116 65)⟩,Z808,Z1646,(R (R Z2588 u113 113) u122 122)⟩,⟨Z334,(R Z1013 u28 28),Z1869,(R u120 Z2908 120)⟩,⟨Z517,(R u120 Z1215 120),(R u120 Z2056 120),Z3417⟩,⟨(R Z666 u69 69),Z1519,Z2371,Z3654⟩⟩,⟨⟨⟨Z155,Z3970,Z155,Z155⟩,Z824,Z1752,Z2657⟩,⟨Z403,(R u85 Z1060 85),(R u101 Z1933 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z544,Z1326,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3460⟩,⟨Z707,Z1545,Z2389,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,Z774,Z1580,Z2429⟩,⟨⟨Z186,Z4115,Z186,Z186⟩,(R Z934 u81 81),Z1797,(R u120 Z2793 120)⟩,⟨Z474,(R u21 Z1140 21),(R u101 Z1996 101),Z3267⟩,⟨(R (R Z591 u28 28) u44 44),Z1425,(R u37 Z2285 37),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z790,Z1606,Z2466⟩,⟨(R Z296 u69 69),Z972,(R Z1840 u44 44),Z2849⟩,⟨Z499,(R u85 Z1171 85),Z2044,Z3331⟩,⟨Z617,(R u85 Z1487 85),Z2354,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,Z812,(R Z1657 u128 128),(R Z2593 u122 122)⟩,⟨Z344,Z1027,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨Z521,Z1219,(R (R Z2139 u41 41) u44 44),Z3432⟩,⟨Z681,Z1530,Z2375,Z3661⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,Z883,Z1756,(R u120 Z2674 120)⟩,⟨(R u1 Z408 1),(R u21 Z1077 21),(R u101 Z1937 101),Z3204⟩,⟨Z550,(R (R Z1337 u89 89) u122 122),(R u123 Z2215 123),Z3489⟩,⟨Z720,Z1550,Z2399,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z778,Z1585,Z2434⟩,⟨⟨Z191,(R (R Z4130 u60 60) u124 124),Z191,Z191⟩,Z944,Z1801,(R Z2804 u117 117)⟩,⟨Z480,(R u21 Z1144 21),(R u101 Z2000 101),(R (R Z3286 u56 56) u60 60)⟩,⟨Z600,Z1432,(R (R Z2325 u105 105) u125 125),Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,Z794,(R Z1629 u28 28),(R Z2484 u128 128)⟩,⟨Z305,(R Z983 u81 81),Z1847,(R u120 Z2886 120)⟩,⟨Z503,Z1190,Z2048,Z3339⟩,⟨(R Z644 u5 5),Z1503,Z2361,Z3618⟩⟩,⟨⟨⟨Z139,(R (R Z3937 u60 60) u124 124),Z139,Z139⟩,Z816,Z1724,Z2613⟩,⟨Z372,Z1036,(R u37 Z1906 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨Z532,(R u120 Z1224 120),(R (R Z2164 u105 105) u122 122),Z3437⟩,⟨Z690,Z1537,Z2380,Z3668⟩⟩,⟨⟨⟨Z174,Z4034,Z174,Z174⟩,Z898,(R Z1763 u97 97),(R u120 Z2680 120)⟩,⟨(R u65 Z437 65),(R u85 Z1104 85),Z1957,(R (R Z3209 u122 122) u125 125)⟩,⟨Z557,Z1341,Z2253,Z3508⟩,⟨Z746,Z1557,Z2411,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,Z782,Z1591,Z2444⟩,⟨⟨Z264,(R (R Z4145 u60 60) u124 124),Z264,Z264⟩,Z956,(R Z1813 u97 97),(R (R Z2829 u53 53) u56 56)⟩,⟨Z488,(R u85 Z1157 85),Z2022,Z3321⟩,⟨Z605,(R Z1443 u124 124),Z2333,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3888,(R u1 Z102 1),(R u1 Z102 1)⟩,Z804,Z1635,Z2541⟩,⟨(R Z326 u5 5),Z989,Z1865,(R u120 Z2898 120)⟩,⟨Z507,(R Z1205 u56 56),Z2052,Z3388⟩,⟨Z656,Z1513,Z2367,Z3635⟩⟩,⟨⟨⟨Z150,(R (R Z3958 u60 60) u124 124),Z150,Z150⟩,Z820,Z1728,(R Z2643 u113 113)⟩,⟨Z396,Z1040,(R u37 Z1910 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z539,Z1229,(R Z2169 u122 122),Z3451⟩,⟨Z697,Z1541,Z2385,Z3707⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R Z908 u17 17),Z1774,(R u120 Z2692 120)⟩,⟨Z462,(R u85 Z1109 85),(R u37 Z1969 37),Z3221⟩,⟨Z565,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2260,Z3515⟩,⟨Z753,Z1562,Z2415,Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
