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
private def s2696219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 87046200935750735069642768) (lf 1613893) (lf 1958123)) (node (node (lf 92918464454791) (lf 12885450816) (lf 92918464454791) (lf 92918464454791)) (lf 26940786663433) (lf 1794243) (lf 3482023)) (node (node (lf 117108257235077) (lf 1925348) (lf 117108257235077) (lf 117108257235077)) (lf 35737416605737) (lf 990910679573102740) (lf 3162443)) (node (lf 87421711769747) (lf 103916399665309) (lf 140202833862875) (lf 139647641436176))) (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454621) (lf 56630687899719) (lf 17114718383)) (node (node (lf 9887797121270329483268) (lf 14362001475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118005452542083208) (lf 1695823) (lf 3473689)) (node (lf 30238247673863) (lf 106114751733905) (lf 123709622509769) (lf 3473761)) (node (lf 86322065875085) (lf 35738356244535) (lf 53332689952801) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 99517413531813) (lf 8486466154191170060422) (lf 1761463)) (node (node (lf 113811198828687) (lf 14228717640) (lf 113811198828687) (lf 113811198828687)) (lf 3288703013) (lf 1712209) (lf 3522857)) (node (lf 100615985488019) (lf 170428463505430) (lf 53332555702301) (lf 3375481)) (node (lf 122606352326811) (lf 106115691372703) (lf 128108474179749) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 1925300) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 7969930299079227113608) (lf 14093889002892771967038)) (node (node (lf 10403111059) (lf 17047388286) (lf 10403111059) (lf 10403111059)) (lf 3288719375) (lf 15101206733) (lf 3375425)) (node (lf 84122774184073) (lf 101716973658265) (lf 139103053652125) (lf 9663963152)) (node (lf 18144022437905) (lf 11806492703664705601568) (lf 7047274537) (lf 117658348077086)))) (node (node (node (node (lf 548871) (lf 13423108168) (lf 548871) (lf 548871)) (lf 123705863954589) (lf 125908377215173) (lf 16980484301)) (node (node (lf 110512261111943) (lf 117660629778496) (lf 110512261111943) (lf 110512261111943)) (lf 10920940888539839889416) (lf 5436448837) (lf 3178761)) (node (node (lf 117110136348821) (lf 16913317990) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 188022797295638) (lf 3342667)) (node (lf 120407194820755) (lf 106115557138589) (lf 123710025162911) (lf 10939990040))) (node (node (node (lf 2483200005) (lf 17046683683) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 98531217785703672605851654) (lf 15638077617)) (node (node (lf 95118293049477) (lf 1867843) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609442) (lf 6375989319) (lf 3522847)) (node (lf 47832447049751) (lf 7084346957107568115856) (lf 123709622493337) (lf 3359079)) (node (lf 103914654638229) (lf 69823350956087) (lf 106390194929471084095471648) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 139649252048936) (lf 4764917767) (lf 4764917767)) (lf 125906229469349) (lf 44535120453641) (lf 16980476124)) (node (node (lf 97316511015053) (lf 126457259802696) (lf 97316511015053) (lf 97316511015053)) (lf 11879686285) (lf 53331750395921) (lf 3260715)) (node (lf 118208171532423) (lf 12416639127) (lf 123709890977949) (lf 3506553)) (node (lf 105014032031887) (lf 140200686117023) (lf 127558718357668) (lf 16912711708))) (node (node (node (lf 13745036271621) (lf 12214362166) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 8560262142083443753096) (lf 70927023611969)) (node (node (lf 15944596496389) (lf 14362173526) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 123709085524113) (lf 3547567)) (node (lf 119309428007063) (lf 864792845495894168) (lf 53332690034775) (lf 100065222246416)) (node (lf 53328528793617) (lf 106115557105825) (lf 128108608659657) (lf 15771877406)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 106113677910161) (lf 117111747289221) (lf 1957999)) (node (node (lf 92919001325701) (lf 12885778496) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289447) (lf 14832771277) (lf 3293455)) (node (node (lf 7822230220957683957892) (lf 17046683755) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460911) (lf 122610110881943) (lf 3473751)) (node (lf 981886983952629915) (lf 139101174472861) (lf 122610245099679) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 8265006124671490523280) (lf 127008023060679) (lf 130857723101360)) (node (node (lf 9961593105863934074886) (lf 876611) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925293) (lf 14966989007) (lf 3211559)) (node (lf 100615582834835) (lf 103366442524836) (lf 1008925627905540248) (lf 3162479)) (node (lf 8117288054694580748428) (lf 69823216705567) (lf 1013431976714764496) (lf 12080873500))) (node (node (node (lf 11208302727) (lf 1597620) (lf 11208302727) (lf 11208302727)) (lf 125906229436549) (lf 12101424440460528091144) (lf 139104060407996)) (node (node (lf 7674638256168252850316) (lf 139651399532616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 14027448521) (lf 3309873)) (node (lf 7896026202252887867526) (lf 106115288719541) (lf 123709890928845) (lf 3359103)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 61029808136231) (lf 92369580261406))) (node (node (node (lf 22541666230281) (lf 117659958689846) (lf 22541666230281) (lf 22541666230281)) (lf 127005338427527) (lf 12175328519692063703106) (lf 3195139)) (node (node (lf 117108257235091) (lf 15302656096) (lf 117108257235091) (lf 117108257235091)) (lf 11745419407) (lf 121510599237829) (lf 3342661)) (node (lf 119309428007049) (lf 104466222637210) (lf 69825498701911) (lf 109960827043856)) (node (lf 53328528777241) (lf 869299194305052832) (lf 128108608430249) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1867939) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 8412670172895966150788) (lf 17114718439)) (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (lf 128105521225897) (lf 13758931085) (lf 3293461)) (node (lf 47830433718291) (lf 11879686313) (lf 999917878962077846) (lf 3277149)) (node (lf 51131384569877) (lf 139100905906333) (lf 140202699514015) (lf 14228324376))) (node (node (node (lf 11074183301) (lf 14228455464) (lf 11074183301) (lf 11074183301)) (lf 1351843) (lf 118211393151111) (lf 2089175)) (node (node (lf 113810124972175) (lf 2064451) (lf 113810124972175) (lf 113810124972175)) (lf 1532067) (lf 13893165199) (lf 3375401)) (node (lf 118208171548823) (lf 846777897163456660) (lf 14967070875) (lf 3309935)) (node (lf 1302559) (lf 106115691405495) (lf 1013431976446263456) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 15033860192) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 114912455614661) (lf 70927023595583)) (node (node (lf 1543675923) (lf 15436775526) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 14027448465) (lf 3506487)) (node (lf 1261025489527685140) (lf 106115288719513) (lf 139103322218653) (lf 3539327)) (node (lf 1318945) (lf 1581121) (lf 13208364209916567142438) (lf 10603749406))) (node (node (node (lf 79790579942186610048679940) (lf 12214689846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 1925325) (lf 3293443)) (node (node (lf 86321931657349) (lf 16913268832) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 120960776315076) (lf 3375433)) (node (lf 7969822186296669536392) (lf 1423171021246398492) (lf 69825364451415) (lf 15302000656)) (node (lf 35736342700049) (lf 565315) (lf 15638012073) (lf 12215148598))))) (node (node (node (node (node (lf 286725) (lf 1335363) (lf 286725) (lf 286725)) (lf 88521357631641) (lf 1459208065340948484) (lf 16980484325)) (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (lf 57727649128487) (lf 1925339) (lf 3514795)) (node (node (lf 117110136316053) (lf 2064612) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605713) (lf 1761367) (lf 3244363)) (node (lf 102815008792731) (lf 139100906021045) (lf 123710025195679) (lf 85772107743256))) (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 56629748359175) (lf 16040714415)) (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 5436465223) (lf 3490073)) (node (lf 47830433718279) (lf 12953460905) (lf 123709622509721) (lf 3490145)) (node (lf 103914386186389) (lf 69823350956091) (lf 12987084341976450695248) (lf 15771828248))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 8486466157489704943750) (lf 139653413519542)) (node (node (lf 44533509398543) (lf 117661166649416) (lf 44533509398543) (lf 44533509398543)) (lf 4094042157) (lf 53331750412361) (lf 3162411)) (node (lf 118208171532435) (lf 170427993604118) (lf 1567303803656044572) (lf 3424633)) (node (lf 122606352326807) (lf 140200686117047) (lf 130307497435301) (lf 15302098972))) (node (node (node (lf 22541666164743) (lf 2064564) (lf 22541666164743) (lf 22541666164743)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 140203706269886)) (node (node (lf 84672462880915) (lf 123159664394326) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 123709085556881) (lf 3440961)) (node (lf 88520954929289) (lf 106115288604825) (lf 8265136760400524181660) (lf 10939924496)) (node (lf 35736342749209) (lf 11806492703664705503264) (lf 57731273269289) (lf 123155906297886)))) (node (node (node (node (lf 548883) (lf 1736739) (lf 548883) (lf 548883)) (lf 88521357598865) (lf 117111478853765) (lf 16980484269)) (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929608) (lf 6241787981) (lf 3211529)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 97318524493969) (lf 188022327394326) (lf 3178833)) (node (lf 120409073901723) (lf 139101174472885) (lf 140202833862863) (lf 92369177608216))) (node (node (node (lf 4630683653) (lf 17046986878) (lf 4630683653) (lf 4630683653)) (lf 7084274890716363292816) (lf 118211393167559) (lf 130857723298000)) (node (node (lf 918828892453732493) (lf 1867971) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433773) (lf 7449731143) (lf 3244321)) (node (lf 47832446984199) (lf 103916265447589) (lf 119311307448473) (lf 3424615)) (node (lf 121508719763613) (lf 69823350956079) (lf 12987084341976450596896) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 12215287862) (lf 4765048839) (lf 4765048839)) (lf 125905424130181) (lf 57729259986953) (lf 16980476092)) (node (node (lf 6493974569610265067656) (lf 13422649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 53331750363153) (lf 3309867)) (node (lf 118209782210711) (lf 12819292327) (lf 139103053766869) (lf 3539321)) (node (lf 122608365592731) (lf 105015911309471) (lf 129757741613220) (lf 139648446742556))) (node (node (node (lf 22541666164741) (lf 13087719478) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 630851) (lf 8657838145)) (node (node (lf 1243006692703223812) (lf 15772336214) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12819243183) (lf 14027399313) (lf 3178821)) (node (lf 88520954912905) (lf 12819341499) (lf 69825498701915) (lf 105562780467216)) (node (lf 53330676293663) (lf 7121298999747529801888) (lf 128108608659625) (lf 16912728094)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 123705863954577) (lf 125908377182341) (lf 69826438291503)) (node (node (lf 110511187370117) (lf 15772155968) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222821) (lf 14027432077) (lf 3522833)) (node (node (lf 1237015) (lf 17047576702) (lf 1237015) (lf 1237015)) (lf 11879702673) (lf 14564384967) (lf 3490135)) (node (lf 981886983818403986) (lf 103915996946589) (lf 140202699612319) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 1335331) (lf 118210990497927) (lf 130857454665904)) (node (node (lf 87420906365063) (lf 1925187) (lf 87420906365063) (lf 87420906365063)) (lf 1433763) (lf 16040730831) (lf 3227943)) (node (lf 118207768879251) (lf 103366442524820) (lf 6376104027) (lf 3211631)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 8302034753247350751392) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 13423247432) (lf 13355786375) (lf 13355786375)) (lf 6641602578041397330052) (lf 12101532526851584983048) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 14363033686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992653) (lf 114912858284177) (lf 3359031)) (node (lf 1253401) (lf 101717107974313) (lf 139103322218709) (lf 3383707)) (node (lf 8191210140627843104910) (lf 140200551768223) (lf 1612349146718330950) (lf 12080889886))) (node (node (node (lf 40133852274697) (lf 123157516910646) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298439) (lf 1695949) (lf 3227907)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 121510599237781) (lf 3227975)) (node (lf 6789122479188201341064) (lf 1548349) (lf 53332690001951) (lf 14228258832)) (node (lf 35736342732817) (lf 869299194036617376) (lf 15638241481) (lf 1474595)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 1630279) (lf 16040911055)) (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 15906611405) (lf 3227927)) (node (lf 17044108140551) (lf 106114751766673) (lf 123709622509781) (lf 3318163)) (node (lf 51131384569869) (lf 7084401006900703232156) (lf 9371954918371161194702) (lf 117657945423896))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 1368227) (lf 8486466157489772093634) (lf 2089143)) (node (node (lf 113811198713999) (lf 2064579) (lf 113811198713999) (lf 113811198713999)) (lf 1925307) (lf 16040845519) (lf 3424553)) (node (lf 100615582834823) (lf 1499191) (lf 122060556427418) (lf 3342703)) (node (lf 86441664234464075638292494) (lf 106115691405471) (lf 1013430876934635680) (lf 109961632350236))) (node (node (node (lf 13355901063) (lf 1867956) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 119310502125765) (lf 1720445434923434078)) (node (node (lf 1812111379) (lf 1736811) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 123709085556937) (lf 3522871)) (node (lf 1261021641035644936) (lf 101717107875993) (lf 139103053717709) (lf 83572547584016)) (node (lf 18144022470681) (lf 35738356162593) (lf 1071984270166769830) (lf 13087522846))) (node (node (node (lf 79791760533807327459983364) (lf 15772074038) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322021408760414342) (lf 1695939) (lf 3326211)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715618958) (lf 120960776315028) (lf 3424585)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 69825364418639) (lf 126453501706256)) (node (lf 53328528744465) (lf 581699) (lf 1049465172316979368) (lf 12885426211))))) (node (node (node (node (node (lf 548869) (lf 1597603) (lf 548869) (lf 548869)) (lf 88521357631633) (lf 117111747322053) (lf 15906676941)) (node (node (lf 92919001325703) (lf 109964048269376) (lf 92919001325703) (lf 92919001325703)) (lf 57727112241161) (lf 1053962173398220994) (lf 3547567)) (node (node (lf 99516339626117) (lf 17047519358) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 52232641372183) (lf 3260747)) (node (lf 120407194837147) (lf 139100906021021) (lf 123710025162959) (lf 86871619387416))) (node (node (node (lf 1409359877) (lf 2064419) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 56630687883271) (lf 9372022478413690945710)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 6376005711) (lf 3522841)) (node (lf 47832447000599) (lf 11879653521) (lf 119311441666201) (lf 3514795)) (node (lf 103914386186381) (lf 35738356211759) (lf 12986944728738600452128) (lf 16912678936))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 125905692598437) (lf 1646665) (lf 25233981544)) (node (node (lf 44533509398537) (lf 123158724870216) (lf 44533509398537) (lf 44533509398537)) (lf 11879686309) (lf 53331750412305) (lf 3195179)) (node (lf 118209782145171) (lf 1396149973036613654) (lf 123709890978005) (lf 3449251)) (node (lf 105014166282383) (lf 106115691307167) (lf 129757943210180) (lf 126454307012636))) (node (node (node (lf 40133852209159) (lf 17047126142) (lf 40133852209159) (lf 40133852209159)) (lf 100617059377319) (lf 8560262138234951729288) (lf 8658083937)) (node (node (lf 1220629) (lf 15302574166) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 14027432081) (lf 3506497)) (node (lf 101715631349911) (lf 864792845495992488) (lf 9298167940976811278492) (lf 92368640737296)) (node (lf 53328528793625) (lf 11806492703664571285536) (lf 7047028777) (lf 15302115358)))) (node (node (node (node (lf 9518817198302440767492) (lf 1736867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910169) (lf 125907571875973) (lf 139104127590573)) (node (node (lf 92918464454789) (lf 15302393920) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331913224) (lf 6241755205) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 2064491) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 1540282755446259734) (lf 3359063)) (node (lf 837756402579759250) (lf 106115557073053) (lf 123710025097375) (lf 12080840728))) (node (node (node (lf 9463472261) (lf 12080971816) (lf 9463472261) (lf 9463472261)) (lf 8264866511433774596240) (lf 127007486189767) (lf 130857723297968)) (node (node (lf 918828892453707908) (lf 15435874371) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417379) (lf 7449862223) (lf 3178789)) (node (lf 84023517438318590189256710) (lf 101716973625493) (lf 123709622395033) (lf 3457383)) (node (lf 121508719730829) (lf 69823350956063) (lf 12987084341976316379168) (lf 10940022812))) (node (node (node (lf 9597689991) (lf 12886376512) (lf 9597689991) (lf 9597689991)) (lf 99517413499013) (lf 57729796874249) (lf 16980345020)) (node (node (lf 7674566190327676371080) (lf 15772221512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 12396576851988690042896) (lf 3326251)) (node (lf 118209782145159) (lf 12282290327) (lf 121510733455517) (lf 3187075)) (node (lf 7010483411371519295630) (lf 140200551866527) (lf 1062977070777794724) (lf 10603487262))) (node (node (node (lf 40133852209157) (lf 109963377180726) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774343) (lf 647235) (lf 3162371)) (node (node (lf 1243008891726479364) (lf 16913186902) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 16040468655) (lf 15101206673) (lf 3227973)) (node (lf 119307817394313) (lf 12685107355) (lf 53332690034719) (lf 9664225296)) (node (lf 18143888220177) (lf 869299194305118384) (lf 15638257865) (lf 139648580960286)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 7822338331541218279556) (lf 13503516619794991923246)) (node (node (lf 92919001391241) (lf 16913006656) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 14832738501) (lf 3227925)) (node (node (lf 17044108140563) (lf 17047715966) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 14564384919) (lf 3539287)) (node (lf 981886983952621714) (lf 139100905971885) (lf 122609976598687) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 303139) (lf 127007083520135) (lf 129757943038128)) (node (node (lf 113809185431687) (lf 1597547) (lf 113809185431687) (lf 113809185431687)) (lf 1532079) (lf 14966972615) (lf 3309863)) (node (lf 87421443301511) (lf 101167217803412) (lf 14967087323) (lf 3244399)) (node (lf 8117414157133615939724) (lf 69823216672799) (lf 1013431976714764448) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 1736884) (lf 11208351879) (lf 11208351879)) (lf 8412490009117514285188) (lf 12101532530700077023240) (lf 70927023726687)) (node (node (lf 7674638256168252833928) (lf 15034122336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906349229) (lf 15101206735) (lf 3424567)) (node (lf 18143619768341) (lf 101717107974297) (lf 123709890928797) (lf 3441023)) (node (lf 8191210140627843072142) (lf 7084410014100092207262) (lf 1612349146718330918) (lf 100066161770526))) (node (node (node (lf 40134926016521) (lf 15302311990) (lf 40134926016521) (lf 40134926016521)) (lf 6715398561535624495238) (lf 1679555) (lf 3252619)) (node (node (lf 117108525670547) (lf 15033262176) (lf 117108525670547) (lf 117108525670547)) (lf 12819226767) (lf 119311307415701) (lf 3293511)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 69825498701903) (lf 117657408552976)) (node (lf 53328528777233) (lf 869298094524989600) (lf 15638241449) (lf 1474723)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 47834058006599) (lf 16040911023)) (node (node (lf 7379454313395251101828) (lf 1736771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 14832738445) (lf 3375385)) (node (lf 30238650343447) (lf 12953460909) (lf 119311441764553) (lf 3375457)) (node (lf 85837127537679366701088780) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 7896134315035445444742) (lf 1892567)) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (lf 1053944579064430754) (lf 14966972559) (lf 3457321)) (node (lf 118207768879239) (lf 34638307581975) (lf 1810525) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 130307766132933) (lf 14228357148))) (node (node (node (lf 13356032135) (lf 15436513382) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 128107668906121) (lf 1720445434923434046)) (node (node (lf 10134659219) (lf 1925332) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 14027432137) (lf 3277117)) (node (lf 1261025489527685128) (lf 106115288703145) (lf 121510330736797) (lf 85771570872336)) (node (lf 35736342749213) (lf 11806208975238779502624) (lf 1908841) (lf 109961766567966))) (node (node (node (lf 79791760605864921497911300) (lf 16912924726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486322024707295297670) (lf 1794255) (lf 3350935)) (node (node (lf 117108525703317) (lf 15436906598) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 118761551593620) (lf 3457353)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 69825364418591) (lf 15771762704)) (node (lf 53330676293657) (lf 1614019) (lf 909419) (lf 12886237248))))) (node (node (node (node (node (lf 286727) (lf 13422362659) (lf 286727) (lf 286727)) (lf 106113677910173) (lf 125907840344261) (lf 15906676909)) (node (node (lf 110511187370119) (lf 14228652096) (lf 110511187370119) (lf 110511187370119)) (lf 10920940892388331929636) (lf 1679437) (lf 3383707)) (node (node (lf 117108525670533) (lf 15772467302) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 188022797295686) (lf 3293515)) (node (lf 102815008776339) (lf 106115557138605) (lf 140202833862871) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 2064547) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 98530627489893313900199942) (lf 16040960209)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 385059) (lf 7449747535) (lf 3522845)) (node (lf 47832446984211) (lf 12953460881) (lf 123709622493385) (lf 3539297)) (node (lf 121506572230797) (lf 35738356211743) (lf 12987084341976450695200) (lf 139648178307096))) (node (node (node (lf 2617434119) (lf 16912810024) (lf 2617434119) (lf 2617434119)) (lf 99517145063557) (lf 57729796874311) (lf 139104127525053)) (node (node (lf 82209907429036952849055752) (lf 15302459464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685025453) (lf 53331750395977) (lf 3244331)) (node (lf 100615985488007) (lf 12819308727) (lf 139103322218715) (lf 3473785)) (node (lf 87421577519247) (lf 140200686117039) (lf 129757943210148) (lf 15771861020))) (node (node (node (lf 40134925950983) (lf 105565330604086) (lf 40134925950983) (lf 40134925950983)) (lf 96218610196615) (lf 8560262142083443769480) (lf 8658083905)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 15101206729) (lf 3522881)) (node (lf 119307817394327) (lf 833265998702641304) (lf 1826911) (lf 12080775184)) (node (lf 35736342749201) (lf 106115691421857) (lf 15638257893) (lf 126454441230366)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 125908377247941) (lf 9298226494919463764140)) (node (node (lf 110510650499205) (lf 126456722931776) (lf 110510650499205) (lf 110510650499205)) (lf 97318121824393) (lf 14027432133) (lf 3211535)) (node (node (lf 7822122132367603810436) (lf 2064619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783057) (lf 1540282755446259734) (lf 3424599)) (node (lf 981871590655615122) (lf 139101174472877) (lf 140202833862815) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624773776) (lf 113812943986823) (lf 1071986469257216176)) (node (node (lf 1171471) (lf 15436636262) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 14027448519) (lf 3309861)) (node (lf 87421443301523) (lf 103915996881045) (lf 1008925627905638600) (lf 3539303)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 123710025212065) (lf 92369446043676))) (node (node (node (lf 10134560903) (lf 1474627) (lf 10134560903) (lf 10134560903)) (lf 125906229502117) (lf 12101532530700077023300) (lf 139104060407996)) (node (node (lf 7674638247921714299016) (lf 16913072200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 123709085573321) (lf 3178801)) (node (lf 6715326495144419672198) (lf 855785096552431766) (lf 139103053766813) (lf 3219847)) (node (lf 8191075032088930599054) (lf 105015642808479) (lf 1892455) (lf 10940039198))) (node (node (node (lf 40134925950981) (lf 14228570166) (lf 40134925950981) (lf 40134925950981)) (lf 100617059360903) (lf 745539) (lf 3187075)) (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 8265082710607389065360) (lf 3293509)) (node (lf 119309428072601) (lf 12819325083) (lf 53332690001999) (lf 13087408144)) (node (lf 35736342732825) (lf 869299194305118368) (lf 15638257833) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 1867811) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 8412634141899923931268) (lf 13503584176538449985582)) (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (lf 101716168319113) (lf 15906480325) (lf 3277077)) (node (lf 30238247673875) (lf 97318390276241) (lf 14967038103) (lf 3195229)) (node (lf 1286173) (lf 139100905971869) (lf 140202699579551) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 319523) (lf 127008023109831) (lf 2089191)) (node (node (lf 96217938927759) (lf 1925315) (lf 96217938927759) (lf 96217938927759)) (lf 1925295) (lf 16040714439) (lf 3326247)) (node (lf 100615985504407) (lf 103366241058964) (lf 14832853147) (lf 3285391)) (node (lf 8117414157133615890572) (lf 69823216607263) (lf 1013431976714698912) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 14362771542) (lf 13355835527) (lf 13355835527)) (lf 8412526040113556504708) (lf 12101532530700077006856) (lf 70927023726655)) (node (node (lf 1204243) (lf 1867988) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 123709085573265) (lf 3473719)) (node (lf 13745439023113) (lf 106115288719529) (lf 139103322218701) (lf 3506559)) (node (lf 8191210140077751713934) (lf 9371810785588751548590) (lf 1612345848116068390) (lf 105563719991326))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707362447522) (lf 1794253) (lf 3260675)) (node (node (lf 117110136283283) (lf 15772418144) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 121510330671253) (lf 3342663)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 69825498701855) (lf 123154966773776)) (node (lf 53330676293661) (lf 1597507) (lf 128108474212521) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 56630151028807) (lf 17114718415)) (node (node (lf 7379454317793297612932) (lf 1736899) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 15906480269) (lf 3424537)) (node (lf 47830836387863) (lf 11879686289) (lf 119311441764505) (lf 3440993)) (node (lf 88521223397517) (lf 1564735) (lf 1843297) (lf 15302066200))) (node (node (node (lf 7231862348606289805445) (lf 15302197288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1315075282931302404) (lf 8486430125394151096454) (lf 1892535)) (node (node (lf 113810124955783) (lf 17047249022) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 8781650092566125265038) (lf 3506473)) (node (lf 118209782161559) (lf 170428463505446) (lf 53332555816989) (lf 3252619)) (node (lf 86441664369572614550798350) (lf 106115691372719) (lf 130307766132901) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 1474667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 8560262142083443769540) (lf 1720445434923302974)) (node (node (lf 10403094675) (lf 2064596) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 114912724066449) (lf 3350935)) (node (lf 1261025489527668744) (lf 106115288703129) (lf 139103053717661) (lf 86871082516496)) (node (lf 53328528793629) (lf 11806492703664705601584) (lf 7047274569) (lf 14228373534))) (node (node (node (lf 84122371432583) (lf 139650191573046) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 1925327) (lf 3449251)) (node (node (lf 99516071190661) (lf 1867883) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 120960574849172) (lf 3490121)) (node (lf 1269787) (lf 139101174472891) (lf 123710025195735) (lf 16912613392)) (node (lf 53330676293649) (lf 1630403) (lf 1941739) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x77448bc3a707c1 0x246e21085069233 0xaf248ec3b50cbd 0x14321dec3bd078e) (w 0x57434e86870e1a 0xcca490c573123f 0x24961c4892386be 0x1be4493c7530e19)) (q (w 0x178c229850d1253 0x1cb42eb492b8842 0x1434340c7110d02 0x24b621085e304ba) (w 0x1a74497c7530da5 0x564499c3411263 0x24de0928158926b 0x121405680b5019d))) (q (q (w 0x198c31d83d4816b 0x180c01d84169273 0x24ee32484f909f6 0x142449ec9270d39) (w 0x1cc4a0c15d127f 0x19fc3aa865e9287 0x4a41a0467f8e1e 0x251e3a98750928b)) (q (w 0x25260c080f3035d 0x252e09781350041 0x14224a6c1290a15 0x4a42be894f8cfe) (w 0x1614215851892a3 0x42c20584fc92a7 0x218c301885a92ab 0x237c30188d692af)))) (q (q (q (w 0x256e1c5864a92b3 0x23e444a82150fd5 0xd841af883092bb 0xeec1e282bc92bf) (w 0x258e106817a92c3 0x259620482490b99 0x259e429852b10a9 0x19224b4c10309f5)) (q (w 0x2254446896b8c06 0x25be1c5864c92db 0x1d444b8c7530e39 0x25ce33585aa8ea3) (w 0x19324bac6670cbd 0x14ac46a4977872a 0x14a44604979918a 0x17a4bcc9790a5a))) (q (q (w 0x1024232497b8866 0x25fe30185c492fb 0x14ac44349818812 0xd6c4334983910a) (w 0xd8c41749859062 0x1c324c2c98506b2 0x261e283897192e2 0x1b94391c7250e45)) (q (w 0x262e20284f89313 0x90412489010579 0x10cc28c498d8472 0x21b4295886e931f) (w 0x264e1d4865e9323 0x7324cac92f0dc1 0x40c3de49978406 0xc5415e49998f62))))) (q (q (q (q (w 0x1f5c1b187d09337 0x267e19183f4933b 0x16ea4d0c203039d 0x40c42949a389ce) (w 0x180c32849a59182 0x21341b1882c934f 0x40c470495f92be 0x1c6c38349a990ca)) (q (w 0x26ae15484710d96 0xfb24d6c0f70665 0xf241f949af8646 0x19f436649b1841a) (w 0x9ac1a746cd8552 0x9ac02f49b38782 0x26de1cb864c936b 0x16a62d487511239))) (q (q (w 0x215234dc73f0d35 0x26644dcc0fb01fa 0x26ee2af84fa9333 0x26f6416835b1095) (w 0x26f41b08355105d 0x26fe16282bc937b 0x15844e0c6090ca1 0x27160c080209387)) (q (w 0xcca4e3c55f136d 0x272e08489c9872e 0xcda4e6c265069d 0x89c42649cf8492) (w 0xc8c15249d190b2 0x8ec15049d38492 0x1d143a149d58472 0x14624ebc6e30e87)))) (q (q (q (w 0x1d4c39449d98b12 0x2776301862a93b7 0x16c24efc5f913a9 0x180c31649e18aae) (w 0x1b2e36582a893c7 0x2796107858f0b71 0x26da4f3c5370b69 0x125424249e98ab2)) (q (w 0x16e42dd84b50a6a 0x27b6124829e93d7 0x27be343870d0a11 0x3ec0be49f18e3a) (w 0x1f6c01049f38432 0x4f409987db8f9e 0x252c3f049f58272 0x252e4fa88111146))) (q (q (w 0x27de09d81310041 0x27e62fc83230545 0x27de45f89f710fd 0x27ee10c839107e9) (w 0x5d24fec99507c1 0xea419f49ff812e 0xea44fe833e9403 0x1aec3a286e293fb)) (q (w 0x281629c859a9407 0x281e0ea81cd096a 0x1e12504c4090b91 0x1c4c2834a0b83d6) (w 0x15c419f86d90d06 0x1d1438746838752 0xf8a507c755141b 0x141a508c1eb075a)))))) (q (q (q (q (q (w 0x1bea386c6870e1a 0x115437dc71f0e8a 0x1d1436a4a138b56 0x197c19f86d58eaa) (w 0x285e03a875a942b 0x1aea50cc3950579 0xe0c50c46bb8e8a 0x286e2b885069433)) (q (w 0x28760c2854f0a75 0xaf250fc3a907c5 0x197a1c2c3850732 0xdbc1eb43998ea2) (w 0x19ea510c1d5039e 0x1c94389467b8cfa 0xcca389c6d90cfb 0x4140db4a2381e6))) (q (q (w 0x15dc1da8a14944b 0x261e4c385a6944f 0xd0a4b8c9710b4d 0x47c49047138e26) (w 0x1bfe39286fe9243 0x16b2352c6850d49 0x19cc0064a298982 0x60c0e846738cea)) (q (w 0x28ae038815c8ceb 0x18ba516c2fd07c5 0x1dc3dd4a2f8982 0x1a143604a318f5e) (w 0x1a1634286da8d83 0x1bec22846db867e 0x9a415e4a338b5a 0x28de37d85ac946b)))) (q (q (q (w 0xaa2519c4cb1465 0x1dc22946c78d8e 0x1c0e38184709473 0xaf251dc37b0579) (w 0x14ea51ec3930702 0x180c2e34a3f830a 0x290e16683329483 0x6da37ec73d0df9)) (q (w 0x1cc3b24a458146 0x18342e34a4780ee 0x292e08e83449493 0x29360fe81f10f69) (w 0x19b6337866d0019 0xfaa337c3b51495 0x1c4c2854a4b8782 0x1af639e86bc949f))) (q (q (w 0x24f428546a18d42 0x1c43ba4937926e 0x2946090815c927b 0x1a7a490c1e51241) (w 0xe9c1a2469f8e8a 0x15c44b88a1a94a7 0x295e08f87d494ab 0x172252cc06d02bd)) (q (w 0x1dc0ae4a5b8826 0x1a1c369834294bb 0x6ca369c11d0d0f 0x2940684a5f8302) (w 0x6cc05189c494c3 0x271627a84f1036e 0x38a531c4130a01 0x299e07a8a658302))))) (q (q (q (q (w 0x34a3a9c7530d71 0xed44a84a69812a 0x29ae1d3833e92a3 0x1d543a2870f1435) (w 0x29b618283e48e1f 0xe7251dc3871475 0xc945344a6f859a 0x15f41d6865e94d3)) (q (w 0xfbc1878a3a94e3 0xb2c3254a7387e6 0x29d618883f28597 0x1d5253bc0b701a5) (w 0x146c27e47458e8a 0xfd4162833894f3 0x1dc038877094f7 0xe2c4878a3a94fb))) (q (q (w 0xdf41c682bc94ff 0x2a0618e82bc86fb 0xcc2541c31d07e9 0x11a2542c2af04aa) (w 0x24a42294a8789ce 0x2a2629b81929253 0x3fc0be80310669 0x2a361888a3a9517)) (q (w 0x16ea541c3871505 0x1caa547c55709b6 0xc744b0472b8e8a 0x1cb23a2c3ef07ea) (w 0x16242dc472d8e7a 0x13542c285b88e7b 0x1ca63a987289523 0x23b448a857d0fd5)))) (q (q (q (w 0x2a4e29e85008ea7 0xcd4199836b14dd 0x2a5617483f294df 0x2a5e1c38a3b12c2) (w 0xfbc1fa831b12c1 0x2a6e05b82fa9533 0x28ec54b8961061e 0x2a0254bca99070e)) (q (w 0xfbc1fa83b9077e 0x2a7649387409503 0xdc254fc3b90579 0x283c2844aa18306) (w 0x2a8e0c181b2941f 0x2a962f285e11191 0x26fa553c6030c95 0xe1c53d49bf85d6))) (q (q (w 0x2aa608184fc94f7 0x18ca555c3bd14e9 0x2b2556c5f309ce 0x19ec0064aaf893e) (w 0x2ac62bf85188cf7 0x28ea559c07508ad 0x2ad61fa83f3077e 0x34a55bc0b703a9)) (q (w 0xad41ce4ab98166 0x2af612883349577 0x172a521ca430669 0x1ba43734abf8c06) (w 0xd3c17881d48dcf 0x10842eb4ac1879e 0x15f45078a709587 0x2b1605c84be941f))))))) (q (q (q (q (q (q (w 0xcd427e840904a9 0x139c2f68466958f 0x8544b083f29593 0x2b362a984fa9597) (w 0xdfc15e83bf14e9 0xdfc15e4a75871e 0xcc27e4acf871e 0x2b4e1e0834e95a3)) (q (w 0x2b22354c6e90d51 0x154c4b44ad5886a 0x4a443e4ad78a52 0x2a345404ad98fd6) (w 0xe2c1994a8d956a 0xd41678254956b 0x8ec13d42cf8472 0x9de11d827684f7))) (q (q (w 0x110a312c6010c49 0xffc21d444387fe 0x10fe1ff843e8877 0x106221ec3ff0879) (w 0xff420a441987fa 0x105e1fe8416882b 0x9d24a9c52112a5 0x8ec13e42758476)) (q (w 0x9e611d827884fb 0x183a220c3ff0881 0x8e412a460f8bfe 0x94e11c825284ab) (w 0x2aa212bc23904ad 0x8e44df4adb8a3e 0x249607d8924937f 0x98a130c23704c1)))) (q (q (q (w 0xfe42014263846e 0x109e1fd84268807 0x185a214c3fb0851 0x17f430a46178bfa) (w 0x8fe11a823e8c2b 0x27ca4d9c1471365 0x20ac4fb49f386be 0x294e0948a5293ef)) (q (w 0x27aa165c3950595 0xae454249eb87fa 0x2a661088a98950b 0x2a5a49dc4811275) (w 0xff44e24a978422 0x2d600d80b4938b 0x3233cc6790019 0x19dc00646718ce2))) (q (q (w 0x19de36182a8801b 0xaa2361c6c50551 0x1c0423842a98d92 0x1b2638284708d8b) (w 0x11c2380c70708e1 0x1c9435144718e12 0x1a9e37486a68d47 0x1cc2349c6e90d25)) (q (w 0x1d3433b46e98e9a 0x1b163a686c48cef 0x19c2382c74f0e2d 0x1d3c36146718e9e) (w 0x1a5639f86948d87 0x1bb2359c73f0d65 0x1cfc37946ed8e7e 0x3639b800c8de7))))) (q (q (q (q (w 0x1b22154c7370551 0x1c6c34646c98e6e 0x1a4638d86908d1b 0x1bba34cc71b0d31) (w 0x1c6c37a46ef8e36 0x19e638d86788deb 0x1ada380c71b0e01 0x22dc01046b78dbe)) (q (w 0x11ee23d80208dbf 0x821fec3fd0041 0x22d401047079002 0xfde1fb80208e13) (w 0x821ffc3ff0041 0x1204010447588ea 0x1c5e41a80208903 0x8238dc8ab0041))) (q (q (w 0x227c01047259136 0x1cde44180208e63 0x8239fc8bb0041 0x228c010474d917e) (w 0x200643580208e9f 0x8241ac8af0041 0x229c01047958f2a 0x2146428802090d7)) (q (w 0x823b7c76f0041 0x7c24240218f72 0x1ee64028484803f 0x121200ac0150909) (w 0x208c3dc401b8036 0x1b7e41186de890b 0x1c22383c2330e0d 0x200c1fb47099042)))) (q (q (q (w 0x1ee61ab89b287ef 0x1c6a38bc7f10e2d 0x2024392471b9032 0x1cc640687308e4b) (w 0x1cfa39bc7fd0e6d 0x20ac3a6473f904e 0x1d3e408874e8e9b 0x20d2400c7f91001)) (q (w 0x1e243ca4805903a 0x208640a886a8f2b 0x1dba41ac7f510a1 0x1eb401047638ec6) (w 0x1dbe23b893a8043 0x2d2428c2051389 0x21c56a40b5801e 0x220e2f288c690d7))) (q (q (w 0x139c2f9840908d1 0x290c01882549137 0xe9c4a2489f866a 0x229e34283409147) (w 0x92419a48ab8eb2 0x22d64eb83e0915f 0x22de27385f908cd 0x22ee429842110b9)) (q (w 0x245245fc2470669 0x13542d8493b8cce 0x19424d9c58b128b 0xc6c54f49c58abe) (w 0x2a7e1fa83ef061e 0x2b3c18783bf07e5 0x100427f4a9f953e 0x2b7e28e84fc95bb)))))) (q (q (q (q (q (w 0x2b8617582f50195 0x2a14571c0390661 0xb2c17582bd150b 0x2b9655a83f507de) (w 0x2b9251bca3708ad 0x2a141994ae58716 0xc6c18782bc950b 0xa3403080d48637)) (q (w 0x2b9e13f823d059e 0x197a574c1170ce5 0x3cc3984aeb8ad6 0x2bbe074815e95db) (w 0x2bc61f88aa10635 0x2bce11b8235050d 0x38a50ec5911439 0x3cc0c08af58286))) (q (q (w 0x1f94108877895ef 0x2bee3a885a695f3 0x169a57ec1170681 0xd441984aff8ad6) (w 0xde415486dc9603 0x3600686968553 0x9521bcc53f15fd 0x102c19b8ae7058a)) (q (w 0x1d2c360827f09fa 0x126405646978a3a 0x2b9e01e84168dbb 0x2b9a57fc55f0c99) (w 0x9742eb4ae7892e 0x3dc08583f69607 0x157c08484fa960b 0x2c262ad898a960f)))) (q (q (q (w 0x1cda585c0e70cf1 0x2c3600a801b003e 0x244c00a801b0e99 0x28c04780d4961f) (w 0x2ae60418ab89623 0x32a589c3c907e1 0x21d258ac0b3014a 0xec432f4b178c82)) (q (w 0x2ba60908ae88763 0x263a58cc11d0681 0x1aa40de498f8292 0x2c764a3865e9637) (w 0x126458fc037082d 0x126608481b709fe 0x1462590c51d09f5 0xb8c3304b238b2a))) (q (q (w 0x2944b042df85be 0x2c9e072815e964b 0x1f7a594c2071625 0xfc2595c38b15fe) (w 0x192a596c60b12c2 0x23744b08b2f8c16 0x2cac57f83f1101a 0x1b143854b2b8716)) (q (w 0xd4419944cd899a 0x1c2e1e78a9a8d8b 0x1a140ae82810685 0xe843654a9b8d4a) (w 0x2cce2f6862e9663 0x3b2589c2111625 0x1242eb400d801a 0xe2c1c487c8966b))))) (q (q (q (q (w 0x2ce61c586c4966f 0x1d2a59ac0471669 0x2cf60ae8b3b8d4a 0x165e48a85970fd5) (w 0x1c0a59fc0770511 0xe2c1984b418986 0x39c2a14b4386a2 0x1c0c36486730e32)) (q (w 0x2d1e3058960968b 0x196a596cb2d0ca1 0xe8c4ba4b498bfa 0x2d3659d86449697) (w 0x196a5a7c07708a9 0x2d462ba85ab094e 0xff25a9c0d90019 0x132c22b4b55807a))) (q (q (w 0x2d6607b871a96af 0x1dc0728b21118d 0x9525adc15d02b2 0x147424c4b5d8c16) (w 0x2d7e1cb8b07040a 0xf8433c83750d95 0x24140af83a900d6 0x147427d863901ca)) (q (w 0x45c454881711fe 0xf825b0cb5b0242 0x3a40cc86791662 0x2d84463807702be) (w 0x4843f28b5f0f86 0x1a945ad811d022e 0x19143bc874b0dce 0x19ac18282ff0602)))) (q (q (q (w 0x14f4454881711fe 0x2d6e4b7888c9663 0x2cc629e8b171662 0x235a528c06314a1) (w 0x2bc2598c9031662 0xe5c578c651168e 0x1f0c44687e50ef2 0x7c40fe81e503f6)) (q (w 0x14f44818b3103b2 0x2552598c9011032 0xa41444b478a3a 0x23f40af825d16c3) (w 0x19e45b1c63d00d6 0x29444548817022e 0x205c47f86cb1536 0x2d7a5b2c6a50d82))) (q (q (w 0x240c3e187e50abe 0xf8454d8375023a 0x190443a8b650742 0xc0417f81fd11ae) (w 0x1d2c37383050ef2 0x23f25afc66b0c8a 0x2d8c33d4b658c7a 0x45c52888a9102e)) (q (w 0x131c21385d696c7 0x23f42b5825d08e2 0x1bdc31c863d120a 0x294445488ff16c6) (w 0x16b454d8427894a 0x1b044ed87230b4e 0x1d2c3a087490d4a 0x1c6a37bcb170c8a)))))))) (q (q (q (q (q (q (q (w 0x294600a801f0036 0x2a6e33286391209 0x7943e18b2b1205 0x2a6c37b81d903e2) (w 0x2cc45af888d05fa 0x2cae085873e8def 0x2cc635e87470c89 0x1a860af86a10519)) (q (w 0x29fa5afc6ff0e91 0x13fa5b1c38b104e 0xc9c5964b678212 0x202446687710fba) (w 0x8e45aa4b2d919e 0x275e4eb864496ab 0x14625b4c66b07ca 0x2db60898b6b8ace))) (q (q (w 0x2daa586c8931619 0x19ac44a4b6b8836 0x2dc62ba865e96df 0x15925b9c11d0685) (w 0x1d1a5bac4fd092a 0xe545974b778e5a 0x2de624a803e872b 0x13640e781a701a1)) (q (w 0x524059801b0b2a 0x2e426c80d096f7 0x186c21b84be96fb 0x2dfe2ca80b909b2) (w 0x2e063ae855f0efd 0x2c5a5c1c01f07fd 0xf8c31c89050752 0x7f4322874b0dce)))) (q (q (q (w 0x2e1637b888d0cd6 0x1a5a5c3c73b0c29 0x1c4463877915f2 0x5640ae80e500ee) (w 0x21d43a089db084e 0x1d2c36086a50c82 0x169c2bb88d70982 0xe2c4b7853d0b5a)) (q (w 0x1c8c31c89051206 0x109e54d86450e92 0x13ac5888ab90e35 0x206457889028d2f) (w 0x7ec3bc83891202 0x7c43e181e50fca 0x1c6a55cc42703b2 0x15342ae8b7b002a))) (q (q (w 0x2ae45bf88d71202 0x1dc145825d11fa 0x2c5c1938697118e 0x1f0c3f2877915ee) (w 0x7640f881e503f6 0x19143a586c1084e 0x109e37b8b851536 0x109e21385e116c9)) (q (w 0x1a5e17f83010d95 0x7c00a801b0e9d 0xf041f646f791d6 0x109c4724a9b86a2) (w 0x3dc5218ac6884f 0xe8c32f4ab992aa 0x24bc1a04ac79356 0x2bde1e4866295e3))))) (q (q (q (q (w 0x2be61c481090d89 0xa22588c54b0c99 0x97414447298e52 0x1ce639c8614962f) (w 0xfc2394c7290bad 0x2dee1938b658422 0x19ba369c6d30d39 0x24c608e815d1262)) (q (w 0x13ec27e8495082d 0x2e1600880f716ff 0x245257dcafb0cbd 0x2cba5c4c7eb0aee) (w 0x2d52597c2bd1432 0x5420b4b8b8036 0x27062ad89c0971b 0x1cba5c7c3a90681))) (q (q (w 0x15ac380472f8d0a 0x15ac3814b918aea 0x7c587456b8aea 0x26242d345759226) (w 0x1c8639085a49313 0x2a5c53982f71475 0xaf254bc2111532 0xcc218ec31d0622)) (q (w 0xe541de4a998472 0x2e4e18e83ec961f 0x2e56084810b0041 0x2e0e21584331705) (w 0x1b825cbc31301a1 0x3dc1ff4b9995e2 0x2e5607b8b949737 0x119a578c3a915e1)))) (q (q (q (w 0xf8a5cec08309d6 0x2e7e1d48af10dc2 0xcca5d0c0f709f9 0x1d4432d4ae395c6) (w 0x156c32447518b4e 0x2dc0684ba38c12 0x28f41994ba58626 0x4743f04ba78212)) (q (w 0x2e4e5428b929753 0x192c5718b5d0661 0x2d5e0398b5696bb 0x130c22784a90b55) (w 0x4741d383409757 0x2ebe24b8416975b 0x2ec61d2825f067d 0x2ece25384a30ba5))) (q (q (w 0x2ed6069802d01a1 0x1d225dbc30307c9 0x102412a4bb98e46 0x7ec26585aa9777) (w 0x34c01680ac977b 0x44c1a7402d81a2 0x2f0626785b8977f 0x12e42214bc38b1a)) (q (w 0x24c07f817c978b 0x29ee53d83bc978f 0x2a025e4c5530a01 0x10845094a7594ea) (w 0x177c31f88409427 0x2f364f885a69797 0xd3a5e7c05d069d 0xef41f74bd184de)))))) (q (q (q (q (q (w 0x177c4204bd39506 0x170412a4bd5906e 0x13c0be4bd7807a 0x102c5dd4bd982ee) (w 0x2f6e52182549777 0x29406a4bdd866a 0x181c12785c697bf 0x7ac2b985aa97c3)) (q (w 0x2f96260863097c7 0xd3a5f3c4210a19 0xe4457f4be984b2 0x2fb629e8afa97d7) (w 0x142408c81230cf5 0xd40654bef88e2 0x2fce20484f897e3 0x146c27d4bf58a4e))) (q (q (w 0x2fe6493850a97ef 0x19725fdc5530ca1 0x8a454f472b8e56 0x2ff60828abc953f) (w 0x142a5ffc237067d 0x1cc3b64c01824a 0xfec26084ed08a2 0xd744cf4c0387f2)) (q (w 0x301e4978740980b 0x302627c803b09f5 0x302e3db81850fb1 0x302a606c1fd02b1) (w 0x13ea605c1e503e2 0x37c1fb4c0f960a 0x304e1fd8c009823 0x198a60ac8a70e29)))) (q (q (q (w 0x4046084c178c42 0x20cc4e988a89823 0x11442ee85e500c2 0x11461fc83fb089e) (w 0x1e4a4e9c52912d1 0x147429588a11802 0x22a420488989833 0x30661fd8c189837)) (q (w 0x192460ec6031151 0x22e4610c537183f 0x2274607884e9847 0x309627685b6981f) (w 0x2532613c4e71131 0x26dc427494d87f6 0x9444544c298abe 0x64c1b6884f066e))) (q (q (w 0x305c5974c2b8022 0x213c616c8b31006 0xe7c61583f7030e 0x30a41d488bd1822) (w 0x307a615c89d1172 0x30be459801f0ab6 0x157c1cb8a4507ed 0x7fc3db876d0302)) (q (w 0x14f460f4a4583ee 0x7044278a45130e 0x304445c8c2b0ace 0x70633583fb113a) (w 0x6724c3c0c103a9 0x1a3434c80a101d6 0x22c43ff8697060a 0x16235800b000a))))) (q (q (q (q (w 0x1441983610665 0x157c3db8375109e 0xdcc161864d0a7a 0x1b9c35383e107c6) (w 0x19ac0a9817f0e96 0x92419c40059822 0x18dc45640a186c2 0xd8445740eb8bc2)) (q (w 0x213c45480eb1066 0x304433580050c8a 0x286c2b8867e800b 0x1444e419d87f6) (w 0x7040ce88bd000b 0x291442741c18cd6 0x227460881c103b2 0x22e44348c231102))) (q (q (w 0x4a458d87148383 0xe9c0f5894d0ae6 0x21a40bf81c10fb2 0x1a4436841c19102) (w 0x30c14180b1060e 0x16ac32282c305ba 0xf841f1833f037e 0x1a14354871d0e82)) (q (w 0x11b438a89270dce 0x7ac1d3866b0012 0x22a4124829c8d1b 0x213c2ee825906c2) (w 0x1eda348c645067e 0x34c361819f06ea 0x2c404a868f019e 0x16ac26080c30eda)))) (q (q (q (w 0x11b434887490e46 0x1a1400488b10ffe 0x2bc1f082c305fa 0x5fc35481bf05c2) (w 0xe9c33586e707c6 0x150c2d340c383d6 0xa0c32287490e46 0x1c143618375067e)) (q (w 0x20cc18280b10d1e 0x6fc16182e10186 0x1a1435483e107c6 0x22c43ff846d0dce) (w 0x5fc237846b0012 0x2c60f583a70cd6 0x14f4061cc1f1171 0x19ac05887270b4e))) (q (q (w 0x1445c40b183d6 0x7ac0588577117a 0x220445287d9074e 0x4b434d86c6800b) (w 0xd045d882c306ea 0x1b9c34283e107c6 0x22b42ef86450e96 0x7c2ca8519086e)) (q (w 0x10243db83f71132 0x303c58384950826 0x2274427851f15b6 0x1ffc45988b91152) (w 0x54c00580091162 0x228409c81b90cd6 0x5d428f889c8013 0x6041fb80f90116))))))) (q (q (q (q (q (q (w 0x7dc0ff87b70eda 0x22f2005c13903b2 0x2c00483a90c72 0x228444088a5000a) (w 0x308c43488a50382 0x265af8452800b 0x142948969109d 0x162c331400b913a)) (q (w 0x7c1b780b18c3e 0x2272096c18f0322 0x4b20cfc8b90aa6 0xfda096c5590aae) (w 0x22e20dfc01f002a 0x2274002800b0aa6 0xdb41c48192800b 0x70612488a88017))) (q (q (w 0xd7c199838b1171 0x132c51b42e19822 0xfec2f2845288d7 0x18f4456446d87f2) (w 0x1a3e41985e108df 0x5e2348c3910ca1 0xfec58146998136 0x1a9e4b788b88d37)) (q (w 0x1444e82e1109d 0x9241ae8338800b 0x11b45af864485c3 0x1912236c0770bca) (w 0xe2c55346d1850a 0x1ffe45488b90e0b 0x261a458c40909f9 0x163c33149878b1a)))) (q (q (q (w 0x187c2cc8662946f 0x27061b689c0948b 0x309a3ffc7ff109d 0x7041b44b039806) (w 0xe5c583c333066e 0xdb43264b1b81be 0x30b2096c191025a 0x163c5d8cb2f07a6)) (q (w 0x22f4452812d030e 0x22cc40186670cd6 0x22cc4018bb0825b 0x6441b68b069763) (w 0xdcc5834c0381be 0x30b2583c88107c2 0xea445e8c2f0b32 0x1732607c187073e))) (q (q (w 0x2902608c8990812 0x17743478c1f8492 0x1d0c60086451142 0x2c1c37086e3124e) (w 0x300c454889d181e 0x2c6c3db81ef025a 0x143c98c2307f6 0x22e43ff888110d2)) (q (w 0xda2096c84f01be 0x2c1e1998337048e 0x2c1a58dcc290f6d 0xdb44278b07960a) (w 0x227461181970326 0x143ff812d07ee 0x1645c889d1636 0x28ca096c5531811))))) (q (q (q (q (w 0x28ce1fc83fb00e6 0x5da58dc4d70b71 0x126c3254c03844e 0x82c4ff4c0f8c9a) (w 0x82c04a817293ff 0xfec0f889369847 0x125427e4937824a 0x2dd427d4c2789f6)) (q (w 0x30ae30e862e96eb 0xf82616c61f0cc5 0xc141f14c2f9732 0x30ce2aa84fa9863) (w 0x143a61ac6e11231 0x1544280450f824a 0x30e621c8518986f 0x13842dd4c3b8292))) (q (q (w 0x30fe10485b4987b 0x572620c5530c91 0x14e44f34c4380e6 0x311620485c493cf) (w 0x672623c25d0d05 0xc94319419d8752 0x2141b182a29893 0x2b7e2048ade9897)) (q (w 0x26ea626c51d1611 0x313e28f89bb81fa 0x25a4325836d1511 0x22a44278c4f0c06) (w 0x227400b851f1172 0x270400d4a89800a 0x5c29c85990326 0x192c1b68bb09383)))) (q (q (q (w 0x22f44e386031382 0x676459866b033a 0x674440835f1569 0x22e4454884f0206) (w 0x14dc3264bb1913a 0x2fac0c6818f06da 0x1ffc4404c519172 0x15cc4a6868d0fff)) (q (w 0x2a244508bb10fb2 0x5fe434800502fe 0xb82346c7410c89 0xb8645c88a90716) (w 0xf2400d89c11859 0x22e429b855b0abe 0x199462886a7117a 0x1142353c0171166))) (q (q (w 0x11462658bbd0df6 0x6341b6836f07d9 0x424228876d152e 0x20cc1ae82e10646) (w 0x1146459880308da 0x13d651d84f50665 0x1741338463173a 0x200c2fc89f909d6)) (q (w 0x1bee044835d1166 0x1774219897d1151 0x304c60c86451142 0x1c7438f89270e86) (w 0x119c27a8462929b 0x17e44fc805d04ce 0x7ec4a685ab0982 0xd7404486fb0eda)))))) (q (q (q (q (q (w 0x114444c88b31006 0x293a27ac0170d4e 0x247c49387410da2 0x1b461fd81251826) (w 0x1b44450851d09f1 0xfc237dc5a70a7a 0xc6c04180cb164a 0x1edc3b680b30306)) (q (w 0x7c40fd87d90016 0x200c0ec81e51816 0x22c248fc0171166 0x14743528061164e) (w 0x1bec4508727129a 0x22a4204891f0da2 0x114444c84f51066 0x169a228c0170d4e))) (q (q (w 0x114442744f583ca 0x28cc3b644518f26 0x75428e82111132 0xdbc21c80bf0a32) (w 0x14dc2ad81930036 0x1edc0f8896f0a7a 0x2bfc0a480171166 0x18e445e85770fb2)) (q (w 0x213c45c85670716 0x20cc07282e08da3 0x19143db80eb126e 0x1d0445c884f17d6) (w 0x304c2b88927117a 0x213a075c6d11142 0x1e4c22880eb0d4e 0x157c44e40eb913a)))) (q (q (q (w 0x13fc24b801a85c3 0x68c0ca889d0b2a 0xb84326864906da 0x65629c80171166) (w 0x16541b68c0f0035 0x14e40ca818f0326 0x2d20cac0171166 0x20cc040832509b2)) (q (w 0x8c428e889908da 0x10e405f81d50a32 0x6c0a482af06de 0x126c0c781930ac6) (w 0x22cc326864b0a6e 0x19ac3c9859f002e 0x30840c941a39102 0x5c0d182e186da))) (q (q (w 0x5fc07588b9032a 0x22720cac00510d2 0x22e40ca81a39852 0x228c0ce87d8832b) (w 0x1a14454889d109e 0x6544508c130e2a 0x1e4c07588811172 0x3ae434800502fe)) (q (w 0x5c2a982e10c99 0x227407588a5000a 0x16244c740058346 0x5fe2ef846e81d7) (w 0xf82002c0051171 0x18d20cac3a703c6 0xe2c602419d8646 0xb8620485008347))))) (q (q (q (q (w 0x114609980ef01c5 0x30a0dfc01b037d 0x22cc0df446f833e 0x126e09e8c38837f) (w 0xf7a353c57f0a75 0x160429d46d18752 0x12c425986628edb 0x247e216845e8f6f)) (q (w 0x227a49bc9db0bad 0x19a433f494d8136 0x246a33fc5710752 0xe5c4d3497d8ae2) (w 0x28ce1cb8aa69383 0x18ca544caa71151 0x11b444c4b2589a2 0x2c9e2fa85f31066))) (q (q (w 0x2e764348c1912a9 0x22a45d8c4130b99 0x1d0c60e86450bba 0x22f41d483e10dc6) (w 0x2c1c1b988b90c72 0x91c0fe83d902a6 0x1ffc335846d1066 0x249c5ce889910d2)) (q (w 0x2c1e23788a5113a 0x2ec25cec5dd0c89 0x22e44548247183a 0x1d0432285dd0d1e) (w 0x22943ff866b160e 0xcda583c89d08de 0x19141b9868f0382 0x21a43708741032a)))) (q (q (q (w 0x65623788a50cd6 0x1f640ca892f1759 0x2c1458383f715ea 0x22743ff8869000a) (w 0x263c2b386fa832b 0x11b444c8c190812 0x7f4335889d10d2 0x70623788a50ffe)) (q (w 0x70441982490b8d 0x22a43ec8603164e 0x1d243918bad1172 0x22943ff866b10d2) (w 0x249c497819508de 0x9240bf8c10832b 0x180c347817f8bba 0x65432288b91152))) (q (q (w 0x11bc45287ff0cd6 0x311444c4195913a 0x180c0bf883308da 0x19142ee88b91152) (w 0x1ffc33581950e82 0x5fe44e846f114a 0x2864419830d13d9 0x19145538061050a)) (q (w 0x1d0412c8b2702ba 0x293c45c88a90d4a 0x304c0928715124e 0x200c1fd817f1142) (w 0x7f433588691166 0x213c23788a50ffe 0x17cc204845e82ff 0x213a0cac42b09a2))))))))) (q (q (q (q (q (q (q (q (w 0x7060bf879315b6 0x20ca347c6230c59 0xed41248a1504ba 0x18f43ec85c7115a) (w 0x4f428c85670b2a 0x200c427845108f6 0x5fc3c9800510d2 0x1631c88bd0c06)) (q (w 0x22b43a089db0d35 0x17d42f386451066 0x18aa34dc8690bba 0x1a6c00284b7095e) (w 0x147c30181c10826 0x152c0df817f0f26 0x9fc2fd40058ab6 0x1600288a882ff))) (q (q (w 0x18aa0e0c69b1151 0x113c45e84c10c3e 0x1d2449386ff1436 0xfe41fd86450e82) (w 0x22a4301846f114a 0x171c124884e87f3 0x180c1fc85e51066 0x22a21fcc1c11152)) (q (w 0x7041fc88991302 0xfe60fb83e08383 0x6fc00281c11141 0x1645c855b0a96) (w 0x18c20e0c5730b4d 0xc441e3869b8f6e 0x22cc4018647159e 0x156c0df8a890c3e)))) (q (q (q (w 0x220445e88b90a96 0x2294002866b0cca 0x16061889d08de 0x13ea061c20d07dd) (w 0x22f20dfc1030a3e 0x142b883c78c76 0x1433283c688df 0x1f6631f88ac8df7)) (q (w 0x5ea3ffc0f11161 0x213a401c13b010e 0x2da2434c89d1552 0x18fc00248b383fe) (w 0x2a26493868c93db 0xfec544846f0a0d 0x229445086fb0bbe 0x11be44e85290a3e))) (q (q (w 0x11bc44c852b1139 0x11be4f688ad10d2 0x13e237dc09b08d1 0x40c19a48698aa6) (w 0x67e0cf89d2915b 0x27b6019803b02f1 0x2a2600285df0fb1 0xf1e0028667078d)) (q (w 0x22820cfc19f109d 0x18ec45e8a1b0c82 0x1d04493819f114a 0xf1c00283fb0c8a) (w 0xf1e0818b38833f 0x22e40cf8881109e 0x2a2460d419f800a 0xcd20cfc19f08de))))) (q (q (q (q (w 0x5ea237c24901de 0x25340bc48818136 0x67e0cf889c929b 0x2264419860312c9) (w 0x25962ee85df0bc2 0x22945818b2713b9 0x184431d88bd0ae2 0x276c37f85070ba6)) (q (w 0x19143a08749124e 0x22e4454889d12ca 0x22840cf879307f6 0xcca452c005109e) (w 0x22943ec496586a6 0x190400248a5800a 0xd4c45748a5914a 0x67c23687929513))) (q (q (w 0x5400f873088db 0x2a8257ac8dd0036 0xaf451e8b03879a 0x1cc2582c31f0626) (w 0xcc2583c0ef01fe 0xc244cd4b278492 0x9a418682a29337 0x12dc0298442975b)) (q (w 0x10f25d8c45f08d2 0x94a602c5db0c7a 0x17141668c0b807a 0x304e1cb87b49823) (w 0x306615282e90541 0x174c2eb82e504c1 0x2b162698ac484c3 0x193a505c1fd1415)))) (q (q (q (w 0x7c3ca4c1b870a 0x30763d180150036 0x64a610c0f701c5 0x136c00d436f86de) (w 0x4941a04c29899e 0xaf261cc92f185b 0x192416a8c5186d6 0x19ac2d342d58c9a)) (q (w 0xe4017829a98a7 0x315e1b781ce98ab 0x316604d852b02f9 0x316e26581e90b55) (w 0x14224c5c5511315 0x1d5c5384c5d8ae2 0x2a2440b47578cfa 0x31862f087ef18bf))) (q (q (w 0x4c438380ff1579 0x4143834c638276 0x7bc3e687ab028e 0xa6a632c0dd03c6) (w 0x10844904c67858e 0x15dc2d3492180ee 0x31ae11b8ac298d3 0x2cfe11a8237167d)) (q (w 0x201c59f85f50fdd 0x1d2c36085dd0be6 0x31be08588be98db 0x1ec30b86e90d11) (w 0x17542eb83050956 0x1ba62fa881680f7 0x169c638c53d09fd 0x1d2440787230ae2)))))) (q (q (q (q (q (w 0x7dc5eb864515b6 0x22b43d587fb1486 0x202c4e583c70206 0x1ba441285dd0cca) (w 0x20a2374c78706aa 0x1ba63748c738c76 0x1914636cc6d102d 0x1ba431d88290cca)) (q (w 0x16fc5fd46e98bba 0x1e1a2dfc80b102e 0xa240388a75044e 0x2a7c3b08235046e) (w 0x2d0a63ac81f0466 0x204c412838b0b7e 0x2b5c40545bf8dd2 0x199c5ce8c6d0f0e))) (q (q (w 0x204c412863b1052 0x16fe2df87fb0dd2 0x22fa374c66718e5 0x202a636c35301fe) (w 0xbc1504c778206 0x199c507402f848e 0x31e419187fa98f3 0x13c0a382a30f9a)) (q (w 0x3741a6802f0e0e 0x20a41a985bf0226 0xbe320880f0c76 0x209263dc249102d) (w 0x31f640f82331432 0xa7263fc3530662 0x31fc132834f05d6 0xbe01783530b7e)))) (q (q (q (w 0xba63cc11f18f1 0x2092017cc5f18f6 0x318c40b4c5f9672 0x1844385876098c7) (w 0x2bcc2ea82fd060a 0x1d2c3a086c113b6 0x1e1c63c86450f9a 0x317c3fd866718c6)) (q (w 0xbc3f78237069e 0x1904407863b1052 0x1c2e31f881b18c2 0x18bc23185c3059d) (w 0x106c3b084eb019e 0x175c1828061100e 0x276c5798289167e 0x19143a587410d82))) (q (q (w 0x1fbc11a82370cce 0xb3c62f87fa859f 0xb3e630802f0b7e 0x33c3178035155d) (w 0x1d840b984eb042e 0x31ac1828061100e 0x1b044ed8af30512 0x199c322874b0e82)) (q (w 0xb3c3c38c5f0ff6 0xbcc17882e9069a 0x1fbc2df8235046e 0x20a419a82ab005e) (w 0x3184320880f0c76 0xf82167c63f1036 0x272437387ab03ba 0x199c32288250e96))))) (q (q (q (q (w 0xefc1e787fb0f9a 0x3184167870b073e 0xccc414881b06e6 0x2552167c63b0c7e) (w 0x31ac03d434d8a56 0x191203dcaf30512 0x1d2428485d50caa 0x1a74351892713b6)) (q (w 0x2a3232ac23702b2 0x31943fd881f0466 0x394089865503b2 0x18fc40d85e1059e) (w 0x18ec414802f0fde 0x1f32385c641101e 0xefc1e787fb18f2 0x18ec414870b069e))) (q (q (w 0x17a385c641101e 0x2abe2eb80610836 0xb3c3858c770f0d 0x317e07b87068e17) (w 0x1c2c137880b0216 0x2abc0af42cf859e 0x1d0405e86a513b6 0x19143e681130e96)) (q (w 0x8dc3338c790caa 0x1c1c0f7826f18e6 0x42c08480f70f56 0x1e1c07283510ff6) (w 0x1fbc2f082cf06aa 0x206a32ac80b005e 0x195632a87078c7e 0x1cd2385c641101d)))) (q (q (q (w 0x13ac31946f38de6 0x195438547358ec2 0x1c2e5988b3e8cab 0x2abe40b86031049) (w 0xbf418286110e69 0x1b044ed8af30baa 0x201c11b874b0e82 0x16fc630870b0c8a)) (q (w 0x1e1c32a802f0fde 0xd443fd86e906aa 0x202a167c707059e 0x16fc32ac8251302) (w 0x1fbc2f28807102e 0x31dc3624707805e 0xb3c40f82331476 0x1fec18287349303))) (q (q (w 0x175440386111302 0x18fc407881b18d6 0x1d044ed85bf0c82 0x1d2c3608af305fa) (w 0x1fbc38382370c8a 0x13ac31a4735805e 0x201c57982fd0b7e 0x1e1c03887610e16)) (q (w 0x1d2c36082890e6a 0x1c1c11a82370c8a 0x16fe557802f0fde 0xcca167c2cf18f9) (w 0x1c2e167835518ee 0x1cd62df866518e5 0x1a8c4c0c07102bd 0x2a7c35f81d90ec2))))))) (q (q (q (q (q (q (w 0x199c3fd8c751502 0x1cd4409863b1052 0x207c119833301ca 0x1e1c16785bf0e0e) (w 0x1c2c412802f0fde 0xb3e37485be805f 0xb3c3fd8351005d 0xb3e31c8828805f)) (q (w 0x16fe5578c411015 0x1fbc2f0863d1035 0x1c1e2a981be8dd3 0x1c2e2ee8c1f102d) (w 0x175239aca01059d 0x1fba540c6d70e5a 0x2ffa54fc70b0bca 0x1c4c2844c1f873e))) (q (q (w 0x109c38283688e27 0x16fc409802f04fe 0x1a1439a4c618f0e 0x1fec33586450e96) (w 0x203c63087ef06ba 0x204c01787f7046e 0x17ac3f747358b7e 0x1af42108b3f1036)) (q (w 0xd0c36b8a4f102e 0x1fdc11b8735024a 0x1b5e2ee8787005e 0x1b5c40385f3102d) (w 0xbf45b287608daf 0x1b041448af300e2 0x8d411b86450e96 0xe2c1ae87ef0dd2)))) (q (q (q (w 0x1fdc1cf83a90ff6 0x19944078787005e 0x317a374c5bf1026 0x14745a388b1131e) (w 0x197c40588170ace 0x1d643228a9f100e 0x2ffc49786850e82 0x203c01787f70dd2)) (q (w 0x1ba62df88130cca 0x19943748a270f99 0x204c01787f7046e 0xb3e40782cf0b7e) (w 0x118c2608c710b59 0x5640ae80e500c2 0x10244e387ab03e2 0x300440588170836))) (q (q (w 0x204c3228a9f100e 0x19f435186d70b7e 0x24bc3a086d90e46 0x1e1c16781250686) (w 0xb3e11b802f0fee 0x1fec1c58aaf0c95 0x16fc40982cf0cd6 0x201c32a8816859f)) (q (w 0x195632285dd153e 0x204c335892f0e82 0x178403d46d78b7e 0x276c31b881b00f7) (w 0x19543a587410d82 0x28044148639101e 0x1fbc3fd866b0dae 0xb3c0a9836106be))))) (q (q (q (q (w 0x8d40038003046e 0x1fdc2df8813054e 0x8dc03d42cf805e 0xa9c11a80070006) (w 0x1d044ed874b0d82 0x25cc0ff87608007 0x18aa003c4c109d6 0x201c2fc8007155e)) (q (w 0x175c63586110a0a 0x1d044ed82370baa 0x1fbc38587490e46 0x18e440781250006) (w 0xd0c41485bf1026 0xbc3fb874b0d0a 0xc8c5c94003846e 0x8cc1c583ed154e))) (q (q (w 0x1952003c2cf103e 0x1c3fd80030cd6 0xe2df8813073e 0x207c1198b0f000d) (w 0x19546038bfe80f7 0x16fc409866b0006 0x1fdc414807b0ff6 0x18dc40d4003805e)) (q (w 0x1952001c8290006 0x16fc40980030cca 0x8ce11b8a0080f7 0x8cc3fd8c1f000d) (w 0x1fdc03d874b0d0a 0x198a001c003005e 0x1b5432e40078ace 0xdec593402f8752)))) (q (q (q (w 0x2aac51d407b86ba 0x2092119cbd31506 0x102427f40038006 0x8de30f8b24846b) (w 0x30a153c52d1345 0xc2c53b40c386c6 0x16ea282c095059f 0xeb41f045bf8962)) (q (w 0x122c2a146558cce 0x15c40fe8c528dab 0x139c29385ba8daf 0x1c2e26089728dd3) (w 0x5f239ac1130a11 0x18923b0c3630122 0x1e1e31686350966 0x1eae11284ed0b71))) (q (q (w 0x1fca3e6c3911385 0x67c3c940038006 0x3ae29080ea833f 0x2fca3c9c103160d) (w 0x14ac3ff47ef8a3a 0x1fde293889a8fe7 0x21aa3fdc353117d 0xc9c58947ff8a5a)) (q (w 0x202e2f78bac900f 0x11ba0cac51d0329 0x152c3b7446f86c2 0x203e2938acc8edf) (w 0x2a32409c01d1571 0x17945e5481786a2 0x1d5e33387569037 0x2d0a40fc5e111f9)))))) (q (q (q (q (q (w 0x3a458548258482 0x15644e048298006 0x226e00f8b8a90d7 0x1e5a45fcaa517a9) (w 0xd0a4d1ca7d142e 0x2a9c21349c184ba 0x125e24b8650942f 0x142a513c4e90b75)) (q (w 0x56251dc4210232 0xb8c2ea4a7d927e 0xf42e08416951b 0x1c363868740953f) (w 0x2942555c12502b5 0x149c2d84a519202 0x18ec48a4aaf89ce 0x1422579c87d1573))) (q (q (w 0x4cc3a64b078232 0x3c0884b0b827a 0x10842854b13802e 0x2cfe0858b9a964b) (w 0x7540eb82030325 0x2e2e093834296cb 0x22b2160c2c1047d 0x13fa5c9c10317b6)) (q (w 0x15cc4774b9b882e 0x15c43f64bad8aee 0x24525d6cbad0fc2 0xe2c4814bcb8cca) (w 0x2f4e1af8103115e 0x17a5eac103115d 0x2f6e17c86230876 0x23943f281291799)))) (q (q (q (w 0x2f4c1994bf390ea 0x14225e9c35f0206 0x301e0948bff8afa 0xd7c60fc1030665) (w 0x16fe2df85b498bf 0x31861e08357069d 0x2eda631c51b10d1 0xb4c6284bb783f2)) (q (w 0x26840d881b305ea 0x22bc5c249a183a2 0x14c28c4c5181ee 0x15e432d4c65809e) (w 0x31ae10981ce8af3 0x5725ffc11f17fd 0x169a638c11f03c6 0x19b2245c5ab0916))) (q (q (w 0xc338466d8006 0x19ee001867a8ce3 0x19e2339c0030ce5 0xc36546798006) (w 0x1b3600186cc8d97 0x19da363c0030d8d 0xc36146778006 0x2b1e0018ac68d87)) (q (w 0x1a5a4d5c0031355 0xc15446978006 0x2d160018b448553 0x2d4a006c0030019) (w 0xc5744b538006 0xe0018bee95d3 0x2fbe17e84c10c69 0x1ad633c86b504c5))))) (q (q (q (q (w 0x1b54364c6c90e31 0x1c662f98a088dab 0x6f606c80db0379 0xc0e26683031355) (w 0x1dfa517c2fd145d 0x1a22639c8cf0996 0x1aba344c07d0cda 0x15c43304c758cf2)) (q (w 0x5400d882098ef 0x18aa63dc8f7003e 0x1a5a63ec60909ba 0x31fe1f083e50742) (w 0xe2c640caa70f3d 0x125e24a84969907 0x321615180310539 0x321e11385230b75))) (q (q (w 0x176c51ac23b1469 0x18f421f85189913 0x15ec20e85069917 0x15ee08f8a7c883b) (w 0x1c0a646c3530661 0x1852647c56f0ad2 0xd5455e4c9185c6 0xb5c0554c9381fe)) (q (w 0x325629585008157 0x31ba64bc40b0202 0x17fc3254c6f86a6 0x17fc2f48c449933) (w 0x3276029843c9937 0x1d2a64fc0771199 0x328632286db8db6 0x328e0bd80dd02f9)))) (q (q (q (w 0x3112652c25d067d 0x256c4304ca78bfe 0x572654c5ff121e 0x97414541e183c2) (w 0x243c5b18c989957 0x4943434cad856e 0x32c63668b86995f 0x11e446e8ca714a1)) (q (w 0x171223cc48308fe 0x1422605c5c71816 0x106c2834cb3824e 0x4cc0788178996b) (w 0x32e6276862a996f 0x15c5104cbb91ee 0x180465c4cbd80b6 0xac41948cb98bfe))) (q (q (w 0x240265fcca9056e 0x11fc21e845b0b8a 0x7ac3f4445b8bfe 0x1d5c2864cc187c6) (w 0x14c45b287e90252 0x5c21a805b00ae 0x23ac2cd845b0ae2 0x18f4489887b07ae)) (q (w 0xaec20d86370c7e 0x224c15b848308fe 0x116e65f88f71952 0x1d5e09481eb173d) (w 0x75e0eb82050325 0x1d5c3f48b6583aa 0x166c00b805900aa 0x21ec1eb827511d6)))))))) (q (q (q (q (q (q (q (w 0x18dc31f863d1226 0x11fc15d86010bb6 0x23dc33582fd0906 0xadc1588329197e) (w 0x32f2661cca91126 0x5c02d805703ae 0xadc15d83d70906 0x2e7c09287a280b7)) (q (w 0x224c17e81d90416 0x37c1ff41d79952 0x4945cf403b8076 0x19fc2864b9f83fa) (w 0xec4ff4cbd8ae2 0x11a465e811303a2 0x75c5cf87a3012e 0x1fa402d8c0509d6))) (q (q (w 0x1a0c3ab859b04b2 0x11fc41186010a06 0x23dc33582fd0906 0x224c1588329197e) (w 0x244c661845b0836 0xadc15d83d710f6 0x18f4475405b9952 0x251c4ba405b80b6)) (q (w 0x116e1f186e103af 0x16e31b863f00b5 0xf941b98c99121d 0x1a0e654889305fa) (w 0x1b423abc3551725 0x15542db46d18cce 0x16c2f389009047 0x1df25c9c5ef00b7)))) (q (q (q (w 0x30160ff8b9f864a 0xadc480898d0b8d 0x21844c6c5ff0576 0x16e5c9805b197f) (w 0x30025c9c3a90db5 0x332661c741124e 0x30141f14cc5815a 0x240465388cc980b)) (q (w 0x249c48d4ca78bbe 0x33261d687e8998f 0x1a14665c25d1401 0x180465d4ccd8e96) (w 0xadc15883290bfe 0x2d9265dcca9197e 0x332c43d4b65873e 0x19143a586850c82))) (q (q (w 0x16c48388450bc2 0x32a44498667197e 0x332c4be88ea9997 0x23343228741124e) (w 0x17843338cbb08f2 0x16c4838ca91126 0x33024beccbf108a 0x224c17e839f07a2)) (q (w 0x18ec48943d19952 0x24024bec97d1977 0xcfa660c5ff0b8e 0x333e43d8ccb873e) (w 0x1b04143823d1981 0x191443d874b04ba 0x21142f082fd12fa 0x23dc335805b120e))))) (q (q (q (q (w 0xac465f83291972 0x25f66548893056e 0x1096212812b0a15 0x23aa5d9cbb30999) (w 0x9746674cb99236 0x16c48383d110f6 0x19143a586850dce 0xf4665488930cd6)) (q (w 0x198c31c85671971 0x7f41f14cb98c02 0x249c1e88cb89983 0x224c33586450e82) (w 0x177402d89071952 0x17cc48043d192fa 0xf464be83d1119a 0xf4442285f912f9))) (q (q (w 0x16c65c8906999f 0x19ac3228741124e 0x301265ccca91126 0x1d2c3738cb9073e) (w 0x19ac66788cd0c8a 0x1774654889305fa 0xf464be83d1108a 0x25aa602c1291259)) (q (w 0x23744878cb98aa6 0xf4648083d111ee 0x2402667c3730da1 0x1912668c97d0bea) (w 0x199c4be85dd1726 0x32a444983d11226 0x241c668884504ba 0x97436d4b9380b6)))) (q (q (q (w 0x335603b828c99a7 0x2e4e5c9864110f5 0xdcc199810311b9 0x224c33382fd07be) (w 0x335e1e889131952 0x335a66cc7430c89 0x199c4be85dd13ae 0xf444898ca91126)) (q (w 0xa342f98c9e99af 0x2b8c422823d04aa 0x7e41b98b9f0662 0x1b9c36083e307be) (w 0x335c3d186450e96 0xbf4158834f073e 0x224c333897d0bba 0x2e7e1e889131952))) (q (q (w 0x1f1c1cb8bfd1205 0x2b8c1b983e503de 0x51c0a086e70dbe 0x31e432287e90e96) (w 0x25f42ee82fd0f46 0x244c65488930cce 0x2e7c5c988eb07a2 0x335c09b8cc897fb)) (q (w 0x244c654889317fa 0x3325cfcb9f07a2 0x7bc3414bfd8146 0x1774322874b0dce) (w 0x32a4449866712fa 0x2332341c3d11226 0x208c37485671236 0x16c48388dd0aaa)))))) (q (q (q (q (q (w 0x19143a089270c52 0x1a0c3e386670bba 0x31e43f4821312fa 0x23ac1e889130f46) (w 0x32a419488931726 0x1b7a314c2b70562 0x2cc0648373144a 0x7545b4853d0302)) (q (w 0x166c0fe86d703a2 0x1f1c314820511ee 0x1c8c1a383490d06 0x31e432287e90e92) (w 0xa641aa83290f46 0x11fc15b82b1173e 0x25f42ee82fd0906 0x244c65488930cce))) (q (q (w 0x21845c988eb07a2 0xa661cf8bbe8193 0x21141a3cccd0c89 0x1774064887b19a2) (w 0x199c02d890712fa 0xf444898ca91126 0x14414782788193 0xf463208276851f)) (q (w 0x1914314c9370e81 0x96465488930cd6 0x241c21085df0192 0x3104487468380b6) (w 0x18e4475868311ee 0x2b0a341c8cd0bfe 0x1d044ed80c904b2 0x1a0c48986670c8a)))) (q (q (q (w 0x23342ef8ca91126 0x21ea36fc05b120e 0x224c06482591402 0x19043a586851952) (w 0x32a444986670c8a 0x16c48388cd0bbe 0x1b7c47586831226 0x118420489008d07)) (q (w 0xac419484eb051e 0xadc341827900ba 0x1b7e02d8ca90192 0x7f43f48b6508b5) (w 0x166c3d185711422 0x1b7c293852b11ee 0x120c23f82bb0ca6 0x224c158832905fa))) (q (q (w 0x15402c80171952 0x1a0c1e888eb04f2 0x1d2c37382b70192 0x241c42285e10c8a) (w 0x1fdc480405580b6 0x1a0c02d80c9051e 0x15465d4059856e 0xadc02d80c904ee)) (q (w 0x19ac02c88f680ab 0x156654889300aa 0x1a0a02cc6cd0e75 0x32402a829108f2) (w 0x22ac330405591ba 0x16e2b881250752 0x15c465e85d11429 0x16e09283a900b6))))) (q (q (q (q (w 0x2a4a064c98907c9 0x280c14642798802 0xa4602b843e851f 0x143a158cca91125) (w 0x263442242b78ae2 0xf460158b528577 0x1df223cc14114cd 0x7f40fc88f709da)) (q (w 0x115c24685ac88ff 0x310446e4483898e 0x1922246c5ff121e 0x1d2439185ad0a7a) (w 0x123447b866b0c8a 0x18c42ee84c108fe 0x1542ff86010c5a 0xac648787a30562))) (q (q (w 0x240223fc3a30cb9 0x1dc22b450f9936 0x464091867a8d07 0x1b7e5ce8cbe8d9b) (w 0xd0a39dc35707e5 0x1ac2022c125008a 0x1b2a358c2630d86 0x1cea3d1c3ab0746)) (q (w 0x143c466473b8782 0x1fa60838a628a1f 0x22da246c48d11ed 0x179415d487b8136) (w 0x7fc3be42bb8bba 0x123426084eb12e6 0x129e25389aa8efb 0x14f43e381f70b59)))) (q (q (q (w 0x326432484c1072e 0x1542ff86010c62 0x19143a4872310c2 0x2cca3e3c48d0cd6) (w 0x1542ff86010efa 0x224c3e3890e80ab 0x1a2ffc861195a 0x22d43224007873e)) (q (w 0x1df62fa82568c03 0x30c23e3c4c108c1 0x179428748b583fe 0x177446e8ca7120e) (w 0x18dc489450f8bfe 0x1d2439180550ae2 0x329c483866b0dbe 0x12342ff85dd11ba))) (q (q (w 0x218202ac50f108a 0x17fc02a88cd0576 0x2f4c430405591d6 0x211415880551126) (w 0x241c31e88dd0a1e 0x17fc2ee88dd194e 0xac61bb87a280ab 0xaee43a863b1209)) (q (w 0x123628384ab0cb5 0x304a287c58f1849 0xd4456945ff8716 0x1daa36fc87d0fd6) (w 0x18ec44b4845984a 0xb04145486190ce 0x2ce448142c18512 0x17441a2489390ea))))))) (q (q (q (q (q (q (w 0x22de31b8864868b 0x1bd621486f50e71 0x1cfa39cc63b10d9 0x17cc31a48cd810e) (w 0xd544e448dd8c06 0x25ac42d48eb81f6 0xa1a480c86311ef 0xe2c1fa423f847e)) (q (w 0x1e3464187a4850f 0x243e31d887c920f 0x21f2489c02516c1 0xa1a49bc7a506aa) (w 0x117a4bec35f044e 0x14b427389898be6 0x280e3338894931b 0xa9a508c0b300bd))) (q (q (w 0xe44433421b8436 0x206440b4a258f66 0x298e02a885b10ea 0xce2549c37507c1) (w 0x1712561c35f16c6 0x86a569c6030be6 0x18ec433421b8ab2 0xa2e030828a9667)) (q (w 0x17625b0c1270a15 0x4ec39f4b6584ba 0x2e7631d884a9727 0x179c2e24b9f90ca) (w 0x49e0938340977f 0x2194609c63710b9 0x326631b89089907 0x255c5df4c9b84ba)))) (q (q (q (w 0xef264fc85b10ba 0x15415e43bd80aa 0x2d602a80b4857b 0x25824f5c05513d5) (w 0x1541c2496180aa 0x28f602a8a3c870b 0x1d121bec05506f9 0x15440b474580aa)) (q (w 0x26fe02a89be902f 0x2b3a565c0551595 0x15450c4acf80aa 0x29ce02a8a729433) (w 0x2b9200ac0550029 0x15418d4ae580aa 0x6e02a801a8637 0x2cba00fc055003d))) (q (q (w 0x1545c64b2f80aa 0x2e9e02a8ba6971b 0x2a5a53dc05514f5 0x15418e4a9780aa) (w 0x8ce02a8232863b 0x29d2587c055161d 0x1545c14a7580aa 0xb5602a82d49707)) (q (w 0x2c124cdc0551335 0x1546144b0580aa 0x306e02a8c1a9853 0x226a4d0c0551341) (w 0x154644489b80aa 0x15602a8a349913 0xa2251ac12f0e7d 0xbf41f54be997d2))))) (q (q (q (q (w 0x32a600a8834994f 0x2b92656c147069d 0x219265dc38b1532 0x7c4004cbd8c76) (w 0x84c6124cbf802a 0x334600f873e9993 0x136c2678c29002a 0x7c00d880489b7)) (q (w 0xc8c39d4c29802a 0x26c2fc8a868e77 0x9242fa85c8950f 0x336e1328a7e99af) (w 0x32a600f801b1951 0xfbc1fa83150779 0x337e11c833499bb 0xfaa670c5f50539))) (q (q (w 0x266a671c9611336 0x8344d88cdd06fe 0x26c61b187f50fa6 0xe2c54c8b0f135d) (w 0x5400f8716935f 0x33964cd83f29533 0x33741c7837f077a 0x305e1e98c1699bb)) (q (w 0x33a61998ce79432 0x752675c3d30579 0x2fe09a80bf18ae 0xfa130cb3504c1) (w 0x17ac2e44b358146 0x5400d8cd098af 0x33b60a0871a99a3 0x1d7243dc52d10f5)))) (q (q (q (w 0x180c2e64cef83f2 0x14b45434cf18bea 0x33ce3088662950f 0x33d6101820b0eb9) (w 0x33d43d482170ebd 0x7400987da99ef 0x339e673864c99f3 0x33ee19285f90545)) (q (w 0x32a62bc24918ad 0x6dc0e383850616 0xaf2185c0a30362 0xa7c67ec30d0632) (w 0x60c15e4cff8bf2 0x6dc0d980a51a03 0xd8c66e4d03870a 0x32361248c8c9a0b))) (q (q (w 0x341e1e783cb0579 0x1f1a684c9070f21 0x1f1e0af85ab00c2 0x192c31a82ed1431) (w 0x342e30484dd18fa 0x34362c985991619 0x286467e86210c61 0x192432584910706)) (q (w 0x2f402f4d0f8c12 0x6c010405f84ce 0x1664688c015003e 0x1eb46878ce70b26) (w 0x1de423787629a1f 0x344e04280950122 0x345627385f90c65 0x339a5c9cb9310f9)))))) (q (q (q (q (q (w 0x6c54c4d178b1e 0x32fe00d8cbe9533 0x338a1dcc3b90579 0x2d0c4134ce38306) (w 0x50439b4d198472 0x9941e7834f028e 0x1ff43fd89651432 0x32b61358cac8ff7)) (q (w 0x346e042813502e5 0x30c1fa831512c1 0xc561df83b88187 0xee613380850535) (w 0xa6e14d877d0545 0x216c4ab85f50c59 0x347629688028efb 0x1ade13186b7170d))) (q (q (w 0x2e1e13685eb0541 0xaf268fc4d50b6d 0x141a33acd070cea 0x1cea494c4211252) (w 0x1cee2cf87eb12ba 0x6411d8c6119f1 0x1e944b5879e98c3 0x348626085aa99f3)) (q (w 0x348e09b820f02ed 0xcc245dc8bb0a0d 0x43a633c24118ce 0x37606e800f0276) (w 0x43e1998a1914dd 0x33ea122c2451491 0x1842294a498132 0x2c0e58182bc94df)))) (q (q (q (w 0x300260cc5f91831 0x7ac5e646818d02 0x99c1514cfb8ae6 0x4a467d4267861a) (w 0x349627685ba99f7 0x18c2693c58d1a3d 0x19fc2844d298c46 0x20458a467f8ae2)) (q (w 0x180c2fa85c68103 0x283a695c249162b 0x28645934a0f8252 0xa8615082a505d2) (w 0x1cfa593c12f1001 0x1f92696c091010a 0x9f2697c71b025e 0x2754150427d80ba))) (q (q (w 0xc5c04042a18492 0xc5e092867e8103 0x85456582cd07e9 0x1ec41c8884c9a63) (w 0x34d610f8c249a67 0x1ff269bc53d12d5 0x28645534d399a32 0xa8c17786629a77)) (q (w 0xe0c50c8cfd0c42 0x33f269ec3610666 0x34ac4824d3f879a 0x151c2ab8ca89a83) (w 0x28d609a8a349a87 0x2c9a6a2c6110bb5 0x1cac2ea4b27826a 0x5040a3873e8e57))))) (q (q (q (q (w 0x21ec4f58a869a8f 0x106c23149eb89ce 0x4ec3924a8780c2 0x163c61f4d498262) (w 0x352e0c281b0987f 0x353611c823b0539 0x34a6a2c41b1a89 0xc845254d4f8172)) (q (w 0xdfc4b08ce49497 0x30e10680c3071e 0xfb2672c373036d 0xd5c191860b062a) (w 0x2c9c07c830a9aa3 0x1cda07cc0950ff2 0x1932185c12f026a 0x8e458a4d53870a))) (q (q (w 0x355e2658ab29aab 0x2d726acc373154d 0x25826adc38b154e 0xa1e14383ef0596) (w 0x2602515c1fb1455 0x76c53e498183f6 0x176a6aec11f0afa 0x10642314d5f8c36)) (q (w 0x182c1de441980a2 0x26604c82ce9ac3 0x192c1f6860b12c1 0x359610a87d09ac7) (w 0x18ca6b3c7051059 0xba42ed4d698c36 0x103412885c89ad7 0x35b6308862c881b)))) (q (q (q (w 0x177411c8a411031 0x202404d89d49adf 0x1e241b18d4c93ab 0x266c02a829c9ae3) (w 0x35ce03d8249048a 0x35d63c4836313a9 0x12bc3cf8c4b0879 0x18cc3168c890c06)) (q (w 0xc8c6b88acf0c3a 0x10f61bf838f00aa 0xd0a625caa70fc9 0x209418a4a819502) (w 0x26be1ae89ae904b 0x23c246ec4e711b9 0x6c3924d71954e 0x24126bbc01f002a))) (q (q (w 0xb345534d79954e 0x223430185c71816 0x357a6bdc5dd04fe 0x13446b44d5f885a) (w 0x18b422c8d6a9ad3 0x2a9c50c861d0c56 0x1784442888f0b8a 0x180c2ee87fd0bca)) (q (w 0x35ae186862e88b3 0x29da6bec3cd0579 0xba43164a778626 0x2a8655082bc9aff) (w 0x18aa6c0c4d11951 0xbcc6bf4d838c46 0x36160f787c09aff 0x35126c3c54f0c9d)))))))))) (q (q (q (q (q (w 0xf346754d4584b2 0x311e2108c4699d7 0x280430882590bb5 0x251c50d86610836) (w 0x179c2e34a01924e 0x362e2c685b09b13 0x7e43504d8d899e 0x341c5504d8f80e2)) (q (w 0x35da306c64f0c1a 0x572550c5930b32 0x164c614406380c6 0x151c2ab8d109b23) (w 0xe6e1b5839a9b27 0x1b726cac21702e5 0x127c05546dd806e 0x4b628d812c8157))) (q (q (w 0x357a593c137164d 0x147c65b4d5f8bda 0x143e109850e996f 0x32aa55ac35d1569) (w 0x28f45814cab8bc2 0x34c611c8d309607 0x27aa061c3630185 0x2ce43fd49eb8a5a)) (q (w 0x2fe00b80be8ff7 0x35ca39dc3d90e75 0x80c4d045eb8bd6 0x2ce630e8bda9343) (w 0x116a12fc25f1519 0x81c671445b8cce 0x43e66f810e951b 0x3e222cc4591af5)))) (q (q (q (w 0x42419940f9840a 0x206102808097b7 0x2fa3fdc3530ff5 0xd742f540bf88fa) (w 0x2ce61798b388bd7 0x3e202dc66900b5 0xe1430640f9826e 0x338e03b8aaa8c1b)) (q (w 0x2cba6b9c5931839 0x1f941e98d7b879a 0x151c2d84d979032 0x83c5e14d998b06) (w 0x8ee11d8a189787 0x366e26886230c65 0x18aa652c39f1949 0x34fc3314bb19762))) (q (q (w 0x19d269fc61f046e 0x286233acd07156e 0x138424b862b0c3a 0x36242e28251082a) (w 0x175a6cec6030bce 0x1cbe12e833f0e5e 0x9d26cfc1ef02b1 0x17b46af8d6905d2)) (q (w 0x36861ac8a7484eb 0x368e0fb81fd0f05 0x369600782750029 0x198a6d3c3831509) (w 0x18b42b182eb0a6a 0x25ac30185f31a16 0x2a9c50c86211466 0x28ce10485b68ac7))))) (q (q (q (q (w 0xb5616a82eb0c65 0x342e113835f1975 0x36a66608c390dc1 0x253a04cc4eb0131) (w 0x9941514dab8752 0x25941c18a1919fa 0x36be50c83329b5b 0x23ca40fc81f107d)) (q (w 0x20fa6d8c83d0bc2 0x178448548839106 0x179441f4db39092 0x1b6c6a286609b6b) (w 0x251c49385711436 0x36645284d458e82 0x2864310862a9b33 0x180c2b18aa709ce))) (q (q (w 0x36de1d48d448ac7 0xffa608cc111b11 0x83c4f54db9886a 0x1ad617286b49b77) (w 0x5626dec1470e99 0x31b44fb4b3b9676 0x202c6d749f78676 0x28643264c6d8136)) (q (w 0x231c2ef88fc9b7f 0x370e00f87da9b83 0x32226e2c6371055 0xad430e880b193a) (w 0xde425184cc9b8f 0x29f26e4c48b0b56 0x156c54c4a7d8232 0x15c46414dcb8a96)))) (q (q (q (w 0x37362af86909907 0x57a6e7c61d0c65 0x1dc2f28dd1969a 0x215420488529ba7) (w 0x15ea6eac85b193e 0x112450d457b8ae6 0x1eb42af87309baf 0x376600e80130032)) (q (w 0xe446a9831107e1 0x19142f28dd49bb7 0x149c5134ddd905a 0x163405c81d4944f) (w 0x151c2ab8af49bbf 0x378e2f48a089bc3 0x2e40ea84b101a5 0x321416882569bcb))) (q (w 0xbac15e4257853a 0x152c2ad8cbe990b 0x23604680ca997f 0x379e2a5855b1a21) (w 0x1ef2125c24b14b5 0x52dc5530ab2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455355416580),(2,1491011),(3,140203705229375),(4,13909313446075121041416),(5,8043649714781443809426),(6,2435096330065307287556),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(22,515044718053547161499015979150),(23,11474451344426015399991),(29,7342691439533838475398),(34,11437373169105750794247),(42,1040433780048076967),(44,1652879341253935148),(45,38387195238940657437827097),(47,59848285192545700758487175),(49,10330361346455935041543),(61,1031430430090764457),(64,6383334645262242160775),(70,53198971783196262018416773),(76,7416379340485500854417),(80,8449455562006065258644),(85,130302598054029),(88,140202833731774),(90,4422080338314117699579800034803847),(95,67103020661321796974485639),(97,9334921788944721109145),(100,316941969976585257892931043360),(110,7822243731756700311687),(117,1013428127148531847),(124,5131994374424140835062396730089526),(135,58035486826500206351319188),(147,1396163717401862163),(150,1139534415213011077),(191,1049465172316979241),(202,1031442526463713481),(206,1062977069368484009),(207,548888),(209,1139516820744904864),(222,86441664369572614550757395),(223,990910129817165977),(224,106390194929469984247906335),(235,1860056471401144382),(240,10330316306611169271816),(269,1139534414273028249),(281,9408708773487171616928),(282,1031445275242733716),(283,1148545462221480112),(285,1139514621721690279),(287,732948758678915954975743197188),(290,1139538264442904745),(293,1044961021926908037),(297,810742502202318980),(298,1026915284316102788),(299,586853704731351957705168593062),(303,13208337187765825708079),(304,886453928013460628651850924055),(305,10847144907794660253702),(307,8560118008751278063751),(314,8523328117689812320390),(315,1035927981531660455),(316,972894627433259077),(317,1035927981128999046),(318,1035937327917416615),(323,626455997486003358519539269791),(325,10921089541962830520358),(327,11843278096073809494024),(328,1035941177416278159),(332,828762947890700311),(333,455616342612931225477283119236),(336,76473118411300978417803400),(339,1013430875927609497),(340,3910984495092619116572),(344,122106193731489567728967709),(347,103367843486942513972305945),(349,15301853238),(350,102266259734690),(352,89471284018418509091504132),(357,139100369068205),(359,62870599741582824055120008),(362,76473339785760454835953826),(367,14093889002891697856559),(368,8449599696438547783828),(385,144294679032498808326202026140991415001134),(389,7084265880767993774144),(394,869299743725289634),(395,4685909891719199383577),(397,869296994543485073),(398,106115355779234),(418,93695846661227923003334678),(419,38690312169093846274596905),(422,959377233696465029),(439,981889732597473426),(444,106390195064580722116526109),(446,869298643609600157),(450,1139514621251829917),(458,16980025517),(460,1589841045729558590),(461,7084410015749225414812),(472,14093889002891697938463),(476,55617081744409742328144007),(478,1148524020670759074),(483,9335011874132817518745),(488,2545947935142031040518),(507,80273342496835),(508,96718788372538105765789725),(510,887298196832829572),(511,896305396087570564),(513,178125984538628),(518,1044961021121699973),(522,954875284611965060),(523,1026932878649892996),(524,38552236792101641221865176457194561668),(526,1540300897388191817),(530,1540287703248461831),(531,8412530502476195242009),(532,12027736546106405347334),(541,1035945575865450695),(542,5132024103725463223740631327514648),(543,1035941177416278150),(544,1035945575462789254),(545,1035945575865442438),(552,968373436022988947),(556,9335083931171864182825),(557,4685896368825487982624),(565,2596405950115430828726905567584264),(566,70373643673641),(567,1031423831812808851),(568,15053020595190753755202),(570,923326993851793540),(572,959367336615452819),(573,932334193106534532),(575,14093889002892771729467),(576,986377388634980484),(577,7140220307840622786016731407319048),(578,119860593524899),(581,12987084341976450572320),(582,115465033922674081118478415),(587,139101979844796),(588,564567156693426008650593599645),(589,8191327264457945718919),(595,2251609936497483573855380341899308),(614,262470492148165809933201719312),(621,1135030815786934473),(634,106390194929471084095070233),(642,62870599741582824055185553),(647,1148541614802854033),(689,631425893153955256571476222114),(693,119688342092277903713206338),(698,1144034165945630846),(700,14093889002892771942487),(701,3579060181061500870676),(715,1135029716073299998),(724,2596462895357311828770837298937887),(735,1013430876934627488),(757,76473081517817778801025186),(767,1139514621720789020),(768,4722834892969180889120),(774,626466878998967003451604852893),(775,1135037413527748780),(778,1648378493358686254),(779,1648386740299874350),(786,1144045712428351662),(788,1697914241036107814),(810,11806488200064943783967),(822,1751936540138848260),(823,11437553313091718209561),(824,1769950938648330244),(825,1787965337157812228),(826,4503148070054836992469201363058833),(827,1751958533056086060),(828,1823994134176776196),(829,1842008532686258180),(830,3514711),(831,4685909891719199383574),(832,31435871731111196889497625),(833,99135754491495030840434713),(834,3547447),(835,227052842434582),(836,178283314408939000453610389508),(838,27649900648),(839,1062977069301235887),(840,1139540462862344349),(841,3547409),(842,3252501),(843,14905446628855839596585),(844,65289410679062857111486612),(845,9408911464059450671280),(847,3449113),(848,257506036793989633953746812936),(849,3514649),(850,3547417),(851,1013430877136019610),(852,3547423),(856,262474118076930293647676858374),(857,3252519),(858,274853518764904977228000968708),(859,33551454981403058733637638),(861,3449129),(862,3481897),(864,3547433),(865,1769972931565568044),(866,869298094457921684),(867,1783483730447679532),(868,12876304794493026664514),(869,1819512527466643500),(870,15089828501747556081668),(872,11806488200064943972400),(873,1265541734411264025),(874,262471399174585426130516852764),(875,106390158035981836829073433),(877,207262103035942),(878,108313439338637),(879,76169447894176891979350046),(883,3547457),(884,1013430876733251744),(886,3252549),(887,3318085),(889,3006791),(890,33551454981417354465230854),(891,981902380337037398),(893,70125667467947571225632921),(894,3481929),(895,3514697),(896,14942340130748496445506),(897,14610298737421724516418),(898,139103590424757),(899,9335065929424987136153),(900,80273342496875),(901,12987449133546267484192),(902,207264250781766),(903,1724948482781536326),(905,423386197419933718),(907,756685010740740136),(908,125908377215140),(909,125354124558468),(912,15643275875352775884832),(913,3514721),(914,900800198816596040),(916,31435871654534059164729352),(917,38690312196115996344827942),(918,3481959),(919,3837386676580274069545),(920,116558031536260),(922,188026622558295),(923,864771401797632064),(924,140201154904118),(925,9298172429180926763038),(926,8302007728900270194847),(927,138548264091780),(929,3449209),(930,7121289990347775279263),(934,1143994578694602878),(935,963850593599782998),(936,38690312196112147450396704),(937,1144052858179797087),(939,68916630855267512113897604),(944,65289115463598735545761925),(945,657604719426961424),(950,1148541614803345562),(951,1139531116745236680),(958,130853964742825),(963,9372008966515296960686),(969,99516071190662),(970,684627416702812184),(977,14905541226988472623148),(981,1013431976445812881),(987,140201759989950),(988,869295344739147911),(995,3925312307085574264795925594679528632835317780),(998,139101979811997),(1004,12281757763),(1005,711649014467035166),(1012,8449599696438547423365),(1015,1031445275377049801),(1017,1031441426146336915),(1019,1031448024021803144),(1021,76471310414200724954185792),(1023,1040455222470844551),(1024,819735405523927094),(1025,65289410679070554162667655),(1026,1035908187637710950),(1027,1148524020469325969),(1029,1040432680737775752),(1031,1139534415078695060),(1033,65289853477490068022427795),(1035,869295345544478880),(1037,100616589090889),(1039,126459139391593),(1040,1008886589873487968),(1041,8302034749398522790045),(1042,76471679394125893476884642),(1044,14942159953224739758086),(1050,98965845491844),(1058,68010268698589099993858064),(1064,4401810305995681375456423547379846),(1072,105561572507702),(1076,1139534415280120004),(1077,1139536614907093149),(1085,1013420430365892761),(1088,65289410679062857581273238),(1089,125357748715625),(1097,1026926830060470326),(1101,981897982156251301),(1103,8412544059460069523593),(1105,1396163717603188767),(1106,1048643),(1107,238048428613654),(1109,210560637919254),(1110,959367887847719065),(1111,1031425481885687956),(1112,1031443076219478164),(1113,3837359652233596502033),(1114,96718788372538105765634065),(1115,15503622270),(1117,12618608884294871662679),(1119,126457260343401),(1126,9298064320797154025604),(1134,1139536614907257008),(1141,1139511323186667673),(1147,16980345012),(1152,1802420),(1155,12953255960),(1159,17114824758),(1161,10920940888539839766533),(1163,96718788228420168440872991),(1164,96718788228420168440864797),(1165,1540287703718486089),(1166,14093889002891697905695),(1167,70126220906302428560302276),(1168,31133418915280303409061913),(1169,869298094323474580),(1170,106115020071065),(1171,3383639),(1172,31435871762645741338132488),(1173,255044061059611549399232200712),(1174,31133308234815862091358230),(1175,3383607),(1176,38385424085766964454301704),(1177,154485544902678),(1178,2287643980713353723924),(1179,1135008823070081048),(1180,77077802650516378510278814),(1181,139654889218113),(1182,7895855029175781105673),(1183,154487692648470),(1184,3468379716618840883208),(1185,28412966823192977729568785),(1186,1013431976714764495),(1187,3383679),(1188,56826191963905616159858828),(1189,689133764974657566),(1190,564565947324812474808181899412),(1191,4722938491705206751254),(1192,576530577130709023),(1193,1013428127551529110),(1194,972894630990749829),(1195,1941684),(1196,1941716),(1197,139104060186805),(1198,1134995623226376222),(1199,101715093749800),(1200,869299742987010207),(1201,65289115531152180200521864),(1202,846777347407683732),(1203,119309092462664),(1204,990910679572979865),(1205,16980418780),(1206,14765523008),(1207,139102986444981),(1208,12655042948649678766112),(1209,12986944728737795022880),(1210,1720444882952659006),(1211,139102986346669),(1212,119307280056392),(1213,64987179143083960426365063),(1214,9335065917328211706009),(1215,139103792046276),(1216,10330613552982870097937),(1217,977386682523910208),(1218,833250047998476328),(1219,68009715161149554038136982),(1220,8449581677641186459844),(1221,1013428677710029001),(1222,8449622206189340754073),(1223,8191327264457543114887),(1224,977381184965771318),(1225,14093889002891697987639),(1226,2629943),(1227,57429843203460139597349006),(1228,10268876828),(1229,869296994543542434),(1230,6826006960130593456158),(1231,869298094524932256),(1232,4503239674595318867594980774559892),(1233,900803498021822473),(1234,109961431654472),(1235,139103590645948),(1236,139648245604478),(1237,262470492037476332793191841836),(1238,959370087072440467),(1239,1148557006153883817),(1240,77078355922227602392293406),(1241,1148541614803321039),(1242,59848580340445931772117127),(1243,139102986346653),(1244,10537345173),(1245,1139529467276009625),(1246,101715093667880),(1247,105015844151461),(1248,1396172513025007638),(1249,139101979771037),(1250,1139540462392541341),(1251,139102516584605),(1252,1139511872942481556),(1253,1139527816062607517),(1254,7010591510958125162646),(1255,1031427680908943508),(1256,810736453881167936),(1257,1013430876733087897),(1258,8560118005452340666440),(1259,21542994024),(1260,8302007728899599098006),(1261,3383655),(1262,1139541563179573456),(1263,905324691513958536),(1264,9335065933273479381197),(1265,1139541563179573424),(1266,9408852906269245431961),(1267,1013430327178428571),(1268,139103321890973),(1269,1013420428419661977),(1270,7969880750134456926341),(1271,227055460081686),(1272,194070111248406),(1273,7969862734086948462728),(1274,968358042658701342),(1275,76773541869104381845233790),(1276,7416460413525734768776),(1277,9334921797191997825177),(1278,38690311993429820635922464),(1279,65289410566464070132859025),(1280,4605525872183853073753861288815289954961178679),(1281,138551351058559),(1282,9371954918370892693659),(1283,5152286701149998147341654684778638),(1284,1044961021927170212),(1285,711652310518341665),(1286,3449175),(1287,4722938487855439601695),(1288,59847953106111429574983815),(1289,21269757558202401752478737875666731016),(1290,4722938491703528972326),(1291,76471494881601874731278361),(1292,1139514621721690274),(1293,1540300898059345990),(1294,1139531116677685405),(1295,96718788507646094117044256),(1296,5152281742740121736583994464714894),(1297,846777897163399315),(1298,9334903781686459678748),(1299,8302025742198798286993),(1300,12987449150588899262496),(1301,10330613552982870114321),(1302,11806713414681264373792),(1303,1071986469256175665),(1304,7379454319985005109257),(1305,8302034753246813479069),(1306,1134994527540666500),(1307,1148548761964232863),(1308,99135754459968184181399577),(1309,12618036865012607426579),(1310,851279847053607069),(1311,999920078253449373),(1312,139103792046244),(1313,101167217877140),(1314,140201625632927),(1315,756683907134595081),(1316,905324691513983121),(1317,477901681466904744458668204177),(1318,864776896871931929),(1319,391851654179504150),(1320,125358956986572),(1321,11437373174605322436639),(1322,38690312137562603045568544),(1323,6715326459403781218327),(1324,10330505461644010881029),(1325,139103322218524),(1326,10330505466592283009046),(1327,66497856775239681491239059),(1328,62870636653085369849487502),(1329,125357278887990),(1330,716158662482231443),(1331,959354142341644435),(1332,7674606730971398152334),(1333,1396151622304055327),(1334,96718788228420167501348881),(1335,12101681162681919782980),(1336,14093889002891228225567),(1337,58337681387915715420618897),(1338,9334921797192467628192),(1339,7674633752569565028488),(1340,1013428127954141332),(1341,631407757753825344061393076372),(1342,3468379716618840866835),(1343,869298644079460514),(1344,4058752127205888016406),(1345,869295895300382880),(1346,8412562077158187901096),(1347,8560226109437797523465),(1348,1031424932129874068),(1349,7969822201690503454853),(1350,3914970574576477838236887830208667),(1351,9335065929974206242976),(1352,1013428677844263072),(1353,96718788228421268220936221),(1354,7121298997547902492832),(1355,7121271974299998347409),(1356,981897982156013608),(1357,7121289989799294664863),(1358,3088727),(1359,1049450876786745509),(1360,9408843892472384053320),(1361,66497856896837421320347796),(1362,126457259827241),(1363,16980418748),(1364,972894630655205529),(1365,10330568524683177787400),(1366,1071982620496699568),(1367,1013431976714739913),(1368,8302021240249378193558),(1369,99135754491495030840434705),(1370,1139516820744904852),(1371,67102393539577835217404049),(1372,16912932990),(1373,9298023808193663434908),(1374,1031425481885515909),(1375,139103590449316),(1376,67102172214685994126139542),(1377,7121258459652959707284),(1378,71939277553794800009076881),(1379,4259616578594857141790073091914923799635935276),(1380,8523409190730717511816),(1381,68009198625294442967613599),(1382,1139534415280119956),(1383,1139516821281816738),(1384,972894627433619589),(1385,139103590490308),(1386,8523409190730717003911),(1387,1139534415078531225),(1388,1135007172259405847),(1389,968391031027835033),(1390,120960574455877),(1391,1031442526463664276),(1392,7047444454062500708488),(1393,103366442524805),(1394,626466575771392427262316134560),(1395,1067478469435760805),(1396,14647012062339038109700),(1397,14093889002891899527230),(1398,7822234725107067043972),(1399,10330320812410021150725),(1400,1860056469454905366),(1401,16912465974),(1402,119860996194508),(1403,1148548761762930847),(1404,959372835784401053),(1405,38690312137563702892675104),(1406,1396149973036507155),(1407,139102516641949),(1408,869298094457921700),(1409,77075699505508196780597405),(1410,77075699519013497903227025),(1411,1540282755445891091),(1412,1139529467276402889),(1413,9371914347487110922366),(1414,981897982156210240),(1415,9408978994413287415970),(1416,139102919499964),(1417,954862087519248519),(1418,139103590228132),(1419,89464348038150891455676424),(1420,1396149973036556313),(1421,8302034751047723122833),(1422,1860057023371788350),(1423,1026932878649893005),(1424,990910129817329812),(1425,7969961827575153287318),(1426,1540287703248609302),(1427,716156463525953590),(1428,9408708775685859303581),(1429,9298118379386046660742),(1430,544754070697838029561944850448),(1431,1139512972454248610),(1432,19932381288),(1433,140200617967670),(1434,59243416400319521383055493),(1435,106115557138460),(1436,72241213829253783685759111),(1437,1697874653382623252),(1438,1697874653382623240),(1439,7859209291242790887558),(1440,980480551227314684194674253890),(1441,1139516820879220900),(1442,17614157431096058850378155918396276740),(1443,968391031363379333),(1444,1720445434923409502),(1445,1720444882952659003),(1446,18858639464),(1447,99135754491495030974652441),(1448,115465402857555555510771744),(1449,2435096331165020241924),(1450,108312969494662),(1451,99135754568056224505602065),(1452,8412674663847988084868),(1453,1139536064815734848),(1454,9335079425378516115624),(1455,3088713),(1456,1540278906014588947),(1457,106115557138606),(1458,108202919607636518030991401),(1459,990909029164687517),(1460,3837359652233596502048),(1461,972895727079120967),(1462,972895730300346391),(1463,138551351058529),(1464,14093889002891899428926),(1465,1396146123605008409),(1466,76170591758970140203647124),(1467,3088743),(1468,66800715437450194964250757),(1469,869299194304913553),(1470,7637744768021773295756),(1471,8412688192242478907524),(1472,995412625301143568),(1473,65894390187793823386845316),(1474,8412688192242479177875),(1475,69823915520285844989608071),(1476,1144052854421200991),(1477,1396163716931960851),(1478,8412697195593711812805),(1479,1396185707835744278),(1480,122408425186410819356295234),(1481,9297848146915528572982),(1482,959366236432547868),(1483,7674633752568625479820),(1484,176475777458198),(1485,68916889244805179399897220),(1486,17114234934),(1487,12080627766),(1488,972894630655205523),(1489,16980287693),(1490,7674633752569565028492),(1491,7859141737249185743005),(1492,7895918079571503816727),(1493,7140220307840622786017830919241760),(1494,1144031963700273247),(1495,1067478469435760772),(1496,584377824726712307332129824964),(1497,59485103004315633721503244860258795536),(1498,7674638256168252850309),(1499,96718788228420167769726993),(1500,3088737),(1501,7859218307238809895077),(1502,106390194929471082819952657),(1503,129757876101316),(1504,8302034751047723458720),(1505,8302007724501753913497),(1506,1035945575395221638),(1507,65289410679069454651039877),(1508,9335065929974743072916),(1509,139654889218145),(1510,38689205319407381590048790),(1511,7342659926432953843847),(1512,7010591510958125006983),(1513,959372835650085017),(1514,8449568153646822400153),(1515,1049447026616762533),(1516,7969822190145161560199),(1517,959370087072440477),(1518,8412544059460069523588),(1519,62870636653085369849487496),(1520,127558718234797),(1521,106390194929467234999345183),(1522,130857722839121),(1523,12618036868861838041110),(1524,6004063715513162776193889242218504),(1525,139102516682909),(1526,66797874472201616846471200),(1527,129757941997617),(1528,53198824209243672341971077),(1529,4624919282981349539524634712178720),(1530,1031448024491663561),(1531,1013430876867567764),(1532,227054990180374),(1533,1139540463198052540),(1534,62870046285209169761992837),(1535,1540300897387798553),(1536,1540278906014588953),(1537,68010047216058627024666772),(1538,31133308234815862091358239),(1539,1540300897387995167),(1540,120960776315013),(1541,8707908163810620702888),(1542,10330613566177009647636),(1543,16980222140),(1544,71335183686970743228629160),(1545,17114234982),(1546,188570405363734),(1547,140202632143007),(1548,7416419876181286092936),(1549,9335115471767049879709),(1550,981897982155882520),(1551,959370087072440473),(1552,959366236768223379),(1553,55616823417926319323906193),(1554,1013431976714305681),(1555,118761551667348),(1556,1035947774888738918),(1557,8707908164912011411631),(1558,1396163717401862169),(1559,38688024583653881769361430),(1560,96718788228421267012976657),(1561,1013428677709635732),(1562,124524082079556639459106845),(1563,8302007727800557535380),(1564,1860034479021023257),(1565,8191327264457945768071),(1566,1013430876934611104),(1567,9408852908468805558429),(1568,139104060448981),(1569,10330505461644010897425),(1570,1062977070777934025),(1571,314467903397401870129397424169),(1572,1071984268623028369),(1573,139100838674462),(1574,1139528917520589001),(1575,1139528917520195737),(1576,65289853472986468395065491),(1577,12986944728738600329248),(1578,6789194545579406041221),(1579,1040457421158785193),(1580,64382716314351885700243604),(1581,106390194929471082820001809),(1582,1540300898059345942),(1583,959372836119945369),(1584,7121267464103368245278),(1585,1139534415213011140),(1586,999917878961578119),(1587,6789217065776767615112),(1588,106390195064580722183634975),(1589,68010268423848631332905102),(1590,5132021618777334115644351274229908),(1591,959367338091946117),(1592,10330568530181138620424),(1593,1135017066924613713),(1594,1319590975911280644),(1595,115457138711697588155506750),(1596,572004985794191385),(1597,1008926177124515936),(1598,1139541563179376841),(1599,8194885800189954724829349793832992),(1600,139100838625304),(1601,810704014530043991),(1602,860289795288826018),(1603,8302025743298779947161),(1604,71939646596761015184359593),(1605,67103352950438944727810182),(1606,1031427681043259561),(1607,119687567288493311217205314),(1608,1648378493358686257),(1609,1031424932129742981),(1610,8117526769666905809044),(1611,990909029500002437),(1612,17114824806),(1613,1148556447135899687),(1614,963883583378350217),(1615,13154812006),(1616,576517931069268006),(1617,7969822190145161552008),(1618,1396220894757969961),(1619,7121298999747529670705),(1620,119860593524916),(1621,10920936392637465042952),(1622,7010591510957722427527),(1623,1860034478551121945),(1624,33551602663459632861003820),(1625,1540282755446136851),(1626,188029843783767),(1627,7933059319581075726472),(1628,139103590686933),(1629,76472970675218802156044448),(1630,12282396798),(1631,9335047913926496272438),(1632,96718788372538105765691417),(1633,1697904892972556313),(1634,4219246329085289787507094672441476),(1635,1860043277261791305),(1636,1013431976714297489),(1637,170437120548902),(1638,13909417045358889328681),(1639,11806767457327036948528),(1640,138553096519884),(1641,1697913688528707625),(1642,89464347903039054343864345),(1643,125907236200617),(1644,28253880424),(1645,58337644489923968843964578),(1646,77078355922229801415622816),(1647,101167217795220),(1648,8449437544858776813732),(1649,84628017435285879810891796),(1650,8117288054694178029629),(1651,77078356052853982623973535),(1652,631425892784817696069005861012),(1653,1148522919883980959),(1654,8412539543764673282180),(1655,5756032705080064180249),(1656,1139536612960837796),(1657,140202632265839),(1658,725166961448943632),(1659,725163654659670032),(1660,14765195288),(1661,38689205310397432080031775),(1662,102266461036706),(1663,60755385385630143480086664),(1664,6420241645857945133211),(1665,5131994375935408803559223275454609),(1666,77078355922221554608636057),(1667,860288145685758111),(1668,10201071640),(1669,76472970819338938034225305),(1670,9408843892471847182400),(1671,631425892711017202378014425116),(1672,981897982155915292),(1673,815244451555385360),(1674,1071980419862626473),(1675,77078356066364781506085023),(1676,106115154485411),(1677,55616823422433217687486599),(1678,68009493773203469805756551),(1679,1013431976714690720),(1680,12987449150588899278880),(1681,68010047175525681025196180),(1682,1013430876934242449),(1683,1013430876330262687),(1684,1062963875161702575),(1685,139103590326441),(1686,1135000025098764425),(1687,8412404431376664789022),(1688,8301904129064263000223),(1689,1139514621653680156),(1690,1013431976714281105),(1691,16980418653),(1692,100617461981248),(1693,1139536611954245794),(1694,42374274389745197611313720263995195528),(1695,631419545924368313052854239391),(1696,1144053405721108606),(1697,1139534415615606964),(1698,7647042894575097187513856241942583),(1699,1135007722082852996),(1700,7379521872338403491912),(1701,66499000473372251483439244),(1702,1044936280432255139),(1703,62871780364728738858016904),(1704,76473302716614328085455010),(1705,1139531663682060445),(1706,139103590228131),(1707,99135754568056224505733137),(1708,16980418621),(1709,1139516820946329768),(1710,4685864824934183936020),(1711,127007486189734),(1712,9408979018602677526690),(1713,76471679380615644014985375),(1714,8301904120267162320926),(1715,1139536612759502888),(1716,1044962121036144816),(1717,8781713156155114905769),(1718,129757942775919),(1719,16979877993),(1720,139103254839392),(1721,77077249176143168443449368),(1722,8560158537848986337304),(1723,981897982156275784),(1724,139654956810366),(1725,77078355913220953228984479),(1726,9408699760789754757279),(1727,129757942767783),(1728,981899631423725748),(1729,1062977069368598703),(1730,8264843959344669401113),(1731,1139540462795194525),(1732,129757876101284),(1733,8302025743848535875743),(1734,8302025743848468717727),(1735,257511174986999933356833144849),(1736,77077507507122496574054502),(1737,9335065932723052052508),(1738,55616380669045303128760456),(1739,9408979013654740901918),(1740,626466576952128178013760749727),(1741,1044948926493753519),(1742,626467483794107376170584940706),(1743,10330469431197724491796),(1744,9334921796641302511769),(1745,702645111263600673),(1746,69823509782005809321148549),(1747,9335079424828760301736),(1748,316941969718209242021455331353),(1749,38690312124049053907869718),(1750,5132024089519441059554579660832904),(1751,9334881263145949872276),(1752,1035951070872674400),(1753,1144040760464621673),(1754,125355600715849),(1755,7647042894575097187513856241967159),(1756,8523301094991194112132),(1757,1013420428419653785),(1758,76773541770015293968515198),(1759,1139531664151920802),(1760,126459139653737),(1761,65894058146376852752597022),(1762,15503483006),(1763,4706091021030469692804887165108393),(1764,3925105400616897802095886257973647770749476880),(1765,9335047913926496157736),(1766,1139540462392582301),(1767,1044962121103048879),(1768,4722834874824755675144),(1769,4722695268184579317780),(1770,12080431176),(1771,103367843486942514710650889),(1772,139103053307932),(1773,76472675527316920062967965),(1774,1693452427213144166),(1775,68009715161141307633746065),(1776,1139534415615656142),(1777,1040457422299799716),(1778,512564606734553706001419346056),(1779,9335047913926496059420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696219,get4 s2696219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a61ba83770d95 0x14226f5c63f1095 0x2b3c5884c839906 0x1df430d861d1136) (w 0x327c58a840f0646 0x21543fa85cf10b6 0x2c4607a88348efb 0x2bd207ac0f514bd)) (q (w 0x4944f74a5f89ae 0x37b631b88e0993f 0x1a746f7c571193d 0x37ce31b88489be3) (w 0x14326dbc5ef1b6d 0x12e09583430096 0xb826fac55f1aa5 0x7c1fe42e18a4e))) (q (q (w 0x104c20784850036 0x2e365c684fe9bef 0x141a6fcc1fd0c01 0x154c47b43fb87f6) (w 0x18e09180629bf7 0x1ec2690c71d1a41 0x49462e4dfd97d6 0x380665c88589bff)) (q (w 0xd0436c867d1bfe 0xea442a812510b6 0x381657887409c07 0x380e6f58e031099) (w 0x320e49381251905 0xe3c1bf831d1595 0x320c42c85530c9a 0x1d044938c070fa6)))) (q (q (q (w 0x1fd43be83671bba 0x37ac19d8e0310aa 0x7e4621477d8b9e 0x377634e815c9907) (w 0x1802701c3a30d2d 0x2b742294e0786e6 0x295e0928a569c13 0x22da705c55b1951)) (q (w 0x152c705477d8efa 0xdc01980cc916f 0x8146814037882e 0x16ac1bc8b409c17) (w 0x1df43c64b418916 0x15c44978a009c1b 0x14a427d4a018752 0xeb40ee845a9c1f))) (q (q (w 0x2cc0664e118afa 0x12141fe88689c27 0x138400d8015003e 0xa9c2dd85bf0ede) (w 0x37aa153c5290aa6 0xa9c10787d3141e 0x216415389d11c1a 0x21a642a8e0d10ca)) (q (w 0xc52507cacf0c99 0x37ae1f686350c16 0x13e270ac255066d 0x9743434e178a96) (w 0x379c30f862c9c33 0x386e4b586030bea 0x35863258d6107d9 0x1934553854b14a1))))) (q (q (q (q (w 0x2f942d24e1d9746 0x21d25f2c53d0c8e 0x16724f1c5dd13c6 0x198c2a586470d36) (w 0x115466386f89c3f 0x180c2f38c109c43 0x38660948e189c47 0xd8c316860304ad)) (q (w 0x225a12bc5ef00aa 0xfc2712c66b0cca 0x182c1de8d6102de 0x331c3a04d618c96) (w 0x73450281d49c4f 0x23da502c0b71bca 0xc7415e86211c3e 0xe3c1bf87f5077a))) (q (q (w 0x140c2cf88f78716 0x1f4c602882c9bcb 0x63c00882551586 0xc8c188831d06e2) (w 0x182c5538d61077a 0x2b0c3fa4c058c96 0x2172561c2390566 0x14c45618c051246)) (q (w 0x2b0e2818637088a 0x9ea491c92312cd 0x17e422e82fb016a 0x16742758d9b097a) (w 0x18841f88663045a 0x26bc70a422d8622 0x255c13dc64b0c16 0xaf41b8818f0022)))) (q (q (q (w 0xef44918531045a 0x182c55385030c6e 0x167c561833b0c96 0x4c13d87f4831f) (w 0x63e553818f045b 0x1f4c30f801504f5 0x63c2b385730cc6 0x8b41de863b10ea)) (q (w 0x2a9c2a584f30c16 0x2fac6f2864d0c96 0x2a9c42d418f9746 0x8b6281859f11ee) (w 0x25540ac80e504f5 0x24b470c88c70d3a 0x295c3f2883f03ca 0x26bc5ae835f1a12))) (q (q (w 0x167c47b8aa7045a 0x18dc47e833b0a06 0x140c2cf88f7154e 0x9ee2b987e4845b) (w 0x167c47b8aa7045a 0x18ec43a422d8a06 0x23dc1168aa708bb 0x63e2cf8503031e)) (q (w 0xd741f6422d8cd6 0xe2c6bc48f78646 0x1994116892390ca 0x17cc4968884845b) (w 0x1edc186862b1062 0x1f5c09485031c3e 0x152c58686030c42 0x2f9c4424ac39746)))))) (q (q (q (q (q (w 0x18b438e85f3124e 0x180c56182eb17ca 0x15cc2cf888d12da 0x4a44e387b503be) (w 0x213450c86210fae 0x18dc4474ac38ffa 0x2a9c4464ac39586 0x38945998ac39586)) (q (w 0x305a116c66b045a 0x1fd465482bd0b26 0x29141c5838f06fe 0x2e8c5228e1d0792) (w 0x4945154b5d8792 0xc8c1ae8d6297cb 0xd7c5724be78716 0x2d744914ae5841a))) (q (q (w 0xb2c5538254980b 0x8b43328c049ac3 0xf361e68a44980b 0x152c6b1cb2f161a) (w 0x2e8c6868ce7182e 0x30144268e250ffa 0x228a116c66b045a 0x14c05a4c05925e)) (q (w 0x2a6c5718d609af3 0xe2c5f383511686 0x35865d784fe9537 0x379630582c70c61) (w 0xf5615582af07a9 0x43270ac54b1839 0x89c1534e19803e 0x386600a8e18854f)))) (q (q (q (w 0xdfc567831d1a51 0x8b4700885a86ff 0x198c2fd82d49a53 0x162c30f85270c6e) (w 0xb5626a85531366 0x2d0c1a88ae304a9 0x8b44784b438716 0x35c61c58d709c3b)) (q (w 0x1dda70fc599182d 0xbf4182863109b2 0x24bc37083dd1c53 0x1f8c0ee83a714a6) (w 0x23cc439825d1c3e 0x31ec31086370c76 0x192c2a583731432 0x199c47d8ba312d6))) (q (q (w 0x38743018d711116 0x8b440a883d0f82 0x2cb21eecd29138e 0x338c0ad81d900e2) (w 0x25ba529c12502b2 0x34a41ee8b2d8aa6 0x4407b8d609c57 0x16043b68aaf031a)) (q (w 0x310468b82d5183a 0x1e9c3c48da71746 0x154c4e38ad706d2 0x199c4464d618676) (w 0xf746948d611c5b 0xf44564e2f9c56 0x38ce31d878e9c63 0x2f2271acad70f4e))))) (q (q (q (q (w 0x14a41aa87571c62 0x199c3c888670206 0xf746948e2f1c6a 0x2b9c19a4bc99c56) (w 0x154c566852709fe 0x1db45284ae79882 0x271c68b82d5031a 0x3dc40c8ba30aa6)) (q (w 0x54c1b48da715ce 0x2b9a16ac33b120a 0xb5415d4ae786d2 0xf745e48e2d0577) (w 0x19225e4ce2b1a52 0x25ac5e44d298c12 0x37aa1eec3dd0aa6 0x2f2619185f909a2))) (q (q (w 0x369e2a5855b18f5 0x1a3c5674deb92d6 0xdac67e468f8646 0x187c315862d0f6e) (w 0x1a3c445866711f6 0x180c2fa8deb154e 0xf7411688151c3a 0x37ae0f68c42845b)) (q (w 0x38762a9896f10b5 0x6a470c4e2b845a 0x2e8c3268acd0b02 0x3dc5cd41a98aa6) (w 0x29443b6818d0022 0xad44e38ba31a2e 0x1db648285531b7e 0x1db468a86211209)))) (q (q (q (w 0x1db62a98dbf061a 0x21125cdc85b1032 0x2e6a422c1d903da 0x35e42204b9b9c5a) (w 0x347c11582f5097e 0x11cc2c58d170cc6 0x36fc31184d508fa 0x18cc2f7890512ee)) (q (w 0x140c6df830d0c46 0x110425f4d1789aa 0x18dc49c8d1f038a 0x20ac30f858b0cc6) (w 0x345c00c82b30572 0x140c42d89c715ae 0x8aa0e2c4d50aa6 0xc34192864d070a))) (q (q (w 0x12d44158d1510f6 0x2abc4d98d8d0976 0x154c0e285270dd2 0x11065cd8e2d038b) (w 0x21ee27f8b1f0361 0x8b41ee8e2b0881 0x8b6116855312d6 0x1a021eec52b1611)) (q (w 0x16c2220c25d0842 0x34ac42c44cf899e 0xa2e17e828a8d03 0x235a49cc4d51b15) (w 0xe2c42a49b3845a 0x221c5cdcaa7163f 0x345611689b30cd6 0x235268bc5e30881))))))) (q (q (q (q (q (q (w 0x26ca68ac22d1a2a 0xe6a5cdc22d1736 0x37941b582eb165e 0x162c30f86630c62) (w 0x192c2ac8de109aa 0x199c470895912d6 0x8b44068b9b110e 0xdfa116cd151366)) (q (w 0x25ac5538de109aa 0x21ba1cdc80d0c06 0x2d740c749b38c76 0x2d761ec88f1031f) (w 0x2e6e5228e1f1af9 0x223268ac59314a1 0x18dc3f34b5d96ba 0x35e62cc8d909a3f))) (q (q (w 0x152c59783cd1851 0x21746bc8ce7182e 0x339a1e6cba3103a 0x29442a58d798b26) (w 0x30143f28d97148a 0x216c6da86450e82 0x2e8c1168819118e 0x368222ecb5d08ba)) (q (w 0x7c40ae4b5d8446 0xb26bec077024a 0x1e826c5c2ab0626 0x1eca6c8c7c503e2) (w 0x37a463f4d9783e2 0x36862a085ac98ff 0xbfc1f14de5898e 0x31fe63f83a51c33)))) (q (q (q (w 0x1e7a549c3a31525 0x301c3f28ae51afa 0x1d2c3a086a5124e 0x20fc40c822d0c8a) (w 0x374c3cf4d7d9b6a 0x224c1e381d901ca 0x8b46be887514c6 0x216c4e387c3107e)) (q (w 0x35f66f48b6894c7 0x1c046df869705b6 0x169c1bc84c30a7a 0x1c8c5a5848b0b56) (w 0x19143a08749128e 0x1f0c531888d03ee 0x24146da89c70ae2 0x22a4463883f10b6))) (q (q (w 0x117447888ff1032 0x494284445d845a 0x2b0c6868ce68d2f 0x298e5d1896f0ffa) (w 0x152c6868c171ac5 0x1ff45d18a631586 0x14ac27d4a63831e 0x32fe65f8a0e9a1b)) (q (w 0x1eb26b1c0b90059 0x1d5a6dac78903e2 0x63c4824757992e 0x4a44a74e2b911a) (w 0x372415b494f876a 0x1a9449387231456 0x15c43a587410e92 0xa146ee4dc9824a))))) (q (q (q (q (w 0x372432287131bde 0x1f94572879f024a 0x206447f822d129e 0xa162b8883f1152) (w 0x3943f2857b0f3d 0x21d44498a9b078e 0x271c3e18819050a 0x32ec1af879e850b)) (q (w 0x1f0c14281d903e2 0x2234715885b138e 0xa16478845d088a 0x15ee5228e1f1af5) (w 0x15ec54c8dcb1af1 0x212441687d11746 0x7ac0e048938fe2 0xb9425586f48383))) (q (q (w 0x198419f8a1b0ba2 0x15c462e83a90256 0x26ac1bb8bb68957 0x3432266cb51099a) (w 0x1f0c37ac0fd0abe 0x2a6e0fe81f70f3e 0x20642bd8d1519cd 0x30d66028c3495cb)) (q (w 0x18ec43a8ae50fca 0x2b96116864d06e6 0x18ec3f28cfb10e9 0x14f42a58a510af6) (w 0x216c4e387c315ca 0xa1440c822d1746 0x249c4a384aa9977 0xa0c50a4cfb925e)))) (q (q (q (w 0x116c67d87410c8a 0x133268ac5710752 0x1c8c4b9848b06f2 0x2d2c3a587490dce) (w 0x207a266c571128e 0x13346bcc6450c7e 0x1d046bc4d7b85b6 0x36fc3ab879f1af6)) (q (w 0x1f0c454881911fe 0x2a6c68a8875138e 0x216c1168445107e 0x12437984288eaf) (w 0x29545e682e70c2a 0x19142f0875112ea 0x1c7c25089470e86 0x156c2d38a510e3a))) (q (q (w 0x15c43ab853d0a96 0x20fc54d8cbb120a 0xa1422e8445045a 0xb9e1d58e18850b) (w 0x20c2142c28511e1 0x2192214c2851ace 0x2cca22ec84d031e 0x225a30ac18f14c6)) (q (w 0x185622e86150e0a 0xb606882d30059 0xe2c3fa837f1951 0x156c2a58603154e) (w 0x2e46c58d3a85a7 0x7d40ef876b0fae 0x1ff442687b5161a 0x168c0ec84c105a6)))))) (q (q (q (q (q (w 0x157c2a5855b0b4e 0x1d24391896b0a7a 0x18542b8822d0c8a 0xe2c608885c85a7) (w 0x178422c8aa70c06 0xa1421482d30bba 0x169c1cf839885a7 0x1c8c385863086ff)) (q (w 0x19145b4874905fa 0x20bc602871c8733 0x2124449863b0382 0x1a6a0e0c53d045a) (w 0x2da430082fd073e 0x388c30f885d0bc2 0xdcc30188651952 0x180400383988853))) (q (q (w 0x28642e286210bba 0x8b46fb8575090a 0x2862003c3730c06 0xe66311861f1056) (w 0xbf43918a290c61 0x11663228b690e92 0x12bc3db85db1b65 0x18ac50c82eb05d2)) (q (w 0x11642ee8d6f0c5a 0x8b421480070732 0x156c2a5853d0c06 0x1e4b581c106e6) (w 0x37646f3857b0f51 0x7ac0fb87cb0f62 0x1c55341c18abe 0x196a003c96b0382)))) (q (q (q (w 0x1d0c32285dd1ada 0x1c7438f82fd128e 0x3262b88c530192 0x30426c83130059) (w 0x379c3d48b811432 0x7dc0ff87b11bb2 0xdcc06481d903d6 0x156c2af853d045a)) (q (w 0xb4c4b58007154e 0x2162003c2850c06 0xb4e00380c99ae2 0x8b42bd8c350fc5) (w 0x205431d887306e6 0x157c6d387c110b2 0xa14301896b0c96 0xe6600382d31116))) (q (q (w 0xa12214c3130579 0x1344462445992d6 0x18562ee85e50c56 0x7cc3bb84d91b15) (w 0x1d2c37383e503b2 0x1f8c06086150c8a 0x28643118e291c22 0x156c6d387c110b2)) (q (w 0x8b41b984590abe 0x20f440a82850c06 0xe6447d82d31116 0x1e1428aa7000e) (w 0x3062d381df0fa1 0xa163c181f50eb5 0x11a2169c5ff1a65 0x1f6a1ccc52b012e))))) (q (q (q (q (w 0x325c1ac82231006 0x1d7c3c2852b0fe6 0x18021acc7d50fba 0x14ac45844598bca) (w 0x196e08184fe8c2b 0x7dc5b482b11981 0x375c57780028563 0x150e36485428007)) (q (w 0x1a6e46889a91a19 0x19ea364c07f02e5 0xfec3a586850096 0x12e3a089271966) (w 0x2d42035c06b15dd 0x1c8c3a086f3928e 0xdc27f470b8e92 0x340c5d280b7014e))) (q (q (w 0x1fb43c0855f01fa 0x2e3201bc7cb1056 0x1e0401b84e509b2 0x16ac0ec81ff1a1a) (w 0x3f42af822d17c6 0x3434429471f8f96 0x1d5e5a489108ea3 0x11dc0c28d0d10f5)) (q (w 0x16ac38f87ed03b2 0x3f42af822d17c6 0x2dc6c5471f8f96 0x2d44251870e90f7) (w 0x1232449c57112e6 0x224c38e8927128e 0xc041f2448d8ae2 0x15c4663489386ee)))) (q (q (q (w 0xe6620483989153 0x1baa4bac0fd0a01 0x3f468646eb8cda 0x14ac2af89749453) (w 0x23443e589758812 0x986130850c94ab 0x2a6e2b4853f18a5 0x1a577c4091929)) (q (w 0x18745074b338b3e 0x169c260853d0c66 0x63c4914b518b56 0x30c3e9492387b2) (w 0x2f3609a8020971b 0x2f8e5998bd310b5 0x304643a863f11f9 0x2545028acf07d5))) (q (q (w 0x4045934c358642 0x26c62c87d502f6 0x1ecc436899103be 0xd8c61a4b2783b2) (w 0x30145618896986b 0x347c3f64ac38372 0x32ee31b83cc992b 0x36fc04a820b059d)) (q (w 0x32ec432882b0f02 0x132c6638ac3192a 0x13045f187411666 0x1c8c2d3853d0b56) (w 0xb3e11686450e92 0x1f4c3ee852b12d1 0x20245508ce6992b 0x32d42334aa190a6)))))))) (q (q (q (q (q (q (q (w 0x14ac65ac09b0bf2 0x1d044938ba31542 0xb3c5618c950d36 0x13045f187411666) (w 0x1c8c2d3853d0b56 0xb3e11686450e92 0xda64ac3611b5d 0x7dc0ff871f0982)) (q (w 0x1ea201bc1d9112e 0x1f4c0fb871f938e 0x298c4264cc18fae 0x33047138cba9a2b) (w 0x1c8c3a08ac3006e 0x2f8c11686450e92 0x316201bc445059e 0x2664550875106c2))) (q (q (w 0x2e8c68a81f70382 0x2a8666081d91666 0x2a8444b81c10d35 0x1d0416780371586) (w 0xde5f1822d0c8a 0x1dac07e85051a05 0x264c3fe87d70f6a 0x70629e822d19ee)) (q (w 0x1dac18581031845 0x9fc3eb895f109a 0x19841728de8859f 0xb3c1d486010db6) (w 0x11c4380804b0046 0x2ccc26581c106f2 0x2d245f18153033e 0x1c2c4a78741128e)))) (q (q (q (w 0x16ac260848b0b4e 0x8b432287490e46 0x22144c18cb48047 0x16ac260802319f6) (w 0x1d2439189271666 0x19143a0803717c6 0x107435b4023845a 0x198409582e51236)) (q (w 0x22341d48af10db6 0x251c4938b3304fe 0xdc5f186450e82 0x152c686404b845a) (w 0x10141fe8b0d01e2 0x11a405c80b30816 0x7d43b584eb14d2 0x26c2fc86f50f6a))) (q (q (w 0x1ff43eb88851306 0x8c0ec804b19f6 0x1d045998037129e 0x8e5f1822d0c8a) (w 0x19143a08cc71821 0x21b201bc023045a 0x188431d86330bf2 0x14ac4a6404b861a)) (q (w 0x12c43f88d113ee 0x2e7c0818cdf1b5e 0x1c8c11685ab0982 0x12e13f89bd0e92) (w 0x266462c873911a1 0x26f402581d903ee 0x1914599827f10c2 0xdc0118be3045a))))) (q (q (q (q (w 0x4ae0818dac8097 0x219c426809b0bf2 0x9fc4de87fd110a 0x217420d82608383) (w 0x26c2fc863f08ce 0x9fc42989671096 0x35f2130c9db124e 0x337c6d782db0606)) (q (w 0x1c0435982610206 0x54c0cf83790e06 0x1304245870b1692 0x26f43a487230b56) (w 0xdc0e08b4b04fe 0x251c5998be30046 0x12c11686450e82 0x1ecc08989cc8383))) (q (q (w 0x272c6d78509073e 0x150c3a88aeb19be 0x14f44de81c11332 0x9fc38585a70916) (w 0x249c0a9819f1666 0xdc01187490e46 0x1d044a3804b1692 0x1cda025c22d0c8a)) (q (w 0x31644018ca30202 0x22144c188670136 0x1ea20e0c27f130a 0x21b2130c7dd1452) (w 0x308a167c7b30dea 0xb963b887bb01fa 0x4dc172852b1101 0x982167c2cf06b6)))) (q (q (q (w 0x7fc16787a90abe 0x7640e081eb03ee 0x2ccc01180370096 0x1cd40bc402397c6) (w 0x365201bc52b0136 0x1dc43dd835b012a 0x4dc611404b90da 0x1dc43ee835b05cb)) (q (w 0x1ea201bc03710da 0xb963d9875d05ca 0x1ed207cc0f91845 0x169a181c8850dea) (w 0x1d24391830b9a6e 0x1016011822d0c8a 0x8c6aa8d2b1719 0x34ac42685059666))) (q (q (w 0x7dc011869b9666 0x25b235bc40503be 0x248c385c7b50abe 0x1cd611681eb129e) (w 0x8c35b84050d36 0x136430f8c488d37 0x157c6f38b810f96 0x22ea39cc5f512d6)) (q (w 0x7fc39c83a91a8a 0x2ccc2fa8d2b0d36 0x8b43228741124e 0x101435b84450046) (w 0x212c31f885c8d37 0x19143a089271236 0x8c5998d2b045a 0x3e43b4469b8d36)))))) (q (q (q (q (q (w 0x102437d40f98faa 0x180c0ce88851306 0x17dc23446fb8bea 0x1ce6204852b0136) (w 0x386a185c22d0615 0x25ac2af8b81064a 0xc0c0ff84ab14aa 0xc2c59987350a0a)) (q (w 0x1c8c011869b0d6e 0x1d0449389470e92 0x8b4322874b0d0a 0x325c5e689628607) (w 0x1eec29587f30136 0x2a4392430b86c6 0x6cc07a8809151a 0xe445778d1b036e))) (q (q (w 0xd8c130830b01fa 0x1eec26087388153 0x3d629e855f0b46 0x137c70b84d31a21) (w 0x1d74204852b0e72 0x30d43b1430b8f76 0x1ee408080f118c2 0xd6401b83c1026e)) (q (w 0x9fc4c281530a06 0x30d201bc1c10c76 0x1f743b883c1026e 0x168c26087391012) (w 0x2c9c31d80370a7a 0x140c0cb81df03ea 0x9fc4c2859f045a 0x352201bc1d90382)))) (q (q (q (w 0x6dc43687710146 0x3f41c88aef0096 0x3d405481e90616 0x76411681c1006e) (w 0x3d41678260806f 0xdc0f581f703fe 0x1a6c181840503b2 0x1d2449387230046)) (q (w 0x2ccc11686450e82 0x1f4c3fa80c28047 0x2f4c446403797a6 0x2a64e587c28097) (w 0x3d669580371099 0x18b425988b712d5 0x180c2fa8323033a 0x706295869881fb))) (q (q (w 0x7a65e989b110c9 0x9863eb810319d1 0x206442d81031929 0x2ccc13d8905182e) (w 0x9ee01185710ace 0x2da2054c3610151 0x14f41b985ad17de 0xb3e301896b154e)) (q (w 0xb3c181cbb90c89 0x3d62fa80f5059f 0x9fc4af8bd51099 0x8b407a827a864b) (w 0x3d601185731666 0x33721acc5f5059d 0x1f3c13f87d7133a 0x7dc6fa87c4880b))))) (q (q (q (q (w 0x1ea2255c88f103a 0x1f4c0fb83611396 0x272a202c1d9080a 0x2d8433844d386c2) (w 0x12aa03cc0790d16 0x1e2255c637182e 0x10942278455004e 0x12ac013c19f0842)) (q (w 0x1d043a489270dfe 0xc9420281ff0c8a 0x9fc116827b03d2 0x15c42b381531666) (w 0x8c07a85a10ae6 0x272c0fb87ca80f3 0x7a4432889706c2 0x15cc2b88b3300f2))) (q (q (w 0x3e203cc0f50046 0xb942af89cb197a 0x21840fb81ff1332 0x3d403c89bd03d2) (w 0x15cc2b88b3304fe 0x1ff413040798046 0x9fc0f4895f109a 0x15cc2b885671666)) (q (w 0x40c69e40f58046 0x1f3c3e9809b0bf2 0xd8467440f98fba 0x7a64048853134a) (w 0x189c233841b0ba5 0xf841cf86630c22 0x14ac326864906e6 0x34f469f8ca884c3)))) (q (q (q (w 0x277a13dc5f90136 0x13dc13d87f506c2 0x152c2d684c108d2 0x26c2fc82610a7a) (w 0x3e41e681e90a56 0x3e611686371746 0x31641b086f50f61 0x159c07c8b3283d3)) (q (w 0x1b9c03c80230ae6 0x1c8c3a089db0e96 0x8b407a86450e92 0x214c26987ba81f3) (w 0x7640fb899903d2 0x1e459980f501f2 0x1d341238c1881eb 0x36bc0bc812f026a))) (q (q (w 0x26c43289a906c2 0x2eb4468882b0a56 0x15c4599850301ea 0x1ea2011c0790046) (w 0x1e143eb81f117d6 0x3d62108cc280f3 0x3e62d584490a19 0x7a64488ab510bd)) (q (w 0x9866f28c8f01f1 0x1434251853f1689 0x9ee2d585a70916 0x9ec64784c91b41) (w 0x19c4345826100fa 0x1f601280e70ce6 0x1ed213dcab51bf9 0x1f4169827b15fe))))))) (q (q (q (q (q (q (w 0x574072804503d2 0x1413f822d02b2 0x1d720f4c1250676 0xf245f583f10642) (w 0x7ec16980790e16 0x7a40ec81f103ca 0x1a1435289270e46 0x19143a587410e92)) (q (w 0x8c599822d1a12 0x339c2bd8d7280f3 0x169c29e87891746 0x30143c287490e46) (w 0x1e411686450e82 0x38520f4c0230f1a 0x1e245d18ce70af6 0x1e143c681e90ace))) (q (q (w 0x1e43228741180a 0x2da20f4c22d0046 0x343448199018a 0x32cc2d585a701f2) (w 0x1d04493833b000a 0x9432287490e46 0x1f41ac88fe818b 0x1d044938b3304fe)) (q (w 0x1a940ae87490e46 0x3e611686450e96 0x1ec20ccc71f0fa5 0x343a13dc7f51bea) (w 0x291413d89c71bce 0x2bf41cf8199182e 0x301400280f9001a 0x1140628567004a)))) (q (q (q (w 0x30340ae87410d0a 0x494322874b0d4a 0x9fc03c833b03d2 0x1e0a062c22d1666) (w 0x7f40fb878d138e 0x1e60118079018a 0x253c3c28be70f19 0x1e243c88b33045a)) (q (w 0x8c03c87a70ae2 0x266c1cf83f0818b 0x81c0d98183185a 0x1f43e5855f0722) (w 0x2eb4488882b112e 0x39402285090ae2 0x249c391815902ba 0x1d043a486850d4a))) (q (q (w 0x31409286450e96 0x2ccc13f822d0a06 0x3e603c833b000a 0x7a63228c9f0e81) (w 0x1f2a13dc22d018a 0x15c444b82d397d6 0x3e406281f104f6 0x36dc3d040c580f2)) (q (w 0x1b6c33085070ba2 0x2ccc3d385710752 0x1d044a3892700f2 0x8b401180c50c8a) (w 0xe5c4e7890481f3 0x11403e87cb10ca 0x37fc0ae80e51222 0x3e40fe8125181a))))) (q (q (q (q (w 0x1a1435289270e46 0x19143a587410e92 0xcec0028079018a 0x1e6599827f045a) (w 0x102403089290f2d 0x17d467882a10802 0x1e341a9879f0492 0x8c03c878f1666)) (q (w 0x1f431f87a080fb 0x1f601180790f1e 0x15c43d380791c65 0x272a03ec02300fa) (w 0x3f442d40c586a6 0x2e7207cc84d1666 0xb7c15840fd80f2 0x1b9c54d84cd0e02))) (q (q (w 0x249c1fd89470e96 0x1d24391848b0e82 0x183213dc48d0c8a 0x1fd442d89571ad6) (w 0x1ec436a85790c22 0x16ac26085f904f6 0x123442585a70a7a 0x214c63c87d3128e)) (q (w 0x1d24391848b198e 0x19143a0892707f6 0x3f43ab8865045a 0x1d044a380791666) (w 0x8b403e80f90c8a 0x8c1168e0d10ba 0x15c403c8b9e81f3 0x26bc43340f981f2)))) (q (q (q (w 0x662150c63b01fb 0xd644e38ae51a1e 0x3e4150822d1746 0x1f408f8b3300f2) (w 0x14f43a089270a12 0x19143a487230b4e 0x2a9c5f94199845a 0xe2c5f3896f0a7a)) (q (w 0x8b428187f910ce 0xac607c80791666 0xc961c5882511ed 0x19141e6c9ef0e81) (w 0x22341248ce087f7 0xe0c50c8cfd04ca 0x101669c832506a6 0xc942028c8d1119))) (q (q (w 0x101659980f91a72 0x273c43a42b18562 0x9ec3d98109072e 0x1d5c03c887f198e) (w 0xac43228741128e 0x8b459980f90332 0x8ec1a7419980fa 0xdcc6fc839f139a)) (q (w 0x1126326823b86a6 0xfec29e81130332 0x19143a487230b4e 0x1f4599822d0562) (w 0x3dc3a6419981f2 0x225c63787fb0f72 0xa861508bad10fe 0x15c4150835910e9)))))) (q (q (q (q (q (w 0x8b42818b3301f2 0x17dc50442b180f2 0x18ec158819886b3 0xfee0a08dbc8563) (w 0x90423d8d071959 0x2594198857501ee 0x112411d854b0ab6 0x21fc1a98c6f07f6)) (q (w 0xa841588bad1056 0x8b428181990ae2 0x3e403e80791666 0x1e431b88768333) (w 0x17ac43a423b8332 0x21dc3fc80f91666 0x9ea150c19900f2 0x1a942468a9b0006))) (q (q (w 0x16ac3a089270e96 0x19143a487230916 0xc4e387b28007 0xa84433887901f2) (w 0x1f403c823b10fe 0x18dc43f423b845a 0x1e443b823b0ae2 0xc485423b8332)) (q (w 0x18ec3ab863f0f8a 0x8b43228741128e 0x3140cc807d080a 0xe59980f90476) (w 0x15c431d863f1215 0xe0cc823b0006 0x66400187d90009 0x1ecc5128afe8007)))) (q (q (q (w 0xc0f881fd00f2 0x36d453a40f980fa 0xe444cf419983b2 0x6660ec83570332) (w 0x76404c891b1109 0x157c3a089271aa6 0x1ed43eb876b0c8a 0x2ccc11681990ffa)) (q (w 0x7940f881fd0046 0x3e403e800303f6 0x15c40cc88608477 0xe441ab8a4a8333) (w 0x3644447877b0fce 0x8b470681990476 0x76403c80231666 0xc0fd81e503fa))) (q (q (w 0x2e52011c0f900fa 0x259452687a90f72 0x3e401185ff018a 0xc0fe81f103ca) (w 0x253a001cb3300fa 0xbcc13e4023845a 0x102404d89f908ca 0x21d4436899113c6)) (q (w 0xc8c2ef85cf0bba 0x35fc4fc407986c6 0x1f743018acf0136 0x1e401187e51896) (w 0x177459983630186 0x3852011c0030bbe 0x6743478cf909ba 0x1e7c3cb8c810c06))))) (q (q (q (q (w 0x177c2ee8d750046 0x63c4328b330006 0x1cdc70b801a8047 0x102408084d109ba) (w 0x221445886fb0fe6 0x8c3c88983111a 0x8e00185df1666 0x8e011857108b9)) (q (w 0x1f61168e0d0f41 0x21dc3f3894f1215 0x2ccc603803681f3 0x21d421e8aa6806f) (w 0x32fa0ccc5dd088a 0x21b404d8d691016 0x249c43280370332 0x2eb407c8b510e3a))) (q (q (w 0x140c1918d4d0186 0xd8c00185dd045a 0x119201bcb3300fa 0x26c3f984091b72) (w 0xda03ec24b0a56 0x8e4268023031e 0x13744b5854b1951 0x214c553819d0d1e)) (q (w 0x17743fa885b12ae 0x21740018b330bbe 0x8c0a9822d0efa 0x360439c4023909a) (w 0x216c48088530a96 0x2e8c00185df1666 0x8e403e40378f1a 0xdc609407d9bc6)))) (q (q (q (w 0x33ec6908738806f 0x216c43288530ae2 0x8c599822d1096 0xdc3c680030bbe) (w 0x28342238a1a81f3 0x264c38e87550b56 0x21742b88dd51402 0x1774116884b10ca)) (q (w 0x3e401b80230006 0x255c62288528047 0xc2ef85dd10b6 0x54c3be803790ba) (w 0x3f2011c22d0046 0x1e7a07ccb3314c6 0x1672025cd2b0096 0x152c1868d9b0386))) (q (q (w 0x36bc0be81791a7a 0xd84295809b15ca 0x20646e087c30206 0x173c2ee85030f3e) (w 0x167c59980030096 0x34ba07ecba3138e 0x24141238571129e 0x3f40bc8c1904ce)) (q (w 0xd84295809b1b5e 0x206443a8dc10206 0x2ccc1168d2b0f3e 0x3f600185cf0bba) (w 0x2f9c2b8894f1895 0x206448281998716 0x23420e1c22d111a 0x33c420488850332))))))))) (q (q (q (q (q (q (q (q (w 0x8b40e182491aaa 0x1c1443a41999666 0x177c07c819910ce 0xe9c6d441c38006) (w 0x15ec11b87e505fa 0x1f0c572854b14a2 0x177411688191b82 0x21d45d189c70006)) (q (w 0x3f42e78b331a56 0x19fc48242378386 0x16c468423b824a 0x8ec1248cf10812) (w 0x70c00185df1666 0x3f6011823701fa 0x21b4124840919e1 0x2ccc2ef80fd10ea))) (q (q (w 0x31b207ec0230006 0x2cca11bc10313aa 0x1f9a11dc0230096 0x242c5f38571129e) (w 0x92e116888f103a 0x5742d5844d0331 0x15c46f7869d0e3a 0x6660928003045a)) (q (w 0x6660cc8923112d 0x15c452b89f116a1 0x21fc43b8be70646 0x8ec0cc87f910ce) (w 0x1774599822d01f2 0x66607e80230006 0x8da11dcc050e81 0x23f211bc361088a)))) (q (q (q (w 0x99e5998d2b0c6e 0x344a13dcd2b11f9 0x9642d582a30996 0x280450a83610e3a) (w 0x116c17e879f118e 0x177448285710752 0x9f411b879e84fb 0xc2ee8b33045a)) (q (w 0x2ccc133827b1a56 0x8de0cc80fd0046 0x8dc133cd2b10e9 0x2cca11bc0231666) (w 0x15c46d5427b84f6 0x9ec31b8d41024a 0x8dc1338b33045a 0x8c59980fd0332))) (q (q (w 0x3f62ef88528047 0xdc07c81c30495 0x37346cb40f99666 0x21d403c86030f1e) (w 0x2ccc07c886710ee 0xfd203cc0230006 0x21341918363087a 0x1774281885b00fa)) (q (w 0x8c0258e0d03b2 0x1e41168b330006 0x223440c8be68097 0x1df40f28d2b0fca) (w 0x8b403c804b02a6 0x2f12025c0231666 0x13ac534846700ae 0x1e7c3bc852b0136))))) (q (q (q (q (w 0x214a03cc5dd1b82 0x1e34599830b12ea 0x1e40fb885d0bbe 0x8c0ec81fd03fe) (w 0x12c2818b330006 0x2ccc28180791a56 0x7fc0fe81d90006 0x264a03cc0230096)) (q (w 0x1874644841b0e1e 0x15c42af8c1b056a 0x355412288650f62 0x2ccc42d86370c06) (w 0x8b40fb80030bba 0x1e4011804b1096 0x1e7c69580a880f3 0x7f40fb80791a56))) (q (q (w 0x8e0118b330096 0x12bc22183dd0035 0x26c39c8e1708ca 0x18b2025c4090a56) (w 0x2b3c6a88bc90c4a 0x27e4191818f04ca 0x370440c888d0136 0x2ccc1ad80030bba)) (q (w 0x156c27740798046 0x2d7431684b312d6 0x35543018323033a 0x223c2ef888480fb) (w 0x1e4025807d0153 0x1774599859f0a06 0x216a025c0230006 0x2ccc40c888d064a)))) (q (q (q (w 0x37dc2e240798046 0x18b43b784b300fb 0x3e63018323033a 0x31142ee85310152) (w 0x140c02580790c06 0xc2ee8b330b3e 0x36fc1868dce8097 0x8c31f804a80f3)) (q (w 0x26c095885a8097 0x8c2ee8b3306b6 0x2a600188191b82 0x341c4e68cad19d9) (w 0x4ae1a989771b7e 0x36bc4e681cb1581 0xd4c07b814101c6 0x2246338d068283))) (q (q (w 0x8c40a0871b195a 0x31463783531492 0x9ac5ac8dae8113 0x224637835304ca) (w 0x18ec4828c790fca 0x2064054879f10b6 0xc599859f1b82 0x12e02583d90046)) (q (w 0x22648585df11a1 0xa72054c0fd10b9 0xe0c50c8cfd04ca 0xdc1a98249191a) (w 0x1774599804b1aaa 0x8c31f80230006 0x8e153888c8007 0x221201bc0070f3e)))))) (q (q (q (q (q (w 0x20c4433888f0882 0x1c01b885b165a 0x3d441b4037903e 0x1802025c841105e) (w 0x33341d487c503de 0xaec02588750c8a 0x2b5c326879f06e6 0x154c1ec822d0c8a)) (q (w 0x216c40f8007138e 0x2d6c42d4037806e 0x23c2025c0070aa6 0x188432140c58006) (w 0x366207ac4e70c66 0x8ac63e80fd9272 0x2b5c07a831305da 0x139c37489c71b7e))) (q (q (w 0x216c06285530a4e 0x140c01b804b07b2 0x8c06240379032 0x2abc2b386968047) (w 0x21d43228a9d0aa6 0x207c11680230f3e 0x8e06280370bf6 0xf6411689fd1ac1)) (q (w 0x12e3c587a104ba 0x12c16a83a90c01 0x21d41ec881f045a 0x76456b864d06e6) (w 0x8c42d85530dd2 0x8e06280370bf6 0x1a01bc4211471 0x8e01186031882)))) (q (q (q (w 0x18041f288291c05 0x1a9437381ef02be 0x1a025c6450e96 0x170c32440f59bf6) (w 0x63e5a1888c8283 0x8c07a855312ee 0x1c2a9896b000e 0x3d456b879e8047)) (q (w 0x48c3754199800e 0x7bc035815d0806 0xdc5a784890f86 0x11b421080771476) (w 0x1d04493874b0d4a 0x231c32287490dfe 0x20fc0cc88fd045a 0x22fc07a89c70046))) (q (q (w 0x3d6003855312d6 0x2ec20cccd651061 0x70e30184090be6 0x1f92115c5271611) (w 0x1e7c15d80fd18f2 0xf6442d8ad70456 0x149c27381c30046 0x140c003855301ea)) (q (w 0x3d65bb86448047 0x37a207ec6cd0de1 0x14c22f41c39052 0x2b5c42d423188d2) (w 0x223470e80c4846f 0x92e0e2876c848b 0x4a4578426790b6 0x31411b879e8253))))) (q (q (q (q (w 0x330c1a2865c84f7 0x1d2c34281250752 0x99a13ec741128e 0x91406283d91032) (w 0x36346cc42678046 0x154c293822b09ce 0x2064637812a8543 0x9f43f2887510b6)) (q (w 0x3142a9826718f2 0x9ec011822d0c8a 0x92c0d4412b848a 0x1f9463c8905038a) (w 0x149c55786e90542 0x23c46e088190aa6 0xf6401180030256 0x4ae13d8153048a))) (q (q (w 0x276c5fc833d0bb1 0x8c340812a8353 0x8e0958cb90006 0x1912095c0030d01) (w 0x8c47e41c59986 0xc65c88f284cf 0x572133c02304ce 0x21a213ec11f03b6)) (q (w 0xea461c42a1845a 0x21a431b82668547 0x8de11b80c48563 0x27bc0ae85671089) (w 0x20c444287b500ee 0x1d2c3528741165a 0x154c4e3822d0c8a 0x31411b879f024a)))) (q (q (q (w 0x63c43a42d590b6 0x154c4bb82d5031f 0x2b9a16ac85b018a 0x216c06282370676) (w 0x38d2185c2d507b2 0x5721a2c0c50576 0x7bc1b9804b0246 0x21b43d9864d00ee)) (q (w 0x1a943c7882f10f2 0x12e11686450e96 0xd14025863f04cd 0x271c16a830b07b2) (w 0x216c0628553046e 0x234467188748247 0xaec31b8b431be6 0x3142a9897704ce))) (q (q (w 0xe2c529883e85ab 0x2212185c0c50aa6 0x301c185883119c6 0x1a943cf818f05aa) (w 0x19143a089270e96 0x216c4bb822d046e 0x35820c7c0c50aa6 0x2aaa15dc0c50576)) (q (w 0x18043cf81ef1462 0x19341b982bb0752 0x19143a586a50aa6 0x3144e3822d046e) (w 0x3940c783d910b6 0x18fc02542bb8246 0x63c1ec82bb068a 0x99c4e3812301ca))))))) (q (q (q (q (q (q (w 0x31411b885b0aa6 0x48e31b87ca8097 0x63e4148a590cf1 0x12e11688a50095) (w 0x57c0308ad50e35 0x203c07280f70216 0x9ec322874b0d4a 0x99c11686e903b2)) (q (w 0x12c293885b0aa6 0x2bc4091404b818a 0x36fa091c1251b3e 0x92a11bc2b9056a) (w 0x99c0258dc512de 0x92e062855310b6 0x9ee2f884e700f1 0x371c64e832b053d))) (q (q (w 0x33f430e84d50bb6 0x1e2403ccdbf00f2 0x1542f7864d15ae 0xa7e2a98977046e) (w 0x8dc02a85ef00f1 0x18fc3fc405592ee 0x15602a864c80f3 0x19143a082a300f2)) (q (w 0x8b4281824b053e 0x216c062855304ce 0x9ea11bc2450096 0x154c40781030f12) (w 0x154c03c827a8497 0x203c07281090246 0x19143a587410d4a 0x12c12282370496)))) (q (q (q (w 0x314133822d10b6 0xc11682b08097 0x99c281829f04ce 0xe0258883018a) (w 0x54c3be881900a9 0x8b428188830006 0x12c062855304ce 0x5ac1ff8ac88007)) (q (w 0x1ba43ff880f01e2 0x154c64b85271ade 0x12c001822d1c1a 0x2cfa02ac267018a) (w 0x18cc17485db086a 0x139c6df861d101e 0x1542ee85531ade 0x99c06280030096))) (q (q (w 0xc09580068007 0x12e20985ca800f 0x1c2a9896b0005 0x1e128804a8007) (w 0x1d72025c3a31355 0x1b8202ac1f703fe 0xea441740798252 0xebc32f40c59092)) (q (w 0x4ae0858abc8247 0x5ae474864110f1 0x16ca11bc30516d1 0x233a122c5830a8a) (w 0x23e446f89030fee 0x99e18f82bc8497 0x1d14565837b0639 0xbbc54a427b9506))))) (q (q (q (q (w 0xac64b588d6853f 0xac215dc5470006 0x16c427385470ede 0xae40c642d58a8e) (w 0x221c0018888831b 0x151c4db885485df 0xd161168e0c8617 0xc2c001851b10ad)) (q (w 0xc2e16a8547136e 0x2eba1adc3571399 0xa8c370437b92d6 0x151c4b588e4875f) (w 0x146c15842bb8576 0xac616a85470576 0x21fa15dc2f707ad 0xf7644b87ed122e))) (q (q (w 0xfee0fc81e30ebd 0x1cc20c6c01d0319 0x6440884058006 0x235a21ec01d0026) (w 0xc1cd84418006 0x154c32088d28737 0x133a221c39b12de 0x190442b44478b0a)) (q (w 0xc921cdc39b0886 0x268c41b43259a32 0x66c0634443948e 0x14842c28bc08893) (w 0x78603881e0889b 0x1176257801b087d 0x148c1138a911a85 0x128e2708ca8891b)))) (q (q (q (w 0x321c2da85bf0afe 0x12362918227091a 0x342a255c5851635 0x7a246c48d0e0a) (w 0x4440b0843f1562 0xa9c14d82571626 0xad415581a30a46 0xfcc17b89fb053e)) (q (w 0x89c24683630612 0x155c2708c868223 0x20d2088c11102c3 0x5dc5ec82578266) (w 0xd8c0d185230222 0x1d82088c227091a 0xc2414f811118aa 0x12341b18523044e))) (q (q (w 0xa9e2bf82d48223 0x5842428acf133d 0x89c1b182a70222 0x89c5488523091a) (w 0x263452841118a46 0x7c00d8b8307fa 0x2a3c2268485002a 0x89c29182a70222)) (q (w 0x5340a283fc8223 0x574012815882c3 0x13ac18f80d4804b 0x279c2aa836e81ab) (w 0x4245fb42d58b6a 0xc2616e833e85ef 0x64c242859503a1 0x1cc431c854b07ae)))))) (q (q (q (q (q (w 0xae415982ad073a 0xace09c849507fa 0xace15983970e7d 0x1d0c39f8d6f0c89) (w 0xe9c0f583e10dc6 0x8da1b1c66b07fa 0x82c1ce87631ade 0xdcc15981d90356)) (q (w 0x1cdc1fe82b9055a 0x8dc0df8730846f 0x1d3c1b983630fb6 0x8de40087370e2e) (w 0x2352158c5830561 0x29fc19942b38006 0xc42a436386ba 0x180c6c4444d90ae))) (q (q (w 0x105e6fb8416891b 0x180224ac405104d 0xea432e44cd83d6 0x7400c8494899f) (w 0xd8445644958026 0x18e43a644d38472 0x64009801d0cce 0x154c2aa839c89bf)) (q (w 0xcdc1aa8237102a 0x22b40df8aa909a6 0x1cc428f87f50f26 0x1d3c15c8239055a) (w 0x8de00c8013003a 0x8da156c239157d 0x1c6211bc789092a 0x22b440642b98472)))) (q (q (q (w 0x1fd43c4823706be 0x2e5419a439d8472 0x191224ac2390032 0x85439e44d39676) (w 0x141624885b489ef 0x15fc283c5450b69 0xbde2aa82f68a1b 0x19442e585570829)) (q (w 0x14c60a58674882b 0x15e6291813913b1 0x2fe2c6820f017d 0xf460ae83d102bd) (w 0x28aa2bdc0030f49 0x40427e459d823a 0x214048874e8b43 0x14a42aa8c3e810b))) (q (q (w 0x309c54f84fc8123 0x17ae0ff8a6c8ba7 0x17be18281e707c9 0x1e1a2f8c56f0e01) (w 0xb1615582c505a2 0xb460a181490e99 0x21922fdc63d0111 0x21922ffc9150e0e)) (q (w 0x1794306c8490492 0x6542ba462791a2 0x1fbc48a8e170ab6 0x189c2bac51d0812) (w 0x562313c8e10c8a 0x19d60f887c716da 0x329a2bac57511c1 0x1fb444b828d12c2))))) (q (q (q (q (w 0x7640ed81ef0d82 0x20ac3138dd30e96 0x15d44688077047a 0xfbc4b087ec8cff) (w 0xfbe41581d903b6 0x258443f8b190fd9 0x24bc1f6839f062a 0x57c350869d05fa)) (q (w 0x23ea1f7c82b07de 0x389449d89a70aa6 0x1dc33f83ef112e 0xcbc42487cb0bf6) (w 0x9241278109065a 0x2344072823d11c2 0xcbe3d388650aea 0x16e42a2855108b9))) (q (q (w 0x26a419743ef8b6a 0x11762ff88e0865f 0x5dc2ffc35f10c9 0x1a0607c89148cff) (w 0x319437e85670e41 0x212404e85e51566 0x23443c084cb0d02 0x1a2c2ff81788d17)) (q (w 0x174c33f81d90446 0x2c2c27d853d0802 0x17fe28f84fd007a 0x15b41f1825f1355) (w 0x1f2c1d3837506ee 0xf7448580890fda 0x18f4105821710fe 0x132c26387810c82)))) (q (q (q (w 0x1c8c2d685a7094a 0x1d043a486e713b6 0x5d40ec86270e96 0x13ec29e88bd1222) (w 0x147c27e803d1616 0x17fc712889711a2 0x23ec4708575065e 0x14d444d408988ba)) (q (w 0x106c31785190976 0x115c22982fd0982 0x1d2436086ff051a 0x8f442486270e96) (w 0x10042e98c2709f6 0x13f401e8b0b0b86 0x17fc71288d10a3e 0x23ec4708575065e))) (q (q (w 0x85e044806108ba 0x5dc3c081d908d5 0x100410b8297012a 0xf458584fb0a7a) (w 0x3894468851f09fa 0x23842ba832f0bfe 0x224030845d11f6 0x1832044c5750bf6)) (q (w 0x1d2c352815d00ee 0x44c2ba88d10c4e 0xf416887ed03ca 0x1e9c470832f09fa) (w 0x256c12942178112 0x38941628681122a 0x15d42e9821704bf 0xcbc27e85c3007a)))))))) (q (q (q (q (q (q (w 0x2b3448a421791c2 0x23ec31e8216852f 0x85e470832f052e 0xf431e85c304bd) (w 0x12dc25d851884bf 0x113c5b585a285a3 0x2b463280ce87bb 0xaac18982f91916)) (q (w 0x226c312854d0a6a 0xf74260862b05a2 0x1bfc3918b570f02 0x234412f86270e92) (w 0x100461380890f4e 0x174c2fd853d0b86 0xf410b863d0aea 0x238419784fd09f6))) (q (q (w 0x33c14b88fa819f 0x2c5a067c32f11c2 0x13c40a0421780ee 0x50648a88e1019e) (w 0x5042e286031229 0x85c2fa88488283 0x97e2ee874b0d82 0x389443287051229)) (q (w 0x242c43f825f0c4e 0x234411e863d0c82 0x23ec04487a70aea 0x23840a080cf0a36) (w 0x151427d4089920a 0x5062a88c3c819f 0x118a12fc54509fd 0x20e27584350106)))) (q (q (q (w 0x245214bc5e519a9 0x238404488ef0006 0xbe6542831c8113 0x37da197c4890805) (w 0x104c59a43dd8b22 0x28141748a1088bb 0x13ea235c0b3140e 0x37c29d448981ee)) (q (w 0x322a067c0cf0afe 0x79c61840df8b12 0x3024067810c894b 0x33e2a2851b09f6) (w 0x12de239847d0ac9 0x12ee5c1842b0029 0x14d425884911951 0x15d62078c368adb))) (q (q (w 0x34922d1c5451951 0x4f412b45fb844a 0x436007810c84af 0x24c2251c4d50945) (w 0x15fc25145ff83b6 0x168a2dac5b50b76 0x146c2da8a910282 0x16d63db85b88b47)) (q (w 0x32a2306c8ab0cbd 0x11344314625830a 0xc445678aa68c4f 0x21644e885a28cff) (w 0x1a063028bbe8b47 0x18f4054468b9bee 0x1a3e45b88628153 0x216c05487ef032a))))) (q (q (q (q (w 0x199470088628d2f 0x1a6e16f89aa8d33 0x18f42e382c51815 0x218a162c63912ae) (w 0x18e443246a18ede 0x5844e0884a8d6f 0x106c28c87f50226 0x1d2434286ff08a6)) (q (w 0x1a5c33286450e96 0x32da0b0c0770802 0x171c31782950526 0x126c257883512ae) (w 0x147c28c82c505a2 0x381a149c41304ae 0x1ec442c864f03ee 0x1a5c6278cb9116e))) (q (q (w 0x219434c83a910c6 0xa56320884b0c72 0xa5442680f910c5 0x255c20482c50a3e) (w 0xbf40fb845a852b 0x3e431787b1109a 0xed44318957189e 0x12c442588590fa6)) (q (w 0x19042b385850b2a 0x219414a82d10526 0x104c28f82570c72 0xb3a149c2c50812) (w 0x32e442c81fd0cd6 0x1a5c2fa82930f1a 0x1b40328672852b 0x12c618185ac858b)))) (q (q (q (w 0x168234cc6650d6d 0x95c42d88550826 0x12bc226856d0a32 0x16860f884b08adb) (w 0x16843c6851f0ad9 0x154c3d888590d32 0x134405488550abe 0x15b6226853d0982)) (q (w 0x15b62b688b710a9 0x168642681fd0961 0x218a2d4c5770b51 0x181c5df456d8ada) (w 0x15dc1d686608d9b 0x16442ca8ca88dd3 0x1bc60a188348dd7 0x11343f78195116d))) (q (q (w 0x2dc016444d90aa 0x16aa016c30f0422 0x216a37ac57703ca 0x128c2d8444d889a) (w 0x16c618185aa8947 0x189a298c2050a61 0xed442546278a06 0x2a622280a88df7)) (q (w 0x17d414a80f91099 0xa563398b4081f3 0x251c1d88aeb0d35 0x19146fc87410586) (w 0x79433283ad08b6 0x2c743a0469b8aee 0x3a436a470b8c8a 0x57c0ae80d90cf6)))))) (q (q (q (q (w 0xd5c14d447188e2 0x18403b882d04d6 0x26ac42582bf08e2 0x213c38583b7076a) (w 0x1a94020800f10be 0x1d044a383b10e96 0x8746ed429b8c8a 0x2bac3d88863073e)) (q (w 0x1d044a3829b0a7e 0x79433287f50c8a 0x2134193853d0aee 0x213c42f84c30d36) (w 0x79424585a70152 0x1bd42bb8c5b0ece 0x283c43140a98cca 0x218a14dc53d0fea))) (q (q (w 0x218a1abc853089a 0x404568467b959a 0x19941da8afa8dab 0x104c42d470f8aee) (w 0x95c080851f09fa 0x13e43508df684af 0x218c226885b116e 0x17d414946a18a3e)) (q (w 0x1a5c2eb825d105a 0xa4e42d863d10ba 0x9742e285f51059 0x217434b85d70526) (w 0x216c43186030c7a 0x212c28c841b01ea 0x147c12b86970c82 0x1f4c1da870a81eb)))) (q (w 0x212c07a85670b2a 0x219434b86a10c82 0x199c43240f58c72 0x1a6407a85a30c72) (w 0xf581ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16980287575),(2,1491011),(3,1062975420436488325),(4,13909313446075121041416),(5,8043649714781443809426),(6,2435096330065307287556),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,1139537163856961623),(18,1261025489527685125),(19,465560778405296640293640415946263891214352),(22,515044718680813029445344657553),(23,11474451344426015399991),(27,812120101642940573180854870041),(29,7342691439533838475398),(34,11437373169105750794247),(37,21103644591356310488466182758950354988),(42,702640713217089569),(44,1652879341253935148),(45,38387195238940657437827097),(47,59848285192545700758487175),(49,10330568516987066195975),(53,10330361346456203501573),(60,11843381700307326525471),(61,1031430430090764457),(62,8707908163813171175630),(64,6383334645262242160775),(65,8560329692229227651207),(66,7895967656007152246870),(68,17047003262),(70,53198971783196262018416773),(72,9408852904616689639577),(76,7416379340485500854417),(80,8449455562006065258644),(84,7139940549108923778316337406009369),(85,130302598054029),(88,140202833731774),(90,4422080338314117699579800034803847),(95,8301967165713808564359),(96,7139824176095880555163367680311325),(97,9334921788944721109145),(98,9371765736939972976680),(100,139103254880352),(103,68010157995618205814718616),(106,7416370328337436999816),(110,7822243731756700311687),(111,557138307605708116860219867270),(117,1013428127148531847),(122,118211795648665),(124,5132016671551792639942913930199209),(126,11990775497364351410180),(134,6641530511650192507015),(135,58035486826500206351319188),(136,1139534415212847257),(145,14093889002891697938487),(147,1396163717401862163),(148,15237582609869884022815),(149,1031441425005715589),(150,1139534415213011077),(160,1013428677710028960),(176,20280743991125949540850655107889893793219347816473),(181,7181353014),(191,1049465172316979241),(198,89620802142363),(199,8215069157966257656968425051930630),(202,1031442526463713481),(204,8301791526421677801502),(206,1062977069368484009),(207,548888),(209,1139516820744904864),(212,1022571721747150195295640870967),(222,86441664369572614550757395),(223,990910129817165977),(224,64382716314351885230456980),(225,2150098845719558013830939430526982),(226,4722834905064345624601),(235,1860056471401144382),(240,10330361345906179227665),(244,4722834908913777172505),(267,732891939128613175295111102489),(269,1139534414273028249),(277,1139534415078727881),(278,16979599447),(280,8560262142083443753095),(281,9408708773487171616928),(282,1031445275242733716),(283,12886237208),(285,1697904892637011999),(287,732948758678915954975743197188),(290,68010158000121807321170079),(293,138547592691784),(297,810742502202318980),(298,1026915284316102788),(303,1013430326977396884),(304,36176090920622336361166091219535441947587531423753),(305,10847144907794660253702),(307,837766849148240017),(314,8523328117689812320390),(315,1035927981531660455),(316,972894627433259077),(317,68009198625297191075578015),(318,10330568511489306730504),(322,5756068777312087449624),(323,626455997486003358519539269791),(325,10921269704093625294886),(327,11843278096073809494024),(328,1035941177416278159),(330,32154463441853626794769500527366956876862576443396),(331,10920801280799883427865),(332,828762947890700311),(333,106114953101405),(335,869295894897680544),(336,9372085527155850346583),(337,15237582609869884022809),(339,1139534415481471191),(340,3910984495092619116572),(342,139103590449315),(344,139103322202271),(345,139103254085719),(347,103367843486942513972305945),(348,125908377215139),(349,9372022455321329352886),(350,102266259734690),(352,89471284018418509091504132),(354,14647043593583743614985),(357,139100369068205),(359,626467786025125371283482615840),(360,1076479072627450006),(361,9372085517261118357532),(362,557140121031362547201057448082),(367,14093889002891697856559),(368,8449622216635707891860),(370,3732381837958938151758736755228688),(371,96718788507646093580116000),(375,139102583783488),(379,1013428127954018461),(380,564558995521734344775589757090),(385,23690477672),(388,1396149973036703791),(389,1139534415682822301),(394,869299743725289634),(395,4685909891719199383577),(397,869296994543485073),(398,106115355779234),(402,1139516820879220905),(407,178126320082948),(418,1139537711398584407),(419,38690312169093846274596905),(422,959377233696465029),(427,1474632),(428,1031441426146468004),(429,7121298996998146695318),(433,7121258459653295325332),(439,981889732597473426),(444,106390195064580722116526109),(445,9335119975368422367364),(446,869298643609600157),(447,57730930825091898036420640),(450,1139514621251829917),(458,16980025517),(460,70126147105815334436937873),(461,139103321989303),(462,1335320),(471,11843381700307326525465),(472,14093889002891697938463),(476,55617081744409742328144007),(478,1148524020670759074),(483,9335011874132817518745),(486,207264250781718),(488,693267278405315654609350492166),(490,864796144030818462),(494,69219231389185426411004063),(503,569520428339955512702639071392),(507,80273342496835),(508,96718788372538105765789725),(509,711647910324084761),(510,887298196832829572),(511,896305396087570564),(513,178125984538628),(514,1139490979067232343),(518,1044961021121699973),(522,5132034006641720479392181295284356),(523,65894316409826377138217092),(524,38552236792101641221865176457194561668),(526,1540300897388191817),(530,1540287703248461831),(531,8412530502476195242009),(532,837766849014022289),(541,1035945575865450695),(542,16980295843),(543,1035941177416278150),(544,16980410455),(545,7379454317793766481929),(547,8302025743849005637833),(548,5517045693221328547304735892447240),(550,16980189364),(552,968373436022988947),(556,38688319745070959851544608),(557,4685896368825487982624),(558,567040919343837847599174451333),(565,345764107516461581816024105375965100703879),(566,70373643673641),(567,1031423831812808851),(568,3122248622971962786157347923765678184620687366),(570,923326993851793540),(572,959367336615452819),(573,932334193106534532),(575,14093889002892771729467),(576,986377388634980484),(577,7140220307840622786016731407319048),(578,119860593524899),(580,990910679572979859),(581,12987084341976450572320),(582,139103724937380),(586,959367887847710748),(587,139101979844796),(588,564567156693426008650593599645),(589,8191327264457945718919),(593,8302034753247485034676),(594,96718788228421267012968465),(595,2251609936497483573855380341899308),(597,8302007728900203085969),(600,4722834910563380363296),(603,1135030266232430748),(605,8043748802220925706402),(614,38689463587320367321415711),(615,14093889002892771729463),(617,4722834874824755691540),(621,1135030815786934473),(623,118208439787585),(634,106390194929471084095070233),(635,8302007728900270465183),(642,8302034751047857709216),(643,8302034752697594978464),(646,8302021240249378316448),(647,1148541614802854033),(664,549710363957796167558068674705),(673,32039965719552235623956508),(689,631425893153955256571476222114),(693,119688342092277903713206338),(694,14832771252),(698,8449622214436684669076),(700,1013428126947205273),(701,117108189618200),(715,1135029716073299998),(718,84628386289094863456772113),(720,475423381470303594437505843225),(724,316951037030912840300000182303),(728,4722834910563514581024),(730,77077323035183657610887328),(735,1013430876934627488),(745,8597155632979574562964),(757,96718788372538105631416337),(759,96718788228420167501340689),(760,1002763471934474052089535889474),(765,1013430876934185105),(767,38385424085766414564270088),(768,4722834892969180889120),(774,4722938491703528972310),(775,1135037413527748780),(778,1031441426146336916),(779,1648386740299874350),(786,7600977391659036942491),(787,1474647),(788,1697914241036107814),(810,11806488200064943783967),(813,990909029164687513),(822,1751936540138848260),(823,11437553313091718209561),(824,1769950938648330244),(825,1787965337157812228),(826,3925312307085858225958623925584360120349040660),(827,1751958533056086060),(828,1823994134176776196),(829,1013428677709824148),(830,3514711),(831,1139536612759576738),(832,127008962617540),(833,99135754491495030840434713),(834,3547447),(835,227052842434582),(836,178283314408939000453610389508),(837,8523427206229543993549),(838,27649900648),(839,121510330745012),(840,1139540462862344349),(841,3547409),(842,3252501),(843,118211795648617),(845,21103644626024374059932012785707507737),(847,3449113),(849,3514649),(850,3547417),(851,1013430877136019610),(852,3547423),(856,262474118076930293647676858374),(857,3252519),(858,274853518764904977228000968708),(859,14429880446),(861,3449129),(862,3481897),(864,3547433),(865,1769972931565568044),(866,869298094457921684),(867,1783483730447679532),(868,55616491349509745386070151),(869,1819512527466643500),(870,127008962543789),(872,11806488200064943972400),(873,1265541734411264025),(874,972894627769163909),(875,106390158035981836829073433),(877,207262103035942),(878,108313439338637),(879,76169447894176891979350046),(883,3547457),(884,115457138711697588155326495),(885,1004420928095289503),(886,3252549),(887,3318085),(888,7932910687049342828676),(889,124834577959568931614744608),(890,106390195064580721378320409),(891,981902380337037398),(893,819754096751271967),(894,3481929),(895,3514697),(896,14942340130748496445506),(897,14610298737421724516418),(898,139103590424757),(899,9335065929424987136153),(900,80273342496875),(901,576530578271879230),(902,207264250781766),(903,4685909894467307175967),(905,423386197419933718),(907,756685010740740136),(909,125354124558468),(913,3514721),(914,900800198816596040),(916,31435871654534059164729352),(917,38690312196115996344827942),(918,3481959),(919,3837386676580274069545),(920,116558031536260),(923,864771401797632064),(925,9298172429180926763038),(926,8302007728900270194847),(927,138548264091780),(934,1143994578694602878),(935,963850593599782998),(937,1144052858179797087),(969,99516071190662),(970,684627416702812184),(977,14905541226988472623148),(981,1013431976445812881),(987,140201759989950),(998,139101979811997),(1005,711649014467035166),(1012,8449599696438547423365),(1015,1031445275377049801),(1017,1031441426146336915),(1019,1031448024021803144),(1024,819735405523927094),(1026,1035908187637710950),(1027,1148524020469325969),(1033,65289853477490068022427795),(1035,869295345544478880),(1037,100616589090889),(1040,1008886589873487968),(1041,8302034749398522790045),(1044,14942159953224739758086),(1050,98965845491844),(1064,4401810305995681375456423547379846),(1077,1139536614907093149),(1085,62871669679760696973426833),(1097,96718788228411921164140573),(1103,8412544059460069523593),(1105,1396163717603188767),(1107,238048428613654),(1108,15237582618668124790857),(1110,959367887847719065),(1111,1031425481885687956),(1112,1031443076219478164),(1113,3837359652233596502033),(1114,96718788372538105765634065),(1119,126457260343401),(1126,9298064320797154025604),(1134,1139536614907257008),(1141,1139511323186667673),(1155,12953255960),(1159,17114824758),(1161,10920940888539839766533),(1164,96718788228420168440864797),(1166,14093889002891697905695),(1167,70126220906302428560302276),(1168,31133418915280303409061913),(1170,106115020071065),(1171,3383639),(1173,255044061059611549399232200712),(1174,31133308234815862091358230),(1175,3383607),(1176,38385424085766964454301704),(1177,154485544902678),(1178,2287643980713353723924),(1179,1135008823070081048),(1181,139654889218113),(1182,7895855029175781105673),(1183,154487692648470),(1184,3468379716618840883208),(1185,28412966823192977729568785),(1186,1013431976714764495),(1187,3383679),(1188,56826191963905616159858828),(1189,689133764974657566),(1190,564565947324812474808181899412),(1192,576530577130709023),(1193,1013428127551529110),(1194,972894630990749829),(1196,1941716),(1198,1134995623226376222),(1200,869299742987010207),(1201,65289115531152180200521864),(1204,990910679572979865),(1205,16980418780),(1207,139102986444981),(1208,12655042948649678766112),(1209,12986944728737795022880),(1212,119307280056392),(1213,64987179143083960426365063),(1214,9335065917328211706009),(1215,139103792046276),(1216,10330613552982870097937),(1219,68009715161149554038136982),(1220,8449581677641186459844),(1221,1013428677710029001),(1223,8191327264457543114887),(1225,14093889002891697987639),(1226,2629943),(1227,57429843203460139597349006),(1228,10268876828),(1229,869296994543542434),(1232,4503239674595318867594980774559892),(1234,109961431654472),(1235,139103590645948),(1237,262470492037476332793191841836),(1238,959370087072440467),(1239,1148557006153883817),(1241,17114497078),(1242,59848580340445931772117127),(1244,10537345173),(1245,1139529467276009625),(1247,105015844151461),(1249,139101979771037),(1250,1139540462392541341),(1251,139102516584605),(1252,1139511872942481556),(1253,1139527816062607517),(1257,1013430876733087897),(1259,21542994024),(1261,3383655),(1262,1139541563179573456),(1264,9335065933273479381197),(1266,9408852906269245431961),(1267,1013430327178428571),(1268,139103321890973),(1269,1013420428419661977),(1270,7969880750134456926341),(1271,227055460081686),(1273,7969862734086948462728),(1274,968358042658701342),(1279,65289410566464070132859025),(1281,138551351058559),(1282,345764107516461582118808967110381446242440),(1284,1044961021927170212),(1285,711652310518341665),(1287,1139531664957227170),(1288,59847953106111429574983815),(1289,21269757558202401752478737875666731016),(1290,4722938491703528972326),(1291,76471494881601874731278361),(1292,1139514621721690274),(1293,1540300898059345990),(1294,1139531116677685405),(1295,96718788507646094117044256),(1296,5152281742740121736583994464714894),(1297,846777897163399315),(1299,8302025742198798286993),(1301,10330613552982870114321),(1302,11806713414681264373792),(1303,1071986469256175665),(1305,8302034753246813479069),(1306,1134994527540666500),(1307,1148548761964232863),(1309,12618036865012607426579),(1310,851279847053607069),(1311,999920078253449373),(1312,139103792046244),(1313,101167217877140),(1314,140201625632927),(1315,756683907134595081),(1318,864776896871931929),(1319,391851654179504150),(1323,819741999438700567),(1325,139103322218524),(1326,10330505466592283009046),(1327,8302016734450324963473),(1328,62870636653085369849487502),(1330,716158662482231443),(1331,959354142341644435),(1333,1396151622304055327),(1335,12101681162681919782980),(1336,14093889002891228225567),(1337,58337681387915715420618897),(1339,7674633752569565028488),(1340,1013428127954141332),(1341,631407757753825344061393076372),(1342,3468379716618840866835),(1343,869298644079460514),(1344,4058752127205888016406),(1347,8560226109437797523465),(1348,1031424932129874068),(1349,7969822201690503454853),(1352,1013428677844263072),(1353,96718788507646094385348637),(1355,7121271974299998347409),(1356,981897982156013608),(1357,106389051204313066236018717),(1361,66497856896837421320347796),(1362,126457259827241),(1363,16980418748),(1364,972894630655205529),(1365,10330568524683177787400),(1366,1071982620496699568),(1367,1013431976714739913),(1368,8302021240249378193558),(1369,99135754491495030840434705),(1371,67102393539577835217404049),(1372,16912932990),(1373,9298023808193663434908),(1378,71939277553794800009076881),(1379,4259616578594857141790073091914923799635935276),(1382,1139534415280119956),(1383,1139516821281816738),(1385,139103590490308),(1388,1135007172259405847),(1389,968391031027835033),(1390,120960574455877),(1391,1031442526463664276),(1392,7047444454062500708488),(1393,103366442524805),(1396,14647012062339038109700),(1397,14093889002891899527230),(1398,7822234725107067043972),(1401,16912465974),(1402,119860996194508),(1403,1148548761762930847),(1404,959372835784401053),(1405,38690312137563702892675104),(1406,1396149973036507155),(1408,869298094457921700),(1409,77075699505508196780597405),(1410,77075699519013497903227025),(1411,1540282755445891091),(1413,9371914347487110922366),(1415,9408978994413287415970),(1416,7859123709654858776708),(1418,139103590228132),(1420,1396149973036556313),(1423,139102449574077),(1424,990910129817329812),(1425,7969961827575153287318),(1426,1540287703248609302),(1428,9408708775685859303581),(1429,9298118379386046660742),(1430,1139534415078629557),(1431,1139512972454248610),(1432,19932381288),(1435,106115557138460),(1436,72241213829253783685759111),(1438,1697874653382623240),(1439,7859209291242790887558),(1440,539065757831043960501898758054120083685405),(1443,968391031363379333),(1446,18858639464),(1449,2435096331165020241924),(1450,108312969494662),(1451,99135754568056224505602065),(1455,3088713),(1457,106115557138606),(1458,108202919607636518030991401),(1459,990909029164687517),(1460,3837359652233596502048),(1463,138551351058529),(1464,14093889002891899428926),(1465,1396146123605008409),(1466,76170591758970140203647124),(1468,66800715437450194964250757),(1469,869299194304913553),(1470,7637744768021773295756),(1471,8412688192242478907524),(1474,8412688192242479177875),(1475,69823915520285844989608071),(1476,1144052854421200991),(1477,1396163716931960851),(1479,1396185707835744278),(1480,122408425186410819356295234),(1481,9297848146915528572982),(1483,7674633752568625479820),(1484,176475777458198),(1485,1148531715977003167),(1488,972894630655205523),(1489,16980287693),(1490,7674633752569565028492),(1491,7859141737249185743005),(1492,7895918079571503816727),(1493,7140220307840622786017830919241760),(1494,1144031963700273247),(1495,1067478469435760772),(1497,59485103004315633721503244860258795536),(1498,7674638256168252850309),(1499,96718788228420167769726993),(1500,3088737),(1501,7859218307238809895077),(1502,106390194929471082819952657),(1503,129757876101316),(1505,8302007724501753913497),(1507,65289410679069454651039877),(1509,139654889218145),(1511,7342659926432953843847),(1512,7010591510958125006983),(1515,1049447026616762533),(1516,7969822190145161560199),(1517,959370087072440477),(1518,8412544059460069523588),(1519,62870636653085369849487496),(1520,127558718234797),(1522,84628386433217748785111057),(1523,9334921795542260662431),(1524,6004063715513162776193889242218504),(1525,139102516682909),(1526,66797874472201616846471200),(1528,53198824209243672341971077),(1530,1031448024491663561),(1533,1139540463198052540),(1534,62870046285209169761992837),(1535,1540300897387798553),(1536,1540278906014588953),(1537,68010047216058627024666772),(1538,1860034479222349855),(1539,1540300897387995167),(1540,120960776315013),(1542,10330613566177009647636),(1543,16980222140),(1546,188570405363734),(1547,140202632143007),(1549,9335115471767049879709),(1550,981897982155882520),(1551,959370087072440473),(1552,959366236768223379),(1553,55616823417926319323906193),(1554,1013431976714305681),(1555,118761551667348),(1556,1035947774888738918),(1557,8707908164912011411631),(1559,38688024583653881769361430),(1560,96718788228421267012976657),(1561,1013428677709635732),(1564,1860034479021023257),(1565,8191327264457945768071),(1566,1013430876934611104),(1569,10330505461644010897425),(1571,314467903397401870129397424169),(1574,1139528917520589001),(1575,1139528917520195737),(1576,65289853472986468395065491),(1577,12986944728738600329248),(1579,1040457421158785193),(1580,64382716314351885700243604),(1581,106390194929471082820001809),(1582,1540300898059345942),(1583,959372836119945369),(1585,1139534415213011140),(1586,999917878961578119),(1588,106390195064580722183634975),(1589,68010268423848631332905102),(1592,10330568530181138620424),(1593,1135017066924613713),(1594,1319590975911280644),(1595,115457138711697588155506750),(1596,572004985794191385),(1597,1008926177124515936),(1599,8194885800189954724826600075165725),(1601,10330505479785952755729),(1602,860289795288826018),(1605,67103352950438944727810182),(1606,1031427681043259561),(1608,1648378493358686257),(1609,1031424932129742981),(1611,990909029500002437),(1612,17114824806),(1613,1148556447135899687),(1616,576517931069268006),(1618,1396220894757969961),(1620,119860593524916),(1621,10920936392637465042952),(1622,7010591510957722427527),(1623,1860034478551121945),(1624,33551602663459632861003820),(1628,139103590686933),(1633,1697904892972556313),(1634,4219246329085289787507094672441476),(1635,1860043277261791305),(1636,1013431976714297489),(1637,170437120548902),(1638,13909417045358889328681),(1639,11806767457327036948528),(1640,138553096519884),(1641,1697913688528707625),(1643,125907236200617),(1644,28253880424),(1645,58337644489923968843964578),(1649,84628017435285879810891796),(1650,8117288054694178029629),(1653,1148522919883980959),(1655,5756032705080064180249),(1657,140202632265839),(1658,725166961448943632),(1662,102266461036706),(1663,60755385385630143480086664),(1664,6420241645857945133211),(1666,77078355922221554608636057),(1667,860288145685758111),(1670,990909029500002452),(1672,981897982155915292),(1675,3800421132487614603289),(1678,68009493773203469805756551),(1681,68010047175525681025196180),(1683,1013430876330262687),(1684,16980345037),(1685,139103590326441),(1686,1135000025098764425),(1688,8301904129064263000223),(1690,1013431976714281105),(1698,7647042894575097187513856241942583),(1699,1135007722082852996),(1701,66499000473372251483439244),(1703,62871780364728738858016904),(1707,99135754568056224505733137),(1708,16980418621),(1709,1139516820946329768),(1710,4685864824934183936020),(1711,127007486189734),(1713,4219253766397522424581977686638737),(1723,981897982156275784),(1729,1062977069368598703),(1730,8264843959344669401113),(1731,1139540462795194525),(1733,62871669679760696772010126),(1735,257511174986999933356833144849),(1737,9335065932723052052508),(1742,626467483794107376170584940706),(1743,10330469431197724491796),(1745,702645111263600673),(1746,69823509782005809321148549),(1752,1035951070872674400),(1754,734172511369699361),(1757,1013420428419653785),(1759,1139531664151920802),(1760,126459139653737),(1761,65894058146376852752597022),(1765,9335047913926496157736),(1768,4722834874824755675144),(1769,4722695268184579317780),(1772,139103053307932),(1775,68009715161141307633746065),(1776,1139534415615656142),(1777,1040457422299799716),(1778,106390194929461736971173917),(1780,14905446628856040898589),(1781,10330505459994743455761),(1782,15503884414),(1783,15237582615368918556697),(1784,10367642179909596930073),(1787,1031444175731146949),(1788,38689463587320367321415705),(1790,1139527816666578972),(1794,1697926882869567510),(1796,812155164550267830263058317320),(1797,626464157218677831915835392145),(1799,1013430876732858516),(1801,62870046294216368882516103),(1803,1139531116745236676),(1807,140201625510047),(1808,257522661479593916890608091144),(1810,139650862686305),(1811,1697913690676453449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696219 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a12bc1071621 0x1bac3e981e50606 0x3d43c68665184e 0xa4e29e85670d2e) (w 0x21642c285511951 0x1bc2149c5350526 0xa4c27d45a38292 0x58407c882c8527)) (q (w 0x1024209885d10a6 0x1e3442d88630c7a 0x3e6149885901ea 0x13f20b0c57709e9) (w 0x218a07cc67b01f2 0x103c42d42938ab6 0xa4e14984f909eb 0x32a42e2c54d147d))) (q (q (w 0x52428c84390cf7 0xd5c05487d30dd6 0x1c8c14980f904ae 0x1e3433286450e92) (w 0x4321abc69701ea 0x2ba4381410d802e 0x214c6f2806d0d33 0x213c65484bb0942)) (q (w 0x1a860f887f510be 0x212c350847d0d1d 0x57c08985190c82 0x394269874b0d4a) (w 0x1ec40f8837901f2 0x19143a4872306ae 0x1e3414986650d2e 0xec29d468f81ea)))) (q (q (q (w 0x212c350868f09f2 0xa4c3fa85190c82 0x57c3a4872306f2 0x44c322874b0d4a) (w 0x1e343d881f109a6 0x43433280e50d2e 0xee07a80f906ae 0x1134429806d0529)) (q (w 0x1bac3e98863022a 0x57c021803b0ace 0xd5c3d881f109a6 0x1d2c3a486a50e46) (w 0x217c42786650c8a 0x39434b80f50f1a 0x32a201dc29301f2 0x212a07cc57f0b0a))) (q (q (w 0x45608e810d8c82 0xa5643185530945 0xa4c01d885901f2 0x216407a8197019e) (w 0xc2c43140cf8076 0x3e406787b1052a 0xee149803b10b2 0x20402f8d01039d)) (q (w 0x17e10281490166 0x33e33283a91bf1 0xdf405b83c503a9 0x21441b980cf109a) (w 0x3d43c687f509fe 0xec34b851b10b2 0x95c10286411096 0xc840e380ca81f3))))) (q (q (q (q (w 0x3034051884d0362 0x1e3407c81130b46 0x19143a586a501ea 0x1a5c28d88590cca) (w 0x17c12b82050076 0xc846a7405f8fea 0x15b42a685a11952 0x1f4c102805f0a7a)) (q (w 0x2d5c3b387230dea 0x113c20d845700c2 0x1d2437f8683105a 0x146c42c86650c8a) (w 0x214c07a878d0d2e 0x1a620e3c03b0a3a 0xde42698de51756 0x212c0e387b103e2))) (q (q (w 0x213c22b806d0c82 0x1bfc28e885310be 0x1a5c32287490e46 0x216433280f50f1a) (w 0x4320e3c03b0a36 0xa56036829395d2 0x37940af85ab0ad6 0x217c42781f109a6)) (q (w 0x1d2c352851d10a6 0x1a5c32287490e46 0x216433280f50f1a 0xfa185c03b0a36) (w 0x29412b88350486 0x14c40a58a670102 0x15346a542438fea 0x15b4257805e86af)))) (q (q (q (w 0xd5c65480b9019a 0x1cc3b3820500c2 0x1bd43e9851d10a6 0x1a5c32287490e46) (w 0x216433280f50f1a 0xc2c3d8803b0a36 0x20d421c805e86af 0x2e40e78181034e)) (q (w 0x28c2d1820500c2 0x147442980730ece 0x113607a878d0076 0x1134654854d09fd) (w 0x1c8c37a87d306ae 0x1e3434b86450e92 0x146c42c866501ea 0x1ec40e384010076))) (q (q (w 0x18940e741c78616 0x17c0a480b30872 0x8140e384f304ae 0x214c03080730ece) (w 0x1c8c37a87d30a3a 0x1e3434b86450e92 0x146c42c866501ea 0x71e18587b10076)) (q (w 0x204052808d1069 0x73c0ea818112c2 0xc842e28ca90172 0x7ec089884d0ece) (w 0x57c0ad81d903fa 0x1d2c35287f5038e 0x1d2439186f50fa6 0x3d43c686970c8a)))))) (q (q (q (q (q (w 0xec28d88590cca 0x752040c30b0f62 0x32a412e80b91996 0x212c31e85c510ba) (w 0x1d9c0ec81130c82 0x1dc4c08dd302b6 0xc2c3d88081105a 0x3d43c686f50fa6)) (q (w 0x1a94342851d10a6 0x19143a487230e96 0x1a5c28d88590cca 0x2945be40818076) (w 0x60c15d831d12c2 0x144c0e781d5097e 0x2e410286410a2a 0x71e5d28266811b))) (q (q (w 0xec32987f50119 0x132c3b384c10cf6 0x214c28d88590102 0x1c0a133c03b0a3a) (w 0xde4269815f052a 0x213c13387b103e2 0x1a9407a878d10be 0x19143a487230e96)) (q (w 0x130c26386970cca 0x214c28d88590102 0x134a040c03b0a3a 0x4563e981e5022a) (w 0x1a5c07a878d0102 0xec28d88590cca 0x99e28a803a8103 0x199414ace050c89)))) (q (q (q (w 0xc2e0fd8c428577 0x7540e880b90c49 0x7242b680d08643 0x2941c681af036e) (w 0xc841dd89610636 0x7c442687d30f62 0x1fd40ec81fd03ca 0x2946728df88393)) (q (w 0x90c298884d09e2 0xe7c57e884b0782 0x20b434287f50642 0x343d8806114ba) (w 0x940ae8065109e 0x214c18587670392 0x1a9407282670a3a 0x216433286450e96))) (q (q (w 0x1e3401d86970a36 0x2ff2121c08101ea 0x6ec41a84c1015e 0x1f4c2bb80a90dea) (w 0x1d2439186a90486 0x36c06b87b100c2 0x574032884f001a 0xc2c3b381c9004a)) (q (w 0x394133851d10a6 0x1994322874b0d4a 0xec34b851b10b2 0x2be04080f50f1a) (w 0x21342bb83ad0379 0x2bc102821d0fa6 0x1aa442787b1001a 0x7240ae8065004a))))) (q (q (q (q (w 0x394133830b0ece 0x204322874b0d4a 0x1a5c28d88590cca 0x1e3401d851d10a6) (w 0x15ac5a040af81ea 0x39c6f2867301af 0x940ae8065015e 0x213c18587670392)) (q (w 0x214c07a878d10be 0x1d2c35280e50a3a 0x20432287490e46 0x1a5c28d88590cca) (w 0x15aa057c2670076 0x120c42f884f0526 0x1e34057815502ae 0x1d2437f872301ea))) (q (q (w 0x216433280810c8a 0x147442986970a36 0x12470440db8076 0x169c5a0853d0ce6) (w 0x1474429885f109e 0x146c42c86650d2e 0x39407480db0076 0x2bc0aa815701b2)) (q (w 0x1bfc39180f50f1a 0x199404086450e92 0xec34b851b10b2 0x115402483d081b7) (w 0x1c0a0ddc4cb16ae 0xc84261839f15d6 0x1f4c22a8695040a 0x408d804901da)))) (q (q (q (w 0x3640ab885f109e 0x23433d40018f62 0x1904425811d0fa6 0x41e884570982) (w 0x36c3d881bb0ece 0x2bc0ab81550906 0x251c37f872304ce 0x1d2c3a087490d4a)) (q (w 0x1fd442780810c8a 0x214c32980f50f1a 0x216433286970a3a 0x13fa000c03b0a36) (w 0x1ec42ae80e509ea 0x139406840818002 0x60c1be831b016e 0x6c40db884d0fa6))) (q (q (w 0x5740ec81fd03ca 0x19143a586a50fea 0x114a046c0a70cca 0x1940ae80490806) (w 0x3a406b86ed0ce6 0x1c8c04081f101ce 0x1d2c3a486a50dfe 0x1e3442f884f0c8a)) (q (w 0x1a5c28e885301ea 0xec28d88590cca 0x1e32024c001090e 0x199434b80f51ba2) (w 0x19601d851b10b2 0x217c427856b058a 0x147442980f50f1a 0x121c01d851b10b2))))))) (q (q (q (q (q (q (w 0x1a5c18140818002 0xec28d88590cca 0x2041628b41015f 0x1474429885f109e) (w 0x21640f880650cca 0x3d43c6803b0a36 0x45c08640818092 0x1e340f8808109a6)) (q (w 0x2164332869701ea 0x206024803b0a36 0x1e343e983030151 0x1a5c28e885301ea) (w 0xec28d88590cca 0x8142728e128153 0x18f421f80530152 0x29c239803b0a3a))) (q (q (w 0x2a600080810f62 0x60c27281c701a1 0x1fd40a480b3039e 0x20b206dc205014e) (w 0x234030807700be 0x36c12b80f90226 0x147442980f50f1a 0xec28d88590d2e)) (q (w 0x2043d8855d0092 0x1e32000c0a90002 0x199434b80f5022a 0x12401d851b10b2) (w 0x2b745ab40018002 0x12c43a4853d0dfe 0x132c03280e50c8a 0x43b381fb00e6)))) (q (q (q (w 0x147442980f50f1a 0x146c42c86650d2e 0xefc14d40018076 0x17e332870a8093) (w 0x46c23883791bf9 0xd6c416807714ba 0x1d2c35287f5141e 0x1a6c42680490a7a)) (q (w 0x122c261884f10be 0x191437a816103ca 0x17c37d88630cca 0x159c28880af0f1a) (w 0x146c42c86970002 0x3d401d851d10a6 0x17e05980d08093 0x1bac29e8d2910c5))) (q (q (w 0x19600080490fa6 0x218c42687cd0f61 0x1942d381fd03e2 0x216433280f50f1a) (w 0x2bc2b3803b0a36 0x402487d30dd6 0x229c3a540018d6e 0x16ca024c6450077)) (q (w 0xea445a4065843e 0x8b431c88d280e7 0x199c46f808191c2 0xdac1638c84811b) (w 0x2be2f286448153 0x2bca06dc44302b5 0x2bca076c3ad074e 0x24bc4a388a314e2))))) (q (q (q (q (w 0x8e424640f58dc2 0x2405740f9904e 0x2c02004c0770bca 0x43618a8a7f049e) (w 0x11ea08ac1e30f51 0x2a62080c0f10202 0x1b3208dc5450aa2 0x23746ce41558812)) (q (w 0x7bc50f82fd11ae 0x349c4e18af482c3 0x1ef452d83970412 0xebc3ef81610562) (w 0xc406822d18f2 0x235a0b0c153068a 0x6c6001838b134e 0x36946af842d0831))) (q (q (w 0x6ee13a85ed154e 0x13540dd8d9d11ad 0x6c42ab8de10a8e 0xe2c19d880d0346) (w 0x6c60018153068a 0x8540ddc9510fbd 0xc31b88e10362 0x5846f641b1845a)) (q (w 0x58600181b1110e 0xa1a0d8c2290955 0x166a0dec2150716 0x19ca0e3c47308ee) (w 0x1b220e4c06b00c6 0x18e43a74135826a 0x324418480588413 0x154c6f040598752)))) (q (q (q (w 0x8e2e78022843f 0x377a11cc52d1785 0x156469a42438426 0x99e293898a84af) (w 0x20a13ac521088d 0x19a437440838bda 0x4361df810c850f 0x1172149c39b0e75)) (q (w 0x178c01b4107820e 0xa6e2fe8cb0806f 0x85a158c5f30ac5 0x199c26742178bc6) (w 0xc0e1828d8e858f 0xc22185c66b1bf1 0x19ac26643098766 0x36e0a980da8637))) (q (q (w 0x2422190cbfb0829 0x24521abc8cf0bbe 0x101c340435b8546 0x15242c18a3286d7) (w 0xebe49d8896871b 0xeee61485df1aed 0xf4646785e5108d 0x100e46c85e11071)) (q (w 0x27a203c2ab1575 0xcda008c011002e 0x30c2005c25f0016 0x141439e401783e6) (w 0x14c06f425f8b12 0x15e4291820f02f6 0x13b45cb40df8272 0x106600188d8882b)))))) (q (q (q (q (q (w 0xeea21cc5851289 0x12cc4b5855b0a96 0x1774301819d0c5a 0x67645f83231b82) (w 0x8e3de80230f91 0xeee42380031071 0xcbe22a832f08a5 0x29140a089e719a1)) (q (w 0x163c107852903a2 0x15a42b7854283a3 0x110e29488de887f 0x3342223c5830a0d) (w 0x7bc3e4444d89aa 0x11766328c8a88af 0x237c238c41314f1 0x2b7c46f44a39206))) (q (q (w 0x152429d44ab9206 0x255439f44af830a 0x2fd2259c4091742 0x1fdc46f44bf8a8a) (w 0x14c2598862899b 0x240c46f8527099a 0x12fc26d898880a7 0x149c02989030812)) (q (w 0x2bdc5b7405391be 0x1d0448a87eb0c8a 0x24bc2b385710ae6 0x2a041a187130c22) (w 0x13364cd829c8967 0x974423824906b1 0x23e448188630966 0x1ec26644b391be)))) (q (q (q (w 0x218a03dc35d0492 0x1ea266c9030492 0x209c48188630bea 0x211c1248cfe89eb) (w 0x28ec12e8903119e 0x9643a08927104e 0x19143a586851716 0x3458182b51932)) (q (w 0xafc1bb88630f92 0xad644a88271172 0xad436588290551 0xe841d288b9121a) (w 0xaa644a83a70fd6 0x98c51d84b3119d 0x19e43598b8b0502 0xe841d286cb0d8e))) (q (q (w 0x1a1402282a907ca 0x5740308741124e 0xaec48a86a5004a 0x22e4092804909a6) (w 0x1d2c373859f121a 0x22545b781fd0c8a 0x26451d88ce84c7 0x18dc58182051212)) (q (w 0x209c07387c910c6 0x1a24130800c8133 0x211c3bf80990ce6 0x98c15f8301176e) (w 0x18402282a907ca 0x1c8c3f5815d004a 0x1b9c34286a5124e 0x1d2c3a08749074e))))) (q (q (q (q (w 0x191402484d3122a 0x22545b781fd0576 0x3609288b9121a 0x96221820f02f9) (w 0x11643182511205 0x11602288ad11bd 0x1cfc0c1812f01c5 0x209c05b80b3057a)) (q (w 0x162024c0a501f6 0x16444768ccd083a 0x13ac26c88cf19a2 0x249c3a58685121a) (w 0xf645b781230602 0x29dc2b38741128e 0x159c1ef89150cc2 0x265c4d0839f07a6))) (q (q (w 0x209c0d281ad014e 0x1d2c37383d916de 0xdcc1058741128e 0x106c3864059816e) (w 0x165c39f88ed1422 0x75436881810ace 0x2b8417e82e9039a 0x28f405b80590196)) (q (w 0x1d2c373882706e6 0x1fac10580fb146a 0x164195803e80b3 0x82c248848f036e) (w 0x136466840998fd6 0x6bc05489968247 0xd9404c8123030a 0xf64423882702e6)))) (q (q (q (w 0x82c06680cb0676 0x3ec43140998fd6 0x32c04c86448197 0x2de204cc3d916de) (w 0x61415e8cd1049a 0x6bc0db873f0306 0x218c4138a3d1292 0x2cc05c80b70416)) (q (w 0x28f443140cb8fd6 0x22c39f8181035e 0x2dc10588270196 0x1bca065c7eb0166) (w 0x3ee34e86a50e4e 0x233206ac0a501a9 0x4c45c940938126 0x4be45789028247))) (q (q (w 0x101c15e41ad86c2 0x38c4d68a4306da 0x9362218c02835f 0x2b64496861d1211) (w 0xd3c46782fb10fa 0x15cc0288087009a 0x1fcc04e404d8fd6 0xfa41f3804d0e7e)) (q (w 0x227c199812b16c6 0x93447c884711be 0x5dc106822302f2 0x176c02b82fa809b) (w 0x3882130c5e704e2 0x2ce413042638842 0xfa41f382631212 0x1cfc1998bdd16c6)))))))) (q (q (q (q (q (q (q (w 0x31cc0b683d10a06 0x211c111877f00ea 0x237c026852b119e 0x23e410687eb0ae6) (w 0x2ac2e54261849a 0x240c2098251007e 0x6b4026822302da 0x170c31a403f91be)) (q (w 0x14dc27784ff0b82 0x6441f4847d08ee 0x26b419a8bdd06da 0x83401f826101c6) (w 0x134295824d0446 0x16c201fc1ad11be 0x209c11989150cca 0x15c411989148157))) (q (q (w 0x31cc0fa88270156 0x3420b6c3d10efe 0x196c6c581f5893a 0x114c22a84010982) (w 0x10841788cc70df2 0x4342b88909069e 0x209c43e8af30c7e 0x227c03083d1119e)) (q (w 0x1cfc4d68b63061e 0x5cc0b6807f0116 0x237c026852b007e 0x1f240d6824d11f2) (w 0x2dc0e381d484c3 0x25443f5802d12c2 0x130411989150cca 0x2d8c47c8503104e)))) (q (q (q (w 0x77c54b87ea838f 0x2ada055c8270156 0x159c2b987eb12c2 0x2d8c13081c70156) (w 0x1fc39f89ad1486 0xfc0b9816d0116 0x23e4026852b07a2 0x1f2446f8827049a)) (q (w 0x22c4481403f835a 0x13601f816711be 0x1c7455982790b49 0x142438889270dfa) (w 0x13446783d118e6 0x23e43bf87eb0ae6 0x89c0b38223041a 0x6b442388df03b2))) (q (q (w 0x30aa026c03f0226 0x2ae18780ab0982 0x37dc26b80bb01a1 0x24ac48440bb8a8a) (w 0x2ec47c85730156 0x174c20086dd0b86 0x2744b48ba1061e 0x227c19a8a8b0e7e)) (q (w 0xfc08988470f92 0x2f6446781ad07a2 0x237c62f838716c6 0x2ae026817d00c2) (w 0x1fac05dc6d51469 0xfc46f817d0156 0x4ac48140ab809a 0x21f20b3c8df01a3))))) (q (q (q (q (w 0x19944a841238246 0x1fac0918233122a 0x110c47c8167146a 0x13401f88270156) (w 0x2f1c5ec873e8157 0x2ac0b3c52b1026 0x1360d688df009a 0x1eac2a2858b1bed)) (q (w 0x180418d893b11f2 0xe9c5d08b8503ba 0x1cfc04e89690fd6 0x2f6451a812306e6) (w 0x237c0bb8c1f02fa 0x2ae0d683d10f92 0xc142f584490961 0x1dfc63986e70d26))) (q (q (w 0x1cfc322807f0e96 0x6bc0fb884707a2 0x18441387c9035a 0x10fa0b6cb6f112a) (w 0x7fc4b984b10906 0x22e4486877f18e6 0x1d2439186ff119e 0xc6a0e3c3d10c8a)) (q (w 0xdcc0c087eb01da 0x1fc39f8a2301c6 0x225403083d1038e 0x3b60b6819716de) (w 0x3b4696846f1205 0x22c03f873e81db 0x9646af8cd082db 0x7c43e487130a9a)))) (q (q (q (w 0x15c46f7869d02ba 0x23e431b8125122a 0x2b7c293887d11da 0x3dc458863f046a) (w 0x184047873f04a6 0x20c1b581551bc6 0x24241e889030812 0xada047c8470bc2)) (q (w 0x24542b8866512e2 0x15343e481f10c6e 0x2cfc27f887d0a7a 0x106c20488270c7e) (w 0x8ce31b891482ab 0x33440aac15510c5 0x118c28e842d11da 0x20c04784690496))) (q (q (w 0x240c2ee840906d6 0x13ac2f089090bca 0x1e9446f884707a2 0x20c1cc88de8107) (w 0xf4448185dd09d6 0x1cfc01c88b08107 0x1fcc0498465086a 0xe62048de30a56)) (q (w 0x2f9434e8def0465 0x139c47c863f10fa 0xe43d280830efe 0x211c2f0890911be) (w 0x23e2ee890307a2 0x93642385e11931 0x93448a8df117c9 0xe43d280830efe)))))) (q (q (q (q (q (w 0x242446f863f10fa 0x240c1e888470bc2 0x247c66840838bba 0x20c47c84bf0a4e) (w 0x237c204836b011e 0x24241e889030bba 0x23b2041c8470bc2 0x178448480830c7a)) (q (w 0x1ae41444083908e 0x96423180610d0e 0x1a32047cd5f09a2 0x12fc47c86651bde) (w 0x1e94092808f19a2 0x102401c836b047a 0x18f447688df1bc6 0x18dc48a863f10fa))) (q (q (w 0x8d2047c083108e 0x55447c424d8a9a 0xdac3d28cd1097e 0x10d447688df0072) (w 0xe60478431085a 0x1cfa047cb631601 0xcca099c13d0266 0x8ec322415586e6)) (q (w 0x28d43f5823b8106 0x48c09988ed035a 0x245430f862e84a7 0x170c4a88cd10b82) (w 0x2e842ba8545066e 0x25c0b68b8512d2 0xbf411284ed02ea 0x5c1f183730efe)))) (q (q (q (w 0xe9c0ee80f51232 0x54c49b884711be 0x90a130c35f112a 0x33440c3887b07ae) (w 0x279412280e30aea 0x27fc276816d170a 0x83c0ba835f06aa 0xea40e88914830f)) (q (w 0x155424441d1873e 0x110c0ba816d030e 0x1f220c3c103041e 0x336437180171866) (w 0x24dc0e881870efe 0x211c1af889502a6 0x110c08183610106 0x24546678498830f))) (q (q (w 0x24dc04885550fd2 0x110c1af889502a6 0x186451b4091841e 0x5c1cf83a9122a) (w 0x32ac48480910f92 0x54c49b8075060a 0x28d4423835f112a 0x19143a586c10dce)) (q (w 0xd8404188cf030e 0x27945c789148123 0x1a14048877f09da 0x61c08986450e96) (w 0x54c49b835f112a 0x24622183610106 0x2442a8823919a1 0x2794122893b1c1e))))) (q (q (q (q (w 0x40c1af889509da 0x5a0c3c20f0886 0x24ec3e483a913ae 0x34344f28555122a) (w 0x27920e8c44309ce 0xebc0a08447089a 0x1dfc0e880911406 0x22540a98937030e)) (q (w 0xd84041884706be 0x24610784430206 0x240a0c3c54513a5 0x74629481030aea) (w 0x91649d825304c1 0x2542129c9d311f1 0xca2130c9151276 0x183c318826385d6))) (q (q (w 0x198c1ea84fd0826 0x9842c5861f0f56 0x13543f588950a52 0x18cc2de860e84c3) (w 0xf5427e82630c62 0x162c30f87ab0cc6 0x914131c4d50a52 0x3344294810304c2)) (q (w 0x24dc1aa818703a2 0x2443f5836102a6 0x15543e4835f112a 0x4ca122c8f904a6) (w 0x1cbc20d85190946 0x18f42c282619212 0x1fac1d3824511da 0x24444a88470106)))) (q (q (q (w 0x54c49b835f06c2 0x74466885290206 0x98a048c8f9030e 0x74466881030676) (w 0x23e448781b9030e 0x9405d8176848b 0x23e42948103041e 0x29ec2da40258122)) (q (w 0x209c2c58245044e 0x74466885290206 0x1fac04888f9030e 0x2ac44a40bb804a) (w 0x1b5409988ed009a 0x40c0bb817d02ce 0x23e412985550a52 0x98443e40ab8122))) (q (q (w 0x3d447686410c7a 0x280c3bf83ad094a 0x89c11285af112a 0x20c05d89150156) (w 0x23e42948103108e 0x4bc01287eb04a6 0x34b2012c1030122 0xd8462c817d18a2)) (q (w 0xe9c18d40918206 0x2254492804c8157 0x1fac04180ab0177 0x4cc0918a3511da) (w 0x5f460f86d506e6 0x244012810302ee 0x169c31c8b8881eb 0x23b40df81238a7a))))))) (q (q (q (q (q (q (w 0x24dc0dc81eb0476 0x2bc3a4872302a6 0x22543358091108e 0x59e07a802506be) (w 0x28d427e84131205 0x233c0b387eb0206 0x6240c08b74830f 0x66c2a141d181c6)) (q (w 0x31c24184a90a66 0x17ac2d584550b5a 0x1dfc63981ff060a 0x5d403081d102da) (w 0x1c8c0b387eb030e 0x1d2437386930dfe 0x243446780af0e96 0x211c2cf81031172))) (q (q (w 0x941af88950cd6 0x31e04880f50106 0x40c0ba81d10125 0x59e06380250b3e) (w 0x31c0b3834d1469 0x8ec25588ec82cf 0x19ac06381670fd6 0x3d449b835f112a)) (q (w 0x9408181530122 0x31e08184aa8123 0x5e40e088130125 0x31c47640938206) (w 0xd7c44a8b6f0476 0x54c049893706c2 0x1c8c09140c7804a 0x2bc4768749037e)))) (q (q (q (w 0xd7c44a866b0476 0x233c04881d9004a 0x3d642387eb018e 0x1b9c0b688b50efd) (w 0x19141b9874b135a 0x211c01283d10156 0x6ac0d74123874e 0x48a0b3c489135a)) (q (w 0x3d40bc87eb018e 0x14d463241238206 0x2b6c0198b75013a 0x86401f88ed037e) (w 0x244012859f0446 0x92019c10302f2 0x2254091803f96de 0x1fac06380f50066))) (q (q (w 0x31446968178813b 0x284a07ac10306c2 0x242463988ed1036 0x18fc0b686411712) (w 0x1840b3803f0c76 0x21f449b81790066 0x31c46780f5013a 0x940818153104e)) (q (w 0xce3f5809103b2 0x4ec4568b5509f9 0x594081887d0262 0xf8204ec0910066) (w 0x44c0818b9902aa 0x76444a83a7007e 0x24401981650fd6 0xf419a409d813a))))) (q (q (q (q (w 0x1344768adb0266 0x594081809d13e6 0xce048803302c6 0xcc0b280451469) (w 0x15042f8409d8122 0x1c8c25889730a66 0x26aa063c6450e92 0x132426280f59536)) (q (w 0x22d463f83a5018e 0x1d2c3a486e70e46 0x2da4322837706ea 0x9445c890d0106) (w 0xc1401f87c903b2 0x80c08181ad108e 0x82c3bf820d112a 0x3b201fc0910066))) (q (q (w 0x24dc0bc80930daa 0x940818153007e 0x2740488033041a 0x5e4049845c807f) (w 0x2dd429a84b7013a 0x80c08180250b3e 0x23b40df80910066 0x20c3974093807e)) (q (w 0xea40498361108e 0x18f443e841b1212 0x245429a86410a32 0x23b40df863916ea) (w 0x83444a809d007e 0x40c04880330406 0x3d2019c0250b3e 0xdd406382ff0986)))) (q (q (q (w 0x224c63f8de507c6 0x1d2c37381f707f2 0xfe05787490e46 0x24604180cb0131) (w 0x24543218bd71a89 0xcdc0d38ceb09fe 0x12402c81cf03aa 0x1f2404880a3014a)) (q (w 0x243445a877f007e 0xd5408188271172 0x20c0b7817102d2 0x24dc44a823b0fd6) (w 0x1b9c28f88ed02a6 0xd7c5b780af0e96 0x211c29588cf004a 0x32aa049c03306c2))) (q (q (w 0x19c4361806f0602 0x2e2c25686170e66 0x97421281a9198e 0x245431b89090842) (w 0x24c1d483a50742 0x147c47688b9121a 0x20c44a8153126e 0x249c3a586c10d0a)) (q (w 0xd7c5b780af0e82 0x211c29588cf004a 0x2842049c03306c2 0x1b6c6688259096a) (w 0x30840d9873f0a9a 0x166423540998396 0x60c668873f057a 0x2644cb85390302)))))) (q (q (q (q (q (w 0x28c052804900b2 0x1dfc3e48091014e 0x22e448688b5007e 0x5a42cf8103104e) (w 0x1fac041816f02e2 0x54c49b88950476 0x1d2c373851f11da 0x941af8b6f015e)) (q (w 0xd84423852b119e 0x24201fc0930066 0x14fc4d54049814e 0x31c4498c530986) (w 0x71a02cc1f718fe 0x1f24024877f00ea 0x164c668848700b2 0xe941d089150b32))) (q (q (w 0x24c2b3803f0752 0x1d243f586e70e46 0x20c057823b0e96 0x5c444a8b6f108e) (w 0x24dc1af836102d2 0x40c0a988b9121a 0x23b429588cf004a 0x5ca01fc0330a3e)) (q (w 0x1141018a3501da 0x14ac081823b0fd6 0xf6401f851f11da 0x12601980250cd6) (w 0x5cc063820b18e5 0x28d437380ed18fe 0x2bc3f5874b008a 0x7dc42380830476)))) (q (q (q (w 0x22e448687c9035a 0x23b429588cf0206 0x19ac1ec803f0a3e 0x122022c033004a) (w 0xfc0818045025e 0x147c47681030176 0x1a32022c03f0066 0x18fc48483571152)) (q (w 0x23b429588cf122a 0x2dbc022887d0a3e 0x243c012c033004a 0x92024c045124a) (w 0x21f4024804d0c76 0x147c476803f008a 0x9646f81030066 0x247201fc6650c89))) (q (q (w 0x11648a87eb1712 0x2972024c6391229 0x134a026c11d0da6 0x31fc33c8829022e) (w 0x1d2c352806b0dce 0xc1a02cc1ef0c8a 0x20a43678dd100d2 0xc246f486770cf2)) (q (w 0x45c3738685143e 0x1d2c1ba83770242 0x7f432280cf0576 0x133450488de8123) (w 0x19ac02c80908127 0xcec00282bb0242 0x2462af8b6680b3 0x26616b849f0c1d))))) (q (q (q (q (w 0x10a204ec4110a01 0x15dc57d40bb863e 0x1b9439186f2818f 0x31d416040cb8dc2) (w 0x3b627685b2819f 0x176207ac4c30b55 0x2152091c2dd05c6 0x631388570002)) (q (w 0x1d02032c55500c9 0x12e4148412f995e 0x34c24980ac8267 0xe1c05482f515c2) (w 0x19fc17c40ad94fe 0xe2c4be81a302ab 0x5520b1c22706be 0xdfa0aac3230716))) (q (q (w 0x8345d688ef03b2 0x2c3c0b188e307ea 0x14f4408815507da 0x19941af838b0c9a) (w 0x2c3c0b188e311de 0xe2c408815507da 0xb0c253415586be 0x2bac1d8848b0b56)) (q (w 0x1c8c32a828705be 0x1d043a486e7128e 0x7ac22d86670e96 0x2c643f04163875a) (w 0x18c20b2c39f0792 0x187c26a86630152 0x151c2ab86f70b16 0x20444b58603154e)))) (q (q (q (w 0x24f4655416791ca 0x20b4c2fd064e 0x59c476416d94fe 0xe2c50b879a82cf) (w 0x5be41d800102aa 0x5bc0b8c9af0001 0x238c335888911da 0x2cb4469416782ce)) (q (w 0x222447188ed0002 0x59c47786670cca 0x5be1c5800082cf 0x61e2c0858b0ded) (w 0x66e1d4825d0e55 0x29fc1b189ad1655 0x13d20d1c35d104e 0x9a40d141a78006))) (q (q (w 0x293c210890904da 0x1e9409281a704b2 0x240a0d4c003004a 0x17dc04941ab8006) (w 0xc0d581a9119e 0x99413581a28127 0xc0d3809310fa 0x1dc21087288127)) (q (w 0x12fc26d84608347 0x1cb45d941a78a4e 0x1c8c2d583790916 0x37443a4874700e2) (w 0x19942b881f10c8a 0x233c5dd81a711f2 0x22e4486824f0346 0x211c0418af90f92))))))))) (q (q (q (q (q (q (q (q (w 0x23c11e80250f4a 0x18ec48a86c501ca 0x2424028805d04b2 0x26b4571873f04e6) (w 0x240c1a8882714fe 0x1fac6a386de80bb 0x1746ae808f90fa 0x2b8c072863b122a)) (q (w 0xd444138a7f0d8a 0x1e9443e8af90f92 0x1994125405d804a 0x9f4322806100ee) (w 0x1c5449386a50e82 0x4ac047857d0a12 0xd3c48a81131206 0x2be43e483510c76))) (q (q (w 0x23e01287a510fa 0x15f43bf8943119d 0x7644ae8229155a 0xf6433283f311f2) (w 0x184125412b9206 0x249c1448c5d164a 0x19143a587410d82 0x34c447c412b8256)) (q (w 0x1af43a386450cca 0x47c0ab87eb0512 0x964579823d0256 0xcd401287a5011e) (w 0x47e43e835101ca 0x47a095c21117e1 0x242404782e905e6 0x20c43e83bf0c7e)))) (q (q (q (w 0x281208fc05d108e 0x1dfc40982110a4e 0x211c03b8071119e 0xa7a0d1c0250f4a) (w 0x1afc351815f03b2 0x68a0d4c2590512 0xefc1a8873f1a8e 0x4ac3bf41a380c2)) (q (w 0x6a403080710346 0x943d28847047a 0xbc4137808306a2 0x3dc595412b85d2) (w 0xcd431d812a8347 0x4ae1a8826f0346 0x4ac3f58d5d15e5 0x1741df808f023e))) (q (q (w 0x943d288470106 0x140c43e8af90f92 0x17432088ec80bb 0x3ac3f5405d90fa) (w 0x7c40ed88cf11f2 0x23e0ad815900ee 0x29fc198824f1205 0x47e41383c512c2)) (q (w 0x1fac08e81db1269 0x943d2839f023e 0x47e07281090f92 0x18457080350159) (w 0x24cc0f0815d0efe 0x2d8c1c4839f104e 0x2cdc0ed811d07ce 0x25843f580250f4a))))) (q (q (q (q (w 0x209c19983351486 0x23a01ac05d108e 0x47c01a40ad9266 0x17a401c403580ba) (w 0xe425989088073 0x149c56f88ed024a 0x20c01287a51026 0x24542cb8662823f)) (q (w 0xcfc2ea86110cae 0x276c3a3864516e6 0x1ae435e88ed125e 0x4ae12e82171a2e) (w 0x7640f68a730efd 0x2cdc01287a5104e 0x245432c89328353 0x1d2428486450c6e))) (q (q (w 0x57434e86a3124e 0x23b409281a90357 0x1dc09589090c7a 0x1cfc5ee811f119e) (w 0x8f401287a501a2 0x20c01a8333066a 0x3460d1884700ba 0x18407287f717b9)) (q (w 0x76c1da8931015a 0x1e9407587eb023a 0xbdc3e4800f004a 0x242412e8639122a) (w 0x2d32007c8470c7a 0x2a04056808f0cae 0x16240ea40ad84ba 0x4743f5895d017a)))) (q (q (q (w 0x2d8c07280ad0226 0x4ac11e8331066a 0x18f4484800f119e 0x943d2884707b2) (w 0x167c01a808300ba 0x18e448a82f70f92 0x326c1a1400f81a2 0x24bc05ec915015b)) (q (w 0x23c269869d0cca 0x1c8c33a408f83e2 0x10cc28e84090d4a 0x1914467874b0e92) (w 0x7c402486651ba6 0x109c07281090f92 0x943d2850311f2 0x374c332804881d7))) (q (q (w 0x47e47c80250f4a 0x1bfc391848301ad 0x6a633286450e92 0x47c0748ae90092) (w 0x1dc45c890d03e2 0x109c0758adf119e 0x943d2850311f2 0x6b459b8332835b)) (q (w 0x18f448441ad81d6 0x8f4095c12b035f 0x70601287a50672 0x19cc49781a90179) (w 0x297407380e90d3a 0x70459b81f1011e 0x2b7c4678077035a 0x3c47c842701d6)))))) (q (q (q (q (q (w 0x211c45c890d0a06 0x17404180250f4a 0x3e0688041006a 0x1a744938c5d0465) (w 0x49468b8a5d1212 0x233c09284b2806b 0x10647c81f1006a 0x2424047c0391205)) (q (w 0x7c401a88cf0082 0x1e94041884711f2 0x23b402980d1804a 0x9ea073c05d001e) (w 0x209c1ec87eb12ba 0xed411941ad8b3e 0x24240d6827d1266 0x39c46780771a2e))) (q (q (w 0x23b4092884701a2 0x943d2805d001e 0x2cdc5ed87c8801f 0xed405e400f801e) (w 0x1a74499892f017b 0x1fac3bf811d03c2 0x2f2a068c207043a 0x1d241a186451936)) (q (w 0x28ac34e86a3125e 0x2d4c014812a81cf 0x23b456f88cf023e 0x42445c81250242) (w 0x943d281fb0f92 0x943d280e711f2 0xa63bf890311f2 0x2cdc014832707e1)))) (q (q (q (w 0x17404187c901a2 0xa642380250f4a 0x209c1de89610089 0x39e2f38be0808b) (w 0x1140738c39084d 0x1a144a38ca51212 0x1e94322874b0e82 0x1dfa022c39f004a)) (q (w 0x167403088cf01aa 0x794499815d14ba 0xef41e487eb023a 0x209c0228665122a) (w 0x943d287c901a2 0x17447c8029073e 0x1dfa014c083108e 0xf2405287eb03c2))) (q (q (w 0x2582022c827077a 0x1d4c48480d181ce 0x19f40228d170a12 0xd0417086d9119e) (w 0x209c1cf89331206 0x8840848555036e 0x1e9417b88ed024a 0x60c18e4045804a)) (q (w 0x47e193877e81ab 0xfc406a87eb03c2 0x8842aa81b3104e 0x49408489330257) (w 0x943d282f711da 0x2cdc3e48029008a 0x1faa0d6c84700ba 0x1a7406a892f017a))))) (q (q (q (q (w 0x1140d6812b07e2 0x88447681b3024a 0x42401482f70aaa 0x211c4138b370f92) (w 0xa602e80250f4a 0x18dc484825d1501 0x1dfa022c6630c22 0x1dc03888cf144e)) (q (w 0x23b466885511282 0x159c2c385810b16 0x76c08e8045017b 0x18403b824a808b) (w 0x25442be86651282 0x143206ac915023a 0x2a44668412b8a36 0x6b628d812b0282))) (q (q (w 0x7062818adf084d 0x71e01a808f119d 0x11447c41cb908e 0x18f447680d50396) (w 0x943d287eb03b6 0x211c02e80830052 0x233c0298040808b 0x68a020c8ed1a2e)) (q (w 0x233c029c1c101d6 0x6b447c804d01d7 0x114484825d0082 0x943d287eb03b6) (w 0x211c02e80830052 0x233c07281c0808b 0x1e944998a5d02b2 0x6b447c404d804a)))) (q (q (q (w 0x1e943f5811d009a 0x149c2dc41ad804a 0x1dfc05e88cf09d2 0x9f40f088f900ee) (w 0x35448489330396 0xe7c0d688ed0082 0x1fac08e81db008a 0x20c01287a5108e)) (q (w 0x6aa022c02900ba 0x49404788cf00ee 0xa4020890911da 0x943d2805d0106) (w 0x1a2c481408f908e 0x1e94020890919a2 0x13c66240bd804a 0x2c0a8824f04a2))) (q (q (w 0x11cc12181d301c2 0x34405c84d70b1a 0x16e427984f11206 0x209c2c684d70b6e) (w 0x242402281970676 0x211c02e80830082 0xa404781ed0efe 0x3092005c0250f4a)) (q (w 0x2c05e85450b06 0x211c02e8083008a 0xa404781ed0efe 0x71a005c0250f4a) (w 0x242400588f903e2 0x1e9442388ed0082 0xa402e8083004a 0x23e3328afa8017))))))) (q (q (q (q (q (q (w 0x943d2805311f1 0x1a945748a5c80a7 0x2bc6e9874b01d2 0x1dc0f886650352) (w 0x1a7449780ac817b 0x2f402440ad94ba 0x23e4029c053119e 0x943d288b9121a)) (q (w 0x4cc0d18ade81a3 0x3dc458405780ae 0x7540e782d507de 0x146c28c863d00ae) (w 0x68c23840578b12 0x15c0a181490e7e 0x11400580d11206 0xa402e8083108e))) (q (q (w 0x16bc63281a68017 0x102413381a30976 0x209c56f84bf0fde 0x9740d740458a36) (w 0x37ac34e892f16e6 0x167c4ae8045119e 0x11601287a507b2 0x11447c803f0091)) (q (w 0x20c014800b1206 0x1c459e884700ba 0x2c0ec80250f4a 0x2b4075403f908e) (w 0x1fac02683b5122a 0x1dfc114821111f2 0x76401287a5007e 0x211c02e80830016)))) (q (q (q (w 0x257410a8052807f 0xf6401f811d0fd6 0x943d288b9121a 0x17404180290016) (w 0x18dc06a403f908e 0xe4467803512ba 0xfc47680411212 0xa400581d91206)) (q (w 0x211c02e83d90106 0x240a005c0250f4a 0x154404e40298882 0xe61aa88ac806b) (w 0x12ba01fc0711ba1 0x10bc22f40418b06 0xed42bb860c808b 0x336c03d4049823a))) (q (q (w 0x14e1a88000809b 0x202bc39b11bd 0x13c1a7407b902e 0x24c000409d80a2) (w 0x2b402e8000815b 0x15e02b839b0676 0x190402b839b11d9 0x41e388ce80af)) (q (w 0x2cbc00040ad9182 0xe3c5f6865081a3 0x15dc33288cf0c16 0xf0c3ee88d103ca) (w 0x20241cf83150782 0x1dc41c88b7a81ab 0x7940fd87bb0fba 0x18fc0ce40e183e2))))) (q (q (q (q (w 0x230a075c6451182 0x1c8c2d385710c82 0x38433280eb0e92 0x356462879701aa) (w 0x35606a863b11a1 0x14f4070c96f0001 0xdf455140d581aa 0x3ae1038311063a)) (q (w 0x15c05680d5119d 0x1360268c8c80af 0x23b446f8093001d 0x17e40268902801f) (w 0x17446f404d904e 0x402b833b009a 0x15e01287a4809b 0xd4402683251ab5))) (q (q (w 0x1064473404d8002 0x24e15988e280bb 0x722056c44111c9 0x109c00040d5960e) (w 0x153c2b08af48267 0x1ef40828aec8293 0x67607b833682a3 0x2c8a0d3c3330001)) (q (w 0x4945d441a98272 0x187410f8dbe8357 0x4840c741ad8c36 0x28b446e418f9bd2) (w 0x7bc67741c1845a 0x7262bf8a98838f 0x13e20e5c3890001 0x18e441d41d19bee)))) (q (q (q (w 0x2124423800303a7 0xeec41d41e19072 0xfcc1c4836683db 0x8ac423420387e2) (w 0x72455742079072 0x7b441c811b040e 0x81e2a989028393 0x72413a8839032a)) (q (w 0x190441741c983da 0xe2c553883e8433 0x146210ec001108e 0x18f445f41438286) (w 0xf8c0918de8844f 0x2ed404f412387f2 0x15dc0b1409f81a6 0x8ce31c88488457))) (q (q (w 0x211dcacd108d 0x424000424585ee 0x2a642ab8c3c8213 0x444423424b9522) (w 0x94e27089e08223 0x37aa130c6670465 0x98e08e83b51266 0x8a40cc87af0eca)) (q (w 0x20bc12588370442 0x211c1cd82a70392 0x20c40f081110f16 0x146c41c411184c2) (w 0x211c116883b0222 0x20f433281e08223 0xc46d41118222 0xd7c0de4199921a)))))) (q (q (q (q (q (w 0x72628180930542 0xfaa125c22d0c89 0xcf41cf89630516 0x3174297865f0226) (w 0xd7c0e481bd0ae2 0xe2c4068503041a 0x301c3ef865310aa 0x24a0e4c003045a)) (q (w 0x5860928c5d02c2 0x140c22281c90f32 0x251c493874b0d82 0x37b4001824b0e82) (w 0xd740de41c98006 0x194c60382a10fbe 0x140c0498ded101a 0x26bc1dd41bd8006))) (q (q (w 0x15cc62d42618392 0x341411187df0ee6 0x8b413083450186 0x1d243918003101a) (w 0x249c0e483bb037a 0xd120dec24b0e82 0x7241dd880d0186 0x6f44708c070fbe)) (q (w 0xc1258741124e 0x238460387df17ce 0x20340e483bb037a 0x92c3a089270006) (w 0x7260018b1e837b 0x1912111caa711ad 0x2125c25d025e 0x99646b82618e0a)))) (q (q (q (w 0x26bc5f381bb11c1 0x9b6406822d0002 0x9be21085df0389 0x2f9c41c825d025d) (w 0x1f7c322880d0002 0x9c646c822d12a2 0x221c16385d1025d 0x7143a0894704e2)) (q (w 0x4be46c822d0c8a 0x2a9c0e2c3830001 0x24c46e8cfd04e3 0x221a139c50300b6) (w 0x100c056827304da 0x203428188d9025e 0xd141c58222825f 0x582136c153025e))) (q (q (w 0xea41a086d90cfa 0x494281826d110e 0x724111412f825e 0x1742f68d4482c3) (w 0x8b42818645199a 0x1e400b41c98752 0x17ec10787730fbe 0x235a00bc3a90b76)) (q (w 0x1e609486e10382 0x87c11c87df03ba 0x139c10d87bd002e 0xea40e4809312f2) (w 0x140c41c8161110e 0x4bc3cc8445045a 0x1f7c0ec8078802f 0x4bc3cc8dbb13d6))))) (q (q (q (q (w 0x286a03cc3a9002e 0x251c46c8c770ba2 0x1d046a286db124e 0xea403c88d50c8a) (w 0x1e600b85f9045a 0x1e417780c30375 0x20341168503002e 0xe1200bc12f0f32)) (q (w 0x2bd44e180a7174a 0x20342768d27071a 0x1e60cb8a5b0426 0x1ef40a880b314c1) (w 0x5862718a5e8187 0x20ddc3930001 0xcc400041c18482 0x86e19a80008393))) (q (q (w 0x2081c1030001 0xce40004239866e 0x41608280008483 0x2079c0f30001) (w 0x3dc00040ef81de 0x3fe07f800081ef 0x2085c10b0001 0xd74000426d865a)) (q (w 0x9d61b0800084e7 0x2123c2470001 0xd54000427986a6 0xa061c0800084fb) (w 0x2124c2490001 0x944000424f849e 0xa1e195800084a3 0x2145c3970001)))) (q (q (q (w 0x2724000429192d2 0xa8651e8000853f 0x2154caa90001 0xb2c00042b595b6) (w 0xaee5218000856f 0x215fca190001 0xe5400042c7915e 0xb5624c80008597)) (q (w 0x216bcb370001 0x28400042dd974e 0xb7e4f480008143 0x2170c4510001) (w 0x1e4c00042eb8e0e 0xbce4a6800085e3 0x217acb470001 0x6fc00042f79512))) (q (q (w 0xbe62378000837f 0x217fcb050001 0x271c000430190d6 0xc466498000860f) (w 0x218ac8eb0001 0x335c000431d98ae 0xca65818000864b 0x2087c10f0001)) (q (w 0x34ac000432b991a 0xcc64e58000865b 0x2199c40d0001 0xac4000433598be) (w 0xcde5f380008563 0x2003c0070001 0x1254000427b84f6 0xcf660f80008673)))))))) (q (q (q (q (q (w 0x21a1c4890001 0x43400043459742 0x960128000821b 0x2019c0330001) (w 0xe400040918122 0x15e02b80008073 0x20aac1550001 0x674000400f801e)) (q (w 0x68e0d18000833b 0x20a8c1510001 0x39c000400b8016 0x6b60d6800081cf) (w 0x239a000c0c30001 0x2a9c47240c38c6e 0xd465ec874e869b 0xd4e00d80151b85))) (q (q (w 0x6421aac0030fbd 0x146c0e841918a6e 0xb6016816c83a3 0xa721aec5291865) (w 0x9ac1958cad0152 0x2a62fa82790492 0x1b8c493869f01a9 0x224c3d140d58dc2)) (q (w 0x1c0438180d507f2 0x14fc2b8866903ee 0x20a453e40d58a82 0x1e8c36380630ce6) (w 0x224c173806b0746 0x35406580fb07f2 0x32e2b8866903ee 0x121206ac48b158d)))) (q (q (q (w 0xff44a9818d0d4e 0x2ac400d40fb829e 0x636219852112a6 0x3ec0c68517155d) (w 0x19042908c0909f2 0x14841a140fb84ce 0x3ec2c48aae8687 0x4f40c640fb8686)) (q (w 0x3c41ce84f907fa 0x99c2908153192e 0x3c412280fa81e3 0x81c078c52109f6) (w 0x15142a88cd1032a 0x2302078c0f10aa6 0x178465040fb825e 0xea46f6412f84ba))) (q (q (w 0x18dc00b88e0831b 0x63444381bd1182 0x63631e88d8802f 0x19120cac22d11bd) (w 0xe6c17741bd8bbe 0x140c159800310de 0x99e320887c840f 0x190417742b391da)) (q (w 0x125c20b43438736 0x85456782a70b7e 0x318c0788553025a 0x1f543fc88670a36) (w 0xd0e1a1886f10e2 0xd0c471864110e5 0x2c46f43438566 0x21f444a88f90526))))) (q (q (q (q (w 0xedc1d98343040e 0x18c2103c2db0756 0x33cc5b242938626 0x1d0466989db073e) (w 0x56c072821a85b7 0x5d20adc5190226 0xc4e0438525027a 0x17321a1c1670c89)) (q (w 0x23b21afc5f70492 0xcd4444415582aa 0xd840b788ec86c3 0x265453543619112) (w 0x224c02543639232 0x7dc33483f905ce 0x20ec2f080c28097 0xd361a688ec8187))) (q (q (w 0xd9629485530521 0x97470f83630fc1 0x152c41d88e70dee 0x25ac5d1832d0c6e) (w 0x1efc1a68373057e 0x204447288ed0662 0x29921a6c8d302ce 0x1f84081874f1296)) (q (w 0x944045810686c7 0x1dd43f0813506c6 0x238c1b081ff03d6 0x30ba083c10306ba) (w 0x14a408988e303d6 0x2141d3817d02e6 0x28417c887106e6 0xd84081816705ee)))) (w 0x6bb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4300385872229616205227724054339612),(1,16980287575),(2,1491011),(3,129757741752453),(4,4722695284129913970713),(5,138552760869032),(6,76169410653873635873710105),(7,138552827977912),(8,900812294652584073),(10,119860593524869),(11,76473081441207650559189047),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,85768819892252),(18,2064537),(19,465560778405296640293640415946263891214352),(20,1867863),(22,515044718680813022298519077009),(23,11474451344426015399991),(25,138552962359449),(26,8302007727800557142149),(27,99135717629532080812924953),(28,117110270623897),(29,207262103035926),(31,38689463335100643763453969),(32,123709756268701),(34,70125667467950870096281735),(36,4722938493352326455321),(37,3568292112821534100119627774984186879459794973),(38,12953509960),(41,12953526455),(42,702640713217089569),(43,2064408),(44,314468810350066029730768068633),(45,38387195238940657437827097),(46,139103657705574),(47,62870636594538024132509831),(49,10330568516987066195975),(50,68010268680586249578455185),(53,10330361346456203501573),(57,792320315454780923692930375697),(60,9335065927772095619217),(61,106115154329760),(62,8707908163813171175630),(64,139102449049726),(65,16912810089),(66,7895967656007152246870),(68,17047003262),(70,14228136001),(71,4685909895569302077472),(72,139102516707485),(73,139103255052384),(76,138554371768461),(78,855785096552194183),(79,4219236426774196490002951008534662),(80,1031427680103506068),(84,8449433037410388926599),(85,3837359652233596559391),(86,16980410582),(87,206716776554537),(88,140202833731774),(90,4422080338314117699579800034803847),(93,102266460979345),(94,21103644626024373875419530003413704729),(95,8301967165713808564359),(96,7139824176095880555163367680311325),(97,1148535563998797910),(98,9371765736939972976680),(99,38690312137562601367535647),(100,139103254880352),(101,172881056634404904272801227475779668123673),(103,6003850754157854632387672946032644),(104,139100704587938),(106,285878490699169169980744263827647242681624896502857760),(107,539065757831043960501898676989326791016477),(109,84632186827337429963423764),(110,7822243731756700311687),(111,68010010381126072934850713),(112,16980345025),(115,15504023725),(117,66498041319243261653786772),(118,8302034753247350358161),(119,10268876947),(120,123709488275657),(121,10537312403),(122,106390194929471083222999072),(123,14295408787),(124,15504023715),(125,76472380082117534414200857),(126,11990775497364351410180),(127,10268876933),(128,7859245309593845407878),(129,14295441557),(130,10537312389),(131,4645201701955135686801968348184609),(132,14295474325),(133,14295408773),(134,1031430430359216290),(135,7084410013000043561108),(136,11275345960),(138,5829873724570430832665),(141,8302030245798761267240),(143,138551418560528),(145,36906908611578535123112109455410171478950424084509),(147,1396163717401862163),(148,15237582609869884022815),(149,1013430327111753888),(150,1139534415213011077),(151,576517381313454121),(153,1026874047126118425),(154,55616491376532992417734791),(160,1013428677710028960),(161,8191327264457341788307),(164,1139532215988371613),(168,116558232862748),(170,117660697436246),(173,5679624399689837678502848407740424),(176,1013429777154580625),(177,933445176927096136221992689695),(178,767599901274011966332247400473),(179,14362353750),(180,6004123139354909995972038377152537),(181,7181353014),(182,106115557081250),(183,16980123837),(184,140204712665257),(191,1049465172316979241),(195,9408852910117939150934),(198,14430142566),(199,25577460692159741781977912399438903222636397125650),(200,995397782834741403),(202,14228136023),(204,876631),(205,316951037510582242057031966761),(206,117110606168211),(207,548888),(209,138552760508550),(211,12617973908),(212,7969961827575153287321),(213,963857185367072791),(214,1139542112868245666),(215,16913195110),(216,8302007728900203356305),(221,12684992669),(222,206716776800329),(223,120960709206169),(224,11611218085),(225,2150098845719558013830939430526982),(226,16980091067),(227,702640711069343769),(228,12617973924),(229,12953559197),(232,69219305198682468769243342),(233,140199007535144),(235,1860056471401144382),(240,11275321384),(244,4722834908913777172505),(246,14362673192),(250,66800826302577616448790670),(257,477902285855996049731269927064),(259,69825431330863),(260,1148498178321973334),(267,89464311009554755215458329),(268,118208774717480),(269,12349374612),(270,12953387048),(271,139103322218702),(273,16980279484),(275,118210923135081),(277,113945944449108413187104799),(278,16979599447),(280,8560262142083443753095),(281,118208775307304),(282,1031445275242733716),(283,12886237208),(284,12617810068),(285,8302007727798074114088),(287,732948758678915954975743197188),(288,103366442385556),(289,8301967182756440096913),(290,123709488275613),(291,11342749829),(292,15369314469),(293,38689463614354059243626521),(294,8449595191188847304852),(295,15369347237),(296,15369281669),(297,1139534415682797773),(298,1026915284316102788),(299,1139534415682314385),(303,8302007728900068868255),(304,16980418753),(305,38386088245114261773426705),(306,16980279489),(307,16913195062),(310,12416491669),(311,4722830401464919580697),(312,16980418747),(313,12953526441),(314,12416524441),(315,1035927981531660455),(316,12416639145),(317,8301904129063323435167),(318,12416639129),(320,12685107357),(322,5756068777312087449624),(323,12685090981),(325,16980091037),(327,11843278096073809494024),(328,120960776315033),(329,1071986467646333073),(330,4722938497201288437782),(331,10920801280799883427865),(332,828762947890700311),(333,4095636594410358423596),(335,139100570230932),(336,103915527094429),(337,15237582609869884022809),(339,1139534415481471191),(340,118761551593625),(342,139103590449315),(344,9408979014205906165922),(345,16912138294),(346,118211795779737),(347,16979992749),(348,125908377215139),(349,12349448340),(350,102266259734690),(351,139100905914530),(352,89471284018418509091504132),(354,14647043593583743614985),(355,125906430795924),(357,2072749),(359,626467786025125371283482615840),(360,1076479072627450006),(361,9372085517261118357532),(362,68916889244802979571433629),(363,12953559068),(365,933483866832999959601661534249),(366,959367887377940637),(367,16980385949),(368,118207836004499),(370,3732381837958938151758736755228688),(371,96718788507646093580116000),(373,1139534415213011097),(375,139102583783488),(376,10268876934),(377,68916741616798395924660372),(378,118211795820677),(379,125906363687060),(380,125905424031891),(383,9408636703797029347473),(384,139103590686877),(385,31434469571377318393446417),(387,16980287645),(388,1396185707164606511),(389,3837359652233730818073),(392,125906363555973),(393,7933005263191407755399),(394,139100503122073),(395,4685909891719199383577),(397,3837359652233730818079),(398,127008962543785),(400,626468994951381887859178111108),(402,15369535657),(404,9408623198495906717853),(405,125906699346089),(406,16980418729),(407,99143871166973854233985028),(408,139102516609181),(409,127558718398597),(410,117110941909145),(411,1139516819939541151),(412,117110337724444),(414,117110606332057),(417,206722548170838),(418,118761551593619),(419,38690312169093846274596905),(422,9408803349072970260535),(424,4381530368342066303838908843065430),(425,981897982155931678),(426,139098824826910),(427,138553901777001),(428,1031441426146468004),(429,124830962956154845956333593),(430,4645201701955135727336014261960735),(431,1062975419631304873),(432,963887428514005056),(433,529902717907004000224303300638),(434,139103322153113),(437,127008962617545),(439,981889732597473426),(444,106390195064580722116526109),(445,9335119975368422367364),(462,1335320),(471,1144052856703164542),(476,55617081744409742328144007),(477,11275001896),(486,207264250781718),(494,69219231389185426411004063),(507,80273342496835),(508,96718788372538105765789725),(509,711647910324084761),(510,887298196832829572),(511,896305396087570564),(513,126458065649769),(514,1139490979067232343),(522,8301823051074750234764),(524,139103656788055),(540,1013430876934693071),(541,1035945575865450695),(542,16980295843),(547,8302021240249243664543),(555,1134992872366678041),(556,38688319745070959851544608),(557,4685896368825487982624),(566,70373643673641),(570,923326993851793540),(572,959367336615452819),(573,932334193106534532),(575,14093889002892771729467),(576,986377388634980484),(577,7140220307840622786016731407319048),(578,119860593524899),(582,139103724937380),(589,8191327264457945718919),(600,4722834910563380363296),(605,8043748802220925706402),(615,14093889002892771729463),(617,4722834874824755691540),(623,118208439787585),(635,8302007728900270465183),(647,1148541614802854033),(664,549710363957796167558068674705),(701,117108189618200),(718,84628386289094863456772113),(724,316951037030912840300000182303),(757,96718788372538105631416337),(759,96718788228420167501340689),(767,38385424085766414564270088),(768,4722834892969180889120),(778,1031441426146336916),(788,1697914241036107814),(822,1751936540138848260),(823,11437553313091718209561),(825,1787965337157812228),(828,1823994134176776196),(830,3514711),(831,1139536612759576738),(833,99135754491495030840434713),(834,3547447),(837,8523427206229543993549),(840,1139540462862344349),(849,3514649),(850,3547417),(856,262474118076930293647676858374),(858,274853518764904977228000968708),(861,3449129),(864,3547433),(867,1783483730447679532),(869,1819512527466643500),(872,11806488200064943972400),(874,972894627769163909),(875,106390158035981836829073433),(883,3547457),(887,3318085),(889,124834577959568931614744608),(891,981902380337037398),(895,3514697),(896,14942340130748496445506),(900,80273342496875),(903,4685909894467307175967),(907,756685010740740136),(909,125354124558468),(913,3514721),(914,900800198816596040),(919,3837386676580274069545),(920,116558031536260),(923,864771401797632064),(927,138548264091780),(934,1143994578694602878),(935,963850593599782998),(970,684627416702812184),(977,14905541226988472623148),(987,140201759989950),(1005,711649014467035166),(1017,1031441426146336915),(1024,819735405523927094),(1026,1035908187637710950),(1027,1148524020469325969),(1040,1008886589873487968),(1041,8302034749398522790045),(1085,62871669679760696973426833),(1097,96718788228411921164140573),(1105,1396163717603188767),(1107,238048428613654),(1108,15237582618668124790857),(1112,1031443076219478164),(1113,3837359652233596502033),(1134,1139536614907257008),(1155,12953255960),(1161,10920940888539839766533),(1166,14093889002891697905695),(1168,31133418915280303409061913),(1171,3383639),(1175,3383607),(1177,154485544902678),(1181,139654889218113),(1183,154487692648470),(1184,3468379716618840883208),(1187,3383679),(1189,689133764974657566),(1192,576530577130709023),(1193,1013428127551529110),(1196,1941716),(1198,1134995623226376222),(1200,869299742987010207),(1205,16980418780),(1213,64987179143083960426365063),(1215,139103792046276),(1219,68009715161149554038136982),(1223,8191327264457543114887),(1225,14093889002891697987639),(1228,10268876828),(1234,109961431654472),(1241,17114497078),(1242,59848580340445931772117127),(1244,10537345173),(1245,1139529467276009625),(1247,105015844151461),(1249,139101979771037),(1250,1139540462392541341),(1261,3383655),(1262,1139541563179573456),(1270,7969880750134456926341),(1271,227055460081686),(1274,968358042658701342),(1281,138551351058559),(1284,1044961021927170212),(1285,711652310518341665),(1288,59847953106111429574983815),(1290,4722938491703528972326),(1294,1139531116677685405),(1295,96718788507646094117044256),(1296,5152281742740121736583994464714894),(1303,1071986469256175665),(1312,139103792046244),(1315,756683907134595081),(1318,864776896871931929),(1323,819741999438700567),(1326,10330505466592283009046),(1330,716158662482231443),(1335,12101681162681919782980),(1339,7674633752569565028488),(1344,4058752127205888016406),(1347,8560226109437797523465),(1352,1013428677844263072),(1353,96718788507646094385348637),(1356,981897982156013608),(1357,106389051204313066236018717),(1362,126457259827241),(1363,16980418748),(1365,10330568524683177787400),(1372,16912932990),(1378,71939277553794800009076881),(1385,139103590490308),(1391,1031442526463664276),(1396,14647012062339038109700),(1402,119860996194508),(1406,1396149973036507155),(1413,9371914347487110922366),(1418,139103590228132),(1424,990910129817329812),(1428,9408708775685859303581),(1432,19932381288),(1450,108312969494662),(1451,99135754568056224505602065),(1455,3088713),(1458,108202919607636518030991401),(1463,138551351058529),(1464,14093889002891899428926),(1469,869299194304913553),(1470,7637744768021773295756),(1471,8412688192242478907524),(1475,69823915520285844989608071),(1480,122408425186410819356295234),(1485,1148531715977003167),(1493,7140220307840622786017830919241760),(1495,1067478469435760772),(1500,3088737),(1502,106390194929471082819952657),(1503,129757876101316),(1509,139654889218145),(1511,7342659926432953843847),(1512,7010591510958125006983),(1516,7969822190145161560199),(1519,62870636653085369849487496),(1524,6004063715513162776193889242218504),(1525,139102516682909),(1535,1540300897387798553),(1536,1540278906014588953),(1538,1860034479222349855),(1540,120960776315013),(1543,16980222140),(1546,188570405363734),(1547,140202632143007),(1549,9335115471767049879709),(1550,981897982155882520),(1553,55616823417926319323906193),(1555,118761551667348),(1565,8191327264457945768071),(1571,314467903397401870129397424169),(1574,1139528917520589001),(1575,1139528917520195737),(1585,1139534415213011140),(1588,106390195064580722183634975),(1589,68010268423848631332905102),(1592,10330568530181138620424),(1596,572004985794191385),(1597,1008926177124515936),(1601,10330505479785952755729),(1621,10920936392637465042952),(1623,1860034478551121945),(1628,139103590686933),(1633,1697904892972556313),(1635,1860043277261791305),(1636,1013431976714297489),(1638,13909417045358889328681),(1640,138553096519884),(1649,84628017435285879810891796),(1653,1148522919883980959),(1658,725166961448943632),(1667,860288145685758111),(1672,981897982155915292),(1675,3800421132487614603289),(1678,68009493773203469805756551),(1681,68010047175525681025196180),(1698,7647042894575097187513856241942583),(1707,99135754568056224505733137),(1708,16980418621),(1711,127007486189734),(1713,4219253766397522424581977686638737),(1723,981897982156275784),(1729,1062977069368598703),(1730,8264843959344669401113),(1731,1139540462795194525),(1737,9335065932723052052508),(1743,10330469431197724491796),(1745,702645111263600673),(1752,1035951070872674400),(1754,734172511369699361),(1760,126459139653737),(1765,9335047913926496157736),(1768,4722834874824755675144),(1769,4722695268184579317780),(1772,139103053307932),(1778,106390194929461736971173917),(1780,14905446628856040898589),(1781,10330505459994743455761),(1783,15237582615368918556697),(1787,1031444175731146949),(1797,626464157218677831915835392145),(1801,62870046294216368882516103),(1803,1139531116745236676),(1807,140201625510047),(1810,139650862686305),(1811,1697913690676453449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696219 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd840ee81070f7d 0xe9c22c88c2820f 0x59c01c88710c2a 0xd4201cc3610206) (w 0x23ba1a8c52b0fe6 0xc6c43883ad0c76 0xd94476431b8156 0x230c2f2831b11c6)) (q (w 0x20ec1b0810306a2 0x94401c435186ba 0x41c1ae883b06a2 0xd461b981a6820f) (w 0x230a083c103020e 0x1aec14685e51162 0x1dd42f583050dc6 0x83c105806111c6))) (q (q (w 0x40c0b3817702f2 0xd7619e837306c2 0x7541a686230b35 0xd3c05b887105f6) (w 0xbf412c839f057a 0xa241fc836d0312 0x1843df80e3051a 0x4d40b983630e9e)) (q (w 0x1b042f587750416 0x1794057874b0dce 0x14a429588e31186 0xb34128894b06ba) (w 0x40c0b38811047a 0x1f8419e837306c2 0x14a445988e281c7 0x40c071821a826b)))) (q (q (q (w 0x626209832481c7 0x23b417e83b9057d 0x1dd447385df026a 0x1d3c6118179170e) (w 0xd6446181891296 0x28417c8373010a 0x1f84071883b0492 0x38e1b081031022)) (q (w 0x2e1c47385df0c01 0xe9c1ac874f1186 0x21c41b98189010a 0xbdc12480a105f2) (w 0x7641b0810302ce 0xe2042c0e3020e 0x20ec071810703b2 0xa3c2f74039810a))) (q (q (w 0x8943ba830500ea 0x59c2f2831b11c6 0x20ec071810706c2 0xe601c823d010a) (w 0xdcc01c86151185 0x234c08181a70206 0x2166ac88ec8073 0x23b2050c1551111)) (q (w 0x164c3f040e382e2 0x1edc2d586f703ca 0x41e2b384c109ca 0x23b2071c0e31111) (w 0x159c2d3853d01c2 0x1d2439181670cc6 0x1efa09ac5dd0686 0x4d40ec81f10406))))) (q (q (q (q (w 0xd0c3a5868502ca 0x18cc2ee879b10e2 0x18143048902826b 0x238c3188663030e) (w 0x1d2c3428165026a 0x17743cd88710686 0x1a942ce41358c66 0x164c2d587e10e4e)) (q (w 0x13743ba86f703f6 0x5562b384c109d6 0x1c8c0838bbd0ee9 0x55446180af0e92) (w 0x41e2b387b702ce 0x41c47184e1030d 0xec1a141078cc6 0xe7c1e481ab0186))) (q (q (w 0x20ec3cd8871020e 0x239c59881688077 0x21c40b386370186 0xec09a41079076) (w 0x33a01dc79b020e 0x1efc3ba806b00e2 0xfc4594880703b2 0x1a9436083c902da)) (q (w 0x1d2c0d58121022e 0x30c12e83431502 0x184430c862111ce 0x38c41d81070076) (w 0x2224450881110e2 0xee31d80a10f36 0x2f2038c21504f5 0x14ac15440a18bca)))) (q (q (q (w 0x180c03e40bd8812 0x280c1d7407d8aca 0x6c26880448187 0x33e08488b0808b) (w 0x117c27c84e700f9 0xae41ff847508f6 0x33c20483450be6 0x11426e8230819f)) (q (w 0x17cc1998409019e 0x33e04184b0808b 0x21c2071cbcb11f1 0x3742083ca570356) (w 0xc0c42341358106 0x15c44a877f0106 0x2824124823d0016 0x22c4072823109d6))) (q (q (w 0xccc0228e170902 0x17cc20482b9068a 0x5560058b6e808b 0x42412640cf819e) (w 0x59605e8c1d050a 0x33c0b281fb0efd 0x1d7408484fe819f 0x10240b281f103f6)) (q (w 0x137426880cf0a7a 0x211a0b2c4c109d6 0x1dfc02b8083007e 0x5940aa84ff01ca) (w 0x130420480cf0a7a 0x25fc26884dd09d6 0x1f201fc5f30812 0xc9203ec55f0a96)))))) (q (q (q (q (q (w 0xfe01f80cf8812 0x14740aac09311f1 0x114293803f02cb 0x1142938164807f) (w 0x181c12785cc82cb 0x199404181e882d3 0x5943d285710c06 0x23b20b8c0bd0c06)) (q (w 0x5e6022851d0c06 0x11428e817111d9 0x9cc00741718c06 0xc74484805b112a) (w 0x180c0b881790f4a 0x11428e80bd0812 0x10241af817182ca 0xa2454385d682f3))) (q (q (w 0x1d2c3a086c113b6 0x239c2f0825d0c8a 0x178412541879076 0x20c20c4c6651212) (w 0x62410e884100b6 0x61c00187a50006 0x2efc2e6823d02f2 0x2f4204866502e2)) (q (w 0xfc022851d0be6 0x2c006405b82ca 0x59405e87a50106 0x1024569400b8006) (w 0x11428e88ed001b 0x21f2005c0cf0016 0x2c28e88710006 0x2ee436b40cf808a)))) (q (q (q (w 0x23b404188950c8a 0x389448a853d0f4a 0x33c02682f712fe 0x59428e80bd088a) (w 0x10242f9804509e6 0x3443e40838c76 0x2e11a800b0106 0x1841368bcf08c5)) (q (w 0x51c05481350b92 0x5a401f82b91a0e 0x2dbc07284090be6 0x11140268165149a) (w 0xfe0058109019e 0xfc3f58c791571 0x1e9447681a3112a 0x134022851d017a))) (q (q (w 0x3400580cf088a 0x366c182be8017 0xb418780b703e9 0xca016c21102da) (w 0x89a019c51b05d6 0x764076403f81e2 0x13ea022c15901b6 0xd2041c04501ca)) (q (w 0x5340a287170216 0x1f4454c891d105e 0x161c2c485851092 0x1d044a3851b0ace) (w 0xd6088803f0c8a 0x1ebc0d88d9f1061 0x11427680650236 0x19628d80f101b6))))) (q (q (q (q (w 0x44c03280e50475 0xfc322874b0d4a 0x146c019878b0222 0x15fc0414035806a) (w 0x146c08980350a8a 0xfc322874b0d4a 0x44407880330f16 0x1f4410985b2806b)) (q (w 0x113c08e8a470982 0x394200804508a6 0x11641b84fb09f2 0x20bc0228553108d) (w 0x146c28c841b0c82 0x1d2437f874b0d4a 0xcc3c5803f0c8a 0xce01a811101e2))) (q (q (w 0x1f44320891d105d 0x212401985670b12 0x19143a089470c72 0xce0f68111007e) (w 0xd63228b5f16ad 0xfe1dd82271075 0x74a022c307108d 0x16410c40658776)) (q (w 0x20ec02287af1086 0x874418803f0776 0xcc41e80651092 0x314091884080cb) (w 0x1c04320863d0836 0x10046e58bab0352 0x147c42382b5037e 0x1d044ed874b0dce)))) (q (q (q (w 0xde43298de50dfe 0x1c8c02287af03ee 0x191411587d10e92 0x20f441b88430222) (w 0x1943c588330066 0x20ec11983bb1076 0xdec32440838776 0x1e2c28f84f91812)) (q (w 0x211c1dd883b00ca 0x159c2ca80c08153 0x77c63440c18222 0x5d420d8a6e818b) (w 0x1f4409c820d0352 0x40427e8401018a 0x14f46e580c10936 0x1bfc39181e10152))) (q (q (w 0x191404187491062 0x1943c5851f007e 0x1fc441b80450f5e 0x20ec019883d0222) (w 0x20fa019c8470776 0xce41c80330016 0xfe0518105036d 0xd02022cb550b8d)) (q (w 0x1942032c33f008e 0x154c07040838516 0x5bc32540a384ca 0x13c0c98c6a8153) (w 0x13e069809f0022 0x1dcc0f780790f79 0x31c4641815d0fbe 0x1a94001812500ee))))))) (q (q (q (q (q (q (w 0x28c17780af0e96 0x6b402e4079845a 0x256409784ed0c62 0x203411682fd07b6) (w 0x27e05182ef0006 0x3060f983010f79 0x32ac11e848d00b9 0x1b042f280ad051a)) (q (w 0x27c11680af0e96 0x27c0608772813f 0x28c1778003015a 0x1742108b64813f) (w 0x18c431a86110bce 0xc144ac877309da 0x179400180ad05fa 0xbbc057874113b6))) (q (q (w 0xb6a060c22d0146 0x1f7c02e858f0842 0xea41d3801711c2 0xbbc05785e50006) (w 0x8fa00bc22d0146 0x8046f4837704b6 0x238435786ab0252 0x19c31b86790ce6)) (q (w 0x27c02e807500de 0x49c1f183df025e 0x1b0403c80c1002e 0x1d2c3a086e70d0a) (w 0xcec00285e5015e 0x664001822d0b3e 0xca00bc0a305de 0x2b400b8067865a)))) (q (q (q (w 0x1e940018798802f 0x1bc320879a80df 0x1e6195803280eb 0x27e08b81210cd9) (w 0x37940368ae901ad 0x1a8c391815f02b2 0x2b665c88d280db 0x30601c827d10e1)) (q (w 0x23ba067c0ad11c9 0xa9401940d38076 0xcc16388f081af 0xc8c01940db8bca) (w 0x3b6124803281c3 0x940b783350445 0xbfc5ef83288203 0x16c462410594ee))) (q (q (w 0x16e47d887311aa 0x42e43a80bd10d9 0x4460f981dd0ebd 0x44e0f781dd0f09) (w 0x44e08981150f05 0x282c3f181e30f39 0x7dc0f587a8822b 0x368c6c2879c822f)) (q (w 0x840ee87da8237 0x1f7a077c0ff01de 0x48629487bd03ba 0x1f6c0f9808b0ebd) (w 0x22c3ae41238f52 0x48c0ee81e70042 0x5dc5ec817d0262 0x4443de408b83b2))))) (q (q (q (q (w 0x3bc06e817b00fe 0x764090808b0206 0x7cc3b9408b84fa 0xf3c08781030f7a) (w 0x22c1ec807f013a 0x1084314407f84fa 0x236420189a50c8a 0x26d412c88d3032a)) (q (w 0x7cc3b980b31422 0x1fc0b981030f7a 0x18fc68e80df0876 0x4dc13e81d9017e) (w 0xbc40b9407f8116 0x2fa205fc13704fa 0x86c15d823d1a0e 0x179406ec74b0d82))) (q (q (w 0x65446080df815e 0x1dcc611803311a6 0x14b429187bd03e6 0x1841788d230a52) (w 0x22c09b807f017e 0x54c11b827d03b2 0xc54012407f87b2 0x27415d8d068117)) (q (w 0xc6018821a813b 0x1f6a03fc08b00fd 0x9205fc82103d6 0x1fc09f81eb0126) (w 0x4c405f83110fca 0x2fe03f81370276 0x76407f803102e5 0x2082018c0bf04fa)))) (q (q (q (w 0x26e40b9809d14ca 0x2760a9823704fa 0x199c06d80dd015d 0xf640a9823700c2) (w 0x25c462803304fa 0x23ec13e81731846 0x1f040f987770c76 0x76405f8031013a)) (q (w 0x2352018c07f07b2 0x1fc3f180310206 0x2760fb89988063 0x19a401980df0f75) (w 0x1543e582e5012e 0x54c11b833b022e 0x1840ff81f707b2 0xc404e81d902e6))) (q (q (w 0x22c31d827d017e 0x7ac04587c08063 0xc603f803103ba 0x1bc3cd82450f31) (w 0x78c01881b9022a 0x1fac19887de80ab 0x51c5e8405580aa 0x13fc10d83cf16aa)) (q (w 0x42419c82dd08f2 0x237a03fc1970aaa 0x22e02a807f053e 0x1e6a04bc14702a1) (w 0x138c709409d80de 0x90c0e6801b0342 0x2cc020834b00a2 0x26fc0b08000817f)))))) (q (q (q (q (q (w 0x341c1e581bb0392 0x7e43b980bf069e 0x25c0a8809d0032 0x1904020807f0116) (w 0x1540cb803103b2 0x1d6c0fe87768003 0x2740fe815480ab 0x600080310c82)) (q (w 0x7bc3e280230f7d 0x431f8641013a 0xc3de40018062 0x162466440238f7e) (w 0xdbc00880cc80ff 0x254c02781cf0592 0x3322008c5890172 0x8a027c5890aae))) (q (q (w 0x135c008408b80fe 0x22c2a38d110023 0x1eb468383cb009e 0x3322027c0230296) (w 0x162402782431b26 0x71c3e480230296 0x46c13c81d903de 0x3072011c0310002)) (q (w 0x90c03f85570a8e 0x1d6c08d809d0296 0x8c018878303e6 0x151c0088c1c809f) (w 0x341c1e58cc90aae 0x8dc13c81d9009e 0x7cc3ad85890296 0x46c1ec809d0f06)))) (q (q (q (w 0x15c01880010046 0xc403a40118046 0x13e16f80108047 0x1d60c080f30365) (w 0x54404b80b30399 0x1fe0cb81b30212 0x4240a881a100bd 0x90c00d405f832e)) (q (w 0x13fc398408b828e 0x6dc053808b07fa 0x6140c180bb00be 0x1d401f84ed00fe) (w 0x6dc02f81b4807f 0xfc68380a5063e 0xd240e6403f89da 0x341c05b8415034a))) (q (q (w 0x237a02fc1bb0542 0x13c02f803f0aaa 0x1dfc0ec80010022 0x209c027802303f2) (w 0xa2c47c403f809e 0x1b0414b823d0472 0x59446280af0e96 0x199c13c80330212)) (q (w 0x23ec00888f111aa 0x7f4000803f0c76 0x75c3a0404f8046 0x199c02783db0c8a) (w 0x7f401f863b11f6 0x1584705404f8046 0xb645be826d18f6 0xaac30580a5063e))))) (q (q (q (q (w 0xa2c0498a1d0a62 0x13c2b388f9102a 0x7e402a801103b2 0x7f4000803f0062) (w 0x18fc6d840118046 0x8c0fe803f0022 0xd4a000c00104f2 0x95c2bf85851386)) (q (w 0x1fac14583550fc2 0x44c01181e307f6 0x60188001022a 0x1912008c32d0e35) (w 0x2772011c57702c6 0x2262018c4e70be6 0xeb4063403f88da 0x21c4001886e809f))) (q (q (w 0x17e2af814880ab 0x180c2f9804515a5 0x161424240458e36 0x13dc1b440758afe) (w 0x1d428c815b029e 0xcec5aa851b081e 0x11439f407582a6 0x2d54520873e808b)) (q (w 0x209c0b7832080ff 0x1fc2de804516aa 0x1d4400408b87fa 0x1bfc34186410982) (w 0x1d2c3a4841b0d4a 0x1ff426f81bd0012 0x20142ee84010116 0xe742fa803300ee)))) (q (q (q (w 0x1c941fe807f0bce 0x11638d8731008a 0x1143a784050e7d 0x177403f871a808b) (w 0x1cdc6ec869080eb 0x20840fe81f11b6a 0x54c4138603008a 0x1fe1fe871b073a)) (q (w 0x843fe83790095 0x120c1b9828b02de 0x1b9c37f87230472 0x1d2c3a4841f01ca) (w 0x199405780091ba6 0xcc31c80770e9a 0x2c5421e839d100a 0x1c9441380f900fe))) (q (q (w 0x1c6c03a87310572 0x2d541fe80451042 0x261fb87090802 0x1cfc00482ad0e35) (w 0x1cfc0018208808b 0x984099803280eb 0x1904400407f866e 0x11403f87db0092)) (q (w 0x1d3405188210cca 0x1cfc001874f00ea 0x1d40808c1c80eb 0x11423a848108f6) (w 0xad4001874e80eb 0x1cfa03fc73f0012 0x2b4c6bb408b8006 0x19ac0fe81331ba6)))))))) (q (q (q (q (q (q (q (w 0x25c0088032812f 0x190402c88008023 0x25e38486390e9a 0x11d4240847b0021) (w 0x2084022807f0f2a 0x2403a873718c6 0x46045874f0e7e 0x1cdc63180971041)) (q (w 0x8403f879500ea 0x1cfc045874f0122 0x1f438d40218012 0x39427f80210bba) (w 0x318c23a847b0022 0x1cfc022808b0e9e 0x17e401940098012 0x7600e80448023))) (q (q (w 0x30ea010c101120d 0x199402440458b2a 0x1d6239868a8093 0x1ca03ec00b0561) (w 0x72c01640738cd2 0xbe333802e805b 0x3203fc5e10335 0xc64019400d8c8e)) (q (w 0x25e0e080328117 0xca04ec5f50065 0xc3401940a584e6 0x25604a8032814f) (w 0xca04dc09b0065 0x9e401940b3848e 0x2fe1348032816f 0xca063c26b0065)))) (q (q (q (w 0xa7401940cd84ea 0x36e13f82768067 0xda206ec27f04a9 0x2439840df84fe) (w 0x9c26081048013 0x9e0cb8cf5012a 0x18ca04ac0990c61 0x135430d8deb023e)) (q (w 0x15142aa8cd10f92 0x155422b88950aa2 0x2ffc1da8c148133 0x2545be40ef824a) (w 0x179c3bf861b064e 0x151404c8deb19a2 0x208c2db87c90aa2 0x1043e4409583b2))) (q (q (w 0x13b4668877f1bd6 0x23e404a84d509c2 0x237c48487eb112a 0x256052800e8083) (w 0x233c04cc00b1205 0x1d2432c864481e7 0x57407cc6a31266 0x102082c1251282)) (q (w 0x4942b3857d01f2 0x1d466840f991da 0x1fac020858d0b06 0x3bc49d80e30cca) (w 0x194c46f86451206 0xf344768d171212 0xa52020c8ed127e 0x10404a88951406))))) (q (q (q (q (w 0x1d600588ce8083 0xfb2077c63b0185 0x29c15e410f814a 0x44233408b8116) (w 0xc46040118136 0x29e20982b48137 0x2ce07f80b30481 0x24a07fc0ed0435)) (q (w 0x32447c40938c72 0x23e404988fa8193 0x24e064888b0cce 0x4e00980190039) (w 0x66116863902cd 0x345c43e8053001d 0xec01086371212 0x24c00c8b6f0cd6))) (q (q (w 0x18e400c88df01e6 0x240c0058356803b 0x7431c80948077 0x66049801916de) (w 0x19ac00c8101112d 0xb4a00ec0930cca 0x2a9c09940c983e2 0x8b4335889702de)) (q (w 0x6400e87a701c6 0x72200ec0930cca 0x74079c16f014a 0x38c33588970112) (w 0x6604986650032 0x5400d801f0011 0x6e3338080802b 0x22a00ec0a3110d)))) (q (q (q (w 0x7e315863102fe 0x6e00c801b0039 0x37dc040cbaf0c91 0x4b407885530872) (w 0x6c28d82a718c6 0x6e00c822d02ce 0x30a045c08d110d 0x92046c01b0c72)) (q (w 0x143c3bf40938036 0x1a944518c830fd6 0x49428587150d0a 0x59c21080c30032) (w 0x38e00d8909011a 0x229a077c01b01dd 0x142c0588715073e 0x38c2a2855119a2))) (q (q (w 0x22c0618019024a 0x242404681670842 0x3bc43e40b18036 0x233c037801b0162) (w 0x2340b380930036 0x22c04c801b112a 0x6c06186370036 0x242468b887c80df)) (q (w 0x23600d88de8117 0x18e4037801b0129 0x2c600d887c8127 0x242400d8d17119d) (w 0x23400d80b10af6 0x59c03781010126 0x24e31d86370c72 0x1e92061c01b119d)))))) (q (q (q (q (q (w 0x50400a40e38036 0x4462a2801481df 0x97c2238a910029 0x1dfa089c51b042a) (w 0x24543f582d704c6 0x40407180c30036 0x854114809300de 0x384052810f07e6)) (q (w 0x1faa08ac06f0032 0x91408987c90bfe 0x2424045825d02ce 0x2c400d8019122a) (w 0x38c0618077011a 0x46e049806f0202 0x309c27d81b10221 0x5646f580e50efe))) (q (q (w 0x1f2408e81db1266 0x1c428d82450fd6 0x6c00c8013012a 0x29408080e30186) (w 0x46c08a839f00de 0x3ba088c0b1011a 0x3be28d8a910256 0x14c00d8641001d)) (q (w 0x252088c06f0222 0x1bc088801b0c7a 0x41407c8040822b 0xf642cf8167024a) (w 0x179400c81110b9e 0x38c061811500ee 0x6c48a806f0202 0x3bc46f40418126)))) (q (q (q (w 0x6403d80b10082 0x10600d801300de 0x2c203dc63f0221 0x1f243bf807b04c6) (w 0x104110822912ba 0xf6400d859f122a 0x24c037810101c6 0x23200cc0c30032)) (q (w 0x6600d80190132 0x235c00c809d059d 0x9c3de401b8bbe 0x6c0ff81f70ee6) (w 0x249c60286ff0fbe 0x21bc32287410e92 0x177c40680190c76 0x18e446f88d302a6))) (q (q (w 0x237a013c8c111b2 0x9c3cc81fd0036 0x235444388c111b2 0x9e06680388037) (w 0x26cc469801711bd 0x6f466189b28083 0x230431c804080df 0x1084037401b8036)) (q (w 0x230446c88d30f32 0x6c08086390032 0x1060fb8a9a8037 0x235c406807d11bd) (w 0x6e31b801b00df 0x27c0ab86ad0581 0x4043c7407b9226 0x4043cf407d90ce))))) (q (q (q (q (w 0x62c00a408d911a 0x33ac5cd8371181e 0x305c16580d1057e 0x26cc60287df0026) (w 0x234c00c86450e82 0x2302049c8df0c72 0x24c2b38cc700de 0x18e446986450e82)) (q (w 0x1be31b801911b2 0x1bc2f0863711b1 0x404443406f8036 0x1e62037c06f0127) (w 0x18e4469806f195e 0x1d0431d886f04ba 0x6446c85e10c8a 0x5200dc6370036))) (q (q (w 0x40c613406f8a96 0x77c3eb40998a3e 0x5aa04fc1170f6a 0xa6a058c5fd099e) (w 0x164400a40c385c6 0x3be2ca83dc81c7 0x5207cc2e901b5 0x5612982a70872)) (q (w 0x4162bf858503a1 0x2582088c0130579 0x4c15f41158026 0x34600980d0822f) (w 0x306a08dc0130975 0x4c086411d8026 0x47e009867e821b 0x3aa05dc0130175)))) (q (q (q (w 0x4c03840eb8026 0xb6009802c80e3 0x2e6a006c0130019 0x4c00f41218026) (w 0x154c08280148027 0x10ac00840158a36 0x261a008c52509a2 0x1a433c401f879e)) (q (w 0x41626c8d6280d3 0x48e468800b1209 0x49e3f5895110f9 0x4a63cb800b0f3d) (w 0xcec00281f100d9 0x19603286b080db 0x1efa095c05d1211 0x2242097c7c90006))) (q (q (w 0x244448684cf0146 0x237a051c5fd02d6 0x3f4197401d803a 0x5404040fd82ae) (w 0x33c6318553025a 0x18e44764081888a 0x18e4444412d922a 0x108c1974131912e)) (q (w 0x1b1c3778679058a 0x1d2437f85df0d96 0x21f209ac019037a 0x3d4380405580aa) (w 0x7dc6f283791722 0x1be2ad806e81eb 0x1a940ac80431ba1 0x10e00c86450e96))))))) (q (q (q (q (q (q (w 0x236209dc01d11a9 0x232409588fd15be 0x241431c88e4827f 0x5160cc816a8283) (w 0x23d20a3c19911d1 0x81c32e40a38146 0x1a20a4c0190c26 0x5640af80430232)) (q (w 0x1a6320886c8087 0x38a04dc09b1185 0x18e43df40e38b2a 0x6c47041198f96) (w 0x1140a180088297 0x1bc205811b0b2a 0x147459084fd0a96 0x55406788ec808b))) (q (q (w 0x221c03987728237 0x3134022414390de 0x53621b81a8808b 0x53e3ee80bd0fc9) (w 0x54646880bd1209 0x643d983470f89 0x15dc50a4157954a 0x1cbc20d81a9029e)) (q (w 0x42c09f83a904ba 0x6fc037851f0206 0x12a085c019004a 0x2c41bc80f51bd2) (w 0x1b9c4a3872305ce 0x1d2c3a08749098e 0x7dc08586450962 0x140c0a9819f02ae)))) (q (q (q (w 0x1bc250853d189e 0x2a9400c8025037e 0x8e414981168097 0xb4426084cb0f02) (w 0x22458581f70962 0x40c025811902a2 0x14f4627851f0a06 0x6401281bf00de)) (q (w 0x2882044caa50c72 0x3bc10580b910f6 0x1dac4fa87d709b2 0x1bfc3918d57018a) (w 0x225c3da86450e92 0x19c5528089110a 0x2f408086030c7a 0x14f462780a70132))) (q (q (w 0x100401281bf00de 0x22631c8019056a 0x40c07680cd0435 0x23ec1a388f2814f) (w 0x224552888b10e6 0x6417580bd0c7a 0x40401280a70c72 0x17941a340898c82)) (q (w 0xbf408240a78032 0xa44146855f00de 0x82c081817500c2 0x184278864e80c3) (w 0x8f4143840f1296 0x39c2468bbf000e 0x1f843ba80a70256 0x54c0cf822b00e6))))) (q (q (q (q (w 0x180c08d8055028e 0x19143a586c10dce 0x404177803904fa 0x9c05e809b0bca) (w 0x6404480250006 0x1bc70f87e0800f 0x2a9c4b580ab022e 0x46c00388ef010a)) (q (w 0x26c2f2810105de 0x9f402a8027017a 0x22401280030072 0x9614589c4800f) (w 0x177c30083730471 0x1c3d281fd0032 0x4b41d4800b119e 0x4243e4402781da))) (q (q (w 0xd5c4848059004e 0x243400387a50c7a 0x9e005812d11da 0x179407283510c01) (w 0xea40138dd301be 0x7f41ec80190676 0x233c09680070f4a 0x9e47682670016)) (q (w 0x233c0de88a90e81 0x2c281812b0032 0x1e9418b80550c7e 0xe60138503000e) (w 0x4aa030c01904dd 0x1c3d280610c6e 0xe448a80270a06 0x152030c00b119e)))) (q (q (q (w 0x9c28180610c76 0x63a013c039122a 0x287c184834115fa 0x1d2c37386850d4a) (w 0x7bc00c86450c02 0x18f401d40398752 0x18401c82b280c3 0x91407887c9119e)) (q (w 0x22e43d288ed025a 0x9c47c8007121a 0x8e4140812e804f 0x2fc07281ef0222) (w 0x112c2ed8aab02ba 0x19f43088c010836 0xd0432286d9005e 0x4ac07382a30e82))) (q (q (w 0x2c04e88cf04de 0xea449980ed0a06 0x1c3d28027024a 0x9bc09540618032) (w 0x6400588cf0c6e 0x1c3d280270a06 0x1d02030c061122a 0x22c057863706b6)) (q (w 0x9c00c800b119e 0x18419d80070f4a 0x134c063829880c3 0xdcc07281a307c2) (w 0x405b807901fe 0xec322874b0dce 0x140c03080550c7e 0x6400387a5004e)))))) (q (q (q (q (q (w 0x57401580fc80e7 0x1dc01b8dd30842 0x1d2437f874b0d4a 0x1d4015c0190c8a) (w 0x4095803b00e6 0x140c03080550c7e 0x22e400387a5004e 0x1440d1821a804f)) (q (w 0x274070803301ae 0x9c44a80a501da 0xb5c08482388067 0x243445c80a10f92) (w 0x1b0410b823d112a 0xde00c80af0e96 0x1fac01b811311f1 0x1a1444a825d0cde))) (q (q (w 0x6bc00c80af0e96 0x9c3d2800b119e 0xcc003812d11da 0xfc2019c8ed04ce) (w 0xde2aa81cb01d6 0x13b4664802d16f5 0xdc0978deb0efe 0x45447c856701ca)) (q (w 0x37bc4f78ce312ba 0x24543528951024e 0x39c31b874b0e82 0x2c467808b015e) (w 0x21f409280950032 0x2254281800f00a6 0x1c3d28033004e 0x1e3a013c067001f)))) (q (q (q (w 0x1c094402d8c82 0x37c19887ba8067 0x232c19d83d900b2 0xdc0548884806f) (w 0x48c02d863d154a 0x18e400a86030016 0x3c00380330676 0x2c0344033804e)) (q (w 0x9843c840338066 0x1e9c31e87a1014e 0xcc007802d0c72 0x1f12016c007004e) (w 0x284198807b04ba 0x2c406f8dd314ba 0xfc00183d903fa 0x1d2c36086a5088a))) (q (q (w 0x17943228741128e 0x1ed201bc33b0032 0x37c44883310142 0xfc01b82610676) (w 0x297201bc019088a 0x111401f8dd300f6 0x19143a586c10d4a 0x4c201dc0190bca)) (q (w 0x97401d81fd0192 0xde00180371216 0x224c6f487a30615 0x1c8c222803f01ea) (w 0x1b9c0fe82e70e92 0x642f286450e96 0x37c19887b280a3 0x5141ec80510c82))))) (q (q (q (q (w 0xcc016863d006e 0x1c00780270c72 0xdc320886680b7 0x98402d86390c7a) (w 0xcc013802d000e 0x190443f405b801e 0x1c31e803700b6 0xcc0168639001e)) (q (w 0xcc43e04037804e 0x17941ec803901be 0xcec2228019007e 0xe4130888a8073) (w 0x1a0c51782968073 0x37dc311823d0b82 0x361c08e82390802 0x17942af828b0122))) (q (q (w 0x2a4c09a405b8c06 0x16c3e0806b1126 0x374c0ae80e501b2 0x111401f80770002) (w 0x1d2c36086a50dce 0x179432287490dfe 0x23cc31c88fb0032 0xfb201fc0150c7a)) (q (w 0x47c0b78053021a 0x21cc01f888b00b7 0x23ec47981490072 0x28c00380150c7a) (w 0x19143a08947006e 0x9c01985e5005a 0x6400780030c72 0x2fac06f8330802b)))) (q (q (q (w 0x1e6c19d80a10f7e 0x1efa016c0031142 0x960018051004a 0x154012805b05dd) (w 0xc3cd8027005a 0x3c04d8603028e 0x9600380150016 0x297431d8121020d)) (q (w 0x25ac16581fd00de 0x1a9401288ef01a6 0x2c04d80af0e96 0x543cd80270032) (w 0x1e003800f0006 0x5400380ad11c5 0x1e6a001c00f0006 0x19c02b40078182))) (q (q (w 0x3e00188de8017 0x238446080a711b1 0x146409c87de802b 0x106c50a85670aee) (w 0xea42f0825d0e5e 0x149400188e111b2 0x96001886f0c7a 0x21bc001863d0029)) (q (w 0x2c7128003004a 0xc469863907b2 0x24a005c0030f32 0x5600187990006) (w 0x19c46f400b8016 0x351420c40258006 0xea400c8645199a 0x1ef41b98d86804f))))))))) (q (q (q (q (q (q (w 0x1b9c57a81f70da2 0xa0c3ac8d5f08b6 0xdac50a899304b2 0x17cc01385e10832) (w 0x180c1d485710032 0x9a016c00311be 0x311c2f284190bce 0xc46f802d1182)) (q (w 0x940a5800310de 0x2e00a800b0006 0x21bc00d831711c1 0x1642f0818c804f) (w 0x236c041802d8f7a 0x6c470895911be 0x2b140a140338006 0x1d2c20d88c10dce))) (q (q (w 0x1914397803b0c22 0x23642f0825d00fe 0x1243ef80190c7a 0xcc29e808f0ace) (w 0x9c01283d911a6 0x6c47083a903fa 0xb201bc00b0006 0x237c019803700be)) (q (w 0x6c46988e111b6 0x2c0018027004a 0x237a005c00310de 0xc443800304c2) (w 0x17841a3400b8016 0x640a58025004f 0xc3cc8101110e 0x33c00b88c0805b)))) (q (q (q (w 0x44430e863d0062 0x39c001805704e2 0xc46a802d11b2 0xc46a402d8016) (w 0x135400640338016 0x2744b58aa7043e 0x9a007c033001e 0xbb408840278032)) (q (w 0x9c401888dd056e 0x9c001818c806f 0x9c001814a804f 0x5c07d400f801e) (w 0xc00d88e1015a 0xb4019800311be 0xc09d400f801e 0x221a005c00f0016))) (q (q (w 0xc437400f8006 0x5e320800b8016 0x236c0a585e10045 0xc46f805d045a) (w 0x1c0cf80250c7e 0x5c0aa800b0676 0x9e00188e08047 0xdc4608e270c89)) (q (w 0x8b40a585e10afa 0x18fc00188df00ba 0x2c19d8017000e 0x238a003c0250046) (w 0x191445080ad0456 0x178400c814518f2 0xcec00188df00ba 0x1c00b800b0c7e))))) (q (q (q (q (w 0x1e001814b004a 0x5e00b800311a5 0x15c4379804101a9 0x87a011c9470032) (w 0x2c4b580d1003e 0x8c46a820f04e2 0x1b9c39182e71126 0x19143a587410e92)) (q (w 0x5c00083150f7a 0x942f0801911b6 0x1f7c09b863f11b2 0x237c0058003000e) (w 0x67c00187990296 0xa2c06587bc800f 0x1b5c29e865106e6 0x1d24391889d11b6))) (q (q (w 0xc46c85e10c8a 0x9400c800b0c7e 0x1b2c0e18042803f 0x224c23f83e50ee6) (w 0x9c430882fd0176 0xc0401888dd0f7a 0x237c4ac801f11aa 0x227401588c111b6)) (q (w 0x1b9c1738741128e 0x1d2c35280630296 0x18fc46c85e10c8a 0x400b80030032) (w 0x601280070016 0x24840264007802a 0x236444387df11aa 0x4005863f0006)))) (q (q (q (w 0x1e00b8007004a 0x1c00180010039 0x6000800e800f 0x13403888a911a9) (w 0x9c0008053000e 0x178432287410036 0x2c31f800311b2 0x600b8019004a)) (q (w 0x36c07c82ab0169 0xc4c043897b045e 0xdb406e819c8007 0x6fc1708191055e) (w 0x12f400140078002 0x1c004813d0936 0x26408182f509a2 0x13042d488748007))) (q (q (w 0x3411c40078002 0x173c0bf853d000e 0x2dfc01e87e50002 0x3342a5806f0006) (w 0x389408181bf056a 0x42e7809f0ca6 0x188c26c8012800f 0x45c0e28647045e)) (q (w 0x2dfc36a80b302fa 0x6fc03781030022 0x1364117400b8002 0x69c36a800d02fa) (w 0x2c0018b7f02fe 0x40c0df854b00de 0x157c02b40038002 0x147c003400b837e)))))) (q (q (q (q (w 0x389402787e6800f 0x27c0df853d0ca6 0x1c3c3eb400d8c7a 0x14f4003800d00fa) (w 0x2c02b809f037e 0xa003c0010f3e 0x147c02b89bb0c7a 0x239400080070f3e)) (q (w 0x235c00088f10002 0x12443a40038002 0x4003c7e50002 0xe00088f10006) (w 0xbd428e898f0011 0x2e00089028013 0x114037814d0095 0x40c0df851f019a))) (q (q (w 0x36000800b0f3e 0x4e44f682f316fd 0x408182b50a3e 0x235c000800d0f3e) (w 0x4472400d8002 0x36000888d001a 0x313407b80e30011 0x1de2004c00b008a)) (q (w 0x3e00088c7006a 0x24007863d1b81 0xb5410280010802 0x242af828b0122) (w 0x1643e1400f8002 0x19143a089470162 0x19419f40118002 0x30a009c3a90612)))) (q (q (q (w 0x1a14017875916e2 0xf8416183750026 0x23fc1d481fd143e 0x11c35a40138002) (w 0xcfc1a084cf01d2 0x24bc4a3806d15fa 0x231c00986e10dca 0x37043e185cf11fe)) (q (w 0x24005800f0022 0x21d400081330752 0x194c7128001000a 0x446b8003001a) (w 0x4446800111ca 0x2394320800111e2 0x38408740038002 0x25c08a400582de))) (q (q (w 0x1a002c0f3000a 0x2a003c0010c82 0xc0108007000a 0x232002c00111e2) (w 0x1400183d90266 0x239400088f10002 0x401440038002 0x231a001c003000b)) (q (w 0xc47280f10102 0x240c00088d70002 0x502001c0050002 0x180010052) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h120 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,Z799,Z1712,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z173,Z4065,Z173,Z173⟩,Z995,(R u101 Z1898 101),Z3335⟩,⟨⟨Z500,(R Z4143 u50 50),Z500,Z500⟩,Z1193,(R Z2169 u122 122),Z3661⟩,⟨Z645,Z1532,Z2411,Z3917⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z819,Z1773,(R u120 Z2841 120)⟩,⟨⟨(R Z270 u5 5),Z4083,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1039,Z1958,Z3436⟩,⟨Z520,Z1225,Z2254,Z3761⟩,⟨Z702,Z1554,Z2444,Z3933⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z920,Z1815,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z346,(R Z4103 u42 42),Z346,Z346⟩,(R u21 Z1077 21),Z2011,Z3515⟩,⟨Z550,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2344,Z3858⟩,⟨Z754,Z1585,Z2583,Z3952⟩⟩,⟨⟨⟨Z141,(R Z4045 u26 26),Z141,Z141⟩,Z957,Z1866,(R Z3236 u59 59)⟩,⟨⟨(R u65 Z443 65),(R Z4123 u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1132 21),(R u120 Z2051 120),Z3614⟩,⟨Z593,Z1434,Z2375,Z3898⟩,⟨Z782,(R Z1629 u28 28),(R u60 Z2656 60),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3994,(R u1 Z11 1),(R u1 Z11 1)⟩,Z807,Z1752,(R u120 Z2793 120)⟩,⟨⟨Z177,Z4069,Z177,Z177⟩,(R Z1013 u28 28),(R u37 Z1906 37),Z3351⟩,⟨⟨Z504,(R Z4152 u62 62),Z504,Z504⟩,Z1213,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3670⟩,⟨Z657,Z1538,Z2415,Z3921⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,Z823,Z1788,(R u120 Z2904 120)⟩,⟨⟨Z290,(R Z4087 u50 50),Z290,Z290⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),Z3467⟩,⟨Z531,Z1229,Z2262,Z3784⟩,⟨Z709,Z1560,Z2459,Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z924,Z1825,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z382,Z4107,Z382,Z382⟩,(R u85 Z1105 85),Z2026,Z3522⟩,⟨Z556,(R u123 Z1377 123),Z2359,Z3863⟩,⟨Z764,Z1589,(R (R Z2591 u113 113) u122 122),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z152,Z4051,Z152,Z152⟩,Z969,Z1870,Z3274⟩,⟨⟨Z470,Z4127,Z470,Z470⟩,(R u85 Z1156 85),Z2055,Z3620⟩,⟨Z601,(R Z1445 u124 124),Z2383,Z3902⟩,⟨Z786,Z1646,Z2676,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1756,Z2806⟩,⟨⟨Z181,Z4073,Z181,Z181⟩,Z1022,(R u101 Z1933 101),Z3388⟩,⟨⟨Z510,Z4160,Z510,Z510⟩,(R u120 Z1217 120),Z2203,Z3721⟩,⟨(R Z668 u69 69),Z1542,Z2421,Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,Z829,Z1799,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4091,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z3500⟩,⟨Z541,(R (R Z1336 u89 89) u122 122),(R Z2274 u124 124),Z3818⟩,⟨Z719,Z1569,(R Z2482 u128 128),(R Z3944 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4037 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,Z929,(R Z1840 u44 44),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z403,Z4113,Z403,Z403⟩,(R u85 Z1109 85),(R u120 Z2043 120),Z3550⟩,⟨Z562,Z1421,Z2366,Z3880⟩,⟨Z773,Z1598,Z2613,Z3963⟩⟩,⟨⟨⟨Z158,Z4055,Z158,Z158⟩,Z981,(R u37 (R Z1888 u5 5) 37),Z3319⟩,⟨⟨Z489,(R Z4133 u50 50),Z489,Z489⟩,(R u85 Z1167 85),Z2154,Z3641⟩,⟨Z611,(R (R Z1496 u89 89) u125 125),Z2388,Z3906⟩,⟨Z790,(R Z1656 u128 128),Z2683,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4002 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z815,Z1763,(R u120 Z2837 120)⟩,⟨⟨Z186,Z4079,Z186,Z186⟩,Z1033,(R u101 Z1938 101),Z3418⟩,⟨Z516,(R u120 Z1221 120),(R Z2218 u105 105),Z3746⟩,⟨Z690,Z1546,Z2428,(R Z3929 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z862 65) 85),Z1809,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z335,(R Z4099 u62 62),Z335,Z335⟩,(R u85 Z1069 85),(R u101 Z1997 101),Z3508⟩,⟨Z545,(R Z1340 u122 122),(R u101 Z2317 101),Z3824⟩,⟨Z724,Z1580,(R Z2486 u128 128),Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1845,Z3221⟩,⟨⟨(R u1 Z408 1),(R Z4117 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,(R u120 Z2047 120),Z3578⟩,⟨(R (R Z588 u28 28) u44 44),Z1426,Z2371,Z3886⟩,⟨Z777,Z1606,(R Z2619 u59 59),Z3967⟩⟩,⟨⟨⟨Z162,Z4059,Z162,Z162⟩,Z985,(R u101 Z1892 101),Z3325⟩,⟨⟨Z496,(R Z4139 u62 62),Z496,Z496⟩,(R u85 Z1171 85),(R (R Z2164 u105 105) u122 122),Z3652⟩,⟨Z615,(R (R Z1525 u26 26) u62 62),Z2394,(R Z3910 u50 50)⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u120 Z2692 120),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3991,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,(R (R Z1737 u42 42) u50 50),(R u120 Z2790 120)⟩,⟨⟨Z174,Z4066,Z174,Z174⟩,Z996,(R u101 Z1901 101),Z3337⟩,⟨⟨Z501,(R (R Z4146 u50 50) u62 62),Z501,Z501⟩,Z1196,Z2170,Z3665⟩,⟨Z647,Z1533,Z2412,Z3918⟩⟩,⟨⟨⟨Z35,Z4008,Z35,Z35⟩,Z820,Z1775,(R u120 Z2842 120)⟩,⟨⟨Z284,Z4084,Z284,Z284⟩,Z1040,(R u37 Z1959 37),Z3437⟩,⟨Z521,(R u120 Z1226 120),Z2256,Z3762⟩,⟨Z703,Z1557,(R Z2456 u44 44),Z3935⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,Z1817,(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z363,Z4104,Z363,Z363⟩,(R u21 Z1078 21),Z2016,Z3517⟩,⟨Z551,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2354 u42 42) u62 62),Z3860⟩,⟨Z757,Z1586,Z2586,(R Z3953 u50 50)⟩⟩,⟨⟨⟨Z149,(R (R Z4048 u26 26) u62 62),Z149,Z149⟩,Z959,Z1867,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4124,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1133 21),Z2052,Z3616⟩,⟨Z596,Z1437,Z2377,Z3899⟩,⟨Z783,(R Z1631 u28 28),Z2657,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u42 42),(R u1 Z16 1),(R u1 Z16 1)⟩,Z808,Z1753,(R u120 Z2794 120)⟩,⟨⟨Z178,Z4070,Z178,Z178⟩,(R Z1014 u28 28),(R u37 Z1907 37),Z3352⟩,⟨⟨Z505,Z4153,Z505,Z505⟩,Z1214,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3689⟩,⟨Z660,Z1539,Z2416,Z3922⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R u1 Z44 1),(R u1 Z44 1)⟩,Z824,Z1796,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z297 u69 69),(R Z4088 u50 50),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1970 37),Z3471⟩,⟨Z532,Z1325,Z2264,Z3787⟩,⟨Z713,Z1562,(R Z2460 u44 44),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,Z925,Z1828,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z400,Z4108,Z400,Z400⟩,(R u85 Z1106 85),Z2029,Z3524⟩,⟨Z557,(R u123 Z1385 123),Z2361,Z3864⟩,⟨Z766,Z1591,(R (R Z2592 u113 113) u122 122),Z3960⟩⟩,⟨⟨⟨Z155,Z4052,Z155,Z155⟩,Z970,(R u37 Z1874 37),(R u60 Z3283 60)⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4128,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,(R u85 Z1157 85),(R u120 Z2056 120),Z3632⟩,⟨Z602,(R u85 Z1475 85),Z2385,Z3903⟩,⟨Z787,Z1653,Z2677,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z812,Z1758,Z2824⟩,⟨⟨Z182,Z4074,Z182,Z182⟩,Z1026,(R u101 Z1935 101),Z3399⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u120 Z1218 120),(R u123 Z2204 123),Z3722⟩,⟨(R Z669 u69 69),Z1543,Z2424,Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,Z830,Z1800,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z331,Z4092,Z331,Z331⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z3501⟩,⟨Z542,(R (R Z1337 u89 89) u122 122),(R u37 Z2278 37),Z3820⟩,⟨Z720,Z1571,Z2483,Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4038 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,Z930,(R Z1842 u44 44),Z3211⟩,⟨⟨Z404,(R Z4114 u42 42),Z404,Z404⟩,(R u85 Z1110 85),Z2044,Z3572⟩,⟨Z565,Z1422,Z2367,Z3881⟩,⟨Z774,Z1599,(R (R Z2615 u49 49) u59 59),(R Z3964 u26 26)⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,Z982,(R u101 Z1889 101),Z3321⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,(R u85 Z1168 85),Z2156,Z3645⟩,⟨Z612,Z1500,Z2389,(R Z3907 u42 42)⟩,⟨Z791,(R Z1657 u128 128),(R u120 Z2685 120),(R Z3983 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,Z1765,(R u120 Z2838 120)⟩,⟨⟨Z187,Z4080,Z187,Z187⟩,Z1036,(R u101 Z1939 101),Z3425⟩,⟨Z517,Z1222,Z2250,Z3756⟩,⟨Z691,Z1547,Z2429,Z3930⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z868 65) 85),Z1812,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z336,(R Z4100 u62 62),Z336,Z336⟩,(R u85 Z1073 85),(R u101 Z1998 101),Z3510⟩,⟨Z546,Z1341,(R (R Z2325 u105 105) u125 125),Z3825⟩,⟨Z746,Z1582,(R Z2487 u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4042 u26 26) u50 50),(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,Z1846,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),(R Z4118 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,Z2048,Z3579⟩,⟨(R (R Z589 u28 28) u44 44),Z1428,Z2372,Z3895⟩,⟨Z778,Z1614,(R Z2643 u113 113),Z3968⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,Z986,(R u101 Z1894 101),Z3327⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,Z1180,(R (R Z2166 u105 105) u122 122),Z3654⟩,⟨Z616,Z1527,Z2399,Z3911⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),(R Z2697 u124 124),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,Z805,Z1749,(R u120 Z2791 120)⟩,⟨⟨Z175,Z4067,Z175,Z175⟩,Z999,(R u101 (R Z1904 u69 69) 101),Z3339⟩,⟨⟨Z502,(R Z4147 u50 50),Z502,Z502⟩,Z1199,Z2188,Z3666⟩,⟨Z648,Z1536,Z2413,Z3919⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4013 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z821,Z1785,Z2858⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,Z1041,(R u37 Z1960 37),Z3439⟩,⟨Z522,(R u120 Z1227 120),Z2258,Z3763⟩,⟨Z705,Z1558,(R Z2457 u44 44),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,Z1818,(R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60)⟩,⟨⟨Z372,Z4105,Z372,Z372⟩,(R u85 Z1103 85),Z2020,Z3519⟩,⟨Z554,(R (R Z1366 u28 28) u59 59),Z2356,Z3861⟩,⟨Z758,Z1587,(R (R Z2588 u113 113) u122 122),Z3954⟩⟩,⟨⟨⟨Z150,(R Z4049 u26 26),Z150,Z150⟩,Z967,Z1868,(R u60 Z3270 60)⟩,⟨⟨Z459,(R Z4125 u50 50),Z459,Z459⟩,(R u21 Z1142 21),(R u120 Z2053 120),Z3618⟩,⟨Z597,(R Z1442 u124 124),Z2379,Z3900⟩,⟨Z784,(R Z1632 u28 28),(R u60 Z2667 60),(R Z3973 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3996 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,Z1754,Z2797⟩,⟨⟨Z179,(R Z4071 u50 50),Z179,Z179⟩,(R Z1015 u28 28),(R u37 Z1910 37),Z3378⟩,⟨⟨Z506,(R Z4158 u62 62),Z506,Z506⟩,(R u120 Z1215 120),(R (R Z2195 u44 44) u59 59),Z3716⟩,⟨(R Z665 u69 69),Z1540,Z2417,(R Z3923 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4017 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z825,Z1797,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4089,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1061 85),(R u37 Z1972 37),Z3488⟩,⟨Z534,Z1328,Z2267,Z3789⟩,⟨Z717,Z1563,(R Z2461 u44 44),Z3942⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4035 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,Z1837,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,(R u85 Z1107 85),(R Z2034 u56 56),Z3525⟩,⟨Z558,(R u123 Z1387 123),Z2362,Z3866⟩,⟨Z771,Z1595,(R Z2593 u122 122),Z3961⟩⟩,⟨⟨⟨Z156,Z4053,Z156,Z156⟩,Z972,(R u37 Z1878 37),Z3317⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4131 u62 62),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u85 Z1159 85),(R u120 Z2057 120),Z3635⟩,⟨Z609,(R u85 Z1481 85),Z2386,Z3904⟩,⟨Z788,(R Z1654 u128 128),(R u120 Z2679 120),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z813,Z1760,(R Z2829 u56 56)⟩,⟨⟨Z184,(R Z4077 u62 62),Z184,Z184⟩,Z1027,(R u101 Z1936 101),Z3415⟩,⟨⟨Z513,(R Z4167 u62 62),Z513,Z513⟩,Z1219,(R u123 Z2206 123),Z3724⟩,⟨(R Z670 u69 69),Z1544,Z2426,Z3927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R u1 Z836 1) 21),Z1801,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z333,Z4093,Z333,Z333⟩,(R u85 Z1066 85),(R u101 Z1995 101),Z3505⟩,⟨Z543,(R (R Z1338 u89 89) u122 122),(R u101 Z2304 101),Z3821⟩,⟨Z721,Z1572,(R Z2484 u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4039 u26 26) u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,Z932,(R Z1843 u44 44),Z3219⟩,⟨⟨Z405,(R Z4115 u42 42),Z405,Z405⟩,(R u85 Z1111 85),(R u120 Z2045 120),Z3575⟩,⟨Z566,Z1423,Z2368,Z3883⟩,⟨Z775,Z1600,(R (R Z2616 u49 49) u59 59),Z3965⟩⟩,⟨⟨⟨Z160,(R Z4057 u50 50),Z160,Z160⟩,Z983,(R u101 Z1890 101),Z3322⟩,⟨⟨Z492,Z4135,Z492,Z492⟩,(R u85 Z1169 85),Z2158,Z3649⟩,⟨Z613,Z1503,Z2390,Z3908⟩,⟨Z792,(R Z1658 u128 128),(R u120 Z2686 120),(R Z3984 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,Z1770,(R u120 Z2839 120)⟩,⟨⟨Z190,(R Z4081 u42 42),Z190,Z190⟩,Z1037,(R u101 Z1940 101),Z3432⟩,⟨Z518,(R u120 Z1223 120),Z2251,Z3758⟩,⟨Z693,Z1550,Z2430,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,Z1813,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z343,Z4101,Z343,Z343⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),Z3512⟩,⟨Z547,Z1358,Z2329,Z3830⟩,⟨Z747,Z1583,Z2579,(R Z3950 u42 42)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4043 u26 26),(R u65 Z130 65),(R u65 Z130 65)⟩,Z945,Z1864,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),(R Z4119 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),(R u120 Z2049 120),Z3602⟩,⟨(R (R Z590 u28 28) u44 44),Z1431,Z2373,Z3896⟩,⟨Z780,(R Z1627 u28 28),Z2647,Z3969⟩⟩,⟨⟨⟨Z164,(R Z4063 u62 62),Z164,Z164⟩,Z988,(R u101 Z1895 101),Z3328⟩,⟨⟨Z498,(R Z4141 u50 50),Z498,Z498⟩,Z1182,(R (R Z2167 u105 105) u122 122),Z3656⟩,⟨Z617,Z1529,Z2401,Z3913⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3993,(R u1 Z10 1),(R u1 Z10 1)⟩,Z806,Z1750,(R u120 Z2792 120)⟩,⟨⟨Z176,(R Z4068 u42 42),Z176,Z176⟩,(R Z1011 u28 28),Z1905,Z3341⟩,⟨⟨Z503,Z4149,Z503,Z503⟩,(R Z1205 u56 56),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3668⟩,⟨Z656,Z1537,Z2414,Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4014 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z822,Z1787,(R u120 Z2888 120)⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R u21 Z1049 21),(R u37 Z1961 37),Z3458⟩,⟨Z528,(R u120 Z1228 120),Z2260,Z3764⟩,⟨Z706,Z1559,(R Z2458 u44 44),Z3939⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,Z923,Z1824,Z3204⟩,⟨⟨Z379,(R Z4106 u50 50),Z379,Z379⟩,(R u85 Z1104 85),Z2022,Z3521⟩,⟨Z555,(R u123 Z1374 123),Z2358,Z3862⟩,⟨Z761,Z1588,(R (R Z2589 u113 113) u122 122),Z3956⟩⟩,⟨⟨⟨Z151,Z4050,Z151,Z151⟩,Z968,Z1869,(R u60 Z3271 60)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u21 Z1144 21),(R u120 Z2054 120),Z3619⟩,⟨Z598,(R Z1444 u124 124),Z2382,(R Z3901 u26 26)⟩,⟨Z785,Z1635,(R u120 Z2674 120),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,Z1755,Z2804⟩,⟨⟨Z180,Z4072,Z180,Z180⟩,Z1021,(R u101 Z1932 101),Z3384⟩,⟨⟨Z507,(R Z4159 u62 62),Z507,Z507⟩,Z1216,(R (R Z2196 u41 41) u59 59),Z3719⟩,⟨(R Z666 u69 69),Z1541,Z2418,Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,Z827,Z1798,(R u120 Z2908 120)⟩,⟨⟨Z300,Z4090,Z300,Z300⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z3495⟩,⟨Z539,Z1331,(R Z2270 u124 124),Z3792⟩,⟨Z718,Z1566,Z2465,Z3943⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4036 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,Z927,(R Z1839 u44 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z402,(R Z4112 u62 62),Z402,Z402⟩,(R u85 Z1108 85),Z2042,Z3545⟩,⟨Z559,(R Z1388 u89 89),Z2365,Z3868⟩,⟨Z772,Z1596,Z2594,Z3962⟩⟩,⟨⟨⟨Z157,(R Z4054 u42 42),Z157,Z157⟩,Z979,(R u37 Z1882 37),Z3318⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,(R u85 Z1166 85),Z2059,Z3639⟩,⟨Z610,(R u85 Z1487 85),Z2387,Z3905⟩,⟨Z789,(R Z1655 u128 128),(R u120 Z2680 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4001 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1761,(R Z2830 u56 56)⟩,⟨⟨Z185,Z4078,Z185,Z185⟩,Z1029,(R u101 Z1937 101),Z3417⟩,⟨Z515,Z1220,(R u123 Z2215 123),Z3743⟩,⟨Z671,Z1545,Z2427,Z3928⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z842 1) 21),Z1808,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,(R u85 Z1068 85),(R u101 Z1996 101),Z3506⟩,⟨Z544,(R (R Z1339 u89 89) u122 122),(R u101 Z2311 101),Z3823⟩,⟨Z723,Z1573,(R Z2485 u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,(R Z1844 u44 44),Z3220⟩,⟨⟨Z406,(R (R Z4116 u42 42) u50 50),Z406,Z406⟩,(R u85 Z1112 85),Z2046,Z3577⟩,⟨Z567,Z1425,Z2369,Z3885⟩,⟨Z776,Z1601,(R (R Z2618 u49 49) u59 59),Z3966⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,Z984,(R u101 Z1891 101),Z3323⟩,⟨⟨Z495,Z4136,Z495,Z495⟩,(R u85 Z1170 85),Z2161,Z3651⟩,⟨Z614,Z1514,Z2392,Z3909⟩,⟨Z793,Z1659,Z2689,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z818,Z1771,(R u120 Z2840 120)⟩,⟨⟨Z191,(R Z4082 u42 42),Z191,Z191⟩,Z1038,(R u101 Z1941 101),Z3434⟩,⟨Z519,(R u120 Z1224 120),Z2253,Z3760⟩,⟨Z699,Z1553,Z2435,(R Z3932 u50 50)⟩⟩,⟨⟨⟨Z87,(R Z4026 u50 50),Z87,Z87⟩,(R (R Z908 u26 26) u50 50),Z1814,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z344,Z4102,Z344,Z344⟩,Z1076,Z2009,Z3514⟩,⟨Z548,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2333,Z3854⟩,⟨Z748,Z1584,Z2580,Z3951⟩⟩,⟨⟨⟨Z139,(R Z4044 u26 26),Z139,Z139⟩,Z954,Z1865,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),(R (R Z4122 u42 42) u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),Z2050,Z3613⟩,⟨(R (R Z591 u28 28) u44 44),Z1432,Z2374,Z3897⟩,⟨Z781,(R Z1628 u28 28),(R u60 Z2655 60),(R Z3970 u42 42)⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,Z989,(R u101 Z1896 101),Z3333⟩,⟨⟨Z499,(R Z4142 u50 50),Z499,Z499⟩,Z1187,(R (R Z2168 u105 105) u122 122),Z3658⟩,⟨Z618,Z1530,Z2409,(R Z3916 u62 62)⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
