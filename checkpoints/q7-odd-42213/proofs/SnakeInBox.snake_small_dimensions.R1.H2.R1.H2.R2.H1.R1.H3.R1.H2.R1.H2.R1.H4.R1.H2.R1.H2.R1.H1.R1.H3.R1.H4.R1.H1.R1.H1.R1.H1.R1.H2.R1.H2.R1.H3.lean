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
private def s2751470 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 876646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 123709085573321) (lf 3490121)) (node (lf 95118293082253) (lf 106114751783057) (lf 139103322218653) (lf 138548129792016)) (node (lf 47832446984199) (lf 106115557138605) (lf 57731139051561) (lf 12886237248)) (node (lf 18144022470673) (lf 47834058006599) (lf 70927023841345) (lf 12885450816))) (node (node (lf 10000343173) (lf 101716168319113) (lf 121510599237829) (lf 3318163)) (node (lf 1204243) (lf 103916265447573) (lf 69825364451415) (lf 125354526933016)) (node (lf 119307817394325) (lf 35738356211743) (lf 16980484325) (lf 1335403)) (node (lf 53330676293649) (lf 119311039013061) (lf 3178773) (lf 704579))) (node (node (lf 1122313) (lf 1925295) (lf 123709622493337) (lf 3285391)) (node (lf 46732801155093) (lf 106115288703129) (lf 123710025113761) (lf 116558702215196)) (node (lf 837756402579759250) (lf 106115691421873) (lf 15638077617) (lf 11275124776)) (node (lf 106113677861009) (lf 1794255) (lf 3424553) (lf 125357748158536))) (node (node (lf 84122371432581) (lf 7449468967) (lf 68725987057749) (lf 86871082516496)) (node (lf 99516339626117) (lf 35738222026781) (lf 129757943210148) (lf 109961766567966)) (node (lf 121506840682645) (lf 55530505183301) (lf 15571026104) (lf 15772057652)) (node (lf 55528894308389) (lf 7449747535) (lf 3359031) (lf 835670)))) (node (node (node (node (lf 1597573) (lf 16912449643) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 14027448465) (lf 3260747)) (node (lf 1171471) (lf 11879686313) (lf 139103053652125) (lf 10200834072)) (node (lf 86871620378758) (lf 139101174472877) (lf 15638241481) (lf 13423108168)) (node (lf 53328528793625) (lf 56630687883271) (lf 3187075) (lf 12885606464))) (node (node (lf 11074183301) (lf 8560118009301034123428) (lf 120960776315076) (lf 3490145)) (node (lf 10403094675) (lf 103366442524820) (lf 123710025097375) (lf 138548666662936)) (node (lf 7969822190145161576596) (lf 69823216705591) (lf 139104127590605) (lf 1032227)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 3424537) (lf 15301640259))) (node (node (lf 40133852209157) (lf 3288703013) (lf 15101272265) (lf 3187075)) (node (lf 86321931657363) (lf 12416622745) (lf 1013431976714764496) (lf 10469818396)) (node (lf 981886983952621714) (lf 869299194305118384) (lf 130857723101360) (lf 11275321384)) (node (lf 7084274890716363292816) (lf 1053962173398220994) (lf 3162411) (lf 138551887888456))) (node (node (lf 110511187370117) (lf 12819226791) (lf 68725987057693) (lf 98965710602256)) (node (lf 6641530511650192507012) (lf 68723839311925) (lf 61029942616135) (lf 125354929586206)) (node (lf 8117414157133615890572) (lf 97926681115943859833552900) (lf 16980476124) (lf 548918)) (node (lf 99517413531813) (lf 14966989007) (lf 3506487) (lf 1032278)))) (node (node (node (node (lf 1335443) (lf 16912466044) (lf 1335443) (lf 1335443)) (lf 95668720124038) (lf 14027432081) (lf 3391829)) (node (lf 113810124955783) (lf 106114751733905) (lf 1826911) (lf 10200989720)) (node (lf 10330320810210796666888) (lf 139100905971869) (lf 1908905) (lf 1335382)) (node (lf 35736342732825) (lf 1646665) (lf 3293443) (lf 12885778496))) (node (node (lf 1105927) (lf 8560118009301034107016) (lf 990910679573102740) (lf 3359079)) (node (lf 15944596496403) (lf 34638307581975) (lf 12987084341976450695248) (lf 10940022812)) (node (lf 1269787) (lf 106115691307167) (lf 69826438291535) (lf 105564391079976)) (node (lf 106113677910161) (lf 8560262142083443769480) (lf 3391773) (lf 1925187))) (node (node (lf 40134926016521) (lf 12685025453) (lf 1008925627771322520) (lf 3359103)) (node (lf 117108525670547) (lf 12416524441) (lf 1013430876934635680) (lf 10470015004)) (node (lf 85837127663781805736280084) (lf 869298094524989600) (lf 1024085) (lf 13087703092)) (node (lf 303139) (lf 14027432133) (lf 3178801) (lf 125358553464916))) (node (node (lf 110512261177481) (lf 8781505959783715618958) (lf 123709890977949) (lf 13087408144)) (node (lf 47830433718291) (lf 33538661785629) (lf 1612349146718330950) (lf 10604232734)) (node (lf 86441664369572614550765582) (lf 117111478853765) (lf 70927023726687) (lf 704566)) (node (lf 125905424130181) (lf 16040714439) (lf 3440961) (lf 15772418144)))) (node (node (node (lf 1409359877) (lf 10920940888539839889416) (lf 15101206673) (lf 3473751)) (node (lf 7674638247921714299016) (lf 7084346957107568115856) (lf 69825498701911) (lf 109961363914776)) (node (lf 1261025489527668744) (lf 1564735) (lf 909419) (lf 15302156388)) (node (lf 53330676293661) (lf 12101532526851584983048) (lf 3482023) (lf 13422362691))) (node (node (lf 11208302727) (lf 1532077) (lf 1540282755446259734) (lf 3506535)) (node (lf 29139004497941) (lf 170427993604118) (lf 12987084341976450596896) (lf 105563585773596)) (node (lf 120407194837147) (lf 11806492703664705601584) (lf 16040714415) (lf 116559507521576)) (node (lf 106113677893785) (lf 1679555) (lf 3522847) (lf 1597566))) (node (node (lf 110510650499207) (lf 15906349229) (lf 122060556427418) (lf 3506559)) (node (lf 117108525703317) (lf 12685107355) (lf 130307766132901) (lf 98966650126366)) (node (lf 103914386186389) (lf 1614019) (lf 696373) (lf 123157382692916)) (node (lf 1351717) (lf 15906480325) (lf 3424565) (lf 138552693194836))) (node (node (lf 7379454313395251101828) (lf 35737416572945) (lf 123709890928845) (lf 123154966773776)) (node (lf 47830433718279) (lf 139101174472891) (lf 1908841) (lf 12080930868)) (node (lf 8191210140627843104918) (lf 8412634141899923931268) (lf 1720445434923302974) (lf 876598)) (node (lf 8412526037914533249156) (lf 1712209) (lf 3178821) (lf 15301697636))))) (node (node (node (node (node (lf 1106053) (lf 1925222) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 14027448521) (lf 3539273)) (node (lf 112710479126669) (lf 12953460911) (lf 139103053717709) (lf 9664708624)) (node (lf 87421443301523) (lf 106115557138589) (lf 1908965) (lf 1335363)) (node (lf 35736342749213) (lf 56630687899719) (lf 70927023611969) (lf 13087801408))) (node (node (lf 11074084997) (lf 128105521160357) (lf 121510599237781) (lf 3375457)) (node (lf 1543675923) (lf 101716973625493) (lf 69825364418639) (lf 10201382936)) (node (lf 119307280490633) (lf 69823350956087) (lf 15906676941) (lf 1925283)) (node (lf 88521357631641) (lf 119310502109321) (lf 3277077) (lf 1597526))) (node (node (lf 22541666164743) (lf 1532067) (lf 14564368585) (lf 3342703)) (node (lf 46732801187861) (lf 12953526453) (lf 123709890961617) (lf 10469687324)) (node (lf 981871590655615122) (lf 106115691389105) (lf 130857723298000) (lf 11275165736)) (node (lf 123705863905425) (lf 1925327) (lf 3457321) (lf 13422608456))) (node (node (lf 92918464454789) (lf 11879702695) (lf 53332555767837) (lf 9663963152)) (node (lf 117108525670533) (lf 68723839311931) (lf 127558718357668) (lf 116558836432926)) (node (lf 121508719763613) (lf 46734143692805) (lf 2072701) (lf 138550545711156)) (node (lf 55528088969221) (lf 6375989319) (lf 3408183) (lf 876630)))) (node (node (node (node (lf 1204359) (lf 16913358972) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 123709085556937) (lf 3293515)) (node (lf 113809185431687) (lf 106114751766673) (lf 8265136760400524181660) (lf 10939990040)) (node (lf 86871553228934) (lf 139101174472861) (lf 15638241449) (lf 14227767331)) (node (lf 53328528793617) (lf 113812943986823) (lf 3227907) (lf 123158187999296))) (node (node (lf 13221666949) (lf 8560081976655523119240) (lf 120960776315028) (lf 3514795)) (node (lf 10403111059) (lf 101167217803412) (lf 122610177917086) (lf 10201579544)) (node (lf 7969822186296669536392) (lf 69823216672815) (lf 139104127590573) (lf 1335422)) (node (lf 88521357598865) (lf 7969930299079227113608) (lf 3473689) (lf 15302418532))) (node (node (lf 40134925950981) (lf 7315267629) (lf 123709622395033) (lf 3219847)) (node (lf 99516071190675) (lf 106115288604825) (lf 1013431976714764448) (lf 10469859356)) (node (lf 1286173) (lf 869299194305118368) (lf 130857454665904) (lf 12080037940)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 3244331) (lf 13422805064))) (node (node (lf 110512261111941) (lf 16040452263) (lf 105181121517887267174711324) (lf 9664118800)) (node (lf 7822122132367603810436) (lf 35738221912093) (lf 61029942616103) (lf 10604036126)) (node (lf 1302559) (lf 117111747322053) (lf 16980476092) (lf 1597494)) (node (lf 125905692598437) (lf 16040730831) (lf 3522871) (lf 125359358771296)))) (node (node (node (lf 1597587) (lf 1384489) (lf 15101206729) (lf 3359063)) (node (lf 927837191354310790) (lf 12953460905) (lf 53332690034775) (lf 105563317338136)) (node (lf 1261025489527685140) (lf 139100905906333) (lf 15638012073) (lf 15033172003)) (node (lf 53328528777241) (lf 57729796874249) (lf 3326211) (lf 15772155968))) (node (node (lf 1006706695) (lf 10994736881380318609442) (lf 188022797295686) (lf 3408231)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 12986944728738600452128) (lf 92369446043676)) (node (lf 50029859676187) (lf 1581121) (lf 69826438291503) (lf 11274838056)) (node (lf 123705863954577) (lf 8560262142083443753096) (lf 3440925) (lf 16912449603))) (node (node (lf 40134926082057) (lf 15906250925) (lf 14967087323) (lf 3383707)) (node (lf 117110136283283) (lf 864792845361676440) (lf 1876069) (lf 10603487262)) (node (lf 85837127663781805736230924) (lf 1597507) (lf 1024053) (lf 109963242962996)) (node (lf 319523) (lf 14832771277) (lf 3309873) (lf 14227914836))) (node (node (lf 110512261243017) (lf 1450033) (lf 139103053766869) (lf 109960827043856)) (node (lf 30238650343447) (lf 68723570810909) (lf 1612349146718330918) (lf 11274616867)) (node (lf 88521357615255) (lf 125908377247941) (lf 70927023726655) (lf 15033172022)) (node (lf 125906229436549) (lf 16040845519) (lf 3506497) (lf 138553498501216)))) (node (node (node (lf 2483200005) (lf 10920940892388331929608) (lf 8265082710607389065360) (lf 3490135)) (node (lf 7674638256168252850316) (lf 1482805) (lf 53332690001951) (lf 116558433779736)) (node (lf 101715094462613) (lf 35738356244535) (lf 1941739) (lf 835619)) (node (lf 35736342700049) (lf 12101532530700077023240) (lf 3514795) (lf 13423370312))) (node (node (lf 13355786375) (lf 1925293) (lf 1540282755446259734) (lf 3539303)) (node (lf 46731190542357) (lf 1396149973036613654) (lf 12987084341976316379168) (lf 10469531676)) (node (lf 102814874558611) (lf 11806492703664705601568) (lf 131407344681134) (lf 11274993704)) (node (lf 123705863938201) (lf 1794253) (lf 3178789) (lf 116561655005256))) (node (node (lf 92919001325703) (lf 1433647) (lf 1810525) (lf 3539327)) (node (lf 99516071190661) (lf 12819325083) (lf 128108474179749) (lf 10603642910)) (node (lf 121506572230805) (lf 1630403) (lf 1908953) (lf 125356405981236)) (node (lf 29140078370853) (lf 13758931085) (lf 3473717) (lf 14228111444))) (node (node (lf 15944059559941) (lf 11215908654132681342992) (lf 139103322218709) (lf 125353990062096)) (node (lf 47832447000599) (lf 103916399665309) (lf 57731273498697) (lf 442403)) (node (lf 8191210140627843072142) (lf 8412670170696942895236) (lf 14093889002892771967038) (lf 1925174)) (node (lf 8412526040113556504708) (lf 53331750412361) (lf 3375433) (lf 15772450916))))) (node (node (node (node (node (lf 1204357) (lf 16912449638) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 15101206735) (lf 3195211)) (node (lf 918828892453732493) (lf 11879702673) (lf 121510330736797) (lf 85772107743256)) (node (lf 87421443301511) (lf 139101174472885) (lf 15638241481) (lf 1597603)) (node (lf 53328528793629) (lf 47833655336967) (lf 70926889394241) (lf 109964048269376))) (node (node (lf 13221568645) (lf 128104447385737) (lf 119311307415701) (lf 3408225)) (node (lf 1812111379) (lf 103915996881045) (lf 69825364418591) (lf 10201423896)) (node (lf 6789122479188201341064) (lf 69823350956079) (lf 16980484301) (lf 16912449571)) (node (lf 88521357631633) (lf 128106595131529) (lf 3375385) (lf 15033172035))) (node (node (lf 40133852209159) (lf 1925307) (lf 119311307448473) (lf 3482023)) (node (lf 83417800140907063963435012) (lf 101716973658265) (lf 123709890961569) (lf 123155772080156)) (node (lf 981886983952629915) (lf 106115557171361) (lf 130857723297968) (lf 15771959336)) (node (lf 123708011454617) (lf 1794243) (lf 3506473) (lf 13422649416))) (node (node (lf 110510650499205) (lf 12819243183) (lf 68725987057741) (lf 10939924496)) (node (lf 117110136348821) (lf 35738221977645) (lf 129757741613220) (lf 10603905054)) (node (lf 121508719730829) (lf 55530236715013) (lf 14020102025498287898684) (lf 12080627764)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 3424567) (lf 1925206)))) (node (node (node (node (lf 1335431) (lf 1032299) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 14027432137) (lf 3342667)) (node (lf 96217938927759) (lf 12953460909) (lf 9298167940976811278492) (lf 92369177608216)) (node (lf 1253401) (lf 103915996946589) (lf 128108474212521) (lf 14228414548)) (node (lf 53330676293663) (lf 109964519030918) (lf 3252619) (lf 125357211287616))) (node (node (lf 13221798021) (lf 8560118005452542083208) (lf 118761551593620) (lf 3539297)) (node (lf 84672462880915) (lf 103366241058964) (lf 1843297) (lf 86871887822876)) (node (lf 7969822190145161576584) (lf 69823216672799) (lf 9298226494919463764140) (lf 98967321215016)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 3490073) (lf 835651))) (node (node (lf 22541666230281) (lf 7315365933) (lf 15101272217) (lf 3391869)) (node (lf 117108257235091) (lf 12953526441) (lf 1013431976714698912) (lf 15771861020)) (node (lf 51129505521685) (lf 869299194305052832) (lf 129757943038128) (lf 105565196386356)) (node (lf 8265006124671624773776) (lf 6241787981) (lf 3309867) (lf 14227783764))) (node (node (lf 92919001391241) (lf 16040583343) (lf 123709890978005) (lf 105562780467216)) (node (lf 1237015) (lf 68723839311917) (lf 57731273252903) (lf 10604077086)) (node (lf 86440483642843358226989070) (lf 125907840344261) (lf 16980345020) (lf 13422362678)) (node (lf 99517145063557) (lf 14027448463) (lf 3375425) (lf 15033221216)))) (node (node (node (lf 873787397950718084) (lf 26940786647049) (lf 123709085524113) (lf 3408215)) (node (lf 1187857) (lf 11879653521) (lf 69825498701915) (lf 10201096216)) (node (lf 1261021641035644936) (lf 7084401006900703232156) (lf 15638012073) (lf 15033720928)) (node (lf 35736342732817) (lf 12101532530700077023300) (lf 3350935) (lf 138551351017536))) (node (node (lf 2617319431) (lf 1433773) (lf 188022797295638) (lf 3424615)) (node (lf 46730922074131) (lf 170428463505446) (lf 12987084341976450695200) (lf 98966515908636)) (node (lf 87421711769747) (lf 70922862583857) (lf 13503516619794991923246) (lf 13087604776)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 3522845) (lf 16913031292))) (node (node (lf 84122371432583) (lf 12684992677) (lf 14832853147) (lf 3441023)) (node (lf 86321931657349) (lf 4228341787) (lf 13134568226422339960868) (lf 10940039198)) (node (lf 88521223397525) (lf 565315) (lf 827477) (lf 116560312827956)) (node (lf 1351843) (lf 15906513101) (lf 3375413) (lf 14227955796))) (node (node (lf 6198790635083801870468) (lf 35737416622121) (lf 121510733455517) (lf 116557896908816)) (node (lf 47830836387863) (lf 106115557187765) (lf 1612345848116068390) (lf 11275624488)) (node (lf 122606218076311) (lf 125908377182341) (lf 1720445434923434078) (lf 15301640246)) (node (lf 6641602578041397330052) (lf 14966972559) (lf 3522881) (lf 15033417824)))) (node (node (node (lf 4630814725) (lf 10920940892388331913224) (lf 1744981) (lf 3539287)) (node (lf 7674638256168252850312) (lf 1387141674136010772) (lf 69825498701903) (lf 10201251864)) (node (lf 101715631349911) (lf 69823350956091) (lf 1958123) (lf 1335398)) (node (lf 53328528744465) (lf 12101532530700077006856) (lf 3547567) (lf 14227767363))) (node (node (lf 13355901063) (lf 1433763) (lf 123709622493385) (lf 3309933)) (node (lf 29138736029701) (lf 1396149973036613654) (lf 123710025212113) (lf 13087506460)) (node (lf 102815008776339) (lf 11806492703664705503264) (lf 15906709713) (lf 123156577386536)) (node (lf 106113677893777) (lf 1925325) (lf 3309863) (lf 13422477384))) (node (node (lf 110511187370119) (lf 4228259887) (lf 68725987057755) (lf 83572547584016)) (node (lf 117108257235077) (lf 1548349) (lf 130307497435301) (lf 105563719991326)) (node (lf 121508719730843) (lf 1613893) (lf 1908921) (lf 12080431156)) (node (lf 24741763391493) (lf 15906611405) (lf 3506485) (lf 15033172054))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 123709890928797) (lf 9664512016)) (node (lf 47832446984211) (lf 139100906021045) (lf 57731273498665) (lf 1335350)) (node (lf 1318945) (lf 8412670172895966150788) (lf 1720444884026638398) (lf 16912449590)) (node (lf 1368103) (lf 53331750395977) (lf 3424585) (lf 138553766936676))))) (node (node (node (node (node (lf 1335429) (lf 1032294) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 123709085573265) (lf 3244363)) (node (lf 918828892453707908) (lf 106114751766697) (lf 139103053717661) (lf 86871619387416)) (node (lf 86871620378770) (lf 106115557073053) (lf 15638241449) (lf 13422362659)) (node (lf 35736342749209) (lf 56630687948871) (lf 3162371) (lf 116561118134336))) (node (node (lf 13221601413) (lf 101716705222793) (lf 121510330671253) (lf 3440993)) (node (lf 10134659219) (lf 103366442524836) (lf 123710025195679) (lf 15771828248)) (node (lf 7969714099905612644488) (lf 69823350956063) (lf 16980484269) (lf 16912769148)) (node (lf 106113677910173) (lf 119311039013001) (lf 3408153) (lf 15033983072))) (node (node (lf 22541666164741) (lf 1053944579064430754) (lf 14564368537) (lf 3449251)) (node (lf 83418980840616371454885892) (lf 12416622761) (lf 123709890896033) (lf 125354795368476)) (node (lf 981886983818403986) (lf 7121298999747529801888) (lf 1071986469257216176) (lf 138549740404776)) (node (lf 123708011454609) (lf 1925339) (lf 3522857) (lf 15772221512))) (node (node (lf 92919001325701) (lf 16040468655) (lf 53332555702301) (lf 92368640737296)) (node (lf 117110136283269) (lf 35738221977629) (lf 1062977070777794724) (lf 123155906297886)) (node (lf 8117414157133615939732) (lf 97926681079912863791333380) (lf 139104127525053) (lf 12885426230)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 3473719) (lf 16912449622)))) (node (node (node (node (lf 1597575) (lf 1925246) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 15101206733) (lf 3375445)) (node (lf 113810124972175) (lf 11879686289) (lf 9298154428528259072156) (lf 98966247473176)) (node (lf 13745439023113) (lf 139100905971885) (lf 1908937) (lf 704547)) (node (lf 18143888220177) (lf 113263053914246) (lf 3260675) (lf 12885737536))) (node (node (lf 7231862348606289805445) (lf 8560118009301034123400) (lf 120960574849172) (lf 3539301)) (node (lf 1220629) (lf 846777897163456660) (lf 70925010329681) (lf 10469269532)) (node (lf 7969822190145161560200) (lf 106115691405471) (lf 1957999) (lf 11274731560)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 3522841) (lf 1597542))) (node (node (lf 40133852274697) (lf 11879686309) (lf 14564270233) (lf 3416479)) (node (lf 99516339626131) (lf 12953526425) (lf 1013431976446263456) (lf 138548935098396)) (node (lf 51131384569877) (lf 869299194036617376) (lf 1024101) (lf 12080144436)) (node (lf 8265006124671490523280) (lf 5436448781) (lf 3326251) (lf 123159530176596))) (node (node (lf 110511187435657) (lf 16040452239) (lf 139103322218715) (lf 9664225296)) (node (lf 30238247673875) (lf 68723839311901) (lf 61029808136231) (lf 138549069316126)) (node (lf 86441664369572614550798358) (lf 125908377215173) (lf 139104060407996) (lf 14227767350)) (node (lf 125906229469349) (lf 14966972615) (lf 3408193) (lf 15033262176)))) (node (node (node (lf 1089541) (lf 10920940892388331929636) (lf 14027399313) (lf 3424599)) (node (lf 97317584773257) (lf 12953460881) (lf 53332690001999) (lf 13087473688)) (node (lf 1261025489527685128) (lf 9298023808194401632412) (lf 893035) (lf 15301640227)) (node (lf 53328528777233) (lf 12101424440460528091144) (lf 3449251) (lf 12885934144))) (node (node (lf 10134560903) (lf 1417379) (lf 188022327394326) (lf 3457383)) (node (lf 15944596496389) (lf 170428463505430) (lf 106390194929471084095471648) (lf 10469425180)) (node (lf 102815008792731) (lf 11806208975238779502624) (lf 13503584176538449985582) (lf 109962437656616)) (node (lf 88521223381137) (lf 1695949) (lf 3490079) (lf 1032259))) (node (node (lf 92918464454791) (lf 15906218149) (lf 14967070875) (lf 3473791)) (node (lf 99516339658901) (lf 12819341499) (lf 130307766132933) (lf 92369580261406)) (node (lf 121506840682651) (lf 581699) (lf 827445) (lf 12080300084)) (node (lf 1368227) (lf 14832738501) (lf 3391797) (lf 15772319828))) (node (node (lf 7379382255801213173892) (lf 35737416605737) (lf 139103053766813) (lf 9664380944)) (node (lf 30238247673863) (lf 106115557187741) (lf 1612349146650951718) (lf 12080021539)) (node (lf 8191075032088930599054) (lf 7822338331541218279556) (lf 1720445434923434046) (lf 835638)) (node (lf 8412490009117514285188) (lf 8781650092566125265038) (lf 3547567) (lf 15301656676)))) (node (node (node (lf 9463472261) (lf 101716705222821) (lf 1531274456545656852) (lf 3277149)) (node (lf 7674638256168252833928) (lf 103916265447589) (lf 69825498701855) (lf 123155503644696)) (node (lf 101715631349909) (lf 35738356211759) (lf 13429788191944845393964) (lf 1925155)) (node (lf 53330676293657) (lf 114912455614601) (lf 3383707) (lf 14228676692))) (node (node (lf 13356032135) (lf 1532079) (lf 15101272277) (lf 3211631)) (node (lf 46730922074117) (lf 106115288703145) (lf 123710025212065) (lf 109961632350236)) (node (lf 120407194820755) (lf 11806492703664571285536) (lf 15906709681) (lf 125355600674856)) (node (lf 123708011454621) (lf 1695939) (lf 3375401) (lf 123158724870216))) (node (node (lf 110512261111943) (lf 7449485359) (lf 53332555816989) (lf 85771570872336)) (node (lf 117110136316053) (lf 35738222026805) (lf 129757943210180) (lf 10603749406)) (node (lf 103914654638229) (lf 46734412161093) (lf 1777849) (lf 12080472116)) (node (lf 29139809902597) (lf 5436465223) (lf 3522869) (lf 15301640278))) (node (node (lf 42333143965709) (lf 11879702697) (lf 139103322218701) (lf 15771762704)) (node (lf 47832447049751) (lf 139100906021021) (lf 57731273269289) (lf 12885426211)) (node (lf 18144022470681) (lf 1630279) (lf 70927023841377) (lf 1032246)) (node (lf 30239724216359) (lf 53331750363153) (lf 3457353) (lf 15301853284))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca409c3210675 0x191c31348158706 0x206625a88178b52 0x206e07081ed055d) (w 0x10e240ec32d0af1 0x45c2d2859f0c26 0x10e2410c49b103f 0xb0415448238936)) (q (w 0x194c30948258606 0x10e4414c5fb104f 0x20ae1c184ff0732 0x18642cc863709e9) (w 0x13fc10284390b33 0x194c2f0482d8706 0xadc418c5a5105f 0x30441ac1131067))) (q (q (w 0x127c2bf881c906f 0x1936327864c903b 0x20e602180470001 0x8cc19581ff0569) (w 0x16342dd85cb03ca 0x42c3858b0b12 0x7fe07d811283cb 0x10ac290802b06f1)) (q (w 0x502195c5690852 0x16920a0c1550152 0x20f621a883b904e 0x15e241fc04f022e) (w 0x165e30b85970caa 0x210625484a70791 0x1942421c0ff056d 0x3fc21b48458ca6)))) (q (q (q (w 0x21262cb8434908f 0x10b2425c0ff094a 0x208a426c0e706e2 0xb44398482381ea) (w 0x1d8c290875a909f 0x1f6429087d090a3 0x21560d7812c90a7 0xcc61978331048d)) (q (w 0x1d5242bc1ad0259 0x1e1a42cc7530886 0x1eea42dc7850886 0x1a6a42ec447089e) (w 0x217e42e86990886 0x2186227844d0f7d 0x218434c84490d3d 0x16c632785b090c3))) (q (q (w 0x183a431c0df0855 0x183e20f86130ca6 0x54c2ec86470b65 0x213a2d9c2f1053a) (w 0x143c3e545d9859e 0x17642b0484f8ac2 0x219e290856890cb 0x21a60e281ad0dcd)) (q (w 0x15b2435c4130991 0x194c311486d860a 0x1582438c65110df 0x191430c4873858e) (w 0x14542b048758c6e 0x1846327861090ef 0x21e634c85090d41 0xdbc43dc52109bd))))) (q (q (q (q (w 0x21be437861290fb 0x21bc21944b38966 0x18a6315862890ff 0xb3434948818be6) (w 0x10a22ecc5d90d1a 0xb44396488386d6 0xc8c2bc48858592 0x22261638876910f)) (q (w 0xec2445c6530bd9 0x20bc2f6488d8826 0x22462878560911f 0x224e35a80df0d81) (w 0x1d4a44ac287048d 0xdac2184897889e 0x226e14983509133 0x1cb244ec41309a1))) (q (q (w 0x15ba44fc73901be 0x37c3b148a18a42 0x37c3ed48a38fb2 0x7bc11848a58eca) (w 0x1734310860a914f 0xd22454c233076a 0xb742b648ab8526 0x173a457c45b115b)) (q (w 0x8b22e7c2330b2a 0xc442b648b1807e 0x35c06c87549167 0x121c21548939126) (w 0xebc1e883b0916b 0x22e632785d6916f 0x122624485250add 0x22ca45dc44f0f79)))) (q (q (q (w 0xc4415448bd890e 0x1942460c0e5117f 0xa4c11846519116 0x7540eb822c9117) (w 0x231612982469187 0x150a463c6530c61 0x173411948c98a42 0x232e23d856c8b9b)) (q (w 0x22ca466c4550995 0xfc429d48cf8902 0x234e1ec854291a3 0xfbc22983d70791) (w 0x10d2229c4cf09a2 0x188c309c59f0c26 0x144c149822e91ab 0x2366447833a91af))) (q (q (w 0x226246dc5570f81 0x1bc0964899890a 0xace44782b291bb 0x1d5246fc54f0d41) (w 0x1d2a470c69b0592 0x1aa2471c6910592 0xc8c15a48e58aa6 0xc8c46c82b491cf)) (q (w 0x170432385f091d3 0x10ec2ce861c91d7 0xdbc27148ed8bd6 0xdac20683b291df) (w 0x23ce0cc88e891e3 0x10ca47ac5570d41 0x23de2f4859b0c36 0x23e61918499056a)))))) (q (q (q (q (q (w 0x195430bc6470c2d 0x17f632385fc91f7 0x12e447ec39b0c4e 0x195432385e491ff) (w 0x24062bc82b50bcb 0x91a481c0510cb9 0x191c2e04905861e 0x241617e89048b83)) (q (w 0x1aa2483c4990865 0x14a427049098aa2 0xbfc18982468a53 0x164e2ca85928627) (w 0x186a2cac35d09bd 0x24362f4890b8c56 0x2402487c0cf0551 0x156434d49118646))) (q (q (w 0x24561fc854a9227 0xad248bc5510d35 0x166e30d859b0bd2 0x12d430dc8810675) (w 0x21fe43f84b49233 0x150a291c52309bd 0x12d248dc54b04a6 0x246c296491d90de)) (q (w 0x243415c491b8a86 0x248607d8439123f 0x1802410c0f51041 0x16742d746018c56) (w 0xd3c18383308b5f 0x1ad2491c1a706a2 0x162c00049258176 0x98c1a449278b1a)))) (q (q (q (w 0x106c2a1492984d2 0x24b640c81189257 0x15142a583d50a59 0x24be280839887ab) (w 0x24ba498c04d022d 0x2bc20f492f80a6 0x171e2ce85c69267 0xad42f5c59d0bd5)) (q (w 0x16762ce85de926b 0xe622e5c5cb0465 0x181c1da45df80a6 0x24de17a82468c0f) (w 0xc3618682fb048d 0x1ff249cc3ff0d05 0x15543ff493b8aaa 0x24fe09c8458927b))) (q (q (w 0x169a4a0c52109c1 0x1e322ebc5d70c9e 0x2ec35f464f8aaa 0x251612a82a89287) (w 0x20de079832d106d 0x16ac2ffc6450bfd 0x24960608924928f 0x188c2cf85e111cd)) (q (w 0x199a4a4c19f0972 0x20e24a5c053009e 0xaea2c5c58d0b16 0x64c35c458d81e6) (w 0x20c408b4839833e 0x253e30885a6929b 0x161e2c485870001 0x16322c4c5590ec5))))) (q (q (q (q (w 0x247c21b4951865a 0x170a4aac0fb12a7 0x255e2d585c38c8a 0x25660ff883b086d) (w 0x118c25a495b81f6 0x257e0c984b492bb 0x45a4b0c2ef0675 0x6c41a3496381ee)) (q (w 0x20860c48820868f 0x17c42d4c6470b51 0x259e19082ba92cb 0x25a624c891d120d) (w 0x4624b5c0f50db5 0x188c25a496d8092 0x25c61ba84e292df 0x25ce19f8965022d))) (q (q (w 0x1f424bac053022d 0x11a44b749778a9e 0x2f408c496f8326 0x784280821892f3) (w 0x167c2f082b892f7 0x10e443784b88b3f 0x25f64a3811690df 0x1d224bfc5570ff9)) (q (w 0x17ea4c0c73b0932 0x118c36749838ca6 0x194e32985be930b 0xcb442545e18bc2) (w 0x26261688560930f 0x1f6a4c5c5510edd 0x243421b498d8ab2 0xc0449b490d857a)))) (q (q (q (w 0xace159833c926f 0x263e27183d909c1 0x264605d819112b5 0x264e25283270af1) (w 0x86a4cac0ff1219 0x129421c499780a6 0xa0449b49998706 0x1ada4cdc34f0696)) (q (w 0x1364153499d8176 0x15aa26cc5610ad6 0x191c32a425384a6 0x10d447d857c8c8f) (w 0x14c026867291f7 0xc144058936933f 0xbdc18382469343 0x268e1468350860f))) (q (q (w 0x8e611c81f7054d 0x269629885331151 0x22424d3c4130765 0x20a41cc49a98892) (w 0x4bc01182aa9357 0x179c15e49ad81b6 0x268e18089a2857b 0xaf619680ff0579)) (q (w 0x26be23f840b09a1 0x18d24d8c50f0f8d 0x140c3ba46358c8e 0x1d8442086d88c8f) (w 0xa3419848418ea2 0x18da4d9c34b06a2 0x101426746378c8a 0x194e32986308c8b))))))) (q (q (q (q (q (q (w 0x4a24dac50f0f75 0xd3a4dbc12d0042 0x24dc19889b984c6 0xa2c19849bb8602) (w 0x9c24dec34b06a2 0x26ec1988281011a 0x26ee4de8301126e 0x15aa4dfc37f09e9)) (q (w 0x37c21649c18a42 0x164e2c980009387 0xa0c1a7826d0a91 0x271e1c1890c938b) (w 0xaaa4e4c23f062d 0x14842724945928a 0x14001810a89cb 0x1964485843a8217))) (q (q (w 0x17d62fb85f49397 0x7da4e6c38309e9 0x273e155842d06de 0x41e084800b020d) (w 0x4260da8331069d 0x18c631889830731 0x10aa4c1c5550d41 0xbe412349d188f6)) (q (w 0x20a41cd49d38612 0x275e012842c93ab 0x16e24ecc0dd025e 0xbbc36445b98bee) (w 0xbbc35f49db900a 0x11ec43149dd8f92 0xc1415449df8882 0x278e252857893c3)))) (q (q (q (w 0xe3a29dc51d0a75 0xd641be438f86b6 0xdde1ac837686fb 0xdea1bcc35906f1) (w 0x75c108437b86b2 0xe361ad838c8423 0x7da296c51b0a59 0x7540fa41f783aa)) (q (w 0x7e60ea81f883eb 0x23420fdc1d503f5 0x35c41248d18a3a 0x145e28b851e904b) (w 0xda2106c1d30419 0xd541b3436986aa 0x147e28c853686cf 0x79a29ac5190a69))) (q (q (w 0x13ec4e641e783a2 0x266607a89988a6f 0x94a4f2c0ff12cd 0xd642294253861e) (w 0x8e6121823888a7 0xcaa4dec1b11379 0x160c4a4432b878a 0x279e2c088e89293)) (q (w 0x26ea4d2c5191349 0x7440f249bb8362 0x16462c8800083cb 0x8ca000c58f0001) (w 0x18141da42338b92 0x172630483b48b1f 0xed2302c60b0769 0x18ac2d643b58c1a))))) (q (q (q (q (w 0x16de31585b68b5b 0x8ca2dac5f70b69 0x192c2c742338c92 0x632080008b1f) (w 0x16422e4c6410b91 0x188430245918c42 0xefe1df80148bef 0x521acc3590029)) (q (w 0xd6c00a435386a6 0xee61dc801486b7 0x521e2c3c50029 0x1eac00a46058e6a) (w 0x182e3cd80148c13 0x52306c79f0029 0x1ed400a46218f06 0x19063dc80148c57))) (q (q (w 0x52324c7a30029 0x1ebc00a464b8ed6 0x1a5e34b80148e6b 0x523b5c7a70029) (w 0x19c400a47518ea2 0x5635e80148ce3 0xf22009c0130791 0x241e446bd8e0a)) (q (w 0x3e00783c88013 0xd4a1e4c7230d79 0x1bd430243538e06 0x182638c86088c0b) (w 0x1832305c7090c15 0x1c04310460d8e1a 0x18ae393862a8c43 0x1922320c72b0c81)))) (q (q (q (w 0x1bf432546498e22 0x1af638e87348c97 0x1daa34bc68b0d2d 0x1be43a847058e2a) (w 0x199633286708e47 0x264a00ac6b10029 0xeec19546718b02 0x14141b783b28657)) (q (w 0x8c0fb47358826 0x210a3a8c2ab128a 0x17ac15b476b8642 0xaaa3cdc65b0f07) (w 0xcb4421479f83de 0x104c28983b08f47 0x1d4c1c1875c8f4f 0xc9c190877e8f57))) (q (q (w 0x1ed60f682aa8f5f 0x1ee617482ef0d69 0xa9a4f4c4870add 0x8e611c89eb8052) (w 0xd2c1298265048e 0x107a129c9e106a2 0x27b608c894f929e 0xaa2129c30504a5)) (q (w 0xa0412342398472 0x3bc49342818516 0x27be19686e28517 0x4624f8c4950af1) (w 0x81427949f3816e 0x45c158821a93eb 0x74c0e882168563 0x171c2d782b093ef)))))) (q (q (q (q (q (w 0x11c02185928563 0x27ee43884b493f3 0x164c4fec0ef056d 0x87410d81e30406) (w 0x12d2101c9fd13f2 0x42d149f9892a 0x168e22f89f88003 0x1ae21edc3db010d)) (q (w 0x15b24fcc66d034a 0x2c408949ff890e 0x162c2e54a0181de 0xcf418d831f0562) (w 0x27dc2fa833f05d6 0xac62d78a010b8e 0xd4a18fc20509e9 0x80a2c5c0d301ce))) (q (q (w 0x10aa101c5eb0b8e 0x120c4414a0181ca 0x281605885909407 0x2400780130c41) (w 0x240078640940f 0x3dc1454a09901e 0x6f40d386608517 0x283607982b69417)) (q (w 0x15e2507c5b902dd 0x97c2bb4a11908a 0x8cc2e84a1384ba 0x9ac482423384f6) (w 0x8622e8c1d70a3a 0x31a50ac1d303a2 0xf9427840018002 0x28c2c940c787c6)))) (q (q (q (w 0x8540f18119022e 0xc1418186ce842b 0x285e1fd860687c7 0x11aa50cc305054d) (w 0x249c30f80b50162 0xcc250dc6070b92 0x14642ba4a1d8a4e 0xeb620b83ac943f)) (q (w 0x127425c83e10ae9 0x288e01683589443 0x7da512c3ff0739 0x10c4b14a278a4e) (w 0x6e00d821892c7 0x86a514c0e70c55 0x1c9c4d04a2b8b86 0x75451149a1860a))) (q (q (w 0x281e3c98a069447 0x1232516c0f30571 0x26a517c42d07ae 0x14d2518c08f0812) (w 0x28742a645358c86 0x9dc2e64643869a 0x3c3244a1d84ea 0x28ce3f280130012)) (q (w 0x17b2049c0930131 0x23ac10d4a119422 0x25144e74a35867a 0xcea4e7c84d01a6) (w 0x23f425d4a378bea 0x2846508833a91fb 0x28e62d485f10675 0x46251dc845110d))))) (q (q (q (q (w 0x21142bd496592ca 0xcf4328857a947b 0x27d431a857a8ca3 0x290641782b6947f) (w 0xe72521c6530435 0xe62522c5ab0bfe 0x116c2b64a4786ca 0x292e41981169493)) (q (w 0xaea526c2050431 0x24d431d494d929a 0xa5c0d8834c949f 0x105c0d88642869b) (w 0x14bc2ba4643852e 0x45c418895094a3 0x179440e4a5381e6 0x26fa52bc95114ab))) (q (q (w 0x15543dd49bf918e 0x296e2aa87c094b3 0x10ac21683d706f1 0x297e00280d314bb) (w 0x1ff24fdc9fb0af1 0x255c10c4a618aa2 0x14bc139854a94c7 0x299e327878694cb)) (q (w 0xada534c00906f1 0x127c2bc4a6b8646 0x17ac31d4a6d8b06 0x127424a85f694df) (w 0x258c10a821894e3 0x80e2d785c70406 0x85624e84950c0d 0xd941b0828b1202)))) (q (q (q (w 0x258e191894d0b06 0xff41ce89350c05 0xe764b183230a02 0x135428b824d11d1) (w 0xa2c10181e30c5e 0x29c410a83b50c7a 0x140424e8495073a 0x258c191894d0b06)) (q (w 0x78e2c183231202 0x86c101c8eb066d 0x203c0098a08849b 0x125651e8622873b) (w 0x122226ac8810969 0x290c27a45178622 0x45a301c4fd040a 0x12d2317c21b12ae))) (q (q (w 0x9b449b463d88b6 0x6c44de89bb1336 0x255e23484b4926b 0xa361468283048d) (w 0x29824b1c1d5054d 0x58407549bb8aaa 0x6f60de83509413 0x12e251ec0eb0555)) (q (w 0x19ca521c119102e 0x1c243e386e1126a 0x1b8c49a867494c3 0x1b1a539c70d0fae) (w 0x24d433d4a758aaa 0x153c3ff4a778ff6 0x29ee2aa877494f3 0xd6a53eca410bd9)))))))) (q (q (q (q (q (q (q (w 0xdf41d74a7f81a6 0x153c31548b7916e 0x2a0e1918a409503 0xec2542c54f1015) (w 0x2a2602c8a87882e 0x2a2e1d880250751 0xcf2546c37d0751 0x2a3e1918a830bda)) (q (w 0xaea548c2050565 0x34c2164a93905e 0x2a5e1028a34952b 0xaea4f5c9eb0551) (w 0x22cc35b4a9981da 0x15d254dc45b08c6 0x12da438c4b510e2 0x153c3f344b787f2))) (q (q (w 0x23404d4a9d8fbe 0xc341544a9f850a 0x153c3ef4aa181ca 0x78c10287e09547) (w 0x14c3f187a10e1e 0x2a8c3b8819f0fbe 0x78e3c487e90f7a 0x2a962b682a10855)) (q (w 0xab2553c4430ac2 0xfc40fb83a9084e 0x15342a585270ace 0x100c221884d154e) (w 0x13d41bf83b09553 0xac451a863b0082 0x13f41028aa904e6 0x1b0c19187e10806)))) (q (q (q (w 0x11cc24387e91466 0x84c2218aa70906 0xac63ef87e30f42 0xac4554c5550f99) (w 0x78c3c4819f0fbe 0x1fa2158ca9d0ee2 0x143c3c482b10b06 0x3cc37241e383c6)) (q (w 0x27ac51382a68563 0x178410c4a278ad6 0x2aae1828a26953b 0xb0c1098aa30fce) (w 0x13c51241e383c6 0x3cc19082b6944b 0x2ab61ec83789547 0x5c2063c0c70971))) (q (q (w 0x13c20b8c0f30642 0x31e06383e107be 0x18e02b80630c41 0x259a1efc63f0a3d) (w 0xfe44e243e181e6 0x18fe1b781f68a3f 0x12e24b3c4431121 0x2abe0ce89c587fe)) (q (w 0x26c04e801f010d 0x26e0cc895c803f 0x25762548401099d 0x4ba558c3ef071d) (w 0x1812559c06901b6 0x10c255ac103020a 0xb40fb4ab788f6 0x242c32c85769573))))) (q (q (q (q (w 0xd4429f856a9577 0x2afe1c188fe957b 0x4ba46ac8d50969 0x4140964ac180c2) (w 0x15602a81ab1587 0x7da562c5030ac1 0x4ba563c02d09b6 0x18fa01bc129006e)) (q (w 0x17e41b3463f86e2 0x25140fb43678b0e 0x2b2e2c189689593 0x35606a80610249) (w 0xbde17b82811245 0x13c2566c30b13fd 0x26f2567c43910ea 0x251456342f785ee))) (q (q (w 0x2b4e1b7842895a3 0x140c0fb4ad5887a 0x2b66209854c95af 0x133a56dc6350aed) (w 0x74c15a4add8826 0x2b8607d843695bf 0xe5c571c04f0cdd 0xd541ab83f90832)) (q (w 0x2b8e571811695cb 0x1ea244dc2bf1135 0x15443ce4ae78aae 0x1e72575c7b315d3) (w 0xac2154aed8ab2 0x253c0894aef8852 0x2bc60e284ca929f 0x196c2dc832d02dd)))) (q (q (q (w 0x19ba579c81d093e 0x104027822f0522 0x2bde2ac874e95eb 0x2be635d81390dbd) (w 0x44a57dc0b90ed6 0x67c0894afd8172 0x6240c98af895ff 0x45c029873295f3)) (q (w 0x153c3d44b01858e 0x10fc5764b0386ea 0x2c1e2cb843a960b 0x107a584c44315dd) (w 0xd4a585c0bb08c6 0x2c242158b0d8152 0x1cca584c4550886 0x13e428887ad063e))) (q (q (w 0x1d3a587c63706ae 0x2c4e1648b118aa6 0x111c2158aef1619 0x6644b44b1588aa) (w 0x12944e54b1788c6 0x272e1ab80ff0ce2 0x2b8258cc1af0995 0x113458c4b1b86ae)) (q (w 0x1e9458d86951633 0x26a58ec357120e 0x7fa04dc4990b06 0x2c6434a81910176) (w 0x16bc311809b0f4a 0x1aec58e861d104e 0x2c6622a84570272 0x1e9434a844d0995)))))) (q (q (q (q (q (w 0x5bc0be818d030e 0x129421d861d0b72 0xd5c58c86df01fe 0xc8c22a84570262) (w 0x2c763c1861c9633 0x1a5458fc0fb15c2 0xc8c58c879d162a 0x24d43a74b1986ae)) (q (w 0x44c41f80b90cde 0x157c3d28af90932 0x1aec1a98aef087e 0xcb436f8139027e) (w 0x18742f585af056e 0x1e6434a80fb15c2 0x1c0c1ab8b09162a 0x2c643c084550f62))) (q (q (w 0x1134578413f8f6e 0x1ecc4368af6907f 0x1e0409f879d0aa2 0x1da43d087b71632) (w 0x374586413f88aa 0x2be606d835295e3 0x3fc24d818511a9 0x2c3620c84cc9613)) (q (w 0x211a58ac4130f31 0x12642cb484786ae 0x187258cc357120e 0x126c07f8a0f941e) (w 0x6bc0a14b21908e 0x283c21d4b238376 0x10da592c357141f 0x241a94b2786ae)))) (q (q (q (w 0x2cae2028b298026 0x5ea596c7b107a6 0x7d2597c4cf07da 0xc2c2b74b3184ae) (w 0x2cce039812a8adf 0xc7a59ac1350d75 0xc2c2b64b3786ae 0x2cae2078b2a9673)) (q (w 0x10ba57cc0a915f1 0xc144e044dd89ba 0x2cf61b7842c9677 0xd4a546ca8b1519) (w 0x2c52071c0a901c6 0x3ec58e4ae595ca 0x2cfe0f78940962b 0x1e8259acb350dbd))) (q (q (w 0x1edc2c183231632 0x10fc23d8aee9683 0x2d043d24b4386a6 0x2d043c04b439686) (w 0x2d162aa87a89683 0x1da25a3c5830f6d 0xc4457b4b419682 0x2c6a5a4c2d9028e)) (q (w 0x15b25a5c0fb163a 0x2d3e5a48b4d8902 0x3ec0c880bb129d 0xd5422687a10d2a) (w 0x2cb659684ce96a3 0x2d4e22d8b510952 0x2ec5aac95b0f41 0x2d4c0be81af0d2a))))) (q (q (q (q (w 0x50c2b6847f0012 0x1e945a48b4f0d76 0xd5c5a1879d1682 0xd4c09f87690f62) (w 0xb0c4f54b418f02 0x2ce42438aec93d7 0xd4c18589eb0e9e 0x101c2674b399682)) (q (w 0x22ae16688aa9687 0x44a5a4c9c115cd 0x2d243a74b4f9076 0x2ce40a382d913d6) (w 0x27ae09f83531682 0x10b404b83a500f1 0xd2c2b0812b1156 0x22ae16784470692))) (q (q (w 0x1e8405c8b4f1045 0xd5c15488238e9e 0x208a59cc0f3030a 0x1a540798b390586) (w 0x11ec3d281851156 0xd544a7482386ae 0x22ae05d80f302fe 0x1a5416781c50695)) (q (w 0x208c3ce848b1156 0x4f409d86df0d76 0x2ac054800505b6 0x4a209dc3dd08b6) (w 0x4f6167844d038a 0xd2c1a882651189 0x512411c7b10e06 0xb3c41181b9035a)))) (q (q (q (w 0x1aec05c8b548373 0x208c3a7817d02ae 0x6e434a83570552 0x64c5a784369047) (w 0x183c58d48ab86ae 0x22ac3d2847b0f3a 0x3ec22d83550172 0x624060895a8c1f)) (q (w 0x121c36f87a50f3a 0x183c35d81350902 0xb0c3a787a106ae 0x4ec0dc86951046) (w 0x4ee054856d0ad6 0x6e62b683dd0ad5 0x1eda307c2c90551 0x25a43db48238646))) (q (q (w 0x66459a48ab86ae 0x2d1c45588c5831a 0x12a45a148ab88b6 0x60c0ca86df0cde) (w 0x2ec4ad4b3582fa 0x1a543078af69673 0x1aec3ce8b351672 0x22ac3d2848108f6)) (q (w 0x22ae2b680a906ae 0x111c3078af70f39 0x18743c180fb0d2a 0x111c245856c8f07) (w 0x4d43c18ae10d2a 0x1e944628b210dbe 0x22ac411813106ae 0x1ec405481b90026))))))) (q (q (q (q (q (q (w 0x12045a886ba8f07 0x10fc2b6879d08b6 0x6e400988ab0f06 0x1ec409d87810f42) (w 0x1a544c8879c8277 0x6e61ab844d087e 0xaa23c1cb4f0875 0x274457648ab8586)) (q (w 0x1e2582c7a5160a 0x494227828104fa 0xcc40d68129069e 0xc244e982cf028a) (w 0xb643d887030616 0x2b2e1ab8aca824b 0x1e7446284630f6e 0x1aec22684470f4a))) (q (q (w 0x118c5654b35826a 0x10ac22d8aca9683 0x1e943db8b410f3a 0x2cd4094817d035e) (w 0x4d435d80ab0152 0x116c4628aca966b 0x111c4e8842b0f4a 0xb243a78aed0152)) (q (w 0x23163c08b350f6e 0x1dac2f4890b108d 0x1e843c088c50dbe 0x2ac0548005024a) (w 0x184458541258276 0x264435d48c58bde 0x15643a783111597 0x208c19d4b3586ae)))) (q (q (q (w 0x6e44e84823968e 0xb742fa88228373 0x1e94570861d0322 0x1e741ab86bb0372) (w 0x2c843d241b9966a 0x10ac1908187087e 0x6e409a815d0dbe 0x4c43d08b350f3a)) (q (w 0x64c4ac41b98152 0x2742411c0fb06ae 0x208c5824959887e 0x1aec3a787a10172) (w 0x6e43c0830b060a 0x2a409d81250d2a 0x49609f876913d6 0x4ee21583d70859))) (q (q (w 0x19bc0dcc295045d 0x2c04029804f0e66 0x208e08b8041161e 0x110c4f5ca2f0855) (w 0x18640fe88230f32 0x2b8430e80fb0b5e 0x1d3c2c587a106ae 0x1e940c987b30aa6)) (q (w 0xd5c07d89530d76 0x5cc097458b8f42 0x183c58841738256 0x2bc422389ea9047) (w 0x10b22c5c58b0d2a 0x1ecc22389eb9606 0x28be1a980e3024a 0x1ecc1a980e313d5))))) (q (q (q (q (w 0x1da409f81250b16 0x2c0e455874e93d7 0xc0c5884b058aa6 0x98c1864b05960a) (w 0x7b440d822d0462 0x2c443d887031602 0x45c02080530e66 0x2c3c5828781033e)) (q (w 0x2b8430e86190b5e 0x110c3d0879901f6 0xd4c517869513d6 0x38c3d287b306ae) (w 0x1da409f81250b16 0x62457987b693d7 0x111c3d0869501f6 0x2c843d04a2f8f4a))) (q (q (w 0x1a543c081890642 0x154c3a7860f1156 0x1b7c517842b02ba 0x162c07189eb026a) (w 0x1ecc09f81310ed2 0x2cda071c7a5024a 0x67c3c0413589fe 0x162e53e833a82bb)) (q (w 0x4943d980e315d1 0x16140c684b481c7 0x27ae13c833c8c1f 0x10aa517c7b11655) (w 0x15443ce8af108fa 0x2a44114af1889a 0x2bc40a2814305b2 0x208e2c08886828b)))) (q (q (q (w 0xb3c05489b706a5 0x19644118781027a 0x5d43d084331216 0xd5c2488145035e) (w 0x26ac3cc413d889a 0xd4c3d08ab3164e 0x5cc07680ab0082 0xd541ab81af0252)) (q (w 0x2cb441f40ab95f2 0x1b7a0a2c44d038a 0x154c4e5874f0156 0x4f40a287811626) (w 0x11343d987b70f42 0x1ecc58985608157 0x158209ec4f9089a 0x5ce2268145859e))) (q (q (w 0x5d619088f71085 0x4fc3b4813d0155 0x24ba055c0e3024a 0x1ea459b86390c02) (w 0x144428187990e66 0x4f61aa83570a1e 0xd4e3c082c31621 0x195e31b86571046)) (q (w 0x1ccc41fc2c71621 0x195e2488657166e 0x158447bc43f15d1 0x1eb409e8657125f) (w 0x2cdc0298630827b 0x158428887ad0e66 0xd5c4d4879911ee 0x8143d6463186aa)))))) (q (q (q (q (q (w 0x1ccc3c082ef13ce 0x154c3a782c70586 0x13240be81570d76 0x18c447b8157899e) (w 0x10ea09eca2f027a 0x4fc09e463181f6 0x1da4055869501c6 0x18c209ec1250f66)) (q (w 0xcb4506465786ae 0x283632b87a09357 0x208c3c082c3125d 0x1d3c506890b0cb2) (w 0x24be27c84910aa6 0x10fc2b08a2f02ad 0x24bc27c85510f3a 0x283623c8430925f))) (q (q (w 0x4943d9892f0279 0x38c0558695027e 0x242c57040ab8ed2 0x1eda092c63901c7) (w 0x6cc26740ab8156 0x19bc1f084190dbe 0x180c31d82790bd6 0x13e41ab8b37040a)) (q (w 0x16dc2f4413d8f52 0x2a8c190816f027f 0x17ac473492f81e6 0x14a41bb84e29547) (w 0x2bc620784d08a53 0x6fc59283210f01 0x132a57cc0ff02fa 0xb0c0ae4b058352)))) (q (q (q (w 0x233c51e415d9602 0x1ecc2aa87a903de 0x1d3c39982c711ee 0x186431b8559026a) (w 0x1e7434a87991636 0x2c21f844d0892 0x274247bc7a50006 0x11ec2b0856d0542)) (q (w 0x15ac14f84e0947b 0x2c4e29085611603 0x2b2c3c04b218a06 0xb2416188cf0d2a) (w 0x2d12565c3570ac2 0x11ec2b44b259642 0x12a40aa8142964f 0x3c26484d1156e))) (q (q (w 0x2c9c292853d06f2 0x11ec001800b0656 0x2c84592879d147a 0x1e941c888f70f62) (w 0x1484292837882ab 0x2c8623d8569156e 0x51a573cae70e9d 0x2b9c45082d902b2)) (q (w 0x2c23d832b1642 0x1e941c888f70006 0x3a0acc7ad02aa 0x134422b83e9081e) (w 0x5645764ae78996 0x5563d681550e9e 0x2c591810502f5 0x2c86027811682b3))))) (q (q (q (q (w 0x2b8e0be81b315c5 0x2b8430e85af0c8a 0x1a5407d84a906ae 0x12a404882db02b2) (w 0x11f40078143028e 0x11542a8879d08f2 0x1e9447b800b0f62 0x16bc5718ae682b3)) (q (w 0xd5c07d8ae10c3a 0x6bc5734ae38f62 0x2b8e3d88ae30d2a 0x7143c089cb0f6d) (w 0x2be40a14b238dbe 0x1b7c098849108ae 0x2be457284c895f3 0x1a5457086190bfe))) (q (q (w 0x5645718ae71646 0x1ec41ab81550f66 0x1eb447b87a50016 0x2be443541558f42) (w 0x1e9400587b115ce 0x5543cc87ad11ee 0x2c0c3c041598f42 0x1ecc3db89cb0aa6)) (q (w 0x50c16c848102b6 0x2c0ac84550292 0x50e3d086df0f4a 0x3ec0ab8491160d) (w 0x104c4d482c90d2a 0x2c442c0832306ae 0x1d3c16189a88293 0x5260a487810aa6)))) (q (q (q (w 0x55e5658a3d0f39 0x6bc1d884530765 0x2d2c34a415980ba 0x2ac3d8841302b2) (w 0x1e640a183230ed2 0x1eb43d288f702aa 0x5663b480ab0f42 0x3c22ac4571199)) (q (w 0x115e0da895d135e 0x115c3c0850f02b1 0x50c3d881490f66 0x1e9447b81550f32) (w 0x1da405587a10f5a 0xc8c1a941438f6e 0x24020a4c57f1632 0x25520aac323040a))) (q (q (w 0xb3434a8733040a 0x137a0acc357059e 0x81447c435386de 0x160c1918b1888af) (w 0x15843db81590f02 0x1da43d0850f10d7 0xaa2466c1430f5a 0xc4416388b302b6)) (q (w 0x23de102895282b7 0x1d3c35d815b0e66 0x15442ac8b0b0f66 0x3ec57086150c22) (w 0x113c22186950f3a 0x1e841aa8357119a 0x56e0a187ad0ed2 0x242c466c9070f6d))))))))) (q (q (q (q (q (q (q (q (w 0x2b2e1ab81350c72 0x152a466c3571199 0x14bc3378ae3852a 0xe5427883f907fe) (w 0x45a573c35506ae 0x1e0434a819f01f6 0x7f4117815905a2 0x15c2a5852f09ee)) (q (w 0xe4c1ff866f052a 0x18742d7835707f2 0x17fc31b8b0f15ce 0x8ba0acc8cd0c32) (w 0x13dc3d981fd107e 0x152c2a6852f0a42 0x160c25c439386ae 0x1e040d087b70932))) (q (q (w 0x13de14a82930cde 0xb6c47383490f01 0x83c0f5824705b2 0x8bc11887b703fa) (w 0x1ea43d8870305a2 0x7f44aa41eb89f6 0x20fe1ab82cd15ea 0x2bec3a7815d114d)) (q (w 0x3c41f878115fe 0x13c33784110812 0xe4c0f5869501f6 0x5641cb804109ee) (w 0x188c57384fb0f52 0x16bc2ff8637161e 0x187430c88270bd6 0x1e645658733119a)))) (q (q (q (w 0xd543d8835702b6 0x1eb43b487a10156 0x126441140ab8286 0x56606c88b48287) (w 0x56e1be84030765 0x24ba0aec3f90961 0x64419d41eb830e 0x13de18181668727)) (q (w 0x226a337c1870675 0x3c517483f860a 0x23361b78430914f 0x211c34a81af0dbd) (w 0x2ca2423c35715c2 0x9a41a7492f801e 0x229a517c27f0452 0xf4c453c4050f62))) (q (q (w 0x2be607f843a9597 0xd5c25487a10dbe 0x1ec44974afb8922 0x24bc57d84ce925f) (w 0x23b43d14acb9596 0xf4421447a381fe 0x11e423f8aea91db 0x1582581c4c915f7)) (q (w 0x6bc2554b078a22 0xedc5818afb09a2 0x2c5432b4b118776 0x195e3db83230f42) (w 0x12aa58ac5530f65 0x195c3c044ab836a 0x1342255c4910956 0xeec1db84ab15f6))))) (q (q (q (q (w 0x1eb21ddcb110d2a 0x143c3cc84ab826a 0x1da41dd8b028caf 0x2bee07d8a6a8777) (w 0xb4416686950f02 0x1edc3d186de9607 0x12441ab84a71623 0x24bc2548b109633)) (q (w 0x1e8424883571632 0x4f402987989623 0x1aea09ec50f0a06 0x279c36f82ef0352) (w 0x1e840ab87b31396 0x1e04102813d0f6e 0xb2416187330d2a 0x2c5209ec17d058e))) (q (q (w 0x4f43a78aed08f6 0x1eb458884c9099e 0x2b2a09ec7690776 0x211c26784d1094e) (w 0x1e843db82bd0dbe 0x81431c86371216 0x14443cc8733026a 0x1eb409e85611352)) (q (w 0x2baa09ec3bb0ed2 0x229c22c846f08da 0x24ba055c13d0156 0x1e8405583e91632) (w 0x4f4207813d0ed2 0x2ac21f8aea8157 0x99c482856a827b 0x148428185430a9a)))) (q (q (q (w 0x1ea43d8870315ca 0x15643a7813d0aaa 0x1a5457086190bfe 0x10fc22687a10f3a) (w 0x2ae3b483570156 0x2ba209ec31902f1 0x1cc3a841578886 0x37c0958b3d02f3)) (q (w 0x10ec34a80ed0592 0x1e7432a86171636 0x1edc24c85511046 0xd5c2a9874f02ae) (w 0x1da43d080ab0f4a 0x1da443587ac8777 0x1e8428780ab0f4a 0x1c0e2af82a88dbf))) (q (q (w 0x165a3d8c9c11689 0x211e24c83230b06 0x1a543ce8b350f61 0x1ecc36f844f0886) (w 0xeee3d087690776 0x1da40ab81490ac1 0x1e8428780ab0f4a 0x116c49941498f6e)) (q (w 0x1aec43683031156 0x1e742ac8b0b0e9e 0x5243d986df0886 0xd5458d86150c22) (w 0x1e8405587a50ed2 0x5120a4c3bb0f02 0x1e040a48695089e 0x20520a4c50f0776)))))) (q (q (q (q (q (w 0x242c3d087b70932 0x1ccc3d686570c72 0x1da416785610a22 0x5243cc80ab0f4a) (w 0x1e8447c87b682af 0x1e0405587a506ae 0x1da43d6820502ae 0x1eb21aac5110e66)) (q (w 0x1da41ab87b708ae 0x55c3c080ab0f4a 0xd542b082d10e66 0x7bc57b41578f42) (w 0x13ec3d4852109c2 0x4d43d9873315ce 0x18642ff86370aa2 0x156c3db87ad120e))) (q (q (w 0x55c22387a10f3a 0x2ac3d2876906ae 0xaaa09ac1490f32 0x55e0f784e3084a) (w 0x2bd41a7817d103d 0x126442387810526 0xd5c4aa81fd0f6e 0x18742f582b70632)) (q (w 0x1e6458d8619161e 0x3ec05587a50292 0x2ae09a86950ed2 0x27e2088083013d) (w 0x17ac0558b030f6d 0x4d434a8b1b0c3a 0x12ac39940ab8ed2 0x2c6c30c86370156)))) (q (q (q (w 0x1e6409a86950ed2 0xc4445040ab8292 0x2ae05587a0826b 0x15120a4c3111381) (w 0x66419d43558a72 0x12ae24d84b48777 0x137a2adc1ad0695 0x10a232bc4e31662)) (q (w 0x37c155469588f6 0xcde13c83368d77 0x1b7e0f780cb0555 0x138a0bcc1790255) (w 0x1941d54769884a 0x2a2c1ec837c8f03 0x4c30647998752 0x1e763eb800f0012))) (q (q (w 0x1ea606580db0c19 0x22523d6c1ef054d 0xec1c747b184fa 0x1ece1d483b307e2) (w 0x109e015842706f9 0x2c82435c02d03e9 0x22560ce876701f6 0x8b2453c3110d71)) (q (w 0x832497c23104c6 0x83627884f504c2 0x2400780130d2d 0x34c05649338d4e) (w 0x51e16d8146815b 0xb6e200840b001d 0x20bc15bc0fb056d 0x272e0a3817692ab))))) (q (q (q (q (w 0x2b2e0398445025d 0x10d2441c4791105 0x2a1c3314ae58932 0x13d413c804106fe) (w 0x170c31b89f70432 0x1c6c47384fd0bce 0x7440e9850f0e52 0x1bcc37d82c30dfe)) (q (w 0x15543854a87858e 0x2a1e543844315cf 0x1ca438d838311f1 0x38c34448f983a6) (w 0x239c1c1844d0bd2 0x23e4394871b0e26 0x242c21a40e383a6 0x2ba607f88f98bd2))) (q (q (w 0x188c25848439086 0x2bb62a986f695d7 0x264e2f688451325 0xe0c29b88750871) (w 0x2bde2a8870a95eb 0x1c5a51cca390225 0xe0c4104b038a9e 0x143c3834b0b80a6)) (q (w 0x27360e989cc961f 0x2c0a588c4471385 0x1ed2581c7250a06 0x111442647b581ce) (w 0x2c6620b83b2962b 0x46258dc4990ae9 0x17844734b23809a 0x2ca659f8716964b)))) (q (q (q (w 0x2cae27c89cd161d 0x140c4ef8ae70e2d 0x148458049df8ac2 0x113416489de95cf) (w 0xae407d870e93bf 0x1c1c18c89c69603 0x131422480fb0696 0x1584436870f0e36)) (q (w 0x1bec0e983050586 0x1c1a596c9df0d12 0x1584387844901c6 0x1c1c27f871a81c7) (w 0x1bfc07182c70de6 0x2cc637d84f9165a 0x2cc454389c10e2d 0x13e459686ff01c6))) (q (q (w 0x250438b4b318df6 0x2cc414f8a87166b 0x13e459686ff01c6 0x140459a4b378df6) (w 0x2cc414f8b370e0e 0x1bfc07182c70de6 0x2cc637d84f9165a 0x20bc59ac8e70e51)) (q (w 0x7440e982190b7e 0x38c16386f31662 0x2cde37d8b2d0dfe 0x1c3c0be8b390d5d) (w 0x1c2c1bf8453119e 0x105451e83b10766 0x13438386630892 0x1bcc59b804100a6))))))) (q (q (q (q (q (q (w 0x2cb437f80e3058e 0x277c34486fb0e3e 0xae2331c50f082b 0x20bc580471f81f6) (w 0x1c1c02982190b7e 0x1bec0e881d30cc6 0x198e59889df0d12 0x49629b83830249)) (q (w 0x1c1c38b871b0e1e 0x198c37985150a16 0x74c4ef8689082a 0x126457a44158df6) (w 0x198e0e987290e36 0x12644efc91f0869 0x74c38780fb0e52 0x2c0620a87130df6))) (q (q (w 0x186431b85371651 0x1c1c24c83830866 0x158422787290e36 0x2c04344870f0a22) (w 0x105438981d3058e 0x18e448589069603 0x241e27f8383139a 0x113c34480fb13bd)) (q (w 0x1c6c24c89070e0e 0x74c2b087290e1e 0x2ec0a486ae920f 0x1c2c2218b3c8d5f) (w 0x16b408980af0d5e 0x74c07d82b90bd2 0x1a2416186ff033e 0x241c54387170592)))) (q (q (q (w 0x10543898b010de6 0x1fa2357c70f0df6 0x20bc46388e7139a 0x13fc02982190b7e) (w 0x74c38d86af0e0e 0x1bfc164868903a2 0x2c0437989070586 0x105637d84150e26)) (q (w 0x864357c053161d 0x3ec15c85e70b86 0x2c0437981d103a6 0x2a1e37d841509f2) (w 0x143c38d89cd0e0d 0x105427c85e70c6e 0x2c060e98b34882b 0x2c0437f83050ab5))) (q (q (w 0x2b7c07f83190da6 0x1bec0e984150572 0x1c3c54386890592 0x1b4e1ec8376882b) (w 0x1c942b0843f15ed 0x7141a74a87882a 0xc6402982730d12 0x171c56f8a1513ee)) (q (w 0x2734379863b0bd6 0x1c6c54384f90a22 0x1c3c37d89a90e0e 0x1bfc58086fa93ef) (w 0x2cac38d4a8793ee 0x2a1c2f3863701c6 0x1c3c37d89f70dfe 0x23bc1518b3c81c7))))) (q (q (q (q (w 0x13fc27e87070e2e 0x104446870693ef 0x13d450a89cd06fe 0x1c2c21f871b13ee) (w 0x1bcc20a87250aa2 0x179c31b85c3058e 0xb2434480fb0572 0x74c37d80e30e1e)) (q (w 0x13e43578a14911b 0xae42f385c3111a 0xb24379868901f6 0x1bec0e980e3058e) (w 0x111c57b40e38e1e 0x223620a8b028d5f 0x244238fc1d30e3d 0x74c39489cd8932))) (q (q (w 0x1c4c2c2870f0df6 0x27de20a872501c6 0x17a44858ae50e51 0x285634480fb0e3e) (w 0x1bfc161896715ed 0x2a1e20a872513ee 0x114433181570e2d 0x2a1c383810d01f6)) (q (w 0x241c37985610e1e 0x223407187130586 0x1abc34440e38df6 0x1c94161856101c6) (w 0x1bfa071c88d082a 0x1eb2071c0e313ee 0x4620abc2bf05ea 0x140c38b4415831e)))) (q (q (q (w 0x12ae0c484aa8cc7 0x1582357c44d0ac1 0x38c57646f38892 0x2236225889c8e2f) (w 0x227607185590ded 0x1c7c37f81730d11 0xa742ea882f11ce 0x1bec39482dd015e)) (q (w 0x10fc23d856d0856 0x38c37b81d103a6 0x1c5c392889d0e16 0xb3c50a86fa83a3) (w 0x248238bc1d10e26 0x1a2438fc4990706 0x1bec394871b0e0e 0x74c2b08443088e))) (q (q (w 0x744389889d0e16 0x160c4e646898e2e 0x74c37d87290e0f 0x1a2437f81d10e26) (w 0x38c2ab86f683a3 0x156a071c1d10cc6 0xfa426841d18596 0x11ae1e6846a83a7)) (q (w 0x156e209843d09a1 0x14ea071c0e30e1d 0x198e2a2854d07d6 0x1532344c02d06ed) (w 0x270237bc525081e 0xf5c21346fb8616 0x1bfe06f87a8884f 0x23b2385c43d0e69)))))) (q (q (q (q (q (w 0xb1436f470f87a6 0x1c4e16486ba8dbf 0x273a195c4730655 0x61c0b847178022) (w 0x1c6e2bf8b1a82e3 0x28fa392c71914ed 0x13f44fa472989fa 0x1ea621f8a3c8e6b)) (q (w 0x22761d7802b116d 0x241e001800b1411 0x273607180b71409 0x1a6209ac4810269) (w 0xd9a481c99f1206 0xa3c2a6436781c6 0x12643cb499f8a4e 0x27d610282b8939f))) (q (q (w 0x139c3c781ef0e62 0x15541ae878d0a42 0x184430e85eb083e 0x1a4c07d84350c2a) (w 0x22cc35c46158ece 0x273c30a845b08c6 0x143c22784490f16 0x18561c8885b0f12)) (q (w 0x193a4fbc4771165 0xc4445e87871142 0x28264e081e2940b 0x121c3c381490c9d) (w 0x140c5334a05940a 0x13241fc839a942b 0x20b431c84910c02 0xe0c10280fb0a6e)))) (q (q (q (w 0x10fc23d876700a6 0x207c07d87668c03 0x18043c58839139e 0xe0c3c684f9140a) (w 0x1e3c2818a150f12 0x1cc4287878500a6 0x1aea300c6930a22 0xb2406f89c315a2)) (q (w 0x28543008a3d888e 0x20b43c746018a22 0x3ec3d4878b139e 0x285630087670f12) (w 0x2cf40fb85670559 0x19b41f8899f0a86 0x10402680af0762 0x167c2d281170226))) (q (q (w 0x21343c78403040a 0x2a9c2418473140e 0x1cc450a878510b6 0x1e2c5028839083a) (w 0x1a4c3c480fb0f52 0x1e3242dc6010ece 0x8c40fe81ef0a6e 0x14bc48a4a07845e)) (q (w 0x13ec567839b122b 0x18c069879f0f1a 0x19b414a8a070082 0x16bc2ff8637112a) (w 0xe0c21c861d0c32 0xb1c4b387850f1e 0x1e244e780fb10b6 0x18043b387a90f16))))) (q (q (q (q (w 0x2cfc32740638d26 0x193e03187870c02 0x4543d4c83b15c1 0x3ec029883b8706) (w 0x22562f582b890b7 0x27b248fc0fb123d 0x116c020835d02fa 0x13241d883a9099e)) (q (w 0x12444e7878b0826 0x247c570843506fe 0x81442d87850c2a 0x1cc450286b90176) (w 0x18043b380fb0c9e 0x1e3c34980630f0e 0xf5c34440638f12 0x148443384df09c2))) (q (q (w 0x1e1c2aa878d0c2b 0xb242b08447089e 0x10da031c60100c6 0x44a300c38301e2) (w 0x136c1bc464f907a 0x270c09d84db805a 0xe0c278491f81be 0x273e07d811489e3)) (q (w 0x27b6209843d0991 0x10da502c0f10869 0x20a457044378706 0x14dc53782b89053) (w 0x28560738a7e940f 0x38c2c385a10189 0x79e12481e6818b 0x1aea2d0c0db1581)))) (q (q (q (w 0x4ba51fc0df1592 0x1fa2533c441038a 0x1bc253fc49f0936 0x29fe53f86e50932) (w 0x247a543c2c10d75 0xccc43284470a26 0x37c15584470426 0x65c35648658582)) (q (w 0x62c32f491f8cc2 0x19920c5c91f030a 0x19fc00780090026 0x74e0e984ca923f) (w 0x3ec07e81010189 0xc8c53e8338818b 0x34c3cf8a5e8673 0xcb407f82ba94bf))) (q (q (w 0x1e061b8878094fb 0x12d2553c187022d 0x2692560c4b9079a 0x38c2c349a581c6) (w 0x164e07185928b0f 0x1642493c0e3124d 0x38c2e6459181c6 0x173e07185ce8b9b)) (q (w 0x22a22e5c0e30b95 0x38c50e48a981c6 0x8ce0718232943b 0x250dc0e31435) (w 0x38c145400181c6 0xa2e193866e81c7 0x29b2337c4470d39 0x2b041da4a6d864e)))))))) (q (q (q (q (q (q (q (w 0x11ac2e4861e9593 0x172628288ee88d7 0x28e05180a502dd 0x1cea30fc66f0f99) (w 0x8c2568c7df03c2 0x1a0256fc51500e6 0x196a576c7c907fe 0xc9c5368a37946e)) (q (w 0x193a536c18d0b06 0x2c0605d8af781f6 0x4c004800f0e09 0x10342a14b038fe2) (w 0x164c1da4b0f8a4a 0x255e0cc89569637 0x2ca611780230451 0x2cae06080b90d81))) (q (q (w 0x2cb60c380f50c9d 0x2cc611a823f0629 0x2cd624b84930c0d 0x183a59bc35f1635) (w 0x1114218460f88c2 0x15aa59fc37101ba 0x1a242704b418a36 0x1a2628d83bd09be)) (q (w 0x281a5a1c3a109bd 0x15443eb4a07840a 0x4b4053812e968b 0x147414b892a968f) (w 0x2d2628d83c3077a 0x2a122c6c2050b19 0x1a221a0c3411682 0xe8420d8689887e)))) (q (q (q (w 0x140c2a1856109be 0xd0c1a087fb052e 0x146c1e183bd0a3a 0xe843448b488683) (w 0x150c43582c30ac2 0x8ec28184df09c2 0xd0e3fd851b0a3a 0x1d821d0c5090de5)) (q (w 0xd0c161841b8aae 0xf0c1e38a328d13 0x154440546f3877a 0xf1c1de848b0ad2) (w 0x13425a4c7d70a36 0xd2c182848f0a82 0x28f44128b49038a 0xd042b083c7077a))) (q (q (w 0x202c4d08b408683 0x14c301448f8482 0xd0449989b10706 0xf1c1e183bd0ac2) (w 0x9cc3a2877b0de6 0x167c2df43418686 0x13f407d804d0436 0x111c5a24541840a)) (q (w 0x247c1a085410d4e 0x9cc3bd848f052e 0x1d141e383c3077a 0x28fa1a0c6f30686) (w 0xd0420d43c7962a 0x200c14986890686 0xd0e07d859e8683 0x1b32247c5cf0a69))))) (q (q (q (q (w 0x15a229ac80b13d2 0x21ac26f45418a36 0x146c11d868989c2 0x1fc420c85428d9b) (w 0x268620b8542904b 0x27a60cf80fb151d 0x28fe24c88470871 0xb7417382e90a69)) (q (w 0xf41c745358a36 0x1dec1918b1e807b 0x1a9c3f287c70706 0xd043c9844d0892) (w 0x1f92547c803101e 0xa5449549e993d2 0xf0c1de851d089e 0x27a435343bd8a36))) (q (q (w 0x1fc42c18273077a 0x173a1dec3410f26 0x1d821e1c2df05ca 0xef43bd492b8ab2) (w 0x20521dec80f151e 0x2a3e2f689e9904e 0x24ae2b082c71255 0x15045a084810629)) (q (w 0x15843f8880b058e 0x91411d85830b02 0x3ec37942458f26 0x9cc3b085350672) (w 0x21cc1a087930ef6 0xef4122892b0fae 0x1a9a122c341101e 0x9161de82451312)))) (q (q (q (w 0xa9c15580d7062d 0x1fc424c8948862b 0x1f942a183f90832 0x158416486a7062f) (w 0x14743fd85570ec2 0x90411d82990a36 0xd043c98803040a 0x147418b43398e8a)) (q (w 0x158416486a70a36 0x1e4c10283390d9a 0x8ec14c87451006 0x9143bd82410682) (w 0x150c22d815c862f 0x209c40586230a82 0x1f1c24c88150aa2 0x111c22787d70fca))) (q (q (w 0x160c401851b0a3a 0x2afa0aec3410f26 0x67c2c186f30932 0x200c27f83410f26) (w 0x57435387c700a6 0x5741fc854282bb 0xc5c3a2851b0a3a 0x146c28e89a1048a)) (q (w 0x9041a0823b0532 0x146c28e8825048a 0xd0411d82450532 0xbb4454415d8482) (w 0x14cc2e5424585c6 0x5760ae880e862f 0x207a19cc47b10cd 0x1a9a1dec18701ea)))))) (q (q (q (q (q (w 0x180c3b080530592 0x1dec40182730aae 0xe0c28187fb0e8a 0x14d6401815d1362) (w 0x11340e18a990259 0x14c31d86a70bd6 0xc8c30185370082 0x9cc29a877b040a)) (q (w 0xa643a2880f0f26 0x26c41c185030ff6 0x57412083410476 0x115c3bd423b9006) (w 0xe0c11d87f10483 0x203c3a2815d1362 0x1bcc1a087931006 0x1e9a0aec15d0a22))) (q (q (w 0x236415b423b887a 0xd061c18990856f 0x57428d851d0a89 0xc8c3cd857a8a6b) (w 0x10da2a0c49901f6 0x16442de46a7904e 0x13bc480420d841a 0xc8c2a08499147e)) (q (w 0xc1420d44ef81f6 0x76414e441b9682 0x16f628185348a83 0x2a142de841b0ff5) (w 0x195430b88148837 0x1fea2dec4990e36 0x106e29a841b0a06 0x10a421680d90919)))) (q (q (q (w 0x14d428887448d9b 0x81452785368de7 0x1e4c120880e8e8b 0x1f941c186f30836) (w 0x90629a88031362 0x14413c86030ef5 0x9043f884190cfe 0x106c3c987e50706)) (q (w 0x1fec40189b10de6 0x14742a485350a06 0xcfa0aec15d0a36 0x1e6c411424189aa) (w 0x2a5a20dc32301f6 0x23ac10e44d58646 0x1264318451b867e 0x127429885748a3b))) (q (q (w 0x3c407c85928a6b 0x180e234895e8aeb 0x18c6192831d0b99 0x15ba33fc0250861) (w 0x1cc3d3456f8902 0x1d860d089ea8de7 0x86a3bdc305114d 0x19a20f3c21903ce)) (q (w 0x1743154793961a 0x1484282854c8f8f 0x1f96433875a8faf 0x1fc61b183811635) (w 0x6a3fdc30506a1 0x7143fd401b8032 0x76c0f247fb8582 0xc2c3b341e583c2))))) (q (q (q (q (w 0x120435f48038d6e 0x1bec35a480b8f7e 0xd7c1c287f08df7 0x203e020821a8fe3) (w 0x76e0ed82f10539 0x5360a7814d0675 0x114a0a7c15d048d 0x574198424782ba)) (q (w 0xcc60ae892285e3 0xc4a1eac15d07a9 0x574186431382ba 0x114e0ae8936861b) (w 0x246a183c15d060d 0x5744d9482582ba 0x229e0ae89bc90e7 0x274a084c15d0211))) (q (q (w 0x57448248d982ba 0x24060ae899a91d7 0x94a004c15d0011 0x574140425382ba) (w 0x3e0ae800e8503 0x190a009c15d0025 0x574534464382ba 0x246e0ae8aa0920b)) (q (w 0xa32491c15d1269 0x57417b428d82ba 0x1ec60ae87b085ef 0x18aa0aec15d05b5) (w 0x6d434342db8206 0x1c8a434c8690d3e 0x258c129492b8012 0x24009864a84a7)))) (q (q (q (w 0x24de009862a926b 0x102c200815d0012 0x102c200839c82bb 0x4c00786bc8817) (w 0x69c32f49498012 0x24aa4afc9f90362 0xaaa495c013001e 0x3b4094499183aa)) (q (w 0x7bc51784529337 0x2400986049343 0x26c63d8834e8c0b 0x41404889cb02f5) (w 0x2400789368123 0xb7c17285cc82f7 0xb9617786b285bf 0x24de34f80c10eb1))) (q (q (w 0x197a225c44b0de5 0x30c34746f38336 0x1a82061c9250d0a 0x197a4d9c75b0182) (w 0x19824dec1a30356 0x26f64de86ad036e 0x272e13f8289029d 0x59c0408137029d)) (q (w 0x23aa040c31302d2 0x15ac2a6813784ce 0x59e292840d161e 0x1a5a0b4c99d0d21) (w 0x38634280cf01c2 0x267620985130a95 0x24d2302c00f0c09 0x1ec41184935801e))))))) (q (q (q (q (q (q (w 0x55e0f781570a1a 0xd44143c28705e1 0x1ec408441d183a2 0x2cda4e9c30905f2) (w 0x12a449549eb86c6 0x101426649f9894e 0x293e02d860a945f 0x4ba534c4030a75)) (q (w 0x26a43a94225844a 0x2a5e2248876950b 0x2a6636880bb0d55 0x2a8636280bb0d3d) (w 0x235255fc59915c1 0x2c3607f849b031a 0x28ba587c41909a1 0x14e42a44a2f8952))) (q (q (w 0x126442384348a93 0x148428384e0908f 0x2c7e1eb8376962b 0x1cc22585131161) (w 0x2cde0e2883e9163 0x1eb25a0c1ef1629 0x8b4118826311d6 0x7bc039850d0f5b)) (q (w 0x6441918a38968b 0x2d2e1c1895a9693 0x24ba5a7c44d160d 0x16c315492f8a22) (w 0xc341574b5180ce 0x142c3574b5381ae 0x3f44938b3496ab 0x10dc219835f06c6)))) (q (q (q (w 0x18e4308890b083e 0x20141c184f50c66 0x2bc06d862b0062 0x2d4c367879f08c6) (w 0x2d540fe82630fe6 0x1b7c5a88231045a 0x1f243fe850b03de 0x15442aa877d0e4e)) (q (w 0xedc0ad40318156 0x227401f821081b7 0x2b7c11682ab04c6 0xfe22780730a2a) (w 0x14540adc44f0ac1 0x23aa018c031045b 0x158409188c3125e 0x48e15582a70a22))) (q (q (w 0x1b1c5a78b170fd5 0xaa418283110f1a 0xd7e3fb83830ffe 0x65c3748a770f19) (w 0x118c43f8b090332 0x1b1c5a787eb0932 0x1fdc1c1835f01ae 0x15543e087750ffe)) (q (w 0x48e018812303aa 0xd7e0f788c30f59 0x7bc1af80670a51 0xc420e81230a16) (w 0x19c5274031845a 0xd8e43a84f08247 0x1b1a219c451160d 0x14a605780bb117e))))) (q (q (q (q (w 0x1b1c3c682dd1691 0x18ce467886d0ada 0x9cc19181910679 0x130c41f854b0f1a) (w 0x233c31986c7098a 0x1ffc2978511160e 0x17d431b852909e2 0x1fdc21b861d0c32)) (q (w 0x1dd4350843301f6 0x10744dd85550f82 0xac36944c38062 0x1e7c015c4e309c2) (w 0x1b4e0f7850b0c67 0xac15547ad883a 0x130e3d684c28057 0x1eb61c4820b1219))) (q (q (w 0x260a43ac9a90985 0x15443be489d8062 0x293e2a887f2925f 0x2a8253bc18911a9) (w 0x5a256fc0af117e 0x211a45fc0af117e 0x2b7c45f8b3581f6 0x2b7e2aa87ea917f)) (q (w 0x12640cf8af714f5 0x22fe49e88bf15be 0x2d5622d886d00c5 0x6743c687250dd1) (w 0x188c46a84ab0aaa 0x3ec5aa8435104e 0x2b7c49e849914f6 0x21d444e89bb117e)))) (q (q (q (w 0x1c434047258062 0x22762a8881090eb 0x293c49780fb108e 0x18aa45fc9a91212) (w 0x55c40d890f00be 0x1c9c3ca83e30d9e 0x21d240dc46108c6 0x1e5446a8157033a)) (q (w 0x3ec2a884990e4e 0x293c40d892f113a 0xc44d488bf1212 0x246240dc7250986) (w 0x65434f849908c6 0xc1407086930646 0xa9c32e879f05ba 0x3860f786910d56))) (q (q (w 0xc143628b490f15 0xa9c05780cf05ba 0x1fd438280fb0f3e 0x1ada43ac1ef0ee6) (w 0x1b4245fc64b019e 0x3ec4238641019e 0x1ec1b340cf917e 0x18440a9841f00fe)) (q (w 0x18b431280f90b6a 0x19ac24c809b11aa 0x118c0cf80ab0efe 0x1bc4248813c80f7) (w 0x2c2446a88471472 0xa9c16e807b01f6 0x73c05080a9014e 0x33c0a5846301d6)))))) (q (q (q (q (q (w 0x2bc20e8333033e 0x1ae4487862080f7 0x116c231886d0ef6 0x28650c876680ff) (w 0x1dec32f890f0cc9 0x1e5a053c193033a 0x29c46a84991432 0x1ec03f80a101f6)) (q (w 0x2a5c07088750f3e 0xd7c02f806b00e2 0x1c9426981ef1036 0xc426183910a2a) (w 0x1ee08187228063 0x6d4084825506a1 0x27ac2f589fc80ff 0x3ec21b87ad0c3a))) (q (q (w 0x29e24d8a768143 0xc4054c5510ec5 0x4f62aa875a819f 0x134c1ae885109bd) (w 0x13c429788c8839f 0x142c0e7839507f2 0x18642ff8637027a 0x1eac5a7868f15c2)) (q (w 0x1d2c54b87530eba 0x73e01880cf0ac6 0x2c7a1b3c0310279 0x219c58a84df03e2) (w 0x142c269856310a2 0xd9c116841d03e3 0xe5601880cf0d1e 0x1d2c07d88470e99)))) (q (q (q (w 0x116c0c988d4883f 0x126420f88670df6 0xe5407d83670eca 0x1d2c06781cf0eb2) (w 0x64441a40318062 0x73e1638030819f 0x5f41b3c19b0f25 0x130e5228116872b)) (q (w 0x1e4a2dac1cf0279 0x6a41b384c3009e 0x1d3407d884b0db2 0x221434780c3059a) (w 0x116c43343678426 0x73c2da85510ec6 0x16d619187648987 0x27ac570804513a9))) (q (q (w 0x13341fc83670fe2 0x30c05a84810352 0x1b6425084a30156 0x3ec42484911096) (w 0xc4442874b0d1e 0x1d642a887630426 0xe544a740b5839e 0xd9e07d88490922)) (q (w 0x128c05580a10eb9 0x1a3c07d88490942 0x84c01888850e96 0x120435a40a1839e) (w 0x2844a783670322 0x3ec2a88763016a 0x1d2c10988850d1e 0x1d6401882cd0e9a))))) (q (q (q (q (w 0x73c3b284c3039e 0x2d62408b048143 0x2d435a8925019d 0x1b6424885510ec6) (w 0x11243b2884b1092 0x1a3c07d80a10ea6 0x1d343a58213110a 0x73c3ac8031059a)) (q (w 0xb343a6874b0b6a 0x1d92050c1cf0062 0xb343a680a1108e 0xc4442868f01f6) (w 0xc60e7874b0426 0x1dd2050c6a70b49 0x1dcc54b85550da6 0x1dfa067c41d058e))) (q (q (w 0x160c3bf41cf8afe 0xc144e08a7a86cf 0x73c3be83670ece 0x7fa067c031019e) (w 0xe560c881cf9066 0x144449d81ef0c65 0x10742c087f3152e 0x2b7a251c89d058e)) (q (w 0xb1c5838b41089a 0x1b1a261c0310946 0x1f0435087f70682 0x107422888cf0aaa) (w 0x2b7a1a0c2c7160e 0x2d041638341152e 0xc406784a30986 0xd060c88b4a819f)))) (q (q (q (w 0x1f22251c2c70da5 0x128c4dd44c38aa2 0x293c163841d152e 0x27042628ade8c23) (w 0x18c182886d1136 0x33c30882c7160e 0x8b4251893a8c23 0xc42bf82c7083a)) (q (w 0x15fc49d46258c22 0x138c1d181568c67 0x1894228863303de 0x1c9c3ca85110ac2) (w 0xc420e85830afe 0xe8e30884ad058e 0x2272312c5851021 0x48415443a38746))) (q (q (w 0x2c1c03183051136 0x1c41d64633858e 0xbc41e081cb071e 0x149c48384270916) (w 0xaa44e0816107ba 0xd441a4856b12c6 0xa4c4368451060a 0xb1c2888b0700c6)) (w 0x10742c18633075b 0x6a7895a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,10920940888539839766533),(15,515044718053547161499015979150),(21,70126147101307335622434980),(24,51081838722639693221634100),(27,7969822190145161560199),(30,13826056343),(31,564564738398992860180081049753),(42,7969822189595405721735),(49,139101107298368),(61,54407528636407517608443956),(63,68009198625294442497851551),(64,5131994375935408803559223275454609),(72,4503234736435614099234905578946695),(73,4219251282054889266484086431613062),(77,106390158035979087915786269),(79,7563957791726800871560),(80,1265568125979009046),(81,86441664369572614550757395),(83,38689205310397429798084630),(84,138550545391668),(85,67),(86,959366236768223379),(90,9335065933273478979741),(97,810733705034899477),(98,215421516141055859897210675204),(99,886471458323293278057397870624),(103,3671534594034602380215771791368244),(106,55616491367525793297211525),(109,574473094970082798192624205956),(112,23112548380543710827043996524054095776182660931608),(113,14647012062339038109700),(131,10604445847),(132,68009198625294442967613599),(133,10604437637),(145,7379458821943284801608),(146,31133566489232894025056281),(154,1139536614907093149),(155,9335128965523971645602),(157,118761551667348),(158,125356405858356),(159,2547999),(160,837758051981418645),(161,115457101809195093984813111),(162,127557845917849),(163,981889732597473426),(164,139103590326429),(166,96718788354523707256053781),(167,102266259734690),(170,38690312164585298844901417),(171,567037293636411775320296013960),(172,1139529467276009625),(173,127556839211161),(174,9298172442926567202940),(179,9335097449124015284386),(180,702645110458204181),(184,86441664383096057816621070),(185,127558449897625),(186,3468379737512246435871),(188,564565947324812474808181899412),(189,1135026966690889852),(197,711654512695975969),(220,8560118005452541927560),(222,7121289990348714778769),(231,26296424220598897903583252),(232,477901681466841690215594320025),(233,1013430876934627488),(237,11363433064927097757716),(241,8412530502476195242009),(242,3456788386828252150479121295447848218536230916),(243,6004316231099598000573751083728900),(245,3468280650071825137689),(248,76473007654284138521108532),(250,810742502202318980),(251,1026915284316102788),(252,1026919682362613892),(253,1026919682631049348),(255,10330568524683647590420),(257,10957658747848140128288),(262,59485062437010571816014483202435497988),(264,11678310534),(266,119688342092277903713206338),(274,576945347090409416261014593684),(278,110513268007065),(281,32038895664264827462058000),(284,8412562077158187901096),(285,8301994210404135673992),(288,316941969976585257892931043360),(290,2535563670948496279326200072478766),(291,8302007725051375820960),(294,2109531549725444853037173026586632),(297,626466575771410443310965522592),(320,869296994543485073),(323,7121303497298836471967),(325,96718788507646094452449305),(326,106115355779234),(344,711616023815725079),(345,316932297389270077608584019990),(347,316938946591989954306904424473),(350,15643410979490822930463),(365,76168193389470842753155196),(367,14905446628856040955950),(370,6198808639032118452264),(376,869299742987010207),(379,7121271963854436540561),(387,869298643609600157),(390,851279847053607069),(393,1139514621251829917),(394,623979815102190718018280259737),(395,119688342114800850189107244),(399,13208337187766832390185),(405,1139531116745236680),(408,7121271971551219277981),(411,96716463925156081215733777),(412,139103590686933),(416,255041944922882353789659193364),(417,1860034478551121945),(419,58337681405931764137058449),(422,869299194304913553),(425,1062977070777934025),(426,1062977069301235887),(428,887298196832829572),(429,896305396087570564),(431,76473118411300978417803400),(433,12654961887705280733257),(435,70925010083894),(436,11953940565911115702276),(443,954875284611965060),(444,1026932878649892996),(445,1026937276696404100),(446,1026937276964839556),(454,13423403142),(455,13826056326),(457,96718788228421268288020505),(458,215421214167868884620622872596),(462,119860593524862),(464,125909182521528),(465,623976489928646156174087594036),(470,76472823186832955326791744),(474,15053020595190753755202),(476,923326993851793540),(477,96718788372538105765789725),(478,28412966809700321191993352),(479,932334193106534532),(481,15089914069593136472110),(482,986377388634980484),(483,68916630936333955546546329),(484,119860593524899),(490,9298230997419579277484),(493,887303695062114436),(495,1765480330611507246),(496,11437274089914821238809),(497,869298644079050780),(517,1013429776953188478),(522,10330307299411780313096),(525,38388006882169101775986713),(527,58035080741379220653375513),(531,125359158239381),(537,8265096218106393862296),(539,1540287703248609302),(549,1013420430365892761),(553,869298644079460514),(554,1013430327178428571),(555,314467903397401868480129982505),(565,20605184100368234344513846969725632540),(580,139101979771037),(583,33551602663459632861003820),(586,13023977846617617973310),(593,1031440876323643561),(597,106390194929469984247898137),(601,12654903335411828523040),(603,106393183441624262893076512),(609,138551887568968),(618,21270224056100978138143382098443239432),(620,9335083944371574735029),(621,1049450876786745509),(622,8744788136213569904788),(626,139103590449316),(631,316951037252296291031613628441),(632,13208364209916567281737),(635,66498041337256560517398676),(651,139101979713693),(653,2596405940442843567584320935952392),(654,103367843486942513972305945),(655,8707732498685805985873),(657,127558718431428),(660,626466575439337478600870010901),(662,1135037413527748780),(666,14093889002892302229583),(667,13208332683068834390054),(669,16040706222),(672,1387199398966370324),(676,1062963875161702575),(685,1013430876733251744),(695,1139540463197888669),(698,15089828501747556081668),(707,1751936540138848260),(708,138550545711189),(709,38688024583653881769361430),(710,93695551328666361425813529),(711,14499618272979467206722),(712,1823994134176776196),(713,1842008532686258180),(714,129757943210053),(715,1544805049455853630),(716,1544791853705510950),(717,188570405363750),(718,3547445),(719,227052842434582),(720,65288783476248604302254213),(721,106390195064580722116526109),(724,3449113),(726,3514649),(727,3547417),(728,3416349),(729,227796987155988978232581062668),(730,810683671282901044),(731,3514655),(732,3547423),(734,38388006954235494054682697),(736,3449129),(737,3481897),(739,3547433),(740,125908377215140),(741,1783483730447679532),(742,1819512527466643500),(743,1842030525603495980),(744,1139542110049312935),(747,2531609),(748,101709120864280),(751,99135754459968184181399577),(752,2548009),(754,3137847),(757,3547447),(762,3547457),(763,14942340130748496445506),(766,3449161),(767,3481929),(768,12618036865012607426579),(769,106390195055573523063087129),(770,981897982156013608),(771,14610298737421724516418),(772,1026900988382969956),(773,900800198816596040),(774,954843394345042004),(775,106390084249006641368277023),(776,448185375248364548366183079988),(777,227055460081686),(778,1139538264443224264),(779,3449175),(781,13023977812529536008224),(783,119302783664152),(784,864771401797632064),(786,1134978033053868097),(788,3514721),(789,1134987379439861884),(791,257506036793998641153001570312),(792,14905541226988472623148),(793,1139510222869700672),(794,3137895),(795,3481959),(798,12987503193784427724832),(799,7859218307238809895077),(800,80273342496894),(801,626467784992400483315378020497),(802,1013431976446255264),(803,15637184566),(804,80273342496854),(805,80273342496822),(806,3416445),(807,3468379716618840883220),(808,316951037510537185169835950112),(809,2941225),(811,8560320682280120287364),(817,129757942775982),(818,657604719426961424),(823,119311306506264),(824,14093884498192089227295),(831,8117540287059636330629),(836,8707908163810620702888),(842,1139534415280120004),(843,684627416702812184),(851,76471236573159242207076437),(855,127558449823897),(861,959367887847719065),(862,80273342496870),(870,623989487689483388551498858649),(879,1031423831812808851),(889,5756032705080064180249),(891,1139538264174731440),(893,9335083931726653063196),(895,815235655193903188),(897,119309629563028),(898,1008886589873487968),(899,4685909891719199383590),(901,1031448024021803144),(903,118761551700173),(905,117110136406169),(907,65289853477490068022427795),(909,14093884498193632993367),(911,314467903397401870128726196249),(913,810728206269186100),(916,2596462899286652824451802586341417),(922,13208364209366676987945),(930,31133566489232894494957609),(936,8412544059460069523593),(944,96718788372538105765634065),(948,8560320693827206938773),(949,1396163717603188767),(960,65289853509024612403519621),(961,28412966809682178847457300),(972,586853704731496090487578239174),(973,210560637919254),(974,981901280825409620),(975,1031425481885687956),(977,4685896380920652816415),(979,8302007721203017785480),(980,1265559328744988697),(981,900818887359651892),(983,4362592287),(984,869296994543542434),(985,8818588621107931717828),(986,959367887847760005),(988,810733703222796349),(995,76169742915970285777748092),(1003,1139536613766406320),(1010,1139531664084205620),(1021,9335065917328211706009),(1025,1139514613868970012),(1029,9335047906772287815708),(1031,10921089541962830520358),(1033,96718788228420168440872991),(1034,1540287703718486089),(1035,2892057),(1036,10367646683509694365728),(1038,14093884498192760234015),(1039,28412966809682178847457288),(1040,3579060201952221798408),(1041,14093884498192558989367),(1042,9298230997419579539660),(1043,3383639),(1044,1481732110858772505),(1045,255044061059611549399232200712),(1046,31133308234815862091358230),(1047,3383607),(1048,2547993),(1049,154485544902678),(1050,2287643980713353723924),(1051,38386530966984125631946777),(1052,864776896871931929),(1053,255041944922837301300241268744),(1054,154487692648470),(1055,1139516820744904864),(1056,8302039248048467902494),(1057,423386197889835039),(1058,3383679),(1059,4685909891719199383574),(1060,4722938491705206751254),(1062,972894630990749829),(1063,118759604863048),(1064,1067452076055625780),(1065,1067469668241670228),(1066,68010047175512486482985096),(1067,65289115531152180200521864),(1068,977380080823631924),(1069,31133049917338538830143508),(1070,119307279958088),(1071,119302649348120),(1072,119303454654488),(1073,990910679572979865),(1074,959372835650085017),(1075,16980418780),(1076,869283245211238424),(1077,887308094182588581),(1078,139102986444981),(1079,316941969976562748141802356758),(1080,38690312196112147450396704),(1081,7121289990347775279263),(1083,118760746188969),(1084,1049422282772512792),(1085,139103792046276),(1086,1139538264443232457),(1087,38689205319407381590360096),(1088,2892097),(1089,1013428677710029001),(1090,101715093651496),(1091,14093889002891697987639),(1092,118760746164393),(1093,8560158546095726952584),(1094,1013430875927609497),(1095,2629943),(1096,14497161400),(1097,689132662241525788),(1098,238047958712342),(1099,977380085454143540),(1100,7969952819276588228756),(1101,869298094323605664),(1103,6198795141428650868776),(1104,139103590645948),(1105,9297848145814540156980),(1106,689132665060360244),(1107,7121289990347775271057),(1108,262470492037476332793191841836),(1109,106115490029716),(1110,16980344893),(1111,16979304509),(1112,68009493773195773492797575),(1113,139102986346653),(1114,1139529467276009620),(1115,574473094970082794893887996036),(1116,3416373),(1117,119307279974472),(1118,139102516584605),(1120,1139527816062607517),(1121,1044936279962443912),(1122,11843246591219194896409),(1123,3383655),(1124,1139541563179573456),(1125,139103322153148),(1126,8449599696438547783828),(1127,139103321890973),(1128,16040648878),(1129,1071984268623323333),(1130,38689205319407381590048790),(1131,7416460413525734768776),(1132,1139516821281816738),(1133,125357747929141),(1134,65289410679057909309161617),(1135,125354527137816),(1136,954864831465685016),(1137,101708449873944),(1138,138548666081304),(1139,1396185707835744294),(1140,38690311993429820635922464),(1141,1139514621721690274),(1142,990910679573209293),(1143,1044961021927170212),(1144,8560262144832491298952),(1145,316951037030791232114944950301),(1146,125354526547992),(1147,3800421130838347161622),(1148,170980367065110),(1149,4685968442364122349590),(1150,2596405950115430860254854288506888),(1151,2596405950115504647231149126713352),(1152,58337681387915715420618897),(1153,900803498021822473),(1154,8412697195593711812805),(1157,3514711),(1158,3210048754887929675798),(1160,4722938491703730298918),(1161,116558433525784),(1162,127555160891473),(1163,116558434115608),(1164,316941969976585257893065359392),(1165,7859141737249185743005),(1166,12655042948649678766112),(1167,981897982155816976),(1168,3468379737511575207961),(1169,7121271974299998347409),(1170,810733700538114069),(1171,1787965337157812228),(1172,869298094524981415),(1173,981897982156111924),(1174,316941969976585239748640145416),(1175,16912130102),(1176,10330361346455935041553),(1177,981897982155882520),(1178,119860593524790),(1179,8264952076524132671509),(1180,648587622084124745),(1181,138553766936661),(1182,15301853269),(1183,999920078253449373),(1184,139103792046244),(1185,7379400237759766667285),(1186,101167217877140),(1187,2695449),(1188,119860593524838),(1189,756683907134595081),(1190,18740379517029239962648584),(1192,11437553313091718209561),(1193,391851654179504150),(1194,1860034479021023257),(1195,106390195055573523063382045),(1196,139103322153108),(1197,3210048751038095368212),(1198,8302007724501753921695),(1199,725166955476254736),(1200,96718788498638895331934237),(1201,103366442524835),(1202,1445673074249859080),(1203,14295834808),(1204,38690312137562603045568544),(1205,711616573504430103),(1206,10330505461644010881029),(1207,124524082349792960683679769),(1208,1044961021926867077),(1209,316932297315451567319388700680),(1210,10330505466592283009046),(1211,125358553669716),(1212,10330415389651463372805),(1213,89464237222577360865640456),(1214,1481701871268839432),(1215,138553766936629),(1216,92365487071272),(1217,125354526810136),(1218,9297861642867715055701),(1219,576530577130709023),(1220,127557845721241),(1221,14228103222),(1222,14228111413),(1223,127558718431396),(1224,101167217795220),(1225,11843386225898662928415),(1226,3210048754887929675807),(1227,89464347903039054343880729),(1228,103367843513964111937658905),(1229,7969822190145161560087),(1230,1071980419862626473),(1231,1139538263033618577),(1232,4706086062922824736949234568544416),(1233,869295895300382880),(1234,314470321470415540720478142508),(1235,8560302678878136598664),(1236,15101141176),(1237,1396185707164459033),(1238,7969822201690503454853),(1239,9335065929974206242976),(1240,58337681396924564412580000),(1241,8412526029114077519893),(1242,128107332403272),(1243,7969822190145161576581),(1244,7121298997547902492832),(1246,725163654659670032),(1247,1860096054491144230),(1248,16980418748),(1249,972894630655205529),(1250,106390194929471082820010001),(1251,31133049917342388060471318),(1252,9298023808193663434908),(1253,102266461036706),(1254,14942159953224739758086),(1255,10330568524683177787400),(1256,1139534415280119956),(1257,626465669077050235937906507935),(1259,972894627433619589),(1260,7969952807728964640901),(1261,1134992874849968189),(1262,9298059818841827450941),(1263,423386197419933718),(1264,1139516820946329748),(1265,14093889002891228200991),(1266,11437373174605322436639),(1267,38388006751549868504039456),(1268,1860043277261791305),(1270,1013431976714739913),(1271,7822131125818600448055),(1272,14093889002891899527230),(1273,10330320812410021150725),(1274,1396172513025007638),(1275,139102919237789),(1276,8302039248048468779060),(1277,38690312137563702892675104),(1278,1396149973036507155),(1279,139102516641949),(1280,990910679572979869),(1281,1139529467276402889),(1282,1540282755445891091),(1283,31133566489232894025080854),(1284,76471494881601874731278361),(1285,869283249304879120),(1286,8302007727800557535380),(1287,232759024105051520956086042646),(1288,38690312124036959078678560),(1289,1720445434922934319),(1290,7859209291242790887558),(1291,980480551227314684194674253890),(1293,168797668150216573936684183442075429158916),(1294,14905446628855839596585),(1295,1720445434923409502),(1296,115465402857555555510771744),(1297,108312969494662),(1298,99135754568056224505602065),(1299,9335079425378516115624),(1300,76170185763930494244798588),(1301,15680200863405396246536),(1302,1396146123605008409),(1303,1013430876330262687),(1304,7637744768021773295756),(1305,119860593524822),(1306,2596405940442917354560615908376584),(1307,14130782456952109105184),(1309,15237587135461690187831),(1310,1049455823313764505),(1311,38386973832966430800666646),(1312,227053312335894),(1313,316941969976531196553111699464),(1315,99135754586070623149162501),(1316,16980082781),(1317,2287643980713353723912),(1318,89464348038150891455676424),(1319,138553498271829),(1320,1720506457886023774),(1321,38385424085766964454301704),(1322,11474446839726003904543),(1323,38388006895662306659917849),(1324,116561655144520),(1325,125357748035656),(1326,8412688192242478907524),(1327,65289853472986468395065491),(1328,60453412252705752692801552),(1329,10367538566328553340936),(1330,127557308375089),(1331,68009936535594184767340680),(1332,131405666918574),(1333,1396185707835744278),(1334,572010483352567839),(1335,2941239),(1336,122408425186410819356295234),(1337,64080189711549641022226448),(1338,125354795245596),(1340,15301853309),(1341,15301517366),(1342,11437553330685045162015),(1343,10603995231),(1344,1134987379439861861),(1345,1860056469454905366),(1346,1013411083308302388),(1347,959372835650044057),(1348,8560262138234951311495),(1349,8560262142083443769477),(1350,574473094970082798742581878982),(1351,1445712111543705673),(1352,2596403464562838815329111993745430),(1353,1860020734655774742),(1354,972894630655205523),(1355,123708548513961),(1356,702645113209921557),(1357,9334867706162142945334),(1358,11474343210751126437896),(1359,7674633752569565028492),(1360,8264843990133075779605),(1361,1950128462002315302),(1362,9335043411976606130357),(1363,10330469432297236119560),(1364,14227906646),(1365,9335079428127295185064),(1366,1067478469435760772),(1367,106390194929471082819952657),(1368,14966907014),(1369,65289410679069454651039877),(1370,6198822165229935296552),(1371,9335065929974743072916),(1372,1026929028479910053),(1373,1544805049455984702),(1374,9335101946125700497568),(1375,31435871731111196889497625),(1376,12987084341976450572320),(1377,65288783381672462371586183),(1378,15369699512),(1379,1049447026616762533),(1380,67797767510155885076452265701939888160),(1381,64382716314351885700243604),(1382,139102516682909),(1383,33249297426092078395867158),(1384,1026913079789002789),(1385,1031445275444158665),(1386,1031448024491663561),(1387,1049433282452955268),(1388,1062977070509400240),(1389,1616862643493912638),(1390,1013431976446206112),(1391,125359358738517),(1392,1540278906014588953),(1393,1071984268623028369),(1394,1540300898059345942),(1395,1139538264443003061),(1396,1400671166997651487),(1397,15200693630821596889168),(1398,9298059812248247607377),(1399,120960776315013),(1400,1013430876934611104),(1401,314474552489265612859512143894),(1402,31133566520765789206003734),(1403,3468379729263694389268),(1404,12617996332615760011295),(1405,11437553330685716389913),(1406,10330415389651731947542),(1407,10330613566177009647636),(1408,28412966877248818111553561),(1409,1008926177124515936),(1410,8302034753247350349981),(1411,14497022121),(1413,31133418915280303409061913),(1414,38689205310397432080031775),(1415,1013430876934242449),(1416,117111143178393),(1417,1139538264443257013),(1418,139103590228132),(1419,316951037030890325051649302557),(1420,8560262138234817093768),(1421,262470492037476332790507159556),(1422,188570405363734),(1424,10330505461644010897425),(1425,10330361346455935025169),(1426,1337638912679927846),(1427,139104060448981),(1428,8560118009301034123397),(1429,954848886466486293),(1430,3468379734761185419284),(1431,557140121031335525053537443990),(1432,864795044384989340),(1433,65289410679062857111486612),(1434,4685909891719199383577),(1435,9335065917328211648665),(1436,26297272838392927807053849),(1437,139103590424757),(1438,1031443076219478164),(1439,990909029500002437),(1440,139103590326441),(1441,8707908163813104033993),(1442,626466878297995236099029745817),(1443,7969822190145161552008),(1446,139103321948317),(1447,123707407540377),(1448,9297920205609078169724),(1449,55617266207344130883035289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751470,get4 s2751470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c2aa8b410ffd 0xe8e01886110746 0x7c409e46118152 0x1d942c18759152e) (w 0x2c7421b46a7883a 0x1a3c07d87530eba 0xc8c10986a7110a 0xe8c09e46d38e96)) (q (w 0x2c5410f8ad88e4b 0x144436987250a42 0xc41d186110d4e 0x1d9210fc3a30eca) (w 0x87c3ac86a78b06 0x153210fc3a30062 0x7c429086d39686 0xb341498b070e4a))) (q (q (w 0x1074288821f0e9a 0x24aa0f8c3a30c22 0xbc210fc46f08fe 0xe8e2b5834b0a56) (w 0xb6a295c55903e1 0xf9c1c742db820a 0xcfa1f3c3af0766 0x13ca308c4bb1102)) (q (w 0xd8c40a472595b6 0x1dee190884286c7 0x2d3a3c9c9650675 0x112456e47ad85a2) (w 0x206e0c381128fe3 0x1582116c2d10459 0x75c114484b88a2 0x8b43e0487583aa)))) (q (q (q (w 0x5cc35048818d42 0x2a5c3e0489d8fd6 0x2a5c3b648bf8fd6 0xe241c38b1a920f) (w 0x242658e8434870f 0xc2417c82f11361 0xd520e8c1ad03a2 0x270417f83131396)) (q (w 0x2cb2487c5070a42 0x11343f6494f894a 0x2c1a4b2c2d10ac2 0x113426749b185a2) (w 0x27564308b069377 0x89c58a86f706f9 0x1e9c54583a90442 0x3d440d46f78826))) (q (q (w 0x27ae189856c9037 0xd2a50cc1d51629 0xa1c1a54a3985e2 0xa1e0da89d306a2) (w 0x7924e9c44f1121 0x140c3fb41df83be 0x1584227876c83cb 0x1adc4018b4c948b)) (q (w 0x14243ba4a778ee6 0xb744e04adb8eda 0xc144e08a2695bb 0x2c763478b098586) (w 0x2c7e22785090ac1 0x1a22596c4d310a1 0x4f428184d310a2 0x4f25a1c309060a))))) (q (q (q (q (w 0x2d2616789c1144e 0x14ac2b18b1d1686 0x18c3a64b1d8ab2 0x2c762ac8b1d1687) (w 0x193a498c19d1261 0x2c8a5a5c0f50312 0x2d3e40b8b23833a 0x2d5607d820513bd)) (q (w 0x158c49288510add 0x1d2c42d87528adf 0xc24435485b8eba 0x24964e084df09c2) (w 0x2d543a54b578a42 0x14ac58484990eba 0x1b5a5acc559163a 0x193c5a5817d0746))) (q (q (w 0x22ac07d8a27015e 0x1bd439782c3060a 0x12642ac8b590e5a 0x24d25accb1d0a56) (w 0x5fc3274b5b894e 0x2aaa5aec0f5094a 0x87c2654aab8586 0x2d7e4d789f912ba)) (q (w 0x4f25b0c1b50892 0x298c0ff4b639556 0xe8c33c817d009a 0x2d5425286e71246) (w 0x22ac15380af03b2 0x1d6410282c3060a 0x2422531c7150fda 0x1b64484c4a5065a)))) (q (q (q (w 0x3ec1d082c316c2 0x2cec2b7885a96ab 0x2d8c2698a6316aa 0x13141d186da8adf) (w 0x2aac05d8b5d09b2 0x1bf4161830510da 0x15bc3a58a770ee6 0x15645ac8b1d0a56)) (q (w 0xe8c5ae86d68adf 0x136426286b3015e 0x21b446788ab1556 0x1bd439e82c3060a) (w 0x2d642ac856f0e5a 0x2d2a1d1cb1d0a56 0x2c243b2456f8936 0xe8e1d1852b0ab2))) (q (q (w 0x139a42dc2c30e95 0x15645a14a638a06 0x1fe21d1c3a314ef 0x7bc5a44b1d8aaa) (w 0xb3c15385550ff2 0x1fe62ac875f060a 0x2bdc376817d1471 0x2bc12b87210ade)) (q (w 0xb0c15482a70d4a 0x1d7c182856b0ff2 0x1de440684990ab2 0x2cdc26c82528adf) (w 0xc1416181c5089a 0x1fe60da8a3884a7 0x1bb4252832d11f5 0x94c35280fb0ff2)))))) (q (q (q (q (q (w 0xc14153856b04ae 0x1fbc2ac875f0586 0x1e4440687790ade 0xe8e1d187210a32) (w 0xbc22b7c30903f5 0x1bb62b583490a4e 0x1fdc1678b1f0c29 0x1c8627c841d0d46)) (q (w 0xb341678b570d41 0x21aa3fcc4f90586 0x137c2708309060a 0x21ae35085211382) (w 0x21ac22786150f81 0x13e42b0821309fe 0x1cfc227861490d7 0x1b4a47dc4f90d1a))) (q (q (w 0x1a84369c5210526 0x1584256841d08a2 0x2bde2ac875a9473 0x28e422786150c66) (w 0x1fe42b0886b11f6 0xe8c27c841d0e42 0xe4430a47218aaa 0x22743fc856110c2)) (q (w 0x13e420e85550e42 0x2a143ac47218746 0x226c26283ac8ff3 0x1d72435c30510da) (w 0x22763fb85591676 0x15643ad88511249 0xb3416184f90ac6 0x12640c98b0090a3)))) (q (q (q (w 0x1d6c3fc87650df6 0x1dd237dc2131612 0x156437d874b1676 0x1bee428889d09fe) (w 0x1fe62b086d30c29 0x227639f8b3b0e59 0x1fe42b0886b0eb5 0xe8c27c841d113a)) (q (w 0x214437d8559021a 0x29dc1d187210aaa 0x1bee07f89088747 0x3fc1ff84b30869) (w 0x230c3d8822e8967 0x1ec620987d68e43 0x4c004800f0c15 0x21223fcc4050faf))) (q (q (w 0x175c14e485181f6 0x21ae2548b2e8baf 0x138434482551381 0x14942a6489d8a42) (w 0x23ee2aa8af69187 0x247a131c2630a89 0x100c20b84b9169e 0x14e42a1490987f2)) (q (w 0x98e1358262923f 0x24962528ae914f9 0x150a44ec5031139 0x6443624a398a5e) (w 0x23ee44e88fa950b 0x1812574c38308ad 0x2d44d781d3094e 0x1322580c4810352))))) (q (q (q (q (w 0x10062008b098952 0x203a597c043022d 0x25542d245c78b8e 0x26ec23f89f8966f) (w 0x2d260d7844d09a2 0x255a013c02707b5 0xafc0ab43db8b0a 0x255e1628b4482af)) (q (w 0x74203fc1d500fd 0x2c04841d18596 0xb2e2c186248123 0x18521abc357070d) (w 0xafc4d043878a06 0x268607282a88c2b 0x135c577896706f1 0x10fc21483d90ac2))) (q (q (w 0x13c226bc47b0ad2 0xb1c4d44b4589f6 0x2461e080909697 0x13ba5a7c0bb16b9) (w 0x3d405344ef8b06 0x1bde28986f6814f 0x213a4e7c053139d 0x213e355844f0592)) (q (w 0x2bfc5aac59f0b49 0x150c09b856a96af 0x2d5c3fa87b10826 0x3ec284872b0a42) (w 0x24f43e583a3040a 0xc4406b82a8826f 0x1f2c09b884e96af 0x213e1c3893c826f)))) (q (q (q (w 0x1d243bf81370722 0x1fda09bc41d100e 0x155439f493d8aaa 0x4de09b88fa96b3) (w 0x116c23188b30d7d 0x265619089949167 0x116c4848a3910e1 0x1484450851713ee)) (q (w 0x67c2aa87750622 0x24261d185830932 0x14842a184170cd5 0x18b429785af1646) (w 0x1adc231809b10e2 0x155456d87751212 0x160c24c876d033e 0x2b6c52249098746))) (q (q (w 0x242434888e30aaa 0x2d6c26449098536 0x2b9c1d04a398802 0x29ec56dc509148b) (w 0x24263b689090ee6 0x2c8e07d884715bd 0x10d40be84910fe1 0x17a42d6890b03fe)) (q (w 0xc8c49e82050576 0xe8c59180fb0746 0x6440a486c49647 0xaec2f485ad03fe) (w 0x211c19187ed040a 0x142452283a301f6 0x1f5a0a4c9091646 0x6a44fb8517145e))))))) (q (q (q (q (q (q (w 0x253c37086bf1016 0xe8c07d88470f7e 0xc8c07d8149072a 0x56a0a4c3a31212) (w 0x143c4c1815b8592 0xe5647d81370292 0xe5438388611625 0x143c0ad86a3040a)) (q (w 0x4dc48481490746 0xe1c52d414991f6 0x9e41264395883a 0x5241ca424d832a) (w 0x2b9c1bf8a8c8293 0x1acc0c88b3902ce 0x11244d484131602 0x1cbc07d88470e7a))) (q (q (w 0x1b5c37a841d0a1e 0x56a0b3c3a3129e 0x59c346880b8a1e 0x4dc47d81490e6e) (w 0x10741c38a7a8293 0x20cc4e741678722 0xe8c0b3832301f6 0x1b1c2c18b169067)) (q (w 0xe0c2aa89098fd6 0x2ba435149cf927a 0x2ba43f54b018d3e 0x273c1648b569627) (w 0xe8c20e8b01070e 0x273e0b388330722 0x182402a824d0cf5 0x4a44d680410196)))) (q (q (q (w 0x1ba407681af10aa 0x8141c18995121a 0x13e42aa81e50d8e 0x233c513856105ba) (w 0xc8c4c182c9089a 0x20cc0b389cf0746 0x59e1c8841d070e 0xe440b3838716b1)) (q (w 0x107447d81370292 0x5263e2852a826f 0x1d920b3c5590d1d 0x14540a441e58ab2) (w 0x15643a5414989f2 0x16942768a92849b 0x2d7c0be81ff12b6 0x1b6422481f10eba))) (q (q (w 0x15643ac875f0ea6 0xc8c07d8847129e 0x225c583467b8746 0x19ec2ac868f05a2) (w 0x93609b81e5049a 0x2a6c43884e912d1 0xa6c3bb877903e2 0x67c1d185830932)) (q (w 0x241c3bf87730746 0x202c348467b858e 0x4dc126867b0eda 0x201c27682b88cf7) (w 0x2bfc4ad85a5105e 0x7c433d80fb033e 0x2a5c3fa829b101a 0xe8c12682c70f96))))) (q (q (q (q (w 0x202c3554833826e 0x20ce12687cb1066 0x211c1638555117d 0x21c65a080fb0746) (w 0x382440c5551101 0x28644ab807100be 0xb1c0a4888106be 0x3861d18583095a)) (q (w 0x296c1af86df0245 0xb1c0a480e10d32 0x19ec419887113aa 0x38609b824d058e) (w 0x13e4091cb1d0a55 0x66c0278118849b 0x13e4285812286bf 0x10ce1c884328247))) (q (q (w 0xe4420e838715ed 0x1aba33dc0e10aaa 0x13ec40346af85a2 0x1b7e3ff880d0a56) (w 0x1fdc1c18b571211 0x128c36f85550866 0xe8c163841d0722 0x1fdc1a086c6901b)) (q (w 0x233c2aa87750d42 0x19ec251880d0d5e 0x4dc07083910246 0x2912070c41d0746) (w 0x3ec0e7412390f2 0x73e53784f4826f 0x44a1a0c5991029 0x109c1d545998322)))) (q (q (q (w 0x67c34243ab825e 0x314423467b8332 0x2ac1ce8935101b 0x29ea419c0bb017e) (w 0x2ec05f80ab018a 0x1adc40686d0818b 0x2fe05d80bf0156 0x2a8418889c115bd)) (q (w 0x160c10288f2901b 0x1a3435586a30d0a 0xc440b48aa1017e 0xe8c057870305ba) (w 0x21c607088fb0536 0x7dc011802d0765 0x27042b582ad0a4e 0x145c4fb88330806))) (q (q (w 0x2fc18880af0a1e 0x260a28bc3a30536 0x145c287856115ce 0x38443888fb101a) (w 0x1ffc50388068a2f 0x29ec42387490f96 0x2fc18889c1018a 0x1a42062c3a30536)) (q (w 0x1a6434686ab1602 0x1fb2062c3a3018a 0x1efc4e087eb140e 0x1cf43b9831101f6) (w 0x23ec062869f1542 0x23ea062c0e10a2e 0x213a062c0c51016 0x2ba449e4517883a)))))) (q (q (q (q (q (w 0xe1c1d18a7b14b6 0x10741c38b59083a 0xe1c56f45178a2e 0x3160628517083a) (w 0x145e43f83831279 0x42a294c5290d41 0x4bc09581f7035e 0x11343a882ab128a)) (q (w 0x250c34c410b8592 0x260c05d8a74901b 0x20ce057810b119e 0x213e34680bb0d65) (w 0x23ec062883301c1 0x5a609a81689067 0xaea266c1a90999 0x8144e34871953a))) (q (q (w 0x3ec56d880d0d92 0x20361d183230176 0x48e26981230d31 0x20340918391070d) (w 0x5a409a8a99109e 0x23ec06280e1083a 0x2c7c1c340c59066 0x107441980c50592)) (q (w 0x73c47340c591f6 0x8144924123840a 0x73e060841e82d3 0x1d7c0f884fb0eb9) (w 0x73c0f2441f818a 0x59c07083a30666 0xdf20e7c0e1126e 0x26741c787b30006)))) (q (q (q (w 0x14944e584c907de 0x120420e84130dee 0xbfc59684f90186 0x112454b8b4d0ad2) (w 0x1be406184810ac6 0x384060875f03e2 0x26ca0f2c1cf018a 0x3040f28753083e)) (q (w 0x12043f241e581c2 0x3040f280c309a6 0x8b40b380e1039e 0x13ec3ad40c3818a) (w 0x7c43a983870eba 0x107406185590ebe 0x2fc44040c3818a 0xaac18881ef1542))) (q (q (w 0xb1c14d8b070e06 0x30c1d180e1015e 0xb1c20e8433018a 0x22da05fc0c50186) (w 0xfc0f680db007a 0x113c03989570256 0x15ea01fc2c71322 0x188c4b4884509d2)) (q (w 0x22cc35f809b0332 0xe8c2c187c316ae 0xc43b683230932 0x1efc3e287cb0b06) (w 0xa6c20e8149007e 0x38405780c5058e 0xfe05f83a30186 0x36e0cc84630a2d))))) (q (q (q (q (w 0x1b2436384fb0061 0x160c24c80db0d96 0x1fac27d80ce8063 0x2d5c01887ef12ca) (w 0xe4425182c70536 0x107425186df083a 0x2fc1d180c50186 0x314288803f0722)) (q (w 0x1abc2aa85288063 0x2a5c20e84a301c2 0x31406182c70062 0xc454b84a3049a) (w 0x31406182c7083a 0xfe47582a88063 0x1ea05fc8eb0ad9 0x236c3a9407b820a))) (q (q (w 0x3162ab87548187 0x193a067c5570fd5 0x120c30240db81e2 0x155c3c640e188e6) (w 0x59e2ab87748293 0x1f420e7c0290861 0x11fc3ce41e58aae 0x95c0fd424d88de)) (q (w 0x53a17fc2291652 0x264c145426584ca 0x11ec24086c08517 0x107e12a814e8747) (w 0x10ce17082eb0b99 0x184a1e8c3d106f1 0x169428bc49901f6 0xc840c382b68a53)))) (q (q (q (w 0x20bc53587f48b9b 0xa32309c0fb0b4a 0x209c57246cb85f2 0x23323f2c5a50dbf) (w 0x2414217480d887a 0x1141c2881e9067 0x213e07c8b2e870b 0x24fa1c2c0f90709)) (q (w 0x3ec5724879890e 0x225e0cd8b209103 0xcfc19d831d1439 0x22de07d896a9167) (w 0x20245fc5570ffd 0x168c50b4081834a 0x1a52466cac10972 0x2400983c906b2))) (q (q (w 0x74c195840f001e 0x110423d888d09a2 0x22361bc86948793 0x10aa46dc8d90ad9) (w 0x9a446c48f3823e 0x1d3247dc34f06a2 0x1a9c482c2cf0592 0x1582405c80b12ce)) (q (w 0xb245838907947a 0x44a484c80b0ea6 0x3ec102893596aa 0x24f605c86b6926f) (w 0x3ec0c980b90c9d 0x250e4f48622927f 0x4644a7c9e90b49 0x1264196884292af)))))))) (q (q (q (q (q (q (q (w 0x14a629481129087 0x24de05c8193126d 0x256e14982bf0691 0x24c24b2c42109bd) (w 0xafc376496981f6 0x1daa376c3050526 0x155c38c476b905e 0x29605281ea92d7)) (q (w 0x7ae07f80fb0d0d 0x15a45778aad0851 0x264e1c187a29307 0x210e40388430dd5) (w 0x1ffc37489930f81 0x59c53f88430aae 0xa32421c2cf12ce 0x25ac178499392d6))) (q (q (w 0xc2417c8993069e 0x227442181ad157a 0x210e22382cf0ac2 0x2e40c980fb0a51) (w 0x25ae2ab87f68a53 0x2e40c987e50225 0x3ec2ab87ff0d8e 0x210c0b38acd11ea)) (q (w 0x147c1cd47e5913a 0x21cc02088d90ace 0x17ec36c81ad10ae 0x2bd44f480ed01fe) (w 0xe0c3a582051306 0x2424405875d09f6 0x1d6c37c8447059e 0x1d7228fc7650932)))) (q (q (q (w 0x4cc58d416982d2 0x4440b780a30002 0xd841b285af0b72 0x187410385730a62) (w 0x266457a8acf1056 0x1d4c3d584fd00a6 0x5a442d89670eba 0x1d7c01880f50312)) (q (w 0x28e3b284990e9e 0xc2c46c826f003d 0x105c4cf86430a96 0x19a450181b1052e) (w 0x1d4c2d2850f1262 0x814416859f10b2 0x1d7407d86f90062 0x1a3c05186d90e96))) (q (q (w 0x1d6c3b284990a3e 0x7e44e87e50e5a 0x28e3ff85830f19 0x3d63c78583100d) (w 0x28a099c3670ecd 0x5a600f8557113a 0x5be29b865312f5 0x2e4137c5d70231)) (q (w 0x155c051436185ce 0xd96353874c8147 0x15aa00fc01f02d2 0xbfc1148b290ade) (w 0x1aac09287ca82d3 0x1c7c35041258efe 0xd9e3ba87c10ffe 0x259c0b481fd0aae))))) (q (q (q (q (w 0x2c1c22385110526 0x2594433451f859a 0x2e449a456f8a42 0x1ddc35186c901f6) (w 0x7f456684470a3e 0x15bc0b488fb02fa 0xb342888875160e 0x3ec57a451f8526)) (q (w 0x1d743a9868f0932 0x147c3ad87650e96 0x111c2b7816903fa 0xb341498967160e) (w 0x111c4d8451f8a22 0x16e62af89828ae7 0x28a2ebc97d0735 0x2bfa051c01f0a3e))) (q (q (w 0x190e07d80b90f52 0x1b44329c48710cd 0x1aac3e583830c86 0x20e457e46438f2e) (w 0x18742d786530d72 0x1e1407d83830a3a 0xd4c32185830d26 0x4cc28880a30a42)) (q (w 0x3d400f85730a3e 0x147c1b2801f0a3e 0x110c43b401f803e 0x8bc14886828147) (w 0x4ce1c188f681eb 0xd4e22382c9120d 0x12bc2eb43658d56 0xe0c029882d095f)))) (q (q (q (w 0xcd4515451f81f6 0xcd608b894d0b56 0x105c1d8837f157d 0xcd4020804d0d06) (w 0x259c28782c30f2e 0x3ec28f87cb0886 0x21f43e5451f840a 0x13e427e84ff0ffe)) (q (w 0x22f436881930a3e 0x207a28fc807003e 0x147c3bf44af895e 0x147e00f83650e92) (w 0xc1416184d91555 0x2aac281856e89b3 0x160c321c06309b2 0x22aa28fc01f0a3e))) (q (q (w 0x1a9e182886d0846 0xa5411781fd157d 0x12bc020804f0d06 0x3ec1c1819309f6) (w 0x1f2c36886ab0ffe 0x12be288877f100e 0x1a9c257858300c5 0x14442b98b070ade)) (q (w 0x7c16380a3117a 0x156c556401f8a3e 0x15b434a8aef068a 0x3a2031c47b0ad2) (w 0x7141e444af8026 0x20cc00484ae8a3f 0x13440e9832b081e 0x11ec18583450ab6)))))) (q (q (q (q (q (w 0xa342a444af8a3e 0x14da2a4c2f911b2 0x14942b4471f840a 0x11cc2418b028e9f) (w 0x2362405c8670f53 0x1e8a416c29306aa 0x22c41ad47a3894a 0x7ec21580cd023e)) (q (w 0x112e21e844b167e 0x22321c6c38d07ed 0x24a419c47b15de 0x724005829500e2) (w 0x104c2258b3101d2 0x81455f409382be 0x8141c18abe8897 0x215e15282289087))) (q (q (w 0x2aac446c5570eb1 0x7f40b448b18fd6 0x1a7c3f68383157e 0x15cc166886d0ee6) (w 0x236c14188b10a22 0x7c3df801f0e2a 0x236e22389829163 0x7c47bc3531119)) (q (w 0x242610287ec920f 0x1cf43ac81e110e2 0x1b140c88a4a90e3 0x3ec0298871117a) (w 0x1fd419189070d3e 0x7c3c587eb0e7a 0x2d142b8843890e3 0x242c2f386370706)))) (q (q (q (w 0x7c44645718bd2 0x7f442b842e92f7 0x1ed41c18abf06f2 0x2fc13f87ed0ada) (w 0x1c54288897b058e 0x21c446d869f0fd6 0x1dcc00f87bf1162 0x44a3a7c74f003e)) (q (w 0x3ec0c880b90c26 0x215e2b988f68c27 0x254a438c6431119 0xe0c353816903fa) (w 0x14441498b070fda 0x1a7c07d8871059a 0x1dcc3c587eb10ae 0x15cc48346a7803e))) (q (q (w 0x14c484833490af 0x215c34f833581f6 0x184c3ac4871803e 0x22c600f88570d3e) (w 0xfc2b3827f06a9 0xb1c58384230e06 0x21c439e85111162 0x1c5442b869f0322)) (q (w 0x7c24386c50f52 0x6440f08360807f 0x1a9c01f877286ab 0x1efc3a7801f0fd6) (w 0x111c0a2403f803e 0xd86321889c828b 0x1ea41b0882d1381 0x148438a878b10ce))))) (q (q (q (q (w 0x64419a43618a06 0x22741a9869f0ee6 0x1cf443384870d8a 0x7c01f83610f7e) (w 0x1a9e54185a4866b 0x1b143098b410eb1 0x1dcc487869f0c27 0xd8419a880b0ae6)) (q (w 0xfe01f801f0e2a 0x223219ac22d11ed 0x28a3a7c44309b2 0x259a3a7c74f059a) (w 0x9cc407482d85a6 0x1ea4201854b0762 0x13d4297837f154a 0x179c2e1863709e6))) (q (q (w 0x143c3fa83230576 0x20b4102844312ce 0x1d3c3c5873d01f6 0x1fac3f683350d3e) (w 0x7c3b9801f007e 0x13ce444888c866b 0xfc22187eb066a 0x142443d4335803e)) (q (w 0xfe01f833506de 0xfc00f84fb0fd9 0x1cf427f87ec866b 0x203e22389888e9f) (w 0x202a1b0c3610fd5 0x184c3a78715121e 0x1dcc407869f06c2 0x7c19a87eb0e9e)))) (q (q (q (w 0x1cf219ac03f09f2 0xd8622184fd09e6 0x1fb41b0887d0fd5 0xfc27c83350f7e) (w 0x155c3a6401f803e 0x135c23d85b8807f 0x11ec257856c866b 0x12be31b82bc86c3)) (q (w 0x262279c4051611 0xcd400f461387ea 0xc8459b881a8e2b 0x7c19c87148e9f) (w 0x18c08f82d28e2b 0x11ec4ac8aa50ab6 0x722405c4d7087e 0x1c5204cc3f50132))) (q (q (w 0x184a1fac01f1016 0x724049829500e2 0x57c07480110826 0x100425380128127) (w 0x57c07480870126 0x2bbc12c855b13da 0x15b42b489591406 0xfd41168889059a)) (q (w 0x7c26b843f08f6 0x11ec38a8ad50e2a 0x2aac062401f803e 0x21e00f80310fa2) (w 0x7c049c5830fb5 0x1f3c04387870062 0x2bd21fac01f0062 0x5a437181fd01fe))))))) (q (q (q (q (q (q (w 0x114424c863303a2 0xa4c2b087d30fb6 0x14443868333059a 0x1f443e783f50ede) (w 0x74600f80310f76 0x7441fac0930f0d 0x746018801f0f9e 0x19d416e8195066d)) (q (w 0x1b8c4498055144e 0xaf4226810b0dfe 0x18dc34d88e10bea 0x1c7c10288430c76) (w 0x1d5419187390a02 0x1f4404387870aae 0x1f6c3e98031003e 0x74400f80310f76))) (q (q (w 0xcde25283bc8217 0xef6018801f03c9 0xc400f810b0edd 0xb3414981688217) (w 0x131443641698a22 0x10061638b07107e 0x15c42008a6b0f0d 0x1dbc34d87db01f6)) (q (w 0x7c01887d30f5a 0x7c3e883bd0eaa 0x1eec0e8810b0062 0x210a085c031003e) (w 0xe1c08541d189fe 0xc1444e410b803e 0x1f3a043c0871382 0xc404387870126)))) (q (q (q (w 0x7f44ef4093803e 0x1f6c24c83ad02d2 0x8b434d876f01f6 0x7c01887cf0216) (w 0x21da1d6c3330126 0xeb428682cd0da6 0x1f3c1fa80930216 0x150a049c01f0062)) (q (w 0x13d4297837f0f32 0xaec2f386370e6a 0x26a42ab88e101f6 0x1f6c19189b50826) (w 0x11243e984fd040a 0x24c39c810b0722 0x7c3e880870f0e 0x7c018876f0062))) (q (q (w 0xe84573889c810f 0x24c08580870a12 0x112444480c4810f 0x42c00f80310fa2) (w 0x1bda062c0870126 0x9fc22483a111a2 0x104c29087b10a86 0x24c04380c50a1a)) (q (w 0x1a8a00fc01f0216 0x12ea043c6c90326 0xcf2049c3fd08ce 0x3ec21a40c584ea) (w 0x2b340c986b48217 0x3fc42443ad8d1e 0xc9406243bd865a 0x1be42a4892a818b))))) (q (q (q (q (w 0xa140a743f5860a 0x7fe0c981fe850b 0x27ca200c9630df1 0x11c4bc4549808e) (w 0x15c64228a20808f 0x184e1758277067d 0x182a2fcc5870bf1 0x1114599406180c2)) (q (w 0x14645a288008c67 0x163c13083de8da7 0x9863698b450a6e 0x164a1efc0fb15f9) (w 0x1b42059c0bd0166 0x143447740bd959a 0x1adc40189fe8a1b 0x1b4e13188d68b1f))) (q (q (w 0x209c2cf84ed0871 0x1d6c38f87528e2b 0x200e396874b0eba 0x177a085c4910215) (w 0x273421945df8706 0xecc01d83a89017 0x20b645286aa9037 0x2126201840d0011)) (q (w 0x83242bc049148d 0x13c2106c3830c02 0x3ec21b44f18c6a 0xa441a34437904e) (w 0x27344b68590868f 0x90c11f80be8c6b 0x8ac14f822e90e3 0x51401f878c90fb)))) (q (q (q (w 0xc8c1738918807f 0x26043a486b30332 0x155c589488d8e7a 0x2234452c8bf12d6) (w 0x1cb45748764911b 0x30c446875d0eb2 0x15842dc815908b6 0xfe01f801f088e)) (q (w 0xfe01f81670e95 0x223606787e50291 0x12c42b383f907e9 0x116c24181ad10e6) (w 0x18a415e89830db2 0x81431c86370932 0x1d3448288030eca 0x1d743ac86f90e5a))) (q (q (w 0x111c195801f111a 0x1dcc3f2874a857b 0x1cfa15ec2bd0ece 0x18e645283f58aae) (w 0x1cb43d584570ec9 0xaf431c875d0eb2 0x155c3a542bd8186 0xfe01f82bd0c8e)) (q (w 0xaf639e87e50e61 0x25ac27f884311e9 0xaf601f82bd0186 0x1a3c3a981d10e59) (w 0xfc15e86398eba 0xaf4446874a857b 0x2ba40928366857b 0x2cd43514125840a)))))) (q (q (q (q (q (w 0xfd40928367900e 0x1cf40e8869e824b 0xaf406181250fda 0xfe01f8639007e) (w 0x188c41388c70419 0x23fc25c80450092 0xfc0b340c38706 0x10c1c4881e824b)) (q (w 0x117c43f404381f2 0x255c05b8575076a 0xfc092874a81f3 0x135a092c335007f) (w 0xd4c346420d8b72 0xd9422b8690857b 0xaf41a986430d3e 0x28fa15ec1250706))) (q (q (w 0x1cf43a4872f01f6 0x1dfa1b2c6430706 0x18e61c184ff0896 0x2ac3bc80f90d6d) (w 0xff41fd881f0896 0xe0c27f849911fe 0x7c31c8053033e 0x112c3b98125117a)) (q (w 0xaf41b2838309fe 0xd9a07cc1250c86 0x1fb4321877706a6 0x22a207cc0f9024a) (w 0x13bc3b642bd863a 0x1a6432187cb06cb 0x1f0c09287bf06a6 0x1f2207cc33501f2)))) (q (q (q (w 0x1fcc3ec87fd0e16 0xd9e0d084b8824b 0x42417ac2f50519 0x26e2084c9a310e6) (w 0x15543ef464384d2 0x1c2e23788670c8f 0x104c385832b0f99 0x175c07d876e8e17)) (q (w 0x214c3e984fb0706 0x1eec34d8675009e 0x104c1fc85630656 0x5f42b4870b0062) (w 0x132c0d981af0992 0x1c2c26447e588de 0x502385c03108de 0x11bc4e8845905b2))) (q (q (w 0x3fc1c18a0e8283 0x1f4c098832d094a 0x1eec22c87db0ede 0x15b40a086e30f9a) (w 0x1f9423784cb02fa 0x11bc26484130e16 0x1bc4409877e8283 0xc43ab42d98f2e)) (q (w 0x1f323f2c7550e17 0x155c3ef48038ab2 0x2ca403b822e9027 0x214e29087de80ef) (w 0x223638880310e19 0x44a452c40f1255 0x2afa00cc1170032 0x146a105c20b0712))))) (q (q (q (q (w 0x67c13b82ed0b0a 0xc8c2c0858a8a37 0x5c409f89e49163 0x4019c033006a) (w 0x29400c81170c1e 0x1dac3a785a50c46 0x1d4a01ac0fb0936 0x199209fc66900de)) (q (w 0x1bc03486610206 0x19cc081806082e3 0x4a401b81710dc2 0xc241784061825e) (w 0x115423e814682e3 0x7cc4b841478996 0x115622e83b483e7 0x183e3b880310edd))) (q (q (w 0x29b2332c2e714d9 0x80c10e467385d2 0x2052101c27900a2 0x7f457a44a18942) (w 0x2e40508598902b 0x222e288888a91b7 0x23de15f84530551 0x223232bc5030cad)) (q (w 0x144443a488d89ae 0x3ae18180ea920f 0x1fc243ac29310e9 0x8dc18a490982fa) (w 0x1822121c24303aa 0x155c39143158aae 0x255e2a9872692a7 0xaac12180310dfd)))) (q (q (q (w 0x1c440ea800d0592 0x1c00689530487 0x14844ab46ff8022 0x1bfc38c850309c2) (w 0x34121872303aa 0x90e3458011000e 0xde237fc3230aed 0x75427247238276)) (q (w 0x17260ea85c889cb 0x19224a9c1971389 0x255e00680070022 0x155c38c85030289) (w 0x1c9a38cc2430d16 0x1c34018896d8aa2 0x274a38cc9570e32 0x1c3254957859e))) (q (q (w 0x10024b8c011001a 0x1c32200c6f9060a 0xb0420086bb12da 0x1c6437c868b0486) (w 0x155430446bb83aa 0x25b60ea898e8e33 0x10c24bcc2cd152d 0x6a4358497b88fa)) (q (w 0xcfc19082ef0daa 0x132a358c17d067a 0x75454346d588da 0x25f6174858a83ab) (w 0x25ea366c4470d99 0x6bc04844418882 0x2cf441240918952 0x1cac2b082d3142a))))))))) (q (q (q (q (q (q (q (q (w 0x143c2b184490666 0x102c1ce838b07e2 0x1dfa4bdc46d08f2 0x210e3f488071086) (w 0x136e09d84db0859 0x2c424c1c57306a5 0x1f6a391c4470e46 0x20424c1c7651306)) (q (w 0xb1c58349898a9e 0x10de21b87e8931f 0x53c53f832f068d 0x7f41078af508a6) (w 0x1a0c1488511045e 0x4443cb8041009e 0x1cac21b85a515fe 0x110c3e587ff058e))) (q (q (w 0x1fd40c987e901f6 0x248c53f432f887e 0x14bc1358acf00ee 0x23dc182827d07aa) (w 0x13ec163872b0a22 0x1f2c3f483830ffe 0x1de21f87f50886 0x1e5c57f84370b49)) (q (w 0x190406982a900ee 0x10fc3fa82c7065e 0x1aac07d84430f96 0x23044c440778fd2) (w 0x1d9416380770da2 0x29fc56740778ffe 0x14442a589230a5e 0x1cac1fc83ff0d06)))) (q (q (q (w 0xcbe3f48383058e 0x2afc0fe85110e41 0x1ffc27d82c70082 0x110c3e587e90706) (w 0x2bc39588f7047e 0x8fc414839a847f 0x1e5c47b827d065e 0x10fc3fa87650e56)) (q (w 0x1f2c1c187ff09f6 0x2bc3f480fb0886 0x124c4638260847f 0x207c1fd83fd0b4a) (w 0xe0c27d85d7022e 0x1a0c28881b884c3 0x7f41308041009e 0x1dc11f819f157e))) (q (q (w 0xb1c35587b701f6 0x13ec21f87f50eca 0x1f2c3f483830ffe 0x201c3bf87db0886) (w 0x7bc0f681e9131e 0x10b203bc9830eca 0x210a11fc561158e 0x98622187cb09fe)) (q (w 0xa7c1528807047e 0x8fe3a486ab04aa 0x12ea130c2610e91 0x201a14fc3fd08ca) (w 0x198a130c6ab04c2 0x93e11a824f04ae 0x18fc197c1d10f95 0x201c2ae842d049e))))) (q (q (q (q (w 0x1dfc15187e90e92 0x1d944c182610d56 0x27d440343478fb6 0x2bc08985a5105e) (w 0x1d243b280fb0552 0xd1c35587e90efe 0x1d944c18077047e 0xb0c4d043478fb6)) (q (w 0x67c0c987970da2 0x1dc11f86ab068e 0x8fe3ed87651306 0x256459e8a791021) (w 0xd1e13089a90546 0x1fa421bc639100d 0x1fa40e888068abb 0xd1c2ae87ca8baf))) (q (q (w 0x1dc3a4823f0fea 0x1f6c3b289830d56 0x8fe2a9881080ef 0xd1e3bf85d70e91) (w 0x10c4406802d03f1 0xa456a81f88c7f 0x7e231fc43f0c7e 0x25ec1d48a8b06de)) (q (w 0x11b4205843f0a1e 0x1f2c31f847b1022 0x102e14d86ab068e 0x28b437881b512b9) (w 0x20bc3bf8807040a 0xbcc3cb829d0baa 0x1b4440880b90816 0x11b423e847b073a)))) (q (q (q (w 0xd1c3e5863f08f2 0x1d2414d81d9087e 0x24dc3bf42f38d56 0x1d2436887e9100e) (w 0xbce17987f50d56 0xbce1798487047d 0x93a0e7c02d039d 0x7e60fc81f50a06)) (q (w 0x73e14d82f3039e 0x73a179c5030a45 0xb421641cf84c2 0xa6c0fc426181ba) (w 0xd1e42483b283f3 0x7e2205c01f0c49 0x73e0e7844704c2 0x142c45f41f98ae6))) (q (q (w 0x286050811284c3 0x204424384dd0ad1 0x13762ab85530ffe 0x28405780b90da2) (w 0x3ec40380a30f96 0x7ea291c7e90efe 0x1f2c59e8625849e 0xb426e86d111b6)) (q (w 0xb607d829b085a 0x137614d836f0c49 0xf4c07484750739 0xebc1d9800b0716) (w 0x1f2c26e842907ce 0xb405780290142 0x88c2af82210f2e 0x1dfc07d8523059a)))))) (q (q (q (q (q (w 0x1aac14d87e9100e 0x2865aa8116805b 0x1b4434182cd05ed 0x67c0c9819d0f2e) (w 0x23b41ce42238e56 0x132c26881d3094e 0x88c3fa843f02fa 0xb34148807e85ef)) (q (w 0x6440c787970d06 0x1fd417b847d0da2 0x10fc583407f8446 0x1aac03f802c831f) (w 0x1f6c03b81cf03f2 0x1ebc45682b6805b 0x61c3f4801f0efe 0x1e5a03fc4870d56))) (q (q (w 0x1bc40fc807f159a 0x13c0fe80f480ff 0x29fc41089210082 0x1bc42b0843f0fea) (w 0x28c3e588070706 0x8fa07ac7e9059a 0x7c11f407f80fe 0x9842b041878fd2)) (q (w 0xb62111c43f059a 0xb9c14e88b90bde 0x1fd40c382230f2e 0x1aac0bf80b903b2) (w 0x7fc3f441878de2 0xa742ee85ad0efe 0x88e05c81d905ce 0x1dfc355826101e9)))) (q (q (q (w 0x1aac0c382230f2e 0x7e4016807f0da2 0xb63ed8077039e 0x1de1f483f30a85) (w 0x2bc203fc0531499 0x8e414640f588f2 0x73e1e58368830f 0x6561778195067d)) (q (w 0x7e615f82930451 0x1102111c4750855 0x34c215423981b2 0x1fd426b8810847f) (w 0x166c21d42618fb6 0x3fc2528747040a 0xc9c3d6828d8706 0x1df426b87c9100a))) (q (q (w 0x1bbc4d484d704c2 0x135c0e281af0f2a 0x1ff2148c4ad083a 0x2014102816f158a) (w 0x2d4402e87470f92 0x10406688a30c56 0xa440968129136e 0x5be20e84d7089a)) (q (w 0x1f242ab8b1f0ff9 0x1eb4148c32d051a 0x5bc40281050dde 0x228c25682610fce) (w 0x374066862b083a 0x1d143f342d989ae 0x1f243fe88050e8e 0x135c4b38ac5160e))))) (q (q (q (q (w 0x12b420e82610646 0xbde26b877d089a 0xaac37782910ec5 0x297426d81030a16) (w 0x299c01b83a506b2 0xb640b7842d100a 0x7143f3877d13b2 0x1c9c17b879502e6)) (q (w 0x12b420e84d704c2 0xf04246416f889a 0x224c2154261876e 0xa4620e845b08d2) (w 0x283216cc8870e95 0x11b449542f786e6 0x27e44dd84cb080a 0xda60d7844d01ea))) (q (q (w 0x132c268840f1081 0x101410f80a8874b 0x6bc1d283690eaa 0x2a210fc44d02d6) (w 0xda43aa821f1692 0x87e28586ae8153 0x19c41b4c5e514f9 0x2a436c87650eae)) (q (w 0x1d2c10f872d040a 0x5bc3f240a98eba 0x2a43a643a58ec6 0x1d8a054c50302e6) (w 0x2a610f80a9113a 0x2a410fc54f0eb5 0x1d8c23d87e48153 0x70c58743cb8152)))) (q (q (q (w 0x2a43f287628387 0xfa447983c887d3 0x1d8c1d283cb089a 0x26fc1d840a98152) (w 0x135419e80410bda 0x24ac201854b04e6 0x23a416e856d08e6 0x1ca435a852f0332)) (q (w 0x1d9424c8a0302b2 0x111c482801f0a1e 0x2a4168803f0eb2 0x13f43b187e509a6) (w 0x24142da8885040a 0x188c31e842a807f 0x64c49a859f015e 0x2b343ac84990d6a))) (q (q (w 0x81422180630eca 0x1d34166872d01f2 0x3ec3f2801f0b6a 0x255431184aa80c7) (w 0xe96136814e867b 0x1d8a09ec13d0ea9 0xfc3ad43cb8e16 0x1d8c3ae889d0eae)) (q (w 0xfe169810d11c6 0x2c422f83570a39 0x12d456085970d6a 0x18c56689350032) (w 0x169431183ad113a 0x2d843ac84990686 0x1d7410287650ebe 0x1cb43a983cb0eaa))))))) (q (q (q (q (q (q (w 0x1d5c07d8763003e 0xfc167868f10b6 0x18c4c386d880c7 0xfc42d8757003e) (w 0x1d4c4b387650ec6 0x1d2a01fc3cb0eaa 0x12943b1801f077a 0x18e36c87650eae)) (q (w 0x11ec501884113d9 0xf2c42c87550ec6 0x18e031816b0ea6 0xb3434784ef0e99) (w 0x1d94583857306af 0x1d5c3ae88590e96 0x1d641e58755007e 0x22141ab403f80c6))) (q (q (w 0x13bc34740638426 0x1d943ae857306af 0x1d721d6c7630fca 0xeb439683cb95d2) (w 0x5a21d6c03f0eca 0x3ec2b7875b102a 0x2c1c2b985110d1e 0x1d9424c803f0eba)) (q (w 0x1d2c1d6874d0fca 0x227407c41698ec6 0xfc1c88169075b 0x1f920b4c7630fca) (w 0xfc1c88763075a 0x1d2c031875c875b 0x18e3b28169075a 0x230a0b4c4091255)))) (q (q (q (w 0x18c3ab43ad8822 0xfa600180e880c7 0x1f921f9c4051149 0xfc1c884d3066a) (w 0xfe03187590ec6 0x1d643b183390fc9 0xfe01f875b00c6 0x1d2a031c5510ea9)) (q (w 0x1cb43a9841183a2 0x2a434785110a1e 0x18a21dc7570eba 0xfc1668561087e) (w 0x23e44a844418876 0xbca246c0fb094a 0x6d43f8884106da 0x2a4347848d0db2))) (q (q (w 0x7443a982050e96 0x2a4347872d0e96 0xbce22087570eba 0x1b6442081b50fe1) (w 0x1cd431d85eb14fa 0x4f444188250a5e 0x1124179875b0826 0x1d2c10281d10ea6)) (q (w 0x1d5c21d84410e5a 0xfc05485630d1e 0x9641d2413d8eba 0x96616b854d0a96) (w 0x2be2179c5e112a1 0x19543ab86170f56 0x127c01f874b103a 0xe962a8803e86db))))) (q (q (q (q (w 0x225432d443b8eaa 0x105c2a5852f0e36 0x143c4988669052e 0x1d7410283430b4a) (w 0x1d94166872d007e 0xb3c347885b01f6 0x1d4c0e8875c852f 0xb34396885b052e)) (q (w 0xa5e3ab82cf0d1e 0xfc2b08503043d 0xfe45754297852e 0x1ad42a5882708d2) (w 0xcc4347852f0a3a 0x1b6422385bd0706 0x7c41de875510b2 0x1d2c3ae87570932))) (q (q (w 0x1d942bf86f90ebe 0xa4c1668297007e 0x154442c43bd8a22 0x123614b803f0883) (w 0xcc431186030d69 0x3ec36c84990e2a 0xdb43ab868f0eba 0xe943aa84470e96)) (q (w 0xa4c1de848d0722 0x1d942bf86f9059a 0x1d721b6c297007e 0x1a3c1b6872d0822) (w 0xdb614b8757088e 0x18a1dec79b0af1 0xc1a1b6c03f06da 0xcc40d388730506)))) (q (q (q (w 0xfc1b684408663 0x12644284297852e 0xa5c09e875886db 0x23644e0413d8eca) (w 0x93c34442838506 0x114493429789c2 0x11b403140458092 0x1d641f98759007e)) (q (w 0x104623a806287e7 0xb662c2849905b1 0x11063118845007e 0xfc2c284bb0eae) (w 0x66420886b4891b 0x116c1fc8765091a 0x4f43a6803f07e6 0x1d920b4c3d302d2))) (q (q (w 0xfcc09e874d0882 0x116c1fc81a10976 0xfcc09e874d0b0a 0x5a433443f3807e) (w 0x1d920b4c75707e6 0x2b8a16cc03f05b2 0x132a1f9c4170a26 0x29a0b4c4cf02d2)) (q (w 0x3744eb441188c2 0x123606e867e8883 0xfa2255c21f007d 0x38c303400b8016) (w 0x13760ce8b2087d3 0x1d82291c2151199 0xb44354455f8646 0x944132459b8e8e)))))) (q (q (q (q (q (w 0x2e4361425185ae 0xb440dc42658d3a 0x4c405641b980da 0x224045816d0c56) (w 0xdfc3c083f7020e 0x16dc39a84f50a5e 0x3cc2f385e90c6e 0x1bbc3ca832107c2)) (q (w 0x12fc0be81b3038e 0x11e4236817b098e 0x1d1c27e877d040a 0x22241a986a9100a) (w 0xc8c4084089898a 0x20bc3f380fb0576 0x81413c821b0b7e 0x1aa4340804d09fa))) (q (q (w 0x1e5416189668117 0x1d1c1a980890116 0x201426288890efa 0x2242ab87628113) (w 0x18342a8862a8113 0x2b62a8860c8117 0x41e34d80310d39 0x5b639c80310e75)) (q (w 0x1f221f0c5530fcd 0x3741df43f78aa6 0x11e430240cd819a 0x9e40ca40dd88da) (w 0x105605c8414832b 0x13162a4884f124d 0x2432030c85f00c1 0x11ec12644c781f6)))) (q (q (q (w 0x16d623d87a8849b 0x220a205c5830815 0xb3444545b7887a 0x6e628881b88bc3) (w 0x23ea2f2ca19121d 0x13fc2ef45e783ae 0x94612882588bbf 0x1c8a12cc519091d)) (q (w 0x13fc03f448f81be 0xf361e6846a80ff 0x1332030c10d00c1 0x2092235c471094e) (w 0x8d44e444cd91a6 0x1f7c01887d08c0b 0x18f607d87748c4b 0x1f0231fc031149d))) (q (q (w 0x2c1c562835314b2 0x198e3a982c9089a 0x6441918a370dfd 0x130e01884c28cff) (w 0x13b42758abb15c1 0xb7414586a289d7 0x201c37581590f1e 0x25242538acd0ada)) (q (w 0x7c24081d30996 0x1f8401887d3087e 0x50420289488517 0x10fc387828b0982) (w 0xa2e3f080310fa6 0xa2c268815f1195 0xc43e9843f0902 0x1f4c21f842b0fc2))))) (q (q (q (q (w 0xa2e24087e10062 0x73e1cd81cf0731 0x1b521cdc5590fb1 0x103c0bd4481894e) (w 0x1403c44c183a6 0x3340bb8127028e 0xfb4203886b0122 0x130425e83d302f6)) (q (w 0x1c9c0d7848102ba 0x160b782d1089a 0x1f9a048c40502f5 0x242c08540cd95f6) (w 0x33635480cd0bd2 0x1622085ca970e8d 0x1f6427d87fd0946 0x42c402852b0f92))) (q (q (w 0x1f9c3a388090fb2 0x2c12085c747031e 0x266436786ef08fa 0x884286414791b6) (w 0x27b404487fd024a 0x242c0a387c90fe2 0x20140668afb0bd2 0xb443ec843f1022)) (q (w 0xb1c3b182cd0f2a 0x1df42cd87e701f6 0x15643a384ad0216 0x1d1c08582c70ec6) (w 0x12443bd86ee8113 0x51e562893a8217 0x1564226803f0592 0x2243a2880482ef)))) (q (q (q (w 0x14268418f8646 0xdcc17b82390236 0x5bc23c818f0ffa 0x12a40bd81770fb2) (w 0x113408581af094e 0x1640880cd1022 0x242066c1d11009 0x12044dd84cb08f2)) (q (w 0x201414686ef035e 0xc8c00280890426 0x42e06686a8800b 0x1604487d9000a) (w 0x1aa2066c0cd0111 0x1600280cd02ee 0x224002844d0215 0x3361648588800b))) (q (q (w 0x5740bd847909a1 0x257406687d90902 0x1e52066c1af089a 0xb3c085c77d000a) (w 0x24620780908237 0x20443e4811b028d 0x24424087d90fce 0x24620981af089a)) (q (w 0x5ec23c85890fb1 0x13444dd84a70952 0x51e22681af0122 0x18ac58f80cb0ea1) (w 0x4243ca407980f2 0x1e402e87c9000a 0x204404482130e4e 0x6bc4d6877d0fce)))))))) (q (q (q (q (q (q (q (w 0x18aa03cc44d028e 0x1e45a38855020a 0x6bc2268147135a 0x33408d87c880f3) (w 0xe6a066c7e71022 0x129c254817b08f2 0x6bc04884d11376 0x248c085411b889a)) (q (w 0x1c9c3e4811b007e 0x33403c87e71022 0x1bc55883aa8217 0x1e402a810b163e) (w 0x2444dd84d1019a 0x1df202ac44d035e 0x20443f386ef0df6 0x143f3405580aa))) (q (q (w 0xf5c54640059022 0x66c317406f8752 0x242408b4079809a 0xec421a80410922) (w 0x17a41bf85ad1216 0x81407d82bb098e 0x204440287e70646 0x224224850f0826)) (q (w 0x1f22048c0550d52 0x1f9a002c091000a 0x22402a86a903a2 0x1544d487c880ab) (w 0xdbc01086568123 0x1f243ec8125167a 0x1d8c2ab85590ffa 0x84c25680910586)))) (q (q (q (w 0x112400287950112 0x1640280550f92 0x1df202ac5f9039d 0x11c422c4005800a) (w 0x18b42b840898272 0x2372048c5a50b5e 0x157c04d8681137a 0x196c32c85f50c52)) (q (w 0x13a43e4857b089e 0xb24402845709fe 0x211c4c386a901da 0x12642c18b350646) (w 0x1a0204dc0050fe6 0x1bbc066c9691246 0x1aa41a189250b4a 0x13fc10287c912ae))) (q (q (w 0x26c3ca82c3100a 0x20443a387270b12 0x26e3be80050fe6 0x1bbc2d282c30199) (w 0x2cd4492859f0f2a 0x143f987271022 0x1d1c07d82050b12 0x1a43e340cd900a)) (q (w 0x1b3c0cc89fa80d3 0x42e00287f301ae 0x42a08dc2791469 0x2c7a085c0d7130a) (w 0x162406686a90592 0xe0c1a040cd9276 0x81404d80cd0f92 0x204204dc747100a))))) (q (q (q (q (w 0x143f9809b0932 0x140c4bf409b8efa 0xd443218306819b 0xf8c1a84125845e) (w 0x24ea09cc17d0326 0x1c9c088804102ae 0x2ec1f188aa828f 0x16bc09c8147015e)) (q (w 0x3ec22884350c3a 0x12643be841d021a 0xa4c00287f31022 0x20240f884f90ac2) (w 0x156401f809b058e 0x128c27d87fc8177 0x2ec354815b0f92 0x13e401f841d100a))) (q (q (w 0x202404d855903e2 0x1264165810a8177 0x1df459a86a90646 0x1fcc2ac803f1022) (w 0x2ee05d8795000a 0xb1c05d879f1275 0x26e04d8559007e 0x73420b82950a8d)) (q (w 0x14b413082db0a76 0x4ec43181791596 0x18140f481ed091e 0x14443cf82a90e26) (w 0xb14223800510ca 0x18aa05dc09b0fb2 0x111438b8ab3006e 0x4e600287f28217)))) (q (q (q (w 0x2b2c0978a5f16a1 0x201209dc0df058a 0x1bbc24d835d1056 0x18ac16d87e7152a) (w 0x3b402084410f92 0x4a401b812f0216 0x4ec3a3813901be 0x1c5c03440378592)) (q (w 0xb2406f812b0c66 0x297c5a8812a80d3 0x1a41a980df058a 0xaa40b1886280d3) (w 0xd4c3f380bb01be 0xdc06f8069023a 0x26c3f34037888e 0xde01b80698fb2))) (q (q (w 0x18ba05dca7f0969 0x14c496410b84f2 0x4ee2a8809a823b 0x162a0a3c4990835) (w 0x1ee4458415785c6 0x1b640b481a902fa 0x160420d89870922 0x10fc3a5876501f6)) (q (w 0x1a3c09e874d007e 0x196c37f40a98152 0xaec26385eb09d2 0x57619180fb09d6) (w 0xa12054c0a90875 0x2a43ab4163851e 0x5a61f888248153 0x5be0c6849f13f5)))))) (q (q (q (q (q (w 0x5de32d85f50abd 0xfc3a581470ec9 0x2a43ac813d0e9a 0x18a42b8417b8eae) (w 0x146a0c7c5ed0be6 0x11a430841cd83ba 0x73e2c2819905de 0x77601f836f00c5)) (q (w 0x774334813f1631 0x50c32d85f50abe 0x2a43ac85850eca 0x1d5c09e874d007e) (w 0x22143a9850f11c6 0x50a09fc17b0d1e 0x87a0bbc58502ee 0x1d9209fc03f027e))) (q (q (w 0x1d3405487590796 0x1a3c4428757027a 0x4fe09f817b11c6 0x1b640be807b0251) (w 0x10b40b789fb06ea 0x1d2c24c83230522 0xe943aa88930eca 0x1d642c2813f0956)) (q (w 0x4f43a6803f0152 0x1ee0bd868f0eae 0x1d94314849907b5 0x1d3401f82d90cb2) (w 0x1d5c0548759027a 0xc8c1dd407b80f6 0x1ec2238062827f 0xe0447f403f807e)))) (q (q (q (w 0x124c43f406387f6 0x1d5c01f835680f7 0x1d343a587650eba 0xfe0548759027a) (w 0x842054c3fb0971 0xbd41a7413d8072 0xa0c0c3416f8696 0xc143fd883f02f7)) (q (w 0x5ea0c3c1c50582 0x191a0bdc293060a 0xd4c30f81dd870e 0x7c6086895709b2) (w 0x48658381210e05 0x2d0410fc6470f99 0xf520f8c1f110ca 0x8e618082930c2a))) (q (q (w 0x1a72142c453007d 0x7c60f883051412 0xa36237847f1465 0x1c92147c305007d) (w 0x28a2162c323040a 0x5fc41a42cb81a6 0xabe3b482ae82ff 0x278416cc4230ad9)) (q (w 0x11841f142db860a 0x118c3ec42f58d82 0xbd617a846905ef 0x10ac217844306f1) (w 0x160c0cf858a860f 0xd0e2ac803e8683 0x22ec1abc0310275 0xd4c52c438190ba))))) (q (q (q (q (w 0x1f042888557007e 0xe0416785610a06 0x17602e8ac28703 0x1ef21c0c9570701) (w 0x13da1cdc7bb0986 0x116c23486bf01ca 0x15fc57989fb0262 0x1efc53f87c90312)) (q (w 0xc641cd843f05b6 0xbc437080f30f96 0x1a6416189a302de 0x1cdc47c858c8263) (w 0x15843de8511094a 0x1f2c37080f30262 0xc6434c876d0f86 0xb0c4d1816f05e2))) (q (q (w 0x14bc11c889a8263 0x19642c6857d0e7a 0x10d430e890b0bd6 0x1fb437380ff094a) (w 0x226c39c42398fba 0x1b043e9858d0606 0x196c23484610bd6 0x6242bf881d13f6)) (q (w 0x185c45b843485b7 0xb6c2bc86e50caa 0x8e453f80690afe 0xc140bd83508473) (w 0xe962a887da85b7 0x5bc17883190472 0xb0c16d80691346 0x1dfc2bf84108473)))) (q (q (q (w 0x1dcc36d87710ede 0x268c0b782f10472 0x8e616182db00d2 0x1a74343857f130d) (w 0x8e4355869f0d22 0x110c28782db00d2 0xbc409888910892 0x4c616189a302de)) (q (w 0x2644448844301d5 0x44003870912c6 0xe0401f82c30262 0x1784134841e81d7) (w 0xb5c12883a711ae 0x21d443b834f06a2 0x4c628782cd0526 0xc2c11cc55300d1))) (q (q (w 0x1f3424c893f0d82 0xd34498867484a3 0x145c18c86e30b4a 0x3ec2bf83bd130e) (w 0x27040f242698932 0x1f34128826900d2 0xae4418896884a3 0x1dbc12887da84d3)) (q (w 0x94609885590e72 0x107401688ef117d 0x3ec24c88f885af 0x23bc0148656869b) (w 0x110c287836f167a 0x18f41a689f48757 0xa6c1d587750fee 0x143c16b8557069b))))))) (w 0xf2e075813104a2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,16913277052),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1261025489527685125),(13,10920940888539839766533),(15,16979599447),(19,108313439338637),(21,70126147101307335622434980),(22,11073994836),(24,16979255381),(25,232759023920552554471440326663),(26,170157302114651187086601204246794580754457),(27,138550613057660),(30,13826056343),(31,1474612),(33,31133308234798268361678855),(34,14647043593583743614985),(35,10330415394599735599109),(42,446467747392665424327541270107945043017732),(46,65289410679057909711839367),(48,455610297135174791814160039952),(49,2596405950115504678759645254516744),(52,16913170556),(55,574473095154568256077478568134),(59,129757943161039),(60,257511174986999934456344789009),(61,38689205310399632579805216),(63,89464311009554755215458329),(64,626464157218677831915835392145),(67,702645111599407137),(68,1013431976647188637),(69,1135023664128901252),(72,10367646700002570002464),(73,106390194929461736971173917),(76,303566435420301727351683638885278209376392),(77,138546787311701),(79,7563957791726800871560),(80,2029313002487754702856),(81,117111478747305),(82,28412155085388391460806675),(83,4722803382616873754649),(84,106390194929471083222999072),(85,67),(86,954843394345042045),(89,15089733919008555704326),(90,9335065933273478979741),(93,12987219467007903367200),(94,1139527816666136604),(95,1139531664151920802),(97,11693172877610000905670306062252329008024235802649),(98,96718788507646093580116000),(99,886471458323293278057397870624),(102,138554102480949),(103,125359358738485),(106,55616491367525793297211525),(109,3468379716618840866835),(110,8302030245798761267240),(112,9335047913926496157736),(113,14647012062339038109700),(117,106113610088500),(122,1013428677710028960),(124,9335079439123485098071),(131,139102449238040),(132,68009198625297191075578015),(133,2109531543377772571254735434293256),(141,2596405940442917323033768846565384),(142,2596388618048186468677241691906068),(144,6936804533563372609689),(145,38387232159441056772317225),(146,4705996928519433412526169365127304),(152,110513871986848),(153,3800421132487614603286),(154,1139536614907093149),(155,3210012722241076404244),(156,16912449632),(157,16912146517),(158,11678310537),(159,792320315454780923693266034717),(160,1139534415682822360),(161,115457101809195093984813111),(162,127557644591257),(163,38388006895679900658098201),(164,125357210992693),(166,96718788354523707256053781),(167,102266259734690),(170,38690312164585298844901417),(171,316950431387276292734308319254),(172,1139529467276009625),(173,127556839186585),(174,316951037326110288924216057881),(177,102266460979345),(179,15301263413),(180,76170886951906917381406919),(182,139102449369128),(183,7121298997548305105056),(184,9334921801041160978591),(185,127558449897625),(186,3468379737512246435871),(187,314474552489409746191140593681),(188,564565947324812474808181899412),(189,9334921797192333533346),(191,18740379485502393303613460),(195,9335065917328211591321),(197,711654512695975969),(199,11843386225899334131744),(202,96718788498638893922623505),(220,92919873872017),(222,7121289990348714778769),(225,1013430876934185105),(230,2535558721303479567159450054754309),(231,4612122911576070422557),(232,3800421132487614603289),(233,1013430876934627488),(234,959372835650035865),(237,11363433064927097757716),(238,1139527267379757141),(239,421971238626495623837783361260723659489286),(241,8412530502476195242009),(242,125358553333813),(243,6004316231099598000573751083728900),(245,711652309847171095),(248,9334921795537428201513),(249,1044961021927006341),(250,810742502202318980),(251,1026915284316102788),(252,8560158544446459527332),(253,1026919682631049348),(255,84628386433217747979804692),(257,2109551357672841624852033526038545),(261,3837386685925652897799),(262,9335079445721897410760),(264,11678310534),(266,119688342092277903713206338),(271,15302557782),(273,986407079945412756),(274,576945347090409416261014593684),(278,13490266265),(281,32038895664264827462058000),(284,16913170485),(285,8301994210404135673992),(287,990910679572979859),(288,316941969976585257892931043360),(289,12886237208),(290,2535563670948496279326200072478766),(291,8302007725051375820960),(294,1139534415615606868),(295,15570673829),(296,64080484899975673021898777),(297,1139534413736353945),(300,4095636594410358423596),(304,1135030266232430748),(305,129757942767783),(306,702645110525304853),(308,240186663787266908100151656465),(311,18135842811238431282331656),(320,869296994543485073),(321,1139536612759576738),(322,869298643609600052),(323,76472859994754359093379231),(325,139103321694310),(326,1139534415615606870),(327,139101174472756),(328,65289853261284844677865524),(331,1062977070777663656),(335,106390195055573521922596896),(343,574473397238435683150463410340),(344,711616023815725079),(345,316932297389270077608584019990),(347,316938946591989954306904424473),(350,21103644591356310488466182758950354988),(354,316951037510582242057031966761),(357,9298118379386046562428),(363,1044952225028227125),(364,1139530017032077461),(365,9334921797192333410464),(367,14905446628856040955950),(370,6198808639032118452264),(376,869299742987010207),(377,10957937967175269867545),(378,623985859989565726193150074973),(379,9298113844446847803421),(383,586853704731351957705168593062),(387,8412706206641256824964),(390,851279847053607069),(393,1139514621251829917),(394,1026900988382969909),(395,119688342114800850189107244),(399,13208337187766832390185),(405,1139531116745236680),(407,60450940024156627608608793),(408,869295894025199773),(410,1139536065151541448),(411,38386604821521011883319304),(412,139103590686933),(414,316941969902775761950352859161),(416,314466088827968230330042884118),(417,1474645),(419,70125741290952663082532997),(422,35394772568089959386265324957953499161),(425,117110136438937),(426,30527775260712291088408584),(427,712789),(428,887298196832829572),(429,896305396087570564),(431,10330505479785952739345),(432,626466576952128180761667248308),(433,4058752127208505663561),(434,495214402909391050617557360665),(435,106390194929471083290042385),(436,14130777965446639697951),(438,38690312137559852588654617),(443,954875284611965060),(444,1026932878649892996),(445,1026937276696404100),(446,1026937276964839556),(448,12953264200),(450,3468379739159299039239),(451,139103590580424),(454,71939277558301698305409158),(455,13826056326),(457,96718788228421268288020505),(458,139101643382856),(461,14228717640),(462,119860593524862),(464,125909182521528),(465,1139534415614607388),(466,14228111485),(469,1031441426146558120),(470,1139538262832316561),(474,15053020595190753755202),(476,923326993851793540),(477,96718788372538105765789725),(478,4722938491703528972310),(479,932334193106534532),(481,15089914069593136472110),(482,986377388634980484),(483,68916630936333955546546329),(484,1139534415078359193),(485,497710232366914276951626948633),(486,2515281262251981731508037960089628),(488,1026935627428962436),(490,9298230997419579277484),(495,84628017354219986402648089),(496,16912138293),(499,8560262138234817020038),(500,2150158270771006118240176891420676),(505,130855373971601),(506,125355600289832),(507,138551887462453),(512,1139516820946182196),(517,70925010264129),(522,10330415388002196004872),(525,38388006882169101775986713),(531,125359158239381),(537,14905446628856040898589),(539,567501386703773721),(549,31435871731111196889522201),(554,1010196854899879905402200621122),(565,1013430326641549469),(576,8302021240249243664543),(580,139101979771037),(582,8117540287059971874949),(583,8412674674295496188036),(586,13023977846617617973310),(592,12618144960200965808201),(593,1031440876323643561),(599,13245334249908581220383),(601,1967626492090101596012872405868561),(603,106393183441624262893076512),(609,109957001945160),(610,8052809885368284702762095335383058),(614,9298230997419579539653),(618,21270224056100978138143382098443239432),(619,139103322153144),(620,1139529465934028968),(621,8597155632979574562964),(622,10330613570575056158737),(626,139103590449315),(631,38387195238940657437827097),(632,14130701413602044862537),(633,1013430876934627487),(654,103367843486942513972305945),(655,1139534415078629529),(657,539065757831043960501898676989326791016477),(660,38386973832958183657938969),(661,761166618121920597),(662,1135037413527748780),(666,14093889002892302229583),(667,13208332683068834390054),(669,16040706222),(672,1387199398966370324),(676,10330361346456203501573),(685,1013430876733251744),(686,69274131832857),(695,1139538264443265237),(697,14295572633),(698,15089828501747556081668),(707,1751936540138848260),(709,38688024583653881769361430),(711,1139527808008503324),(712,1823994134176776196),(713,1842008532686258180),(714,129757943210053),(715,1544805049455853630),(716,10330469431197724491796),(718,3547445),(720,65288783476248604302254213),(721,106390195064580722116526109),(724,3449113),(726,3514649),(727,3547417),(728,3416349),(729,227796987155988978232581062668),(730,1139532216055480416),(731,123709353992393),(732,9335079442972648472761),(734,38388006954235494054682697),(736,3449129),(737,3481897),(739,15975497418159247663142),(740,125908377215139),(741,1783483730447679532),(742,38688836253903923871735833),(743,1842030525603495980),(744,1139542110049312935),(747,567493688914419737),(748,101709120864280),(751,99135717629532080812924953),(752,106114214822024),(754,1139536613699035293),(755,9334921797191997907104),(757,3547447),(762,3547457),(763,14942340130748496445506),(766,3449161),(767,3481929),(768,12618036865012607426579),(769,106390195055573523063087129),(770,1135012671898640540),(771,14610298737421724516418),(772,1026900988382969956),(773,900800198816596040),(774,954843394345042004),(775,16980279350),(777,96718788228411921164140573),(779,3449175),(781,13023977812529536008224),(784,864771401797632064),(786,139103523471460),(788,3514721),(789,1134987379439861884),(792,14905541226988472623148),(794,8215069157966257656968425051930630),(795,3481959),(796,4649043425170081259545),(799,123151745474645),(800,80273342496894),(801,869295894897680544),(802,1013431976446255264),(803,15301525589),(804,80273342496854),(805,80273342496822),(806,3416445),(807,3468379716618840883220),(808,316951037510537185169835950112),(809,139103590588573),(811,1031432078888337540),(817,1013419877589385268),(818,4685909879623765975069),(823,119311306506264),(824,14093884498192089227295),(825,4686035998006323879967),(829,702645111263600673),(831,316951037510406578031393218585),(842,1139534415280120004),(843,684627416702812184),(851,1265581318641999894),(855,127558449701017),(856,6490928195455880534204174505009200),(861,1335320),(862,80273342496870),(869,1139516821281841314),(870,76170591758968490332553369),(873,584377823656697551770657038472),(879,1860056471602651158),(886,9334921795542260662431),(889,5756032705080064180249),(891,626465669925704055467770585257),(897,119309629563028),(898,1008886589873487968),(899,4685909891719199383590),(903,118761551700173),(905,117110136406169),(908,1026900988382969941),(911,108202661339699891323461673),(914,38690312196115996344827942),(935,3210026233039891406868),(949,1860034479222349855),(960,65289853509024612403519621),(961,28412966809682178847457300),(969,316932297389292586809755336712),(972,586853704731496090487578239174),(974,981901280825409620),(977,572004986129932319),(979,8302007721203017785480),(982,15100879001),(984,1139536614907257008),(985,8818588621107931717828),(986,959367887847760005),(1003,981897982156275784),(1016,123709957939360),(1020,8302016732800721944648),(1025,14227783733),(1029,2150098845719558013830939430526982),(1031,127557644394649),(1033,15301525557),(1035,2892057),(1036,10367646683509694365728),(1037,8560262142083443753095),(1038,14093884498192760234015),(1039,28412966809682178847457288),(1041,14093884498192558989367),(1042,9298230997419579539660),(1043,3383639),(1046,671105619348324376),(1047,3383607),(1049,76472970819351584565723336),(1050,2287643980713353723924),(1051,38386530966984125631946777),(1052,864776896871931929),(1053,255041944922837301300241268744),(1054,154487692648470),(1058,3383679),(1059,4685909891719199383574),(1061,8560298173079418765464),(1062,972894630990749829),(1063,10330568516987066195975),(1065,139104126533718),(1067,99135754586070623149301765),(1071,119302649348120),(1072,119303454654488),(1073,990910679572979865),(1074,959372835650085017),(1075,16980418780),(1076,869283245211238424),(1078,139102986444981),(1079,316941969976562748141802356758),(1080,139102986395829),(1081,7121289990347775279263),(1082,1044941228771451043),(1083,118760746188969),(1084,9335052420825128099997),(1085,139103792046276),(1086,70124671222156655263531144),(1087,38689205319407381590360096),(1088,12618144956902162227225),(1090,101715093651496),(1092,118760746164393),(1094,139103321915555),(1095,2629943),(1096,14497161400),(1097,689132662241525788),(1099,10330505479785952755729),(1100,7969952819276588228756),(1102,139103590318248),(1103,6198795141428650868776),(1104,139103590645948),(1107,7121289990347775271057),(1108,262470492037476332793191841836),(1109,106115490029716),(1110,16980344893),(1111,16979304509),(1112,38388006751549868503990294),(1113,8194885800190729672730779431804960),(1114,1139529467276009620),(1115,86867257270295),(1116,3416373),(1118,139102516584605),(1119,15301853237),(1120,1139527816062607517),(1122,11843246591219194896409),(1123,3383655),(1124,1139541563179573456),(1125,139103322153148),(1126,539065757831043960501898758054120083685405),(1127,139103321890973),(1128,16040648878),(1130,38689205319407381590048790),(1132,1139516821281816738),(1133,255041944922882352690147565590),(1135,125354527137816),(1136,954864831465685016),(1137,101708449873944),(1138,138548666081304),(1139,1396185707835744294),(1140,38690311993429820635922464),(1141,1139514621721690274),(1143,1044961021927170212),(1144,8560262144832491298952),(1146,125354526547992),(1150,2596405950115430860254854288506888),(1151,2596405950115504647231149126713352),(1152,58337681387915715420618897),(1153,900803498021822473),(1155,101166882300067),(1157,3514711),(1160,4722938491703730298918),(1161,116558433525784),(1162,127555160891473),(1163,116558434115608),(1164,316941969976585257893065359392),(1165,7859141737249185743005),(1166,12655042948649678766112),(1167,1062977069368598703),(1168,3468379737511575207961),(1169,7121271974299998347409),(1171,1787965337157812228),(1172,869298094524981415),(1175,16912130102),(1177,981897982155882520),(1180,648587622084124745),(1182,702591232240721941),(1183,29319919505384022590332953),(1184,139103792046244),(1185,1589827299619561545),(1186,101167217877140),(1187,2695449),(1188,119860593524838),(1189,756683907134595081),(1190,18740379517029239962648584),(1191,1265568126448885833),(1193,106390194929471082819985425),(1195,13490462873),(1196,139103322153108),(1197,869299194305093801),(1199,725166955476254736),(1200,96718788498638895331934237),(1202,8707908163813372534997),(1203,14295834808),(1204,84628386433217748785111057),(1205,15301656629),(1206,127558718431395),(1207,124524082349792960683679769),(1208,1335350),(1209,316932297315451567319388700680),(1210,10330505466592283009046),(1211,125358553669716),(1212,123708548587689),(1214,316950431387276290535150845974),(1215,138553766936629),(1216,92365487071272),(1219,576530577130709023),(1221,14228103222),(1222,14228111413),(1224,101167217795220),(1227,89464347903039054343880729),(1228,103367843513964111937658905),(1229,7969822190145161560087),(1230,1071980419862626473),(1231,1139538263033618577),(1234,314470321470415540720478142508),(1235,8560302678878136598664),(1236,15101141176),(1237,1396185707164459033),(1239,9335065929974206242976),(1246,725163654659670032),(1247,1860096054491144230),(1248,16980418748),(1249,972894630655205529),(1253,102266461036706),(1254,14942159953224739758086),(1256,1139534415280119956),(1257,13490389145),(1261,1134992874849968189),(1262,9298059818841827450941),(1265,14093889002891228200991),(1267,38388006751549868504039456),(1268,1860043277261791305),(1269,1139531663682060445),(1270,1013431976714739913),(1271,7822131125818600448055),(1272,14093889002891899527230),(1277,38690312137563702892675104),(1278,1396149973036507155),(1280,990910679572979869),(1282,1540282755445891091),(1285,869283249304879120),(1288,38690312124036959078678560),(1289,1720445434922934319),(1293,168797668150216573936684183442075429158916),(1295,1720445434923409502),(1297,108312969494662),(1298,99135754568056224505602065),(1299,9335079425378516115624),(1303,1013430876330262687),(1304,7637744768021773295756),(1305,119860593524822),(1307,14130782456952109105184),(1308,557139516568430229037910319158),(1309,15237587135461690187831),(1312,227053312335894),(1313,316941969976531196553111699464),(1316,16980082781),(1320,1720506457886023774),(1321,38385424085766964454301704),(1322,11474446839726003904543),(1323,38388006895662306659917849),(1326,8412688192242478907524),(1328,60453412252705752692801552),(1329,129757741613220),(1330,127557308375089),(1332,131405666918574),(1333,1396185707835744278),(1336,122408425186410819356295234),(1337,64080189711549641022226448),(1339,139101106511936),(1342,11437553330685045162015),(1343,10603995231),(1344,1134987379439861861),(1345,1860056469454905366),(1346,8264843959344669401113),(1348,8560262138234951311495),(1350,574473094970082798742581878982),(1351,1445712111543705673),(1352,2596403464562838815329111993745430),(1359,7674633752569565028492),(1361,1950128462002315302),(1363,10330469432297236119560),(1364,14227906646),(1366,1067478469435760772),(1367,106390194929471082819952657),(1368,14966907014),(1369,65289410679069454651039877),(1370,6198822165229935296552),(1371,9335065929974743072916),(1372,1026929028479910053),(1375,31435871731111196889497625),(1378,15369699512),(1380,67797767510155885076452265701939888160),(1382,139102516682909),(1383,33249297426092078395867158),(1384,1026913079789002789),(1385,1031445275444158665),(1386,1031448024491663561),(1387,1049433282452955268),(1388,1062977070509400240),(1390,16980418621),(1394,1540300898059345942),(1396,314467903397401870129397424169),(1398,9298059812248247607377),(1402,31133566520765789206003734),(1405,11437553330685716389913),(1408,4543636123376521765599565998006296),(1411,14497022121),(1413,31133418915280303409061913),(1414,38689205310397432080031775),(1416,117111143178393),(1418,139103590228132),(1426,1337638912679927846),(1427,139104060448981),(1428,8560118009301034123397),(1429,954848886466486293),(1432,864795044384989340),(1434,4685909891719199383577),(1437,139103590424757),(1438,1031443076219478164),(1441,139101106339892),(1445,123708548489385),(1447,4685864854621132136473),(1449,55617266207344130883035289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4e2bf801f0e8d 0x9441d583cb07e9 0x204c075829b0262 0x4c414d82510756) (w 0x3ec134425181d6 0xf2e2a980ea84d3 0xc2c3de85290d7d 0x1f2c166829306a2)) (q (w 0x15341f587d687b7 0x148423984830a8a 0x3e428188670506 0xf8e38484c30f76) (w 0x1f241ed83ed8f7a 0x944075876d0796 0xf2e2ac80ea84a3 0x1a841e583ab0d35))) (q (q (w 0x1a6409880eb0536 0x3ac2ab838104a2 0x2ac401d89a684a3 0x1f3a01dc413048e) (w 0xb3458342478ab2 0x1f2c28782d68797 0x101e2a9800487b7 0x11ec203440f935e)) (q (w 0x112420984d10823 0xec44e8a8c883f 0x143c14d841f080e 0x1fc420984490262) (w 0x91a207c449081e 0xa6c2ab87eb0756 0x107e31f87ce848f 0x944098840f048d)))) (q (q (q (w 0x10fc1cd413181d6 0xf2c1f183f6848f 0x94409887bf048e 0x3ae09887bd01d6) (w 0x219c1c3852112c9 0x155c3e085530f92 0x4c616685110ac2 0x1f22123ca551355)) (q (w 0x4c6098855307da 0x155c3f5834d0fbd 0xf7a128c50f05ae 0x1cbc35983d31032) (w 0x94439e873b1302 0x15b4566845b08f6 0x7944b3834505ae 0x2274287817d0ab2))) (q (q (w 0x156439c42518536 0xd362a887ce85af 0x94414d83ab0471 0x25fa11cc0eb0262) (w 0x3ac12882390aa6 0x69c37242398262 0x1dc43e686c3106e 0x29a42a2425182fa)) (q (w 0x7ec2f043ab8a9a 0x16ca1e5c00300be 0x19dc2e5846300fa 0x38c3f187cd0fba) (w 0xad415c83df0652 0x17542ee882f0b5a 0x1b0203ec0b9053a 0x5c03e82510062))))) (q (q (q (q (w 0xe9c2f081d903f6 0xb7418583f30a96 0x84412d892904d6 0xbfc29381fd0796) (w 0x25e4287829b02fa 0x28c30788770526 0xe9c3694017859a 0x1f6149854d0756)) (q (w 0x2ac03e8521002d 0x143c075855300d2 0x8e416688770146 0xc43ed40178262) (w 0x5c4c642118fd2 0x4c411c82cd0146 0x1a644b38912802f 0x1aa44e088f48263))) (q (q (w 0x3ac09883450aa6 0x4ea00bc381002e 0x259c34e869b020e 0x1a2098c2c30d32) (w 0xb0c4b3813b8aa2 0xc0c17a88d48473 0x94624c80690afe 0x1ce44b4881d1415)) (q (w 0x7bc2d786590d82 0x1f4430e890b08d2 0x5f42a78ae511aa 0xa9c24c857f01f6) (w 0x1dbc3e780fb04a2 0x26a40be81310472 0xe94161896700d2 0x8e6161896700d2)))) (q (q (q (w 0x1f3c128c49911a9 0x7c22d80fb0fb6 0x8e4436860f0062 0x4c416189671352) (w 0x94211cc17d007e 0x9ae182801f1492 0x15fc0d389870dc1 0x5f407d826b0f92)) (q (w 0x23520d3c43f0f7e 0x15fc0d386bf08d2 0x5f407d826b0f92 0x1db421f87bf0932) (w 0x6d413487be834f 0x240a134c6e114c2 0x295c52987bf038e 0x8143e4817d04d2))) (q (q (w 0x1db4288873709b2 0xb0c3e181310ac2 0x69c1ab87ba838f 0x8e43e58131038e) (w 0x5c01f838101d6 0x1f340f8813a8263 0x1c44376813a834f 0x9b429d41c78f9a)) (q (w 0x72c24583f30782 0x14944ad82a902c2 0x1544034830510da 0x69c39d807d038e) (w 0x22444d487cd0fba 0x4c43de850f12ce 0xe0400b803f0586 0x129c044401781d6)))))) (q (q (q (q (q (w 0x2261c583a880fb 0xfa075c3dd0a59 0xdc35441318aa6 0x118423486c082c3) (w 0x31416f88b2834f 0x72e2a88738838f 0x4e20f8c0310fb9 0x247421c42398aa6)) (q (w 0x9ae50284c484d3 0x173a136c4990efd 0xc436142df85da 0x78c01f42f58d82) (w 0xbfe2a8897683c7 0x290a182c54f0ee9 0x153c39f438b809e 0xeae2a7878c874f))) (q (q (w 0xab21e0c5510f99 0x111c21543cb81a6 0xf76249843487a7 0xcfa1efc0fb0b31) (w 0x19342f985650496 0x92e17685a70b5a 0x4c20abc31b02ad 0x7c43e742ed858e)) (q (w 0xaa6154803e83e3 0x127c196818513f5 0xc407c87d087c7 0xfce24386c287db) (w 0xac21fbc5510f0d 0xb943a342b181f6 0xbbc4f342e58e62 0x67c128440f8322)))) (q (q (q (w 0x15543e7425181f6 0x15443a3443b8fd6 0x114e0798aa68883 0x1ce222bca770f0d) (w 0x15fc1b644598aaa 0x124c22f88d486db 0x16940a6811288c7 0x11c60a387cc88df)) (q (w 0x1f3423cc4430f79 0x122e24a84b488ff 0x45223fc55908fd 0x1e12249c5e90b5a) (w 0x257c3564495802e 0x464079804f1416 0x3ce199817d0226 0x127e248817d0c9d))) (q (q (w 0x1eea252c2c7007d 0x14ea1cac4d7072a 0x89c0e4899d0952 0x2cc4558823b00e2) (w 0x15b42ad815f0016 0xdf2038c47b0856 0x15a443389a70a4a 0xe3c25f800300be)) (q (w 0x1c437b83ef0076 0x22244d485110f5a 0x222401f84070892 0x4c201dc0170892) (w 0x2b62038c4491112 0x234413382350a5a 0x57e2098a8d104a 0x4e423d83390b71))))) (q (q (q (q (w 0x29ac2f5865b1046 0x2c1c3de876d01f6 0x1f2c24884ad087e 0xec3c287ad0d32) (w 0xb1c1a14227802e 0x15440024235960e 0xec113839a8477 0x16040ae876c8077)) (q (w 0x1f1400b87850a56 0x1425688610f86 0x10fc3dd87bd0062 0x1eec11a815d8f96) (w 0x132438787f8844f 0xbb409c847b0282 0x89c0ae803b095a 0x41a0a0c15d160e))) (q (q (w 0x8ec34d415d8d5e 0x132401f841102ba 0xec3d684131112 0x5760a085150892) (w 0x5042248515134d 0x112411a87da844f 0x5a41ce423b8282 0x1e9c4f6846d08f6)) (q (w 0xdbc22485150826 0xec113823b06d6 0x112411a41698282 0x34c15542278282) (w 0x2b543ff4235858e 0x154c09c855708f6 0x1f6c0168235007e 0x1ac02f8641044e)))) (q (q (q (w 0x17e0a084ad02d2 0x1ae191858112f9 0x7c1d182e7056d 0xc8c07d806b0272) (w 0x104c0be84c90ede 0x12b45a5803f0fe2 0x1f344bc87870892 0x5740a0803b044e)) (q (w 0x644379405f80be 0x1c40a0406b9162 0x4e423d89ec80e3 0xec256805f00e2) (w 0x113c216403b8282 0x154c44f405f86de 0x17e39c805f00e3 0x140b6865301f1))) (q (q (w 0x266448586590ce2 0x1d1a0a0c7370e82 0xc0c01f415d8aa6 0x89e161803e82d3) (w 0x9a211dc503052d 0x26041c180fb0326 0x51439d872f0d1a 0xa5e00b87410a06)) (q (w 0x1cfa098c2c30261 0x1d242bf854f052e 0x1acc39e81cb08d2 0xe4407c873a852f) (w 0x116400b84d30e8e 0xfac0708386856f 0x1484141854d0a8a 0xadc39f850310ce))))))) (q (q (q (q (q (q (w 0x5c1c886f50e8e 0x1b5c09883308507 0x1bd4397873b130e 0xa5c39e87490afe) (w 0x219c1b041318506 0xb5c161843f08f6 0x574161803f0262 0xe9a141c2c3007e)) (q (w 0x135c3a3843f158a 0x1102098c1310506 0x4c40b6c73902da 0xa0e1a9803e8263) (w 0x2bc44f81ff0d19 0xd3c365834a852f 0xb0e072803e856f 0x1cc42b182e505d2))) (q (q (w 0x1d1c2c08748858f 0x4c4398873b003e 0x16a40ff872e85af 0x180a0ffc73b0be2) (w 0x92c454862d092e 0xc6c14b84630b5e 0xcfc12e872f01f6 0x19ec23481ff0676)) (q (w 0x227c072868d0d66 0x1d0c39980af058e 0x1cec098873105ae 0x1cba0ffc03f083a) (w 0x117403d424b81f6 0x97624b80a880f7 0x1cc416b8b0d0e5d 0xd5c39d42978262)))) (q (q (q (w 0x35e06b803e8607 0x1c63a3844100e1 0x54c25d83cf03fd 0x67c16b84690aa6) (w 0xc0c39c82c70e62 0x169c2d88131015e 0x39435985af0c5a 0xc0c39c8553007e)) (q (w 0x394125811281cb 0x1cc40cf80af0e76 0x1d1c038868d0262 0x1a342a9828280e3) (w 0xe0c16b887e81cb 0xa5a0a9c7410e6e 0x17c1e341ff88c2 0x22141e9845b02a6))) (q (q (w 0x126c0988731031a 0x17e0ff8739007e 0x29c23480350e5d 0xb5c399805f0d1a) (w 0x154c0988731031a 0x106c39740358dae 0x1cc43a4898100bf 0xf4c346873b0262)) (q (w 0x118439c845b00e2 0x13bc3a440a78e8e 0x4a42d08ab482a7 0x111c0ae803f110a) (w 0x1d1c038873b006a 0x1a340d0866702fa 0x72c0988731033e 0x260446a40358e8e))))) (q (q (q (q (w 0x1cec125873b05ae 0x1a341a981ca80e3 0xd42a9803f00e2 0xfa01ac747014e) (w 0xb0401f40719676 0x20c54f8312814f 0x28bc235879d0912 0xe8c0d9870d0832)) (q (w 0x7a401f40838296 0x72e164803e82bb 0xfa0f4c2a7007d 0xc0401f41ff8556) (w 0x37e06f803e852f 0x3a2153c2ad007d 0x32c01f40e98536 0x34e069803e8197))) (q (q (w 0xfa150c2a1007d 0xa8c01f40e781ce 0xaae15f803e8547 0xfa0f6c1ed007d) (w 0xbf401f42ad85f6 0x7be0f7803e857f 0x7d2160c29b05a5 0xa6c0fd41f58536)) (q (w 0xa96152803e83f7 0xfa163c311007d 0x218c01f42c9861e 0xbee186803e85a7) (w 0xfa17ec9c3007d 0x23ac01f4301928a 0xc36480803e8607 0xfa187c84d007d)))) (q (q (q (w 0x174401f431190da 0xc6e48d803e8627 0xfa1a1ca73007d 0x289c01f43539246) (w 0xe76559803e8737 0xfa1d3c8ab007d 0x1ed401f43c7919e 0x5e60bc803e879f)) (q (w 0xfa1f5c703007d 0x1c4c01f4135826a 0x101e432803e87df 0xfa208c8bd007d) (w 0x2d4c01f441b9322 0xae015803e8883 0xfa22cc4a3007d 0x94c01f445d9182))) (q (q (w 0x56e0ad803e84a7 0xfa230c29b1139 0x2fc01f446389b2 0xd8614d8360817f) (w 0xfa235c6ed007d 0x21c401f446d90fa 0x7ce0f9803e8913 0x195a084c109007d)) (q (w 0x75401f44a38536 0x123e247803e83ab 0xfa11fc23f007d 0x7e401f44a79622) (w 0x2e14d800a83f3 0xfa01bc037007d 0xb6c01f416182c2 0x61e0c3803e85b7)))))) (q (q (q (q (q (w 0xfa0b7c16f007d 0xf2c01f42af855e 0xb2e165803e8797 0xfa0bdc17b007d) (w 0x280401f41218242 0xfe11a803e8957 0x1f6a11ac29b0475 0x13c20a423b930e)) (q (w 0x155c53187de8537 0xb7414e81d90ace 0x289416a8232882b 0x17fc0a882b50436) (w 0x16ac2d8882f0b86 0x14c08c85a70b4a 0xd741b787bd09fe 0x11ec3ee8193082a))) (q (q (w 0x23642ac825b0f9a 0x81438887e305ba 0x1b0c0ed845b0fc2 0x43413285570fbe) (w 0x1cec11383330ee2 0x27043ef4151859a 0x89c119c55703b7 0x5a0a8c15104b7)) (q (w 0xc2c12d42d580fe 0x155c43387de882b 0x30413287cd090e 0x5460a88866897b) (w 0xb562ed85c305a9 0x54212dc2dd04b5 0x155c45c87df082a 0xa720a8c2270bc6)))) (q (q (q (w 0x43420a826504b6 0x1fa415a832903be 0x3dc3d087e301de 0x81411381510572) (w 0x1dc43f082cd0e76 0x3bc07b81df05aa 0x54415a82b90652 0x89c3d087e30fd2)) (q (w 0xb3439d8771040a 0x54611383e10fc2 0x1f7a0efc4930571 0x155c3f3825b88c2) (w 0xb5610982b98aa6 0x93c1378add03f5 0x8a4594804103b2 0x214c1314329845e))) (q (q (w 0xc641a488d90aae 0xa6c2d2882f056a 0x7f42f381b10cee 0xa1c3ee81930652) (w 0xa4c38885530fce 0xb5439d851102a2 0x43413286c30f7a 0xac4196817e84c7)) (q (w 0x1b0c13282630dca 0x4920bfc7e9021a 0x52c08a80f30082 0x1f9c12387dc81e7) (w 0x3043e68acd087e 0x26ac2f485ad01e6 0xa4c37282b10ac2 0x5fc39d83310a22))))) (q (q (q (q (w 0x1c4400b839105aa 0x1582060c7e902a2 0xc437240f38b72 0xc43f041158dc6) (w 0xab415341258fa6 0x91e17182de82ff 0x9aa131c20513cd 0x17b42f888270b52)) (q (w 0xeec309863084d7 0x6642fb860704d6 0x119c22f84990b06 0x249c4e680da84d7) (w 0xc7431885cb109e 0xeec30980c50a92 0x664135818f0122 0x36a0c7c4990b06))) (q (q (w 0x9e426a40b18162 0x1eec38f83ec81b7 0x72c3e689a9158a 0x9ae3d68739089a) (w 0xa6e3d6846103c9 0x1e1c31d8aa30fb5 0x81414d818704d6 0x61e38687ad0e72)) (q (w 0x1c344c3846b0dc5 0x4841a8426b803e 0x26a090c28f0556 0x2bc0ff409b8062) (w 0xad6173858a8537 0x10b4014825703e9 0x1f9a014c4e309be 0xb5617482e707e6)))) (q (q (q (w 0xb7e0a882cf0d39 0x21ca171c505068d 0x7fa0b8c2b702e2 0x113456242b78396) (w 0xca61418aa885d3 0xcb640987df0f5a 0xf821a3c3230e49 0xcb417481cb08c2)) (q (w 0x136c15b432d8f5a 0x19bc06f880f07db 0x154c1e0822d021a 0x107422781dc8783) (w 0xf043f382d1160e 0x7742b987cc83bb 0xe1c337856083bb 0x155c12d43c18a06))) (q (q (w 0xaf212dc3e103ba 0x160c1dd80c50c26 0xca43ef42bd8332 0x274c08683c103ba) (w 0xca63f3825b0396 0x15440ee82830f99 0xaa20eec32904b6 0x42212dc2c701ae)) (q (w 0xb543c44109836a 0xbf41168028836b 0x8b61b78505088a 0x23bc051c2210145) (w 0x2cf401080750a0a 0xdbc1d783a9082e 0x152a110c505045a 0x2cf2163c4cf012e)))))))) (q (q (q (q (q (q (q (w 0xec01440218042 0xa6282836f0722 0xfc401488c904c1 0x8841f3838f073e) (w 0x2cf2014c50506de 0x10a411680290016 0x100c044400b86de 0x28c03a4029801e)) (q (w 0xebc1d488ef082e 0x172459e80d106b6 0x121423a8029045a 0xdbc282800b15a6) (w 0x22401082e28113 0xdbc0058ad308ea 0xa4206881a8017 0x22dc15887708043))) (q (q (w 0x23bc15189668053 0x2e282800b167a 0x2a044c91f0605 0x14e42a3400b8886) (w 0x3461ff83668147 0xd7a110c0df07a5 0xd740578397128e 0x252c1c184290856)) (q (w 0xfe439b868d0cce 0x13244f681af0366 0x4c439887410996 0x1cba151c43f0e76) (w 0x6cc346824b00d6 0x11f420284cf035e 0x4c439882a301ba 0xa8a035c43f0e76)))) (q (q (q (w 0x4c403582e508fa 0xa8a035c7490ac6 0x1ae035800508f6 0x10640e481410e91) (w 0x1cc408689ed0992 0x1b5c21f873b0262 0x3fc15a40dd80d6 0x6ec359872f0642)) (q (w 0x5f406e868d0442 0x1cec098873105ae 0x10fc265806b0dae 0x19c41938a3681bb) (w 0xb940c1874901ff 0x11ec23e87470d66 0xb5c03586d701ba 0x1ae39d81310e62))) (q (q (w 0x3e206ec4ef0e5d 0x3743a041418a06 0x37609887310e76 0x1a34141846107e9) (w 0x1cf401a874901ba 0x54c3a0403580d6 0x1ae39d81310e62 0xb042b682a112b1)) (q (w 0x1ac39e84d708f6 0x1ae34681310e5e 0x1484433807701c1 0xa0a03bc0350a06) (w 0x1dc39f806b0aae 0x4c402f873080d7 0x1d1c01a84910e76 0x1d1c072874900d6))))) (q (q (q (q (w 0x4fa01ac16d00d6 0xc4196405f918a 0x1de0c387d280d7 0x5a06ec06b0a3e) (w 0xd1426b40e18722 0x20cc23d81d31142 0x39621f83b701c2 0x1ac03b41319226)) (q (w 0x452035c0e50262 0xa1c3ed8077930e 0x7c01881d1006a 0x3841ca888d0182) (w 0x1eea098c06b01ca 0xc401a815383a2 0x38409882df059a 0x1f4a035c06b01ca))) (q (q (w 0x1ae072806b0ab2 0x1f4c0c381d1020d 0x3e2072c0310f76 0xc412680e510ce) (w 0x30434e4131806a 0x384098816d865a 0x1dc108406b80d6 0xb3448384d7050e)) (q (w 0x5b4035801f0526 0xd413587da80d7 0x1ac3e687d303a2 0x3843dd80dd0d36) (w 0x11ec035831080ef 0x1ac038407780ee 0x1c42aa862480e3 0x2aa2038c077083a)))) (q (q (q (w 0x8ea03bc4a509ae 0x135c03b801f0062 0x202c1c94077894a 0x19d404186c107be) (w 0x29042f685a5112e 0x1f5407d801f0156 0xc8c3ed40838062 0x2afc10582090106)) (q (w 0x2aa4041c0310706 0x1c422b8077022a 0x129426b812509f6 0x1dc3d6810680ef) (w 0x1de25284d70c4a 0x3761c8833508ad 0x83208ac0fb0f05 0xf22098c47b0722))) (q (q (w 0x22b42e6416d835e 0x20c46d86e30746 0x200c00f803101f6 0x49427d87ad020e) (w 0x1c406e81310c4a 0x13cc04c407780ee 0x28cc01284d10992 0xf64556853f0a7a)) (q (w 0xcac55b8569004e 0xb0420882c90542 0x135c21f80f31196 0x492012c47b01f2) (w 0x94083821f03a2 0x1dc01a839100e2 0xcb407c80e4804b 0x1dc01a8391004a)))))) (q (q (q (q (q (w 0x9e51d85ec804b 0x11e0238591038d 0x20e07780f70b0d 0x2660d382f70d9d) (w 0x37633a80310ced 0x39631284fd0249 0x67c077c2dd11d1 0xe841c340f78b06)) (q (w 0xccc2ab82c10c4a 0x101404441318426 0x27042818867051a 0xa320d7c7110a42) (w 0x6ee38885670112 0x2ac4001837d1035 0x15a426485250f32 0xe28784490826))) (q (q (w 0x18ec13985c70765 0xa9c27a854b084e 0x1bc0dd837f07e2 0x11242098003051a) (w 0x9407287bd0a1e 0x7743f08131035e 0x267c55c89a681cb 0x143c22487b10826)) (q (w 0x9e402087bd0cee 0x85c10c807f04e6 0x84c0ee869d0fc2 0x943de41af83b2) (w 0x16fa0ddc5030a1e 0xc0d7806f137e 0x1c43c481bb01ca 0x1f843ef84fd040a)))) (q (q (q (w 0x943de84130892 0x11ec150856c8007 0x26a4224800313a2 0x943ef87bd0aae) (w 0x101404489c08007 0x219c23d828d0262 0x77438880030a42 0xe03887890376)) (q (w 0xce43e6855908b1 0xd401d839100ee 0x78a001c7710006 0x1f74281806f9026) (w 0x1de0ee869d0006 0x8ca072c2c10ac1 0x12f434e413185ba 0x14c23f41af83ba))) (q (q (w 0xc3ee819f04de 0x84c03b80e50d3a 0x6bc09881dd0666 0x139c21088028263) (w 0x764568852110ce 0x84c19980e50262 0x270203bc07703ba 0x1a740f187e901ee)) (q (w 0x81400187dd03ba 0x1de3f080770ee2 0x67c05780ef0551 0x38c29140ef8b06) (w 0x46408980930092 0x239a024c5ad0c52 0x67c07780490bd2 0xb641f540ef8b06))))) (q (q (q (q (w 0x2dc1f4811681ef 0x1044f88093018e 0x21142d486290092 0x17c42f9846d118e) (w 0xc0c09f827f0bda 0x3bc0fe80f705ba 0x11e42c1832309f6 0x15843f487df0d86)) (q (w 0x1f8c25281ef0822 0x1f740cf87110f42 0x1dc43f085110006 0x77434e8077006a) (w 0xb740da856c81df 0x3ba089c0ef0666 0x4fa098c8671026 0x17bc3f4813f8b06))) (q (q (w 0x994361829d1172 0x3bc0898131090e 0x1dc400187dd03b2 0x155c25240ef83ba) (w 0x3bc58a87df160e 0x204a089c077006a 0x1dc01a80ef162a 0x4c425281fe8263)) (q (w 0x1dc01a81130846 0x83c324411381de 0x2fc4e583cf0452 0x1c44252803f0912) (w 0x3bc08988130a22 0x44c4338077006a 0xb740ed8aa9007f 0x14441eb84de817f)))) (q (q (q (w 0xd7402f40ef8a42 0x1f743f484df0b06 0x17e3e681dd0d3a 0x1b0c2f284771465) (w 0x148443380ef00be 0xd43b885110006 0x191c05f803f00ee 0x9ba01fc03f0f9a)) (q (w 0x17e01a8ad100a6 0x15b414780c10ee1 0x77434e803f0f12 0x30414783a680ef) (w 0x2c1c3b884510846 0x77434e81510006 0xfc3c480170722 0x8d402f40bf80ee))) (q (q (w 0xb74147856704ca 0x1dc01f8789002e 0x1f743618193017e 0x17e0ee869d0006) (w 0xae423180f708a1 0x1e2400b839100be 0x2fc0ee8003007e 0x121c1c3821e8007)) (q (w 0x5c1c880770006 0xd3a001c03f0f12 0xd201fc2810362 0x154401b405f8462) (w 0xa4c01a4077851e 0x3060f78034817f 0xaa2077c0cb03fd 0x15fc4fd4113814e))))))) (q (q (q (q (q (q (w 0x54653f80990263 0x4bc15b802315ad 0xa5c0538173089a 0xada011c1c50226) (w 0x29c0b9844d044a 0x44a011c023038a 0x754386407780ee 0x1b140c0867882e7)) (q (w 0xa0a0c0c18b0dce 0x6be3e7818b880e 0x1f6c1a1818502a1 0xc640dc82830d82) (w 0xd4c1868643035e 0x5a40538173050a 0x8c089828f006e 0x1de03b81c1012a))) (q (q (w 0x43435d82f102dd 0x6b40898297014e 0x5444f7876e812b 0x12cc37841518aa2) (w 0x69c0a8877f0d06 0x5c0c5841f14fe 0x77403b80950302 0x44c147803702d2)) (q (w 0x2b1417f40238046 0x29c129844d000a 0xe6a03bc02301be 0xa3c1c3817b0242) (w 0x255c08686bb014e 0x4c204ac02301be 0x6b40cb816f0632 0x15fc1f186e30686)))) (q (q (q (w 0x126404a80370132 0x43435d80d7014e 0x77403b87cf1126 0x1f6c01180df0ede) (w 0x7741ab802301be 0xde02d80348047 0xd202dc5110069 0x156401140778f5a)) (q (w 0x1a40668144812b 0x15cc0a040998046 0x259c04c814503ba 0xe1c0f240a7859e) (w 0x26405383810722 0x8a04ac0950046 0x1db204ac0950aa6 0x14da04cc775045a))) (q (q (w 0x109c01040a7895e 0x9dc2e7402188e6 0xf0c19d833f063a 0x9fc29d40c5818a) (w 0x1ab2066c5430a9a 0x1a7a089c199031a 0x19e2090c67b150a 0x1a7a098c65d033e)) (q (w 0x5620a0c19b0342 0x21ea0a2c60f088e 0x74438e41518a0e 0x5be1ac80350c16) (w 0x1fc42a582730d61 0x208c2bb84910a5e 0x20bc2f585ed0cb6 0x19042c083230576))))) (q (q (q (q (w 0x143c35e8701040a 0x5bc1c88413002e 0xd6401a864901f6 0x5ce38c860c82df) (w 0x25c20bdc0710c95 0xdac3058a81004a 0x6061b9860906b2 0x1bf20c2c55303f1)) (q (w 0x18ac0c5c35902de 0x75c511818502f6 0x5ec315850306b2 0xde20c2c3590d76) (w 0x6160c0818501c2 0x27420c6c54f0c11 0xec072856d0542 0x1c9c23d89a90a1e))) (q (q (w 0xde41c8843d031a 0x614121810d0302 0xbb40b740e586b2 0x140c4a0862b0c96) (w 0x6141218a23158a 0x39621f80e506b2 0xddc1c8803b0315 0x1aec04d850312da)) (q (w 0xd6432480e50c1a 0xa6404b83b082df 0xec2a6838f09a2 0xedc1eb83d9002e) (w 0xe4420984490a1e 0x3940b7837b06fa 0x25e1ac823d046e 0x752072c5550c19)))) (q (q (q (w 0xd6434582430aae 0x25c20b7c1730c12 0x1c0435e864109de 0x1c140b7835901c2) (w 0x25c20c0c649012e 0x19241ac86bd03a2 0x6060c0860b02de 0xf4455683b70199)) (q (w 0x60401a851106f2 0x192c2778700819b 0x1c140668391002e 0x1af40b78649012e) (w 0x3361ac872b06b2 0x19220b7c2cd10e9 0x1c044b886bd09de 0x1af427f803502de))) (q (q (w 0xd642e4860b0d76 0x33427c80970e0a 0x3344a0808a812f 0x1cac27c80971446) (w 0x154c315408b86b2 0x288c06685031282 0x106c2128560812f 0x2afc102803482df)) (q (w 0x22c0b784a50c96 0x140c32483830d76 0xd642e4860b0d7a 0x18ac0568097019a) (w 0x33451185031282 0x116c12887048117 0x190421486950c96 0x192400f80f90886)))))) (q (q (q (q (q (w 0x90c380808b09ca 0x22c272860901ca 0x9401d40978c56 0x192c32084ef0e0a) (w 0x1c0404b86490d7a 0x18ac04584e50486 0x155c11384008077 0xec04584e50c12)) (q (w 0x2b34315403b8c56 0x9a407d864a812f 0x116c00f84990706 0x1904045842f0c92) (w 0xefc1e280171292 0x540c9803b0772 0x18ac0bd8705012e 0x3e407b8b06802b))) (q (q (w 0xa3c11389c10c92 0xe4404b801501d2 0x56315810d002e 0xefc00a80951265) (w 0x5601d83b9078a 0xc5404581510945 0x25e04584a70c56 0x1c1432584ef0c81)) (q (w 0x1a5c00a8621087e 0xefc1e28949012e 0x1902066c03b0772 0x116c2da864b04a2) (w 0x188404580cd0852 0x7c04b8697002a 0x192401d83bf0c56 0x25e2898034802b)))) (q (q (q (w 0xea00fc01f0005 0x504098403b8022 0x3560db80d4819b 0xd8a072c58304a1) (w 0xc8c1a040e989f6 0x18e24b806281ef 0xb1a07cc58101fd 0x159c04440ff8832)) (q (w 0x4c616880348113 0xa2401a41418ac2 0x5760ae803482a3 0xd20b7c27d0069) (w 0xb3401a417b8a16 0x61615580348303 0xd20c5c2950069 0x1b401a418d84fe))) (q (q (w 0x1ce039803480db 0xd2033c0670069 0x7b401a405780ae 0x66e1078034832f) (w 0xd20d3c4a50069 0x8bc01a41ad8452 0xd61158034835f 0x7d20dac21303ed)) (q (w 0x84c03a41b98426 0x6ee10982c080eb 0x137a00ac01502e5 0x22c00a85210a06) (w 0x30427140158c56 0x7062a9801482e7 0x6e20e2c5510029 0x71e26f84e304ae))))) (q (q (q (q (w 0x1e343c2822d0f0d 0x5ce0bd81728393 0x2b20e9c54f0029 0x158c04583b90d9a) (w 0x1dc08686bb078a 0xd5c30640ad802a 0xc520eac4470c92 0x2b404581cb038e)) (q (w 0x1822056c1d50ac2 0x2b6056850303a6 0xea403a8ab101fd 0x11240d383b30f66) (w 0x22c28789a90826 0x6b203ac1c1015a 0x7f42a283d504ae 0x16f457a80ff8a5e))) (q (q (w 0x126431080bf002e 0x5cc304864109de 0x158c045805b034e 0x3ec35e81c1002a) (w 0x1902045c0ad0d2e 0x74400b8621028e 0x2b434b80150116 0x69c2b040158d7a)) (q (w 0x1d430581d100b6 0x1a5c00a8705087e 0x183435e81c1015a 0x56324864b038a) (w 0x1d635180950f1d 0xec2045c15100bd 0x152056c073012e 0x265c10e8207003a)))) (q (q (q (w 0xe0c30b85c10c02 0x1562fe85df00a6 0x41608281030029 0x72c06f83ed0ac1) (w 0x5ce02d814082a3 0x107a0e2c0c107dd 0x107a0e3c173088e 0x72c2ab87eb045a)) (q (w 0x111c0a841d393a6 0xe0c27f812283ab 0x1efc3fa87730fda 0x71c0e980950f16) (w 0xc9429985768247 0x1c006803a838f 0x53c0ae805e8077 0x2f20a7c19b0072))) (q (q (w 0x1c43b740bd8172 0x2244e041d38f0e 0xee2b1803b02f6 0x75e40281d10ef9) (w 0x520a7c14f0359 0x26009800f0012 0x12a4004400f81ea 0x19c0e040138902)) (q (w 0x48c3ee4037806e 0x17c03380148383 0x11040bf818d029e 0x2214077817b01ae) (w 0x23c00440678182 0x22e0ae808a811f 0x44003800d0029 0x1bbc0c486a8800f))))))))) (q (q (q (q (q (q (q (q (w 0x460e0869e801b 0x35e0978103006d 0x20c08785bb03cd 0x8c348401b8036) (w 0x11cc00440238ece 0x3040bd80348107 0x25c03988f081df 0x27c047809c8207)) (q (w 0x1024004408f834a 0x2760c5809f011e 0x27204fc1450ef9 0x18ec063409d834a) (w 0x97c12c40c78c5a 0x188c4228534821f 0x4be1fd849d0972 0x9e1738027027d))) (q (q (w 0x51636480d90d45 0x11e2fa85af008d 0x28420aec28b0fd9 0x6741c54189864e) (w 0x6042b041c187fe 0x38c08b41db80b6 0x11d400441e3808a 0x1c17841e5890a)) (q (w 0x7b600382fa83cf 0x23620f7c007114d 0x1c18141f5800e 0x7e6003831a83ef) (w 0x202106c00713d5 0x1c0b14081800e 0x83e00382da82c7 0xd4a109c0070661)))) (q (q (q (w 0x1c0844217800e 0x5c600381708213 0xfa044c0070111 0x1c033403f800e) (w 0x1e003814e80cf 0x4b409480c9006d 0x804509821a806f 0x4b62a988048193)) (q (w 0x4f60d6813d00bd 0x1fdc0ae83550d91 0x1bac33286c8829f 0x137440b8aae82bb) (w 0x1144a188cc8403 0x67c24c894f0232 0x87646d80f10172 0xf341da80b30239))) (q (q (w 0x11c30e421f87fa 0x23fc078821f0942 0x26c24c8385103e 0x14c27f80630706) (w 0xf745644047833e 0xe24413862d0166 0x207c2d285af0122 0x93c0fd4091822e)) (q (w 0xd3c0b781f48167 0x13fc47f40f18696 0x1264013416f8706 0x68430d80d083eb) (w 0x126454783ba8343 0x1441ff816e83f7 0x168c12e83b480a3 0x17b431180c50126))))) (q (q (q (q (w 0x121c04040c58332 0x664234887e8103 0x3e60c180f8843f 0x60e03a80fb0eed) (w 0x1de43b6821d0eed 0x9e24c80ab004e 0x3c40f7830903cd 0x8b44b540f18302)) (q (w 0x1e42110c1250d46 0x1aaa112c6a5012a 0x2012114c797012a 0x2543ca42218442) (w 0x2543c6422b8d52 0x2543c3422f8d42 0x25c0a042318d36 0x1ac3484233889e))) (q (q (w 0x8d62568139012a 0x1f9a11bc1dd0d39 0x744307423b8006 0x26c3ec81250f76) (w 0x35c01b423d8476 0xff447e40378346 0x4c401b40d788ca 0x1a8c0a286eb088e)) (q (w 0x2543c240378296 0x26434842438d32 0x92e19788068133 0x94636e80950d0d) (w 0x1b0a02ac0550be1 0x8ea129c6e50426 0x2b3436442578aa6 0x1ddc24c893f04b3)))) (q (q (q (w 0x1fb440281250f1e 0x3ec41d425d84ae 0x5c40be811484bf 0x19b433084990302) (w 0x5c612b86790d02 0x7f42ce85410069 0x126428e89210c3a 0x3c60d880f0806b)) (q (w 0xd409c878b0dce 0x10402781710316 0xe0c02d87a304be 0x19aa01ac25704ba) (w 0x193c01480f10382 0x126456686b70326 0x1df43b98767003e 0x207a01ac03504ae))) (q (q (w 0x1b14027819d0932 0x60410941718cbe 0x13c0ce80908363 0x1e443368499003e) (w 0x24612b878b0f2a 0x2440d88acd0ddd 0x3ec05c80ab02e2 0x24612b83830f46)) (q (w 0x5c60d880f10d9d 0x196418c8a5104e1 0x242c2cb808d03fa 0x147400f80811242) (w 0x1e2c3ca86b90932 0x62c12b838302e2 0xc2c0c081bc8103 0x20437786ad0dba)))))) (q (q (q (q (q (w 0xe0c3d180910316 0x20605c80af04ae 0x1df2048cacd0d6d 0xd405c80810b1e) (w 0x11440ed403584ba 0x60c41a41718f0e 0x79c014419d8eee 0x9b42b587830a4e)) (q (w 0xe0c09b877d0ee6 0xa618c8257033a 0x1df20cec2591009 0x2e40ce80810122) (w 0xd441a4817d0052 0xd416e80bf0302 0x155c450878c8053 0x20408a8839090e))) (q (q (w 0x1e3c3b384990706 0xb74014878b0f2a 0x1652014c257006a 0x17f43ba83970a42) (w 0x254c47f862709f6 0xd60c9804f07fe 0x3ec02081fd03bd 0x1dfc05e805f035a)) (q (w 0x2fc0c08811005a 0xa43cb825700b6 0xa6086839102e2 0x13e3c3800b0291) (w 0xa601480170f0a 0x11ec0c088670291 0xa400281d309ae 0xe32014c5590aa6)))) (q (q (q (w 0x23402b85390812 0x21e4106809d0012 0x4e4243818b075a 0x1b1437386790922) (w 0x266444b84390aa6 0x16c1c8838311b6 0x22043f685ad01f6 0x95c57d85e91216)) (q (w 0x2c06740818052 0x22043e780810f7e 0xa457d85e91216 0x219c45f408184ae) (w 0x236c40886d1090e 0x1f6c014825701f6 0x1f6a046c081100e 0x154c040808d07b6))) (q (q (w 0x23643387748103 0x87435b84870aae 0xa43bc87770156 0x27612b8773003e) (w 0x1db405cc00b02cd 0x1dbc3be877f013a 0xe8a040c5530102 0x2c9c092886711b6)) (q (w 0x3ec01480250a42 0x204256823904ae 0x156c24f89ec813b 0x219c4ac80f3015e) (w 0x16c12b843f08f6 0x2cac09b40af800a 0x12443f880b502fa 0x17a4371890b086a))))) (q (q (q (q (w 0x1f6c57d8323130e 0x7c05787bb0892 0x3ec0408029000a 0x2762a9809d04ae) (w 0x5f424881890db5 0x104c2ad89ed1472 0x15b429280f305ba 0x7c23d8b2710ce)) (q (w 0x16c21f877f0052 0x1f4279800e8053 0x8e2007c47d0352 0x2743b784ad0052) (w 0xd5c12b40298102 0xa62ac802880fb 0xa40c1883d12e9 0x232040c2570932))) (q (q (w 0x7c08e855708b6 0x23612b802903a2 0x2343b78acd1279 0x75c04081d10ece) (w 0x95c24c80290136 0x2b3404340818aa6 0x183a043c1250f1e 0x21c0e887670122)) (q (w 0x75a043c193021a 0x204043808d8aa6 0x13a040c2570052 0x20400b87850ab2) (w 0x1e3c0358776809f 0x219c1b0406b8fda 0x183c21f84d708f6 0x1ac0e887670ee6)))) (q (q (q (w 0x22035c02904ae 0x3d424080130c8a 0x1ac0464013887e 0x1ae02782570052) (w 0x1e140dd89a90f15 0x434027806b002e 0x154c023404f8052 0x9c59a87770ef2)) (q (w 0x9e1c880ab0b06 0x4b40a784d7070d 0x43419981bb0fda 0x13c01380530722) (w 0x1dba023c2570052 0x1dcc04d813909ae 0x11c0e8855300d7 0xccc0dd8257004e))) (q (q (w 0x9e0868029009e 0x4b43e189670249 0x1db405c876e808f 0x11c12b84ef0ab2) (w 0x43419981bb004e 0x1efa023c029009e 0x1eea040c4d712ce 0x4e404081f11352)) (q (w 0x11c2a980818136 0x13c19981bb004e 0x9e12b810d0052 0x84c35b4047900e) (w 0xa40138638809f 0x1ffa014c04704ae 0xf6a023c7cb0016 0x2632014c029004e))))))) (q (q (q (q (q (q (w 0x4a013c029004e 0x23637580298352 0x24628c84f1143d 0x2763f580130dd1) (w 0x105c3c08a890029 0xc40e981f0815f 0x2be1bf80ae816b 0xdc3bb81f50d91)) (q (w 0x1d440387d30816 0x158201bc027046e 0x250c4a940b98ade 0x126400f80f10cba) (w 0x154c11581b10d0a 0x8a42b084470d26 0xdc02d82310bb2 0x2f6013823702d6))) (q (q (w 0x23d2067c4470281 0x33c342848710ce 0x7d4472802700b6 0x16c06786ab0d22) (w 0x9c11b80bd0816 0x62c059805e81e3 0x34433a806d01aa 0x1b043ec8623070e)) (q (w 0x7d42a989e901da 0x1dbc24c8131108e 0x102c07887db0d36 0x8dc0b58037017a) (w 0xde02d8391004e 0x1e8c059c0cf0d21 0x1d411482510706 0x16c01382370462)))) (q (q (q (w 0x1bac4c38776817b 0x7ac42340d5900e 0x9c11b80cf0166 0x19cc35440f180b6) (w 0x261c3be40f58d0e 0x5d43bf41158dde 0x3541c180f10de2 0xdc05e840b14fe)) (q (w 0x1dba06ac027046e 0x3543ed86e3130e 0x8dc01b80bd0816 0xdd40dc4037804e) (w 0x148427084df049e 0x154c28180270456 0x8c40138557045e 0x31205ec037004e))) (q (q (w 0x194c34280c593d2 0x1a8c24c86a50156 0x1a4206ac027046e 0x8dc078c6a315d2) (w 0x4c605e8037004e 0x15a4218848d1559 0x194c24381a3024e 0x7d407686c9028a)) (q (w 0x102c1c88777108e 0x111c0138237017a 0x1ada076c12d0262 0x2ba4055809f018a) (w 0x8dc24c84ff0122 0xdc0768553004e 0x9c11b80bd0816 0x2ba43b740918262))))) (q (q (q (q (w 0x22d4402409f8fa6 0x574223867301b2 0x31601386a30dd6 0x9c07a80d511e9) (w 0x19940ac86b681ab 0x8da06cc4470db6 0x3642a98027022a 0x2440628ae901aa)) (q (w 0x2f42058037013e 0x250201bc027046e 0x20442ab87ff0a06 0xdc2a98091805a) (w 0x2f629780e8806f 0x1a82062c49907b5 0x5cc06ac6990016 0xdc42f80270aae))) (q (q (w 0x8cc34d40d9804e 0x9c01b80d90f76 0x9c062823681b3 0x143c0dd8560818b) (w 0x3a600b80270d32 0x3b600b85570391 0x3d601382210f85 0x102c01b8911008d)) (q (w 0x3641028027046e 0x3a407680f50aae 0x364062802710be 0x155c04c40c5806e) (w 0x154c0138037018a 0x8dc38387da8133 0x1f4c013876f040a 0x5c06c80990f0e)))) (q (q (q (w 0xce40124037806e 0x1a442a981390133 0x316013801100ee 0x36619c802711e9) (w 0x5f419381e10405 0xf2436d866b0eea 0x24406c816d0386 0x9416e84f90ece)) (q (w 0x11ec19c88cb01e6 0xe4421f8139046a 0x3142a980270022 0x155c06a4091806e) (w 0x1de013801100ee 0x3a41e4811f13a1 0x10fc11b81390102 0x154c03b80270022))) (q (q (w 0x8e203bc091006e 0x1f4c34d876f030e 0x9c01b801100ee 0x21a4009402780fa) (w 0x206c1c7403784a2 0x64c02440778752 0x79c01f40498156 0xfe0f782f90612)) (q (w 0x17da03ec1d30fb1 0x24c2d18a710152 0x20a054c1990123 0x26c3dd40838906) (w 0x119422a40c58f7a 0x3a6133853a81b3 0x3b63c383570f11 0x2a605484330579)))))) (q (q (q (q (q (w 0x752079c0270389 0x45611680f5804e 0x17c01c82cb03fd 0x3040bd80bf035a) (w 0x47e3ca8027030a 0x6340cd805701dd 0x24c0544057804e 0x18b406380c90b46)) (q (w 0x16bc42285c30be6 0x13fc2d285ab0b5a 0x201427788108153 0x8ec3be811f0272) (w 0x1f22063c1150d52 0x1aa411d800b03ae 0x2e2063c0c7022a 0x3be013817b034e))) (q (q (w 0x238c1138ae90d25 0x140c19c80b90022 0x3bc35184d301aa 0x31c08a823b004e) (w 0x23ba06ac1150d56 0x47e013817b0182 0x1efa093c0ef018d 0x2702096c7c306ca)) (q (w 0x1532098c027057e 0x5bc33583f902c6 0x4de02981d100a2 0x3ec0a0c6a712e9) (w 0x4de24c81370eee 0x1fb40a2c1d10ee5 0x4840968131026e 0x2e420882271686)))) (q (q (q (w 0xce4290800b0a06 0x7c08a8127004e 0x2e6063823b01aa 0x2c07784370f95) (w 0x8ec06380d50172 0xbbc0cc82628173 0xed405b8592818f 0x3be06981fe81ab)) (q (w 0x27c419d829f0489 0x21142f9862d038e 0x4bc2d285ad0b5e 0x9c07741158afe) (w 0x464592801a81df 0x81427f8115129a 0xc8c0cf80530156 0x8543014115804e))) (q (q (w 0x38c2e28629053e 0x2ac08c85490036 0x13fc102819300a6 0x9ea00dc0270afe) (w 0x24412483ff0ba6 0x32403f821b0976 0x16bc42285c30c5a 0x14c05585a50b56)) (q (w 0x24627f82050326 0x15fc048801b022d 0x6e234819300a6 0x52048c205081d) (w 0x17c0d681f30072 0x304077817b017e 0x1540ca4039804e 0x47202ac4ff04f2))))) (q (q (q (q (w 0x35c02180b101aa 0x15fc24c812f00f6 0x13fc029819308d2 0x146416240438706) (w 0x17e2c084ff022a 0x9c0d3817b0ac1 0x35623e84aa8193 0x244361805f0fba)) (q (w 0x134c00587bd0fd2 0x32401387e10172 0x1e4a048c2370ee2 0xa7c10a80450536) (w 0x17cc417862913fa 0xc8c508833b0bda 0x2e42c287e30fd2 0x9c06081a7033e))) (q (q (w 0x69c0bd82af05ba 0x11e43b880ab0182 0x8dc048843f0fba 0x17c3f44045804e) (w 0x11e421f87dd008a 0x134c3b887e10122 0x1e22022c2370172 0x24601381a70072)) (q (w 0x1f7452b801b04a5 0x8141138561087e 0x1f843c487e90f7a 0x140c04887710fc6) (w 0x8dc05c84d30016 0x7b200dc027008a 0x1a1432e804580ae 0xc8c24c81fb0342)))) (q (q (q (w 0xb740f980ef002a 0x69c0bd80c1055e 0x3cc08f86990d46 0x2e421f80110b0a) (w 0x6c34886ab004e 0x33202bc0c901e6 0x540798121008a 0x5ec0f980c101de)) (q (w 0x22c2022c027034e 0x634003409181f6 0x38e01381ed055a 0x9cc0c58939039d) (w 0x38c3688605027a 0x158c26980470fea 0x32421f82af0172 0x30407780150666))) (q (q (w 0x9c0d3817b03e6 0x6c05c8091008f 0x10fc022805705ba 0x5ec06480c1055e) (w 0x1ada022c027034e 0xe0c24c821f01c6 0x1db43b980470b0a 0x10fc00a80450eee)) (q (w 0x32407782af03e6 0x3040d3817b023e 0x116013801b0172 0x1a640e589bd00c1) (w 0x9c1028ae914fa 0x6dc4cd83bc808f 0x11c351867d0396 0x160420e814b0586)))))))) (q (q (q (q (q (q (w 0x17ac24c81770646 0x11e01381430cb6 0x15e57480c70d7d 0x15c36489db027d) (w 0x50c32d85f5008e 0x9c06a40478ac6 0x197448180da80af 0x1a1c009817d0366)) (q (w 0x15c34282ef01f2 0x544351869909fe 0x9c2c080470022 0x2c02b812c808f) (w 0x1fb44c3808c80af 0xdb42c0805703a2 0x2e4022800b008e 0xe4a02bc3230036))) (q (q (w 0x1afc4ee82bb111e 0x18607d81d1040a 0x55c1f28277021d 0x64433f8973077a) (w 0x1f0c36489db00a6 0x11c07d805700c2 0x1604022801b0ac6 0x11e00583230172)) (q (w 0x1fb202bcb0110bd 0x15c1b6812d03a2 0x2c0238447087e 0x11400d80b9083a) (w 0xb41f740478646 0x15e013841d0d56 0x2c1254061808e 0x6c0308047008a)))) (q (q (q (w 0x1a4411681d4808f 0x18c2030c047004e 0x15d41238a11039a 0x207c29985f7076a) (w 0x16f4097807b01ae 0xe0c029819f0932 0x19aa03dc58109fe 0x4c35b81b300aa)) (q (w 0x1b6c03d87730052 0x2ac20e8581066e 0x1ddc1c180530ef2 0x134c005876d0efe) (w 0x11c022801b0172 0xe4349401380c2 0xa601380f3034e 0x12c10c801d0731))) (q (q (w 0xc7a00ec5fb0b7e 0xed425086190c6e 0x164c06c84b107fa 0x27a42988623003a) (w 0xe0c2bf84990b7a 0x3f408084ff040a 0x90c014813300ae 0x6c05580b90016)) (q (w 0x760098075044a 0x1ae2014c2270d25 0x126407186df12de 0x1e5c00a82af0afe) (w 0xe407781f30192 0x4c05c80c1034e 0x140c00d801d01f6 0x85c33e4045804e))))) (q (q (q (q (w 0x12644c382010dd6 0x1e3c11388070afe 0x2c022849503a2 0x7407d80130172) (w 0x1e2a00ec0270036 0x69c01c80c9087e 0x5440144045804e 0x2c008843f158a)) (q (w 0x10fc5624029804e 0x1e3c3f68227008f 0x1254022802903a2 0x6c00e80270016) (w 0x13c36d401d8026 0x12543bf8b0b0086 0x2ac05c800b0072 0x1d9c11387770ef2))) (q (q (w 0x4c00e80230036 0x11c3b9400b804e 0x743b382270016 0x9a2005c0270026) (w 0xa9a009c19308d2 0x9c12d401b804e 0xa60ad869a803b 0x26c11b4039804e)) (q (w 0x10e00585090072 0x10c0b0800b070d 0x2c0144043804e 0x10c2a880270a12) (w 0x19c10f86c08053 0x161404f83830932 0x1f4c11887bb0fb6 0x154401381dd0016)))) (q (q (q (w 0x2c48b80430052 0x13bc10840298086 0x1f4c3c387d90476 0x1161c880170016) (w 0x114023c09b0475 0x114307877c808b 0x1f62022c0290016 0x114023800b070e)) (q (w 0x2c23887da808b 0x5c2a8800b0f0e 0xa4005898b0722 0x69c015404b808a) (w 0x9c00585030182 0x13c02f85d6809f 0x2c26987d30f76 0x89c42540558aa2))) (q (q (w 0x43428183f7004e 0x11402a800b095a 0x262a014c0290096 0xa602280290016) (w 0x11602c80650029 0x2c34d88e105d1 0xa400587cf004e 0x15601381e88097)) (q (w 0xaa202bc02703fd 0x9c1134059804e 0x18601382c280bf 0x34a032c0270195) (w 0x9c1504067804e 0x23601380e680f7 0xa92048c027057d 0x9c14740b9804e)))))) (q (q (q (q (q (w 0x31e01382d28183 0x238a064c02711c1 0x9c18040cb804e 0x35601381f681a7) (w 0xc4206bc027061d 0x9c00040d9804e 0x36e01383128003 0xe72071c02703f1)) (q (w 0x9c1e340e7804e 0x3ce013817881df 0x4d207cc02707d5 0x9c1f740fd804e) (w 0x43601384108203 0xaa087c0271685 0x9c416402b804e 0x45e013848e822b))) (q (q (w 0xa4208cc027047d 0x9c331411d804e 0x49e0138160823f 0xf2a097c027041d) (w 0x9c2554131804e 0x4d6013845c8267 0x85a09bc0270395 0x9c06f413d804e)) (q (w 0x4fe013816881bf 0xada084c0270211 0x9c0bf4143804e 0x22601380888293) (w 0x65a0a5c027034d 0x9c0a8414f804e 0x22e013808a82a3 0xea003c027000d)))) (q (q (q (w 0x9c011403b804e 0x12c2a880428047 0x10e1b489e2804f 0x41400a80650251) (w 0xd32025c05d01ce 0x1f3c023800b0052 0xea014c0290016 0x1f64433824d080a)) (q (w 0x9cc548403b8016 0x1eec3ed87b10646 0x64401d87d303a2 0xbd400f80fb0062) (w 0x2c03480fd0006 0x13c0a589a88063 0xaca027c0290077 0x1fc42a5817d04e6))) (q (q (w 0x208c2bb84910a5e 0x3ec15d85eb0cb6 0x16043e987cd040a 0x14142a884130646) (w 0x9c01480310016 0x54c3e6405d809e 0x19600580270aa2 0x17403285510fa5)) (q (w 0xa4018800b009e 0x2c1d2404f804e 0xa4013804f0062 0x13e00580ec8063) (w 0x42403f82f30dc9 0x5c01581d103b2 0x814070850300be 0xc4005804f0076))))) (q (q (q (q (w 0x4ea015c0270052 0xac3e9878f00e2 0xae01480310016 0x1e5c01d81d1002d) (w 0xac3f480270052 0x9e01588070062 0x2c3b7860f125d 0x47c34c400b804e)) (q (w 0x1f400f8346804f 0xdc4017402980d2 0x6ac0828085029e 0x12c095808b0346) (w 0x111403980970206 0x78c291402b81be 0x18a40248093016e 0x19c0468014805f))) (q (q (w 0x2340a78056802b 0x16a44fe802e8063 0x17b42f885f3105e 0x4fc0308058805f) (w 0x1f7c2a7823a8077 0x13408d40498016 0x12e34f8679019a 0x1360a5805b0ac1)) (q (w 0xc1c06d80b90359 0x15b40c583ad0a96 0x34422d83f90cba 0x27a431184b50972) (w 0x217c01886a30242 0x16c087804d019e 0x4d4024801f0932 0x11c093800b0296)))) (q (q (q (w 0x1e542778804809f 0x2004017846e80bb 0xc8c541812d0d92 0x43c4b384ef01ca) (w 0x12400f80fb0156 0x13c02e81351072 0x15b2017c14b0092 0xfe42a581af01b6)) (q (w 0x12e40c5806d08b6 0x3440cc80dd096a 0x27a400e862305ea 0x13bc02d885f0d36) (w 0x1f4c3c3801f009a 0x52c24c802f00d2 0x2ca00ec049008e 0x152a017c76f00b6))) (q (w 0xfe4335818b017a 0x13ec1c180c3006a 0x2ac3ba86b7025a 0x43c41c877712ce) (w 0x16c3be801f026a 0x2c024814b0932 0x1dbc023801d005e 0xec047003a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25389877308237277976117252),(1,2072662),(2,16913277052),(3,70124560555203011552534568),(4,14631420108),(5,229),(6,9297870665461944557601),(7,1013428677709652125),(8,15033171992),(9,2596457943597154664726240262561814),(10,14295408774),(11,1581128),(12,1261025489527685125),(13,12617810068),(14,8265006105977644916776),(15,2072705),(16,5132024102819027185515281339555975),(17,4295409688),(18,1139536065150394423),(19,123708480487448),(20,37388837566760983817196220924285083686),(21,7859218300091111776296),(22,11073994836),(24,117110337478696),(25,232759023920552554471440326663),(27,68009936535545800282062872),(28,1044951675272069144),(29,117110941876381),(30,13826056343),(31,1139516820946149521),(33,38690312092510111949701151),(34,110510717673609),(35,1015893),(36,86),(37,37221467164802820272983373608686788646),(38,1769512),(40,2596403474235426107995794773901329),(42,12617973924),(43,12349374612),(44,12617973908),(45,1908776),(46,623979812925204655157717426201),(47,1581241),(48,14295474325),(49,316944085707427537635560914952),(51,14295408787),(53,828730507600257078),(55,1026874047126118425),(58,6845628440),(59,8560262142083779338436),(60,257511174986999934456344789009),(61,12685090965),(64,828730507600257096),(65,139103053717710),(67,626426979539590340641827332121),(68,9335097457920578281661),(71,65894131807252909323853960),(72,16980091067),(74,1581209),(76,1139534415077646391),(77,8322211925),(78,8412674652299827347486),(79,524924963630834210685147684905),(80,2029313002487754702856),(81,8707908152267560583343),(82,28412155085388391460806675),(83,314467903544975822718402609183),(84,25669049926197745216942534344334334427857990950920),(85,67),(86,7969930299079226761256),(87,70125667490465566006845511),(88,3468379716619109343251),(90,1139527260400443456),(93,12987219467007903367200),(95,12953460776),(96,16980123837),(98,116561655332936),(99,120960776315033),(100,116560648372248),(101,12415582232),(105,12349448340),(106,16980091054),(107,118761551634565),(108,16980345025),(111,14295441557),(113,117110337814685),(114,38386973855493774786355225),(116,16040706225),(117,1135037413527888044),(118,14228652096),(119,16980385949),(120,376372158916588571649401757720),(121,68916741616798395924660372),(122,14295826585),(123,38386973733881740769042454),(124,14564163732),(127,623991905909913363748755931175),(128,14295531673),(131,139102449238040),(132,123708011643039),(133,2109531543377772571254735434293256),(134,16980287645),(135,16980115520),(137,711654509541597217),(138,81922072674328),(139,1026937826451857540),(140,120960776315027),(142,7969952790684185141341),(144,1008892088639037473),(145,123155570753623),(146,16980279398),(147,16912449560),(150,67707225168053703868424217),(151,139101174431904),(152,117110606168211),(153,120960776315037),(154,139102516609181),(155,1515673),(156,16912449632),(158,106115221414033),(159,12953559197),(160,314458835273019006910699085846),(161,11007107220),(162,67703646360091815833837593),(163,38388006895679900658098201),(164,102815344337044),(165,1515560),(166,96718788354523707256053781),(168,118761551626393),(170,38690312164585298844901417),(175,623991905910098033330490015945),(177,12483698833),(183,21269737260936610676733093577981427720),(198,11879702568),(199,172881056634404904272801227475779668123673),(218,1026915284114505769),(232,3800421132487614603289),(235,9297717507337063047193),(237,14497095720),(242,121510330744989),(256,38689205319396932068753425),(261,3837386685925652897799),(273,986407079945412756),(279,125351036977176),(280,116553870213144),(286,954873080487157785),(288,316941969976585257892931043360),(304,1135030266232430748),(345,316932297389270077608584019990),(354,316951037510582242057031966761),(378,139102449270812),(383,15302557821),(386,15301845046),(395,119688342114800850189107244),(414,316941969902775761950352859161),(427,712789),(450,3468379739159299039239),(469,125357211492416),(495,84628017399257081986621460),(517,70925010264129),(541,125359359688800),(549,31435871731111196889522201),(553,10330469445491778330632),(581,316951037510550711913650044960),(603,106393183441624262893076512),(610,8052809885368284702762095335383058),(614,9298230997419579539653),(619,139103322153144),(631,38387195238940657437827097),(686,69274131832857),(709,38688024583653881769361430),(721,106390195064580722116526109),(731,123709353992393),(741,1783483730447679532),(775,16980279350),(786,139103523471460),(788,3514721),(792,14905541226988472623148),(794,8215069157966257656968425051930630),(808,316951037510537185169835950112),(935,3210026233039891406868),(949,1860034479222349855),(1029,2150098845719558013830939430526982),(1041,14093884498192558989367),(1042,9298230997419579539660),(1047,3383607),(1067,99135754586070623149301765),(1079,316941969976562748141802356758),(1100,7969952819276588228756),(1111,16979304509),(1115,86867257270295),(1135,125354527137816),(1162,127555160891473),(1164,316941969976585257893065359392),(1196,139103322153108),(1200,96718788498638895331934237),(1203,14295834808),(1219,576530577130709023),(1234,314470321470415540720478142508),(1236,15101141176),(1257,13490389145),(1268,1860043277261791305),(1293,168797668150216573936684183442075429158916),(1304,7637744768021773295756),(1312,227053312335894),(1326,8412688192242478907524),(1330,127557308375089),(1375,31435871731111196889497625),(1383,33249297426092078395867158),(1388,1062977070509400240),(1398,9298059812248247607377),(1402,31133566520765789206003734),(1447,4685864854621132136473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751470 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x79407584030145 0x4cc0698a5d031a 0x2c018806101c6 0x11a408e8684805f) (w 0x2b4130803c806b 0x2c06f80c701e6 0x13e00588de807b 0xac01e8113096d)) (q (w 0x1964314804f022e 0x15fc02484991046 0x158c01780350062 0xae005805b0296) (w 0x2c015844711bd 0xae00e800b0756 0x12401581470755 0xbfa015c00b003a))) (q (q (w 0x74015802f8016 0xc600583048057 0x6d200ec02b003a 0x63c120402b8a4e) (w 0x67c24c827705d6 0x122c1708316806b 0x9d4328403d9232 0x117c17089a50b96)) (q (w 0x67c24c8467031e 0xd40cf8499007a 0x13e09b8966807b 0x8603d80210ad9) (w 0x2c00a850f12ce 0x1a607a869880cb 0x13c35181550d21 0x3c2027c5830932)))) (q (q (q (w 0x124027806901ea 0x22bc07b404f803a 0x17607d80e500ba 0x2242b5802b0035) (w 0x35c21580830806 0x8400a401b8016 0x1743be89670036 0x8600584430a1e)) (q (w 0x12407d81410259 0x18c401e402b833e 0xd40548635098a 0x1adc02983850162) (w 0x2ac3b687790eee 0x4340cf85830932 0x13c010802b0efa 0x1e52010c01d0092))) (q (q (w 0x162010c021021e 0x35c0da402b826e 0x110c080802b04aa 0xc2015c00b01be) (w 0x840278049028e 0xd400583aa806b 0x13bc3b740218042 0x11c3e9850f0072)) (q (w 0xd404f80c4806b 0x74010802f008e 0x7601080ed0092 0x188c25a845b01b1) (w 0x7c097817d13d2 0xccc03a805f0932 0x842a781268043 0x5c0058333045e))))) (q (q (q (q (w 0x36421180f88043 0xd60ed802f8182 0x2b3a01cc00b0ffa 0xe0c27d886f122a) (w 0x21ba006c805001a 0xe0c0c9813d15da 0xbc40286cf001a 0x76c05f805b0076)) (q (w 0xe41c8805f012a 0x8407d80170932 0x1bac01f867c801b 0x75c0e889870402) (w 0x5c02f8499001a 0x2b3a006c02101f6 0x2bd405f805b01fe 0x20140eb838309f6))) (q (q (w 0x3ec02f801f0ffa 0x8f402640398016 0x126401c800d08a2 0x1240108391012a) (w 0x4a006c01d002e 0x2c3fb86c70706 0x17c24c803b0a9e 0x8407d80170afe)) (q (w 0x1f4c0e881da8027 0xd5c006801308a2 0x8400b8391012a 0x1df2006c049003a) (w 0x1dd2009c1db005e 0x81c50d402f8016 0x44442b85a315ea 0x17ec31188b70176)))) (q (q (q (w 0x19ac4f4803f0b4a 0x18c0b7805107fa 0x4d404383830d6e 0x2ac3be87790eee) (w 0x140402983330932 0x75a017c02f00be 0x5c009802f003e 0x74023876f0042)) (q (w 0x34018800d0092 0x82440583de801b 0x2afc2c5820b0b4a 0x3ec1c184fb1482) (w 0x12c03380ae8027 0x13f4102801b0896 0x204221850f0296 0x1fac19180130f7e))) (q (q (w 0x7c3f787a50022 0x48c09086c50fda 0x343f98049021a 0x4e00687730016) (w 0x1e2c00b81450069 0x1fb43f980110026 0x1fac2a7800d0092 0x3421d800b001a)) (q (w 0x2c3ef400d8016 0x15b403d89588023 0x6e26b801388f6 0x2c00687fd0c4a) (w 0x862a887d0803b 0x4dc22689d302a2 0xbe005800d0d42 0x5f42f689610d8d)))))) (q (q (q (q (q (w 0x1ba404e882f001e 0x13410280430576 0x1fdc00684ad087e 0xbc07d83230b02) (w 0x7400880210016 0x3e00587750016 0x10fc0ed81d10ee9 0x2fa010c00b0fee)) (q (w 0x4fc3ba835103a2 0x1f445a786c7037e 0x5c08486e90042 0xbc007878d00be) (w 0x1fdc0068011003a 0xc09c400f8016 0x3c2a7800d095a 0x462a7800e8007))) (q (q (w 0x1ac00280250101 0x153c005814b095a 0x76007800d0006 0x8621f806512b1) (w 0x20942c0852f0589 0x13f42db8021000a 0xac28780cb0d46 0x3400789a90826)) (q (w 0x12010c00b003a 0x1a4404c802f8a9e 0x10fc010802702a2 0x1332010c00d001e) (w 0xedc16280770a5e 0x26c27e815f0b02 0x32c06486a3020e 0x1124209850f026e)))) (q (q (q (w 0x34001800f1352 0x183a018c00b003a 0x12012c00b004a 0x9c01280118022) (w 0x8600680210062 0xe4401580170d25 0x29c01b86928063 0x10fc018802702a2)) (q (w 0x34001800f095a 0x9e00e8075040a 0x8c01383570461 0xba010c0030042) (w 0x6c01740138026 0xaca00dc00d001e 0x3ec191819114ca 0xbd427e82050052))) (q (q (w 0x7c092860f01de 0xc0078005008e 0x104c00d8021003a 0x2b6200ec00d0a1e) (w 0x1dc1ec84cd01d2 0x742b1815f076e 0x3422484130a1e 0x31200ec00b0036)) (q (w 0x742a78005004a 0x16007800d0036 0x3425680b50021 0xe00180050036) (w 0x1dac3a785ed0299 0x2002c321067a 0x1d3c2d280a50032 0x3ec24d80050ed6))))) (q (q (q (q (w 0xcc2294001833e 0x126c000876b0b4a 0x2440c680068003 0x15c02a801501aa) (w 0xc408814b00b6 0x1f6c3ff802d0a9e 0x11c002c00b0006 0x1c2a88004800f)) (q (w 0xc4d487f4800b 0x1f2c01587da800f 0x3600280030d56 0x28c408c81650261) (w 0x22640478009008a 0x58c0d284170446 0x1a0a007c0610292 0xec400780410216))) (q (q (w 0x241bf86f10806 0x112c0cf840b0002 0x88c44c84fd040a 0x110c28788070f2e) (w 0x1ffc3db8061002e 0x1bc07d802d0f96 0x2c0018005001a 0x1413c80788003)) (q (w 0xec402080a08013 0xdfc0048683082e 0x1e5c27e82050896 0x5c221850f100e) (w 0x3ec00086d10326 0x1f2c3ff800d00de 0x1dfc00580050006 0x4c00340018006)))) (q (q (w 0x1f2c00087f50ffe 0xc3ed80030016 0x1aac08a81428003 0x12003c003005a) (w 0x1c00080030aba 0x11a001c41d0003 0x2c001800105fe 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h120 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751470 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4148 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z2042,Z3658⟩,⟨Z287,Z1216,Z2371,Z3916⟩,⟨Z532,Z1537,Z2663,Z3988⟩,⟨Z779,Z1770,Z3268,Z4065⟩⟩,⟨⟨(R u65 Z63 65),Z1029,Z2154,Z3756⟩,⟨Z406,Z1326,Z2394,Z3932⟩,⟨Z604,Z1559,(R u120 Z2790 120),Z4007⟩,⟨Z797,Z1855,Z3412,(R Z4083 u107 107)⟩⟩,⟨⟨Z141,(R u85 Z1068 85),Z2262,Z3823⟩,⟨Z475,Z1432,Z2470,Z3950⟩,⟨(R Z665 u69 69),Z1634,(R u120 Z2904 120),(R Z4027 u115 115)⟩,⟨Z820,(R u101 Z1895 101),Z3510,Z4106⟩⟩,⟨⟨Z178,(R u21 Z1142 21),Z2341,Z3897⟩,⟨Z502,Z1503,(R (R Z2589 u113 113) u122 122),Z3969⟩,⟨Z710,Z1724,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4045⟩,⟨Z898,(R u37 Z1961 37),Z3572,(R (R Z4126 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u120 Z2047 120),Z3666⟩,⟨Z300,(R u120 Z1221 120),Z2375,Z3920⟩,⟨(R (R Z563 u91 91) u107 107),Z1541,(R u124 Z2687 124),Z3994⟩,⟨Z784,Z1785,Z3318,(R Z4069 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1037,(R (R Z2164 u105 105) u122 122),Z3762⟩,⟨(R u65 Z437 65),(R (R Z1337 u89 89) u122 122),Z2417,Z3938⟩,⟨Z614,Z1566,Z2796,(R Z4015 u127 127)⟩,⟨Z807,Z1865,Z3434,Z4087⟩⟩,⟨⟨Z156,(R u21 Z1077 21),(R u124 Z2266 124),Z3866⟩,⟨Z486,(R u124 Z1436 124),(R Z2482 u128 128),(R Z3954 u115 115)⟩,⟨(R Z670 u69 69),(R Z1654 u128 128),(R (R u120 Z2909 120) u128 128),(R Z4033 u127 127)⟩,⟨Z824,(R u101 (R Z1904 u69 69) 101),Z3517,Z4112⟩⟩,⟨⟨Z182,(R u85 Z1166 85),Z2345,Z3901⟩,⟨Z506,Z1513,Z2600,Z3973⟩,⟨Z723,Z1737,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4051 u91 91)⟩,⟨Z920,(R u101 Z1986 101),Z3578,(R (R Z4132 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4167 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z988 u91 91) u115 115),(R u120 Z2053 120),Z3708⟩,⟨Z344,Z1225,Z2382,(R Z3924 u91 91)⟩,⟨(R Z587 u44 44),Z1545,(R u124 (R u120 Z2691 120) 124),(R Z3998 u107 107)⟩,⟨Z789,Z1818,Z3325,Z4073⟩⟩,⟨⟨Z88,Z1041,(R Z2169 u122 122),Z3784⟩,⟨Z460,Z1358,(R Z2456 u44 44),Z3942⟩,⟨Z618,Z1587,Z2823,Z4019⟩,⟨Z811,Z1869,Z3452,Z4092⟩⟩,⟨⟨Z160,(R u85 Z1104 85),(R Z2271 u107 107),Z3880⟩,⟨Z492,(R u124 Z1440 124),(R Z2487 u128 128),(R Z3960 u127 127)⟩,⟨Z694,(R Z1658 u128 128),(R u58 (R u57 Z2952 57) 58),Z4037⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),Z3545,Z4116⟩⟩,⟨⟨Z186,Z1180,Z2359,Z3905⟩,⟨Z516,Z1517,(R (R Z2615 u49 49) u59 59),(R Z3980 u127 127)⟩,⟨Z749,Z1753,Z3219,(R (R Z4055 u91 91) u107 107)⟩,⟨Z925,(R u101 Z1996 101),Z3616,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1013 u28 28),(R u120 Z2057 120),Z3721⟩,⟨Z402,Z1229,Z2388,Z3928⟩,⟨(R (R Z591 u28 28) u44 44),Z1553,(R u37 (R u21 Z2716 21) 37),Z4002⟩,⟨Z793,(R Z1842 u44 44),Z3335,Z4079⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),(R (R Z2195 u44 44) u59 59),Z3791⟩,⟨Z471,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2460 u44 44),Z3946⟩,⟨Z648,(R Z1628 u28 28),(R u120 Z2842 120),Z4023⟩,⟨Z815,(R u101 Z1890 101),Z3467,(R Z4102 u127 127)⟩⟩,⟨⟨Z174,(R u85 Z1111 85),(R (R Z2325 u105 105) u125 125),Z3885⟩,⟨Z498,(R u85 Z1481 85),Z2580,Z3964⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2956 57) 58),Z4041⟩,⟨Z883,(R u101 Z1937 101),Z3566,Z4122⟩⟩,⟨⟨Z190,Z1199,Z2366,Z3909⟩,⟨Z521,Z1530,Z2647,Z3984⟩,⟨Z773,Z1761,(R (R Z3234 u59 59) u61 61),(R Z4059 u91 91)⟩,⟨Z933,Z2011,Z3632,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4149 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u120 Z2043 120),Z3660⟩,⟨Z288,(R u120 Z1217 120),Z2372,(R Z3917 u127 127)⟩,⟨Z539,Z1538,(R u124 (R u120 Z2684 120) 124),Z3991⟩,⟨Z780,Z1773,Z3274,Z4066⟩⟩,⟨⟨(R u65 Z64 65),Z1030,Z2156,Z3758⟩,⟨(R u1 Z408 1),Z1328,Z2399,(R Z3933 u115 115)⟩,⟨Z606,Z1560,(R u120 Z2791 120),Z4008⟩,⟨Z804,Z1859,Z3417,(R Z4084 u107 107)⟩⟩,⟨⟨Z149,(R u85 Z1069 85),(R u124 Z2263 124),Z3825⟩,⟨Z478,(R u124 Z1433 124),Z2472,(R Z3951 u107 107)⟩,⟨(R Z666 u69 69),Z1637,(R (R u120 Z2906 120) u128 128),Z4028⟩,⟨Z821,(R u101 Z1896 101),Z3512,(R Z4107 u115 115)⟩⟩,⟨⟨Z179,(R u85 Z1156 85),Z2342,Z3898⟩,⟨Z503,Z1504,(R (R Z2591 u113 113) u122 122),Z3970⟩,⟨Z713,Z1727,Z3158,Z4048⟩,⟨Z899,(R u37 Z1969 37),Z3574,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,Z2048,Z3668⟩,⟨Z333,Z1222,Z2377,Z3921⟩,⟨(R (R Z564 u91 91) u107 107),Z1542,(R u124 Z2688 124),Z3995⟩,⟨Z786,Z1798,Z3321,Z4070⟩⟩,⟨⟨(R u65 Z70 65),Z1038,(R (R Z2166 u105 105) u122 122),Z3763⟩,⟨(R u65 Z443 65),(R (R Z1338 u89 89) u122 122),(R (R Z2434 u107 107) u127 127),(R Z3939 u127 127)⟩,⟨Z615,Z1571,Z2797,(R Z4016 u127 127)⟩,⟨Z808,Z1866,Z3436,Z4088⟩⟩,⟨⟨Z157,(R u21 Z1080 21),Z2267,Z3868⟩,⟨Z488,Z1437,(R Z2484 u128 128),Z3955⟩,⟨Z671,(R Z1655 u128 128),(R (R u120 Z2910 120) u128 128),(R Z4034 u91 91)⟩,⟨Z825,(R u37 Z1906 37),Z3521,(R Z4113 u127 127)⟩⟩,⟨⟨Z183,(R u85 Z1168 85),Z2354,(R Z3902 u91 91)⟩,⟨Z507,Z1514,Z2601,(R Z3974 u115 115)⟩,⟨Z724,Z1749,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4052 u91 91)⟩,⟨Z922,(R u101 Z1987 101),Z3579,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z989,(R u120 Z2054 120),Z3716⟩,⟨(R Z352 u69 69),(R u120 Z1226 120),Z2383,Z3925⟩,⟨(R (R Z588 u28 28) u44 44),Z1546,(R u120 Z2692 120),Z3999⟩,⟨Z790,Z1837,Z3327,Z4074⟩⟩,⟨⟨(R u1 Z89 1),(R u21 (R Z1059 u5 5) 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3786⟩,⟨Z462,(R (R Z1362 u25 25) u28 28),(R Z2457 u44 44),Z3943⟩,⟨Z622,Z1606,Z2824,Z4020⟩,⟨Z812,Z1870,Z3454,Z4099⟩⟩,⟨⟨Z161,(R u85 Z1106 85),(R u101 Z2304 101),Z3881⟩,⟨Z495,(R Z1441 u91 91),Z2541,Z3961⟩,⟨Z697,Z1659,(R u58 (R u57 Z2953 57) 58),Z4038⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),Z3550,(R Z4117 u115 115)⟩⟩,⟨⟨Z187,Z1182,Z2361,Z3906⟩,⟨Z518,Z1519,(R (R Z2616 u49 49) u59 59),Z3981⟩,⟨Z751,Z1755,Z3220,(R Z4056 u91 91)⟩,⟨Z929,(R u101 Z1998 101),Z3618,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1014 u28 28),Z2059,Z3722⟩,⟨Z403,Z1288,Z2389,Z3929⟩,⟨Z594,Z1554,(R u101 (R u85 Z2736 85) 101),(R Z4003 u115 115)⟩,⟨Z794,(R Z1843 u44 44),Z3337,Z4080⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1064 85),(R (R Z2196 u41 41) u59 59),Z3792⟩,⟨Z472,(R (R Z1366 u28 28) u59 59),(R Z2461 u44 44),Z3947⟩,⟨Z650,(R Z1629 u28 28),(R (R Z2858 u115 115) u127 127),(R Z4024 u107 107)⟩,⟨Z816,(R u101 Z1891 101),Z3488,Z4103⟩⟩,⟨⟨Z175,Z1129,Z2329,Z3886⟩,⟨Z499,(R u85 Z1487 85),Z2583,(R Z3965 u91 91)⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R u124 (R u123 Z3086 123) 124),Z4042⟩,⟨Z894,(R u101 Z1938 101),Z3568,(R Z4123 u127 127)⟩⟩,⟨⟨Z258,(R Z1206 u56 56),Z2367,Z3910⟩,⟨Z522,Z1532,Z2650,(R Z3985 u91 91)⟩,⟨Z775,Z1762,(R Z3236 u59 59),(R Z4060 u91 91)⟩,⟨Z934,Z2016,Z3652,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u120 Z2045 120),Z3663⟩,⟨(R Z297 u69 69),(R u120 Z1218 120),Z2373,Z3918⟩,⟨Z543,Z1539,(R u120 Z2685 120),Z3992⟩,⟨Z781,Z1774,Z3280,Z4067⟩⟩,⟨⟨(R u65 Z65 65),Z1031,Z2158,Z3759⟩,⟨(R u1 Z411 1),Z1331,Z2401,Z3934⟩,⟨Z612,Z1562,(R u120 Z2793 120),Z4013⟩,⟨Z805,Z1860,Z3432,Z4085⟩⟩,⟨⟨Z150,(R u85 Z1073 85),Z2264,Z3830⟩,⟨Z480,Z1434,Z2474,Z3952⟩,⟨(R Z668 u69 69),Z1644,(R (R u120 Z2907 120) u128 128),Z4029⟩,⟨Z822,(R u101 Z1898 101),Z3514,Z4108⟩⟩,⟨⟨Z180,(R u85 Z1157 85),Z2343,Z3899⟩,⟨Z504,Z1511,(R (R Z2592 u113 113) u122 122),(R Z3971 u107 107)⟩,⟨Z717,Z1728,(R Z3182 u61 61),(R Z4049 u127 127)⟩,⟨Z906,(R u37 Z1972 37),Z3575,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4160 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z957,(R u120 Z2049 120),Z3670⟩,⟨Z334,(R u120 Z1223 120),Z2379,Z3922⟩,⟨Z565,Z1543,Z2689,Z3996⟩,⟨Z787,(R (R Z1815 u107 107) u115 115),Z3322,Z4071⟩⟩,⟨⟨(R u65 Z71 65),Z1039,(R (R Z2167 u105 105) u122 122),Z3764⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1339 u89 89) u122 122),Z2435,Z3940⟩,⟨Z616,Z1572,Z2804,Z4017⟩,⟨Z809,Z1867,Z3437,(R Z4089 u115 115)⟩⟩,⟨⟨Z158,(R u21 Z1085 21),(R u124 Z2268 124),Z3874⟩,⟨Z489,(R u124 Z1438 124),(R Z2485 u128 128),Z3956⟩,⟨Z684,(R Z1656 u128 128),(R (R u120 Z2911 120) u128 128),Z4035⟩,⟨Z827,(R u37 Z1907 37),Z3524,(R Z4114 u107 107)⟩⟩,⟨⟨Z184,(R u85 Z1170 85),Z2356,Z3903⟩,⟨Z512,Z1515,Z2604,Z3975⟩,⟨Z745,Z1750,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4053 u91 91)⟩,⟨Z923,(R u101 Z1988 101),Z3614,(R Z4134 u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1001,Z2055,Z3718⟩,⟨Z353,(R u120 Z1227 120),Z2385,Z3926⟩,⟨(R (R Z589 u28 28) u44 44),Z1547,(R u124 Z2693 124),Z4000⟩,⟨Z791,(R Z1839 u44 44),Z3328,Z4077⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1060 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3787⟩,⟨Z463,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2458 u44 44),Z3944⟩,⟨Z645,Z1615,(R Z2829 u56 56),Z4021⟩,⟨Z813,(R u37 (R Z1888 u5 5) 37),Z3458,Z4100⟩⟩,⟨⟨Z172,(R u85 Z1107 85),(R u101 Z2311 101),Z3883⟩,⟨Z496,(R u21 Z1461 21),(R Z2564 u49 49),Z3962⟩,⟨Z698,(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2954 57) 58),Z4039⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3563,Z4118⟩⟩,⟨⟨Z188,Z1187,Z2362,Z3907⟩,⟨Z519,Z1527,(R (R Z2618 u49 49) u59 59),Z3982⟩,⟨Z763,Z1758,(R (R Z3232 u59 59) u61 61),(R Z4057 u91 91)⟩,⟨Z930,(R u101 Z1999 101),Z3619,(R Z4140 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1015 u28 28),Z2117,Z3724⟩,⟨Z404,(R (R Z1309 u25 25) u28 28),Z2390,(R Z3930 u107 107)⟩,⟨Z597,Z1557,(R u101 (R u85 Z2742 85) 101),(R Z4004 u115 115)⟩,⟨Z795,(R Z1844 u44 44),Z3339,Z4081⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1065 85),Z2260,Z3816⟩,⟨Z473,(R (R Z1367 u25 25) u59 59),Z2463,Z3948⟩,⟨Z656,(R Z1631 u28 28),(R u120 Z2897 120),Z4025⟩,⟨Z817,(R u101 Z1892 101),Z3505,(R Z4104 u107 107)⟩⟩,⟨⟨Z176,(R u21 Z1131 21),Z2332,Z3895⟩,⟨Z500,Z1500,Z2586,Z3966⟩,⟨Z707,Z1712,(R u124 (R u123 Z3087 123) 124),(R Z4043 u115 115)⟩,⟨Z895,(R u101 Z1939 101),Z3569,(R Z4124 u107 107)⟩⟩,⟨⟨Z261,Z1213,Z2368,(R Z3911 u115 115)⟩,⟨Z528,Z1533,Z2651,(R Z3986 u91 91)⟩,⟨Z777,Z1763,(R (R Z3237 u59 59) u61 61),(R Z4063 u91 91)⟩,⟨Z936,Z2022,Z3654,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4153 u115 115) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,Z2046,Z3665⟩,⟨(R Z298 u69 69),Z1219,Z2374,Z3919⟩,⟨(R (R Z561 u91 91) u107 107),Z1540,(R u120 Z2686 120),Z3993⟩,⟨Z783,Z1782,Z3317,Z4068⟩⟩,⟨⟨(R u65 Z68 65),Z1032,Z2161,Z3760⟩,⟨(R u65 Z434 65),(R (R Z1336 u89 89) u122 122),Z2412,Z3935⟩,⟨Z613,Z1563,(R u120 Z2794 120),Z4014⟩,⟨Z806,Z1862,Z3433,Z4086⟩⟩,⟨⟨Z155,(R u85 (R Z1075 u69 69) 85),(R u124 Z2265 124),Z3861⟩,⟨Z484,(R u124 Z1435 124),Z2476,Z3953⟩,⟨(R Z669 u69 69),Z1653,(R u120 Z2908 120),Z4032⟩,⟨Z823,(R u101 Z1901 101),Z3515,Z4109⟩⟩,⟨⟨Z181,(R u85 Z1159 85),Z2344,Z3900⟩,⟨Z505,Z1512,(R Z2593 u122 122),Z3972⟩,⟨Z720,Z1735,Z3204,(R Z4050 u91 91)⟩,⟨Z908,(R u101 Z1985 101),Z3577,(R Z4131 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4161 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u120 Z2051 120),Z3707⟩,⟨Z335,(R u120 Z1224 120),Z2380,Z3923⟩,⟨Z567,Z1544,(R u124 (R u120 Z2690 120) 124),(R Z3997 u107 107)⟩,⟨Z788,(R (R Z1817 u107 107) u115 115),Z3323,(R Z4072 u115 115)⟩⟩,⟨⟨Z87,Z1040,(R (R Z2168 u105 105) u122 122),Z3783⟩,⟨Z459,(R Z1340 u122 122),Z2443,Z3941⟩,⟨Z617,Z1582,Z2806,(R Z4018 u91 91)⟩,⟨Z810,Z1868,Z3439,(R Z4090 u115 115)⟩⟩,⟨⟨Z159,(R u85 Z1103 85),(R u124 Z2269 124),Z3875⟩,⟨Z491,(R u124 Z1439 124),(R Z2486 u128 128),Z3959⟩,⟨Z690,(R Z1657 u128 128),(R u58 (R u57 Z2951 57) 58),Z4036⟩,⟨Z829,(R u37 Z1909 37),Z3525,Z4115⟩⟩,⟨⟨Z185,(R u85 Z1171 85),Z2358,Z3904⟩,⟨Z515,Z1516,Z2613,Z3979⟩,⟨Z747,Z1752,(R (R Z3210 u122 122) u128 128),(R Z4054 u91 91)⟩,⟨Z924,(R u101 Z1995 101),Z3615,Z4135⟩⟩⟩,⟨⟨⟨Z35,(R Z1011 u28 28),(R u120 Z2056 120),Z3719⟩,⟨Z396,(R u120 Z1228 120),Z2387,Z3927⟩,⟨(R (R Z590 u28 28) u44 44),Z1550,(R u37 (R u21 Z2710 21) 37),Z4001⟩,⟨Z792,(R Z1840 u44 44),Z3333,(R Z4078 u127 127)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1061 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3789⟩,⟨Z470,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2459,(R Z3945 u91 91)⟩,⟨Z647,(R Z1627 u28 28),(R Z2830 u56 56),Z4022⟩,⟨Z814,(R u101 Z1889 101),Z3465,(R Z4101 u127 127)⟩⟩,⟨⟨Z173,(R u85 Z1109 85),(R u101 Z2317 101),Z3884⟩,⟨Z497,(R u85 Z1475 85),Z2579,Z3963⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2955 57) 58),(R Z4040 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z3564,Z4119⟩⟩,⟨⟨Z189,Z1193,Z2365,(R Z3908 u107 107)⟩,⟨Z520,Z1529,(R (R Z2620 u49 49) u59 59),Z3983⟩,⟨Z772,Z1760,(R (R Z3233 u59 59) u61 61),(R (R Z4058 u91 91) u115 115)⟩,⟨Z932,Z2009,Z3620,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1026,(R (R Z2139 u41 41) u44 44),Z3746⟩,⟨Z405,Z1325,Z2392,Z3931⟩,⟨Z603,Z1558,(R Z2777 u56 56),Z4006⟩,⟨Z796,Z1851,Z3341,Z4082⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1066 85),(R u124 Z2261 124),Z3820⟩,⟨Z474,Z1431,Z2465,Z3949⟩,⟨Z657,(R Z1632 u28 28),(R u120 Z2898 120),Z4026⟩,⟨Z819,(R u101 Z1894 101),Z3508,Z4105⟩⟩,⟨⟨Z177,(R u21 Z1133 21),Z2333,Z3896⟩,⟨Z501,Z1501,(R (R Z2588 u113 113) u122 122),Z3967⟩,⟨Z709,Z1723,(R u124 (R u123 Z3088 123) 124),Z4044⟩,⟨Z897,(R u37 Z1959 37),Z3570,(R Z4125 u107 107)⟩⟩,⟨⟨Z262,(R u120 Z1215 120),Z2369,Z3913⟩,⟨Z531,Z1536,Z2657,Z3987⟩,⟨Z778,Z1765,Z3267,(R (R Z4064 u91 91) u127 127)⟩,⟨Z941,Z2029,Z3656,(R Z4147 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
