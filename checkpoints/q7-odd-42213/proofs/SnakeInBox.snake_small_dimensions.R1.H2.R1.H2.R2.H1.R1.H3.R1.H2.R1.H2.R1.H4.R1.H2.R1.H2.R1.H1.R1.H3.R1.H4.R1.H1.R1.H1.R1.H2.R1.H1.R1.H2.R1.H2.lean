import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2756145 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 1908841)) (node (node (lf 95117487743109) (lf 3424627) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 1679437) (lf 16040960209)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (lf 9002857885867424645268) (lf 565269) (lf 7986798647)) (node (node (lf 18144022470681) (lf 126455112319016) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187741) (lf 140202833862875) (lf 140204310388927))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929608) (lf 136354877866086) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1728707) (lf 16712016101)) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (lf 26941189333009) (lf 15906480269) (lf 1007667)) (node (node (lf 32437673631771) (lf 100066161770526) (lf 32437673631771) (lf 32437673631771)) (lf 9076626847213796245654) (lf 991319) (lf 1121531563521933496)) (node (node (lf 123705863954589) (lf 136351522422836) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401632412) (lf 9371950412022486253726) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (lf 385069) (lf 15503843527) (lf 1958123)) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (lf 106114751733905) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 85837127663781805736230924) (lf 12080930868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116998273120780456) (lf 14698569883) (lf 17114816699)) (node (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 59930430972003) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 3359079) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 114362498449544) (lf 139104127393965)) (node (node (lf 85771907383428) (lf 12885426200) (lf 85771907383428) (lf 85771907383428)) (lf 12550824083) (lf 15101206673) (lf 16980582645)) (node (node (lf 86441664369572614550765582) (lf 1335403) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738222026805) (lf 139103322218653) (lf 1139548161054703836)) (node (node (lf 125906229502117) (lf 15436636262) (lf 125906229502117) (lf 125906229502117)) (lf 7084410014100092207262) (lf 1892455) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 15772418144) (lf 100617059360903) (lf 100617059360903)) (lf 869299194305118384) (lf 66527500738601)) (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 6241755205) (lf 130857723101360)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503578646) (lf 1761367) (lf 16712130775)) (node (node (lf 35736342749209) (lf 138549740404776) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021021) (lf 123710025162911) (lf 1148555360443547838))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 16644923512) (lf 97318121824393) (lf 97318121824393)) (lf 6778560517) (lf 136904835899561)) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (lf 35737416572945) (lf 7449731143) (lf 111830139851395718072385586)) (node (node (lf 87421711769747) (lf 117658348077086) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 8120885273) (lf 136905574121656)) (node (node (lf 123708011454621) (lf 12214362166) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956091) (lf 123710025212065) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3211615) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 15503777927) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 9664552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 15101206735) (lf 9224480056518695862450)) (node (node (lf 6936696433977169445004) (lf 12886237248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 3959840795) (lf 6241869853) (lf 68727732019261)) (node (node (lf 55528894308389) (lf 126456722931776) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 107598678076773038304280612) (lf 3490073))) (node (node (node (lf 11342520455) (lf 3539303) (lf 11342520455) (lf 11342520455)) (lf 11879686285) (lf 127557309071496) (lf 69826438291503)) (node (node (lf 17044108140563) (lf 15033171992) (lf 17044108140563) (lf 17044108140563)) (lf 11363716799950764785700) (lf 712787) (lf 16980549813)) (node (node (lf 87421577519247) (lf 16912449571) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860061) (lf 1826911) (lf 1139544861982818492)) (node (node (lf 8412490009117514285188) (lf 16644595832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371806279240076607646) (lf 108203214782563847118798886) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 869298094524989600) (lf 136904835916005)) (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 14027432133) (lf 1007733)) (node (node (lf 963870385950048390) (lf 10469859356) (lf 963870385950048390) (lf 963870385950048390)) (lf 105015777091751) (lf 122609976533143) (lf 17114783927)) (node (node (lf 35736342732825) (lf 12080144436) (lf 35736342732825) (lf 35736342732825)) (lf 106115557073053) (lf 140202699612375) (lf 70927023841401))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 17047576702) (lf 101716168319113) (lf 101716168319113)) (lf 15369543813) (lf 1908905)) (node (node (lf 7674638247921714299016) (lf 85771570872336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702697) (lf 14966989007) (lf 2007251)) (node (node (lf 120409073885339) (lf 10604077086) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 8120967193) (lf 8389615675)) (node (node (lf 303139) (lf 125356540198966) (lf 303139) (lf 303139)) (lf 69823350956079) (lf 123709958095008) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (lf 1925295) (lf 8486466157489704943750) (lf 16980484325)) (node (node (lf 29139004497941) (lf 139647641436176) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 14027448465) (lf 991349)) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107355) (lf 8389369933) (lf 114852675792889672658419772)) (node (node (lf 88255274378863047984037892) (lf 138551351017536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117023) (lf 130307766132933) (lf 3326235))) (node (node (node (lf 11342585993) (lf 3309933) (lf 11342585993) (lf 11342585993)) (lf 15906218149) (lf 1794253) (lf 16040911023)) (node (node (lf 47830836387863) (lf 1925144) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 14430134419) (lf 8523817079)) (node (node (lf 122606218043535) (lf 98967321215016) (lf 122606218043535) (lf 122606218043535)) (lf 35738221912093) (lf 69825498701855) (lf 69827243663423)) (node (node (lf 56628003282983) (lf 17047249022) (lf 56628003282983) (lf 56628003282983)) (lf 11806492703664705601568) (lf 128108608413863) (lf 3162411)))) (node (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 138553766936676) (lf 26940786647049) (lf 26940786647049)) (lf 680003) (lf 15638257833)) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 15906480325) (lf 974931)) (node (node (lf 2214797333) (lf 139648446742556) (lf 2214797333) (lf 2214797333)) (lf 105015642742935) (lf 1108003719927611542) (lf 2039929)) (node (node (lf 53330676293657) (lf 125356405981236) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971885) (lf 122609976598687) (lf 70927023611969))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 56630687948871) (lf 909419)) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 13893165199) (lf 2023635)) (node (node (lf 981886983818403986) (lf 139648580960286) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184553) (lf 14967087323) (lf 17114833147)) (node (node (lf 1351843) (lf 136351656640566) (lf 1351843) (lf 1351843)) (lf 69823216672815) (lf 6913040483) (lf 3383707))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 15638077639) (lf 16980484269)) (node (node (lf 3557007381) (lf 1335320) (lf 3557007381) (lf 3557007381)) (lf 12550840499) (lf 15101206733) (lf 8389566517)) (node (node (lf 52229017165847) (lf 15302156388) (lf 52229017165847) (lf 52229017165847)) (lf 12550824091) (lf 123709890977949) (lf 114852675792886373586534460)) (node (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (lf 105015642808479) (lf 8707908163813707907236) (lf 3522845))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 1925327) (lf 140203773452495)) (node (node (lf 30238650327047) (lf 86871887822876) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759972) (lf 679957) (lf 8523800679)) (node (node (lf 8191210140627843104918) (lf 13087604776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 69825364418591) (lf 115457138711704186097745982)) (node (node (lf 56628540203047) (lf 14362173526) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421857) (lf 8781695141208057757862) (lf 3309867))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 125359358771296) (lf 100616656707719) (lf 100616656707719)) (lf 106115557171361) (lf 66527500755045)) (node (node (lf 112709673787525) (lf 3506547) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 5436448837) (lf 130857723298000)) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 958485) (lf 7986667575)) (node (node (lf 18144022470673) (lf 11275165736) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472891) (lf 123710025195679) (lf 140203773386943))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331913224) (lf 138553901154406) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1859779) (lf 1908965)) (node (node (lf 783713206245908614) (lf 3539325) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622097) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 9076653869361651826838) (lf 712729) (lf 136905708437688)) (node (node (lf 123705863954577) (lf 138550545711156) (lf 123705863954577) (lf 123705863954577)) (lf 9298010295745849426076) (lf 1843297) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3490135) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 13893165191) (lf 1925347)) (node (node (lf 10403111059) (lf 123154966773776) (lf 10403111059) (lf 10403111059)) (lf 12953460905) (lf 1712209) (lf 1859795)) (node (node (lf 103914386186381) (lf 12214255651) (lf 103914386186381) (lf 103914386186381)) (lf 1116998273120764072) (lf 9224371956933029675162) (lf 16846119099)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 59930430971941) (lf 3375385))) (node (node (node (lf 9739988966106397196292) (lf 3408231) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234829) (lf 1044949476048404616) (lf 9298226494919463764140)) (node (node (lf 98966516703378) (lf 548888) (lf 98966516703378) (lf 98966516703378)) (lf 1482805) (lf 1712273) (lf 16712114405)) (node (node (lf 88521357615255) (lf 1925283) (lf 88521357615255) (lf 88521357615255)) (lf 35738222026781) (lf 139103053652125) (lf 1139548161054703804)) (node (node (lf 125905692565637) (lf 1925187) (lf 125905692565637) (lf 125905692565637)) (lf 9371810785588751548574) (lf 61029942616103) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 869299194305118368) (lf 1621361843598311524)) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 7315497029) (lf 130857454665904)) (node (node (lf 118209782145159) (lf 123155772080156) (lf 118209782145159) (lf 118209782145159)) (lf 11437512780695877238806) (lf 5839052823) (lf 16712130743)) (node (node (lf 35736342749201) (lf 139649252048936) (lf 35736342749201) (lf 35736342749201)) (lf 106115557138605) (lf 140202833862863) (lf 1148555359906676926))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289447) (lf 16912449643) (lf 128104984289447) (lf 128104984289447)) (lf 11953940561512599404548) (lf 15638241449)) (node (node (lf 97317584773257) (lf 3441023) (lf 97317584773257) (lf 97317584773257)) (lf 11215841098488869093392) (lf 7449862223) (lf 2023669)) (node (node (lf 102815008792731) (lf 123155906297886) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 991329) (lf 2056315)) (node (node (lf 123708011454609) (lf 13087719478) (lf 123708011454609) (lf 123708011454609)) (lf 35738356211759) (lf 123709890896033) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 127008023109831) (lf 68726792429613)) (node (node (lf 1220629) (lf 15771762704) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 1712335) (lf 2007157)) (node (node (lf 8117288054694580748428) (lf 1335363) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 70926889492573)) (node (node (lf 55528088969221) (lf 12885778496) (lf 55528088969221) (lf 55528088969221)) (lf 140200686117047) (lf 107598382910851810972958756) (lf 3522841))) (node (node (node (lf 92918464454789) (lf 3260777) (lf 92918464454789) (lf 92918464454789)) (lf 15906250925) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 30238247673875) (lf 15301640216) (lf 30238247673875) (lf 30238247673875)) (lf 11363716799950764785684) (lf 745555) (lf 16443547829)) (node (node (lf 105014032031895) (lf 16912769148) (lf 105014032031895) (lf 105014032031895)) (lf 35738221977645) (lf 69825498701915) (lf 2089087)) (node (node (lf 8412526040113556504708) (lf 16912449603) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 108203214755541699262988326) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15301697636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1597507) (lf 15638257893)) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (lf 16040452263) (lf 14832771277) (lf 958563)) (node (node (lf 1677910037) (lf 15771861020) (lf 1677910037) (lf 1677910037)) (lf 105015777091735) (lf 1108007568553951430) (lf 16577781975)) (node (node (lf 35736342732817) (lf 13087703092) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472877) (lf 122610245099679) (lf 70927023841377))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311429) (lf 16712016041)) (node (node (lf 7674638256168252850316) (lf 86871082516496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460911) (lf 16040730831) (lf 2007219)) (node (node (lf 837756402579759250) (lf 15771877406) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 1794139) (lf 8523833435)) (node (node (lf 319523) (lf 126456051843126) (lf 319523) (lf 319523)) (lf 69823350956063) (lf 1013431976714698912) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (lf 1532067) (lf 14027382981) (lf 15906676941)) (node (node (lf 1946361877) (lf 10469212184) (lf 1946361877) (lf 1946361877)) (lf 3959873587) (lf 15101206733) (lf 8121131061)) (node (node (lf 8117414157133615890572) (lf 15033172003) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16845873339) (lf 8389369885) (lf 114852675792889672658288700)) (node (node (lf 99517413531813) (lf 139650862661696) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 130307497435301) (lf 3391773))) (node (node (node (lf 756683911430455428) (lf 3342701) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992653) (lf 1925325) (lf 17114718415)) (node (node (lf 30238247673863) (lf 16643981336) (lf 30238247673863) (lf 30238247673863)) (lf 103916265447573) (lf 14698569875) (lf 8121147495)) (node (node (lf 122608365592727) (lf 100066832859176) (lf 122608365592727) (lf 122608365592727)) (lf 68723839311917) (lf 69825364451415) (lf 115457138711704186634747998)) (node (node (lf 30239321546759) (lf 123159664394326) (lf 30239321546759) (lf 30239321546759)) (lf 11806492703664705503264) (lf 131407143297191) (lf 3195179)))) (node (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 10920688686960707141640) (lf 139653278580836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 811075) (lf 16712016103)) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 13758931085) (lf 974899)) (node (node (lf 10330320810210796666888) (lf 10940039198) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7010591510958326464662) (lf 1108007568553853078) (lf 13872528070710259515496)) (node (node (lf 53330676293649) (lf 126455917625396) (lf 53330676293649) (lf 53330676293649)) (lf 139100905971869) (lf 140202699579551) (lf 70926889590849))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 56630687883271) (lf 876643)) (node (node (lf 1812111379) (lf 105562780467216) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 16040845519) (lf 2023603)) (node (node (lf 981886983952621714) (lf 11274616867) (lf 981886983952621714) (lf 981886983952621714)) (lf 864792845495992488) (lf 16846135515) (lf 16980599003)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (lf 69823216672799) (lf 15504023779) (lf 3211529))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14027382921) (lf 15906480301)) (node (node (lf 3556941829) (lf 11274616856) (lf 3556941829) (lf 3556941829)) (lf 12148170899) (lf 123709085556881) (lf 958565)) (node (node (lf 34636696870935) (lf 15435874339) (lf 34636696870935) (lf 34636696870935)) (lf 16845856923) (lf 139103053766813) (lf 139105067180253)) (node (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833775) (lf 9003056068993060733092) (lf 3359007))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 1794243) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424759956) (lf 6241804309) (lf 8523800663)) (node (node (lf 8191210140627843104910) (lf 117659019165736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810909) (lf 69825364353055) (lf 115457138711701987074490430)) (node (node (lf 56628540137479) (lf 15772336214) (lf 56628540137479) (lf 56628540137479)) (lf 106115691389105) (lf 9076843046387410583718) (lf 3326251))))) (node (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 126458870415456) (lf 127005875314855) (lf 127005875314855)) (lf 106115557105825) (lf 57731273498665)) (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 6241787981) (lf 130857723297968)) (node (node (lf 100615985488007) (lf 10469531676) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579116744491030) (lf 6241689621) (lf 17114800375)) (node (node (lf 35736342749213) (lf 15771959336) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 123710025162959) (lf 1148555360443678942))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 139653412798566) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 15638241449)) (node (node (lf 927837191354310790) (lf 3359103) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416605737) (lf 1695823) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 10603749406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653868811560468630) (lf 8120967255) (lf 1121531563521933496)) (node (node (lf 123708011454623) (lf 139650057355316) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 6510321697) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 15503909063) (lf 2056427)) (node (node (lf 14161207443) (lf 125353990062096) (lf 14161207443) (lf 14161207443)) (lf 11879653521) (lf 53331750395921) (lf 1859763)) (node (node (lf 121506840682645) (lf 12215148598) (lf 121506840682645) (lf 121506840682645)) (lf 4228358203) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 55528357437477) (lf 123158187999296) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 57731139018789) (lf 3408153))) (node (node (node (lf 92918464454791) (lf 3424615) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 127556637982856) (lf 1957999)) (node (node (lf 98966516703364) (lf 1597464) (lf 98966516703364) (lf 98966516703364)) (lf 33538661720085) (lf 15101206673) (lf 16712114357)) (node (node (lf 88521357582479) (lf 16643981347) (lf 88521357582479) (lf 88521357582479)) (lf 68723839311931) (lf 1008927827197264028) (lf 1139548161054572732)) (node (node (lf 125906229436549) (lf 1597547) (lf 125906229436549) (lf 125906229436549)) (lf 9371810785588751483038) (lf 61029808136231) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 138553498501216) (lf 127005875298439) (lf 127005875298439)) (lf 869299194305052832) (lf 1621361843598311464)) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 5167947789) (lf 129757943038128)) (node (node (lf 819742003734659206) (lf 125354795368476) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437512784544503480342) (lf 103367511432038389123694614) (lf 17114783975)) (node (node (lf 53330676293663) (lf 100067638165556) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 123710025097375) (lf 1148553160883421374))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 16913358972) (lf 101716168335497) (lf 101716168335497)) (lf 15369609413) (lf 2040041)) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215908654132681342992) (lf 7449731087) (lf 2056437)) (node (node (lf 120407194837147) (lf 125354929586206) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 794649) (lf 8523849851)) (node (node (lf 864779649745649808) (lf 117659958689846) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356211743) (lf 123709958095056) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 118211393151111) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 136349106503696) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 15101206735) (lf 8389599349)) (node (node (lf 8117414157133615939732) (lf 1597603) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819341499) (lf 8389402717) (lf 70926889492541)) (node (node (lf 55528894341157) (lf 15772155968) (lf 55528894341157) (lf 55528894341157)) (lf 106115691307167) (lf 107598678058756990325784612) (lf 3277083))) (node (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 1695949) (lf 17114718439)) (node (node (lf 17044108140551) (lf 15435874328) (lf 17044108140551) (lf 17044108140551)) (lf 11363716796102272647188) (lf 679955) (lf 1135043461982748852)) (node (node (lf 105014032031887) (lf 17046683683) (lf 105014032031887) (lf 105014032031887)) (lf 35738221977629) (lf 69825498701911) (lf 70927023726687)) (node (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 108203214782563847118569510) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 15772450916) (lf 1384489) (lf 1384489)) (lf 565315) (lf 16712016103)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (lf 12819226767) (lf 15906513101) (lf 958515)) (node (node (lf 2214797335) (lf 136349911810076) (lf 2214797335) (lf 2214797335)) (lf 101717107859607) (lf 999917328870719638) (lf 16577781943)) (node (node (lf 53330676293661) (lf 117659824472116) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 140202699612319) (lf 70927023841345))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 139654620758136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878448541828) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 10939924496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702673) (lf 14966972615) (lf 2056439)) (node (node (lf 981871590655615122) (lf 136350046027806) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 6376104027) (lf 8523833403)) (node (node (lf 417827) (lf 12214689846) (lf 417827) (lf 417827)) (lf 69823216705591) (lf 123709957996704) (lf 3514795))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 15637995717) (lf 15906676909)) (node (node (lf 29138736029701) (lf 10603446296) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 1712333) (lf 8389566565)) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 68725718491165) (lf 114852675792889672121417788)) (node (node (lf 95119098552453) (lf 14362001475) (lf 95119098552453) (lf 95119098552453)) (lf 140200551866551) (lf 9003074085041039229124) (lf 3440925))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 1695939) (lf 17114718383)) (node (node (lf 47832447000599) (lf 16912449560) (lf 47832447000599) (lf 47832447000599)) (lf 101716973625493) (lf 981902380672499858) (lf 8121147479)) (node (node (lf 122608365592719) (lf 105564391079976) (lf 122608365592719) (lf 122608365592719)) (lf 68723839311901) (lf 69825364451359) (lf 115457138711704186634747966)) (node (node (lf 56628540153895) (lf 125358687682646) (lf 56628540153895) (lf 56628540153895)) (lf 11806492703664571285536) (lf 9076870068535266394310) (lf 3244331)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 15435915366) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1614019) (lf 136904835915945)) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 15906611405) (lf 1007715)) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 9076798001593970114710) (lf 136905641238713)) (node (node (lf 88521357631633) (lf 12080472116) (lf 88521357631633) (lf 88521357631633)) (lf 139100905906333) (lf 140202699514015) (lf 70926889394241))) (node (node (node (lf 1543577607) (lf 3473749) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123400) (lf 12027664488512300269574) (lf 1007723)) (node (node (lf 1812127763) (lf 9664225296) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 14966972559) (lf 2056419)) (node (node (lf 1286173) (lf 11275624488) (lf 1286173) (lf 1286173)) (lf 1116998273120780468) (lf 14832853147) (lf 16980598971)) (node (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (lf 69823216607263) (lf 8634112179769926238370) (lf 3326221))) (node (node (node (lf 22541666164743) (lf 3457381) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 15637995657) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 12080021528) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 14027432081) (lf 7852564533)) (node (node (lf 86441664369572614550798358) (lf 15436374118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224227824150620029082) (lf 139103322218701) (lf 139105067049149)) (node (node (lf 125905424130181) (lf 15302418532) (lf 125905424130181) (lf 125905424130181)) (lf 140200551833759) (lf 9003074083391570215076) (lf 3440927))) (node (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 92369446043676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9002839869819446395028) (lf 761925) (lf 8523800631)) (node (node (lf 8191210140627843072142) (lf 123156577386536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 115457101795695841518534718)) (node (node (lf 100617059377319) (lf 136353804124246) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 9076870068535266164902) (lf 3178801))))) (node (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 15033262176) (lf 127004935774343) (lf 127004935774343)) (lf 106115288670369) (lf 66527500754985)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 7449468943) (lf 7315529805) (lf 1071986469257216176)) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (lf 11437512784544503578662) (lf 12544308438262308438036) (lf 16712130791)) (node (node (lf 18144022437905) (lf 136350717116456) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021045) (lf 140202833862871) (lf 1148555360443678910))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222823) (lf 16643981419) (lf 101716705222823) (lf 101716705222823)) (lf 6778626117) (lf 16712016101)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 7449747535) (lf 679987)) (node (node (lf 10404369013426366930962) (lf 13087522846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288719541) (lf 6510272537) (lf 136905708339384)) (node (node (lf 123705863938193) (lf 105565330604086) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244535) (lf 106390194929471084095471648) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 14430036103) (lf 1941613)) (node (node (lf 14161240211) (lf 126453501706256) (lf 14161240211) (lf 14161240211)) (lf 12953460881) (lf 1513254010252525584) (lf 1728691)) (node (node (lf 103914654638221) (lf 12885426211) (lf 103914654638221) (lf 103914654638221)) (lf 4094124083) (lf 8389369947) (lf 2072701)) (node (node (lf 29139809902597) (lf 125357211287616) (lf 29139809902597) (lf 29139809902597)) (lf 106115691372719) (lf 107598678076773038304280644) (lf 3424537))) (node (node (node (lf 9731907719) (lf 3457383) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 127557309087880) (lf 69826438291535)) (node (node (lf 1237015) (lf 14362001432) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 1728595) (lf 16980549861)) (node (node (lf 105014166282391) (lf 16644333688) (lf 105014166282391) (lf 105014166282391)) (lf 68723570860085) (lf 1135028616763637916) (lf 1139548160517701820)) (node (node (lf 6641602578041397330052) (lf 16643981379) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588483047582) (lf 108203214782563847118798918) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 139653010145376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 869299194036617376) (lf 15638257893)) (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 7315628109) (lf 974965)) (node (node (lf 963857191810515078) (lf 126454307012636) (lf 963857191810515078) (lf 963857191810515078)) (lf 93696104730988573316399126) (lf 122609976631495) (lf 17114783959)) (node (node (lf 18143888220177) (lf 105565196386356) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472885) (lf 140202833862815) (lf 9408965512754617893054))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 17046683755) (lf 101716705222821) (lf 101716705222821)) (lf 13758931077) (lf 16712016041)) (node (node (lf 7674566190327676371080) (lf 9663873040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 14027448519) (lf 2007267)) (node (node (lf 102814874558611) (lf 126454441230366) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 991257) (lf 8389615707)) (node (node (lf 1008894837821505680) (lf 123157516910646) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823350956087) (lf 1013431976714698912) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 127008023044231) (lf 13429788191944845393964)) (node (node (lf 3556941843) (lf 138548129792016) (lf 3556941843) (lf 3556941843)) (lf 3959857203) (lf 123709085573265) (lf 8121131109)) (node (node (lf 8117414157133615939724) (lf 14362001443) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685107379) (lf 68725987057693) (lf 114852675792889672658419804)) (node (node (lf 55528894275589) (lf 136352327729216) (lf 55528894275589) (lf 55528894275589)) (lf 140200686117039) (lf 107598678076773038304034852) (lf 3293467))) (node (node (node (lf 11342520453) (lf 3178861) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 1679555) (lf 16040911055)) (node (node (lf 30238650343447) (lf 876568) (lf 30238650343447) (lf 30238650343447)) (lf 11363716799950764670996) (lf 14698602707) (lf 2023543)) (node (node (lf 105014031999119) (lf 17046986878) (lf 105014031999119) (lf 105014031999119)) (lf 68723839311925) (lf 69825498701903) (lf 70927023726655)) (node (node (lf 30239724216359) (lf 17046683715) (lf 30239724216359) (lf 30239724216359)) (lf 11806492703664705601584) (lf 128108608643271) (lf 3522857)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 136354743648356) (lf 57727649128487) (lf 57727649128487)) (lf 581699) (lf 1908967)) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (lf 16040583343) (lf 14832738501) (lf 1007735)) (node (node (lf 1677910025) (lf 138548935098396) (lf 1677910025) (lf 1677910025)) (lf 105015642841239) (lf 1108007568553951382) (lf 16577650871)) (node (node (lf 35736342700049) (lf 123157382692916) (lf 35736342700049) (lf 35736342700049)) (lf 103915996946589) (lf 140202699579599) (lf 70927023808577))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 139654889193596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 98965710602256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 16040714439) (lf 2023651)) (node (node (lf 981886983952629915) (lf 138549069316126) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280873) (lf 104576584825608357357961242) (lf 8255135803)) (node (node (lf 811043) (lf 15772074038) (lf 811043) (lf 811043)) (lf 69823216705567) (lf 123709823778976) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3375461) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 13356277897) (lf 16980484301)) (node (node (lf 3556974613) (lf 286744) (lf 3556974613) (lf 3556974613)) (lf 12282405043) (lf 14027432081) (lf 1024117)) (node (node (lf 52229017165851) (lf 15301640227) (lf 52229017165851) (lf 52229017165851)) (lf 16845889723) (lf 139103322218715) (lf 114852565098911132447113276)) (node (node (lf 125905692598437) (lf 14362894422) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 9003074085041039229092) (lf 3490077))) (node (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 1794255) (lf 16040714415)) (node (node (lf 30238650327059) (lf 17046683672) (lf 30238650327059) (lf 30238650327059)) (lf 6936804533563976614036) (lf 761939) (lf 8121147447)) (node (node (lf 8191075032088930599054) (lf 11274838056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 33538661785629) (lf 69825364418639) (lf 115457138711704186634616894)) (node (node (lf 56627600613383) (lf 126458199326806) (lf 56627600613383) (lf 56627600613383)) (lf 106115691421873) (lf 9076870068535266394278) (lf 3260715)))) (node (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 15772467302) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1630403) (lf 15638257833)) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 14832738445) (lf 1007699)) (node (node (lf 17044376608787) (lf 98966650126366) (lf 17044376608787) (lf 17044376608787)) (lf 9076653869361651925142) (lf 794711) (lf 136905708437736)) (node (node (lf 106113677910173) (lf 15772057652) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 9371954918371161129118) (lf 70926620958785))) (node (node (node (lf 4764803079) (lf 3490133) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 14430101703) (lf 1941739)) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 16040714383) (lf 2056403)) (node (node (lf 85837127663781805736280084) (lf 12080021539) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424628740264) (lf 14967070875) (lf 17114816731)) (node (node (lf 1859747) (lf 12885450816) (lf 1859747) (lf 1859747)) (lf 96114251527134608856825886) (lf 1876069) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 3539301) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 127557309087940) (lf 139104127590573)) (node (node (lf 99516339626117) (lf 12214255640) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 1843409) (lf 958517)) (node (node (lf 86441664369572614550798350) (lf 1925155) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1548349) (lf 123709890863261) (lf 139104127525053)) (node (node (lf 99517413499013) (lf 15435874371) (lf 99517413499013) (lf 99517413499013)) (lf 140200551768223) (lf 9003074085041038983332) (lf 3490079))) (node (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1053962173398220994) (lf 16040960233)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (lf 9002857884217955877012) (lf 761877) (lf 7986798679)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 123710025195735) (lf 140204578693311)) (node (node (lf 96218610196615) (lf 138552827412566) (lf 96218610196615) (lf 96218610196615)) (lf 106115691323553) (lf 9076870067985174806694) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28e60c283ad07e1 0x14ac51dc52113e5 0xc6c35d8322947b 0xbdc35983008637) (w 0x37c0ef839705ef 0xc8e16b831e8603 0x28fe06f81d905ed 0xeec520c72d0eed)) (q (w 0x9bc0a44a438dfa 0xf3c12b4a4584da 0x227442c43c5878a 0x1da4356876690b3) (w 0x1b7c06b82ea8ecf 0x165c2894769859a 0x229c4064a478e1e 0x15c43c98a429493))) (q (q (w 0x293644e889a9497 0x293e24d849702a1 0x17662ec86af0bbd 0x177e35c86bf0f09) (w 0x52c0a983510275 0x16342c1847e86a3 0x294e166830894a3 0x1ce43b04a5581f6)) (q (w 0x2966387851694af 0x226452dc8a71149 0x297e3a9877714bb 0x298609480dd0291) (w 0x145628a86b90a35 0x46a531c585087e 0xbaa532c19101a6 0xc441094a6781a2)))) (q (q (q (w 0x1b8452b4a69851e 0x29ae19b872494af 0x29b637286e91465 0x95a537c6b50ec1) (w 0x179a1e1c3c3079a 0x22743e943cd8b72 0x229445388888fa7 0x29ce39c876494e3)) (q (w 0x282c49a81a5139d 0x29de44e882094eb 0x1ca639486ab0e4d 0x16b2418c8971061) (w 0x1ba45394a7989be 0x229c4264a7b871e 0x21f43544a7d914a 0x18cc394487d8f72))) (q (q (w 0x2a063cb877694ff 0x1e22402c88f1009 0x29244004a8387a2 0x1c441ee831e950b) (w 0x20ee44e883a950f 0x2a26475862711e5 0x111438982050bf5 0x237c47688e711b6)) (q (w 0x214642988509517 0xfb4546ca771005 0x2a2a548c2e7151f 0x2a2e47688db0c3e) (w 0x23ca549c4450a31 0x2a5646d88e10672 0x145a54bc6e10e45 0xccc4704a998b12))))) (q (q (q (q (w 0x1ce43b14a9b91b6 0x166c223851a953b 0x111c28a451b8e1e 0x2a861d78776953f) (w 0x2a7a551c33714fd 0x229c40f4aa58b0e 0x2aa6524881e954f 0x1a54411880505dd)) (q (w 0x1ca2548ca9107da 0x1aec17d4aab8c5a 0x1efe3df80fc955b 0xc1a15bc2b704ad) (w 0x137c2db4aaf901a 0x236046814e9563 0xb9a559c2cd05d9 0x2802173c2ef0d2a))) (q (q (w 0x268a177c7050e12 0x1d9a55ac6e50dc2 0x2aa41f94ab78ca2 0x1ed63da87d69573) (w 0x11ac3fc884b1069 0x1c2439147d78486 0x2af610183209577 0xbea55fc70b0e45)) (q (w 0x111c00a4ac185b6 0x2b160e982f69587 0x1fee12187b10ff5 0x1732563c6b10a31) (w 0x1ba43b24ac98d4a 0xe941f94acb8736 0x169c53e8a42959b 0x119424884669487)))) (q (q (q (w 0x2b3e132825694fb 0x52568c89d1005 0x1d9a4f4c96713d2 0x158e2b18ad38cae) (w 0x2b5641f88531011 0x17f256bc4470a31 0xbea56cc2050e2a 0x7f418d4adb8736)) (q (w 0x2b7e1ea825695bb 0xfcc553caa71149 0x20fe429883e95c3 0x2b0a571c54d11e9) (w 0x191c3b34ac3883e 0x2b9e447888c95cb 0x2bae38d8ae99046 0x229c4304aed87e6))) (q (q (w 0x1dda578c85715df 0x19443414af38e66 0x1ae4363832095eb 0x2bc657885ea95ef) (w 0x16b257cc73b0a85 0x2bf626c8afb8aba 0x1c8a3fcc7f90485 0x81c11e4aff8e0a)) (q (w 0x15845654b018c3e 0x2c1625b867c9607 0x11fa583c4990d05 0x16dc25a8539092e) (w 0x1acc3b04b098b6a 0x2c3635687889617 0x200c18487b3101d 0x1bdc3698ab3059a)))))) (q (q (q (q (q (w 0x246c4938014961f 0x2c4638b8320924f 0x2b6e16b86e915b5 0x2c4e31882c30479) (w 0x227a58acaa907e1 0x223c44f4805900a 0x2c5e4028752913f 0x153c3a94b1985ce)) (q (w 0x2c76383871e9637 0x2c7e14e817f07e9 0x2c86296844511cd 0x2262591c6470d0d) (w 0x16943a94b259492 0x229c40f889907e2 0xebc37e8307101a 0x2c9418345a58e5a))) (q (q (w 0x1cb41d786fd0ea6 0x237419588de901b 0x2c9e1d78306964b 0x1bf41d78b15060d) (w 0x29de53b889a9653 0x22743f44b2b87e2 0x2cbe10e8b2d9006 0x2cc63f5888f1045)) (q (w 0x2112590c51f1641 0x2cce40b850d0f6e 0x11a259ac7430d91 0x2c5c1744b3789aa) (w 0x2ce636c837b0a9e 0x21d259dc18d11a9 0x1e1243ac46b1062 0x223c4084b3d8e72)))) (q (q (q (w 0x1ddc18388119156 0x2d0644387a6967f 0x95a5a1c0010fea 0x223c3f54b458732) (w 0x2d161c38b448fd7 0x11ac0008b411065 0x2d1e16682e89683 0x17525a4c2d705f9)) (q (w 0xebc1f94b4b8cba 0x2d3e1668306969b 0x2d3a5a8c087015d 0xe7412b4b538dfa) (w 0x1ec43d7439d8712 0x1ec616d80c88f5f 0xbec1e9826d04ad 0x2d5616b832305fa))) (q (q (w 0x210a5abc2dd0d91 0x374560484390a6 0x2d4e1d78b529583 0x23525acc73b0d91) (w 0xeec59f4b5b833e 0x1cb43c986fd0ae2 0x2d7e1e0840a96bb 0xfc25b0cb2b0ea5)) (q (w 0x2d961758b63951a 0x1a14257865b08fd 0x1a0a5b3c41f0d16 0x1c7a5b4c68b04d6) (w 0x29525b5c7870d5a 0x2da43314a558e06 0x89c1074b6d8d06 0x1d0412b4b6f8512))))) (q (q (q (q (w 0x2dce53b875096e3 0x2dd61b786d907ea 0x1f2a5bbc0cb02a1 0x34c47f47cb8f6e) (w 0x29ae3728a6a96f3 0x1e9e3d487a70001 0x17523d4c7b9155d 0xa2420447b98dc6)) (q (w 0x12543314aaf851e 0x5e25bdc6850d16 0x13bc59a4b7d8256 0x2e06245874e96ff) (w 0x1fba5c1c2d705f1 0x1edc40b47ef8f6e 0x2ace06b8ab2902f 0x90a3dbc7b71015))) (q (q (w 0x191c3a7480b9686 0x2e160f08b829687 0x90a5a4c32b1691 0x1a9418347f58fea) (w 0x20ce419846a970f 0x95a5c4c37f04ad 0x175a5c5c397070a 0xcc17d4b8d8ca2)) (q (w 0x2e4613682fa971f 0x2e4e36f80d705d9 0x2c9a5cac6fd164d 0x2ae637e83af1572) (w 0x2e0a5bcc0d716f1 0xcac1914b978656 0x2e6e32f85d69733 0x2e7637e80ef0619)))) (q (q (q (w 0x2c9c5cfc6a10eed 0x1e8c3d08000964f 0x1e8e1dd8b9c8f43 0x1b8c55a81c91431) (w 0x1fb643d87ec973b 0x11fa5b8c64516e1 0x223c3e34ba1825a 0x2e8e16e835c8f8f)) (q (w 0x2e9638183ad0619 0x2dba5d3c7390f0d 0x1a6c1824b6f8376 0xcbc4d64305861a) (w 0x3c4490430d9386 0x2ea6166830a81e3 0x2ca41d7869516c1 0x2c545a74b618e5a))) (q (q (w 0x2eae04280b2962b 0xbac5d6c6a10ea5 0x1ecc401889b175f 0x200e14e8b228f67) (w 0x2eba44dc2bf0165 0x228636c88a11012 0xba25d8c8a70fcd 0xd643644bb396c6)) (q (w 0x20c4424435986b6 0xaa41fa483188d6 0x2ed61bd89029093 0xe825c4c38b1711) (w 0xa3c5b54bb784da 0x2ee602c81bb041e 0x191439f8b6716e1 0x148c4ca4bbb8376))))))) (q (q (q (q (q (q (w 0xbaa5dfc8dd177b 0x2aa41824bc1950a 0x9545bd4bc387e6 0xf8437086e30492) (w 0x1e143c3858f0e3e 0x2ee410083391776 0x17cc38385f116de 0x148c4f94bb980b2)) (q (w 0x2ee45e2c8e91777 0x2daa5dcc4451642 0x17c43838bb90622 0x17c438387270be6) (w 0x1c9e2918a008be3 0x17c62f888f7088a 0x2dae372832b0e41 0x5f40bc84b91741))) (q (q (w 0x872528c41f14a2 0x6441fa4ba18fde 0x13c43644bb986ea 0x2f264538856978f) (w 0x2f2e2bc83b30eed 0x2f3617686a50b91 0x2f3e34584950d09 0x43a5e8c62d0e49)) (q (w 0x3825e9c011001a 0x18843904bd5817e 0x1b0413282f897af 0x103a5ecc26b0ec6) (w 0x48c3eb4bdb8566 0x2f244524bdd8242 0x2f2626f8460914b 0x2f7e15e867f04f1)))) (q (q (q (w 0x1c825f0c88f1155 0xf925f1c7070c2a 0x43a5f2c2450492 0x2aea5f3c0050006) (w 0x227c42d4be98dca 0x144a5f5c75110b7 0x2e3c5cb4bed8b0a 0x15fc2894b8f85ae)) (q (w 0x13c428c4bef89de 0x2fce38b810317e3 0x27a2046c55f0119 0x6a40a94bf58206) (w 0x2fe62c3878897ef 0x2ef25fdc7170796 0xe4412b4bbd8a12 0x163c3c443818702))) (q (q (w 0x2ff615e82568723 0x10425ffc2bd0821 0x1641904c018352 0xcc4f44c0380ae) (w 0xb5c17d8b83017e 0x199c33487d6980b 0x302626f8468980f 0x17da605c6150e51)) (q (w 0xa3c1084c0d8b76 0x303e3638af7063e 0xc3a608c1ed0bd1 0x22ac409877d0d42) (w 0x2194433888f10f6 0x10441e38380861f 0xe045af4c13881e 0x304c15e82b304ae))))) (q (q (q (q (w 0x30561598b8896bf 0x16da5ffc38b17fd 0x17a260bc55d09a6 0x216c2e44c19861e) (w 0x1b5432581c50eae 0x3076091813e9837 0xf0a5f0cbe110c9 0x307e2058411057a)) (q (w 0x17ac433c87b10cd 0x308e26685b49843 0x306a612c5890b69 0x16142da4c1b86fa) (w 0x157c2db4c27899a 0x15fc2ac85b09853 0x21865d888609857 0x202a5d8c09517b9))) (q (q (w 0x48408f8093012a 0x24e0c1815d02c2 0x217256acad50a0d 0x1b8c392485d90f6) (w 0xbec1a68bb690f7 0xf1c5fe4bb785fa 0x2ff620584110782 0x1d4c446c89f1119)) (q (w 0x30b621b85ea913f 0xc72617c12b06b9 0x1732618c7110796 0xbda619c5b9084a) (w 0x83a61ac0290056 0x30de147831900aa 0x2b3a61cc6510ec5 0x13c2fd4acf8516)))) (q (q (q (w 0x17fc35e87869877 0xf145ed4c3d8e1a 0x30fe336878497b7 0x310631184df0d15) (w 0x2621c4a10121 0x1e45ee47af8f5e 0x1e60c1813f0282 0x1e2622c5870a29)) (q (w 0x25c04a8bdd06fa 0x1f543ee816102ba 0x1c4c2fd40958306 0x1f5629089fa86fb) (w 0x104420783c71711 0x2f7604e817c8fbb 0xf92623c0990169 0xf6c56f4c49869a))) (q (q (w 0x312e2a9875295bf 0xbf2626c24f0741 0xc72627c6eb03ca 0xa3c1904c518526) (w 0x95c629c2d70646 0x17a262ac6b50e7a 0x1c541914c578b72 0xc8c6298c4898b3)) (q (w 0x2e465c882fc9893 0x209a62dc58714b1 0x2b7c19148279052 0x317e27280b698bb) (w 0xbec6298b551891 0x1c4462e4b5585ae 0x1cb43ca875298bb 0xf2c388832298c3)))))) (q (q (q (q (q (w 0x31965b8878698c7 0x2b2633c6e5157d 0x103a634c04d00a6 0x3821e1c1a50786) (w 0xc72635c00b0006 0x223c4324c6d80aa 0x194c21685d490cb 0xe4c1c1825698df)) (q (w 0x91412783a298e3 0x31d62dd85f498e7 0x1dd23f0c8290fc1 0x1cb45e54c778e5a) (w 0x26ec1ba89009797 0x1e2433a8b7098f3 0xe943c44c7b8f1a 0x31f6350872b0612))) (q (q (w 0x2f2e5e583b315c1 0x1f763ee8c1517f9 0x30563b086bd0bb9 0x2dc412b83d70f11) (w 0x1e2c35a878c98ff 0x1e362bc8a408f17 0x3206017826f03d1 0x320261bc1bb186d)) (q (w 0x19143a24c818372 0x19f6320867c8e8b 0x16f2228c41f08a1 0x108427a45bd8846) (w 0x10d620e843489eb 0x84a107c1bb041d 0x6ec10842138376 0x198e31f86628423)))) (q (q (q (w 0x79a0f4c1b903d1 0x6e40f541e78372 0x29a60dd8a6883d7 0x2e5a582c6411609) (w 0x1c2c5cc4b978dca 0x2e763708b9c9733 0x2daa5a4c6e51691 0xc9c6314c838e16)) (q (w 0x2b3e0dc8ace98c7 0x1932327c6370c9d 0x1054215464d8c6e 0x10f620b843c8857) (w 0x742335c6390cd5 0x41c28d41d18362 0x2c060348b008a37 0x2e6a559c6df1565))) (q (q (w 0xcac5c74b9b8dce 0x321619a8c66971f 0x2a82540c6f11501 0x3ec5d24aa18dfa) (w 0x30563738c14974b 0x1e325ecc39917b1 0x1074584478d8df6 0x2d9e1258b669613)) (q (w 0xc3a528c1a114a1 0x1ae4607430f8dfa 0x2cfe37e8b3e981f 0x2f2a5b0c79516c1) (w 0x18e46034bcb8df6 0x31f634b8c7c980f 0x2ef2406c7951019 0x1c0460c4bbd8dca))))) (q (q (q (q (w 0x1eb63d680009833 0x23d2c7a50001 0x1fc412140018f56 0x1fc63f982428f57) (w 0xd2a121c7f70485 0x20bc235434b9032 0x1fde41a846a8fe7 0x14da235c83708d5)) (q (w 0x21fc3544537908e 0x20be44086a89033 0x1aa241ac8850d51 0x229c3ed46a99106) (w 0x14de44e85368fb7 0x20ba40cc89d1031 0x214c3e4482f911e 0x1f7e42987de8f93))) (q (q (w 0xd2a3ecc8290fb1 0x22543d5434b9052 0x1fce44a87f28f57 0x1fc23d2c8970f49) (w 0x221c41547f1912e 0x1f8e43b87e29053 0x2415c87710d5 0x21dc121400190ee)) (q (w 0x1f3e42587ce8487 0x1fda3d6c84b0f59 0x20743e847f79096 0x1ef640e87bc8fa3) (w 0x5223ac4750029 0x107400a44218842 0x20764f28014883b 0x52209c4130029)))) (q (q (q (w 0x108c00a441f883e 0x11be23780148847 0x5223dc47b0029 0x277400a483792f2) (w 0x212e4e08014908f 0x52429c9ed0029 0x275c00a486b93e2 0x21fe4d5801490ef)) (q (w 0x52440c9e10029 0x276c00a488391ca 0x221e4c98014910b 0x52447c8bf0029) (w 0x4c23f4015920e 0x22564a6847e8027 0x11fa004c00908fd 0x258c44a400f801e))) (q (q (w 0x16f60df85bc88ff 0x104a40ec9611039 0x6fc21144139296 0x22563728b8e8847) (w 0x211a41bc93d106d 0x2524425484792b2 0x214e4b588529097 0x21da435c96f10d5)) (q (w 0x251443f487792a2 0x22064ae888090ff 0x2212441c8d91105 0x2504443488592aa) (w 0x223e45a888e910f 0x2f6200ac8fb0029 0x1e545e548978dd2 0x229e0e48bcc913b)))))))) (q (q (q (q (q (q (q (w 0xba245acaeb07e9 0x2bb245fc1c91592 0x245a472c7970766 0x202a483c36d06de) (w 0x22fa4a5c2d1059e 0x22fe36e8ad110b2 0x24007801313d1 0x10c4234494d9452)) (q (w 0x258e31184df12bb 0x25be1d680fb0611 0xc224bcc7150bf5 0x162c0074993902e) (w 0x9940f549ab8b02 0x81c30f8b010476 0x27061dd8a548477 0x275e38d8ae907e1))) (q (q (w 0x119a4edc7970766 0x1f5a4eec4df0c62 0x173431b825b0916 0xa5c1f049e18b92) (w 0x279639c8b3d0f12 0x27b61d983ad1379 0xbf24f8caeb1471 0xdd447f4ac983b2)) (q (w 0x1b3c50c4ae986de 0x13342d64aeb8d9a 0x5745d8816095db 0x295204bc161012e) (w 0x2c061d682cd1782 0xc825c7c3c7081d 0x1c5c0858bb198d2 0x2f2e33287749783)))) (q (q (q (w 0xbe25e6c0e70a31 0x13ac5a04bd98066 0x7dc4054b4189da 0x1ce43c44c8783e2) (w 0xcc13881e89913 0x1d9436082f905f6 0x3ac3d34c8b8ece 0x2bce2b58af2991b)) (q (w 0x315a647c6bf0a31 0xb646174c9183ea 0x13c408080c89927 0x325606e812905b6) (w 0x3ae07582d50611 0xc9c08483c9063d 0x26e449a871705ae 0x32663878c88992f))) (q (q (w 0x253264dc3271705 0x1cf43b24c9d8b22 0x328613281e8993f 0x17aa651c49b0121) (w 0x10fc5234ca583ea 0x16642c9894c994f 0x212a655c5171953 0x32b6004800f0026)) (q (w 0x21aa657c6a1060d 0x32c65188009001e 0x32ce03f806d016d 0x2b2623c067188d) (w 0xc7a65ac099010a 0xedc3bb4cb7864e 0x3ce0798c8c9973 0x21aa646c445121d))))) (q (q (q (q (w 0x3bc1844cbb8216 0x2a7e0838a9e997b 0x32fe45687e102b9 0x18dc31e87511455) (w 0xefc121881a9983 0x41c56b43bf868a 0x2b5e39887529037 0x1c3c3c7436986d2)) (q (w 0x32cc62389e89987 0x40408389e8988f 0x2fd60858bf4998b 0x331e13f82810ee9) (w 0x18dc3f9886f0c9d 0x9f46578cc68fe7 0x1eac3fe4cc984fe 0x111428942ad855a))) (q (q (w 0x96c32747fd8e26 0xb5c19382fa9997 0x333e1ee8c88999b 0x31ea668c63b0b91) (w 0xc9c1e584090716 0x335635285ea99a7 0x335e13f827d0609 0x2b5a66cc27f060d)) (q (w 0x1142f54ad786ca 0xa0413e8c56808b 0x336e42e889084fb 0x3336374838f1999) (w 0x1e22022c0430089 0x166c49b4cdd8b36 0xe941834cdf946e 0x185c222837c99c3)))) (q (q (q (w 0x19b4345437d944a 0x33962dc85c699c7 0xc9c374838f1705 0xbfc360876499cf) (w 0x33ae374838f19d3 0x33b631e86390ee5 0x1e2a674c6e919d1 0x138c3434cef8cda)) (q (w 0x33ce22285f499e3 0x24da67ac66d0c2e 0x18dc6684cf787ba 0x33e61d483f099a3) (w 0x107265bc2d7196d 0x8c10f4cfb806e 0x33fe336878e99fb 0x17f2680c717196d))) (q (q (w 0x33ea681c70f0cda 0x4241924cfb8372 0x341e2b485149a0b 0x341a656c9cd1959) (w 0x2a0a683c0e7086e 0x2a0e51b893719be 0x2cf266fc0ef0615 0x219c4484d098ce6)) (q (w 0xe6432c8a9c9123 0x13440594d0b8dd2 0x112c2604d0d813e 0x166404f84d10cde) (w 0x3446009841e9a1f 0x21c63fb88710c99 0x147243cc8790cd5 0x33e2689c78f186e)))))) (q (q (q (q (q (w 0xa943fc4cf986ca 0x82c2fb4d15853e 0xaf463d4d178ce2 0x334e38883cb19a6) (w 0x4c004800f10ed 0xf1c2044d1993f6 0x2c268ec3271a37 0x6746234d1f814a)) (q (w 0x147436185f4988f 0x348630b84450cda 0x2cc61f98b310441 0x17d461b86bd0f1d) (w 0x1c4c3368d031a42 0x2fd428b4d03888a 0x42c28c4d218e2e 0x1e22691c717088e))) (q (q (w 0x349639c8d0b15be 0x1de2693c82707e1 0x2a9c3bcc77b0d2e 0x42449a477b87e6) (w 0x331465485149a53 0xc243508aa09a57 0x3242696ca4914b6 0xf1463d4d2f8e02)) (q (w 0x218643082209a63 0xaf415983c518c9 0x34ce52d877698cb 0x171a681c6171a05) (w 0x1924241874f10b6 0x12a42f544838daa 0x1c042dc86051922 0x111423344a983ea)))) (q (q (q (w 0x39c21b851490b7 0x34d630b885a9923 0x34de26584d51299 0x3182616caef1859) (w 0x1cf43b14b2b9656 0x2cf414b8c7e9a73 0x7a269dcd0b1932 0xcac3728b83112a)) (q (w 0x31265cc8c4917ca 0x21a269ec00f19f5 0x35061838d3f902e 0xfc26a1c3df18f5) (w 0x15ac3fb4b7396e6 0x1a4c2e5456b8ade 0x172e3d487e68adf 0x1a4e51880131961))) (q (q (w 0x1d4a3d4c6fd0ee9 0x296c5934cb186ea 0x2f32593c6fd1492 0x19943bc4bcd886e) (w 0x7d443085ea9a8b 0x218630285b90e02 0x20546a3c7c90235 0x352e0848a869a93)) (q (w 0x95a6a6c7c70235 0xf126a7c2bd0566 0x1b0c2fd4d519a16 0xb1c4654d538a3a) (w 0x10fc2238d109aab 0x32963808ca49a23 0x355e17f8c810291 0xc226acc2b50165))))) (q (q (q (q (w 0x34b26adc81f1492 0x10bc2344d2d8dfa 0xfd26afc4d71abb 0x19c2334d6194ee) (w 0x10d42324d63888e 0xebc6964d6594fa 0x17d4149820e9a5b 0x1b46af4d678bf6)) (q (w 0x19c27184669abf 0x16f632185bc9ad3 0x35ae233802d08bd 0x2f0a6b6c43508bd) (w 0x7d45984d6f83ea 0x2f665ec82fa9663 0x14546b8c0e70609 0x10bc26b84609ae7))) (q (q (w 0x18b438f4d7580da 0x111c08585149aef 0x35ee27884209af3 0x1dca6bec43508c1) (w 0xb5c6a54d7f8e5a 0x36063398b6c9a97 0x360e15a809d0165 0x361633a83df0f0d)) (q (w 0x1dee2b883b30ef5 0x119a6c3c7050e3d 0xcd43944d89886e 0x363607789289b17) (w 0x363e07783ad0611 0x2ca023c0470879 0xc7221ec0b5004e 0x1c3c67a4d9183fa)))) (q (q (q (w 0x3bc1d6830499eb 0x17d42f885f69b27 0x1d422f8c7050ed6 0x30c09d4d9586de) (w 0x36661ab87449b2f 0x2cc05a80270121 0x367626285a69b37 0xf9a611c58d1845)) (q (w 0x2921f1c3e3049e 0x11421f3c4bd00a2 0x1c445d344bd896a 0x36862d487649b3f) (w 0x1b9c6d1c6510ec1 0x369e01b81e89b4b 0x31926d4c83f0a0d 0x30ea632c70d0cda))) (q (q (w 0x194c3464c3b809a 0xa4c2f982109b57 0x189c43d45f380b2 0x36be31087289b5b) (w 0x102a6d8c709152d 0x175a6d9cbff078a 0x17d26dac65503c2 0x16ec2eb4db79642)) (q (w 0x27414480ac9b73 0x314614b8c509b77 0xb5c3858c6d1731 0x36f602a821098db) (w 0x1c1c30885bb1b6d 0x19445378bd69b7f 0x31445b84bd78dc6 0x370656f878b0f12))))))) (q (q (q (q (q (q (w 0x4fa6e1c2b30811 0xa241084dc5823a 0x372626f868c9b8f 0x1cb42a9837b14bd) (w 0x2f843ba4a5f8dbe 0x2e161cb8b8497c3 0x2bb2627c0df189d 0x137c2da4aed8b0a)) (q (w 0x373652488889b97 0x2caa6e7c6270e3d 0x148c4714b2b8f2a 0x374e33a878a9ba3) (w 0x171a6eac52f11c5 0x16ca66dc71b19b6 0x1c3467f45b389ca 0x375e22085f499ff))) (q (q (w 0xd4261fc70d187d 0x13242d7408b8116 0x37663898cf286a3 0x376e339858b0f15) (w 0x104e00980090825 0x30e26eec37518c1 0x3641754c398dce 0x2a4e3898a929bbf)) (q (w 0x378622284df1ad5 0x1e2a6f1c58f0f15 0x35b26f2c6730b3a 0x137c32b8d6d9ad6) (w 0x1ce45814de79b92 0x264e4c988449bd3 0x217a6f5c52d11c5 0x16242d84ba19742)))) (q (q (q (w 0x37ae6f589d89bdb 0x16d26f7c33517b1 0x1edc42f4df1899e 0x37d621f85189be7) (w 0xbaa6fbc62d1b0d 0x16da6fcc87d1002 0xb3465e4dfb89ca 0x37fe30d8b1c9bfb)) (q (w 0x1b7c06c8ad505d5 0x275256ac4150832 0x361c4f74e018a46 0x356e6ad83f09c07) (w 0xfca702c3550f11 0x186c53e4e078552 0x19942f34e09888a 0xd6e1ad8e049c17))) (q (q (w 0x381639687951541 0x3ec52a87031665 0x161c49289d5075a 0x15a420c84170b1e) (w 0x383630a871e94ab 0x1432308c6111639 0x2c7620c841701ea 0x2494707c3bb1bf9)) (q (w 0x205c58e89d50b12 0x1b6435488351086 0x1bf420d8419059a 0x16d2354c5690e5a) (w 0x15c28b4e118346 0x13340074e138a26 0x157c2d84e1589b2 0x41c22685149c2f))))) (q (q (q (q (w 0x3866384871e889b 0x1b8438f4e1b8dc2 0x387e1b787689c3b 0x3a710c7df1029) (w 0x146428a84b109de 0x154384846714fa 0x1ac470c4e23809a 0x113c2fd80550a32)) (q (w 0x15428c4e258e12 0x1b8c61d8d649c4f 0x186c224871f0d5e 0x16c2714c7070006) (w 0x19b42f84e2b8342 0x175a716c6af0be3 0x38c63b18e2f85e2 0x2aaa719c5690b59))) (q (q (w 0x1b641754e35866a 0x22442f34e37859a 0x1afc70948918e36 0x38841844e398d6a) (w 0xb3440c4e2182ba 0x38f62c48a9e9c77 0x372a71fc2cd05d5 0x6241f84e418b0e)) (q (w 0x39162c385ac9c87 0x34e2209c00f0825 0x278c2094d398ca2 0x391e14586888827) (w 0x2be2724c3af1655 0x16142094af98afe 0x1cfc2a14e4b8afe 0xdec56a4e4d8b02)))) (q (q (q (w 0x157c4f58ad5920a 0x2702727c5450aba 0x17f24e0c0fb1666 0x187c599c713088a) (w 0x1c24317871e9ca3 0x2c7407a89929ca7 0x394c19d4993859a 0xebc4c989d51576)) (q (w 0xfac52a89ef0dfa 0x37544f388e305c6 0x352252ac5691352 0x1bf44bb8dfd00c2) (w 0x161c55d89ef0672 0x1c0c4c94dfd81de 0x264e2b48dfd13aa 0x27bc57f840314e5))) (q (q (w 0x241406889930776 0x6940d488bd124a 0x5fc52a89bf0356 0x1b842ae85ad0b6e) (w 0x26a46ea89e711c6 0x27bc2c38e009327 0x16b44f589a90d52 0x238c16689931c9e)) (q (w 0x1c246bb46a99352 0x1b946e889d51327 0x16be0d085ae94ab 0x29544c84a738abe) (w 0x1aa66ea89e70d52 0xc226e8c1a90675 0x156456a4dfd875e 0x163c7084ad58a8a)))))) (q (q (q (q (q (w 0x1df41dd89249c03 0x2b542d685690b06 0x1bf4396882f1156 0x19bc336841313de) (w 0x27ac5b682cd0cca 0x1b9437086e31322 0x1c1c30a871f0d96 0x106e20d841913c6)) (q (w 0x1df64f789c11249 0x106420b85810b06 0x162c3be482f8ad2 0x105c41784130b1a) (w 0x392c4ea85690832 0x18b41d78e028827 0x2c744228817060a 0x238c4df81f501ea))) (q (q (w 0x1b9419b833512ee 0x392c4ea84131322 0x3522209c7010ad2 0x18466f877d81de) (w 0x241445e892501a2 0x37440fa81ab034a 0x5fc38089770676 0x238c4d48991059a)) (q (w 0x1b841b789ea905f 0x27543db8e1905d6 0x35c28385231082 0x20bc19c89bf0dbe) (w 0x279c20a841911c6 0x264416685451baa 0x16d452a862d1352 0x106c4ef84130b5a)))) (q (q (q (w 0x26a46ea89e70d52 0x137c6ea89e71556 0x105630e87248827 0x17ea20cc36f05d1) (w 0x11143848d671c46 0x104c6f5441b8c36 0x1aa639c8c388827 0x137626e8087016d)) (q (w 0x20be37283350e41 0x30e2422c39b156d 0x1a2a482c7390736 0xcbc6d649258996) (w 0x26a61d283249323 0x17624e0c4ef0a2d 0x1c5c19249df8caa 0x1b9c39c8da293df))) (q (q (w 0x2b56716872094ab 0xc8258ec4950b59 0x1ac45494da3840a 0xb5c37582fc9ba3) (w 0x34262c58d089bab 0xc926f5c6550bad 0xfc2701c71107ba 0x126421a4e1186de)) (q (w 0x3602711c45f1ad6 0x324a6c0c46d099a 0x2dc45c58c9387ae 0x38b615f82b504ae) (w 0x145428b844f1af5 0x21c0a54d7b8e26 0xabc15b414b8abe 0x12dc0278450856f))))) (q (q (q (q (w 0x10d2725c45f08d2 0x1c342fa4e4f806a 0x123c29a846a9cab 0x2d5e38a8b569caf) (w 0x3966336870d0bf9 0x9b472dc03703cd 0x1d8435e85d70f72 0x29fa72ec651156e)) (q (w 0x66459d4e5f8662 0x1a5434783089677 0x33c06d87ae9cc3 0x3c00988829cc7) (w 0x2be2732c8f10012 0x4e257cc55709de 0x2b7c6cf413986aa 0x9d41a682569b3f))) (q (q (w 0x8d2733c7650ec2 0xbaa734c02f004e 0xdec58d494b9296 0x97c3ac4b1b8e5a) (w 0x2934568837905d2 0x1c04706895a9cd7 0x6d420c4e0d8dde 0xdbc5b184198362)) (q (w 0x10625b1c93f0db2 0x148c4a744198db2 0x319e1958c669cdb 0x39be46b852f12c9) (w 0x275a55ec10b1579 0x235a738c375030a 0x319c7374e738a5e 0x39de35880c89ceb)))) (q (q (q (w 0x303273cc18507e1 0x18410f4c0d8416 0x39f632b8a9c9cf7 0x322638785871911) (w 0x25b26e6cdcd0e35 0x1c247364e7f9b0e 0x259446b86e90e3e 0x18b44b24e6d9ce6)) (q (w 0x33ca4b2ce6d1ce6 0x38344a14cf38b76 0x35da706c6e51cea 0x2062736c7090dca) (w 0x6dc0da86d709d2 0x203c4b289690e5a 0x253c46b80f50616 0x39d44a18e0d1cda))) (q (q (w 0x1b9473f81b50366 0x15b43b941b58c5a 0x6d4737456d8e5a 0x2ffc5ed8b88836b) (w 0x19cc49248199b66 0x25960ea823e924b 0x1c925edc2dd0639 0x235a6d9c70b0662)) (q (w 0xd7c5724e0d8a46 0x39b62b0876495cb 0x16da739c7b710d1 0xecc1f84e758962) (w 0x1c546064e7f8f2e 0x2b5630a8ad4981b 0x17c2740c6151b0d 0x6d45b145f18c2a))))))))) (q (q (q (q (q (q (q (q (w 0x254c29688d696c7 0x2d8c1d287890b0e 0x1ab4706894f0e12 0x250a5b1c6e112d2) (w 0x39c18983a5060a 0x161c62d87290f12 0x38344a787090366 0x235a741c6b10d5a)) (q (w 0x254c3ce8b630332 0x10644008a491d06 0x1b844b481b5127e 0x2c7c2db4b638c5a) (w 0x254c26f8b1f9b92 0x1d442a2854d0c8e 0x1edc41088a318c2 0xdbc365841915a2))) (q (q (w 0x1cb431681b5127e 0x25a45b1896d0f2a 0x264c4a744198dc2 0x1ca220cc4191c1a) (w 0x251c4a9c62f0672 0x10dc23249698832 0x87c2f5842500b6 0x256c30287010b9a)) (q (w 0x1abc37189570836 0x2bbc3f6885d0e3e 0x235c5598801100e 0x6cc394832f1286) (w 0x1c240db81b112be 0x10644a38e0d129e 0x24fc36f89691276 0x30820d8c62d036a)))) (q (q (q (w 0x19f20d9c813086e 0x6d6342868d0966 0x1a320d8c1b11cdd 0x16d20dbc65709b2) (w 0x1384659441989ca 0x5c41f348d7834e 0xf9e24b8e4e82e3 0x2a5a49dc32b18d9)) (q (w 0x1c3456a493f8e0a 0x251e3838db69287 0x2a624a7c6eb1709 0x1c143c449578e12) (w 0x257e3738d3892b7 0x2af24b4c6e51bdd 0x69c0a5496d8e2e 0x2a6631b8e568297))) (q (q (w 0x33e24b7c70312dd 0x11e46c04ab38f2a 0x2b5636c8b1a957b 0x1f722b6c7930ad9) (w 0xc11d47dd864e 0x2c6e1d78b268477 0x120a593c7111a49 0x1bf46644483890a)) (q (w 0x2d8e3748c8a890b 0x39723bdc18d0ef5 0x1bc44ed4b858dc6 0x27c637b89f093b7) (w 0x2392453c6dd114d 0x1c3c68948e58de2 0x31b63888dc09843 0x1692624c32b1891))))) (q (q (q (q (w 0x1407245a58f32 0x1adc2fe40e381c6 0x181469740e58bf2 0x17f63c98ad48bf3) (w 0x8ea2b6c6fb0ad9 0x1e643bd423b80d2 0x2b563108b848ef7 0x31225c2c70f1a75)) (q (w 0x18245084c498e16 0x1a44f44c8b8c0e 0x2fc5f84cc9930e 0x33e60e98ce697e3) (w 0x16e40e486dd0b99 0x21162b088449a27 0x202a692c0131a79 0x9fc1a280b9008a))) (q (q (w 0xc2c10e82ed05d2 0x205c3f787b7169e 0x6c40fa8701059a 0x87412c82e884ff) (w 0xb343f787b704fe 0x172c10e425983ea 0x1c04302827d050a 0x1eb213ec5f903ea)) (q (w 0xc2c01280450172 0x216452482ed0b9a 0x1b743f487e715a2 0x16e41818413059a) (w 0x7d430281c90e02 0x6c17640258362 0x104c16687b704b2 0x13b441a42598606)))) (q (q (q (w 0x122c66587ad0e5e 0x17342e489e1003e 0x87401f825910be 0x1eac4378025043e) (w 0xc0c20986dd0ff2 0x7d430285eb0952 0xb3413e85b90e02 0x6c42fc86390392)) (q (w 0x1cc45a0883484ff 0xa160d8848b0fe6 0xa1439b84eb1069 0x17342e4825b04fe) (w 0x104c36e825910be 0x17e431c84a90606 0x17ac10f803f043a 0x16e438081f50c0a))) (q (q (w 0x7dc02e821e807f 0xa1615f868c83ef 0x68409d448b8cb2 0x7a40a88153000a) (w 0x156c56544a99902 0x1af42eb44ed8e76 0x16f4364455b9872 0x1cde24c87668b97)) (q (w 0x23823f9c32b157d 0x38644e1480b8a46 0x18b4405c6e11016 0x2b2e3178db293c3) (w 0x1b741768df30b99 0x332e3888cce9683 0xd161a28347060d 0x1d9a5c3cb870bd1)))))) (q (q (q (q (q (w 0x1472667c6590732 0x26b2697c70f09de 0x27f269cc6f50dee 0x34e669c89b90e06) (w 0xb341b786d90b49 0x24009888e8b4b 0x16c269dc8cb001e 0x161c28e4d3d9cea)) (q (w 0xf441c84d818e1e 0x370642c88a69b6f 0x37be449888b0f6e 0x3f2706c3730ea5) (w 0x3f618483070086 0x393e02a80590a29 0x395e025804f0a29 0x35ea538ca710e35))) (q (q (w 0x4400285890202 0x1c4c2228bee9cbb 0xeec07d83049cdf 0xc0338d7c9ceb) (w 0x1ccc2b987729d07 0x136c26780088ae7 0x24e0d880929d0b 0x1e204ac1b10129)) (q (w 0x6c460340798362 0x321e0d88c86980f 0x23d0c1b10f41 0x6c43d240018362) (w 0x1ebe0d887ae8f4b 0x1eb23d3c1b10f4d 0x6c43fc47ad8362 0x25e0d880968ff3)))) (q (q (q (w 0x1fd23fdc1b10ff5 0x6c43d547f58362 0x1fc60d887f08f57 0x1f5a121c1b10485) (w 0x6c468a47d78362 0xab60d882ac9a2b 0x3ca1dfc1b1077d 0x6c44a540f38362)) (q (w 0x6c60d88e629297 0x255a721c3b31c85 0x1a6c5cf4e638212 0x2e7c0c68b64973f) (w 0x1e642b887770d22 0x14ac4794e878766 0x3a2e74380d71d13 0x1060ae804102bd))) (q (q (w 0x33ca0afc1b1024e 0x189c70d46138c26 0x3a364bf897b19e7 0x3a3447386331c35) (w 0x2e405d815c9d1b 0x74430582208173 0x72430685c68177 0x90433482810176)) (q (w 0x7340e18e8c8177 0x2ec01e81608483 0x20ac1218283050e 0x10409387cd0fc6) (w 0x18c05d40418c72 0x1f9443687bb0506 0x1e9c3d687a50fea 0x121c26282410082))))) (q (q (q (q (w 0x10638c86390ae2 0x10423587d102bd 0x140406c85a7094e 0x18e447a851f09fe) (w 0x35c011869d0d22 0x290457987770e6a 0x1f6c05c87990ef2 0x238c1d98571031a)) (q (w 0x21643f5885101ae 0x207c4108823104a 0xecc3cc818d07e2 0x6345d98e8b1d0e) (w 0x15c43bb8691173e 0x2d92020c3b30f32 0x7245d9406381ae 0x81472840b9930e))) (q (q (w 0x184c50b80b90177 0x2e64fe8a211372 0x2d940afc0d711bd 0x18744a386af1b66) (w 0x397c4d942418f32 0x1bc437e80b90482 0x1bbc34786fb0df2 0x2e7c3bc86650082)) (q (w 0xecc3cc818d0ae2 0x90e29688ec8483 0x129e4fa81c912f5 0x1b0c39283151525) (w 0x11144a386af01ca 0x7244d844c58c36 0x36fc25384c512e6 0x2e41208bb30486)))) (q (q (q (w 0x1bec37c86f10dfa 0x199402086ef0d1e 0x1e641d98779173e 0x1a1a020c18d0ae2) (w 0x349c45640b98cfa 0x1e641d980410483 0x1eb43f24041831a 0x3c44241d183a2)) (q (w 0x90e50480130012 0x131632b84d50d05 0x3002305c7af08d5 0x12ec732460d8702) (w 0x12746988ba70a72 0xe3c3748a9d14f6 0x342c47888d91aa2 0x1ebe29088e68c27))) (q (q (w 0x1c1438787bb91e6 0x1a942f446138c26 0x39923e6caef0616 0x40c28b47d18b16) (w 0x1cda3f1c4f10e2e 0x7241764737892e 0x2a5446f82cd0fcb 0x20ae47988e1065e)) (q (w 0x21b611e802b046d 0x289253dc6c11615 0x742585c6f10de6 0x74617482eb0046) (w 0xe7a0f1c1e30bb1 0x2e0a5d3c245049e 0xa043354c018652 0x154c06c8bae8503))))))) (q (q (q (q (q (q (w 0x1e3a335ca4d15a2 0x9dc0474baf95be 0x28e65548a38811f 0x349e36f836d1bbd) (w 0x302a6a8c7151b45 0xb0c4c24da387f6 0x346430b8dd89b7f 0x11cc32085211ca3)) (q (w 0x28a4321847d08f2 0x1a0a6d1cda31d0f 0x3a2e31f864109be 0x3a364db83cb1461) (w 0x17da747c52b0485 0x1b843b14e918c1e 0x7d459782ec9d27 0x7d45a74b2f859a))) (q (q (w 0x7d407783049d2b 0x35560308d549d2f 0x3992298c5310485 0x11cc23c847d0a5e) (w 0x1c0437c8e8c9d33 0x18fc3228e929d1b 0x25a40f482f89d27 0xc1c74a82cb133e)) (q (w 0x7d411087e71492 0x26da4b4c9850496 0x3a341d28969157e 0x25a64c280610b7e) (w 0x1dd45208575180d 0x9843a68427157f 0x28c449986a1059e 0x2e4c1738d130b92)))) (q (q (q (w 0x216452d83cb0792 0x1fa43f389b715a2 0x72406b8223165e 0x1844b486e5133e) (w 0xb1c1618d3b130a 0xfec1d289e3053a 0x11cc23c847d1cca 0x368c50f85b91d1a)) (q (w 0x28a47498a2d0daa 0x36fa499c3f71d32 0x368c50f89330c0a 0x24cc6d78a149267) (w 0x24ce1fd8e991452 0x1ee42eb8d8b1cb5 0x18fc12586e30c42 0x227c38d49698c86))) (q (q (w 0x3a3a44fc7910e5a 0x11e423986231d16 0x25a64b48a2908fa 0x28524f1c7091b59) (w 0x1c143c3496992d2 0x1e1c38787d4965f 0x19044998b2f1452 0x72417347d58c8a)) (q (w 0x9841b387f89a77 0xba42e4802504fa 0x1f9c568885915de 0x1b740e4821d0fd2) (w 0x267c0fa82cd145a 0x100419a89b71d26 0x16e431a829d065e 0x964c289690c0a))))) (q (q (q (q (w 0xba41da826104fd 0x2b4437c82cd1d2a 0x17243f38aef1492 0x16e40e487e910b2) (w 0x14b4732427d8c0a 0x244c20581a90486 0xd7c7498a2d06f6 0x24cc23e847908e6)) (q (w 0xc746de831e84ff 0x9fc17482cb076b 0x1fa4568827d136e 0x28c42f0893304a2) (w 0x11f468c87090faa 0x28a4012847308f2 0x25a44c281c91d32 0x88c6aa8e6484ff))) (q (q (w 0x181414e81c904fe 0x11e423e898512d2 0x2e842e4427f88e6 0x11f45f48d188c6b) (w 0x9fa3eac47308f2 0x25a43ea899f0dba 0x148474c8a29004a 0x1f56555827f9452)) (q (w 0x9fa489c27d0439 0x9616187d5004a 0x11cc32085291ca1 0x9fe321847d08f2) (w 0x17dc394832f16dd 0x190c3208e290c36 0x28a40128a1f0e0e 0x960128a1f04fe)))) (q (q (q (w 0xba213fc1ab0b6d 0x7241668223165a 0x1c343c347d58dba 0x1cb43c8874e9267) (w 0x21e63fd887892d3 0x11e423e80251cc9 0x1b843b0402588e6 0x175223cc63f0c8a)) (q (w 0x239223ec5d71cb6 0x89c6054985830a 0x190c320861d0bee 0x1a0a596ce870e0e) (w 0x18544a38a0909ca 0x92c7438b2d0592 0x190c31f82510c82 0xdbc5164b2d804a))) (q (q (w 0x296c5cf83069743 0x35564498889102e 0xc7257bcaf70a2d 0x9842e44d8b85ae) (w 0x3a2c504426184ba 0x1c1470e4da38a56 0x163c19883e09b7b 0x19143c387850e52)) (q (w 0x1c1412a82510c82 0x282429688f08c8b 0x368c51480250c8a 0x36fe54683ee8c8b) (w 0x11e47498561073d 0x1ca45048a2d066e 0x95412587990f2a 0x6c454c4255939a)))))) (q (q (q (q (q (w 0x1d4463081fb0cce 0x2d3c3ba8aa105d6 0x292452d8ad1149a 0xb341f7881f1042) (w 0x1cb436f86f9075e 0xcdc39441b186de 0xbaa23ccda31452 0x27ec0898e1b1742)) (q (w 0x1be416685230612 0x944e68b2d143e 0x27ee2968a088f33 0x26dc504c3310e51) (w 0x20845248ad10f32 0x23c40cb83f3103e 0x273414e82c51196 0x28a43228a3104aa))) (q (q (w 0x267c36e80251b46 0x1acc18e425588f2 0xcc43858db308f3 0x1e661d283af136e) (w 0x1b8c2eb822f0e51 0x28c43cc8255142a 0x18fc6d18a290c8a 0x95601289cd0c86)) (q (w 0x7d40e486dd1225 0xb4464346438c0a 0x33545ca4645859e 0x224c40b86f903ea) (w 0x1efa3ccc88915de 0x1a0a3d2c2d50f4a 0x92c12a82c909c6 0x9431f82510c82)))) (q (q (q (w 0x1efe367871a84ab 0x232e39785470e9d 0x244e38883dd0721 0x9524cfc62d1451) (w 0x3a6451442558c5a 0xbe212ac255136f 0x2cfa4e6c6ab0d76 0x355438d86950d22)) (q (w 0x188c74146958ad2 0xb2423984e31ad2 0x84402c80250496 0x11ce12a8b2d04a2) (w 0x954239822b1b45 0x134114821088e7 0x285602c8e268453 0x8ac23987291451))) (q (q (w 0x267a113c255044e 0x13944fd422b88e6 0xb2431f86410d06 0x92c1138251004a) (w 0x1d42012c8f10456 0x190434242278e5a 0x1c92012c0250c7e 0x18b4012422b8e12)) (q (w 0x72436e82e8804b 0x9461d78b308497 0x21ba12ac2d3060d 0x321c2f544738f56) (w 0x19063d68d148c7f 0x7160e282a50445 0x1eae0e584290b99 0x7ce3fa81f30f4d))))) (q (q (q (q (w 0x2902478c3290645 0x267e36686f114e2 0x1fe24fdc32d081d 0x27ea1d4c3b10752) (w 0x115c2ec43c98792 0x1ac428b445788ba 0x287e272868893f7 0x26da514c69d0bd1)) (q (w 0x166c67f4025804a 0x3f400087c0936f 0x16e412c821e8003 0x1b9c2eb40fd8392) (w 0x1f060f5823884b3 0x332a516c0db0f4d 0xa441084a318b1e 0xf7454cc17d00a6))) (q (q (w 0x23e2550c1a11c06 0x2cb648089191c06 0x16ca550c58f1541 0xf743c54b318b1e) (w 0x1d425d0c66d0b1e 0x157c6564ccb8c96 0xcc0704cad8ab2 0x2d8a019cccd19ce)) (q (w 0xdb41734b63871e 0x7341734ccd8392 0xdcc6654cd586d6 0x234c6f488f49997) (w 0x33fe46e88e911ee 0x185c6aac4df08bd 0x36ce30b845e9b47 0x37a632886230d19)))) (q (q (q (w 0x23da6a2cd4501c9 0x184e46e88f50c26 0x17ea62ac02518a9 0x6ec12b4e27841a) (w 0xc7c19083c1078e 0x6c67e4e29804a 0xa8615087f499fb 0x39460e1836b05cd)) (q (w 0x395239ac7351971 0x32e6307866d0b76 0x20ca741c7110649 0xa82419c5510a8e) (w 0x188c2ec42a1854e 0x14c10842a78ca2 0x3a2e64385e89d0f 0x3a360de81bb0639))) (q (q (w 0xb9a749c05b0441 0x24ca1bbc1c306ee 0x19b47484e998cda 0x1e22748c70d0b76) (w 0x17b274dc7110796 0xd1c09f4e9d83ea 0x183c2ea43478692 0x941e243498b76)) (q (w 0x95e0128256878b 0x2dea584c0251611 0x941ce4b7b804a 0x2e2e0128b8a873b) (w 0xe025c4c0251711 0x945284381804a 0x2db60128b6c94a3 0x307a609c0251825)))))))) (q (q (q (q (q (q (q (w 0x943ee4c1f804a 0x2b3e0128ace8fbb 0x2ff256fc02515bd 0x941e14bfd804a) (w 0x31c60128c708787 0x31fa5a2c0251689 0x945aa4c7f804a 0x31760128c5c96ab)) (q (w 0x3a004c0250011 0x94009400f804a 0x26ae01289aa8027 0x2e12593c025164d) (w 0x946984b85804a 0x353e0128d4e9a63 0x319240cc0251031 0x945af4c65804a))) (q (q (w 0x34460128d1096bf 0x399a636c02518d9 0x9420d4e67804a 0x367e0128d9e8837) (w 0x38b215bc025056d 0x9470a4e2d804a 0x3a160128e849c2b 0x1832692c0251a49)) (q (w 0x945d7460d804a 0x2ebe66988de804b 0x334e47481a511a9 0xc6a74fc009110d) (w 0xeac3fc4ea1820a 0x2ebe46c8bae8757 0x3a8e004801310fd 0x214a752c1a30b65)))) (q (q (q (w 0x38540048ea78026 0x1a4a754c4d30992 0x2202755c4d30992 0x3ab60048013001e) (w 0x3962757c4990cc5 0x3c74f4e598c32 0x37aa758c0131d3f 0x742759c62503ae)) (q (w 0x75c4ef41d19cd6 0xe0c15b49df8c4a 0x2400988369cd7 0x102c1e082b69d6b) (w 0xadc5c74eb78822 0x2e3e75b838318e2 0x172275cc3df1ba5 0xf7c12b4ebb8b72))) (q (q (w 0x1aec16c89e487bf 0x3afe24a87609d7b 0x2632556c6ab1559 0x35c48f415f82be) (w 0x1fc01c4ec191aa 0x3b161b787589d87 0x3a9e004800f1d4d 0x2d12763c37511f9)) (q (w 0x65c4584ec98cea 0x6f40dc82fc9d97 0x17362dc85cc9d9b 0x2de446980d911b9) (w 0x3b3e06b88ea96f3 0x3722768c6650f15 0x2e2c5624ed38c62 0x22ba562c3db15be))))) (q (q (q (q (w 0xaec12b4ed58316 0x18c411c8ed78562 0x6840d489229db3 0x1bac0ed8c009db7) (w 0xf641e982569dbb 0x6a41ca8eb69dbf 0x39ac1e44395865a 0x39ae14e83ec8793)) (q (w 0x1e12770c61311c1 0x3b8e22884b5096e 0x1d8c346828d1689 0x1ba432b84d5098a) (w 0x3b9e13687669dcb 0x234c06e80df1105 0x3bae39785369dd3 0x1a2a566c29d1599))) (q (q (w 0xba2776c4df0c62 0x3ad2174c36b039a 0x3c7514eb5801e 0x3bbe1e082569d47) (w 0x25aa778c2d71aa1 0x3a82779c1b919ce 0xf2475b4ea18406 0xf1c77743c9834a)) (q (w 0x3fc08288849ddf 0x3bde1ec8adc9deb 0xa063ba828107dd 0x3be647a83c911c1) (w 0x2df676f8b7d04ad 0x3be277dccc707dd 0xe544694ef991b2 0x39921cac8f511b2)))) (q (q (q (w 0x6a45af4efd8b06 0x304c15783809dff 0x3fc4f443819d6e 0x34c4794c13820a) (w 0x3fc00a4eb7922a 0x134c21784609e03 0x23e406988d49e07 0x2e447148b549e0b)) (q (w 0x6a41c04b5585ae 0xbec5a28bb68703 0x3c1e33885f6976f 0x324a784c5591299) (w 0xbea649c25716e2 0xb6c06e81291cee 0x3c2e2c6894c9cef 0x32d2786c6770d11))) (q (q (w 0x18942eb4cb580ca 0x197c12b4f0f8ca2 0x3c4e21b850c9e23 0x32d220ac7070829) (w 0x157c0094cb58572 0xf444ad4f158ab2 0x256e29188f287a3 0xe7278bc1a70b65)) (q (w 0xa5c7334f19852e 0x15847154e67967a 0x350e6a18c7e9c57 0x2cf278dced71b91) (w 0x3c2278ec6790e1a 0x10b42ec4f098abe 0x148c47b4f1f8ca6 0x148c49f88f69e43)))))) (q (q (q (q (q (w 0x3c8e0ed89cc927f 0x3a7e2ac8f151d3d 0x361a792c509177d 0xec477d4f278dc6) (w 0xbac27f87529df7 0x3cae09489e89e53 0x742796c4d31299 0x1adc2ed41d195a2)) (q (w 0x2f8462b4f2f8d56 0x300e601841e9e63 0x3cce2a885470fad 0x1932314c62910f5) (w 0xf64192447388e6 0x21ee26a868c8c9b 0x399279ac32d0701 0x388c6e44f378abe))) (q (q (w 0x3cee166896e9e73 0x234a79ec61d0e51 0x10e43054f3f8aa6 0x1abc2f844398876) (w 0x6842c78dca8877 0x155c2ae894c8c17 0x37f61668dfc9e83 0xeaa7a1c65904ad)) (q (w 0x3c1c12b43ab874e 0x196477784089e8b 0x10d27a3c32d0586 0x8c41198f0f036e) (w 0x137c4ee8d6b08be 0x155c2ae8ea29e1f 0x3d2e06c89189e93 0x10a47a6caef007d)))) (q (q (q (w 0x9f41768b411002 0xb3436f81c90b72 0x3d3e14e822285db 0x3d327a8c6bd1871) (w 0x172442f88570fde 0x215e16685b90392 0xe3c556862d105d 0x2f42417c8dd066a)) (q (w 0x3d363708aad865e 0x20f43db885d114d 0x2abc1da483d9082 0xcbc4c64841863a) (w 0x2b944534f53866a 0x1b7c71d48a785ce 0x38ee33780e495cb 0x2ca7aac43508c5))) (q (q (w 0xe3c72d426f84de 0x30e43dc85d70726 0x1ad437088eb0ca2 0x14e44a64e5b8d6e) (w 0x10c40f285da9eaf 0x3d6e02a85fa9eb3 0x10b469284cb0d19 0x175c2ea873b1a9e)) (q (w 0x2e363738b8c8e77 0x6fc49e860912b2 0x1cea4acc6010372 0x1b9c61c895f0d7a) (w 0x1824475473b8ca2 0x219c3d5803e9a4b 0x203c40988590fda 0xb340e485b90db6))))) (q (q (q (q (w 0x50403d80789ebb 0x2e8e39e8ba280f3 0xf2239dc6230e75 0x137c6f443c9865a) (w 0x10244af8d4e9bd3 0x38ea7afc1e11dde 0x10b45a54e3b8882 0x3d861eb82569697)) (q (w 0x3a526ebc66f1bad 0xebc3028f639eba 0x3d9e46f88ed1ecb 0x217475dc6051d75) (w 0x3dae33b86829ed3 0xfc4553caa7173d 0x1e227b6c3af1652 0x367c56f86731eae))) (q (q (w 0x2a743b286590cae 0x2a76388873912ce 0x175a7abc2650d19 0x1adc61c847d04da) (w 0x188432886e70d6a 0x3dbe0c8890a84db 0x3d5e23e8f570bad 0xb4616882cf0c7d)) (q (w 0x5f21ebc3d707bd 0x183c6dc43df9dbe 0xbb630282ec8c7f 0x36e6264858d0b59) (w 0x229667688a519a1 0xcea668c73d1e21 0x3c466e78daf0e16 0x1d9a7b8c9ed1241)))) (q (q (q (w 0x33461ce876519a2 0xe7a749c7ef1d25 0x82c326439f869a 0x197c7738b9a8c9b) (w 0x3b9e1668d269737 0x2d92668c56119a1 0x1c543264aa7954e 0x3dce29f813a8c9b)) (q (w 0x31e063854109e9 0x296c5688b9f05d5 0x13d61f7881f1042 0xb745ab80c706b9) (w 0xebc6df82ea818f 0xc46514541859a 0x8a614482288063 0x34ba047c4a1011d))) (q (q (w 0xca47784b578b22 0x34be3118f1e9947 0x18426dfc6171c75 0x181468946118dc6) (w 0x15ce37d85729a27 0x2cc24b4c6cd12d1 0x1b847364b318346 0x373e3718dce9c77)) (q (w 0x3d626fec6fd1bf9 0x1b4c71f4e6d8dd6 0x345e38a8d169c7f 0x2e126ebc6171bad) (w 0x1c440124b858b36 0x354e3898d52804b 0x3a5257bc71715ed 0x1e444cf4e958e02))))))) (q (q (q (q (q (q (w 0x3a763808e9c933f 0xba23d5c6db0f55 0xcbc1c042e98dba 0x324e5c58c928703) (w 0x3b126cac6d91b29 0xcb45c74ec58db2 0x33463738cd0971f 0x3af2335c6d90cd5)) (q (w 0xca45624ebd85ae 0x105e20b8438958b 0x20aa21ccde91bcd 0x1e540d8482b8dba) (w 0x18e36f80628363 0x215a5dbcecd176d 0x72401f48578c0a 0x25e0c18096807f))) (q (q (w 0x19aa0c1c19d1969 0x1b7413e466b86f6 0x32d63028f5c84fb 0x3c3a42bc6dd10ad) (w 0x1b846ff4de78c62 0x1adc3288e309de3 0x38c66e78daf0d6a 0x5fc787c5691b95)) (q (w 0x160c2ab85ac9e3f 0x1d9c39e8f429eb3 0x3d2452a4f438eca 0xcc446f4a559a12) (w 0x3d767b488069e93 0x1b847b4cdf711ed 0x361a7bbc5231eeb 0x23a27bcc8f71512)))) (q (q (q (w 0x3bf27bdc51f0a46 0x6847158d3d182e 0x1c2c6bb4d3d8ac2 0x236c7788f671aef) (w 0x148c3708509177e 0x392c3414efd8df6 0x3d9e75d84250c8e 0x23aa77ecefd1eed)) (q (w 0x2a1474a4f119e22 0xfac77e8f109eef 0xfa77ec6e10a46 0x2bbc3f6885d0f56) (w 0x237c4008807059a 0xcbc41586050b72 0x24fc46d88e111da 0x20ae29187471dc2))) (q (q (w 0x24fe57787ed007d 0x3bc47bc8efd1055 0x3d32415c6e10a46 0x396c6e74ee18e16) (w 0x237c17688eb1512 0x238477888ed1dc2 0x3bf42848bbf11b6 0x3022176c82b0a46)) (q (w 0x884283805b084a 0x1a2c3f7883b053a 0x17ac25b886910c6 0x15142ab84371cca) (w 0x16fc3b187651c46 0x137c30285b90db6 0xc1428585ea9057 0x142e37f880f10c6))))) (q (q (q (q (w 0x36e433b875f0d05 0x396e26f8f591cca 0x199440f8e6b0d15 0x2e940c28c191492) (w 0x396c46a80fb0af2 0x3b94415835f168a 0x1bfc46c84e909be 0xebc30285b903ea)) (q (w 0x1c7c35a8b0311a6 0x3bc44768f750c5a 0x147c47487f311be 0x38c2415c5230dc2) (w 0x20ac4758a899512 0x2382415c5230dc2 0x148c46d882b1c6a 0x5fc1f642ed85da))) (q (q (w 0x20847768dcb053a 0x399456884b7096a 0x155c2ae836d1a4e 0x1b8471d876511a6) (w 0x1d9653f8f49059a 0x1a0c732875f1b71 0x3d645d38b05098a 0xd7c58088d51a7a)) (q (w 0x1b7c26f8de70eca 0x1adc35a83391de2 0x361c47b83af0e3e 0x29fc7a486e10c66) (w 0x2efc4748a7f152a 0x85428f85230a12 0xbb61768aa305da 0x3622262c5831e15)))) (q (q (q (w 0x2f745be476580b6 0x1324004482b9dbe 0x3b246cf4ba589a6 0x342c3748967153a) (w 0x2f760968178953b 0xfc2685c3e708c1 0xbb44ad4aa7954e 0x6540cc88d285db)) (q (w 0x36e633b82569b3f 0x38c6015803708d1 0x38ee46c80d311f5 0x1e2a735c6650bf1) (w 0x1a142b2828b0a72 0x369432886231dca 0x30e45a28675120a 0x9c425445658e72))) (q (q (w 0x13b43b38ce90e7a 0x12a62b08b030736 0x34e46d80d311f9 0x1d8c0e086470c69) (w 0x18d635d86b505fe 0xaa431a8e5b1689 0x399461181a3115e 0x1ad477284df1eb2)) (q (w 0x18d631686e10e3e 0x1a162df86e11511 0x3d8a482c6e11aed 0x1814482815f0776) (w 0x3bc469e88ed1d82 0x23ac46e8b790df6 0x3dec17688f711b6 0x24163708df70a46)))))) (q (q (q (q (q (w 0x3ec34186651831 0x171c78286470af2 0x216426f862d0c6a 0x140428183af0a16) (w 0xb8c41788e11c76 0x237c0fa85b90196 0x23b430286e10fe6 0x23ac7b485231de2)) (q (w 0x32c48284a901a6 0xbb429186e11ef6 0x140c1368dce8a07 0x140e29185030d0a) (w 0xbb44d080d711e5 0x32c254450b8a06 0x3adc2858f7b05da 0x2682254c2ed0a06))) (q (q (w 0x23cc75b80d7108a 0x12a42818f7b05da 0x210c7898de68953 0x15e407d896f102a) (w 0x361c76086b711ee 0x34f438f8703059a 0x29fc7a48a950c66 0x2de42918f7b177e)) (q (w 0x85417684e90a12 0x12a455186e10952 0x12a6330800885db 0x24b2176c2ed12b5) (w 0x2602281c91d0c12 0x142e645897f0c06 0x236c2bcc60711d9 0x18d669288da8b8f)))) (q (q (q (w 0x1a0a330c52105d9 0x30e426f8b450cea 0x159632887390aca 0x1a162ab85830b61) (w 0x1fce475860311d9 0x1ba45a28c9f04ad 0x24160098926905f 0x229a3e8c5810fa1)) (q (w 0x229e0e48ad110b2 0x335417381cf1295 0x2b446e041cf8dba 0x6f40dd83209297) (w 0x25be304894a837b 0x4b40b48e85015d 0x2a2604f817c82d3 0xa2c12b4c198b1a))) (q (q (w 0x1fc0d081688517 0x327e1d98aa682d3 0xbaa66ac2dd0649 0x13842344ce9859e) (w 0x1f9636e87e49a4b 0x399269ec3831a9d 0x308c3428d77982e 0x1a162d188d519a6)) (q (w 0x10726e0cedb1205 0x38ee23f800f0026 0x3c272dc2cd1b1d 0x7bc5a740f181ea) (w 0x2640574e858772 0x3b6e373863e9d93 0x3c32772c2cd0495 0x3bf6638875f080a))))) (q (q (q (q (w 0x3c16122824907d1 0x3c2e32c82670d11 0xf82788c0910161 0x1f92789c2450492) (w 0x217c3f787b719fa 0x18140e488571d76 0x215e0fa82cd0dba 0xb9a67ecd3f0bf1)) (q (w 0x353c7864df39be6 0x30fa1c1c38318e2 0x18408d4f4d8b02 0x3da62ce8eb89eb3) (w 0x3d0a018c0310161 0x132c2334f4398e2 0xe3c1998f229eeb 0x2d8e1938b629e47))) (q (q (w 0x38ba556c70b1559 0x2f5c55b8ad50d7a 0x2f5e31086511b4a 0x1082717c67d0d11) (w 0x162c78e4f7988fe 0x20be667882e9e3b 0x3f63f781f501f9 0x333e39d8d3d1bd1)) (q (w 0x3d8269ecb6915bd 0x366a6f2cde51ed2 0xfca6cdc245056a 0x11f27b0c3b1053e) (w 0x2adc35e8393071e 0x95a23ec6511b4a 0x16c7a74ab7856a 0x366e04e8d9a9e9f)))) (q (q (q (w 0x79a7b4c3bd0ef1 0x3d46fe402f805e 0x11a4027845e9efb 0x3e0608283249eff) (w 0x1ae463883f91b21 0xdb473c4d918d8e 0x132c26a80089cf3 0x8c611884689f07)) (q (w 0x20ba106c20d1f01 0x362a129c253049e 0x362e10283290e2a 0x95a7c0c5870a25) (w 0x1d0468b85f516ce 0x319449986bd0e7e 0x3e02499c3cb0cda 0x2d9e38b8bfb0d7e))) (q (q (w 0x187e222861f0bf5 0x1e2268bc36f16e5 0x161c3948f858626 0x10ec7404f878e2e) (w 0x3e2629788ee9d03 0x23ba7c5c52d140d 0x223438d4f8d8a5a 0x1e243568df6911b)) (q (w 0x161c38b8c5b0626 0x3e3c3588df69f1f 0x289a7c7c52f144e 0x3e3c5558f918a5e) (w 0x27e47c68a0711de 0x20727c6ca2f136a 0x3e3e00780090026 0x3e4e4ce8d951395)))))))))) (q (q (q (q (q (q (w 0x386a448c6071121 0x1e545158f958c5a 0x289c555832f1396 0x31443444f978a5e) (w 0x29ec2018c71080a 0x23ba7ccc6570ece 0x18b47c84f979f2e 0x10fc3f1881d1ad6)) (q (w 0x27e447784cd1af2 0x19bc63a4f9b936a 0x3e76358851298eb 0x287437c86050bcd) (w 0x18e456584451306 0x226457784370c76 0x181472f89829f3f 0x111450e86f90bce))) (q (q (w 0x2bbc21b863b0c72 0x18dc3a7863b9132 0x16c27d0c6d70c7a 0xdbc4ce4fa38352) (w 0x330244ac35f112a 0x3e8c4e588950c76 0x3e842a285531222 0x2dca31dca2b0dae)) (q (w 0x18dc44a83b30312 0x272a44aca2b0c7a 0x24c444ac895155a 0x144c28a86b10212) (w 0x28ac36b87170c76 0xcbc7cf8f928c77 0x145457b86b10656 0x20740858e4f1c26)))) (q (q (q (w 0x1c5c31e86370c76 0x365231dca2b0fc6 0xe943ba8a5d94ba 0x27bc37c899d1396) (w 0x1b1c50e832b065e 0x393c7098d7b15ee 0x258431b881d0216 0x1f8c38b86390c7a)) (q (w 0x177424e8b1c9983 0x267406b82e70382 0x36b22eec6e30656 0x1edc2ee4b1d8e2e) (w 0x272c6ca836f1146 0x2c74195832f133a 0x27043618f8f0866 0x2254498810912ae))) (q (q (w 0x18ec50986e31982 0x1c5c31e86370dae 0x3e5c4778f911456 0x3e6c4da89f91f1a) (w 0x155c2ae8f8e8bbb 0x13bc75f8f8e8c77 0x116428948958d7e 0x1b842d6871f112a)) (q (w 0x177431d8f89144e 0x27e44da87171f36 0x229c56a8a128bbb 0xecc06b87791152) (w 0x272c3008983133a 0x2ab438f83310656 0x1c5c31c8db10dc2 0x18ee31d852f144e))))) (q (q (q (q (w 0x19ac4c183811221 0x33b445288a90392 0x267430d8a1d0df2 0x25841978c850e52) (w 0xecc68b43818dae 0x18041c048958312 0x2ab439486e31426 0x267444a89cb065e)) (q (w 0x18f431b86d718ce 0x23bc7cb863b1456 0x161449888ef1f22 0x3e342ee85690b12) (w 0xc7a1c0c9b513f2 0xe047c545dd8212 0x186c2fa463b91de 0x24461978728914b))) (q (q (w 0x20ca0f9c1ef03e5 0x3cc2498c8e30f4e 0xee637e83b903f2 0x17dc2fa8059041d) (w 0x1ad435d8c2e92c3 0xbac40287569427 0xdec36c80d90aa6 0x2ab637e8e0e943b)) (q (w 0x307c1e1837f1a9d 0x155c53c437f97fe 0x2b5635585168787 0x22ca58eca850ed1) (w 0x22ea60fc1970312 0x30be60f8923030e 0xf0a642c0590649 0x19844ca4cc18afe)))) (q (q (q (w 0x11e6355847899db 0x239a176c2ed13f9 0x14bc4fe4d178a5e 0x3b84727c8e71c1f) (w 0x3cc63308cc11d7f 0x102274dc5811d35 0xe3c7af4f89856e 0x1d1c779832719ce)) (q (w 0x3bce21f851299cf 0x1d9c60a8393005d 0x134c216865d0946 0x19761978aba805f) (w 0x33e401981031c51 0x2aee38b832d05ae 0xc7c06483c1026d 0x1c5c16f84f10206))) (q (q (w 0x107c2548766982b 0x298c28b85190b52 0x12a65c787171e62 0x1afc3588f470ec5) (w 0xc7c71483f90952 0x30545c7871712da 0x3cc41968f350792 0xfe456e8c708953)) (q (w 0x368428b4add865a 0x1b0435986c715ba 0x12a65c787170952 0xcb416e83171f11) (w 0x10241ae82b6862f 0x1b242f785bc99f3 0x1bc21045ef8a26 0x9c411b82350bde)))))) (q (q (q (q (q (w 0x3bbc1ff83190cbe 0x1c5c3b18da119f2 0x3cd409a8b8f065a 0xc5c0858f310792) (w 0x75473482788bdf 0x1d6c32fc513083e 0x25323adc6bf0b52 0x1d6c7a14f5f8a5e)) (q (w 0x10241e38eef0632 0x1c5c2f7873d056e 0x17be0858b8f065a 0x3d1c3b385a90cbd) (w 0x33e477783ff0632 0xc5c2f786ad0d62 0x305409a8b8f0e2e 0x3cc41e48f35065a))) (q (q (w 0xa6a18bc4a90216 0x107c00484b9096e 0xa6e2ae85a90a26 0x16b425784950011) (w 0x195c00444958a26 0x3d7a24ac4950b0a 0x36c424a847508de 0xc7414d8a7b0536)) (q (w 0x10146388d9103fa 0x12a4085831707f2 0x2e3c55d80e3182a 0x1c5c7988f350792) (w 0x14bc4b3429b865a 0xa6e1968db10536 0xffc15b84051745 0x1acc6d08af6856f)))) (q (q (q (w 0x25b41018add0d82 0xc5e5c7832d0216 0xcb47348f4704f1 0x1a2213cc1d511b2) (w 0x16ac7328515096e 0x3d1c3b3855d0b52 0x38c60a8135056e 0xfac1968ef91576)) (q (w 0x3cc43a38395027a 0xc6414d88d9171e 0xadc2048eef04f2 0xc5c4418b8f026a) (w 0x2aec0718c1511b2 0xe5409e83eb1df2 0x3cc419687470536 0x7f4318886c84f3))) (q (q (w 0x4d415b827918e2 0x236418b8883171e 0x3be455d80e3182a 0xa6c1ca813d07d6) (w 0x3afc798832d0e8e 0x198475f41358cc2 0xa6e2c28ef284f3 0x285a15bc6e10cb9)) (q (w 0x1d8c323894b054e 0x31c413d8078854f 0x118401582a706be 0x1f4c41d8507084a) (w 0x1b7c030811b0f8a 0x6ac53a89a1119a 0x139c210803302fe 0x16d407386bf0d62))))) (q (q (q (q (w 0x10fc14d8d790fc6 0x12942c284c914c6 0x15847a089151d6e 0xe041f585a30a8a) (w 0x279c38b83030cc2 0xadc09a898712ce 0xfe4192407984f2 0x39c32b876714f6)) (q (w 0x1fa410f811b03da 0x285c0e488a70f8a 0x1c5c17180d7005e 0x6ac466806102fe) (w 0x1e4576894d182e 0xadc09a89871e62 0x339c5b1402f84f2 0x4d403c802f1342))) (q (q (w 0x1d9a017c279056e 0x388c21c8079880a 0x288469b84450b6e 0x9ee3008a170c0a) (w 0x261c13d86e708f9 0x35ac210427b8c02 0x10fc14d8d790fc6 0xa9e2c287170992)) (q (w 0xbc300827b1e82 0x4d4798896711e6 0x14bc017c279056e 0x10746888da284f7) (w 0x3c00980091d5a 0x195c03c81b6856f 0xadc03cc55d182e 0x3ad218bc6010c0e)))) (q (q (w 0x2564153831700f2 0xbc09a8f310c02 0x134c7cc407984f2 0x236438b855d182e) (w 0x87a18bc27904f6 0xddc3f2805b0c8a 0x217c21287b708c2 0x20f475d87e90a0e)) (w 0x1d8c476864712de 0x1b440e48efd0c2e 0xc662a288d911c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456776133339973017135667135255494038388785156),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,77078245444448234050519202),(23,1139534413736370296),(24,515042602433362833698198765704),(25,9334921796642577547410),(31,7261835529744121302002566739337220),(32,4685909879624235917343),(34,108203214755541699262603271),(35,1468220762757849127),(49,316932297389292598356305248281),(60,1139534413736370281),(69,4462669916623847844076646281920645),(70,68009641365164960433545370),(71,130302598054029),(73,389300641935207681905832873525591345864708),(74,38365811920806453636391324482660539411576364630033),(75,389300641935232441916208542080267184160785),(92,628944875140655635248625090734),(93,1071983719337091241),(99,5071206585475893846501901630660791),(105,92369446043669),(113,12080873621),(114,1071984270166769830),(117,11437512784544503373843),(120,819741999438700567),(121,14647012062339038109700),(126,71951726661730808404745035325595099177),(154,1139534413736370345),(156,981889732597473426),(165,8301958157414907936913),(175,100067638165525),(180,557121078272726585324201902213),(184,122607224676495),(193,6383334645262242160775),(216,314474552710676099483480530992),(217,94001324810660692282327078),(218,9372008966515296960686),(219,1139538264174731440),(222,1107986675685154966),(226,89464348029149190027550728),(231,51177428023221085793878941840464576518),(232,38091813840789822560441468532367408626981117509638),(241,8707908163811694452869),(243,810742502202318980),(244,1026915284316102788),(245,1026919682631049348),(249,2150098843603716459575852614696964),(251,89464348038143194538647559),(262,74357461157846294518292615),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(275,114852675801898521180602428),(276,126455716831369),(277,1121530463204860088),(280,8560226106688281059493),(285,8523422683936004055175),(288,14130782456952109105184),(289,1008926177124515936),(293,11363649245956354228265),(296,21270224056100978138143382098443239432),(297,139102986395829),(298,11437512784544772055078),(299,102266259734690),(300,9335115478367811158180),(304,107598678058756990325727277),(310,9335174033409303806120),(311,62870636653088118829883534),(316,139102583791799),(317,1139534413736370201),(318,89767428043307229095829545),(319,1013430876397641873),(320,4259940559476237568243381470343512272650354748),(322,1062977069368320145),(325,860289795288826018),(333,1108009217821393103),(336,14610298719827592028177),(339,8560302678328783331490),(342,32038895664264827462058000),(347,68010121102126211715580006),(360,32702415023542671729326757736682542253991788879876),(371,1387141674136010772),(372,11363649248705133297709),(374,139104865665144),(375,136905774579798),(379,846777897163456660),(384,828761848849604741),(386,1396149973036613654),(390,9187442420738211446838),(391,888879335660382870523494055958),(395,1139534414541758647),(396,468782923075618601212006190094337746733307097365989546873812997516217596380348420),(397,855785096552431766),(401,9076653869361651949718),(418,11437512783995016241190),(419,85837127659288651670724628),(420,1099008066954502340),(421,130870721258093759498174490),(424,1013431976714690720),(428,9076897086833086128283),(429,1148553159809392795),(436,114852675792886372512522269),(446,9371963921168879042662),(447,68009198625297191075578015),(448,123702239477814),(449,76473265890690621108625570),(456,9408965512753745215647),(462,1139514621251829917),(463,7084410015749225414812),(468,14905541226988472623148),(469,14905446628856175190060),(474,609136019573626447386241253544),(476,2596462902913688551228471345864751),(479,311992928795602618697247981598),(481,139103322226907),(482,1148524020670759074),(486,108203214782563847118823494),(488,9408965514402811355295),(491,1148522919883980959),(495,549700692145365843807275499662),(497,1144019871287656606),(499,125359158239381),(521,1491011),(522,1121530463137497257),(523,262474421489161483201370275844),(524,123709957603473),(525,9187519004480523124904),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(533,1459221259950268420),(538,125358017388676),(540,1139538264174674096),(541,140204444655847),(542,7674638256168252850309),(550,999917328669073543),(552,1035945575865442438),(555,1062975419496824969),(565,15053020595190753755202),(567,923326993851793540),(569,32947139744644019507281964),(570,932334193106534532),(572,1103486374659940518),(573,986377388634980484),(575,119860593524899),(577,316950433490394291414177030221),(578,115463853331053361089617967),(581,1139538263033618577),(595,8412679160296561352741),(606,1035950524204638342),(610,9150598493085333971064),(622,7563957791726800871560),(630,139102919237789),(634,21270224085808818997929907575645929492),(641,8412471989218493407262),(645,1035953269896061033),(650,122060220711062),(653,140202162249863),(664,8265123243004034752537),(667,126035018123768025208995866),(672,2596462901098639416655118619508756),(685,76473561164710336339083428),(689,139101979771037),(690,9408979015856314294434),(693,122408425186410819356295234),(694,14093884498193632993367),(695,107598714970261185723138084),(697,14093889002892771942487),(700,1035894441795461144),(722,38388006895667805359087654),(727,8302034753246813479069),(729,1013431976714305681),(734,15436906723),(739,1035920281392979992),(741,75566940623003356736667826),(742,107598678058758090038738980),(748,1062977070777794724),(750,74356870862036485904154783),(751,140203706269907),(760,140204444541154),(761,131404995559591),(764,13208364209366676987945),(766,14020097521897922011165),(773,140202833338525),(774,68009198625294443101831325),(776,16711999717),(777,869264005636980760),(783,9076838540038265708710),(788,1121531562514907305),(794,1026913082138239000),(797,7181353014),(799,1099008066954502308),(800,2150098845719447346883892655210500),(801,38387195256937462955900969),(802,2150190453584401461496005454520324),(806,8523220018653901873302),(807,1639378441399271468),(816,2072663),(817,1135037413527748780),(821,1878071421746716701),(830,1144045712428351662),(834,1139534413735116824),(841,1144034165945630846),(842,4523294292652238978202860016558118),(852,140204712960188),(915,139652339056665),(916,16712007864),(922,115457138711701986000461855),(923,139101979844796),(925,1139536612759666850),(930,1144052860663316666),(946,127557308047369),(947,139104060407996),(948,1387141674270367769),(956,14093889002892771967038),(957,4685968444011913281567),(958,93996011761017758568054792),(965,140203706269886),(966,115457138711705833821421599),(972,933445176853336168330711982121),(976,1751936540138848260),(977,11437553313091718209561),(978,1744450650623841049373604325670916),(979,1787965337157812228),(980,115457138711704186097483831),(981,13134550210374361489413),(982,1823994134176776196),(983,14362288152),(984,7748447747163028619411),(985,1032480683002443303965184925716),(986,3514653),(987,3547445),(988,9187541525778134745284),(989,16644751384),(990,3350797),(991,13872528070710259417189),(992,4706083583113257583045430704406660),(995,3449113),(996,3514649),(997,3547417),(998,8377402724799867251619418779992086),(999,3318043),(1000,1148541615004549144),(1001,3416349),(1002,257522055762161382530610438152),(1003,262470492037476332793191841836),(1004,3547421),(1005,3383583),(1006,869295345544478880),(1007,3514655),(1008,3547423),(1009,122060220588179),(1010,11363649242107862130708),(1013,3449129),(1014,3481897),(1015,3547433),(1016,1769972931565568044),(1017,1035953266741813272),(1018,1783483730447679532),(1019,14942340130748496445506),(1020,1819512527466643500),(1021,1842030525603495980),(1022,127008492937426),(1025,1071984268622536753),(1026,3121461),(1029,1139547610493222976),(1030,2576175539735826751410799137669158),(1032,3137847),(1035,3547447),(1036,9408708773487171616928),(1037,1108003719927292039),(1038,80273342496875),(1043,3547457),(1044,3252549),(1045,4503148070054836992469201363058833),(1047,1139531664151920802),(1048,12950091770787864870978),(1049,14610384314611744227394),(1050,130568490055422470280331314),(1051,756685010740740136),(1053,3416405),(1055,3514709),(1056,4990042273254063605149242020479144),(1057,3514711),(1058,1139536614907093149),(1059,1026900988382969956),(1060,96718788228420167501348881),(1061,864771401797632064),(1064,3514721),(1065,1134987379439861884),(1067,3984960646211910934569),(1068,3416421),(1069,1044962121573073032),(1070,3481957),(1072,31133566412661804285370376),(1074,3449191),(1075,3481959),(1077,1143994578694602878),(1080,269902968788186869195566759980),(1082,13540387581146570522690),(1083,963850593599782998),(1084,33551602663459632861003820),(1085,129757943013552),(1086,124826092412252981700476978),(1087,819735405523927094),(1088,1035908187637710950),(1089,80273342496792),(1090,1008886589873487968),(1091,810728206269186100),(1094,14056995511447355031656),(1095,657604719426961424),(1096,2596448046424512695001025459306537),(1098,21270224108100204067579118778065346585),(1099,1139511872942645421),(1101,7674624745369370738828),(1102,38388006850631808615448607),(1103,314474553374993101358482817084),(1104,129359785628248726321930260),(1106,9187586565073077551302),(1107,1032518465439133596883513319444),(1114,2596448046424512667958534423838752),(1119,126034354072493372836585513),(1125,14020102025498824900699),(1131,1013406683718885509),(1138,314473344264642967556124311583),(1144,9076653868811761819798),(1154,65894058146376852752597022),(1155,1134992872366907445),(1160,136904768495799),(1161,1148555359033942175),(1170,140203303493808),(1171,711649014467035166),(1176,309517049787010548074169810948),(1177,77078097843478995083387042),(1181,1121500773102297223),(1183,8621046651157975999391358970568708),(1185,140204444541112),(1187,9187550532977523703905),(1189,126034501659974902867107860),(1190,1117012568181407864),(1191,8449437548707872874653),(1193,16711688361),(1195,9187491976835109216406),(1197,16643981399),(1198,1044961021591093381),(1199,139103590383803),(1200,609138438975003871658447847592),(1201,125909181988997),(1202,70124486732196270763475077),(1204,14020097521899533074524),(1206,7932928714643804070023),(1212,8560329705973257527462),(1218,314473344264642967556124303389),(1224,1121531562514981047),(1225,16712106199),(1231,4686036011203080994878),(1236,9076622340864584368191),(1237,1148541615004549255),(1243,9408965504506736918687),(1248,1108007568822427798),(1254,1112492474403037348),(1259,2596448046424512667958534558154784),(1261,314473344264642967556929617951),(1262,123708347064456),(1263,125907236135081),(1264,139104932593728),(1265,136904567349432),(1266,631425893670432554441829171358),(1268,1116972980930379896),(1270,1144014365272825887),(1271,7932955736241568268438),(1272,2596448045819606860650316225044509),(1277,1108020213407473814),(1284,136904768413865),(1289,9113547359708362563741),(1290,1108003719927357575),(1294,4612235516959112183837),(1295,1071986468787191953),(1300,108203399286036679835312166),(1302,14647012061239258005510),(1304,1148557008301383839),(1308,93998705134287252797775901),(1309,123159664599136),(1310,15034138745),(1311,6936804533563372576901),(1312,115457138711705835902058558),(1313,21270224108092647469477738754936668191),(1314,6383316631413488566420),(1315,1148536116574019782),(1316,3383607),(1317,14093884498192760234015),(1318,3416445),(1319,7564052382712138514580),(1320,68009604521225754697244822),(1321,11437512784544503603222),(1322,77078356160945324436144182),(1323,1148557009912430812),(1324,1148539965200285846),(1325,3383679),(1326,115759370157600644002226229),(1327,316951038064047609715098034205),(1328,56826191963905616159858828),(1329,123709488226454),(1330,10330469431197724491784),(1331,93091568025196665124397081),(1332,1035932930072174726),(1333,1121531562716209321),(1334,134702322122872),(1335,1139546511787262172),(1336,14130782487742193238120),(1337,8302034746649542385821),(1338,9150310206077084893214),(1339,3121473),(1340,15101313244),(1341,139104060407987),(1342,127557107761288),(1343,16711614633),(1344,115457101795697489711996990),(1345,623997346740324037168890609694),(1346,2548021),(1347,9408668240540568117398),(1348,67103020796430335752716433),(1349,8338387735761333321752),(1350,2629941),(1351,11400380605617169367072),(1352,160950945671151468505186172948),(1353,127008023134358),(1354,833231906056503320),(1355,139104933036216),(1356,569519520464782982939780833430),(1357,833265441161150488),(1358,9408979024649320308856),(1359,122060220391559),(1360,5172583969358076896419974768468118),(1361,16711590057),(1362,1148541614467235975),(1363,21270224085808818997929907575645798420),(1364,2629943),(1365,2039992),(1366,11437553313092724842521),(1367,869298094524981415),(1368,15101296800),(1369,11806488233050628382752),(1370,136905640345652),(1371,837766849014022289),(1372,316951035850154569903232040992),(1374,9408974512256620175567),(1375,34894779011852227190011069044398328064087014342687),(1376,9002857885867424587923),(1377,968383332164452484),(1378,631407152995754114171500994708),(1379,1108020212937572502),(1380,73751264213560905203613829),(1381,136905573720233),(1382,11806776492018310324256),(1383,105015844151461),(1384,3416373),(1385,139102986543292),(1386,1103503968926580886),(1387,114852675792886372512571451),(1388,8781695141206178586793),(1389,9334881264245931221140),(1391,1148522920622260386),(1392,14130782456952109006880),(1393,138544975421464),(1394,126035018231857714196570165),(1395,3449209),(1396,810733703222796349),(1397,138553766912117),(1398,123709823836367),(1399,3383655),(1400,107900983300638041969311782),(1401,115457138711701986202050622),(1402,1139541563179573456),(1403,8191322743814277611670),(1404,1139534415481462938),(1405,1139534415682732237),(1406,139103322226893),(1407,140204444647608),(1408,287228385649131817761157406740),(1409,1139548159779184797),(1410,1144045712428294318),(1411,1071984268623323333),(1412,1013424278723928224),(1413,139653412757623),(1414,1148553161353183422),(1415,36572293687334791498874900),(1416,7932928714643804045462),(1417,869295894495019144),(1418,2596440602764017399259206200377376),(1419,93394242494730004807254076),(1420,2596457951153752716569418014162964),(1421,124826313813702166018711590),(1422,1400652473152479257),(1423,6490955450993076798540810050609212),(1424,15503777889),(1425,1071984268623085677),(1426,1121498015665127448),(1427,9408979010355669147810),(1428,316951035850177090650282180640),(1429,314474553190408538990710325280),(1430,440756830163169145189180882972),(1431,1148555360645005502),(1432,1148541614802854033),(1433,1071984270166909094),(1434,74357940935341590908985522),(1435,127557107744904),(1436,316950433490362739825284775965),(1437,86867928686625),(1438,1148557009711120606),(1439,316951037953259041289128001574),(1440,257522057164172478927826354196),(1441,114856697196610189892943964),(1442,1139514621721690274),(1443,11363716799950899028004),(1444,1121496924677243028),(1445,9335151507164830122189),(1446,96718788507646094117044256),(1447,11437512784544503603238),(1448,62871706505693199774892168),(1449,11437553318590417379366),(1450,5152341179578116917347605451817108),(1451,1148538315932745878),(1452,76473634987712128990462130),(1453,869283249304879128),(1454,38388006895662307465281567),(1455,7121271975399509983389),(1456,314474552304843223513463832608),(1458,2596435651003860257737006890876948),(1459,9408852905718818807991),(1460,130857454665901),(1461,1121531562716225717),(1462,9298230997419579539660),(1463,833265998501306502),(1464,1148555905367113890),(1465,2596457951153752788629761435336736),(1466,316950433490412286018457042976),(1467,8117414155484147056661),(1468,12080873493),(1469,9298230997419579277484),(1470,4503148070659668846165739286274198),(1471,74357940935341591244529842),(1472,940873120095352198416701169733),(1473,9002857885867559002276),(1474,9408979006507244077215),(1475,7261870196599025378302320429162534),(1476,869298644079460514),(1477,851279847053607069),(1478,1139538264443338916),(1480,9002839869819446468756),(1481,1387137825643986969),(1482,11437553318590417354790),(1483,1121499673590669476),(1484,1121500773102297238),(1485,9335097462319832858797),(1486,1121531005711491109),(1487,14093889002891697963059),(1488,1148544913673478303),(1490,123709689569413),(1491,864795044384989340),(1492,11437512780696078565398),(1493,62870636653085369849487502),(1494,114852675792886372512530483),(1495,9408839382824166801432),(1496,40877493286893093070546677368456577159),(1497,2596435651003860257737006890909728),(1498,7084252354570109820981),(1499,4949383369999090273135759551856788),(1500,96718788498638894392385561),(1501,123159664394265),(1502,1121531003228553241),(1503,14362771508),(1504,4361173682034490242070852326752391),(1505,316932297389270077608584019990),(1506,15034138720),(1507,75566940623001156840734867),(1508,123708347285640),(1509,115461233893394898830147646),(1510,1108003719926571031),(1511,130857454641328),(1512,136905708437688),(1513,117658684211351),(1514,85772041625732),(1515,9335174031760036692136),(1516,9002857885867424759941),(1517,9076653871010986516646),(1518,67103463518288104782012566),(1519,72241914774010535626440844),(1520,108505815248920068880187454),(1521,136905574113464),(1522,1144019871287582878),(1523,117658348609669),(1524,136903627571381),(1525,107901352330105554903859260),(1526,9076811512392852299974),(1527,1108009218089869510),(1528,1108003719121903763),(1529,118210789040275),(1530,9150553435095270719608),(1531,68010194790013415992754316),(1532,9408965512753745420478),(1533,9408965501208202059959),(1534,7121289990349184581792),(1535,869295895300382880),(1536,9002857885317668872356),(1537,609126650177158998776142250116),(1538,5030641753271088278678013163389048),(1539,314470321470415540720478142508),(1540,127558449922184),(1541,16711999672),(1542,8781695141208258961583),(1543,569516195697485668369336287366),(1544,108205022599515166275854434),(1545,9150409306713055330424),(1547,139103322087584),(1548,68009715161141307633746065),(1549,2535603289261842429467073706270749),(1550,703177750965524787600768081940),(1551,711647910324084761),(1552,5172633490890096238072543470485671),(1553,123708950970527),(1554,1013428127618302111),(1555,123709488226464),(1556,1013424279126278301),(1557,1013430327111319709),(1558,124828933210833736237334566),(1559,864777999537676313),(1560,9408708773487305965734),(1561,107601666485341776404848676),(1562,846777897163235461),(1563,105014636109975),(1564,139105000005820),(1565,9076843046387410083975),(1566,9408911461310067622054),(1567,140204511650014),(1568,130857253478576),(1569,1067447680156934276),(1570,1148541614467629206),(1571,614081130122138649675026276472),(1572,5152348602382944499075917903282326),(1573,114852675792889672658026525),(1574,9298023808193663434908),(1575,8449437547608159789189),(1576,9076874545743393079471),(1577,9076626847213997645974),(1578,626473526762809314453939830934),(1579,108203214782563847118823462),(1580,8523251547150365401238),(1581,1148541614467727510),(1582,77075810226509984157679766),(1583,8301827554674377588872),(1584,114852638899398225093468220),(1585,1148524020133961878),(1586,1148544911525945506),(1587,16711606453),(1588,6494006103054195196039),(1589,10470203527),(1590,77077212183564285625335970),(1591,1099005867797004493),(1593,1135011022027219100),(1594,9076843046387611984070),(1595,115457138711705835902189630),(1596,9297978754048064987190),(1597,9408947485158747242658),(1598,93701159967618915289718806),(1599,77078097798411661318832287),(1600,125355601207437),(1601,136904768413877),(1602,74356280566225577106915463),(1603,2150190453584585897409895756611588),(1604,1148557008301646014),(1605,1035953266741813289),(1606,968383331761438748),(1607,1130538760830238870),(1608,122060219670551),(1609,77075699505508196780597405),(1610,968373436358566035),(1611,74961333785352945877303326),(1612,1148557008100319422),(1613,9002880406064719110308),(1614,77078171589914098054824056),(1615,21270224085808818997920896526691065876),(1616,1026918033095172228),(1617,1040432131384615062),(1618,108202698242201285109932073),(1619,140202162667727),(1620,9150589481488032718968),(1621,614092616356500735821922615416),(1622,8302030241949530955840),(1623,11437535333329435811878),(1624,940873120095352198416701071389),(1625,7674638256169058181253),(1626,11474338740137988890665),(1627,9076667383459068944534),(1628,140203236565190),(1629,76774722469722402436710526),(1630,93696104730988573316341785),(1631,115758115495227372037423126),(1632,139103322202327),(1633,9408965508355497582782),(1634,9150553421901131186296),(1635,115457138711704186634248239),(1636,9150242661430939549736),(1637,940873120095352198417305051181),(1638,93091014645392451370721300),(1639,1139536614907191458),(1640,9335083949318437355677),(1641,869283245211238424),(1642,9076653871010919268502),(1643,1396146124343336982),(1644,93696104699460627078701094),(1645,2596448046424512685994376161935428),(1646,9408965512753074127007),(1647,93696104699460626340372505),(1648,11437841578103627202598),(1649,1148545463832150192),(1650,107598678076773038438522948),(1652,11363716799951167463444),(1653,9335043399330074755220),(1654,139102583685172),(1655,140203236507838),(1656,1071986469256954001),(1657,139104932896983),(1658,140203236540631),(1659,9408974489713611079710),(1661,108312969494662),(1662,11474370266437979136041),(1663,4649138005708648972312),(1664,7932969250889076744342),(1665,1148544913472413864),(1666,74356870862035935812698271),(1667,118203875909655),(1668,1148557009711014095),(1669,8412710707491702481032),(1670,7637744768021773295756),(1671,1040449725315408017),(1672,8043748802220791185540),(1673,13134545706772720951337),(1674,14905446628855839596585),(1675,14362288214),(1676,981902380337037398),(1677,7121289990349184696495),(1678,7121289989799294664879),(1679,4219251282054889266484086431613062),(1680,74961592138865116760277112),(1681,118211594346631),(1682,1044958821762605192),(1683,1387144422915194909),(1684,9150553435095270621214),(1685,74961333834901890245099640),(1686,124826313813702166018711574),(1687,15369609380),(1688,9408947485158948569250),(1689,124826313813717562738589758),(1690,127008023117960),(1692,136353804632183),(1693,11363649245956354154516),(1694,77077802695561171212624034),(1695,2941239),(1696,13245293703768039637030),(1697,9408947485157539201183),(1698,7748454942595938259461342417895486),(1699,15827450544176243048456),(1700,11474018942780788867080),(1701,9408807852679108141215),(1702,15532302638996890222600),(1703,106115355779234),(1704,8523224525002509721750),(1705,70126220933327874010955926),(1706,127558449938628),(1707,40546078726349731936860903593536077972),(1708,7674633752568625479820),(1709,2596440602764017399259205999001622),(1710,1044949476517675141),(1711,127557107327109),(1712,14056995480657136582688),(1713,1044953325009772679),(1714,1044960471164190852),(1715,609136625549358428175966994566),(1716,127556637565063),(1717,127557309087877),(1718,1044960471835836614),(1719,2596403464562838815329111993745430),(1720,1396198901773951014),(1721,93699942342885263777652774),(1722,112713230590085),(1723,9335065931073784643608),(1724,122060220588167),(1725,8523395679379461947524),(1726,8412652158497523302532),(1727,115457138711705835902189662),(1728,9408852905719624155286),(1729,7674633752569565028492),(1730,1148555360443162783),(1731,140204444647656),(1732,127557308579911),(1733,1040435979809628329),(1734,7895918079571503816727),(1735,93696104744499372198453273),(1737,11437274089914821238809),(1738,114852675792889672121196597),(1739,981886983952621719),(1740,1144052860663316671),(1741,62871669679760696973426833),(1742,871548476862227120909902413841),(1743,85768417058849),(1745,127008694124740),(1746,139105000005852),(1747,1026929028479910053),(1748,15827828883382608625684),(1749,1044961021591658672),(1750,136905708314808),(1751,16711983288),(1752,139104932782264),(1753,127007553274052),(1754,9003056068993060610221),(1755,9408965512753745240223),(1756,1076474122878681250),(1757,52896666541324006669254792),(1758,140204713124072),(1759,15503843494),(1760,8301899612812734611484),(1761,869299194305118383),(1762,85839452097665674579779604),(1763,1035925232349929606),(1764,129757943177392),(1765,15101313184),(1766,11474451341128017805416),(1767,16712122597),(1768,134705678311574),(1769,140202632265903),(1770,8449437548707872800916),(1771,135255434215631),(1772,1071984270166999255),(1773,140202833731774),(1774,114852638899398225093468189),(1775,11363716799950764785693),(1776,1044962122244219013),(1777,1148548761964232863),(1778,1148531715977003167),(1779,76473561119670489694281897),(1780,139103590686896),(1781,9003056068993060544676),(1782,1013430876867133599),(1783,113945243463828611120046100),(1784,1013431975841890449),(1785,1607818055877165076),(1786,1108003719927685270),(1787,17114800372),(1788,2474746160557239841457292339200020),(1789,123709823385745),(1790,11437553318590417379350),(1791,16712106215),(1792,1148541613997547665),(1793,9408663734191356371094),(1794,14093884498192558989367),(1795,96718788228421267012976657),(1796,1121523315238346888),(1797,108207678930658481849253958),(1798,940873120095352198416701071405),(1799,136353803845657),(1800,96718788498638895332106272),(1801,1108007568553951367),(1802,123709689569415),(1803,1013431975707672733),(1804,136905574121687),(1805,139104932921559),(1806,139104933036264),(1807,11363757335096324431897),(1808,2393557084698662332589892580884502),(1809,1067480670338154694),(1810,9187523510829668032647),(1811,74357498236005667501957255),(1812,74356059178275094828253334),(1813,1139534415682330781),(1814,77075699519013497903227025),(1815,76775497444674020832575662),(1816,127557308817541),(1817,123709823778911),(1818,16711688373),(1819,11363757332347545362452),(1820,138003609215111),(1821,981897982156251268),(1822,123709487833223),(1823,11363739317949035880468),(1824,140202833797280),(1825,96718788507646094452449305),(1826,1148541614803312848),(1827,1071986467646464175),(1828,314474553190408538990576066592),(1829,8818588628804915822788),(1830,9408852908469007302810),(1831,16644751446),(1832,11363487112520941248532),(1833,136905573982377),(1834,9408911461862038323398),(1835,122060220211335),(1836,1148544911861424294),(1837,93696104744499372399779865),(1838,1040455223410417811),(1839,16711606441),(1840,1396180210076278806),(1841,9187491976835109413023),(1842,119860593524760),(1843,5172640922157994983524606187921570),(1845,13208945173718607781929),(1846,1044961022799421573),(1847,127008694296791),(1848,21270183533376267524117599657289572381),(1849,2941237),(1850,11437553330685045162015),(1851,56826302738945650591973523),(1852,96718788228421267818274845),(1853,89464347758918368374235153),(1854,1148557009576632508),(1855,96718751587136349269131295),(1856,17114800359),(1857,9408695262138332397718),(1858,93696437024583479422476329),(1859,1035923583082487951),(1860,16643792920),(1861,32702415028987521927355516847590045967915260461060),(1862,1107989974287311011),(1863,1008926177124515961),(1864,140203236565158),(1865,15975497418159247663142),(1866,11437445230550093045801),(1867,93695551328666361425813529),(1868,140204511649982),(1869,9408965501208470495415),(1870,108202919607636518030991401),(1871,68010231742057156204273716),(1872,7010591510957722427527),(1873,981897982156128310),(1874,1013431976714297489),(1875,1135026966690889852),(1876,1135030815786934396),(1877,1144038015041675390),(1878,1035947774888738918),(1879,1135037413527691436),(1880,981897982156111924),(1881,1099004218327802025),(1882,981897982156013608),(1883,136349911810069),(1884,140202632143007),(1885,107598678076772488547999780),(1886,77078356052838589461323934),(1888,98966649946133),(1889,59243416400319521383055493),(1890,114852675792881974466060341),(1891,6198808639032118452264),(1892,62870046294216368882516103),(1893,5756032705080064180249),(1894,1098979476296196244),(1895,125351036887061),(1896,140202632265839),(1897,129757473013929),(1898,648554082684100632),(1899,102266461036706),(1900,6862949995027451101320),(1901,1139540463600836772),(1902,1031427681043259561),(1903,860288145685758111),(1904,139104932602039),(1905,77078245480481431196590214),(1906,11363649245956488470569),(1907,1387144423049437213),(1908,815233455163146264),(1909,126035128804232467466305562),(1910,130856984641705),(1911,869299743725289634),(1912,16980582631),(1914,8264965591174996852832),(1915,6789226074075533926550),(1917,7748672788910392995490671335276591),(1919,8301904129064732737693),(1920,55314223014629288371585052),(1921,1013422629388877957),(1922,1144019320927789214),(1923,9076843046387410395302),(1924,9150598491985956544632),(1925,1139541561568633005),(1926,1062963875161702575),(1927,15100805215),(1928,4219246330294658328979492876386436),(1929,864796144030818462),(1930,1013431426018943123),(1931,1013431976714281105),(1932,9335128966624020021405),(1933,8707908161612000075938),(1934,1148557008704381135),(1935,15100272673),(1936,17046683735),(1937,9335165016312028504233),(1938,12080308276),(1939,140204444549349),(1940,7708078259142073018538784568287282),(1941,74959267587872811111186552),(1942,9150598490336890830968),(1943,1112516666678870180),(1944,1139534415481282743),(1945,309517049787010571166598676524),(1946,8301904128514037399709),(1947,8302030248547540246552),(1948,8560316194625290813616),(1949,11437373174605322559519),(1950,136904701313193),(1951,85770296336408),(1952,9335169517714511872120),(1954,609136625549358421578226122914),(1956,1121498023382663192),(1957,1144000075715223573),(1958,1148555359436939483),(1959,10921269704093625294884),(1960,139103590703292),(1961,1121502422502916148),(1962,70126110189806989656260740),(1963,604186074354943536046754136232),(1964,84626320150167019860426769),(1965,74357498236005667501695111),(1966,93393799696300595745202212),(1968,96718788507646093580116000),(1969,292185285143143902069819613225),(1970,314472437090649399869382762537),(1971,484600642772778244577280720165219971964964),(1972,115457138711697587953852447),(1973,1062977069368598703),(1974,316951036920110767672687640608),(1975,8264843959344669401113),(1976,9371765731442414837814),(1977,1004404982089474194),(1978,127557241979016),(1979,11400551742402673942569),(1980,65894242622850078675615876),(1981,1835095),(1982,93696436884977388666396697),(1983,127557309071495),(1984,9408947486809692717254),(1985,14631444613),(1986,77078245480477031203790999),(1987,631424987086793362052367179927),(1994,16980582615),(1998,1108020213407473862),(2001,1013431976714576029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756145,get4 s2756145 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756145 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237418c862311d5 0xcc469801716f2 0x1afc35884e70842 0xa9c6bc87e30ac2) (w 0x132421f829b184e 0xc5c732858515da 0x1e413d88d911b6 0x4d413c8717005e)) (q (w 0x3cc418186610702 0x27f430489f4805f 0x198468c403392f6 0x4d6361851280f3) (w 0x3ac213cc70f1679 0x16146f8427b89b2 0xc663558a6e862f 0x3e021bbc6ab1f39))) (q (q (w 0x162408643818e1e 0x1c4c5498513072b 0xfe629788828793 0x1c2428983950a31) (w 0xbc23a83f9129a 0x10d21caccc11a22 0x395c23084670c46 0x11f670a800f0b0a)) (q (w 0xe566608d11072a 0x309c53181a50219 0x23da24ac00d08fe 0x17be51a84a98a5e) (w 0x34441ca847d0841 0xe56660802f092a 0x23ac1dd81c9161d 0x237c34288db11ba)))) (q (q (q (w 0x6a40178b790a5e 0x2ab4453880e88fb 0x24d44c389a1142e 0x2de423e88f31372) (w 0x7ac6d882350bde 0xe4c201838f080a 0x11843008737085a 0x39c025805514fa)) (q (w 0x694269855d005e 0xe4e2238c170352 0x1d8223ec6b5191d 0x11f623e8319158e) (w 0x157422383930cae 0x1da412e80968727 0x205456887df1726 0x221c1668aad101e))) (q (q (w 0x6e407783bb19d6 0x21ac493888f002a 0x11bc441887f103a 0x6a42b480e10726) (w 0x134c2d681a50356 0xe54240855d182e 0x2400ac02f0826 0xc08640978026)) (q (w 0x1d6212ec01501c3 0x39521c9c7550d22 0x10721cac6790896 0x398224ac10b0206) (w 0x1e5459583f11552 0x6ac05a44d3875e 0x32e402c8e908cbb 0xe4e32383928cbf))))) (q (q (q (q (w 0x1a1635d86c70a25 0x1d5620f84210a25 0x26b23acc4450bf5 0x14844e1475b8cc2) (w 0x2076699881e8fbf 0x353a41ec36f0081 0xed4207886d85ba 0x25660cb8848914f)) (q (w 0x2e623684910171 0x12460dd81bf0bf5 0x25be4a88713088a 0xe02537c55908fd) (w 0x361a1c0c5870bbe 0x3b6a55dc6e30c4e 0x157c5374ac78ca2 0x29c6538877494df))) (q (q (w 0x2b76366872d0de2 0x9e22bec8310af9 0x185c4b748318b0e 0x2c3e333857c92df) (w 0xb3406780db0001 0x28b60678a2c8003 0x179a59ec52112a1 0x201a023c5e9008e)) (q (w 0x24fe1668801127e 0x23ea5b1c1a51849 0xeb41ba891b0342 0x2e3e0bf83f307ea) (w 0x380a1e4c4450791 0x1c4c30f4ba38212 0x3056084882a8c3f 0x356a638c7090a25)))) (q (q (q (w 0x384a647c2cd06de 0x15fc7094cb98b0a 0x22760c5889c99cf 0xd3412283cf0741) (w 0xca410182348743 0x9fe272827e846b 0xc9c63180551861 0x19c7644ceb85ae)) (q (w 0x186c2208d6c99f3 0x29345d6824a8883 0x66c4244bad95a2 0xaa40c583f49093) (w 0x31d62258c749a67 0x91413282710369 0x2ea60fa8ba8836b 0x27024c8c70b1321))) (q (q (w 0xdbc5d94d378b26 0x3e0c2344d918db2 0x404083886a9b43 0x38a416e82569b63) (w 0x17d425d85129be3 0x40c65d4e558e26 0x39867ad8d669977 0x2fb6389844b17d9)) (q (w 0x522734c5b91681 0xb9a75fc0bf0186 0x4ea76dc0d106f6 0x64c1fa413b8a7a) (w 0x72473443f586ea 0x39a62bf89c08a7b 0x23da6d1c4451b45 0x7d45784ef38a5a)))))) (q (q (q (q (q (w 0x2bc630285b91a26 0x2d9277ccf831ad5 0x3bf6166819101a2 0x24c470284ab0ee9) (w 0x8c066804314b6 0x36445b28d5b103e 0xb345948e4907e2 0xebc77e86fd0e5a)) (q (w 0x8e1ba86d90f2a 0x316a066c18b1c0d 0x361c35686b11f0e 0x21ea594c62d1263) (w 0x10fc0044efd8cb6 0x124c7584d119a22 0x12c629c84b11e63 0x3d0e26d84cf1d61))) (q (q (w 0x22a7a3c8111ce9 0x292045c4710abe 0x2f842fc42998532 0xecc5954be18df2) (w 0x3d6a7afc9a51eb7 0x3e262a98f8186ea 0x33b244ec2a91139 0x2372676c9a31f2a)) (q (w 0xa5c12b4f8b8a5a 0x1bf46578be09f1b 0x17e4434881703ea 0x41c080875497c3) (w 0x21945c341079af6 0x42419d4caf902e 0x9ee266827a9f1f 0x3d0a7c8c1a70b6d)))) (q (q (q (w 0x3d0e2d885b70afe 0xc5c7c9c55f1d61 0x3d0e0d38f430ab2 0x309c70b8e9f0b61) (w 0x16dc2bf827a9d3f 0x18844cc427b8b62 0x33b436586d50e3e 0x9ec2bf8f929f2f)) (q (w 0x3a7e0d48c271d3e 0x16d42d884af1e61 0x1cfc638872307fa 0x1e2c3c285df0d5a) (w 0xce479e47238b0e 0x266c67e8e969e63 0x36dc20d83a5123e 0x237435686af0f12))) (q (q (w 0x1994594898d0b0e 0x25c44cc87090e46 0x1c8e55d8df712a6 0x2aaa67ec7091b9d) (w 0x46a38ec9930e3a 0x219c3e485eb0eca 0x1e8c0778813102a 0x137c5b1891f0302)) (q (w 0x181474f88ff16f2 0xce47a9897103ea 0x26642dc871d0e52 0x23744cd86f919fa) (w 0x9d47c6471d977e 0x23fe1a6868d0d16 0x36de34182b30cf9 0x10220f9c2d303e5))))) (q (q (q (q (w 0x3e2c4cb486d90da 0x3cf64d087231d3f 0x268446e8bbd1bed 0x1a325decf3d132a) (w 0x32bc4554db79b6e 0x22ae37e8775115a 0x17d42fb805916dd 0x32be357841a96df)) (q (w 0x18544888f3d9bfe 0x265c38e8f539e62 0x26845de89a51f16 0x1afc3c4471d977e) (w 0x2efe26a8daa977b 0x335638b83c119a9 0x31d2170c2e10191 0x22344b44c758e26))) (q (q (w 0x42438b851c9b57 0xa6625f82989f1b 0x291a25fc5711485 0x12c46e54a438bbe) (w 0x12bc52144b18b56 0x12c44cb44af8966 0xebc3d444b19f16 0x2b5c70688788b57)) (q (w 0x1a3c37c84ad050e 0x296c0b08a410ef2 0x213c42687e1149a 0x15c41d985a710aa) (w 0x31820b0c72d0f3a 0xa1e36686f1111a 0x179a256c52f1341 0x139c3518513086e)))) (q (q (q (w 0x169e2708e0089cf 0x266a2f3c1b71a21 0x165c13c468f9bb2 0x183c63a42798ce6) (w 0x1ea60ce8c148d47 0x12c62da84b10b61 0xc82426c70f1a61 0x213e38b82df0206)) (q (w 0x267a42ac2c7143d 0x161475849978776 0x1b34113499b8afe 0x1ce47338788844f) (w 0xa5614a80a49343 0x15dc1d4848f0fed 0x35fc3ba87510ea6 0x1edc52d88a30ae6))) (q (q (w 0xea639686fb1002 0x1a2c3c287411dad 0xd34133828a8ae7 0x15de278810c8517) (w 0x1c3c2c38513188a 0x117622e85188df7 0x242250fc4d719f1 0x291e4ca88e701a2)) (q (w 0x3b607480ed0f4d 0x305638a84491c4d 0x1ec259ac4f31669 0x1ec616b82fb062a) (w 0x82c60682970649 0x31bc0094c0d8e2a 0x16ec4bc8c6f896e 0xbea63ac4f30dd6))))))) (q (q (q (q (q (q (w 0xd3616b834d0622 0x175c24c8dd70025 0x31641788cf98bb6 0x1bac2dd8715018e) (w 0x13cc06284f10d7e 0xd3463a85f6818b 0x16ec38a80c1018a 0x31bc2fb40c58dd6)) (q (w 0x314364874312f2 0x1bac38a85bb05ae 0x316417a8cf8818f 0xd5c06387b1017e) (w 0x1b241ac83530e86 0xb5c2dd8715018a 0x36d412b40c58dd6 0x4437585bb0416))) (q (q (w 0xbd46f540c7818a 0x2fc606832104ae 0x31400886eb05ae 0xbc638a85bb018e) (w 0x7842eb827505fd 0xbc47a282f58dd6 0x1c5400880c5018e 0x27ca062c2d70b76)) (q (w 0x14844f440c78a5a 0xd460a841c85e3 0x16ec0f082f50bb6 0xbd606286eb05ae) (w 0xbc21a6c5bb1829 0x3141a688771906 0x36d2178c5bb1cda 0x113c713434d8dd6)))) (q (q (q (w 0x19bc00443538e2a 0x117a1abc41d0866 0x2dfc1ab85d50d02 0x124410582f504ae) (w 0xb5c38a85fb0bea 0xbc41a980c50dd6 0x31617884450b76 0x312105c4ef16b1)) (q (w 0x1c5410640c58c1e 0x2e240f08c9a841b 0x23e2178c6eb1dde 0x198447342f58312) (w 0xd66330897a86af 0x10ce27585471dd5 0xc5a1fac2a907e9 0x37345ca43178356))) (q (q (w 0x1bc43cb86a10d22 0xa042478874889f 0x1bc436682870ea2 0x1d4c29a872d0f22) (w 0x293444988270e5a 0x1c6c4448a5b1116 0x267c25586cd0de2 0x2362140c79b15ba)) (q (w 0x13ce1e284918a5e 0x6e4328862304b1 0x161c78b41bf837e 0xfbc12d875084b3) (w 0x29dc630453586e6 0x1e541d7837507de 0x1c56095817a8d23 0x2fa23a1c7951771))))) (q (q (q (q (w 0x1b9c5a547b1866a 0x29de0d18c1890eb 0x3a6a5a5c5611e2d 0x1c1c4524b598e7e) (w 0x2ee62778ce6914b 0x12ba5dfc623177d 0x1c5c68244af8b2e 0x89e3c8822697d3)) (q (w 0x232a178c3c705e1 0x1b8c5eb48cb8dae 0x24ce388893297af 0x22a56ec79115b9) (w 0x112c72a408b800a 0x41e3898106981b 0x23fa578c70115e1 0x165c52148ff8516))) (q (q (w 0x21e631c88789487 0x2d5201fc2cd007d 0x6744154b559d9a 0x159631185649057) (w 0x2e215bc47f056d 0x11b422040b98932 0x14f6302853c8883 0x12fa143c795050d)) (q (w 0x1c047b144bf8f26 0x30663808f64982b 0x2eb2448c6f31121 0x1a642734bad8daa) (w 0x3f630280fc89cf 0x58234cc6d91129 0x238c0004161831a 0x225626f8ce28003)))) (q (q (q (w 0x31be47a80d71345 0x31d65bc81a11d81 0x1a1c2fb828912c1 0x326e39f8f4c92c3) (w 0x16be2ac85830b5d 0x2f6a673cadf18f5 0x24947324bdb95be 0x1c446734cf991ee)) (q (w 0x2c1e5838b6c99cf 0x17da632cc6519c5 0x1c3435e8b710512 0x39bc21682b69a0b) (w 0xade2f08da30d46 0x2812626c2451899 0x27d2698ca031a26 0x3bbc18e4db58cc2))) (q (q (w 0x1f7c4e74dcd864e 0x336666c821c8fbf 0x299e36c837b14cd 0x2d0250fc087143d) (w 0x87c49f801f0036 0xb340fa827d168e 0x384a00dc1c90b72 0x1a1a00fc70f0b0e)) (q (w 0x18043238a5b1796 0xfc44eb8b73103e 0x2d0636687950e5a 0x6441d782410b55) (w 0x76c22989608483 0x18fc2dd87130bea 0x114e375860f0692 0x2d7a4b0c1931c0d)))))) (q (q (q (q (q (w 0xe342054b47865e 0xcdc20a440b866a 0x2f2e2728d5896bf 0x95a6acc66113ed) (w 0xb7636282dd1d66 0x2ab44ff8589126d 0xd7478d4dd79efa 0x302435686b30932)) (q (w 0x2aac316833b0e3e 0x35c1af811b00b6 0x2b443e4811d0ed2 0x20540c480ef1c42) (w 0x24dc1f18ea7101e 0x16242bf85851bae 0xc0c1f5896b0ad2 0x1c241d786fd0ed6))) (q (q (w 0x4326ebc2cd05c6 0x137c0d085ad1e2a 0x145c709829b1b96 0xcea6f5c7090d62) (w 0x381e6c38aff0c66 0x2b443b48deb120d 0x145c0738dfd101e 0xc0c6eb89930d62)) (q (w 0x241c3b44dd78e12 0x4344078f1515a2 0x1c040b385ad0612 0x39c5118dcb09be) (w 0x384c14d8445074a 0x1ac41bb878918b6 0x28dc2c38e070d5a 0x1c2418183eb1bae)))) (q (q (q (w 0x20226ebc2cd05c6 0x1f940308deb9a8e 0x373c4a98a191312 0xb340778709119e) (w 0x60406b8dd713a2 0x381c0d584189c0f 0x375c4e88587122e 0x3a9c25785b48833)) (q (w 0x3e8c2ac855f0352 0x375c4e884190b0e 0x381e55a89928833 0x3e8c78984591f0d) (w 0x30c14b813304ae 0x1e143c4816306b6 0x2fbc277873f1c9a 0x1c244b58ea71382))) (q (q (w 0x4ce2c385ad095e 0x2ac62d8f8f0359 0x1ac453683fd0466 0x2aac3168c091b92) (w 0x157c24b849d1bee 0x1c643c48ea90b5a 0x58e23885870e12 0x58e0b186ad1325)) (q (w 0x1bec02580031af9 0x25ac6e78d1114c6 0x2fbe75384af0e12 0x298c14d83131779) (w 0x2fbc3848aab0b0e 0x3a9c25785b50342 0x159a257c5870ab2 0x31c25dec7091cd2))))) (q (q (q (q (w 0x1e2435f873f1a22 0x161c3848aab0626 0x31c6257856697df 0x1ec454184190e45) (w 0x106647a876b0e12 0x10644e88dd71c0d 0x2fbc4dd8c710e7e 0x23d44b584af177a)) (q (w 0x106409985b08833 0x124c2da41338b0e 0x161c09981630b62 0x58e2228a228267) (w 0x23d41988dd71375 0x1ca44c4895313a2 0x10664c4862f156a 0x23d4249c52313fd))) (q (q (w 0x2d9220cc419095f 0x10647294723859a 0x25ae47a84931312 0x2a0e22f84971ad9) (w 0x23d455a8dd70925 0x2ad44c98492956b 0x219c01f4ab591ea 0xc2c10f881300be)) (q (w 0xb3430281c904fa 0x373c51b89a31432 0x23d438481330f62 0x7d43808ab513a2) (w 0x35401f405f92d6 0x1fb44078ad10fca 0xc2c01fc81310ce 0x23d402f849281ab)))) (q (q (q (w 0x39a47548b6280bf 0x3bc4ff89370e12 0x23d402f80e701ea 0x124a02fcab513a2) (w 0x8546ff86af0836 0x288c18188f512d6 0x424249405f80be 0x2ad602f89bb11ea)) (q (w 0x1b45f7cb091811 0x31c626f8d6b0346 0x23d455a89570925 0x1c2c316871f0d62) (w 0x26a255ac05f1376 0x214c4ff8a910206 0x13c29185f3053a 0x302448386831b92))) (q (q (w 0x2c242af849d1abe 0x14e454184b51d4e 0x137c10a8dfb1b96 0x319c63789a31b9e) (w 0x1c2c38f8b9d0d66 0x2ad449b818912d6 0x17c4dd891113a2 0x58a2f9c8f50c5a)) (q (w 0x37243238e231d76 0x28dc1d983ed053a 0x208429189ff0266 0x33344038ad110ba) (w 0x268c26f8917120e 0x286436d8c6718de 0x1c2c38f8b9d1b9e 0x2ad449b818912d6)))))))) (q (q (q (q (q (q (q (w 0x17c4dd891113a2 0x17ca0b1c8f50c5a 0xb420b1c163034e 0x216457787e50f56) (w 0x88c3f487e715a2 0x288c2dc86050df2 0x27ac5158437088a 0x2fcc6b5885285a3)) (q (w 0xecc548836b05a2 0x137c0998d23146e 0x28646338c6f1346 0x1c7c5ce86b11b9e) (w 0x2ad449b81890e16 0x233c15488f500c2 0x24444e8896b02c6 0x124c316805f1376))) (q (q (w 0xca4564405f91ea 0x385c688413385ae 0x4b42ac854282c7 0xb460378964825b) (w 0xdae02f85211465 0x2aba249c1dd047d 0x147c506454398e6 0x10a449f436b86d6)) (q (w 0x1cfc2ca87888be7 0x21402680ac919f 0x2f0a483c053057e 0xb5c58849658552) (w 0x180c2dc8cda92d7 0x128433149a38d9e 0x98411344a184ee 0x98652688590c96)))) (q (q (q (w 0x26a61b282d31ab5 0x3b4a4f5cc510769 0xafc55b4aaf8466 0x2ade0d08c28956b) (w 0xddc37184b716d9 0xcea564ce530c5e 0x2504555862d054e 0x3c944ca87190e3a)) (q (w 0x2c4635687849283 0x15647588ac91281 0x266c2d68ced0e8e 0x159a4a0cf25132a) (w 0x16b4676874708ee 0x250479289951336 0x3e1c7af891e9593 0x2aac316833b1f1e))) (q (q (w 0x1c6438e898f19da 0x12c40bf87091f2e 0x2e7679289951336 0x6b433182c51da5) (w 0x26943c481671e26 0x1b8c198898d09a6 0x14ec5ce8e5314fe 0x2ef40738ac91d62)) (q (w 0x5fc2a2894115d2 0x1d1c4cd84b10b5a 0x1c6438e898f19da 0x134e79289950e12) (w 0x125c24e8aaf1811 0x1f3c46581268a77 0xdd46e487f90c8e 0x574665829d19ae))))) (q (q (q (q (w 0x29341f983f101d6 0x22a441388170fc2 0x381407789a9115a 0x1cb43ca83b30dfa) (w 0x161c2c489a5123e 0x9ec2d6817f0ad2 0x263c676899d0a76 0x3e5c46e87190e3a)) (q (w 0x266431784d30e12 0xcc44c68e530dc6 0x3ae792899514fe 0xfc445b8f4315d1) (w 0x3c944ca8ced019a 0x1c6438e898f0312 0x1be4347412791ba 0x296c3bc87770cca))) (q (q (w 0x247c1d98127103e 0x3c944ca85690b12 0x263c67687950e5a 0x6b2093c7190e3a) (w 0x157c7c788871abe 0x12c42d685170fc6 0x2ca469189a5024e 0x264c19d86af0d62)) (q (w 0x3ac4b88aab0c5a 0x1c2438c871d09a6 0x3ae26f8f25132a 0x49e36b85530d21) (w 0x11a20aec5531c91 0x357213dc43100de 0x16c6a644b180de 0x1a3e3248c0689a7)))) (q (q (q (w 0x332a075c0eb1d3d 0x1b541b982a51ac2 0xa1632a82848d23 0xb7238ec0851135) (w 0x3ac25642dd8d66 0x12b604380b281d7 0x10aa249c06f0925 0x9dc621442b9052)) (q (w 0x1e64648830484ef 0x205c1d781f50c0e 0x4d46ec47999126 0x3ae07588dc8fc3) (w 0xda2414c47f1a21 0x1cb459c4887949a 0x205c3f78cd8916f 0x191c42b48cb83de))) (q (q (w 0xe0e1c1876291bb 0x13343c5828b0d11 0x157468c858b0ce6 0x36943288c390aae) (w 0xd4248fc73912a2 0xdec71f43518b16 0x2e24075494181b2 0x137c30b8c6492e3)) (q (w 0xdb454782ea931b 0x157468c498f859a 0xe3c07549958aae 0x12262448b80871f) (w 0x26662c0858b1a31 0xebc0fa844f1155 0x266e29788f4889f 0x26765dc8cb9001d)))))) (q (q (q (q (q (w 0x26962dd860f0699 0x6740bd81431b05 0x11143f04143813a 0x165c64e47e18e26) (w 0x7ce16a81f2951f 0x14f2557ce3501d5 0x14f616687e50be6 0x352156c0610559)) (q (w 0xd1415640d583ea 0x87c31b825b1d0a 0x190c13e803f0036 0x1be40e4860510ae) (w 0x14f200dc1f5059a 0x26f450d827d81ae 0xb3401f8e94855b 0xf462cd83d0868b))) (q (q (w 0x14041858bcd15e1 0x14f438081f5196a 0x1abc358841b11da 0x147c47387090e3e) (w 0x237c166895311b6 0x239a2f9c62d1222 0x373c38486439ef6 0x17ce2d185f311d6)) (q (w 0xefc3a488cb1069 0xc2c49f80fb0496 0x32d460a864b01b6 0x16e430288570a7a) (w 0x13a40e486dd03ea 0x229a1dfc703059a 0x2ff449983cb18e6 0x1d26382832f168e)))) (q (q (q (w 0x17ce557852d0be5 0xa746fc85c10fa9 0x2de4346837b143a 0x157c24e805b11a6) (w 0x12d45848e651812 0x14e417185bf1506 0x1b7c16684df0b6e 0x1d5c172821a8b83)) (q (w 0x20ec52687ed0a0e 0x16c212880f1026 0x119c22f8e75053a 0x12ec25a88d51882) (w 0x191c3298e651846 0x23b435b81f51eae 0x23ac30886e31b9e 0x13a402f872d0b82))) (q (q (w 0x18b417183570dbe 0x16dc29c854511b6 0x239c37e8dcb09be 0x170624e8db685cb) (w 0xb946138f531cca 0x18b448888df0ed6 0x372c26f85b70a72 0xefc47542e592a6)) (q (w 0x373c47388ed00be 0x1c142c38c651b7a 0x236c46f82e511ee 0x137c6e5862d1222) (w 0x236447488ef12a6 0x13c60442e587d6 0xefe26f8b09097a 0x1f566e7852305dd))))) (q (q (q (q (w 0x372c1df8e810e4d 0x137c2db87d51506 0xab4512483b8c5a 0x20ec22285871316) (w 0x372c2db87d51506 0x1f56316830309be 0x373c502853d1405 0x25f43828e8101ae)) (q (w 0xb944a987d5141e 0x1d223eacaaf0be6 0xcbc77083cb1d1a 0x1d2638289530c5a) (w 0x16dc2c383bf1505 0x137c6e5898d1b9e 0x1c143a489af128a 0xcbc55547498c5a))) (q (q (w 0x1f543a489bd1077 0x1d262f98aaf05c6 0x309c7a985c11d45 0x372c29c84df0c5a) (w 0xc36291830c8b83 0x137c55585b70b82 0x1d243b583eb135e 0x2abc2f982e51076)) (q (w 0x63c6e2835c8b83 0x230435686b30f6a 0x10046a78dff1012 0xdec53383fb058e) (w 0x2424523868d1b6e 0x305c2af849d00be 0x2aac31682e308da 0x254426f85b70a8a)))) (q (q (q (w 0x61e0c3811a831f 0x16c40a88c10f92 0x35c0778aad058e 0x12d4494868b08ce) (w 0x63c68c8c230976 0xb34316876b0a46 0x372c26f85b70a72 0x36dc24e8828831f)) (q (w 0x309c67e8f531506 0x372c2db8539031e 0x63e316876b09be 0x1b2c00d841b1409) (w 0x373c38f8a030d5e 0x25f431683eb0e12 0x20ec2e0818f1776 0x2abc2f982e512a6))) (q (q (w 0x3bc44fb418f8e92 0x1d6c1ac89f50a7a 0x3b847ca80d70cc2 0x1cec2018a9685cb) (w 0xb8c17281bf04da 0x9b63238a1c837f 0x27cc0d48dc91212 0xbbc166872d0a5a)) (q (w 0x148c384862d135a 0xd66291897a85cb 0x373c38482e5095d 0x6fc5558991080e) (w 0x17f44f942e5831e 0x24a40cf81a51212 0x1af4597419f955a 0x250c2f8866d07fa))))))) (q (q (q (q (q (q (w 0x228c4fb819f1402 0x20043db853d1492 0x27d41668b9301ae 0x12bc29189ad094e) (w 0x67e0c782e5037e 0x24043238f5d1db5 0xfee0e481a91b92 0x26cc1fd852d135d)) (q (w 0x1c7c36589b11376 0x2aac203862d0e12 0x3bc0308d4687f7 0x1f9449788c71012) (w 0x281406b81a50356 0x1006166817f1422 0x337c6e483d11255 0x6c01f8647055a))) (q (q (w 0x1b2c35683eb10ae 0xb3431687090e3e 0x337a01fc70103ea 0x24344968a67150a) (w 0xfc50181a9034a 0x14b420081f50e02 0x1abc20d8aab080e 0xb3431687090e3e)) (q (w 0x286413e8a22807f 0x1abc20d83fb007e 0x18b40cf87090e3e 0xfe172818f037e) (w 0x28743968bf91315 0x6a46e488fd0c8e 0x101c1fe852d12fa 0x1c2438f8aab0d5a)))) (q (q (q (w 0xd6416689890c5a 0x63c0df803f12e6 0xfe4a9862d1222 0x372447588dd11d9) (w 0x236c7bd8dcf1d02 0x67e316870512a6 0x1644323887b19f1 0x23ac476878910ae)) (q (w 0x37dc6e78e810d5a 0x6fe31688f70e0a 0x23dc0df819f11cd 0x234a0cfc95311b6) (w 0x6fe0d48dc904da 0x1cb4166862d1ef6 0xff419788df033e 0x63c01f8aab080e))) (q (q (w 0x9b41ab88f484db 0x2d6a136c03f0a12 0x22dc0fa88d316ba 0x106c47488ed0f26) (w 0x1abc39681bf0392 0x373c38f88f511d6 0x9b447387091f2a 0xff446f82cd033e)) (q (w 0x236c555832f080e 0x63c01f862d12a6 0x1c0406a403f955e 0x160c09640d5859a) (w 0x1c3c2c889c0825b 0xdec2a98b16831f 0x117a0cfc6d31282 0xc9c07541bf8886))))) (q (q (q (q (w 0x164026846084db 0xab60fe847884fb 0x124c25882d10cc5 0xcb416186311b92) (w 0x339a168c4df005e 0x150c6f842e58b0e 0x3bbc38b8d010636 0xe8c1a783b487a3)) (q (w 0x21b4420434f98e6 0x89c3c8888c8747 0x191c4cd84a907f7 0xd3c3ee85a90946) (w 0x9c58583a306be 0x10bc78186010c2e 0x15fc28880091ad6 0xb4438b84df0b0a))) (q (q (w 0x3bfc1e882e51dde 0x198a013c02f000e 0xb5c1a74401893a 0x3724344861713d6) (w 0x10be26f802f080a 0x110e30b84451ad5 0x137c153867d0d15 0x11dc2b38aec88f3)) (q (w 0x124e33e847788da 0x130621f85850981 0x12a42a1c7911b55 0x15fc2d685451336) (w 0x191c32d84c10012 0x2c2c05184930d12 0xffc77783cb078e 0xc5fe83a30356)))) (q (q (q (w 0x1c77f8b630e2e 0x110c285802f15d6 0x1a22051c2d109be 0xf1c1fb82750926) (w 0xfde26f802f1dde 0xffe1598405114d 0x1a2421782450925 0x103c38b84df005e)) (q (w 0x10040138a78881f 0x9e0178aeb04ea 0x1c5c1fb83ff081d 0x1b044f543ff9dfe) (w 0xf2c2c38bfb0f16 0xa46ea440f8e2e 0x9c1a781e512c6 0xbc1d183ff04ea))) (q (q (w 0x103c0038eff0e2e 0x9e16884df0886 0x353c23c86230145 0x9c1e083c707ee) (w 0xb440038eff081e 0x1b22013c4df0886 0x14bc46940a38dda 0x1b4c1bd83fa84eb)) (q (w 0x16dc2af8008869f 0xe8e0d48c2b184e 0x9d44cd837b113d 0x171a1fbc6d30952) (w 0xbc2a283f70a5e 0x2c2c1d180eb05a2 0xfda1ffc4df0886 0x2432217c50b1616)))))) (q (q (q (q (q (w 0xd3c38d88fd1bde 0x2c2c25486d30f22 0x35fc25444798a16 0x1c6c332888914b6) (w 0x11e4323874b0d12 0x1b4c217899b09fe 0x142c53c85691616 0x2426f8443177e)) (q (w 0xb441ff8a790afe 0xbc26f83a301d6 0xfda1ffc027064e 0x15142888d6b0c02) (w 0x371c2da85b719aa 0x2c2c1ff84071a9e 0x110c1688003000e 0x11dc013832701d6))) (q (q (w 0xb4601784df0746 0x2de41738e730799 0x23b4475837b0de6 0x266c075852f11a6) (w 0x127c3008bdf0382 0xaf42018efd177e 0x16b400484370cca 0x2d9c3c582e51b96)) (q (w 0xb441e5858716b2 0x9c19383a308ee 0x1c26f802f0886 0x1bd437989f6804f) (w 0xe8e15e8efc85a3 0x9c1fbc52f0f5d 0x16d429c85b6804f 0x10be2908a0087ff)))) (q (q (q (w 0x372223cc5211211 0x12c18d44938c46 0x107c22f4539809a 0x17060858103092a) (w 0x3c009841d08bd 0xa9c2e08e691a22 0x341fc45f38e2e 0x39a468845fd8022)) (q (w 0x1bb638b810317e6 0x42c5dc8a63001d 0xd7c5d6473b8e2e 0x1514445840d01d6) (w 0x37ec3df83a50fba 0x1e444cf81ab058e 0x2f24379886b00e6 0x220441b85690b0e))) (q (q (w 0x1d544298847083e 0x180431886230c2e 0xbc2f986ed083a 0xb1e39d871709be) (w 0xb1a206c57f14f1 0xb1e01383f70bfa 0x12642db84070d11 0x82413e867d092e)) (q (w 0x11b426f89ef063e 0x1b1c0858aa50e2e 0x196c717427d9a46 0x3bbc1e38d4f0e77) (w 0x2a9413e83c18782 0x9f623684df0216 0x28a1e0c46d0781 0x93c5df87450b7a))))) (q (q (q (q (w 0x11c401782111b8e 0x316c1e08d0113de 0xb7c08184df09e2 0x17f42f0827d08de) (w 0xf0418f832d0e2e 0xb7c08184f118b6 0x137c2f0827d08de 0xf42051c5fd0e2e)) (q (w 0x18c479a83a30b82 0xf1e26f802f065a 0x185c344840f0cf9 0x91415e8efd0cb6) (w 0x137c0178eff07a2 0x1fbc73d440f88da 0x1c6c32e8893118e 0x7b41088dc70522))) (q (q (w 0xf0451289ef0f22 0x13c462d845d1616 0x23b40e4846f05be 0x284413e8a231302) (w 0xbc30086230c2e 0x3ac369871709be 0x17f41e3840f064e 0x16dc0d48c8c8783)) (q (w 0x191c24e8bf3069e 0x28946db850b08de 0xbc13e8a231616 0xb94075846d09be) (w 0xf041d181e71a5e 0x17f41e3840f064e 0x107402689ee84fb 0x368c69a8bf30d8e)))) (q (q (q (w 0x3bbc13e84451526 0x17f426f83c10746 0x42c081846e84fb 0x28e2fe80a304fa) (w 0xfda13ec52113ed 0xfc01382c70146 0x89c12f82e6804f 0x14bc47440a386f2)) (q (w 0x9c163c52b044f 0xd3e29588e8864f 0x4a1e0cb6f0d15 0xc5428c43c7966a) (w 0x142e2ca8bdc881f 0x28322fec6a11b29 0x2274457465d80be 0x1d2629189c28e8b))) (q (q (w 0x1e545ba474b91c2 0x20ee30689008fab 0x2f8a420c4db0b6d 0xcbc4704857995e) (w 0x1fee1b987fa90db 0x38aa2fec5fd05d5 0x1984484488d8b12 0x227e5d688a8913b)) (q (w 0x2212453c13b0291 0x230c6b484e31ad6 0xb9c568882112b2 0x111432e8bf306de) (w 0x72430a80d71f2a 0x184450189af11d2 0x256454682e6916f 0x22dc5e248c781ae))))))))) (q (q (q (q (q (q (q (q (w 0x36543328802916f 0x208445183a90e86 0x64456887b70d22 0xdbc36e80d1199a) (w 0xcbc60543a98e5a 0x26bc45b89c50e87 0x1e547408a0e9007 0x283245bc6610cba)) (q (w 0x283c3ca88cb9f2a 0x271445b89f31d02 0x1d0e4d788030e86 0x8145f186af0c3d) (w 0x25f44d78bc50662 0x2dac07547438e86 0x1c1c4d787431007 0x2adc00447438c2a))) (q (q (w 0x1ab4358810f025a 0x137c6ff8dbf0886 0x2245bc003000a 0x22da46ec55f0ab2) (w 0xfd245bcc0b062a 0x234c457866b1042 0x129e29184a69223 0xea2499c215118e)) (q (w 0x230445888bd1192 0x1e544888933118a 0xc3443643a986de 0x31c41d4c0eb0752) (w 0x22dc26f8443021e 0x18543088c831816 0x3182458c003000a 0x386408848b7900a)))) (q (q (q (w 0x22f600180050dca 0x854462c03f0675 0x244626f8bee9193 0x22c445e88c90e51) (w 0x3bc402f48b18c2a 0xd6446d48b19162 0x1abc4bc8445117b 0x185419883151bfe)) (q (w 0x442458cc0b1162 0x22c46ff86b10792 0x26f2088c003000a 0x4441e4cdff0876) (w 0x23dc1be87269163 0x302c2f885e1062a 0x4444588dff0d5e 0xdf67908a008223))) (q (q (w 0x44435785f11976 0x23121e4c3c91bfe 0x26b219cc339066a 0x231646f88b18a46) (w 0x2a9c2a2856914f1 0x24844f681891656 0x269c080879506de 0x57c02f833910fe)) (q (w 0x1b843948e2501d6 0x231470c86af0dca 0xf243b5811111be 0x26c43a186150db6) (w 0x148c46a415f8c22 0x2ba459583b31252 0x151407f8f150e96 0x29bc0d183a88673))))) (q (q (q (q (w 0xce420f810f106e 0x320c6e585ad02fe 0x15c26f8331065e 0x21dc29188828673) (w 0x1f2c08d88d48753 0x2dcc5bc88a30766 0x2ba432387951b2a 0x2ac0d38dc90e96)) (q (w 0x5fc234805b00e6 0x168423883ff086a 0x137c19c83a901fe 0x320c075876b01ce) (w 0x1cb402b8331065e 0x17dc02f866f088a 0x1abc36586e112f2 0xf2408887070c22))) (q (q (w 0x302c6ff83150c2a 0x3bea088c74302be 0x191c58f415f8f2a 0x228c6308d950a8a) (w 0x137c56887b71042 0xcbe3ca836f0e5a 0xb9a19cc0d701d5 0xdbc1978339094e)) (q (w 0x184430a830d01d6 0x37fc3658ef100be 0x1d0c6418e810e4e 0xc3660583310c2a) (w 0x386219cc189193d 0x1854088830d1ba2 0x1b8470c8356861b 0xffc79b85b68753)))) (q (q (q (w 0x31d40d387448793 0x2a4c5bc88e70792 0x110419786b105ce 0x3a0447b8dff09be) (w 0x1b741d4805f06de 0x236c475886d0392 0x3ac0888611061a 0xcc430a87431906)) (q (w 0x2a4c458430d9816 0xc340888dff0d62 0x3a8a088c30d11be 0x582186c4cb09aa) (w 0x2a4c49084c301ce 0x11c427785931ada 0x5862a68445136a 0x129e025810110fd))) (q (q (w 0x1b0c2788c3b10fd 0x11042cf84a70a32 0x5841868d350886 0x168c30a86110e0e) (w 0x111401f89a70222 0x5864d68e81137a 0x187c186822d1a69 0x1c9436184ef1cc2)) (q (w 0x58428a83770a26 0x185438389ad088a 0x26ea0b0c1110a3e 0x28240b0c1611de2) (w 0xdbc44f430d8c2a 0x23ac473886d0ada 0x14b447b879311b6 0x184425787290a9a)))))) (q (q (q (q (q (w 0xc340b08c8301d6 0x251c33285f10dc2 0xc3630a81110d5e 0x4443838b21081d) (w 0x1c1c605875902c2 0xc3430a86af0d62 0x170454941119bfe 0xc363728b5e82c3)) (q (w 0x46a207c5611f21 0x65c3e4893901de 0x21ac46888091cba 0x1a4038876901ae) (w 0x119c1b788f700b6 0x3aac4e98a371ad6 0x283c7378f311de2 0x44418680eb1de6))) (q (q (w 0x11061be84450c36 0x3cf2253c6af1bfd 0xdf408883030882 0x38da220ce8106fb) (w 0xe9c4d444c386de 0x17dc33285aa874f 0x203444c81ed14b6 0x13fc2b6c72d18c2)) (q (w 0xcbc357879505d6 0xdbc6ff8e8106fa 0x1b5c30e870711c2 0x44418680eb059a) (w 0x19722f8c8e9007e 0x22f8c5f106ae 0x168c7bd40018086 0x17c62f8804391ce)))) (q (q (q (w 0x39c3bc88111bf9 0xebc28985190ad2 0x10ec6c345f78cca 0xdf630e879506fa) (w 0x228c40b80011bf9 0xebc2d2804118c2 0x1061b786df0dfa 0xb341848001060d)) (q (w 0x209c40b83f1031a 0x11142fb80e48003 0x354a21dc1110e0e 0x37f45a980e703da) (w 0x7b4361843a8bef 0x187408885a5128e 0x17c41be830d01d6 0x2d940bf8c2a8877))) (q (q (w 0x154c27f8e6511a6 0xf04606856d09b2 0x23a472986af0d62 0xc0c3838a7f0876) (w 0xebc36f82cd0c3a 0xc34075836f0222 0x17c477888f506fa 0xbac27f8c608783)) (q (w 0x22b445487b7149a 0x1cb41e086650b56 0x3bc447a836f06fa 0xc3407586df059a) (w 0x302a186c4410222 0xc3410a8719152a 0x3ac3728dfe861b 0x1ca4372833a86fb))))) (q (q (q (q (w 0x185408883031bfe 0xc12186c03f061a 0xc0c209830903e6 0xf0601f88e083e7) (w 0x107a21dc4d708d1 0x35aa26bc8dd1e2a 0x3d46c6456d974a 0x112461d84648b4b)) (q (w 0x11960048f788893 0x16822f8cec71311 0x25d22d0c5ad156e 0xdd448445f18be2) (w 0x9a404846159386 0x2102048c0b5015e 0x3c2324269834e 0xd845b243c7878e))) (q (q (w 0x1876296830c86c3 0x1d1618687439776 0x11223a1c4450e85 0x1ca2224c003086a) (w 0x359c2fdc5fb045a 0x44418186110892 0x4323acc61b0e0e 0x1d1454985130b26)) (q (w 0x1d646b280050012 0xc0c4528d6d0966 0x37fc22486b10222 0x1126383861b0c22) (w 0x12ce3ca87931389 0x129c18687430891 0x167c080846e8893 0xddc0dd806f1d02)))) (q (q (q (w 0x187c54984451c12 0x8ec35786b10e8a 0x18441be82e3082a 0x8ee224847108da) (w 0x1d1430f822d1c11 0x37fc11d84490d5e 0x1056038843a8477 0xc0c19d88571775)) (q (w 0xdf4171830d0222 0x8ee30e803f0476 0x1da221dc7490619 0x186c1868111065e) (w 0x17c1be836f0db2 0x10ec2208ef10476 0x1abc2fd841a861b 0x39bc2b68d651bfe))) (q (q (w 0x1c1c18684450c22 0x8ec30d81110606 0x252c3f44111807e 0x1c41628f108477) (w 0x6b478980a5000a 0x316c6568167021a 0x14ec33a8789003e 0x15cc35686b1157a)) (q (w 0x33f426f8dcb0b5a 0x270c4a485871b0e 0xc36198803f0e0a 0x141c73484251c95) (w 0x1d5c789869f02ce 0xa746e486470802 0x14ec1d283ed0ace 0x1e243c2817f0a8a))))))) (q (q (q (q (q (q (w 0xcc40888dcb0b5a 0x3ac1b787470dbe 0x137c3828dcf14d6 0x363a1becd870d5a) (w 0x163c4fb89290e02 0x3c26b441b8b0e 0x2a0c537853b0ab2 0x137c55e85ad06fa)) (q (w 0x106c3a387051b9e 0x292441f88211146 0x20044048ad10f6e 0x1d1c186836f0ed2) (w 0x148c166803f0222 0x1c1453580eb01ae 0x1f02186cdbd00be 0x3c4c0028071058a))) (q (q (w 0x59c0868a69035a 0x316c53c878909ae 0x161c1bb8dcb088e 0x3b8a1bec6b10d5a) (w 0x2a0c29d84350006 0x137c2b985ad1c96 0x2af41be88b08837 0x25146e78dbd1b0e)) (q (w 0x1c145358111061a 0x1432186c331007e 0x2b94421872f082e 0x33c06d880f102a) (w 0x3ec5808f3b0902 0x163c2c088d51cca 0x239c20d84e90ad2 0x2af41b785b906fa)))) (q (q (q (w 0x1b7c47a86ad11d6 0xea43808d871b9e 0x237c46c8a9511de 0x1c64198830d11da) (w 0x29ac07582150222 0x18bc53f803f0e0a 0xc3619b80ea81f7 0xcde496858913e9)) (q (w 0x28021bec76911ed 0x363c29189390b12 0x1c041be8a85059a 0xdf608880fb144a) (w 0x369460486570869 0x16a400180690ec2 0x379c25a83bf08a2 0x386c38f86b50d6e))) (q (q (w 0x2aac31781110dc2 0x106e39687d4882f 0xdf64de837d11ed 0xa741af874b0836) (w 0x174c76c823906ba 0x3ac20b805f0c8e 0x1aec35a8e191546 0x18bc604800d0e3e)) (q (w 0xf8c03489dd00b2 0x16601f80fb1cbe 0x164346822f0bad 0x10d400785830a7e) (w 0x1c7c35b84df1556 0x18bc0348c090006 0x1a341468b0480b3 0x1642168499160e))))) (q (q (q (q (w 0x4440348c0913ba 0x3ec20b84df0c5e 0xdbc72f837c80b3 0x105c02f8aa301d6) (w 0x29743b9422f81f6 0x15a4117872d0f2a 0x105c02f8aa301d6 0x1d2c317871f0dde)) (q (w 0x3bb46e486650c8e 0x16425e89dd0466 0x3864555803f0222 0x8cc62040598c5e) (w 0x12d425d8d6d13ba 0x38ea117c4df08da 0xffc22f8d6b0a76 0x1640bf83bf0b6e))) (q (q (w 0x8bc26f81111c32 0xefa02cc62f1556 0x14ec541847f1a22 0x8bc26f85b707fe) (w 0x9143318dc8877f 0x35b45b68b05051a 0xebc7b843e389be 0xdf4396879516e6)) (q (w 0x17c36c8e5f06de 0x2a8c07580fb082e 0x16437183bf02fe 0xdf6088862f1556) (w 0x370406b877d1559 0xdf44d389d311c2 0x16c2c481ad027a 0x126476c8e4b082a)))) (q (q (q (w 0x93c6e481eb0c8e 0xa341498245049a 0x2a8c0758e5f160a 0x12c455583bf02fe) (w 0x105c02c86e307c6 0x18bc08880fb007e 0x8cc60441eb89be 0x93e26f868b160e)) (q (w 0x19f414681eb1e71 0x8bc02c86e3049e 0x137c555862f0222 0x2caa02cc0fb082e) (w 0xea402f86d706de 0x16b407583af0a8a 0x137c551817f1e92 0x1644708dcb14fe))) (q (q (w 0x3ec47b863312a6 0x29e429d83e283d7 0x29fc7ca8cfd045f 0x3aa127c6330222) (w 0x93c393437d9546 0x93e07d81eb00b2 0x18cc088822f14fd 0x145a1d4c6e3045f)) (q (w 0x22c21dfc4f10202 0x2b2c70c832f0ed2 0x3ec02f836f0752 0x7ac127863300b2) (w 0xa744c743a98dbe 0x158425b89090d16 0x379c0bf85ad00f2 0x29fc6e584df15f6)))))) (q (q (q (q (q (w 0x1c243ad86b70786 0x1b8456586330e3e 0x1c7c384875b075e 0xea437086611596) (w 0x35c127863300b2 0x299a127c6df03d6 0x1b7c2a9837b162e 0x8bc67e87488753)) (q (w 0x16407d824f1016 0xdf40f589530c66 0xebc3ca8c8e80b3 0x7ae0c88eca81f7) (w 0x8be16683af16c9 0x135421682311a5d 0x93e2af82688463 0x10f20f1c26b03c5))) (q (q (w 0xe340754269956a 0x1c244fd871e86fb 0xcd619a80ea871b 0x1e14344872b1685) (w 0x10565ec80ea8787 0x236a20bc59d1511 0xfc21dc9870a5e 0x11062978986887b)) (q (w 0x2cca224c44302c1 0x2a6c07544a78c2e 0x12d63328b228963 0x16b225dc6171129) (w 0x111c72b8e151a16 0x24c41ac450d9772 0x2aac31686e50676 0x14ee46d803f1bee)))) (q (q (q (w 0x262c3ce853f92fa 0x262401f89750f2a 0x14ec4c545739f2a 0x19844c489750f2a) (w 0x14ee2b9897b007e 0x161c13c8afd1d69 0x1e5c4c4898b1982 0x15ce29d89870f36)) (q (w 0x15cc2c1c43d12e9 0x16763cd85828ae7 0x2624330857312f5 0x14ee29d89870b3a) (w 0x14ec4be879f0b05 0x19d472387868ae7 0x19847ca897a8b07 0x26222cec573130e))) (q (q (w 0xfc4ba859d0f3a 0x14ec4be8573130e 0x15ce29688da8a77 0x1eca2cec59b1a85) (w 0x2e64075459f8db2 0xb6e16d80ea8ba7 0x5ee0bd828b0159 0x30606080bf18b5)) (q (w 0x3aa1cbc39701d5 0x74c07541df83be 0xbe617c80ea83a7 0x3aa17ec2fd01d5) (w 0xc8c07543018602 0xbee17d80ea8647 0x3aa195c32b01d5 0xbfc075438b8716))))) (q (q (q (q (w 0xbde17b80ea85ff 0x3aa2fdca6101d5 0x37c0754611947e 0x37606e80ea81bf) (w 0x3aa179c2f301d5 0x1ba4075461b8dca 0x187e37580ea8c3b 0x3aa199c33301d5)) (q (w 0xca407541d983b2 0xb5e16b80ea8653 0x3aa16cc2d901d5 0xe1c0754385870a) (w 0x76e0ed80ea870f 0x3aa0f0c1e101d5 0xb8c1a141e583ca 0xcfe171833e8687))) (q (q (w 0xcf219dc2e30675 0xb8c0f3433d85c6 0xe6e1cd80ea83cf 0x3aa1ccc39901d5) (w 0x2b6c075463394da 0x1ba65c180ea8dcb 0x3aa375cb9701d5 0x2d2407546ef9716)) (q (w 0x1c9e5ff80ea8e0f 0x3aa397cc6301d5 0x225c0754743986a 0x1d265c880ea8e8b) (w 0x3aa3a5cb4501d5 0x31740754759980a 0x1dce62980ea8eb7 0x3aa3bcc2e318e5)))) (q (q (q (w 0x3254075477d992e 0x1e7e65b80ea8f27 0x3aa3d9cd0101d5 0x2e1407547c1964e) (w 0x1fa668e80ea8fab 0x3aa405c93b01d5 0x355c075480d9892 0x206640c80ea9023)) (q (w 0x3aa41bcd4b01d5 0x2c0c0754841929e 0x215e62780ea9087 0x3aa436cdd501d5) (w 0x211407548959c5a 0x13b627680ea908b 0x3aa071c2e301c5 0x273407548979802))) (q (q (w 0x22961718ba6913f 0x3aa458c8f101d5 0x2d5407548c998aa 0x23c662c80ea91a3) (w 0x3aa499cebd01d5 0xb8c5bc493b975e 0x250e77480ea927f 0x3aa4a2cca301d5)) (q (w 0x2edc07549479926 0x253e73b80ea9297 0x3aa4a9cedd01d5 0x2b1407547dd8fba) (w 0x25e656080ea92e7 0x3aa4c8ca9d01d5 0x3c8c07549a99cda 0x15962b280ea936b)))))))) (q (q (q (q (q (q (q (w 0x3aa171c2e3073d 0x94c075439f9b16 0x20be41780ea84a7 0x3aa1bfc37f01d5) (w 0x1ec407549c198ce 0x8d611a80ea8f63 0x3aa4e6cceb01d5 0xbc407540c5818a)) (q (w 0xd361a680ea85e3 0x3aa205c40b01d5 0x114c07549dd9b9a 0x25ae4b580ea88a7) (w 0x3aa099c13301d5 0x5bc14a40eb934a 0x26961668dde852b 0x29044f6c4ab0af9))) (q (q (w 0x128a4fdc72d0eea 0xb9a504c087085a 0x3fc43b41c38386 0xfc4fe4a3f820a) (w 0x30840724a479a2e 0x19e456c86bd0d86 0x3962258597072a 0x165e00780091209)) (q (w 0x1b22482c6611251 0xfca52ec74105b2 0x25cc1cf4a61875a 0xb641c282fe873f) (w 0xa2414880b494cf 0x245205ac6ef034e 0x3cb42db4a698352 0x29ae6138f091856)))) (q (q (q (w 0x1fea514c6971451 0x7d45b047fb86ca 0x2b4452685fc94db 0x170c6c845fd8db2) (w 0x1b541d782cd16e6 0xce22e1c36f0e5a 0x28cc49a88f30f2a 0x2fc0864a89946a)) (q (w 0x39a44148518951b 0x20a614d899d021a 0x167e38d859f1115 0x3b4a4cec72d157d) (w 0x39a40044a958586 0x10c40158d2f1e5e 0x15746884a9b92c6 0x6846124a9d8aae))) (q (q (w 0x137c5b14aa389be 0x2abe2a58b0e954b 0x329255fc1a11c2d 0x2b0657783070d4a) (w 0x2b164498889102e 0x2fb453184f104b9 0x186c4c9425d9e3a 0x10dc70585de9593)) (q (w 0x2b662c38c4518b6 0x1c3c39f85910f09 0x2ba606a87b095b7 0x1aec36382db1051) (w 0x2bae0618a4e9053 0x237a1b5c66106d5 0x2c0e0178af18a5e 0x35ca584c52f139d))))) (q (q (q (q (w 0x312a2f2c4370bca 0x2b12587c6d706f6 0x3a72562c1f50e02 0x2b1457783a51da2) (w 0x229c0a94b1f9112 0xc2c0ad8b4e914f 0x3d042db415b859a 0x188c2ea430b984e)) (q (w 0x239a2eac42d0ca6 0x188c6d04b218a5a 0x2c9e01f89c29647 0x2ca60fa83af1155) (w 0xdbc02088b705d5 0x10d2020c54d059a 0xdbc58a40b98172 0x22de52389c285d7))) (q (q (w 0x1a2a1bfc1a506fd 0x6fa58ac5b50156 0x3dfa0dfc00f0996 0x26b20dfc1bf09aa) (w 0x3212078c0f10b4a 0x9dc05844cb80ae 0x2cbe7b5874a84ef 0x200a599c7051341)) (q (w 0x1c2c6e748038e16 0x261c67e8358966b 0x29e21acc8db0a5e 0x37c0a94b398b0e) (w 0x128c6884b4380fe 0x148c46d445988b2 0x7960f282fe968b 0x11022c1c5830e95)))) (q (q (q (w 0x38ca220c8db1f2a 0xdbc1f183390abe 0x444564862d01ae 0x1b6c29d852f130e) (w 0x25d446d835912fe 0x15cc4be84df087a 0x10f64c584411312 0x25f421e8aa31239)) (q (w 0x19cc521443d8ae6 0x156475a84419a22 0x10f42c385ad0abe 0x24f42b9897d09be) (w 0x322478c8766887b 0x1d9a339c5611062 0x10f445e491d8736 0x2c3a069c0d3087b))) (q (q (w 0x1a9c34f8d27100a 0x141e450883f0a0e 0x236a29fc5730a7d 0x73c2e2804514ca) (w 0xcbc396815f05ce 0x16c29f898b0df2 0x218c45484251812 0x19ac28388210f8a)) (q (w 0x26242f88ac90aa6 0x18b47ca897d01a6 0x26044ba85b90ae6 0x14ec4c18111007e) (w 0xd644bf86db12ee 0x2d144bd843d11fa 0x15741e340458876 0x26842de8a5d16fe)))))) (q (q (q (q (q (w 0x1874499866d13ca 0x342441887c10faa 0x2b4a069c5870e1e 0x305c349415f8aba) (w 0x28d20e7ccc1184e 0x1d521accf950a5e 0x4c23f800f0012 0x1c3c2c3827915f6)) (q (w 0xd6666084df06b2 0x291a1e3c03f05d9 0xd661ac83c70a52 0x137c13c8afb1cc9) (w 0x23dc1ab85871982 0x309c6bb435986b2 0x21941e6443b9982 0xb0c2f38e22887b))) (q (q (w 0x137c6608631152a 0x2a74569453b999e 0x144a29fccc11a22 0x1d9c35a86bf0b52) (w 0x7a417f45738ec6 0x1440868005017e 0x20a433f8a630982 0x196432b8e231cca)) (q (w 0xe3c30e853f0ae6 0x1fcc29d8045182a 0x137c66788f311d6 0x236418185e11f2a) (w 0x334c1dd81a51982 0xd642d183570876 0x372420287368a77 0x399430b8da30cae)))) (q (q (q (w 0x69429d88ed04ba 0xc0c1ab8cc10876 0x25e660809684bb 0x2c230863100e5) (w 0x388c18b8015086a 0x101604b84c9087e 0x24d2002c00501c1 0x1f0c5248aad0a5e)) (q (w 0x35c233805b0236 0x119a070c9b50c56 0x38403984610ba2 0x2c2788cf30536) (w 0x5fc0028015080a 0x309c18b8b6301ce 0x25c21f84c914c6 0xd643b583030cae))) (q (q (w 0x2a1465e40e184ba 0x1bf453a87690776 0x441c14317859a 0x142b980150eba) (w 0x309c5768b6306ee 0x10fc2648a630b0a 0x3841ac876b0606 0x2a5c2978316800b)) (q (w 0xc641af838f0806 0x25c2ae8c170ece 0xfac2d180e1000a 0x1612e83590ed6) (w 0x1412e85291a2d 0x17b2002c005078e 0x44475640159922 0x15fc4a64097929a))))) (q (q (q (q (w 0x163c4ca89a081c3 0x254450082ef1a12 0x25e420a89e884bb 0x22c477b86ab0dde) (w 0xca475082d712ce 0x4cc15686ee862f 0xc5c60980df0c22 0x2f1a099c32912ce)) (q (w 0x16f40e988831192 0x1d2c4a986e9082a 0x25b46a888d90c3a 0xab638b877305ae) (w 0xc7218bc45717e5 0xd6616b871112e6 0xfc1bbc02711e5 0x23a401f8e888707))) (q (q (w 0x137c22443838706 0x18043048a8b0d86 0x239c2f0830311b2 0x100e30b87e0878f) (w 0x267c56e85690cca 0x148447383c7878e 0xe94202c52b11d2 0x6840b185148877)) (q (w 0x235429988e90212 0x234c4ce8c070ad6 0xdd41b28a5b0ff2 0x222433486490c96) (w 0x150c14388e70ad2 0x14844cf87bf15ba 0x238c21d88ed0fe6 0x1b341d288ef11b2)))) (q (q (q (w 0x1bc41c188e10f36 0x16cc457443b8b7e 0x3ccc559817f0316 0x19a441382610afa) (w 0x15a4449888b0cce 0x16e44cf87bf15ba 0x23bc47188ed0fe6 0x23843cd86cd074a)) (q (w 0x15442a285bf0de2 0x153447485210a8e 0x23a429088e7078e 0xe0c1d2843b0a9a) (w 0xf1e15b88e684c3 0x10ee295852111d2 0x30244418225109d 0x10b46978231037e))) (q (q (w 0x9ec2e085f31cd2 0x1c6c30085c709be 0x1c5c37886cd11b2 0x22ba0dfc52111ce) (w 0x1b402288d5019a 0x2a6c4b1827b0212 0x137c3f18d791106 0x15a446c8623054e)) (q (w 0x22244138a5b1502 0x148447381bf1126 0x23ac21d872d0f36 0xe94130834f037f) (w 0x112112c38311c2 0x33d43d7423192a6 0x111451e42618b76 0x81476b8e590976))))))) (w 0x98646c82610c6a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4828285579661823975140173680510308718370553877),(2,139103321989175),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,7261652348468857451956025294110743),(13,2576153252886442737705284366835737),(15,1148541614467727495),(17,314474552821352054828417941533),(18,77078245444448234050519202),(19,123708011634809),(23,139103321989303),(24,515042602433362833698198765704),(25,9150611998933997396054),(31,2040001),(32,2576175539736011313429877187059736),(33,14362091544),(34,1376296),(35,7261909810680282510471119617310798),(44,16711950505),(47,138555177050236),(49,316932297389292598356305248281),(60,1139530566855147724),(69,68009641239055924328562821),(70,68009641365164960433545370),(71,130302598054029),(72,515044717463179285298995593348),(73,389300641935207681905832873525591345864708),(74,38365811920806453636391324482660539411576364630033),(75,981897982155620454),(81,940927521831035346569444827156),(90,4564057201005875482563798098837556),(92,628943666141040031076030201988),(93,1071983719337091241),(96,1148541614467227795),(98,127008962437172),(99,123159664312345),(102,96718788228421267012968465),(105,631425893006363291231953633332),(106,31133566345106709893292054),(110,86321663205428),(111,86321663090740),(112,74961702855361106359713912),(113,10470203445),(114,9408884439713444389047),(117,127008962355252),(118,14647012049144898576388),(120,963870386418819095),(121,14647012062339038109700),(125,314474553264073912597447180310),(126,8783169758512061568340150718996521),(131,8523395679379462021252),(136,2040039),(147,4686035980413466705949),(150,9224385467181551575197),(153,614075690214249837972197146676),(154,1108010317802823878),(156,981889732597473426),(157,995397782834733202),(161,549708248595942827329437540497),(165,8301958157414907936913),(173,93696104699462275607814171),(174,314474553190286939051522261021),(175,139103322087612),(176,574474001627545014366379458692),(177,557140121105158535093331165341),(180,557121078272726585324201902213),(184,122607224676495),(189,36889910659587441266796815693953204360),(193,6383334645262242160775),(195,84625951183758698876117000),(199,140202431144086),(207,38690238463192239662604317),(216,314474552710676099483480530992),(217,94001324810660692282327078),(218,1144041864137384101),(219,1139538264174731440),(222,1107986675685154966),(223,4563995285264011298342183159447576),(225,11363464594522804396052),(226,89464348029149190027550728),(231,9372085523859664797822),(232,38091813840789822560441468532367408626981117509638),(233,95119098552372),(236,92919806599220),(237,125905424130100),(239,95118829854772),(240,125905692565556),(241,8560320682279919001733),(242,73752924452052735045443636),(243,774711505958502453),(244,1026915284316102788),(245,702640711069343769),(249,6287839163020111044943508718927876),(251,89464348038143194538647559),(261,76473634987712128990503090),(262,8523251546600273862791),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(274,7047480464716235481112),(275,15033376864),(276,126455716831369),(277,1121530463204860088),(279,2596462901098639416655118619377684),(280,1031427681042202664),(282,55314850262481736611979316),(285,89766727071536027625922580),(288,2596462902913688375564443291197465),(289,1008926177124515936),(293,11363649245956354228265),(295,123708816728209),(296,21270224056100978138143382098443239432),(297,139102986395700),(298,11437512784544772055078),(299,102266259734690),(300,9408852908468738433169),(302,626472924513697965309917380694),(304,77077544233964807826251800),(308,62871005538427247334113413),(310,106115288719412),(311,62870636653088118829883534),(314,10469974044),(315,586846449257846766231025156228),(316,140204712845519),(318,126458199482470),(319,123709823656081),(320,21104030033899525819814915468903825468),(322,1044961021591396497),(323,38388007003775639375847484),(325,105016045478050),(330,927846536733384838),(332,131402243891334),(333,1108009217821393103),(336,14610298719827592028177),(339,8560302678328783331490),(342,626462646430432776192820412440),(347,127008962781399),(355,1835129),(360,126458199482487),(363,12282388532),(364,12550823988),(365,12013690932),(366,8449433042908752453794),(368,7748474768760792842387),(369,7084410015748688412725),(370,9408852905717812002978),(371,1387141674136010772),(372,11363649248705133297709),(373,2596457949942945193948532865024032),(374,139104865665144),(375,136905774579798),(376,8449478085502699847732),(377,103916265185332),(378,5829873724570430832665),(379,846777896022474804),(380,9002857885867223318580),(381,9002857885867223187508),(382,9002839868169239298100),(383,9002857882567748780084),(384,828757449729155124),(386,1396149973036613654),(389,76473708689113982856069240),(390,136901614182452),(391,888879335660382870523494055958),(395,71335072934423416487960713),(396,139104798736604),(397,855785096552431766),(401,9076653869361651695668),(403,12953510009),(404,101717107875892),(405,136901614297140),(407,765117070277509517429027905589),(409,106115288604724),(410,136902151184436),(411,8412728730129971986462),(412,21270224085808818997920896526623907860),(413,864792845495894069),(414,1116998273120780341),(415,1116994424628641845),(417,1116998273120665653),(418,31133566376633007601950745),(419,85837127659288651670724628),(420,1099008066954502340),(421,130870721258093759498174490),(422,1044961022799355956),(423,15033376792),(424,1148541614803247264),(425,8560329705974398378119),(427,16980295704),(428,5172470066180224972600519649558580),(429,1148553159809392795),(432,2596435651003860253233407263506452),(436,114852675792886372512522269),(437,1015895),(443,1117016415599517720),(446,106115556941876),(447,8301904129063323426868),(448,1148548761964437702),(449,12953509912),(450,103916399468596),(451,139100906020916),(453,106115557072948),(454,1121523865464004758),(455,139101174472756),(456,9408965512753745215647),(457,14020592919508079575100),(458,9408884439714182652111),(459,103915459944500),(460,139100905906228),(461,139100905775156),(462,1139514621251829917),(463,631419242253896213419093295156),(464,9408974489714014150812),(465,127557107720365),(467,316950433342644675346402902038),(468,38690238463154855931519001),(469,14905446628856175190060),(474,609136019573626447386241253544),(476,2596462902913688551228471345864751),(479,1108007568553533587),(480,16710631448),(481,517271571852254197717846604298703837495388),(482,1148524020670759074),(483,1040457423104163864),(484,8301971695152227655704),(486,108203214782563847118823494),(488,5111699592674573682831197423763606),(491,1148522919883980959),(495,549700692145365843807275499662),(497,76776087749503674897670348),(499,125359158239381),(506,96718788498638893922623505),(507,1753209),(508,80273342496889),(509,314474553374993101358751350844),(511,123709756670112),(512,1135037413527888044),(513,130857387671767),(514,571983611192129067491017605144),(517,9187347847899782553652),(518,123709823869143),(519,1139534414742790289),(521,1491011),(522,9002857885867223064628),(523,77076658808251026444042385),(524,9298280544162104180776),(525,38388006945207401125904416),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(533,1787984032748314628),(535,139652339056761),(537,1878069770399211546),(538,125358017388676),(540,1139538264174674096),(542,127243796441494256620445766),(544,9408821380522031284386),(545,127008023117957),(550,999917328669073543),(551,2596462902611457096324811636269097),(552,1035945575865442438),(553,71939794170730649237241908),(556,4787225613019065034863730715017356),(558,9076847541189870796937),(562,8043730788922128744582),(565,15053020595190753755202),(567,923326993851793540),(569,32947139744644019507281964),(570,932334193106534532),(571,1135030815585591452),(572,117658214146076),(573,986377388634980484),(574,9335115471769801638038),(575,119860593524899),(577,316950433490394291414177030221),(578,115463853331053361089617967),(580,114852675792889672658165829),(581,1139538263033618577),(584,1335417),(585,129757741850800),(586,7932987261437885997188),(592,138554371768461),(595,130857387614374),(596,17046683769),(598,62871706577752443885592718),(599,16913186940),(600,833201118925619224),(601,1008911878305341565),(602,1044949474571313261),(605,140203236532400),(606,1035950524204638342),(607,314474552489432272435614580767),(608,8781663607213365256334),(609,11363757335096324431892),(610,9150598493085333971064),(613,9076694405056833142919),(617,15532775520806256164884),(619,68010231742054406217244806),(622,7563957791726800871560),(627,886439425257561279649062641747),(630,139102919041076),(633,1148524020670759033),(634,21270224085808818997929907575645929492),(641,8412471989218493407262),(643,21270183520989007342373227607695269908),(645,77077101530108795473338518),(646,74357350635029282178637959),(650,122060220711062),(653,140202162249863),(664,8265123243004034752537),(666,7708107969703015867665382482886701),(667,126035018123768025208995866),(668,855785096552194183),(670,3800484172986658922516),(672,2596462901098639416655118619508756),(685,76473561164710336339083428),(689,139101979771037),(690,1148557008569647156),(694,1044958823239434373),(695,107598714970261185723138084),(699,7933050311282644934790),(700,1035894441795461144),(705,5172640922157994947488110506950708),(715,981897982155931678),(718,9408947481309248503967),(719,21270183533376267524117614500562509844),(720,5152289178844166531911731698573469),(722,963857185367072791),(723,140202833338513),(725,115457138711704186097508407),(727,1013430326641549469),(734,15436906723),(736,70125630574449525920030852),(737,2596462903820198434967013441314848),(739,1035920281392979992),(741,75566940623003356736667826),(742,107598678058758090038738980),(745,1121500773102043188),(746,134155788370125),(748,1062977070777794724),(750,74356870862036485904154783),(751,140203706269907),(754,767589927672524290240012599351),(759,17047683198),(761,574472188238806583024339402884),(763,51512290927688938728386912515430735925),(764,13208364209366676987945),(765,56825417196149820548546612),(766,1032480683002407260324758986772),(773,140202833338525),(774,68009198625294443101831325),(776,6936804526965497307188),(777,869264005636980760),(778,7896071240446439505981),(781,16712114228),(782,16980549684),(783,16443547700),(788,1121531562514907305),(793,134698496884788),(794,1026913082138239000),(797,7181353014),(799,1099008066954502308),(800,2150098845719447346883892655210500),(801,15034138648),(802,2150190453584401461496005454520324),(806,8523220018653901873302),(807,1639378441399271468),(814,138555176222816),(815,140203236565127),(816,2072663),(817,1135037413527748780),(821,1878071421746716701),(825,77078356115907128467931293),(830,1144045712428351662),(834,122060220711091),(839,21104030009141631691574042389962506284),(840,316950433490380760820528521248),(842,4523294292652238978202860016558118),(844,2596462903820825655790716823265305),(849,127008962699471),(852,140204712960188),(882,9334881264244320534580),(884,9002857885867558862900),(885,1121499673590530100),(886,8302003219251651166355),(887,851275997957562420),(893,77077323003648562936660102),(899,1121496923536261172),(906,67102393593621030745907342),(910,7674624745370176069774),(913,2596435651003860257738106603831316),(915,869295894763405364),(916,16712007864),(919,1148524020133707828),(922,115457138711701986000461855),(925,628943060866374409724466938029),(929,846777894210412596),(930,1139511872674177076),(932,9002839868169843277876),(933,1139514621251829812),(940,5030641753271088278661519348006964),(941,77075810226505035684167732),(946,127557308047369),(947,139104060407996),(953,9076626847213594787892),(956,1135011021691519029),(957,4685968444011913281567),(958,74961333785319406343454750),(965,140203706269886),(966,115457138711705833821421599),(969,968361341596360756),(972,7647018130938571280943393435738153),(975,9076667383459068690484),(976,1751936540138848260),(977,11437553313091718209561),(978,1744450650623841049373604325670916),(979,1787965337157812228),(980,549710363957796167558068674705),(981,13134550210374361489413),(982,1823994134176776196),(983,14362288152),(984,136903627644980),(985,7932969250889076490292),(986,3514653),(987,3547445),(988,9187541525778134745284),(989,16644751384),(990,3350797),(992,9408979010355668992052),(995,3449113),(996,3514649),(997,3547417),(998,8377402724799867251619418779992086),(999,3318043),(1000,1148541615004549144),(1001,3416349),(1002,9408979006505968984116),(1003,262470492037476332793191841836),(1004,3547421),(1005,3383583),(1006,869295344269393972),(1007,136353804714048),(1009,122060220588179),(1010,11363649242107862130708),(1012,7121289989798959112244),(1013,3449129),(1014,3481897),(1015,3547433),(1016,1769972931565568044),(1017,1035953266741813272),(1018,1783483730447679532),(1019,14942340130748496445506),(1020,1819512527466643500),(1021,15089999660526313381934),(1022,127008492937426),(1025,136904768413748),(1029,1121500773101920308),(1030,5152348602382944499068770406547508),(1032,40546078726348824873525280700976234548),(1035,3547447),(1036,9408708773485896532020),(1037,1108003719927292039),(1038,97021019962581091720347710),(1043,3547457),(1044,68010010372108977739907124),(1045,549700692145365843257385468049),(1047,1139531663682060340),(1048,1148557009174143191),(1049,14610384314611744227394),(1050,130568490055422470280331314),(1051,9408807852679107960884),(1053,4564020061294093112019217715478556),(1054,4686035998006323879967),(1056,8449437548707335872564),(1057,1139548159778988084),(1058,1139536614906896436),(1059,1026900988382969956),(1060,96718788372538105631416337),(1061,864771401797632064),(1062,9408839394919600980130),(1063,968375087236694163),(1064,3514721),(1065,1134987379439861884),(1066,1071986468787331217),(1067,8449437545957482864692),(1068,3416421),(1069,1044962121573073032),(1070,3481957),(1072,31133566412661804285370376),(1075,3481959),(1077,1143994578694602878),(1078,8449437548706731819060),(1080,269902968788186869195566759980),(1082,1139538264443338957),(1083,963850593599782998),(1084,4095636594410358423596),(1085,129757943013552),(1086,124826092412252981700476978),(1087,819735405523927094),(1088,1035908187637710950),(1089,80273342496792),(1090,1008886589873487968),(1091,126035239624321692378554397),(1094,1139534415212568733),(1095,657604719426961424),(1096,316949224343240770597763465257),(1098,77075551877505264414498868),(1099,9002857885316863524916),(1101,7674624745369370738828),(1102,139102583488540),(1103,1112492474402897972),(1106,864795044049289269),(1107,465521675725584822268471689356),(1109,2596462902913688551228468728619046),(1112,9076653868810956357684),(1114,2596448046424512667958534423838752),(1115,14362001472),(1119,126034354072493372836585513),(1122,14362787894),(1123,316932297315474090266066100241),(1124,626473526762809309505466318900),(1125,1121519466946986080),(1127,1148553159608090783),(1128,628947897897719350260078379060),(1131,1013406683718885509),(1134,1013431426018943109),(1138,314473344264642967556124311583),(1144,8523251547150365147188),(1151,1044949475578585250),(1154,139102583504926),(1155,6383325638612743233671),(1160,1044958821964054664),(1161,1148555359033942175),(1166,1139540462862049332),(1167,9408979014206778687574),(1170,140203303493808),(1171,711649014467035166),(1176,9408961001457536655543),(1177,77078356052838589326934068),(1181,9408839382815643959320),(1183,10469416981),(1184,11363757365882650009629),(1185,671110015247155224),(1186,1040432130579152948),(1187,77075441242078467832651828),(1189,4949383369999090259622760438464564),(1190,1117012568181407864),(1191,56826302639865358808408116),(1195,9187491976835109216406),(1196,96718788228420167501291537),(1197,16643981399),(1198,1044961021591093381),(1199,139103590383803),(1200,96718788228421267012952081),(1201,125909181988997),(1202,2596309380212900444244322900164625),(1204,14020097521899533074524),(1205,7932928714642998607924),(1206,7932928714643804070023),(1207,15503482966),(1208,869298643609600052),(1209,631407152995700067127346233396),(1212,9002857885865813893172),(1218,314473344264642967556124303389),(1222,1148544913673560226),(1223,2352920464969080453205648971374612),(1224,9408979024649319809076),(1225,16712106199),(1226,9335065932723589333078),(1227,38388007003775639509983263),(1228,9408852910117939150934),(1229,16912449657),(1230,4259616578595242566997593294432965046781181983),(1231,4686036011203080994878),(1232,77078356160953570572337314),(1233,38690090871218107872747588),(1234,11363716799950899027997),(1236,1044961022799028276),(1237,1148541615004549255),(1243,9408965504506736918687),(1248,16711606324),(1254,1148524020133584948),(1259,2596448046424512667958534558154784),(1261,314473344264642967556929617951),(1262,609124836751513567388557918260),(1263,125907236135081),(1264,139104932593728),(1265,136904567349432),(1268,1116972980930379896),(1269,609138741132487128346504085672),(1270,2251609938311388875172779078991902),(1271,7932955736241568268438),(1272,2596448045819606860650316225044509),(1277,34894779011852227108851717953745211829852907749406),(1284,71335072956955161271705745),(1289,9113547359708362563741),(1290,1108003719927357575),(1294,4612235516959112183837),(1295,7563885733583007129735),(1300,13208422760010325221414),(1302,1787965339506745350),(1304,1148557008301383839),(1308,93998705134287252797775901),(1309,123159664599136),(1310,15034138745),(1311,7896030709700805820502),(1312,115457138711705835902058558),(1314,6383316631413488566420),(1316,3383607),(1317,14093884498192760234015),(1318,3416445),(1319,7564052382712138514580),(1320,68009604521225754697244822),(1321,11437512784544503603222),(1322,77078356160945324436144182),(1323,1148557009912430812),(1324,1148539965200285846),(1325,3383679),(1327,316951038064047609715098034205),(1328,96718788228417419192041503),(1329,123709488226454),(1331,9002853371271070253108),(1332,9150598476589773553692),(1333,9150598488684334653560),(1334,2576175535806817837663254319800352),(1335,1013431426018992285),(1336,2596462902914094442655635169148990),(1337,8302034746649542385821),(1339,8301967182756440096913),(1340,15101313244),(1341,139104060407987),(1342,127557107761288),(1343,16711614633),(1345,1044960472708284614),(1346,2548021),(1347,9408668240540568117398),(1348,345768760503969510758868172816940760735764),(1350,819742003734683782),(1351,9408956492909435781240),(1352,160950945671151468505186172948),(1353,127008023134358),(1356,569519520464782982939780833430),(1357,70126147159862378591600773),(1358,9335065932723656384674),(1359,122060220391559),(1360,5172583969358076896419974768468118),(1361,123709487833245),(1362,123709488111775),(1363,21270224085808818997929907575645798420),(1364,2629943),(1365,2039992),(1366,11437553313092724842521),(1367,11602063193991935350354824634216382410221104119837),(1368,15101296800),(1369,11806488233050628382752),(1370,102266460979345),(1371,1013424279126270109),(1372,316951035850154569903232040992),(1373,17114800357),(1374,9408974512256620175567),(1375,1013431975707664541),(1376,68627683121558699099494753616242483238),(1377,968383332164452484),(1378,113945095885355379990126633),(1379,139103724937380),(1380,16711868468),(1381,136905573720233),(1382,11806776492018310324256),(1383,105015844151461),(1384,3416373),(1386,1103503968926580886),(1387,114852675792886372512571451),(1388,7261734055537343684592722969944162),(1389,140203706245335),(1390,4686036011203483729982),(1391,1148522920622260386),(1392,14130782456952109006880),(1393,138544975421464),(1394,126035018231857714196570165),(1395,3449209),(1396,5050852363860629929659915726692374),(1397,61964717119177838510112915),(1398,123709823836367),(1399,3383655),(1400,12214804534),(1401,115457138711701986202050622),(1402,1139541563179573456),(1403,8191322743814277611670),(1404,1139534415481462938),(1406,139103322226893),(1407,140204444647608),(1408,287228385649131817761157406740),(1409,1139534413735862326),(1410,1144045712428294318),(1411,9298230997419579539653),(1412,136352327270425),(1413,139653412757623),(1414,1148553161353183422),(1416,1148553161353314526),(1417,869295894495019144),(1418,71939646569752613035843721),(1419,93394242494730004807254076),(1420,2596457951153752716569418014162964),(1421,124826313813702166018711590),(1422,1400652473152479257),(1423,933483866832999959601661534249),(1424,14362091606),(1425,1031444174589722757),(1426,1121498015665127448),(1427,136903559659584),(1428,2596462902913688551228468929945641),(1429,314474553190408538990710325280),(1430,440756830163169145189180882972),(1431,626468995061985794956127911988),(1432,1148541614802854033),(1433,77078356174464369454448802),(1434,16711983287),(1435,127557107744904),(1436,140202833838295),(1437,86867928686625),(1438,14362632313),(1439,316951037953259041289128001574),(1440,34563497908972608764486671601632772128),(1441,66497856775238581174181940),(1445,1139534415682314385),(1446,96718788507646094117044256),(1448,62871706505693199774892168),(1449,11437553318590417379366),(1451,1148538315932745878),(1460,130857454665901),(1464,1148555905367113890),(1465,2596457951153752788629761435336736),(1467,8117414155484147056661),(1469,9298230997419579277484),(1470,4503148070659668846165739286274198),(1471,74357940935341591244529842),(1475,7261870196599025378302320429162534),(1478,1139538264443338916),(1479,6490928195455880534204174505009200),(1482,11437553318590417354790),(1485,9335097462319832858797),(1487,14093889002891697963059),(1488,1148544913673478303),(1489,9408807852129016660127),(1492,93696104915636158239940630),(1493,62870636653085369849487502),(1494,1032480683002375749970774368297),(1496,40877493286893093070546677368456577159),(1497,2596435651003860257737006890909728),(1498,7084252354570109820981),(1500,1108009218089869447),(1503,15369609392),(1504,4361173682034490242070852326752391),(1505,316932297389270077608584019990),(1506,15034138720),(1509,8301823051074750234764),(1511,130857454641328),(1512,136905708437688),(1513,117658684211351),(1514,85772041625732),(1515,1139547610292125864),(1517,631423775873361286408464285858),(1519,72241914774010535626440844),(1520,316951037510577737357691641897),(1522,1144019871287582878),(1523,117658348609669),(1524,7932955736241568268447),(1525,107901352330105554903859260),(1528,1108003719121903763),(1529,118210789040275),(1530,9150553435095270719608),(1531,68010194790013415992754316),(1533,9408965501208202059959),(1537,609126650177158998776142250116),(1539,314470321470415540720478142508),(1540,127558449922184),(1543,569516195697485668369336287366),(1544,108205022599515166275854434),(1545,9150409306713055330424),(1548,38387195256942960648298537),(1549,2535603289261842429467073706270749),(1550,703177750965524787600768081940),(1551,711647910324084761),(1553,123708950970527),(1554,1013428127618302111),(1555,123709488226464),(1558,124828933210833736237334566),(1559,864777999537676313),(1560,9408708773487305965734),(1561,107601666485341776404848676),(1563,105014636109975),(1566,9408911461310067622054),(1567,140204511650014),(1568,130857253478576),(1571,614081130122138649675026276472),(1573,114852675792889672658026525),(1574,1135012671898640540),(1576,9076874545743393079471),(1579,108203214782563847118823462),(1581,1148541614467727510),(1583,8301827554674377588872),(1584,114852638899398225093468220),(1588,6494006103054195196039),(1589,10470203527),(1590,77077212183564285625335970),(1595,115457138711705835902189630),(1596,9297978754048064987190),(1597,9408947485158747242658),(1598,93701159967618915289718806),(1599,77078097798411661318832287),(1600,125355601207437),(1603,2150190453584585897409895756611588),(1604,1148557008301646014),(1605,1035953266741813289),(1612,1148557008100319422),(1613,140203236532443),(1616,1026918033095172228),(1618,108202698242201285109932073),(1619,140202162667727),(1620,9150589481488032718968),(1621,614092616356500735821922615416),(1624,940873120095352198416701071389),(1625,7674638256169058181253),(1626,11474338740137988890665),(1631,115758115495227372037423126),(1632,139103322202327),(1633,9408965508355497582782),(1634,9150553421901131186296),(1635,115457138711704186634248239),(1636,9150242661430939549736),(1637,940873120095352198417305051181),(1638,93091014645392451370721300),(1640,9335083949318437355677),(1646,9408965512753074127007),(1648,11437841578103627202598),(1649,1148545463832150192),(1650,107598678076773038438522948),(1651,1148539963052490914),(1652,11363716799951167463444),(1655,140203236507838),(1656,1071986469256954001),(1657,139104932896983),(1658,140203236540631),(1659,9408974489713611079710),(1660,8560271147081996943384),(1661,108312969494662),(1662,16711983319),(1663,4649138005708648972312),(1665,1148544913472413864),(1666,631425288912419899384035377314),(1667,118203875909655),(1668,1148557009711014095),(1670,7637744768021773295756),(1671,1040449725315408017),(1672,981902929958592674),(1673,13134545706772720951337),(1674,14905446628855839596585),(1675,14362288214),(1677,7121289990349184696495),(1679,4219251282054889266484086431613062),(1680,74961592138865116760277112),(1681,118211594346631),(1682,1044958821762605192),(1683,1387144422915194909),(1684,9150553435095270621214),(1685,74961333834901890245099640),(1686,124826313813702166018711574),(1687,15369609380),(1688,881482829618542753614930550825),(1689,96718788228420167501340689),(1690,127008023117960),(1691,1108005919286091926),(1692,136353804632183),(1693,11363649245956354154516),(1694,77077802695561171212624034),(1695,2941239),(1696,13245293703768039637030),(1698,7748454942595938259461342417895486),(1700,11474018942780788867080),(1703,106115355779234),(1705,70126220933327874010955926),(1706,127558449938628),(1708,139103657705574),(1709,2596440602764017399259205999001622),(1711,127557107327109),(1713,1044953325009772679),(1717,127557309087877),(1718,1044960471835836614),(1719,2596403464562838815329111993745430),(1720,1396198901773951014),(1722,112713230590085),(1724,122060220588167),(1725,8523395679379461947524),(1728,9408852905719624155286),(1729,7674633752569565028492),(1730,1148555360443162783),(1731,140204444647656),(1732,127557308579911),(1736,316950431387276289435437924384),(1737,11437274089914821238809),(1738,114852675792889672121196597),(1739,981886983952621719),(1740,1144052860663316671),(1741,62871669679760696973426833),(1742,871548476862227120909902413841),(1743,85768417058849),(1745,127008694264004),(1746,139105000005852),(1747,1026929028479910053),(1748,15827828883382608625684),(1750,136905708314808),(1751,16711983288),(1752,9371914350785645805694),(1753,127007553274052),(1754,139103523487844),(1755,76775497453693314849685697),(1756,1076474122878681250),(1757,52896666541324006669254792),(1758,140204713124072),(1760,8301899612812734611484),(1761,869299194305118383),(1763,1035925232349929606),(1764,129757943177392),(1765,15101313184),(1767,16712122597),(1769,140202632265903),(1773,140202833731774),(1774,114852638899398225093468189),(1776,1044962122244219013),(1777,1148548761964232863),(1778,1148531715977003167),(1780,139103590686896),(1781,11400231966485950660616),(1782,1013430876867133599),(1784,609124836788429574634028155030),(1785,1607818055877165076),(1786,1108003719927685270),(1787,17114800372),(1790,11437553318590417379350),(1792,1148541613997547665),(1793,9408663734191356371094),(1794,14093884498192558989367),(1798,940873120095352198416701071405),(1799,136353803845657),(1800,96718788498638895332106272),(1803,1013431975707672733),(1804,136905574121687),(1805,139104932921559),(1806,139104933036264),(1807,11363757335096324431897),(1809,1067480670338154694),(1812,74356059178275094828253334),(1816,127557308817541),(1819,11363757332347545362452),(1820,138003609215111),(1822,123709487833223),(1824,140202833797280),(1825,96718788507646094452449305),(1826,1148541614803312848),(1828,314474553190408538990576066592),(1829,8818588628804915822788),(1830,9408852908469007302810),(1831,16644751446),(1832,11363487112520941248532),(1835,122060220211335),(1837,93696104744499372399779865),(1841,9187491976835109413023),(1842,119860593524760),(1844,1108009218089869462),(1845,13208945173718607781929),(1847,127008694296791),(1848,21270183533376267524117599657289572381),(1852,96718788228421267818274845),(1854,1148557009576632508),(1855,96718751587136349269131295),(1857,9408695262138332397718),(1859,1035923583082487951),(1860,16643792920),(1861,32702415028987521927355516847590045967915260461060),(1862,1107989974287311011),(1863,1008926177124515961),(1864,140203236565158),(1865,15975497418159247663142),(1866,11437445230550093045801),(1867,93695551328666361425813529),(1868,140204511649982),(1870,108202919607636518030991401),(1874,1013431976714297489),(1879,1135037413527691436),(1883,136349911810069),(1884,140202632143007),(1885,107598678076772488547999780),(1887,6936696433976968110220),(1889,59243416400319521383055493),(1890,114852675792881974466060341),(1892,62870046294216368882516103),(1895,125351036887061),(1898,648554082684100632),(1899,102266461036706),(1901,11363757328497979400217),(1903,860288145685758111),(1905,77078245480481431196590214),(1906,11363649245956488470569),(1907,1387144423049437213),(1911,869299743725289634),(1914,8264965591174996852832),(1916,127557980176517),(1918,127557107581101),(1919,8301904129064732737693),(1920,55314223014629288371585052),(1922,1144019320927789214),(1923,9076843046387410395302),(1924,9150598491985956544632),(1925,1139541561568633005),(1926,1062963875161702575),(1927,15100805215),(1929,864796144030818462),(1930,1013431426018943123),(1931,1013431976714281105),(1935,15100272673),(1936,17046683735),(1939,140204444549349),(1940,7708078259142073018538784568287282),(1941,74959267587872811111186552),(1945,309517049787010571166598676524),(1949,11437373174605322559519),(1951,85770296336408),(1952,9335169517714511872120),(1955,14130777965446639697951),(1957,1144000075715223573),(1959,10921269704093625294884),(1960,139103590703292),(1962,70126110189806989656260740),(1964,84626320150167019860426769),(1965,314474553190408538990575878175),(1968,96718788507646093580116000),(1971,484600642772778244577280720165219971964964),(1972,115457138711697587953852447),(1974,316951036920110767672687640608),(1975,8264843959344669401113),(1977,1004404982089474194),(1978,127557241979016),(1979,11400551742402673942569),(1981,1835095),(1983,127557309071495),(1984,314474553190408538988696821789),(1985,14631444613),(1986,77078245480477031203790999),(1988,38388006981236196735442973),(1990,8191322758108935544991),(1994,16980582615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756145 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc13dc3171105 0x9ea18bc43112da 0xc5c188823900d2 0x277c32a87af0862) (w 0x1fcc16e8ed703ae 0xf6c30082610b8e 0x23dc46c8adf07aa 0x1b3473841d7844a)) (q (w 0x15141e142618f36 0xa641a8827b8b16 0x2eac05b8049014a 0x23a445784e5010a) (w 0x5fc59d818b053a 0x224c41389d707de 0x1b3438d888b149a 0x235413088d30f36))) (q (q (w 0xa6413d815285bb 0x2dc0248943014a 0x21427281a71756 0x22bc024c34f11a6) (w 0x1b3438d888b149a 0xd7c46a82610f36 0x23b437982dd06de 0xf6c46c8adf03ae)) (q (w 0x89447b871107ba 0x2de1c188e1074a 0x25cc4a1896d0f5d 0xb5c46988d90652) (w 0x22bc55a80b684f7 0xdbc13d8045019a 0x224c413826105ba 0xe9447686f30e36)))) (q (q (q (w 0xe0c470879b0d9a 0x2b7c1ea83db0e22 0x23dc1ee88d511b2 0x12205bc1d7044a) (w 0x11406688af156a 0x9ec1af8827149a 0x98416e88931116 0x1e6c36683a50e36)) (q (w 0xf6c388838311c2 0x2b7c1ee88d507aa 0x89447b81d711b2 0x399426a8b688093) (w 0x11140728c3716ae 0x2b7c30b80bb094e 0x1bd4473866d11b2 0x89447b80490177))) (q (q (w 0x2ec16e4049816e 0x75c05b804906de 0x1c441ee83db15be 0xe9446c822511ee) (w 0x26b2024c38311c2 0x4446ac40b78a42 0x36d410a86050066 0x1944310855a8067)) (q (w 0xcec6d78db48177 0x8541f58303068a 0x26542668b2e81cb 0x194405d862117ae) (w 0x265205dc6e112a2 0x75e4a8875f165e 0x12f400184351efd 0x1d842d686571c46))))) (q (q (q (q (w 0x1c7c35a84df0222 0x11a2112c6e10c5a 0xf9c434829d1d26 0x12dc17f85eb0d16) (w 0x265454181d7086e 0x137c38f86bb044a 0x36d401985b90c5a 0x1c0437080e50176)) (q (w 0x854473811113ee 0x122c6d38c088067 0x23043168de909be 0x87c14e82a900b6) (w 0x2ee0e08215043a 0x2ec5418c2d0fcd 0x18b43808033044a 0x16e40fa80051386))) (q (q (w 0x4444fb89f50c0a 0x257c6dc40bb89be 0x133459781b515ea 0x2f5c4ca80e50066) (w 0x1dac1d780bb0ca2 0x270c31688e712a2 0x27dc0fa8215000a 0xeb405d40338222)) (q (w 0x280412e891f120a 0x144e186e10066 0xcc02c80448067 0x26b43858e1c8067) (w 0x27ca019c62d0066 0xce01980bb9642 0x1dda072c0d90a0d 0xcc72741b5997e)))) (q (q (q (w 0x18043328a7083af 0x112112c68d0d12 0xb0c022423f847e 0x76e0ed804484bb) (w 0x1eca13dc2b30821 0x34fc65242c39dde 0xc5e16c835c85bb 0xd4635686c105f5)) (q (w 0x282a1aec6290089 0xfc5054383947a 0xf9e31780448787 0x56e3da815b027d) (w 0x56a07ecaef01f9 0x56e40088091492 0x4d2208cb130089 0x4d63868cf5088a))) (q (q (w 0x10ee3c38acd179d 0x3caa224c671094d 0x115e0be81790132 0x16ac245c4ab10f1) (w 0x12de3508b9f094f 0x664494891313e5 0x4444fb45078312 0xc0c3808d390a67)) (q (w 0xc740fe86ee8a77 0x14fe19482d71d1a 0x251c03f802b1b75 0x3fc38387491106) (w 0x202c2e9831d1286 0x1c4416b861b0656 0x20dc3d7454387ba 0x8422adc54311e6)))))) (q (q (q (q (q (w 0x1ea40be82450132 0x1ebc2b5c3dd0b36 0x236438882d7064a 0x1eba2b9c8f307ba) (w 0x156c19485730212 0x22bc6cf854311e6 0x5fc0ca819b1676 0xcac57f454391b2)) (q (w 0x14844e088f28ab7 0x105462683b48ae7 0x15cc473457d85ae 0xc922d4c1090ae7) (w 0xf742d488b11532 0x1c440bf82d70b1e 0x12b22d4c54311d2 0x162c73284ad89b6))) (q (q (w 0xa4c148878b0b02 0xb5c1928dc70422 0xcac19044db8e22 0xf6c024821111e6) (w 0x234c38882d709b6 0xcac1328bb089b7 0xe5c04288f30dd6 0x1c4416b8adf0092)) (q (w 0x13945a8800e8b67 0xc5c09885d19bb6 0x1bbc4838b7104ae 0xc9402680530412) (w 0x1c4416b84db0b66 0x15ca098c8d311b2 0x62c45781310216 0x23540c2876b19fe)))) (q (q (q (w 0x5fc2a188e90b52 0x21475f88a68413 0x2ba26dc249072e 0x1484479457389ca) (w 0x40c473855b0b67 0x156c30d85b28ab7 0x156e441810311ce 0x1bba2b9c57300fe)) (q (w 0x161c58682ff1796 0x156c5f3807f0056 0x23a438882d70ae6 0x156e46c84db15be) (w 0x1cfc5b880a11cc9 0x22c2c380250143 0x1f44012408b97ce 0x220c061814b0142))) (q (q (w 0x136c2ad82990116 0x5fc09882091286 0x1dac67f88e911b2 0x22bc0c288d30a86) (w 0x962d488d50316 0x95c44180c3062d 0x7f426d861106a2 0x25cc1ac83230a7e)) (q (w 0xca446987111286 0xae40e982348117 0x80c032831d15be 0x22bc01283290116) (w 0x16a446a81850316 0x2364388817f05ae 0x19604e8e86804b 0x163c1ee817d1162))))) (q (q (q (q (w 0xc0c0f588f9165a 0x1c443b5817f05ae 0x22e01281910312 0x16042c584ad0b2d) (w 0xf6c14882930f16 0xb5c55082111b8e 0x1dfc29085068143 0x12e428a41318b0e)) (q (w 0x133c29089290e3a 0x3c5c2ac855f0b2e 0xcac56f89350262 0x5fc05083211d06) (w 0x2a8448d8c1f0e22 0x940c482d70116 0x133c04d889a8143 0x2142ac855f001e))) (q (q (w 0x53c7b98f168137 0xf541cb80850136 0xb5c550891b15be 0x2d5c2e8409b8016) (w 0x14c49a85211252 0xc942e984cb009a 0x2a8460f80a10136 0x624388817f05ae)) (q (w 0x249a04dc08b004a 0x25cc101830101ba 0x2a1c0de83210eb6 0x22c04d83291162) (w 0x940c4871105ae 0x22c42b583828117 0x24ac1ee8e030ba6 0x22c48589551186)))) (q (q (q (w 0x65c388817f05ae 0x940c881890332 0x27403680ac8117 0x1fc0828dc70422) (w 0x1484505409b9dea 0xb5c04d831d0656 0x4244f983dd0e22 0xca429f86108137)) (q (w 0x24ac77a83dd0136 0x26e388890b1186 0x74c1c886ad112d 0x3a3418e81fd128e) (w 0x1c4416b83290a7e 0xcac62340a187ba 0x29bc4f588950a42 0x376c59884e51bc6))) (q (q (w 0x1c4416b888f10ee 0x22050c0a107ba 0x163c6ed8abf119e 0x42408280ff0142) (w 0x22c04d871107ba 0x65c0cc81890322 0x24d2050c17f004a 0x2b649485211382)) (q (w 0x2b7c12c8ddb11b9 0x42c49380df09b6 0x307c48d80ad0206 0x644045809b0142) (w 0x940cb81990312 0x169c47c40a182fe 0x22c04d80a103d6 0x65c0cc81890322))))))) (q (q (q (q (q (q (w 0x2e84012c17f004a 0x365c04689aa8117 0x2b7c1ea8785072e 0x15c2ff8c3d0d7a) (w 0x326c5e9810f00aa 0x94388817f0cda 0x291417b40578116 0xc4c1ed8adf0dde)) (q (w 0x19e42c5878e811b 0x20440a686ad1e2a 0x30bc76a88d48137 0x16042c580130296) (w 0x26c377867b0f16 0x2fc061839f011a 0xfac16b80570022 0x94062871102fe))) (q (q (w 0x61446a40578116 0xbd4469408d8322 0x22c02b809b811a 0x19e43a0878e80af) (w 0x2d0c0a488dd0276 0x19ec3c540a180fe 0x124050c0a10dde 0x220c67f8943115e)) (q (w 0x6240c588d911e6 0x444388876b02fe 0x40c2c385a3004a 0x15c04d808d0216) (w 0x2b7c050408d8116 0x249c60f80df09b6 0x26c04688d51236 0x15c2c381030216)))) (q (q (q (w 0x94388817f0116 0x24ac0c488e880af 0x236084808b9676 0x23408881990705) (w 0x23a2050c02500ae 0x28447988e70a4a 0x15c04680250222 0x367c7b788e880af)) (q (w 0x9404d8ba1011b 0x2b62c38d028143 0x24d405685211251 0x2e844a281110312) (w 0x33ba056c02500ae 0x12429088e70b0e 0x168c05688f319fe 0x4f401281110ed6))) (q (q (w 0x1ab44db40ad8142 0x77c29082ff11ce 0x22bc04285fb1106 0x23cc47489430336) (w 0x251c0bf813d0222 0x3b0a05fc6ef0116 0x2d0c0ef849700da 0x90c2fd888501be)) (q (w 0x6644618417010a 0x251c37780bf032e 0x1934701850b0376 0x2b404583dd041a) (w 0x15c0bf82d70142 0x14844664025804a 0x1c2c46840579182 0xa445e540a18c36))))) (q (q (q (q (w 0x2b603f87430dde 0x5c430884030769 0x2bc05a82890532 0x1fc05684e11966) (w 0xc74081810b1106 0x1b9447a80490646 0x22bc46c817f05ae 0x148447387170316)) (q (w 0x2b60c481550116 0x2f9447a88c91085 0x250c08583230092 0x23644738717015a) (w 0x5540c4808b0a42 0x2b609e802507d6 0x2b6056852f11a9 0x522057c71707ed))) (q (q (w 0x2d603f874302d2 0xc8c05a8d830ddd 0x37c180807f1dbe 0x13476440bf92a2) (w 0x2144a78877021f 0xc843b98edf0dde 0x254405f8a3f0646 0x15c27282d70a42)) (q (w 0x2bc056871902fe 0x145202bc7af032e 0xc8c76f83011806 0x4242c48793037a) (w 0xb5c05680af00ae 0x22bc0cc88c280af 0x65c0cd88e8815b 0x2fe15f8bc0815f)))) (q (q (q (w 0x2212098c2d71106 0x2140988199017e 0x6f41918edf0602 0xb5c38b81090f26) (w 0x2bc056808b02fe 0x66451d40bf80ae 0x15e02b80bf0f5e 0x22143758acf18d1)) (q (w 0x37c06e86ef010a 0xc843b98edf07a6 0x282c38585d30142 0x1baa05fc2d712aa) (w 0x2140c18c691942 0x37c4a186ef1082 0x28419087731dbe 0x2364479870b0ba6))) (q (q (w 0x5fc16b80bf0332 0x22c02b813d004a 0xc7205fc0af015a 0x3b7c377802b1b76) (w 0x1d2417d82fd00fe 0x220c30d870b0263 0xb5c46c88f31286 0x37c098413b827a)) (q (w 0x282c77a861b0e16 0x3fc09d819912aa 0x2bc05680bf020a 0x15c0bf82d70116) (w 0x27403f8bca817f 0x1fc5558c1280ff 0x2d606f80b480ff 0x1b2403c8d990769)))))) (q (q (q (q (q (w 0x44430d870b1596 0x108423784750846 0x1bbc05a8c1308f6 0x3fc082810905ae) (w 0x2d45558966816b 0x624479407f80fe 0x186c56540b5926a 0x1fc55580b48263)) (q (w 0x15c0bf8025017e 0x15c55588f280ff 0x65c55588cc8277 0x15c03f81498276) (w 0x52602b814880ff 0x8444068c81021d 0x1bac2728acb1b5a 0x6f419087730dde))) (q (q (w 0xb5c088861b0e16 0x2fc012817f07d6 0x3b220a5c14900fe 0x20ac29c84c5010e) (w 0x259c04c871d1dbe 0x21c4a6416989ca 0x1ae4108812d1b06 0xc6c53b81330d6a)) (q (w 0x5a4272832311e2 0xc044a789e88267 0x4cc1ec8edf0dde 0x52c49a896702d2) (w 0x1fc0a4813b0312 0x15e0bf8057017e 0x1fe48a819111e5 0x4e40bb858908f1)))) (q (q (q (w 0x2fe04c81050016 0xc8444f826504dd 0x2fc2388091009a 0x3b7c082800305ae) (w 0x2ca048c099001a 0x1394048826704e6 0x5fc0c881eb0132 0x26c0068edf011a)) (q (w 0x18743a4409180ae 0x24402488f518d6 0x26c0068edf05ae 0x31ac050409180ae) (w 0x414012809100fe 0x2422048c0570136 0x1fc3d781910a52 0x24419185d30e2e))) (q (q (w 0x24602b809b020a 0x15c050c19104e9 0x105408382108167 0x23d430e874b055a) (w 0x25ac3b983230092 0x1ebc38b81090b12 0x26c16b80b311b2 0x2ce0488057011a)) (q (w 0x4244ab8a7f181d 0x84205fc11111b2 0xb5c19087731596 0x44438581058c36) (w 0x204014817a8267 0x252c0b9816b02de 0xd5c2be8c4d1dbe 0x3fc44184150262))))) (q (q (q (q (w 0x64c45780bf0266 0xfac16b88d911a6 0x244046809b02fe 0x1fc385861b0222) (w 0x317a05fc0570166 0x252c14580810052 0x10542be8c4d1dbe 0xa647d83eb05ae)) (q (w 0xb5c19087730421 0x186c088802881ff 0x44407f8f010e16 0x186c44e8acb0e16) (w 0xa408481048053 0x1c2c05f819103d6 0x244059807f0222 0x5fc02b809b011a))) (q (q (w 0xcac050807e8053 0x1940be40578052 0x3992032c10913de 0x3a942ae855714c6) (w 0x64c45785890212 0x15c04687af11a6 0x246014832b00fe 0xa1c050c0c50c69)) (q (w 0x1241ba855300ca 0x64c457809111ea 0x23dc3d788d30b12 0xb5c046807f00ae) (w 0xcac194802502fe 0x29447c640578052 0xbfc0a986b10abe 0x1bbc5be81df0112)))) (q (q (q (w 0x14c14889431106 0x1e4c09e858902fa 0x19608482d713de 0x23640bf8049069e) (w 0xa419588f30f5e 0xd3c479409180ae 0x2fe014832b0167 0x3b7c2b086591239)) (q (w 0x24447a80bf00ca 0x5fc46c88f30f5e 0x19602b80290656 0x385c69b84650a2d) (w 0x1e4c2c48e3d14c6 0x15c0bf87170212 0x20ac1cb8b428123 0x43c4f440bf88ae))) (q (q (w 0x21c6c186ef1686 0x29dc78480bf098a 0x2fe27282d7064a 0x34340b68f09029d) (w 0x1bbc04282bf0e3a 0x21627283d91dbe 0x284c0438d8304ad 0x26405f84c50e3a)) (q (w 0x2d0c4f48c1308ae 0x131205fc08509ca 0x50c04e8bcb010e 0x9a207fc4e50dde) (w 0x29dc04f8c130e2a 0x13942af8f09098a 0x4a406e814c820b 0x21407f8105017e)))))))) (q (q (q (q (q (q (q (w 0x1940cb852f119a 0x5fc014832b00ae 0x259c294895080af 0xa4195809100ae) (w 0x14bc505405780ca 0xa41958057010b 0x24ba02bc0650332 0x1143038503018a)) (q (w 0x62405085c680cb 0x15c05a832900ca 0x23d2032c0290656 0x23dc1d98845037e) (w 0xa419580b511aa 0x15c045809b004a 0x161473240918b7e 0xe6c5a585630afe))) (q (q (w 0x19244ce88ec8143 0x238c4b48ad7080a 0x1e5c66583b30de2 0x3c5a05fc72d0da2) (w 0x267c2b480bf0a8a 0x24447580a111ea 0x222c4448a4d14b6 0x62c45786d10e36)) (q (w 0x23543cb86f10766 0x22c01288f70f5e 0xcac02b80b50136 0x2d2012c0650052) (w 0x94014832b0a5e 0x188c57a402580ae 0xc542ff402989be 0x1614337844b0a3a)))) (q (q (q (w 0x14a443b40578e2e 0x1a2c14e8b8e80cb 0x1dd42b486651b96 0x205c40f88ad1c0a) (w 0x1e541d783051492 0x186c6fb886b0e5a 0x22044a4833b03ea 0x44401f8aab0c5a)) (q (w 0x1c0c26f806512ce 0x1074022887701ea 0x124420e40658606 0x16b42c3867c8123) (w 0x259c7ca862d160e 0x10d423684970122 0x1074284896f049a 0x14bc4f4409189be))) (q (q (w 0x23640488cfd017f 0x19443f4091883a 0xdac6e780590e16 0x21dc290896711b2) (w 0x119a032c41d0122 0x11442db82c90156 0x126401f80590d1a 0x137c316846d092e)) (q (w 0x259c0888065086a 0x91c04888770a42 0x236202cc41d049a 0x164442841d0a5a) (w 0x21dc7ca80be80b3 0x19646c885306d6 0x27a2048c6310089 0x11ec03c8f9507f2))))) (q (q (q (q (w 0x19423a846f10a6 0x3d6381853a80f3 0x192028c0510529 0x1b8420c40658022) (w 0x4162c3899881ff 0x2b2087c5990899 0x6a420540ad815e 0x4a60ce8a1e815f)) (q (w 0x1bb2098c4c90981 0x29bc26b41338022 0x4ee3708b328273 0x332a0a1c3cf1b85) (w 0xb5c4ee41498daa 0x53637989a28297 0x26920a7c1bd1be1 0x1c3c2ce41698dbe))) (q (q (w 0x5b62188b2282d7 0x29820b7c63708e5 0x19a41dc41718312 0x5de31b887082e7) (w 0x170a0bdc6f107f5 0x188c54d41838f2a 0x66e1b785fc8333 0x113a0ddc72d0d31)) (q (w 0x139458a41bd8c0e 0x7ae22a8458837f 0x21c2104c75f165d 0xdec072420d84b6) (w 0x8d63788b4081cb 0x112126c2bb0089 0x74c02241d583aa 0x966157804483a7)))) (q (q (q (w 0x11212dc2c10089 0x186402242658c4a 0x9a6198804484cf 0x112137c32d0089) (w 0xb1402242738666 0x8ce1198044852b 0x112156c2b10089 0x1ac022407180e2)) (q (w 0x1a6034804480d7 0x1120ecc1d90089 0x7f402242af8652 0x7fe0ff804483fb) (w 0x112100c2010089 0x8140224207840e 0x7760ee8044840b 0x112037c06f0089))) (q (q (w 0x80c022422d845a 0xac618680448407 0x11211bc2370089 0x8e4022423d847a) (w 0x83e10a820e808b 0x7a2108c2150421 0x8540f341e9842a 0x8e610a82c883cf)) (q (w 0x1ca15cc2150681 0x8541a14073842a 0xb0610a833e8577 0x267210ac2150675) (w 0x1b6419742c58df2 0x89637882248593 0x79a17acd551d1d 0x1b8c3dc85db04e2)))))) (q (q (q (q (q (w 0x8f612e823c85fb 0xbd2186ccfd13d1 0x11ec237841f00b2 0xbd6186862308ea) (w 0x11d423d8d550a61 0x107c048888308de 0xa3c107430d80b2 0x24c4164886a862f)) (q (w 0x18b4425852d110a 0x2fc4418079007e 0xfc05f431b9106 0xc6c173836f1096) (w 0x1e40e4853d10fe 0xbf218dc88301ae 0xc6c42380bf0c42 0xbf6441842300b2))) (q (q (w 0xbf44408111017d 0x1b8c05f42fd9106 0x99417a81b90bb6 0xbf4441842300b2) (w 0x21fc1348aaa817f 0x1e401f884b1c3e 0x100472241b99106 0x107c6e4886b048e)) (q (w 0x212c22f82330592 0x6e455584df1812 0xf9c2968885007e 0xbf405f83f913d2) (w 0x220c03c874700b2 0x2fe293888280f3 0x6fa0dcc7050e41 0x148c43b41bf897a)))) (q (q (q (w 0x1ca119c88300f2 0x11a4725845f037e 0x18b455584df0562 0x2214088823300b2) (w 0x1664f48509017e 0x21da05fc2b10e49 0x8cc4f480591592 0x12da0dfc3f900b3)) (q (w 0xc2418282d30506 0x1cb41d785ab0292 0x8f6137823c85eb 0x99a17ec4df10b5) (w 0x1af42fa85ff041e 0x32aa107cc3f0cda 0x17642eb842d0d6e 0xc6c6548ad48637))) (q (q (w 0x17642168431198a 0xc8e13286868637 0xca648a8eb71839 0xcb6513803f1395) (w 0xfc4e88f951385 0xcc61398408865f 0xcce12682ad04ad 0xcee519836f1511)) (q (w 0x30c2070c58501c1 0x372a19fc20504de 0xe3407380fb02fe 0x186c07f8e050ad2) (w 0x3ee37e83e71c32 0x3944666842b0fe9 0x26604c821081ff 0xd121a0c02f11bd))))) (q (q (q (q (w 0xb8200dc01b075e 0xccc343412f825e 0xd0e1d6872285c3 0x33721a2c3e70e51) (w 0x396c529892b074a 0x1ab470f88011492 0x27144d787010e3e 0xd1401f82690562)) (q (w 0x1c141f38dbd141a 0x89c5058111140a 0x280a1a2c0e711d2 0x281406a821513c6) (w 0x35618188e90222 0x3541a7c61b1bed 0x89c50580e707d6 0x2ba450140d5868a))) (q (q (w 0x1c1406a89c51b9e 0x89c5058111140a 0x3561a280e711d2 0x1e2428885911df1) (w 0xc4c6fb862d0d5a 0x42c02c87051556 0x282c06a89af0206 0x3bc6b740d5844e)) (q (w 0xc4e474892b0116 0x191c2348f4f0d19 0x21746988ebb084a 0xb9c26a88070fda) (w 0x18140e480d70486 0x28345018ca706de 0x18b455d86b10d96 0x4445028df71f2a)))) (q (q (q (w 0x35401f89c5031e 0xd3c1138a0b11d2 0x1621a2c2271416 0x29f4278806f00d2) (w 0x292472d434f8a32 0x387c49583519002 0x2834380838d0b36 0x9a41588dbd135e)) (q (w 0xfc4e2834507ce 0x44450280d51556 0x2f1447482271416 0xd16369859e81ab) (w 0x39f426a86570b05 0x154c3cd834486b3 0x330a1c1c36d01b2 0x329433286a519c2))) (q (q (w 0x1c045248aef1d3a 0xa5411f439183ea 0xe7e50a8212872f 0x7d40778d491b25) (w 0xee619a8afe876b 0xf0a05fc3e7017d 0x1a221e1c9c50a5e 0xf0c47443d58cb6)) (q (w 0x10b43118b368787 0x90c6888f7487f3 0x296c17a424392aa 0x222c4448817149a) (w 0xdd40ae42f59126 0x2341ba8a6c82bb 0xf0c06a8a0f1216 0x138c6c48ca4811b))))))) (q (q (q (q (q (q (w 0xaa440988c310ce 0x7d43028d6f060a 0x186c31687250562 0x283c4e089af075e) (w 0x2f1438483c301aa 0xfee0888a050b72 0x138c18281b308cd 0x1c9415881f50c0a)) (q (w 0x16e41fd80ad0c5a 0x44450286f90c36 0x283c4e089af075e 0x2f1438483c301aa) (w 0x138c4ae8ac28367 0xfee04580ad0f26 0x1d3c461864719e1 0x35bc799829d0552))) (q (q (w 0x15a428983fb074e 0x381433286670cd2 0x207c456853518ee 0x203c5248817149a) (w 0x90c18286d709de 0x189c15883f903ea 0x1cb40d98a031b5a 0x281c4aa89d9141a)) (q (w 0xebc0888a050df2 0x35450789c1135e 0x3e545e287090786 0xf9c39241b3978a) (w 0x2fe30d80be87f7 0x230c121819d09b9 0x94414e82a90c5a 0xf0c06a8a0f0c0a)))) (q (q (q (w 0x90a128c111140a 0x944501862707f2 0x454077892b1a6e 0x26bc0d980e7022e) (w 0x1c2405f88e91382 0x12cc4654117978a 0xf0c1f580d5141e 0x28142a9808c8367)) (q (w 0x232c046c90b0222 0x1c2405f81b3022e 0x2144e089af178a 0x6cc505411791d2) (w 0xf0c06a8a0f0f2e 0xebc03188e88367 0xb341e180d5141e 0xdbc4654243822e))) (q (q (w 0xf0c0d9824304a3 0x232a121ca0b022e 0x294c4078ad10986 0x282c12181150232) (w 0x283c1d786fd11d2 0x14bc08b83c301aa 0x30cc234411591d2 0x230c40384e310ba)) (q (w 0x72430288c705ce 0x23a408b80d70786 0x46413487288233 0xf0c1b781b31406) (w 0x45c0888a050db2 0x282c08a89af0c5a 0x282c6e78a0d044e 0x4544d78717044e))))) (q (q (q (q (w 0x23a47ca8084822b 0x45e13483fa810b 0x45208ccae10ee9 0x356a042cbc5010a) (w 0xb341d7822f0226 0xe941288aa68227 0x27044f780d70dbe 0x15a402680d5141e)) (q (w 0x146436380ad1cae 0x12c2978a0b0e12 0x2144748067009e 0x2c6c40f404d8786) (w 0x1344d781f5169a 0x281446180ad0552 0x282c088806900ce 0x35450788e90a5e))) (q (q (w 0x21472b85690786 0x844149868a809b 0x282c08880850452 0x13e02688e90a5e) (w 0x45676f81750e39 0x2a9c485892b02fe 0x28341b78a5f0672 0x1be41e189551f2a)) (q (w 0x3545078111140a 0x282c4e086df01ae 0xe942b488e90a5e 0x117422d804f13de) (w 0x40c3f18bf305be 0x214442807309e2 0x14bc5058709009a 0x1764501404f91d2)))) (q (q (q (w 0x106c46386470392 0x3e543168a0d06de 0x282c4e080d5141e 0x2b4016802b0a5e) (w 0x13c03688c30552 0xae1e1808511d2 0x29343fa88331c19 0x3cc16986690cce)) (q (w 0x2f0c55c81191042 0x5c03680ad169a 0xc4c0d8879300b2 0x1be40268a0713b2) (w 0x283436b808d0e5a 0x26bc1d781f51f2a 0x2140888a050056 0x282c06a8a0f0786))) (q (q (w 0x31da016c8e90a5e 0x2934456874f096a 0xed4407881709fe 0x1be4495808b1d2e) (w 0x44450283af0c5a 0x282c1e1808500b6 0x283c39688e90a5e 0x2cfa027c6d701aa)) (q (w 0x1e4c28b82cd0ad2 0x2214278804f0202 0xaa4461806d09c6 0x1cb4046802d053a) (w 0xebc0fa8f95141a 0x354507802b135e 0x1c2402680850786 0x14bc5058111140a)))))) (q (q (q (q (q (w 0xe94553402b91d2 0x1f8c16f8569063e 0x44c4d782690206 0x283c0888a050df2) (w 0x134037888501aa 0xf0c0428071015a 0xac05f86df01ae 0x23a42978a0b0e12)) (q (w 0x1c2401580bf04a2 0xf0c474852f1416 0xb65e2802b8366 0x33a2026c1db10d9) (w 0x1c445ed404f86ce 0x34541d5825480b3 0xf9c0dc4073854a 0xc741458236810b))) (q (q (w 0x1ae0358396811b 0x2fe1d8866918ed 0x1b6432581cd0b91 0x1b641bc864b17d6) (w 0x53c02a821081e7 0x9746a782bd00b2 0x1661e584090286 0xe2c4b881fd0295)) (q (w 0x187439c83588227 0x1c00680648297 0x53e137805880cb 0x22220bac1d50089) (w 0x13ca07ec89301fa 0x19547aa41b383a6 0x16445ab884d0096 0x2c0018ac3001e)))) (q (q (q (w 0x8f2005c6810cfe 0x12e03480910406 0x84c27981d3046d 0x9cc4b8814f0662) (w 0x6cc17b414f84ba 0x50a0dcc2730662 0x80478341d58ef2 0x24443d422784ce)) (q (w 0x1a24133867c8453 0x205c0fa8b86845f 0x8f64448aef1126 0x240078013037d) (w 0x9462ae85570487 0x9562c3827914f2 0xa2e3308d17058e 0x15b46d880ab0359))) (q (q (w 0x2c146688a6308ce 0x330457a828d0cfa 0xadc3118de9039e 0x1d1c03282c709be) (w 0x1a0c156867c839f 0x1a22189c0910452 0x8e633e8f0b0472 0xa2e14587970951)) (q (w 0xeec56285e50479 0x2e321acc893102e 0x76c10483979ea2 0xeae3a3806504ca) (w 0x79a1d8c52f11c1 0xec20f3cb9b006e 0x14581428b8516 0x100a145c2c70516))))) (q (q (q (q (w 0x1a321dac5850cde 0xf0e1328655049a 0x8743a680a90281 0x266a054c5c9043e) (w 0x87e1d8828b0f36 0x34121fdc6ab1621 0x19b4671840596d2 0x4c00782328817)) (q (w 0x6a470b40098012 0x1e2439f8008801f 0x2638785871bb6 0x353c4a0860d11a5) (w 0xa2c16388d911ea 0x11fc4b84013843e 0x374c3c483310e7e 0x97438785871bb6))) (q (q (w 0x39c2ef8d80882f 0x8f418284370cca 0x205c2c381f5163e 0x1334121423d9126) (w 0x99c12e8ce3179e 0x360220cc66d1936 0x1c3410785ff00aa 0x30fc35e866d0bbe)) (q (w 0x13641ea40558b0e 0x1542258243041f 0x1c006823280ab 0x1e4425742338022) (w 0x3a521eac28b085e 0x288c4dd89370776 0xdec0b4441b946e 0x23d43c888f682d3)))) (q (q (q (w 0x309c121441d8516 0x26ec3c889bc883f 0x27404c44218516 0x2762c682428133) (w 0x108e1638e4107ed 0xffc2db849d0485 0x37241ea842b984e 0x137c10f809104ba)) (q (w 0x32d450c442f858e 0x289220dc41b1446 0x1e447a58a1b0a7a 0x368c6db86230836) (w 0x16dc121855f092e 0x2a94613842b07fe 0x9c21084df07aa 0x10bc10f82c70516))) (q (q (w 0xff411b43d58846 0x9c400580090426 0x26342c3884d0746 0x19d44928dc90466) (w 0x24426f825d0d16 0xf5401383f70013 0x2bc220dc2c7043e 0x108610f82c7004e)) (q (w 0x24fc1bd81f502b5 0x235446988ed0026 0x1c6401382c10352 0x87c0d2899b0dee) (w 0xa2c1ea817f058e 0x9242a284210a5e 0x137c2c3884d1c8a 0xb040ea8233131a))))))))) (q (q (q (q (q (q (q (q (w 0x6a438c841b004e 0xa2c10f82c707aa 0x14bc20e401387ee 0x53a009c01302b7) (w 0x105c5dc84f3048e 0x39140d4849d0ace 0x4c145870f1c82 0x1a2c33a8dc90832)) (q (w 0x97416384df0122 0x31ac0a741a5843e 0x183419881b90f02 0x19d40d28b3d12e2) (w 0x24412e84190d16 0x4c163827309be 0xff43a4414f843e 0x38e435886c70f12))) (q (q (w 0x1c3c2c3850d003e 0x127c121401f9c82 0x1e2c3c48bdf0e7e 0xbe43588c5a834b) (w 0xc1c18282cb01ce 0x161c0d283a507fa 0x2a20d2c38b0e1e 0x6940e085cd0a02)) (q (w 0x205c3f787d910b2 0x10dc652886910c6 0x23ac2dc801f0df6 0x15140bf8aa50c46) (w 0x234c30984df1c8a 0x39040d588af0352 0x7d43b588d9109a 0x7e2c3813511da)))) (q (q (q (w 0x4341fe80c105ed 0x9c439f8e690f12 0xe8c6e485670016 0xaf41c5801f0d16) (w 0x2364476884d0c0e 0x137c7228aa50da2 0x1bdc145870f08ee 0x4d472081a915e2)) (q (w 0x53c16380270b0e 0xfdc297821f0026 0x9c411f400b82b6 0x14ac06a401384d6) (w 0x2a60e986e8803f 0xabc101810b12d5 0xabc1cc80a881ab 0xabc41b40a98c3a))) (q (q (w 0x69c0d088b2829f 0x19cc73c88d282b7 0x28c432c83a511aa 0x8cc17288f51912) (w 0x26846848250834b 0x75632b82428373 0x9e432c82510ecd 0x95c1aa8af88407)) (q (w 0x57c10186750486 0x80e644883104f2 0x34a10fc52f11d9 0x19438789bb14aa) (w 0x34e467824280cb 0x393433a835b07c1 0x161c277855915b6 0x13bc09642478e1e))))) (q (q (q (q (w 0x340df42498e7e 0x6e2003c011000e 0x23d2006c70f0b0e 0x9e412840118682) (w 0x157c2ac8cf88373 0xd1445a893f053a 0xdbc2a286d30016 0x20840fd81d084d7)) (q (w 0xd0c70882eb019e 0x237c46a83a5059a 0xf0c172816b18f6 0xdbc13587f30c06) (w 0x5fc47688f50de6 0x29e42da85450372 0x1dac00584df0122 0x161c38782330da6))) (q (q (w 0x238429788e3003e 0x82a0dcc3f70a5e 0x16f412185911266 0x187413c85650296) (w 0x58a0e8c70f0faa 0x3c5c0d384670ab2 0x58e00384e100e2 0x74600381b903a1)) (q (w 0x300c09c806b0359 0x137c0488abd1506 0xabc3f181d30786 0x35416b814f05ca) (w 0x137c53c88df1c82 0x7ee00385870e1e 0x98417f814504e9 0x20a41d288ff11aa)))) (q (q (q (w 0xf0c6978c7b02d6 0x1c38781db0c3e 0x161c53c84df0122 0x31f465841459c82) (w 0x2b6409c80e704ea 0x2af454185b9088e 0x23b42a2814511d6 0x2bbc04884df14f2)) (q (w 0x222c4448817149a 0x1c3c005871b1126 0x1bdc18188f50b0e 0x23840dc81d103f6) (w 0x156422082428273 0x161c53c80070abe 0x74c035830c828b 0xb9415787e3035a))) (q (q (w 0x1c2c380d5029e 0x1b44297813880d7 0x4e62908d17003e 0x2ee40c78a8d05fd) (w 0x31ec414856711fe 0x187c1e18d2f02d6 0x51426f870f03b6 0x1fca0a7c58714f2)) (q (w 0x3904035814f0a5e 0x4e430081b9028a 0xfdc00f81d1000e 0x4e62c8824280d7) (w 0x53e12d8071047d 0x63e37986f71365 0x8fc11b80690425 0x97404881430373)))))) (q (q (q (q (q (w 0x260048e408287 0x1ac00f83f7004e 0xcc40d9814283a3 0x50e193827304ba) (w 0x90c2718595035d 0x2dec5e7868b1882 0x25c41d086751ba6 0xdf41c789251032)) (q (w 0x9cc0a181af8716 0x1ac0e8809104ba 0x1364121406b800e 0x30fc35e840b072a) (w 0xfdc0a1cc9b0b0e 0x1c0358267003e 0x52c56d824280d7 0xb6417c41b384f2))) (q (q (w 0x7ee16b833e83a3 0x145435f84370721 0x35d2119c70f0a2e 0x35c4119425b8a22) (w 0xeb4130890f03ea 0xb645bf42338dee 0x9ae122821084c3 0x4e213ac5d50485)) (q (w 0x1c3c64c82790296 0xa2e644899a8273 0x1ab429785d511d5 0x1e2439f82430d7a) (w 0x7c6ed85870e1e 0x16e4448430d874a 0x14bc28988ed086e 0x1afc332866d061a)))) (q (q (q (w 0x1c3c2c387890f16 0x7c03586d10016 0x185c202430d874a 0x137c3368e990976) (w 0xc3618683f6864f 0xcfe4dd802713a1 0x23aa007c00f11a5 0x175421b88910b72)) (q (w 0x90c297851311da 0x1ab435e86bf0e7e 0x1e2c3c486650cda 0x2bbc2fc821e8683) (w 0x2c37b871b1112 0x19b433286d100d6 0x148445b85870f16 0x1af439f8274868b))) (q (q (w 0x50c3c48c8b0d5a 0x1ac003870f0b0e 0x9f213ac6011bb6 0x1c3038275064e) (w 0xc9c168427580d6 0xc9e003800b0e36 0x27421aaccf71375 0xc5a1adc9bb0796)) (q (w 0x69218bce910cbe 0x80c4dd83550312 0x6961f983ef06be 0x349c12a8145122d) (w 0x2b44573871b0d36 0xa2c0d288211046 0xc3436880070016 0x1f044cd41a5803e))))) (q (q (q (q (w 0x1c2c381a500ca 0x148468b83eb003e 0x1a6c34b8f2880cb 0x2b445268ae70e36) (w 0xdbc1f788211046 0x90a0d2c6d10016 0x1c3c6ed87890e7e 0x92412342038b0e)) (q (w 0x31e470b8203083e 0xfcc1f7817f004a 0xfac0058893104e 0x23b2123c5870e8e) (w 0x9262c3878b0cda 0x9240248135031d 0x91c38d852f0de6 0x694368800b0b0e))) (q (q (w 0x91e186801f00ca 0x137c336861716d1 0x1c6c19382d115be 0x941f9882315ce) (w 0x1940d28247016e 0xc3436880070016 0x5fc7204065803e 0x1c6c449882707e6)) (q (w 0x7c36880650dee 0x11e205bc00b061a 0x4140c885b10ac2 0x91e0bf815f11ce) (w 0x372c558855f0209 0x2dc12384af0c2a 0xfcc1f7817f06be 0x1bdc38d8893104e)))) (q (q (q (w 0x1b4400583eb00ca 0x19600f8521061a 0xd6c2c38c99067d 0x376c1a040b784aa) (w 0x1c3c03586d10016 0x148403288b70b0e 0xb0441d4105803e 0xf2c27983cf057a)) (q (w 0x1ac00387190762 0x2de05b800b0cd6 0x1bcc0c783cb1391 0x161c49d88e0831f) (w 0x1c6c09a818e848f 0x14bc12380b71116 0x161c368800b020a 0x7c2908065116e))) (q (q (w 0x8f409a821e820b 0x1bdc368800b0e36 0x161c186810500d6 0x7c2908065116e) (w 0x41618b89b080cb 0x6fc0d6806d12c5 0x9c1ee8d790fc6 0x26cc2c381451c82)) (q (w 0x1ac303827d1916 0x9f600f806504ea 0x19b408284df1a79 0x1824300800704fa) (w 0x7c032827500d6 0x1ac303821e820b 0xc5c4fa427d80ca 0x414181827d0286))))))) (q (q (q (q (q (q (w 0x182400f852104ea 0x1ac00380650c02 0x41628282e680cb 0x1aa40d986750e95) (w 0x41445f42758e1e 0x4161b781c9175a 0x7c297825511e9 0x9f40eb84ae84fb)) (q (w 0x326c02a427d8a42 0x124a02ac2450cda 0xb94475828b8caa 0xa74003852f11be) (w 0x347a160c065003e 0x922168c08100da 0xfc438d83a50de6 0xdbc5d688211116))) (q (q (w 0xb0413e86d10016 0x1514720817f0a5e 0x7c2c3806b14f2 0x22bc5d182d08583) (w 0x8440df82c105ae 0x137c6bc824508ee 0x237c17287e3028a 0x1d1c14e80070a5e)) (q (w 0x19403582a904fa 0xa7425d801f0b0e 0xb92160c065003e 0x50c4d98a110516) (w 0xb0430086070c12 0x19414e806b000e 0x169c45742c1803e 0x14bc0a2823311aa)))) (q (q (q (w 0x161c03282a904fa 0x1c6c44988171112 0x7c00582c10dee 0x7a2119c6d100d6) (w 0xd7c15c82f9082a 0x1a243238d950ea2 0x17fc225824309b2 0x1b043958b71051e)) (q (w 0xfec3c5860f0d7a 0x50c64d8c3f00aa 0x222c52682330cda 0x1c00587190e36) (w 0xfac13e829d0da2 0x161c387806500d6 0xb0437b8303003e 0x181c0a1821e80ab))) (q (q (w 0x7c00380550c02 0x92202ac3f700d6 0x23820c7c6f3031e 0x2dc3358203001e) (w 0x91c0c7871b1116 0x161c13e86d10016 0x7c2908055116e 0xd14475400f8a5e)) (q (w 0x213411e828b074a 0x1bdc38d88e111da 0x1c005852f001e 0x1ac032829d0da2) (w 0x148402a88b70b0e 0xa7425d400f803e 0x213205bc01f00ca 0x181c64589c90516))))) (q (q (q (q (w 0x22dc2c380b7001e 0xa7400f852100aa 0x3e035800700ca 0x7e0ed82650089) (w 0x50a02ac101037d 0xc7a032c00704ce 0xdbc5da406b845a 0x4062228db2816f)) (q (w 0x18f431c85ab0c75 0x63e08488d48287 0x27c38e859907bd 0x1c0ce810909a2) (w 0x301c7b487d6813f 0x8b613488f2843f 0x386a119c2cf06c1 0x14b4479423d87ce))) (q (q (w 0x4ec2c881d4848f 0x4ee003827914ae 0x135432d8b0505c1 0x90c1ec83d31dbe) (w 0x14646fa8d37063e 0x45c08486b10d66 0xf9c384811104d2 0x14b447a4117800e)) (q (w 0x7246f98d1283ab 0x9f62c982428493 0x1ca43848f850719 0xb060fa8b52851f) (w 0x15341238f9503a9 0xcdc19c88ea83ab 0xb462b486d906de 0x1f8c16f811517d1)))) (q (q (q (w 0x4a46c18211037e 0x67412180871abe 0x34dc00384e3013e 0x18b438481110212) (w 0x27e0ea802a810f 0x4563ca8ecf05a1 0x22ca094c81d07e1 0x4a20cec8d5118e)) (q (w 0x6741d98bb30d36 0x1e5439681150392 0x4562b4836f0dbe 0x23dc06b84fd0491) (w 0x5fc08a8a251436 0x39142d68ab70b6e 0x103412184d9049e 0x15142848cfd15da))) (q (q (w 0xce208ac36f0222 0x1b7c476892f01ae 0x3e5408a865c833b 0x248208ac09f03aa) (w 0x1be409483af0766 0xdbc3ca872d033a 0x1c0458e8e5a833b 0x23dc5128939137a)) (q (w 0x16dc2b4817f033a 0x136472285ad156e 0x1034394824304d2 0xdbc08883e715da) (w 0x2b9427d84c2833b 0xb4645688a90f6e 0x197404f81150339 0x27e0ea85451f2a)))))) (q (q (q (q (q (w 0x95c33e8ab5041d 0x1d8445282390e7a 0x90c32b84d902be 0x4ec370811115da) (w 0x151432e80071982 0x34ea08ac02b07d6 0x33f4486862d0592 0x24642a9813b86de)) (q (w 0x2ce449f81150aa6 0x197208ac5450056 0x3ea107c115047a 0x9a42dc890105a2) (w 0xf9c67e8729121a 0x1cb4088890f0df2 0x151459c85531232 0x7540158115041e))) (q (q (w 0xebc7bb402b813e 0x10b450b409f9dce 0xaa42518a910392 0xd7c18588cd028e) (w 0x158c32b84d9049e 0x24d405a894d0766 0x35c4468cc115da 0xccc11440fb91e6)) (q (w 0x25342b186570712 0x4560038cc115da 0x282c2a280fb81f6 0x37b20a3c02b03aa) (w 0x282c2a2820f8342 0x2882114c02b03aa 0x199412f8c070806 0x296c5688c7705ce)))) (q (q (q (w 0x15a440f88210d36 0x6ec721823300c6 0x24d405a8a890766 0x35c36f89e70452) (w 0x151c1b7876b11e6 0x51c51987950aa2 0x51451a40638056 0xac0ea8a0b00c6)) (q (w 0x39a435a812c80c7 0x1364070414789de 0xcea0ddc30b0b62 0xb8a114ca330db2) (w 0x35d45fa423397ca 0x29ec18c831f0a22 0xfb211cc0e10cae 0x207c173811b0432))) (q (q (w 0x20545248ad10f92 0x26e455680ef101e 0xaec0dd81ad0472 0x24d40af82330766) (w 0x38451a836d00fe 0x23cc06885690452 0xfac2c38589122a 0xa5411781b68433)) (q (w 0x229410c81bb035a 0x8a426c865702be 0x16142c3858901c2 0x23cc06883eb0ad2) (w 0x2bb412141bb922a 0x8a657e8cc10433 0x245411485531465 0x75450580630376))))) (q (q (q (q (w 0xcba015c5450056 0x18e284802b0e8e 0xfc4e2854d13a1 0x70a031c02b00c6) (w 0x9bc68d41c386f2 0x91c50541d584b2 0x26e2031c063045f 0x1f5a017c005005e)) (q (w 0x154c53442338af6 0x28cc2a284df0b6e 0x18c01589cf005e 0x8f62a989028473) (w 0x203a123c03f0471 0x269c55684f715ca 0x1be41f3872904d2 0x88a12cc1111392))) (q (q (w 0x1a0c14e86470476 0x388a11dc1c9179e 0xc9412fcdc90a22 0x19f41498297051a) (w 0x18b44c986b30476 0x181403089a701ae 0x93c45d82590036 0x3e5402f823d0e5a)) (q (w 0x271c49186dd0b72 0x91c4e988e11392 0x90c26c85ad0b12 0x2ce467e8aed081a) (w 0x18c11c81110e12 0x38da00dc02b0a8a 0x5d2015c6d9162e 0x1b64724405f80de)))) (q (q (q (w 0x1954426406386de 0x188c5df868d151e 0x37ac71b4175800e 0x253211cc37b01a2) (w 0x90a0a3ca63028e 0xf1211eca631cd2 0x1c12b4247800e 0x966003839c84af)) (q (w 0x25c2168c0070ddd 0x1c3a542e1800e 0xbe60038c7e85c7 0x3442186c0070fa9) (w 0x1c6364317800e 0xc960038d7a8633 0x2322193c0070c19 0x1c76f4337800e))) (q (q (w 0xcee0038efe8673 0x20ba19fc0070fb9 0x1c1534341800e 0xd160038494854f) (w 0x23fa083c007020d 0x1c1784355800e 0xd6e00383d685e3 0x339a1b0c0071099)) (q (w 0x1c2e04379800e 0x58600381608713 0xf421c6c0070be5 0x1c172438f800e) (w 0xe46003898c85cb 0xdfa0b5c00702d5 0x1c54e437f800e 0x7ae00381ea872b)))))))) (q (q (q (q (q (w 0x2b0a104c0070411 0x1c1614399800e 0xe760038de48587 0x1620a5c0070295) (w 0x1c0064059800e 0x6be00381ae801b 0x44a199c0070665 0x1c0464113800e)) (q (w 0x6ce00381b2811b 0x9d209cc0070271 0x1840c34007800e 0x8e60778238830f) (w 0xb3451a872d1439 0xbc51989b90012 0x10ac0d489150c8e 0x137c12e80911b92))) (q (q (w 0x3022004c22f139e 0x6fc037823f19f6 0xe8c1c7423f8122 0x12c11f81330206) (w 0x10ac0d4800904de 0x97426f80911b92 0x2611789cf005e 0x5dc1de857b0125)) (q (w 0x48c03b807b02de 0x5040e1804f0eae 0x2b4452687db027e 0x46c3e287c30fa6) (w 0x1cb41bd80d10db2 0x1c045428ba88097 0x12a03bc0ef02d2 0x8f446680e700c2)))) (q (q (q (w 0x36dc21586530356 0x279c513801b0ed6 0x1c5c2df818109be 0x288403b89b9054e) (w 0x245528935056e 0x23cc4e7802f1466 0x5d2025c623045e 0x12c51a82e5057a)) (q (w 0xadc51080771372 0x240178a3311e6 0x8bc552893509be 0x34d4510404b939e) (w 0x60411c807700b6 0x301c0108e8a80ef 0x344c30285b90df2 0x16dc203838e8043))) (q (q (w 0x2a0c6e48bf50746 0x111430b84431ada 0x192c32480211442 0x6c39687570c8e) (w 0x137c36c89e7144e 0xbc519891506f6 0x39c0c3407b942e 0x6ac35f88cd14b2)) (q (w 0x28d42c38e4117f6 0x47c03b89b900f6 0x4fc0a083290242 0x21743e487b51146) (w 0x201c40487b715de 0x285c0e48edb1002 0x24541bd81810096 0x240178a330036))))) (q (q (q (q (w 0x273c552893509be 0x26479822f01ae 0x24025c1a914d5 0x23a004c22f139e) (w 0xe423485d909c2 0x994037843103ba 0x21d43618d208073 0x2fd47a0823d0376)) (q (w 0x8bc0048717054e 0x8bc07182650072 0x26e41d7898e80f7 0x1b7c6f4807b053a) (w 0x1fc48a88f301ae 0x8bc12a8a350012 0x6dc18b843880f7 0xe54541408f9982))) (q (q (w 0x6b42c480d194f2 0xc2c03d808f052a 0x241f584df0122 0x34bc1c6407b845e) (w 0x18c58c89b90382 0x2400d872d0f2a 0x137c47980d70dbe 0x1c041a84169845e)) (q (w 0x5ac4dc89350986 0x5a451a83c305ca 0x38c15b80391442 0x24426f8a3306da) (w 0x35c48a807f00f6 0xe600488f3045e 0x4245f4806b1811 0x24d416584250e2e)))) (q (q (q (w 0xea407289b9074a 0x1e540318b2b1eb6 0x28cc1b686df0e5a 0x245403f807b0122) (w 0x6c00488f3045e 0xefc126823e80c7 0x396c49a8eb905f2 0x130c38088011492)) (q (w 0x28cc1f589b9067a 0x19451085870e1e 0x28d459c8a83088e 0x137c048803900c6) (w 0x2447980d700f6 0xc5402f406b845e 0x3bf40df823f047a 0x1ac17287e3049a))) (w 0x161c59c8a83088e 0xe40318a350e1e 0xe611784df0122 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4828285579661823975140173680510308718370553877),(2,139103321989175),(3,1148557008570081332),(4,1117010913141456949),(5,1056889),(6,1148557009576796375),(7,2089081),(8,1013416027352383512),(9,8744801627218558124072),(10,7261652348468857451956025294110743),(13,118205553811509),(15,8449401510561984184360),(16,2194800016948243749528542301667804039878089432747946950669),(17,314474552821352054828417941533),(18,100609676443681),(19,123708011634809),(20,139104194699489),(21,316950433490340225675774304276),(22,1835104),(23,1139547060267655288),(24,515042602433362833698198765704),(25,139104932773974),(28,9150553420249782722600),(31,2040001),(32,2576175539736011313429877187059736),(33,14362091544),(34,8560081975006121230376),(35,7261909810680282510471119617310798),(36,860288142531305496),(37,9150598488686549246072),(38,8449437548705657290792),(39,11363757363134139375636),(40,113262516691087),(42,968361341193601156),(43,571996610760657136103563141303),(44,77078097834450904772182199),(47,8560081978854546120744),(50,1148544913673740328),(52,9195020328),(55,9195003944),(56,9731907624),(57,8194861038366854468184529692860454),(59,337595835207008394208924662637117760053273),(60,968354193227153461),(63,1116978477548445729),(66,1148554810553204776),(67,75263565195208514753142825),(69,123155906043937),(70,4990047223805073543605530114949160),(71,1139538264174813360),(72,1908776),(73,389300641935207681905832873525591345864708),(74,38365811920806453636391324482660539411576364630033),(75,981897982155620454),(76,8486254462465070981161),(77,86871888109601),(78,1013432526336262303),(79,38387195094807876370505757),(80,76472860093818705877041176),(81,940927521831035346569444827156),(84,1139511322648936488),(86,123154966519841),(87,9187491964739139117108),(89,16644833304),(90,1116979577060073505),(91,864776898751209525),(92,628943666141040031076030201988),(93,15034138710),(95,945824880326294207710267711535),(96,1148541614467227795),(98,127008962437172),(99,123159664312345),(102,96718788228421267012968465),(104,76473118406819921530642640),(105,9408947476363593891999),(106,968374534258720808),(110,86321663205428),(111,86321663090740),(112,9150598493086072537208),(114,316950433268979301189977284637),(117,127008962355252),(118,14647012049144898576388),(120,963870386418819095),(121,316950433490394291414176800813),(122,14362271799),(125,42041865961419186626155052172545892405),(126,933441852381119221437078872105),(127,3434459052926356048874098329712725972570243076),(128,127008023118020),(130,8458527414477184743151793571536937),(131,1040453574142976132),(135,118211392823431),(136,2040039),(137,9076667382909312073768),(138,626472621581244269403145437224),(139,9372067503961449685032),(140,2596462902913983726134355124682784),(147,4686035980413466705949),(148,2596462902913983654076761086853152),(150,9224385467181551575197),(151,7748474770410060284051),(152,1071980420802404494),(153,1013428127350055059),(154,140203236507863),(156,1148557007630352436),(157,338958626351740500833819459916058350288916),(161,14093889002892570574913),(162,140202833797277),(163,614086269495920712681845342328),(164,114852675792889671651434541),(165,1148557009710850100),(166,4722911477805097984068),(167,8560158546095391252520),(173,1013398437380734992),(174,38388006981236198278955037),(175,139103322087612),(176,70126220901799928511520900),(177,70125999572398986744700968),(181,140202162356383),(182,125908712226949),(183,4021840609816753848364),(184,96718788228417419192033305),(185,316951037953304099828477124655),(187,32946918338680239438708780),(189,38388007003782237519675452),(193,314474552784620701765276704800),(195,84626320145663420233056273),(199,968374535332282392),(204,8449622213886458642565),(205,126035239624317292520054804),(206,5050877130825797242576735228567592),(207,38690238463192239662604317),(210,37783396443433098956677168),(215,77077581158981455400271924),(216,314474552710676099483480530992),(217,9408979023553499947060),(218,21270224100671354094183299529998286870),(220,574473698252265859756737200168),(221,5030594722129024665530321462632501),(222,316951037916437633276406325289),(223,9798992004),(226,89464348029149190027550728),(231,76776124629472774680723577),(232,9002857887516893413428),(233,95118829191208),(234,869298094457872424),(235,16980295766),(236,90718635196456),(237,125905154768936),(239,95118829854772),(240,125905692565556),(241,8560320682279919001733),(242,73752924452052735045443636),(243,5132024103121443125865275728502825),(244,1026915284114505769),(245,71335220530913249177690252),(249,6287839163020111044943508718927876),(251,89464348038143194538647559),(253,9408879915220947337256),(254,100617059360808),(255,96218475716648),(256,127005338427432),(257,1148541614467678398),(258,127005875298344),(259,127004801294376),(260,76473118375285377283366964),(261,76473634987712128990503090),(262,269902968788186869195566759985),(263,1013430876867125405),(264,1035923583015108649),(265,1035927981531652230),(266,864792845494951977),(268,1013430877068910796),(271,34894779011849069888095872348997663481071233499167),(274,4787163702715595939796693677932606),(275,1108012517094187048),(276,1139534415682830551),(277,1121530463204860088),(278,833266544430874648),(279,16644833400),(280,1031427681042202664),(281,21103644603739337658778825546034151455),(282,4219176990841382905791989645017120),(283,8560118009300832780328),(285,39549238908674312034777719942638895112),(286,1108009217821343894),(287,8301863592267556634664),(288,2596462902913688375564443291197465),(289,14631420108),(291,140200686117036),(292,31133566403657354145243156),(293,11363649245956354228265),(294,11879686184),(295,123708816728209),(296,139103322218702),(297,139102986395700),(298,140204712927447),(299,12483674284),(300,139100905914525),(301,8228216243504421150853),(302,12953460776),(303,574473095302173735513813811351),(304,74357940935341591244529716),(306,15638241320),(307,15638257704),(308,136901614297128),(309,1035923033259294761),(310,106115288719412),(313,106115287646248),(315,586846449257846766231025156228),(316,140204712845519),(317,869298094524981408),(318,1004420928229703839),(319,123709823656081),(320,21104030033899525819814915468903825468),(322,1044961021591396497),(323,38388007003775639375847484),(325,125909182316717),(327,77078245493993330127331511),(330,11879456808),(332,131402243891334),(333,1108009217821393103),(336,14610298719827592028177),(339,1044958823038181559),(342,11879702568),(343,101717106917416),(344,136901613223976),(347,127008962781399),(348,1116998273120780329),(349,1116998273119723561),(352,93696436957034982704324649),(353,7932969247040047595572),(354,519972726879302066632230407426301267116063),(355,1835129),(356,93398079867860048513867829),(360,103915527053364),(363,12282388532),(364,12550823988),(365,12013690932),(366,93997819861729392307134505),(368,106115557081140),(369,139100905914420),(370,1148541614467506348),(371,1387141674136010772),(372,11363649248705133297709),(373,2596457949942945193948532865024032),(374,139104865665144),(375,136905774579798),(376,1031430430359216180),(377,103916265185332),(378,62642465764267981188646744037108670486),(379,846777896022474804),(380,9408947485157673500831),(381,9002857885867223187508),(382,1044962122244219016),(383,9002857882567748780084),(384,828757449729155124),(386,1396149973036613654),(389,76473708689113982856069240),(390,1148557007630098484),(391,888879335660382870523494055958),(393,76775497444674020832813096),(395,119861197504711),(396,9408839377876499710124),(397,5030621959530304079452301425893496),(401,8781713154505847472168),(402,1040453574142902404),(403,8301904129064263073949),(405,136901614297140),(406,8053940288),(407,136897519861824),(408,7121298999746991915048),(409,12483698728),(410,136902151184436),(411,76473819184913245789143092),(412,105015642783903),(413,1013416031379972253),(415,106115154313268),(416,139102986289204),(417,2596435651003786448242712707850260),(418,968382234062151812),(419,85837127659288651670724628),(420,1099008066954502340),(421,130870721258093759498174490),(422,1044961022799355956),(423,609136624958968042222938685480),(425,8560329705974398378119),(426,127557309030589),(427,16980295704),(428,62644372528648775822812339073657937951),(429,140200551743647),(430,1121531562514907176),(432,1148539965200146604),(436,114852675792886372512522269),(437,1015895),(443,1117016415599517720),(444,140202632208556),(446,106115556941876),(447,1013416031379775540),(448,1148548761964437702),(449,37783396506504934417932317),(450,103916399468596),(451,139100906020916),(452,8560257638482608054404),(453,106115557072948),(454,70125999540869944216838276),(456,140203236532417),(457,14020592919508079575100),(458,1139534415615680711),(459,1139538264443027620),(460,118210855846020),(461,139100905775156),(462,140201625485471),(463,74357424376962981458985127),(467,316950433342644675346402902038),(468,38690238463154855931519001),(469,76473007694820935024934952),(474,127008694264015),(476,1148554810553278516),(479,1108007568553533587),(480,16710631448),(481,125908041441320),(483,1040457423104163864),(484,8301971695152227655704),(486,108203214782563847118823494),(497,76776087749503674897670348),(499,16712015912),(506,96718788498638893922623505),(508,15369609352),(509,140204176163038),(511,123709756670112),(512,1135037413527888044),(513,130857387671767),(519,1139534414742790289),(520,869295894293446696),(521,1491011),(522,9002857885867223064628),(524,1148544913673560104),(527,1013429777355866272),(533,1067476821175042208),(537,1878069770399211546),(538,125358017388676),(541,53174292464889943454401953011927097376),(542,127243796441494256620445766),(548,127008022847654),(552,1035945575865442438),(553,71939794170730649237241908),(565,15053020595190753755202),(571,1135030815585591452),(574,9335115471769801638038),(577,316950433490394291414177030221),(578,115463853331053361089617967),(580,114852675792889672658165829),(581,4095636603756207259692),(592,138554371768461),(595,519972726879294638690464212009996689719340),(596,17046683769),(599,16913186940),(600,833201118925619224),(607,314474552489432272435614580767),(609,11363757335096324431892),(617,15532775520806256164884),(627,886439425257561279649062641747),(630,139102919041076),(634,21270224085808818997929907575645929492),(650,122060220711062),(653,140202162249863),(665,136903559790678),(667,126035018123768025208995866),(670,3800484172986658922516),(672,2596462901098639416655118619508756),(689,139101979771037),(694,1044958823239434373),(695,107598714970261185723138084),(699,7933050311282644934790),(700,1035894441795461144),(720,5152289178844166531911731698573469),(722,963857185367072791),(725,115457138711704186097508407),(727,1013430326641549469),(734,15436906723),(741,75566940623003356736667826),(746,134155788370125),(748,1062977070777794724),(750,74356870862036485904154783),(751,140203706269907),(759,17047683198),(763,51512290927688938728386912515430735925),(764,13208364209366676987945),(773,140202833338525),(778,7896071240446439505981),(781,16712114228),(782,16980549684),(783,16443547700),(793,134698496884788),(797,7181353014),(799,1099008066954502308),(800,2150098845719447346883892655210500),(801,15034138648),(802,2150190453584401461496005454520324),(807,1639378441399271468),(814,138555176222816),(816,2072663),(817,1135037413527748780),(830,1144045712428351662),(834,122060220711091),(839,21104030009141631691574042389962506284),(840,316950433490380760820528521248),(842,4523294292652238978202860016558118),(849,127008962699471),(915,869295894763405364),(916,16712007864),(919,1148524020133707828),(922,115457138711701986000461855),(925,628943060866374409724466938029),(930,1139511872674177076),(940,5030641753271088278661519348006964),(946,127557308047369),(953,9076626847213594787892),(957,4685968444011913281567),(958,74961333785319406343454750),(965,140203706269886),(966,115457138711705833821421599),(969,968361341596360756),(972,7647018130938571280943393435738153),(975,9076667383459068690484),(976,1751936540138848260),(977,11437553313091718209561),(978,1744450650623841049373604325670916),(979,1787965337157812228),(981,13134550210374361489413),(982,1823994134176776196),(983,14362288152),(984,136903627644980),(985,7932969250889076490292),(986,3514653),(987,3547445),(989,16644751384),(990,3350797),(995,3449113),(996,3514649),(997,3547417),(998,8377402724799867251619418779992086),(999,3318043),(1001,3416349),(1003,262470492037476332793191841836),(1004,3547421),(1005,3383583),(1007,136353804714048),(1009,122060220588179),(1010,11363649242107862130708),(1012,7121289989798959112244),(1013,3449129),(1014,3481897),(1015,3547433),(1016,1769972931565568044),(1017,1035953266741813272),(1018,1783483730447679532),(1019,14942340130748496445506),(1020,1819512527466643500),(1021,15089999660526313381934),(1022,127008492937426),(1025,136904768413748),(1035,3547447),(1037,1108003719927292039),(1043,3547457),(1044,68010010372108977739907124),(1050,130568490055422470280331314),(1054,4686035998006323879967),(1060,96718788372538105631416337),(1063,968375087236694163),(1064,3514721),(1066,1071986468787331217),(1067,8449437545957482864692),(1068,3416421),(1070,3481957),(1072,31133566412661804285370376),(1075,3481959),(1086,124826092412252981700476978),(1091,126035239624321692378554397),(1094,1139534415212568733),(1109,2596462902913688551228468728619046),(1115,14362001472),(1119,126034354072493372836585513),(1122,14362787894),(1131,1013406683718885509),(1134,1013431426018943109),(1138,314473344264642967556124311583),(1160,1044958821964054664),(1176,9408961001457536655543),(1177,77078356052838589326934068),(1183,10469416981),(1185,671110015247155224),(1190,1117012568181407864),(1196,96718788228420167501291537),(1197,16643981399),(1199,139103590383803),(1200,96718788228421267012952081),(1201,125909181988997),(1202,2596309380212900444244322900164625),(1204,14020097521899533074524),(1212,9002857885865813893172),(1218,314473344264642967556124303389),(1224,9408979024649319809076),(1225,16712106199),(1227,38388007003775639509983263),(1229,16912449657),(1231,4686036011203080994878),(1236,1044961022799028276),(1248,16711606324),(1254,1148524020133584948),(1259,2596448046424512667958534558154784),(1261,314473344264642967556929617951),(1264,139104932593728),(1265,136904567349432),(1270,2251609938311388875172779078991902),(1271,7932955736241568268438),(1272,2596448045819606860650316225044509),(1277,34894779011852227108851717953745211829852907749406),(1284,71335072956955161271705745),(1294,4612235516959112183837),(1300,13208422760010325221414),(1302,1787965339506745350),(1308,93998705134287252797775901),(1312,115457138711705835902058558),(1316,3383607),(1317,14093884498192760234015),(1318,3416445),(1319,7564052382712138514580),(1325,3383679),(1329,123709488226454),(1331,9002853371271070253108),(1333,9150598488684334653560),(1334,2576175535806817837663254319800352),(1337,8302034746649542385821),(1340,15101313244),(1345,1044960472708284614),(1353,127008023134358),(1359,122060220391559),(1361,123709487833245),(1362,123709488111775),(1364,2629943),(1365,2039992),(1366,11437553313092724842521),(1367,11602063193991935350354824634216382410221104119837),(1369,11806488233050628382752),(1371,1013424279126270109),(1373,17114800357),(1374,9408974512256620175567),(1376,68627683121558699099494753616242483238),(1378,113945095885355379990126633),(1379,139103724937380),(1380,16711868468),(1384,3416373),(1387,114852675792886372512571451),(1390,4686036011203483729982),(1393,138544975421464),(1394,126035018231857714196570165),(1397,61964717119177838510112915),(1398,123709823836367),(1399,3383655),(1401,115457138711701986202050622),(1402,1139541563179573456),(1403,8191322743814277611670),(1406,139103322226893),(1408,287228385649131817761157406740),(1411,9298230997419579539653),(1412,136352327270425),(1413,139653412757623),(1420,2596457951153752716569418014162964),(1421,124826313813702166018711590),(1426,1121498015665127448),(1427,136903559659584),(1428,2596462902913688551228468929945641),(1429,314474553190408538990710325280),(1434,16711983287),(1436,140202833838295),(1437,86867928686625),(1439,316951037953259041289128001574),(1449,11437553318590417379366),(1465,2596457951153752788629761435336736),(1467,8117414155484147056661),(1478,1139538264443338916),(1482,11437553318590417354790),(1489,9408807852129016660127),(1492,93696104915636158239940630),(1494,1032480683002375749970774368297),(1500,1108009218089869447),(1512,136905708437688),(1514,85772041625732),(1520,316951037510577737357691641897),(1524,7932955736241568268447),(1528,1108003719121903763),(1529,118210789040275),(1530,9150553435095270719608),(1531,68010194790013415992754316),(1533,9408965501208202059959),(1539,314470321470415540720478142508),(1540,127558449922184),(1544,108205022599515166275854434),(1548,38387195256942960648298537),(1549,2535603289261842429467073706270749),(1553,123708950970527),(1554,1013428127618302111),(1555,123709488226464),(1568,130857253478576),(1573,114852675792889672658026525),(1576,9076874545743393079471),(1579,108203214782563847118823462),(1581,1148541614467727510),(1584,114852638899398225093468220),(1595,115457138711705835902189630),(1596,9297978754048064987190),(1603,2150190453584585897409895756611588),(1619,140202162667727),(1632,139103322202327),(1635,115457138711704186634248239),(1636,9150242661430939549736),(1638,93091014645392451370721300),(1650,107598678076773038438522948),(1657,139104932896983),(1662,16711983319),(1667,118203875909655),(1671,1040449725315408017),(1673,13134545706772720951337),(1681,118211594346631),(1682,1044958821762605192),(1684,9150553435095270621214),(1685,74961333834901890245099640),(1686,124826313813702166018711574),(1687,15369609380),(1689,96718788228420167501340689),(1696,13245293703768039637030),(1698,7748454942595938259461342417895486),(1700,11474018942780788867080),(1705,70126220933327874010955926),(1709,2596440602764017399259205999001622),(1711,127557107327109),(1713,1044953325009772679),(1717,127557309087877),(1718,1044960471835836614),(1719,2596403464562838815329111993745430),(1724,122060220588167),(1730,1148555360443162783),(1731,140204444647656),(1732,127557308579911),(1736,316950431387276289435437924384),(1737,11437274089914821238809),(1741,62871669679760696973426833),(1742,871548476862227120909902413841),(1743,85768417058849),(1745,127008694264004),(1746,139105000005852),(1748,15827828883382608625684),(1751,16711983288),(1758,140204713124072),(1760,8301899612812734611484),(1764,129757943177392),(1765,15101313184),(1767,16712122597),(1774,114852638899398225093468189),(1776,1044962122244219013),(1780,139103590686896),(1782,1013430876867133599),(1787,17114800372),(1790,11437553318590417379350),(1792,1148541613997547665),(1794,14093884498192558989367),(1799,136353803845657),(1803,1013431975707672733),(1804,136905574121687),(1807,11363757335096324431897),(1809,1067480670338154694),(1812,74356059178275094828253334),(1816,127557308817541),(1822,123709487833223),(1824,140202833797280),(1825,96718788507646094452449305),(1828,314474553190408538990576066592),(1829,8818588628804915822788),(1835,122060220211335),(1837,93696104744499372399779865),(1841,9187491976835109413023),(1842,119860593524760),(1845,13208945173718607781929),(1847,127008694296791),(1855,96718751587136349269131295),(1857,9408695262138332397718),(1860,16643792920),(1866,11437445230550093045801),(1867,93695551328666361425813529),(1879,1135037413527691436),(1883,136349911810069),(1884,140202632143007),(1885,107598678076772488547999780),(1890,114852675792881974466060341),(1905,77078245480481431196590214),(1906,11363649245956488470569),(1918,127557107581101),(1922,1144019320927789214),(1924,9150598491985956544632),(1926,1062963875161702575),(1927,15100805215),(1929,864796144030818462),(1931,1013431976714281105),(1935,15100272673),(1936,17046683735),(1939,140204444549349),(1945,309517049787010571166598676524),(1949,11437373174605322559519),(1951,85770296336408),(1952,9335169517714511872120),(1955,14130777965446639697951),(1964,84626320150167019860426769),(1965,314474553190408538990575878175),(1968,96718788507646093580116000),(1971,484600642772778244577280720165219971964964),(1974,316951036920110767672687640608),(1981,1835095),(1983,127557309071495),(1984,314474553190408538988696821789),(1985,14631444613),(1988,38388006981236196735442973),(1994,16980582615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756145 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe411785610229 0x3c24107893480c7 0x26e441382a71c86 0x31843ca802b1146) (w 0x18c519836f0e5a 0xe40488145146a 0x35c36f80090036 0x26e201cc8f3045e)) (q (w 0xa3404f867d054e 0x188c15b8af51442 0x245401c80091bd2 0x8bc12a8a3509be) (w 0x185c2c48d5280c7 0x24d40f680e7088a 0x396c5a98dfd1442 0x244798c190dfa))) (q (q (w 0x1f2035c039045e 0x1e843de80bd1eb2 0x98c327886f10e6 0x7dc75d84270852) (w 0x180430b8a211a26 0x72406b86df13ce 0x3d040dd8a7880f7 0x1ac4dc807b054e)) (q (w 0x1f243da813f0282 0x202452487ed10ba 0x285c6668801100e 0x1d1c12a8a3500c6) (w 0x23cc11780d70036 0x24541b6807f0072 0x1c5c2ee40638012 0x26e41d289350596)))) (q (q (q (w 0x8c5958f5b0752 0x289c00d872d0f2a 0xe415d86df11e6 0x24541b6807f07d6) (w 0x8e0318a330012 0x2ea40df80e70331 0x24d4524851b077e 0x130c38080771002)) (q (w 0xe447980d70012 0x161c51984df122a 0x28d4387806308ee 0x8bc15b8a210046) (w 0x6fc21881e280d7 0xb946bc87e30516 0x161c311806b1372 0x1ae1178023146a))) (q (q (w 0x16c03bc2bf0161 0x42408d81ad014a 0x84403a8af701ce 0xb946bc8141048a) (w 0x20244dc87c90f6a 0x285c5108ccd0a7a 0x390423b806b026a 0x18c0118a350b0e)) (q (w 0x245403f836d09be 0x23cc11780d70036 0x241f580390576 0x242b080fa8047) (w 0x8bc0118145146a 0x29cc08481468073 0x209c72189350b12 0x1e5401588a31372))))) (q (q (q (q (w 0x28cc1b7872d18c2 0x137c0a28a350072 0x2436f80d70046 0x2600d88f3045e) (w 0x82011c2cd0fc9 0x98c0918121023e 0x1ed475d813f0282 0x20242138aef10ba)) (q (w 0xb9c1248801100e 0x860e486df01b2 0xae07c80f70f4d 0x21445798d9d043d) (w 0x207c412866714b6 0x1be415480cd0ef6 0xe61d98571031a 0x3492031c26906b9))) (q (q (w 0x9ac190406b80e2 0x333446940759c52 0x16c6a4407b927e 0x370460480ef155a) (w 0x12641668a1d02fe 0xc4c4d386470856 0x1424197872d04d2 0x3e541f184df13a6)) (q (w 0x2aac088862d19fa 0x1ac414d803f01ae 0x8203ec7091326 0x26fc48180b70302) (w 0xa3412f89ee8043 0x8ec33e8293052e 0x157c45d8a7900c2 0x398c4918021049e)))) (q (q (q (w 0xa6c03e82150c0a 0x1acc4e383e301ae 0x264c67e8aab0d62 0x274c29689c509be) (w 0x1424196832f1392 0x3e5438481110036 0x86004803f0c5a 0xf8c24e829b0625)) (q (w 0x33f42c485ad0d62 0x1c2408884df1326 0x6b203ec62d1f2a 0x127424c819d00d6) (w 0xf8c14d83130856 0x264c67e807d0d62 0x14b432e802d09be 0x18b47ca87090222))) (q (q (w 0x333409d409f807e 0x22cc496824f01ae 0x228c41389591c86 0x18b43ca8c610592) (w 0x2de67e836f0db2 0x191c111829d1b91 0x21746048ebb00b6 0x92440384250fda)) (q (w 0x72430280d705ce 0x398c05b8a251436 0x2aac35883e3042a 0xdbc016899319fa) (w 0x27c296865d0db2 0x3e54088801b0042 0x86004803f0c5a 0x5040e3848d01fd)))))) (q (q (q (q (q (w 0x234c173804f01ca 0x22bc043893f1b3e 0x10446f81171092 0x23bc284883d11aa) (w 0x228c3ec87b7104e 0x1d4c44c8a5b017e 0x1be4396836f0db2 0x3e5447a88f70f2a)) (q (w 0xfc470811111da 0x1f473182148083 0x264c3588aab007e 0x3d6c78f8a40809f) (w 0x23a402788d50766 0x1d4c44c8a5b0082 0x1cb43ca86d906de 0x238447b88f50df2))) (q (q (w 0x44400d802111da 0x86004803f1f2a 0x85403c824d00bd 0x361414783bf073e) (w 0x4440b5859b0a36 0x18b4394803f0e12 0x1066fb86b10d5a 0x1c414a803100d5)) (q (w 0x6b410a80511e26 0x39044988c5b0f12 0x1c240a284df0b0e 0x1ab43168729007e) (w 0x1046fb86b1194e 0x13e296802c8063 0x14600480210062 0x7e40e687310ff1)))) (q (q (q (w 0x364407c87ad106a 0x36c27c82eb0002 0xd0c1d68d5b019e 0x63447182cd0e02) (w 0x62dc879d06de 0x357c10883891d05 0x13541d288af0cea 0x90c1f88d330876)) (q (w 0xa3c5d685911042 0x446f822d1a46 0x23ac0c6836f0f3a 0x23bc47688e111ea) (w 0xc402888d511d2 0x1acc3658ca70082 0x3c9c39486ad0d62 0x18b401f80211bee))) (q (q (w 0x44400d85091f2a 0x5f2000c0090e12 0x27f2004c3150132 0x23cc000801b8a46) (w 0x1cfc18887888043 0x9c4009894d008a 0xf0c6e48efd157a 0x1c4426f8091049a)) (q (w 0x244035401386f2 0x1063298a088063 0x29340cd84ff1d89 0x1b642a980e4808b) (w 0x1ae3328c7680a3 0x27fa031c70b00c5 0x1a40df40798066 0xbbc6e7407d80de))))) (q (q (q (q (w 0x4593408793ea 0xc22840998042 0x3bf47258a83086a 0xbe41fd85ad049a) (w 0x1ab455e858f1b0a 0x396c6fb8abb1252 0xb245248a0105de 0x26b407a8e1f1002)) (q (w 0x31c26f8aab04d2 0xcc08883e70132 0x27e000802100f2 0x117c7bf8ee31401) (w 0x92417384250592 0x1c7c4fa86ad0392 0x2aac10a870b1b9e 0xdbc063862d09be))) (q (q (w 0x35c04f809907d6 0x44400089f700f2 0x244423340998042 0x369435e8b8c813f) (w 0x2662918098816f 0x92a05ec2151555 0x1fbc3db81c50c8a 0x21647b388be817f)) (q (w 0x8401f80bc818f 0x31a05ec021166a 0x8431681110002 0x82063c6050392) (w 0x190a067c0990782 0x16aa06bc0010132 0x191c33280451152 0xa7426f8dc90d16)))) (q (q (q (w 0xdac0d8872d0f2a 0x35c394826911be 0x238c08888ed11ee 0x33c000809911ce) (w 0x1682022c02107ce 0x1ec23684710abe 0x137c16488eb07c6 0xdac7bd80bd0c5a)) (q (w 0x8408888f70cc2 0x114000809911ce 0x10946d44045819e 0xfec2618e4b1012) (w 0x182c2c7893f1e7e 0x23ac36e80cf0222 0x36f447a8df71576 0x18b47bd84df09d2))) (q (q (w 0x44738021008a 0xec22840bd8132 0x37243fa8e23145a 0xfb4457829d0546) (w 0xba4398817f034e 0x2b44572881f0792 0x2c044078a49127e 0x2f446a8f3b075a)) (q (w 0x1bfc47788e3059a 0x23b447585b90dba 0x23d41b784e90222 0x3dec55e84df019e) (w 0x36f455d800111ce 0x11401080990c5a 0x117c7bf84508077 0xf343b280be817b))))))) (q (q (q (q (q (q (w 0x199442f80db18ae 0x10945838d130492 0x18140638863017a 0x2af401d88df04d2) (w 0x23d47bd836f09be 0x1b743168dbd0e52 0x23b447788eb0dfe 0x26447388e30222)) (q (w 0x11455d80cf0002 0x8629580018042 0x28ac2d580051395 0x18f431c863b145e) (w 0xedc0ab834a8077 0x2c1b382cf0e6a 0x1bc44448a5b1126 0xc72022c72d0002))) (q (q (w 0x1447a409983fa 0x15fc12140118022 0x31e0078a36817f 0xe5a067c00f141d) (w 0xd4c0df40d784ca 0xd2412881e681b3 0x183c56386510dce 0x351206dc6a30b76)) (q (w 0x2d4c2fb81ed0ad2 0x205c000800b075e 0x38e4448a5b1126 0x2072c00f1401) (w 0xec50340f58a5e 0x3de2b681068077 0x3e6244864919c9 0x8f207dc25d0d15)))) (q (q (q (w 0x3fe08487171c2e 0x42438b8d2f0479 0x171446f81c111d6 0xe0c0cf80511632) (w 0x2c469893f1e7e 0x23dc39686f10da6 0x3d455288e1001e 0x35ac02a40518002)) (q (w 0x37b42ac83170a2a 0x38f402881a114e6 0x3d6a028c4df0b12 0x237c01388e10136) (w 0x2c4698f3f033e 0x235439680010da6 0x60c46f405581ea 0x1f44578bf30316))) (q (q (w 0xa0422282fd00e2 0xecc47788e311da 0x23dc048805111aa 0x41e07a8001001e) (w 0x15442a38045180d 0xa1c4ed871b15ba 0x41c2dc860301e6 0x1bc447186d30016)) (q (w 0x14446a83b30e5a 0x400788f70122 0x28c0bb404581ea 0x13fc2bd8ad1149a) (w 0x4a4410848f0a8e 0x2c73f8b731eb6 0x439686f10da6 0x161405f40a38766))))) (q (q (q (q (w 0x244038816307f2 0x22bc0c580a2817f 0x238c02288eb017e 0x244028805511aa) (w 0x3d4000800f11ee 0x6a461383c8808b 0x15402288e10147 0x400788f700a2)) (q (w 0x11607a84df0122 0xdec47080a311a5 0x3d426f804506de 0x8601088e8808b) (w 0x3d447380f5008a 0x94415388de808b 0x162449f82290a82 0x23dc369800b111a))) (q (q (w 0x23c14e8001001e 0x3c3c27a405581ea 0x1b4c005893f035a 0x23dc47088d50766) (w 0x28e07a8001001e 0x964576815f0485 0x28a079ccc10ac2 0x3cc469836d00aa)) (q (w 0x238414e82ad052a 0x23d40488011011e 0x3d4010405581ea 0x3d4473804500aa) (w 0x42438b823c8043 0x39bc22280f6808b 0x202ac58904ce 0x23da010c0210a42)))) (q (q (q (w 0x1edc08240a3801e 0x182438d88931116 0x3ce00086d30016 0x123c2a3857b0419) (w 0x5ec143899f034a 0x23b446a86070766 0x23ac31182b700a2 0x238c369836f01e6)) (q (w 0x23dc378802111de 0x14600080f5001e 0x235445783b30199 0x1edc03d888d081e) (w 0x182438d8893104e 0x1bc401086d30016 0x407a800f11ee 0xa9c146867c80f7))) (q (q (w 0x37a43118af501e7 0x23d403d88eb01b6 0x9c26f88e100a2 0x4007802101ea) (w 0x2382028c0f511d2 0x38c541849b17ee 0x32c49f835f1ada 0x3b9422286171b46)) (q (w 0x3f43db88ed0046 0x23ac304871b1126 0x8447786d30016 0x400788f70de2) (w 0x2352011c0f509be 0x23841dd807b954a 0x224c40b82c11d2a 0xadc47686070e36)))))) (q (q (q (q (q (w 0x84369800b0046 0x3d400788f70de2 0x23a402888df0002 0x3d400087af01ea) (w 0xf92000c0010a56 0x213c097831f03fa 0x8638b82df09e2 0x982011c5690f31)) (q (w 0xac41ae40518002 0x2da065c7090002 0x2de00081db04ca 0x36e000838712bd) (w 0x38e1ba819514d9 0x364a07aca491581 0x129c70240f79472 0x3f63968f611566))) (q (q (w 0x23da082c48702dd 0x153c07141079576 0x45652487cc81c7 0x181c38d8023133d) (w 0x1a543cc4023875e 0x45e1d7860703ea 0xc1a097c39908cd 0x4ee3508a290ee2)) (q (w 0x6fa0a3c52d1d11 0x1b0c18d415783ca 0x28cc00389fc82c7 0x23d20b4c00106d6) (w 0x51c1b588e719e6 0xac44f1804282df 0x1d3a0bac001028e 0x209c5268f61020a)))) (q (q (q (w 0x292c25f88ad1152 0x153436b88d51676 0xdcc1b2872d0f3a 0x2a7c087827c820b) (w 0x187c2ea89a9037e 0x250c0ab410f8002 0x43c36286c31036 0x16fc1af81050f26)) (q (w 0x41600088d30c3e 0x15a40abc6c30a2d 0xc14702810f01ce 0x22c40b8a5b0f26) (w 0x1d4c72488a31132 0x38c1d788d3020a 0x168c38481070e5a 0x7d42a686d70c4e))) (q (q (w 0x23843ce811111da 0x34a082c001007e 0x17541a6835b073a 0x10a069c0010c3e) (w 0x51c0ba88df020a 0xe140e8404382de 0x14b402141058002 0x1e61b580788087)) (q (w 0x19e033806d037d 0x2dc12884cd0755 0x41e000804311d2 0xc020b7c00103bd) (w 0x417d41758002 0x5ee000833482ef 0xe2a0c1c00104d9 0x417f418d8002))))) (q (q (q (q (w 0x66e00082f6832b 0xb6a0cec00105e5 0x430d419f8002 0x6c6000861c834b) (w 0xb5a0dbc0010c3d 0x416c41bb8002 0x71600083848387 0xe6a0e3c00103c1)) (q (w 0x425841c98002 0x7460008632839b 0xb420eec0011649 0x417041df8002) (w 0x78e000872683c3 0x1d120f2c0010e5d 0x417141e78002 0x7de000875883db))) (q (q (w 0x1df20fcc0010ee5 0x43c9420d8002 0x856000879e841f 0xc3210fc0010f65) (w 0x43f4422d8002 0x8ee00084148473 0x13b2124c00110ad 0x419b424b8002)) (q (w 0x9560008932849f 0xcfa12cc0011285 0x44bc425f8002 0x98e000899084c3) (w 0xd02129c00104a5 0x44e042678002 0x9ae00087b084d3 0xbc2136c0011399)))) (q (q (q (w 0x4062426f8002 0x2be00080ae818b 0x200a138c00108a5 0x407542758002) (w 0x37600080dc81d7 0xdf213ec0010655 0x406f42878002 0xa3e000837e81bf)) (q (w 0x299a14bc0011051 0x4564429b8002 0x82600082088547 0x76a156c0010561) (w 0x413941db8002 0xac600082c284e7 0x762050c0010141 0x401241d98002))) (q (q (w 0xabe00082ae804b 0xee20e9c00103a5 0x40a542bb8002 0x8c600082308297) (w 0xcc2026c0010099 0x40d742bf8002 0x2a600080a8835f 0x44a06ac00101a9)) (q (w 0x409c41138002 0x1e00080068273 0x6ca0fdc00103f5 0x400f41b38002) (w 0x7e08388f48003 0x1b4430381170e35 0x23cc083c7010016 0xd5c0088cfd11c2)))))))) (q (q (q (q (q (q (q (w 0x7c47a804311d2 0xd5c00688f6803f 0x23d402181b711d2 0x1a4233400d803e) (w 0x37c12c80dd0732 0x43c14b401f827a 0x5b2087c6c5033e 0x37b403e81bf0ab2)) (q (w 0x62c46a820f1c7a 0x6541af823502fe 0x7c14d8333021e 0x2fc26f8d2f115e) (w 0x23cc00788f703b6 0x10c47481b71c32 0x84c000401f84ca 0x22bc71e80711b36))) (q (q (w 0xa740bf81930136 0x3cfc1ba81271c92 0x137c697801f11a6 0x76c36b85e1075e) (w 0x3864479800f11ee 0x99402188e9036e 0xa4c6204001801a 0x73412e82370372)) (q (w 0x76c2f0800111c2 0x602188e904ca 0x148447982ad1b5d 0xb2000c00111ce) (w 0x15a44cb401f8086 0x26e303870106b2 0x3d20b6cf470f19 0x1ea07ac1f50e02)))) (q (q (q (w 0x1c6c00788f70136 0x181c36b87010016 0x23844748cfd11e6 0x23cc00788f7020e) (w 0x4021800d19fa 0x6846118e648137 0x366c33e4107825a 0x5fc62088af1846)) (q (w 0x49c724829d0552 0x41c4698f3f06ea 0x1b5c0db84df0baa 0xebc0b688d511ee) (w 0x1ae447b88e10f2a 0x361c0bd86b50d6e 0x17840db8daf0e3e 0x1484479862103ea))) (q (q (w 0x49e0bd828e820f 0x23a404d810711cd 0x600680430002 0x3ac138867104ad) (w 0xd941b9848a801b 0x10e140899f15ba 0x154c1ba81851c91 0x14841e3409b8dae)) (q (w 0x4476811111e6 0xac0f94001803e 0x390c5548e968057 0x1cc1f74107875e) (w 0x27ec4568827102e 0x1fdc23587fb020e 0x7d438086690cce 0x1ce2a88547075e))))) (q (q (q (q (w 0x35c12884cd0411 0x2de13281db016e 0x28cc06bc52f0001 0x5b600f8cfd016e) (w 0x37c06e8cc9025d 0x296c0358322825f 0xfc45b9881f0c8e 0xa6c0ca833306be)) (q (w 0x43c4668197025e 0x6dc26f8d2f017e 0x1cb43ca826503b6 0x14bc1d78cfd0dae) (w 0x7c000816d0e02 0x245403f815c80d7 0x14bc36b806b017f 0x1ae0b68cfd0002))) (q (q (w 0xd5408680c10329 0x80c08781671772 0x34bc6e5823d0ace 0x76c0db8b3909be) (w 0x161c38780b704ca 0x1ac2978a35028a 0x1ae00f8cfd0002 0x95c3298051012d)) (q (w 0x1a8c38982270c7e 0x6dc51085bb01d6 0x1ac297805183b6 0x266a035ccfd0002) (w 0x2c0de86650052 0x79c1468256812f 0x2de06d80291bd2 0x33f415c80971466)))) (q (q (q (w 0x37c0df409787d6 0x194406d800c8183 0x25c2978a211466 0x2dc063400d99fa) (w 0x25c0b48a34812f 0xfac67e82b9001a 0x358c46b81be801b 0xa741548261119a)) (q (w 0x6240838d6f06be 0x92204bc3af01de 0x29cc10781bf021e 0x25c49a85891c7a) (w 0xfac67e82b9036e 0x137c311800d0f2a 0x2de36b80be812f 0x1ac00680d7012e))) (q (q (w 0x25e000801f19fa 0x35c04b82b71441 0x58a04bc01f19fa 0x5ac06981c70caa) (w 0x190205fc6230e1e 0x64090811f00ba 0x50409f811b07da 0x29243e987c9103e)) (q (w 0xeb474b880f102a 0xdd405f893501de 0x245475b807f0a8a 0xadc0a28a791442) (w 0x28d42c38cfd144e 0x1ac006809701ae 0x400f841319fa 0x12bc33081d6801b)))))) (q (q (q (q (q (w 0x1761568aaa8033 0x3406b806b8036 0x35c00d40978002 0x90a069c001001a) (w 0x56c09680db9846 0xfcc74b82a91252 0x2c6c456881f102e 0x7d41d787951c0a)) (q (w 0x16944b288c081bf 0x15a46e581a1034e 0x7d41d7879501be 0xffc04e892881bf) (w 0x137c0bf81891b96 0x24242a98a6c813b 0xfac04e80df0c2a 0x148c4fb409d8a46))) (q (q (w 0x1adc35c85d5013a 0x34c0888dcf0d6a 0x7c0068019036e 0x21a00cc0970002) (w 0x642df801b0a46 0x36000800d01ae 0x3ec0dc8293046d 0x137c00cc27304ba)) (q (w 0x35c4e780510bc2 0x33f400681db04ca 0x341c5624051803e 0x4ec52d8777060a) (w 0x2bbc449881703ea 0x6ac04f40879112 0x61c08d88cd00b6 0x12c48a8eb70302)))) (q (q (q (w 0x3bc3d188150f92 0x2a94510893503ea 0x33f415b862309be 0x344e7800100a2) (w 0x14600f8cfd01ae 0x161c1b082bd0515 0x35c4e78051146a 0x7e006801f19fa)) (q (w 0x3445b85230001 0x14bc46f8001803e 0x360008cfd1372 0x7e0d085af01b5) (w 0x6000800d1189 0x28a2006c65d1465 0x1bf445586a11a82 0x13ac091853680a3))) (q (q (w 0x25e39985750a92 0x238200ac0150229 0x288204ec8f304d6 0x5204fc9c904d6) (w 0x1e4176401595de 0x14cc4fe4079895e 0x33e0678a0a81a7 0xfca06bc0e513f9)) (q (w 0x23ca06dc3ad030a 0x2adc00f40df8146 0x1c5c132808c803f 0x7b40fe836b11ce) (w 0xabc0ed81bb11ea 0x232072c0010462 0x28cc13281ed03fa 0x8c415781db0376))))) (q (q (q (q (w 0x1c5c29780630002 0x1e2046c0e50002 0x1e6072808d0a5e 0x12418f8f5b031d) (w 0xabc0dd88f301be 0x1c5c012823106be 0x9942a982750002 0xabc02680d504b2)) (q (w 0x13603c86d70002 0x1343d7806311e5 0x1bc4b1404d8002 0x18e26f8d2f071a) (w 0x18a03cc52f0099 0x4296802d0c46 0x1e4035804d03b6 0x7f411b404d809a))) (q (q (w 0x2c22031c25d03c2 0x1c5c08988e10196 0x1ae02680010462 0x1743ef82af00c5) (w 0x411881db04ca 0xc7a026c06b009a 0x18e1d283b31a52 0x8ba004c1a30011)) (q (w 0x1c51a406b858e 0x1f8c0df40079466 0x4242c48e3d0332 0x37a431180f280f3) (w 0xa600080c50052 0x266a046c72b0449 0x32e035876b0052 0x1dac06580291465)))) (q (q (q (w 0x73c063402980d6 0x1c01483eb001e 0x188c34340078052 0x3ccc4b4864709be) (w 0xa7c33284ab149a 0x222c1b98365053a 0x275c4728add133e 0x142431d80250e36)) (q (w 0x2c2c00586d70606 0x1340078001018a 0xa61d988e3058e 0x402680c50af1) (w 0x16240ab85d4818f 0xa40c788d5008a 0x31c0008717036e 0x12a2014c52f058e))) (q (q (w 0xa60038029001e 0x10407040c7845e 0x154c48a80419e2e 0x102065c4df0a8a) (w 0x2cac1ba89151e12 0x1c36b80250196 0x188c15384df0052 0x13fc3a740418002)) (q (w 0x39c2ec811b0c8e 0x34bc0df823d0862 0x15a40e087e31af2 0x1f1c52082230197) (w 0x208c52d8a4d0fd6 0xaa41f9881f1042 0x9402088cd00c2 0x1cb43ca86d70e2e))))))) (q (q (q (q (q (q (w 0x31451086f9000e 0x23cc311804d0002 0x1e449a40e58052 0xa9c07280798766) (w 0x31c01480010c46 0x2904065821a81cb 0x296c52687eb0f8e 0x207c41088230bc6)) (q (w 0x18415483f30232 0x1c5c0128041119a 0x1c39687950dae 0x288407286010df2) (w 0x13c0268001018a 0xa9c03c802911e6 0x39430088f3009e 0x6b2003c0290002))) (q (q (w 0x188c26f8e41050a 0x2fc00082e5028a 0x1c51a83eb018e 0x2cd400040078052) (w 0x1eec003c0070053 0x1c70740418052 0x2cd402085230082 0xddc47040078002)) (q (w 0x10600080070166 0xa246204079809e 0xc74085821118a2 0x9bc0c18717042a) (w 0x1e429789cf13fa 0x13400080c50376 0x2026c041000e 0x1e43ef801b004e)))) (q (q (q (w 0x104003804d0a12 0x1bf44dc40018052 0x1b546ee40078de2 0x1062b785ce8053) (w 0x70c082823b03d1 0x5d419c404d8002 0x424107831f037e 0x35415787170376)) (q (w 0x1c5c0dd806280f3 0x2ce139841080c7 0x2ca05fc06903fe 0x1122059c069040e) (w 0x37406040c58402 0x2fc05c84628183 0xc03484470166 0xe000809104ba))) (q (q (w 0x1a340ec829904ed 0x138c0a7868b0006 0x974139809100e2 0xab40d2822a8007) (w 0x1a605d806b07ce 0x23b446980e311bd 0x44429688e111ea 0x120c26340b384fa)) (q (w 0x22c46a84bf0072 0xebc5f086670b72 0x1fec41c837306ca 0x23ac302872d02e6) (w 0xe600088ef0f2a 0x39c21b82dd0609 0x2e60fa85170a26 0x13bc0ca8f831c61))))) (q (q (q (q (w 0x3040df80b90d8e 0x1fda05fc20f153e 0xb5424081250866 0x290459f8e651152) (w 0x2fc2b485990b26 0x1fe43e7803902aa 0x6941af836506e6 0x18b4477813d0e12)) (q (w 0x5cc2dc81f50dfa 0x2f8433386050e5a 0x23b41d788eb0f2a 0x1ac08880690a5a) (w 0x362407a40398002 0x2264107806709c6 0x29b43a9808b015a 0x1cb41d786050072))) (q (q (w 0x23b436d862d0f2a 0x23d40ee88e111d6 0x9f4296841315c6 0x403580690222) (w 0x1ac38481a517a2 0x2ca01cc06b1f2a 0x69401c8bd11f2a 0xfc035870900d2)) (q (w 0x1924557403980d6 0x29b408380511eda 0x1cb436a837516e6 0x7d41d786050f2a) (w 0x2ec01c802c80a3 0xa446940398a3e 0xb2014c00111d6 0x14bc475402d8072)))) (q (q (q (w 0x342034c0010073 0x22e00084df0122 0xccc2c2825104a5 0x285a056c08f0116) (w 0xd1423e40398072 0x185c6f08e231506 0x426f84450202 0x2ee00088ea8167)) (q (w 0x6fc6b6843f11b9 0x6841078a731bda 0x2fe0008e3d09be 0x27d403482a3142d) (w 0x148c05d40698002 0x2c07c406980d2 0x86205dc6030d9e 0x15840e4824b0ac6))) (q (q (w 0x6b4660841e818f 0x1fc43ff82ab014e 0xd7c1b8836302be 0x55406d89f1090a) (w 0x224c40b882707d6 0x31c469888914b6 0x2c37886cf0e36 0x29e016806911ea)) (q (w 0x29c46a85890115 0x1c6c4448a5b0076 0x2c01685a30ed6 0x23d403486cf0de2) (w 0x31454182668117 0x18043f984df088a 0x447a802d0116 0xa7c01587f48117)))))) (q (q (q (q (q (w 0x27c44c2837106c6 0x1c6c4498817075e 0x892015c00b0de2 0x72c020869d0c8e) (w 0xac14e84290f56 0x28427288d3130a 0xebc47180cd115e 0x222c42c8893104e)) (q (w 0x1bc436786090e36 0x22ba015c02d0016 0x90c4698d0f12c2 0x33044468afd11da) (w 0xebc378800b022e 0xb42c48893104e 0x296c01d802b11aa 0x22c304871b1112))) (q (q (w 0x1b3c378800b0ed6 0x168c47388f500d2 0x4cc0df402b805a 0x6ec0d8815f0476) (w 0x276c0c781f88077 0xb401d835f03da 0xee38b80250d9e 0x35401d80b30fe5)) (q (w 0x1a401688df055e 0x2343b1403b8002 0x23b2020c1b10016 0x1f5c213814d0166) (w 0x238c6608243094a 0xd8c02086470016 0x13940af88d3012e 0xa74152835f0142)))) (q (q (q (w 0x33447289db115e 0x3d84445802d0766 0x1c6c4498827004a 0x2c37886cf0c12) (w 0x14541ca82288083 0x10446a818f0b12 0xac31d803b11be 0x1a401688f511ce)) (q (w 0x10c05d87d68057 0x267c66384ab0aea 0x21641d988e515ba 0x209c559888914b6) (w 0x222c52681491126 0x2c37886cf0e36 0x1e9201dc0690e5a 0x8745ca801d007a))) (q (q (w 0xa7c0f781590442 0x381402180fd05ea 0x209c47183af0046 0x52444987ef102e) (w 0xac396888b149a 0x1c6c4448a5b0286 0x1bc403486cf0c12 0xb4c162401d8016)) (q (w 0x56417a83090176 0x216444988170076 0x1cb44458a4d0292 0x222452d8e05075e) (w 0x1bc403486cf0e36 0x3cfc01440238016 0x235404880be8053 0xb470285690046))))) (q (q (q (q (w 0x296c47788e711c6 0x222c52680291112 0x1bc403486cf0e36 0x2352011c02b0016) (w 0x237c01280790076 0x222c52680290046 0x1bc400588e30e36 0x239c01580690d9e)) (q (w 0xd7c527402391de 0x15a404d812911a6 0x2a4c3fe88df0186 0x2fcc5f883b30316) (w 0x399446a88af09e2 0x111402a807100fa 0xed46d18e6f0e26 0x8c30087f305fa))) (q (q (w 0x1cb4378800b005a 0x8e00088e70056 0x76011801d11cd 0x1abc358805711b9) (w 0x5bc044819502a6 0x77c10880c1037e 0x4ac148805304ae 0x5e45f4817d063e)) (q (w 0x63c2c481a1041e 0x1c5c024803b11aa 0x7446f81bb004a 0x1c6c4458a4d0052) (w 0x239c47780230c12 0x2c37886cf0056 0x764718069005a 0x9443af84cd1e19)))) (q (q (q (w 0x8e0f682b503da 0x7447382a311e5 0x137c04880fa803b 0x63478282be8053) (w 0x2b7433280288057 0xa3c46a83bb0022 0x368a01dc02d04e6 0x18043f98dc91d5e)) (q (w 0x974147802b0076 0x443a3876b04e6 0xee0008303005a 0x1994201808711d9) (w 0xeec4cb8add0ad2 0x2c37886cf0e36 0x2384008803b0c12 0x1a400e88e7005a))) (q (q (w 0x7447088e700f6 0x9c46f400b805a 0x7401688e10016 0x2e00e88e7013a) (w 0x172a008cafd0089 0x40c427824f040a 0x2a411d81bf09e2 0x6ec38b82af01aa)) (q (w 0x66a00ec0010362 0x6fc19981d9038a 0x82013c0c1047e 0x8606080270206) (w 0x5845f986c301b1 0x137c30b8de1088a 0xabc3b58020804f 0xc9a010c02d01aa))))))))) (q (q (q (q (q (q (q (w 0x9cc0d4828704f6 0x14bc005403b84ba 0x10604880ac807b 0x29e2021c5a3001a) (w 0x15840e4856301c2 0x8ec5ea8514808b 0x38414b831702ee 0x264c0228cc102be)) (q (w 0x1262d1800d03a2 0x7d4332830f18ad 0x185c32b8a210d12 0x29e4047856901c2) (w 0x1240f68023056a 0xae41858045035a 0xc0c0e8899309be 0x168c00680050dfa))) (q (q (w 0x10c0aa80ef005a 0x4c2024c02d075e 0x8ec0b281ed0cee 0xe546958a630d0a) (w 0x162453c8afd04a2 0x137c15c8935184a 0x1418181d11326 0x124029c5a3001a)) (q (w 0xf400580690086 0x27844e74043805a 0x3400280430093 0x1601685a3007a) (w 0x3240f580830731 0x4dc287819d011e 0x94c23e81f9056a 0x57c57e865704ce)))) (q (q (q (w 0x3304531823d04a2 0x652021c7170376 0xc5c2308037006a 0xd666084df02be) (w 0x8c53c825b01c1 0x10c5fa806d006a 0x137c1858045035a 0x168c00681d11326)) (q (w 0x162400840238376 0x7444c989b90046 0xfac008c5a3001a 0xbc0084023805a) (w 0x168c00681d11326 0x124135802e8023 0xf400680050046 0x27f2002c02d0b46))) (q (q (w 0x2ac17e40238066 0x18140aa81ad1442 0x14c04780450616 0x386401784df0082) (w 0x168c00681d10c02 0x8c0028011005a 0x1a401685a3001a 0x4740a84005807a)) (q (w 0x15a45b981b506be 0xc4c53c86470942 0x1dac1f1846d0abe 0xb426f872d0e8e) (w 0x3600080910f2a 0x35b41a781df15d5 0xbf46d180c51992 0x4bc3898de1088a))))) (q (q (q (q (w 0x46000809109be 0x8e3a786490589 0x1f143e18a4d14b6 0x32017c6d50e5a) (w 0x1b5449a80b501de 0x137c09783af0dfa 0xb405b80110122 0xd62c480be8067)) (q (w 0xb405b80910066 0x293445680228067 0x2ca4407881700e6 0x1cb401685a31d2e) (w 0x1e5418184130daa 0x395c2bb4023875e 0x46a01bc7fd064a 0xd7c3e1811d16ee))) (q (q (w 0x15a40948d2d036a 0x2a0c02d80370936 0x111417e8da3086a 0x8c51086171bc2) (w 0x2d40778691074e 0x1bf4181872d126a 0xebc3ca84df144e 0x4019802d016e)) (q (w 0xce01680b71546 0x15a4510843d0129 0x29e42408437088a 0x233420086631c46) (w 0xc0158dc90cca 0x1dac12e80910052 0xc0c20986fd0e8e 0x24542a984df144e)))) (q (q (q (w 0x2a9449a83bb0096 0x2152020c001005a 0x199446681ab0856 0x219c3e485f9030e) (w 0x137c74b8813102a 0x24d4077804b1d6e 0x1f1c04a4043954a 0x9fc08d8569119a)) (q (w 0x16c01b80458902 0x111417e8d6d1506 0x10c04f86171bc2 0x60407783bb0082) (w 0x245475b89350aa6 0xcc4e7804b154a 0xc0c209802d09be 0xf40348001144e))) (q (q (w 0x8ca019c0050016 0x15542a5864b0506 0x2dcc07b82410252 0xce15180328083) (w 0x86016803b0041 0x151456b868f0e9d 0x29042b485750b5a 0x207c4108a5b149a)) (q (w 0x233415480cd0232 0x279c36a8a6b034e 0x1cb434886f9005a 0x273a021c3b30f2a) (w 0x9c51080430096 0xcea021c02d09be 0x10c01040498306 0xb402489cf016a)))))) (q (q (q (q (q (w 0xcc4dc800500d2 0x19f2021c03d126a 0xa9c089802903aa 0x9c38b876b0122) (w 0xa841104029805a 0xda407480ed190e 0x2164526811b0f56 0x22b445487cb0fde)) (q (w 0x16e42a981810daa 0x221c017404980c2 0x1d407381870f8a 0x1b5452085691af2) (w 0x60c37c87170376 0xd7c5268392805f 0x8e462887c50d12 0x42c10881870566))) (q (q (w 0xe9410f831d01ce 0x1c5c0dd8049005e 0x60c016802709be 0x1cb42a980291836) (w 0xaf439d402f8b72 0x1dac158823d03f2 0xb401384df0e2e 0xd1c3f840498306)) (q (w 0x11c0f8887d105a 0x1db42bd85e909ce 0x11e57786f90ad2 0xe943b78c110639) (w 0x1f6c57780470126 0x5c3e287c30fa6 0x1240738bf5030e 0x6ac60d88cd005e)))) (q (q (q (w 0x97c014818308ee 0x1be42dc8f81139e 0x9c5108eb70aa6 0x1b543968747005a) (w 0x60438b81bb13ce 0x1b547c44017922a 0x24d40218016805f 0xf400580691372)) (q (w 0xa8c019863b000a 0x6842c480fe802f 0x22021c9b9005a 0x209c1fa88cd004e) (w 0x18c4518be9055e 0x154c5958c61074a 0x94021891506ea 0x8340dd89cf0f2a))) (q (q (w 0x16240aa86d51372 0x29346254009805a 0x22e43ca83f51042 0x68c4d38c791202) (w 0x1746e582690342 0x5c2c4800904d6 0x1d1c01e802d0066 0x1a400286d50e5a)) (q (w 0x44097800c8013 0x3bc1dd802d09be 0x1b5405a8007126a 0x3603486011372) (w 0x205c0b882171b25 0x381469688ad103e 0x378417e80370ad2 0x1e5400686051442))))) (q (q (q (q (w 0x18040028069005a 0x24d44dc80ef0012 0x2882006c00b007a 0x84008c605004e) (w 0x2402589cf001a 0xd401e802d00d2 0x360048601005a 0xdd47c083a70081)) (q (w 0x60436a872d0f2a 0x25200bc3bb01de 0x12642b48c0909a6 0x154c46685ad0902) (w 0xc20086631d6e 0x1d1c3b584df1b92 0x24d40c089e7144e 0x412e802d122a))) (q (q (w 0x18043b5825d0056 0x5c4e783bb01de 0x245449a80071372 0x112001ca2713ce) (w 0x16c01b8eb70aa6 0xbf46d184351506 0x27c26f8de1088a 0x5c4e780030c0a)) (q (w 0x1c4dc80ef0776 0x279c5138601005a 0x448a89350302 0x1814013809e8007) (w 0xc01789cf0052 0x245401689350302 0x15542a589ec8007 0xebc72482410252)))) (q (q (q (w 0x168c3ca807f06ea 0x279c513872d005a 0x1e4dc8007122a 0x2cac0318011055d) (w 0x1fc1ba80070aa6 0xc0aa8aa5139e 0x2c016800d122a 0x1a400286d5007a)) (q (w 0x69470c40038012 0xe00486010006 0xf4001805d13f9 0x1c3488022800f) (w 0x1a43ca8189074e 0x27e4002872d0016 0xf400180d30df2 0x78c02683e8800f))) (q (q (w 0xa1c01d80af04f6 0x1c4e1817b0352 0x2c3b589ad01e2 0xb401e89fd034a) (w 0x7a003c0031252 0x27f4134800709be 0x1e0168003007a 0x144948017164d)) (q (w 0x1be44fc89d500d2 0x27f413489ad01a6 0x1c484800b007a 0x64402840098006) (w 0x270a006c02d0b46 0x2402e800d024e 0x1a400280071212 0x26b406989f913aa))))))) (q (q (q (q (q (w 0x2c01e89fd04d2 0x172002c003005a 0x27f406980050c0a 0xe01e80690006) (w 0xa002c8f30a42 0x1600280078a46 0x1994583400980ba 0x1e542368b29017a)) (q (w 0xdac30283e30e5a 0x18b40ee88ed06ae 0x1a43b58aab09be 0x1408880030a12) (w 0xf040008009005a 0xe2001c007000a 0xc05140058002 0x2600180de800f))) (q (q (w 0x1e0c12182550415 0x6cc09c82790296 0x16f41f5870f0362 0x22005ca350bc2) (w 0x2c519400d8a5e 0x8b4000800313fa 0x344fe8a33146a 0x3451986610006)) (q (w 0x51c0a280ce8017 0xc00689fd146a 0xa6425080b08023 0xc414a8b070d1a) (w 0x137c04881ad00e2 0x84c02f40178002 0x5ac75c8399049a 0x39042238017077e)))) (q (q (q (w 0x24426f8b391506 0x33c00085870e1e 0x17841f580110a5a 0x28d4004800b0e8e) (w 0x2e001800d13fa 0x2c29188f30a42 0x6ec1ed80988017 0x1a006c711055e)) (q (w 0x7b400e40078a5e 0x13c462d804e8023 0x3540048bf5037e 0x2c0038a3501ae) (w 0x161c00940178006 0x44004804f00de 0x28d400b800d01ae 0x2e001800b000e))) (q (q (w 0x2c006c5230011 0x4629680ce8017 0x28d40058a2100ca 0xc004800713fa) (w 0x17ba004c05d001a 0x74c123400b8006 0x137c0d780190812 0x106412e82730122)) (q (w 0x2400789cf00d6 0x1c4402c400d8016 0x3438881fb0226 0x2c00789cf04e6) (w 0x2144e9400d8012 0x2400681a5055a 0xfc00640098006 0xc00840098012))))) (q (q (q (q (w 0x2040338076801b 0x8445d181ad014a 0xb9423b82451c82 0x137c1318027028a) (w 0x1f8c0df81bb001e 0x1ac00585871af2 0x199400a40118012 0x177c4338e6a8027)) (q (w 0xeb46c980b91026 0x7d42dc86050e1e 0x4c1c040158012 0x218411084370fce) (w 0x380446680610552 0x1c044798015126a 0x26e4510860503ea 0x273c26f8011026a))) (q (q (w 0x3c0358587142e 0x600080090016 0x3c000895b01ad 0xa8c000c0030016) (w 0x177c1d280b88023 0x2802009c0090f16 0x400881a51bee 0x37dc79040118006)) (q (w 0xc0008011034a 0x4543e181868003 0x6ac0778665119a 0x390475b89350026) (w 0x1c3c0a28aa50b0e 0x1c0406f89fd001a 0x142dc860503ea 0x2401f8007146a)))) (q (q (q (w 0x37c29180030002 0x160018001007e 0x4001803f0bdd 0x28841c8804e800f) (w 0x37c0028007001e 0x160018001007e 0x1406f826911bd 0x2602780038006)) (q (w 0xc64356818d03ed 0x60c0dd858717f6 0x3c4dc826d03ca 0x14000800b0012) (w 0x2c007801a800b 0x694001c003000a 0x415d8006800b 0x50006))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h44 h76 h100 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756145 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z969,Z4132,Z969,Z969⟩,Z1643,Z2647⟩,⟨⟨Z285,Z3837,Z285,Z285⟩,(R u21 Z1133 21),Z1905,(R u120 Z2888 120)⟩,⟨⟨Z551,Z3945,Z551,Z551⟩,Z1340,(R u44 (R u42 Z2132 42) 44),(R u57 Z3014 57)⟩,⟨⟨Z778,Z4027,Z778,Z778⟩,Z1529,Z2411,Z3255⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u28 28),Z4151,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u101 (R u65 Z1703 65) 101),(R u120 Z2684 120)⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,Z1188,(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨Z621,Z3965,Z621,Z621⟩,Z1391,(R u44 (R u42 Z2226 42) 44),(R Z3100 u128 128)⟩,⟨⟨Z807,Z4047,Z807,Z807⟩,Z1550,Z2434,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1044 21),(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3908,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1225,Z2009,(R u121 Z2941 121)⟩,⟨⟨Z697,Z3984,Z697,Z697⟩,(R Z1445 u76 76),(R u101 Z2320 101),(R u121 Z3144 121)⟩,⟨⟨Z883,Z4066,Z883,Z883⟩,Z1580,Z2542,Z3427⟩⟩,⟨⟨⟨Z158,Z3784,Z158,Z158⟩,(R u21 Z1085 21),(R (R u100 Z1866 100) u108 108),Z2799⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z3925 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u121 Z1280 121),(R u100 Z2055 100),(R u121 Z2973 121)⟩,⟨⟨Z749,Z4007,Z749,Z749⟩,Z1501,Z2371,(R Z3205 u128 128)⟩,⟨⟨Z927,Z4090,Z927,Z927⟩,Z1600,Z2594,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4136,Z979,Z979⟩,(R Z1654 u128 128),Z2662⟩,⟨⟨Z290,Z3858,Z290,Z290⟩,(R u85 Z1156 85),(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,(R Z1364 u28 28),Z2170,(R u121 Z3028 121)⟩,⟨⟨Z783,Z4032,Z783,Z783⟩,Z1536,Z2415,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1021,Z4157,Z1021,Z1021⟩,(R u42 Z1732 42),Z2688⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,Z1199,(R u37 Z1970 37),(R u57 Z2929 57)⟩,⟨⟨Z645,Z3971,Z645,Z645⟩,Z1422,(R u44 Z2233 44),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z819,Z4051,Z819,Z819⟩,Z1557,Z2465,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u100 Z1801 100),Z2770⟩,⟨⟨Z455,Z3912,Z455,Z455⟩,Z1229,(R u100 Z2042 100),(R u121 Z2945 121)⟩,⟨⟨Z718,Z3988,Z718,Z718⟩,(R u21 Z1464 21),(R u42 Z2336 42),Z3167⟩,⟨⟨Z898,Z4072,Z898,Z898⟩,Z1585,Z2563,Z3437⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3792,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1105 85),(R (R u100 Z1870 100) u108 108),Z2824⟩,⟨⟨Z513,(R Z3931 u76 76),Z513,Z513⟩,(R Z1310 u28 28),(R u57 (R u42 Z2067 42) 57),(R u121 Z2979 121)⟩,⟨⟨Z761,Z4013,Z761,Z761⟩,Z1510,Z2382,(R Z3210 u128 128)⟩,⟨⟨Z932,Z4098,Z932,Z932⟩,Z1605,Z2616,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4141,Z985,Z985⟩,(R Z1658 u128 128),Z2675⟩,⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨(R Z562 u76 76),Z3955,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1372,Z2214,(R u121 Z3038 121)⟩,⟨⟨Z789,Z4036,Z789,Z789⟩,Z1540,Z2420,Z3265⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,Z4161,Z1029,Z1029⟩,(R u100 Z1754 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z402,Z3896,Z402,Z402⟩,(R u120 Z1215 120),(R u101 Z1986 101),(R u121 Z2933 121)⟩,⟨⟨Z654,Z3975,Z654,Z654⟩,Z1429,(R u44 Z2242 44),(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4057,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1562,(R (R Z2484 u108 108) u128 128),Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1068 85),Z1817,(R u120 Z2790 120)⟩,⟨⟨Z471,Z3917,Z471,Z471⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z722,Z3998,Z722,Z722⟩,(R u85 Z1481 85),(R u42 Z2346 42),Z3180⟩,⟨⟨Z906,Z4077,Z906,Z906⟩,Z1589,Z2579,Z3449⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3816,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨Z519,(R Z3935 u76 76),Z519,Z519⟩,Z1325,(R u121 Z2106 121),(R u57 Z3000 57)⟩,⟨⟨Z768,Z4017,Z768,Z768⟩,Z1514,Z2392,Z3226⟩,⟨⟨Z943,Z4102,Z943,Z943⟩,(R Z1629 u28 28),Z2630,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z4146,Z1001,Z1001⟩,(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120)⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨(R u44 Z578 44),Z3960,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1384,(R Z2220 u108 108),Z3052⟩,⟨⟨Z796,Z4042,Z796,Z796⟩,Z1544,Z2426,Z3274⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,Z1038,Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3902,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R Z669 u69 69),Z3980,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1438,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4062,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1571,(R u57 Z2490 57),Z3341⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u100 Z1850 100),(R u120 Z2794 120)⟩,⟨⟨(R u42 Z478 42),(R Z3921 u76 76),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u121 Z1268 121),(R u120 Z2051 120),(R u57 Z2953 57)⟩,⟨⟨Z731,Z4002,Z731,Z731⟩,(R u85 Z1490 85),Z2359,Z3184⟩,⟨⟨Z923,Z4085,Z923,Z923⟩,Z1596,Z2590,Z3458⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,Z1128,(R u101 Z1896 101),Z2849⟩,⟨⟨Z529,Z3940,Z529,Z529⟩,Z1336,(R u44 (R u42 Z2121 42) 44),(R u57 Z3010 57)⟩,⟨⟨Z773,Z4021,Z773,Z773⟩,Z1518,Z2401,Z3235⟩,⟨⟨Z954,Z4127,Z954,Z954⟩,Z1635,Z2643,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z4133,Z970,Z970⟩,Z1644,Z2649⟩,⟨⟨Z286,Z3840,Z286,Z286⟩,(R u21 Z1142 21),(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,Z1341,(R u44 (R u42 Z2133 42) 44),(R u57 Z3015 57)⟩,⟨⟨Z779,Z4028,Z779,Z779⟩,Z1530,Z2412,Z3257⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u28 28),Z4152,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R Z347 u69 69),Z3879,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1190,Z1957,(R u57 Z2926 57)⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,Z1392,(R u44 (R u42 Z2227 42) 44),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z812,Z4048,Z812,Z812⟩,Z1551,Z2435,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1798 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3909,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1226 120),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z705,Z3985,Z705,Z705⟩,(R Z1446 u76 76),Z2325,(R u121 Z3150 121)⟩,⟨⟨Z894,Z4069,Z894,Z894⟩,Z1582,Z2554,Z3432⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3786,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1086 21),(R u100 Z1867 100),Z2804⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z3926 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1288,(R u120 (R u100 Z2056 100) 120),(R u121 Z2974 121)⟩,⟨⟨Z751,Z4008,Z751,Z751⟩,Z1503,Z2375,(R Z3206 u128 128)⟩,⟨⟨Z928,Z4092,Z928,Z928⟩,Z1602,Z2601,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z4138,Z980,Z980⟩,(R Z1655 u128 128),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,(R u85 Z1157 85),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z558,Z3952,Z558,Z558⟩,(R Z1365 u28 28),(R u44 Z2179 44),(R u121 Z3029 121)⟩,⟨⟨Z785,Z4033,Z785,Z785⟩,Z1537,Z2416,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1022,Z4158,Z1022,Z1022⟩,(R Z1735 u36 36),(R u100 Z2689 100)⟩,⟨⟨Z396,Z3883,Z396,Z396⟩,(R Z1205 u56 56),(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨⟨Z647,Z3972,Z647,Z647⟩,Z1424,(R u44 (R u42 Z2235 42) 44),Z3105⟩,⟨⟨Z823,Z4052,Z823,Z823⟩,Z1558,Z2476,Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),Z1808,Z2771⟩,⟨⟨Z459,Z3913,Z459,Z459⟩,Z1235,(R u120 (R u100 Z2043 100) 120),Z2946⟩,⟨⟨Z719,Z3991,Z719,Z719⟩,Z1470,Z2339,Z3172⟩,⟨⟨Z899,Z4073,Z899,Z899⟩,Z1586,Z2564,Z3439⟩⟩,⟨⟨⟨Z179,Z3797,Z179,Z179⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨Z515,(R Z3932 u76 76),Z515,Z515⟩,(R Z1311 u28 28),(R u57 (R u42 Z2070 42) 57),(R u121 Z2981 121)⟩,⟨⟨Z762,Z4014,Z762,Z762⟩,Z1511,Z2385,Z3211⟩,⟨⟨Z934,Z4099,Z934,Z934⟩,Z1606,Z2618,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z4142,Z988,Z988⟩,Z1659,(R u100 Z2676 100)⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,(R u85 Z1168 85),(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨⟨(R u44 Z569 44),Z3956,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1373,(R Z2217 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z791,Z4037,Z791,Z791⟩,Z1541,Z2421,Z3267⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z4165,Z1032,Z1032⟩,Z1757,(R u100 Z2693 100)⟩,⟨⟨Z403,Z3897,Z403,Z403⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨⟨(R Z665 u69 69),Z3976,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1431,Z2276,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4058,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1563,(R Z2485 u128 128),Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1069 85),(R u100 Z1845 100),(R u120 Z2791 120)⟩,⟨⟨(R u42 Z472 42),(R Z3918 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u57 Z1248 57),(R u100 Z2048 100),(R u57 Z2950 57)⟩,⟨⟨Z723,Z3999,Z723,Z723⟩,(R u85 Z1482 85),(R u42 Z2348 42),Z3181⟩,⟨⟨Z920,Z4078,Z920,Z920⟩,Z1591,Z2586,Z3452⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3817,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1110 85),(R u101 Z1892 101),(R u120 Z2840 120)⟩,⟨⟨Z520,(R Z3937 u76 76),Z520,Z520⟩,Z1326,(R u121 Z2109 121),(R u57 Z3001 57)⟩,⟨⟨Z769,Z4018,Z769,Z769⟩,Z1515,Z2394,Z3232⟩,⟨⟨Z944,Z4124,Z944,Z944⟩,(R Z1631 u28 28),Z2639,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1010 u28 28),Z4147,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 (R u1 Z1678 1) 37),(R u100 Z2681 100)⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,Z1180,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨(R Z586 u28 28),Z3962,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1388,(R Z2221 u108 108),(R Z3074 u28 28)⟩,⟨⟨Z797,Z4043,Z797,Z797⟩,Z1545,Z2427,Z3277⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,Z1039,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3903,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨(R Z670 u69 69),Z3981,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1441 u76 76),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4063,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1572,(R u121 Z2516 121),Z3352⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,(R u21 Z1080 21),(R u100 Z1851 100),(R u120 Z2795 120)⟩,⟨⟨(R u42 Z479 42),(R Z3922 u76 76),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u121 Z1271 121),Z2052,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z736,Z4003,Z736,Z736⟩,(R u85 Z1493 85),Z2365,Z3192⟩,⟨⟨Z924,Z4086,Z924,Z924⟩,Z1597,Z2591,Z3460⟩⟩,⟨⟨⟨Z262,Z3830,Z262,Z262⟩,Z1129,(R u101 Z1898 101),Z2850⟩,⟨⟨Z531,Z3942,Z531,Z531⟩,Z1337,(R u42 Z2124 42),(R u57 Z3011 57)⟩,⟨⟨Z774,Z4024,Z774,Z774⟩,Z1519,Z2402,Z3236⟩,⟨⟨Z956,Z4128,Z956,Z956⟩,Z1637,Z2644,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4134,Z971,Z971⟩,Z1646,Z2651⟩,⟨⟨Z287,Z3841,Z287,Z287⟩,(R u21 Z1144 21),(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z555,Z3947,Z555,Z555⟩,(R Z1362 u28 28),(R u42 Z2135 42),(R u121 Z3026 121)⟩,⟨⟨Z780,Z4029,Z780,Z780⟩,Z1532,Z2413,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z4153,Z1018,Z1018⟩,Z1712,(R u120 Z2686 120)⟩,⟨⟨(R Z352 u69 69),Z3880,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1193,Z1958,(R u57 Z2927 57)⟩,⟨⟨(R Z639 u5 5),Z3967,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1393,(R u44 Z2229 44),(R Z3102 u108 108)⟩,⟨⟨Z813,Z4049,Z813,Z813⟩,Z1553,(R u44 Z2448 44),Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u100 Z1799 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3910,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1227 120),Z2026,(R u121 Z2943 121)⟩,⟨⟨Z710,Z3986,Z710,Z710⟩,(R u21 Z1449 21),Z2329,Z3155⟩,⟨⟨Z896,Z4070,Z896,Z896⟩,Z1583,Z2557,Z3433⟩⟩,⟨⟨⟨Z173,Z3787,Z173,Z173⟩,(R u85 Z1103 85),(R (R u100 Z1868 100) u108 108),Z2806⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z3927 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1305,(R u120 Z2057 120),(R u121 Z2976 121)⟩,⟨⟨Z755,Z4011,Z755,Z755⟩,Z1504,(R Z2377 u106 106),(R Z3207 u128 128)⟩,⟨⟨Z929,Z4093,Z929,Z929⟩,Z1603,Z2613,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z4139,Z982,Z982⟩,(R Z1656 u128 128),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,(R u85 Z1159 85),(R u37 Z1912 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z559 u76 76),Z3953,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1366 u28 28),Z2196,(R u121 Z3036 121)⟩,⟨⟨Z787,Z4034,Z787,Z787⟩,Z1538,Z2417,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4159,Z1023,Z1023⟩,(R u100 Z1750 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z400,Z3886,Z400,Z400⟩,(R Z1206 u56 56),(R u37 Z1974 37),(R u121 Z2931 121)⟩,⟨⟨Z648,Z3973,Z648,Z648⟩,Z1425,(R u44 (R u42 Z2236 42) 44),(R u57 Z3106 57)⟩,⟨⟨(R Z824 u76 76),Z4055,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1559,(R (R Z2482 u108 108) u128 128),Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),Z1809,(R Z2776 u56 56)⟩,⟨⟨Z465,Z3915,Z465,Z465⟩,(R u57 Z1239 57),(R u120 Z2045 120),(R u57 Z2947 57)⟩,⟨⟨Z720,Z3992,Z720,Z720⟩,(R u85 Z1475 85),(R u42 Z2341 42),Z3173⟩,⟨⟨Z901,Z4074,Z901,Z901⟩,Z1587,Z2565,Z3446⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3799,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨Z517,(R Z3933 u76 76),Z517,Z517⟩,(R Z1312 u28 28),(R u57 (R u42 Z2074 42) 57),(R Z2998 u106 106)⟩,⟨⟨Z764,Z4015,Z764,Z764⟩,Z1512,Z2388,Z3219⟩,⟨⟨Z936,Z4100,Z936,Z936⟩,(R Z1627 u28 28),Z2619,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4143,Z989,Z989⟩,(R u37 (R u1 Z1666 1) 37),(R u120 Z2678 120)⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,(R u85 Z1169 85),(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨(R u44 Z572 44),Z3958,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1375,(R Z2218 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z793,Z4040,Z793,Z793⟩,Z1542,Z2424,Z3268⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1036,Z4166,Z1036,Z1036⟩,(R Z1763 u106 106),Z2700⟩,⟨⟨Z404,Z3899,Z404,Z404⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨(R Z666 u69 69),Z3978,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1433,(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4059,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1566,(R (R Z2486 u108 108) u128 128),Z3337⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u100 Z1847 100),(R u120 Z2792 120)⟩,⟨⟨Z473,(R Z3919 u76 76),Z473,Z473⟩,(R u57 Z1251 57),(R u120 (R u100 Z2049 100) 120),(R u57 Z2951 57)⟩,⟨⟨Z724,Z4000,Z724,Z724⟩,(R u85 Z1487 85),Z2349,Z3182⟩,⟨⟨Z921,Z4083,Z921,Z921⟩,Z1592,Z2588,Z3454⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,(R u85 Z1111 85),(R u101 Z1894 101),(R u120 Z2841 120)⟩,⟨⟨Z522,(R Z3938 u76 76),Z522,Z522⟩,Z1328,(R Z2112 u106 106),(R u57 Z3002 57)⟩,⟨⟨Z770,Z4019,Z770,Z770⟩,Z1516,Z2398,Z3233⟩,⟨⟨Z945,Z4125,Z945,Z945⟩,(R Z1632 u28 28),Z2641,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1011 u28 28),Z4148,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u101 (R u65 Z1692 65) 101),Z2682⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,Z1182,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1389,Z2222,Z3093⟩,⟨⟨Z805,Z4044,Z805,Z805⟩,Z1546,Z2428,Z3280⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3712,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1040,(R Z1787 u36 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z417 1),Z3904,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1223 120),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨Z671,Z3982,Z671,Z671⟩,(R Z1443 u76 76),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4064,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1573,Z2537,Z3380⟩⟩,⟨⟨⟨Z149,Z3780,Z149,Z149⟩,(R u21 Z1081 21),(R u100 Z1854 100),Z2796⟩,⟨⟨Z491,(R Z3923 u76 76),Z491,Z491⟩,(R u121 Z1274 121),(R u120 Z2053 120),(R u57 Z2955 57)⟩,⟨⟨Z747,Z4004,Z747,Z747⟩,Z1496,Z2369,Z3194⟩,⟨⟨Z925,Z4088,Z925,Z925⟩,Z1598,Z2592,Z3463⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3833,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1901 101),Z2858⟩,⟨⟨Z534,Z3943,Z534,Z534⟩,Z1338,(R u44 (R u42 Z2128 42) 44),(R u57 Z3012 57)⟩,⟨⟨Z775,Z4025,Z775,Z775⟩,Z1520,Z2404,Z3237⟩,⟨⟨Z967,Z4130,Z967,Z967⟩,Z1638,Z2645,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4135,Z972,Z972⟩,Z1649,Z2656⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,(R u21 Z1145 21),(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨⟨Z556,Z3948,Z556,Z556⟩,(R Z1363 u28 28),(R u42 Z2142 42),(R u121 Z3027 121)⟩,⟨⟨Z782,Z4031,Z782,Z782⟩,Z1533,Z2414,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1020,Z4156,Z1020,Z1020⟩,(R u42 Z1729 42),(R u100 Z2687 100)⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,Z1194,(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨⟨(R Z643 u5 5),Z3968,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1421,(R u44 Z2230 44),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z818,Z4050,Z818,Z818⟩,Z1554,Z2459,Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u100 Z1800 100),Z2753⟩,⟨⟨(R u65 Z450 65),Z3911,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1228 120),(R (R Z2034 u36 36) u56 56),(R u121 Z2944 121)⟩,⟨⟨Z711,Z3987,Z711,Z711⟩,(R u21 Z1452 21),(R u42 Z2335 42),Z3158⟩,⟨⟨Z897,Z4071,Z897,Z897⟩,Z1584,Z2562,Z3434⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3789,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R (R u100 Z1869 100) u108 108),Z2823⟩,⟨⟨Z512,(R Z3930 u76 76),Z512,Z512⟩,(R Z1309 u28 28),Z2064,(R u121 Z2977 121)⟩,⟨⟨Z756,Z4012,Z756,Z756⟩,Z1507,(R Z2380 u106 106),(R Z3208 u128 128)⟩,⟨⟨Z930,Z4097,Z930,Z930⟩,Z1604,Z2615,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z4140,Z983,Z983⟩,(R Z1657 u128 128),(R u120 Z2674 120)⟩,⟨⟨(R Z297 u69 69),Z3861,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1913 37),(R u57 Z2914 57)⟩,⟨⟨(R Z560 u76 76),Z3954,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1367,Z2207,(R u121 Z3037 121)⟩,⟨⟨Z788,Z4035,Z788,Z788⟩,Z1539,Z2418,Z3263⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,Z4160,Z1026,Z1026⟩,(R u100 Z1751 100),(R u120 Z2691 120)⟩,⟨⟨Z401,(R Z3895 u76 76),Z401,Z401⟩,Z1213,(R u101 Z1985 101),(R u121 Z2932 121)⟩,⟨⟨Z650,Z3974,Z650,Z650⟩,Z1427,(R u44 (R u42 Z2239 42) 44),(R u57 Z3111 57)⟩,⟨⟨(R Z825 u76 76),Z4056,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1560,(R Z2483 u108 108),Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),Z1811,(R Z2777 u56 56)⟩,⟨⟨(R u42 Z469 42),Z3916,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u57 Z1242 57),Z2046,(R u57 Z2948 57)⟩,⟨⟨Z721,Z3997,Z721,Z721⟩,(R u85 Z1478 85),Z2345,Z3179⟩,⟨⟨Z903,Z4076,Z903,Z903⟩,Z1588,Z2567,Z3447⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3810,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1108 85),(R u101 Z1890 101),(R u120 Z2838 120)⟩,⟨⟨Z518,(R Z3934 u76 76),Z518,Z518⟩,(R Z1314 u28 28),(R u121 Z2102 121),Z2999⟩,⟨⟨Z767,Z4016,Z767,Z767⟩,Z1513,Z2390,Z3220⟩,⟨⟨Z941,Z4101,Z941,Z941⟩,(R Z1628 u28 28),Z2623,Z3515⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z996,Z4145,Z996,Z996⟩,(R u37 (R u1 Z1672 1) 37),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨(R u44 Z574 44),Z3959,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1379,(R Z2219 u108 108),(R u121 Z3041 121)⟩,⟨⟨Z794,Z4041,Z794,Z794⟩,Z1543,Z2425,Z3271⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1037,Z4167,Z1037,Z1037⟩,Z1765,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z3901,Z405,Z405⟩,Z1219,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨(R Z668 u69 69),Z3979,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1435,Z2299,(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4060,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1569,(R (R Z2487 u108 108) u128 128),Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3775,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1848 100),(R u120 Z2793 120)⟩,⟨⟨(R u42 Z475 42),(R Z3920 u76 76),(R u42 Z475 42),(R u42 Z475 42)⟩,(R u121 Z1265 121),(R u100 Z2050 100),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z728,Z4001,Z728,Z728⟩,(R u85 Z1488 85),Z2358,Z3183⟩,⟨⟨Z922,Z4084,Z922,Z922⟩,Z1595,Z2589,Z3456⟩⟩,⟨⟨⟨Z258,Z3823,Z258,Z258⟩,(R u85 Z1112 85),(R u101 Z1895 101),(R u120 Z2842 120)⟩,⟨⟨Z524,(R Z3939 u76 76),Z524,Z524⟩,Z1335,(R u44 (R u42 Z2118 42) 44),(R u57 Z3003 57)⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,Z1517,Z2399,Z3234⟩,⟨⟨Z946,Z4126,Z946,Z946⟩,Z1634,Z2642,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1013 u28 28),Z4149,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2683 100)⟩,⟨⟨Z335,Z3876,Z335,Z335⟩,Z1187,(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1390,(R u44 (R u42 Z2224 42) 44),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z806,Z4045,Z806,Z806⟩,Z1547,Z2432,Z3283⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3905,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1224 120),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z694,Z3983,Z694,Z694⟩,(R Z1444 u76 76),(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4065,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1577,Z2541,Z3424⟩⟩,⟨⟨⟨Z155,Z3783,Z155,Z155⟩,(R u21 Z1083 21),(R (R u100 Z1865 100) u108 108),Z2797⟩,⟨⟨Z502,(R Z3924 u76 76),Z502,Z502⟩,(R u121 Z1277 121),(R u120 (R u100 Z2054 100) 120),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z748,Z4006,Z748,Z748⟩,Z1500,Z2370,Z3204⟩,⟨⟨Z926,Z4089,Z926,Z926⟩,Z1599,Z2593,Z3465⟩⟩,⟨⟨⟨Z284,Z3835,Z284,Z284⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2886 120)⟩,⟨⟨Z550,Z3944,Z550,Z550⟩,Z1339,(R u44 (R u42 Z2130 42) 44),(R u57 Z3013 57)⟩,⟨⟨Z777,Z4026,Z777,Z777⟩,Z1527,Z2409,Z3253⟩,⟨⟨Z968,Z4131,Z968,Z968⟩,Z1640,Z2646,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
