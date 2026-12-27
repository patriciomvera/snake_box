import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 57349) (lf 57349)) (node (lf 29139809902597) (lf 17046986878) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956079) (lf 123709958095008)) (node (node (lf 40133852274697) (lf 3522881) (lf 40133852274697) (lf 40133852274697)) (node (lf 1532077) (lf 15436636262) (lf 1532077) (lf 1532077)) (lf 1630279) (lf 136904835899561)) (node (node (lf 29139004465157) (lf 3473779) (lf 29139004465157) (lf 29139004465157)) (lf 11879686313) (lf 16040714383) (lf 811059)) (node (node (lf 8117288054694580748428) (lf 17046683672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614280873) (lf 1810525) (lf 70926889607277))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 100067638165556) (lf 125906229436549) (lf 125906229436549)) (lf 140200686117023) (lf 130307766132933)) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 16912449608) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5436416069) (lf 13429720636300764741676)) (node (node (lf 30238247673863) (lf 3441021) (lf 30238247673863) (lf 30238247673863)) (lf 12550840499) (lf 5839151123) (lf 8121131061)) (node (node (lf 87421577519247) (lf 15771861020) (lf 87421577519247) (lf 87421577519247)) (lf 12550824091) (lf 15101304989) (lf 1139548160517701820))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 13087719478) (lf 96218610196615) (lf 96218610196615)) (lf 11806492703664705503264) (lf 128108608643271)) (node (node (lf 44533509398541) (lf 3342685) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 18143619768341) (lf 100065222246416) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 5839052823) (lf 16712130791)) (node (node (lf 53328528793625) (lf 10604077086) (lf 53328528793625) (lf 53328528793625)) (lf 33538661785629) (lf 69825364418639) (lf 1148555359906676926))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (node (lf 10920940892388331929608) (lf 125357211287616) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 581699) (lf 57731273269289)) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 17046683755) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 130857723298000)) (node (node (lf 981886983952621714) (lf 1335320) (lf 981886983952621714) (lf 981886983952621714)) (lf 135802102669463) (lf 8120967193) (lf 16712007864)) (node (node (lf 123708011454623) (lf 1335368) (lf 123708011454623) (lf 123708011454623)) (lf 103915996946589) (lf 140202699579599) (lf 3227907)))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 11274838056) (lf 55528894275589) (lf 55528894275589)) (lf 34638307647519) (lf 6913040483)) (node (node (lf 92918464454791) (lf 3293509) (lf 92918464454791) (lf 92918464454791)) (node (lf 1925295) (lf 16644595832) (lf 1925295) (lf 1925295)) (lf 56630687883271) (lf 893035)) (node (node (lf 12147925139) (lf 3375481) (lf 12147925139) (lf 12147925139)) (lf 12953460905) (lf 53331750395977) (lf 2023651)) (node (node (lf 1302559) (lf 92369446043676) (lf 1302559) (lf 1302559)) (lf 1116998273120780456) (lf 53332555702301) (lf 70926889361469))) (node (node (node (lf 78582687194285503361908741) (lf 3440927) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1368103) (lf 12080185396) (lf 1368103) (lf 1368103)) (lf 105015642808479) (lf 1062977070778040516)) (node (node (lf 918828892453707908) (lf 3277139) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906250925) (lf 126458199326806) (lf 15906250925) (lf 15906250925)) (lf 99135754491495030974873608) (lf 15906676909)) (node (node (lf 47830836371463) (lf 3359103) (lf 47830836371463) (lf 47830836371463)) (lf 6863008549520194945170) (lf 1794259) (lf 2023543)) (node (node (lf 105014031999119) (lf 10940039198) (lf 105014031999119) (lf 105014031999119)) (lf 35738222026805) (lf 16980353229) (lf 69826438225983))) (node (node (node (lf 2617368583) (lf 3260715) (lf 2617368583) (lf 2617368583)) (node (lf 127004935774343) (lf 125356540198966) (lf 127004935774343) (lf 127004935774343)) (lf 106115691389089) (lf 9076870068535266394310)) (node (node (lf 114910844559501) (lf 3408225) (lf 114910844559501) (lf 114910844559501)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 6241755205) (lf 16040911023)) (node (node (lf 10330320810210796666888) (lf 9664266256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163456660) (lf 1108007568553951382) (lf 17114783959)) (node (node (lf 35736342732825) (lf 139648580960286) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 123710025195735) (lf 70927023841377))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 136352327729216) (lf 101716168319113) (lf 101716168319113)) (lf 1630403) (lf 66527500509225)) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 139654889193596) (lf 35737416605737) (lf 35737416605737)) (lf 7449731143) (lf 130857454665904)) (node (node (lf 51129237069845) (lf 12885426200) (lf 51129237069845) (lf 51129237069845)) (lf 9076653869361651925142) (lf 6241869907) (lf 8389615675)) (node (node (lf 864779649745649808) (lf 15033720928) (lf 864779649745649808) (lf 864779649745649808)) (lf 7084401006900703232156) (lf 8265145767599913156766) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (lf 106115691405495) (lf 59930162520101)) (node (node (lf 15944059559941) (lf 3293511) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 17047249022) (lf 1417261) (lf 1417261)) (lf 127008023044231) (lf 1941739)) (node (node (lf 12147925125) (lf 3473785) (lf 12147925125) (lf 12147925125)) (lf 1466419) (lf 15101206735) (lf 2056403)) (node (node (lf 52228882915351) (lf 10469531676) (lf 52228882915351) (lf 52228882915351)) (lf 4094124083) (lf 15101305051) (lf 114852675792889672658288700))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 126455917625396) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 1062977070777794724)) (node (node (lf 9961593105863934074886) (lf 3539287) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12684992653) (lf 138552827412566) (lf 12684992653) (lf 12684992653)) (lf 1695949) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (lf 11363716799950764785700) (lf 14765670596) (lf 8121147447)) (node (node (lf 8191210140627843104910) (lf 105563719991326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570860085) (lf 9298167940976811278492) (lf 115457138711704186097745982))) (node (node (node (lf 4765048839) (lf 3457327) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 136351656640566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557105825) (lf 9076870068535266164902)) (node (node (lf 7674638256168252850316) (lf 3391845) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819243183) (lf 15772467302) (lf 12819243183) (lf 12819243183)) (lf 100344827939109294114897932) (lf 140203773452495)) (node (node (lf 50029859676187) (lf 9664552976) (lf 50029859676187) (lf 50029859676187)) (lf 11437512784544503578646) (lf 6510272585) (lf 16577650871)) (node (node (lf 53328528744465) (lf 12080930868) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021045) (lf 140202833862871) (lf 70927023611969))) (node (node (node (lf 40133852209159) (lf 3440955) (lf 40133852209159) (lf 40133852209159)) (node (lf 8560081976655523119240) (lf 1597512) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 15638257893)) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 14027448519) (lf 958515)) (node (node (lf 51131384602653) (lf 14362001432) (lf 51131384602653) (lf 51131384602653)) (lf 106115288719541) (lf 14967087323) (lf 17114833147)) (node (node (lf 811043) (lf 15436374118) (lf 811043) (lf 811043)) (lf 1564735) (lf 53332690051105) (lf 3457285)))) (node (node (node (node (lf 1597587) (lf 3162395) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 15771959336) (lf 125905424130181) (lf 125905424130181)) (lf 106115691372703) (lf 107598678076773038304280612)) (node (node (lf 95117487743109) (lf 3162443) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094009381) (lf 15435874376) (lf 4094009381) (lf 4094009381)) (lf 4899528773) (lf 1941613)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 123709085556881) (lf 1728691)) (node (node (lf 86441664369572614550798350) (lf 123155772080156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12685107355) (lf 14832853149) (lf 139105067049149))) (node (node (node (lf 11074183301) (lf 3375401) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 138550545711156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779502624) (lf 108203214782563847118798918)) (node (node (lf 96217938927759) (lf 3277145) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719399) (lf 15033262176) (lf 3288719399) (lf 3288719399)) (lf 1794255) (lf 1957999)) (node (node (lf 118209782210711) (lf 85771570872336) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740181) (lf 14765555860) (lf 7986798679)) (node (node (lf 18144022470673) (lf 117658348077086) (lf 18144022470673) (lf 18144022470673)) (lf 68723839311925) (lf 69825498701855) (lf 140203773386943))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 13087801408) (lf 26940786647049) (lf 26940786647049)) (lf 869299194036617376) (lf 57731273498697)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 16643981419) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 16040960233)) (node (node (lf 120407194837147) (lf 139647641436176) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091763) (lf 5839069209) (lf 16712122600)) (node (node (lf 106113677910173) (lf 12886237248) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472885) (lf 140202833862815) (lf 70926620958785))) (node (node (node (lf 22541666164741) (lf 3408193) (lf 22541666164741) (lf 22541666164741)) (node (lf 385069) (lf 15033983072) (lf 385069) (lf 385069)) (lf 13758931077) (lf 15638257833)) (node (node (lf 29139004465171) (lf 3342703) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 16040714439) (lf 1007715)) (node (node (lf 103914386186381) (lf 876568) (lf 103914386186381) (lf 103914386186381)) (lf 136902151184567) (lf 14967070875) (lf 17114816699)) (node (node (lf 1859747) (lf 16644333688) (lf 1859747) (lf 1859747)) (lf 35738356211759) (lf 123710025113761) (lf 3490055))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 1013431976714698912)) (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 1925293) (lf 1925187) (lf 1925293) (lf 1925293)) (lf 43435608825863) (lf 16712016041)) (node (node (lf 10182728842672787832836) (lf 3506547) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766673) (lf 1712209) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 86871887822876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 68725987057755) (lf 68727732019293))) (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 105565196386356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 130307766132901)) (node (node (lf 112710479093893) (lf 3391821) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686309) (lf 17046683720) (lf 11879686309) (lf 11879686309)) (lf 4899512329) (lf 13429788191944845393964)) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 6107586579) (lf 8389566565)) (node (node (lf 105014032031895) (lf 136349911810076) (lf 105014032031895) (lf 105014032031895)) (lf 16845856923) (lf 139103322218701) (lf 139104060407996))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 12214403126) (lf 127005338443943) (lf 127005338443943)) (lf 11806492703664571285536) (lf 131407277777095)) (node (node (lf 82208726765350394861289480) (lf 3211615) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3154436111) (lf 126459138850916) (lf 3154436111) (lf 3154436111)) (lf 1679437) (lf 13503584176538449985582)) (node (node (lf 1677910037) (lf 105562780467216) (lf 1677910037) (lf 1677910037)) (lf 846777897163571348) (lf 103367511432038389123694614) (lf 16712130775)) (node (node (lf 35736342749201) (lf 15771877406) (lf 35736342749201) (lf 35736342749201)) (lf 68723570810925) (lf 69825364418591) (lf 1148553160883421374))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 10920940892388331913224) (lf 126456722931776) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 680003) (lf 66527500738633)) (node (node (lf 10403094675) (lf 3178857) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 17047576702) (lf 35737416622121) (lf 35737416622121)) (lf 5436465223) (lf 130857723297968)) (node (node (lf 1286173) (lf 11274616856) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 8120770585) (lf 2056315)) (node (node (lf 123705863938193) (lf 14362001443) (lf 123705863938193) (lf 123705863938193)) (lf 139100905971885) (lf 122609976598687) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 13087604776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 15504023779)) (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (node (lf 1532067) (lf 16912449603) (lf 1532067) (lf 1532067)) (lf 98530627489893313900199942) (lf 909419)) (node (node (lf 99516339626117) (lf 3408249) (lf 99516339626117) (lf 99516339626117)) (lf 11879653521) (lf 44535388905489) (lf 2023635)) (node (node (lf 52229017165847) (lf 98966515908636) (lf 52229017165847) (lf 52229017165847)) (lf 1116998273120764072) (lf 68725987057693) (lf 68727329366109))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 117659824472116) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 1062977070778040484)) (node (node (lf 17043571204103) (lf 3359063) (lf 17043571204103) (lf 17043571204103)) (node (lf 12684992677) (lf 14362173526) (lf 12684992677) (lf 12684992677)) (lf 647245) (lf 16980484301)) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 1728659) (lf 8523817079)) (node (node (lf 7010483411371519295630) (lf 92369580261406) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222026781) (lf 14832738461) (lf 115457138711704186634747998))) (node (node (node (lf 4764852231) (lf 3309867) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 126456051843126) (lf 100617059360903) (lf 100617059360903)) (lf 106115691323553) (lf 9076870068535266394278)) (node (node (lf 6493974569610265067656) (lf 3490145) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7449468943) (lf 138553766936676) (lf 7449468943) (lf 7449468943)) (lf 7315497029) (lf 17114718415)) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 1108003719927611542) (lf 17114783927)) (node (node (lf 35736342732817) (lf 11274616867) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 140202833862875) (lf 70927023841345))) (node (node (node (lf 13745036271623) (lf 3506487) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160329) (lf 138551351017536) (lf 128105521160329) (lf 128105521160329)) (lf 1728707) (lf 13282196222757368004680)) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (lf 26941055115281) (lf 7449862223) (lf 129757943038128)) (node (node (lf 51129237069837) (lf 548888) (lf 51129237069837) (lf 51129237069837)) (lf 9076626847213796245654) (lf 8255152219) (lf 8523833435)) (node (node (lf 303139) (lf 15301640227) (lf 303139) (lf 303139)) (lf 9298023808194401697964) (lf 9371954918371161129118) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 125355600674856) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 59930430971941)) (node (node (lf 24740957921293) (lf 3342663) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288703013) (lf 14362001480) (lf 3288703013) (lf 3288703013)) (lf 963883583311200390) (lf 1958123)) (node (node (lf 810733704834072708) (lf 3506553) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691421747) (lf 123709085573265) (lf 2056371)) (node (node (lf 34636696870927) (lf 13087506460) (lf 34636696870927) (lf 34636696870927)) (lf 8254906427) (lf 139103322218715) (lf 114852675792889672121417788))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 56627600613383) (lf 12080472116) (lf 56627600613383) (lf 56627600613383)) (lf 9371810785588751483038) (lf 1892455)) (node (node (lf 87420906365063) (lf 3178841) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906349229) (lf 139652339056726) (lf 15906349229) (lf 15906349229)) (lf 1794253) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785684) (lf 14765670548) (lf 8523800679)) (node (node (lf 8191210140627843072142) (lf 10603749406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570860061) (lf 1826911) (lf 115457138711701987074490430))) (node (node (node (lf 79187223900077411688054791) (lf 3178801) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 869299194305118384) (lf 9076870067985174806694)) (node (node (lf 7674638256168252850312) (lf 3424613) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 140203773452463)) (node (node (lf 10404369013426366930962) (lf 15771762704) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512780695877238806) (lf 8120967255) (lf 2039929)) (node (node (lf 53330676293657) (lf 12214255651) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021021) (lf 123710025162911) (lf 70926889590881))) (node (node (node (lf 40134925950983) (lf 3522875) (lf 40134925950983) (lf 40134925950983)) (node (lf 8560118005452542083208) (lf 14362001475) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715013) (lf 136904835916005)) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 14966989007) (lf 1007735)) (node (node (lf 85837127663781805736280084) (lf 15033171992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974313) (lf 16846135515) (lf 16980599003)) (node (node (lf 1351843) (lf 1335403) (lf 1351843) (lf 1351843)) (lf 35738356244535) (lf 6510321697) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3244315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 136350717116456) (lf 99517413499013) (lf 99517413499013)) (lf 140200686117047) (lf 107598678058756990325784612)) (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 7315234853) (lf 876616) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 68726792429645)) (node (node (lf 17044108140551) (lf 3375485) (lf 17044108140551) (lf 17044108140551)) (lf 3691405331) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 86441664369572614550765582) (lf 125354795368476) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845873339) (lf 139103053766813) (lf 139105000063196))) (node (node (node (lf 13221666949) (lf 3408169) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 139650057355316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806492703664705601584) (lf 108203214782563847118798886)) (node (node (lf 113810124972175) (lf 3342681) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259887) (lf 15772418144) (lf 4228259887) (lf 4228259887)) (lf 1925327) (lf 69826438291535)) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (lf 103916265447589) (lf 1761367) (lf 7986798647)) (node (node (lf 35736342749213) (lf 123155906297886) (lf 35736342749213) (lf 35736342749213)) (lf 35738221912093) (lf 69825364451415) (lf 1148555360443678942))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 12885491776) (lf 57727649128485) (lf 57727649128485)) (lf 869298094524989600) (lf 57731273498665)) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 16644923512) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 16040960177)) (node (node (lf 120409073885339) (lf 10469212184) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091735) (lf 8120885273) (lf 136905708339384)) (node (node (lf 123705863954589) (lf 1335363) (lf 123705863954589) (lf 123705863954589)) (lf 106115557073053) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994736881380318609442) (lf 15301640259) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 125907840311429) (lf 136904835915945)) (node (node (lf 15944596496389) (lf 3482023) (lf 15944596496389) (lf 15944596496389)) (lf 11879702673) (lf 13893165199) (lf 1007699)) (node (node (lf 103914654638229) (lf 1925144) (lf 103914654638229) (lf 103914654638229)) (lf 136901614297257) (lf 14698569883) (lf 16846119099)) (node (node (lf 1351717) (lf 16912449571) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 123709890896033) (lf 3522823))))) (node (node (node (node (node (lf 548883) (lf 3522833) (lf 548883) (lf 548883)) (node (lf 55528088969221) (lf 100066832859176) (lf 55528088969221) (lf 55528088969221)) (lf 69823216705591) (lf 123709957996704)) (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433763) (lf 1597547) (lf 1433763) (lf 1433763)) (lf 56630687899719) (lf 1117020816129425576)) (node (node (lf 99516339626131) (lf 3539315) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 53331750412361) (lf 111830139851395718072385586)) (node (node (lf 8117414157133615939724) (lf 10469269532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 864792845495992488) (lf 68725718605853) (lf 70926889492573))) (node (node (node (lf 2483200005) (lf 3522845) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 12080144436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866551) (lf 128108474179749)) (node (node (lf 112711552966797) (lf 3539279) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 7047094345) (lf 16980484325)) (node (node (lf 30238650327059) (lf 3506557) (lf 30238650327059) (lf 30238650327059)) (lf 12550856883) (lf 12470404365078690807826) (lf 8389566517)) (node (node (lf 122606218076311) (lf 138548935098396) (lf 122606218076311) (lf 122606218076311)) (lf 9224227824150620029082) (lf 123709890863261) (lf 2089087))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 100616656707719) (lf 117659958689846) (lf 100616656707719) (lf 100616656707719)) (lf 106115691421857) (lf 128108608413863)) (node (node (lf 82209907429036952849072136) (lf 3244383) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7449468967) (lf 15301697636) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 17114718439)) (node (node (lf 1677910025) (lf 9664225296) (lf 1677910025) (lf 1677910025)) (lf 828761849185206420) (lf 1108007568553951430) (lf 16712130743)) (node (node (lf 53330676293663) (lf 136350046027806) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810909) (lf 69825364353055) (lf 9408965512754617893054))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 12885778496) (lf 101716168335525) (lf 101716168335525)) (lf 811075) (lf 66527500738601)) (node (node (lf 12013707411) (lf 3260777) (lf 12013707411) (lf 12013707411)) (node (lf 26941189333009) (lf 138555109113976) (lf 26941189333009) (lf 26941189333009)) (lf 7449747535) (lf 1071986469257216176)) (node (node (lf 18143888236565) (lf 12080021528) (lf 18143888236565) (lf 18143888236565)) (lf 7010591510958326464662) (lf 1549304248285069336) (lf 8523849851)) (node (node (lf 123708011454621) (lf 14362632278) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971869) (lf 140202699579551) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 11274879016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216672799) (lf 8634112179769926238370)) (node (node (lf 79174032212100) (lf 3211591) (lf 79174032212100) (lf 79174032212100)) (node (lf 1925307) (lf 16913031292) (lf 1925307) (lf 1925307)) (lf 127008023109831) (lf 876643)) (node (node (lf 10537312389) (lf 3424633) (lf 10537312389) (lf 10537312389)) (lf 12953460881) (lf 53331750395921) (lf 2023603)) (node (node (lf 17044242358287) (lf 100066027552796) (lf 17044242358287) (lf 17044242358287)) (lf 1531963) (lf 68725718491165) (lf 114852675792889672658419804))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 56628003282983) (lf 123157382692916) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 1044961022799544484)) (node (node (lf 25840603766799) (lf 3473751) (lf 25840603766799) (lf 25840603766799)) (node (lf 11611185293) (lf 15772336214) (lf 11611185293) (lf 11611185293)) (lf 745551) (lf 16980484269)) (node (node (lf 84023517546408279781031942) (lf 3408255) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 14698602707) (lf 8121147495)) (node (node (lf 8191075032088930599054) (lf 98966650126366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311931) (lf 16980353181) (lf 115457138711704186634747966))) (node (node (node (lf 2617434119) (lf 3326251) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 12214689846) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 8781695141208057757862)) (node (node (lf 7674566190327676371080) (lf 3514795) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 91277957943850287122137102) (lf 139653278580836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5167947789) (lf 17114718383)) (node (node (lf 17044376608787) (lf 123154966773776) (lf 17044376608787) (lf 17044376608787)) (lf 11437260579116744491030) (lf 1108007568553853078) (lf 16577781975)) (node (node (lf 53330676293661) (lf 11275624488) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 123710025195679) (lf 70927023808609))) (node (node (node (lf 40133315338247) (lf 3522871) (lf 40133315338247) (lf 40133315338247)) (node (lf 6789194545579406164104) (lf 139650862661696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1859779) (lf 13282196222757367775272)) (node (node (lf 12013756563) (lf 3342701) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 7449731087) (lf 974965)) (node (node (lf 51131384569883) (lf 1597464) (lf 51131384569883) (lf 51131384569883)) (lf 9076653869361651826838) (lf 6376087635) (lf 8523833403)) (node (node (lf 319523) (lf 15302156388) (lf 319523) (lf 319523)) (lf 9298023808194401632412) (lf 9371950412022486253726) (lf 3391749)))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 126455112319016) (lf 99517145063557) (lf 99517145063557)) (lf 140200686117051) (lf 59930162274341)) (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094042157) (lf 15033172040) (lf 4094042157) (lf 4094042157)) (lf 1035941177349128326) (lf 1925347)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 14027448465) (lf 1859795)) (node (node (lf 86440483642843358226989070) (lf 10469572636) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 94905178124558541550665754) (lf 123709890977949) (lf 114852565098911132447113276))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 15772057652) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 61029942616103)) (node (node (lf 96216999387271) (lf 3211609) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 125359358771296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1925325) (lf 130307497500845)) (node (node (lf 100615985488007) (lf 3539327) (lf 100615985488007) (lf 100615985488007)) (lf 11363716796102272647188) (lf 14094467220) (lf 8523800663)) (node (node (lf 1318945) (lf 13087522846) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 69825498701915) (lf 115457101795695841518534718))) (node (node (node (lf 9597689991) (lf 3227955) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (lf 869299194305118368) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 3457381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 140203773255855)) (node (node (lf 87421711769747) (lf 136349106503696) (lf 87421711769747) (lf 87421711769747)) (lf 11437512784544503480342) (lf 6510272537) (lf 13872528070710259515496)) (node (node (lf 53330676293649) (lf 12215148598) (lf 53330676293649) (lf 53330676293649)) (lf 106115557138605) (lf 140202833862863) (lf 70926889590849))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560118009301034123400) (lf 14362894422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953832472922519257092) (lf 128108608659625)) (node (node (lf 15944596496403) (lf 3285391) (lf 15944596496403) (lf 15944596496403)) (lf 11879702697) (lf 16040730831) (lf 974931)) (node (node (lf 85837127663781805736230924) (lf 15301640216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614297269) (lf 14832853147) (lf 16980598971)) (node (node (lf 1368227) (lf 1925283) (lf 1368227) (lf 1368227)) (lf 35738356244511) (lf 106390194929471084095471648) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3277083) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (lf 106115691307167) (lf 107598678076771388835266596)) (node (node (lf 112710479126669) (lf 3244363) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315365933) (lf 1925192) (lf 7315365933) (lf 7315365933)) (lf 5436416071) (lf 68726792429613)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 15101206673) (lf 8389599349)) (node (node (lf 105014166282391) (lf 126454307012636) (lf 105014166282391) (lf 105014166282391)) (lf 12819325083) (lf 15101305037) (lf 139105000063164))) (node (node (node (lf 13221798021) (lf 3424553) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806492703664705601568) (lf 108203214755541699262988326)) (node (node (lf 113811198713999) (lf 3391835) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719375) (lf 136354475212896) (lf 3288719375) (lf 3288719375)) (lf 1794243) (lf 69826438291503)) (node (node (lf 819742003734659206) (lf 10939924496) (lf 819742003734659206) (lf 819742003734659206)) (lf 103916265447573) (lf 5839151175) (lf 7986667575)) (node (node (lf 18144022437905) (lf 125354929586206) (lf 18144022437905) (lf 18144022437905)) (lf 68723839311917) (lf 52232909938719) (lf 1148555360443678910))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (node (lf 10920940892388331929636) (lf 117660629778496) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1597507) (lf 66527500755017)) (node (node (lf 5570224147) (lf 3424615) (lf 5570224147) (lf 5570224147)) (node (lf 16040452239) (lf 16912449643) (lf 16040452239) (lf 16040452239)) (lf 13758931085) (lf 15906709713)) (node (node (lf 837756402579759250) (lf 10603446296) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802505339063) (lf 8120967241) (lf 16712122552)) (node (node (lf 106113677910161) (lf 1597603) (lf 106113677910161) (lf 106113677910161)) (lf 139101174472877) (lf 122610245099679) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 3473729) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433773) (lf 15302418532) (lf 1433773) (lf 1433773)) (lf 15369543813) (lf 16712016101)) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 16040845519) (lf 1007667)) (node (node (lf 103914386137229) (lf 16643981336) (lf 103914386137229) (lf 103914386137229)) (lf 106115288703145) (lf 16846119067) (lf 9372081034554964132026)) (node (node (lf 29140078370853) (lf 16912769148) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 123709958095056) (lf 3178761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 105564391079976) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 123709823778976)) (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1532079) (lf 16643981379) (lf 1532079) (lf 1532079)) (lf 56629748359175) (lf 1925227)) (node (node (lf 10537312403) (lf 3252619) (lf 10537312403) (lf 10537312403)) (lf 11879686289) (lf 44535523123217) (lf 2056439)) (node (node (lf 8117414157133615890572) (lf 10940022812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1116998273120780468) (lf 68725987057741) (lf 70926889492541))) (node (node (node (lf 4630683653) (lf 3359007) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 13087703092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866527) (lf 130307497435301)) (node (node (lf 918828891648401540) (lf 3227987) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686285) (lf 125358687682646) (lf 11879686285) (lf 11879686285)) (lf 5436416009) (lf 15906676941)) (node (node (lf 30238650327047) (lf 3539325) (lf 30238650327047) (lf 30238650327047)) (lf 12282388627) (lf 1761491) (lf 7852564533)) (node (node (lf 105014032031887) (lf 139648446742556) (lf 105014032031887) (lf 105014032031887)) (lf 1548349) (lf 139103322218653) (lf 70927023726655))) (node (node (node (lf 1543626759) (lf 3244331) (lf 1543626759) (lf 1543626759)) (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (lf 106115691389105) (lf 131407143297191)) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228243471) (lf 15772450916) (lf 4228243471) (lf 4228243471)) (lf 7315529805) (lf 16040911055)) (node (node (lf 1677893641) (lf 13087408144) (lf 1677893641) (lf 1677893641)) (lf 846776247694688404) (lf 999917328870719638) (lf 17114783975)) (node (node (lf 18143888220177) (lf 138549069316126) (lf 18143888220177) (lf 18143888220177)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 70927023841401))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 15772155968) (lf 101716168335497) (lf 101716168335497)) (lf 1614019) (lf 57731139051561)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622097) (lf 139654620758136) (lf 35737416622097) (lf 35737416622097)) (lf 6375989319) (lf 130857723101360)) (node (node (lf 33537051025429) (lf 12214255640) (lf 33537051025429) (lf 33537051025429)) (lf 9076653869361651925158) (lf 6376104027) (lf 8389615707)) (node (node (lf 123708011454609) (lf 15033172003) (lf 123708011454609) (lf 123708011454609)) (lf 139100905906333) (lf 140202699514015) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (lf 69823216607263) (lf 1876069)) (node (node (lf 92368171745412) (lf 3227975) (lf 92368171745412) (lf 92368171745412)) (node (lf 1053944579064430754) (lf 17046683715) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 118211393151111) (lf 1007723)) (node (node (lf 12147990677) (lf 3449251) (lf 12147990677) (lf 12147990677)) (lf 7084346957107568115856) (lf 53331750363153) (lf 2056419)) (node (node (lf 34636696870935) (lf 105563585773596) (lf 34636696870935) (lf 34636696870935)) (lf 4228358203) (lf 12839366271999406604316) (lf 114852675792889672658419772))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546759) (lf 125356405981236) (lf 30239321546759) (lf 30239321546759)) (lf 140200551768223) (lf 1062975421309026468)) (node (node (lf 43432789811215) (lf 3490135) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703106) (lf 15906480301)) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (lf 11363464594523139899412) (lf 14430134419) (lf 8121147479)) (node (node (lf 8191210140627843104918) (lf 100066161770526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 139103053652125) (lf 115457138711704186634616894))) (node (node (node (lf 4764917767) (lf 3391789) (lf 4764917767) (lf 4764917767)) (node (lf 127005875298439) (lf 15772074038) (lf 127005875298439) (lf 127005875298439)) (lf 106115557171361) (lf 9076843046387410583718)) (node (node (lf 7674638247921714299016) (lf 3375461) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702695) (lf 15435915366) (lf 11879702695) (lf 11879702695)) (lf 7315628109) (lf 16040714415)) (node (node (lf 32437673631771) (lf 126453501706256) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578662) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 35736342700049) (lf 12080021539) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665309) (lf 123710025162959) (lf 70927023808577))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 22541666164743) (lf 22541666164743)) (node (lf 8560118009301034123428) (lf 589891) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 13282196222757233557544)) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (lf 11215841098488869093392) (lf 100949364644900102929432590) (lf 1007733)) (node (node (lf 51129505521685) (lf 589848) (lf 51129505521685) (lf 51129505521685)) (lf 9076653868811560468630) (lf 104576584825608357357961242) (lf 8255135803)) (node (node (lf 417827) (lf 15435874339) (lf 417827) (lf 417827)) (lf 9298010295745849426076) (lf 1843297) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 11275165736) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 107598678076773038304280644)) (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315267629) (lf 15301640264) (lf 7315267629) (lf 7315267629)) (lf 1035945575395639430) (lf 2056427)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 15101206733) (lf 1859763)) (node (node (lf 86441664369572614550798358) (lf 117658213859356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341499) (lf 16980353243) (lf 114852675792886373586534460))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137479) (lf 136351522422836) (lf 56628540137479) (lf 56628540137479)) (lf 1581121) (lf 61029808136231)) (node (node (lf 113809185431687) (lf 3227993) (lf 113809185431687) (lf 113809185431687)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 118208171532423) (lf 9663873040) (lf 118208171532423) (lf 118208171532423)) (lf 11363716799950764670996) (lf 120960373522580) (lf 8523800631)) (node (node (lf 18144022470681) (lf 10603790366) (lf 18144022470681) (lf 18144022470681)) (lf 35738221977629) (lf 69825498701903) (lf 140204578693311))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 12885450816) (lf 26940786663461) (lf 26940786663461)) (lf 869299194305052832) (lf 66527500755045)) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 11745419407) (lf 139653412798566) (lf 11745419407) (lf 11745419407)) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 102815008792731) (lf 138548129792016) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730988573316399126) (lf 8120885321) (lf 136905775456441)) (node (node (lf 88521357631633) (lf 12885426211) (lf 88521357631633) (lf 88521357631633)) (lf 106115557138589) (lf 123710025097375) (lf 70926889394241))) (node (node (node (lf 40133315338245) (lf 3375425) (lf 40133315338245) (lf 40133315338245)) (node (lf 8560118009301034107016) (lf 15033172035) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369609413) (lf 16712016103)) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 14966972615) (lf 974899)) (node (node (lf 121506840682651) (lf 15435874328) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719529) (lf 16846151899) (lf 17114816731)) (node (node (lf 1466531) (lf 16643981347) (lf 1466531) (lf 1466531)) (lf 69823350956091) (lf 123710025212065) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 139649252048936) (lf 125905692565637) (lf 125905692565637)) (lf 140200686117039) (lf 107598678076773038304034852)) (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315234829) (lf 16643981384) (lf 7315234829) (lf 7315234829)) (lf 4899528713) (lf 68726792233005)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 6107619411) (lf 8121131109)) (node (node (lf 122606352326807) (lf 10469859356) (lf 122606352326807) (lf 122606352326807)) (lf 16845889723) (lf 16980386013) (lf 139104999932092))) (node (node (node (lf 7231862348606289805445) (lf 3457321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 12214362166) (lf 100617059377319) (lf 100617059377319)) (lf 96718788228421268288176160) (lf 108203214782563847118569510)) (node (node (lf 927837191354310790) (lf 3178845) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 1925339) (lf 69826438094895)) (node (node (lf 963857191810515078) (lf 98965710602256) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716973625493) (lf 6376054807) (lf 17114800375)) (node (node (lf 35736342749209) (lf 126454441230366) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 69825364451359) (lf 1148555360443547838))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 10920940888539839889416) (lf 123158187999296) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 565315) (lf 66527500754985)) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8781505959783715618958) (lf 16913358972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15906611405) (lf 15906709681)) (node (node (lf 981886983818403986) (lf 286744) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 6510157849) (lf 136905708339384)) (node (node (lf 123705863954577) (lf 589859) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472861) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417379) (lf 15435874371) (lf 1417379) (lf 1417379)) (lf 1026932878448541828) (lf 15638241449)) (node (node (lf 29138736029701) (lf 3391859) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 14966972559) (lf 811091)) (node (node (lf 6936696433977169445004) (lf 16912449560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184565) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 55528357437477) (lf 17046683683) (lf 55528357437477) (lf 55528357437477)) (lf 35738356146207) (lf 1013431976714698912) (lf 3244303))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2bae0dd83fb0879 0xd961b2870d06d9 0x42c10d83e10691 0x2bb618f836886db) (w 0x2bbe08582150691 0x1034578c7650f5d 0xab40bf4af38e6e 0x107c1474af58556)) (q (w 0x1bec3d74415882a 0x247c46846f58dea 0x1d242f085448df7 0x22ae49588aa91a3) (w 0x2bde31e870106a5 0x2bca57cc92b10c5 0x247257dc5b90f92 0x8ac1a74afd923e))) (q (q (w 0x211c105827b0816 0x1f843ee87e3105e 0x2bfe39b80070fb6 0x2c0638687170c95) (w 0x2c0e38587110f75 0x14cc352803b08fd 0x14a43b9879b0a62 0x61c1cc8160960b)) (q (w 0x1bf41a84b078302 0x1c442994b098f5e 0xd42586c79b1617 0x2c460958b0f8626) (w 0x1522589c7710f35 0x24ac4944b158e92 0x554082817e962f 0x151c385854c9633)))) (q (q (q (w 0x153607e83328a8f 0x271a58dc7070f35 0x2c7655f8a6b03c2 0x104e209841d051d) (w 0x207a58fc6090c71 0x24ac484481f923e 0x1dc43cf4b219252 0x27140f08a689647)) (q (w 0x243c4104b25957a 0x247c43c4b2790b6 0x1d7439f8aa29653 0x2cb648c889a9657) (w 0x23f63fb88fd0e09 0x216a597c7cf0f5d 0x2be442b485b921e 0x1d2c21683689663))) (q (q (w 0x258c1bb89689667 0x23344654b3592ce 0x2cde59488589197 0x25f259cc75106d1) (w 0x2cee4b189690706 0x1e7259ec5d30a91 0xff43d74b3f8ee2 0x2d0e2cf85fc9683)) (q (w 0x21da5a2c92b10ed 0xbf41474b4795f2 0xb1c161834e85fb 0xb1e431834e8587) (w 0xcd2052c0a50309 0x1bc41974b498626 0x1d0c559432f866e 0x16cc2fa43378e7e))))) (q (q (q (q (w 0x2d3635287a29697 0x208a3f3c7e71015 0x231c44f47f38fe6 0x202e13d84af1096) (w 0x2a4c411c7430eb9 0xdaa5a8ca9f169f 0x1d143ae4b53848a 0x2d5e191834296ab)) (q (w 0x83c1a44b598212 0x2d761ec879e96b7 0x213613d87eb1099 0x2d7e42c891f1215) (w 0xda25b0c5270a65 0x1c0430d4b638e96 0xf961f2879e96cb 0x14ca5b3c775051d))) (q (q (w 0xa8c1474b698b5a 0x2db648f885896d7 0x2a264fc8a890035 0x2dbe2d786ab0f45) (w 0xa3a5b8c23f06c9 0x2d144944b73884a 0x2d1639f87589253 0x1e8a30ec61d12e9)) (q (w 0x243c4864b758d32 0x1d545bcc87b16ef 0x151a5bec44116f7 0x24ac46c4b7f8ba6) (w 0x1eba5c1c8cf1703 0x2e0c31e4b858ed6 0x2e263b9857e970f 0x9ea5c5c5a30bf9)))) (q (q (q (w 0x1cfc3ae484b9096 0x2e3e2cf8b22971b 0xf925c8c5750c01 0x13642604b938b4e) (w 0x181430384f70ae2 0x26a44da801a972b 0x2e5e3a8836a936b 0x24825cccb470879)) (q (w 0x243c490485b90b6 0x216e42d87909737 0x16043c84b9d865e 0x2e8657c891a973f) (w 0x246c21e85f30f21 0xd3c431892b10ee 0x2e8e3b283fd0e6e 0x1cdc3c88ba1069d))) (q (q (w 0x259a5d0c76507fa 0xd3a5d2c96506ea 0x2e641a74ba787fa 0x24725d4c73707fa) (w 0x2eae21e8b299652 0x191632287410eb1 0x2eb642c891f1075 0x2ebe41e890f10f5)) (q (w 0x21b42a187f51161 0x2ece3bd871a9763 0x152401d80e10035 0x15cc2bb85310a66) (w 0x7144ae4bb58a4e 0x12bc59688f0976f 0x9725ddc6c11773 0x1dc43dd4bbd83f6)))))) (q (q (q (q (q (w 0x24bc4878866977f 0x2f063d7834f10cf 0x1f825e1c083126d 0x2f160038847120e) (w 0x20f25e3c3e3051d 0x160429b483d921e 0xf461e88bc69793 0x1e3a5e3c3130661)) (q (w 0x1be430c4bcb923a 0x2f3e18f8344979b 0x3325e8c313069d 0x1cdc5e84bd3813a) (w 0xf4c1f3828e97ab 0x2f66101861a97af 0x3c23f4c7eb0fd1 0xaac14747eb8646))) (q (q (w 0x2bb41a283430846 0x23344574bdb863e 0x2d5e0828b56915f 0x1c6a5eac3fd17a9) (w 0x199c30d4bdd8ee6 0x104422a4bdf8406 0x2f8e48d879097c3 0x1e425f2c6a70c51)) (q (w 0x2cdc21e4be79756 0x13025f5c33317d3 0x1ba437184f10d5e 0xaa43704bed88d2) (w 0x1cf45884bef8dd2 0x1b845f786b69623 0x2fce3bc828e97e3 0x2f2a594cb290f1d)))) (q (q (q (w 0x233444b4bcb8fde 0x205e3fa8816912f 0x116c22c83db0825 0x1f840034bf583b2) (w 0x1fdc16347e18fc6 0xb541678452858f 0x1ba426b86b68fc7 0x55c0d747f78dc6)) (q (w 0x2ece2968bb297ef 0x26525fcc4cb0f19 0xd025fdc989010a 0x1fd44204bfd863e) (w 0x21b63fa886c9083 0x21825ffc243051d 0x2f1413d47f58fea 0x2f1634c878c90c3))) (q (q (w 0x2f3a600c21d17f9 0x211c13d4bcf86ea 0x300e380834e908f 0xa3a44ec89d095d) (w 0xf3c1474c058792 0x5642bf4c0787c2 0x302e3bb85df1813 0x20ea606c6a50c55)) (q (w 0xe41a14c0f8df6 0x304e15583429823 0x225260ac737174d 0x3b4194489591f6) (w 0x305e1ba8bfc81db 0x18aa60cc37515d9 0x4741aa4c1b8d66 0x1bf43d74c1d8e6e))))) (q (q (q (q (w 0x1a5d3cba7183f 0x30723edc7dd0fb6 0x23ec41f47dd881a 0x2fce34b8bf2907f) (w 0x204260ec3bf0879 0xfec1aa4811921e 0x1dc43de4c218e7a 0xd5437b834c9847)) (q (w 0x29741bc8a44869b 0x309608f89ae86ab 0xd4a613c2b307d1 0x16042994c298626) (w 0x165c2604c2b81e6 0x149c29a853309b2 0x18b2616c4690926 0x1bc45f34c2f88fa))) (q (q (w 0x30c63b28ba907fa 0x30ce101866704bd 0x3425cccb9917a1 0x1bf43c84c358136) (w 0x247461cc333186f 0x20623f7c7ef10b2 0x47c4db4819922e 0x216618380d0823f)) (q (w 0x26aa48ec47d0a71 0x14da61dc9b7010a 0x30ca61ec33301e6 0xc9c38d4c3f810a) (w 0x5540784c418a56 0x217c61c4c43820e 0x20e2492c725124a 0x218e4318c399256)))) (q (q (q (w 0x15225f4cbe90661 0xe8438d4c458a4e 0x2cb44614c478746 0xe641f548c3895e) (w 0x2cb6176844287d7 0xfb2602c3d51809 0x2cc41994c498556 0x11045a3834c9897)) (q (w 0x313e1ba875a989b 0x14e2628c5d30bfd 0x149c29a4c5388de 0xefc0e4844298ab) (w 0x3166297871a98af 0x1eba62dc1b50879 0x186262ec5c30806 0x1b8a62fc3350e02))) (q (q (w 0x982630c6e909ae 0x4c09f4c63810a 0xbdc6024c65802e 0xd02633c45908aa) (w 0x1c1c386879d0c46 0x1d6a311c7610eba 0xbe422c4c698cfa 0x53c0a8880a98d7)) (q (w 0x31be487892e98db 0x1d6e3a086770eb5 0x31c613e82810865 0x31ce0058009027d) (w 0x234a63ac09b030d 0x151263bc78f1736 0x304460b4c798b9e 0x17242a24c11863e))))))) (q (q (q (q (q (q (w 0x14bc2a54c7b8a5a 0x29263ec7510266 0x4cc54440a58b4a 0x106c2e887be98ff) (w 0x1fc4a44c818ea2 0xf6c1474c83810a 0x17643df43cb8796 0x3216182828e87b7)) (q (w 0x116a643c30508b5 0x19c1b54c8983ca 0x1af44054c8b80ca 0x182c3254c8d8d76) (w 0x1bfe37f8542991f 0x150a648c57502bd 0x21a445683570e06 0x1ed437e83568e07))) (q (q (w 0x243c47d892f10d2 0xf2a1abc8dd11be 0x324e22c845b082e 0xbe414783cb17c1) (w 0x30125f0cc93060a 0xf546434c9585f2 0x4ac2e18702990f 0xd5c31d4703881a)) (q (w 0x234e48788d286af 0x104a637cc6f11b9 0x325e22a845b060a 0x181246fc8fb11bd) (w 0x174c3024c998a22 0x14442e786049937 0x17242ca8600993b 0x236661c88d8993f)))) (q (q (q (w 0x53405580ad10c1 0x6e40cb819b029e 0x235647d88d49873 0xd141a183971891) (w 0x104c16784589893 0x104a650c3d5180a 0x328e22a845b0606 0xbdc16fc0b905bd)) (q (w 0xf546028ca10826 0x105c6424ca19946 0x321622a845b0822 0xa3a486cb9b1219) (w 0x55c1d24b9b8822 0x1d2c20d8366994b 0x19a432f8a98994f 0x32ae352879c9953))) (q (q (w 0x1ef25b5c2d116d5 0x32b63a386530e1e 0x1eea635c41518d5 0x1c5c1a24caf8d8a) (w 0x1fa63f480069963 0x5cc0ba809318d9 0x17442a34cb38372 0x31b41e38cb2996b)) (q (w 0x66c0cb80af015a 0x20860dc88211052 0x3012414c24f06d5 0x32de22d8459082e) (w 0x10ca65cc0b90365 0x10ac5b94cbb872e 0x32f614383ec96e7 0xd9a65fc2210689))))) (q (q (q (q (w 0xb541b54cc185b2 0xa3c16ac31f15da 0x1b9a661c7070eea 0x182431d4cc58d32) (w 0x33263a78aec998f 0x332e57682d51975 0x2c52609cc130689 0x1a943174ccd8ba2)) (q (w 0x24cc4578542999f 0x2206441888099a3 0x2bb221fc935087e 0x147406a4cd396e6) (w 0x1214304863c99ab 0xb545ed8cca99af 0x334a66cc31f0686 0x1ce466b4cd38e96))) (q (q (w 0x1d943e5879099af 0x106c3a58aec99b7 0x337e5f987bc99bb 0x338602c805f0195) (w 0x1162671c559153d 0xd9a672c1e10826 0x243c46e4ce780c6 0x243e2cf853291bb)) (q (w 0xa3a674c5b30c01 0xfba675c3dd079a 0x1922676c27d050e 0x220c4164cef8c16) (w 0x33c63b287ac905b 0x263262ec76518b9 0x2fca679ca53077e 0x33d63e187bf0d9a)))) (q (q (q (w 0x267656a83bf1339 0x33de55083bf1329 0x321665b8c951909 0x1efa64ac70f0c5d) (w 0x32de5f9828f084e 0x1f063e087070f85 0x8923e1c5c315e1 0xd60f98035055a)) (q (w 0x1df2194c1f70651 0x1a4c36b477d8d2e 0x125623484948daf 0x124a306c46d0c19) (w 0x119c23f449388d2 0x94e0fa825288ff 0x125a128c1f504a1 0x1a4435b449788d2))) (q (q (w 0x8960f982248d6f 0x89a111c1f30445 0x1d1460c422783e6 0x33e63a187589833) (w 0x313a076c3a101d9 0x1d0c3af43a18e8a 0x33761b88cdc99f7 0x1a8a5b5c1f316d5)) (q (w 0x1a2435046a38d12 0x8e60f682388d43 0x8ea11ec1ed0479 0x7bc18e423b83da) (w 0x14962318524863b 0x1b0a245c4610915 0x117c23a46c38d16 0x1b0634586c088eb)))))) (q (q (q (q (q (w 0x832105c1eb0415 0x1c845a4420d83d6 0x30461ba8c109693 0x2cba66bc65919ad) (w 0x1cdc5a04b2f8e56 0x2f7e3938bde9683 0x3172610c12b1841 0x1cdc3814c5d8e6a)) (q (w 0x1f0e39a87c28e07 0x2fb25cac4671729 0x7746514bed8506 0x2c1625e8b049947) (w 0x2ed25e0c7371781 0x1f2c61844bd897a 0x30c63458c8c976b 0x2e82646c1dd1941))) (q (q (w 0xb545ed4ba18f96 0xd5e39d835697b7 0x1a57fc1eb15fd 0x1f7c00347e58fca) (w 0x1f7e3f68028800f 0x14a014c7f10051 0x1fec02947ed8ff2 0x37e40380de80a7)) (q (w 0x9ea3f8c84304f5 0x212413d47f9908a 0xa8642782a084f7 0xc72166c8510599) (w 0x21bc1ca431d90aa 0x201e43883948ff7 0x12ba1cac8730729 0x226c25748439132)))) (q (q (q (w 0x212644f84ae908b 0x1342257c8a1095d 0x229427744d19146 0x213e453852489df) (w 0x15ba292c8a90a49 0x23fc382456f917a 0x2156482870490a3 0x1c12437c9030e09)) (q (w 0x24ac41347059202 0x1fee49587fa904f 0xa823efc91f0fbd 0x247c26842a1923e) (w 0x15be48f856e89a3 0x200a428c91f10a1 0x23ec014480391f6 0xb3647d82cc8053))) (q (q (w 0x20aa40ac8cd1029 0x23343f6482b919a 0x209644188248fdb 0x14a402c8831009) (w 0x220c06f40539106 0xe56441839481bf 0x1fc2438c91711dd 0x245c42147f1922e)) (q (w 0x20c648c88309087 0x1fe2003c919000d 0x246442247f99232 0x20d64838834908b) (w 0x223a439c907110d 0x241c45b4883920e 0xc76483831c910f 0x2392427c907109d))))) (q (q (q (q (w 0x23d413d488f91ea 0x2226463888884f7 0x1f92448c8c71121 0x231c42447e5918e) (w 0x200643a88009093 0x6a25bc4b70035 0x119c00d446b88d6 0x21d6542801a88cf)) (q (w 0x6a22ec45d0035 0x11b400d446988d2 0x2266505801a88db 0x6a44dca7d0035) (w 0x296400d489f94e2 0x228e546801a9143 0x6a452ca910035 0x290400d48a794ea))) (q (q (w 0x22de540801a9153 0x6a45ec96d0035 0x289c00d48c794f2 0x23964a3801a919b) (w 0x130200dc9930035 0x277426040198032 0x3e00784c091df 0x23ba00ac0150981)) (q (w 0x7e430644c193ea 0x3b60fb80ec8c1b 0x117243ac9f310e9 0x7e4236445d93b6) (w 0x22664e6889888db 0x227a44dc9ed1135 0x2764450489f93c2 0x228e4fe88a29143)))) (q (q (q (w 0x229a452ca011149 0x275445448a793ca 0x22de4f888b69153 0x231a45ec9611179) (w 0x274446648c793d2 0x239649e88e4919b 0x317200dc9870035 0x12cc58248ef8f96)) (q (w 0x12f638384bc91eb 0x11aa47dc20318bd 0x1b2c47fc015001e 0x110a480c52b1606) (w 0x80c30f490396f6 0x80c5b28330920b 0x24042ea88fe920f 0x14ac29486910d56))) (q (q (w 0x23fe2cf8533161a 0x24063e7840316f9 0x245e1db83b91349 0x24663348665152d) (w 0x247e18b831510c1 0xd14609802f0449 0x2db437d89069257 0x6454449078e4e)) (q (w 0x24f656d800f002a 0x251e1fd812b06a1 0xd424b6c74f0c9d 0x175400a499390da) (w 0x103458849d58b96 0x304c1f6834293bb 0xcca4f6c7130ef2 0x27d6189875516be)))))))) (q (q (q (q (q (q (q (w 0x10f2500cb7316c5 0xedc4814a0b96f2 0x282e50587549207 0x10c2513c7cf0806) (w 0x1dc45df87bf05b6 0x25428584d09483 0x134634d858d08e2 0x26da285c2150689)) (q (w 0x290a52cc9bd0cc6 0x262a538ca490cc6 0x17f253ac3b9077e 0x29f62ea8a798a22) (w 0x2a064db83fb1485 0x2a1638f8721145d 0x182c36282470c95 0x2e6a546c74b0cfe))) (q (q (w 0x116c22a82f70606 0x2a4620b84588607 0xbde1818ceb05ee 0xdaa582c46f0a6d) (w 0x1d4409d8b5f99c2 0x2de601c834096c7 0x1e8c3cf82a916cd 0x8b411988608553)) (q (w 0x2dee3b887be96cf 0xd0c01c82af0449 0x1e8c3cf87130682 0x2e6e08c87e096fb) (w 0x152a2dac5b51709 0x8c46634b858e22 0x317e1908ca498bb 0x2c26206811d1611)))) (q (q (q (w 0xc8c297813101e1 0xd42078c10502aa 0x2dea650c1190636 0x1dd43cf4cfd8e92) (w 0x3406151822499ff 0x18f2681c4dd0151 0x341e3048d058462 0x16b4684c10f0a65)) (q (w 0x343608885329a17 0x2282687c0f50fc9 0x344600780150032 0x32a689c6fd069d) (w 0xda268ac0b30136 0x101c3d74d1786e2 0x2e6e0908b9a9a33 0xd425e4c0f31791))) (q (q (w 0x2c5c4064d1b823a 0x1a3c3c78adc9a3b 0x3cc2994d1f8d12 0x137401b847e9a43) (w 0x348e08781870a6e 0x1e42692c68f0f19 0x34a61d98d278ed2 0x2a22695c7490f89)) (q (w 0x31fa696c131026e 0xafc3d64c7f8276 0xc7c1c44d2f8576 0x1a8a698c349068e) (w 0x34ce344884311ce 0xaec15c8d131a5d 0xbc43f888529a6b 0x11d43f4888a85e3))))) (q (q (q (q (w 0xb7e21482de9117 0x33d2346c68d0c31 0xdc420d845307aa 0x34e6380863c9a6f) (w 0x97a692c6891a49 0x1e5a69dc1ed03d6 0xeb46934d3d852a 0x13e027863c9a7f)) (q (w 0x350615f82b9198d 0x13a6a1c8d51221 0x131423a404f809a 0x351e1f8834e9a8b) (w 0x185a6a4c6c50dd1 0xf645fe4d4b8c12 0x1b143e04d4d86e2 0x354629385369a9f))) (q (q (w 0x10f2346c6890d19 0x149c6844d5387ee 0x1e0c30888fc9aab 0x1e0e18f8d168c23) (w 0x10f268bc03d08cd 0xdba6abc3ad07ea 0x1ab41124d59849a 0x3576012825e9ab7)) (q (w 0x1f1269ec2971a79 0x1d443c14d5f8d8a 0x204c41f82609ac3 0x345e0f98d169ac7) (w 0x34426b2c13906dd 0x1db43d64d1194ce 0x35a608e83529acf 0x35ae29a84d90b61)))) (q (q (q (w 0x2cfa6b6c6cb177d 0x3426b7c3e30d5a 0x1a826b8c0bb0a2a 0x1b026b9c84911d6) (w 0xeb46a94d7591f2 0xb8c174884a9aa7 0x1b24126864a9aef 0x34dc1828cf49af3)) (q (w 0x229a69bc74b0836 0x2ab400c800f002a 0x1ec439986c09af7 0x2ebc1304d7d8f5e) (w 0x8ac1fc8baf8882 0x360638787c49aff 0x360e3a88c7f0a91 0x15846c2c55f153d))) (q (q (w 0x3626440843c9b0f 0x23c41fb876d1af9 0x1ec26bec8451016 0x24a43d8c7b30de6) (w 0x1f946bb47b38882 0x317463787b09aef 0x1bf45a04d8b8e6e 0x363657c8b1706a2)) (q (w 0x33d26c7c73b18b9 0x23641304d91882a 0xbe420a8cde91b3 0x2c5c3d74cdf860a) (w 0x3656118825e9b27 0x196c62e84e90c79 0x13a6118873b0c12 0xc6418d840910c1)))))) (q (q (q (q (q (w 0x102608e8d69069a 0x7fc12e82970c31 0x1bec6b484090de2 0x238446d886d1082) (w 0x45424085468813 0x365e448884a98bb 0x2bee3ee886715f5 0x208a6ccc14d000d)) (q (w 0x136423f4d9b86ea 0x4246cec5330a6a 0x75c0664d9f8016 0x12e405d85150b62) (w 0x2eae5d58cda9b43 0x12546d1c67719f1 0x36962f7877f1b42 0xf446d3c7750f39))) (q (q (w 0xc1c17d86df051e 0x33e405d8515019e 0xdc6d28aa1185a 0x444299853509b2) (w 0x1946cf813d113e 0x1d0c29385490a8a 0x32da616ca9d13c2 0x35bc67e8bbf05b6)) (q (w 0x11046508d769b4b 0x24d4440886d1aa6 0x35de1fe873715e2 0x110440082bd0161) (w 0x20ac43b88930336 0x13a44358af90916 0x8c4204834d0c7a 0x19dc54c86090e76)))) (q (q (q (w 0x277c3eb8cf90caa 0x65a15eca6f1536 0x122c415888d1b32 0xd3431e84e910d6) (w 0x182439d82310812 0x2fec32a86771532 0xaf45508d0b19f2 0x1e412a8c3b1502)) (q (w 0x2a6c4ef807f00de 0x214521852714de 0xba41d58d96857b 0x18f4220843d0916) (w 0x21a457c88df10ee 0x362c1a686bb0d7a 0x19dc54c86090462 0x342c67c8bfb0caa))) (q (q (w 0x1cdc1fe8d771542 0xaf42f28aa30fa2 0x366c5218c2d0b66 0x2a6c53781450a4e) (w 0x320c54b8a5b13be 0x1a4042807900de 0x8920a2cd8704aa 0xaf61ba8bfd1822)) (q (w 0x10262a280650279 0x149c6cf88018a92 0x1edc38d488d8e86 0x332c63882bc9127) (w 0x3c23f42bd9832 0x14cc29a84d917f7 0x30ee43688e09823 0x10bc67a4ccb869e))))) (q (q (q (q (w 0x162c1df8be69aef 0x2ca421e4be78fae 0x35fe1718d7e9653 0x186a6c5c2c71071) (w 0x7ac0f88d3b181e 0x365e39b87ac981f 0x366654085e51545 0x1cdc57c8b17174d)) (q (w 0x2a8c2f289b6974f 0x36ae6d18a989b53 0x1cec11888d90c79 0x36ac46cc65b0c12) (w 0xc4616894905da 0x120444f81110a6a 0x15242a2888d026e 0x149c6cf8a970e86))) (q (q (w 0x522446cd9b1486 0x36b64358c2d902a 0x8c4608834d01e6 0x36ac2ed85e1023a) (w 0x2a745518d991b52 0x21826ccca430a4e 0xeac0208119040a 0x227c21e814904be)) (q (w 0x21dc4068839132a 0x3cc087811105d2 0x30446bf8baf174e 0x17742f1865b0462) (w 0x277c54b89b71b56 0x149c6cf8a6f1536 0x36641fe87d10b66 0x2a746cd8a43111a)))) (q (q (q (w 0x65c0b389948757 0x20ac21e81491a16 0x21ac43b880d1542 0x1f443ee8ba715f6) (w 0x36aa0b3c11d07fa 0x36641d581670462 0x366c521888d0b66 0x5142af8a5b0a4e)) (q (w 0x67406641459b0e 0x20440a441678352 0x319c16d8c048353 0x7760ee8ca3191a) (w 0xeae18282f9051d 0x208a446c7130689 0x361c0a28ba786fe 0x319e2af8a5a828b))) (q (q (w 0x44400d4c8d83a6 0x7744a44ca3821e 0x7764f08a9d136e 0x7726bfc30d12a5) (w 0x744646837f0abe 0x5166c381450382 0x5fa0e0c73b1a09 0x3420e8c347006a)) (q (w 0x2be41a841dd85f6 0x1cdc6c64c8d90ee 0x366608484689b1b 0x36ae1fd85b91b19) (w 0x3632651c1091945 0x1a543064d8d87fa 0x31361188c4c9b5f 0xd0a6d8c231175d))))))) (q (q (q (q (q (q (w 0x102458a4b7996f2 0x2c5608a834c8813 0x14bc2354db38a8e 0x36de3b287aa9b6b) (w 0x61a6dcc6cb17e1 0x16a45894dbb813a 0x2e40684dbd8d56 0x157c5494dbf85f6)) (q (w 0xd0a0a2c1451b83 0xd1a6e1c10f180e 0x1d826e2c0350e32 0x4744dc4dc786fe) (w 0x372e1bf8b549b93 0x1e745bc8d5b0681 0x97a6adc7070e1a 0x1a6c30b486390c6))) (q (q (w 0x11fa238c72308e2 0x1442454dcd89b6 0x2e6c11b83529b9f 0x374642588470fca) (w 0x138e27284e30c71 0xae069802b01a1 0x15126e9c23f06cd 0xfec1a64dd58bb6)) (q (w 0x1cec6e84dd7823a 0x376635c863a9ba3 0x191632486450c95 0x12526edc3b90f1d) (w 0x377e3218ddd89f2 0x1644070800f08d1 0x19429885350b3a 0x378e07381609bc3)))) (q (q (q (w 0x284a6f2c39f0ef9 0x21444964de78cfa 0x37ae3a58c229bd3 0x1e7a6f6c5b3165d) (w 0x167c29c4def8bee 0x37ce352879a9be3 0x337a414c74f1051 0x1eea66fc7470d8a)) (q (w 0xe9c5cf4df59bbe 0x182434c86169bef 0x114c36d8b3e9bf3 0x1b6e61186cd19d6) (w 0x5d26fdc24b06c9 0x1ab43d144cd899a 0x152427b84949bfb 0x1d0c2978dff8a96))) (q (q (w 0x380e33e87609c03 0x3816643841508a9 0x381e506865d1429 0x3826354821d0c55) (w 0x3302705c60b0c55 0x149c2a54cc185b6 0x44408488989c1b 0x1d146738c189c1f)) (q (w 0x18c1284ce7863e 0x384e39f8c689c23 0x1d04339860b0c89 0x31a270bca151c2b) (w 0x14c270cc6a51636 0x1cfc5bd4e1b8a4e 0x387e16782509c3b 0x1eb2710c59f0f45))))) (q (q (q (q (w 0x79c17b4c6f98de 0x30061f08c0085ef 0x3832711c10b197d 0x6940c04e258276) (w 0x34f4221419f833e 0x2be448441a5877a 0x14c401d85329a7b 0x2eae3e58baa8077)) (q (w 0xec29980e308b9 0x29da2bdc5750af6 0x34145044e278aaa 0x195433b868314fe) (w 0x38a646f846508c2 0x4ac47785c319a1 0x334639e846308c2 0x1f02715c55912d5))) (q (q (w 0x350c30b4e2d8d9a 0x14743014d438eaa 0x29bc2b1896a9c5f 0x357e3a38d5e9c63) (w 0x2fea657c747195d 0x23f45f14e3388fa 0x119423183130772 0x28e0518b0697c7)) (q (w 0x1b2c71ac5d50f81 0x64007845c9c6f 0x1d5271dc5111c73 0x1f1c4288e3d9216) (w 0xf7c3d14e3f8eca 0x11942308d049c83 0x390e1ef879e9a0b 0x1f0271dc5171c75)))) (q (q (q (w 0x179c3e04e458bb2 0x16b43d04e478d96 0x1dc41ee879c9c93 0x43422e4e4b8d66) (w 0x1dc45c94e4d81c6 0x264e4c988b09c9f 0x38ca728c55f14dd 0x181c6f885d709ae)) (q (w 0x57c0ed8e4d0c02 0x1e7c3cd839902c2 0x2a0c2cf803b0e22 0x39444b5439988ba) (w 0xe661cc8e3394ee 0x2f66232845f17b1 0x18121ccc57b0731 0x1fd446b4e4d8a26))) (q (q (w 0x152427b854a9ca7 0x395e3a185489cab 0x2c9e1998b2702e5 0x396647e88570665) (w 0x2d8272dc51d0c0d 0xc4c68d4e5d8b52 0x39862d68b609cbf 0x152c27b8e5d0031)) (q (w 0x3bc0718a830a92 0x389a72ec74301ce 0x38c72e8a73121e 0x15ec1cc896b01de) (w 0x2c9a071ce31150e 0xc4c39283c501fa 0x14cc26c853481df 0x2c9e6b585328733)))))) (q (q (q (q (q (w 0x2a3a382ce290e09 0x12344684d6b968a 0x38a62f08e569c4f 0x395e39d86611a09) (w 0x10f272ec6cb0f81 0xbb42204e63991a 0x38ee5418e3a9ccb 0xe8e1d1839d0f7d)) (q (w 0x399e3b287cb1681 0x4ac588873d1761 0x17444d98a7307f6 0x16cc23184610bb2) (w 0x1d946f48e669623 0x16cc5888a8f0e6e 0x1c94189846508c6 0x15642e98a729bd3))) (q (q (w 0x238443687dd1366 0x29bc5048d050462 0x2142734c7370d06 0xdfc51283130e4a) (w 0x237c4988e6714ae 0x1cdc232846311b6 0x37a452b48518eca 0x28241c08383144a)) (q (w 0x16cc39b88511a0a 0x1d62428ce690ec2 0x39a63a08de98cee 0x21464288e6b94fe) (w 0x208c736c55914e5 0x8c47354e6f94de 0x282452b83bf176a 0x3bc512838106fe)))) (q (q (q (w 0x6d40bb85811322 0x3be0a586050bfa 0x52e71d88511cde 0x52a0bbc1230a85) (w 0x38cc7188a870af6 0x38c5458a3f12d6 0x118c23081768297 0x39ae2068e5e82ef)) (q (w 0x5dc53985d31366 0x21bc42a88af10da 0x119423183130e4a 0x21be2d987650e6e) (w 0x5dc3ac874314e5 0x399c6e38a569cdf 0x289473788af1266 0x195439b85b310de))) (q (q (w 0x22bc71d80ee915f 0x15ec0718a8b0296 0x2a1c51f8e3312d6 0x52c32a87611c62) (w 0x29ba071ce31150e 0x16845b0414b8ab2 0x57c2d0803a915f 0x149c66680e708ba)) (q (w 0x24ce3418a0888bb 0x1cfc2e883a308b9 0x39be0a58a7288bb 0x19f43ac445d88ba) (w 0x38c22e8a8e9ce3 0x38c45438e3312d6 0x77c30240e38af6 0x375c28e89b308bb))))) (q (q (q (q (w 0x2384176886d128a 0x1184682823111b2 0x29fa2bdca7b0caa 0x21433e857b0cee) (w 0x10840b04d058ba2 0xe8c388852d0f7e 0x333409b84088747 0x29bc6828a570746)) (q (w 0x38c0088a3f0ba2 0x1942a443a38e86 0x144400a44098a8a 0x208c54180ef0a2e) (w 0x2a2c3a184090a5a 0x2a3c545865510a2 0x3be51f80e30746 0x24cc0778e5114ed))) (q (q (w 0xe8e2d2860081df 0x1c12077c0ef12d5 0xc4c393871b0ec6 0x57c6858a2501da) (w 0x118c53d860d188e 0x15e40088a3f08ca 0x3bc29387430812 0x19dc33e8a8301c6)) (q (w 0x4dc247854681c7 0x1d0c293840881df 0x1c16415886a8c1b 0x153a071c0e319f1) (w 0x18c2a54851826e 0x2a3c33b8b449267 0x38c39d873714fe 0x145c30340e3947e)))) (q (q (q (w 0x39460ed86009a0b 0x1c2c3cf833d121d 0x167c3ac87610e0e 0xcee19d862a9ce7) (w 0x37c438586210eb1 0x1aac23f4e75961a 0x38ac5394e778d4a 0x2e462bc8b909c57)) (q (w 0x38e0718e2b14dd 0x39e618987250665 0x2dba73dc3b70665 0x1c442044e7d874e) (w 0x1c141a84e7f8e0e 0x72421e4705832e 0x3a0e18983329d03 0x38e0718e31150d))) (q (q (w 0xfec742c1bf0879 0x38ee00a8e3a9d0f 0x14ca744c5d10bf9 0x5471c4e8b8a56) (w 0x369e3528da69c73 0x38ee2888a831c75 0x1b9a541ca831c71 0xff45d54e3985a2)) (q (w 0x2e262e48b889d1b 0x3a3e2e485cf1505 0x15fa748c3fd0875 0x11a2749c5cb0eee) (w 0x118c71f4e958812 0x2ec44ee4e3f88ca 0x1c443cd49dd8256 0x134c26b85311763))))))))) (q (q (q (q (q (q (q (q (w 0x3a5e28b85fc89af 0x1d6274cc6830ec1 0x3a763a18e9b8d06 0xc4c0bb81231325) (w 0x3a7e74e83849327 0x264c5398ea19046 0x2c44547873707fa 0x2a1c4b5832b086e)) (q (w 0x2c462d98a3f1c62 0x282472f807f1b59 0x208c54783830e6e 0x264a751c11d0ba2) (w 0x16cc7518a730e7a 0x2e342278b229327 0x3f44c9840d151e 0x7944a289b31322))) (q (q (w 0x2c4452b81e703c2 0x168c2fe8607036a 0x28fc7188a8712d6 0x2a3c2e88e6e9327) (w 0x17f45458a3f10de 0x21be4b589930b3a 0x7844118b8d0bd9 0x167430345ed86fe)) (q (w 0x17b625984b10bda 0x399a0a5c14b12d5 0x21454581491a3a 0x14c426d8a6f0f46) (w 0x2d8429380f3067a 0x6fc2ce83811412 0x208c4d98a8f023a 0x52c53985d30ba2)))) (q (q (q (w 0x16cc4b585ed14ae 0x29bc72b8a7e8297 0x16742fe45ed8cee 0x28fc4378a250296) (w 0xe120a5ce31150e 0xff41a8486f83ca 0x11762ec845c9327 0x277654789dd1365)) (q (w 0x118c23085cb0b9a 0x17544ee4b118b66 0x11845888a830bae 0x3a3c53985b308c6) (w 0x17b41fe8d6a93bb 0x22b443688df069a 0x8c409181771162 0xdfc504896b14ae))) (q (q (w 0x29cc4ee8a250702 0x5de39d85b31d1e 0x19f42bd808514dd 0x76c4c8457b8e76) (w 0x33445da89b3077e 0x2a3c5398e731516 0x8c42bd8b4519f2 0xdfc504896b14ae)) (q (w 0x36b22bdc1b50702 0x3f403f8d69023a 0x7844c889451366 0xe14437823103ce) (w 0xc4c0da873b1412 0x21be4b58a3f144a 0x1c943b287cb17c5 0x167c5a28a8b151e))))) (q (q (q (q (w 0x21bc1c18a570b02 0x289439d8e31150e 0x2e0c5ef486f947e 0x29bc53d8a091cae) (w 0x2894437867d0d06 0x17f430285810af6 0x29fc232845f02ee 0x38c4543814b1cd2)) (q (w 0x208c715414b947e 0x38c4543814b14de 0x14b425e857e8297 0x38c4ed855914e6) (w 0x14b420441778b22 0x25ac0bb8e6d08bf 0x5de0a58e3b14de 0x1c1c38585910afd))) (q (q (w 0x52c71d817701c6 0x1d042f6875881c7 0x237c1a6823114fe 0x150c45888ad10da) (w 0x2a3c4d9812b081a 0x2a0c39e85cb0b9a 0x16cc74784f314e6 0x28fc231846101c6)) (q (w 0x5de0a58e31150e 0x1cf41c08b111449 0x3a6c54344619d32 0x12f60bb8a091c62) (w 0x38c27984611505 0x282425e874314e6 0x38c45438a3f02ee 0x38e0a585170296)))) (q (q (q (w 0xcc20a5c72717b1 0x1dc465541778772 0x38e0718e3288c3 0x1a1225ec6cf0dc5) (w 0x1b2c374457b84aa 0x21be24a85448bdb 0x15224c8c3f106dd 0x1d441b749b38a5a)) (q (w 0x27763b88df293b7 0x14c2512c5271999 0x167c5894a3f8b3e 0x29ee123836a94af) (w 0x1d7a53fc4b30bd5 0x17443dd4a838d06 0x2a3e2ea8d6c9517 0xdba588c6a90c55))) (q (q (w 0x36e25c1c74b085a 0x317a5ecc4b10a22 0x2fcc6038be3884e 0x317e18382fb051e) (w 0x151c2a484911b69 0x2740c04cd18e9a 0xbcc17e4d1d8b4a 0x35ae3a3864885fb)) (q (w 0x192c326874d0925 0x133c2b384ae9adb 0x36e601e82229b6b 0x38ae31586290556) (w 0x1a945a6879b0e1e 0x18f416282389c63 0x43c1a24e338c72 0x2eda71dc31f06ea)))))) (q (q (q (q (q (w 0x1bb41a84bb783a6 0x6445e4e578de2 0x39b64bd800f002a 0x2e262c9852d1711) (w 0x37aa1cec39d02bd 0xe5c1474deb96e6 0x39be3cf879b0566 0x3a3e07283390651)) (q (w 0x3a8e01c802d04d9 0x375248fc91f0665 0x1e426eac7490a5a 0x7bc0bb4ea58786) (w 0x1d0c622417783d6 0x5de39281769d4f 0x2d526e9c4171ba5 0x121431e4ea986ea))) (q (q (w 0x3aae0f881ed0e72 0x2d4a756c1110a15 0x158c4ef4b538276 0xefc0dd8a0a9d5f) (w 0x3ace2b1895e9d63 0x3ab2757ceaf12bd 0x10f2756c373063e 0x9346474eb58376)) (q (w 0x3abe75789f6991f 0x1aac59f4eb79d52 0x1d242e88b7a9d73 0x3af675589de9d77) (w 0xd1275fc59f0f35 0x2144ef4ec18e32 0x27ba762c25f1d87 0x274c394873b1bd2)))) (q (q (q (w 0x120465a4de99d6e 0x305431e811513fe 0x7b457c8b8106a6 0x3b120f8c1f103de) (w 0x1d6432a81f11072 0x7ac0f68da313de 0x1d0c6f48eb713a6 0xdfc4eb83811396)) (q (w 0x19f467c41f192be 0x279c29d814513ff 0xe044e5895f03e2 0x279e43387ac83e3) (w 0x208a65ac7110a91 0x2144af41f183e2 0x23844208da39a76 0x19543418eab1396))) (q (q (w 0x1d6c4ef89ef0ec2 0x277a755c1f113c6 0x1d044f78ebd0cc2 0x237c1c089cb0eb2) (w 0x257c091835310d2 0x37a475581f113c6 0x7bc0f68eb713a6 0x19547618d3a93df)) (q (w 0xd4c434883f13de 0xe044e5895f0246 0x274c0f781ed1d56 0x7c44f18de91d6e) (w 0x7c66ec87c083db 0x277c0f68eb313ed 0x19342788d6c83db 0x321c6358c0493a7))))) (q (q (q (q (w 0x13e424949ef9c0a 0xe0c3b049f78c96 0x257c2ac89de98d7 0x1d141bd875e9a77) (w 0x2dd61d38b749adb 0x314a6ecc7110a6d 0x16b43cf4c5381e6 0x38163668cea9bd3)) (q (w 0x10f2279c4f30c0d 0x323a755c7cf0806 0x20fc6d14c8f8e9e 0x2da44c24da390ba) (w 0xcd44fd83b701e6 0x1c9c6d181770662 0x195433e89eb13be 0x273c0f581ef19f2))) (q (q (w 0x34ec4f1852703da 0x5dc74e89ca82ef 0x31aa0bbcd3b13c6 0x5dc4eb89858d06) (w 0x11bc079853482ef 0x368c607833513af 0x27ac4ef80850e4e 0x33e432a867d12be)) (q (w 0x7bc0bb89cb0a4e 0x278c0f689cf03d6 0x105c1b241779a76 0x1bac27a86d683d7) (w 0x147464d41ed8dc6 0x5de0bb8eae83df 0x257e35585170dd5 0x243a4e5c51d0c09)))) (q (q (q (w 0xdd467349cf8a4e 0x19163a0864493bf 0x135a4f1c5271c51 0x1d0c59e44d789aa) (w 0x27ee39f87be93d7 0x2d4a59ec7511c49 0x78c68e4b538ea2 0x31ae3448db4981f)) (q (w 0x251a673c59711e9 0x1c9c48249478e7a 0x27b63b889ec920b 0x380268ec7cb1aa5) (w 0x12ec5ec4d3b8022 0x32161b88c8497b3 0x2f9a4fac73113e9 0x1cdc69a4be7839a))) (q (q (w 0x354e3e88daa9a6b 0x240a6d1c72b1c7d 0x1cac51349038e42 0x23ee39388fa944f) (w 0x1842480c72b1201 0x12c46d046118f16 0xaf61ba82bc8f17 0x19425d1c7d11745)) (q (w 0x363a326c64d0e12 0x14ac6cf46518cb6 0x27d639089f49b1f 0x38c26cfc71d1b45) (w 0x1d246d24da18cfa 0xaf63a282bc9b47 0x369632f86651585 0x186a6d5c20f1a99))))))) (q (q (q (q (q (q (w 0x36d630482030e4e 0x343e0bb80fb1a1d 0x16b40878b0b07c9 0x38066548e0687cb) (w 0x2f0e6418bc312dd 0xe3c06b804f10c1 0x97419a83310576 0x21043fa8bd106a6)) (q (w 0x8c439d831310da 0xa54198486182ee 0x21043fa886104ba 0x972430c2310626) (w 0x196c6a082c91b16 0x362e32882310e76 0x9c02780d70fc9 0x2be419a861b06a6))) (q (q (w 0x20ec41c8b6d0df6 0xd2c07183130e4e 0x196c101873b0c12 0xcd2013c1770462) (w 0xc4c3fa8861003e 0x11d2430c34b01c6 0x1864011849b0996 0x97c43088d70c36)) (q (w 0x1c9c4258889004e 0x1cec118865b0c7a 0x80c1898d8b0c12 0x381e0bb86510d16) (w 0x1dbe3b7852310a9 0x132c44e887308e9 0x21543b7888a90ab 0x126c26582971c0e)))) (q (q (q (w 0x218446b861b0c32 0x13a41a580e30e4e 0x11412e86510d16 0x8c432d863d04be) (w 0x1160bb86090e76 0x97a24dc2090669 0x1e8a037c23300de 0xcf423f84cb89b6)) (q (w 0x243c51f859f0222 0x208c4b4814514be 0x25a23b7ca5d0a4e 0x281c52d876f0ab2) (w 0x29723b7c6830cfa 0x39cc67c8a5f0aaa 0x35b23b7c9690ede 0x394c30d48558d06))) (q (q (w 0xd3a430c727066a 0x18ea439c38f0722 0xafc15d888b9806 0xf4312847e9807) (w 0x182424286388c4b 0x1ab41f187a29c4b 0x335c61d83529c53 0x4446cc4e318e7a)) (q (w 0x83271fc5331b33 0x1cc452a420d8526 0x1cc45224e738e56 0x1cf45574eaf8e5e) (w 0x2e8a757ceaf14a2 0x2e8e18983b90e4a 0x153a279c4f30c01 0x1492759c7490ba2))))) (q (q (q (q (w 0x323421d45258ada 0x15b61fe87370626 0x3342590cb210ea9 0x5c00585d30262) (w 0x1034095834c991b 0x16ec2e0880a9d6f 0x144c00745bb82ee 0x5dc61c45c18a32)) (q (w 0x31b60bb8c6c9873 0x32ca410c1771041 0x5dc6184cb382ee 0x2d9e0bb8b669863) (w 0x1a3edc1770fb5 0x5dc3f4400782ee 0x1f860bb87e08fd3 0x212a3f2c1770fc9))) (q (q (w 0x5dc426484b82ee 0x211e0bb8846909b 0x1fe23f8c1770fe1 0x5dc13d47f982ee) (w 0x35f60bb8d7c84f7 0xbc2405c1771015 0x5dc5cd42f182ee 0x37460bb8dd09737)) (q (w 0x283a0bbc177123d 0x100c742491f99f2 0x3af608388989d0b 0x307a761c55f1419) (w 0x1a046b64c1f8dee 0x19ec3408ac29d8b 0x3b262c485f49d8f 0x1bbc60f81c517d5)))) (q (q (q (w 0x100c3e885b90f5e 0x3b362ae896e9d97 0x149c5574ecf92fa 0x2b944d1855516d2) (w 0x2bc476780fd0ac2 0x3cc3e884030b72 0x11c3f44ed19d96 0x5a407c81970332)) (q (w 0x2d845494ed38202 0x2634762899a9dab 0x3b142d68ed49d8b 0x81c0fe8ec31542) (w 0x54c165881d04f6 0x50c72f81970336 0x3dc07e85550abe 0x1a2c0e285b90806))) (q (q (w 0x1f94425414381e6 0x15942878ec8903b 0x227445d80b102a6 0x1f843f487ff1036) (w 0x19bc44788b88a1f 0x35b44b3481b8aca 0x284a762cec71177 0x22ea70bcec51c2e)) (q (w 0x65a45dc9630d06 0x202206cc0d701b2 0x54e08181531032 0x1a2c3f881fd1175) (w 0x66c16587af0eda 0x16e420187b1038a 0x7f470b48198fa2 0x124636863d040e)))))) (q (q (q (q (q (w 0x143c2528509093a 0x1d4c34586b90aca 0x2c2024c4ed0596 0x1f843ff889d0a1a) (w 0x22cc02485430096 0x54c0b485f51032 0x65c0cd82cb09da 0x1be434586f51aa6)) (q (w 0x3645c088ab004a 0x209c57c8143038a 0x1ebc3b687b10b6a 0x100c3e885b915e2) (w 0x7f43378e328093 0x1a2c42386c1040e 0x19ac130404b91e6 0x238c41780b18416))) (q (q (w 0x80c3368616832f 0xafc16281970597 0x21c02582790d7a 0x351444e84c70a1a) (w 0x22143fe868b09ca 0x13b40cc404b91c6 0x16240b4889d010f 0x1f9441b804b0bea)) (q (w 0x15442a081290fc2 0x1ec43458c1f128e 0x1db437c86ef0b6a 0x202408187d10f5e) (w 0x100c2dc81c501b2 0x21c257404b804a 0x1a2c2c481691da6 0x2ebc30b8e16810f)))) (q (q (q (w 0x1b0413c82bf1a66 0x23c4093804f009a 0x129c44e88450fc2 0x139425285090942) (w 0x12c2b280870bea 0x1ae440488b30206 0x1d4c37c86ef0d16 0x1ebc3b68143004a)) (q (w 0x1f443d88af10b6a 0x100c2dc81c501b2 0xafc16580b08097 0x13a043c2790d7a) (w 0x1b0410381fd1036 0x20c44478087108e 0x159445a88b9110e 0x210c2638509098a))) (q (q (w 0x54c0b485f509ca 0x13402180470332 0x12c43887db0252 0x1be4377868b0092) (w 0x3645c080250ea6 0x209c57c8143038a 0x1ebc3b687b10b6a 0x100c3e885b915e2)) (q (w 0x20f4465814312d6 0x21fc4138af90df6 0x10f443b887910f6 0x16d457887b1038a) (w 0x1f442dc87af0eda 0x2fa47688ecb0806 0x1ebc3778c1f038a 0x10e20187d10b72))))) (q (q (q (q (w 0x182c12386750c95 0x1266c3897c808f 0x2da42c08bab14a5 0x3cc07e898d0a66) (w 0x1c546b68beb12ce 0x12e3e8867b0c8a 0x12c525837b1505 0x1ccc39587370092)) (q (w 0x1ae402187290dda 0x7142dc8c1f0f62 0x2a62025c4030fa2 0x283a043c9770abe) (w 0x258a058caa70406 0x157c54b40d99d86 0x385406c820312ea 0x1240258be9010e))) (q (q (w 0x10c37687330e56 0x100c3d88c1f0d72 0x10e0e285b90fa2 0x10c025cd891269) (w 0x10e0e287d10806 0x21e42388350471 0x231a094c73f177d 0x2aec00c800f002a)) (q (w 0x16bc2cd8e6c8287 0x5a61e58c8882a7 0x2e041a987010c75 0x6662ea8e6c832f) (w 0x14bc3a881330a91 0x8e626c84ca838b 0xc4c165c2030669 0x25a41bc8b3b12ce)))) (q (q (q (w 0x381461144a192fa 0x9d4017826e894b 0x1316389879a894f 0x132e395872d15ad) (w 0x163a272c1f517fd 0x151a276c843117e 0xfa2284ccd1092a 0x2ff2286c27d050e)) (q (w 0xafc360450f86e6 0x15965b987c48a87 0x29ea2c4cb4715d5 0x48c1a845b58e9e) (w 0x19122dcc3130e7a 0x106c57146458cee 0x1d3c023466b949e 0x19b62ae8a9c808f))) (q (q (w 0x12ec54e85631cd9 0x1e72337c4bf096a 0x2a7233ac6910d2e 0x1bb6556867b8aae) (w 0x192a37ac66f15b5 0x80c13147158ce2 0x1e762b18a9c8e53 0x124442847fd95b6)) (q (w 0x20661188bd08fff 0x206e118811d0699 0x19aa418c07f1afd 0x35ea335c73b0e66) (w 0x2a742ac88359046 0x210e25f84bb096a 0x1eb457885bf1861 0x39b4223884290a3)))))))) (q (q (q (q (q (q (q (w 0x2b6c25a84bb097e 0x371c6dc48438cde 0xa0c33e86290c56 0x21c637a86950d22) (w 0x293a43fc55d15b5 0x221e114823106ce 0x1834447c52710dd 0x21c456348ab8e86)) (q (w 0x22ce39f87bc90e3 0x2b6c3de87490dd9 0x1a5c34988431166 0x22d612883668ddb) (w 0x98a45cc23104c1 0x28d442082031062 0x22ee3aa8145122a 0x183c17087cd1cda))) (q (q (w 0x2b8c3998a190cb6 0x12d425d84bf0dda 0x221a45fc8710e3e 0x293a443c751063e) (w 0x80c51a88871172 0x221e32d826304c2 0x25ec418c8311431 0x23ce75f8ade91c7)) (q (w 0x20fc48887550f8e 0x22fc55d88e3110e 0x210c348869705c2 0x2b8c3998a190cb6) (w 0x12ec25f8d7b0dda 0x221e438871f096a 0x28d245fc6911c41 0x98c527820306e2)))) (q (q (q (w 0x1d5448a88411172 0x20c445f8adf0f8e 0x1ccc50c865b05c2 0x21c438f86ed15c6) (w 0x1f3445d4831889a 0x183c17088310286 0x2b8c3998a190cb6 0x12d425d84bf0dda)) (q (w 0x25ec44388710e3e 0xa741d8884a9063 0xcc430c80271b16 0x20e45b686fb1702) (w 0x1c9c101825d1076 0x28d4118831315be 0x11341bf8a4f0cea 0x182434382e106f2))) (q (q (w 0x9e50c88710cb6 0xcc4202829d1c0d 0x2db439983131032 0x186441c8b8115f2) (w 0x1824101883b0df6 0x38441b4444d8cb6 0x12fc41a468786ce 0x2b6c01384b50976)) (q (w 0xc7c45a48319062 0x236241ac74513be 0x39b454e8485010a 0x20c425f84bb096a) (w 0x210c3198835149e 0x21c41708a190512 0x19ee33d8830906b 0x20d641a883195b6))))) (q (q (q (q (w 0x19ee33d8b5515b5 0x8c4421c44d04b9 0x1c9c101867b149e 0x196c1708835146a) (w 0x1bb45718a1910e2 0x19ec01388308cf7 0x149c3a8871a804f 0x9a33dc6950d2e)) (q (w 0x2c23f40278612 0x19cc74783290a6a 0x1d6438d837906fe 0x15646bd88230a4e) (w 0x1e7456d8741153a 0x12ec25a828d0d2e 0x9c5688695097e 0xca60f38606804f))) (q (q (w 0x1e32339c7470f79 0x35d2376c7650f8e 0x9c7364741909a 0x9e25a84bb097e) (w 0x12d656f8e491341 0x1e7634886970f35 0x1bd2418c51d0dc1 0x191634a86930c8a)) (q (w 0x3a4234ac1bf1201 0x168430146f58f9e 0x21c62938a3e906b 0x221e2cf85270075) (w 0xe9c1db83b90969 0xd9a25ac6910d2e 0xa7430c48b5863e 0x16846aa48b98532)))) (q (q (q (w 0x1a5c3a48a8a9177 0x2d1456d48bf8d26 0x2cdc21d48e38cde 0x19d42d383e8928f) (w 0x2aec56f83810f3a 0xa0c3e887cb0ec2 0x1d8233aca67051a 0x1e763378adb0702)) (q (w 0xb8409184b50ad9 0x2ab22b6c02714ce 0x293a2b6c56d19f2 0x19d44bd856d1ada) (w 0x19bc56d88e315c6 0x15b63ce8a35004e 0x1b842aa851d1575 0x1a443498743155a))) (q (q (w 0xa0c187897b0eb2 0x210a33ac0270512 0x196c11882030e4e 0xc5418b8b668f3b) (w 0x238e3a287589087 0x2eba33ac56d0ce9 0x21ba4d0c1d3010a 0x34e460a49df8812)) (q (w 0x245443687330462 0xc3a53dc9091702 0xa0c34986911062 0x9c2b68abb0512) (w 0xa0e33a8adb0cda 0x10c42f285511559 0xa26013828d0512 0x28d2146c55f12f5)))))) (q (q (q (q (q (w 0x98c2f482031b36 0x21ec144883d085a 0x17bc17084bf0976 0x2b7a144c085158e) (w 0x11041d387d7167e 0x1a440e982890872 0xfc40138a6705c2 0x19f43de87bb12f6)) (q (w 0x195434986970e7e 0xa2654e887f0506 0x2864336868315b5 0x1d52144c2830512) (w 0x10b41ed44bb8e3e 0x34e41a743db8e96 0x2a742ac897a897f 0x22fc2f4caad0adb))) (q (q (w 0x110a144c2891576 0x98c41f887d096a 0x74c042866d8406 0xb841ba897b146a) (w 0x19543ae802714ce 0x19f45638a9d1432 0x15b455687430506 0x2b8c0138a670fa2)) (q (w 0x26844bd46758512 0x19d4527823107fa 0x19543228ad105c2 0x1f441418a9d1432) (w 0xa24571802714ce 0x19ec18883308ceb 0x98c41d8b6d096a 0x1e743938203149e)))) (q (q (q (w 0x19543228ad105c2 0x19f4563828915c6 0x214533856d155a 0x9c54e8a1912f6) (w 0x4545bf44b58506 0x2be440d834d1386 0x236413084811072 0xdd4527823107fa)) (q (w 0x21425a8a350eba 0x1d0c33a8abb12f6 0x2a74563856d155a 0x299c1708a190cfa) (w 0x19543228ad1004e 0x1a0c1448ae30506 0x1c341a040278506 0xa2603389328507))) (q (q (w 0x12d6361884d11f1 0x2b6a2b6c0670929 0x1e3a013c66f004e 0x22cc57146458eca) (w 0x1a4434986e28cdf 0x160c6184675804e 0x1d743a185e88cf7 0x21411888628bd3)) (q (w 0x25ec52788190406 0xdfc1bc866b146a 0x2a741f885e90caa 0x19dc56886831432) (w 0x19ae33a867d158e 0x2ab2418c55f1539 0x20c455d88bf0ab2 0x25ec418cae3153a))))) (q (q (q (q (w 0x80c3938330907b 0x8c42268c3290c7 0xde451a8a4f0e4e 0x2a7243fc5e906fe) (w 0xff46d8428d851a 0xdd43368a349167 0xbb40e788b3149e 0xa3455d851d12a6)) (q (w 0x2b1c042887f14ce 0x19f43738a1915a2 0x1a4c54e86830cee 0x17a432a80270d22) (w 0x9e4bd883d0cea 0x19ba030c0610929 0x1a4c34b866b10fe 0x2b443418a19153a))) (q (q (w 0x19d433e8ac70cee 0x1f2c4798aba851b 0xa3453388310fa2 0x9c3488697010a) (w 0x19d43418a19153a 0x211a013c7fd12f6 0xe4111428d9736 0x19ae18a83308bd3)) (q (w 0x16de2db86bb0f55 0x239a336c5a118a1 0xba4131466f8fe2 0x4bc621467583fe) (w 0x25ea348c52b064e 0xfdc6b34027804e 0x211c11787e08d27 0x1da41d8878e845f)))) (q (q (q (w 0x1ff61b98aec8d2f 0x1c743958b2115e1 0x20f61bb84589063 0x8ee11d87f91065) (w 0x21fe20083f71095 0x247241ec4191079 0x1d3462248bf821a 0x23ce28e86e691cf)) (q (w 0x2f4247cc6f90c75 0x18ea12bc43b04ae 0x1d52160c2c10592 0x23a4351491d8e62) (w 0x19fc11348e98fc2 0x17c16b8250844f 0x2e0c21689338366 0x2e0c4c1495383b6))) (q (q (w 0x23f24bdc98d134e 0x17644a9456b8ad6 0x26862ec8e2e92a7 0x1b142ec842d0f81) (w 0x286634e878e9387 0x8f251ac7c71b6d 0x293e12f82630572 0x982533c3d916f9)) (q (w 0xcba106c25f041a 0xcba545c203076e 0x286254ec3b5040e 0x393c4bf4a19877a) (w 0x25944b9898112b6 0x2aee0138cc2955b 0xa3a563c24f0c9d 0xdac208841703ea))))))) (q (q (q (q (q (q (w 0x3572568c02706d2 0x20cc5274adb803e 0xb961728846949f 0x98a3b6c76d1a31) (w 0x7f457f4adf852e 0xdba571c2030626 0xbac1724aeb8e96 0x19ae1d8866a85cb)) (q (w 0x2bfe1fa83ff108d 0xe4e1a7839311f9 0x9424eec9dd1471 0x7d41b34b3780be) (w 0xf041974b7d83ee 0xc5447e4b7f83fa 0x308e18b87e897ff 0x1c52621c6c50ce5))) (q (q (w 0x1c563a3860b0d8a 0x31463a5841b0f7d 0x98a31fc2310c7d 0x1c3c3144c898536) (w 0x346617689369987 0x34ce30586710c51 0xa3a20ac0270829 0x9c5ca428f804e)) (q (w 0x104e0138412972b 0x2fd25edc02717b5 0x9c3fb4bf5804e 0x2f5e0138bd68fef) (w 0x3012603c027180d 0x9c1e54c05804e 0x2fc60138bf08797 0x325a649c0271925)))) (q (q (q (w 0x9c6424c97804e 0x2dae0138b6a990b 0x33925b9c02716e5 0x9c6754ce5804e) (w 0xf4601383d099d7 0x336265bc027196d 0x9c6694cd9804e 0x28060138a0099a7)) (q (w 0xc0a007c027001d 0x9c1544303804e 0x5601380148553 0x275200cc0270031) (w 0x9c6d149d5804e 0x30460138c109a73 0x2fea6a2c0271b21 0x9c6e14bfb804e))) (q (q (w 0x1b6e01386da9aa7 0x37821d5c0270755 0x9c4f74d5d804e 0x337e0138cde93df) (w 0xbda5f0c02717c1 0x9c73742f7804e 0x35b60138dea9acf 0x317a17ec02705f9)) (q (w 0x9c2e04c5f804e 0x5a601381688b83 0x13922b2c0270ac9 0x9c25244e5804e) (w 0x129618c88fc804f 0x259a1c9c3190725 0x1da425248fd86e2 0x25cc0f0895c894b))))) (q (q (q (q (w 0x35d600788cc8ed3 0x228a6bfc13506c9 0x5445b4d898032 0x37a6c5c00f0032) (w 0x79c4e540df829a 0x272e00a8d74829b 0x84c5884d758032 0xf3417e4d918cfe)) (q (w 0x3c00c88989b37 0x115420882fc9b47 0xbf45484db188b6 0x2a466d883cd19d6) (w 0xf446e1c42f1c59 0x378630486189b8f 0x29026f5c42f051d 0xcc2520c70d0642))) (q (q (w 0x546c44e058dfa 0xed44254d89801e 0xefc4c44e118752 0x381670287909c2b) (w 0xd1249cc1cf1271 0x1f0270bc1f703e6 0x371c5914e2d8d72 0x2dcc6038b5a9647)) (q (w 0x70c49b4b5b8856 0x392628185fc9b8f 0x393e17a8301051d 0x143a737c157051d) (w 0x108c147450f842e 0x366c41e4e8f8852 0x6400a801a907b 0xaac3d14d9b801e)))) (q (q (q (w 0x41408588bc9d23 0x1d9c2b74ebf92b6 0x37e18b80de8adf 0xa3a6d1c0151b45) (w 0xc7c2da4ec58822 0x3b2634c86189d8f 0x3b2e0f98d4d13f9 0x36c26bfc2451afd)) (q (w 0x3b1241ec1e1107a 0x89c13a4ec5882e 0x4d4463422784da 0x10a45b84ed1825e) (w 0x3b5614d83309da7 0x150e3d685430875 0xa3a76bc5110c05 0x10ea5fbce8f17ee))) (q (q (w 0x1a946614ed99a5e 0x3b6e6f9867f1987 0xf2a5f0c1e517c1 0xbce6d88c9305e6) (w 0x7cc4e88bcf13f1 0x4d40978a889927 0x27de4fb864e9b63 0x336200dc12f0035)) (q (w 0x3b7618f8c1315a2 0x31226e9cdd31809 0x374a76fc34307a2 0x2840bf4dd3863e) (w 0x3b861098c1a8143 0x192a2ddc3190b75 0x165449e4ee38d92 0x144c28c893c9dcb)))))) (q (q (q (q (q (w 0xa3c5f98be29dcf 0x3ba62eb893c97c7 0x18aa68ac0891a29 0x2522775c6a50cfe) (w 0x21941a84eed839e 0x3bc637e87ac9ddf 0x6268ac2ff1a29 0x27ea779c5950b4a)) (q (w 0xb143d649fb8842 0x3bde36a87c49deb 0x32da717c1e31c5d 0x7941794d779aee) (w 0x3b962d28ee485e7 0x272e2ca8ef31395 0x2a2276cc4011db1 0x31bc6634ef382aa))) (q (q (w 0x3be66458468998f 0x2bfa337c66f0d41 0x10a41b74aff8fc2 0xbce1bb82f29df7) (w 0x394277ec5a51cd9 0xb9c3d94e518bb2 0x164c2d1893c85cf 0x264e18989928f67)) (q (w 0xa3a77fc6ad051d 0x1c5c1928f019dc6 0x3c0e3a78e8f06de 0x112775c1f31dd5) (w 0x8045714f059702 0xaa616882a895c7 0x3c1e33b867d1585 0x235c46788411e09)))) (q (q (q (w 0xc4c30482030c32 0x392e72584149e0b 0x2dea1c9caf90725 0x2dee3b887bd09fa) (w 0x356a784c76f1445 0x28826adc37f07b2 0xcba785c37f06f2 0x2dd447d4f0d8fea)) (q (w 0x1ab420a48fb865e 0xab615680d09e1f 0x18ac1ee83d91b71 0x7844d54db98c52) (w 0x2cfe7878b3e9e23 0x25d2787c6d30c95 0x2546594f138cca 0xddc41e4cb382ea))) (q (q (w 0x36ae6d58ec4907b 0x227a78ac0570119 0x3c5e00c800f002a 0x369c1d54f198a22) (w 0xa3c2728f0e9b4f 0x109c14744e58e8e 0x1ab415286e29e1f 0xf9c3668d6c9e37)) (q (w 0x196c6f043e797ae 0x307a78ec8d51bc3 0x2ea421e8f1f9252 0x1b646b64f2187fa) (w 0x1c247158caa8db3 0x35b633e86a50e0e 0x1b62715c1c91331 0xfdc61846d98d5a))))) (q (q (q (q (w 0x37aa3d5c7af0f56 0x19c47054427884e 0x382e1d38f0c9bd7 0x3842786c5d70bf9) (w 0x16bc3cd4e118fca 0xe5c1f445af8d62 0x3bee1268efa9e47 0x1ace3598e911835)) (q (w 0xcc2155c2ab0c5d 0x3c7c5f54c1b83fa 0x3bee3a78efa9d23 0x340a78fc57902c1) (w 0xdcc7634d03806e 0x36d632d8db49d8f 0x1bb251ac72b1469 0x77c4d046ed8e3a))) (q (q (w 0x19b60ed866c9343 0x3baa4c9c7371325 0x1c847414eeb83f2 0x35e63a78d789d07) (w 0x3a9269cc5e51a71 0x1c9c24d4ea58e4a 0x389639c8e248937 0x20622b2c74b0ac9)) (q (w 0x1f1c41848198e76 0x18fe39d863e9063 0x374a2dbc7330b6d 0x301c5f14dd386fa) (w 0x37e07c80de97c7 0x2a426edc7251bb5 0x385c5ed4a9186ee 0x290618f8a4097b7)))) (q (q (q (w 0x33625adc37316b5 0x8d46014cd99c2e 0x128639384a09807 0x3c1276fce171dbd) (w 0x80c0224f058cb6 0x1eae39987aa808b 0x1d84310803b08fd 0x1e6c385853109b6)) (q (w 0x3c963ae87070b3e 0x3452712c6591c49 0x1c9c2264d1583ae 0x300e39d8c02889b) (w 0x33a2782c7271e09 0x1dd477f4ce9836a 0x2f5c77fc79f0f46 0x3c7678e885c97af))) (q (q (w 0x3c9e5c0883f0089 0x3ca63a283790eb9 0x236c1a685410c79 0xdba2a0c73910ca) (w 0x3ba2795c7070e26 0x32e45fb4ee98b9a 0x5640d74cb99d1e 0x3cbe10083349e5b)) (q (w 0x256a748ce910879 0x3bda798c1cd03a6 0x12fa77bc5e7085e 0x22c4456886d11be) (w 0x22b648c8a0c897f 0x369450986571429 0x369678989629163 0x246445686631425)))))))))) (q (q (q (q (q (q (w 0x164c2e68600915b 0x393c5f684e49e27 0xf4467f828e89cb 0x198c32b8a9899ff) (w 0x2a5c32e8ac29e67 0x644da4f339e66 0x6662e581989e6b 0x5400c800f08d9)) (q (w 0x3cde3ac8a9e88db 0x80c5b686fb11f5 0xcbc104817691f7 0x2a7a79cc727153a) (w 0x25f279dc5591cd2 0x17fa79dcf3b1cd2 0x16a46d14f3d8a26 0x14ac5b44f3f8b2e))) (q (q (w 0x16b47204b69820e 0x3d0601c85389c83 0xdaa7a1cce312f9 0x256a7a2c1f703ea) (w 0x4340c34de99bd2 0x2ec0d94f47812e 0x116a7a5c5d71e93 0x3cea154c4550552)) (q (w 0x155c4b74f4d8ab6 0x3cee7a68f3b1e9f 0x14c2168c2d1051d 0x11cc5b24f4d89b6) (w 0x11fa24dc2090936 0x100c7484b6589a6 0x3d4e18a83329ea3 0x110a7aac55312e5)))) (q (q (q (w 0x3d5e1da832f0526 0xb2a671c55b19c5 0x156454a42cb8e4e 0x28a27adc5551eb3) (w 0x3d3c4be4f5d8ab2 0x181c26b8e6c9ebf 0x25743b48f1309e6 0x37a2789c59f0bde)) (q (w 0x25ba6f4c3a7076e 0x3d8e4b98f618aa2 0x98a7b2ce4f12bd 0x642334f6785da) (w 0x11f423b84c1002a 0x3dae23585369ed3 0x540078bfb0032 0x7941544f6d8982))) (q (q (w 0x1e0038a4e8553 0x2dba154c3df0551 0x48c6124a4f87ce 0x165c2d48d74984b) (w 0x1f6c40481029edf 0x8ac5e8410392d6 0xc9461348098816 0x3cac1b7879f0f36)) (q (w 0x3dc605980cc984f 0x23ec48380f31609 0x241c629832e960b 0x3dce23f8a3e98a7) (w 0x218a5d6cbad065d 0x2e047034947928e 0x15442aa896e9c0f 0xb2c08080449eeb))))) (q (q (q (q (w 0x21a45b6883f11be 0x124a7bbc31310ca 0x7d40fc865309ee 0x1c641b34f798026) (w 0x3cc47d4f7b8e16 0xc241be84529efb 0x25540408a9e9eff 0x9f414084348103)) (q (w 0xf7420a80269f03 0x2cfe39f8b3f004f 0x1ab635682a50dcd 0x10c613e82810861) (w 0x5423581130a6d 0x3da42608019001e 0x373429846b18d62 0xb2a7c1c79b0076))) (q (q (w 0x235c42087f515b6 0x196c1018f051bc2 0x2b6e11883130e4e 0x3e0a721c5ad1c85) (w 0x3da2782c7070e16 0x3b6e6f98edb0ee6 0x356a7c2c5971cd9 0xf641bf875d0c46)) (q (w 0x356e00c81128c47 0x1a6429b846f1209 0x3b243cd49058e22 0x2c1443187110e02) (w 0x2c1610186fb0b3e 0xe9c71089050f3d 0x167c47d80f3160a 0x3c6ad49058df6)))) (q (q (q (w 0x13cc67385171eda 0x167c1ef844f0c0e 0x28fc01d8dcc960b 0x356e710879f0e22) (w 0x14c2582c59f160a 0x394c1974ec98e22 0x3e1e2ad8f4e9ca7 0x17a429b4f899e86)) (q (w 0x167c47a45e98c5e 0x3e2e2e58cae91eb 0x24127c6c667153d 0x2c32482c72716da) (w 0x8c466b4f8f82f6 0x370e2f38dc29f23 0x199c10284730c35 0x3bfe6758efe8c37))) (q (q (w 0x50a7c9c4211c8d 0xa3a7cac5970b52 0x1dd47708e4f097a 0x12f633f86a50e1e) (w 0x3a0a20fc41f1c69 0x3c541134e4f81fa 0x3b1411f8b7118e6 0xc241bb883d05ee)) (q (w 0x1aac7b6483d84fa 0x22f25b8cce7161a 0xec7b94ee18ab6 0x12f476d4f158b3e) (w 0x1b5420f44bd9be6 0x3b6e0708112883f 0x25ca2dccc4b0b71 0x2a54625cf750ab2)))))) (q (q (q (q (q (w 0xcea7b9cf751edb 0x38645a68da10e1e 0xcee33e86a51be6 0x259409583131c61) (w 0x3e4270ccf1312de 0x288c52d890511b6 0x3c9459d82311c32 0x3ca44b34e198ea6)) (q (w 0x1dba7cbc9691e27 0x25dc70c876f86fe 0x38667cb8f251cd2 0x2c147cbc55914b5) (w 0x3e247b98e191e4a 0x3e6e3888a3e9f33 0x444710879f1b9a 0x1dbc7cc4f9d867a))) (q (q (w 0x1dbe7c48f731e4a 0xe12381c8df0e05 0x3e6621b8f250696 0x10e427f80cf1a31) (w 0x6d401880370f4e 0x37344c08de90bfa 0x1c4428884f30dbe 0x2dc45868df111fe)) (q (w 0x167c7828759121e 0x1b6452b48ff92c2 0x1fd46f4832e8db3 0x378478a88d70e22) (w 0x80c39386990d56 0x11bc46a8db49a33 0x3ce46f4c53110ba 0x38843cd83a70e22)))) (q (q (q (w 0x23fc0798d191e73 0x335c712822d0466 0x25bc482887911b6 0x2e944bb896312f2) (w 0x3c942cf8e691f32 0x25ac3b78f891ee6 0x3e7e36b86e691ff 0x2d9a7d0c5591419)) (q (w 0xc5c176894512a2 0x19d4131825f062a 0x33c3fa8bc30662 0xdc1d384ff11ae) (w 0x17f46f0801d0062 0x1a6436f8dcd0f3e 0x2c346f887110a22 0x3c143ac890f16e2))) (q (q (w 0x20ec10187270b3e 0x382c6f74945920a 0x17f430388d70e22 0x1aac36e8de11e2a) (w 0x80c393859f0d32 0x1c446f4832e92a3 0x2544710879b074e 0x3e84101894501e6)) (q (w 0x25462cf8f050eb2 0x25446f4c5591531 0x23fc7ae89519cd2 0x23fe7c48f730ede) (w 0x33a6f7c5111e19 0x17f40f4803109fe 0x37bc36f8dcd1a06 0x2c346f8851109e6))))) (q (q (w 0x3e725b8c59f16e2 0x38a45b84f0d8b3e 0x23fc1f28f0d16e3 0x3c143ac876f086e) (w 0x3e247b98f250b3e 0x2a5c2ac89748edf 0x3c143ac86830ede 0x1dbe7c48f730b3e)) (w 0x37cc47fc7070eb1 0x7cec59f0cfa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,402911604467305548626650698080924291088388),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314223014629288371585052),(19,9408979023550479835298),(20,128450877253388956818538501),(21,7674638256168252850309),(26,125355601207437),(29,14765670533),(33,4685909879624235917343),(34,7261835529744121302002566739337220),(35,1071983720276615337),(36,16643981409),(37,14130782456952109105184),(39,108203214755541699262603271),(41,130868802688602808906743815),(48,126457663250575),(55,89464348038143194538647559),(64,1116971880478351369),(67,262460819745340580137078677510),(80,56825896815999337094086789),(81,4462669916623847844076646281920645),(82,68009641365164960433545370),(88,8412679160296561352741),(108,11275083816),(111,130869245478019521155612691),(113,1491011),(118,100067639189659),(119,999917328669073543),(120,968373436358566035),(129,1033125766064871882756),(143,711616574712389655),(148,1148557009912447198),(161,1008926177124515936),(162,8412530502476195242009),(165,13134550210372281212969),(166,123709957873809),(169,1139532215585316888),(179,62871189992352237745176712),(180,68009198625294443101831325),(187,419247152002633912475140212974032112369668),(203,8377402724799867251619418779992086),(204,1148541615004549144),(207,67405731727066671241920652),(210,7708107969703015840630590578991136),(212,15532302638996890222600),(224,108202698242201285109932073),(226,122060220588179),(232,4624854909797813294788254985568404),(238,7674633752568625479820),(245,7121271975400382447766),(246,9372008966515296960686),(247,1013428124397068433),(248,7261734054629726838555180886933542),(261,10773348923201055662084),(262,6004316231099598000573751083728900),(273,810742502202318980),(274,1026915284316102788),(275,455616342612931225477283119236),(279,17613609726801645310645872814238875652),(284,139101979844796),(285,262474118076930293647676858374),(286,10847144912193109417990),(296,1035923583082487942),(297,1035927981531652230),(299,435612939840078501487211919295455374417957),(317,1806001728584532012),(321,1112492474403037348),(324,1108003719927357575),(326,2150098843603716468584700197396484),(327,102266259734690),(336,126034501461787381667758092),(340,76472860116356497841340573),(341,8707894651363545030829),(342,62870636653088118829883534),(350,5152348602382944499075917903282326),(352,108203214755541699262930991),(353,11437512780695877312527),(355,15237542063728671211558),(357,11363649242107862130708),(358,128452426897000134244352014),(360,860289795288826018),(362,9076626847213997645974),(367,71937838568131166416920721),(370,14610298719827592028177),(371,2596462899286320620911296036208657),(376,32038895664264827462058000),(377,8301904128514037399709),(379,76472859994754360032903313),(382,869296994543542434),(385,58337607600940520094040209),(398,14646976032994075500562),(404,1013430876397641873),(407,1387141674136010772),(411,136905774579798),(413,1139547610292125864),(422,1396149973036613654),(426,9187442420738211446838),(427,21103725755664602793293956060455157782),(434,855785096552431766),(438,828761848849604741),(457,1022574140041488761575365337126),(458,130870721258093759498174490),(460,14094540948),(462,981889732597473426),(464,136904768413877),(465,1013431975707672733),(469,106115355779234),(485,869298643609600157),(488,1139514621721690274),(493,1148555359033942175),(498,16980025501),(499,9408978992213727133853),(501,9298023808193998979227),(516,1108007568553951367),(521,869299742987010207),(522,1148524020670759074),(527,1148541613930717359),(531,1148522919883980959),(536,864796144030818462),(543,115759369887351677789798432),(550,89767428043307229095829545),(558,1148541613997547665),(559,1108007568822427783),(560,140204712960188),(563,887298196832829572),(564,896305396087570564),(565,950348591616016516),(566,124809201172684),(568,107599010100150317097787465),(570,1459208065542299652),(575,125358017388676),(581,12027664488512367419398),(585,117661570228358),(586,126457663250566),(587,126458200121478),(589,7221300425026880611669835067326469),(592,762626981446624902377776545812),(594,1022576255735541137062188507191),(595,8560118009301034123397),(599,15053020595190753755202),(602,38085258972469627871150124),(603,932334193106534532),(605,13872528070710259417189),(606,1139536614571450530),(607,849262534098836176721727119398),(608,119860593524899),(610,139104060407987),(613,139653412757623),(614,703177750449056501326776868884),(616,126035128835749417312296977),(619,16980254925),(625,108203214755541699263078479),(626,42373970153603864579779157329649672354),(628,13208332683068297371689),(630,262472305979671133941301526556),(631,130568047225458517709733902),(633,123709823770784),(644,67103316016394208050987140),(645,6789217068525546537093),(646,864795044384989340),(647,1031427681043259561),(658,1801492083522560018),(672,1029997548557217048855180664870),(673,4259940559476237568243381470343512272650354748),(675,122060220711062),(678,93091568025196665124397081),(690,77078245444448234050519202),(693,1022574140041488767624826994738),(694,126457663250599),(695,126035128804232467466305562),(701,1117020816129425449),(708,93998705134287252797775901),(727,1139548160047816861),(730,8523224525002509721750),(731,115457138711704185628008527),(732,2352974934330993486388430870093844),(733,21103644603738430964414112925221240876),(736,1013429776952729733),(756,4787215711312213245700121644335272),(758,1148545462288638128),(774,136904097587335),(776,8376944686985294753913264056713253),(781,107598678045244540498288645),(782,881482221023039857332140146712),(785,1139547607875887272),(786,128106796458149),(799,108202919607636518030991401),(802,114852675801898521180602428),(806,1071984270166769830),(808,13208364209366676987945),(821,11363757363134139375652),(822,1013428127618293917),(823,32947139744644019507281964),(825,1148555359906750654),(826,89464348029149190027550728),(829,21104030009139818081447655068085469228),(835,609136019573626447386241253544),(838,13134604256868827963428),(840,100615985537171),(841,115457138711701987074252859),(842,314473344264642967556124303385),(843,114852675792886373586264117),(848,1639370194458083372),(849,1639378441399271468),(854,1139541561568633005),(856,626469297182814283415147675804),(857,9335097462319832858797),(859,1135037413527748780),(864,1648378493358686254),(865,1648386740299874350),(875,1144045712428351662),(876,9408979016405801689250),(877,77078356160925530878050466),(886,14020097521899533074524),(890,96718751587136349269319728),(893,3416421),(895,103367511454560235886788630),(897,108505778175259344835493919),(898,2393557084698662332589892580884502),(906,140203236565158),(916,89464348029142593159110664),(928,33551602663459632861003820),(941,16711999672),(948,869283245211238424),(950,115457138711701986000461855),(951,1139536058708197463),(958,1144052860663316666),(961,9076667383459068944534),(965,623989487800123290906336002184),(974,38387195256937462955900969),(981,519972726879294638992658886025393591558188),(984,14093889002892771967038),(985,9335169517714511872120),(992,140203706269886),(993,115457138711705833821421599),(1005,1751936540138848260),(1006,11437553313091718209561),(1007,126033025614159698469126149),(1008,1787965337157812228),(1009,869298094524981415),(1010,1823994134176776196),(1011,3318039),(1012,1842008532686258180),(1013,7748447747163028619411),(1014,129659876868988179732037639),(1015,1032480683002443303965184925716),(1016,1751958533056086060),(1017,3514653),(1018,3547445),(1019,9298230997419579277484),(1020,1769972931565568044),(1021,124826092160020613624643610),(1022,9076653868811761819798),(1023,74357461301979076927676551),(1024,74357129229057802106028178),(1025,3481873),(1026,3547409),(1027,126941712344346214680379418),(1028,93696437024583479422476329),(1029,262470492037476332793191841836),(1032,3449113),(1034,3514649),(1035,3547417),(1036,11437445230550093045801),(1037,93695551328666361425813529),(1038,262463237744553761983627837444),(1039,3416349),(1040,38365811920806453636391324482660539411576364630033),(1041,16711868600),(1042,3547421),(1043,3383583),(1044,8523224525002509566087),(1045,3514655),(1046,3547423),(1048,4686036011203080994878),(1050,1013431975908999325),(1054,5132006767426203655235171515703458),(1055,3481897),(1056,3547433),(1057,2150190453584401461496005454520324),(1058,14499618272979467206722),(1059,1783483730447679532),(1060,14942340130748496445506),(1061,1819512527466643500),(1062,1842030525603495980),(1063,1787978535861379090),(1064,34894779011852227190011069044398328064087014342687),(1066,16711606441),(1068,7674624745369370738828),(1069,93394242494730004807254076),(1072,257522057164172478927826354196),(1073,11363649245956354228265),(1075,3137847),(1078,3547447),(1079,74357424408490929508958342),(1080,139103322169540),(1081,11437512783995016241190),(1082,80273342496875),(1087,14905541226988472623148),(1088,3547457),(1089,3252551),(1091,139103322169477),(1092,3318085),(1093,7261870196599025378302320429162534),(1094,1130504673687797908),(1095,9076834034239615385734),(1096,3318087),(1097,77078097816453000413569202),(1098,3481929),(1099,3514697),(1100,756685010740740136),(1101,1026900988382969956),(1102,14610298737421724516418),(1103,80273342496840),(1104,864771401797632064),(1105,1134987379439861884),(1106,1143994578694602878),(1107,963850593599782998),(1108,819735405523927094),(1109,1121522765952377038),(1110,125355600846953),(1111,123709487816852),(1112,1035953269896061033),(1113,21270224056100978138143382098443239432),(1114,9076653869361651949734),(1115,1035908187637710950),(1116,107598678058756990325727277),(1117,123709488013469),(1118,80273342496792),(1119,125908846616709),(1121,12950091770787864870978),(1123,1008886589873487968),(1125,3514721),(1126,810728206269186100),(1128,1148536116574019782),(1129,3449189),(1130,3481957),(1132,31133566412661804285370376),(1134,3449191),(1135,3481959),(1137,16712007863),(1138,657604719426961424),(1139,127008492937366),(1140,307042075775561167789715668996),(1143,14093884498192089227295),(1145,1071986468787191953),(1146,16980386011),(1148,108203399286036679835312166),(1149,1032518465439133596883513319444),(1150,869296445055221784),(1151,16846364904),(1152,314473344264642967556124311583),(1153,2596448046424069770453782051946525),(1154,126039851760693486037671977),(1155,126034354072493372836585513),(1158,3121529),(1159,139103322128532),(1163,1134992872366907445),(1164,125352446599209),(1166,13872528070710125199415),(1167,1121523861839069224),(1170,129359785628248726321930260),(1172,3137857),(1173,68915560935102388437680265),(1177,569519520464782982939780833430),(1180,5756032705080064180249),(1182,1117012568181407864),(1186,344407132170305037915831223934280924569641),(1187,2596398512802681696328759917281321),(1192,344407132170305043960460312992530961965081),(1193,5172583969358076896419974768468118),(1199,1139538264174731440),(1206,8560329705973257527462),(1213,440756830163169145189180882972),(1218,16711688361),(1224,9076622340864584368191),(1225,11437553318590417379350),(1230,9298194926832661831741),(1232,1148541614802854033),(1241,1108007568822427798),(1242,711649014467035166),(1249,1148544913673478303),(1253,68010231742057156204273716),(1255,139103322169492),(1257,71939646596776409890603142),(1258,1148541615004549255),(1259,14093426709),(1261,7932955736241568268438),(1262,9408870922864898834484),(1263,9076834034239615418574),(1265,1148554808607236246),(1267,93998705413544518783713342),(1269,9187491976835109216406),(1270,77078282130749907755303060),(1271,9408708773487171616928),(1274,38690090808141321588875284),(1275,74357498236005668575559814),(1277,9408965514402811355295),(1279,16711983319),(1280,77075810226508334890238102),(1285,2596448046424512667958534558154784),(1292,940873120095352198417305051181),(1298,140202833797270),(1299,314473344264642967556929617951),(1306,14093884498194371297374),(1311,139103322128580),(1312,77078356052838589461323934),(1319,9408979001009820156061),(1323,140204713017569),(1324,1026907584580100126),(1331,76472970796820940098805928),(1336,1026920778719633462),(1338,810733703222796349),(1340,123709958095055),(1341,933445176853336168330711982121),(1342,140202833838287),(1343,9371954918370355814558),(1344,819741998432395327),(1345,136905707946153),(1346,125356406153333),(1348,1116972980930379896),(1349,93091014645392451370721300),(1350,1148544913941913769),(1351,1148557009711014095),(1352,9334921796641772290208),(1358,11363649248705133256724),(1366,4649138005708648972312),(1373,626473526762809314453939830934),(1379,74357498236005667501957255),(1384,74356059178275094828253334),(1389,3984960646211910934569),(1391,89464532510089730620424200),(1393,421971238626495623837783361260723659489286),(1397,9408695262138332397718),(1398,9076653869361651949718),(1399,6936804533563372576901),(1400,115457138711705835902058558),(1401,115457138711705834291126303),(1402,6383316631413488566420),(1403,7261870196598804012851693875413014),(1404,3383607),(1405,38388006895662306659917849),(1406,3416445),(1407,2150098845719631791801134055735300),(1408,1071984270166614182),(1409,140203706269907),(1410,9335079445720085242036),(1411,544759509646406076895413289100),(1412,7748648030109607269857580032450585),(1413,16846127252),(1414,139104060407956),(1415,11437512784544503603222),(1416,1044961022799356068),(1417,140204713017564),(1418,1396198901773951014),(1419,3383679),(1420,56826191963905616159858828),(1421,139104798736604),(1422,9297884160865784561694),(1423,108203214782563847118823494),(1424,14130782487742193238120),(1425,77078356052853982623973535),(1426,9150310206077084893214),(1427,9298167939327006572692),(1428,2596457951153752788629761435336736),(1429,136901546721352),(1430,96718788228420167501348881),(1431,115457101795697489711996990),(1432,2548021),(1433,9408668240540568117398),(1434,833201119059836952),(1435,1035923583082487951),(1436,7932955736791659724950),(1437,833231906056503320),(1438,118210789040263),(1439,9408979025199747293346),(1440,115457138711704185023766583),(1441,139103322226896),(1442,17114800360),(1443,2629943),(1444,11363739315200122454036),(1445,106393699950458326626205728),(1446,139103590645948),(1447,136901546393672),(1448,101163123523656),(1449,7932928714643804070023),(1450,16711614647),(1451,846777897163399315),(1452,103366442524819),(1453,631407152995754114171500994708),(1454,1139548159443738805),(1455,40877493286893093070546677368456577159),(1456,14765711508),(1457,4361173682034490242070852326752391),(1458,125358352932996),(1459,2150190453584585897409895756611588),(1460,16979828883),(1461,105015844151461),(1462,3416373),(1463,139101979771037),(1464,5132026578699253348231273109487764),(1465,1148522920622260386),(1466,139102985756733),(1467,3449209),(1468,846777897163571333),(1469,1148557009710866622),(1470,1107989974287311011),(1471,11363433064927097757716),(1472,3383655),(1473,9408663734191356371094),(1474,1130538760830238870),(1475,107900983300638041969311782),(1476,1139534415481462938),(1477,1139534415682732237),(1478,17114800312),(1479,140204712927420),(1480,123709756276891),(1481,1139548159779184797),(1482,1013424278723928224),(1483,7932928714643804045462),(1484,2596440602764017399259206200377376),(1485,14647012062339038109700),(1486,2596457951153752716569418014162964),(1487,114856106900799831187292220),(1488,2576175539735826751410799137669158),(1489,38388006895667805359087654),(1490,1121498015665127448),(1491,136903627645109),(1492,316951035850177090650282180640),(1493,314474553190408538990710325280),(1494,1337602078234935316),(1495,2596405940442917354560615908376584),(1496,139104060408019),(1497,9076816018191838306482),(1498,314474552304843223513463832608),(1499,86867928686625),(1500,13540387581146570522690),(1501,274854729019115366590001463342),(1502,10921215642752396894246),(1503,1148557009711120606),(1504,316951037953259041289128001574),(1505,9664012297),(1506,114856697196610189892943964),(1507,11363716799950899028004),(1508,115461875015701),(1509,126035239624324992524451900),(1510,107598936367221066481573924),(1511,1121496924677243028),(1512,11437512784544503603238),(1513,62871706505693199774892168),(1514,11437553318590417379366),(1515,1139531663682060445),(1516,9408974512256620175567),(1517,74355727132377067642077332),(1518,9335160511064878760114),(1519,107598124629397786098835497),(1520,8301904129064732737693),(1521,77075699505508196780597405),(1522,1044961022799618244),(1523,37783433390982034291671069),(1524,2596435651003860257737006890909728),(1525,2596435651003860257737006890876948),(1526,8781695134059420057773),(1527,130857454665901),(1528,9298230997419579539660),(1529,1148555905367113890),(1530,7121271971551219277981),(1531,4503148070659668846165739286274198),(1532,940873120095352198416701169733),(1533,1026940575633998021),(1534,846777897297813668),(1535,1022575349041176426090307477557),(1536,8449437548707872874653),(1537,108210298305266000844955695),(1538,869298644079460514),(1539,851279847053607069),(1540,75566055071195379098968221),(1541,9408830389920510238877),(1542,1139538264443338916),(1543,8301958157414907936913),(1544,1026940575902449812),(1545,828761849185280148),(1546,11437553318590417354790),(1547,1121499673590669476),(1548,1121500773102297238),(1549,93091568025196665124528169),(1550,96718788498638895331934237),(1551,14093889002891697963059),(1552,11437373174605322436639),(1553,15089733919010300411908),(1554,819741999438700567),(1555,42041825384212115527003018169809076374),(1556,11437512780696078565398),(1557,14093623317),(1558,15827450544176243048456),(1559,1044961022799282309),(1560,314470321470415540720478142508),(1561,89464237222577360865640456),(1562,62870636653085369849487502),(1563,114852675792886372512530483),(1564,389300641935207681905832873525591345864708),(1565,2941239),(1566,762637562868388334203147034674),(1567,89464237222577360865640473),(1568,1126035161940942995),(1569,140204511649982),(1570,135254830145686),(1571,1108009767241474203),(1572,623979815286658158755778363540),(1573,15033098313),(1574,2596403464562838815329111993745430),(1575,1121531562716225717),(1576,1148555358832697527),(1577,8458527442281703817503829112725540),(1578,14430011540),(1579,96718788498638894392385561),(1580,9224480046622352752787),(1581,11806641357087226445884),(1582,122060219670551),(1583,77075699519013497903227025),(1584,130857454641328),(1585,89464347903039054343880729),(1586,117658684211351),(1587,105559626350617),(1588,136905708314808),(1589,15053034108739421585474),(1590,2150128559605231334346751075393563),(1591,108505815248920068880187454),(1592,1144019871287582878),(1593,117658348609669),(1594,66497856833787026402869393),(1595,107901352330105554903859260),(1596,9076811512392852299974),(1597,1108009218089869510),(1598,118210789040275),(1599,9150553435095270719608),(1600,9408965501208202059959),(1601,79167588868105),(1602,869295345544478880),(1603,869295895300382880),(1604,89464532510091380156342280),(1605,9076694401758298259591),(1606,1040455223410417811),(1607,8781695141208258961583),(1608,995397782700515474),(1609,824248351939559476),(1610,1130533264211607716),(1611,7121289990347775279263),(1612,123709957988512),(1613,1013428127618302111),(1614,123709488226464),(1615,1013430327111319709),(1616,11437512784544503373843),(1617,99515802632220),(1618,75564874335441879278280861),(1619,9408708773487305965734),(1620,126451958226985),(1621,139105000005820),(1622,9408911461310067622054),(1623,140204511650014),(1624,1022418282630906004),(1625,3166850113202627106908418604445470220431294481),(1626,1130538761300140182),(1627,77078097798411661318832287),(1628,4503148070054836992469201363058833),(1629,9371810785588952809630),(1630,9298023808193663434908),(1631,8449437547608159715461),(1632,9076874545743393079471),(1633,1139548710005153988),(1634,130855843790957),(1635,21270224100671354684668300110414200870),(1636,8523251547150365401238),(1637,13245293703768039637030),(1638,1148541614467727510),(1639,1139536614974324900),(1640,8523395679379461947524),(1641,77075810226509984157679766),(1642,8301827554674377588872),(1643,13208332683068834390054),(1644,628947895979257966596365402260),(1645,114852638899398225093468220),(1646,1148524020133961878),(1647,1148544911525945506),(1648,6494006103054195196039),(1649,16643711001),(1650,68009198625294442967613599),(1651,2072795),(1652,123709822853153),(1653,1139516821281816738),(1654,1135011022027219100),(1655,9076870068535266418886),(1656,115457138711705835902189630),(1657,9297978754048064987190),(1658,9408947485158747242658),(1659,1134992872836702269),(1660,16712007895),(1661,136904768676024),(1662,1148557008100319422),(1663,9335043392732535292066),(1664,1026918033095172228),(1665,108313439338637),(1666,123709823754400),(1667,886400735277397602011667947561),(1668,120960373399709),(1669,139102315258013),(1670,120960373399685),(1671,14942159953224739758086),(1672,981897982156210240),(1673,11437535333329435811878),(1674,6383334645262242160775),(1675,108312969494662),(1676,344405138328311346941495545931494301302804),(1677,93696104730988573316341785),(1678,11806488233050628382752),(1679,14020660473501886275644),(1680,14765670421),(1681,68916889231285583149793437),(1682,14020102025498824892508),(1683,114852675792886372512530491),(1684,114852675792886372512522269),(1685,9408965508355497582782),(1686,9150553421901131186296),(1687,115457138711704186634248239),(1688,74960485212607560323203220),(1689,129757876101316),(1690,115463853331053361089617967),(1691,9408839382824302059682),(1692,9408979006507244077215),(1693,1121522765482082451),(1694,3088695),(1695,114852675792886372512571451),(1696,108203214755541699464142895),(1697,2596448046424512685994376161935428),(1698,9408947485158948569250),(1699,11437841578103627202598),(1700,1148545463832150192),(1701,107598678076773038438522948),(1702,1139516820879220900),(1703,140203236507838),(1704,120960709066900),(1705,6789217068525882196125),(1706,120960708944029),(1707,96718788498638895130607647),(1708,74357461157846294518423702),(1709,1139536065151598780),(1710,68009825913684786888851607),(1711,1148555359436914878),(1712,7932969250889076744342),(1713,10367538570177045381128),(1714,74356870862035935812698271),(1715,9335178522162974015650),(1716,93696104699460626340372505),(1717,9408911461862038323398),(1718,9335174033409303806120),(1719,140204712566957),(1720,7637744768021773295756),(1721,269902968788186869195566759980),(1722,981897982156111924),(1723,9408947485157539201183),(1724,1044962122311065775),(1725,981902380337037398),(1726,4259616578594857141790073091914923799635935276),(1727,7010591510957722427527),(1728,9408947493957323702462),(1729,74961592138865116760277112),(1730,136347495702553),(1731,16643792921),(1732,1135026966690889852),(1733,1035947774888738918),(1734,124826313813702166018711574),(1735,15302303891),(1736,125909249401001),(1737,124826313813717562738589758),(1738,89464348038150891455676424),(1739,115457138711704186097483831),(1740,896315842521899142),(1741,981897982155915292),(1742,125358419640452),(1743,4686036011203080773682),(1744,9335174023513095176360),(1745,981897982156013608),(1746,1026913082138239000),(1747,9335083931727190958242),(1748,1004420922859913246),(1749,76471679394125893476884642),(1750,11474018942780788867080),(1751,15436906723),(1752,9150409306713055330424),(1753,93699942342885263777652774),(1754,13134545706772720951337),(1755,115457138711705835902189662),(1756,626468995062080380993931813032),(1757,66498484090639526938181777),(1758,17114833101),(1759,7674633752569565028492),(1760,117654254436377),(1761,140201625510047),(1762,68916557090809215412502669),(1763,648554082684100632),(1764,7895918079571503816727),(1765,136902151168181),(1766,130307430326404),(1767,12027664488512367419431),(1768,3456759802610970293228846808983953707041439748),(1769,74356059200793093166407842),(1770,140202431144134),(1771,11437274089914821238809),(1772,138003474841748),(1773,114852675792889672121196597),(1774,131407076188294),(1775,131407277514886),(1776,107598678076772488547999780),(1777,981886983952621719),(1778,1144052860663316671),(1779,1121524411594997800),(1780,126450683011097),(1781,129757876101284),(1782,115460643593078191650512958),(1783,123709823770783),(1784,139103322013844),(1785,139105000005852),(1786,77078245480483081000902790),(1787,114856107175521057925709940),(1788,107603142224867673168977988),(1789,7010591510958125006983),(1790,139102986404013),(1791,9076834030390988685446),(1792,126455112474729),(1793,16711983288),(1794,7708078259142072991503992664530980),(1795,1022569606016082725675769102377),(1796,1044961022799421613),(1797,1950162546057314324),(1798,135254360244374),(1799,815243901531111464),(1800,2150098845719558045365482201071620),(1801,140204444524728),(1802,6198808639032118452264),(1803,101167217795220),(1804,626472923812176692826803273752),(1805,14765711556),(1806,1148557009912316094),(1807,1035925232349929606),(1808,139104060448956),(1809,8449437547608159789189),(1810,13208364209366677250121),(1811,1148544913002610895),(1812,139102986346669),(1813,8264843959344669401113),(1814,140202632265839),(1815,1013431976714281105),(1816,255046176679795867854066466838),(1817,59488916131983744046680402108340305926),(1818,1148548761964372158),(1819,140202833731774),(1820,1071986467646464175),(1821,1121496924677243037),(1822,15348267596607023644776),(1823,8117513257767505510534),(1824,139104060186781),(1825,139104999710877),(1826,1148548761964232863),(1827,140201625632927),(1828,123709958094929),(1829,9408979014204631015586),(1830,1013431975841890449),(1831,93091752492638501932867609),(1832,1148541614802854045),(1833,1607818055877165076),(1834,1108003719927685270),(1835,1396180210076278806),(1836,2474746160557239841457292339200020),(1837,123709823385745),(1838,140202632405182),(1839,93696104730988573517668377),(1840,139102650605716),(1841,2596440602764017399259205999001622),(1842,96718788228421267012976657),(1843,14093884498192558989367),(1844,2040039),(1845,93696437024583479422345241),(1846,119860593524760),(1847,6420241645857945133211),(1848,16712122597),(1849,139650191532151),(1850,76473745600622027148517524),(1851,139104127328388),(1852,11363757332347545362452),(1853,93091568047714663261249556),(1854,139101979516989),(1855,138003609215111),(1856,96718788228421268288020505),(1857,11363739317949035880468),(1858,96718788507646094452449305),(1859,96718788228420168440864793),(1860,1148541614803312848),(1861,14765162643),(1862,314474553190408538990576066592),(1863,860288145685758111),(1864,21270224085808818997929907575645798420),(1865,9408852908469007302810),(1866,609133602644441524198700105860),(1867,123709958095053),(1868,16711614633),(1869,16712122537),(1870,16711868585),(1871,9187446928192774258868),(1872,1121514517601632436),(1873,6789194545579406041221),(1874,114852675792889671047356461),(1875,136904097587350),(1876,16711606453),(1877,96718751587136349269131295),(1878,100617462030469),(1879,136353804632183),(1880,21270183533376267524117599657289572381),(1881,9408852905719624155286),(1882,96718788228421268288036893),(1883,11437553330685045162015),(1884,140204712763580),(1885,1148557008301646014),(1886,6198813155830516449320),(1887,815233455163146264),(1888,950360688592978068),(1889,92365486620697),(1890,869299743725289634),(1891,1040432131384615062),(1892,16846127300),(1893,869295345544487036),(1894,8120967192),(1895,16643792920),(1896,8264965591174996852832),(1897,6789226074075533926550),(1898,93091568245876895357747245),(1899,1013431976714690720),(1900,7748672788910392995490671335276591),(1901,810733704968315012),(1902,628947895684105556716598509716),(1903,475426708082689692630238068884),(1904,657599221734514775),(1905,9076843046387410395302),(1906,9150598491985956544632),(1907,9150598490336890331256),(1908,9150598493085333971064),(1909,139103590228131),(1910,648557933122297881),(1911,15348222528170928521238),(1912,115457138711701987074228275),(1913,74959267587872811111186552),(1914,945824880326280696908633989159),(1915,9408965512752537133215),(1916,609126650177158998776142250116),(1917,8523220018653901873302),(1918,8302030248547540246552),(1919,1139531664957227170),(1920,609136625549358421578226122914),(1921,574474000446782233771974582422),(1922,139104798671068),(1923,136904834859108),(1924,1139547607807819828),(1925,1121502422502916148),(1926,9335079445719548338325),(1927,9408699760789754757279),(1928,8301904120267162320926),(1929,136902150111256),(1930,1139536065151516876),(1931,119860593524808),(1932,1013429776953213000),(1933,1139541563179245741),(1934,93393799696300595745202212),(1935,1004404982089474194),(1936,316951036920110767672687640608),(1937,7084410015749225414812),(1938,139104932864184),(1939,8621046651157975999391358970568708),(1940,16711688375),(1941,1130507972356915350),(1942,67103463518288104782012566),(1943,93091567993669817861308421),(1944,85768417058849),(1945,126459139006569),(1946,65894058146376852752597022),(1947,135255500456008),(1948,189338635751579772162421834535784125751184108955009030),(1949,1892439),(1950,8302034753246746378385),(1951,1139532215585407016),(1952,120959433744517),(1953,16643981399),(1954,1107986675685154966),(1955,8117414157133615865989),(1956,67103020796430335752716433),(1957,68009715161141307633746065),(1958,130306893562061),(1959,8120885272),(1960,21270224085808818997920896526691065876),(1961,11363716799951167463444),(1962,123153423196184),(1963,792374717153412948367394471956),(1964,123151745474585),(1965,15033098265),(1966,98961885397017),(1967,16643711000),(1968,6510272536),(1969,15033098264),(1970,76473118393298125115957410),(1971,89464347867006408698503176),(1972,125908712800453),(1973,66498151932146012046540932),(1974,15033172055),(1975,1139532215585505332),(1976,62870046294216368882516103),(1977,1835095),(1978,794711),(1979,93997782959210404992327709),(1980,9076870067984973611171),(1981,950363987329343654),(1982,1032518465439336260519233757225),(1983,869299194305093801),(1984,1144019320927789214),(1985,1139548159980830930),(1986,1139532215585701912),(1987,991319),(1988,2031703),(1989,1148555359436939483),(1990,1116958685332807721),(1991,9335115471768056504477),(1992,108202661339699891323461673),(1993,140201625657503),(1994,1139533865859792992),(1995,105558955261977),(1996,76473745582582886136553527),(1997,139105067081924),(1998,139104932896993),(1999,76775497444674020832575662),(2000,92364815532057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39d62cf8e75121d 0x38843cf86211f35 0x2ec451f46218b3e 0x1ac62cf8f690d62) (w 0x545d8c4c108d5 0x2da445f87110b5e 0x167c7b486b1147e 0x1e7c31088fe8d63)) (q (w 0x3e743b746218b3e 0x3c123b7cf891ee6 0x1d6445fc7071be6 0x3dcc2cf876f0caa) (w 0x33c0f4476f9f12 0x175c30248ff89fe 0x38a467f4a3f8a22 0x391c6e18f0e99ff))) (q (q (w 0x3c3e17184409b87 0x3c3a7b3c0831ecd 0x1c3c6dc4f0f8802 0x36e63528df3169a) (w 0xdba7cdc2fb051d 0xfc41fe8a471da2 0x3e9605d81b09f47 0x3892764cec90f3d)) (q (w 0x37140c34fa78d72 0x5bc1974d239a46 0x81412e417182e2 0xeec17484429b8b) (w 0x3ea607c89f48777 0x36ae1ec8dab1efd 0x25dc7d5c65d12dd 0x3ebe17689489f5b)))) (q (q (q (w 0x281a155c2ab0bd1 0x48c4c945e99e22 0x302e2948c0a9e23 0x3ad27d8c13506dd) (w 0x44445e4eb5876e 0x3bac2cf84bc9f67 0x1b2c78d8f22897b 0x3c6e1278fb09dd7)) (q (w 0x91c1b9874f1169 0x35e06b8102916b 0x214a36dcb3f0db5 0x3ce2177c2ef0fe2) (w 0x335c68c8233045a 0x24144a288db01e6 0x25d44bc86611c32 0x167c7c3897d12c6))) (q (q (w 0x8ce2ac8f7312d6 0x2c14531895112ed 0x2b0c50a8f250cce 0x3dcc7c3823315a6) (w 0x296c4a8896e8467 0x2834792865b160a 0x8cc54f8a99152e 0x2e92119cf731f0e)) (q (w 0x2c145118f990ab2 0x8cc51b8a291e4a 0x1d62119cf871ee6 0x188c7868f0516e2) (w 0x8cc1f28f891e4a 0x8ce7348f730b3e 0x1f7a429cf871e86 0x11cc080809100ee))))) (q (q (q (q (w 0x2fb414740778412 0x1ddc3bc8d790c92 0x1b1466f86730e1e 0xee459446738836) (w 0x24161bc8b8c8fbf 0x25e44a2c5631535 0x25447348ad892a3 0x157c54d4951959e)) (q (w 0x23544918dda96e3 0x1a3c34482030d1a 0x15b41b249238e46 0x34665b8897897db) (w 0x1f02486c90d0ea9 0x1514204835b1bba 0x149c2e88751199a 0x251456c4e198c66))) (q (q (w 0x25e470c8b8d1e1b 0x29345558d191572 0x32fa4a8c95115c2 0x6443a4ae18222) (w 0x151268cc015001e 0x382c11c4e198a4e 0x21c478a88d701e6 0x80c3468527121e)) (q (w 0x19f432a8ac50e4e 0x1f4456e8ab919f2 0x285c5198a650f96 0x208c1bd837506f2) (w 0x267a346c94515b2 0x267e07980fd1cc2 0x2d0a346c68d12f1 0x1b1c6774b438a22)))) (q (q (q (w 0x382e1bc882299df 0x270479cc1391889 0x246c58b87ad0806 0x14442fe85810f1a) (w 0x1d44345868f0d12 0x2b647058a6515ba 0x123470c478d928a 0x1d443c68733159e)) (q (w 0x366465f88748f1b 0x3864306831f06ea 0x1c943918a33158a 0x251456c81c50f1a) (w 0x1d444f98b4315ba 0x2aac4a8868d12f2 0x16445fd478d949a 0x21d401d847908fa))) (q (q (w 0x311470c860d1aba 0x180243ac9f30a4e 0x71443a49f383ca 0x2aac4bc8f0d0ea2) (w 0x34623c6c78d149a 0x2b1243ac5930b46 0x1ec449688fb1b42 0x285c5198403133e)) (q (w 0xdec1ba8a650caa 0x1a2c4118f290eb2 0x21d44a28ad90ea2 0x29944918ac490eb) (w 0x3da432a8a33142e 0x33e475488551e52 0x1f7a491c5270a62 0x2b723efc1bf0806)))))) (q (q (q (q (q (w 0x34642ce88751246 0x25e478689790d1a 0x174c2e785c91382 0x2aac4a8878d0b66) (w 0x2dc455c468d949a 0x8ba346c9790d1a 0x1614081422f8456 0x40e4b587e1113a)) (q (w 0x15242a585e30929 0x8bc5cd83528f1b 0x21d618980f701fe 0x1cdc2058235198d) (w 0x1c1c3868ca49247 0x254639b8e6a928b 0x33944cfc3c90755 0x289a4e0cc87192e))) (q (q (w 0x7e438d4a17876e 0x6fc49d4a3383ee 0x6f44a1493b839e 0xdba4a1c93b1362) (w 0xf746fe406780ce 0x29962e58c50949b 0x2792567cf2919c5 0x20f477f4add9f0e)) (q (w 0x3b2241ec59f1b56 0x35341ec8e210c4e 0x2b3c4be46278b3e 0x299a567cf871e52) (w 0x189e1b886270b3e 0xf744388dcd1c41 0x2c3a8813315a2 0x7ac77f43dd864e)))) (q (q (q (w 0x52412f81150452 0x71c47d880f1076 0x265c0f5c66501fa 0x3ca403f82a9155e) (w 0x252c55380b10b3e 0xf745158971141e 0xf7617b8627159e 0x149c4438113121d)) (q (w 0x2c403f81ea94cf 0x252c5538aaf132e 0x299c5158971141e 0xf742cf8f290552) (w 0x7ae3138acf05ee 0x79411c84f30981 0x21c4533859f07be 0x7aa154c01713ca))) (q (q (w 0x2b3c31382a9160a 0x173c35841eb99ce 0x2abc29388871b06 0x38640e28e9485ef) (w 0x149c44386b10b9e 0x158c54943dd8ea2 0x25c479482f70983 0xaa40f58ce707ba)) (q (w 0x7ae5678ce70c4e 0x2b3c0f589e51079 0x1dfc7658daa85ef 0x111411c801887bb) (w 0x4cc0e283690b9e 0xbcc5488a67064e 0x1d4443883dd0552 0xddc5678ce705ee))))) (q (q (q (q (w 0x19046d741eb83d6 0x129c046827485e7 0xf7627c86e685ef 0x29a222cb6704c1) (w 0xce0c281830066 0x29e27880150929 0x3932253c5171ae9 0x1c1c5c246278b9e)) (q (w 0x2409e46418f36 0x1e4c3778796907b 0x2a462cc8c0a8f27 0x2b3e368848d1ad5) (w 0x2d0e09d813308cd 0x395a5b8c3c51c9d 0x1f2c5d5843d168e 0x106459c4b8587fa))) (q (q (w 0x3da42ce85309673 0x306a5fdcf171737 0x37b42a44c0b8786 0x306e38387110ec6) (w 0x30ba38cc7190731 0x1512628c2211962 0x20c2652c46908d6 0x3aec4524cb18b66)) (q (w 0x1512663c3f107fa 0x21da672c7591bbe 0xedc0214d199b26 0x35761dc80429a9b) (w 0x4fa108c21104d9 0x73c5964d9381c2 0x16e618985b8965b 0x28ca6d5c6a51bd5)))) (q (q (q (w 0x2c843d64ded8a4e 0x2c8638e87650e56 0x7e40fa801313ed 0x382e26784ec93ef) (w 0x171a6f6c7711bd9 0x1d246f648c39186 0x1f3c3ea88a513fa 0x37b6009800d002e)) (q (w 0x7e60fc81f3199d 0x202a667c6bb1185 0x12542a74e4d89ce 0x1f0438886cb1c9f) (w 0x1252735c7490f7e 0x328c1a24e9589e2 0x3b2e0f9801303ee 0x100c4548d651351))) (q (q (w 0x340fb801707fa 0x3c361f881f50026 0x22ac51984b90ef9 0x3d0e293828b0e86) (w 0x373e31d8dcf0c71 0xc4c42b8f2710b9 0x3d0c2e4877c9e4f 0x1d0c2938a330516)) (q (w 0x3d0e0f08c9a9467 0x15242a2813d1d2a 0x3e2626a86009ee7 0x3e6611c817b0c0d) (w 0x18027d8c1150291 0x3ede2e48fb58b22 0x12e4447c5c9111d 0x3eee34c86ec9f73))))))) (q (q (q (q (q (q (w 0x3dcc27c841b0f81 0x3ef62e88749092a 0x331c78687511151 0x331e009800d002e) (w 0x1512786c1391971 0xee47314fbf8e86 0x17447df4fc18626 0x3f162d085309f87)) (q (w 0x10227e3c5cf0811 0x13946b54fc98b92 0x19e438787770ef2 0x9b2272ccaf0d8a) (w 0xca26b5c373048a 0x32243c743298a3a 0x329a644c3c705d6 0xc7c1b88cdd00c6))) (q (q (w 0x21e457e8792994f 0xe6431285349f97 0x381657e8e048c4b 0x2db457e8c3710c5) (w 0x38165b68e04986f 0x33ba7e6c559066d 0x157c5514cef891a 0x15645514fcf9302)) (q (w 0xa8c15781ec9fa3 0x8c46144fd384fa 0x3f567e78ac09853 0x31a27a0c03d1e81) (w 0x26ca7ebc74506f2 0xee45f44fd98bba 0xe429a4be98e4a 0xa3a01cc527007a)))) (q (q (q (w 0x2602192cad1064a 0x29a7edcaa30ac6 0x180430285910b3a 0x15c427b8f689fbb) (w 0x1d342938cd10a96 0x36560428d949fbf 0x3f862d58599001d 0x31e63a6848d18f1)) (q (w 0x21827f1c5631545 0x15c13a4fe58c12 0x19e424882490a96 0x167468242498e9a) (w 0x384073817e9fcf 0x3f41e2832e9fd3 0x5862ba81609fd7 0xfae0c083eb030d))) (q (q (w 0xc4c1188f7706a5 0xefc0e584428aeb 0x3f961018fe49eef 0x23a7f6ce9f070d) (w 0x2fc067836f04ce 0x7a41528c710022 0x5ec1f48a670a1a 0x1e8c2628b950eea)) (q (w 0x3734487859f0f36 0x137426984b1110e 0x174c2a588711e2a 0x2c147f687510a92) (w 0x17244d942678a4e 0x26ce2ee8f6887d3 0x2e1a5cac5990a65 0x196c3048db50462))))) (q (q (q (q (w 0x14ac0848532970f 0xa54149832e9fdb 0x72407e8bea852b 0x13ac3d64fef8626) (w 0x13458b81031cce 0x163443b802501f2 0x10f45f48beb1cc6 0x1d941898ba91d1a)) (q (w 0x1f2c1fe8fef0e6e 0x39927f8c3bf0e4a 0xd6c3e04e658386 0xd6c67287c09fe7) (w 0x1d143888e7f199a 0x3a9a672cb8d0ba2 0x2e3467287bf06b6 0x1522672c5d10e8a))) (q (q (w 0x12e42d84ff586b6 0x144c6ba45b18962 0x219c75b4ff78a32 0x12cc2d280a290cf) (w 0x3fe616e80be8147 0x31be3998c6f0ca1 0x2eaa7fdc5d51931 0x3ffe1df8ffd8806)) (q (w 0x2c52800c59d1ae9 0x120441c854715f2 0xe1258ac8d904c2 0xbcc2a550038d06) (w 0xbce1ac835b0e36 0x27441798b3f1d41 0x208c67c87710e7e 0xbce4ff85271472)))) (q (q (q (w 0x176c6ba85a91f05 0x27fc1798e1d16f6 0x28e43b8873f0a4e 0x2d14341823285e7) (w 0x8ce1798a2b1472 0x3bac65542f393ba 0x3dbc5bd8e4b0cfa 0x1cfc4e882f30b5a)) (q (w 0x8ce1198a390ee2 0x31ba179c2db051d 0x21b411887371a26 0x32921acc65111c2) (w 0x274666881370262 0x30444eec0090225 0x152c72a8d3b092a 0x367259fc5270e86))) (q (q (w 0x157c5144c6f9db6 0x37347204cd192ca 0x149c2d685310076 0x21b446e888a9a27) (w 0x129e28884a69c3b 0x2332725c2ed04c1 0x221c1c2813b0266 0x3c945158b0504ce)) (q (w 0x28b4119825510a6 0x8ce3078a3919a2 0x3a6a133c1df1935 0x3a862cf88cd9e0a) (w 0x28e430782331406 0x28e2119ccd1145a 0x28bc6688a2d1f3a 0x78c30342338466)))))) (q (q (q (q (q (w 0x181c2e48ff69dd7 0x16946ba4f6f8c02 0x3dbc2ca86271f07 0x272c3004f6f83c6) (w 0x76c4e5cc9d0746 0x3a547df4ff78ba6 0x16542968fc90bfa 0x16842fe4fbf8e86)) (q (w 0x2bc42d98fbf094e 0x100c2208877162e 0x24fc0e782330e66 0x3fdc4d689651ede) (w 0x339474f4fbf9462 0x3a7e7348fbe99cb 0x3a7c1768e9d1405 0x28ec3e58f6f127e))) (q (q (w 0x3a7e1198a2319ca 0x180430385c9094d 0x1d6433e8a2e9edf 0x34ea517c2330e46) (w 0xec73481131db6 0x3efe2c0852716c2 0xbb42538267127d 0x4e462b8a0307d2)) (q (w 0x288444089ad06f6 0x2eac74689270806 0x7245178fbf19b6 0x1f2c74f898b14ea) (w 0x8cc5118ce51476 0x35d2133c74312ca 0x149c5b084d91caa 0x4740a480f318aa)))) (q (q (q (w 0x129c7a189ad036e 0x129e3a1896507d2 0x173c7e3800b1ee5 0x19f42c88d7508fe) (w 0x33e45b084d91cd2 0x5240798c550a4e 0x24fa510c74312ca 0x6dc0e389ad03de)) (q (w 0x129c08a8a21036a 0x17247c141c792ca 0x79464e89cb1ede 0x3dbc64e900083df) (w 0x7c2253cf6f0b22 0xd4c51d87010ba2 0x1cec40d8231081a 0x26b408e8e691462))) (q (q (w 0x2be4253844903c2 0x262c0e3880d1702 0xe0c501808503de 0x99c785837912ca) (w 0x39fc6ef8fc2838f 0x18120f7c5d10e22 0x19f45a241f18892 0x19540e38a2884cf)) (q (w 0x71e3a188230eb2 0x71c5158f5d12c9 0x1ba415982f2838f 0x3ce2179c3970dd6) (w 0xbe436b44a78ea2 0x124459e493f8dc2 0x8be18c822e9317 0x1baa4d6c0f30291))))) (q (q (q (q (w 0x3874497493f927e 0x272e39b87ad126a 0xf2e64b82f90795 0x28dc66881c71459) (w 0x1c6c2be877c838f 0x33ac6d34a03988e 0x10fc5784a2185f2 0x15242bb871a887f)) (q (w 0x1c6a072c0e101ca 0x14d42b98fdf01d2 0x1d3429380e50a66 0x1d3467740e58c16) (w 0x3da43538d3281d3 0x39600580e48ae7 0x15de6ea845f0929 0x1bb2053c0a70a8d))) (q (q (w 0x14047fc46ed921a 0x288e58188d08a03 0x365a515c4f509e2 0x1d0c70c4a2d87fa) (w 0x12e42e488aa945f 0x1cac4868cda9463 0x12c453f4a378e3a 0x17843a48bbe9477)) (q (w 0x19c40744a758d96 0x29fe0eb8f0c81d3 0xdaa62bc7491a89 0x325e3a883270266) (w 0x20c2186c30d11e5 0xbb446c48f3881a 0x33966e6879a99a3 0x183475380e108d1)))) (q (q (q (w 0xa6430f4cef945e 0x187e2cc8c088533 0x3424eec01113b9 0x1c743224c098a36) (w 0x108420d813c8c8b 0x354623e8d509a8b 0x1efc6b382db177d 0x33bc5b04d678ee2)) (q (w 0x17fa6bac5270076 0x158c0e345ff83c6 0xb420e3c9651452 0x265a168c397054a) (w 0x11d24b2c97101fa 0x46c57f4a298046 0x46c3f04aff822e 0xfd43f84d97822e))) (q (q (w 0xd7c3f543f587fe 0xdba3f5c31f0686 0x1d3c1268c8f05b6 0x13e40998492991f) (w 0x444b6864b06de 0xc7c295871b073e 0x1faa4b6c74f0c16 0x311c1cd896d0212)) (q (w 0x182c3a7852b0e36 0x382414747eb863e 0x1fac00b860b049a 0xa3c19f8b1092db) (w 0xc7c0708c8f06d6 0x182c4b687eb002e 0xacc1a34b118e9e 0x2c44780821d0c56)))))))) (q (q (q (q (q (q (q (w 0x1d3c00b87eb12da 0x5210ec31f0c16 0x1c6c2948f6917ca 0x124c032836f073e) (w 0x3824147831f0c8e 0x1d3c4fb860b1af2 0x30bc23344938d8e 0x155c54446478c5a)) (q (w 0x884453889f0742 0x124c327824f0c8e 0x1d3c4fb860b043a 0x11a411086468927) (w 0x182c3258649049e 0x124c3a789f7043a 0xe842b18a8888d3 0x191c110889f117a))) (q (q (w 0x27e210ec60b043a 0x27841d089610ac6 0x1244563421d843a 0x11a410e83a18e9e) (w 0x14b45ee421d8c16 0xfe085803e88d3 0x130210ec6710439 0x338c55784919f0e)) (q (w 0x13062d487a08927 0x260a323c74f1e35 0x4ec4144649837e 0x304c5008cd88c9f) (w 0x2bf45cf474f863e 0x1fae7b486288f43 0x2ffa414c40312b9 0x21143fc846308ca)))) (q (q (q (w 0x133c14b86c111e2 0x347c2758567057e 0x1eb421d8cdb1bb6 0x2c5c43c8927165e) (w 0x1f3c42b8b6d0fea 0x1d9438e877f0e56 0x159c5dd44638772 0x2cbc3d682bf09d6)) (q (w 0x2454440872b0876 0x1dfc68f8909162e 0x1f1c3b28ddb099e 0x2bf438e83b919b6) (w 0x16746d144659216 0x4247d946c18b22 0x27de1768f7692db 0x1e5c15d84c71015))) (q (q (w 0x69469f8443087a 0xaee0f38626834b 0x10343aa8d3d0699 0x131e398871d0f8e) (w 0x1e3c2a184cf1771 0x1f1c395871d146e 0x1d943c885670eca 0x242c57e89151102)) (q (w 0x1cac3aa8909162e 0x2c8441884eb0e3a 0x5c45e45438faa 0x27a2313c013001a) (w 0x189c2b08d45199a 0x189e00980170a4e 0x4c3138ee113c9 0x105620a8017001a))))) (q (q (q (q (w 0x10f2313c5d11c5d 0x12542a547978282 0x10ec14b878e9403 0x167449e4ac7877a) (w 0x55c0d84b118b22 0x2e7e2cf8f9482af 0x3d2a253c5d3094d 0x169c7174bb983be)) (q (w 0x2f960888c5097bb 0x1a5a532c77714c9 0x4e459c46978e4a 0x14b62968fc89673) (w 0x3592515c5e11455 0x14a430f4bff8ea2 0x19163e386448c3f 0x302a339c74b0ce5))) (q (q (w 0x1f1c5904c0b8e4a 0x28e00580a29643 0x2e1a4e8c74d13a1 0xb441794b878e76) (w 0x288e2f08a2285e7 0x1123a0c68b0e81 0x385c76e40458626 0x12fe39d84be98a3)) (q (w 0x3cda647c1d71971 0x1c947024cb98ea6 0x34f63308d9499b3 0x28da69fc65b1fc9) (w 0x385c3a74a378f96 0x126e393849a8e9f 0x10fa61bc723186d 0x43c691443f8f96)))) (q (q (q (w 0x1f7e39287de9a47 0x125a0dcc1b91965 0x34940d244979f7a 0x32ce3bb8f8a834b) (w 0x33d63a58b7319e9 0x1c3c5f982cf0c95 0xa6c5e3464b8e8e 0x1fd438e83c30c8a)) (q (w 0x34964858afd122a 0x1e4265ec27d1979 0x3a126a2c7670ace 0x35963e588ef1252) (w 0x1d4400881331c9d 0xdc476283669af3 0x1c941e2854c9b2b 0xe441c783508a9b))) (q (q (w 0x1a9464a8caa871f 0x369e2d08e508723 0x3c9c011801f10c1 0x8c42268bc704be) (w 0x7e10186090626 0x8e3a485d10811 0x37562c8859d1e2d 0x7241fe804b1459)) (q (w 0x385e0838e8a9c0b 0x38761bf83d708a9 0x326e2e98f891935 0x396a0eec51d03b9) (w 0x39462d38e4f83c6 0x135c47a85111b15 0x3a7e11c847e9d17 0x4340bd8ec90c42)))))) (q (q (q (q (q (w 0x2b4c2d38e8b0c0e 0x214a745caa91f0e 0x14cc73a870b1d36 0x2aa47c38ad31d16) (w 0x135c7cc4e758b4e 0x35d45b085cf1b16 0x23d42d389f110e2 0x173c53c4e8b9cea)) (q (w 0x12c473f886e9d37 0x2cba764c7110e0e 0x70c2018eab1252 0x2dbc1d383df14c6) (w 0x3b242d985d3137e 0x253c3b1877115ae 0x3a2c5698e751ca2 0x19547b288b09253))) (q (q (w 0x1f3c0e184031416 0xe9c1ef83d314c6 0x26fc56b84cb16de 0x253c4f885d30ba2) (w 0x16bc5428e751ca2 0x24a45c98e8b15a6 0x362a1e9c5a71d2e 0x169c47a83d31d36)) (q (w 0x4ec4ed43d39cea 0x16be2e68fb48997 0x25fc458c5591541 0x2d148018b8c9253) (w 0x27c621b832b0696 0x2b2a542cc2d10bd 0x7c25c9c20313fe 0x377c6c487c11456)))) (q (q (q (w 0x1d64411859d0b22 0x29ac6ba8a2f0c1a 0x17443a189fd13e2 0x67421883ec93e3) (w 0x1c4c3bc8605068e 0x1eec3e086251456 0x16446ef8d991b12 0x3a9c30688bb0b3a)) (q (w 0x27f42938d75145e 0x8cc5d385d10e86 0x294c4f8834b168a 0x1efc0f787c08467) (w 0x2d145c6835b03df 0x3a9c11985d10e86 0x27ac4e342338ba2 0x27c674e8a1c93d7))) (q (q (w 0x27c4458c8b11561 0x39a456a49f192fe 0x1ca63338728985b 0x27aa728c55912fd) (w 0x27ae4bf8115023a 0x3f9c64e8a311b11 0x24a45584d899cd2 0x8cc45849299b12)) (q (w 0x17dc299423395d2 0x52424080f3145e 0x21ac46f88150c7a 0x8c4304834d10d2) (w 0x39a433e8ad51596 0x149c4f58cf90caa 0x1cdc1fe8e511562 0x27c40428929036a))))) (q (q (q (q (w 0x8ce4bf823312fe 0x2a8231ec6b917e1 0x326c05342338466 0x271c58e85d31e86) (w 0x17bc08a811d07d2 0x2e4c69e40a794d6 0x29c1a98869107e 0x1d0c5d38a390626)) (q (w 0x29ac4bf85591562 0x8c439d86330466 0x3fc02240a793e2 0x20fc4328b6d0596) (w 0xd4c022c86911be 0x30b40538aa08467 0x2d842ac8ab0814f 0x28e407e89a50b42))) (q (q (w 0x29c529897f1d52 0x29aa458c0f31542 0x45454249299e52 0x2144d28b3f1516) (w 0x28e4565897f1542 0x235c4208728934b 0x11bc4ab8bdf05da 0x18244d28fc503c6)) (q (w 0x3aa456a8a311472 0x2144588d891cd2 0x6fc2938acb13e2 0x156455884a7138e) (w 0x29c52989291542 0x294c3a28e7112fe 0x11f462a40a7814e 0xc7c1b9850a9163)))) (q (q (q (w 0x21b45c08af68a17 0x15fa494c9151212 0x95a4abc1590b2a 0x1f8a12bc86d1102) (w 0xbb45d747e399da 0x1ddc2ef87be934b 0x26c02c80ca93d7 0x282a4f8c05f060e)) (q (w 0x15745504a39874e 0x2bde18f8b9694d7 0x1c7c32b86091a85 0x2cfe2068d1a963b) (w 0x104476282fd0421 0x1a747e584428423 0x19125c9c2e9077a 0x2bf437d869d1172))) (q (q (w 0xeb418c8e62972f 0x11e623c853897e3 0x4f2616c3071f35 0x33bc6ce4d438016) (w 0x1a0c5a24d898a4e 0x39d604d88589ca3 0x19ca745c3f11061 0x16047dd46738ce2)) (q (w 0x3aae04e80d09d2f 0x197c53d8c5d0699 0x245443683fd0462 0x94e02c825294f7) (w 0x1822ffc5a10bfd 0x267c22c406189f6 0x12444b8445588aa 0x267e2ea8ed689f7))))))) (q (q (q (q (q (q (w 0x26e262ec3c51d05 0x3b261f884211036 0x71a76bc1bd1371 0x37647214c05980a) (w 0xbac04982a09bb3 0x1bec34e88b903fe 0xa861ec81c683ff 0x35ea175c4c917f1)) (q (w 0x521ecc5cb0baa 0x3822264c52d1f8e 0x2a8245cc60b0ce2 0x5e46df4bf98ac6) (w 0x75e05c81d70362 0x34a704c39b051d 0x13ac6b94e438a3a 0x2f1a76ecaf10f5a))) (q (q (w 0x2a4a12bc7f504ae 0x167423c4ee19f0e 0x27b64f681c69e03 0x2fd2117c31b045d) (w 0x3cc1a2431b8796 0x6f412f814903f6 0x1adc18689491786 0x205454a86b91fce)) (q (w 0x21ac57d8357107e 0x8c4550860910d2 0x28343118a971036 0x1954341867d0b86) (w 0x1d743b08b510e1a 0x2a6455189b7023a 0x1d6c3a9896f1486 0x115420983f113de)))) (q (q (q (w 0x372c4f0837f190e 0x1fc1784357838e 0x11562378db48797 0xf2a119c2310465) (w 0x1a2414b880910e6 0x1134022801f04be 0x80c32d8adb0f3a 0xf2e11883130e66)) (q (w 0x21ce18980451031 0x7b24f7c5e513f5 0x111c209841d0d52 0x1bac27a8f1683db) (w 0x1a942cb85a90dc6 0x214c33e8db91442 0x1c9c1e5441d93c2 0x19f454c8a97088f))) (q (q (w 0x278c45544f58cee 0xd4c5518da9022a 0x8c402284f51ad2 0x283454b83130e76) (w 0x1a0c33e8a431532 0x2a4c67c8f291cd2 0x15544fdc357086e 0x1cf41194a2192de)) (q (w 0x2a6454b8a0d0246 0x1cfc7388e5113f6 0xc4c4b78aa31cd2 0x24145214afb86ae) (w 0x26da57dcafb1546 0x3cc0a485cd037a 0x14cc4a48bc317f6 0x16844f9832909e6))))) (q (q (q (q (w 0x2db440a854d132a 0xf2c432886b152e 0x2a84118872506a6 0x39a420e870b1532) (w 0x1cdc18981230eb2 0x2a544c28a0d09ea 0xd5c510896f15f6 0x6f64b789fb086e)) (q (w 0xd5e50682031fd5 0x6f44f9cf291485 0x2cac27a8a42837b 0x261450684371e52) (w 0x36a465a49fb8ec2 0x4540918a9313de 0x1146b48353136e 0x2a5c55182310e76))) (q (q (w 0x19dc33e84f51532 0x261450684370eae 0x19de1bc8a430626 0x2a124f7ccf91525) (w 0x2f0c07e854d023a 0x7840f38995136e 0x288618981b503ca 0x288454a855513dd)) (q (w 0x27ec1bc8a430cee 0x27ee0de8985141a 0x2a8a4f7c41d13dd 0x27bc27a86770db6) (w 0x10dc20e8a930e86 0x2a844c28a0d13c2 0x3faa20ec9f313f6 0x25ba27ac6991e3a)))) (q (q (q (w 0x940a4441d883a 0x20544158c3904be 0x21a443581ff107e 0x170c2068eb70a82) (w 0x26544db89491786 0x2a540f281e103ce 0x2a8430487230aaa 0x28343118a970462)) (q (w 0x1954341867d0246 0x25bc75487611486 0x2a6454d8a6f036a 0xdfc595837f0eb6) (w 0x6f60de841d038e 0x71c0de837f169d 0x1cec11941bd883a 0x17344ab42338626))) (q (q (w 0x8d460182cc883b 0xb0e20582c30d7a 0xb360f285a10c01 0x33d21b8c371038d) (w 0x1f8c19245418ba2 0x3b143a88d6106ca 0x19143e3890c864b 0x19de26f86b68c47)) (q (w 0x256a36dc7c70dd9 0xf1431146ed878a 0x15c4303475b8e42 0x32140e345718c0a) (w 0x16402b83648fc7 0x243635c8b209057 0x105c1d586af1f3d 0x105e25884111d8a)))))) (q (q (q (q (q (w 0x3c5a4abcd37038d 0x261664e8fe71f6e 0x17240e2803b113d 0x1d442648dd51e2e) (w 0x3d422249ef8a4e 0x5246448d2905c2 0x205c4208afd0dce 0x1b6c48a890b0d32)) (q (w 0x28347008bc30eaa 0x25bc38e8a9b14de 0x1d9454c872d1292 0x1a643ad44458f8e) (w 0x1ba437381c70caa 0x2a8c22283091d5a 0x13e42c0872d003a 0x45454c889f092e))) (q (q (w 0x31e40e28e190bfa 0x27bc28885cf1caa 0x1d440f58aa10992 0x26540f381b50a4e) (w 0x1d6a0e2c98503ca 0x33b40e386d7198a 0x105c79984531ba6 0xc241bb872b0962)) (q (w 0x19e412382f6882f 0xddc18484170492 0x2d0c29842498ea2 0xd5c0e38d0d1ac2) (w 0x20c448a83f10fea 0x1f1c12488ad0eaa 0x16cc2e88aa30e56 0x16745fd85fd152e)))) (q (q (q (w 0x71425884b30a2e 0x7940f3896f132a 0x27847708527130a 0x7160f58aa10e3a) (w 0xf0c322829b065d 0x2a542b0896e8493 0x3d0423542f7838a 0x387a1abc5331fda)) (q (w 0x105e2298f7f19be 0x2a92222cf871551 0x3e1c55344c99f0e 0x19ee2c3867a915b) (w 0x261652d855f12d1 0x2afa4f7c5df1e59 0x123451149f3814e 0x146430349fb8da2))) (q (q (w 0x288e1de884c9443 0x2bee1018b6d18a5 0x2cae57d8581186d 0x26520a2c145038d) (w 0x5840bf4b4f9a9a 0x2fd662781c696a3 0x300e2d28595001d 0x3d42627c7cb1db1)) (q (w 0x3bf43034c53837e 0x301c0c345718ae2 0x32262af8966990b 0xea65acf3b1525) (w 0x12343264cdf9fc2 0x41c6ce448d8d8e 0x25fa083ccdf1142 0x3baa694caa10abe))))) (q (q (q (q (w 0xacc35b45a78b4e 0xc8c08483468d6f 0xc4c10188609a6f 0x164463c8c109ac3) (w 0x337e66f8d9c9b53 0x11e60078fe108f1 0x2fc26dcc3b91cf1 0x16ac7364bf187e6)) (q (w 0x374e2758bba9b97 0xd32579cb1715e5 0xd2c0718351045e 0x38063688e34845f) (w 0x9e417189470d41 0x13ac4248bbb11d6 0x399c3d68567099e 0x24d466d8d1f1bb6))) (q (q (w 0x1d943e58257124e 0xc4c1a580e30e6e 0x3952424c7250772 0x14a45ca48eb822a) (w 0x21261fe8848972b 0x2f363918bcd1bb5 0x6c2424c77f1091 0x2f8a0d8c0b9085e)) (q (w 0x10be0d8817f0136 0x2ec268fc1231b91 0x385450e4bb1801e 0x38562ac8aa49b93) (w 0x362271ac8171359 0x3d047604eb78ba2 0x281a760cd0d0222 0xefc4cb4dc99b92)))) (q (q (q (w 0xa9c0544ed994ba 0xd1a054c0d3019a 0x1eec58187130c4a 0x28860f18a20854f) (w 0x3fba5d8c0151761 0x78464d4eeb876e 0x3c2e0798b949dfb 0x3c363e587c914bd)) (q (w 0xc6a78bc1bd14b5 0x249c5e6431b83b2 0xcc442e87f511aa 0x263a5e6c3b90e4a) (w 0x3b543c74f1b8b42 0x211a76ac7250786 0x38c6058e7910ea 0x2a5243ac3130696))) (q (q (w 0x1cfc0f74f1d8aaa 0xe040e341ef8ba2 0x336c0b783329e5b 0xefc39283131fe2) (w 0x26f42e98aa69e6f 0x167c25e8f049e73 0x21b449a8e6713e6 0xe0409181c71326)) (q (w 0x215474c8a931486 0x16cc2f7875919f2 0x25bc7288aa30d06 0x16e279dc1bd14b6) (w 0x2a4c2d0870b1a42 0x1a0c74e89950eb2 0x1f2c1dc87251dd6 0x296c1fe8381038e))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c1bd8a430706 0x135c78c43819ca2 0x27cc2cf88f50bfa 0x3a6479d85ef0702) (w 0x168470b438192de 0xff43e58fc08b73 0x24e60e489389ca3 0x3a6618983fd17d5)) (q (w 0x2882775cb45143d 0x30b40154a218b4a 0x17947c988aa9e33 0x18346a14f3b9cd2) (w 0xd2c4e68ea71b12 0x6f26c4cf3b0cfa 0x208c5074f418ab2 0x71a7a1c3791e82))) (q (q (w 0x176c6d143d787ae 0x6f42af89629e97 0x3d762e88f519422 0x3d960de8559141d) (w 0x10dc7b28b3b0eb9 0x28127b2c73f0ea6 0x33e44b18f431b12 0x71a6c4cf651eba)) (q (w 0xe6c3be4f4386fe 0x3d7601d88988737 0xdfc2cf833b1609 0x368a7b7cf511ecb) (w 0x17a42d78fe7147e 0x368a2f4c4371356 0x327c51fcc9d1fce 0x15644c48a0f03ca)))) (q (q (q (w 0x25444328b6d0a9a 0xc4c7b78a1d0bd2 0x2cec1bf8a05038e 0x6f43a9843706f2) (w 0xdfe7a88d89143e 0x283c0de855912c5 0x14c21bfc37f1046 0x327e36085e99ed2)) (q (w 0x36267348fdd145d 0x2efa104c20910c1 0x1d242f088d109f2 0x1b9c3b18bc490c3) (w 0x2de40e34bbf8f76 0x2f162f38f4896f3 0x181430385d50d81 0x368c2e586009e93))) (q (q (w 0x3f9c7a485110d82 0x3d262b189628d83 0x3d46506837f1436 0x2cc672f8b3116e1) (w 0xae069802b011d 0x3d2a5b8c10d1d79 0x273453a8d671b7a 0x3d245064e5f8e92)) (q (w 0x35d47a4ca1b1d7b 0x16045078d8d0b66 0x3a045c28d6510ee 0x71c08789891b92) (w 0x1dfc4e6811d1ca2 0x1f2c21b840d0e6e 0x6fc4b14d8d92c6 0x22ec0e34d8d9b1a))))) (q (q (q (q (w 0x39467a88a069177 0x17446774d8d9b1a 0x4445068559141e 0xd2c4e68b8d070a) (w 0x3d2e6c68f51143e 0x1d242e884091c1d 0x3f0450781c70a4e 0x286c39887d50ab6)) (q (w 0x287c08e81bf1e96 0x36347a88a0707f6 0x3b0c5084d8d92c6 0x71a6c6cd8d1d87) (w 0x37241dc8f4b821e 0x258a7a8ca070efe 0x6746a14d8d9b1a 0x8c75b81ef06b6))) (q (q (w 0x287c4ff86c1144a 0xdfc50389cd0f96 0x149c411853b123e 0x299c6378d3a8d83) (w 0x8e47f3833d02f6 0x35d42e78f691b46 0x21c4443890f11ea 0x149c3608a1d0b3e)) (q (w 0x8e673489cd1046 0x32746d185a31a09 0x258c7d08a0e8d83 0x2e2a11cc239123f) (w 0x8e47a44d058a2e 0x28443ec8e508473 0x38e43de4d438472 0x29d44554e398d9a)))) (q (q (q (w 0x1f4450f85db1cd2 0x8e4508837f140e 0x350c50d876f141e 0x1dbc5078a751b46) (w 0xdfc50387d1143e 0x8e45088d431436 0x281c3e88a1f1b7a 0x28446a18a1b06fe)) (q (w 0x1f5c50e4e518472 0x286c1bf8a071ca2 0x8e611c8a111a86 0x1fba6a1c5e51aed) (w 0x30640e347ef8e4a 0x12e42ed85769833 0x15de2f18da28973 0x3212191c323038d))) (q (q (w 0x1bf45f5410f821e 0x1c941db8be7039a 0x35de3558e20990b 0x368e0e480fd1ead) (w 0x71a1f0c3e1038d 0x83c0e3421b8436 0xd061a081c6841f 0x71a1a2c345038d)) (q (w 0x2bb40e3436d86da 0xd0e1a181c695db 0x71a1bac375038d 0xf540e343c98792) (w 0xd1e1a381c687ab 0x71a1a4c349038d 0x2bbc0e34b199632 0x44e195811295df)))))) (q (q (q (q (q (w 0x71a085c10b038d 0x4240e34105820a 0xcf619e81c68213 0x71a088c111038d) (w 0xdf40e3433f867e 0x85610a81c686fb 0x71a1b9c373038d 0xcac1f7431f863e)) (q (w 0xce619c81c687df 0x71a190c321038d 0x85c0e343cf879e 0x88611081c6842f) (w 0xe121c5c32b0715 0xcac1c343858656 0x88e1958222870f 0x71a1f1c3e3038d))) (q (q (w 0x305c0e34bfd97fa 0x2f6e5ed81c6982f 0x71a603cc07038d 0xcac0764bcf979e) (w 0x321e64381c681db 0x71a66eccdd038d 0x31240e34c139826 0xf461e881c69893)) (q (w 0x71a669ccd3038d 0x32fc0e342d585aa 0x33b61958cec997f 0x71a685cd0b038d) (w 0x24ac0e340f181e2 0x1e0e3c181c69257 0x71a6b7cd6f038d 0x34c40e34d399a72)))) (q (q (q (w 0x363e6c781c69a63 0x71a707ce0f038d 0x328c0e34d539aa6 0xaf615e81c69947) (w 0x71a0e8c1d1038d 0x30040e34d559aaa 0x2d765ae81c69803 0x71a686cd0d038d)) (q (w 0xcac6d04e239c46 0x38ee71d81c69b43 0x71a62fcc5f038d 0x38fc0e34e299c52) (w 0xf961f281c69c7f 0x71a6cccd99038d 0xa0c0e34e519d5a 0x1436195850c8507))) (q (q (w 0x71a3fec7fd038d 0x31440e34abb9576 0x23f647e81c698a3 0x71a664ccc9038d) (w 0x2c8c0e34a419482 0x3ab675f81c69647 0x89a75bcec7038d 0x2f8c0e342278656)) (q (w 0x3afe76f81c697c7 0x71a5abcb57038d 0x2d6c0e3450f8a1e 0x35b61958d6c96b7) (w 0x3c8a613c32b184d 0x22d40e34ec78656 0x2c161958b04916b 0x1ac2155c32b0555))))) (q (q (q (q (w 0x348c0e346b18656 0x33fe67f81c69a47 0x71a5f2cbe5038d 0x3aa40e349c19382) (w 0x3b2e76581c69d53 0x3b6a154c32b0551 0xcac5334edb8656 0x3b7e7f681c694cf)) (q (w 0x71a1f5c32b07d5 0x35ac0e34ba7974e 0x2d665ac81c69ad7 0x71a637c32b18dd) (w 0x8740e34ca7994e 0x1d3e3a781c6843b 0x71a01fc03f038d 0xcac4ee496d92da))) (q (q (w 0x277657081c68657 0x71a570ce1d038d 0x2bdc0e34d959b2a 0x223644681c695ef) (w 0x71a285c50b038d 0xd5c0e34d379a6e 0x105e20b81c686af 0x71a45cc8b9038d)) (q (w 0x3b040e3442f885e 0xa9e15381c69c3b 0x71a684cd09038d 0x13ac461410f821e) (w 0x3b060fe832e838f 0x3c8e09a812f114d 0x1d627a4c56312e1 0xe0c7a1867d1ada)))) (q (q (q (w 0xd4c404828c9eaf 0x3d5c5534f6f8626 0xd5418989650596 0xe0c5078f43086e) (w 0x3dce0fd83909eaf 0x3dcc7bbcd3d0379 0xb2c5538e691552 0x3d0c21b83550626)) (q (w 0x21a441f8383141e 0x11862308ab29ee7 0xe4433e8fd30445 0x11843d28e69003a) (w 0xd5418982cb154e 0xe0c5078f43086e 0x19f46618caa8723 0xebc7b98f6e9957))) (q (q (w 0x8c439d8a731556 0x11845bf8e691552 0xd5418982cb154e 0xe0c5078f43086e) (w 0x32ac55343918722 0x16b43d1869915b6 0x283c21b83551e86 0xf7c7348aa90706)) (q (w 0x32ae6d08aa696ff 0x39042d6869915b6 0x10dc1aa8f4312ca 0x39a45548383141e) (w 0x3d0c2d68da09987 0x2db47ab4da18706 0x34fc55388651b42 0xd547a183131986))))))) (q (q (q (q (q (q (w 0x11bc1c18a0f086e 0x32aa6d0ce691552 0xc4c2378cc31a7e 0x2aa41c18a0f1e86) (w 0x32ae21b83551cd2 0x3dda661c5ad1ead 0x330c720c85d107e 0xe0c507843706aa)) (q (w 0x330e6558e691552 0x35ea7b9c40515c5 0x2acc19b89eb16f6 0x32ac26c8cc31ee6) (w 0xfc44dc81190242 0x36845e88d6906a6 0x3d0c1898a731556 0x10dc1aa82310e76))) (q (q (w 0x39a45548383141e 0x35ec0138eb89957 0x3b244dc8b7b13d6 0x3d0c18989e51ad2) (w 0x10dc1aa82310e76 0x39a45548383141e 0x11825bdcab3066e 0x2dec0228aa7004e)) (q (w 0xc4c4f28ab3066e 0x283c21b83551e86 0x9e7348aa90706 0x3d5a022c3a70721) (w 0x32ac4328b6d16fe 0x2594022832e8723 0x2b8c6558b7f132e 0x4640138bd1080a)))) (q (q (q (w 0xd4c0908a731556 0x1cec7a183130722 0x2aa41c18a0f0462 0x390421b83551cd2) (w 0x101408c812115c6 0x9c1c88bd106a6 0x3d0c1898a731556 0x10dc1aa82310e76)) (q (w 0x39a45548383141e 0xe0c7208a0e804f 0x10dc1aa8e691552 0x1bac2698630808b) (w 0x98435382e10723 0x391c33080851af6 0xcdc4f581bd0cfa 0x7ec0588f731566))) (q (q (w 0x26e408c8121008a 0x2f446b4835307e2 0x215c42e8af9107e 0x3d0c1898a731556) (w 0x10dc1aa82310e76 0x39a45548383141e 0xe463538390808b 0x101419a80ff1ba1)) (q (w 0xc4c5e888091ee6 0x48408c82310e76 0xccc61587948243 0x115c34c83a708c3) (w 0x9840fd82e10c56 0x21a457e883f1a7a 0x7b43b2812110ca 0x1c24385873f066e))))) (q (q (q (q (w 0x2794555867d1ce2 0x302c392823114e6 0x2147348aa90cc2 0x7641c18a0f037a) (w 0x1142a689971a3e 0x3d0c18980271562 0x20e2090c43706aa 0x2c461f866b1c0e)) (q (w 0x302c3928231154e 0x11820ecca0f0626 0x3b5c4a541ed8e4a 0x115c2d08e5b0826) (w 0x5242af81b5154a 0x1aa40f683a7065a 0xcdc31587650d32 0x265c4f287090e16))) (q (q (w 0x219457e867d0a9a 0x9841708d3d03f6 0x19840428869107e 0xc4c1a9886b102a) (w 0x76409082310e76 0xd540138ab1008a 0x3d0c7348aa9086e 0x39c41c18a0f037a)) (q (w 0x39a455481bd03b2 0x2ac421b8355008a 0x9e7a18383004e 0x3dba022c0ff1e5d) (w 0x8040fe8bd1080a 0x9c70180b08243 0x35b463440b184aa 0x15341658ab1154e)))) (q (q (q (w 0x26e418d899712ca 0x34f441c8af91ad2 0x1cec01389e5037a 0x2aa411882550626) (w 0x34f2058c0b11cd2 0x217457c883f0242 0x8c4058812190ae 0x2aa439d8a731556)) (q (w 0x9c3b041d99cd2 0xcdc0ec8a0f0d06 0x3c143ac41d9837a 0x8063908a1683db) (w 0xb2e00a800f1e69 0xc6e3bc83210e35 0xcb66038c7517c5 0x17a219bcb5b1169))) (q (q (w 0x1bcc47c43538a4e 0x10161d68a2286ab 0x104e21781b1180d 0x2c42217caf91035) (w 0x8c45da44578b9e 0x25f43e58c5288c3 0x134e5738ae5138a 0x21422f4c03b1db5)) (q (w 0x159c46148518eca 0xbb445948b58b1a 0x283e2c28cce91f3 0x285e51b8b211062) (w 0xefc50b858d146d 0xe8e0ed83a2942f 0x2e041a787010381 0xd3e48a890910da)))))) (q (q (q (q (q (w 0x1d243bb85db0f75 0x97414b86449447 0x131a571c1fd0786 0x39dc43844c78462) (w 0x294a5bdce21110e 0x2afc4e38ab1094e 0x31d62ab81c496ff 0x21c472a83e91ed1)) (q (w 0x158c52d4cab8a4e 0x36ca661ce6914d2 0xd1231bc4810c6e 0x1cec1a74ccf8e1a) (w 0x38b431f434f8462 0x24241a78b8107e2 0x2d465a881869ad3 0x2b7a015c51d0055))) (q (q (w 0x1ecc3034adf83fa 0x17143a04d6d993a 0xc4c1db8e629b43 0x9e01389709b67) (w 0x1e446ed84cf0d41 0x2e8a350c3b90e4a 0xff44e54ba38462 0x14ac6ce4dd18462)) (q (w 0x38b6013875c9c0f 0x2e62720caaf0e7e 0x13ec7204b998772 0x38b45574e4194ba) (w 0x7844e04e2d8922 0xf142c587ee9383 0x32163eb8c848fdf 0x25c273bc5611511)))) (q (q (q (w 0x347c5224ec99eaa 0x14a45d84c25984a 0x194033452b8a56 0x2ec63848d8080cf) (w 0x5223decb730f79 0x347e09182311ac6 0x358e2df85c509d9 0xf846c0c21b068d)) (q (w 0x317c04b8d709daf 0x15de2ee85769e0b 0x3cfa6ddc5ab1b75 0x397e50f8e5f14ea) (w 0x3d7273dc7211cf5 0x178c09b81311e7e 0x1d0c2938a2f0a96 0x23a22a5cebd1436))) (q (q (w 0x2a7424d8617062e 0x1c9c42b88cf0666 0x28141f880668937 0x126c58b8b410f5e) (w 0x1e6c1d3833d0ec6 0x182441184c50f46 0x3da426d8a130cb2 0x14c402080f308de)) (q (w 0x125426183990e66 0x178c2bb8a1f1e7e 0x8e42d985e50bba 0xdfc5038a151412) (w 0x28343bf87430a4e 0x3af450d8e690a96 0x258c2cf8ec28083 0x286c4e680411aea))))) (q (q (q (q (w 0xdd409e40419d7a 0x262472a800b1a9a 0x281c7308c111b3a 0x26ac3a1852706fe) (w 0x33e433e88230082 0x126e75e8a1b19ce 0x2dc47078d4d1311 0x3af450d837f140e)) (q (w 0x10602089ab0936 0x383c44c8edb1a75 0x39a4487888716e2 0x126e75e8a1b0a4e) (w 0x126c50880411cbd 0xcf40bd8a668083 0x3645088b7b0d82 0x208c33e8ce71b3a))) (q (q (w 0x3af450d852719f2 0x10602080090022 0xe141f68d8d054d 0xe7c50289ab0862) (w 0x37d41ad85a1033a 0x7bc6ba8d891bbe 0x17447e18b8d144a 0x273450f8eeb0046)) (q (w 0x28743a1852706fe 0x286c02080d91422 0x1c8c6f3439f9d7a 0x129c4d584031756) (w 0x281c0e48b85140a 0x152408a839f143a 0x26242c087430a4e 0x27346ba85a11b92)))) (q (q (q (w 0x286c1bf80d91422 0xfb64b180411d7a 0x24d44408c5b147d 0x327c6088af11ea2) (w 0x173c4d584030b92 0x8e41f685b30ba6 0x2874293837f140e 0x1ccc02080d91422)) (q (w 0x286c7348a15073e 0x3af450d8cf91d7a 0x100c0254041923e 0x1cfc6b3404b91de) (w 0x8e63a28bf481b3 0x3d4a028c051010d 0x42c0c340878752 0xa4c5e3437f812e))) (q (q (w 0x19bc2758692873f 0x171425743ed9ae6 0xae41aa44318b7e 0x28c215cc7331a5e) (w 0x134587449b9cd2 0xa7414c404d97a2 0x2e005883c8533 0x152e2278f250925)) (q (w 0x167c27985cf169a 0x1a4e76d85468aef 0x15de2cf857714f1 0x1c44293854b0f3d) (w 0x13cc25885771e2a 0x113c310454b8b3e 0x167c7928b0509e6 0x14cc278869289e7)))))))) (q (q (q (q (q (q (q (w 0x221c29382cd0bfa 0x25f47c389710b9e 0x13ce2cf854b09e6 0x152e5c480ed08d1) (w 0x15de49e8e691b15 0x1c443b98f690555 0x1a945a68df30e1e 0x38b2155c59f10a6)) (q (w 0xaac557897103b2 0x76454142ab89e6 0xaac557802712e2 0x124c2ac838083b3) (w 0x3c920ecc1d90556 0x10dc0ec897d1676 0x24f20ecc2ab04aa 0x377c32042ab8b92))) (q (q (w 0x135c355895f0dce 0xbe449e832b1db6 0x3bfc47a890f07be 0x1ecc443852716f6) (w 0x135e0ec84f313f2 0x135c4118e9d1ec9 0x4c09e41d983b2 0x1b243208ceb002e)) (q (w 0x257c37386850c86 0x145c77e860708a2 0x135e2d186ab0f46 0x3f9c1ef80190225) (w 0x149c5bd8fb7121e 0xb641134621910e 0x3734147808d0dce 0xaa478a84d716ca)))) (q (q (q (w 0xf7c22784510656 0x23d43588329079a 0x149c5bd8621121e 0x293427d8871110e) (w 0x7643a9859f1f0e 0x3c520ecc4f30696 0xa8471086ab169a 0x7642cf8b5d0e22)) (q (w 0x240058a00844f 0xaa62cf8d5a8543 0x3d242cf88cd155d 0x1564750897c879b) (w 0x23fa1e6c3cd0aae 0xc430385fd1bde 0x373436f86dd1af6 0x37c45868d0309b6))) (q (q (w 0xf941f1833d19ce 0x3c940f682a9070a 0xd2c2cf8853155e 0x25c21efc3cd044e) (w 0x3d241ef44d78926 0x2f42279c3df0aae 0x1cdc57c8b171dea 0x2de4544440b8816)) (q (w 0x27e47698c0716ae 0x18861b98d7f063e 0x18846d8810b0a15 0x22f455d8c588c43) (w 0x2ff45bc8daf041e 0x16d44b083d10a1e 0x1d4416a831f16a6 0x2d4c09988bc8b6b))))) (q (q (q (q (w 0x1d2c5ad83668c83 0x198c4b74643863e 0x3adc72886408d0b 0x8746d2864186e6) (w 0x1902349c31f1f5a 0x262c4b64641863e 0x1ac610e85271b3a 0x25bc360c55d12e5)) (q (w 0x1ac635888870dbb 0x3e1c4b88b7b0db9 0x36bc23e8b428ee7 0x1e64736871b1caa) (w 0x315429983990b2e 0x1dcc293875112c2 0x25c4358831f12da 0x10a44ed46b19f0e))) (q (q (w 0x3e123b9c13b0496 0x1d4429983991caa 0x25c4358813b0a4e 0x2dec36047999f0e) (w 0x2cf477c896f067a 0x443a8831f12c2 0x25c435887990012 0xb462a46b19f0e)) (q (w 0x25f42ae82f68d83 0xbde0f589731e52 0x16cc2e18c4512e1 0xd744be8da51062) (w 0xfc41bc837706b6 0x10644ae841b1302 0x31121aec2f712fe 0x26021bcc7511962)))) (q (q (q (w 0xbdc4bf841b1d16 0x31b418a83948f33 0x182435e84711016 0x2c5c46989770f5a) (w 0x249c48d892118f2 0x16042c887911cda 0xc41e28f010a72 0xbf41088e511d46)) (q (w 0x10441f8897912d6 0x3b14148841912ba 0xd74391876512c2 0x106c4c087c70e56) (w 0x198c29382f712fe 0x1b9a108c97512de 0x14c217ec5fd1d2e 0x12a4736846f0b22))) (q (q (w 0xbf428185170a22 0x225c1d5814d1786 0x242c48986b915fa 0x84402087551642) (w 0x3864166848112b6 0x1e642d985c50b7e 0x4cc09d8363117a 0x149c4b7866306f2)) (q (w 0x10441f889610ea2 0x25d4391841912ba 0x106c4c087c70e56 0x25c20a6c2f712fe) (w 0x25d20a6c14d18ea 0x53436e42118d0a 0x3b3a0a6cf2912fa 0x19a448642fd9cd2)))))) (q (q (q (q (q (w 0x19c40e280410dc6 0x25cc1d586a91b22 0x39a4305897d05fa 0x277a17ec98112c2) (w 0x25c428887510a4e 0x1ae42d985c30dce 0x71432e8b211062 0x26044b083ab0d52)) (q (w 0xbf4794897d12ee 0x257417b897f029a 0x10444b08ec50832 0x3b3a17bc41b07e2) (w 0x53417b89731fae 0x149c2d98ff4829b 0x25c441883430ea2 0xc7c7c38fad1e96))) (q (q (w 0xe9c1df83b912b6 0x1f5438e83f10f22 0xbde3b2814d12d2 0x19ec4b888bb12e5) (w 0xee41d6895b1f0e 0xbf64b4896b077e 0x13b40dd8f87142d 0x282c31184cf0be2)) (q (w 0x1aec17b856705fa 0x220457e8b21158e 0x20c43aa89151216 0x25e44b586331f56) (w 0x25a43ea871d07e2 0xbde3958765029a 0x19046988bbd0081 0x25c47a58d2f058a)))) (q (q (q (w 0x2c5c7c3895b0e82 0xefc1d683bd1082 0x24544848465074e 0x2c843aa854309d6) (w 0x1d4c4bc896b1062 0x1d944b487d50e3a 0x25c217ec9770e56 0x35ca1aecf870d26)) (q (w 0x336c6a284cf0d0a 0x2c5c57e8b2f1bb6 0x1afc21d887710f2 0x25e44b58279057e) (w 0xee43b287d50e3a 0x184c6f5897486f3 0xe52208c1fb0d32 0x376c594892702ca))) (q (q (w 0xc543358e7b0822 0x5961dc87d50e3a 0x336c350861302e1 0x220457e843d1bb6) (w 0x23b45978935125a 0x5943a0884d09d6 0x1d943ea871d12f2 0x59623183b912ee)) (q (w 0x96c02080470421 0x376c49388810876 0xee43b287d50822 0x10f42f9858e84b7) (w 0x24d4496888119b2 0x12b427588c1165e 0x19ac3a0884d0956 0x1c744bc816504b6))))) (q (q (q (q (w 0x1ae41dc89770eca 0x5963ea846306f2 0x10446980470c39 0x2b1c17482971242) (w 0x13ac27640478876 0x2cbc6ed8d45099e 0x21e458b8afd19b2 0x14e4237804710ee)) (q (w 0x25e44b5895b0b42 0xee43b287d50e3a 0x2cba023c9730d72 0x2c5c2c2858d1ba6) (w 0x3ad40dd88771ffa 0xee43b287d50e3a 0x1c040798046872b 0xe5412d8331065e))) (q (q (w 0xa44747895d1aba 0x258435c837902ca 0xee44bb871d12f2 0x25a417e835d08c6) (w 0xbdc1f8896b029a 0x15e41cb8182808f 0x13f416d8e6d0866 0x147404e85ff0dca)) (q (w 0x70c638893707d6 0x5960da89690312 0x129c12dcf8712e1 0x256c0b2895d05b7) (w 0xcbc0b8897301e6 0x1a6420885810be6 0x10f46ed8cdb05c2 0x24b44408afd0876)))) (q (q (q (w 0x118c02387ad126a 0xbf432a835d0772 0x1dfc1f882f712ee 0x5344b487d50e3a) (w 0x11e39587650f4a 0x1020b2cc2b0f21 0x19a402041718a1e 0x3eb41088a8d12de)) (q (w 0x3ac217bc0471302 0x2efa17ec7d50e3a 0x267c1aec5d50b02 0x35402a80bf0a02) (w 0x24dc28e809b186a 0x2edc0e182e112e6 0x2204505843b036a 0x1d544858afd122a))) (q (q (w 0xbf44ad87d50e3a 0xd740c3437992ba 0x15475680bf0a02 0x14740f18c3501aa) (w 0x2fe36e895b0136 0x1d544858afd126e 0x257417e87d50e3a 0x1cb41bc83b9074e)) (q (w 0x25845b982f712ee 0x26043a5842d0856 0x5344b483f1008e 0x25841b98d5286bb) (w 0xe5618f895b0856 0x399449b8c2d06b9 0xde41dc83950082 0x1d5448a888105fa))))))) (q (q (q (q (q (w 0x1c741f889770e5a 0x1d2c0a689690faa 0x25845b984250856 0x11c4c0842d12ba) (w 0x30b405f435d85ee 0x2bf40208e65126e 0x242c1ca83a71102 0x1d5417e8379122a)) (q (w 0x25a43ea871d07e2 0x1094215874b029a 0x25845b9842d12ba 0x2fe023898105ee) (w 0x1041cac0831349 0x30421cbc229048e 0x389c4c585451b32 0x25cc65985d11606))) (q (q (w 0x1b143a589610aba 0x1cbc4b8896f043a 0xd740238981017e 0x251c38a8974817f) (w 0xe5e0e182ed072e 0x1a644ba82031799 0x14746a486e70ce2 0x1041cb8937185a)) (q (w 0x15744b985d109ca 0x1bdc397897112de 0x1b1405f83b906f2 0x2dcc4ae82f706ba) (w 0x1d2c216842b084a 0x25843ea80471302 0x11e0a6896907e2 0x39ea05fc3fd08c9)))) (q (q (q (w 0x2caa17bc31301fa 0xf7c549435d8cce 0x167c19d43798ea6 0xf3219dc25506f2) (w 0xcec0208381097a 0xcec4718a448677 0x45465d8c2686f3 0x25940da81df0292)) (q (w 0x14742d38e5b0a1a 0x1ca411482ed1296 0x2bec407883b1866 0x1b641ba82a9074e) (w 0x2a4c0428f250b3e 0xde432a867d154e 0x1d140f5804114ba 0x279419d8a4510aa))) (q (q (w 0x37044b8433b92e2 0xcee19d8aa506f3 0x135a1cbc55f0379 0x390455943cd8676) (w 0x9de13b804087d7 0x102184c3090081 0xbe422d4217842e 0x104661d81c085f3)) (q (w 0x2f2a1d2c3210749 0x398c43c86f10dfa 0x1c4c1a14463887a 0x12b634180408957) (w 0x2db457e81651cf1 0x2e6c2bb41658e4a 0x80c5d68728897b 0x13963818cd689af))))) (q (w 0x102276c6a90dcd 0x36641a3427384e6 0x178c2ee814289fb 0x6bc0598ef28a07) (w 0x13ac3a0450f8366 0x1bf460f8a2d0aef 0xaf3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,402911604467305548626650698080924291088388),(5,100066162565253),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314223014629288371585052),(15,2576153253188748146221171624812585),(17,1148541614467727495),(19,1121513967912951894),(20,128450877253388956818538501),(21,68008571363929544899805318),(25,544755279439118145865691381904),(26,125355601207437),(28,14429757573),(29,14765670533),(31,59243416400315122732539956),(32,1376296),(33,4685909879624235917343),(34,93091567993669817861349381),(35,860288142531305496),(36,16643981409),(37,316951038063907982183596556319),(38,11437512784544503603207),(39,108203214755541699262603271),(40,262464748901864310168371920935),(41,130868802688602808906743815),(48,15436669071),(51,9076694405056833142919),(55,89464348038143194538647559),(59,126034243265919892595023877),(64,1116971880478351369),(67,11363716802699946532884),(80,56825896815999337094086789),(81,68009641239055924328562821),(82,68009641365164960433545370),(83,138555177050236),(84,515044717463179285298995593348),(88,6247598716748930789887573974392857),(95,7646782895130054670844387771473973),(107,1033125767164584837124),(108,9408979025201693687970),(111,130869245478019521155612691),(113,1491011),(114,8523427206779433664659),(116,127008962699471),(118,100067571884085),(119,999917328669073543),(120,968361341596360756),(129,20771337599837721755763337266649415684),(130,86321663205428),(131,68916520278391907861708864),(132,10000425012),(133,86321663090740),(135,66497340275413366634283060),(136,10000310324),(137,702643465285042229),(143,711616574712389655),(144,3445638016223640240389917494035088199330873369),(148,1148557009912447198),(161,1008926177124515936),(162,8412152194057900466201),(165,13134550210372281212969),(166,106115691372568),(169,1139532215585316888),(171,67102393593621030745907342),(176,995397782834733202),(178,1032505466092466417194844479541),(179,62871189992352237745176712),(180,68009198625294443101831325),(184,1031427681042202664),(187,419247152002633912475140212974032112369668),(203,8377402724799867251619418779992086),(204,1148541615004549144),(207,67405731727066671241920652),(210,34714232180086052610982115290339210779670706880544),(212,15532302638996890222600),(216,77077212143019243320066193),(220,386578382959305066761281567924922548912145),(222,16711688264),(224,108202698242201285109932073),(226,1013416031312355400),(227,2251609938311388875172779078991902),(232,4624854908890749959165362425724980),(235,549708248595942827329437540497),(236,1139534413735321653),(238,8301823051074750234764),(245,139103321989303),(246,1139547610493518044),(247,9408961002007292469438),(248,8302034746648737341625),(252,139103590449315),(255,69288544868722721246115820953237954577),(256,314473343821745462803484106781),(260,257522057164172478927826223109),(261,10773348923201055662084),(262,6004316231099598000573751083728900),(263,95119098552372),(264,125352446599192),(266,92919806599220),(267,125905154768936),(269,95118829854772),(270,127008962437172),(272,125905155432500),(273,774711505958502453),(274,1026915284316102788),(275,139103321989175),(279,6287839163020111044943508718927876),(281,31133566345106709893292054),(284,136904768413748),(285,262474118076930293647676858374),(286,10847144912193109417990),(292,940927521831035346569444827156),(296,1035923583082487942),(297,1035927981531652233),(299,71947061712476749553207377256276992041),(301,14362288152),(307,17114800357),(313,8560118003803140194344),(315,8560118009300698333224),(317,1806001728584532012),(321,1112492474402897972),(324,1108003719927357575),(326,2150098843603716468584700197396484),(327,102266259734690),(330,1387137825576951828),(332,107598678058756988312461357),(336,609136020496080757306682491013),(339,631423777755149879750130040884),(340,139103523578044),(341,74961702855361106359713912),(342,62870636653088118829883534),(348,7748766872353378630340674108923951),(349,1013428127551463569),(350,5152348602382944499068770406547508),(352,108203214755541699262930991),(353,70622499146272975151635090492348579887),(355,15237542063728671211558),(357,981897982155931678),(358,123709957873821),(360,105016045478050),(362,9076626847213594787892),(365,1013410532143603736),(367,71937838568131166416920721),(370,14610298719827592028177),(371,2596462899286320620911296036208657),(373,114852675792889672658165829),(375,32038674262801896899411984),(376,32038895664264827462058000),(377,1044949475578585250),(379,93091752515156500069720089),(380,869298094524981408),(382,309521584181288422752305537053),(385,58337607600940520094040209),(388,12953460776),(390,1071986468787331217),(397,9408947487359112798260),(398,14646976032994075500562),(399,12282388532),(400,12550823988),(401,12013690932),(402,5111699592674573682831197423763606),(404,123709823656081),(405,85771907293237),(406,42373604926609097886983108837594243124),(407,1387141674136010772),(411,631419242253896213419093295156),(412,101716839276596),(413,139104932773974),(414,103916265185332),(415,101715899752500),(416,846777896962129972),(417,846777896961998900),(418,828760198978109492),(419,846774597487591476),(420,846777896022474804),(422,1396149973036613654),(423,113945095885355379990126633),(425,1031445275578392782),(426,13208422760010325221414),(427,8117310575441093902388),(428,316951037510577737357691641897),(430,1032480683002375739525413904425),(434,855785096552431766),(438,828757449729155124),(440,106115288719412),(441,101717107875892),(442,136901614297140),(444,14362091606),(446,106115288604724),(447,66497856775238581174181940),(448,136904298537032),(450,864792845495894069),(451,1116998273120780341),(453,1116998273120665653),(455,11437512783995016241174),(456,1044961021390094500),(457,1022574140041488761575365337126),(458,2596405942860879737304711298285585),(459,136902150463513),(460,14094540948),(461,1144052860663316669),(462,981889732597473426),(463,93091568025197764837515309),(464,8560329705974398378119),(465,1013431975707664541),(466,9224227824150619832372),(469,106115355779234),(477,96718788228411921164140573),(484,106115557187636),(485,2576153252886442737705284366835737),(486,16980295766),(487,103916399468596),(488,1139514621251829812),(489,1139537164662710374),(490,106115557072948),(491,106115556941876),(492,9408852910117939150934),(493,1148555359033942175),(494,1062963875161890992),(495,76472970819350478811897911),(496,103915459944500),(497,139100905906228),(498,16979828788),(499,9408978992213727133853),(500,1108009218089869462),(501,117656200593472),(502,285858029665083915074058001847105062935877063497072684),(503,9298010295745312423989),(506,14352044306644888551455),(514,15089999660526313381934),(516,1108007568553951367),(517,124826313813717558510395439),(520,93997819861729392307134505),(521,42373645461717139747662525823989194804),(522,1148524020670759033),(523,5172492351217253351113412259659828),(526,9224385467181551575197),(527,1148541613930717359),(531,1148522919883980959),(535,124825391183743062674497561),(536,123315119551120690450546719),(543,2576175540340363448195508410384416),(546,126458199482470),(547,314467903544872230031234244633),(550,89767428043307229095829545),(554,13134969046239419998249),(555,9150598493086475280504),(558,1148541613997547665),(559,1108007568822427783),(560,2576175535806817837663254319800352),(561,21270183525945603092099231982985412630),(562,7646782895130054670844387771531317),(563,887298196832829572),(564,9335160511064878801074),(565,950348591616016516),(566,124809201172684),(568,107599010100150317097787465),(570,1459208065542299652),(572,981897979001733253),(575,125358017388676),(581,12027664488512367419398),(582,1044962121573064870),(584,14362288153),(585,16644751385),(586,126457663250566),(587,631418941572152479881505161350),(589,136904298946775),(592,762626981446624902377776545812),(594,1022576255735541137062188507191),(595,123709488029855),(597,1130506872912248884),(598,16712015912),(599,15053020595190753755202),(602,38085258972469627871150124),(603,932334193106534532),(604,1148553160346525911),(605,13872528070710259417189),(606,69219305189670870863249510),(607,103669226418631032005124134),(608,1139548160517578940),(610,139104060407987),(611,2576175541247426918920890756620310),(612,123159664599136),(613,7932955736241568268423),(614,703177750449056501326776868884),(616,126035128835749417312296977),(617,345768760503969510758868172816940760735764),(619,250085953045702788528489005064),(625,108203214755541699263078479),(626,2576121065840441939717401652543519),(628,13208332683068297371689),(630,1071982619355644077),(631,130568047225458517709733902),(633,9335079445721493610551),(634,39380914963561811874122594257046052889),(637,14362288214),(638,60150996303330420731199540),(640,131402243891334),(641,8265145765949974241376),(644,67103316016394208050987140),(645,824251650474549300),(646,864795044049289269),(647,41210571034729980558852987841370161272),(658,1801492083522560018),(661,14161658060),(662,1108009218089869447),(672,9408852905717812002978),(673,21104030033899525819814915468903825468),(675,122060220711062),(677,626472017155250470437030117429),(678,11363757328498918924313),(690,77078245444448234050519202),(693,1022574140041488767624826994738),(694,126457663250599),(695,126035128804232467466305562),(696,8301971695152227655704),(697,1040457422635385037),(698,292184982837694851586086641686),(699,4095636603756207259692),(700,519972726879245109905111448727969100841004),(701,1117020816129425449),(708,93998705134287252797775901),(727,123709756276895),(728,1135030266232430748),(730,626462646430432776192820412440),(731,115457138711704185628008527),(732,15100780691),(733,21103644603738430964414112925221240876),(736,1013429776952729733),(756,8117513234125992140853),(758,1148545462288638128),(774,136904097587335),(776,8376944686985294753913264056713253),(781,107598678045244540498288645),(783,1126021967331451037),(784,614075690214249837972197146676),(785,314474553374993101358751350844),(786,128107198849172),(787,9408852908468738433169),(795,767589927672524290240012599351),(798,9298203973621449850991),(799,108202919607636518030991401),(801,5172470066180224972600519649558580),(802,14020097521899533074492),(803,8523251546600273862791),(804,5829873724570430832665),(805,631425288912419899384035377314),(806,1071984270166769830),(807,8523364137141049639047),(808,13208364209366676987945),(821,11363757363134139375652),(822,1013428127618293917),(823,32947139744644019507281964),(825,9408879935012828799138),(826,89464348029149190027550728),(827,1135037413527888044),(835,609136019573626447386241253544),(838,7181353014),(840,100615985537171),(842,314473344264642967556124303385),(843,14020102025498287628341),(849,1639378441399271468),(854,1139541561568633005),(856,1139511319159275544),(857,9335097462319832858797),(859,1135037413527748797),(864,118210654445701),(865,1648386740299874350),(875,1144045712428351662),(876,9408979016405801689250),(877,314474553374993101358751350876),(878,15033376792),(886,702630265440608280),(890,96718751587136349269319728),(893,3416421),(895,103367511454560235886788630),(898,2393557084698662332589892580884502),(908,13758783636),(916,89464237222577361335427080),(928,4095636594410358423596),(935,74356022284786945529905204),(941,314474553374993096960435986461),(948,869283245211238424),(950,115457138711701986000461855),(951,16979599447),(953,7932924208295196221575),(958,1144052860663316666),(961,9076667383459068690484),(965,623989487800123290906336002184),(966,74357424376962979915284614),(969,14020102025498287898684),(971,792320313167227029815195525141),(974,38387195256937462955900969),(976,126038670732235151053324348),(981,519972726879294638992658886025393591558188),(984,14093889002892771967038),(990,77078245480485827162505378),(992,140203706269886),(993,115457138711705833821421599),(1005,1751936540138848260),(1006,11437553313091718209561),(1007,2596462903820825655790716823265305),(1008,1787965337157812228),(1009,869295344269393972),(1010,1823994134176776196),(1011,3318039),(1012,1842008532686258180),(1013,8707908163813708087502),(1014,129659876868988179732037639),(1015,126035239624311244400599060),(1016,1751958533056086060),(1017,3514653),(1018,3547445),(1019,9298230997419579277484),(1020,1769972931565568044),(1021,124826092160020613624643610),(1022,9076653868810956357684),(1023,74357461301979076927676551),(1024,74357129229057802106028178),(1025,3481873),(1026,3547409),(1027,126941712344346214680379418),(1028,93696437024583479422476329),(1029,262470492037476332793191841836),(1032,3449113),(1034,3514649),(1035,3547417),(1036,11437445230550093045801),(1037,93695551328666361425813529),(1038,262463237744553761983627837444),(1039,3416349),(1040,38365811920806453636391324482660539411576364630033),(1041,16711868600),(1042,3547421),(1043,3383583),(1044,711638564475494424),(1045,855785096552194183),(1046,3547423),(1048,4686036011203080994878),(1050,1013431975908999325),(1055,3481897),(1056,3547433),(1057,2150190453584401461496005454520324),(1058,14499618272979467206722),(1059,1783483730447679532),(1060,38388006918185803495940137),(1061,1819512527466643500),(1062,1842030525603495980),(1063,1787978535861379090),(1064,4259616578595242566997593294432965046781181983),(1065,139103523110999),(1066,16711606441),(1068,7674624745369370738828),(1069,93394242494730004807254076),(1072,1148557007630516431),(1073,11363649245956354228265),(1075,14130777965446639697951),(1078,3547447),(1079,74357424408490929508958342),(1080,139103322169540),(1081,31133566376633007601950745),(1082,3457034754419874204058988976873740450589384729),(1087,14905541226988472623148),(1088,3547457),(1089,3252551),(1091,139103322169477),(1092,3318085),(1093,7261870196599025378302320429162534),(1094,1130504672546816052),(1095,74357424422003927749869702),(1096,3318087),(1097,77078097816453000413569202),(1098,3481929),(1101,1026900988382969956),(1102,14610298737421724516418),(1103,80273342496840),(1104,864771401797632064),(1105,1134987379439861884),(1106,1143994578694602878),(1107,963850593599782998),(1108,819735405523927094),(1109,1121522765952377038),(1110,125358687854692),(1111,123709487816852),(1112,125908510998661),(1113,21270224056100978138143382098443239432),(1114,20771337607270500553677534112361201693),(1115,1035908187637710950),(1116,127008962355252),(1117,123709487816756),(1118,80273342496792),(1119,16980566236),(1121,2150173131189928875084353894891550),(1123,1008886589873487968),(1125,3514721),(1128,1148536116574019782),(1129,3449189),(1130,3481957),(1132,31133566412661804285370376),(1134,3449191),(1135,3481959),(1138,657604719426961424),(1139,127008492937366),(1141,1108003719927685143),(1143,14093884498192089227295),(1145,38388007003775639509983263),(1146,16980386011),(1148,21270224056100978138143378249548439560),(1149,1032518465439133596883513319444),(1150,869296436532379672),(1152,314473344264642967556124311583),(1153,2596448046424069770453782051946525),(1154,140204444229815),(1155,126034354072493372836585513),(1159,139103322128532),(1163,1134992872366907445),(1164,125352446599209),(1166,13872528070710125199415),(1169,2596462902913688551228471345864751),(1170,129359785628248726321930260),(1172,933442456770242035414397665302),(1173,68915560921586090655162420),(1177,569519520464782982939780833430),(1180,702640711069343769),(1181,711647910324084761),(1182,1117012568181407864),(1183,76775497453693314849685697),(1185,864777999537676313),(1186,9113547359708362563741),(1192,11437553313092724842521),(1193,5172583969358076896419974768468118),(1195,9408839382824301903924),(1199,1139538264174731440),(1202,963856087936049173),(1206,81922609283096),(1213,440756830163169145189180882972),(1218,12885696576),(1221,127008022913159),(1224,9076622340864584368191),(1225,11437553318590417379350),(1230,9298194926832661831741),(1232,1148541614802854033),(1238,10330847735215691055112),(1241,8449613206687204286623),(1242,711649014467035166),(1248,8301904129063323426868),(1249,1148544913673478303),(1253,2596462902913688551228468728619046),(1255,139103322169492),(1256,8523395679379462021252),(1257,71939646596776409890603142),(1258,1148541615004549255),(1259,14093426709),(1261,7932955736241568268438),(1262,1031425481684066356),(1265,1148554808607236246),(1267,93998705413544518783713342),(1269,1148553159608090783),(1270,77078282130749906077515828),(1271,77077101530108795473338518),(1272,6383325638612743233671),(1273,138555176222816),(1274,38690090808141321588875284),(1275,96718788498638893922623505),(1277,140203236450511),(1279,16711983319),(1281,76776087812551869449257115),(1285,2596448046424512667958534558154784),(1287,11602063193991935350354824634216382410221104119837),(1291,11602063207603230047492104238926142863872901759005),(1292,940873120095352198417305051181),(1296,123708816728209),(1297,140203706245335),(1298,140202833797270),(1299,314473344264642967556929617951),(1300,1459208065542299657),(1301,140202162659535),(1302,115457138711704186097508407),(1303,136904097587398),(1305,76776087826064868361560227),(1306,14093884498194371297374),(1307,38388007003775639375847484),(1308,3833692364314582764895068400107552),(1309,1144037465621373086),(1312,77078356052838589326934068),(1318,139102986444973),(1319,9408979001009820156061),(1323,140204713017569),(1324,1026907584580100126),(1330,1148541614736023735),(1331,9335065929421161644085),(1333,138546787590241),(1336,1026920778719633462),(1338,140204712845519),(1340,123709958095055),(1341,7647018130938571280943393435738153),(1342,140202833838287),(1343,549710363957796167558068674705),(1344,819741998432395327),(1346,11400231966485950660616),(1348,1116972980930379896),(1349,93091014645392451370721300),(1351,1148557009711014095),(1352,140202430685341),(1358,11363649248705133256724),(1366,4649138005708648972312),(1379,7708107969703015867665382482886701),(1383,9408884439714182652111),(1384,74356059178275094828253334),(1389,3984960646211910934569),(1390,14362632313),(1391,89464532510094128935411720),(1392,9187347847899782553652),(1393,63144333707500738232306340074820542502),(1397,9408695262138332397718),(1398,9076653869361651695668),(1399,6936804526965497307188),(1401,124826313813719210395099167),(1402,6383316631413488566420),(1403,7932928714642998607924),(1404,3383607),(1405,126038633730647414276530217),(1406,3416445),(1407,2150098845719631791801134525636612),(1408,1071984270166614182),(1409,140203706269907),(1411,544759509646406076895413289100),(1412,7748648030109607269857580032450585),(1413,16846127252),(1414,139104060407956),(1415,11437512784544503603222),(1416,1117016417478754424),(1417,140204713017564),(1418,302206466937805720125092042900195741319176),(1419,3383679),(1420,56825417196149820548546612),(1421,139104798736604),(1422,38690090871218107872747588),(1423,108203214782563847118823494),(1424,4686036011203483729982),(1425,77078356052853981348880436),(1426,9150310206077084893214),(1427,9298167939327006572692),(1428,2596457951153752788629761435336736),(1429,1032480683002389265717458804777),(1430,96718788228420167501291537),(1432,2535600817611565187643751281172505),(1433,9408668240540568117398),(1434,833201119059836952),(1435,1035923583082487951),(1436,7932969247590541836447),(1438,118210789040263),(1439,93696437024583479221018649),(1440,115457138711704185023766583),(1441,7932987261437885997188),(1442,17114800360),(1443,2629943),(1444,11363739315200122454036),(1445,106393699950458326626205728),(1447,47152792874854010675699743),(1448,465521675725584822268471689356),(1450,16711614647),(1451,846777895552704564),(1452,103366442246196),(1453,631407152995700067127346233396),(1455,40877493286893093070546677368456577159),(1456,14765711508),(1457,4361173682034490242070852326752391),(1458,125358352932996),(1459,2150190453584585897409895756611588),(1460,16979828883),(1461,105015844151461),(1462,3416373),(1463,139101979771037),(1465,1148522920622260386),(1466,139102985756733),(1467,3449209),(1468,846777896961876020),(1469,139103322169532),(1470,1107989974287311011),(1471,9297717512285737893918),(1472,3383655),(1473,9408663734191356371094),(1474,314474552304843223513463783446),(1475,31133566412668951580811305),(1477,1139534415682732237),(1478,17114800312),(1479,140204712927420),(1480,123709756276891),(1481,316950432715576977328081018912),(1482,14698127508),(1483,8458079279276121550873565743300653),(1484,2596457949942945193948532865024032),(1486,2596457951153752716569418014162964),(1487,139103053660256),(1488,2576175539735826751410799137669158),(1489,314474552710815711071929016361),(1490,1121498015665127448),(1491,136903627644980),(1492,316951035850177090650282180640),(1493,314474553190408538990710325280),(1495,2596405940442917354560615908376584),(1496,1148548762098712766),(1497,9076816018191838306482),(1498,314474552304843223513463832608),(1499,86867928686625),(1500,8301967182756440096913),(1501,274854729019115366590001463342),(1504,316951037953259041289128001574),(1505,9664012297),(1506,77076658808251026444042385),(1507,11363716799950899028004),(1508,115461875015701),(1511,1121496923536261172),(1513,62871706505693199774892168),(1514,11437553318590417379366),(1515,1139531663682060445),(1516,9408974512256620175567),(1517,74355727132364972410175540),(1518,1139534415682314385),(1519,107598124629397786098835497),(1520,8301904129064732737693),(1521,77075441242078467832651828),(1522,1044961019980455988),(1523,37783433390982034291671069),(1524,316950431387276289435437924384),(1525,2596435651003860257737006890876948),(1526,69520835582720337681768598),(1527,130857454665901),(1528,316950433342644675346402902038),(1529,1148555905367113890),(1531,4503148070659668846165739286274198),(1532,138546787590169),(1533,8449622215535994978376),(1534,846777897297674292),(1535,7932955736241568268447),(1536,8449437548707335872564),(1537,1013431426018943109),(1538,869298643609600052),(1539,851275997957562420),(1540,7563957791725995540620),(1541,11363757328498919055401),(1542,1139538264443338916),(1543,8301958157414907936913),(1544,1026940575902449812),(1545,828760199582089268),(1546,11437553318590417354790),(1547,1121499673590530100),(1548,1121500773102043188),(1549,945862058041986909469965557822),(1550,96718788498638895331934237),(1551,14093889002891697963059),(1552,11437373174605322436639),(1553,15089733919010300411908),(1554,963870386418819095),(1555,42041825384212115527003010472556544053),(1556,93696104915636158239940630),(1558,102266460979345),(1559,1044961022799282309),(1560,314470321470415540720478142508),(1563,1032480683002375749970774368297),(1564,389300641935207681905832873525591345864708),(1566,762637562868388334203147034674),(1567,89464237222577360865640473),(1568,1126035161940942995),(1569,140204511649982),(1570,135254830145686),(1571,1108009767241474203),(1572,623979815286658157105034461236),(1573,15033098313),(1574,2596403464562838815329111993745430),(1575,7748672788608087753610719203393583),(1576,76775866172376164510892084),(1577,21270224085808818997920896526623907860),(1578,14430011540),(1579,9408839394919600980130),(1582,93091900341310668878880788),(1583,77075551877505264414498868),(1584,130857454641328),(1585,89464347903039054343880729),(1586,117658684211351),(1587,105559626350617),(1588,136905708314808),(1589,15053034108739421585474),(1590,2150128559605231334346751075393563),(1591,8412661139305344827445),(1592,1144019871287582878),(1593,117658348609669),(1595,107901352330105554903859260),(1596,1040455223410835663),(1597,1108009218089869510),(1598,118210789040275),(1599,9150553435095270719608),(1600,9408965501208202059959),(1601,79167588868105),(1602,37782510824075525559132180),(1603,869295894763405364),(1604,100062068285494),(1605,9076694401758298259591),(1606,1040455223410417811),(1607,549700692145365843257385468049),(1608,995397782700515474),(1609,824248351939559476),(1610,1130533264211607716),(1611,968375087236694163),(1612,123709957988512),(1613,1013428127416975519),(1614,123709488226464),(1616,11437512784544503373843),(1617,81922609283100),(1618,74357129229031411410845828),(1619,1148524020133584948),(1620,126451958226985),(1621,9335160512714548895894),(1622,9408911461310067622054),(1623,140204511650014),(1625,140203236532443),(1626,15503900744),(1627,77078097798411661318832287),(1628,136905708339272),(1630,1135012671898640540),(1631,8449437545956878884916),(1632,9076874545743393079471),(1633,127006478434329),(1634,130855843790957),(1635,76472860093822003204071487),(1636,8523251547150365147188),(1637,13245293703768039637030),(1638,1148541614467727510),(1639,1112490274037334068),(1640,255046176052570540550318596104),(1641,77075810226505035684167732),(1642,8301827554674377588872),(1643,13208332683068834390054),(1644,126035239624308496091488292),(1645,114852638899398225093468220),(1646,1148524020133707828),(1647,1026936177587101844),(1648,6494006103054195196039),(1649,16643711001),(1650,9335178526562966872196),(1651,2072795),(1652,123709822853153),(1654,1135011021691519029),(1655,9187478466033005797508),(1656,115457138711705835902189630),(1657,9297978754048064987190),(1658,1148539963052490914),(1659,1134992872836702269),(1660,16712007895),(1661,136904768676024),(1662,1148557008100319422),(1663,1139531663682060340),(1664,1026918033095172228),(1665,108313439338637),(1666,139103322226893),(1667,886400735277397602011667947561),(1668,120960373202996),(1669,139102315061300),(1670,120960373006388),(1671,14942159953224739758086),(1672,981897982156210240),(1673,1139536064480288925),(1674,6383334645262242160775),(1675,108312969494662),(1676,97021019962581091720347710),(1677,93696104730988573316341785),(1678,11806488233050628382752),(1679,17282053248811273806551123588829839368),(1680,14765670421),(1681,68916889132195394822053940),(1682,113945944534689999508381741),(1683,114852675792886372512530491),(1684,16912449633),(1685,9408965508355497582782),(1686,9150553421901131186296),(1687,115457138711704186634248239),(1689,129757876101316),(1690,115463853331053361089617967),(1691,103365100068916),(1692,9408979006505968984116),(1693,1121522765482082451),(1694,89464311009554755215458329),(1695,31133566403653505653219348),(1696,108203214755541699464142895),(1697,9408947481309248503967),(1698,114852675792886372714111036),(1699,11437841578103627202598),(1700,1148545463832150192),(1701,107598678076773038438522948),(1702,4685909879623765975069),(1703,140203236507838),(1704,1031445275376517253),(1705,6789203555527171481652),(1706,120960708747316),(1707,96718788498638895130607647),(1708,74357461157846294518423702),(1710,4686035998006323879967),(1711,1148555359436914878),(1712,257522057164172480027539349524),(1713,2576128491969815615461235752165404),(1714,38388006850631809420746777),(1715,9408979023552426246306),(1716,933483866832999959601661534249),(1717,55314850262481736611979316),(1718,76473708689113982856069240),(1719,140204712501300),(1720,7637744768021773295756),(1721,269902968788186869195566759980),(1722,1121518367771648162),(1723,139103322087612),(1724,69521425950599287018021011),(1726,4259616578594857141790073091914923799635935276),(1728,6936777507566152359988),(1729,74961592138865116760277112),(1730,136347495702553),(1731,16643792921),(1732,1121520017173307552),(1735,15302025268),(1737,963857191810539654),(1738,609124836751513567388557918260),(1739,14647012049144898576388),(1740,896305396288897076),(1741,981897982155915292),(1742,125358419640452),(1743,4686036011203080773682),(1744,314470321433544560674248949791),(1745,792374717153412948367394447385),(1747,140202833338525),(1748,69823878811473873018175636),(1749,139103724937380),(1750,11474018942780788867080),(1751,15436906723),(1752,9150409306713055330424),(1753,2596440602764017376740107142537238),(1754,13134545706772720951337),(1755,115457138711705835902189662),(1756,11363757335096324431892),(1757,7564011834922329342097),(1758,17114833101),(1759,7674633752569565028492),(1761,1148531715977003167),(1762,89464348029139843910254597),(1763,648554082684100632),(1765,995415378242019352),(1766,130307430326404),(1767,59489565169092874325779411905010057288),(1768,2596462902913688551228468929945641),(1770,123709890871368),(1771,11437274089914821238809),(1772,9335043400980147445908),(1773,114852675792889672121196597),(1774,131407076188294),(1776,107598678076772488547999780),(1777,981886983952621719),(1778,1144052860663316671),(1780,126450683011097),(1781,129757876101284),(1782,968363538740355137),(1783,123709823770783),(1785,139105000005852),(1786,77078245480483081000902790),(1787,114856107175521057925709940),(1788,107603142224867673168977988),(1789,7010591510958125006983),(1790,139102986404013),(1791,9076834030390988685446),(1792,1148544913673674942),(1793,16711983288),(1794,2596462902913688375564443291197465),(1795,125354258882692),(1796,1130507421997170850),(1797,269902968640626434001976442908),(1798,135254360244374),(1800,2150098845719558045365482201071620),(1801,140204444524728),(1802,1008923970718212121),(1803,14765236371),(1804,135254830145734),(1805,14765711556),(1806,120958628175924),(1807,1035925232349929606),(1809,8449437545957482864692),(1810,13208364209366677250121),(1812,139102986281012),(1813,8264843959344669401113),(1815,1013431976714281105),(1816,255046176679795867854066466838),(1817,59488916131983744046680402108340305926),(1818,15975551421770813849608),(1819,140202833731774),(1820,9408965512754483560623),(1821,1121496923536334900),(1822,15348267596607023644776),(1823,8117513257766230212660),(1825,8301827554674377605256),(1826,1148548761964232863),(1827,140201625632927),(1828,123709958094929),(1829,89464347867006408832720904),(1830,2150170653798176453410861072367660),(1831,123709823361169),(1832,100616656429108),(1833,1607818055877165076),(1834,1108003719927685270),(1835,1396180210076278806),(1836,2474746160557239841457292339200020),(1837,123709823385745),(1838,140202632405182),(1840,139102650605716),(1843,14093884498192558989367),(1844,2040039),(1845,77077507502623843809411206),(1846,119860593524760),(1847,6420241645857945133211),(1848,16712122597),(1849,139650191532151),(1850,7674624745370176069774),(1851,9150242659781671919641),(1852,11363757332347545362452),(1853,93091752515155400356765716),(1854,139101979516989),(1855,138003609215111),(1856,96718788228421268288020505),(1857,11363739317949035880468),(1858,96718788507646094452449305),(1859,96718788228420168440864793),(1860,1148541614803312848),(1862,314474553190408538990576066592),(1863,860288145685758111),(1864,21270224085808818997929907575645798420),(1865,9408852908469007302810),(1866,126457864577158),(1868,2596462901098639416655118619377684),(1869,123709823836367),(1870,16711868585),(1871,1139536063272288388),(1874,114852675792889671047356461),(1875,136904097587350),(1876,16711606324),(1877,62871706577752443885592718),(1878,671110015247155224),(1879,136353804632183),(1881,9408852905719624155286),(1883,1040432130579152948),(1884,140204712763580),(1885,1148557008301646014),(1887,475426708082676179631124676660),(1888,11363464594522804396052),(1890,869299743725289634),(1891,7084410015748688412725),(1892,123159664599064),(1893,101166008926236),(1894,8120967192),(1895,16643792920),(1896,8264965591174996852832),(1898,940927521867928835266619785261),(1899,6567820099297731452980),(1900,7896071240446439505981),(1901,702644564997996597),(1902,285858029665093445140570692476059773077381537992261676),(1903,14765154356),(1904,14362288200),(1905,9076843046387410395302),(1906,9150598491985956544632),(1907,9150598490336890331256),(1908,9150598493085333971064),(1910,648557933122297881),(1911,15348222528170928521238),(1912,115457138711701987074228275),(1915,9408965512752537133215),(1916,609126650177158998776142250116),(1917,8523220018653901873302),(1919,1139531664957227170),(1920,123708816654469),(1921,574474000446782233771974582422),(1922,5172527005074839474195088094044212),(1923,136904834859108),(1924,1139547607807819828),(1925,14698127381),(1926,1008911878305341565),(1927,96718788507646093580116000),(1928,93696436884977388666396697),(1929,136902150111256),(1930,1139536065151516876),(1931,16710697024),(1932,62871005538427247334113413),(1933,1013431425078657052),(1934,123151141371929),(1935,1004404982089474194),(1936,316951036920110767672687640608),(1937,7896030709700805820502),(1938,139104932864184),(1939,93393320049403090404974596),(1940,16711688375),(1941,1130507972356915350),(1942,136901614182452),(1944,85768417058849),(1945,126459139006569),(1947,7708078258839841491549495354630173),(1948,8412728730129971986462),(1949,1148554808607121567),(1950,8302034753246746378385),(1952,136902150381593),(1953,136902151184436),(1954,1107986675685154966),(1955,8117414157133615865989),(1957,10537312308),(1958,130306893562061),(1959,8120885272),(1961,11363716799951167463444),(1964,123151745474585),(1965,15033098265),(1967,16643711000),(1968,6510272536),(1969,15033098264),(1971,89464347903048400192700433),(1972,125908712800453),(1973,66498151932146012046540932),(1974,15033172055),(1976,62870046294216368882516103),(1978,794711),(1980,9076870067984973611171),(1981,950363987329343654),(1982,1032518465439336260519233757225),(1984,1144019320927789214),(1987,991319),(1990,1116958685332807721),(1991,9335115471768056504477),(1992,108202661339699891323461673),(1995,105558955261977),(1998,139104932896993),(2001,40878304570894211339735576678628859967),(2002,67103020796430335752749201),(2003,13208945173718608044105),(2004,316949223900293706456066400275),(2005,66527500754968),(2007,648557933122428969),(2008,10330856742414945779720),(2011,123709756727456),(2012,9076834035889151336582),(2016,2596457949942945193948532864974870),(2017,9408960997608574828742),(2018,123709152592029),(2022,1121532105357598745),(2023,17046683745),(2024,139646433157145),(2026,17047486590),(2028,1108005919286091926),(2029,17046683769),(2030,1035951624253137056),(2032,121509860581509),(2033,139646433435673),(2035,15101173920),(2036,6936696433976968110220),(2037,11363757328497979400217),(2040,314474552821352054828417941533),(2041,9408911456361392824471),(2045,140202833731744),(2046,314474553190408538990575878175),(2047,314474553190408538988696821789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa2012c02501ad 0x1cec75780d79cd2 0x8fc603458f8696 0xdcc18f8b7d06ce) (w 0x2e41678c088b4f 0x17ce04e85ab021e 0xdbc4f78bc51cda 0x10b44b0874b063e)) (q (w 0xb7c36a84788bff 0x3f840cf42df9522 0x3c1423c419f8bce 0x4bc75688bd1522) (w 0x24dc79885ff026a 0x6d40e681d5176e 0x32f434345e792c2 0x11722ffc31f16f2))) (q (q (w 0x72c49b85af0b82 0x4bc45e8da712b6 0x179c4b981b5026a 0x1ff4499836e8397) (w 0xc7c2ec842d0396 0x179c4b9874b036a 0x170628c8eaa8397 0x1f042e585d51cda)) (q (w 0x387c12882d905ae 0x18763a5831f06de 0x9444be837506d5 0xc7c30e842b008e) (w 0x2d7a30ec95b0e96 0x25f460b83750546 0x2dcc02383e10136 0x52320c74b063e)))) (q (q (q (w 0x56c71b851d17a6 0x27c45f9828f074a 0x16402f824b180e 0xc7c30e864106de) (w 0x56e4ad89610e96 0x9f4169857d0ac9 0x43c0c08b0713aa 0x168400880c90a32)) (q (w 0x275471740c99e96 0x390c06480cd013a 0x17402b80c98b42 0x56c4ad896100bb) (w 0x1e9455681c3126e 0x25cc0e5895d0376 0x2d420c0c1b50bce 0xa041f0809b1fd2))) (q (q (w 0x15f628e80cc8497 0x25c2dcc5b91179 0x16e44b9457d8afa 0xd1c0ee8c068c3b) (w 0x15f430e8097005e 0xd1e4b08973063e 0x1ddc5f980bd1cd9 0x28c2e88565017b)) (q (w 0x6642b240a398e6 0x22f40738c0f017a 0x92c1a385010146 0x6d40ad81811d5a) (w 0x1e94556897312c2 0x24dc0dd895b0bce 0x28e0e5895d0386 0xa3c45e80e70749))))) (q (q (q (q (w 0x8fc1258aef0956 0x2d6c3218aed0b4e 0xdcc4ad874b1d5a 0xbfc1078d6a817b) (w 0x914044836716e6 0x24dc0518373017a 0x72c4ae81bb0386 0x25843a581b5063e)) (q (w 0x1ff405c8b368113 0x25ec2ec842d0366 0xc7c1a589391306 0x6fc3a587a5036a) (w 0xb2a051c0890392 0x1f042e585d50b82 0x387c21582d705b2 0x2f618f895304a2))) (q (q (w 0x175416585a5021d 0x26c21581b50b96 0x24ec0df89a916e6 0x43c2d08e2e821f) (w 0x24ec0da80bd15d6 0x6fc18f80a312a6 0x2dc42c40bd8112 0x16542d280150a26)) (q (w 0x3c7c71740b78136 0xf8404d80b7030a 0x254c4d48b73084a 0x32205bc011063e) (w 0x2dc1b7805900be 0x254c49d89a9017a 0x6fc3a581b5063e 0x26d205bc0a30112)))) (q (q (q (w 0x2d6c122836d020a 0x2ccc7a2836b19a6 0x28c05b83730ffa 0x2240df874b063e) (w 0x2f142f981428147 0x26ec2168b8313de 0x28c4cc89e9129a 0x74c0e781b5063e)) (q (w 0x28e04481c9037e 0x2e405bc92b0195 0xd7c70f82511c46 0x25c0858135063e) (w 0x317c16f40bd9da2 0x301c6c040c98216 0xc7c05e80c917c6 0x2f6768810b13d2))) (q (q (w 0x2f41b985a715dd 0x25344dd8ed1085a 0x268205ec74b1332 0x3a064c8e50b42) (w 0x176471b83a313d6 0x10b409a812f0192 0x72405180bd0e96 0x2240e781d3037e)) (q (w 0x175479e40c9836a 0x3ac6078e930596 0x31cc4da8d9301ce 0x1762d089a900ba) (w 0x2dcc3138e371805 0x4ec4da810b0496 0x24ec4d4805d0266 0x72405180bd0192)))))) (q (q (q (q (q (w 0x2240e781d3037e 0x1d2c65b405d836a 0x3e92064c5d9130e 0x16742c88d9b02be) (w 0x32440d840cb8502 0x32c06440eb850e 0x268421685d901d6 0x17449c8983025e)) (q (w 0x6fc0e480a3017a 0x6d404481cf03a6 0x2752044c9c300bb 0x1eec1f08de3014a) (w 0x32b43878b73084a 0x4fc03180650ca6 0x6d43628cb318ca 0x196044805d0e96))) (q (q (w 0x2dcc6038af50691 0x2572051c35b0856 0x6460789431b8e 0x1b4c3e085cb0baa) (w 0xcdc05181d1180e 0x19400b80e101ce 0x8740da8437063e 0x2572032c08900ba)) (q (w 0x256a051c1c90376 0x194052c0a30c92 0x1de43e240658112 0x5fc60181610da2) (w 0x1f0205ec09706fe 0x2f605e8c070da6 0x2ab47568937008e 0x70c4b0897d117a)))) (q (q (q (w 0x1d2c3d281b5037e 0x17442f7805d1cd2 0x294051813b0266 0x2f2051c08900ca) (w 0x24ec085824b16e6 0x28c4ae89a9136a 0x1744099813b014a 0x1d2c0da808900ca)) (q (w 0x6fc4b9406580ba 0x4e4044cbb71376 0x3c6428d81428147 0x104c3bc81a11e0a) (w 0x42c548819f1abe 0x25344f48ed1012e 0x10b40da81cf03a6 0x2f602e80650112))) (q (q (w 0x39a405e8ec912f9 0x2f603280a300ba 0x3267988e2b12e5 0x322032c065017a) (w 0x2f602e80a51386 0x348c0878d59180d 0x26a428e85a1106a 0x1d2c18f81bf1276)) (q (w 0x1944e18eb7043a 0x16e2065c1b500ba 0x93460385a11e8e 0x11c49b836f049e) (w 0x25f44ae8aad0386 0x17bc4e180cb12c2 0x1d2c3d281b5063e 0x58c02e80651cd2))))) (q (q (q (q (w 0x372c19640cb817a 0x3ab40ea8937178a 0x6d44f7816312e6 0x42c6dd40e78112) (w 0x26c0a18b19118e 0x73c0e9894d178a 0x7d45f18c0701ce 0x191c77d8b8313de)) (q (w 0x2f40658089085a 0x17403281b5063e 0x1963a28c5080bb 0x2247c388bb12e1) (w 0x32e0df8189017b 0x39e45d855b1371 0x37ea065c0cb12ba 0x333c2148d17026a))) (q (q (w 0x3b2c6a986910a6e 0x58c18f85a11e96 0x3dc2075c0cb0e16 0x4d41ab410f80b2) (w 0x3d2c765834517b6 0x32c0b1831f0b42 0x74c4a640cb81d6 0x7544b940eb926e)) (q (w 0xc1c5b1413f839e 0x57e18f88bd02b7 0x57c0e9815b118d 0x2bb4747836d0136) (w 0x1d4409c80f11e8a 0x3ac04481b5063e 0x2da0adc0cb027e 0x354c72880b9059e)))) (q (q (q (w 0xdb404b8e8f06ce 0x57e08580b7997e 0x56c12d81d30991 0x2dac67040cb8196) (w 0x301c04d88c7182e 0x3a3c211810b020a 0x3064032836b05aa 0xc7c4f48abd0e8a)) (q (w 0x33846808c1682b7 0x301c600809b1a2a 0xb54747810b1d5a 0x1d1460c806506d6) (w 0x56c0e9896112fa 0x58c02e81b5063e 0x4fc07580890196 0x22f43a280b682b7))) (q (q (w 0xc7c4b0897d1d5a 0x1d140af40b782c6 0x74c4f48abd1da2 0x56c09a812f016e) (w 0xc7c044813f01d6 0x77205bc0cb036a 0xaa0adc0b9012e 0x2e409a823f059e)) (q (w 0x25c49580cc8057 0x3b9c310810b197e 0x1c1c3a2841d1b62 0x2e401583671ef6) (w 0x354a015c31f0852 0x23c0b34097863e 0x305c0be88550d0e 0x324c28e8e690e8a))))))) (q (q (q (q (q (q (w 0x25c00681f313f2 0xae18f81350056 0x25e4e281bf12f9 0x32c05b802b16aa) (w 0x335c4b7402b836a 0x8a412e88391702 0x1041b3865b05da 0x142c74781fb12ea)) (q (w 0x22f46098bcf197e 0x4d409789711d5a 0x70c4bb895d0272 0x25f449b8e690e8a) (w 0x32c0b1831f12c2 0x2d544aa40cd8056 0x32c01580cd039e 0x3367a580648057))) (q (q (w 0x32c02e81cf12aa 0x3344be415f8056 0xac065805d02be 0x34c6348d00819b) (w 0x17c1228c170a3a 0x42c7568c0700b2 0x1d14032836b05aa 0x6d418f896112fa)) (q (w 0x2dc065816300ba 0x43a032c0cd0056 0x31a412882bd006a 0x301c60b851d10aa) (w 0x1d147a2836b05aa 0x6d421b831f1cd2 0x33401580b700ba 0x34e04e8f70806b)))) (q (q (q (w 0x3a3c647882b1dd2 0x14744fc80b31cea 0x36fc04e893c82bf 0x1c1c3858251083a) (w 0x33241b28bb90c42 0x5860af851d15da 0x301c1b68b571511 0x57c0b084291d1e)) (q (w 0x6fc01a89c513f2 0x2dc01580cd00ca 0x25f2015c1b50196 0x2ff201ac9a30392) (w 0x366c04f80d116d6 0x441ce81ad0bae 0x108c0098e8f026a 0xa8c15640658166))) (q (q (w 0x2a402c836b0506 0x2418f80650966 0x2cc0098e8f026a 0xa9415880d080b3) (w 0x24e4059851d00b2 0x3a3c06481b50392 0xb6c01580a50026 0x16601580a50192)) (q (w 0xac02c8b550069 0x1962ad899680b3 0x1d4401a825b0392 0x4d402c8aed1832) (w 0x265a02cc02b014a 0x2940e484a71f0e 0x94204fc02b0192 0xf442da8b7913a2))))) (q (q (q (q (w 0xb54576804712fe 0x1d4409c85d315ee 0xc7c04f896104b6 0x16401580c9014a) (w 0xb5442a8250813f 0x39a43a2831f06d6 0x3c9462485fe8153 0x1d14734831f12da)) (q (w 0x2a409788bd10aa 0x16406480a5086e 0x2a6015809f006a 0xb4404c802d19a9) (w 0x17fc65e8e8f1d7e 0x261c21b831f16f2 0xdac16a8250805b 0x39a401640b7863e))) (q (q (w 0x39a405b801b0e8a 0x24e479288550e8a 0x27c01a80a90392 0xac05280c900b2) (w 0x129c064401b836a 0xdd401a81c900ca 0x32401a82db0036 0x2fda015c01b06ea)) (q (w 0x3ab445e8c071b02 0x174c0d9805f05ae 0xc7c4ed80f102c6 0x31c01f402d8272) (w 0x86c26f84d9056a 0x3ab445e8e6d030e 0x2ec0ac83e10136 0x6cc0d78a7f00be)))) (q (q (q (w 0xc7c4ed80f102c6 0x16ac6aa403f8272 0xfc2ee85e31cda 0x11c016813f01d6) (w 0x25f412d8961036a 0xb6015801b06ea 0x25f401686b112fd 0xaa016c01b06ea)) (q (w 0x22ec015403f87ca 0x323c1f0837e80b3 0x43c544405f8a1e 0x2746df8c0706fe) (w 0x2ee4772805f1dd2 0x17e28e831f06de 0x35c40d38ee50309 0x301c04d83071cea))) (q (q (w 0x19628e84291d1e 0x251404e8dbf051d 0x2cc02f8ee91cea 0xdfc5448db10a1e) (w 0x3ba202fc0650a3a 0x75c05c81dd013a 0x3c6204fc51d180e 0x2ee405d8db102ae)) (q (w 0x14742d28ee51dd2 0x55408281828153 0x27c054805f0167 0x60a02fc95500ca) (w 0x2ee400a40659e96 0x119c7b5409f826a 0x3d2c0c3809d013e 0x2cc1bf806502b2)))))) (q (q (q (q (q (w 0x26c7a5818680cb 0x1c6a032c0651d1e 0x6ac00c846b06c2 0x27400a846d0736) (w 0x56c2eb85cd02f2 0x3a3c0eb80b903ba 0x147418f83e1180e 0x26c2d080648137)) (q (w 0x6d400d802b007e 0x156c4a5403f80ba 0xdd40da805f007e 0xb40e7802b0036) (w 0x156c4f2402b80b2 0xdd402c802b13f2 0x2a52015c02d0036 0x16655e803f8ac6))) (q (q (w 0x74c00d802b06ea 0x2f4052402b805a 0x6c1ba802b012e 0x2940738088805b) (w 0xac04b802d037e 0x26e200dc01b06ea 0x215463488531046 0x26da015c74506ea)) (q (w 0xac4e2802d8ac6 0x12547e1402b938e 0x11fc51985270962 0x227a02ece6913fe) (w 0x158c44f405f8ab2 0x25844ff8a8900cb 0x89c454409b88ce 0x158c4b0409d83d6)))) (q (q (q (w 0x2a62b188bc813f 0x1dfc02e809f1511 0x282a02ec89f08ce 0x39cc38f86631bda) (w 0xcf441183671512 0x6d45338cc70866 0xe9c0bd89d90ba6 0x2c6c04e8b8b1fce)) (q (w 0x1744fe82a9139e 0x37342ce8e89114a 0x26c44d847f16ca 0xa140fa81f7113e) (w 0x258202ec4670516 0x174453889f0ab2 0x3a74020405d88ce 0x2762af88c68137))) (q (q (w 0x119c44f896100ba 0x27e3a8899080bb 0x1744b088710139 0x214c453409d93c2) (w 0x228c04e805d03f2 0x1960328960813b 0x2740328e9d13f1 0x231c1ef838080cb)) (q (w 0x27e442a88a90aaa 0x27403288a715ba 0x228c02e81f912c2 0x2762d68dd880cb) (w 0x2e7a059c1450081 0x11ac02e85310aaa 0x19425b88a3117a 0x14c42d68112816f))))) (q (q (q (q (w 0x1a0c05980b98a6a 0x22f473b8cf90cfa 0x21c4463806508d6 0x2dc45388a300ba) (w 0x1d242f28ca48167 0x2ee39e858e816f 0x19205ec76f0675 0x17441ec4065802e)) (q (w 0x32e2f180ee818f 0x140a066c1391e45 0x4fc07540e78ba6 0x3be7348d3a81d7) (w 0x2022082ce691155 0x1cc4587410f8e6e 0x4d60f28ae0825f 0x19aa09fc10d08f1))) (q (q (w 0x12c42b941558e4a 0x5663a484b882af 0x36520adc7231431 0x14bc6bc415f863e) (w 0x59e3968b1c82c3 0x1320bcc7491a85 0x1d2c3de404d8e62 0x5fe344866e82fb)) (q (w 0x2e5a0c0c6bd1245 0x1a2c5dd41838e3e 0x61e3448d72830b 0x1b6a0ccc73b1251) (w 0x1cac3ad419f8e56 0x69e39586228343 0x12a0d5c7311661 0x6ec100404b8f96)))) (q (q (q (w 0x6be15f82b8835b 0x1f7a0d8c48509c9 0x1d5c6fa41b38eca 0x7e32d801e8397) (w 0x7fa0e7c765189d 0x1cdc58441d18e46 0x75e14b8d7283ab 0x105a0eec7330585)) (q (w 0x382425541f383ea 0x1020fac7131826 0x83c02041f78602 0x7fe340804083f3) (w 0x102100c67f0081 0xdec020420f8cf2 0x92e1c180408437 0x102126c3770081))) (q (q (w 0xc2c020424f86fa 0xa0617a804084a3 0x102045c08b0081 0xdcc0204215842a) (w 0x9ae13580408507 0x10211fc23f0081 0x90c02042418482 0x91e12380408487)) (q (w 0x102109c2130081 0x99402042198432 0x9a6134804084cb 0x102122c2450081) (w 0x9bc02042859e5a 0x9b6136804084df 0x10213ac2750081 0x954112404184e2)))))))) (q (q (q (q (q (q (q (w 0x88e12a8222844b 0xe22138c255061d 0x954047428b84aa 0xa8e12a838a811f) (w 0x214212ac2550709 0x1a2476e42a58e66 0xf0c56f8644855b 0xae610b862c856b)) (q (w 0x227a15ec30904e9 0x27fc54440a98152 0x2f2419742bf8152 0x19a444f42c399b2) (w 0x160437e8c3c8597 0x18bc34c87930f1e 0xb0e57e82c303f6 0x44a15cc2010571))) (q (q (w 0x149c02e8c551f8a 0x231c2af889e859f 0x3862167c8bd059e 0x149c3a485d1092e) (w 0x17e02f88bc85af 0x116216cc2cf114e 0x8e216dc309049a 0xa143af42df8cfa)) (q (w 0x229c3a182d9095a 0x229a17aca8900be 0x208a15fc05f057e 0x17c16c88a706ea) (w 0x67409e42ff9512 0x33340f78d890603 0x7245da88a50ba2 0x386c6518581077e)))) (q (q (q (w 0x174059852718aa 0x33e473488b70462 0x5144638ba71142 0xafc17a82ff1152) (w 0x2a2402f88a7117a 0x34bc177405d85b2 0x2a6054805c80bf 0xd3418c82c50af1)) (q (w 0xff4516815b06a2 0x158c4bf40b38eca 0x9a464b80a8857f 0xafc550402f805e) (w 0xaf612682bc84d3 0x3b5a177c77b0afd 0x28217ac7130216 0x67421381a307c2))) (q (q (w 0x3bdc5f140a18216 0x42e085836d111a 0x2c7a0d1c24f08a5 0x39a44bb42ff8d76) (w 0x7dc140828e8617 0x2b941dc84d28503 0xaae2e782aa861f 0xcb61fe873706a1)) (q (w 0xcde35384770c61 0x1a9c18482010dd5 0x15406843478a2e 0x47c4b7405581aa) (w 0x16442ce8e6c81ab 0x91409d8364823f 0x383472a8bec86af 0x259a1afc7510a4e))))) (q (q (q (q (w 0x330c531436183d6 0x63c0c887ae86cb 0x63e19981730dfa 0x6461e583fd10e5) (w 0xdb607b83170669 0xdbe4dd811d0465 0xee43ea8b2b1c79 0x25ca1b9c6650e3e)) (q (w 0x8c40cc403f807e 0xdee125882286ef 0xc4452388930995 0x36bc04d8d3f170e) (w 0x14c42378f69156a 0xe642d580f31e96 0x12042b684950286 0x1cfc7068ea713c6))) (q (q (w 0x149c7348159156e 0x18246b0809a86fb 0x2d0c55a8a470cb2 0x3cc298846f1ed2) (w 0x50c09f83990b56 0x39a455b89e90bc2 0x434677413f8a4e 0x2c7f9875c86ff)) (q (w 0xe0639f860f1b3a 0xe041c1c2671569 0x28bc293810509f2 0x8cc2568b448703) (w 0x2dc523847d156a 0x31541c081310272 0x27a409f840906fe 0x2a544b98ab70e7e)))) (q (q (q (w 0x4542938e6902b2 0x28472340b786fa 0x27a43078d9d0016 0x16ac0a18f4b06fa) (w 0x56429380b71a12 0x2af41a583831cd2 0x4cc68b8e3a8143 0x4fc0508a46827f)) (q (w 0x31540a188d1091e 0x2dc6848f4b0b56 0xdf42938e6902b2 0x2a92050c03f157a) (w 0x34aa050c0a11eda 0x70435c87011a8e 0x1cec57c8b810c7e 0x3b6c1cc40b78462))) (q (q (w 0x23442f281430542 0x149c3a48e0d145e 0x125209fce6902b2 0xa8625883990656) (w 0x178443085b11ae9 0x4fc1bec2a10286 0x208c0ac89051e86 0x2a542b18abd1cd2)) (q (w 0x25cc05089e914be 0x4a42d8437f8a4e 0x4a62f084f91aea 0x56429389e906f9) (w 0x2a2c1c1437d9cd2 0x4540a4880f16da 0x1d2407e837d1c1a 0x25cc04289990392)))))) (q (q (q (q (q (w 0xfec40d4381952a 0x203459e8af9148e 0x4440708149118e 0x50c4dd839901e6) (w 0x28bc46881150bca 0x2adc29387491c1a 0x36b46eb40e19cd2 0x3be21c2c231023a)) (q (w 0xe145238375063e 0x17941cc89bb01e6 0x4140a180110012 0x149c3a489e9092a) (w 0x2a5404280e1156e 0x3840948e6902b2 0x7244f480850702 0x56454a89731332))) (q (q (w 0xa1441140e19cd2 0x4fc10d88228253 0x2af4070812906fa 0x25cc0508a950ac6) (w 0x48c11940a186fe 0x4a67ac8aa481c3 0x2e32050c9730142 0x208c70a413f9e86)) (q (w 0x297c7a181bd0287 0x14cc6fb83428467 0x16611980588687 0x21b458b8ef11a35) (w 0x8ce20689151212 0x1d5437789e71cad 0x8ce206811d0466 0x3ca4523844d1a79)))) (q (q (q (w 0x2adc0508ac10406 0x2a542b18abd1cd2 0x1564552837b156a 0x39c454a8563157a) (w 0x156455e8aa50e86 0x297c02c8a950ac6 0xa7404182f080b3 0x1e7456d844d04be)) (q (w 0x20e1188203003e 0x25ca14ec4111031 0x6d451c405980b2 0x2bf458b80b285e3) (w 0x2454485890910da 0xdf60b288648167 0xdfe77c8b3d00b9 0xe60888039179d))) (q (q (w 0xdd433e8d8f06fe 0x8e63a18239063e 0x2a542b181431579 0x814146414392e6) (w 0x30541a68d3d0632 0xba4470886d1082 0x182446c81c105c6 0x8c4330808507fa)) (q (w 0x2ad433e8336840b 0x4dc7068481040a 0x3241c289bb01ce 0x4246778f4b00ba) (w 0x29dc079833f0222 0x2845608ab913d2 0x1564552874300b2 0xa140428e69156e))))) (q (q (q (q (w 0xa364b98563157a 0x2a943a18e711569 0x25cc2b18abd0ab2 0x1514073800a867f) (w 0x8146ce84811c1a 0xa341cc833f0c1e 0x8e45238143050a 0x2b0455c89e914ee)) (q (w 0x149c3a180590142 0x39a455b8559154a 0x25cc54a8563157a 0x81662989ba8287) (w 0x33e441182550959 0x50c21b834b0473 0x2af42ac8aa500b2 0xa364b98a950ac6))) (q (q (w 0x3a9c073851b01a5 0x3ac06480a30f1a 0x39a402c81b50112 0x149c2b18abd0e86) (w 0x25cc54a8559154a 0x3ff2051c28d148e 0xec064c9bb0b02 0x31f4706805d0272)) (q (w 0x149c3a180a11582 0x158c55e8559154a 0xa345238973152a 0x1c9402c83b90146) (w 0x4e406440d38286 0x125427b8e551aea 0x28456089e901a6 0x158c55e87431cd2)))) (q (q (q (w 0x2a542ac8aa50a4e 0x28c1468a4712e6 0x50c39280590772 0x3f407382048193) (w 0x28456089990542 0x149c734814300b2 0x158c55e8559154a 0x34e2d98973152a)) (q (w 0x26ec2f58f0b18a5 0x50c02c80a11582 0x86a102c5b312e6 0x2ad41af83111a7e) (w 0x11bc23b83f11f46 0x16ac0798e1b1d22 0x34c10280e70732 0x2cf41448e550b66))) (q (q (w 0x324004813b0c1a 0x2b0478683b90e4a 0x1640a184370142 0x156455285270e86) (w 0x158c55e8e69156e 0xa345238973152a 0x13143b940c98146 0x136c19585eb17ae)) (q (w 0x367472a847f09b2 0x2409d860d0172 0x19f429387430022 0x172008cce719f2) (w 0x1767308b69021a 0x45470d8e55173d 0x20545ef814908de 0x2a2c42e885f11aa))))))) (q (q (q (q (q (q (w 0x4402e899901fa 0x12b455a80850c12 0x32455f8cf90cfa 0x27a41468a470146) (w 0x1d0c02c81430142 0x2adc2ac8aa50a4e 0x2a542b18abd1cd2 0x149c6ff40a392e6)) (q (w 0x32602d8e0c8173 0x322069c0310d81 0x4c407740c980ae 0x34c3a180c9118e) (w 0x17455f40e78146 0x1d4c6d98fc11332 0x100c7348ab70e66 0x22408a8ac11376))) (q (q (w 0x3bc0998a4700b2 0x32446380a101ce 0x50c05180d30e86 0x39c01f8abc81cf) (w 0x44069808e807f 0x33e425681430472 0x1f3c7868abd157e 0x28456089e9007e)) (q (w 0x4a40518059086e 0xec47a9408f92e6 0x39e267817e8147 0x33c2077c4ad0ec1) (w 0x3932094c4010d7a 0x1eb458f8db70582 0x1d9439986091862 0x1a7410386188263)))) (q (q (q (w 0x1a7463b81438e4a 0xf72102c7250786 0x7cc1b3428d89e2 0x106c1b8831f194e) (w 0x301411f815e83e7 0x135471c415f87aa 0x1aac75c879b07a2 0x36f468842a18ee2)) (q (w 0x3400980648583 0x29d42cb82c080cb 0x34442ed8d668583 0x29d43a482c11b7a) (w 0x165c52642c180ca 0x36f400c85db18ae 0x19453a80a90582 0xcfe6de800e8583))) (q (q (w 0x1dbc27d815914ea 0x1f4c3b784fb0582 0xcfa1c0c08f0fb2 0xb041c086c51446) (w 0x1f4c3b784fb14ea 0x117a160c08f0fb2 0x1d246de80150bb6 0x1dbc27d82c114ea)) (q (w 0xb043e98a6a8583 0x28ac37442c1811e 0x7e41a0433f8d96 0x1eec62b871307aa) (w 0x93c3a486cb0bc2 0xe162b0808e8703 0xe2610782431dc5 0xe2e373820f0dad))))) (q (q (q (q (w 0x23c3e682c11f9d 0x21b4118888a8583 0xe6e4848b81122a 0x3c00a80190151) (w 0xe8e2d18593073b 0x1b5c35682710dcd 0xe960f58a4284e3 0x37f467a43cb844e)) (q (w 0x1b9c2bd828087b3 0x18dc1cd43dd8dc2 0x2454436840d069e 0xe6e1468544869f) (w 0x1acc111c03d0445 0x2a406480ce87bf 0x14341698d8f03d2 0x1dd41ee86d705ba))) (q (q (w 0x2c6c3cd85d302f6 0x36f46828fe709ba 0x3da478a8dcd16ca 0x1943a98b7b1d36) (w 0x167c4e785270efe 0x13ec47a8871110e 0x3f6a032c2c10ede 0x3da46e68a570f9e)) (q (w 0x23d4293806518f2 0x1dbc27d8871110e 0xd944b442d38582 0x196032863305a6) (w 0x259c169c5631485 0xb04032822703d6 0x1aa40fb86ea80cb 0x8c43742dd8402)))) (q (q (q (w 0x9a21eec7490ba2 0x158c4b443e180ca 0xf861f087d514b6 0x5540a787fb10ad) (w 0xcba209c3c5062a 0x236c3fa890713ae 0x13ea20bc20311c2 0x192a211c5d10aae)) (q (w 0x109e3628d4917de 0x1ad410f847b1929 0x107c0fa87ba843f 0xf7401184f91b32) (w 0x17443a485271c32 0x1f0427c83dc83eb 0x107e2e885271c32 0x3c00c801505b1))) (q (q (w 0x1ba4276857a801f 0x7d200ac5110d96 0x9fc00584ed18de 0x3a5436584490896) (w 0xb347ee84150842 0x386420f802307ba 0x17443a48527144a 0x13ea00cc3e10582)) (q (w 0x6600c827f9f0e 0x180a046c2410119 0xe72120c5910b96 0x352463084218a22) (w 0x1b14659820f0612 0x145c35786e68853 0x1c4c0f883408867 0x7c63738caf055e)))))) (q (q (q (q (q (w 0x167428b8f4d0dcd 0x1de41ce8f790756 0x310c70085d10e22 0x1d1c3628cb31a9e) (w 0x3c4fd827e855f 0x3e16080191966 0x14442ea83d503e1 0xc14219839d001e)) (q (w 0x32cc36282af082a 0x3e1f082c10032 0x66006801305b1 0xb6409d80671d65) (w 0x1abc375857b043e 0x1c4438980190a82 0x1d2c2e88c8102c2 0x106c71b839d0a2e))) (q (q (w 0x1a9c2bd401994ca 0xeac3668c610dce 0x2df41e4815f180a 0x106c3a5837103e6) (w 0xc9c089871880cf 0x1d2c20f827e8227 0xb041f0800f0836 0x5842118d4e82c3)) (q (w 0xb0400781c50836 0x14b4447400f87c2 0x2a8c3e38aa082c3 0x26020f8c00f00ca) (w 0x196032897f0f8e 0x1920f9cfe70739 0x32741ce40658ac6 0x7860f08c9b0b5e)))) (q (q (q (w 0x3e0f8800f00c9 0x19664e8fb703e5 0x7c62d785d70739 0x84e10986a91bd5) (w 0x1b241c4860b0fed 0x83c643845b180a 0x9d210fc24f0612 0x90c4e9864d00b6)) (q (w 0x301417987090d92 0x83c22c845b043e 0x25d202dc24f0612 0x87e4ad89770aea) (w 0x2bda121c1f917f9 0x9fe14182450276 0x90e14183e30485 0x1c4473f8ddd0a89))) (q (q (w 0xb063a487bf0f82 0xe7216cc5690ad5 0x1aac1ce43ab9a0a 0x38dc4f5839c8793) (w 0xe7428885ec87c3 0xe4610082170722 0x121c09382370331 0xd861b0897e8333)) (q (w 0xe742ed859b07b1 0xf6653a8a4f07ce 0x9b61b182d104d9 0x292a1b1c5db0739) (w 0x1f821f1c72d0e62 0x202c44e83af1f52 0x145c1ce43e7801e 0x1c3c2138acf082b))))) (q (q (q (q (w 0x108e65985d1195e 0x29d41508a230739 0x112e1908340884f 0x151c3888481016d) (w 0x30a408a87490a92 0x1ddc63c839c816f 0xc845d9444d8e22 0x29d4150836288b7)) (q (w 0x302a1b1c74919fa 0x23d41d544678626 0xeae2e88749151e 0x38dc3df87770739) (w 0x25da235c5d10e92 0x11b62e887c10d8a 0x266a23bc3b11a4d 0x31a1eccacb07b2))) (q (q (w 0x31e0f186051442 0x1fd443683b910e9 0x39121f9c3f907e6 0x95a1fcc6b907e2) (w 0xc1400c44798772 0xe7428b80670a82 0x66532841b1c6e 0x136c74183a70981)) (q (w 0x16a41cc853101e6 0xb6618882d880cf 0x359c182c5970739 0x11ee3a48dbd14ea) (w 0x123e2b680630a9d 0x10610b82010081 0x5c00680130151 0xea009c1f5001b)))) (q (q (q (w 0x1d543b1890b0f42 0x11c1dc872d1a56 0x149c007897f12ee 0x158476640178e42) (w 0x1256007803f03eb 0xfe0078561007d 0x3542255c1f50141 0x2c637410d821a)) (q (w 0xa0419f82010967 0x6743dd85a10ef2 0xf7420f86cb14fa 0x1943a48a250a4e) (w 0x83c21144b9801a 0x22c06744c1801a 0xb740f48c6f0132 0x2dcc216841b0502))) (q (q (w 0x19451284b9084a 0x8c74a8061083e 0x29f42d087491c32 0x3429384c107ba) (w 0x11fc01b80ce8117 0x7a41c8833f04d6 0x366414089ed18aa 0x22c1c0819d0ef2)) (q (w 0x1b2c53e87bb0b42 0x107c0308e950962 0x19426083dd1f72 0x125451280231c32) (w 0x18600685270e92 0x252204cc3f308f1 0x11ec529426b9c96 0x3aec4bf42dd801a))))))))) (q (q (q (q (q (q (q (q (w 0x45416e812f07e2 0x245443684ab144a 0x1c8400782dd123a 0x36e408f8d2085bb) (w 0x149c4bb896918f2 0xabc20f433f8956 0x2dc09783f1067e 0x2454484886d0fea)) (q (w 0xb744b387310eaa 0x289408a8749001e 0x1c8403086690956 0x15ec5ec40b78ac6) (w 0x259c6b48976825f 0xf8c4bf871d0eaa 0x16441ce8c790ac6 0x36642998399139e))) (q (q (w 0x1840078669016e 0x386424085270046 0x2de00687490956 0x153452d82cd1329) (w 0xc4c54d87f50132 0x19542118ca88133 0xabe00684ab00c2 0x375463c83771531)) (q (w 0x245404c8d990a66 0x25bc550871d0eaa 0x3c05b8a430e62 0x454293802300c2) (w 0x1d2470c8481144a 0x3415784ab0756 0x13e400b89688133 0x11b431983dd092e)))) (q (q (q (w 0xabc1d587491c32 0x8c51281330152 0x26402384ab0a4e 0x36641cc846a802f) (w 0x1d2470c8047002e 0x12ac29380230132 0xeac15f8563001a 0x375401d40178956)) (q (w 0xafe2938c79016f 0x1fd423e8bb10585 0x24544858a9707e2 0x1cb43aa83731416) (w 0xafc1ee8a9909f2 0x18400783b9037e 0x2a415787491c32 0x149c0118a250266))) (q (q (w 0x26425389b712de 0xeac00b8aa10e3a 0x380405b42af8956 0x4cc054841b05ae) (w 0x2de2938023144a 0x22c46ea8da9025d 0x296c1578d991a1a 0x4cc0548017016e)) (q (w 0x8c70c83ab0132 0x1d4c03084ab144a 0x5e00685270e92 0x282030cdbd0739) (w 0x25bc00b85d10aba 0x5c2e8803e8133 0x10641ab40178132 0x1a2c516868c807f))))) (q (q (q (q (w 0x4e44ae40998d1e 0xc4404f8c1e8143 0x95c0268e10813f 0x1cc4390800f07fa) (w 0x4b205bc86d021e 0x26c024404f809e 0x3642ed83c8821f 0x3660068a751626)) (q (w 0x4be76d832b0171 0x24b212bc21b0ec1 0x55c49e42af82ca 0x394c6da415781d2) (w 0x3da454b82bf8406 0x2a6455181590bc2 0x39a41dc8d5d0abe 0x157c4db42c388de))) (q (q (w 0x386c5b080f30586 0x1eaa161c00d1aea 0x18245958205125a 0x2a8c54b87650cb6) (w 0x3da42af8a6f1532 0x16cc2f285e30bba 0xee43eb8d751c36 0x3caa166c00d1cd2)) (q (w 0x1efc7358711091e 0x39a421681391c8e 0xb3416142d78e86 0x43c2c385830092) (w 0x178c4d942c38b02 0x26046ae895d059b 0x25dc15f897504ce 0x386c5b0846f01e6)))) (q (q (q (w 0x3473483b91aea 0x160402482c305bb 0x55c56442c3821e 0x4405c41578cce) (w 0x1d8c5a08a4b0272 0x23ec51d879b125a 0x19f4783847f1b9a 0x33e42d980f30caa)) (q (w 0x35d470d8b610076 0x36456b87430a4e 0x2b5c3e8800d1cd2 0x17bc2c08ad501b2) (w 0x12473482c3021e 0x276c3db8ae8867f 0xe9c1888b6f0e36 0x2b321bbc2bf1a7e))) (q (q (w 0x36bc23f837707b2 0x19f412a813b0512 0x208c23780f3059e 0x2d8401d8e1719f2) (w 0x39a42938d751c36 0xdde00681630e86 0x1c3c60682230c51 0x2c5c04f42239be6)) (q (w 0x1740088238813f 0x176008805c8703 0x2f521c0c00d0701 0x3402e43918462) (w 0x17bc1c08d2880bb 0x12419f83770f4a 0x160421b810f0586 0x2d8401d812e821f)))))) (q (q (q (q (q (w 0xb0e3a18e690a4e 0x124087833f8b02 0x19f435282228093 0x88e2f282d6821f) (w 0x273c032817b16f5 0xafa16bcab502f7 0x11bc23f80f31cfa 0x149c70d8b610076)) (q (w 0x345eb827d021e 0x2f5c13e810f05ae 0xf4c55b410f801a 0x9f4087809a84fb) (w 0x43e02485811cd2 0x2ad462982cd1375 0x16cc39283b912e6 0x314c4ba427d8f96))) (q (q (w 0x1f2c13e89ff1e72 0x16cc39283b90a76 0xb5e1c18ac084fb 0xb5c4ff85d11599) (w 0x3d9c4a7427d84fa 0x20fc54c865503c6 0x2adc42e8cf900ca 0x9f410182bf065e)) (q (w 0x386c5b0846f01e6 0x341dc8e691aea 0xb5e24d841484fb 0x9f64f9827d0135) (w 0x43e0248581021e 0xe721bbcd190879 0x10ca1c1c5130a32 0x1dd414786d7185a)))) (q (q (q (w 0x35dc3cd850d04e2 0x3a6c1ce86ab0a2e 0x3447a80d91cd2 0x17f453c82d681b3) (w 0x43c19f42718ba2 0xddc2678d62821f 0x271404b84030366 0xee44be8a8715b2)) (q (w 0x230a16bc7650f96 0x1aec2b3878f099e 0x11e46e88bc1124e 0x2944189823107fa) (w 0x1d9416b8189094e 0x2b941dc87250f96 0x14ec399866102f6 0x2a7c0b18a8715b2))) (q (q (w 0xe660878049157a 0x124087817b1579 0x7ec6f58ac88757 0x1a6443c8be906ba) (w 0x100c0d98e850dee 0x129c4e2809705ae 0x2a7c4be884914a2 0x43c5698049157a)) (q (w 0xeac57287cb0772 0xe6608781630732 0xf7428b844d195d 0x17441e4ca7d1d12) (w 0x149c2c0839915ce 0xe66024810f157a 0x24f40b087070c3d 0x174c33685170a22))))) (q (q (q (q (w 0x58c319873305ae 0xeac5728049157a 0x34845f54161821e 0x25c16b84030dee) (w 0xee42c084a7138a 0x2af429387cb0e4a 0x27421e9c049021e 0x1cdc16b85d30076)) (q (w 0x58456983d314a2 0x2af429381630b02 0x43c1d58ae50092 0x17440454161801a) (w 0xe640b082d795ce 0x5860878049157a 0xaaa1cccb1719e1 0xeae6b686010a2e))) (q (q (w 0xc3e5728725061d 0x31fa1e9cc711d8d 0x131458d8369110e 0x10e21ecc2ab0d56) (w 0x21dc197814904b2 0x21ac57c8b6d102a 0x29444a8811d10ca 0xf4c20182a307b2)) (q (w 0xedc01a89c51aee 0x16cc18782ab15ce 0x174c4d1897d01fa 0x257a12cc4370ba2) (w 0xeac0f482510716 0x1aac6bb850d04b2 0x174c155830f0a2e 0x10dc2d985cf0ba2)))) (q (q (q (w 0x9664d1897d01fa 0x3fc4151c4a714a1 0x268c56c8049157a 0xe721c5c10f02c2) (w 0xeae68288f51d36 0x152443d81150351 0x29444e287511d0a 0x2b643e58ff10716)) (q (w 0x25f407e8035076e 0x16040248abd04b2 0x43c0b089a30a4e 0x6a41e48ae68353) (w 0x2b942938a9f010a 0x58412c897d0756 0x16040878049157a 0x2fac61184ae8793))) (q (q (w 0x271418784030b8a 0x1f2c1c5807b00e2 0x22c54f8ae70352 0x2b9439285850b1a) (w 0xedc5438ad90756 0x268c4be80fd006a 0x12455e816104b2 0x1261e48581021e)) (q (w 0x562038c5e90a65 0x29f428b839d1966 0x261452f407b9d12 0x25d2087cf290117) (w 0x157c18541618abe 0xc4c0b08d3f0353 0x2e1c523430f9912 0x12041878ab7156a))))))) (q (q (q (q (q (q (w 0x12b451d81371c1a 0x39c40de8cf908fe 0x3cc167810f0116 0xec1618e1708de) (w 0x16042938e1b16c2 0x1243d287431cd2 0x12b412587608117 0x16040458d74821f)) (q (w 0x1ccc090408b801a 0x2dd400f41218462 0x3b0209bc72715b6 0x18246b0424b8786) (w 0xc3e1cb8c66859f 0x259c32a82cf12e9 0x3cc79487591ed2 0xdec2ed85e108de))) (q (q (w 0x26046ba8e1b16c2 0x1604187897712d2 0x22c3a18e690092 0x1660248059001a) (w 0x25f4045cd851579 0xcca02cc059059f 0x21943828b6d02da 0x1cdc4a8811d081a)) (q (w 0x4c20b6c0fd0626 0x182432c876d040a 0x2c5c5c087650e66 0xdee3a687fe861f) (w 0x7ae11381eb14a1 0xd4e2e485cf06a5 0x14221c5c5c51015 0xec29980710656)))) (q (q (q (w 0x3a6c195c00d0a4e 0x2f821e4c0590b02 0x1921ecc00d049a 0x1641e483f383ca) (w 0x1b5a1e4c04914d2 0x1a6418886e71982 0x246c42b878f0a9a 0xf143b28725061e)) (q (w 0x30c437d8142861f 0xfbc0a4838d101e 0x3b141928453022a 0x182426186b90866) (w 0x126458f43ef801a 0x203437d8b810c2e 0x105632c8609101e 0x383400481131915))) (q (q (w 0x52408a81138172 0xc3c3c283ef082a 0x5b45288751049a 0xc243928a8715b2) (w 0x145c26185cf0b66 0x27140db858501fa 0x268c19480810ba6 0x25f42c081eb15ca)) (q (w 0x2b4c32c8ae70e66 0xf2415583471592 0xc3e0248a6900b2 0x386a089c7510225) (w 0xc3c10786eb09b6 0x12453483090b02 0x1641e482ab0a2e 0x1640248a6907e6))))) (q (q (q (q (w 0xc3e02c858100f6 0x15ec10184f5127d 0xcac1a985f91592 0x2b94392897d15a6) (w 0x1ec03289a303d6 0x11cc01443c99d36 0x45c08d80070122 0x203c41d885d0292)) (q (w 0x2b241018afb1fd6 0x17241a9816d02ae 0xf24319832b0b66 0x27140da8ae712aa) (w 0x19403d83291d36 0x268c07e83c503c2 0x2b943928a870b02 0x2a7c187808503d6))) (q (q (w 0x25f402c804914d2 0x1640248a6907e6 0x181c0f282c2800f 0x3a6c24d839d0a2e) (w 0x46e02c80070b02 0x35dc3558f8f01b1 0xe7428b86070136 0x27a0abce9b0936)) (q (w 0x2f7c15f88cf0f12 0x2d0c52d82891a7e 0xec083846f01e6 0x1d0c2938e1b16c2) (w 0x18242c0827114da 0x347348a6314c2 0xcfc04d8191147a 0x29843938157014e)))) (q (q (q (w 0x46c536896914c6 0xe7428b85fd0b66 0x9c44ff8e9b0936 0x160402c80071cd2) (w 0x216c73c40078092 0x16641ce40498e4a 0x39bc01940598b56 0x1c947464033801a)) (q (w 0xb94062409f8772 0x2440a48d97031a 0x397203fc14f00fe 0x3b9c30340c58bc2) (w 0x79c15d8fb71622 0x3f45428e788237 0x34147416d878a 0x6460068c04831b))) (q (q (w 0x2dca138c00d0fc5 0x341e8428f801a 0xb9600683028577 0x34e2181c00d096d) (w 0x344ab430f801a 0xcae0068d528653 0x5a219fc00d1b31 0x345914169801a)) (q (w 0xf460068ec48793 0x3c0a1f7c00d17ed 0x3477f4415801a 0x107e00686d88837) (w 0x38fa211c00d19fd 0x345a14425801a 0x11b600689d0889b 0x392179c00d05e5)))))) (q (q (q (q (q (w 0x3416840e5801a 0x11ee0068cf485a3 0xc9223ec00d1ae9 0x342a04325801a) (w 0x5e60068178891f 0x5f224ac00d1381 0x3427e417d801a 0x12ae0068dc2892f)) (q (w 0xa82257c00d0ce5 0x341bf42a1801a 0x16e006805a86ff 0x42136c00d04d9) (w 0x341404011801a 0x42e006810a8503 0x109a0afc00d02bd 0x341b14427801a))) (q (q (w 0x36006801886c7 0x19200cc11d02d9 0x2be42f78951164a 0x2b94189854d10ae) (w 0x25f41678a6903d6 0x268a25bc2cf05ae 0xb3c53484b707e6 0x52408d8080896f)) (q (w 0x2ce44e281b7031e 0x3f419983110dee 0x20943fa881712fa 0x1e4448d8b17124e) (w 0x1c941e280070eca 0xb3c53481eb15ca 0x8640698276831f 0x83c37542198402)))) (q (q (q (w 0x63a089c1130d5e 0x29441ec89a3049a 0x63e1678a69096e 0xa342548b111c91) (w 0x1e5434c86150c26 0x2db457e8895065e 0x524564880f1026 0x360c08a84810432)) (q (w 0x1c940038c451c32 0x9343a88a9f0612 0xf644d183c501fa 0x7ac57284b714a2) (w 0x20403281b50a4e 0x25f41678a690236 0x120c28384ee851b 0x64c0498c6d02ee))) (q (q (w 0x5cc0ba87a7081e 0x207c5b680771042 0x52440788171022 0x1de1e280fd0e4a) (w 0x1dc08a81130649 0x17e41a984c31592 0xa342d984570556 0x27140da89550102)) (q (w 0x1c0f080650236 0xc244be8a8715b2 0xf644d1824d153e 0x2b943b284b714a2) (w 0x63c1678a6903d6 0x344280830c80ef 0xf4415882b300aa 0x79c17284590832))))) (q (q (q (q (w 0x1dc16b40558a3a 0x644d14077859e 0x1944e281b503ca 0x7ac572897d03c2) (w 0x21452882cf14d2 0x30e200cc97d00ee 0x5fc0c3840f0b8a 0x1e540a88091012a)) (q (w 0x5cc0ba824b0146 0x207c5b68afd104e 0x1c940a4880f101a 0x2463b283c501fa) (w 0x454622845706a5 0x2b64003860f0122 0x2140f58ae5150e 0x643a8897d00ee))) (q (q (w 0x25540da81e1138a 0x1940f289a30236 0x1fa048c2cf14d2 0x1fcc0b981750182) (w 0x217442f8803102a 0x21410184d71fd6 0x3203fc3c501fa 0x2b240488ae7095e)) (q (w 0x7944aa89a300fe 0x19408d89c5036a 0x2a1c56c800703c2 0x29a40f58ae512fa) (w 0x2a7c00c8077059e 0x31bc12c8548801b 0xb3c29388870b3e 0xd4c1d54019801a)))) (q (q (q (w 0x1fe16780778b3e 0x3ff452884a71389 0xb3c56c80071fe2 0x344d183b7006a) (w 0xb3c16b80918e4a 0x1fe03f809395ca 0x21c42cf870719c9 0x24c1678019110e)) (q (w 0x1f2c024401980fe 0x3cc5738a510eca 0xd4c299807b1b06 0x1c29385a1021a) (w 0x2b9400683b9059e 0x1fe00c82cf02f6 0x27a049c17b059d 0x29446dc89930282))) (q (q (w 0x1fd474289c5094e 0x1f2c493888110da 0x168403d8ae719b6 0xee44be82cf000e) (w 0x24c5728095801a 0x6403f8ac90e4e 0x167c12c83aa8033 0x5203fc2cf001a)) (q (w 0x10b414781e9060e 0x5b423589fb14a2 0x19408a859d1622 0x2445738a2500f6) (w 0x268c01a807f15ca 0x2140068437059e 0x364be8a9f0032 0x1c9404a40198126)))))))) (q (q (q (q (q (q (w 0x36006801915ca 0x17d41dd850518d9 0x232c43c83ff02e6 0x24943f78c850fe6) (w 0x663eb81cd076e 0x1fe09381250fc1 0x24611681af04c1 0xfe01f81390171)) (q (w 0x26da049c0cb0605 0x5047774095969e 0x27c1fe804902ca 0xee418987650e6e) (w 0x27e25389bc8093 0x173c1a9859d0739 0x11e44938cda8147 0x3061fe87370772))) (q (q (w 0x32065c4730411 0x94c13b40d18136 0x6a40de410d84de 0x340b081bc8227) (w 0x87c475839c824b 0x4dc6898ce70b52 0x4941cb898112fe 0x3429387431cd2)) (q (w 0x20a092c73b01a2 0x1d943e483b10302 0x1a242af8981003e 0x494392816115b6) (w 0x19f432a81bd0226 0x3222041c0d1001a 0x20c00681bd1e52 0x2b02041c00d19f2)))) (q (q (q (w 0x3a9a089cab5088e 0x79416185f70966 0x49629381e100ca 0x2adc523811312e5) (w 0x19f47348f29024a 0x344006808319f2 0x55a089c9850107 0x3c6c5b041278b3e)) (q (w 0x3ec209bc0f301fa 0x50642f8ea7102a 0x263c1618feb0bee 0x55e4b48137036a) (w 0xc4438d8de50995 0x11bc0838d3f0512 0x55c2d08fc51d36 0x95409389f3026e))) (q (q (w 0x208c101852700ca 0x126c4ff8daf14c2 0x298c042811314be 0x39a40418a5b12d2) (w 0x20e068800d0e86 0x278a030ca7500c1 0x149c6ce8c110016 0x3c9a083ce6902b2)) (q (w 0x128430483130196 0x157c4bb897512ce 0x241432a810701e6 0x208c67c8e711e76) (w 0x20c06887431cd2 0x2ad2065c00d037a 0x4945238ab706de 0x99c7348f3b1e52))))) (q (q (q (q (w 0xb0422488228227 0x49673485d11b12 0x32c092811312e5 0x32e04180d1001a) (w 0x208c062835b13c5 0xf742af8a5e818b 0x149c4118255018a 0x20c0658a5b12d2)) (q (w 0x20e0068e6901a2 0x2e409c855f0129 0x39a411c801100ba 0x342f784370e86) (w 0x1bc3f2405d8106 0x3fc07b887f1076 0x1d945ce8bab19b2 0x1c9c32d8b930772))) (q (q (w 0x2a6454b8aa10406 0x1742af8a6f1536 0x26c4ff8e690fa2 0x20c0e98007001a) (w 0x167c161405d9f9e 0x167c06c409582f6 0x10dc006808f02f6 0x292c25389be8197)) (q (w 0x9543ae40d1956e 0x27e04f8ab481b3 0xdb430d814b16cd 0x182461f867502aa) (w 0x198406c809f0406 0x1fd44698e8501a2 0x248434688811082 0x1f2c66d80c1124e)))) (q (q (q (w 0x32c4f987250772 0x39a4003853b010a 0x27e21b800d0e86 0x2544f983b91ff9) (w 0x6d412a84a7136e 0x2a5c032875d0e4e 0x10dc3a1809f152a 0x1c006809b13fe)) (q (w 0x9f204fc05d0106 0x3faa060c00d0b42 0x269c2fb80fd0282 0x6d44f980c10586) (w 0x21403280950406 0x27c5518ac1159a 0x20c006809b13fe 0x28405c405d80ba))) (q (q (w 0x8e44ad80111a9a 0x10dc3a18e690702 0x3402e89810106 0x395460840118bde) (w 0x257405080f31fb2 0x1d946ae8967173a 0x444bf83b91746 0x39a44bb87430fa2)) (q (w 0x1c9c04d82031302 0x20c4ff805d12ea 0x460068527000e 0x245c2538ffd12b9) (w 0x3040da825512fe 0x25cc032875d012a 0x26c21b87430022 0x1744ba87271302)))))) (w 0x1c006808313fe 0x23 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,118205553811509),(5,100066162565253),(6,136353871233077),(7,1056889),(8,139652406116405),(9,77077507516134642893127732),(10,631424381922875744841203294249),(11,17114521721),(12,93545788319239207583230019348208899059430386728935444),(13,100609676443681),(15,314471832627739589806016340009),(17,1148541614467727495),(18,1365185175439756402694),(19,1121513967912951894),(20,128450877253388956818538501),(21,6752219967892031258649),(22,86869539012633),(23,64986515060305552884154408),(25,4462635249165329691952883770302608),(26,1116978477548445729),(28,1121514516997251124),(29,14765670533),(31,609136020496004184018456404008),(32,8449401510561984184360),(33,4685909879624235917343),(34,93091567993669817861349381),(35,860288142531305496),(36,4259622967804914719529104168099865),(37,38388006850631809420754975),(38,11437526295343385714695),(39,487330542497219261398660118514996592435218),(40,262464748901864310168371920935),(41,130868802688602808906743815),(42,8301904129064732852369),(44,14832746653),(45,9298199450777146523688),(47,519972726879294643526573287307989066514448),(48,140204712870103),(50,15101255840),(51,762647537982202780117746769973),(55,89464348038143194538647559),(56,990907377212645429),(59,139103590686935),(61,140202833838295),(63,14647012062339440762884),(64,1116971880478351369),(65,118205553573941),(67,11363716802699946532884),(68,123155906043937),(69,136354475212825),(70,6457112606110146134056),(71,1835104),(72,63477898634267033798282776829694910472),(73,968387730009636996),(75,1116979577060073505),(76,14093889002892570574913),(77,16711868456),(78,1139518470817554580),(80,968374535332282392),(81,1031448024693031127),(82,86871888109601),(83,138555177050236),(84,9798992004),(88,6247598716748930789887573974392857),(89,62642465764267981188646744037108670486),(91,589390163455932529537902138022883452141572),(93,14362271799),(94,139104932774017),(95,7646782895130054670844387771473973),(98,1148554808607236279),(99,9408852901867776254038),(100,135254359744647),(102,824246153117728854),(105,14429528197),(106,86867257655319),(107,136903559790678),(111,130869245478019521155612691),(112,31133566489222998286213145),(113,1491011),(114,1040457422702567571),(115,4021840619162602684460),(116,127008962699471),(117,123154966519841),(118,100067571884085),(119,16711614504),(120,968361341596360756),(129,20771337599837721755763337266649415684),(130,136904097587406),(131,77078208505920241999790228),(132,10000425012),(133,5172623577999204670755744953442356),(134,574473698252265859756737200168),(135,16711688232),(136,10000310324),(141,9150598488686549147768),(143,123709890871320),(144,51344007465686460214930986561232511001),(146,1148554809278390465),(148,945824880326294207710267711535),(151,74357424376933292430098485),(152,285879038762283172226437646647798217747787434057744428),(154,9187491964739139117108),(159,140204444229684),(161,107599010100150317097590829),(162,8412152194057900466201),(166,106115691372568),(169,1139532215585316888),(172,140203169374423),(173,114852675792889671651434541),(175,9076667382909312073768),(178,1032505466092466417194844479541),(179,4722911477805097984068),(180,8301904129064263073949),(184,1031427681042202664),(188,140202162356383),(189,139103322169501),(190,1148555359906357420),(191,4021840609816753848364),(192,316951037953304099828477124655),(193,1032480380771010924905849700397),(194,33551455035463848864268334),(198,12483674284),(200,106115557081140),(203,8377402724799867251619418779992086),(204,113945095885357028787609607),(207,38388007003782237519675484),(208,38388007003777839204311069),(209,7121298999746991915048),(210,34714232180086052610982115290339210779670706880544),(211,38388007003782237519675452),(213,309521582115032403515944443929),(214,38387859353240412939870237),(215,945894393597824536537905635375),(216,314467903544975822718402609183),(217,316951038064002557775301566489),(220,386578382959305066761281567924922548912145),(222,16711688264),(224,108202698242201285109932073),(226,1013416031312355400),(227,2251609938311388875172779078991902),(229,631424987086797864001653383302),(231,945882908765635709908103430191),(232,8458074321168365905515481684746257),(234,945879886487989155487029649433),(235,269902968788186869195566759985),(236,1139534413735321653),(238,8620910540316525224013882622099503),(240,123709488111775),(245,1139547060267655288),(246,1139547610493518044),(247,9408961002007292469438),(248,1013432525396377759),(249,123709689544864),(250,991329),(251,11879686184),(252,95118829191208),(255,136904835899432),(256,15638241320),(258,316950433490394291414176800813),(261,10773348923201055662084),(262,6004316231099598000573751083728900),(263,15638257704),(264,125352446599192),(265,127008962355240),(266,90718635196456),(267,125905154768936),(268,8449577160845741301800),(269,136901614297128),(270,127008962437172),(272,125905155432500),(273,1148554808607039647),(274,1026915284114505769),(275,139103321989175),(279,6287839163020111044943508718927876),(281,2596462902611752271252137837846553),(285,262474118076930293647676858374),(286,10847144912193109417990),(287,100617059360808),(288,1148541614736146592),(289,1139511322648936488),(290,100616522227752),(291,127005875298344),(292,940927521831035346569444827156),(293,11363757328498583478292),(294,106115288719400),(295,106115287646248),(296,11879456808),(298,864792845494951977),(299,136904768413736),(301,14362288152),(306,101716034101288),(307,17114800357),(308,16912449657),(309,732904028423698311632208052232),(310,472950223541218124266982146088),(311,8560118009300832780328),(312,106115154313268),(313,8560118003803140194344),(314,8560118009300832550952),(315,8560118009300698333224),(317,1806001728584532012),(319,968374534258720808),(320,12483698728),(321,101717106917416),(322,136901613223976),(325,1116998273120780329),(327,140200551833772),(330,1387137825576951828),(332,107598678058756988312461357),(334,257522661627091298389806456873),(336,1148557009710850100),(337,9150598488684267241526),(338,519972726879302066632230407426301267116063),(339,631423777755149879750130040884),(340,139103523578044),(341,9150598493086072537208),(342,34894779011852227190011070858672609295657010184236),(343,948325543421060558501704032309),(346,63144333707500738232306340074820542472),(348,1031448572635545640),(349,139100905914420),(350,8560158545545769582632),(351,31133566403657354145243156),(355,15237542063728671211558),(357,5387052824449145184297),(358,1031446924644360351),(360,12819341489),(361,100063678742553),(362,9076626847213594787892),(364,124828195341077384589451355),(365,869299193969377320),(366,5050864749910926430073468253184024),(367,136904567087156),(371,2596462899286320620911296036208657),(373,114852675792889672658165829),(375,8191345281055680061594),(376,3833774070472906473797053997129790),(377,127557309030589),(378,1130498624762978356),(379,93091752515156500069720089),(380,869298094524981408),(382,309521584181288422752305537053),(383,886403455877005073692398051398),(384,7047475979810050818182),(386,139103053660364),(388,12953460776),(389,16710942744),(391,1148557007630098484),(397,9408947487359112798260),(398,14646976032994075500562),(399,12282388532),(400,12550823988),(401,12013690932),(404,1148539963723669556),(405,828760199649271860),(406,11437553318590417354774),(407,1387141674136010772),(411,127558718431396),(412,101716839276596),(413,139104932773974),(414,103916265185332),(415,109411407282228),(416,846777896962129972),(417,63142589561416007930525431745234239540),(418,828760198978109492),(419,1031448023484866600),(420,846777896022474804),(422,1396149973036613654),(423,62644372528648775822812339073657937951),(425,1031448024693047511),(426,13208422760010325221414),(427,7932955736791659372584),(428,316951037510577737357691641897),(430,1032480683002375739525413904425),(431,8486470652292232568982),(432,1013416027352383512),(433,1148557007630352436),(434,105559961894937),(440,106115288719412),(441,37783396506503285150490665),(442,136901614297140),(443,2596462902913983654076761086853152),(444,14362091606),(445,8523395679382683246727),(446,770062177763965798916230144053),(447,609131485880437457291767218296),(449,123709689569425),(450,15033376793),(451,1116998273120780341),(452,1108012517094187048),(453,21103644603739337658778825546034151455),(455,11437512783995016241174),(456,93696436957034982704324649),(457,1022574140041488761575365337126),(458,2596405942860879737304711298285585),(460,124826313813719212006162494),(461,74357645769419814023585968),(462,14631420108),(463,93091568025197764837515309),(464,8560329705974398378119),(465,139103322218702),(466,1139534413735460918),(469,1139534415682830551),(484,9408979010358151995444),(485,139103321989192),(486,16980295766),(487,103916399468596),(489,76773873955544700342730805),(490,106115557072948),(491,106115556941876),(493,1148555359033942175),(494,9408875429215654789326),(495,5132024103121443125865275728502825),(496,9408947486808954355871),(497,126456051998839),(498,16979828788),(499,90552633044032679757586308832677235061417642263887876),(500,1108009218089869462),(501,117656200593472),(502,285858029665083915074058001847105062935877063497072684),(503,549700692219197856098387468438),(505,123709488111773),(506,14352044306644888551455),(508,1148541610708820031),(514,15089999660526313381934),(516,1108007568553951367),(517,124826313813717558510395439),(520,93997819861729392307134505),(521,309521884346505321572083163165),(522,70126220757663846895968406),(523,108508840411353817052258345),(525,139102986444974),(526,9224385467181551575197),(527,1148557008838598839),(528,123709689569484),(529,139102986289204),(530,990907380098187316),(531,9408979023553499947060),(532,1148544913673560104),(535,124825391183743062674497561),(536,123315119551120690450546719),(537,1071980420131061933),(543,2576175540340363448195508410384416),(546,126458199482470),(549,846779546632224820),(550,968382234062151812),(554,13134969046239419998249),(555,9150598493086475280504),(557,9076816018191838306356),(558,1148541613997547665),(559,1108007568822427783),(560,2576175535806817837663254319800352),(561,21270183525945603092099231982985412630),(562,7646782895130054670844387771531317),(563,11363757329598632009769),(564,9335160511064878801074),(565,1148541614467678398),(566,1040453574142976132),(568,107599010100150317097787465),(570,1459208065542299652),(571,114852675792886372512522293),(573,140202632208556),(574,136904097628375),(575,125358017388676),(581,12027664488512367419398),(582,1044962121573064870),(583,1148541614467506348),(584,14362288153),(585,16644751385),(586,1013416031379775540),(587,7342650915933889019956),(589,136904298946775),(594,1022576255735541137062188507191),(595,123709488029855),(597,140201625485471),(598,16712015912),(602,38085258972469627871150124),(605,13872528070710259417189),(606,69219305189670870863249510),(607,103669226418631032005124134),(608,1148544913673740328),(611,2576175541247426918920890756620310),(614,703177750449056501326776868884),(616,126035128835749417312296977),(619,250085953045702788528489005064),(625,108203214755541699263078479),(628,13208332683068297371689),(633,9335079445721493610551),(637,14362288214),(658,1801492083522560018),(661,14161658060),(662,1108009218089869447),(673,21104030033899525819814915468903825468),(675,122060220711062),(677,626472017155250470437030117429),(695,126035128804232467466305562),(696,8301971695152227655704),(699,4095636603756207259692),(701,1117020816129425449),(708,93998705134287252797775901),(727,123709756276895),(728,1135030266232430748),(731,115457138711704185628008527),(733,21103644603738430964414112925221240876),(774,136904097587335),(776,8376944686985294753913264056713253),(786,128107198849172),(798,9298203973621449850991),(802,14020097521899533074492),(807,8523364137141049639047),(808,13208364209366676987945),(822,1013428127618293917),(827,1135037413527888044),(838,7181353014),(842,314473344264642967556124303385),(843,14020102025498287628341),(849,1639378441399271468),(859,1135037413527748797),(865,1648386740299874350),(875,1144045712428351662),(878,15033376792),(886,702630265440608280),(890,96718751587136349269319728),(893,3416421),(895,103367511454560235886788630),(916,89464237222577361335427080),(928,4095636594410358423596),(935,74356022284786945529905204),(948,869283245211238424),(950,115457138711701986000461855),(958,1144052860663316666),(961,9076667383459068690484),(965,623989487800123290906336002184),(969,14020102025498287898684),(971,792320313167227029815195525141),(981,519972726879294638992658886025393591558188),(984,14093889002892771967038),(993,115457138711705833821421599),(1005,1751936540138848260),(1006,11437553313091718209561),(1008,1787965337157812228),(1010,1823994134176776196),(1011,3318039),(1012,1842008532686258180),(1013,8707908163813708087502),(1014,129659876868988179732037639),(1016,1751958533056086060),(1018,3547445),(1019,9298230997419579277484),(1020,1769972931565568044),(1024,74357129229057802106028178),(1026,3547409),(1027,126941712344346214680379418),(1029,262470492037476332793191841836),(1032,3449113),(1034,3514649),(1035,3547417),(1037,93695551328666361425813529),(1038,262463237744553761983627837444),(1039,3416349),(1040,38365811920806453636391324482660539411576364630033),(1041,16711868600),(1042,3547421),(1043,3383583),(1044,711638564475494424),(1045,855785096552194183),(1046,3547423),(1048,4686036011203080994878),(1055,3481897),(1056,3547433),(1057,2150190453584401461496005454520324),(1058,14499618272979467206722),(1059,1783483730447679532),(1061,1819512527466643500),(1062,1842030525603495980),(1063,1787978535861379090),(1073,11363649245956354228265),(1075,14130777965446639697951),(1078,3547447),(1080,139103322169540),(1087,14905541226988472623148),(1088,3547457),(1089,3252551),(1091,139103322169477),(1092,3318085),(1096,3318087),(1102,14610298737421724516418),(1110,125358687854692),(1111,123709487816852),(1112,125908510998661),(1113,21270224056100978138143382098443239432),(1114,20771337607270500553677534112361201693),(1116,127008962355252),(1117,123709487816756),(1118,80273342496792),(1119,16980566236),(1121,2150173131189928875084353894891550),(1125,3514721),(1129,3449189),(1130,3481957),(1132,31133566412661804285370376),(1134,3449191),(1135,3481959),(1139,127008492937366),(1143,14093884498192089227295),(1145,38388007003775639509983263),(1146,16980386011),(1148,21270224056100978138143378249548439560),(1150,869296436532379672),(1152,314473344264642967556124311583),(1153,2596448046424069770453782051946525),(1155,126034354072493372836585513),(1159,139103322128532),(1164,125352446599209),(1199,1139538264174731440),(1202,963856087936049173),(1206,81922609283096),(1221,127008022913159),(1225,11437553318590417379350),(1230,9298194926832661831741),(1238,10330847735215691055112),(1253,2596462902913688551228468728619046),(1255,139103322169492),(1261,7932955736241568268438),(1262,1031425481684066356),(1270,77078282130749906077515828),(1273,138555176222816),(1274,38690090808141321588875284),(1275,96718788498638893922623505),(1277,140203236450511),(1279,16711983319),(1281,76776087812551869449257115),(1285,2596448046424512667958534558154784),(1287,11602063193991935350354824634216382410221104119837),(1291,11602063207603230047492104238926142863872901759005),(1296,123708816728209),(1298,140202833797270),(1299,314473344264642967556929617951),(1300,1459208065542299657),(1303,136904097587398),(1306,14093884498194371297374),(1307,38388007003775639375847484),(1312,77078356052838589326934068),(1324,1026907584580100126),(1331,9335065929421161644085),(1336,1026920778719633462),(1338,140204712845519),(1341,7647018130938571280943393435738153),(1342,140202833838287),(1344,819741998432395327),(1348,1116972980930379896),(1351,1148557009711014095),(1358,11363649248705133256724),(1379,7708107969703015867665382482886701),(1384,74356059178275094828253334),(1393,63144333707500738232306340074820542502),(1401,124826313813719210395099167),(1404,3383607),(1405,126038633730647414276530217),(1406,3416445),(1407,2150098845719631791801134525636612),(1408,1071984270166614182),(1409,140203706269907),(1413,16846127252),(1414,139104060407956),(1416,1117016417478754424),(1418,302206466937805720125092042900195741319176),(1419,3383679),(1421,139104798736604),(1423,108203214782563847118823494),(1424,4686036011203483729982),(1427,9298167939327006572692),(1428,2596457951153752788629761435336736),(1429,1032480683002389265717458804777),(1430,96718788228420167501291537),(1434,833201119059836952),(1439,93696437024583479221018649),(1442,17114800360),(1443,2629943),(1444,11363739315200122454036),(1445,106393699950458326626205728),(1452,103366442246196),(1456,14765711508),(1458,125358352932996),(1459,2150190453584585897409895756611588),(1460,16979828883),(1462,3416373),(1467,3449209),(1468,846777896961876020),(1469,139103322169532),(1471,9297717512285737893918),(1472,3383655),(1474,314474552304843223513463783446),(1478,17114800312),(1479,140204712927420),(1480,123709756276891),(1482,14698127508),(1484,2596457949942945193948532865024032),(1486,2596457951153752716569418014162964),(1488,2576175539735826751410799137669158),(1490,1121498015665127448),(1491,136903627644980),(1492,316951035850177090650282180640),(1495,2596405940442917354560615908376584),(1504,316951037953259041289128001574),(1505,9664012297),(1507,11363716799950899028004),(1514,11437553318590417379366),(1516,9408974512256620175567),(1517,74355727132364972410175540),(1518,1139534415682314385),(1522,1044961019980455988),(1523,37783433390982034291671069),(1528,316950433342644675346402902038),(1532,138546787590169),(1533,8449622215535994978376),(1534,846777897297674292),(1535,7932955736241568268447),(1541,11363757328498919055401),(1544,1026940575902449812),(1545,828760199582089268),(1546,11437553318590417354790),(1549,945862058041986909469965557822),(1550,96718788498638895331934237),(1551,14093889002891697963059),(1552,11437373174605322436639),(1554,963870386418819095),(1555,42041825384212115527003010472556544053),(1559,1044961022799282309),(1560,314470321470415540720478142508),(1563,1032480683002375749970774368297),(1567,89464237222577360865640473),(1568,1126035161940942995),(1570,135254830145686),(1571,1108009767241474203),(1573,15033098313),(1574,2596403464562838815329111993745430),(1577,21270224085808818997920896526623907860),(1578,14430011540),(1582,93091900341310668878880788),(1585,89464347903039054343880729),(1589,15053034108739421585474),(1591,8412661139305344827445),(1593,117658348609669),(1596,1040455223410835663),(1597,1108009218089869510),(1601,79167588868105),(1603,869295894763405364),(1606,1040455223410417811),(1612,123709957988512),(1614,123709488226464),(1616,11437512784544503373843),(1619,1148524020133584948),(1620,126451958226985),(1621,9335160512714548895894),(1626,15503900744),(1628,136905708339272),(1634,130855843790957),(1637,13245293703768039637030),(1639,1112490274037334068),(1640,255046176052570540550318596104),(1643,13208332683068834390054),(1645,114852638899398225093468220),(1646,1148524020133707828),(1647,1026936177587101844),(1649,16643711001),(1651,2072795),(1652,123709822853153),(1654,1135011021691519029),(1656,115457138711705835902189630),(1657,9297978754048064987190),(1659,1134992872836702269),(1660,16712007895),(1661,136904768676024),(1665,108313439338637),(1667,886400735277397602011667947561),(1668,120960373202996),(1669,139102315061300),(1671,14942159953224739758086),(1678,11806488233050628382752),(1679,17282053248811273806551123588829839368),(1682,113945944534689999508381741),(1684,16912449633),(1686,9150553421901131186296),(1687,115457138711704186634248239),(1689,129757876101316),(1690,115463853331053361089617967),(1691,103365100068916),(1694,89464311009554755215458329),(1696,108203214755541699464142895),(1698,114852675792886372714111036),(1701,107598678076773038438522948),(1707,96718788498638895130607647),(1714,38388006850631809420746777),(1719,140204712501300),(1723,139103322087612),(1726,4259616578594857141790073091914923799635935276),(1729,74961592138865116760277112),(1731,16643792921),(1732,1121520017173307552),(1735,15302025268),(1742,125358419640452),(1743,4686036011203080773682),(1744,314470321433544560674248949791),(1745,792374717153412948367394447385),(1747,140202833338525),(1749,139103724937380),(1751,15436906723),(1754,13134545706772720951337),(1756,11363757335096324431892),(1758,17114833101),(1762,89464348029139843910254597),(1766,130307430326404),(1767,59489565169092874325779411905010057288),(1768,2596462902913688551228468929945641),(1770,123709890871368),(1771,11437274089914821238809),(1773,114852675792889672121196597),(1776,107598678076772488547999780),(1780,126450683011097),(1783,123709823770783),(1788,107603142224867673168977988),(1793,16711983288),(1794,2596462902913688375564443291197465),(1795,125354258882692),(1797,269902968640626434001976442908),(1800,2150098845719558045365482201071620),(1801,140204444524728),(1804,135254830145734),(1805,14765711556),(1806,120958628175924),(1810,13208364209366677250121),(1812,139102986281012),(1816,255046176679795867854066466838),(1817,59488916131983744046680402108340305926),(1818,15975551421770813849608),(1819,140202833731774),(1826,1148548761964232863),(1827,140201625632927),(1831,123709823361169),(1834,1108003719927685270),(1836,2474746160557239841457292339200020),(1837,123709823385745),(1843,14093884498192558989367),(1844,2040039),(1848,16712122597),(1853,93091752515155400356765716),(1856,96718788228421268288020505),(1857,11363739317949035880468),(1858,96718788507646094452449305),(1859,96718788228420168440864793),(1862,314474553190408538990576066592),(1865,9408852908469007302810),(1866,126457864577158),(1868,2596462901098639416655118619377684),(1869,123709823836367),(1871,1139536063272288388),(1874,114852675792889671047356461),(1876,16711606324),(1895,16643792920),(1898,940927521867928835266619785261),(1900,7896071240446439505981),(1903,14765154356),(1904,14362288200),(1910,648557933122297881),(1920,123708816654469),(1924,1139547607807819828),(1927,96718788507646093580116000),(1928,93696436884977388666396697),(1929,136902150111256),(1930,1139536065151516876),(1931,16710697024),(1934,123151141371929),(1936,316951036920110767672687640608),(1938,139104932864184),(1940,16711688375),(1944,85768417058849),(1945,126459139006569),(1947,7708078258839841491549495354630173),(1952,136902150381593),(1953,136902151184436),(1957,10537312308),(1959,8120885272),(1965,15033098265),(1967,16643711000),(1968,6510272536),(1969,15033098264),(1971,89464347903048400192700433),(1972,125908712800453),(1978,794711),(1982,1032518465439336260519233757225),(1984,1144019320927789214),(1987,991319),(1990,1116958685332807721),(1992,108202661339699891323461673),(1995,105558955261977),(1998,139104932896993),(2003,13208945173718608044105),(2005,66527500754968),(2007,648557933122428969),(2012,9076834035889151336582),(2022,1121532105357598745),(2024,139646433157145),(2026,17047486590),(2033,139646433435673),(2035,15101173920),(2045,140202833731744),(2046,314474553190408538990575878175),(2047,314474553190408538988696821789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d449384e30349 0x23243fa86f30ece 0x105c1978b9d10f2 0x18241dc87d7186e) (w 0x2a5c55082030e4e 0x23c2af8a6f1532 0x30442d9808901e6 0x88c062810507ba)) (q (w 0x1954256825500c2 0x33e4411826702b2 0x1c21b8e690a4e 0x17600680110106) (w 0x644ad85ab05b9 0x16cc4b980f30986 0x4141ee8c11073a 0x88c062897f12ba))) (q (q (w 0x564256825500c2 0x149c67c882304ce 0x25e44b584371cd2 0x20c008805d12de) (w 0x2f02003c00d000e 0x280a006c29d0df2 0x1c249401181da 0x382c3c7401992fa)) (q (w 0x1763e5876519b6 0xb9a030c2470829 0x1f94423887f0d7a 0x1ae03580750fc2) (w 0x121433082310019 0x5442b7400d8626 0x172c1c140758b7a 0x572041c6010c0e)))) (q (q (q (w 0x1ddc7498c471882 0x12a044c74b0a52 0x2bec41d404b8376 0x3dd41bc40958e52) (w 0x27cc0ec8360813f 0xcec55840b98bde 0x4845c68ab28183 0x2a4c52e80b1004e)) (q (w 0x39a40038aab1552 0x9e1a580e30032 0x2c652e8f291489 0x64003810f14b9) (w 0x32e003809e818b 0x24b421e8ce91ccd 0x1240b2858110f2 0x1c2c3a28a4507fa))) (q (q (w 0x1d940658aa50eb2 0x3041dc84ad0f96 0x12600380c50032 0x12b40248b451565) (w 0x2c2024c019000e 0x12400c8007004e 0x2acc00f8aa6804f 0xd2c12a8b8d1c06)) (q (w 0x3043928e691552 0x7c200fc0070032 0x14740ef86051fce 0x3a144a589b90163) (w 0x1f2c1ae8879165a 0x1d143ac867d154e 0x3041dc801f148a 0x2a940248027086e))))) (q (q (q (q (w 0x31600380190196 0xbb44a5851d018d 0x3041dc85a1012a 0x647348aa90cc2) (w 0x1bcc2094095800e 0x45c57f8b1f16ce 0x117437389b90d72 0x37840a4851d0d32)) (q (w 0x235440a894b187e 0xba41768b81107e 0x215c42e885f05c2 0x135c0e4849908e6) (w 0x25944cb82bf065e 0x2140628ab3012a 0x2aa45558a730cc2 0x2a9c10187251cd2))) (q (q (w 0x29143a287590cfa 0x10dc06083b9003e 0x640658aa5004e 0x1c5498049000e) (w 0x22fa013c559003f 0x12605387590b3e 0x7c7cb810f0031 0x3167ad801e812b)) (q (w 0x3c443e5876506f9 0x12b402440c78772 0x2a8a024c0c50032 0x1d645a2870b018e) (w 0x156400c8095095a 0x7ca024c049003e 0x16840ed841d1bde 0x3162ac8a42812b)))) (q (q (q (w 0x12b412b8049003e 0x155400f40498032 0x7c464c839c81a3 0x3c5a06ccfe70b5e) (w 0x2a52076c019004e 0x31a089c9f31e4a 0x44c3ae8a430e16 0x10dc12a802701a2)) (q (w 0x6400f804901da 0x44e7348a98818f 0x2a5a08bc019004e 0x290a090caa31c26) (w 0x31c00f812101c2 0x6401381bd04aa 0x362063c1170092 0x146c1ce40e183b6))) (q (q (w 0x2ad406c89bc8243 0x26dc0588948824f 0x2bec43c8e85165a 0x167c54b82a9074e) (w 0x32e454a86550cfa 0x1d140248007017a 0x3b40138019018e 0x39c454b413781a2)) (q (w 0x2a5406c89b68273 0x2cb44db894903be 0x1240478b2b10f2 0x31c3a281390772) (w 0x359409c865b0032 0x4dc4f983b90f96 0x45c01380ed01a2 0x31c3a28049003e)))))) (q (q (q (q (q (w 0x6dc4c740278032 0x145c6ea85fc81a3 0x10b42ec8e4707c2 0x1e0472c41178e8a) (w 0xfd42908317087a 0x1e451488850fb6 0x37840a181490d36 0x235440a887900de)) (q (w 0x217442f8b6d107e 0x6fc39c82bf065e 0x182432d82030e4e 0x28847d7406f8772) (w 0x29f441d839d04c6 0x26542d08b9515f6 0x1bc07980fd028e 0x196c20f89f30772))) (q (q (w 0x35454b87590406 0x12454d8a6f136e 0x45c133811301da 0x1d1401385551546) (w 0x31c00f85591eb6 0x9e4c0801f8032 0xaba024ce070151 0x1be73383b90eca)) (q (w 0x10f203cc01f12dd 0x396c0da81df1052 0x21e441d8f67126e 0x7c4ba820315f6) (w 0xaa41d38007017a 0x167c7ce81ed0caa 0x2e44b480270032 0x7c047801913e6)))) (q (q (q (w 0x16046748b98804f 0xff45d087cb001a 0x8c41dc83130e4a 0x24dc058895c801b) (w 0x20ec4968f6711de 0x19f44ba820306ba 0x19843e587450eb2 0x39a44bb898112ce)) (q (w 0x25a41dc800712e2 0x2c600c801f1e26 0x36f454788f50739 0x391420b8fa68173) (w 0x25c41ed842d0e22 0x2d1432a8007003e 0x2c0c29a40bd8032 0x47c2fb80f30d96))) (q (q (w 0x241c57d832f08de 0x80c5a2865516da 0x7c00c826712ea 0x3565c88e92818f) (w 0x3b64ae876901b1 0x103414e84bf0dfd 0x4ac11887390b86 0x26041338974822f)) (q (w 0x3b409581171c62 0x23c78983130462 0x43c2a884850cc2 0x1c4b88969037a) (w 0x43e00f80190616 0x1c00f8f6312e1 0x4ae7ce84f2822f 0x1bc432853f1325))))) (q (q (q (q (w 0x1d941dc87cb02ca 0x1d64385812b13e6 0x43c003897100f2 0x86c4b385ef1302) (w 0x6425681170ec2 0x34058406f803e 0x2604037810f004e 0x25c473489770e72)) (q (w 0x1c00f80cb011e 0x5f2006c0790032 0x1ca438882e10866 0x12b423784a30a62) (w 0x64006873f0eb2 0x7c4b88551011e 0xa444214027800e 0x1fd4585886302fa))) (q (q (w 0xafc46b80f30202 0x389435c80271b6a 0x20ec46d839d19ae 0x25ac53e8afb0112) (w 0x2f432c89791b5e 0x95405c89f30772 0x25dc08784370eba 0x12b413389751cd2)) (q (w 0x64006873f0eb2 0x1c4b88551011e 0x12d2013c01f12b6 0x10e42098e2505c6) (w 0xa443b1841710f2 0x1eec58180c707e2 0x3fec71b86cb08f6 0x9c08f84e10baa)))) (q (q (q (w 0x25e43d2895b014a 0x2f44ae82030cb2 0x95405c89f30772 0x25dc08784370eba) (w 0x12b413389751cd2 0x64006873f0eb2 0x1c4b88551011e 0x78c0414027803e)) (q (w 0x2bec41d8f67126e 0x80c1dc80270b42 0x1d6405c84ad13e6 0x25c42a88659011e) (w 0x25dc39f810f000e 0x3413389751cd2 0x7c4b7801f0032 0x362ae808e800f))) (q (q (w 0x1c8400787970665 0x46405b4019800e 0x7e43680071326 0x9e4c684a71305) (w 0x14631c80510c75 0x1a037c23f06cd 0x89c4bf4079856a 0x1134655408386c2)) (q (w 0x2263a88871110e 0x2952058c3cd1561 0x193a05bca45002e 0x9bc01783a10e2e) (w 0x83c184824d057a 0xf4c613402f848e 0x2dec2cf888718de 0x129c293808902f6))))))) (q (q (q (q (q (q (w 0x1bac3ba82808173 0x1dc6e68b650f36 0xf34438859f110e 0x5c55840bd8caa) (w 0x1a7432240c795d2 0x11da065c0070786 0x1c8400786971c16 0x5c4e4410f800e)) (q (w 0x5c56041179372 0x167c1d54119954a 0x35142e2810e826f 0x1c8400783b10eda) (w 0x145c210410f800e 0x9c0bd8b7e8283 0x1347088018804f 0xc4c0ee83fd065a))) (q (q (w 0x6607b80ff000e 0x256a07bc563000d 0x3404183f318ba 0x3c3aa89150fea) (w 0x5c4c0872b0e42 0x25c44b4802f12ce 0x3fe00380f712ee 0x441a982ef0739)) (q (w 0x84c08f8347031a 0xe2400680bd0a4e 0x3fc10880e90c16 0xbc3a68007002e) (w 0x3dc4bb897112d2 0x7ec6d5897e8023 0x35dc019895c817b 0x24dc0da80eb0386)))) (q (q (q (w 0x54c0fb82510882 0x123413782b71a6a 0x8a40fd895b0476 0x25fc02683a70752) (w 0x2f545a483871cf6 0xc4c05f83fd13ea 0x25e44b587530696 0x220421b8977041e)) (q (w 0x2c5c48a87f510da 0x3c39087551212 0x3dc00b89810e56 0x1c840434033800e) (w 0x2844ed4087800e 0xccc20180ff8622 0x1c841dc8465008e 0x1c00b898112d6))) (q (q (w 0x320a1c9150fea 0x91c0a1897f0172 0x3c3aa803312ce 0x1cac4bb874d0e42) (w 0x10dc07b80171302 0x311c1774033800e 0x386c1a9818d1ed2 0x149c08f82130173)) (q (w 0x3a43058389001a 0x1d3400380330422 0x4407b897712e2 0x92405e89748067) (w 0x1fd457e8a9d065e 0x1c07b89151216 0xe2405c40bd876a 0x149c074860b023e))))) (q (q (q (q (w 0x2f43aa800d0422 0x3c00880330522 0x1cac4bb874d0e42 0x3dc4b880171302) (w 0x165c20d4011800e 0x182c35283890fd6 0xce3a6820f01d2 0x35142e2804d07cd)) (q (w 0x23cc2068791099e 0x102c1e281010342 0x1943b2895b0ed2 0x1574006808307e6) (w 0x242c484886d15fa 0x1c840078755122a 0x2604395897912d6 0xbc4b38011002e))) (q (q (w 0x3dc4bb897112d2 0x47c29940b9800e 0x844074800d0a4e 0x25dc00380b9017b) (w 0x3dc00880f312e2 0x256c237809c8173 0x81c5e383c10532 0x1bec4bf803312ea)) (q (w 0x24544858d250fea 0x1cac390800f0eaa 0x3dc4b380171302 0x2e405e8007005e) (w 0x1c4b8897712d2 0xbe00880f301ee 0x3dc4b889cf0019 0xce003801101e6)))) (q (q (q (w 0x184451a80db0a49 0xc4458083310d72 0x2574123817f17fe 0xfdc4b384cf04f6) (w 0x73c51b83f10806 0xee423280bf1bb6 0x25ac019897f0eca 0x444bb820f12f2)) (q (w 0x2bf448a87f51102 0x1d544848b171216 0x2604395800f0e42 0xbc07b8971002e) (w 0xe7c37a4033800e 0x2761da80070e42 0x83c4ae80a100c1 0x16cc5ee897e80c3))) (q (q (w 0x24dc1988c1f08ca 0x256c4b981c30526 0x6b40218a270876 0x2744b380610806) (w 0x2c5c0198291076a 0x245448488810fea 0x25ac390800f0eaa 0x5c4c0872b12ee)) (q (w 0x1c01780f712e2 0x25c400880f3017a 0x155c07b8977000e 0x20c0064011800e) (w 0x25a4019c007005f 0x134012404381ee 0x23cc3f48430804b 0x25743c884cf0332)))))) (q (q (q (q (q (w 0x317408081a101f2 0xfcc4ad81e1078a 0x242c3fa8afd001a 0x1c840078755122a) (w 0x1cb432e897912d6 0x10c3b289690022 0x1c4b880171302 0x30c451a404d81ee)) (q (w 0x1e4434d85850862 0x1c390800f0c8a 0x4c2030c3c50eca 0x2e04469852308e2) (w 0x249c48d892101be 0x1c32e800f00c2 0x30c402840b98c12 0x37c26888dd0a46))) (q (q (w 0x2e449a892d125e 0x1824003872d0cba 0xb640dc40b9909a 0xbfc23883671862) (w 0x2e04469822900a2 0x246c490882500a6 0x2ac2438609124e 0x237417f405380da)) (q (w 0x1a6c2c2892f1016 0x14c322879100c2 0x213405c87e5090e 0x1974390800f1096) (w 0xf143b280070e5a 0x5ac24f80c280a7 0x6543c88b1f1a82 0x20b44028afd11ba)))) (q (q (q (w 0x33c449a892d125e 0x3c35e840f015a 0x1c396865d0e42 0xe6a030c3c50eca) (w 0x1b61ce86b70b9e 0x10cc029838d0319 0x12c478086d701e6 0x8644ba806100da)) (q (w 0x2a40da8ced003a 0x256c16d8453126e 0x1544ae81150266 0xd7c29383f31f72) (w 0x1d441ab800d007e 0x1344b38b35029a 0x25a418480430efe 0x44319897912d6))) (q (q (w 0x1c4b880171302 0x306c033401d81ee 0xff400380771e2a 0x2c5c3fa800d0a4e) (w 0x26044c981151212 0x21b407b8971002e 0x3c3908755122a 0x1c008865d0e5a)) (q (w 0x221c097403f803a 0x13600689cf02f6 0x25fc0088633000e 0xfc4b3875101ee) (w 0xfe07b897112fe 0x3cdc6dc8025178d 0x1c39083fd1326 0x17c468e40258772))))) (q (q (q (q (w 0x16dc2c18d7d1016 0x43c15240538eca 0x129c4ae8403035a 0x242458b897912d6) (w 0x376c1dc8a37099e 0x2bf400b89810eca 0x3c39087551216 0x1564b980070e5a)) (q (w 0x133c012896700a6 0x1d941dc8a371bb6 0x2bf458b803f0252 0x2424440886d0fea) (w 0x743aa89151216 0x25e44b58721001e 0x2604008872d0cba 0x3dc0038971002e))) (q (q (w 0x3c6928754803b 0x2b4201fc0070e42 0x14e3a88133064e 0x1c00786090409) (w 0x18410c897480c3 0x5341ab80530152 0x1d9401f8967166a 0x19744b483090086)) (q (w 0x5c4c080110e5a 0xa4407b800712e2 0x18cc026403f803a 0x1fd404e89670ea2) (w 0x1d5448a8881003a 0x1974396800f0e42 0x5c4c0803f0022 0x10e07b8971000e)))) (q (q (q (w 0x9941f782cd0c61 0x2ffc1b4895b047e 0x257405081b502de 0xc4420184430402) (w 0x2b1c34c829712ea 0x9240658ed5008e 0x25fc3b28a37034e 0x2744b387510086)) (q (w 0x242c44087f515fa 0xfc1da8755122a 0x5c4c0801d0522 0x3dc390800f12e2) (w 0x1c008872d0cba 0x25a2008c0070aae 0xe8c1ef401d805e 0x19c46d586a51a66))) (q (q (w 0x273a017c0e90c16 0xbc4ba859f1efa 0x260439587551216 0x3c39080f7002e) (w 0x3400380110cd2 0x3dc003897f007f 0x14e2ae80068087 0x47c03883531889)) (q (w 0x18607b852707e6 0x242c1f986ed06b9 0x5c4c0872b0eaa 0x19a4007872101ee) (w 0x25d2033c0070022 0x18607b806700c2 0x28dc0e783f701cd 0xee42a18ddb06e6)))))))) (q (q (q (q (q (q (q (w 0x149c63c806112d2 0x10c3b2805312e6 0x25e44b589770e9a 0x242c57e89151102) (w 0x1cac3aa8909162e 0x1c8407b80171302 0x1c0088669001e 0x14e2d483048087)) (q (w 0x132019c0f70065 0x25a41c889670ea2 0x2454436897f0066 0x5c4c0872b0eaa) (w 0x44334800f0e42 0x25c40218633000e 0x53c403403381ee 0x2440bf8315080e))) (q (q (w 0x6845e18791099e 0x256c3b481e7078a 0x2ddc1f9806700ca 0x242c57e89151082) (w 0x1d544848b171702 0x19a400787210e56 0x26043b280430022 0x13607b8007002e)) (q (w 0x25a4012805512cd 0xcc2ae800d009a 0x1fd443689790086 0x1d544858afd122a) (w 0x25c400b89810e56 0x19a4007872101ee 0x25c2012c0070022 0x3dc4bf8007007e)))) (q (q (q (w 0x100c11480fe8067 0x10ec12e833107e2 0xe4417483b512ce 0x1fd4420886d1102) (w 0x26043958755122a 0x1c8407b8971002e 0x7f40038669001e 0x25dc00e8011004a)) (q (w 0x7607b80070066 0x40c11e86bb1469 0x1a7c41b895d0862 0x11c3f287e917fe) (w 0xc5c1148ea50f1e 0x1cc03e89670622 0x302c57187650786 0x74125807908ce))) (q (q (w 0x2bf458b802504f2 0x242c48488410fea 0x26043958755122a 0x1c840078971002e) (w 0x19a407b897912d6 0x1c2ab80070022 0xc541d783328023 0x2a9a00ec0070e42)) (q (w 0xe92012cacd002e 0x441b28aa103b2 0xce0038561011e 0x445338c8d136d) (w 0x2dec0bd83a71d0a 0x15840478007001e 0x24544408493000e 0x3c3a9872b0eaa))))) (q (q (q (q (w 0x13ea01fc0070e42 0xfc021cfe3002e 0x1c0198a991542 0x152c7b4403f8022) (w 0x136438874d0c16 0x257c2e9825103d1 0x3c5409b817b00ca 0x13202ac5270caa)) (q (w 0x149c63c80550112 0xcc54c8aa1086e 0xfc0038561011e 0x1584003403f8022) (w 0x4401f8a92809b 0x7a01fc0070ab6 0x1c39087f5008a 0x7e1a580e30626))) (q (q (w 0x1584047802f1231 0xcc00f89150eaa 0x1c840078a9b1546 0x2a640038731002e) (w 0x265200fc011007e 0x246405481ad16d2 0x129c0448887136e 0x440038a431316)) (q (w 0x158404780331532 0x7c01f80070022 0x2a8400380171fc6 0x4465a401f8022) (w 0x7e003801f088a 0xbe52d83cb1529 0x1ea4035804f0291 0x21fc02f80510fce)))) (q (q (q (w 0x1bf43808317035e 0x6b400e8903087a 0x72417b8da31cf6 0x205c44080fd076e) (w 0x2645c089150fea 0x1c843aa8909162e 0x76003800f0e5a 0x23c60d859f0f3d)) (q (w 0x647418115074e 0x220448883fd1326 0x2e0448a87f510da 0x242458b853b0132) (w 0xbc39687210eaa 0x122a00cc007001e 0xce0288e330d76 0x4b42018c1b0f3d))) (q (q (w 0x841d38149022a 0x1fd440b83350666 0x1d544848b17122a 0x1c396800f0e42) (w 0xe00080030a76 0x20cc42588910065 0x6fc01340218ff2 0x401087010006)) (q (w 0x212c3f3859f1702 0x26448a87f5010e 0x1d544848b170a76 0x3c017872d0e42) (w 0xe9c5bd4003800e 0x20bc001820b065e 0x2c5c29d80990fe2 0x1fd401780871212)))))) (q (q (q (q (q (w 0x3c3908755122a 0x9a001c0070e5a 0x23c00182950d2a 0x1c843aa89150fea) (w 0x64003872d001e 0xe017853b003a 0x7607989cf1529 0x1a8c0b340038006)) (q (w 0x3a6c1ce84c308ea 0x4047859f11ea 0x2134010888911da 0x1fd40438a9d1096) (w 0x14ec04c8b81122a 0x1c843aa8909162e 0x1c007802f0e5a 0x64001801d0c12))) (q (q (w 0x6008801f009a 0x373c2e388831189 0x1be43b5863909ce 0x10043d687b10d2a) (w 0x2c5c5c086bd035e 0x3c39087551212 0x14ec00080070e5a 0x7c008804d005e)) (q (w 0x1c2ad8a928003 0x152000c0110002 0x10dc047800380ee 0x4008804d005e) (w 0x662ad83cc8003 0x2a5a000c0070002 0x21c200eca430112 0x1bec047801d08aa)))) (q (q (q (w 0x245443683911216 0x3c390865f0eaa 0x6401780070e5a 0x1345378001000e) (w 0x2a8a000c011003e 0x1c7708019802e 0x2a82000c0110002 0x2a4a000c0010022)) (q (w 0x5c4cb40198032 0xfcc4ca401d934e 0x7844db401f94b6 0x23c549802194b6) (w 0x290a013c04d0022 0x9a019ca5b038a 0x1a013c0070ab6 0x1a6c6a5403f8ab6))) (q (q (w 0xcc54a404585d6 0x10340d5801e809f 0x23c0038a930066 0x9c02680010022) (w 0x9e00b8fe2803f 0x156c003801f07d6 0x22bc4ca401f800e 0xfc07e80f31526)) (q (w 0x146026808f0022 0x171457e8a6f00b9 0x314c43c86890b7e 0x1c840078e850366) (w 0x3bb202fc3b9000e 0x129c5218e990a3a 0x2a4c4db89950cda 0x1c390800f00be))))) (q (q (q (q (w 0x184c156405f8772 0x2db457e832f0492 0x21e426785bf162e 0x314c0d68ffd10ee) (w 0x3c74281b30806 0x1c39583b90e42 0x290a030c1c90eca 0x18454989b7094e)) (q (w 0x29bc02f81c91d32 0x440038721001e 0xfc02883b9009a 0x1340478001003e) (w 0x1c008803f0032 0x1e2c684cc8003 0x6000801112dd 0xe72008c11511cd))) (q (q (w 0x7e7fd8fe70482 0x3da40c6800108b5 0x22e407483890572 0xfe000874d0c16) (w 0x25c44b780770019 0xe12026c2691f0e 0x3b84134804d00ee 0x27ca026c04d0ac6)) (q (w 0x1460268ae51a52 0x2af202fc1111161 0x27fc4be406180ee 0x13454f855f009a) (w 0x27fc028804d00c2 0x184249897c80c3 0x3e74625404d809a 0x14402680c112de)))) (q (q (q (w 0x3e747ad406780c2 0x13403080c100ce 0xbf450b404d80a2 0x25dc7d588bb12b6) (w 0xfc4bc897d12e6 0x3b3c0008971009a 0xd2c071896907fa 0x79c04640518e6e)) (q (w 0x2f94137810d04ee 0xfc100830900ca 0x186000824f042e 0x25f402881f512e6) (w 0x1467af834b12e2 0x19e1df81cd08c1 0x256c53d83bf0a85 0x16cc2ae89731176))) (q (q (w 0x25bc33487551062 0x25e439b834b01c6 0xff4026871d001e 0x25a47c3800112e2) (w 0x1092035c05112fa 0x3a470c8409023e 0x16cc1a789770e9a 0x1b740f0895d11e6)) (q (w 0x1cdc4b786690eaa 0x149c026871d001e 0x25f47c3800112e2 0x30ba028c05100d6) (w 0x96a035c0010442 0x25f40288981002e 0x147c2c2807480a3 0xc8c084834480e3))))))) (q (q (q (q (q (q (w 0x1d61c2805080e7 0x21dc4618af90fb9 0x1aec2c2858d0c6a 0x3a345058e8106ee) (w 0x265467b81c91c0a 0x22ec3b283fd1532 0x2a4c00c8a9b007e 0x3c1a580e30efe)) (q (w 0x17bc398804d0e3a 0x18452d40778002 0x1de1a580771526 0x31142a3833f199d) (w 0x402f40798002 0x1442b1807680bf 0x1d6028855b00ea 0x1de03a808b00a1))) (q (q (w 0x10203ec5891bad 0x4034808104a2 0x1a66c380508083 0x18ac34c88b50f25) (w 0x45408e8c450e12 0x17bc1a580e3009a 0xa6c14f8028810f 0x1fa4020846f01e6)) (q (w 0x8dc70d853307da 0x16142c68c6b0452 0x2e14231834d0b02 0x2c5c57e8ca1010e) (w 0x21dc43c887d15f2 0x10f41bb86bb0d7a 0x1d941fe87cb1c0a 0x149c56c80e30c1e)))) (q (q (q (w 0x85c10083370556 0x29a41df8051006a 0x268c026834b00c2 0x2b4c39d80771176) (w 0x403a8aaf007e 0x3a541798d368053 0x1d240118e191512 0xaac0148ae708d6)) (q (w 0x85c1008337007e 0x2abc03b805f0a4e 0x144671800100ea 0xfe00080728053) (w 0xff440d8a171329 0x2a6c00c8a991176 0x158c2b083850922 0x2454436834b01c6))) (q (q (w 0x1cc438e8ca90eaa 0xb2a020c001001e 0x282c1a98edf08be 0xff467b8dd517f6) (w 0x22ec29380e90e9a 0x158c1c284910032 0x13438e800f0efe 0x19c4305806b0e62)) (q (w 0x10602680410002 0xe1424888bb1329 0x724030c0010ac6 0x22ec54940418082) (w 0x1ae0008995152a 0x156c02880410051 0x131c54c404180a2 0x39405440739952))))) (q (q (q (q (w 0x1d345fd85c908be 0x17c08e807301d2 0x149c02683850042 0x1ce2b18a930032) (w 0x1d662283e90145 0x104014807300a1 0x22a020c0510ab6 0x10402889a31176)) (q (w 0x75c59440738002 0x1bc4275858d0ace 0x37442308f21175e 0x7241fe87cb1752) (w 0x8c41a580e3077e 0x121c3f640778eca 0x83441787db0156 0x20540a480f501f6))) (q (q (w 0x1f74434886b107e 0x27144aa81b5023a 0x38c0f0811b00ca 0x198411880850696) (w 0x2b6403b8a690002 0x21e54f8661010a 0xfc69b844f0515 0x21a441f8d3d03f6)) (q (w 0x7c71b83f1069a 0x3a5400082310696 0x386408a8d2d027a 0x1744512802307ba) (w 0x18cc0438ae70e92 0x1441a5804d0c1e 0x1cc2938a9f0052 0x2abc0348abd00be)))) (q (q (q (w 0xcfc63d40298082 0x2c4425e85330a5a 0xa4569874d18f2 0x2abc2938069157a) (w 0x14467180010082 0x4cc09d88bc8053 0x17c4b3875100ea 0xa44b8896f001a)) (q (w 0xa416980419e9e 0x9cc168882a80a3 0x4122828304de 0x277401f80a90402) (w 0x85c0b8831f0506 0x58c030403f8002 0x289c4db40698082 0x6400d8cf7094e))) (q (q (w 0x1c743bf804f1526 0x15841c28001009a 0x4cc09d80a88033 0x6e3a8807500be) (w 0x14403485630031 0x1042ad80290082 0x14410e803f1952 0xfe4be80198002)) (q (w 0xfc557801b0115 0x338c014801914a2 0x6e4ff8019807e 0x25c2014c2671301) (w 0x24c02c403f8036 0x42938d0901e2 0xa140ff87608083 0x3422027c0010032)))))) (q (q (q (q (q (w 0x2a942d087590e16 0x198403b8997013e 0x99c5498ab3010a 0x2aac026860f0cfa) (w 0x400c8e691552 0xfc00d8a45009e 0x29747a18760807f 0xfc00c867d0036)) (q (w 0x4fc52f401b8002 0x19a01fc0011582 0x168468440518b16 0x2f0c47c40598002) (w 0x3640da81df126e 0x256c1df804b12ba 0x25bc385866100b2 0x3d84047875912ee))) (q (q (w 0x162025c7cb1cd2 0x6478e8e710e16 0x13c33e804b0ab2 0x16600d804d0032) (w 0x33dc1a68b471d01 0x48c2ac8231132a 0x12c02c8de900bf 0x13c734801b0efe)) (q (w 0x19f41fe804d0f96 0xa400c404b8032 0x99c7e840298096 0x6c014804b0032) (w 0x12e57c81968053 0x6a026c02912cd 0xa60268029018a 0x647018f4312d1)))) (q (q (q (w 0x6478b85590002 0x6416f80290036 0x1bf416340198002 0x1f5c5f3843d10ee) (w 0x112a00dc1cd077e 0xd02014c001079e 0x41a2404d8002 0x1660008f42809f)) (q (w 0xf52033c00106e1 0x41a440698002 0x1d60008f4a80e7 0xcf2043c0010211) (w 0x408840898002 0x236000831e8117 0xc82048c0010671 0x45fe40938002))) (q (q (w 0x2760008bda8133 0x642050c0011749 0x464340a38002 0x2e60008cdc8157) (w 0x304a05ec00104e1 0x415d40bf8002 0x30e00082d48183 0x27b2065c0011a15)) (q (w 0x418e40db8002 0x396000878281bf 0xc3a073c0011add 0x46c740e98002) (w 0x3de000832881e3 0xcaa07cc0010289 0x45bc40fd8002 0x4060008e2881ff))))) (q (q (q (q (w 0x3c22081c00107c9 0x419f41098002 0x43e00088fc821b 0xf22088c0011481) (w 0x4211411f8002 0x4be00088ba825b 0x2e9a09dc0011d51 0x45ac413d8002)) (q (w 0x5160008ca68287 0x25b20a3c0010e9d 0x409a414b8002 0x5360008d08826b) (w 0xdd20a7c001054d 0x470e41518002 0x55600083d682a7 0xc6a0abc0010929))) (q (q (w 0x4142415d8002 0x58e000824e82c3 0x125a015c0010055 0x410a41658002) (w 0x5ae000828282cf 0x4fa0b6c00103f1 0x4150413f8002 0x5c600081a282df)) (q (w 0x16a0b9c0010485 0x41a1405b8002 0x42e000810a82eb 0x57a0bbc00104fd) (w 0x401c415f8002 0x5f600082f48073 0x4a0bfc00106c5 0x421340138002)))) (q (q (q (w 0x61e0e183948003 0x55a0c6c8670f85 0xef42bb418f80b2 0x150c4188b21075a) (w 0x1fe03f822e8323 0xff47428b471035 0x6560b181568327 0x2b920cbc737167d)) (q (w 0x332c1aa419993e6 0x68639b89cb0dfa 0x25a2017c02f1541 0x2b4a0d1c97d027a) (w 0x2aba0d2ca63027a 0x46455e40d781ae 0x1406f8d9e8233 0x33c28a8120800b))) (q (q (w 0x1cac39b8a50819f 0x361c767808e81bf 0x3fc0544121811e 0x3fc11241a78286) (w 0x21c04580a88353 0x22c0b3804e8357 0x21c0998146835b 0x5ac0bb81ad0152)) (q (w 0xa2043c751011a 0xa600c80930352 0x69a039c16700e5 0x2343a8817702be) (w 0x22c039409382c6 0x2132039c1430152 0x482099c3c70766 0x6aa0a1c09f0136))))))))) (q (q (q (q (q (q (q (q (w 0x33404e836b048a 0x2a9204ec08d035a 0x26e0a181210136 0x33623e85b10209) (w 0x6429380751b39 0x51e07c896e8287 0x25dc4ad805112cd 0x14607c896912fe)) (q (w 0x26a0afc0191cd2 0x24da0a3c019028e 0xff411880eb072a 0x259c3c587d10cb6) (w 0x2c4b4897512ee 0x26c0908e6901f2 0x34c01b8e550032 0x50c62a8cdf0072))) (q (q (w 0x1d0c03a80cb029a 0x640a381210a4e 0x32e0a8815e806f 0x1d4c046803906fd) (w 0x39a406580510e86 0x6409080f10136 0xec0448e9e8073 0x6429385331c36)) (q (w 0x12745a58a2e80a3 0x237c46581c10902 0x4541a6886910d6 0x1442c080531caa) (w 0x1f4479886090cb6 0x25d44bb83fd0462 0x39a407c80a112d2 0x1d7400c85270e86)))) (q (q (q (w 0x1d0c04d80370072 0x48409e81470242 0x1204208834c806f 0x8c42a48545022a) (w 0x3c8434d8a0e8073 0x2ca423081930342 0x1f2c3b28723077e 0x14611883fd0cb6)) (q (w 0x25c201bc037011d 0xdc552809b01f2 0x30403940378032 0x1ce0b5823f048a) (w 0x25d204dc16101dd 0x2fc11240a18032 0xde7ba8036817f 0x32e00c88ad1591))) (q (q (w 0x2a5a01bc037011d 0x644ba80190ac6 0x273c0448b7a81a7 0x2b24077c82301d7) (w 0x6401b8aa701a6 0x208a08ac0191596 0x224487412182a2 0x4e4383870b0f3e)) (q (w 0x3c942cf89750ab2 0x2b2c08a853b0196 0x266a065c019006e 0x19540428077025e) (w 0x2b0c54b816114c2 0x39a4411813d19f2 0xdc05080d31592 0x6455380cb158a))))) (q (q (q (q (w 0x34c0908ac880ef 0x6455380771492 0x1dc2ad80a080ef 0x21dc60e899a822b) (w 0x49c57c8095036a 0xd34383870b137a 0x15641188139031a 0x2b0c01b85ef0136)) (q (w 0x48c1fe87cb1cd2 0x45456480190142 0x25600c80cb00ee 0x2b2404a813b1491) (w 0x298204ac019022a 0x1dc05080951e82 0x1de00c81151592 0xbc204ac1b51415))) (q (q (w 0x13ec5bd806500aa 0x15600c800f086e 0x1941d386650129 0x3c27d8b7b00aa) (w 0x3c02240958e3e 0x172022c6570e3e 0xbf42df8431080a 0x1a2c41880370bde)) (q (w 0x1d544858afd1642 0x25c202ec00f0e56 0x285c4ad80a1825e 0x1bec57e804500ba) (w 0x2c84485868b0d76 0x17bc32b81810eaa 0x1cac007896b006e 0x1763b283fd0e3e)))) (q (q (q (w 0x644ad821105f9 0x25e410885428197 0x2844ad83bf12d6 0xff404a897f00ba) (w 0x6401b80770e56 0x1d4422680c280bb 0x221c43880eb12ce 0x25fc2cf812d12e2)) (q (w 0x257420180ca812b 0x1cac01b812f094e 0x17404a896712e2 0x114405405d806e) (w 0x13ac2df8191012b 0x240459088311a5e 0x242458b86fb0806 0x56c48a88811a3a))) (q (q (w 0x1c7c3aa890b15fa 0x1dc3b2800f0e56 0x11418c82a48143 0x2840c580b306a2) (w 0x56c37d891510da 0xff43b2890b15fa 0x1d544848b171cce 0x3c39580770e3e)) (q (w 0x32e07780368187 0x24dc5e182ed1629 0x19542e98d8903be 0x39a44bb823119f2) (w 0x3ae04d813b12ce 0x14740f18c9d0ae1 0x149c2d9803881df 0x256c05283bf1e42)))))) (q (q (q (q (q (w 0x1f2c0c3893701de 0x3ac4ae80cb014e 0x259c304823107fa 0x25bc04d89770caa) (w 0x39a43a18cf90276 0xdc02e897112fa 0x374427405d80ee 0x227418c84a506a2)) (q (w 0x182402281830262 0x20c42df85c50eca 0x1bec48a886d081a 0x2c5c5c0890b15fa) (w 0x1cac38f87551212 0x3e040b84045801e 0x1144bb406980d2 0x2c8435c87f7041e))) (q (q (w 0x20c3bf897912d6 0x55c034895d081a 0xdc1a5830902c6 0x6410880190f4a) (w 0x149c07888008197 0x371403f40dd8032 0x227413c822b1a5e 0x1fe2068077030a)) (q (w 0x67c2c6812f12b5 0x3ae38f80370d36 0x17142df804500fd 0x25ac20688f31642) (w 0x2104436876512f2 0x1d544848b17122a 0x3ac007872b0e3e 0x25a404180cb0cca)))) (q (q (q (w 0x1dc02e8971006e 0x1143b48064808b 0x1744b489710bde 0x52c0ba4045806e) (w 0x1d544858afd0a4e 0xd9c33180e500c6 0x2340e28751008e 0x1d940228967021e)) (q (w 0x1cac38f89690106 0x25c403b8037001e 0x1744b881a300ba 0xdc02a8268808b) (w 0xff403b871f0e56 0xba41c78da0808f 0x8cc74281d51e1e 0x22040df811d0d2a))) (q (q (w 0x242458b891510da 0x1dc38f86650eaa 0xff440d800f0e56 0x19943aa891510da) (w 0x3c39580770e3e 0x158c2e989b680ab 0x15401b8bf9026e 0x182023c045008e)) (q (w 0x1a2c06185ef142e 0xff41a580e31642 0x267202ac037008a 0x1542a180b30022) (w 0x20c434585b3025e 0x3c01b87551642 0xff403b871f0e56 0x463bf834b01c6))))) (q (q (q (q (w 0x16cc29984090355 0x1d3463c83771baa 0x1ac7998cf70392 0x443318527025e) (w 0xff4023877f0eca 0x11403b80370bde 0x4600c872b001e 0x26bc023c5d3026d)) (q (w 0x2dec5fc804480ab 0x220401b8e85074e 0x1cac38f8755122a 0x17603b8045001e) (w 0x2dfc02a84a70055 0x11401b805d0bde 0xc134402b8022 0x1dc01b802b0cca))) (q (q (w 0x144234003886e 0x1a546ab80a11a5e 0x2c5c48a8881037e 0x242c57e815b1212) (w 0x3c395871f0eaa 0xb2002c0770eca 0x1401b82d3094e 0xc00880450d1a)) (q (w 0x19940438a708007 0x1dc21b80110006 0x158c01740038032 0xc02280370bde) (w 0x60c04a8740800b 0x16fc16287010632 0x1f740cb868b0b8a 0xd2c071823311e6)))) (q (q (q (w 0x2bf437d891510da 0x1dc38f87551216 0x463b2800f0e56 0xdc00885630041) (w 0x1600280450006 0x2a2008c5ef005d 0x3ccc3a680f10192 0x8a4137827502ce)) (q (w 0x33c449a886d0fba 0x1954395800f081a 0x1ae40088a590032 0x58c18480690fee) (w 0x1e941b28227032a 0x6432a834b006e 0x1432b86630cca 0x16001804500ee))) (q (q (w 0x11401b85630065 0x5a2001c0050006 0x58c0f2815505f2 0x124c02240058612) (w 0x3042001c0030ea6 0x31e40d5803b0b22 0x149c2e9837b08da 0xbec06740118032)) (q (w 0x7a458d80c9016a 0x3046e684dd0356 0x273c2cf80651e2a 0x149c5bd888710e2) (w 0x29a2010c01911ea 0x5ec010402b8212 0xdc21b85ef0332 0xdc2f78199008e))))))) (q (q (q (q (q (q (w 0xac09e81ea8043 0x17bc00181990042 0xcec5574021806e 0xdc2f781990042) (w 0x4bc01b40218006 0x1a74162838a8057 0x38141bb858d0b0a 0x3a34016cb2900fa)) (q (w 0x2fc401589a3077e 0x1144e28097023a 0x1cdc03b87230eca 0xc56c834b01c6) (w 0xbe1fe80210f96 0xddc569858d141d 0xefc0088e8d1c0a 0x62401589a3006a))) (q (q (w 0x1d9401b85ef005e 0xd2c07187370e46 0x1dc022800315b2 0x461fe80210f96) (w 0x1b9c40686b90731 0x3cc6e68b650292 0x149c70d853302a6 0x38d449a402f8032)) (q (w 0x1ae40d68cf11b3a 0x17ec06e86e70e1a 0x1dfc01784570cee 0x103408e87370696) (w 0xdc0328527138a 0x2c5c3da402f8032 0x17f440686b90b66 0x37345b281490dce)))) (q (q (q (w 0x386c299815301e6 0xce00c80370a4e 0x186411a87870371 0x203440f86fb0096) (w 0x3cc0fd8149101e 0x6b40518d9d009a 0x1c3435c86cf0c12 0x31e406e86e715a6)) (q (w 0x115c33b85fb09c2 0xbc01985811622 0x46c03289550102 0x1c8c3b2877f0a4e) (w 0x58c56c80e30e6e 0x1e941a5830900d2 0x268c0db840d023a 0xdc0ca89c5000a))) (q (q (w 0x16cc579402f8032 0x2d940a485fd101a 0x386c299803b01e6 0x6401b8527023a) (w 0x15ec31e8358808f 0x2c442fd8c7915a6 0x2143bf80470b3a 0x6d4293840d153e)) (q (w 0x13600c803700ca 0x1ed405780ad0309 0x209c58b819b1a96 0x203c40685b30df6) (w 0x3cc5b281490bfa 0x386c299803b08de 0x16042c685850f0a 0x1cdc03b87230eca))))) (q (q (q (q (w 0x103408e834b01c6 0x15600c80370a4e 0x10c411581330371 0x2be441087dd0b8a) (w 0x2034408881f09a2 0xd2c0718149101e 0x176206811d010a 0x151c386844f02c9)) (q (w 0x2400580dd00f2 0x31546ce8457007a 0x15402e80f30a66 0x268c4aa81b5009a) (w 0x149c097811b00ca 0x21401b8ad90696 0x271454f8077005e 0x840088a690032))) (q (q (w 0x29a40f08003008a 0x4600180370022 0x3c5c67b83fd087d 0x692017c7370efe) (w 0x5243e5880d085e 0xf608e840d008e 0x26c44df87cb1165 0xb840178085007a)) (q (w 0x1df414386d70dce 0x136c07980910e36 0x17dc1ce8c111c36 0x3742d985cf0bf2) (w 0x1143d2852700ca 0xd2c010877f0006 0x26c411813d0e86 0x39a46d780370936)))) (q (q (q (w 0xbe00c802b0022 0xbc05280d11361 0x4409e80450056 0x26743048038805f) (w 0x1c8c3bf83fd1d1a 0x1bec6fc86e68073 0x341c46c88db05c2 0x31542378039034a)) (q (w 0x13e40868e950b02 0x11f430681050902 0x1cdc39185271c32 0x6d404d87431cd2) (w 0x77c64180371b12 0xbc2e98d8903b6 0x1dc01b80110136 0x460108003008a))) (q (q (w 0x262c2d987ab15a5 0x14cc01d81ab1b06 0x1a7443b8b170a4e 0x10f42c0858d0b0a) (w 0x100c1df8fff1652 0x2a1c39187650f96 0x11442c8806c805f 0x3fc04581531e02)) (q (w 0x2f429380f106fe 0x6dc0178a6900ce 0x2343a8802b1346 0x1dc01b8a51138a) (w 0x843bf8003008a 0x37201cc0190022 0xac67983770b66 0x1ccc3e581bf0806)))))) (q (q (q (q (q (w 0x4ec4d78a4b147a 0xe47348743027a 0x843b2877f008a 0xa8c01b40398022) (w 0x1e442c0847c8077 0x1f2c4fb887915fa 0x28f4679898d1282 0x362409d81db03be)) (q (w 0x174c01d813d0136 0xc01b80110072 0x8439187650efe 0x2fc4016401180ee) (w 0x1d943e583bf1ffe 0x103408e81b70e46 0x2045888032805b 0x69402d86c703ce))) (q (q (w 0x1a43fb8a9f0cb2 0x1dfc3d2830902c6 0x4740db86550eca 0x29440168a69081a) (w 0x2a1c4d189c501be 0x3e3400c803715b2 0x29a47c680928067 0x27140db8033005e)) (q (w 0x16140e3402f9346 0x3a3470283770b1a 0x1f2c01a83bf07fa 0x2b643b280370bde) (w 0x294406f89a3150e 0xd67c681948067 0xd453484a70065 0xdc015802f0312)))) (q (q (q (w 0x843918003008a 0x195467c801100ee 0x26c55740118022 0x393a015c0030022) (w 0x3134176894b0b42 0xdc3e581bf0056 0x4406b8021008a 0x10d2015c40d0006)) (q (w 0x4d417c80ab0052 0x1640f28155000a 0x2914612802b14ba 0xc55780450f4a) (w 0x38400889b9006e 0x440018aaf0276 0x3cc0274005806e 0x205412f814903f6))) (q (q (w 0x1c34434886b107e 0x1d74118881b010a 0x297402c81bd0136 0x30940db840d005a) (w 0x29cc03b80211372 0x291406b87331556 0x1140018aaf0276 0xa60088005132e)) (q (w 0xdc2f781c900a1 0xac0c78a5c8057 0x144cb80290136 0x2aac53980770042) (w 0x2abc09d8a4501ae 0x4401b80450006 0x1432c8a92800b 0xc03b801101ae))))) (q (q (q (q (w 0x164be8f870007 0x160028ce30005 0x13a008c06702ad 0x12010c019017e) (w 0x4a42dd40298136 0x11c45638c151cce 0x24c43b287230f96 0x220443686fb15fa)) (q (w 0x238446d88df014e 0x3e4411883fd0256 0x25dc4bc89670c12 0x14ec03b896f0cce) (w 0x1473480030e6a 0xae0718029006e 0x25bc0d880ed12d1 0xdc00180770bde))) (q (q (w 0xa4002830b0462 0x7a2015c02b12ce 0x175c27f8031019e 0x1b7c295847f1a06) (w 0x2c3429985390d56 0x50404486070bfa 0x339c15481ed0202 0x64792859f0206)) (q (w 0x63407089b6805b 0x39a454c823100be 0x10dc01680a70f96 0x3142ac83fd006e) (w 0xac01480050006 0xc2ac8f168053 0x4ec014802b000a 0x34c5644003800a)))) (q (q (q (w 0x5c4c040058032 0x25f4014c00312e2 0x11a2017cf5f0057 0x5bc3dc839d0222) (w 0x1d24000817f14ea 0x18cc6d784370003 0x2e3c7f1403195ce 0x45c74383a7070a)) (q (w 0xc00780c7016e 0xc01340338ab6 0xe742ef811e804f 0x36f407384ab00a6) (w 0xc0138ab3006b 0xcc2ad8003018e 0xf8c25d89151102 0x1400786570c66))) (q (q (w 0xc45724005805e 0x3a400c8003155e 0x145578ae515ce 0x3a400040058006) (w 0xbc67180048003 0xc021802a800b 0x9e6c3802a801f 0xa045ec806d029d)) (q (w 0x174470c84f90962 0x149c01181ab0e92 0x5741ee81590032 0x1dfc3198daf0a4e) (w 0x9c08c8749000a 0xc0078ae7155e 0x156c7a780058032 0x14671897d000a)))))))) (q (q (q (w 0x3e7c38028800b 0x9e05480db1881 0x1cc3a5828f06cd 0x2340638ab302e6) (w 0x3c2ad800302d6 0xae0028437010e 0x5ac046842b00dd 0x6ac01340318e96)) (q (w 0xfc41b38245004f 0xc407e801d05fa 0x195c3a5809d022e 0x18cc6d780251566) (w 0x6b421b80870e5a 0x64001808d02d6 0x963a58026803b 0x14015855b0039))) (q (w 0x9b404c401d801e 0xd9c02b828f02da 0x3f4012824506d6 0x1d2c0b5808d035a) (w 0x1400e8ae70062 0xc21b86331b5e 0x58032 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1148557008368754880),(1,127),(2,136346354589736),(3,703187724087068322017468194836),(5,100066162565253),(6,15033376841),(7,991256),(8,123708011634847),(9,9408875429215654650040),(10,631424381922875744841203294249),(11,17114521721),(12,229),(13,2535593389368157882680892654403613),(15,140202833739936),(16,828760197904236585),(17,1148541614467727495),(20,8120877080),(22,139104932864192),(23,2031640),(26,17114833055),(31,1121519460974067776),(32,118208171581572),(36,125354258776196),(37,1022574139820154865833218457622),(44,16711688377),(50,15101255840),(51,12953526455),(56,15385147557460805148701),(58,1286293),(61,140202833838295),(70,1499315),(71,1835104),(77,2039848),(79,1753185),(83,138555177050236),(88,14362312790),(92,140200686051478),(93,14362271799),(102,9298280532617031508124),(106,9408852908469007302816),(107,117655798071382),(108,15100805279),(110,1108007568553722014),(120,1867923),(123,140202632290487),(124,1026874047126118425),(131,77078208505920241999790228),(133,631423776611231038910613397637),(137,16710942792),(140,1117015861346697302),(146,1148554809278390465),(151,15101255837),(157,2039991),(159,17114800321),(160,15101280465),(162,140200686051463),(172,140203169374423),(177,12953526312),(188,140202162356383),(190,138000320405637),(213,1220742),(229,631424987086797864001653383302),(232,8458074321168365905515481684746257),(247,9408961002007292469438),(309,732904028423698311632208052232),(384,7047475979810050818182),(422,1396149973036613654),(457,1022574140041488761575365337126),(501,117656200593472),(508,1148541610708820031),(532,1148544913673560104),(565,1148541614467678398),(583,1148541614467506348),(584,14362288153),(585,16644751385),(595,123709488029855),(608,1148544913673740328),(628,13208332683068297371689),(661,14161658060),(786,128107198849172),(808,13208364209366676987945),(865,1648386740299874350),(893,3416421),(1024,74357129229057802106028178),(1034,3514649),(1038,262463237744553761983627837444),(1039,3416349),(1055,3481897),(1058,14499618272979467206722),(1078,3547447),(1132,31133566412661804285370376),(1135,3481959),(1238,10330847735215691055112),(1277,140203236450511),(1298,140202833797270),(1303,136904097587398),(1344,819741998432395327),(1404,3383607),(1416,1117016417478754424),(1427,9298167939327006572692),(1442,17114800360),(1456,14765711508),(1472,3383655),(1505,9664012297),(1544,1026940575902449812),(1552,11437373174605322436639),(1585,89464347903039054343880729),(1593,117658348609669),(1601,79167588868105),(1634,130855843790957),(1640,255046176052570540550318596104),(1649,16643711001),(1659,1134992872836702269),(1660,16712007895),(1661,136904768676024),(1667,886400735277397602011667947561),(1671,14942159953224739758086),(1679,17282053248811273806551123588829839368),(1701,107598678076773038438522948),(1731,16643792921),(1742,125358419640452),(1747,140202833338525),(1751,15436906723),(1770,123709890871368),(1771,11437274089914821238809),(1844,2040039),(1900,7896071240446439505981),(1931,16710697024),(1965,15033098265),(1992,108202661339699891323461673),(2022,1121532105357598745),(2024,139646433157145),(2026,17047486590),(2033,139646433435673),(2035,15101173920),(2045,140202833731744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733475 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x760018fe30051 0x156c012c0031301 0x5c248401d803a 0x3e007801d004f) (w 0x2abc2608d870231 0x140078ad315ce 0xbc6718003005e 0x2c9c0858c10800b)) (q (w 0x56408386251b3a 0x39a44b8852719f6 0x12015c0190e7e 0x7457340058136) (w 0x154c1f5401d8006 0xc002801d002e 0x157c4be402f953e 0x25ba017c02f0aba))) (q (q (w 0xc600e80170926 0x7400b855707d5 0xc60188003000a 0x2a7c0098559155d) (w 0x29a455e81630852 0x74002803112fa 0x3f52002c09b005e 0xc55140138006)) (q (w 0x2a547ad80f8803b 0xbe00c800512de 0x1940f780230601 0x3c45a28527144a) (w 0x14ac06a40318032 0x3fec7f381411baa 0x320c135401f803e 0x343c0034033800a)))) (q (q (q (w 0x23c447b8d4b108a 0xb8c37386c30d32 0x33dc038843905c2 0xcc28e81e3132a) (w 0x194427484890d72 0x20fc46f88771a0e 0x21a457c881f0df6 0x2a040df8c2110ca)) (q (w 0x196c5378a9b136e 0x1c8c521873b0462 0x640028003152e 0xd34164881c800f) (w 0x3ec07a84890726 0x14f40e88af90096 0x20ec41c8d1f11b2 0x2524019899505da))) (q (q (w 0x6d40ef8da71906 0x2a4c091801f000e 0x8c439d87230062 0x44c05386090cb6) (w 0x10dc0138a9f005a 0x29bc54d8a9712de 0x14521802f003a 0x9c54f40078032)) (q (w 0x25bc0038f17003f 0x4ec00f4007803a 0x1e4b7801d000e 0x41c04f401d801a) (w 0x6403a897312fa 0x25fc391801a803f 0x1cec2a889710002 0x39a46d789770462))))) (q (q (q (q (w 0x256c4ae897d07f6 0x7c4ba897312ce 0x600c8005086e 0x5f400481cb145d) (w 0x5e40208cf90bca 0x1d401a89710056 0x264b9855112fa 0x25f404f85e50199)) (q (w 0x401a800912e6 0x60098007003a 0x4006813b12f9 0x155407c4001800e) (w 0x40478019000a 0x25f409f89688003 0x40098007001a 0x362ac83ea8013))) (q (q (w 0x2af200bc003002e 0x2400b855f007e 0xc0008013000e 0x11ac0ce800a8003) (w 0x8c2ce81ab0092 0x149c512807b00ca 0x155c004c01912e2 0x24dc5e18cd08017)) (q (w 0x30844ae80d903be 0x3e4424288e110da 0x25f473489770462 0x24005897512ce) (w 0x140008007004a 0x155c01440098032 0x1c004813b12fa 0xa4092897c8013)))) (q (q (q (w 0xc4b4802507d6 0x155c09f897c8017 0x2401289690016 0x26b2004c001000e) (w 0x17dc4358b61102a 0x27244008dd7023a 0x29547348ad70462 0x1400181b50a4e)) (q (w 0x25642408cd08017 0x2c2e981df145e 0x3f440788ab300ca 0x2b9c7348fcd15ae) (w 0x2b340428a550ac6 0x2e00c8003000a 0x2c2b1813b15cd 0xc0048001000e))) (q (q (w 0x16740ce846a8017 0x1d2403d806501ba 0x3312009ca250ba2 0x1ae44a58d4b0a3a) (w 0x194417082ed0932 0x20fc46f82611a0e 0x375c43288690df6 0x8c432c80bb010a)) (q (w 0x1455380b10e46 0xfe421c40178032 0x20fc5c0887d0ca2 0x252c1768c631072) (w 0x36476c81b503be 0x8c400b89b91b4e 0x35c55380b10cb2 0x140098437148a)))))) (q (q (q (w 0x1c2b185590032 0x5e000800b0012 0x2c4418389fb0029 0x129c03d806503d2) (w 0x1409d812f091e 0x2409d800f0926 0x5c000800b086e 0x3f3402c875c8017)) (q (w 0x1c536856315ce 0x3e001800b0012 0x3c00180130019 0x2c0048001000e) (w 0x174463980208007 0x51407b80110356 0x158c53480670172 0x3c002808d0276))) (q (w 0x1c004800b0006 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h76 h100 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,Z4016,Z897,Z897⟩,Z1562,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z159,Z3619,Z159,Z159⟩,⟨(R u85 Z1062 85),Z4090,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1765,Z2688⟩,⟨⟨Z476,Z3839,Z476,Z476⟩,(R u120 Z1221 120),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z719,(R Z3939 u76 76),Z719,Z719⟩,Z1435,Z2329,Z3160⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,Z4034,Z929,Z929⟩,Z1589,Z2579⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨Z1102,(R Z4112 u100 100),Z1102,Z1102⟩,(R u44 Z1829 44),(R Z2776 u56 56)⟩,⟨⟨Z520,Z3876,Z520,Z520⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R u57 Z2950 57)⟩,⟨⟨Z761,Z3956,Z761,Z761⟩,(R u85 Z1490 85),(R u106 Z2368 106),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z968,Z4052,Z968,Z968⟩,(R Z1631 u28 28),Z2623⟩,⟨⟨Z369,Z3749,Z369,Z369⟩,⟨(R u21 Z1140 21),Z4140,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨Z566,Z3902,Z566,Z566⟩,(R Z1336 u122 122),(R u44 Z2179 44),(R u121 Z3027 121)⟩,⟨⟨Z784,Z3975,Z784,Z784⟩,Z1517,Z2399,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u28 28),Z4071,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 (R u1 Z1672 1) 37),Z2657⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z4160,Z1182,Z1182⟩,Z1958,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z670 u69 69),(R Z3921 u76 76),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1377,(R u44 Z2242 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z813,(R Z3994 u100 100),Z813,Z813⟩,Z1543,Z2425,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4020,Z903,Z903⟩,Z1570,(R u57 Z2490 57)⟩,⟨⟨Z173,Z3639,Z173,Z173⟩,⟨(R u85 Z1068 85),Z4098,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1785,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z495 106),Z3858,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1226 120),Z2022,(R u121 Z2936 121)⟩,⟨⟨Z724,Z3943,Z724,Z724⟩,(R Z1445 u76 76),Z2344,Z3174⟩⟩,⟨⟨⟨Z61,Z3463,Z61,Z61⟩,⟨Z936,(R Z4038 u100 100),Z936,Z936⟩,Z1596,(R Z2588 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3703,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1106 85),Z4126,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1841,(R u120 Z2792 120)⟩,⟨⟨Z530,Z3880,Z530,Z530⟩,Z1282,(R u121 (R u106 Z2096 106) 121),Z2999⟩,⟨⟨Z767,Z3962,Z767,Z767⟩,Z1501,(R u106 Z2372 106),Z3231⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z972,Z4057,Z972,Z972⟩,Z1638,Z2641⟩,⟨⟨Z395,Z3759,Z395,Z395⟩,⟨(R u21 Z1144 21),Z4145,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨⟨(R Z586 u28 28),(R Z3906 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1340 u122 122),(R Z2219 u108 108),(R u121 Z3037 121)⟩,⟨⟨Z789,Z3980,Z789,Z789⟩,Z1527,Z2409,Z3267⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨Z1029,Z4076,Z1029,Z1029⟩,(R u101 (R u65 Z1698 65) 101),Z2667⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R u37 Z1970 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z678,(R Z3925 u76 76),Z678,Z678⟩,Z1390,(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨⟨(R Z824 u76 76),Z4000,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1547,Z2430,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z4025,Z921,Z921⟩,Z1580,Z2548⟩,⟨⟨Z258,Z3649,Z258,Z258⟩,⟨Z1076,Z4102,Z1076,Z1076⟩,Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u106 Z505 106),Z3862,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1235,(R u120 Z2045 120),(R u121 Z2940 121)⟩,⟨⟨Z737,Z3947,Z737,Z737⟩,(R u21 Z1452 21),(R u106 Z2356 106),Z3181⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z945,Z4043,Z945,Z945⟩,Z1600,(R Z2593 u122 122)⟩,⟨⟨(R Z323 u5 5),Z3724,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u85 Z1110 85),Z4131,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1889 101),Z2796⟩,⟨⟨Z551,Z3884,Z551,Z551⟩,(R Z1310 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3003 57)⟩,⟨⟨Z774,Z3966,Z774,Z774⟩,Z1507,Z2379,Z3235⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4062,Z985,Z985⟩,Z1646,Z2645⟩,⟨⟨Z403,Z3776,Z403,Z403⟩,⟨(R u85 Z1157 85),Z4149,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1931,Z2849⟩,⟨⟨Z622,Z3912,Z622,Z622⟩,(R Z1364 u28 28),(R u44 Z2228 44),(R u121 Z3041 121)⟩,⟨⟨Z795,Z3984,Z795,Z795⟩,Z1533,Z2414,Z3274⟩⟩,⟨⟨⟨Z150,Z3593,Z150,Z150⟩,⟨Z1038,(R Z4080 u100 100),Z1038,Z1038⟩,Z1724,(R u120 Z2674 120)⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,(R Z1206 u56 56),(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨Z687,(R Z3930 u76 76),Z687,Z687⟩,Z1421,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4004,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1553,Z2439,Z3334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3441,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4029,Z925,Z925⟩,Z1585,Z2563⟩,⟨⟨Z285,Z3661,Z285,Z285⟩,⟨(R u21 Z1081 21),(R Z4107 u100 100),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u44 Z1820 44),Z2753⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,(R u57 Z1248 57),Z2052,(R u121 Z2944 121)⟩,⟨⟨Z748,Z3952,Z748,Z748⟩,(R u85 Z1481 85),(R u106 Z2362 106),Z3194⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,Z4048,Z957,Z957⟩,(R Z1627 u28 28),Z2615⟩,⟨⟨Z334,Z3729,Z334,Z334⟩,⟨(R u21 Z1130 21),Z4135,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1895 101),Z2806⟩,⟨⟨Z557,Z3896,Z557,Z557⟩,Z1317,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z779,Z3971,Z779,Z779⟩,Z1513,Z2392,Z3257⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,Z4066,Z1001,Z1001⟩,(R Z1657 u128 128),Z2650⟩,⟨⟨(R u1 Z411 1),Z3784,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1168 85),Z4156,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1936 101),(R u120 Z2886 120)⟩,⟨⟨Z648,Z3917,Z648,Z648⟩,Z1368,(R u44 Z2232 44),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z806,Z3988,Z806,Z806⟩,Z1539,Z2418,Z3283⟩⟩,⟨⟨⟨Z155,Z3615,Z155,Z155⟩,⟨(R u21 Z1044 21),Z4086,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u106 Z1756 106),(R u120 Z2680 120)⟩,⟨⟨Z465,Z3825,Z465,Z465⟩,(R u120 Z1217 120),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z705,(R Z3934 u76 76),Z705,Z705⟩,Z1427,(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4012,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1558,Z2470,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4017,Z898,Z898⟩,Z1563,(R Z2485 u128 128)⟩,⟨⟨Z160,Z3620,Z160,Z160⟩,⟨(R u85 Z1064 85),Z4092,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1772,(R u120 Z2691 120)⟩,⟨⟨(R Z481 u42 42),Z3840,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1222,Z2011,(R u57 Z2928 57)⟩,⟨⟨Z720,Z3940,Z720,Z720⟩,Z1438,Z2332,Z3166⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z4035,Z930,Z930⟩,Z1591,Z2580⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨(R u85 Z1103 85),(R Z4113 u100 100),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u44 Z1833 44),(R Z2777 u56 56)⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,(R u121 Z1271 121),(R u57 Z2083 57),(R u57 Z2951 57)⟩,⟨⟨Z762,Z3958,Z762,Z762⟩,(R u85 Z1493 85),Z2369,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,(R Z4053 u100 100),Z969,Z969⟩,(R Z1632 u28 28),Z2626⟩,⟨⟨Z374,Z3752,Z374,Z374⟩,⟨(R u21 Z1141 21),Z4141,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z1905,(R Z2830 u56 56)⟩,⟨⟨(R u44 Z569 44),Z3903,(R u44 Z569 44),(R u44 Z569 44)⟩,(R Z1337 u122 122),Z2196,(R u121 Z3028 121)⟩,⟨⟨Z785,Z3976,Z785,Z785⟩,Z1518,Z2401,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1015 u28 28),Z4072,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 (R u1 Z1677 1) 37),Z2661⟩,⟨⟨(R u65 Z437 65),Z3793,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1187,Z4161,Z1187,Z1187⟩,(R u37 Z1959 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z671,(R Z3922 u76 76),Z671,Z671⟩,Z1384,(R u44 Z2243 44),Z3105⟩,⟨⟨Z818,Z3997,Z818,Z818⟩,Z1544,Z2426,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4021,Z906,Z906⟩,Z1571,(R u121 Z2516 121)⟩,⟨⟨Z179,Z3641,Z179,Z179⟩,⟨(R u85 Z1069 85),Z4099,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1787,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z502,Z3859,Z502,Z502⟩,(R u120 Z1227 120),Z2024,(R u121 Z2937 121)⟩,⟨⟨Z731,Z3944,Z731,Z731⟩,(R Z1446 u76 76),Z2345,Z3175⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z4040,Z941,Z941⟩,Z1597,(R Z2589 u122 122)⟩,⟨⟨Z305,Z3716,Z305,Z305⟩,⟨(R u85 Z1107 85),Z4127,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1873 37),(R u120 Z2793 120)⟩,⟨⟨Z531,Z3881,Z531,Z531⟩,Z1288,(R u121 (R u106 Z2100 106) 121),(R u57 Z3000 57)⟩,⟨⟨Z771,Z3963,Z771,Z771⟩,Z1503,(R u106 Z2373 106),Z3232⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,Z4058,Z979,Z979⟩,Z1640,Z2642⟩,⟨⟨Z400,Z3762,Z400,Z400⟩,⟨(R u21 Z1145 21),Z4146,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1911 37),(R u120 Z2840 120)⟩,⟨⟨Z618,Z3908,Z618,Z618⟩,Z1341,(R Z2220 u108 108),(R u121 Z3038 121)⟩,⟨⟨Z791,Z3981,Z791,Z791⟩,Z1529,Z2411,Z3268⟩⟩,⟨⟨⟨Z146,Z3578,Z146,Z146⟩,⟨Z1035,Z4077,Z1035,Z1035⟩,(R u101 (R u65 Z1703 65) 101),(R Z2668 u56 56)⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1194,(R u37 Z1972 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z680,(R Z3926 u76 76),Z680,Z680⟩,Z1391,(R u37 Z2284 37),(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4001,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1548,Z2432,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z4026,Z922,Z922⟩,Z1582,Z2554⟩,⟨⟨Z261,Z3651,Z261,Z261⟩,⟨(R u21 Z1077 21),(R Z4104 u100 100),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z506 u76 76),Z3863,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1239 57),Z2046,(R u121 Z2941 121)⟩,⟨⟨Z738,Z3948,Z738,Z738⟩,(R u21 Z1462 21),Z2358,Z3182⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z946,Z4044,Z946,Z946⟩,Z1603,Z2594⟩,⟨⟨Z331,Z3725,Z331,Z331⟩,⟨(R u85 Z1111 85),Z4132,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1891 101),Z2797⟩,⟨⟨Z554,Z3885,Z554,Z554⟩,(R Z1311 u28 28),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3010 57)⟩,⟨⟨Z775,Z3967,Z775,Z775⟩,Z1510,Z2382,Z3236⟩⟩,⟨⟨⟨Z113,Z3545,Z113,Z113⟩,⟨Z988,Z4063,Z988,Z988⟩,(R Z1654 u128 128),Z2646⟩,⟨⟨Z404,Z3778,Z404,Z404⟩,⟨(R u85 Z1159 85),Z4151,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1932 101),Z2850⟩,⟨⟨(R Z643 u5 5),Z3913,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1365 u28 28),(R u44 Z2229 44),Z3052⟩,⟨⟨Z796,Z3985,Z796,Z796⟩,Z1536,Z2415,Z3276⟩⟩,⟨⟨⟨Z151,Z3596,Z151,Z151⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,Z1728,Z2675⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,Z1213,(R u101 Z1986 101),(R u57 Z2919 57)⟩,⟨⟨Z694,(R Z3931 u76 76),Z694,Z694⟩,Z1422,(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4007,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1554,(R u44 Z2448 44),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3445,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4031,Z926,Z926⟩,Z1586,Z2565⟩,⟨⟨Z287,Z3663,Z287,Z287⟩,⟨(R u21 Z1083 21),(R Z4108 u100 100),(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1822,Z2770⟩,⟨⟨Z517,Z3873,Z517,Z517⟩,(R u57 Z1251 57),(R u120 Z2053 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z749,Z3953,Z749,Z749⟩,(R u85 Z1482 85),Z2365,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,Z4049,Z959,Z959⟩,(R Z1628 u28 28),Z2616⟩,⟨⟨Z335,Z3732,Z335,Z335⟩,⟨(R u21 Z1131 21),Z4136,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1896 101),Z2823⟩,⟨⟨Z558,Z3897,Z558,Z558⟩,Z1325,Z2170,(R u57 Z3014 57)⟩,⟨⟨Z780,Z3972,Z780,Z780⟩,Z1514,Z2394,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1002,(R Z4067 u100 100),Z1002,Z1002⟩,(R Z1658 u128 128),Z2651⟩,⟨⟨(R u1 Z415 1),Z3786,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1170 85),Z4157,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨⟨Z654,(R Z3918 u76 76),Z654,Z654⟩,Z1373,(R u44 Z2233 44),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z807,Z3991,Z807,Z807⟩,Z1540,Z2420,Z3317⟩⟩,⟨⟨⟨Z156,Z3616,Z156,Z156⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4087,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1757,Z2682⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,(R u120 Z1218 120),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨Z709,(R Z3935 u76 76),Z709,Z709⟩,Z1429,(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨⟨Z883,Z4013,Z883,Z883⟩,Z1559,Z2476,Z3349⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3399,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z4018,Z899,Z899⟩,Z1566,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z161,Z3632,Z161,Z161⟩,⟨(R u85 Z1065 85),Z4093,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1773,(R Z2697 u100 100)⟩,⟨⟨Z491,Z3841,Z491,Z491⟩,(R u120 Z1223 120),Z2016,(R u57 Z2929 57)⟩,⟨⟨Z721,Z3941,Z721,Z721⟩,(R Z1441 u76 76),Z2339,Z3172⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4036,Z932,Z932⟩,Z1592,Z2583⟩,⟨⟨Z293,Z3688,Z293,Z293⟩,⟨(R u85 Z1104 85),Z4124,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u44 Z1835 44),(R u120 Z2790 120)⟩,⟨⟨Z524,Z3878,Z524,Z524⟩,(R u121 Z1274 121),(R Z2086 u42 42),(R u57 Z2953 57)⟩,⟨⟨Z763,Z3959,Z763,Z763⟩,Z1496,Z2370,Z3211⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,Z4055,Z970,Z970⟩,Z1635,Z2630⟩,⟨⟨Z378,Z3753,Z378,Z378⟩,⟨(R u21 Z1142 21),Z4142,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨(R u44 Z574 44),Z3904,(R u44 Z574 44),(R u44 Z574 44)⟩,(R Z1338 u122 122),(R Z2217 u108 108),(R u121 Z3029 121)⟩,⟨⟨Z787,Z3978,Z787,Z787⟩,Z1519,Z2402,Z3263⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,Z4073,Z1017,Z1017⟩,(R u37 (R u1 Z1678 1) 37),Z2662⟩,⟨⟨(R u65 Z440 65),Z3797,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1188,Z4165,Z1188,Z1188⟩,(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨⟨Z672,(R Z3923 u76 76),Z672,Z672⟩,Z1388,(R u44 (R Z2247 u42 42) 44),(R u57 Z3106 57)⟩,⟨⟨Z819,Z3998,Z819,Z819⟩,Z1545,Z2427,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R Z4022 u100 100),Z908,Z908⟩,Z1572,Z2537⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3644,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u85 Z1073 85),Z4100,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z503 106),Z3860,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1228 120),Z2026,(R u121 Z2938 121)⟩,⟨⟨Z735,Z3945,Z735,Z735⟩,Z1447,Z2349,Z3179⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z4041,Z943,Z943⟩,Z1598,(R Z2591 u122 122)⟩,⟨⟨Z308,Z3721,Z308,Z308⟩,⟨(R u85 Z1108 85),Z4128,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1879 37),(R u120 Z2794 120)⟩,⟨⟨Z538,Z3882,Z538,Z538⟩,Z1305,(R u121 Z2102 121),(R u57 Z3001 57)⟩,⟨⟨Z772,Z3964,Z772,Z772⟩,Z1504,(R u106 Z2374 106),Z3233⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,Z4059,Z980,Z980⟩,Z1643,Z2643⟩,⟨⟨Z401,Z3763,Z401,Z401⟩,⟨Z1154,Z4147,Z1154,Z1154⟩,(R u37 Z1912 37),(R u120 Z2841 120)⟩,⟨⟨Z619,Z3909,Z619,Z619⟩,(R Z1362 u28 28),(R Z2221 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z793,Z3982,Z793,Z793⟩,Z1530,Z2412,Z3270⟩⟩,⟨⟨⟨Z148,Z3579,Z148,Z148⟩,⟨Z1036,Z4078,Z1036,Z1036⟩,(R u101 (R u65 Z1704 65) 101),(R Z2672 u56 56)⟩,⟨⟨(R u65 Z449 65),Z3817,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1199,(R u37 Z1974 37),(R u57 Z2914 57)⟩,⟨⟨Z681,(R Z3927 u76 76),Z681,Z681⟩,Z1392,(R u37 Z2287 37),(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4002,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1550,Z2434,Z3330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z923,Z4027,Z923,Z923⟩,Z1583,Z2560⟩,⟨⟨Z262,Z3656,Z262,Z262⟩,⟨(R u21 Z1078 21),(R Z4105 u100 100),(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,(R u57 Z1242 57),(R u120 Z2047 120),(R u121 Z2942 121)⟩,⟨⟨Z745,(R Z3949 u100 100),Z745,Z745⟩,Z1470,Z2359,Z3183⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,Z4045,Z954,Z954⟩,Z1605,Z2601⟩,⟨⟨Z332,Z3726,Z332,Z332⟩,⟨Z1128,Z4133,Z1128,Z1128⟩,(R u101 Z1892 101),Z2798⟩,⟨⟨Z555,Z3886,Z555,Z555⟩,(R Z1312 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z777,Z3968,Z777,Z777⟩,Z1511,Z2385,Z3237⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4064,Z989,Z989⟩,(R Z1655 u128 128),Z2647⟩,⟨⟨Z405,Z3780,Z405,Z405⟩,⟨(R u85 Z1166 85),Z4152,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1933 101),Z2852⟩,⟨⟨Z645,Z3915,Z645,Z645⟩,(R Z1366 u28 28),(R u44 Z2230 44),(R Z3074 u28 28)⟩,⟨⟨Z797,Z3986,Z797,Z797⟩,Z1537,Z2416,Z3277⟩⟩,⟨⟨⟨Z152,Z3613,Z152,Z152⟩,⟨Z1040,Z4084,Z1040,Z1040⟩,(R Z1734 u42 42),Z2677⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,(R u120 Z1215 120),(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨⟨Z697,(R Z3932 u76 76),Z697,Z697⟩,Z1424,(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4008,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1556,Z2459,Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3446,Z35,Z35⟩,⟨Z927,Z4032,Z927,Z927⟩,Z1587,Z2566⟩,⟨⟨Z288,Z3665,Z288,Z288⟩,⟨(R u21 Z1085 21),(R Z4109 u100 100),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u44 Z1823 44),Z2771⟩,⟨⟨Z518,Z3874,Z518,Z518⟩,Z1256,(R u120 Z2057 120),(R u57 Z2947 57)⟩,⟨⟨Z756,Z3954,Z756,Z756⟩,(R u85 Z1487 85),(R u106 Z2366 106),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,Z4050,Z962,Z962⟩,(R Z1629 u28 28),Z2618⟩,⟨⟨Z336,Z3735,Z336,Z336⟩,⟨(R u21 Z1132 21),Z4138,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u101 Z1898 101),Z2824⟩,⟨⟨(R Z559 u76 76),Z3899,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1326,(R u44 Z2172 44),(R u57 Z3015 57)⟩,⟨⟨Z782,Z3973,Z782,Z782⟩,Z1515,Z2395,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1011 u28 28),Z4069,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1659,Z2655⟩,⟨⟨(R u1 Z421 1),Z3787,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u85 Z1171 85),Z4158,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨⟨(R Z665 u69 69),(R Z3919 u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1374,(R u44 Z2240 44),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z811,Z3992,Z811,Z811⟩,Z1541,Z2421,Z3318⟩⟩,⟨⟨⟨Z157,Z3617,Z157,Z157⟩,⟨(R u85 Z1060 85),Z4088,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u106 Z1758 106),(R u120 Z2684 120)⟩,⟨⟨Z471,Z3833,Z471,Z471⟩,Z1219,(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨Z714,(R Z3937 u76 76),Z714,Z714⟩,Z1431,(R u101 Z2322 101),Z3155⟩,⟨⟨Z894,Z4014,Z894,Z894⟩,Z1560,(R (R Z2482 u108 108) u128 128),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3410,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z901,Z4019,Z901,Z901⟩,Z1569,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z163,Z3635,Z163,Z163⟩,⟨(R u85 Z1066 85),Z4097,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1775,Z2700⟩,⟨⟨(R u106 Z492 106),Z3854,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u120 Z1224 120),Z2018,(R u121 Z2935 121)⟩,⟨⟨Z723,Z3942,Z723,Z723⟩,(R Z1443 u76 76),Z2343,Z3173⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z4037,Z934,Z934⟩,Z1595,Z2586⟩,⟨⟨(R Z296 u69 69),Z3701,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1105 85),Z4125,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u44 Z1836 44),(R u120 Z2791 120)⟩,⟨⟨Z529,Z3879,Z529,Z529⟩,(R u121 Z1277 121),(R u121 (R u106 Z2093 106) 121),(R u57 Z2955 57)⟩,⟨⟨Z764,Z3960,Z764,Z764⟩,Z1500,Z2371,Z3220⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z971,Z4056,Z971,Z971⟩,Z1637,Z2639⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨(R u21 Z1143 21),Z4143,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1908 37),(R u120 Z2838 120)⟩,⟨⟨(R u44 Z580 44),Z3905,(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1339 u122 122),(R Z2218 u108 108),(R u121 Z3036 121)⟩,⟨⟨Z788,Z3979,Z788,Z788⟩,Z1520,Z2404,Z3265⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z4074,Z1023,Z1023⟩,(R u101 (R u65 Z1692 65) 101),Z2663⟩,⟨⟨(R u65 Z443 65),Z3810,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1190,Z4166,Z1190,Z1190⟩,(R u37 Z1969 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z677,(R Z3924 u76 76),Z677,Z677⟩,Z1389,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨Z823,Z3999,Z823,Z823⟩,Z1546,Z2428,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,Z4024,Z920,Z920⟩,Z1573,Z2541⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3645,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4101,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1809,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z504 106),Z3861,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1229,Z2029,(R u121 Z2939 121)⟩,⟨⟨Z736,Z3946,Z736,Z736⟩,(R u21 Z1449 21),(R Z2351 u42 42),Z3180⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z944,Z4042,Z944,Z944⟩,Z1599,(R Z2592 u122 122)⟩,⟨⟨Z309,Z3722,Z309,Z309⟩,⟨(R u85 Z1109 85),Z4130,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u120 Z2795 120)⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,(R Z1309 u28 28),(R u121 Z2106 121),(R u57 Z3002 57)⟩,⟨⟨Z773,Z3965,Z773,Z773⟩,Z1506,Z2375,Z3234⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z982,Z4060,Z982,Z982⟩,Z1644,Z2644⟩,⟨⟨Z402,Z3775,Z402,Z402⟩,⟨(R u85 Z1156 85),Z4148,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1913 37),(R u120 Z2842 120)⟩,⟨⟨Z621,Z3911,Z621,Z621⟩,(R Z1363 u28 28),Z2222,(R u121 Z3040 121)⟩,⟨⟨Z794,Z3983,Z794,Z794⟩,Z1532,Z2413,Z3271⟩⟩,⟨⟨⟨Z149,Z3589,Z149,Z149⟩,⟨Z1037,(R Z4079 u100 100),Z1037,Z1037⟩,Z1712,(R Z2673 u56 56)⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1205 u56 56),Z1983,(R u57 Z2915 57)⟩,⟨⟨Z684,(R (R Z3928 u76 76) u100 100),Z684,Z684⟩,Z1393,Z2299,(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4003,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1551,Z2435,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4028,Z924,Z924⟩,Z1584,Z2562⟩,⟨⟨Z284,Z3658,Z284,Z284⟩,⟨(R u21 Z1080 21),(R Z4106 u100 100),(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R Z1815 u100 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,(R u57 Z1245 57),(R u120 Z2051 120),(R u121 Z2943 121)⟩,⟨⟨Z747,Z3951,Z747,Z747⟩,(R u85 Z1475 85),(R u106 Z2361 106),Z3184⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z956,Z4047,Z956,Z956⟩,Z1606,Z2613⟩,⟨⟨Z333,Z3727,Z333,Z333⟩,⟨Z1129,Z4134,Z1129,Z1129⟩,(R u101 Z1894 101),Z2804⟩,⟨⟨Z556,(R Z3895 u76 76),Z556,Z556⟩,(R Z1314 u28 28),(R (R u106 Z2168 106) u122 122),(R u57 Z3012 57)⟩,⟨⟨Z778,(R Z3969 u100 100),Z778,Z778⟩,Z1512,Z2390,Z3253⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z4065,Z990,Z990⟩,(R Z1656 u128 128),Z2649⟩,⟨⟨(R u1 Z408 1),Z3783,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1167 85),Z4153,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1934 101),Z2858⟩,⟨⟨Z647,Z3916,Z647,Z647⟩,Z1367,(R u44 Z2231 44),Z3087⟩,⟨⟨Z805,Z3987,Z805,Z805⟩,Z1538,Z2417,Z3280⟩⟩,⟨⟨⟨Z154,Z3614,Z154,Z154⟩,⟨Z1041,Z4085,Z1041,Z1041⟩,(R u106 Z1755 106),(R u120 Z2678 120)⟩,⟨⟨Z462,Z3824,Z462,Z462⟩,Z1216,(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨Z701,(R Z3933 u76 76),Z701,Z701⟩,Z1425,(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4011,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1557,Z2465,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,Z4033,Z928,Z928⟩,Z1588,Z2567⟩,⟨⟨Z289,Z3668,Z289,Z289⟩,⟨(R u21 Z1086 21),(R Z4111 u100 100),(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u44 Z1827 44),Z2773⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R u57 Z2948 57)⟩,⟨⟨Z757,Z3955,Z757,Z757⟩,(R u85 Z1488 85),(R u106 Z2367 106),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨Z87,Z3512,Z87,Z87⟩,⟨Z967,Z4051,Z967,Z967⟩,Z1630,Z2619⟩,⟨⟨(R Z352 u69 69),Z3742,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1133 21),Z4139,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1901 101),Z2826⟩,⟨⟨(R Z560 u76 76),Z3901,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1328,(R u44 Z2177 44),(R u121 Z3026 121)⟩,⟨⟨Z783,Z3974,Z783,Z783⟩,Z1516,Z2398,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1013 u28 28),Z4070,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2656⟩,⟨⟨Z429,Z3789,Z429,Z429⟩,⟨Z1180,Z4159,Z1180,Z1180⟩,(R u101 Z1939 101),(R u120 Z2898 120)⟩,⟨⟨(R Z669 u69 69),(R Z3920 u76 76),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1375,(R u44 Z2241 44),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z812,(R Z3993 u100 100),Z812,Z812⟩,Z1542,Z2424,Z3319⟩⟩,⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨(R u85 Z1061 85),Z4089,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R Z1761 u100 100),(R u120 Z2686 120)⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,Z1220,(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z718,(R Z3938 u76 76),Z718,Z718⟩,Z1433,Z2325,Z3158⟩,⟨⟨Z896,Z4015,Z896,Z896⟩,Z1561,(R Z2483 u108 108),Z3385⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
