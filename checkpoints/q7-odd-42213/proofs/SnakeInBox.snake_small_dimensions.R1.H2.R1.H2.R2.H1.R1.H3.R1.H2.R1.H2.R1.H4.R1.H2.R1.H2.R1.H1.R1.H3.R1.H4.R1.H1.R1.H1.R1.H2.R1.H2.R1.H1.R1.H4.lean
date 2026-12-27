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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 1441187619047702576) (lf 1062977070777794724)) (node (node (lf 900812293645844612) (lf 3482023) (lf 900812293645844612) (lf 900812293645844612)) (lf 3288703013) (lf 1679555) (lf 16980484269)) (node (node (lf 2080563207) (lf 92369580261406) (lf 2080563207) (lf 2080563207)) (lf 12550856883) (lf 1761491) (lf 16712130743)) (node (node (lf 86441664369572614550765582) (lf 13087703092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1548349) (lf 16980353243) (lf 2072801))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 15301697636) (lf 56628540203047) (lf 56628540203047)) (lf 1728707) (lf 1908841)) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 14027432133) (lf 1958121)) (node (node (lf 963870386419851398) (lf 11274616867) (lf 963870386419851398) (lf 963870386419851398)) (lf 846777897163571348) (lf 6376054855) (lf 8389615675)) (node (node (lf 18144022470673) (lf 123157516910646) (lf 18144022470673) (lf 18144022470673)) (lf 106115557187765) (lf 69825498701855) (lf 3416479))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 138555109113976) (lf 26940786663433) (lf 26940786663433)) (lf 47834057990151) (lf 15638257865)) (node (node (lf 7674638256168252850312) (lf 105562780467216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 14027448519) (lf 811059)) (node (node (lf 120407060603027) (lf 15033720928) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925158) (lf 712777) (lf 114852565098911132447113276)) (node (node (lf 53330676293649) (lf 15772155968) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244535) (lf 122610245099679) (lf 3522841))) (node (node (node (lf 1140924423) (lf 3375461) (lf 1140924423) (lf 1140924423)) (lf 101716168319113) (lf 40136939708425) (lf 893035)) (node (node (lf 3556941843) (lf 100066027552796) (lf 3556941843) (lf 3556941843)) (lf 106114751766673) (lf 14027448521) (lf 8389566565)) (node (node (lf 103914386186381) (lf 105564391079976) (lf 103914386186381) (lf 103914386186381)) (lf 1116998273120780468) (lf 14832853147) (lf 17114783983)) (node (node (lf 417827) (lf 1925315) (lf 417827) (lf 417827)) (lf 106115691405495) (lf 1013431976714698912) (lf 3195179)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 15772336214) (lf 125906229502117) (lf 125906229502117)) (lf 1441187618913386528) (lf 108203214782563847118798886)) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 5838921751) (lf 10603749406) (lf 5838921751) (lf 5838921751)) (lf 1482805) (lf 14430134419) (lf 16577781975)) (node (node (lf 87421577519247) (lf 125356405981236) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860085) (lf 16980386013) (lf 2040001))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 139653278580836) (lf 127005338443943) (lf 127005338443943)) (lf 11953832472922519257092) (lf 66527500755017)) (node (node (lf 783713206245908614) (lf 3359103) (lf 783713206245908614) (lf 783713206245908614)) (lf 4228259887) (lf 15906480325) (lf 1941681)) (node (node (lf 188425) (lf 12214255651) (lf 188425) (lf 188425)) (lf 1499191) (lf 135804653068487) (lf 17114833147)) (node (node (lf 4362346527) (lf 15772074038) (lf 4362346527) (lf 4362346527)) (lf 106115557138605) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3211609) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929636) (lf 113812943986823) (lf 128108608430249)) (node (node (lf 1812111379) (lf 123154966773776) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 16040714439) (lf 2023651)) (node (node (lf 837756402579759250) (lf 15436374118) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076653868811560468630) (lf 991329) (lf 16980353213)) (node (node (lf 106113677910161) (lf 13422362691) (lf 106113677910161) (lf 106113677910161)) (lf 35738356211743) (lf 140202699579551) (lf 3490077))) (node (node (node (lf 2751537157) (lf 3539301) (lf 2751537157) (lf 2751537157)) (lf 8560081976655523119240) (lf 128107132035271) (lf 1941739)) (node (node (lf 29139004465157) (lf 109961632350236) (lf 29139004465157) (lf 29139004465157)) (lf 12953460881) (lf 14027448465) (lf 8523817079)) (node (node (lf 121508719730829) (lf 117659019165736) (lf 121508719730829) (lf 121508719730829)) (lf 4228358203) (lf 14698569883) (lf 2089213)) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 8634112179769926238370) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 125359358771296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7121298999747529801888) (lf 127008828350631)) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 118209782145171) (lf 123155906297886) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785684) (lf 14832672917) (lf 1693419988264583272)) (node (node (lf 7010483411371519295630) (lf 136351522422836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311925) (lf 14832738461) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 138553901154406) (lf 100617059360903) (lf 100617059360903)) (lf 15369576645) (lf 66527500738601)) (node (node (lf 26939175837705) (lf 3473791) (lf 26939175837705) (lf 26939175837705)) (lf 7449468967) (lf 8707854109071898083468) (lf 974965)) (node (node (lf 17044376608787) (lf 1597475) (lf 17044376608787) (lf 17044376608787)) (lf 11437512780695877238806) (lf 999917328870719638) (lf 16846119099)) (node (node (lf 2214830097) (lf 12885450816) (lf 2214830097) (lf 2214830097)) (lf 139101174472861) (lf 123710025195679) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3211615) (lf 13355786375) (lf 13355786375)) (lf 101716168335525) (lf 127008023109831) (lf 136904835899593)) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 16040714383) (lf 2056371)) (node (node (lf 33537051025429) (lf 16643981347) (lf 33537051025429) (lf 33537051025429)) (lf 106115288719529) (lf 6376104027) (lf 14093884496544902529086)) (node (node (lf 123708011454609) (lf 15033172035) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956063) (lf 1843297) (lf 3522847))) (node (node (node (lf 4899282953) (lf 3457383) (lf 4899282953) (lf 4899282953)) (lf 1433773) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 15101206733) (lf 8523800679)) (node (node (lf 8117414157133615939724) (lf 11275165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685107355) (lf 68725718605853) (lf 17114800353)) (node (node (lf 55528357437477) (lf 123158724870216) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 107598678076773038304280612) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 680003) (lf 8781695141208057757862)) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 6241755205) (lf 140203773255855)) (node (node (lf 118209782145159) (lf 15771877406) (lf 118209782145159) (lf 118209782145159)) (lf 101716973740197) (lf 120960373522580) (lf 136905708339384)) (node (node (lf 8191210140627843072142) (lf 12214362166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 33538661785629) (lf 1826911) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 16912449643) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 13758931077) (lf 136904835916005)) (node (node (lf 6493974569610265067656) (lf 86871082516496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 6375989319) (lf 1007735)) (node (node (lf 10404369013426501148690) (lf 13423108168) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107859607) (lf 9076798001593970114710) (lf 14020088513050675347548)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697948) (lf 140202833862863) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 7896134315035445444742) (lf 16712016041)) (node (node (lf 14161240211) (lf 10469269532) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 85837127663781805736280084) (lf 17046683683) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184565) (lf 104576584825608357357961242) (lf 115457101795695841518534718)) (node (node (lf 1008911880453062800) (lf 15435874371) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 69823216672815) (lf 123710025212113) (lf 3424553))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (lf 1925295) (lf 745549) (lf 13429788191944845393964)) (node (node (lf 810733704834072708) (lf 138548935098396) (lf 810733704834072708) (lf 810733704834072708)) (lf 92484965266054652776169490) (lf 14027399313) (lf 7986667575)) (node (node (lf 52229017165847) (lf 139649252048936) (lf 52229017165847) (lf 52229017165847)) (lf 16845889723) (lf 68725718491165) (lf 17114603713)) (node (node (lf 55528894275589) (lf 15772221512) (lf 55528894275589) (lf 55528894275589)) (lf 9371810785588751483038) (lf 128108474179749) (lf 3506485))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702560) (lf 1892455)) (node (node (lf 15944059559941) (lf 3359091) (lf 15944059559941) (lf 15944059559941)) (lf 4094042157) (lf 1794253) (lf 15906480301)) (node (node (lf 3691241495) (lf 98966650126366) (lf 3691241495) (lf 3691241495)) (lf 12282388627) (lf 1794259) (lf 17114783975)) (node (node (lf 88521357615255) (lf 109963242962996) (lf 88521357615255) (lf 88521357615255)) (lf 35738222026805) (lf 14832853149) (lf 2072769))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137479) (lf 15772450916) (lf 56628540137479) (lf 56628540137479)) (lf 1859779) (lf 66527500755045)) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488437388) (lf 14832771277) (lf 1958097)) (node (node (lf 2214780949) (lf 11275624488) (lf 2214780949) (lf 2214780949)) (lf 828761849185206420) (lf 6376054807) (lf 8523833435)) (node (node (lf 35736342749213) (lf 125356540198966) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187741) (lf 69825364451415) (lf 3449251))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128487) (lf 139654620758136) (lf 57727649128487) (lf 57727649128487)) (lf 98530627489893313900199942) (lf 15638257833)) (node (node (lf 7674638256168252833928) (lf 13087408144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 14966989007) (lf 679987)) (node (node (lf 102815008776339) (lf 15301640227) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651925142) (lf 991319) (lf 14020088509751603462204)) (node (node (lf 88521357631633) (lf 136352327729216) (lf 88521357631633) (lf 88521357631633)) (lf 35738356244511) (lf 140202699612319) (lf 3277083))) (node (node (node (lf 2751537159) (lf 3391845) (lf 2751537159) (lf 2751537159)) (lf 101716705222793) (lf 114912455614661) (lf 909419)) (node (node (lf 1946329093) (lf 105563585773596) (lf 1946329093) (lf 1946329093)) (lf 11879686289) (lf 114912858284177) (lf 8389566517)) (node (node (lf 121506572230797) (lf 11274838056) (lf 121506572230797) (lf 121506572230797)) (lf 1116994424628740264) (lf 14967070931) (lf 17114718431)) (node (node (lf 811043) (lf 16643981379) (lf 811043) (lf 811043)) (lf 106115691372719) (lf 1859683) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 136353804124246) (lf 125906229436549) (lf 125906229436549)) (lf 12953575601) (lf 108203214755541699262988326)) (node (node (lf 86321394720901) (lf 3375481) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 1925327) (lf 1957999)) (node (node (lf 47832447049751) (lf 13087522846) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834773) (lf 14698569875) (lf 16577781943)) (node (node (lf 105014032031895) (lf 126455917625396) (lf 105014032031895) (lf 105014032031895)) (lf 68723570860061) (lf 15101304989) (lf 16711950529))) (node (node (node (lf 78582687194285503361908741) (lf 3342663) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 100616656707719) (lf 15435915366) (lf 100616656707719) (lf 100616656707719)) (lf 13758963909) (lf 66527500754985)) (node (node (lf 927837190414786694) (lf 3383707) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719375) (lf 13758931085) (lf 1908913)) (node (node (lf 270357) (lf 12215148598) (lf 270357) (lf 270357)) (lf 11437260579116744491030) (lf 122609976533143) (lf 16980599003)) (node (node (lf 6509830175) (lf 136351656640566) (lf 6509830175) (lf 6509830175)) (lf 106115557138589) (lf 69825364353055) (lf 3383707))) (node (node (node (lf 4764917767) (lf 3293529) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 127008023060679) (lf 16712016101)) (node (node (lf 5570207763) (lf 125353990062096) (lf 5570207763) (lf 5570207763)) (lf 26941189333009) (lf 13893165199) (lf 2023635)) (node (node (lf 981871590655615122) (lf 1925155) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 991305) (lf 1139548160517701820)) (node (node (lf 123705863954577) (lf 13423370312) (lf 123705863954577) (lf 123705863954577)) (lf 69823350956087) (lf 140202699514015) (lf 3522845))) (node (node (node (lf 4899020805) (lf 3359079) (lf 4899020805) (lf 4899020805)) (lf 8560118005452542083208) (lf 114912455614601) (lf 1958123)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 123709085556937) (lf 8121147495)) (node (node (lf 6936696433977169445004) (lf 123156577386536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124083) (lf 9224371956933029675162) (lf 17114833121)) (node (node (lf 1859747) (lf 17046683715) (lf 1859747) (lf 1859747)) (lf 140200551866551) (lf 1876069) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 126458870415456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 5436448837) (lf 17114718439)) (node (node (lf 100615985488007) (lf 125354929586206) (lf 100615985488007) (lf 100615985488007)) (lf 11363716796102272647188) (lf 14765670596) (lf 16712130793)) (node (node (lf 8191075032088930599054) (lf 138550545711156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221912093) (lf 16980353181) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3260747) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 13490495621) (lf 57731139051561)) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449600047) (lf 1695823) (lf 1007733)) (node (node (lf 32437673631771) (lf 1335363) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503480342) (lf 1108007568553951382) (lf 9372081034554964132026)) (node (node (lf 4362346525) (lf 13087801408) (lf 4362346525) (lf 4362346525)) (lf 103915996946589) (lf 123710025162959) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3244383) (lf 10134610055) (lf 10134610055)) (lf 92919941079177) (lf 118211393151111) (lf 136904835899561)) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (lf 11215841098488869093392) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 51131384569883) (lf 16644333688) (lf 51131384569883) (lf 51131384569883)) (lf 136902151184567) (lf 6241869851) (lf 14093884496544902398014)) (node (node (lf 864779649745649808) (lf 15033983072) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823216705591) (lf 6510338141) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3539303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 1044945627757707400) (lf 68726792429645)) (node (node (lf 10537312389) (lf 10469859356) (lf 10537312389) (lf 10537312389)) (lf 3557187603) (lf 14027432081) (lf 8523800663)) (node (node (lf 8117414155484147122316) (lf 15771959336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845873339) (lf 68725987057741) (lf 17114800321)) (node (node (lf 55528894308389) (lf 125357748158536) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 107598678058756990325784612) (lf 3391797)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 30239321546759) (lf 138553498501216) (lf 30239321546759) (lf 30239321546759)) (lf 811075) (lf 9076843046387410583718)) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (lf 15906218149) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 819742003734659206) (lf 136350046027806) (lf 819742003734659206) (lf 819742003734659206)) (lf 101716973740181) (lf 14765555860) (lf 2056315)) (node (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570810925) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 16913358972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369543813) (lf 128108608659657)) (node (node (lf 7674566190327676371080) (lf 9663963152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 7449731143) (lf 974899)) (node (node (lf 87421711769747) (lf 14362001443) (lf 87421711769747) (lf 87421711769747)) (lf 135802102669463) (lf 8120967255) (lf 14020088513050675347516)) (node (node (lf 4362346513) (lf 125357211287616) (lf 4362346513) (lf 4362346513)) (lf 9298023808194401632412) (lf 123710025097375) (lf 3408153))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (lf 101716168335497) (lf 8486430125394151096454) (lf 15638012073)) (node (node (lf 7748434236364146507923) (lf 10940022812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702673) (lf 12396644407632502292552) (lf 8389599349)) (node (node (lf 85837127663781805736230924) (lf 17046986878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614280873) (lf 14967087323) (lf 17114816751)) (node (node (lf 1335331) (lf 15436636262) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 15101321437) (lf 3457321))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 110512261111941) (lf 110512261111941)) (lf 1532067) (lf 745551) (lf 16980484325)) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 15101206673) (lf 17114800375)) (node (node (lf 34636696870935) (lf 100067638165556) (lf 34636696870935) (lf 34636696870935)) (lf 12550824091) (lf 12839366271999406604316) (lf 2072825)) (node (node (lf 88255274414894044026257412) (lf 136352864600136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1581121) (lf 1062977070778040516) (lf 3522869))))) (node (node (node (node (node (lf 286727) (lf 3506487) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 126458199326806) (lf 125905424130181) (lf 125905424130181)) (lf 11806208975238779502624) (lf 61029942616103)) (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 3288702989) (lf 1925325) (lf 139104127590605)) (node (node (lf 3691175943) (lf 100066161770526) (lf 3691175943) (lf 3691175943)) (lf 12550824083) (lf 1728659) (lf 17114783959)) (node (node (lf 122606352326807) (lf 117659824472116) (lf 122606352326807) (lf 122606352326807)) (lf 35738222026781) (lf 139103053766813) (lf 16980385985))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 136354743648356) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 57731273498697)) (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 15906513101) (lf 1958065)) (node (node (lf 188437) (lf 12080021539) (lf 188437) (lf 188437)) (lf 846776247694688404) (lf 52232641372183) (lf 8523833403)) (node (node (lf 53328528793629) (lf 126456051843126) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665309) (lf 69825364451359) (lf 3457285))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 139654889193596) (lf 57727649128485) (lf 57727649128485)) (lf 118211393167559) (lf 136904835915977)) (node (node (lf 1204243) (lf 109960827043856) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 16040730831) (lf 111830139851395718072385586)) (node (node (lf 120407194820755) (lf 15302156388) (lf 120407194820755) (lf 120407194820755)) (lf 9076626847213796245654) (lf 8120967241) (lf 16980599005)) (node (node (lf 106113677910173) (lf 138551351017536) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956091) (lf 140202699579599) (lf 3293467))) (node (node (node (lf 4899020807) (lf 3424613) (lf 4899020807) (lf 4899020807)) (lf 6789194545579406164104) (lf 128106595147973) (lf 876643)) (node (node (lf 3557007381) (lf 10469531676) (lf 3557007381) (lf 3557007381)) (lf 12953460905) (lf 15101206735) (lf 7852564533)) (node (node (lf 121508719730843) (lf 13087604776) (lf 121508719730843) (lf 121508719730843)) (lf 1116998273120780456) (lf 16846151899) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (lf 106115691372703) (lf 6913040483) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 138552827412566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953559217) (lf 108203214782563297027211302)) (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (lf 7315365933) (lf 1794243) (lf 69826438291535)) (node (node (lf 100615985488019) (lf 109961766567966) (lf 100615985488019) (lf 100615985488019)) (lf 11363464594523139899412) (lf 14832787653) (lf 16577650871)) (node (node (lf 122606218076311) (lf 12080472116) (lf 122606218076311) (lf 122606218076311)) (lf 35738221977645) (lf 123709890863261) (lf 1843393))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 15772467302) (lf 127005875314855) (lf 127005875314855)) (lf 125907840344261) (lf 57731273269289)) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 15906611405) (lf 1712305)) (node (node (lf 1261025489326342152) (lf 12885426211) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 11437512784544503578662) (lf 135804653068439) (lf 17114816731)) (node (node (lf 35736342749201) (lf 138550679928886) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472885) (lf 105784551419033653416149022) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929608) (lf 118210990497927) (lf 15638241481)) (node (node (lf 10134659219) (lf 9664552976) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 16040845519) (lf 2023603)) (node (node (lf 981886983952621714) (lf 1335403) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 1549304248956272712) (lf 2089087)) (node (node (lf 123708011454623) (lf 14362001475) (lf 123708011454623) (lf 123708011454623)) (lf 35738356146207) (lf 9371954918371161194702) (lf 3359007))) (node (node (node (lf 2751602697) (lf 3408231) (lf 2751602697) (lf 2751602697)) (lf 8560118009301034123400) (lf 1044949476249747652) (lf 1925347)) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (lf 1466419) (lf 14027432137) (lf 8121147479)) (node (node (lf 8117288054694580748428) (lf 125355600674856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228341787) (lf 1810525) (lf 17114833089)) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 59930430971941) (lf 3211569)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 15033262176) (lf 1368103) (lf 1368103)) (lf 565315) (lf 9076870068535266394310)) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 7315529805) (lf 16040911055)) (node (node (lf 118208171532423) (lf 126454441230366) (lf 118208171532423) (lf 118208171532423)) (lf 93091568025196665124454420) (lf 14765670548) (lf 16712130745)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 139103053652125) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 16643981419) (lf 127005875298439) (lf 127005875298439)) (lf 125907571875973) (lf 66527500509225)) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468943) (lf 7449747535) (lf 958547)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 93696104730988573316399126) (lf 1108003719927611542) (lf 2072701)) (node (node (lf 6509830173) (lf 109964048269376) (lf 6509830173) (lf 6509830173)) (lf 139100905971869) (lf 140202833862871) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (lf 128104447402149) (lf 127007486173319) (lf 128108474212521)) (node (node (lf 10403111059) (lf 139647641436176) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 1712209) (lf 1859763)) (node (node (lf 51131384602653) (lf 16912449571) (lf 51131384602653) (lf 51131384602653)) (lf 136901614297257) (lf 6376087635) (lf 14093884496544365527102)) (node (node (lf 1008911880453079196) (lf 15301640259) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823216705567) (lf 6510321697) (lf 3375401))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 1044949476249747592) (lf 68726792429613)) (node (node (lf 12147990677) (lf 15771861020) (lf 12147990677) (lf 12147990677)) (lf 3959873587) (lf 15101206729) (lf 8523800631)) (node (node (lf 8117414157133615890572) (lf 136350717116456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819325107) (lf 53332555702301) (lf 2089185)) (node (node (lf 55528088969221) (lf 126457259802696) (lf 55528088969221) (lf 55528088969221)) (lf 140200551768223) (lf 107598678076771388835266596) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3227973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 139653010145376) (lf 56628540153895) (lf 56628540153895)) (lf 1614019) (lf 9076870068535266164902)) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (lf 12684992653) (lf 7315628109) (lf 1958125)) (node (node (lf 963870386419851410) (lf 138549069316126) (lf 963870386419851410) (lf 963870386419851410)) (lf 101716973625493) (lf 1761367) (lf 8523849851)) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 69825498701911) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3293521) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 17046683755) (lf 1384489) (lf 1384489)) (lf 8412634141899923931268) (lf 128108608659625)) (node (node (lf 7674638247921714299016) (lf 10939924496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 7449862223) (lf 1007715)) (node (node (lf 102815008792731) (lf 14362632278) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 794711) (lf 14020088513050675216444)) (node (node (lf 6509830161) (lf 126456722931776) (lf 6509830161) (lf 6509830161)) (lf 9298023808193998979228) (lf 140202833862815) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (lf 101716705222821) (lf 8486466157489704943750) (lf 136904835670185)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 12396576851988690042896) (lf 8121131109)) (node (node (lf 88521223397525) (lf 98967321215016) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184553) (lf 14832853203) (lf 17114816735)) (node (node (lf 303139) (lf 1925187) (lf 303139) (lf 303139)) (lf 69823216607263) (lf 15101321425) (lf 3522857))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 1925307) (lf 12175328519692063703106) (lf 15906676941)) (node (node (lf 2080563219) (lf 10603487262) (lf 2080563219) (lf 2080563219)) (lf 12550840499) (lf 6107586579) (lf 16712130791)) (node (node (lf 86441664234464075638292494) (lf 105565196386356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 16845856923) (lf 15101305051) (lf 16980582625)) (node (node (lf 99517413531813) (lf 138551887888456) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260897) (lf 1062977070778040484) (lf 3359031))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 14362173526) (lf 99517413499013) (lf 99517413499013)) (lf 1441187619047604256) (lf 108203214782563847118798918)) (node (node (lf 42333143965709) (lf 3539315) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 1695939) (lf 130307497500845)) (node (node (lf 5838659591) (lf 105563719991326) (lf 5838659591) (lf 5838659591)) (lf 6863008549520194945170) (lf 14698602707) (lf 17114783927)) (node (node (lf 122606352326799) (lf 123157382692916) (lf 122606352326799) (lf 122606352326799)) (lf 68723839311931) (lf 15101305037) (lf 2040033))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 96218610196615) (lf 138553766936676) (lf 96218610196615) (lf 96218610196615)) (lf 55530236715013) (lf 57731273498665)) (node (node (lf 113810124972175) (lf 3539325) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 14832738501) (lf 1941713)) (node (node (lf 270359) (lf 12080930868) (lf 270359) (lf 270359)) (lf 846777897163456660) (lf 103367511432038389123694614) (lf 8255135803)) (node (node (lf 2214846481) (lf 12214689846) (lf 2214846481) (lf 2214846481)) (lf 139100906021021) (lf 69825364418639) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3178841) (lf 4764852231) (lf 4764852231)) (lf 10920688686960707141640) (lf 127007486189767) (lf 136904835915945)) (node (node (lf 1543675923) (lf 117657408552976) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14966972615) (lf 2056439)) (node (node (lf 120409073901723) (lf 15435874339) (lf 120409073901723) (lf 120409073901723)) (lf 9076653869361651826838) (lf 794697) (lf 16980484317)) (node (node (lf 123705863954589) (lf 139650862661696) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211759) (lf 122609976598687) (lf 3440925))) (node (node (node (lf 1140924421) (lf 3457381) (lf 1140924421) (lf 1140924421)) (lf 8560118009301034123428) (lf 110514274869385) (lf 1007723)) (node (node (lf 3556941829) (lf 13087506460) (lf 3556941829) (lf 3556941829)) (lf 11879653521) (lf 123709085573265) (lf 2023543)) (node (node (lf 121508719763613) (lf 109962437656616) (lf 121508719763613) (lf 121508719763613)) (lf 1116998273120764072) (lf 14967070875) (lf 17114833145)) (node (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 106115691307167) (lf 15504023779) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 139652339056726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953526449) (lf 128108608413863)) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 1925339) (lf 69826438291503)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (lf 11363716799950764785700) (lf 14832787605) (lf 2039929)) (node (node (lf 105014032031887) (lf 15772057652) (lf 105014032031887) (lf 105014032031887)) (lf 35738221977629) (lf 16980353229) (lf 1144052860462039232))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 136354877866086) (lf 127004935774343) (lf 127004935774343)) (lf 112713432342661) (lf 66527500738633)) (node (node (lf 44533509398543) (lf 3441023) (lf 44533509398543) (lf 44533509398543)) (lf 4228243495) (lf 14832738445) (lf 1071986469257216176)) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (lf 11437512784544503578646) (lf 1108007568553951430) (lf 17114816699)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 106115557073053) (lf 123710025195735) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331913224) (lf 127007083520135) (lf 15638241449)) (node (node (lf 10403094675) (lf 15771762704) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 14966972559) (lf 2056403)) (node (node (lf 1286173) (lf 1925283) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 1794139) (lf 14093884496544902529118)) (node (node (lf 123705863938193) (lf 14362894422) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3490079))) (node (node (node (lf 4899086345) (lf 3424615) (lf 4899086345) (lf 4899086345)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 2056427)) (node (node (lf 12147925139) (lf 125354795368476) (lf 12147925139) (lf 12147925139)) (lf 3691421747) (lf 114912724066449) (lf 8121147447)) (node (node (lf 8117414157133615939732) (lf 126455112319016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819341499) (lf 68725987057755) (lf 2089209)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (lf 105015642808479) (lf 107598678076773038304280644) (lf 3227955)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 15772418144) (lf 30239724216359) (lf 30239724216359)) (lf 581699) (lf 9076870068535266394278)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 5436448781) (lf 16040911023)) (node (node (lf 118209782210711) (lf 10604077086) (lf 118209782210711) (lf 118209782210711)) (lf 11363716799950764670996) (lf 14094467220) (lf 16712016057)) (node (node (lf 8191210140627843104910) (lf 105565330604086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 16644923512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15369609413) (lf 15638257893)) (node (node (lf 97317584773257) (lf 85771570872336) (lf 97317584773257) (lf 97317584773257)) (lf 11879702695) (lf 5436465167) (lf 958515)) (node (node (lf 10404369013426366930962) (lf 13422362659) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717107957927) (lf 1108007568553853078) (lf 68726792364093)) (node (node (lf 35736342732817) (lf 117660629778496) (lf 35736342732817) (lf 35736342732817)) (lf 139100905906333) (lf 123710025162911) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 127008023044231) (lf 16712016073)) (node (node (lf 12013723795) (lf 86871887822876) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 53331750412305) (lf 1728691)) (node (node (lf 51129237020685) (lf 16912769148) (lf 51129237020685) (lf 51129237020685)) (lf 106115288703145) (lf 6107586587) (lf 14093884494345342271550)) (node (node (lf 1008911880453079184) (lf 15302418532) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 34638307647519) (lf 12986944728738600452128) (lf 3408169))) (node (node (node (lf 110512261111943) (lf 3309933) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 1044949476249731208) (lf 13429720636300764741676)) (node (node (lf 12147925125) (lf 136349911810076) (lf 12147925125) (lf 12147925125)) (lf 3691405331) (lf 123709085524113) (lf 7986798647)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 68725987057693) (lf 2089153)) (node (node (lf 55528894341157) (lf 13422649416) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751548590) (lf 107598678076773038304034852) (lf 3473717)))) (node (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 56627600613383) (lf 126459138850916) (lf 56627600613383) (lf 56627600613383)) (lf 1630403) (lf 9076870067985174806694)) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 7315496973) (lf 16040960209)) (node (node (lf 963870385950048390) (lf 139648580960286) (lf 963870385950048390) (lf 963870385950048390)) (lf 846777897163571364) (lf 6376054867) (lf 8389615707)) (node (node (lf 2214846493) (lf 117659958689846) (lf 2214846493) (lf 2214846493)) (lf 68723570745373) (lf 69825498701903) (lf 3350935))) (node (node (node (lf 1105927) (lf 3227987) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 17047576702) (lf 26940786663461) (lf 26940786663461)) (lf 1630279) (lf 16712016103)) (node (node (lf 7674638256168252850316) (lf 100065222246416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 7449731087) (lf 1007667)) (node (node (lf 120407194837147) (lf 15033172003) (lf 120407194837147) (lf 120407194837147)) (lf 7010591510958326464662) (lf 8120885321) (lf 14020088513050138345532)) (node (node (lf 6510092321) (lf 12885778496) (lf 6510092321) (lf 6510092321)) (lf 1564735) (lf 140202699612375) (lf 3490073))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 1646665) (lf 1925227)) (node (node (lf 1946329107) (lf 98966515908636) (lf 1946329107) (lf 1946329107)) (lf 11879686313) (lf 123709085573321) (lf 8121131061)) (node (node (lf 103914654638235) (lf 100066832859176) (lf 103914654638235) (lf 103914654638235)) (lf 864792845495992488) (lf 16846135515) (lf 17114816703)) (node (node (lf 319523) (lf 1597547) (lf 319523) (lf 319523)) (lf 96114251522628260181950494) (lf 15101304993) (lf 3162411))) (node (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944579064430754) (lf 1695949) (lf 15906676909)) (node (node (lf 3691175955) (lf 10940039198) (lf 3691175955) (lf 3691175955)) (lf 12148170899) (lf 12470404365078690807826) (lf 16712130775)) (node (node (lf 86441664369572614550798358) (lf 12080144436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224227824150620029082) (lf 123709890977949) (lf 16980582593)) (node (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (lf 35738356162593) (lf 1044961022799544484) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c523c3c90805 0xcfc36683469493 0x81c1d98326867f 0xbec1a1434781e2) (w 0x3c410083269497 0x293e38e8752949b 0x218a528c6f507b6 0x12ac04a4863913e)) (q (w 0x1c142e2852e812b 0x2956455884294a7 0x294252bc8ab0ff9 0x227c44e4a598b42) (w 0x2aa52ec85914b7 0x1b5430b42c38586 0x33c0a44a5f8d9a 0x1afc1974a6182ba))) (q (q (w 0x72532c75314c7 0x144c28a803b01da 0x29a6367851494cf 0x42c535c2ef065d) (w 0x29be382853294db 0x14c4299870908b5 0x29ce45588a894e3 0x29d619282610641)) (q (w 0x29de09d80eb02d5 0x14c629886cb0a6d 0x145a29bc5b3088a 0x29ee07b8a798866) (w 0xe3c53ec0e50621 0x1c6235ac6c30d6a 0x17943034a7f86b6 0x22a4455888a9503)))) (q (q (q (w 0x1fd444887c69507 0x2a1e44f880e950b 0x215a544c899105d 0x1b12545c8a91156) (w 0x1c62441c7ab1106 0x2a3e3228a8d8dfa 0x1fc2548c8910fe9 0x19542fd4a9394ae)) (q (w 0x2a5e3d587f0952b 0x1fca42dc85d10b5 0x1c341a14a99950e 0x2a7622585349537) (w 0x9fa54fc42b0a25 0x7940fe82031446 0x2a8e22685309543 0x2032552c3cb0ea5))) (q (q (w 0x188c5084aa79156 0x2aae52b880c9553 0x146a556c6cd0641 0x1ff41964aaf8856) (w 0x2ace17783129563 0xc3255ac6710e95 0x283a186c3170d6e 0x1c6218bc6fb0dfe)) (q (w 0x2ae632e8ab78e02 0x1f2255dcaab080d 0x215441a47a78f4e 0x1f26137847d0fce) (w 0xc8255ec22b0689 0x2b060778abf85fe 0x72561c0ef0039 0x1e7c3f44ac5889a))))) (q (q (q (q (w 0x227c44647e984de 0x140428a4ac78fe6 0x2b2e38383429593 0x290a566c6c10be5) (w 0x2a2c5284acf8de6 0x164c28a4a8b8bae 0x160c2c8849095a3 0x11cc250847495a7)) (q (w 0x2b5e148827e95ab 0x7256cc89f0fe5 0x14d24f2c95313ca 0x3b428d4adb889a) (w 0xcfa56ec42b0b22 0xfac13f4adf844a 0x2b8655388a887d7 0x107c5624ae3880e))) (q (q (w 0x2044448888e958b 0x101c573c71115cb 0x2bae2d78aa295d3 0x21aa576c5b70a61) (w 0x2bc64308aef9156 0x15aa579c7230ea5 0x1f9c1374af58e56 0x1924117826c8fcf)) (q (w 0x2be6264869a95ef 0x2bee28581410ad5 0x1fcc19787a10ffd 0x1bbc36f8ab305de) (w 0x23fc485801c95fb 0x2bfe38683449217 0x2c060f381e91256 0x2c0e32d82e504d9)))) (q (q (q (w 0x2c16228844713dd 0xd6411b8277060d 0xcca583c1e706ba 0x27fc3fe86f50796) (w 0xdd43f887650f56 0x260c18380e50622 0x100a1bac2ed133a 0xf2c1988b099556)) (q (w 0xaec3b289ff0dea 0xe5c1ba835b046e 0x27cc3708b07136a 0xbb406b801d0876) (w 0x23a44fe86d9036a 0x12442c185810abe 0x79c28a8517094e 0x267407d89f9042a))) (q (q (w 0x1d9c4fe43758672 0xf2c35c89ff0e7a 0x1ff4450832b0662 0x1fc43fa87ab0f46) (w 0x1d9e177838f0622 0x1b6413b855f0e65 0x1dcc3bf8b07046e 0x1b943b389b506ba)) (q (w 0x260c2ff856d13e6 0x3dc01c88e90a26 0x33400e80f30076 0xce44ce837501ba) (w 0x8540f38a7101f6 0xdd638c850113f2 0xc443b3ca911141 0x3942bb839d0e7a)))))) (q (q (q (q (q (w 0x2b4c5334a718dc6 0x24341e4832c94cf 0x1dcc2e487fd136a 0x1c743f889ff0f56) (w 0xbbc53883110d72 0x22444504773873a 0x2c1e3b3873c95a7 0x7cc38d8b0b861a)) (q (w 0xd5419b89670db2 0x8541ce8773133a 0x3dc56143378dc2 0x37419b89830ee7) (w 0x27f42fd851713e6 0x12442c784ad094e 0x23a438c856d0ab6 0x79c4fc850114ce))) (q (q (w 0xcde2bb83369587 0xcdc586c77b13f9 0x1594248843713e6 0x3bc06889830db2) (w 0x144c06e803b003a 0x299c4748ac30a2a 0x1164280871906ea 0x79c37e841f13f2)) (q (w 0x1844309860f00ba 0xdd63b78a0e866f 0x203c561c4030796 0xbbc18887f30f42) (w 0x8b41ae899f136e 0x15dc39e4b0f8dca 0x283c506871d1623 0x1e8c450876f0ef6)))) (q (q (q (w 0x25a40f9830d0fea 0x26da3d1c6e5161e 0xe741c78a0d0efe 0x140c25684908eff) (w 0x83401c85170a36 0x17ec2ff82510536 0x1dfc3d18a030862 0x28240f3898501ca)) (q (w 0x1dfe0da86fd0e32 0xeec23b80310649 0x10ac28d858f0946 0x140c2828491003a) (w 0x157c36c47a38dae 0x7424882ff0feb 0x145c28a84330856 0x9c413b87730f46))) (q (q (w 0xd641ad834f046e 0x28240f3814f0efe 0x146a3b9c6fd0e32 0x742c8842b01e6) (w 0x299c28185050922 0x112c504877311d6 0x107c2a38b05066e 0x1844307805d03ce)) (q (w 0x183e2c88aae866f 0x1cf2308c2d1118d 0x19c435747738ada 0x15943ae87328eff) (w 0x226a3aec27904ee 0x175439e47a394ae 0x22ac406889b0806 0xf2c37a832d0ffa))))) (q (q (q (q (w 0x1e8c19645d58e3a 0x1c741e586f50e7a 0x1ff61e5832c8f47 0xcb2587c80d0805) (w 0x2c4e37a83cb1612 0x100c543ca871139 0x1f644488810962b 0x1b643a28514962f)) (q (w 0x149c3d488448e8b 0x1b8c2ea4845900e 0x10c42ff4b198722 0x2c7639886d89637) (w 0x10ac58fc4ed08ed 0x15dc583830e9643 0xcda591c6e3073a 0x33400e43378a7a))) (q (q (w 0x144c28a85330076 0x2c96280855f0aca 0x2c9e23e8a8910f5 0x101a594c78906bd) (w 0x2cb60d78b2b87a2 0x22bc400c8911001 0x2cc63a9832d165f 0x243f188890f2d)) (q (w 0x1f6644887d89667 0x2cd63d0889d0e79 0xbbc1874b37872e 0x2cee44e873a9673) (w 0x15aa59ec2fb0645 0x101a59fc13f0b0a 0xbbc1964b418796 0xe9c1db827e9687)))) (q (q (q (w 0xede10185fc874f 0xfda5a2c1f30be5 0xfde0cc819306ee 0x36a3cec79f0f39) (w 0xa5c13f479f85fe 0x292c191832107d2 0xc0436c4b4785f6 0x2d2e03c84769693)) (q (w 0x1d4a55fc0eb157d 0xf2c5984b4d8e36 0x2d4639586d8969f 0x1cf25a9c1ed0625) (w 0x19f42fd4b559136 0x2d6658a873c96af 0xc445adca990805 0x29b637c8a6c96bb))) (q (q (w 0x2d7e15b8257046d 0x1cea5b0c72f04fd 0x1b8c2048b63950e 0x1e8459d4b658722) (w 0x1f063d487c09677 0x1e5e3cc87970011 0x6523ccc7ab1561 0x141c58e47ab827a)) (q (w 0x2d9e24d87389563 0x1f725b4c2fb063d 0x1ea440347dd8f52 0x2dae114827e900f) (w 0x9ba3d4c7a90ff5 0xd3c59e47fb9666 0x2cf63b789949667 0xcb23f1c7e304dd))))))) (q (q (q (q (q (q (w 0xefc3b24b6d8d82 0x20c6418847c96df 0x9fa1d0c3a104fd 0x238c1d2c3b3074a) (w 0x1dec5224b719382 0x4fc2b54b738ede 0x2dde39685c316eb 0xc825bcc8630fad)) (q (w 0xa5c1904b7b8072 0x2dfe37a87fc96fb 0x1bd41e58abb0ff9 0x2e061a78b689577) (w 0xcca5c1c34f1495 0x238a5c2c6f50206 0x1d4a5c3c1bf036a 0x1ff63fe8b898d7e))) (q (q (w 0x1e463c987910011 0x10223c9c3db1709 0x22043ed4b85901e 0x2d863378b608fb7) (w 0x2d7a3dec8910f79 0x1aec1954b5f83ce 0x2a9c421432b8666 0x210e2b685148667)) (q (w 0x16042484aa781ba 0x140428b8515094e 0x17fa5c5c41f08b2 0x1adc5ac4b8d8876) (w 0x2e3e38e8b130796 0x2e460f986330495 0x238a5b7c71b16dd 0x5ba533c9c114ce)))) (q (q (q (w 0x1afc39e4b938276 0x22745cbc311172b 0x1dfa3d0c7a10fe6 0xb8c05f477f858e) (w 0x227621d851a8fe7 0x1b625c8c0711721 0x36a5ccc5050606 0x2e5a5cdc0ed0276)) (q (w 0x229637188a50ff2 0x1f525a7c6f5169d 0x2d6c1874b979156 0x2e7e2808532973b) (w 0x1b625d0c56d0e71 0x21421bdc37d06f6 0x10221bec47d1512 0xe74471485185a2))) (q (q (w 0xe861d483a09513 0xef25d1c2970775 0xcaa1dcc3b904e6 0x17821dec4071556) (w 0x109428d4ba58b6e 0x2ea63c38a1c974f 0x140428b4bab866e 0xe5c0d98408975b)) (q (w 0x2ec64558860975f 0x66a5d5c76f1755 0x50e1f4810d0286 0x2ece2d483d10ea5) (w 0x2ed618986c10be1 0x1c625dbc0710499 0x2940604bb98cae 0x4cc09a87c89777))))) (q (q (q (q (w 0x2ec65d888a8977b 0xfe25dfc891115d 0x186a5e0c27104e6 0x2f0e37e86390bce) (w 0x1cec5e2cad310c9 0x2f262d9852e978f 0x2dee17d8b7b1701 0x2f2e28385af0a5d)) (q (w 0x4445e6c5090a69 0x4444f24bcf8e1a 0x1c403688c497a3 0xe8c1d7827e97a7) (w 0xebe44c881a8747 0x9cc17e820f063d 0x16c02e83449037 0x1a3434787c897ab))) (q (q (w 0x2f6627a847697af 0xcd25edc5e70c2d 0x22bc40187590d7e 0x21bc43888911102) (w 0x224443243358c12 0x1d045e285f090cb 0x2f16370867503e2 0x21ba454ca971151)) (q (w 0x22044384a97977e 0x2f125dfc60b10e3 0x2e5c435439f873e 0x2e5e04e8bbc90d7) (w 0x4c404d809d0ff5 0x6840bf81810266 0x219e4408866813b 0x2f1637e86390e31)))) (q (q (q (w 0xc8c190836f1745 0xb1605282c49747 0xdfa447cad3111d 0x18ac4fa4ad3827a) (w 0xae456b4bdd8c6a 0x2f7e028861a95af 0x2ef23cec79d0011 0x6840ac815b010a)) (q (w 0x2f8e10e8a2e97c3 0x186a5f2c5af0a61 0x2f9e2f386370e12 0x6625f4c2350689) (w 0x28c0604beb814a 0x2fbe3798bb297db 0xfaa5f8c36f07f1 0x9dc1dd43eb87e2))) (q (q (w 0x2fce105832287e3 0xbec52582bb0689 0x2fd62f286088577 0x2fc25fbc70b1495) (w 0x11d25f8ca4b0576 0x2df41914bf9889e 0x2fee3c089c496fb 0x101440bc819102d)) (q (w 0xd40ba4405916a 0x2ffe2f2860a97fb 0xc8415d8b4717e1 0x1c7439e4bf185f6) (w 0x300e05384d29803 0xc8c28b8431041d 0x301e57885f2980b 0x302627a864108e9)))))) (q (q (q (q (q (w 0x15602780550171 0x472605c54113f5 0xd0208ec1210026 0x2244437412180b2) (w 0x22462c4851490df 0x303633e842d0bf5 0x1f42607c5e70c29 0x1c743a847d19032)) (q (w 0x2b3e3768ace9823 0x2eca609c44f1811 0xe5c4784bb38e3a 0xe5c4744c159462) (w 0xf445714c1793fa 0x16a45274ae39766 0xd414c820e9833 0xb0e26882c2806b))) (q (q (w 0xd204ac0370129 0x79c11c403583ca 0xc1e0f483068473 0x1a6a268c66f0e65) (w 0x107c22e469b8cd6 0x116e20f845a88bb 0x11622f4c4230bd1 0x107421e4459883e)) (q (w 0x8de0f38236887b 0x1a2211dc1e70475 0x79410746898cd2 0x8360f2820c841f) (w 0x84a108c1e50421 0x19ac57c421383ca 0x2be63808b828e67 0x2b5a5c1c6ff0e31)))) (q (q (q (w 0x198433c4ad783ca 0x19de33086768cf3 0x13fa17cc1e105f1 0x105c22144ff8832) (w 0x10a620a84288887 0x7ea348c6630d21 0x1b7c55941fb83ba 0x2bde03b8af69567)) (q (w 0x2dea5b8c92f16e1 0x1bd45524b7b869e 0x2ae61aa8ab8954b 0x30625d9c6f31765) (w 0x9ec40d4c198de6 0x2cc637a8b309037 0x2b8a592c48d1649 0x198c5eb4ae38de6))) (q (q (w 0x2d1e15d8b4697af 0xcd2533c9b314cd 0x1e6c00443358dee 0x263ca80088f37) (w 0x9ba015c7a50055 0x1f8413747958fbe 0x9be3f2826e8f4b 0x11f217cc7ef05f1)) (q (w 0x20bc23e47df905a 0x1f96419847c8fc3 0x11f23f7c83508f9 0x20fc27f447d906e) (w 0x13fe42084fe905b 0x1b122acc84d0ab1 0x221c362482f910a 0x1f3645587cc8d8b))))) (q (q (q (q (w 0x20ba2acc89f0ab1 0x22043db482f913e 0xae440802a8f6f 0x1f3a3dfc85d0f7d) (w 0x20643e547cf90ba 0x206644b88228f97 0x1f7a3cac8970f29 0x226400447df912e)) (q (w 0x1e9644c87a48013 0x20723f0c8990fc1 0x2224413481d9112 0xbe644482f89047) (w 0x9ba413c8891059 0x21f43f2426f90fa 0x1ec642a87b08fcb 0x1f123d9c8550f65))) (q (q (w 0x215440f47c590aa 0x20a642a8828903f 0x212a416c8551079 0x21543cd483390aa) (w 0x1fbe42a87ee8f37 0x723dac80b0f69 0x121c00e480b93c2 0x1086210801c890f)) (q (w 0x7220ec41d0039 0x277c00e48359262 0x104e209801c906f 0x7220fc41f0039) (w 0x120400e44238846 0x1236246801c8903 0x7241ec9650039 0x272c00e483f93ae)))) (q (q (q (w 0x212e4d9801c9083 0x72426c9e90039 0x273c00e485593da 0x21f64cd801c90bb) (w 0x72440c9db0039 0x260400e488593a6 0x2226461801c910f 0x124200ec8e70039)) (q (w 0x24d4248401b8036 0x460088490912f 0x225a00bc0170921 0x253c4054491929e) (w 0x17a60f585e89017 0x20da41ac1db1069 0x24cc2094837929a 0x108e0f584228827))) (q (q (w 0x20fa41ec9231079 0x24e4420483f928a 0x212e497884a9083 0x2152426c9571099) (w 0x24f442e485592b6 0x21f6495887c90bb 0x2212440c9491101 0x249c44348859282)) (q (w 0x222645e8888910f 0x2c9200ec8db0039 0x24bc53348978d8e 0x227e0f98bb49133) (w 0x17da455cae70811 0x2b3418745f783e6 0xf4457448bd83e6 0xe3c1c888f89187)))))))) (q (q (q (q (q (q (q (w 0xbcc17887fa91cf 0x193421884769263 0xc4107493589ea 0x22f24b2c32316fa) (w 0x22f63728ad910c6 0x4400b801b13c9 0x1c2c30d4981946e 0x26ce1ed8a6c9337)) (q (w 0xbbc3888ac70621 0xfae1f58aca9397 0x273e3888ae50805 0x196c23a49d387a2) (w 0xf244d749d789ea 0x2b9c52449db87a2 0x2786100832293bf 0x27a64d1862f1339))) (q (q (w 0x27b61c8839711bd 0x299e36d86dd144d 0x2b1e36e86df1311 0x2b2e4c1862f1311) (w 0x27c0bf8b970301 0x1541a2409f8302 0x1d42566c70d0232 0xe418f4ae58d16)) (q (w 0x206e40d82fd15cf 0x296c2f886bd0e71 0x1fea574c6e110c6 0xc8210cc219043e) (w 0x9fa40dc2fd1036 0x1e5a16cc2e105b2 0x166c57942e181fe 0x2c9610e8bf495e7)))) (q (q (q (w 0x1fea5cbc2fd15a5 0x92c19681f505ea 0x17042838b3e976b 0x43c06d4b3f8e56) (w 0x4ec17f8c1b8a12 0xbdc1974c1d81d6 0xf941a14c1f81fe 0x308e1a58b689843)) (q (w 0x238a612c4ab012d 0x14ca613c8c10386 0x8743054c29822e 0xf6c2d087569857) (w 0x3bc07b8412985b 0x30c62538980985f 0x164c619c0f50a29 0x294e2228a52986b))) (q (q (w 0x145261bc58f153d 0x17044c04c3981ee 0x45c2998c3b8b8e 0x30f62808c370e1a) (w 0x4400b801b1095 0x310635f832c987f 0x28fc008801710a9 0x22c03c80c29887)) (q (w 0x2fb603a8bec988b 0x1d4a623c34b0685 0x17c44a14c4987aa 0xb82625c1dd03c6) (w 0x112c4784105820a 0x46442a42e191d2 0x313e081832e989b 0x2794551c1151545))))) (q (q (q (q (w 0x144c28a843301de 0x168448d4c518a02 0x30b425f8bbc98a7 0x1f3c457818102fe) (w 0xf6c37a88051002 0x29cc3dc48018b42 0x90435f812d0ea6 0x3744008793065e)) (q (w 0x1bd42b685750a2a 0x15d62d083db0206 0x200645a87d102fd 0x215c4038a7314c9) (w 0x37428a4a6590be 0x12ac01b843c98ab 0x12ae07a81750a32 0x2b6a62bc6670e71))) (q (q (w 0x1c8439e4adb822a 0x27921c5c38b0e43 0x290a5f6cc4517da 0x1c242974c5398a6) (w 0x316e02f812c98b3 0x3176087811513c9 0x1d425e8c11917a1 0x14d262fc2a9055a)) (q (w 0x1e543f54c61822e 0x1f7c41c42d585aa 0x112c297483989ba 0xa1c33c4c638e12) (w 0x10a43ce88208cf3 0x319620a80291043 0x20aa162c3ef0589 0x19942f84c678f3a)))) (q (q (q (w 0x1b06360860a98d3 0x31ae08c81111099 0x31b615482a70655 0x92a62bc66118ad) (w 0x1d0a637c1df03ba 0xe1c3904c718506 0x31ce025860a8e43 0x31d615682a717e9)) (q (w 0x31ca63bc8671125 0x125433c4c738092 0x19e62f285ee892b 0x137263cc0710495) (w 0x26c223cc47b08f2 0x198c3a74c7b8f06 0xaac0c04c7d8cce 0x112c30a42ab8552))) (q (q (w 0x3206280851898ff 0x31a25ffc6eb17fd 0xa0c39d4c698cc2 0xf142014c838cea) (w 0x321e2808c32990b 0x1072623c2fb188d 0x321c46b4c89807a 0xe1c1e184029917)) (q (w 0x9e013824a991b 0x4400d8017107d 0x31c61438c70991f 0x93a648c6930ec9) (w 0x2382649c1f500d2 0x321c47d4c95990e 0x326607b884c992f 0x326e38286930c39)))))) (q (q (q (q (q (w 0xd22644c1e51911 0x270461f4c9d822e 0x327e2cf8752987f 0x1d42650c3cd080d) (w 0x40c1984ca38e4a 0x145c2538596994b 0x32a64388892994f 0x32ae05384e9017d)) (q (w 0x13a434a845109a5 0x107a656c5c7014e 0x21dc33b4caf8036 0x21fc34848778fde) (w 0x32161c38c849963 0x32ce16482cf0fcd 0x32d634b82330c2d 0x6c008801710b9))) (q (q (w 0x1bc43484cb79412 0xf7a65cc7530eaa 0x1b4c30a43df9012 0x190422586930a72) (w 0x1c845438c849013 0x101c58b824c9977 0x32f610b83c7162f 0x15b42bb8c8711ed)) (q (w 0x1c345e88532997f 0x3bc5be8c049983 0x314a602ca7b05fe 0x14bc2988705022a) (w 0xd9460289e5089a 0x29ec4a985991982 0x46429a4c538a02 0x30c2661c70d089a)))) (q (q (q (w 0x145428b8567088a 0x44407780db179e 0xbec6608cc313ca 0x11ba662c50114f6) (w 0x1344c084ed0856 0x294c29785350b7e 0x331e22685010e0a 0xd9460289e50f1e)) (q (w 0x27ec2808a7b198a 0x8f42e887350a8e 0x33262a48a0b12a6 0x2902665c8170805) (w 0x1c9465c4ccd8ed2 0x1f843e4887b078a 0x1d5c35c875490f7 0x1d5e2038ae10eab))) (q (q (w 0x15d265cc79b1965 0x6022bac2c9059e 0x30440280990f9e 0x246c0ea81030f26) (w 0x14c204cc9c30796 0x2f8a0eacc5d1876 0x1d423a80990c82 0xb1c16888d109f2)) (q (w 0x1afc55240999386 0x2f8e52b8a73065e 0x40c04c8407101a 0x279422681d51236) (w 0xd9437a83cb180a 0x29ec61a8c371356 0x27ec2808c53198a 0x29046668a430a8e))))) (q (q (q (q (w 0x8f42e889c31992 0x2662a48a0b12a6 0x932629c6f71649 0x2de41254cc990d6) (w 0x33362f2821d0be6 0x92a667ca730ea5 0x151c4fd4cd1843a 0x290a66ac54919a7)) (q (w 0xf4c3f34cd78eee 0x145c2b08c3099b3 0x11344f280ef01b6 0x2e7c29886cd088a) (w 0x140453d8c5118ba 0x335c2d0891b1863 0x2642a48a0b0b32 0x12ec3054c5199aa))) (q (q (w 0x1bdc2f28627164a 0xf5c3fd4cdb843a 0x329419582f505ee 0xa1c2f843d78206) (w 0xf5c35b81f10492 0x201c3ee8863194a 0x335a1ebc87310da 0x26aa652c0990a92)) (q (w 0x14046314cc5998a 0x6043da80a099bb 0x201422187cf1056 0x1e4c66d860b0d1e) (w 0x179410e83d7066a 0x246c66e83db145e 0x28d44a881291862 0x1bd422f8a2513c6)))) (q (q (q (w 0x282c66a8c51198a 0x18c0348ca50a92 0x112c23a47b580da 0x18843138a2f19bf) (w 0x1b446884f90f6a 0x282c66a8a2500be 0x10fc29847b58a92 0x319c2214ce181f6)) (q (w 0x5fc0fa80470192 0x92c305812d0302 0x1f6c43887bf0f9e 0xcd440188050d1a) (w 0x28bc2f2821d0f26 0x246c66e83db0206 0x282c4f189511862 0x28ba064c6f508be))) (q (q (w 0x1ed4064862719ba 0x15245058a25198a 0x3266528c5119aa 0x26023dac64119bd) (w 0x2962618c4e109da 0x338e3c98c67965e 0x10ac06184af0a25 0x7262808c3b0392)) (q (w 0x209447b81310011 0x1f3c2218c3502fe 0x201466d860b1482 0xf6c3c983d719c6) (w 0x179410e81c91236 0x13e43da8a2f0c4e 0x1b409488d105d2 0x254402f806900c6))))))) (q (q (q (q (q (q (w 0x1bd422f89e3146a 0x14520e4ca0b0a02 0x4b42e780dd0ab6 0x22d430e87c10d2a) (w 0x17446718a59042a 0x1e0c52043d78e9a 0x3ec62e891b07ae 0x1c24320844b0a6a)) (q (w 0x3362257c50114f6 0xb2c0fa8bb50f36 0x201c3ee824d0496 0x336c22142cb8dea) (w 0xe2c34787e71052 0x21cc4538b250c16 0xe7c370821d0dea 0x2c9638e86270bca))) (q (q (w 0x1f0416580ff0259 0x11bc03a88d1164a 0x27941cf803f089a 0x164406e80ef11ee) (w 0x30c421585130a2e 0x338c48d85c11876 0x28d44a8871d197e 0x140453d845f13c6)) (q (w 0x8742f286271416 0x4cc02387fa81ff 0x6040fa81f101be 0x92c305812d02fe) (w 0x1f6c43887bf0f9e 0xcd440188050d1e 0x246c1ed81030f26 0x30dc61a8c3b11ee)))) (q (q (q (w 0x179410e80ff1482 0x7242578a2f0c4e 0x32466286f50a02 0x26466a8c51194a) (w 0x28944f18a3512a2 0x2fb204cc5491416 0x30741748cd309f2 0x23dc4e1891b11a2)) (q (w 0x6d40df81ab037a 0x15245058099033a 0x13441b98b7a8133 0x4640888897083e) (w 0x1dbc299852f0db2 0xbec37f85010ef6 0x13441b9881a8193 0x18fc2f486d90aca))) (q (q (w 0x14045c1877b0ede 0x129c21e40df8dfe 0x3bc07fc5150a2e 0x70c05d41c9801a) (w 0x122405384e90b2e 0x12be58a8c008597 0x1dbc4ff8b158796 0xb2c0088583182e)) (q (w 0x27e42e887350dc2 0x129c01b8b0d0ada 0x210407b85150a2e 0x14bc02d81c90236) (w 0x27cc37f85010a66 0x9043c94b25933a 0x90640b8807080e 0x32142038c1f1971))))) (q (q (q (q (w 0x293c45a8817100e 0x3225dac3cb0dea 0x2e0c06f863f0bd2 0x27fa064c2fb069e) (w 0x24dc5da80df8ede 0x1a458689c913ee 0x1664038899d00c6 0x24e44fc80c9164a)) (q (w 0x17c0388bd3136a 0x2912586c099047a 0x18725e9c91d0b42 0x16c08d4bed8d2e) (w 0x14040e485330a5e 0x5c6444c518dfe 0x32e6008843c994b 0x32fe28a8517094e))) (q (q (w 0x2d662bb839716b1 0x32f25b1cb630805 0x166c4184cbd8592 0x2c1430e459b8b3e) (w 0x1e643ea4b058d2a 0x31bc5bc85f28f33 0x310a5bcc1dd03c6 0x1d42621ca3f0036)) (q (w 0x29cc3fe4cc58dea 0x2d623fec6f514ae 0x23a466cc6e10e3a 0x1dec07a8ce593fa) (w 0x24342e085c7197e 0x1d52673c50113f2 0x29cc5274ce98d16 0x27ac2e4890899d7)))) (q (q (q (w 0x17042e38c3e99db 0x874664860a99df 0x332631385e50dee 0x32fc5c5858319c9) (w 0x27d406f84510796 0x2c9446282d11992 0x3dc28b8ac90066 0x314408a843f1082)) (q (w 0x27cc37f85330a5e 0x3244ce85010392 0x2c9611e89f91272 0x2e2e40287bf0259) (w 0x37c1e58ce713e5 0x24e4064899d164a 0x23a2628c23d13f2 0x4b461a817f02a2))) (q (q (w 0x1ee44fe87cf0806 0x1ff46718805101a 0x1ff608183cb0f26 0x2ed4289801f0879) (w 0x173c4fe84830ab6 0x27d431f8b050ef6 0x1ff410a821d0436 0x37c3a68c5102ee)) (q (w 0x3244ce8b250b32 0x24e44fc89c90a02 0x151c4da893713ee 0x1bfc11e85d1161a) (w 0x322428b40c98132 0x1ff63de812c81bf 0x32604c87890191 0x6fc586c5471369)))))) (q (q (q (q (q (w 0x3d407b801c964b 0x2ed408a88d6976b 0x1e245924c5181ea 0x233a064c0c90132) (w 0x113465742e985d2 0xa6c3444b25888a 0x59c05b86af064a 0x101c3bf8738816f)) (q (w 0x22d4456881714b6 0x16642e78aa5099a 0x129c2c18b250a5e 0x3d464585170ada) (w 0x23fc48c850114f6 0x247c1e5871d11ae 0x1dbc27c891d0dc2 0x244c37f85d10ef6))) (q (q (w 0x32be37b8c2a82cf 0x1b8438e83cb16b1 0x1dbc48e891f19cb 0x22e448281670ef6) (w 0x1c5c1a789071226 0xc9401a816a82cf 0x33c616d80be99cf 0x2dc67383a502d2)) (q (w 0x215405bc2ff01aa 0x11d426684cf00ea 0x310c592852f0a6a 0x325c28b84a70b06) (w 0x23ec2808a7b01ea 0x235427c8a3f12b6 0x1c5c06486ff047a 0x33ce04c876f0ef6)))) (q (q (q (w 0x133c03a80b710f9 0x14d423a85cf099a 0x160c2c88b250a5e 0x26a464a892b01ea) (w 0x13e42808a7b11c2 0x137441687e699eb 0xbd43398675096e 0x60462b87390bae)) (q (w 0x1f4452d885b065e 0x22d445688b3100e 0x338c52881df042e 0x40c2d086e10e3a) (w 0x213226ec6f507b6 0x13342678075016e 0x14bc29a84750b9e 0x13744ab8a3b164a))) (q (q (w 0x2b24215856d0b06 0x8f42e880f50a2e 0x140453d845f0dfe 0xf5c66e40b789f2) (w 0x22d447882e10482 0x23e46718a51043a 0x14042d0845f11c6 0xf5a170c3db0206)) (q (w 0x22d42978a1f0482 0x338c5288b25043a 0x26ec513842b0b06 0x145c56489451446) (w 0xf6c17080f5016e 0x8f42e88cf50206 0x140453d85a10dfe 0x321c2b684dc816f))))) (q (q (q (q (w 0x232c45f88b711a6 0x1dbc679845f016e 0x59c38b834f0ef6 0x107205bc0990192) (w 0x145c1ebc01b002e 0x24ac07a85830b22 0x140447089a9192a 0x10ac2c183d69167)) (q (w 0x28ec07a85171592 0x140453d895711f2 0x203452b832e87af 0x100c35f86b9116f) (w 0x40c1cb86e116b2 0x26bc5148b730792 0x336245fc76f138e 0x265c4d189ad13b6))) (q (q (w 0x315e2bb84dc9197 0x9040bf81510259 0x5461ed81030fa2 0x1af443d84930bdd) (w 0x22d46168aa5096a 0x11e424a815110d2 0x32cc3f4882d10f2 0x315c37a85a1070a)) (q (w 0x2f8a120c2cf0592 0x189c12044798dea 0x175c43f84b50d22 0x25544f385750fd2) (w 0xe1442b8c571472 0x30b420382c90726 0x22d455286b30dea 0x1ee44068a4902a2)))) (q (q (q (w 0x168408183db08f2 0x5441cb8a2682a3 0x168423c880d1492 0x27120a8c3db0206) (w 0x232c0a889bb18ae 0x5463bd876f117e 0x2992120c0ef083d 0x14040a843858dea)) (q (w 0x2dc0b3834f08be 0x29ea05bc0990192 0x2a1c20441518a02 0x124e3b7809882cf) (w 0x125622285c70a5d 0x14d42b3842b1649 0x43c06d8517173e 0x54428082ff01de))) (q (q (w 0x15d456d887c8aeb 0x24ac4d4850102a2 0x20b617e83248d7b 0x1af243cc07508e9) (w 0x2641a780c90dfe 0x124420e487b816e 0x43c62885170856 0x5dc29785350b82)) (q (w 0x21fe280849502a2 0x124245fc0ef1769 0x299600e841f0b06 0x6460e88f50ae9) (w 0x2b242158a64950f 0x54443f88bf0a2e 0x1bfc5438501092a 0xe5c3bd884c90ff))))))))) (q (q (q (q (q (q (q (q (w 0xf2c23c880d0806 0x3ec087884b10aa 0x1bfc29785350b32 0x2154672884c950f) (w 0x165a5dac84b107e 0x2b245cf8567090a 0x3bc08780db0aea 0x17445da801905fe)) (q (w 0x2b6c43f814f02a2 0x12425f1c6ff0a02 0x108c20f81e916a2 0x15d4336874496a3) (w 0x2d4400c82ff01de 0x21fc5438be3186e 0x14040a8849515b6 0xf2c23c45758dfe))) (q (q (w 0x13e403c847488f3 0x185415e82368e8b 0x20b413f42bd8c36 0x294171803d16e2) (w 0x22c05d80c308ee 0x309c27c807901e2 0x3c4e088c111c6 0x21fe27c8474905b)) (q (w 0x15d443d4a8780ea 0x26406480b70926 0x11d4026807e816f 0x22cc22284e10a6a) (w 0x54428086ff047a 0x21ec3bd88ca90f7 0x3244828493135e 0x2b404c8717069e)))) (q (q (q (w 0x13842e74493816e 0x21ee29784750ab6 0x23c451685830035 0x28a467189129167) (w 0xb44459821d1992 0x111453283d71132 0x10ac43d843f0896 0x22fc03f85171592)) (q (w 0x2b437f823d0ba2 0xf5e0a8850100da 0x322c64b80f505c1 0x14d4026887b1592) (w 0x1bfc2e883d7089a 0x17a436c42e18a02 0x112c247889707af 0x2b24215887b0b2e))) (q (q (w 0x6417f80ef0a2e 0x1bfc2e8807f176a 0x225e0a781510a02 0xc6c247856507ad) (w 0x1a8c56485cf0c3a 0x16423a887b09c2 0x11342978535009a 0x17443bd82e1112e)) (q (w 0x140405686ff047a 0x17a2170c7170ede 0xcc23643d78cda 0xb84249487b88ea) (w 0x2de05b80990192 0x1bfc35e876f0ae9 0x11e4406840685c3 0xb8405b44938796))))) (q (q (q (q (w 0x2de04c80c9069e 0x145a170c21d0779 0x87458b457581de 0x225e57383208d7b) (w 0x2ee244cca730ea1 0x26406486ff016e 0x11942ba841e816f 0x11960a88501089a)) (q (w 0x1342459c04d08dd 0x46429848cb8abe 0x14242104a65889a 0x2dc638e874e95cf) (w 0x2de04c8789016d 0x23043a28a871095 0x20b420f4bb5983a 0x30744978bb5089a))) (q (q (w 0x6d45c389070cae 0x1e240de81ab037e 0x2de04c80c9016e 0x2fa064c09102e9) (w 0x27ba416c2db014a 0x2f8e05b8bb58a8e 0x309e07a83a50641 0x267c380834f1771)) (q (w 0x30b65f180b70132 0x314601a86d70649 0x315e07a81750a2a 0x140c2108449196d) (w 0x91a645c93d0a0a 0x19cc2f687c9042e 0x2a1c3088406848f 0x22d442e8c8b102e)))) (q (q (q (w 0x2a94282842b0866 0x15b42e985150a36 0xbfc19246118796 0x21740b48035192f) (w 0x160c65b84490596 0x10ac2198c8b0a2a 0x13e4487847508ee 0x17c03688c709ba)) (q (w 0x184422f823d0ba2 0x1b845ac88eb01ea 0x283c38e83cb1406 0x2f8c6168a0d0ede) (w 0x26405b89b7037e 0xd464b885c8597 0x29c06080bf00ea 0x315c2c88583196e))) (q (q (w 0x13e448781c3188a 0xb1c16888c709ba 0x3d45f1845f047a 0xe0438e8b5911d6) (w 0x1b8461683cb095e 0x26dc0df8a0d1406 0x324c3cb44dd816e 0x32f43f18b170436)) (q (w 0x91c20388110fb2 0x307c5798c9f0e72 0x295c5398a5b0fb2 0x101c406880f1022) (w 0xb2c257839509ba 0x23ac07a86111976 0x1c7437a83cb16b2 0x24ec04c876f141e)))))) (q (q (q (q (q (w 0x2f8c0df8a07139a 0x283437089b7185a 0x26432b80b71406 0x10fc23a424797c6) (w 0x91c3bd80988597 0x1846081890e89bb 0x137604c878909b9 0xcba166c2cd1941)) (q (w 0x270a5f1c1030792 0x8841964c2d8a92 0xcc262bc6f7078e 0x1e6c0828c8b8446) (w 0x2fa64bc7e70fc6 0x326a016c0c1005a 0x326e32d844b045a 0xcaa64fc5bf0a5d))) (q (q (w 0x325a650c1030792 0x2eac30b4c978dee 0x1bee37d874d0c2a 0x107a5d5c3910e75) (w 0x161c2be80cd0022 0x32ee02d85130a2e 0x1d7e3af837909a1 0x2aa65ec431041d)) (q (w 0x2ae0ca8193057e 0x117215fc82f1159 0x1c2c5f44cd9898e 0x1dce1c0877297d3) (w 0x175a5efc04f17bd 0x8c419f4a5d94ba 0x1c7459a88ac8463 0x15dc1ce8a4f166b)))) (q (q (q (w 0x33ce328871899cb 0x14d429984c708b5 0x33de37f850919eb 0x83a65ec4331979) (w 0x1d4a67cc32316fa 0x8242fe4cfb8d66 0xcdc30b4cfd8cfe 0x179c2fe4cff8c2a)) (q (w 0x18e42f385fa9a03 0x341628085349a07 0x341e07b80ef1079 0xbec380812115f1) (w 0x18e42f38cfe8243 0x112c2364d098dfa 0x343628085129a17 0x8ea687c4310a25))) (q (q (w 0x54c0bf4d11856e 0x2a5e54b875082a7 0x3412689c0f117e5 0x140406f4d158232) (w 0x6340b640df8222 0x31c4204416d830a 0x22cc29b4185872a 0x14442c3801709be)) (q (w 0xcb2459c44d0afa 0x222a638c1df03c2 0x179c36c4d1794ae 0x346e21985129a33) (w 0x3476289803b0a29 0x22d43e883db02fd 0x322268fca590b42 0x3486193832105fe))))) (q (q (q (q (w 0x347428a80cf0825 0x2742691c5610ad2 0x1a2c6844d258a7a 0x33c01d80f89a4f) (w 0x10cc28d4d298a26 0x15244e84d2b81e6 0x1c4463b85ee9a5b 0xf2c4418b0e98ef)) (q (w 0x6743ba89eb0e3a 0xbbc20d84190bc2 0x152c4e44b0f8722 0x27242198cba9a5f) (w 0x24cc2a585330a5e 0x1c0c6484d3193ba 0x324622386148e07 0xbbc1c8888316a9))) (q (q (w 0x31fa5aac41b0832 0x16244f34d338e12 0x6c00884129a6b 0x34d269cc4e51a6f) (w 0x1c2429a4d358db6 0x34f644687109a77 0x83269fc71d105e 0x1c2454e4d418536)) (q (w 0x106c20b8c2a953b 0x34e62788d389857 0x27246a1c4310a2d 0x5444e64d458a96) (w 0x351e2a585431392 0x161c00d4d498826 0x27346a5c5370a2a 0x152c2a189d11392)))) (q (q (q (w 0x352406c80d50a92 0x14044e64d4d93ba 0x35326a7c5431a8a 0x33c6a44d4d9a46) (w 0x112c2394d499a9a 0x31ee1fd8c7a9a9b 0x2a7406a818d0235 0x188c4e489d919ba)) (q (w 0x279a6a8c5010c5e 0x3944e5839d18f6 0x1d2a6a9c6df0dde 0x1ddc4f54d558b26) (w 0x35546abc9e70e3a 0x218c2f786710e36 0x223441789d5082a 0x1064377841b0e22))) (q (q (w 0x17bc1d88d568bdf 0x22344178d5311ca 0x150c4e68d510e22 0xbbc377841b0832) (w 0x35244bf86df1332 0x3cc20943b193aa 0x354e6a785ef819e 0x3e42da8a531a61)) (q (w 0x1c144e889c9019e 0x27ac2a4854b1a8a 0xc443f888830e3a 0x354c47280e5073a) (w 0x27342808c7b13ce 0xbbc36f83b10a86 0x106c20c8d4912fe 0x35121d8c9990dde))))))) (q (q (q (q (q (q (w 0x1e9c0ac856d1a52 0x39418885010ff2 0x2734097830905de 0xe5c0d986db0a86) (w 0x30bc6a74c7b91ca 0x354c63d897f1a53 0x1a841334c7b9362 0xcc43b282150d4a)) (q (w 0x1c1453780fb0316 0x24240f689eb19da 0xc3c38d871d12c6 0x1ea441788bd17c6) (w 0x1c4444a888d100e 0xbbc1c885011aa2 0x105420c897f06c2 0x150c4e6870f0836))) (q (q (w 0x26c463d89d50db6 0x62e4cc86ef0762 0x27221d8c9e71a8e 0x27344ee854b1a96) (w 0x34b406a80d90a86 0x30bc69183b10826 0x27420c5c9e70316 0x33c06c85491122)) (q (w 0x162468d43b18316 0x150c4e489cd0a02 0xec4209818b0a96 0x12540a5418b9a5a) (w 0x145c61b80f30022 0x273421986ff0a02 0x27742a3853d1392 0xec63be89d10826)))) (q (q (q (w 0x2d1620d84151689 0x1ca444186f513d5 0x1ca620d84190e36 0x62c4f18d230761) (w 0x31ee3d488688763 0x14d268dc53d1399 0x27344e486ff088a 0x14d2698c53d0a8e)) (q (w 0x5626a2c533098e 0xc42542c311150a 0x2b226a3c8830fe2 0xbbc6274d498b1e) (w 0x353e2c98ac89a97 0x14d42638d490035 0x36406789dd0a66 0x34926a4c6ff01aa))) (q (q (w 0x33c6a489cd1122 0x278c69183b101b2 0x39454243b18316 0x2a1617786e3073a) (w 0x2b22253c4a70a2d 0x14526a4c501194e 0x329c28a44a7894e 0x30bc6a48d1a994f)) (q (w 0x15dc0da8a8512fe 0x4bc4f388e513a2 0x35262a389c8950b 0x2a142f785170866) (w 0x104c4cc8d230762 0x140468d4d5193a2 0x34c26a8c9d11aa2 0x129c00d80d901aa))))) (q (q (q (q (w 0x2a142f78d5101b2 0x278c691899913ba 0x3664e883b10316 0xec637b862d1855) (w 0x101a2f7c8b70805 0x191456a4a8585a2 0x277469c4d238896 0x34e638e8aa49a63)) (q (w 0x42c53686f91089 0x16d448489cd0792 0x166420c84170b7a 0x1c7415f8d388b7b) (w 0x16f44f586f514db 0xbbc20d84190b32 0x1b8c41745bd8dc6 0x26c41ac897f05de))) (q (q (w 0x21b443888b11a72 0x1c7437a841b0832 0x354e3c389e29aa3 0x352a06cc0d90316) (w 0x162c564418b87b6 0x14bc02d85329aaf 0x17a41bd814c9ab3 0x4c328864515b6)) (q (w 0x352437f8d590ace 0x27743c389d10a02 0x114c298414d81b2 0x35622f4c11508a7) (w 0x20126adc6ff0a02 0xf240bf8d5d8f9e 0x40c65081a91abf 0x35441d889c89ac3)))) (q (q (q (w 0x35844848ced15b6 0x1bfc10e8b830a02 0x357c5f143b18b32 0x29b46764d518206) (w 0x16f44e881bf1aa2 0x106c20c82ef0dc6 0x29fc4bf45bd8b32 0xec44b186ff0b7a)) (q (w 0x26c21d8cd5b025e 0x279a1d8c3b10f12 0x3644cc83b10ef6 0x141c00b43b1829a) (w 0x2b5429a85310986 0x13c02c86ff08ea 0x29b608a85388b7b 0x26c448481bf1a3d))) (q (q (w 0x3ec0c689eb13ce 0x1dbc6ac877b0f12 0x1b4c37f812f0a6a 0x6363c389d108ae) (w 0x186c02c86ff1a09 0xec44ec8457031a 0x1bfc06c8999029a 0x63602c8534829b)) (q (w 0x53437a876f13d5 0x1a1c106414d9332 0x1a1e34986fa8763 0x346a53fc78713a1) (w 0xc420a6ca7f029a 0xc4253fc2ef0dc6 0x10c45d64ced81ba 0x30de2808c369a37)))))) (q (q (q (q (q (w 0x14526a8c4e108ed 0x278a6afc5690ac2 0x181a6b0c14d0a92 0x27426b1c7111952) (w 0x1b3c6ac4d658f02 0x35846b24d678d8e 0x5fc6ae832e9ad3 0x35ae0d984029abb)) (q (w 0xe5c2f0815d11c9 0x6a431189d309ea 0x2a8c687890913aa 0x27646af854b1392) (w 0x3564382870913d6 0x159c2b08543139a 0x279c36d86ef0ad2 0x2c246a5456193c6))) (q (q (w 0x162c643897f0722 0x24240a583c90352 0x15a62db8aa28297 0x4c2a589c90296) (w 0x52e2a189cd0dde 0x2c2622b822f17cd 0x15844f1814b13cd 0x5346b089d11ad2)) (q (w 0xc4206cc99901b2 0x1e344d8414b85de 0x35844e880d9029b 0x15860d4840281b3) (w 0x14046874d618792 0x150c4e489cd1ad3 0x5c6984d6d8a96 0x35be218851a9a63)))) (q (q (q (w 0x2bae29b8aeb002d 0x30ac577888b0e21 0x275c31089d912c6 0x2bac02684751812) (w 0x144c617842b089a 0x273427a85010a2a 0x27742a585431392 0x275436e89990dde)) (q (w 0x141428a4aeb9ada 0x35c62808a9c9857 0x34c269bc0171a6d 0x34c625184e513ba) (w 0x273269bc9dd1a6d 0x2cda6b9c54319ba 0x27ac44689b10e3a 0x140452987110f1a))) (q (q (w 0x35d62a189cc966f 0x279c69b88e5166e 0x16242be858b0b0e 0x35ca59bcd350ada) (w 0x34d631189d90bb6 0x27543778d2f166e 0x34a2575c99915d6 0x24d4218846d00a2)) (q (w 0x152c4e4864d09ea 0x14146a14aeb95d6 0x34a62f385fe966f 0x22ce28088b30a25) (w 0x10026b9c5bb0bc1 0x11146ba4d778796 0x10c469a89d49aeb 0x15f469b8d7508da))))) (q (q (q (q (w 0x316269ac6210b0e 0x273422885010b66 0x2724314853f13b2 0x161c2be8d371a6a) (w 0x106c20c8d3e8a7f 0x31643ba89ea98b3 0x1bbc2c489e70a7e 0x2d5229fc6df05de)) (q (w 0x15f46984b558e3a 0x35944f3453f8a7e 0x35b44ea862318b2 0x337452989d913d6) (w 0x17442a189cd0a02 0x14fc36f82ef0dde 0x34c64bf854b1392 0x273408588451365))) (q (q (w 0x16e42d9890913d6 0x105c69885990b76 0x105e4bf86ef0832 0x106438e82bf14a1) (w 0x1d2a15fc6ef0836 0x272c44583810e52 0x1b7c17786ef0e22 0x279c61b8d2e8b73)) (q (w 0x24244f58d37057e 0x27342db85b50b5e 0x1b7c17785990a86 0x2664575841712fe) (w 0x34dc2818af4857f 0x150c6b389cc8e53 0xe7447280ed091a 0x220c06e87f10622)))) (q (q (q (w 0x15ac38d85151a3a 0x106c20c89330a06 0x2c3c0a648458dbe 0x34dc36f86ef09e2) (w 0x14fc20b82bf108a 0x1bbc575897f05de 0x17ea0a6c0d91332 0x37436985b90c42)) (q (w 0x10dc342851b0a26 0x12a431785b88d0b 0x224428989c901ba 0x150c4e68501186e) (w 0x1ca429f868513aa 0x105c15f814d13ce 0x2bac4bf853f01b2 0x112c30e40d99332))) (q (q (w 0xcba0a6c6490e12 0x3646a942bf8796 0x105e2838d5881b3 0x2d1229fc6470e31) (w 0xe4418745b98dca 0x2f0c2de82bc8d0b 0xd6c4b180b70bce 0x1bfc06c89d113ba)) (q (w 0x2de32289cd0896 0x1bfc15e85bd0c35 0x179c2dec6450896 0x350c56d8c2e8e53) (w 0x87467189090a02 0x258c4ec89e709ba 0xd6c05b877b13d6 0x27444cc87190ede)))))))) (q (q (q (q (q (q (q (w 0x1bfc28e865701b2 0x27ac37a8b54816f 0x21163c4876f1362 0x15b43d48ced1591) (w 0xe4437188450d8a 0x26c44f386f50e3a 0x1dbc3c4877b13d6 0x106405b897f05de)) (q (w 0x349205bc9990836 0x2de05b89cd01b2 0x106627980910185 0x3644e880b71a91) (w 0x106e6b3856a816f 0x2dc4f180d91a59 0x3662c98512816f 0x1934422c43108d9))) (q (q (w 0x100a472c44509c2 0x116c29749338372 0x26c62808a529333 0x14ca4d9c3bf0691) (w 0x1b4c2fd49d58a0e 0x17fc6a085fa93b3 0x12b42cb49e78da6 0x1c341a44aeb8bf6)) (q (w 0x2c3e10a860a95eb 0x173a5a2c5890a25 0x196438c4b558906 0x33b634e85fc985f) (w 0x506285814101b5 0xd22692c67f0bf9 0x100a696c70707e6 0x1e42374d2f8722)))) (q (q (q (w 0xfb61f68b969a63 0xb6c13f8b61074a 0x115c5734b9785c6 0x2b9e38485310a66) (w 0x11dc264805108b9 0x154423e4d3588da 0x1c2c5a44d37893a 0xf4c1ec87c89693)) (q (w 0x350601e820c9a7f 0xcba601c4e31805 0x1e7a6a4c6b70d62 0xc1a6a9c50501de) (w 0xc42183c0d10636 0x141c64f431b9262 0xe7458849318e0a 0x161c54f4b118e3a))) (q (q (w 0x25626b2c6d3193f 0x14f426e4d678ede 0x7740f086849adb 0x1b8c1c88b5b0d0b) (w 0x1bfc5cf4b5b924a 0x35e63c3893e9aeb 0x2362342c6e30d09 0x33441a4d7b872e)) (q (w 0x3c441a4d7d8642 0x6cc47e88d90226 0x25626bfc0cd0352 0x29cc49f8bb30ee2) (w 0x35fc201880d0a7a 0x255407a88d9072e 0xefc08988fd0ef6 0x46449d834f0242))))) (q (q (q (q (w 0x35fe07b88348243 0x37a090c0cd0242 0x14f449f40df8232 0x37c49d8d818f0e) (w 0x48609080df9666 0x16406f80cd1afd 0x14f43c5893e81bf 0x33441a81191276)) (q (w 0xf8c1d08b7b0642 0x252c0ed80df0682 0x24b41a7870105f6 0x345449d40df8242) (w 0x1c6432b89370a82 0x3bc07b883517aa 0x76c1d083a51746 0xbec15d877b1296))) (q (q (w 0x37c57c834f0e02 0x3d46bd84028243 0x1c463787db1026 0x35ec32b89369af7) (w 0xa6402a4d7b8c42 0x3ac13f8ad7106a 0x23f446c88bb07d2 0x6740d481b30376)) (q (w 0x24826c1c94b03b6 0x360c38c82551af6 0xd143bd8955077e 0x4841908b7b063e) (w 0xd3c38082bb05f6 0x24b206fc0df15f2 0x37e06f81218f12 0x9560ee81df18f1)))) (q (q (q (w 0x5445e78d151069 0x150c49d870d08ca 0x119606f895103b6 0x2af25bdc0f713c1) (w 0x152c49b4abd8232 0x37c4a8846518f3 0x35ee2a1893a88cb 0x225c6be4d838232)) (q (w 0x36165bd88349afb 0xbec1a2822b01de 0xbc1354d87869a 0x360c41a4d898402) (w 0x37c4a8833d1b12 0xcf6066834d08ca 0xcf41a080591b09 0xd3417d8d87019a))) (q (q (w 0xcf43868d7a867b 0x254219ec0df12a2 0x361e06f8d838a86 0xae441a820104cd) (w 0x89415d83410222 0x1c341a68abd08ca 0x4446c24d8985f6 0xbec386834d157a)) (q (w 0x2dea6c2cd871276 0x9fa5bdc34d05f6 0x142406d837716fa 0x36145258b7b106a) (w 0x24ec3868abd1b12 0xbec4a581db1b0e 0x20d219ec33d069a 0x24ec08c811102a2)))))) (q (q (q (q (q (w 0x25442a58543126e 0x13e423b437781be 0x2f6e1198bda957b 0x2f9a6c2c0ef1069) (w 0x18c449b89430896 0x15244a84be78c6a 0x2f3c43d88349b13 0x24ec5f3844b046a)) (q (w 0x24dc23284f51b0e 0x254431589470c6a 0x2f9e19e892101be 0x2f9c6c3c549127d) (w 0x2c925f3c0df12a2 0x2ffc4a34d8b8b5e 0x2ffe0ef843f0896 0x11dc23a8425180e))) (q (q (w 0x301e36e81e303ba 0x254460384f71b0d 0x36365f3846501be 0x2f3c5ff886b18dd) (w 0x17c03a8079106a 0x248406f89511b1a 0x1fa435cbe7067a 0xcf40a885011986)) (q (w 0x2e7c6c5847297ff 0x24fc21284eb02a2 0x15241bb806d16f2 0x21ac45d8bff180e) (w 0x252c0ed89430dba 0x248423280df12a2 0xcf63868be7067a 0x10c468785d908ed)))) (q (q (q (w 0xddc49f8501173e 0x119406f89510a92 0x15d219ec33d0e1a 0x20d42848bcf08ce) (w 0xcf45ff807500f2 0x35ec06f895118f2 0x1c4206fc0df12a2 0x6c41a433d9a2e)) (q (w 0x2c6a1bbc011002e 0x1e046c344658da6 0x77c5bf45d992a2 0x179c63f486b83c2) (w 0x13fe3f284fe97cf 0x17623f2c6231285 0x1bd46b345d98ef6 0x24da5ffc0df1252))) (q (q (w 0x17c038843f10fe 0x21c445d824b0c16 0x2aec40182d10fb6 0x77c3b7895916fe) (w 0x2ffc0f181dd03c2 0x1764123864b037e 0x24b43c3893f0a3a 0x24a41ad892106b2)) (q (w 0x311441a487f81be 0x2a8c0e184f9183a 0xe5c2cc88bb11b2 0x23f459882c705a2) (w 0x338c1e58abb1626 0x24dc3b789590e3a 0x7840ef887f0c5a 0xd6c49080df1252))))) (q (q (q (q (w 0x24fc0df85d912aa 0x21fe1ac892d0f0e 0xf2c45dcb2f0ea1 0x7840ef871d16fe) (w 0x17644aa80df1252 0x2aec34989589577 0x21fc4a38d090d16 0x24b43c3893f048e)) (q (w 0x17641ad83591242 0x14ca123c51d17fe 0x137449046cf8d9e 0x147438c86590c96) (w 0x91e6bc82470dfe 0x21fe38e859d0e9d 0x256438e859d169d 0x24a40f081df0ede))) (q (q (w 0x24fc123893b01be 0x4842ec89550f0e 0x31e255dcd83048f 0x24ec2e487051012) (w 0x3ec65088fd1576 0x7840ef86ef0662 0x2544403886b12b2 0x225406f8929048e)) (q (w 0x250c36983b69013 0x18ac31185391242 0x1a843068609087e 0x78c0ef868b0d3a) (w 0x24a412389510dde 0x1b3c3b243b781be 0x24ec2e48705076e 0x23f463883bf1576)))) (q (q (q (w 0x1bbc19880fb1942 0x21ac4ac81e103be 0x24a41238951100e 0x22544458aef01be) (w 0xedc4048946876f 0x256438e8b4e876f 0x7840ef85990b6a 0x37c49485d912aa)) (q (w 0x361229ccabb1276 0x250c49a8d4300ee 0x251c31586231242 0x14040a8853919ba) (w 0x15242a5893f126e 0x1b6c37783b70e22 0x91c4a885d912aa 0x2aec49d80df1252))) (q (q (w 0x91c2a58950876f 0x1b3e1148bec8a73 0x24a437788bb18e1 0x1c74123895101be) (w 0x361a404c5d912aa 0xf6c20888fd039a 0x1a4c4ac8809077e 0x25441db892d0d16)) (q (w 0x73606f8929048e 0x1b543698d7d1539 0x1b3c1d081cd0c2a 0x252c0ed82e515ee) (w 0x24b41ab844b0e12 0x14e449b8649076e 0xaf402c8d70839b 0x112c06f87090c36))))))) (q (q (q (q (q (q (w 0x14e449b8641039a 0x109402f8b7883b7 0x24fc27a846d1812 0x179c4a180990c62) (w 0x734490864103b6 0x147429c89370896 0x255412389510db6 0x2aec49d40998bb2)) (q (w 0x141460240998132 0x76e0778d7e839b 0x24fc49b84311165 0x76c4a585490a96) (w 0x91c4a88abb1276 0x152c68d893683b7 0x254455d893b03b6 0xebc21441db848e))) (q (q (w 0x19cc25d8443104a 0x312c2f986090c16 0x2234445886315de 0x1400181df0e22) (w 0x1b6c37781e303ba 0x24a455d85d912aa 0x76c4a1862301be 0x91c4a88099128e)) (q (w 0x132422c40038a72 0x1a1449240058c2e 0x160c1bb40998006 0x26206fc94b0b22) (w 0x36044a841db95b2 0x18fc38c41e38a86 0xd5438c42478dfa 0x3745d343778e02)))) (q (q (q (w 0xede1e88402875f 0x1a1a29cc70b17b5 0xc5ad45d98c7e 0x251c31682548d0f) (w 0x34546618457126e 0x2b2468e80ed106a 0x229c46c8c010ada 0x1ea43eb8b231252)) (q (w 0x1a140ed871d0baa 0x24fc4ac86e30722 0x1dec3c3876f12aa 0x1bfc0ee81e103be) (w 0x24940f1893b0a02 0x6fc34341db8006 0x24fc4ac83cb12aa 0x1e1c3b789290ef6))) (q (q (w 0x76c490865906ee 0x10fc5df41218242 0x4846c441db9006 0x374280889084ab) (w 0x24ec0ee81e10626 0x4844a886df03c6 0x361a2eac003124a 0x1a1609089510f1a)) (q (w 0x14d426380df0a29 0x2dfc494870d0a66 0x24b40f081df14ae 0x37e0f1893b0a02) (w 0x25542a485d5127d 0x4844a887f10132 0x1a1c56889548133 0x45c47e83d10352))))) (q (q (q (q (w 0x295c06f8b7f1252 0x39446c85010132 0x24ec0f081df01ba 0x2494342892d03c6) (w 0x2d144aa40998006 0xf440d484330d0e 0x45c08888fd106a 0x78c49d85011986)) (q (w 0x251c6b487e481bf 0x37c2998d710bb6 0x152c49f89370a02 0x2b64446871104aa) (w 0x2dfc494870d0dd2 0x1b7c18987f114ae 0x24940ef81e103ba 0x24ec09089510006))) (q (q (w 0x1a14496809903c6 0x15243ba893e8007 0xc4ac812112a2 0x73c27b8c448007) (w 0x37e37e8cfe8133 0x3452090c6fd1a31 0x198469b41dd8e1a 0x78637285f683bf)) (q (w 0x320a0e6c0190399 0x4c67b41e38dc2 0xb360d682cc84ab 0x272a2eac6e31621) (w 0x6e45ac45f78dde 0x1a1e3748c588d0b 0x277a349c6e913a5 0x1b9444f46cf8dde)))) (q (q (q (w 0x202637488c28fcb 0x187241ac6271999 0x314a30cc6190d92 0x14140e4461d8c4e) (w 0x21ae379887e8393 0x1a1a2fbc6df0bed 0x1b8c67246878db6 0x18ac3188a1e90ff)) (q (w 0x25d403b89e4913f 0x230e0668bcc9167 0x17940f986e50be5 0x23f600d8ca491b3) (w 0xda40638c730ff5 0x924189830f0552 0x1f743d48b430662 0x87437b82ef100e))) (q (q (w 0xa0c18747fb8006 0x1f743d487fb0492 0x9223fdc21d05de 0x189c63a82b30f32) (w 0x1e6630e821d0dee 0xa463980c70f35 0x295c18985f30662 0x1f5c3ea8ad910c6)) (q (w 0xca405b82ef0dca 0x189c0f986f70bca 0xc4a063c003043a 0xbbc3d487fb0042) (w 0x10a23fdc329016e 0x17c401284610936 0x92c3fd88690be6 0x1b943f3881f018e)))))) (q (q (q (w 0x1bdc10e86270c16 0x7cc17787990bca 0x31e001861d0cc6 0x1b1639384fd0d89) (w 0x1c9e418881d0851 0x1b1441047998936 0x126c14380c70f32 0x21a42f985f108c2)) (q (w 0xca405b86e50ff6 0x92430e866319b6 0x189c305824b008a 0xc2f286f7043a) (w 0x1b160fc831288c3 0x87e10f80630495 0x26da3ccc3d70db1 0x31ec2f947fb8a7a))) (w 0x40fc6e50626 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,4990047236500344315685013342699654),(4,14499438098204019703812),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,89464347758918367367462917),(21,128450877253388956818538501),(22,7674638256168252850309),(26,125355601207437),(42,6494006103054195196039),(74,108313439240333),(76,8301940153461960220805),(78,3189150858733221330172583010611119795462086660),(79,26125523834744210752942738446213621525698821931025),(85,549707643026093256057979797638),(91,1491011),(99,886396201694690895436865437737),(100,66498484090639526938181777),(108,139102315380893),(111,9187550532977523703905),(127,1026936177184374916),(130,14647012062339642089476),(142,117659959279767),(144,9224493560170953719986),(160,8080475631340185878675),(161,8191196642473344655502),(165,11363716799950899027988),(166,8781690628810659405990),(168,118210990350469),(169,5801001907481576369783034735730710),(179,1715907196182986784),(182,67405731727066671241920652),(194,940931148534666665823371108384),(197,11437553347727475515423),(198,9076766473646993891463),(228,125357748822163),(230,905324692319305875),(234,74961333834901890245099640),(237,94001324810660692282327078),(238,118210789040263),(239,15053034108739421585474),(240,107598382910851808959569961),(241,14020088513049668231213),(253,10773348927599370608644),(262,810742502202318980),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(268,17614360195764927671581866039235985412),(271,10920940922624901677063),(280,7010591510958125006983),(283,819750800968704134),(284,1035927981531660455),(285,1035923583082487942),(288,7342619381939397771396),(291,16711999672),(298,9187514494832574906515),(311,14794766160564486242338),(341,86441664311034065799340054),(349,9076626847213997645974),(350,609136625549358428175966994566),(351,93696437024588977114857494),(353,131401304367238),(354,71937838568131166416920721),(357,1044949476249239623),(358,1441187618040832017),(362,262462633281657466569179283472),(364,8633945523490613641361),(368,255035295425001063863829135382),(372,129205569724432),(380,14646976032994075500562),(387,837771247731761301),(390,1387141674136010772),(395,136905774579798),(397,3434472669205577010996348624683278762053255172),(405,1396149973036613654),(409,2810177),(410,21103725755664602793293956060455157782),(411,1121523314164293729),(414,1400686012485501032),(415,855785096552431766),(419,828761848849604741),(442,136903559987286),(443,136904768413865),(445,1108009767241474203),(446,12950091770787864870978),(450,13023973324872827199510),(453,14020088509750529450013),(463,2535603289261842429467073706270749),(464,8633945525140149616802),(465,8633945525139679756445),(466,8633927506343123763357),(467,9335106447525364908189),(471,14764515349),(472,71637304344289428509073540),(475,11806488200064943783967),(476,1135012671898681500),(478,19647332212727234408218646),(491,15436906723),(495,120897230824728158263427102),(501,631420148985217471730276384918),(502,77078245219249011094184093),(504,9298023808193663434908),(507,5152281742740121736583994464714894),(514,14130498728526183006240),(521,80273342496835),(523,1108007568822427783),(524,7563957791726800871560),(525,67103500542410881387151495),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(532,1459208065542299652),(542,1026932878649892996),(545,12027664488512367419398),(553,999917328668999815),(556,963883583378350214),(557,1035941177416278150),(558,1035945575865442438),(560,59488956659663841706005026728650768388),(562,1044961021792952484),(572,15237582613718174720022),(574,15053020595190753755202),(576,923326993851793540),(579,932334193106534532),(582,986377388634980484),(584,119860593524899),(585,38386863053414549262958614),(586,9076766473647598149791),(595,14094540948),(597,564567156582745544208336289949),(599,314474553190408538990710325280),(616,1144052860663316666),(622,1026920227353051177),(639,262470492332655769768214151186),(664,122060220711062),(667,1013428127551529110),(668,8781695141208258961583),(671,1121531562649125033),(684,126035018123768025208995866),(688,1441187619047702559),(692,1013428127148531847),(698,115461875736723),(717,119688342092277903713206338),(732,13134550210372281212969),(734,616564870247980526487073112232),(746,14020097521897922011165),(748,140204444541154),(756,999917328669073543),(759,292173496603584993957834391574),(763,4464580473187998277652),(775,112713432014996),(776,963857187447693335),(780,1071984270166769830),(782,13208364209366676987945),(827,1639370194458083372),(828,107598678076773038438522948),(834,37783433390982034291671069),(835,4686036011203080773682),(836,1135037413527748780),(840,1648378493358686254),(841,314473344264642967556929617951),(845,1144045712428351662),(858,1387154319325175837),(862,2109625634075198725154377962881032),(864,108203214755541697383784486),(866,93091568209844249846513669),(871,299616552193046385068060434461),(893,9408961004756541432034),(897,1148555359436914878),(912,14020088509750529499195),(915,262470492037476336092465086468),(916,616564870247994037285955223720),(921,1144045712428294318),(930,1044945627757289605),(938,1720444884026638398),(939,38387453479834795660148768),(942,138555311251631),(943,138555311210687),(947,3121461),(953,14020520895449146540148),(959,1071984268622536753),(968,14351864145614343290884),(969,1396185707164516383),(970,14352044302795457003554),(971,14647012050793696116740),(972,9224480048822248685746),(973,14942159955973048942596),(974,15089733908562725355524),(975,7748447747163028619411),(976,126035128903311657187844116),(977,2576175539735826751410799137669158),(978,14499618255385133416482),(979,3514653),(980,3547445),(981,67102393593621030745907350),(984,3318029),(985,3318031),(986,1040449725382860936),(987,3481873),(990,3449113),(991,3514649),(992,3547417),(994,3318043),(996,2150158270771006118241827568320546),(997,3547421),(998,3383583),(999,3514655),(1000,3547423),(1004,3449129),(1005,3481897),(1006,3547433),(1007,14352044320389790793794),(1008,14499618272979467206722),(1009,14610298719827390726178),(1010,881506399244266231986032812052),(1011,14905446625006743552034),(1012,15089914065743839068194),(1015,14942340130748496445506),(1017,7674624745369370738828),(1018,9076816019291618558130),(1021,117660629868608),(1022,1896033036785582088),(1024,115758115495227372037423126),(1027,3547447),(1028,314473344264642967556124311583),(1029,129202415255684),(1035,3547457),(1036,3187015),(1037,8412562077158187901096),(1038,3252549),(1039,257522057164172478927826354196),(1041,3252551),(1043,1787978535861379090),(1044,3318087),(1046,7674633752569565028492),(1047,126035018231867610875183154),(1048,14610298737421724516418),(1049,3318105),(1050,287233222680611878381157646344),(1051,80273342496875),(1052,262470492148165809933201719312),(1054,756685010740740136),(1055,1026900988382969956),(1056,900800198816596040),(1057,14094073949),(1058,1044961021591625926),(1061,864771401797632064),(1062,1134987379439861884),(1064,11806208974137992675345),(1066,1143994578694602878),(1069,3514721),(1070,963850593599782998),(1073,3416421),(1074,3449189),(1075,3481957),(1077,14093884498193632993367),(1079,3449191),(1080,3481959),(1083,269902968788186869195566759980),(1084,8560226109437932347527),(1085,1044949476249747589),(1086,819735405523927094),(1087,314474553264218049226603929629),(1088,1035908187637710950),(1089,124826092412252981700476978),(1090,1008886589873487968),(1091,810728206269186100),(1092,657604719426961424),(1095,3121529),(1096,139103322128532),(1099,846777897163571333),(1100,15237582629114894729278),(1102,125908846542981),(1103,1035953266741813289),(1106,15790975927630359339028),(1108,3137845),(1109,299617157098853693286259228704),(1113,74960817064825511073480744),(1115,11843341154166113714198),(1117,11474446838078146199614),(1118,126034354072493372836585513),(1119,99515802632220),(1121,1108003719121903763),(1125,1144052860663341242),(1132,107598235332395619655786537),(1138,125908511482057),(1139,1134992872366907445),(1150,8634058124478226407589),(1157,711649014467035166),(1176,140202431144134),(1177,11806353092076257116189),(1178,125909182521480),(1202,68915560935102388437680265),(1216,1117012568181407864),(1228,609136020754357694537387278470),(1229,8560329705973257527462),(1240,140202162643145),(1241,9076622340864584368191),(1255,299617157098853693286393544736),(1258,1108007568822427798),(1259,1013420430365892744),(1260,1062977070777917636),(1261,1144014365272825887),(1264,6789217068525546537093),(1266,1116972980930379896),(1267,70126147096801536703266948),(1268,8412616117600708796470),(1270,810733703222796349),(1315,11806208974138932199455),(1316,11806208974138932191261),(1317,9076653869361651949718),(1318,6936804533563372576901),(1319,14093884498194169839678),(1320,14093884498192558907423),(1321,1148536116574019785),(1322,3383639),(1323,3383607),(1324,14093884498192760234015),(1325,3416445),(1326,14056855885013754445856),(1327,1071984270166614182),(1328,837758051981418645),(1329,11437535333329435811862),(1330,999917328266616967),(1331,138553766912117),(1332,16846127252),(1333,11437512784544503603222),(1334,74357129229057803179778183),(1335,1148539965200285846),(1336,4612235510911798231069),(1337,3383679),(1338,6936791021115222950025),(1339,56826191963905616159858828),(1340,115462211010693),(1341,115462211281029),(1342,11363716799950764785693),(1343,11363757332347545362452),(1344,108203214782563847118823494),(1345,3137913),(1346,11806208975237504303121),(1347,1044945627757289607),(1348,7084252354570109820981),(1349,2576175533993503016825790451154975),(1350,136904768807096),(1351,136904701452472),(1352,3449141),(1353,2548021),(1354,8707894651363880632489),(1355,13245334269154263154750),(1356,2629941),(1357,7932955736791659724950),(1358,1040449725517078678),(1359,120960373596361),(1360,6863004042621361627236),(1361,999917328266420359),(1362,14093884496543291547703),(1363,14093623317),(1364,8412724170455587283040),(1365,2629943),(1366,1112492474403037332),(1367,120960038019220),(1368,9076816018191838306482),(1369,11363739315200122454036),(1370,1139548159443697773),(1371,136904768422071),(1372,136902688039081),(1374,1044945627623071880),(1375,846777897163399315),(1376,103366442524819),(1377,792356888670508195455361802272),(1378,7933005284632488460420),(1379,125356406153333),(1380,14765711508),(1381,8412616116501197168692),(1382,4361173682034490242070852326752391),(1383,139654620700759),(1384,139102315061396),(1385,75564874335441879278280861),(1386,1044947826982305928),(1387,1053947328648847525),(1388,3416373),(1389,9076766473647195152519),(1390,112713432014995),(1391,7010591510958125162646),(1392,3137857),(1393,38388006850631808615448607),(1394,14094388902452215595070),(1395,8523395679379461947524),(1396,126035128867289459990429732),(1397,5111741693517791473468924684173468),(1398,1013428126947205270),(1399,3383655),(1400,2941285),(1401,14093884494344469831742),(1402,7932955736241568268438),(1404,1121500773102297238),(1405,9224371956933029240979),(1406,36572293687334791498874900),(1407,7932928714643804045462),(1408,968375085894385718),(1409,7416460413525734768776),(1410,74357498235995219993215048),(1411,11400650854583918886972),(1412,1040457422433755271),(1413,309521886338902304169849552916),(1414,109964048474176),(1415,108205022599511867673821254),(1417,38385793119740276106379296),(1418,314474553190408538990576066592),(1419,257511175503540295367743766536),(1420,314474552489310661501646159910),(1421,1044961022799585444),(1422,9076816018191502762162),(1423,1044947826982289544),(1424,127557107785864),(1426,579421832775745762476176982148),(1427,13540387581146570522690),(1428,1121498024256110760),(1429,11806488200064138477599),(1430,11806488217657465503775),(1431,3137847),(1433,1121496924677243028),(1434,14130777986341454708796),(1435,125907571474579),(1436,11363716799950899028004),(1437,15385147574505182167100),(1438,136901278285876),(1439,1139531116677685405),(1440,11806488200064608370720),(1441,11437512784544503603238),(1442,139103322128580),(1443,4990052174054036508104200006320276),(1444,9224412492627606724791),(1445,8560226109437798129797),(1446,14094442945647475408958),(1448,5132058759699407531524040141357188),(1449,11363937507118831517716),(1450,9371954918370355814558),(1451,1044961022799618244),(1454,287221736446443471758726266900),(1455,833265998501306502),(1456,1148555905367113890),(1457,309521886338974364513270726688),(1458,37783433354935644281241632),(1459,114852565098911131373248581),(1460,846777897297813668),(1461,70730683680981960566825122),(1462,11437512804885938495526),(1463,9408947493956987347007),(1464,14093884498194169970782),(1465,16711139452),(1466,75566055071195379098968221),(1467,9408830389920510238877),(1469,100617462030469),(1470,828761849185280148),(1471,11437553318590417354790),(1472,1121499673590669476),(1473,136904768676024),(1474,1873533183140954144),(1475,105563586043937),(1476,14093884494344268267571),(1477,1400637077774827528),(1478,1044961022799282309),(1479,314474552304843223513463832608),(1480,10920927395334150496294),(1481,66497856775239681491239059),(1482,14020088509750529458227),(1483,631420148874509976893289373841),(1484,1126035161940942995),(1485,7748434239113395355795),(1486,287221736446443471758726299680),(1487,135254830145686),(1488,14020520860264573075564),(1489,623979815286658158755778363540),(1490,8302025743298779676831),(1492,139654687866976),(1493,114852565098911132446892085),(1494,14430011540),(1495,1441220604597764125),(1496,3137893),(1497,14093884498192089227295),(1498,117661166739542),(1499,10920940906132697063462),(1500,136905708085432),(1501,62870636662092569238446216),(1502,17613853160286055090968586459025743899),(1504,1144019871287582878),(1505,1121523316177813670),(1506,136904701681848),(1507,13171538285660035973180),(1508,9076811512392852299974),(1509,1108009218089869510),(1511,118210789040275),(1512,9150553435095270719608),(1513,9372080983420290474079),(1514,9076694401758298259591),(1515,2576140873485644109582156943425570),(1516,1044958822098567304),(1518,1035937873579024425),(1519,9076843046387410083975),(1520,25942836127355921462632720756362311845709443399697),(1521,11437512786193771020319),(1522,1013430327111630998),(1523,74357719601440902503653577),(1524,8523224525002509566087),(1525,67102393539577835217404049),(1527,14093884496542821785631),(1528,42207978918347550889745713414492307604),(1529,8449437547608159715461),(1530,108203214782563847118823462),(1531,8523251547150365401238),(1532,8560329696077853819015),(1533,123707944042560),(1534,66497856797758229383905413),(1536,14020097521899197399100),(1537,71939277553794800009076881),(1541,136352864600151),(1542,1044961022799618249),(1543,9076870068535266418886),(1544,14093884498194169970750),(1545,1040455222470705287),(1546,9298194926832661831741),(1547,9298059818841827450941),(1548,14093884498192089202719),(1549,7932901679850289528979),(1550,968373436358566035),(1551,1396180759832092691),(1552,74356059178275094828146838),(1553,869298094457921700),(1554,887303695062114436),(1555,70728949664524332602507421),(1556,9076798001593969991839),(1557,14765162643),(1558,136352327540800),(1559,136905707946153),(1560,1117012568382709880),(1561,120960373399709),(1562,139102315258013),(1563,139102650998985),(1564,120960373399685),(1565,9150589481488032718968),(1566,76473708644070288323240056),(1567,981897982156210240),(1568,11437535333329435811878),(1569,1144034165945630846),(1570,62871559003799854209179781),(1571,9076667383459068944534),(1572,115457101795695840444506143),(1574,76774722469722402436710526),(1575,11437512784544503578655),(1576,68916557090809215412502669),(1578,14765670421),(1579,11437445232199360462895),(1581,1261083214357905428),(1582,9150553421901131186296),(1583,14093884496544902029359),(1584,9076766473646994022559),(1585,1040453574143393993),(1586,22972247214591635890520070),(1587,11474446839726003904543),(1588,13134604256868827963428),(1589,9298127387684947132540),(1590,1396146124343336982),(1593,108203214755541699262603271),(1595,299617157098871729127997325380),(1597,2924853),(1598,1720444884563615838),(1600,120960709066900),(1602,11806488233050628382752),(1603,120960708944029),(1604,108312969494662),(1605,93696104915636158038458375),(1606,11806479192865621934111),(1607,8634103167071704154212),(1608,74357719601440902302261449),(1609,10920940921525859852293),(1610,8117535766419792642076),(1611,3456759802610970293228846808983953707645419524),(1612,9297974246605583335548),(1613,9408879927316784275625),(1614,74356870862035935812698271),(1615,123709152665801),(1616,1396151622304055327),(1617,14093884494345342009403),(1619,9298167939327006572692),(1620,3088743),(1621,7637744768021773295756),(1622,1040449725315408017),(1623,108202698242201285109932073),(1624,1837529677708247086),(1625,122105418783587037975224354),(1626,9076843046387410460847),(1627,981902380337037398),(1628,70730573144651400432124101),(1629,579423948211471653439678988439),(1630,905331838540906661),(1631,70730573144653599589597332),(1632,74961592138865116760277112),(1633,968389382095954055),(1634,14093884496544365264951),(1635,9408956488510449180792),(1636,31133566412661804285370376),(1637,1950094376940568608),(1639,15237582629114894598206),(1640,89464348038150891455676424),(1641,136352864600161),(1642,16644636769),(1643,136352394887288),(1644,1035950524204638342),(1645,13208332683068297371689),(1646,127008492937417),(1647,8560329699926614810760),(1648,122060219670551),(1649,4686035998005652668447),(1651,4624854909797813294788254985568404),(1652,1720506457818644542),(1653,15237582630764162039870),(1654,1076487869660151972),(1655,8228216242957416915008),(1656,7674633752568625479820),(1657,1121531562515046584),(1658,74357424376962982666748038),(1660,68915560935102388437680260),(1661,14093884494345812033598),(1662,1044961022799421613),(1664,1062977070912282788),(1665,1121526065091354820),(1666,135254360244374),(1667,815243901531111464),(1668,1121527164602982497),(1669,8560329699926614810820),(1670,14765711556),(1671,125908847050953),(1672,1035925232349929606),(1673,8449437547608159789189),(1677,125908511432852),(1678,14765670533),(1679,314474552489265612859512143894),(1680,7268863942938726662278),(1681,9187518998432538239112),(1682,1044961022799356068),(1683,1121523316177100897),(1684,1044962122512498852),(1685,120959769223301),(1686,9408663734191356371094),(1687,11806479192865823432736),(1688,7674750867053080617093),(1689,8781695141208057897161),(1690,72241878047169870420320452),(1692,14093884498192558989367),(1693,1040449725517054102),(1694,1873563973359403112),(1695,21103644591356310488466181658901839906),(1696,887308094182588581),(1697,125908175888532),(1698,1108003719927685270),(1699,2474746160557239841457292339200020),(1700,1396180210076278806),(1701,11437512784544503603231),(1702,8560329699926145007752),(1703,139102650605716),(1704,1044948926493917320),(1705,99516138307731),(1706,1139548160517439645),(1707,123709487816852),(1708,1108007568553951367),(1709,136904097587335),(1710,2393557084698662332589892580884502),(1711,14698111124),(1712,1441187618913443871),(1713,299617157098880736327386284102),(1714,124809670926537),(1716,125908847091913),(1717,1441187619047702557),(1718,125356473065513),(1719,125908846977172),(1720,127008023060630),(1721,8302025739450421870751),(1722,136904097587350),(1723,11806488200064943972400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb61b4836b0659 0x10f21b4cb6d0c11 0x323a1b5c03d0bf2 0x190423945f99446) (w 0x90607b82409043 0xa040fd49218a2a 0x1ba437789ae83f7 0x1d843ad86d8924b)) (q (w 0x1d861778b188eb7 0x1cf23f2c8630fc9 0x22dc2004929872a 0x22de1e586f505de) (w 0x14c2496c0af0bad 0x14c249bc05900ba 0x1c4249dc04d00a2 0x112c5e5493f9506))) (q (q (w 0x42c19549438e12 0x10cc698410b87b6 0x1c8c2d1874e928f 0x168c2d387c89297) (w 0xc04e49518006 0x25560018bbc813b 0x2f5a4acc00317c1 0xc10c49cb8006)) (q (w 0x1e4600187908433 0x1e72004c0030011 0xc3cb479d8006 0x1e6e001879a8f2f) (w 0x27a3f3c0030fcd 0xc3f4409f8006 0x1f8e00187e28fd3 0x1e923cac0030f29)))) (q (q (q (w 0xc13747a58006 0x1f2600187c884df 0xb524e9c0031965 0xc63242d58006) (w 0x416001810493bf 0x34fa541c003192d 0xc18d4abb8006 0xc6e3bd89748007)) (q (w 0xf442b04af78dd2 0x2c4629e89688ac3 0x330c68e80ed1079 0x259c28088910b26) (w 0x15242a5896912d6 0x2bdc6a5895f0a86 0xe444bb838f11ba 0xf443ff880f0ac2))) (q (q (w 0x15841c889770636 0xe446004af7901e 0x25b42c986e512ee 0x14546a188dd0ada) (w 0x2bdc52d80dd01ca 0x25a4280854712ce 0x1dec4bb4b198a7a 0x2c8e2a489750722)) (q (w 0x33ea598c6bb1711 0x29cc59883110d62 0x2c645918561101a 0x2bdc56c85a107a2) (w 0x2c66329837695ef 0x2d72591c43308e5 0x1d4c3598b31035e 0x26925a7c3d10b42))))) (q (q (q (q (w 0x282a5acc9a30c46 0x23dc29e8ad10a02 0x293c07285491482 0x2d3c06e83d10b42) (w 0x2db62ad85ce96b7 0x2f9a5bcc535098e 0x193458d4b898c76 0x27bc2188a02974f)) (q (w 0x23ba5decac90a36 0x2ef25dfc8e11632 0x2e0a5decbbf0b26 0x27f450683550cba) (w 0x7bc57b8bbd135a 0xad43e1826f03ee 0x352c0bf8181026e 0x39429e8547024a))) (q (q (w 0x6bc2d083d101c2 0x1f3452b80dd0cc6 0x1d4c392875515e6 0x20341e885a1149e) (w 0x2d3c1e881af0806 0x2cc40d78b9d16b6 0xf442d087530d66 0x2d3e323837695e7)) (q (w 0x2d6e4ba81f31739 0x33525decb8919a9 0x28945ad822d029a 0x282c51789ab177a) (w 0x15b425789ac829b 0x394470851515a2 0x1b4c1bb8b5d01ba 0x30ba323c64701be)))) (q (q (q (w 0x53432389a506aa 0x1bcc37886e90dea 0x1a2c57986e70d62 0x6bc2d08b310eaa) (w 0x346c4fa464787a2 0x28140f98a1f0a8e 0xce430c4b5b92de 0x25a25decd710896)) (q (w 0x2a3a5dfca0303e6 0x27ca5dec645177a 0x2ef457b81f30a8e 0x7cc4d14af79a12) (w 0x34245df8af712be 0x2d745ce80dd16b6 0x1ba437a814d0c8e 0x1b9c35886f30de2))) (q (q (w 0x1d54598868b15e6 0x5360d785a107a2 0x22d2323c69b0d5d 0xf440a68af39996) (w 0xa44357414d835e 0x1e443d6429b8536 0x5c442407380e6 0x1e4650b801b0022)) (q (w 0x2d0a3d6cca90c39 0x88434783d91176 0x1c3408885329177 0x7cc1894af78a12) (w 0x2f36251846e96b7 0x10ac2538d1d005e 0x2f6e33987c897af 0x2f8637486eb1465)))))) (q (q (q (q (q (w 0x15ea5b5c1e716d5 0x2da22bdc7df109e 0x115c30d47df869a 0x1a42427c709045e) (w 0x2aac52442ad855a 0x2da6017846e8d23 0x37a5f3c4330a36 0x19046994bed8c7e)) (q (w 0x15144fc4bff996e 0x30162a589f88a8b 0x301e30b805d0c29 0x2d0a536c45714d9) (w 0x40c1954c09843a 0x1b41744c2f843a 0x19a421885fa85d3 0x16944e54c4b8cda))) (q (q (w 0x3012629c751149e 0x31663c48a371896 0x28dc62c864d1809 0xd044d44c598f12) (w 0x33ca632c215043a 0x14044cc4c6f8dfe 0x31c637f8d5b1333 0x282262ccc591445)) (q (w 0x8741264c758a86 0x31fe07089de98f3 0x319638682fb18c9 0x263c6328c791351) (w 0x189c127824d03e6 0xba61748972849b 0x9343ed88930e21 0x189c20582c705d2)))) (q (q (q (w 0x1ddc51f86f112e6 0x1214245848f196e 0x9362078c590dba 0xc3c1e9828d018d) (w 0x2b6437882ef1812 0x17c43ea8aef14ae 0x17940f987d710c6 0x1e2451b40c78c4e)) (q (w 0x1e2451b8543049a 0xba60638248849b 0x19bc280870d0db1 0x932205c2fb0cda) (w 0x19144fc424d85ca 0x1e2c3c880df0a8e 0x123c24584850cd6 0x444405440f8cda))) (q (q (w 0x192402c8be7046e 0x34cc30f85db0bba 0x35c4225870919ba 0x15244fc8cb7142e) (w 0x103c51b854b0a86 0x122c24282790cd6 0x27e2207c66d091e 0x19ac2a5854317fe)) (q (w 0x19b4247848b090a 0x9342078a2c890b 0x103e38e8738849b 0x23d2245c7e91961) (w 0x1e42247ca3b1aaa 0x35042fd45db81be 0x19a413a85dd8bfa 0x121451b461f8cda))))) (q (q (q (q (w 0x1e2e3c38a16890b 0x19ac242863f01be 0x33c20f44858cda 0x42424948938076) (w 0x2022249c59d037e 0x28fc48c8bff8352 0x270416385b50b6e 0xe4451d4c59849a)) (q (w 0x288c55085fc98cb 0x19b4334827d04f2 0x2d162808b449543 0x123a641c5011a39) (w 0x19bc1c0838f0722 0x17243b2448f8cd2 0xf241e58919147e 0x323e335866f077e))) (q (q (w 0xa26144828d0be1 0x35dc64bc705147d 0x9344e082c7191e 0x27e403e88ce994b) (w 0xc7a654c54b0376 0x1ec1c0880b05fe 0x152c4fc88ab00ee 0xb1c131825f1952)) (q (w 0x28b4375824d1382 0x11341204ca9890a 0x32c628084730a2e 0x26a464783cb192d) (w 0x22ac20383810fbe 0x205c12689c1058e 0x28b43758711112a 0x162c6434c8f890a)))) (q (q (q (w 0x323c0d988f5192f 0x32c421285f303da 0x285c388888d10c6 0x152c2a48a0913f2) (w 0x9344e0894f0a86 0x188c65485e50dd6 0x2a8436e8485145a 0x288c62589f89543)) (q (w 0x30a2647c6230c52 0x1c3450b891918b2 0x32944d485490352 0x22ac44a88170802) (w 0x14042478c8f0e22 0x121451686eb058e 0x2704550898f0dbe 0x28da614cc75049a))) (q (q (w 0x32966148c598ede 0x1002654c117067d 0x14f43c54a999532 0x1c6437f8a091963) (w 0x30a451b835b1967 0x42424788b69997 0x333612689c1058e 0x4943bd8c650621)) (q (w 0x28b437882ef065e 0x319612689c1090a 0x3194672c3771351 0x20344078a5715b2) (w 0xb9c46781bb080e 0x329451f89c1058e 0x1b941268c29146e 0x3392632cccb131e))))))) (q (q (q (q (q (q (w 0x33345044ce58796 0x9744d487190dfe 0x319451185fd06ee 0x28fc665898f19ca) (w 0x19a46148a37194a 0x97612689c10cda 0x1bfc50b84931411 0x270416387190f0e)) (q (w 0x14045044c29849a 0x1e1c50b849318cb 0x30a418c87150db2 0x19a433785fd0c3e) (w 0x9344e082c70cda 0x285c24984dc9853 0xca4163835f0f0e 0x124e4b9824d1382))) (q (q (w 0x8740f986e505d1 0x30a424942e98c4e 0x30a629e8a088927 0x862249c4931965) (w 0x924652c2f105e6 0x2b643ec830f1926 0x2d9440788110cea 0x1b8c31381f30812)) (q (w 0x288c0df871d0722 0x1dec30f8a171476 0xb1c4ee865f0f0e 0x25cc2428a2d1382) (w 0x2adc1a7898f049a 0x97424989a90cbf 0x8743608b7e8927 0x2bbc44a88070de2)))) (q (q (q (w 0x301451b46c19116 0x1e7441547d98926 0xbdc29284bb0886 0xcac3a880430046) (w 0x31e45bf86c10492 0x1c7410e83cb1a72 0x29cc44a87dd100e 0x18ac36d87111116)) (q (w 0x2a1c20e40238de2 0x10e2368745179e 0xc0c2db83f90691 0x9f413c811115ee) (w 0x10cc40542498e1a 0x9244058b4b089a 0x1d344a78043089a 0x1f6422f80231352))) (q (q (w 0xbac27d87811476 0x28dc50b827904ea 0x28b412e89730926 0xb1c12689c1090a) (w 0x124c51b8c7513ba 0x28dc29d8a088047 0xd9a021c0230926 0x92657a833f05f6)) (q (w 0x9d636e8c4b1445 0xf2c4d481170491 0x24640df8407077e 0x1c4444a8817165a) (w 0x1bc4163804304ea 0x28b412e89730c56 0x27042498a37090a 0x8c2a28023049a))))) (q (q (q (q (w 0x285a011c493146e 0x28fc3ba80438a92 0x8c51f8c590046 0x92636e87108047) (w 0x26a2011c6ab0045 0xf441e589191952 0x1c4127425d877e 0x6ec24788aa85d7)) (q (w 0x323c13a88cf131e 0xb1c12c82e71542 0x121451686eb0046 0x152c4fc824d1382) (w 0x8ec6618238849b 0x28244fc8501049a 0x121413c85430a96 0x1740ee424d8046))) (q (q (w 0x63213ac23b0472 0x17422d418d80ba 0x1c6437f8c2885ef 0x28dc011825704b2) (w 0x1e1c51b4257849a 0x95c50b4259849a 0x197c51f425784b2 0x93451b86ab0ede)) (q (w 0x8c13c82570472 0x19a42fe4023890a 0x1c7439d42398cda 0xd6c6b68972849b) (w 0x210c58a42579966 0x96613e89a9060e 0x19cc13ec56f1395 0x17c42eb840903c6)))) (q (q (q (w 0x216c40788a70c0e 0x1ea41e28aef10ce 0x1fc43fb87f915b2 0x166421f830f173a) (w 0x35d429a862703e6 0x9641aa811712e6 0x282428086d905da 0xe440a689190a7a)) (q (w 0x1b842f28257131e 0x1c544ee866f0bd6 0x6fc51d871d1966 0x37c51686f11382) (w 0x1abc26a8a3f0cda 0x8c3c4876f0ef6 0x31920f1c6690cd6 0x19bc18c86d90a7a))) (q (q (w 0x8e43368cb30e2a 0x2e7212bc1e31446 0xd544d48ce505de 0x263c30f86e30722) (w 0x288c11c81ed04ae 0x1e244e081bf03c6 0x28fc659877b1476 0x25ca0f1c78b0ede)) (q (w 0x2e7211cc1e30cb2 0x9d436c825d05da 0x263c1c881f30a02 0x9e433781bf09ba) (w 0x8f43c489c10cda 0x28fc389863f0472 0x1b843c38a170ede 0x192c511877b1476)))))) (q (q (q (q (q (w 0x1c5c6588a0903c6 0x1b9418741e383c6 0xf2c35e423983e6 0x78c2a48a3684af) (w 0x2824576891884b3 0xc1e07d81090206 0xc3a1fcc1050fc5 0x1a343a7448585e2)) (q (w 0x1e34021448f8b3e 0x124e0f18a371382 0x21d225dc58b1749 0xb3c12745258f2a) (w 0x152c51b41f183e2 0x13d4021453b83c6 0x19a4335865b0d5e 0x27e40f18a370046))) (q (q (w 0xe4412e84028a8b 0x9d4205898f06ce 0x9760f183fb04f2 0x1414181810d1735) (w 0x6a425d891884f3 0x102e0ce81b311ea 0x1b04195843f060d 0x9744d4821d0796)) (q (w 0x201c2a18a090816 0x1c445168895102e 0x28fc31086410dd2 0x285c27a87750d5e) (w 0x27e42a2897304b2 0x8c334866b0a76 0x78c51b86db0926 0x28dc3c080428047)))) (q (q (q (w 0x8e0118a3b03c6 0x1e5a021c3c51945 0x293a0f1c7e30436 0x86e36d86e9127e) (w 0x1f9a12cc1bf1a5d 0x227212ec3cf078a 0x1c245cf430781e6 0x124e10a832a8817)) (q (w 0x14ee200823f1685 0xabe15782b30c11 0xace16684d70f91 0xc32166c6750e75) (w 0xc322a2c1f3071e 0xb322cfc38d03ee 0x13d423642cd872a 0x190423646098c82))) (q (q (w 0x197e67486188c3f 0x9fa334c2350c35 0xd141f083e303ce 0x9a335c0230686) (w 0x103c51c40278042 0x1c94624440f8cc2 0x93e143824e8cdb 0x19be33d864d0c01)) (q (w 0x1f8a242c3890909 0x26e21e1c3c3079a 0xd021e6c7810f06 0x1e7235ec1e903ce) (w 0x1e044c3471385e6 0x179c31b85fa8e2b 0x9fe011827e8e8b 0xe9a3c5c023168d))))) (q (q (q (q (w 0x8c1d243a78046 0xe8601183a0874b 0x2b5a1d1c0230745 0x8c5f847d98046) (w 0xfae01183ea9017 0xb62008c0230021 0x8c00b42d98046 0x6e011801a802f)) (q (w 0x32e2415c023197d 0x8c61348438046 0x21d60118cba90b7 0x16f244ec0231649) (w 0x8c39445bd8046 0x22ae0118b968e53 0x2daa467c02311f9 0x4444340238046))) (q (q (w 0x23f6089833e91eb 0x2466008801b10f9 0x310a4a7c01b1099 0x2202275c4eb09be) (w 0x25ce008801b002e 0x23d24c7c64908d9 0x349247ac01b002e 0x20f20ffc64f03fe)) (q (w 0x17c24d4c0110036 0xe443a149c18bca 0x27e635f830e93bb 0x253a504c63d1a51) (w 0x23724a7c011002e 0x27e439e4a17872e 0x7a40f2832293f3 0x28b62f285f29447)))) (q (q (q (w 0x5bc047813d04fd 0x1f7a1d3c3a702ea 0xfa413f47df8406 0x1a2c5404a3787de) (w 0x6c00b801c9477 0x1c7c2ac401d8022 0x26a600b89a88ab3 0x9fa48cc0171231)) (q (w 0x8ac47e43e187c2 0xf861f183e0947f 0x2a8608681131109 0x100255bc3ef15bd) (w 0x9fa156c751055a 0x2fea3d5ca370f56 0x317c2004ad78f1a 0x2b7e1f487d88803))) (q (q (w 0x2bb6089810d13c9 0x202a002c0050c35 0x2c9617d8b7d0cd6 0x185a596c6a50c31) (w 0x15fc4c04b478d2e 0x9fc5b083ec96d7 0x2d862dd898087db 0xcba5cbc1bb1189)) (q (w 0x1bf429f4b9b8ffe 0x2fc633a89508a7f 0x18025b5c58d16d5 0x17625fdc67d085a) (w 0x8c5a34c058bce 0xf3c200402384fe 0x11dc260845c8803 0x10d43004c2788e6)))))))) (q (q (q (q (q (q (q (w 0x2792614c655040a 0x1b242ff4c498276 0x2fd654b8bf49897 0x1c625eacbd5083d) (w 0x149433b4c598ca6 0xf0e3cb83c28a4b 0x99a33bc3ef0691 0x270a632c1e503ce)) (q (w 0xbbc15f4c758f06 0x54e0aa8152857f 0xc040aacb4704fd 0x1c2c51b83490daa) (w 0x1f74577846098f3 0x7cc2f8886910c2 0x1862647c2ef0bca 0x82c2ff4ca38d2a))) (q (q (w 0x16430d4ca9886a 0x25ac3188a109963 0x10d41028a089967 0x56c04389589413) (w 0x4400b884092b3 0x111c6514cb98036 0x18fc32089fa9947 0x2eee16d8bba9977)) (q (w 0x2702648c6951921 0x2b8459849c18c4e 0xf2c5898403197f 0x33360d988ec9997) (w 0x161639585850e95 0x1d4c3a783c51395 0x33a65398aa499cb 0x19da679c6371a01)))) (q (q (q (w 0x7bc18746778466 0x32fe65f8b5c99ef 0x309233bc70b0ced 0x1c245c44c25806e) (w 0x2fee3268bfa9713 0x2362651c6411945 0x1bcc4a548d98c4e 0x33ee3748b709297)) (q (w 0xafa25dc1c70975 0x1b7c0a542bf8dea 0x32d63858cb48297 0x1b12648c6411921) (w 0x1bdc60446c58dca 0x123e378848e9813 0x2eaa1f6c3a507d9 0x1b8c4ee4bab8dc6))) (q (q (w 0x1e2e511878a93bb 0x202a45dc6f51175 0x189c647480b9446 0x11860f98460991f) (w 0x339204fc1a1013d 0x1b940634ce58de2 0x323e3728c8e818f 0x33fe57787db08c1)) (q (w 0x1b4636386d10691 0x1eaa5b0c5b116c1 0x6523d5ca3717d6 0x32fc2014beb827e) (w 0x34062f28a2e997f 0x227c4b6862312dd 0x25ac3158a12913f 0x345e26f8d729a2b))))) (q (q (q (q (w 0x346651486231465 0x34a64c486231315 0x2522554caa91425 0x27d2697c9450c46) (w 0x287a698c62f0c46 0x34c669889f30c52 0x5c00d80110845 0xc340fc80029a67)) (q (w 0x1f9269bc6e50b3e 0x1e0450c47e595b2 0x350629e877b1a7f 0x30fa273c4e70bc1) (w 0x14145684d678856 0xe428d4d7381da 0x35e621d8b8d1aef 0x35ee0f481e70689))) (q (q (w 0x16ec6bec0a70331 0x179c31d8b1a9aff 0x35062a18d408c77 0x26021efc26f07bd) (w 0x9fa6c0c5810b1e 0x1dec50c42b98572 0x361629e89a09b07 0x28626c3c5230259)) (q (w 0x8145c64d898a7a 0xf4465f4d8b8bce 0xbc617883109b1b 0x2e4a6c7c0ed110d) (w 0x3b44f24b9381da 0xc3414084089b23 0x22d43a94d93871a 0x1b945ad4d95900e)))) (q (q (q (w 0x302e2a18c0a96b7 0x124400b801b0839 0x14626cbc43b086e 0x8545db4d998842) (w 0x366e2a18990976f 0x107a6cec53d1a7d 0x10ac28285030922 0x1454223844f0866)) (q (w 0x367e322847508ee 0x186c5ef81e70841 0xcc23386d30a0a 0x19146cf85150a36) (w 0xbbc5f14d9f8dfa 0x36863ba8a1897c7 0x369629e8da39486 0x10f401b80330175))) (q (q (w 0xe9e0e183a6806f 0x2d0e1ec82171685 0x5a6d3c0a30175 0xc32262c4a1098a) (w 0x8e21d7c8bd075e 0x27646a14a999532 0x276633d84310c9a 0x144a074c0e90d89)) (q (w 0x36a62c086c58a06 0x36ae1ab81fd063d 0x1be468806f13f5 0x2d6a6d6c7f116b5) (w 0x21a43ee87a9004e 0x189c0f98c8f1382 0x323e10e82ef0dca 0xc320f0c42503c1)))))) (q (q (q (q (q (w 0x109c2f94c7b98f6 0x11d2213c63303ea 0x163c3c84daf89c2 0x3940a54db18b02) (w 0x36ce06680f88297 0x10826dac54113e1 0x10ac3c84db78922 0xb6e16d827e9b73)) (q (w 0xf2c4d08aa10691 0x31440ba4dbb877e 0x31f451e44ab8956 0xe4c167840898a3) (w 0x195421884708727 0x195632a8b1a88e3 0x18a64c586291305 0x19560f281eb0ca9))) (q (q (w 0x2dda6dec109057d 0x1442364b778a06 0x44c1a44dbf88ee 0x138427680109b83) (w 0x3716073879a9b87 0x37026e3c26108ed 0x1dec63a4dc1846a 0xb4c3ca87ea98eb)) (q (w 0x25e41e5895e9b93 0x22f645e8b849b97 0x1c9639283d30ea5 0x186a5c2c5b50a5d) (w 0x2d8a6e6c44b0c92 0x31bc26e4dcf8722 0x1dbc51a4dd1869e 0xbdc19f4dd38a92)))) (q (q (q (w 0x374e6e98a3c9bab 0x21d2447c88f0e21 0x111441b8dd78866 0x14045cf8b8514ca) (w 0x1dc451a854b13ee 0x374c50a85b515ee 0x269c503870d129a 0x3dc5f94a65947a)) (q (w 0x4400d88369ba7 0x14042974dd9802e 0x358e3158d629bb7 0x303a6eec4451bb5) (w 0x37744fb4c0f8d2a 0x2e7a6eec70d0a96 0x1e1c51a4ddf822e 0x37764d38a071bba))) (q (q (w 0x10e421d857d1085 0x21d441b8d1d0866 0x14045cf8ddb1ab6 0x210e3868af7129a) (w 0x25342a58dd713ed 0x376c6ac88370a02 0x28d43868501173e 0x269c5038af71086)) (q (w 0x30dc4fb48439bba 0x28d243acdd90a96 0x373a43ac8750efa 0x2a7a6e7c1a907a2) (w 0x15b42a589f70a02 0x33ec4568a5b081e 0x28e43c38a350db6 0x16bc6ec866310ea))))) (q (q (q (q (w 0x299442185990b66 0x46441b440f940e 0x45c1a148438222 0x1d442d083bf122e) (w 0x1c34331866718a2 0x151c4fb48758e9a 0x33ee2a48a3498a3 0x25c26ebc5471429)) (q (w 0x33ec5038dd11572 0x33ee50a8dd713ee 0x374620785491429 0x3112610c3531841) (w 0x14d441b82d908d2 0xc0c180818d0e32 0xf94610833f0dae 0x23cc4df811706a6))) (q (q (w 0x6d40df8917119a 0x25340ce81ab037a 0x1b5c68e42d98e1a 0x22c439c88750ada) (w 0x1984436887114b6 0x18845c144698cce 0x1bc433184691502 0x1dec51c44698dca)) (q (w 0x10fc6378a2108d2 0x31a2234c44b1456 0x189c0f98a8115e2 0x2af243ac6630dca) (w 0x2d9416888cd00f2 0x194421a877b1472 0x25c44df88751442 0x1984234835506a6)))) (q (q (q (w 0x1bc421f82d90cce 0x1d5a21ac44b1456 0xefc4b889bf0486 0xd141a4835506a6) (w 0x21bc3068607042a 0x2bdc2cc8c7d115e 0x10d442188370606 0x112c2268a2b0de2)) (q (w 0x1c343328663087e 0x2e8468e424385b2 0x166463e88ad14b6 0x1984661852f106e) (w 0x1c341218bcf0cce 0x2da216cc5010dc6 0x36a400885170986 0x14bc41b8c370866))) (q (q (w 0xb6451c85011986 0x90e121870d179e 0x210c2668b6d1a39 0x33746b88bbd022e) (w 0x90c3788a2b0a02 0x26346e88a3518a2 0x1d342078a1519f6 0x90e4d38a0714ca)) (q (w 0x117216cc6450c29 0x12242ad848d15ee 0x11dc2cb8051005e 0x1a9c6a1851308da) (w 0x2fec30081eb0da6 0xd4e218863b1636 0x146c369850315d5 0xa6a207c4311a86))))))) (q (q (q (q (q (q (w 0x9c423f84ed0d36 0x13e40ec80aa886b 0x12242ad869b0536 0xd245e084350b2e) (w 0x9c433f8d030476 0xc0c06680cf0a26 0x3e44f3820d0026 0x1c641af83530072)) (q (w 0x2ae20784310ede 0x17ec01c867f0419 0x10c405586c91896 0x48422e40ab881e) (w 0x12242ad855f1aea 0x33406885130b2e 0x1ec028841f0a0a 0x1a9c33e846d08ee))) (q (q (w 0x19543c3840f0862 0x11742ad853286a7 0x11dc26084ed0036 0x98400980cd08e6) (w 0x80c38c851301f2 0x17ec30086c90da6 0x10c41a98c291a06 0x2aa1a9c787081e)) (q (w 0x18043648719063a 0x103c21887890bf6 0x78a055c3530f0e 0x1e1c50d41e3842e) (w 0x16c42be85e086a7 0x11a62dd84e6881f 0x116a044c49f0111 0x127e29985350b8e)))) (q (q (q (w 0xcc2273c65906ed 0x39c0f18607820a 0x2fd20f1c2ef01c2 0x195637a83d90442) (w 0x185c30a805d046d 0x1b1c3668ad28ccb 0x62e37a818a8d37 0x3541b8815f0291)) (q (w 0x9ec0a4415f8306 0x1d5e1c786928307 0x210e0f481eb0db1 0x271c48f8a47135d) (w 0x6ec0d488b890eb 0x241c0d388c09163 0x640c148b19162 0x22e602e83488307))) (q (q (w 0x14ba466c5431279 0x152c4f748f3888a 0x23ce2d988f2922f 0x25cc20e889d0c11) (w 0x253600b801b0022 0x2e124b8c4f111e9 0x2c08d49a78e0a 0x1cfc3598742937f)) (q (w 0x1d0e2c18b768e7f 0x288608c81110839 0x35220a5c39d0295 0xf2c25784031556) (w 0x61439087e29457 0x179c31c8614830b 0xf9454d4a478dfa 0x365c2c3851294cb))))) (q (q (q (q (w 0x33da555ccb91537 0x1b5c2534abd8736 0x5941b883ba95a7 0xc0c08880da82cb) (w 0x1b5c29740db8a12 0x108429743718d9a 0x333c40643bb883e 0x2bc620186b315d7)) (q (w 0x17fa5b2c38f0299 0xe440a64b778c72 0x2e860dd8850970b 0x128623f84a10c8d) (w 0x186a323c4dd12d1 0x112c5e0c1e703d6 0x23d249ec93d0e12 0x1f8a5fac5c50b7e))) (q (q (w 0x1d42411c4431046 0x1b6c38e86e9127e 0x79c00a8004927f 0x12742bd400583d6) (w 0xdf61be85ac9843 0x17f249ec6411279 0xdf2614c1eb03ca 0xf245ae4c4b8d1a)) (q (w 0x12e625c87c898a3 0x2e9e0f581e5174d 0xc8a634c7670ba9 0x79400a81e9117e) (w 0x21f464e88fe98df 0x7a400c83cb07a2 0xefc0f38015001e 0x249c45f832491ff)))) (q (q (q (w 0x1fc467f87f698fb 0xe5c63e4ccf85de 0x540f483810722 0x16bc4cc41e983ca) (w 0x31f63848dcc9333 0x33de2c3857d0921 0x1c3408b83e50691 0x13de27b8ba499f7)) (q (w 0x17ba5d2c1170f55 0xaf267fc2ef0722 0x162c2894d498c8a 0x352637e8d489b9b) (w 0x35626e8c5b31ab1 0x6b45714dd78b5e 0x2b8e0d48ae2835b 0x1cfa6ecc0751b4d))) (q (q (w 0x145a6eec80f14b6 0xc9c1b5c4a706d6 0x27e652d89f89bc3 0x378e4d782ef103d) (w 0x2b6452d8b950471 0x7060e08850972b 0x2872428cad913f1 0x1c6418b87870a7a)) (q (w 0x37961ad865913f3 0x26526f3c5790f91 0x303a6f2ca431bca 0x151c4ff4de988a2) (w 0x283c26e8d1b1bd7 0x265418e89790a7a 0x13743258b829bdb 0x37b44bc853d141e)))))) (q (q (q (q (q (w 0x2ea452189951bca 0xf41084de59486 0x343a6b7c51b1ade 0x844328843113ce) (w 0x271a6b7cd6f0072 0x7c0444ded8f12 0x1e5405587af0422 0x1cd433882c906da)) (q (w 0x2e8420483930806 0x2ee438b8b7313ba 0x203c4bc8309147a 0x5643d488a715b2) (w 0xc343fc87a702b6 0x28740df838f03da 0xe4e47d80e50f0e 0x28741c9853d062d))) (q (q (w 0x251c10843938f0e 0x14f4507844511ca 0x203c5d088d509f2 0x310c371839110a2) (w 0x164c2c18591148a 0xc240f68ded0726 0x15b43c38a1d12f2 0x290c3c38a1d1bd6)) (q (w 0x1c5e01e8d768727 0x37aa3d7c43113cd 0x287418483931ade 0x2d5a1c9ca430f0e) (w 0x1ebc6a14bb98c96 0x35de2e089d48f5f 0x2e7637183911739 0x2e726f6cdc308ed)))) (q (q (q (w 0x37be4d789db05de 0x21526f8c10f1aed 0x37aa6f9c10f022a 0x37d62808df3153a) (w 0xf46fbc0390a2d 0x310a6fdc5011bf3 0x37d421a8d750b82 0x37ec24a82131be6)) (q (w 0x283c18b89ff0a02 0xc2432c853d0a8e 0x290c6f283931752 0x37f629e8a0e9beb) (w 0x171c6214dff9be6 0x2b246ba84a70ab6 0x340c12a4e018a02 0x128c25680f908ee))) (q (q (w 0x310c6cb85130b22 0x380413085c70b82 0x283c2808b831aea 0x2ea41848dff0a7a) (w 0xe4c6fa82050ca6 0x290a102ca431bca 0xddc6f746538ef6 0x247c0d481ed0cb2)) (q (w 0x194c5228789138e 0x379410283931486 0xdde553830c840b 0x334386804d0235) (w 0x14dc479846f1be6 0x15f444e8c4309d6 0xe4e280895b193e 0xe4c329c5491439))))) (q (q (q (q (w 0x346c2188d690072 0x37d62a589fe9bcb 0x365a6f2c2051bca 0x2b9c29a855b098e) (w 0x14ba6ffc7090a02 0x380e3848615099a 0x3132668c07119a1 0x32c415e4c4d8222)) (q (w 0x16442c180109963 0x1c242288bc89c0b 0x161c2be80109793 0x327c6fa4e078e2e) (w 0x144a705c5011c13 0x310c4a1857d087a 0x28745e48e071c16 0x2152703c5010a92))) (q (q (w 0x321c06681490836 0x14042d7857d0a2a 0x2f446a41499be6 0x13ac49d805300da) (w 0x109421e8855106a 0x140428a8513019a 0x16cc62689af1452 0xe4c6fa441b9886)) (q (w 0x74406143938a22 0xd9402f806d11aa 0x13ac2128aad106a 0xe4c07f851711e6) (w 0x382c0a48c430836 0x26bc1398291052e 0x7b46268211041e 0x28a436e85010e1e)))) (q (q (q (w 0x381c5198979006a 0xd632985011bf2 0x8120a4c51d09b9 0x14046fb41d18a92) (w 0x21542d98452852f 0x161c2be80ef1886 0xa5c10885130a2e 0x1c441a42978a02)) (q (w 0x28cc38689ff135e 0x14c45738533089a 0x3824467439392b6 0x21541c985b30b5e) (w 0x1b7428081ed01de 0x84421289791452 0x74450e8297007a 0x8466f28205006a))) (q (q (w 0x3fc2be8537119d 0x8441c9c515094e 0x74450e8297007a 0x37942808205006a) (w 0x14042be8514806b 0xf4280839283a3 0x15f432942118ca6 0x17cc4318d3c852f)) (q (w 0x28cc68c83938bca 0x106e51486dd03da 0x133423a82530c31 0x106c66e86490986) (w 0x145414b889d119e 0x28844928df50856 0x1094280895b0422 0x61c0614211807a))))))))) (q (q (q (q (q (q (q (q (w 0x16bc44e40c3817a 0x15244ff8a1d0856 0x14cc0c3c95b0a96 0xf4280870d0a6a) (w 0x2f944674253840a 0x2874215844d0a6e 0x152c2a4885513fe 0x84401e899501de)) (q (w 0xa5e1028de5006a 0x28cc12985e51bc5 0x3742128a2903da 0x8146f280350422) (w 0x61c29a4253852e 0x14044ad870915ce 0x61c68c8252830f 0x61e1028de5007a))) (q (q (w 0x2872129c5e5103d 0x152c2a489ff13ae 0x33442a805b009a 0x81401e8211030e) (w 0x194a0c3c0351bca 0xa6a108c46d09ea 0x84a14bc2710e66 0x112c23582970aea)) (q (w 0xc403b88550422 0x194a108c65b0a02 0x61c32d821117b2 0x37d41028de5006a) (w 0x3540b54035840a 0xe7418640d5819a 0x14142ba418781ca 0xa5e2a18a0e8423)))) (q (q (q (w 0x309201ac205006a 0x6dc20442058532 0x7cc129441b872e 0x114e2d789d484a7) (w 0x365a275c5e716ed 0x112c30445758b82 0x195c5c18dfc8be7 0x290a329c54713fe)) (q (w 0x194e32987338a92 0xbc41ac6a708ed 0x356429782411b66 0x310c2ad85830a66) (w 0x1b245fd895b11ca 0x1b4c28986010a2e 0x10c401a864d1636 0x160c28a48cf9bfa))) (q (q (w 0xca45948362924b 0xd8e11e83090ca6 0x1cf421f86b91501 0x1abc2b6846d0d16) (w 0x2354163851309f2 0x2e8420484250ce2 0x203c45388d91382 0x2b643d48aef10ce)) (q (w 0x7cc37287f10fee 0x1fde31383910cae 0x10cc6218a211a89 0x145c56484a70b06) (w 0xc340c380dd11f6 0x2dde386850112b6 0x235435189471899 0x2e842258bbd153a))))) (q (q (q (q (w 0x2b643fb880f1466 0x271c1c881bf16ee 0x290c3bd8789148a 0x14f450785010a92) (w 0x26bc4678a2903e6 0x1c84541436386c6 0x295c52d8a3318ae 0x2034407861903ee)) (q (w 0x21d4266825b1bde 0x12542978475123e 0x160c621889d09c2 0x129c47d84330ada) (w 0x39407385171592 0x28f44ad80dd01c2 0xe44372850113d6 0x271c32d877b148a))) (q (q (w 0x139c4d782ef06ba 0x17046e1887a8fef 0x21d629a852f1be6 0x9a40c282150c0d) (w 0x7c68e807b0ada 0x1b6438d8a70830b 0x380407680d111f6 0x1bdc0c28df310aa)) (q (w 0x21d42258a3307ae 0x247c2048adb058e 0xf1c52b880f114e 0x1fc456c87a90792) (w 0x6fc3fb831116ba 0x26bc4e3839105de 0xc5c273835d148a 0x196c2a48a430ef6)))) (q (q (q (w 0x28f4372836312f2 0x28a401a865313d6 0x14f45078501119e 0xd8e1ad8732830b) (w 0x26541b1814912f1 0x233c29e8a0f030a 0x17fa0a4cdeb0ca6 0x10c43288d430da6)) (q (w 0xd8e2c585e0830b 0x181e28280ef0a29 0x16bc06786c70ad5 0x194e28081d108a6) (w 0xbbc0d980e516b9 0xe5c37183cb0e67 0x36cc32980f88fef 0x141c2be85151a3a))) (q (q (w 0x21d62808c9e8ca7 0x233e23f84890b2d 0x42422c6511089 0x23d244ec89d088a) (w 0x23562ad84c30946 0x34e24f5c57d11e9 0x42a51ec9ed166a 0x2a5c30e410b965e)) (q (w 0xf442574a978de2 0x23d25bbc397166b 0xb440d64c258b0e 0x1bd46208a96835b) (w 0x18744398807043a 0x170444e85348c3b 0x45c2808c37173e 0x31063bd8992952f)))))) (q (q (q (q (q (w 0xeea626c4791019 0x315e5738115021e 0xda26f1c00b01f1 0x25c21b4c80710de) (w 0x6a4595486f89ca 0x2cae3868dde92e3 0x25ea6efc45703b9 0x1dbc4c84de5822e)) (q (w 0x37be3c489909bd7 0x22ba6fac5471305 0x1bd43a888b506d2 0x185c02e8b5e86d3) (w 0x101452748af8c2a 0x250c21588f4880b 0x17ce2808bc90be6 0x35a44728c9f13d5))) (q (q (w 0x17ce28085f31a52 0x14524f5ca9b11e9 0x27ac2be8453019a 0x25744278d8b110e) (w 0x18d438485e71792 0x17cc4c186291596 0x1b622f9c6210a02 0x34429986298aca)) (q (w 0x35c36c484f819a 0x145c2af8dff13d7 0x1c24280884f0a2a 0x1c246f44acb8bce) (w 0x1d1633e87449a53 0x337422588d508d9 0x15242f989869bd3 0x24c420b845a8be7)))) (q (q (q (w 0x37e62a589829bef 0x2a2a437c57d10dd 0x21bc4c34a8b8b42 0x33126fec54910df) (w 0x24a42454cc58796 0x1bc425f82b50e42 0x60452787550d62 0x215c3e88a5b14e6)) (q (w 0xf442eb885f10b2 0x376a390c71d0b42 0x14f443748578dfe 0x24a6260885690b3) (w 0x1c845158de51205 0x237c4f680fb0372 0x15b44c685831aea 0x23d426a8b3d1882))) (q (q (w 0x21644c284a31252 0x26446f7897d10de 0x3002390c8d51bfa 0x216636d86e9111e) (w 0x322a3a5c6a70e95 0xf443aa486f98e6 0x171c47a488f8b42 0x43c44348d58b82)) (q (w 0x22746d788f498e7 0x298c6624c8b924e 0x2d5623f8b5494c7 0x31046f2c5491321) (w 0x19b44e54dfd8e6a 0x1c566fe87149bff 0x2e92694c6371a51 0xa7404b4ba58386))))) (q (q (q (q (w 0x155406584fe853b 0x13fe22b8d3a8197 0x1c3418181110689 0x1dc22484709a77) (w 0x113442b8de488e3 0x144c2c880f89bfb 0x240c46a842b094e 0x26442f9821b07b6)) (q (w 0x1c1437f8599132a 0x1c544c985350a62 0x25ec226800b0026 0x2572700c5011986) (w 0x22544eb8807185e 0x17cc6fe8711130e 0x26444c583db0db6 0x1bfc384852d132a))) (q (q (w 0x1c544c986e70e0a 0x1404661897b089a 0x380408a8903009a 0x381e2f9821a9bfb) (w 0x154c2a6892d0141 0x1f14419813708f6 0xe5415587e70f66 0x307c0c0817f072e)) (q (w 0x1f442018407190a 0xe1445a880d100e 0x25f40d48d3908f2 0x1bd41ed8e071bde) (w 0x1c544c9851d131a 0x3ec661897b007e 0x166470081151206 0x14044c18dfd1ab2)))) (q (q (q (w 0x11bc39085128143 0x2844ca8bf50856 0x38040268dfd1ab2 0x2862808983089a) (w 0x261a155c3db0435 0x9d2203c7871bea 0xefc2738af50eba 0x1a144bd80d11732)) (q (w 0xbc46f8a3d01f2 0x11dc295856d0b22 0x10ac276846d0a26 0x1c7439a8501094e) (w 0x261c3878def12fa 0x262437083d70f0e 0x101c32b85991882 0x3cc6c7447b8dfe))) (q (q (w 0x19c426686ae8a57 0x1c842ad86790b9e 0x14ac28b8515084a 0x205c4318971058e) (w 0x293c46f88b5115a 0x235448183d10d0a 0x117c32b80a108f6 0x1d342808599080e)) (q (w 0x1c3c6f7897d0e3a 0x262c3788787130e 0x101e62089890dc2 0x261c493889d1be9) (w 0x11ee28084a70f0e 0x1b6421980d7110d 0x11ec244855f18e2 0x1bfc28085170a2a))))))) (q (q (q (q (q (q (w 0x35d46ad885707ae 0x195c23b447b880e 0xbc39088cf18e2 0x14ac6d98d1d0076) (w 0x101c6ad8d7508f6 0x1e1c62087350a02 0x3541508688880f 0x98c26681d70d5e)) (q (w 0x351424a852f00fa 0x23d444e8c8b0702 0x1c842c18887162a 0x145c28a84330ada) (w 0x1a1446f852b094e 0x284273897b0796 0x189438c895d1306 0x1b8420386210c4e))) (q (q (w 0x1bfc28089271312 0x6fc620871d0e6a 0x37bc4be8787130e 0x275206ac98b0e1e) (w 0xbc2cb8db30ab6 0x1c840558477095a 0x35a421880a10a56 0x1cd437f845f1a36)) (q (w 0x2ae32587871882 0x356c6ba80cd083d 0x2ac6fa41d790ae 0x2ae3c3898701aa) (w 0x4545e18b550879 0x13fc22b818d08be 0x144c68e86ff0142 0x35c46fa40d58a02)))) (q (q (q (w 0x347406a852b1b66 0x1e1c4c3874d0a02 0x37a44c140d58156 0x261c06a85110a8e) (w 0x356055863f0f0e 0x354131ccdd1be9 0x3560558787130e 0x85419c8ce312f5)) (q (w 0x351426386950c32 0x23542ad890311ea 0x354253851504c6 0x261c055863f0e32) (w 0x140462086ff0f0e 0x37e206acde50157 0x45463942638856 0x101e2a489868543))) (q (q (w 0x2f6a23dc0ab1322 0xe2c2d2868f051a 0x381c49f86790e7a 0x22341ed886314b6) (w 0x10cc15087111206 0x262428b897b084a 0x23cc68d85370e1a 0x2f244c5854b1306)) (q (w 0x15f446f88f50966 0x26344bf856d0b16 0x264436d86e90be6 0x22444c9871d0156) (w 0x140428a850108f6 0xa34131851a851b 0x101a131c0ab1322 0x264414682630b0e))))) (q (q (q (q (w 0x327c23d42638156 0x2ac4c88df90a02 0x14ac2a580a0851b 0x160c5ba42a191be) (w 0x154e0098de288f7 0x157e28988930ad5 0x137c6d9803b16d1 0x152c4c1889d0a6e)) (q (w 0x2ac4c8892711ea 0xa3406a898704c6 0x53c329403b829e 0xa8406a89870076) (w 0xee055899104c6 0x932055c4f3017d 0x1de44ca40bf8db6 0x14ac28a40d58076))) (q (q (w 0x286280845f0142 0x101a126c43b1901 0x260a131cdef01aa 0xa364c38547153e) (w 0xec4ca8bf50b6a 0x2b22150c5010ada 0x101e2808d1d03ae 0xa3401d87751329)) (q (w 0x37e2146c56d0a02 0xa8420389910142 0x28ea295c9270ada 0xefc445876515de) (w 0x27b437589cf0e22 0x262c4c48ac70e5a 0x33746b4889d1326 0x10fc2a589830e2a)))) (q (q (q (w 0x14ac46f81b31bb6 0x101c4c885f3051a 0x15b4131897d0542 0xec4ca8705124e) (w 0x273c3458b6e84c7 0x26244f68a810e7a 0x26543828d690142 0x223452d82630076)) (q (w 0x1b6c388888b15de 0x262c37587151326 0x3092131c5f319ba 0x6cc131428d8afa) (w 0x28406a88df12fa 0x10fc2a48987051a 0x140452987050a5e 0x2cf2050c03b132a))) (q (q (w 0x28605089910076 0x151c4c88771130d 0x265405089830a96 0x28846b840a18076) (w 0x119c27540d58866 0x194412d82610c36 0x1fba131c6fd0bce 0x1cf42d3825d093a)) (q (w 0x252c5b887510e76 0x1fc43d48a73114e 0xae2146c71d0de6 0x3762149c36f0526) (w 0x39447542a189de 0x10e404684b08573 0x3f408083c2811b 0x3f4080879686df)))))) (q (q (q (q (q (w 0x1c2c227866881fb 0xf0e28587f48203 0x1e7a258c50b1639 0x14ae17d83210672) (w 0x8cc29c82c10691 0x303422c42c18e16 0xd2426481110036 0x1cc4009899b0c2e)) (q (w 0xbec28286d906f2 0x14aa29cc70b0bce 0xdec1b9853901de 0x179c38585050db2) (w 0x33f413f437b85f6 0xdec00c85e70466 0x9fc18e8d248467 0xbec06682c1068a))) (q (q (w 0x179c119837b0032 0xa7c19242c18e16 0xb040aa82090bfa 0x1c2c00c837b0466) (w 0x120aac2fb0bce 0x2d5c00b4233974e 0xde436c85031b2e 0x184c22c805b0692)) (q (w 0x32d467e827f05f6 0x1a5438582330bce 0x17fc5c6841c853f 0x322434e85fa8583) (w 0xa7c30d82350582 0x1c2c11981550bce 0x107c10582c0853f 0x179c30b8615046a)))) (q (q (q (w 0xde6385823302aa 0x107c2fd869f08d9 0xa7c0808ca90862 0x179c385823306f2) (w 0x1a7430a423382aa 0x82c644841f0bf6 0x1c2c2f381550582 0x30a434e861682ab)) (q (w 0x1c2c2f3815503ce 0x1c2c22b866882ab 0x179c1198155053f 0x150c48b41558c6e) (w 0xb066058a0b0467 0x308a1bcc70b1b81 0x8261f083a10412 0x2fa21bdc1a911ad))) (q (q (w 0xfac405452b8232 0x17ea1f5c2fb16fa 0x16442a945399b2e 0x17ce36b8ad30a26) (w 0x145c28985830aa5 0xec427546138a06 0x18e42f38d970a72 0x37c36985168763)) (q (w 0x13e4351807f005e 0x194e320846d08e6 0x208220dc2d10835 0x2c9a334c41f083a) (w 0x216439d82ad093a 0x154438e86e90db6 0x225440b871d0e7a 0x222c539888d14b6))))) (q (q (q (q (w 0x12f436d86e90e22 0x2602156c93f0436 0x65a34fc57d0b0e 0x16246d8413d827a) (w 0x18f631e8d8a8e2b 0x2caa044c28f0111 0xea46d547218b6e 0x1dc60e58d7e8ecb)) (q (w 0xb623bcc11714c9 0x18dc60742d98dfa 0x1c9637a87248f3f 0x13da3d9c5071bad) (w 0x1c3464e44f78396 0x11ee281847a8fdf 0x2af2104c3e30411 0x114470143e38dc6))) (q (q (w 0x202e3848c568feb 0x122a410c4c31251 0xbbc230448b8cc6 0x221e5118b2488c3) (w 0x25323d5c1c30f55 0x12a425048918922 0x12a637188508943 0x94a428c62d19a1)) (q (w 0x288c1f542538c4e 0x224e3758d6287d7 0x21ba46ac6e11729 0x3d4255486f8dee) (w 0x237e3718dce8957 0x289a0d0c1a112b1 0x1d1247aca310c46 0xadc3324745885a)))) (q (q (q (w 0x502481c6af0c2e 0x139426941418606 0x2fc1458b38922f 0x22543d486db0736) (w 0xfc2493c88d14b6 0x236450943f184e2 0x154439e49299422 0x31341db492d8e3e)) (q (w 0x2ecc5708560876f 0xa0614085f09297 0xf861a583e10681 0x2536371839d14f9) (w 0x6144accdb51401 0x82c21d80f7175a 0x5c22a879e92bb 0x12b428184210f3f))) (q (q (w 0x25c628d85170422 0x1bf42f38bb90f3d 0xa8604882a08f3f 0x333c0128021103d) (w 0x8740638b390496 0x860f985e505de 0x962be85871971 0x19c45398ae50d5d)) (q (w 0x273c5b1880d0c42 0x25ee36d871d0806 0x6cc1e58af31989 0x25fe0768c2a92fb) (w 0x14fa0dbc1b71509 0x13ec678498386b6 0x262e12d84749313 0x11824c6c2ef16b9)))))))) (q (q (q (q (q (q (q (w 0x1ffc56c8b5b01ce 0x118640188710fb6 0x162c69543318662 0x264e21d8bac9323) (w 0x266e17d834d13c1 0x15fe09f857f0ad5 0x2786281857d1a1d 0x14ee40388170a75)) (q (w 0x1c624f6c2d1162d 0x370c2374a23869e 0x28f617d8afe9477 0x1b7431185e518ed) (w 0xaf631f82bc94cb 0xe5433a8ddd0811 0xec4ca4a7d859e 0x152429e8deb130a))) (q (q (w 0x19d414480be950b 0x21e2144ca5b10c6 0x19146854879889e 0xee01d8984953f) (w 0x2af61c382f50bdd 0xb6a21cc4390a35 0x1ec23b42db85c6 0x14040eb80fe958f)) (q (w 0x261e542898695c3 0x35bc2324a858f0e 0xc458d44658a26 0xb32572c6d313ce) (w 0x1b841ca82cf02ce 0x24ce1e5893282cf 0x1fca542ca851b35 0x2a1401d47f3811e)))) (q (q (q (w 0x261654289848077 0xcaa050c5b50141 0x87431586c119c2 0x1b0644a88070796) (w 0x26544c280a1130d 0x7fc011403b8076 0xd8a050c5e70e62 0x124444e4985838e)) (q (w 0x26562608cb6930f 0xe8401d44a5894a 0xeb61d6803a8743 0x3262542c49916cd) (w 0x374400b4af381de 0xa43934aff8f66 0x179c31b8cfc8053 0x2c961ed8c2e963b))) (q (q (w 0x20b2593c54b13f9 0x2940e1819702c2 0x2b640958a7e9657 0xf2c15f85ef0ffe) (w 0x2cf61c882ef0dde 0x293c3a884bd10ed 0x1ea429d8b3896af 0xf9e1f383a28a77)) (q (w 0x2ce63038d1d1095 0x183c28a8503187d 0x140c6b34b6781ea 0xb525b4c5150a36) (w 0x3cc53c42d580da 0xcc610e833096df 0xa1c5a1832d05a9 0x1184010824b0cc2))))) (q (q (q (q (w 0x189c64782e9018e 0x87417786f103e6 0xbbc2308c08818f 0xba6082859a85ab) (w 0x267a196cc670315 0x31a40c3446194fe 0xbbc37b83308b37 0x2d0e1ce85f68663)) (q (w 0x2b122bfc5b10afd 0x2bee39685bf15f6 0x2dd60c58b2f14a1 0x15b439b81e10a35) (w 0x1c142df89d483c3 0x2abe2c38aae8e6f 0x6425cac44908d9 0x11ba267c195099e))) (q (q (w 0x1a225d9c05d009e 0x112c43d4689895a 0x16cc6ed4bb98c82 0x11142d984d297b7) (w 0x2f6e2228bda89a7 0x1bb637686eb1409 0xcfa5f4c4470c11 0x24fa5fac04f009a)) (q (w 0x114c44e4c098d16 0x30363868111179e 0xe6c05f828b0619 0x20408984ce817f) (w 0x32ac060802d02c6 0x27c20b1c4e9014e 0x1452267c78d0a92 0x303e2808cc3117e)))) (q (q (q (w 0x145430387170841 0x4440a888848e2f 0xf8402c85431402 0xc82611c94105f6) (w 0x309617d834b019a 0x464615c5431401 0xea46128897110a 0x308e17d834b1846)) (q (w 0x308c612c70d1855 0x1d943354c238076 0x28021a5c2fb0696 0x86c2cc85a9173e) (w 0x824488834b1966 0x309462383bf07ca 0x152450d8c231282 0x82601d84cf0f1a))) (q (q (w 0x1e340a487771439 0x8263c182090eee 0x28721a5c02f090d 0x1c3454b44cf8292) (w 0x1d9624d89de8cd7 0x7fa13ec57304f9 0x21ac4cf4a978bce 0x21f43f8845714e6)) (q (w 0x1b641768305061e 0x94405085031786 0x17f429c863d03da 0x37c345869d0d2a) (w 0x26b44d086e30722 0x1dec3c38023135e 0xec4cb8a970ede 0x179c37e835b06ba)))))) (q (q (q (q (q (w 0x2865e2892b0c72 0x32a418e89711a05 0x179c37e863b0862 0x3612128cbc50c72) (w 0x13fa31ec99f0f0e 0xec2435c4571962 0x2b2c48c8d970422 0x21ac3fa892b10fa)) (q (w 0x179c31c80a10a02 0x37ec5c640a18dfa 0x18f431c85e70142 0xec62a389fc8143) (w 0x6a31ec6bb1131 0x10c45da44b18962 0x15962b284d08feb 0xc0c28481210a66))) (q (q (w 0x1fd414f8a211912 0x79401e82730a7a 0x1a742fd85fd0bba 0x55437e85d91632) (w 0x1dec31c85e701be 0x142409047f58142 0x179c14f8c890606 0xce429a486b8c72)) (q (w 0x170e2e18bea9133 0x4824b8c6bf1755 0x2b9a2aec7310aba 0xf44358a210aca) (w 0x9cc33f85fb0bfa 0x15962f385d90c72 0x19f41808ab10f21 0x34a42b285dd04fe)))) (q (q (q (w 0x18e465a81550dfa 0x1e1c4a0877b0bce 0x158c3d583b88acb 0x51c3988b4906fe) (w 0x22120a3c301146e 0x131c26581431af2 0x2e8446481470f22 0xde44538339102e)) (q (w 0xc045d586170c2a 0x28dc338867d0d3a 0x179c65a85dd04fe 0x26e41c8896b1282) (w 0x36d20a1c1550076 0x50c33f85fb0862 0x244438e8bc50dfa 0x28742b28a011296))) (q (q (w 0x26e41c885e70bb2 0x1e2431c877b06a6 0x50e3c381550076 0xc3c176850d0db1) (w 0x232c2fd85fd03da 0x229c3d482730cfe 0x1b8c50e856d1802 0x58a0a3c3530722)) (q (w 0x1e442cb84470386 0x1aa418086150aba 0x9fc51b867d0d3a 0x2e8446481470bba) (w 0x15b460088a7102e 0x28044a589110286 0x26e450e83910aca 0x1b8c3c3894112d6))))) (q (q (q (q (w 0x176465a877b06a6 0x18e42f386fd0f12 0x1fd405081550076 0x782050c0a11632) (w 0x218c57487e501ba 0x45427f414383e6 0x58e4b88310828f 0x7860f98ad9075d)) (q (w 0x7860f0856d11a9 0x2a72187c4dd0075 0xbc040437f8da6 0x20ac04984f30186) (w 0x31e46ba84ff0f22 0x85408b8d77195a 0x92c4648911058e 0x1f5c5d0856105d6))) (q (q (w 0x18cc03881e1101e 0x7cc4a086fd08be 0x1dbc50e8501047a 0x28443bd83530722) (w 0x20631f89a10142 0x3545de86a3153d 0x26844a0808113e2 0x2b641bb84a88103)) (q (w 0x6ec1c88409101e 0xb443bd850306a6 0x13e427688c90f22 0x1dfa049c9f109c2) (w 0xa345d78bab0d16 0x1ea40b3880f114e 0x3942a281b315b2 0x30e38e83910dca)))) (q (q (q (w 0x21e444284331695 0x15b406e8d9e851b 0x203c56c84a9061a 0x9e414688c91742) (w 0x252c48880c311da 0x1dbc1a98a1d0722 0x18fc4f880930ef6 0x7cc50a89d11342)) (q (w 0x20450080a11422 0x2060408a010a82 0x204049c7891371 0x2045a7896a8103) (w 0x288c01d40819342 0x1bf44d080810187 0xe444a540818c7e 0xdde0d48d8c85d7))) (q (q (w 0x2021d7c3a502e9 0xee62a380818f0e 0x158e27084ed1231 0x96c4af84dd06bd) (w 0x1ed421589191946 0x2040508563153e 0x1bf431f87190f12 0xea2b1c99f133a)) (q (w 0x276c5c28685192a 0x158c2ad85c1120a 0x268c370808119ba 0x1c743c489970142) (w 0x26744cf876f135e 0x158e040853d0772 0x8bc23a86a30c31 0x1596227835f00ee))))))) (q (q (q (q (q (w 0x158e2b1877b1359 0x20437e83371131 0x381468e45d98ac6 0x212c2178a9e8bbb) (w 0xa7c6488c3f0d46 0x1bf4369850701be 0x2f3c3c480810c7e 0x186214fc5630896)) (q (w 0x21ec3518a8d0bb2 0x2f3c14f8cc31096 0x1e242b1863f0896 0x1b4c6488e04853f) (w 0x1fea217cb6f1a56 0x2041dc89b5053e 0x1a8c046429f8f12 0x297c462856d1082))) (q (q (w 0x2bd45d08c010606 0x1ea41df880f114e 0x3741868cbf15b2 0x32e441585990d06) (w 0x45c63c8d771aea 0x2e141c881f3121a 0x377c01d8967160a 0x2e0c1a783550bb2)) (q (w 0x24e40df86e10a02 0x28437e89f313de 0xa7c2b180810c7e 0x1dec04083b10772) (w 0xee629e8080811b 0x1bf4511408d811a 0x194a2ecc5630c7e 0x112c6ef893d01aa)))) (q (q (q (w 0x1c641aa80810a3a 0x18ce2b186fd0c7e 0xb44406863d1531 0x1864463868b1742) (w 0xde41df844f150e 0x217411a81010daa 0x166c4758279085e 0x1c745c28391121e)) (q (w 0x28345018969177e 0xa7c3bd80810142 0x1c641aa85d90076 0x18cc2b186fd0c7e) (w 0x202046c3b9011a 0x2063b7808d0292 0x13c046c6a308e9 0x2041948bc31a92))) (q (q (w 0x98c04640a18bce 0x10ac251898e8203 0xa7e5af8b2c846b 0xee617f80ef0649) (w 0x10be17781f3103d 0x158e28d80f706bd 0x14fa267c787099d 0x1dbc26745d986ba)) (q (w 0x4470284388c67 0x18f61c88a7e8873 0x11d2329c3c11579 0x11cc30c867f898a) (w 0x16643598aa48d07 0x1cc62e4880a8d53 0x29cc30b868b1989 0x30043d1889b042a))))) (q (q (q (w 0xf242f7477f8e3a 0x1d5459782be8fcb 0x14bc29a859901f6 0x112c30c868b0796) (w 0x215a3fac0810dfa 0x2492228c4510b8e 0x2f7c5fc481f8a06 0x2041e5863290d7)) (q (w 0x186407d84929133 0xdfc2de44938a6a 0x23aa1bfc0810652 0x13bc23b45bd8b26) (w 0x2941fa819689df 0x5ac04783ec832f 0x284523416b832e 0x42430840a18c8a))) (q (q (w 0x184629e8a0c87eb 0x2f7c23948c586a6 0x1a8c2ed4919889e 0x36da2edc64509da) (w 0x28ac3fd49258022 0xfdc1c083f5118a 0xc40ec82c3064a 0x204267832900f2)) (w 0x14f442e41d9970e 0x37c34b81d90587 0x204194811f0c8a 0x23f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,9076843046386605293731),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(16,2576153253188748146221171624812585),(17,609136625549358421578226147490),(18,1013431426019295304),(19,10920940888539839766533),(20,262470492037476336092465086485),(21,128450877253388956818538501),(22,7674638256168252850309),(26,17047003262),(27,564563529583925776382690467982),(29,1474612),(33,14093884494345342033979),(42,6494006103054195196039),(55,1117002668415320073),(57,178283314408939000453610389508),(64,16711999542),(68,1207024624592855044),(70,1076487867780874376),(73,136904230830144),(74,108313439240333),(76,8301940153461960220805),(78,389300641935207681905832873525591345864708),(79,389300641935232441916208542080267184160785),(80,9187519006128851173544),(85,7563957791725995540620),(91,1491011),(95,940927521831035346569444827156),(97,1121531562716225588),(99,314471832627739592005039595561),(100,66498484090639526938181777),(101,262472003489930288054682533909),(106,8523364146487838040226),(108,139102315380893),(109,968374535534575763),(111,9187550532977523703905),(116,11363649242107862032389),(126,1787965338030366724),(127,1026936177184374916),(128,5050911796774265312179642172907689),(130,1787965339640979460),(133,14130777965446639697951),(142,117659959279767),(143,7013023629103488215982920600514505002383274380986804417205407988920885340),(144,9224493560170953719986),(158,67102393593621030745907342),(160,8080498149338322731155),(161,1032479775680835256239520129065),(163,1040449725516734599),(164,17046683745),(165,11363757365882650009629),(166,4685909879624235917343),(168,118210990350469),(169,708130115659372115451963482134),(170,127008962437301),(175,103914654621847),(177,7708078258235046549356053585633300),(178,9298154414233064145051),(179,37783433323410446352719904),(181,347124904149781452896249896242654462771345),(182,67405731727066671241920652),(193,89620802142363),(194,1121522214786859156),(195,1387177408263913501),(197,1396185707164639263),(198,1108003719927357575),(203,77077212143019243320066193),(208,386578382959305066761281567924922548912145),(214,38388006850631808145678353),(219,11806208975237504278545),(224,11806353092076122742801),(228,125357748822163),(230,905324692319305875),(232,123709756727444),(234,74961333834901890245099640),(235,9187478466033005797508),(237,94001324810660692282327078),(238,118210789040263),(239,15053034108739421585474),(240,126035128849273409461723177),(241,540419908648873741938555603450339256508437),(244,89618586804285),(248,89464348029149190027550728),(253,10773348927599706152964),(255,125909249401001),(258,108312969576589),(260,869295341517209652),(262,810742502202318980),(263,1026915284316102788),(264,13154820243),(265,1026919682631049348),(268,2150190453584585897409895756611588),(269,4686036011203080994878),(271,10920940922624901677063),(280,7010591510958125006983),(281,14362935417),(282,8523391170284894077097),(283,819750800968704134),(284,11363649245956354228265),(285,1035923583082487942),(288,896315842521899142),(289,7181353014),(291,16711999672),(292,1693419988264484965),(294,1031445275376517253),(295,89464532510089730620424200),(296,9187519006128851034274),(297,31133566403653505653219348),(298,9187514494832574906515),(299,2576123542324171682469133957726216),(300,11806479210458210877493),(302,14905541226988472623148),(305,75264155698207547941265545),(311,1806001728584532012),(314,1035946123473518759),(316,100615985537171),(318,2576175538225075449395465035399212),(319,102266259734690),(320,881448370804924729788666880045),(324,8458079279276121550873565743300653),(326,574474001959577396643122782304),(329,105016045478050),(331,139652339056761),(333,1071984268623061157),(334,918838238302544004),(335,70126220825224989205995654),(336,61964864567030738534408327),(341,38388007003775639509983263),(342,21104030033899525819814915468903825468),(343,108203214755541699262930991),(345,3568263527607189246879915393821370851401130001),(348,963856087936049173),(349,9076626847213997645974),(350,616568497025439361027473211526),(351,11437553318590417379350),(352,16644751560),(353,963850593599783009),(354,71937838568131166416920721),(357,1044949476249239623),(358,114852565098911131977130029),(362,3800484176835083935785),(364,9187550532427432140998),(365,102266460979345),(368,255035295425001063863829135382),(372,2576128492272046993798201084141572),(373,4686035992508765741087),(376,11363716799951167463444),(379,1035941177416278183),(380,14646976032994075500562),(387,125908846616709),(390,1387141674136010772),(391,1026874047126208553),(395,136905774579798),(397,139099496185896),(405,1396149973036613654),(406,4686035998005652791327),(408,3800484172986658922518),(409,2810177),(410,21103725755664602793293956060455157782),(411,1121523314164293729),(414,1400686012485501032),(415,855785096552431766),(419,828761848849604741),(421,7637681711578803675270),(425,138555176222816),(433,1013431975908999325),(436,314473646274736963220564008998),(437,1049454175321366676),(439,262463238002884740210099412996),(440,122060220711091),(442,136903559987286),(443,314471832295536066892524675092),(444,8523251546600273862791),(445,711654507393851420),(446,2150173131189928875084353894891550),(447,9187518998432269533334),(450,13023973324872827199510),(453,14020088509750529450013),(457,299617157098853714179731783716),(463,2535603289261842429467073706270749),(464,869298643609600052),(465,869298643609600157),(466,851279847053607069),(467,626464157218677831915835392145),(470,139101174472756),(471,544748327599101491687795622028),(472,138551887888481),(475,314465182133594509408584589334),(476,103366241058963),(477,74357129229031411410845828),(478,19647332212727234408218646),(481,9076816019291618295955),(486,16979329088),(491,15436906723),(495,311992928758686608703401328670),(496,609124836751527081486377599138),(497,11363757328498919055401),(499,7121303503895436451997),(501,74356022284786947610296468),(502,77075699505508196780597405),(504,1135012671898640540),(508,262463237744594295481530769412),(512,945882908765622199109221318703),(514,2576175540340363448195508410384416),(515,1121518367771648162),(517,127008492937366),(519,1013430326641557663),(521,80273342496835),(523,1108007568822427783),(524,7563957791726800871560),(525,11806479192864413949969),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(531,107598678045244540498288645),(532,1459208065542299652),(535,257522057164172480027539349524),(538,76775349870719781553152165),(540,981897979001733253),(542,1026932878649892996),(545,12027664488512367419398),(552,1121523315238363295),(553,1108009218089869462),(556,963883583378350214),(557,1035941177416278150),(558,1035945575865442438),(560,762635748446321472065432363028),(562,616564265711256713582966374568),(564,8302025738897511932049),(568,8449545648294411444359),(572,15237582613718174720022),(573,1126021967331451037),(574,15053020595190753755202),(576,923326993851793540),(578,11363757363134139375652),(579,932334193106534532),(581,4095636594410358423596),(582,986377388634980484),(583,14093884496543895789647),(584,119860593524899),(585,51512574898757573306689625389502283831),(586,9076766473647598149791),(591,609136020496080754006604038278),(592,76775349870719781284741294),(594,8744738593318865789014),(595,14094540948),(596,15385147558008749203492),(597,564567156213756615689453699229),(599,314474553190408538990710325280),(600,74357276762474696936931475),(604,2150170653798176453410861072367660),(605,1013428127618293917),(610,1076480171736342663),(615,17047691390),(616,1144052860663316666),(617,71939388270291888180371598),(622,1026920227353051177),(627,16711606441),(629,1121523316177797284),(631,8560212598638916018312),(635,8302025743298309906577),(639,1040449725516660871),(658,32947139744644019507281964),(661,8523364137141049639047),(664,122060220711062),(667,1013428127551529110),(668,8707908163813708087502),(669,8782575547291691768124030245576745),(671,136904701313193),(674,93091014645392451370721300),(681,98966516703367),(684,126035128804232467466305562),(686,75264155698218545339392178),(687,5071152112789361013403091452731526),(688,1441221704109490207),(689,66498152067274344248967301),(690,574474001110955102864768663687),(692,1013428127148531847),(698,8449613206687204286623),(701,262472305979671133941301526556),(703,9224385467181551575197),(706,1139540462795194525),(717,4686035998005518434333),(719,11363649248705133256724),(732,13134550210372281212969),(734,1139532216121606172),(737,77077101530108795473338518),(746,14020097521897922011165),(748,136904701386921),(749,616563963369139369228646334665),(750,115462546628741),(756,999917328669073543),(759,292173496603584993957834391574),(761,923345687831535751),(763,4464580473187998277652),(764,1026940575633997924),(771,14765432979),(772,1040455222471213252),(775,112713432014996),(776,138552827412577),(777,120409678053511),(780,1071984270166769830),(782,38387453520386983515840553),(783,1040445876622377156),(788,9076816020391130185906),(793,2039934),(797,127008962584740),(798,11363757335096324431892),(803,8412679167448890220630),(809,37783285587324972227100694),(810,314473646274736963223181254703),(815,945856316234855744563084771390),(818,609138438975003871658447847592),(820,69822882403525879189782660),(821,9335020885730118615199),(822,14093884494344268242975),(823,1139536613296603300),(827,8523220018653901873302),(828,107598678076773038438522948),(831,591805464519635168421253021831),(833,574474001738184940913291231367),(834,37783433390982034291671069),(835,4686036011203080773682),(836,1135037413527888044),(840,11474167580812160262173),(841,314473344264642967556929617951),(845,9113547359708362563741),(847,1117016417478754424),(852,14094316844857841688631),(858,1387154319325175837),(862,1107989974287311011),(864,7647018130938571280943393435738153),(866,14765744324),(871,299616552193046385068060434461),(872,1130507972356915350),(886,126458199482487),(893,9408961004756541432034),(897,1148555359436914878),(905,15089733919010300411908),(906,139103053660256),(907,8117382634685338910854),(912,123709488029855),(914,1720444882952609847),(915,262470492037476336092465086468),(916,75264155698215245596508328),(920,9408879927314166833284),(921,35061247124809994245414941),(923,140202431144086),(927,1711436585126035516),(929,140202430685341),(930,127008962617545),(933,1139548159443869884),(938,1720444884026638398),(939,2576165636215955190222519139557405),(941,1148549311787319474),(942,138555311251631),(943,138555311210687),(944,38388006895667805359087654),(946,4021714505176413519878),(947,3121461),(952,8301967182756440096913),(953,14020520895449146540148),(956,7932969247590541836447),(959,2743307479841811794637411657193225081097478194),(965,74355727132377067642077332),(968,1008926177124515936),(969,1396185707164516383),(970,1751958533056086060),(971,1787965337157812228),(972,9224480048822248685746),(973,1823994134176776196),(974,1842008532686258180),(975,9187519006129992007815),(976,126035128903311657187844116),(977,2576175539735826751410799137669158),(978,1769972931565568044),(979,3514653),(980,3547445),(981,549700692145365843257385468049),(982,13909340484167639949353),(983,70126147051756743531069572),(984,3318029),(985,1108009218089869447),(986,1040449725382860936),(987,3481873),(990,3449113),(991,3514649),(992,3547417),(994,3318043),(996,262470492037476332793191841836),(997,3547421),(998,3383583),(999,3514655),(1000,3547423),(1004,105015844151461),(1005,3481897),(1006,3547433),(1007,1031427681043259561),(1008,14499618272979467206722),(1009,1783483730447679532),(1010,292173496529775496914872295446),(1011,1819512527466643500),(1012,1842030525603495980),(1015,7932955736241568268447),(1017,7674624745370176069774),(1018,41376927459826839392857149586161541173),(1019,4686035980413466746909),(1022,1896033036785582088),(1024,115758115495227372037423126),(1027,3547447),(1028,314473344264642967556124311583),(1029,8523395679379462021252),(1035,3547457),(1036,3187015),(1037,8412562077158187901096),(1038,3252549),(1039,14698127508),(1040,136903627776207),(1041,2150148367250544283765036835766278),(1043,1787978535861379090),(1044,3318087),(1045,8412697197792869286036),(1046,7674633752569565028492),(1047,126035018231867610875183154),(1048,14610298737421724516418),(1049,3318105),(1050,1067480668526117000),(1051,80273342496875),(1052,262470492148165809933201719312),(1054,756685010740740136),(1055,1026900988382969956),(1056,900800198816596040),(1057,137455463973027),(1058,1121522215256924358),(1061,864771401797632064),(1062,1134987379439861884),(1063,74357276821027540949966995),(1064,10920936402533539455012),(1066,1143994578694602878),(1067,136904097587398),(1068,4686036011203080978492),(1069,6789217068525882196125),(1070,963850593599782998),(1073,3416421),(1074,3449189),(1075,3481957),(1077,74357498236005668173193351),(1079,886458763716739102561779728391),(1080,3481959),(1082,123709488210121),(1083,269902968788186869195566759980),(1084,8560329696077853892743),(1085,1044949476249747589),(1086,819735405523927094),(1087,314474553264218049226603929629),(1088,1035908187637710950),(1089,124826092412252981700476978),(1090,1008886589873487968),(1091,76775866172376166591283348),(1092,657604719426961424),(1095,14093884489946423107615),(1096,68010121102126211715899494),(1097,36574286183420223587663913),(1099,846777897163571333),(1100,136904700338239),(1102,8043748802220925706402),(1103,1035953269896061033),(1106,15790975927630359339028),(1108,3137845),(1109,77075699519013497903227025),(1111,609138438975003871658649239729),(1112,105563720646689),(1113,74960817064825511073480744),(1115,38385793119740276307787798),(1116,74356280566225577106915463),(1117,4686022490505305563183),(1118,2109620683221846651329439890481184),(1119,99515802632220),(1121,1108003719121903763),(1122,138555176960124),(1125,1144052860663341242),(1126,14362632313),(1127,1135030266232430748),(1130,126035128835757662777286697),(1132,13134545706772720951337),(1135,38388007008281436214435871),(1138,125908511482057),(1139,1134992872366907445),(1145,9076811512392852299977),(1146,9298194966416557285481),(1150,7010591510957521100935),(1151,9076766447803705073727),(1153,4990062093292194452270971035762856),(1157,711649014467035166),(1163,8781663611061588770958),(1164,74357498236005667703390343),(1168,8117513257767505510534),(1170,8043730788922128744582),(1171,113945944534689999508381741),(1172,881482829618542753614930550825),(1174,14020088509750731038780),(1176,140202431144134),(1177,96718751479049958212427805),(1178,125909182521480),(1179,122060220457095),(1181,122060220211335),(1183,4686036011203483729982),(1185,1040455223679312073),(1187,936859236700397701),(1189,4686035992508765798431),(1190,1387177408264028189),(1191,1135026966690889852),(1192,2576128491667288936085707345477676),(1194,2150128559605231334346751075393563),(1196,123159665246304),(1198,9187509996179474653280),(1202,68915560935102388437680265),(1209,1035947774888738918),(1213,34563497908972608764486671601632772128),(1214,38387896273750158593155101),(1215,14765236371),(1216,1117012568181407864),(1217,136904701288617),(1218,1013431975908991133),(1219,8043748803320638677191),(1220,8301823051074750234764),(1221,70125372288515544475574439),(1222,287221736446443472858439221268),(1224,123708548292741),(1225,125908510998661),(1226,8043744301370278731862),(1228,609136020865056176126933139590),(1229,824258248953725061),(1235,1148541614467727558),(1236,981897982156013608),(1240,140202162643145),(1241,9076622340864584368191),(1247,819742003734659205),(1248,107598678076772488547999780),(1253,314470321470415540720478142508),(1255,299617157098853693286393544736),(1257,14905446628855839596585),(1258,1108007568822427798),(1259,1013420430365892744),(1260,139103590490260),(1261,1144014365272825887),(1262,14020088505352482988085),(1263,2804229396311583113222),(1264,125909182669001),(1266,1116972980930379896),(1267,70126147096801536703266948),(1268,8412616117600708796470),(1269,9224480046622016987283),(1270,257511175503508768520681955336),(1276,1144051210120527998),(1284,1040457421494231173),(1291,6198808639032118452264),(1296,7932987261437885997188),(1301,314474552304843223513463783446),(1302,107598678058758090038738980),(1307,860288145685758111),(1309,8043685748527271575685),(1310,7932928714644005372054),(1311,7010591510957722427527),(1315,1121527164602982598),(1316,11806208974138932191261),(1317,9076653869361651949718),(1318,6936804533563372576901),(1319,14093884498194169839678),(1320,14093884498192558907423),(1321,1148536116574019785),(1322,3383639),(1323,3383607),(1324,14093884498192760234015),(1325,3416445),(1326,14056855885013754445856),(1328,837758051981418645),(1329,7748648029807043737515856499236886),(1330,4464643549974282149956),(1331,138553766912117),(1332,16846127252),(1333,11437512784544503603222),(1334,74357461301979076927676551),(1335,1148539965200285846),(1336,4612235510911798231069),(1337,3383679),(1338,6936791021115222950025),(1339,56826191963905616159858828),(1340,115462211010693),(1341,115462211281029),(1342,37782658519626953905217568),(1343,11363757332347545362452),(1344,108203214782563847118823494),(1345,421967749342159459622661963987299036446724),(1346,14020088513050675093573),(1347,1044945627757289607),(1348,7084252354570109820981),(1349,314474552489432272435614580767),(1351,136904701452472),(1352,3449141),(1353,2548021),(1354,8707894651363880632489),(1357,8449622215535994978509),(1358,1040449725517078678),(1359,9187518998432739565764),(1360,8264965591174996852832),(1361,999917328266420359),(1362,14093884496543291547703),(1363,14093623317),(1364,8486529217774857560160),(1365,69219305189670870863904840),(1366,1112492474403037332),(1367,123708817088660),(1368,9076816018191838306482),(1369,11363739315200122454036),(1370,1139548159443697773),(1371,6789226074075533926550),(1372,136902688039081),(1373,2576128490155799620174094440783916),(1375,846777897163399315),(1376,103366442524819),(1377,792356888670508195455361802272),(1378,7933005284632488460420),(1379,8560226109437798326405),(1380,14765711508),(1382,4361173682034490242070852326752391),(1383,139654620700759),(1384,139102315061396),(1385,13758783636),(1386,1044947826982305928),(1387,15100510272),(1388,3416373),(1389,9076766473647195152519),(1390,112713432014995),(1391,860288146021327007),(1392,75264044986225605880332420),(1393,4686035992508765700127),(1394,574473397017020715468198314121),(1397,11843381719552337100862),(1398,9150409306713055330424),(1399,3383655),(1400,314472437607126708736328433696),(1401,1135006621899997308),(1402,7932955736241568268438),(1403,122060220588179),(1404,1121500773102297238),(1405,5172559208745083154613084496306308),(1406,36572293687334791498874900),(1407,9076811512392852275335),(1408,968375085894385718),(1409,7416460413525734768776),(1410,74357498235995219993215048),(1411,11400650854583918886972),(1412,1040457422433755271),(1413,309521886338902304169849552916),(1414,109964048474176),(1415,108205022599511867673821254),(1416,117659019255848),(1417,38385793119740276106379296),(1418,314474553190408538990576066592),(1419,257511175503540295367743766536),(1421,1044961022799585444),(1422,127008962420909),(1423,1044947826982289544),(1424,127557107785864),(1425,1044945627757215877),(1426,11437553339481138208799),(1427,138551887888505),(1428,1121498024256110760),(1429,549708248595942827329437540497),(1431,3137847),(1432,1720444882952634419),(1433,1121496924677243028),(1434,314474553190408538990575878175),(1435,125907571474579),(1436,8117513253919214583872),(1437,15385147574505182167100),(1438,38388007003754196415979542),(1439,1139531116677685405),(1440,11806488200064608370720),(1441,37783396443427600794361876),(1442,139103322169540),(1443,9076843046387410395302),(1446,14094442945647475408958),(1448,5132058759699407531524040141357188),(1449,11363937507118831517716),(1450,1144037465621373086),(1451,34894767858756870447681650797645953932665435963436),(1452,8486529194685113376822),(1453,11363649242107862130708),(1454,287221736446443471758726266900),(1456,9150598493085333971064),(1457,309521886338974364513270726688),(1458,4685909879623765975069),(1459,66498521042692063309832256),(1460,8117495244469245739072),(1461,9150598491985956544632),(1462,9371954918371362455710),(1463,115462211084421),(1464,14093884498194169970782),(1465,16711139452),(1466,4686035996356385349663),(1467,314474553190408538988696821789),(1468,5152341173534926836467689682354326),(1469,100617462030469),(1470,828761849185280148),(1471,11437553318590417354790),(1472,1121499673590669476),(1473,136904768676024),(1474,4686035998006323879967),(1475,105563586043937),(1476,1071983720276877513),(1477,1400637077774827528),(1478,1044961022799282309),(1479,314474552304843223513463832608),(1480,10920927395334150496294),(1481,8117414157133750182035),(1482,8560226112736668975239),(1483,900799095143669793),(1484,1126035161940942995),(1485,15348222528170928521238),(1486,37781330218939061262123040),(1487,135254830145686),(1488,1441187618913329169),(1489,623979815286658158755778363540),(1490,549710363957796167558068674705),(1491,15369576611),(1492,139654687866976),(1493,14020088513050138124341),(1494,14430011540),(1495,1441220604597764125),(1496,3137893),(1497,936859236566360199),(1498,117661166739542),(1499,10921224649953329414185),(1500,1040449725382860933),(1501,7674633752569565028488),(1504,1108013067185733795),(1506,136904701681848),(1507,13171538285660035973180),(1508,1040455223410835663),(1509,1108009218089869510),(1510,8154384229017440518280),(1511,118210789040275),(1512,9150553435095270719608),(1513,9372080983420290474079),(1514,609126650177158998776142250116),(1515,945868635180155013),(1516,1044958822098567304),(1517,1108009217821368521),(1518,1035937873579024425),(1520,139653412757623),(1521,11437512786193771044895),(1522,1013430327111630998),(1523,990906280721301637),(1524,1040455222873891012),(1526,1121527164602957921),(1527,14093884496542821785631),(1528,172884213794315999365151217887529065201710),(1529,8449437547608159715461),(1530,855785096552194183),(1531,8523251547150365401238),(1533,125907840344228),(1534,66497856797758229383905413),(1535,38387859407305049750503455),(1536,14020097521899197399100),(1537,71939277553794800009076881),(1538,140204444541157),(1539,9076870068535266394247),(1540,8818115693113439486014),(1541,16644636759),(1542,68010010372119423368839315),(1543,8117535776865288364060),(1544,14093884498194169970750),(1545,1040455222470705287),(1546,9298194926832661831741),(1547,9298059818841827450941),(1548,14093884498192089202719),(1549,7932901679850289528979),(1550,968373436358566035),(1551,1396180759832092691),(1552,269902968640626434001976442908),(1555,70126184003803232857030790),(1556,129757943210147),(1557,123159664599136),(1558,136352327540800),(1559,11437445230550092947487),(1560,1117012568382709880),(1561,120960373399709),(1562,139102315258013),(1563,139102650998985),(1564,120960373399685),(1565,9150589481488032718968),(1566,76473708644070288323240056),(1567,981897982156210240),(1569,1144034165945630846),(1570,62871559003799854209179781),(1572,74959267587872811111186552),(1573,172881887584468717800025651669693069017118),(1575,11437512784544503578655),(1576,2352920464364617543399433895665684),(1577,4259615217133407037068699517697311712884391967),(1578,14765670421),(1580,1121531562514907305),(1581,1261083214357905428),(1582,9150553421901131186296),(1583,14093884496544902029359),(1584,9076766473646994022559),(1585,1040453574143393993),(1586,1044936280432255139),(1589,9298127387684947132540),(1590,1396146124343336982),(1591,101167217795100),(1594,16979525696),(1596,574474000446782233771974582422),(1597,1607818055877165076),(1598,8523413693780588830886),(1599,2804229396313730621446),(1601,14765711493),(1602,11806488233050628382752),(1603,120960708944029),(1604,108312969494662),(1606,11806479192865621934111),(1608,1108012517094449353),(1609,10920940921525859852293),(1611,123709488013469),(1613,9408879927316784275625),(1615,123709152665801),(1616,1396151622304055327),(1617,127007486189734),(1618,2150190453584401461496005454520324),(1619,9298167939327006572692),(1620,8560320698774204096645),(1621,7637744768021773295756),(1622,1040449725315408017),(1623,108202698242201285109932073),(1625,8412724196295184293984),(1627,981902380337037398),(1629,128108607766600),(1630,905331838540906661),(1631,2576153250165031468994611160285204),(1632,74961592138865116760277112),(1633,968389382095954055),(1634,14093884496544365289527),(1635,9408956488510449180792),(1636,31133566412661804285370376),(1637,38386863053417298511839264),(1638,1008892084880941089),(1641,136352864600161),(1642,16644636769),(1643,136352394887288),(1644,1035950524204638342),(1645,13208332683068297371689),(1646,127008492937417),(1647,8560329699926614810760),(1649,4686035998005652668447),(1650,63473212966837899587181743815665393708),(1651,4624854909797813294788254985568404),(1652,15237582629113283747895),(1653,15237582630764162039870),(1654,1076487869660151972),(1655,8228216242957416915008),(1657,129757876101284),(1658,74357424376962982666748038),(1659,123709890871459),(1660,68915560935102388437680260),(1661,7932969247040450379935),(1663,309520675531379683284700364822),(1664,1117019159478968419),(1665,1121526065091354820),(1666,135254360244374),(1667,815243901531111464),(1668,1121527164602982497),(1670,14765711556),(1672,1035925232349929606),(1673,8449437547608159789189),(1674,8486511172590022500448),(1675,8302025738900263403679),(1676,9371981942711529709673),(1677,125908511432852),(1678,14765670533),(1679,314474552489265612859512143894),(1680,7268863942938726662278),(1681,9187518998432538239112),(1683,1121523316177100897),(1684,127008962699471),(1685,120959769223301),(1686,9408663734191356371094),(1687,1035953269560516713),(1688,1035953272043544681),(1689,124809201172684),(1690,72241878047169870420320452),(1691,51177428023221085793878941840464576518),(1692,14093884498192558989367),(1693,968375087236694163),(1694,1873563973359403112),(1695,139104864895072),(1696,2072663),(1697,125908175888532),(1698,1108003719927685270),(1699,2474746160557239841457292339200020),(1700,616563963369035775440288284806),(1701,11437512784544503603231),(1702,8560329699926145007752),(1703,139102650605716),(1704,1044948926493917320),(1705,99516138307731),(1706,1139548160517439645),(1707,123709487816852),(1708,1108007568553951367),(1709,136904097587335),(1710,2393557084698662332589892580884502),(1711,14698111124),(1712,1441187618913443871),(1714,124809670926537),(1716,125908847091913),(1717,1441187619047702557),(1718,125356473065513),(1720,127008023060630),(1721,16979828883),(1722,136904097587350),(1723,1108005919286091926),(1724,1044961022799741061),(1725,1107986675685154966),(1726,67103020796430335752716433),(1728,1139547059999326328),(1729,139103254282336),(1731,10330604571072852557832),(1732,136354475212887),(1736,9150292207624044707960),(1737,96725429056282854917668884),(1738,11474446838078146068542),(1739,125908712800453),(1740,66498151932146012046540932),(1742,139104864895063),(1743,9187519001181518635156),(1744,140204376522848),(1745,136347898544224),(1746,136347898544215),(1747,62870046294216368882516103),(1748,16980336836),(1750,15200572009439448866836),(1751,1044948926493933704),(1753,810733704968315012),(1754,123158724870231),(1756,8265123243003834048608),(1757,40878304570894211339735576678628859967),(1758,11437553330685716389941),(1759,1044949476249731207),(1762,14942159966418610831366),(1763,70125372288514444963946661),(1764,32038674262801896899411984),(1765,9371765736939972976680),(1766,123709152592029),(1769,1031425481885761669),(1770,569514685130579030131716055190),(1773,135254830145734),(1774,1445724207111176252),(1775,127008022913159),(1776,70427677525886399354937492),(1779,20771337599841348607198328976205774877),(1782,8560271145434071761029),(1784,1108005919286091923),(1785,9371914350785645805694),(1787,631423777459952433327421112520),(1789,14429757573),(1791,519972560543226244764445460867938014035999),(1794,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4241cb81b31455 0xd4c50089b911da 0x11dc4928591023e 0x1dbc26785cd0bb6) (w 0x24646a484470ef6 0x1404282850f0a1a 0xca436b86d30a06 0x1c641ac89830102)) (q (w 0x47e2b686fd0c8a 0x8440ecc2c31109 0xfd629e86468587 0x2c5431943f79306) (w 0x1b840d983970a1b 0x26e4508850f91da 0x16042c183f706a6 0x10ac21881d90036))) (q (q (w 0x111c225844f0586 0x191438c83590102 0x47c53d856d0dfa 0x160c28783528587) (w 0x143e2b680810b02 0x6c2e6c77b119d 0x26e42188a110a1e 0x1bf4322871906b2)) (q (w 0x32f22edc2110856 0x1a54323c3b90536 0x18cc515838109c2 0x1c641ac89b90102) (w 0xd4c4c186fd0c8a 0x5a465547fb8422 0x232409d8ce7053e 0x6740d481bb1222)))) (q (q (q (w 0xca42ed85930ff6 0x4c161856d0102 0x143c00d80ef05fe 0x26e44c184311422) (w 0x1bf4322871906b2 0x28020b4c2110856 0x5a407d810906fe 0x122a0b4c9830102)) (q (w 0xa9444787250506 0x8dc45a83bd1996 0x133c30c8807042a 0x12cc52984cd0926) (w 0x156c480801b0792 0x337407d810f0b32 0x25844b481bf06fe 0x204194860309ba))) (q (q (w 0x191438c83591306 0x10c421580130dfa 0x285c4bb42378422 0x5a429e82368507) (w 0x35320b4c2c3023e 0x1342ad86190cfe 0x20f41bf8cdd031a 0x260c05084dd12d2)) (q (w 0x14f432286fd14f6 0x1e1c0b482c3023e 0x138400b40a18076 0x5a14fc4a3046f) (w 0x10ac02782a59946 0x191414f846d08ea 0x143c1288a10853f 0x2844dc8885053e))))) (q (q (q (q (w 0x29ec1618bc102d2 0x191438c8359023e 0x2863c3803b0dfa 0x28043de81090259) (w 0x13420d837f1022 0x21e423a88c900be 0x113c4b586450102 0xef42918a00823f)) (q (w 0xf2c10a818d080a 0xb4426786190dea 0x1bf4464876f0d46 0xe5c08f8a870102) (w 0x47e227896b0c8a 0x23b408f877b06a5 0x145420e80dd01ea 0x181c28186c514f6))) (q (q (w 0x1c641ac89b91282 0x47e4c186fd0c8a 0x16602680590d05 0x1b4c289842b0549) (w 0x191408f86fd0c36 0x11d456a823682d3 0x47c3228169009e 0x22143698a7a823f)) (q (w 0x204194811f1a92 0x158a08fc6071306 0x207c00b41698866 0x3d4307828d09c6) (w 0x6cc0dd88ed1192 0x26e4442844f023e 0x1c641ac81690c0e 0xca44c186fd0c8a)))) (q (q (q (w 0x138c6cf411f8102 0x6f407a8b671182 0x1c641ac81bf170e 0x35b20dec6fd0c8a) (w 0x13845b4831d0c76 0x1c641ac898312c2 0x185211bc6fd0c8a 0x146c3698503098a)) (q (w 0x1f440a942518a2a 0x1d542eb8a49116a 0x11e43458385101a 0x240430c84cf1b96) (w 0x6343b780fb0b32 0x14041bf8cdd15b6 0x35b446e853d12d2 0x94418e80f50c76))) (q (q (w 0x20419484d5046e 0x1bf40de87191306 0xdfc1fb41538c8a 0x54c4228475009a) (w 0x47e08f86451306 0x181c08f84231a91 0x191438c835902d2 0x20419489830dfa)) (q (w 0x112c22781d8823f 0x2843038169023e 0x191438c83590f0e 0x260c04083290dfa) (w 0x30a426e40a18076 0x1430b851d0d3a 0x108c20f83370c7e 0x260c37e8885107a)))))) (q (q (q (q (q (w 0x13245f68958800b 0x30e4369850108b2 0xaf2002c607000a 0xca437e8c390da6) (w 0x47e00289830102 0x1408f84230579 0x260c04083290dfa 0x1d8c5aa40058c0e)) (q (w 0xfdc4ac411f887a 0x343408f861882a7 0x140442b818d028e 0x1400586fd02a6) (w 0xc74676411f8c7e 0x179c37e87190a2a 0x1a546cb879e828f 0x146c18e84ea82d3))) (q (q (w 0x51c2818168837b 0x1431f811f148e 0x2f146cb81bc823f 0x5a41fa895882d3) (w 0x1422b84550a06 0x54a0b4c983023e 0x54e002811f08ae 0x179c31c81470c2d)) (q (w 0x47c02e816902a6 0x2582002c6fd000a 0xe5c475411f8506 0x1e1c0024147936e) (w 0x25a002c0a10076 0x25e06080bb052a 0x14e413f83190ab9 0x1a5c34e8c2919e6)))) (q (q (q (w 0x2ee58e85e70c7e 0x8540d98397171d 0x185c47689b906a6 0x1bf42f380bb1a12) (w 0x233c31f856d0102 0x2c520a9c76f099e 0x6cc1cb81698dc2 0x284447689b906a6)) (q (w 0x47c0b441bd8102 0x13744b0896d12ee 0x54c0de8b870a7a 0x91c3bd876f099e) (w 0x143c487870ada 0x54e040803b1306 0x13740b4c54712cd 0x76211bc9830a7a))) (q (q (w 0x1b4c4578c07005a 0x32b405380370a2e 0x6ec48888c909d2 0x26e4194819d0352) (w 0x1a2448140378d2a 0x185433284c104e2 0xf428b42478d2a 0x1b54369832501fe)) (q (w 0xdc58a8381048e 0x26e41a987910dc2 0x15b40e482371422 0xca44c187890f0e) (w 0x1bf431f87190102 0x48201bc76f099e 0x9dc17f85051196 0x1a546038665110a))))) (q (q (q (q (w 0xca437e895d0f22 0xf62f3863f0102 0xf468486950175 0x18fc3b78719006e) (w 0x16443c389830dfa 0x54c2c980f50b06 0x16050803b000a 0x249201bcb2f1989)) (q (w 0xf2c342403d802e 0x23ac4db871d0dc2 0x1cca050ca03141a 0x2a4c5ad40bb871e) (w 0x201c0c541218316 0x1ca40808b8882a7 0x191404083290896 0x20d46814101978a))) (q (q (w 0x1e241af82630c8a 0x1418480810652 0x1a8c5234237978a 0xc14258424788c6) (w 0x21ac0ec80190046 0x28240ff8237048e 0x1e243a28c9106be 0x1bf42f38bc50202)) (q (w 0x20400283090652 0x14f405040238c8a 0x15b4080c1bd0143 0x1dec040881f0a2a) (w 0x7fe3b784cf0f12 0x8de4dc87f711d9 0x7fc07680a106a6 0x1dec04080050896)))) (q (q (q (w 0x133c3c4850b0046 0x96c04641ff8ede 0xd7c0ff82d90c36 0xc2404083290f12) (w 0x191437e8719000a 0x7fe06e881e811b 0x6a123c0ed103d 0x6f4267408d811a)) (q (w 0x15b435186fb01be 0x11dc281851316de 0x76403d80110866 0x8c3bd844b089e) (w 0xca43c4835f011a 0x1c6400283090102 0x19a20dec6450dfa 0x186c117825b1646))) (q (q (w 0x1e241af81bd1782 0xc240408329011a 0x191437e8719000a 0x46a046c6fd1922) (w 0x6f654e852f0b82 0x201c0c688b50cbd 0x62c1ed80cd083a 0x24745648d0d1a3a)) (q (w 0x24c42e0855b099e 0x16643bd80050102 0x2ca2128c6fd0a5e 0x130c30c847504b6) (w 0x9444a78263899a 0x20400283090652 0x2a7432287190ef6 0x94637e844b0a5e))))))) (q (q (q (q (q (q (w 0x14184832904c5 0x14bc32287190102 0x241a131c6fd0896 0x10740c687f50f12) (w 0x343468e8b75019a 0x17042ad84cf1592 0x9441318d331262 0x112c54e852f0b32)) (q (w 0x191404080050dfa 0x1592128c6d303d6 0x1c6404083290f12 0x1418486450dfa) (w 0x15ac067841c84c7 0x402141c5131a3a 0x1dec040856d0b06 0x91c05082368203))) (q (q (w 0x4042898d1d083a 0x18cc3bd8081000a 0x7ac69982630f12 0x8c04682510da6) (w 0x328c270898a8203 0xca43c4835f088e 0x1c6400283090102 0x231408086450dfa)) (q (w 0x2363bd808d04a2 0x112c080c0a10c65 0x20428982350b22 0x10ac3bd83530046) (w 0x140430841eb811a 0x7ae3bd835303d6 0x7ac11ac35f0e31 0xc2404083290dfa)))) (q (q (q (w 0x2a7a0f5c645000a 0x8de2158d0d0946 0x348a0f5c78903d5 0x133a123cc7d04b6) (w 0x3b406880a10eb6 0x1ec0ec8505094e 0x37c011877b0102 0x2a3c123842b1232)) (q (w 0x1bf4322808d0f12 0x234322842b163e 0x144c2c881008143 0x1dec040842b046e) (w 0x1b4c3c4808d0046 0xdc15f40238142 0x1f427740378e3a 0x20401b86328143))) (q (q (w 0x1bec2674037800a 0x17bc01b83cb0d16 0xe4405088c90376 0x1417789b90856) (w 0x1be40f5808d0c8a 0x2040118a010212 0x91c29f40378f12 0x143201bc08d006e)) (q (w 0x144c464856d0376 0x26e41c8842b0142 0x8c01b86d30bb2 0x1b8c04686450102) (w 0x8d2011c00503d6 0xc2404083290dfa 0x1e240118645000a 0x1fdc4dc40238f0e))))) (q (q (q (q (w 0x1e1c3b784cf0f12 0x1dec1a980050102 0x229c2ea8632806f 0x14177894d0f52) (w 0x349c513408d8102 0x2ec35986e512fa 0x133c4e288e70796 0xdc046876f0f12)) (q (w 0x1dec0408005029e 0x3514228811a806f 0x1bf4006800b0bba 0x23628080810652) (w 0x2863bd80230761 0x1432068c0231619 0x2d7406e8ac90ada 0x3440df83911132))) (q (q (w 0x284371808105de 0x29fa050c789000a 0x166406e8aa51152 0x14040468ae101fe) (w 0x141c880230102 0x26e44a084cf0e3a 0x3142068c77b06a6 0x1cc406e89110352)) (q (w 0x344280808d01fe 0x250447689b90722 0x8c04082ef0f0e 0x143bd83530dc6) (w 0x37e60280d18f12 0x25fc1af8b090839 0x15b40468b831a1a 0xe4406f84cf0efe)))) (q (q (q (w 0x1bf44a088ed1372 0x20417783090652 0x143bd83530dc6 0x34431c85e70f12) (w 0x1601b80a10f0e 0x27bc3c385471401 0x160028023006f 0x1b8c39d876714fd)) (q (w 0x12040c0e5073a 0x1504002408d8a7a 0x29fc0f187e2800b 0xbbc19480b707c6) (w 0x3463c389f08143 0x16011808d000a 0x25fa011c35b0075 0xf2c67f408d8b16))) (q (q (w 0xbbc1e58b5c81bf 0x43c08a884a8203 0x10b46e38bfa83b3 0x164c69541e389da) (w 0x16042af851483d7 0xb6c01642358e56 0x91e1d5803a846f 0x144a128c37309a1)) (q (w 0x1bfc5ed42639b2e 0xa5644b803a851b 0x25a214fc5cb1af9 0x15244b542a58a86) (w 0xb0e0728b42857b 0x52e6a58a930295 0x20f216cc10f0a61 0x14042538bd71186)))))) (q (q (q (q (q (w 0x144c0268bcc85b7 0x26a4682842b05b6 0x24c42808a530e0a 0x201c5398a6285b7) (w 0x1bd41e588951116 0xc662a58966860b 0xea19bcc970075 0x47c1c8835981ea)) (q (w 0x25b21adc9610e6a 0x9f468682cd086e 0x22d4600874f0ada 0x25bc3788963114e) (w 0x32fc1e2871d000a 0x257c08b8d750b32 0xe445c289010202 0x140425380dd0dc6))) (q (q (w 0x1e6213ec78912c2 0xbdc13b8bfb09a2 0x7b41768af504ea 0x9f43d4830d0622) (w 0x35d42cc8cbf077e 0x4044af81171a0a 0x1bfc241847f000a 0x2e1448086e30722)) (q (w 0x25844bb876f12f2 0x140425380dd0f12 0x9d63c48961037e 0x54456d82111079) (w 0x1bfc0b485010856 0x164420342778076 0x22d440b8561023e 0x173c1e885a1149e)))) (q (q (q (w 0x11fc2e889231202 0x1dbc4bc86f10906 0x25844bb800512de 0x47e13a82770f12) (w 0x2c4213ac6e30f41 0x33ac406411f823e 0x24042b083d104ef 0x35142cc89a90b82)) (q (w 0x1bfc3c489611aea 0x144b786f10a02 0xf442d0827684fb 0x37c01d42f78ac2) (w 0x45408b8d0712be 0x9f407d82f71202 0x6fc002896f0de2 0x9f63c4835b12c2))) (q (q (w 0x47c13e876f12f1 0x2be401d427d92ee 0x9f613e8b1085ef 0xd6e3c481bf12c1) (w 0x1cb439b89eb1079 0xb6c1eb89a9089a 0x140468d8a530866 0x12242df8df685b7)) (q (w 0x2eb416d816886e7 0x1408f827d0dfe 0x156c2e389a885b7 0x227406b83c286ff) (w 0x35d46ad8857107a 0x191a1d5c6ff1246 0x12bc01d883d0702 0x11d41e88b85009a))))) (q (q (q (q (w 0x24046a28821099a 0x156c1bf89a9113a 0xf5c37086570756 0x5a468d843312da) (w 0x2b242b682db12f2 0x1bfc1ad8501175a 0x258400289771246 0x47e13e811f0f12)) (q (w 0x2c420b4c2ff0075 0x3d41d7411f823e 0x6e435f8b5c81eb 0x6e6371838f0d0a) (w 0x9f60d980e51b25 0x744a78397187d 0xb6e1d9803a803b 0xea103c2070075))) (q (q (w 0xc7c01d41fd83fa 0xc7e191803a85ff 0xea191c3470075 0xc8401d43479496) (w 0xd3e1a7803a8643 0xea1adc3a90075 0xc9c01d4325864a 0xdfe53b803a864f)) (q (w 0x3e21d4ca4d0075 0x3c401d40f98612 0x3ae075803a81e3 0xea077c0ef0075) (w 0xc7401d40f781ee 0xd5e1ab803a863b 0xea100c2010075 0xd3401d43ab94ea)))) (q (q (q (w 0xbee17d803a869b 0xea17ec2fd0075 0x82c01d42038406 0xd9e18483668417) (w 0xd821afc30906bd 0xc2410643618612 0x84e1848212841b 0xea1d7c3b50075)) (q (w 0x1e2c01d43b39702 0xe961d2803a876b 0xea1f1cb330075 0x2e8c01d43f596fa) (w 0xaee15d803a87ef 0xea202cbf30075 0x307401d443d986a 0x115640d803a88a3))) (q (q (w 0xea22bc9650075 0x73401d41c98392 0x116653d803a839b 0xea231c85b0075) (w 0x321c01d4493917e 0x1306690803a8963 0xea262cd130075 0xc244f344cd9aa6)) (q (w 0x5460a8803a899f 0xea26ac8ab0075 0x90401d44dd9242 0x138e5bd803a8483) (w 0xea274c8870075 0xfb401d44eb97ee 0x13be55f803a87db 0xea285c7df0075)))))))) (q (q (q (q (q (q (q (w 0x32a401d450d955a 0x12ae255803a8a1f 0x36ca29fcc6f0075 0x181c01d455d8612) (w 0x15966f0803a8ac7 0xea2ecccf90075 0x2b0401d42118422 0x5560aa803a8bb7)) (q (w 0xea2eec3090be5 0xc2430943eb87d6 0x154e18485528be7 0xea303cdd30075) (w 0x28f401d43e187c2 0x119618484648c23 0xea309c30915c9 0x2ce401d46159336))) (q (q (w 0x18e6607803a8c37 0xea1dcc3b90075 0x1c5c01d463f95e6 0xc2618487ae8c8b) (w 0xea323cb1d0075 0x30cc01d416b82d6 0xee07a803a8cbf 0x3d6089810d10b9)) (q (w 0x29c2086c77b1419 0x1b7c3ab46658e3a 0x7b41c083248cd3 0x1404131467f8e82) (w 0x5ac0cb83a484c7 0x10404e807282d7 0xc4409681810732 0xbbc332404181d2)))) (q (q (q (w 0x15dc52e85d480e7 0x3a66958d90813b 0x2ea0cbc21d171d 0x296c0b143998792) (w 0x290a0b1c6e315b2 0x286438e86838eea 0x1ea4453873f0aee 0x1a5635f838f129a)) (q (w 0x16dc66e8d691a31 0x1dd448f8a0f13fe 0x2aa234bc5430a96 0x24446b485c90e06) (w 0x1a5c5008a1d13e2 0x2aa234bc5430a96 0x26846b48cb31936 0x1a765008a1d13e2))) (q (q (w 0x346422580d50c11 0x283c4ad89ff1ad2 0xe6434e877513b6 0x1c442a585430d2e) (w 0xefc44686e30d2a 0x58c40781b30806 0x1c7435c871b01ca 0x229c39f85770ada)) (q (w 0xe3c35f894d0f52 0x2d8c2f68b9c8733 0x1c7437083cb05de 0x10cc56346098722) (w 0x188c30489bc8d2b 0x23bc07681d08c13 0x23d430489bb0fee 0x8d468c878d033a))))) (q (q (q (q (w 0x16bc2b187750bc2 0x113444e848d0afa 0x11d45ac8d2f0856 0x140449a8cdf17b2) (w 0x244a0e8c4f50c42 0x2cf408188ef0976 0x2ee36d83cb0176 0x2ee05d878d1375)) (q (w 0x28942b18af71346 0x1a4a304c945080e 0x24ec1cb891303a2 0xcdc41f88ef0ad2) (w 0x6744d180bb02a2 0x101c5128a670bc2 0x18243c689bb128a 0x1dd45148781144e))) (q (q (w 0x227a05dc4f51ad2 0x74c349897b05ce 0xf4426e89910722 0x330c4898ddb107e) (w 0x182405d87210e1a 0x6745338a271376 0x28945f087810f1a 0x14042038cdd0bc2)) (q (w 0x35a4514894509ea 0x327c2fc40bb8eea 0x140405d85b30b5e 0x3b424040bb9ad2) (w 0x21d460645f99a56 0xddc48d46098032 0x7a41dd46979486 0x188c10d86930b32)))) (q (q (q (w 0xeee0d486e107a2 0x27941dd87811099 0x212c3ba88550f0e 0x320c41f890b1102) (w 0x330c38687211ad2 0xeee304878d0a02 0xeec30189431121 0x140438688f310ea)) (q (w 0x67406f89bc8777 0x1dd42f08a330f1a 0x101c51786ef09ea 0x250c4d285af1292) (w 0x8d407d8a310776 0x2bfc5e589d509ba 0x250c2d789490a02 0xd9407c84548c13))) (q (q (w 0x1e340ae8a6102be 0x14c427a89d70bc2 0x33c2b4893b089a 0x347428a856b0506) (w 0x252420386090d8e 0x35a428089430b5e 0x1e14518415f8776 0x924182893f137a)) (q (w 0x134c1ed86210d16 0x24ec029891508ea 0x145406688810ad2 0x3ec5f38a1f134a) (w 0x11145178a3317c2 0x14dc26f85b31792 0x35a4280828d1362 0x57c44843058776)))))) (q (q (q (q (q (w 0x15720afc875060a 0x14045cf83059a3a 0x642af801a88ab 0x157407c85370a62) (w 0x21d428086c71a3a 0x15a42cc84550abf 0xf2c1cb89ce8c13 0x186c36e86230c7e)) (q (w 0x1bdc42a89e50f02 0x6c43ba87870f1a 0x124c41f888910fa 0x13dc30481510ac6) (w 0xeec6b485010ad2 0xe5c367460982be 0x124c485861b0c7e 0x81417f469d8ac6))) (q (q (w 0xd9435580bd053a 0x14c44eb8a8700a6 0x2bfc226893b0d9a 0x1a72102c78d09ea) (w 0x21f44f286dd0c46 0x1e343c081d3040a 0x13d405d87870bc2 0x166443a815f0776)) (q (w 0x140428981510c12 0xf6c49f40bb8ac6 0x2e7c066811a853b 0x182405d85530abe) (w 0x14d205dc3bb0b32 0x2bfc08d8453130e 0x16bc2b5460991e6 0x107429b81830922)))) (q (q (q (w 0x60e30486c70236 0x113429b8be5002d 0x1e3410281d28923 0x21d41dd84f50bc2) (w 0x14b428085131a3a 0x144c07c81830922 0x140430486ff1a3a 0x27520c1c8750776)) (q (w 0x14dc00d85af0abe 0x21d40098563019a 0xf2c10d863e83a7 0x188c3c6861b0f02) (w 0x279441f887d10aa 0x1bfc382855f1a3a 0x57c1dd8d690a02 0x60c2db85690176))) (q (q (w 0x7a44e740bb83a6 0x279430d88ff0c46 0x1bdc0d886e11be6 0x18fc3ba87870f1a) (w 0x2d4441f887d1112 0x35a40a8849309ba 0x15a443a815f0776 0x2e7c28088f309ee)) (q (w 0x2ec22a85b71bb6 0x2ee0e981830b6e 0x1a842b58917002d 0x13d42f0847502ba) (w 0x1244296804d00a6 0x2ec43a8501089a 0x196c632415d8d8e 0x242c5ff8923058e))))) (q (q (q (q (w 0x12ec1b0884b04a6 0x13d43c682ef0c46 0x10744f288550dca 0x10940ae883f10fa) (w 0x140437f87050a26 0x3740af83bb1ad2 0x2ec07683371a56 0x182427a84ba82bb)) (q (w 0x140405d80ed02ba 0x140428a88750776 0x17dc4738a888177 0x62a0aec6230f1a) (w 0x39447d88d7067a 0x57631186df02ba 0x25dc3df8c5b13ad 0x67c19880e5100a))) (q (q (w 0x247452288f90316 0xf6c0a5415d82ba 0x28a448988ef144e 0x9d4446414b82ba) (w 0x576072839d0e22 0x52c5ac88e1135a 0x2a4c4a6414b8dbe 0x246c52082ef0316)) (q (w 0x52c4d588f71486 0x57e2218cae8297 0x25d4310881900c6 0x15344eb8475108e) (w 0x117c2e8812d00be 0x20143df880310e2 0x1d6415a895480c7 0x19cc0658d5d0302)))) (q (q (q (w 0x32e1ed871d0cea 0x218c370867f0be9 0x32c417418394b6 0x314a065c6e10e3a) (w 0x32c17a81d38e3a 0x201c3e788b500c6 0x137c259851d100a 0x179451a853701f6)) (q (w 0x19cc33a83db033e 0x1f242d2855880c7 0x1b0c17a822112aa 0x19cc031832f0f26) (w 0x12cc05b81830cea 0x145c212814b06e2 0x2f2407d88f30dce 0x15b444e85b30a02))) (q (q (w 0x17942c588f7146a 0x1c740668d1b144a 0x246c1ed85891482 0x26c45218537021e) (w 0x15f400d828d1356 0x6405d8587181a 0x38c004884880c7 0x275c02f812d0a9a)) (q (w 0x1e4c617822312ea 0x174403187ff0f76 0x2274062845f0a3a 0x23dc0cf80fb016e) (w 0x43c48d83db0b16 0x26ac4d88a430a6e 0x30342be801b051a 0x18e00c80bb0b0e))))))) (q (q (q (q (q (q (w 0xf2c4bd88f5139d 0x188c14e40cb94ce 0x32c4dd8ad7120e 0x1b3c4e340cb9162) (w 0x32c68c891f11f6 0x2a4269868b0d4a 0xeac1c0878d07e2 0xdc400989d700fa)) (q (w 0x1b9c0a5806314ce 0x2f2407d810f11e6 0x26c426f85b30a02 0x15b42c5889d051a) (w 0x6c29b80cd1a36 0x161c00c8c0d0afa 0xd92009c0bb0b12 0x4c0e680a98f1a))) (q (q (w 0x43c47986e70296 0x26c42808bc901f6 0x64606889d051a 0x33468d856d0b16) (w 0x161c2be801b0a6e 0xe4a009c0bb0b12 0x32e21283b903da 0x265c40b89db0805)) (q (w 0xe0439e878d114e 0x26b438e819f0196 0x268c5ac88e1120a 0x18c5338013135e) (w 0x162c2c4856d0296 0x2f244d8828d181a 0x23cc373810f01f6 0x6444e85171a36)))) (q (q (q (w 0x15f400d8537019a 0x4e28080bb0b0e 0x2c52031c78d1379 0x67c0318a31182a) (w 0x287c4d289150dc2 0x4c51888f11466 0x30342c585890ada 0x346c0878bc91362)) (q (w 0x6c29b80cd0032 0x140405d85870afa 0x11bc49d834a8027 0xa7448940638a22) (w 0xf6c60440cb944e 0x14c48a81d109a6 0x10cc4408569009a 0x26944a480630a2e))) (q (q (w 0x16245188a2f1466 0x1e1c27a80130176 0x16cc5e485371362 0x1404479870d088a) (w 0x1c443d6890081c7 0x18720a5c93f07b6 0x24744bb818387b6 0x32e53380cb0296)) (q (w 0xf541ee88231125 0x179438e893f073e 0x238448289ad12be 0x299c06582431346) (w 0xcc405485d88197 0x2a64d78a2912f2 0x289448d818312e9 0x117c05480cb1356))))) (q (q (q (q (w 0x18c4eb84750c42 0x54005803f009a 0x16242b6851d0236 0x13d400980bb0b16) (w 0x23944d884b30f0e 0x11142d9853701f6 0x23cc38686e70d9a 0x24ba054c0e30a02)) (q (w 0x29e424340cb8f1a 0x18e222850100c6 0x255c49f83cb0195 0x15a40318d2f0b12) (w 0x4c27a85b30152 0x23942808bc90176 0x18c495895b12a6 0x4c05d80a90ad2))) (q (q (w 0x16cc4d8878709ea 0x2a628088f30e1a 0x205c1e581e90805 0x6c43c6889503b2) (w 0x34bc44486e10e22 0x236c4a9895b12ae 0x300c007892b128a 0x245c029811b00c6)) (q (w 0x162c2c480a90d16 0x1e1c27a80130176 0x2f242d985371362 0x1c3437388e5088a) (w 0x72029c50111e6 0x223452d873d0f1a 0x310c310871d0e22 0x107436d89a708da)))) (q (q (q (w 0x444a786eb083e 0x1a7c448801719ee 0x4c27a878700a6 0x16242be85870b16) (w 0x4e28080bb0ada 0x762bc855106f9 0x86c029c5711895 0x2162031c859127e)) (q (w 0x18e1cb80630af2 0x2232054c2870501 0x1b6c1ce87110952 0x32e2b68b148177) (w 0x214c2d640e38702 0x220c3a98555104e 0x1b3418f414b94e6 0x7360f7824e8307))) (q (q (w 0x10b433e864d0bf5 0xbbc1c785ee83a3 0xe3c2de8a0c83df 0x34d414d42058722) (w 0x203c5d088c709f2 0x7b4106830d15b2 0x914305422192d2 0xc34378843f047e)) (q (w 0x10243d48a0f108a 0x21b4453876f0d4e 0x283413a89dd101e 0x18042f186710e8e) (w 0x19440028a051636 0x8fe102856d0862 0x37411f80390441 0x11941028969000a)))))) (q (q (q (q (q (w 0x309a110c6510862 0xc240c2800b0062 0x10c432880050442 0x138422488448443) (w 0x17ec42e84ad002e 0x146c36985030416 0x8443288d43030a 0x51c0cb424f8862)) (q (w 0x267c3a3856d141a 0x1c0418b85fb0a26 0x281438c86c90d96 0x10c432883fb000a) (w 0x93c1ac88eb0366 0x51c6ee8ac28503 0x144c2b68747141a 0x2c6c30086d30ce2))) (q (q (w 0xa041a7831d133e 0x93c1ac88eb0366 0x93e218865107f6 0x6fc4758dcd1401) (w 0x1b4c289823f0366 0x8fe32884311636 0x25a43d48ab908c1 0x8144ee823f114e)) (q (w 0x1d1c5068789136e 0x1b4c33885130ada 0x10c43288b1b0c02 0x17cc2518994840b) (w 0x984613847708e6 0x23aa11fc719000a 0x6fc0d98a010b16 0x26dc110c23f0442)))) (q (q (q (w 0x37410284310f12 0x11cc25285fa847f 0x144c13086d308ee 0x81411f84650d8a) (w 0x816218871901ba 0x8140c282210a35 0x6162188789136e 0x614011824f12d1)) (q (w 0x61638c8789136e 0x2a2a102c21d0ec1 0x19346f641a5834a 0x8741e583688443) (w 0x28b40708764847f 0x188c36e85f11566 0x13d4500424f8bca 0x165a140c2330a92))) (q (q (w 0x15dc13a428d8946 0x19ec29c429d873a 0x30aa15ac5971a66 0x1a9c54a43178a92) (w 0x614505433d8862 0x287458a89a0830b 0x1b8c1ce81b11372 0x23243c4876f1572)) (q (w 0x14f450c8a1b11da 0x13e427a864d030a 0x14c419e86c9062e 0x350c017807f0aba) (w 0xad4281855b0b02 0x128c27a84f909c2 0x1934218847308da 0x36a415a433d8ada))))) (q (q (q (q (w 0x23943268431186e 0xd862c48c2a8697 0xefc1b7819b121d 0x66e4e68a070806) (w 0x66c1b4c78d136d 0x4b40ad80850106 0x2cdc06780cd0362 0x1a5403e841f118e)) (q (w 0x2234388862b12d2 0x28143df87a7101e 0x132c45282750dda 0x32dc1ce8be9098e) (w 0x2e9c15c88eb141a 0x13d436f864d0862 0x150c49a805f13c2 0x161c2a483610ada))) (q (q (w 0x350a042c33d062e 0x10c403d802f0c26 0x1c7433880808337 0x1b244d08a1d0bf6) (w 0x10c45cf8af714de 0x2872040c0130a02 0x1abc345876316e2 0x8320d8c5990c9a)) (q (w 0x29cc0d8829104be 0x12b40f681870fe2 0x2042ad859717f6 0x11ac0cd841f0aba) (w 0x286c68d864d174e 0x284c37588ed0696 0x214009833d0896 0x33404041b18a92)))) (q (q (q (w 0x1a9c30040819a36 0x20424680390523 0x6c423b828d0ab6 0x4c1a58a1b11da) (w 0x2e9c2a480851a36 0x11da040c64d0862 0x10c401780390522 0x290a01ccd1b0c9a)) (q (w 0x286447b89ab00e6 0x75c57b8a6f1482 0x2e9c01c841f0aba 0xe628080131a36) (w 0x1ce5fd81ed0b35 0x6e4042c17b0259 0x1f1c4e187bf02b2 0x61c54887770ff2))) (q (q (w 0xd43b785c91236 0x3742b681b500e6 0x165c5fd81ed1a36 0x156c146847700be) (w 0x10c432680130696 0x78c1064073873a 0x19343b78719086a 0x1cc50c417b97f6)) (q (w 0xc40bd8a4111ee 0x165c1468bfb08ee 0xd2c01c855b0a52 0x193421880130896) (w 0x277201cc081067a 0x1ea435788a70ce2 0x270c106818704be 0x233c264878d0536))))))))) (q (q (q (q (q (q (q (q (w 0x309c22e846b0336 0xcf42b6864d0862 0x29040f688f70072 0x1a7c6c440738102) (w 0x282c19e8073088e 0x282c6a080390102 0x246a039c0390102 0x290c0c988ad17de)) (q (w 0x1dd42ef82750732 0x270c1ce80e50ada 0x107c3c6855d019e 0x66c26588cf1a86) (w 0x117452086d30ce2 0x2c6c3008c2719b2 0x282c039863b0cde 0x19342188ba711ee))) (q (q (w 0x1ce01c8081067a 0x1422e87870b99 0xe619e803900e6 0x1dc0e889350b2d) (w 0x350c4ec83090da6 0xe400585530be6 0x3e201cc64d0862 0x146c36985051af2)) (q (w 0x193421880390a26 0x1dc6a880168073 0x140c267842103a2 0x144c183897f0da6) (w 0xe43268431174e 0x1084270847080e7 0x2e9c282803d099e 0x2e52040c64d0862)))) (q (q (q (w 0x2792067c01709c2 0x1a9c2fd417b8a92 0x107c211846d0327 0x2e9c0408d4301da) (w 0x1cc2c88583019e 0x206218864d0072 0x160c040819b0441 0x1934218803900e6)) (q (w 0x33c28784868073 0x350c40f86d3007a 0x19345d383590c1e 0x1ce21880390422) (w 0x11b428984f50569 0x107c24084870842 0xe4108864d174e 0x36fa039c0730862))) (q (q (w 0x1162040c0cf09da 0x1ca067c50f0da6 0xe406784310102 0x36240c240738c9a) (w 0x6142a18280830b 0x1b246ac8dbf13c2 0x2e9c32680cf091a 0xe4289855b0422)) (q (w 0x61603985030862 0x1c64353831d0c01 0x12346df86c9030a 0x350c1088ba7019e) (w 0x193401c80730a06 0x24ec23941858862 0x14f4505419b889a 0x36fc0c281928363))))) (q (q (q (q (w 0x8440678073091a 0x19342188ba70072 0x1414281803c8073 0x16e02d88b8807b) (w 0x1ce2d285ab0af5 0xc62067c1cb0bc1 0xc920c2c2a50026 0x22c6554193840e)) (q (w 0x61415e41d189aa 0x78e2d0866c830b 0xc6a064c5910191 0x1e1c4b54207830a) (w 0x6144ba8207023e 0x30e38080c2823f 0x61604580f102e9 0x21dc29284bd0085))) (q (q (w 0x81e0f68a2c8087 0x25ca006c00d137d 0x2602106c981000a 0x1acc67442218b5e) (w 0xa544f2425f901a 0x254c55b83a509de 0xa061a68a3f05f6 0xa0457680f10c29)) (q (w 0xa460178bac8503 0x47a14dcaa70e79 0x1e244db42a58a16 0xaf64008752856b) (w 0x47a183c247064d 0x80c08f42e585ca 0x85e10b83bc8407 0x203c35b86bf1675)))) (q (q (q (w 0x47a184c4030bde 0xe44f8431798b2 0xc6e32c811e8633 0x1b8c39e8aa70629) (w 0x296c14d8a7e867b 0x83214dc6e315b2 0x15dc39f420d9536 0x9ac08f434b873a)) (q (w 0xd865a18a1a84d7 0x57a1b7cb03023d 0x28720afc5e519b6 0xf241ed89b90eda) (w 0x1ffc10e81030656 0x171c2e0879086e3 0xe6601c8a108727 0x140461b82351139))) (q (q (w 0x28c6244235889a 0x122a0ccc199032a 0x2cc466283ab897a 0x365453543bb8d7e) (w 0x1450243bd8dea 0xd0411283a487ab 0xfc61a682fb0d7a 0xec05282b70155)) (q (w 0x10e201dc0910b22 0x2ae3a182c50d32 0x5b62e58e0502d9 0x170c14f803b0f21) (w 0x232448883f31a5a 0xbec3ba88ed1282 0x6a40df81bb033a 0x115c05c403b8366)))))) (q (q (q (q (q (w 0x8ec26280a50173 0x44c17d83391a22 0xb16550808b01e2 0x2ae07884d50155) (w 0x2ac1f683a50325 0x3c44a082fb058a 0xfc41d440ab9542 0x2a841f980ab069a)) (q (w 0x1c1c47688c91222 0x6a40d9803b0eea 0xee0ce81bb037e 0x2442055c1b306f5) (w 0x45c0c9c1bf0352 0x8dc2798790858b 0x5ac397818903a2 0x3c43a1816d0e06))) (q (q (w 0x23244a08aa10116 0xfcc0ce81bb037e 0x5ae01d87750326 0x5ac0b6c1bf1999) (w 0x1dd40b6416b8eea 0x221407880c88313 0xa7c047879106fe 0xe940dd81bf1192)) (q (w 0x34b42e181e707da 0x64c1f983790cee 0x67417d81890eea 0x13a201dc03b02d6) (w 0x150c48740c98e02 0x6260d4816b866e 0xfbc64481130461 0x118c13c85190306)))) (q (q (q (w 0xbec2c583590a7e 0x60e0c486cb029e 0x1912027c04f1b4d 0x14fc18f83b50226) (w 0x53c17d858b06b2 0x23220c1c1830312 0xb8c5664189837e 0xc8c04781bf110a)) (q (w 0x11446bd8347146e 0x67417d870d022e 0x60c0dd81890326 0x29415b80b883a3) (w 0x28dc1a0846309c6 0x3c420283230116 0x7440df8c2a8173 0x1f6402a41838306))) (q (q (w 0xe9404788850766 0x28dc1f480f101d6 0xbdc06483450576 0xbec4a08a190e02) (w 0x60c01d819d037e 0x1560dd81890326 0x286455087010171 0x62402a81bf1282)) (q (w 0x67417d81930376 0x22c4c440558306 0x1e1c576408b814a 0xbec23140b98116) (w 0x79e3c3895283a3 0x246a05cc0b903a2 0x2e43c381d18352 0x2e60ce818300aa))))) (q (q (q (q (w 0x2e40dd878711a1 0x32205cc0550306 0xec0dd88d106b2 0x152064c0b90306) (w 0x2446d342318f0e 0x1eac5fa8b61053f 0x254c05187f3146e 0x2444c042b789f6)) (q (w 0x1b2c11d857f105a 0xcfc3b882810d8e 0xadc27d834709d6 0xc8c27789e48503) (w 0xa041f78a37074a 0x8c448d8953056e 0x15405c80c90352 0x23da02ac19d0306))) (q (q (w 0x150c47540b98366 0x2ac0d987210193 0x5b20c1c05502da 0x1540c180b90f0e) (w 0x60e390816c80ab 0x1b6c3398a8514c9 0x6cc0c180c88463 0x32602a834f0172)) (q (w 0xb6c0c24183866e 0x2792140c1990f56 0x20b41d28185009e 0x2dac1408b610122) (w 0x13ec17d83490ee2 0x63c5b58170809f 0x23c17187f31956 0x13ec1f78a37074a)))) (q (q (q (w 0x244416827e82e3 0x13c5b087f30d36 0x279457681990146 0x13e0b884fb030a) (w 0x2944c4809116c1 0x63e27d83a51656 0x29c576813d046d 0x16345b58b610ee2)) (q (w 0x3ac0b7413d89f6 0x4f402780eb8276 0x13e4688171031e 0x5a09ec35902dd) (w 0x3662089c1130ee2 0x5d40488113083a 0x61409e813f06b2 0xd640ba40eb81d6))) (q (q (w 0x3ae0758a37011e 0x6c210833b0db1 0x5c69982510322 0x16ec2d881610122) (w 0x2cac05289890116 0xbec16d83a5146e 0x162c075408b89f6 0x15406487810116)) (q (w 0x231a045c03b033a 0x674027808b0a86 0x6ec0648055069e 0x23344a9404f8306) (w 0x1541a78183009e 0x1fbc5db89f0809f 0x15b42a18a010c72 0x86c1df83fd10b2))))))) (q (q (q (q (q (q (w 0x53c1a6811f05f6 0x92444a87dd0192 0x286401d8a1d0dd2 0x6fc0278055069e) (w 0x164c33584aa8117 0x22c50d83af1856 0x3241a6819d0bd6 0x250402a834f1432)) (q (w 0x27c2045c1bf009e 0x286401c80918a96 0x13c0458a11069e 0x27c2045c1bf00aa) (w 0x30ac4a0854b0cd6 0xffc10d80a59436 0x286401d8a1d0116 0x6fc02a834f009e))) (q (q (w 0x1e442ca83a68117 0xb8c1518cab063a 0x2e941388681011e 0x28641d78c2b167e) (w 0x1e3a047c941069e 0x22c2cc808f07f6 0x67406481bb0312 0x1541a7804f0076)) (q (w 0x55468a403b837e 0x13c50c803b1966 0x1541a7834d037e 0x2ac0b581928077) (w 0xd3c01d81d10352 0x4c4ff403b80aa 0x15242a5804f943a 0x22e2a4888480ab)))) (q (q (q (w 0x27942a480131109 0x150c42e408f8ef6 0x32620e81e70157 0x4c075c54b1081) (w 0x324089c78713ca 0x1e1c2a189e48193 0x4fe064808a827b 0x14540df80dd0201)) (q (w 0x2154465892f0722 0x2e0c3b787890046 0x9ec273865910fa 0x140442180c9110a) (w 0x58639a841d0dfe 0xc341798dc513a5 0x6fc0f4833d117a 0x228c497821f090a))) (q (q (w 0x219c3c487dd0f52 0xc3c46c81f310d2 0x20dc3708161023e 0x32444284250826) (w 0x1c6c0028881107e 0x254c37f85011086 0x5ae20e885d027e 0x254c0b5877b12ad)) (q (w 0x5820b5c41d027e 0x1dec08f884d0dc2 0x14440816b0c4e 0x20fc20e813f12a6) (w 0x324442853d10ba 0x5862a38884827f 0x10745d388410192 0x14f444240c9827e))))) (q (q (q (q (w 0x5ae38689b2827f 0x5860648b4502c1 0x23e0b0808f1271 0x23c466877b12a5) (w 0x1e1c442408f909a 0x144c29e871482c3 0x121c42684210192 0x1dec0bd408f811e)) (q (w 0x21340648b45110a 0x47a047c08f10ba 0xc3c442416f8cb6 0x5ee2e385e882e3) (w 0xe4a07ac11701e9 0x6ec0c441838b6e 0x6260028254830b 0x12120c7c1c30541))) (q (q (w 0x1c141b941918dc6 0x79e0e584688333 0xf820f4c6e10599 0x1bac532423785f6) (w 0x9c6347865484ab 0xa22069c0d3109d 0x1054393427b8dba 0xa620a80288503)) (q (w 0x58a0d1c1a30cd1 0x1c7446f41638722 0x8631380208513 0x21da150c71d0801) (w 0x140c1414287850e 0xa8e374897a8507 0x47a0a1c14303c1 0xb7c08f42b785ba)))) (q (q (q (w 0x7f60fe811e8577 0x47a166c2d7023d 0x193c08f42d78cba 0xb76321811e85b7) (w 0x47a16fc649023d 0xd7408f42e386aa 0xc8e1a8811e85ef 0x47a19cc357023d)) (q (w 0x1f408f42e785ce 0x1de03b811e80fb 0x47a100c201023d 0x89408f433b869a) (w 0x89e113811e844b 0x47a114c229023d 0x8b408f422f845e 0x1ee03d811e845b))) (q (q (w 0x47a12dc25b023d 0x8ac08f426184c2 0x8e011811e8457 0x47a133c267023d) (w 0x9b408f426584ca 0x47e134811e84db 0x83a11dc23d0475 0x8f41b2420f847a)) (q (w 0x1fe11e807e84d3 0xd7a19ec23d06cd 0x1bc40e9423d847a 0xd1e3308b5683a7) (w 0x192c4f2864d01d5 0xd3601c884081d7 0x11b21a8c2030bfd 0xb9413643558d4e)))))) (q (q (q (q (q (w 0xd762a5834c86af 0x12343c385470f21 0xd544208481090e 0x3ac4f284230bf6) (w 0x3ae1ae80c9083e 0x18c431a834d107d 0xd4616d8350869b 0x3245d68dcd01f1)) (q (w 0x107c63043558a02 0x2c5447f890b10fa 0xd7604784af166a 0x15b40df839110aa) (w 0x1bfc686884b0ede 0x22142a489e50f12 0x23c37180c906aa 0x8941d1408f8a02))) (q (q (w 0xf94580833f0822 0xd561948323022e 0x4fc047813d10b9 0x30a09ec08f10ba) (w 0x14f40b0413f8c96 0x8c38c416193ca 0x1bfc09e831b06bf 0xd964f2816110ba)) (q (w 0x3ac32581e50bfd 0x3264f284230192 0x58409e878702e1 0x3264f280c906ca) (w 0xeea075cc5f1b91 0xcbc19582f50562 0x324089808a827b 0x2ae06480ab0117)))) (q (q (q (w 0xf2c66281e90279 0x34ec04541138e3a 0xd5a018c03104c2 0xe4593408b8646) (w 0x1e243bd89c4827b 0x5c63468a8082c3 0x79652083910d2d 0x3a2110c5b30441)) (q (w 0x14042c98ad11986 0x201c0c589ab06af 0x23dc5c28a41116a 0x10dc300436596ca) (w 0xd6418343678cfa 0xdce07680aa860f 0x14046828d451ba9 0x31fc5ad43798e1a))) (q (q (w 0x17c0e6824b194a 0x2704212849b08de 0x1ea4431821f1252 0x274444a888d0fba) (w 0x284c36e845f142a 0x1c4450881f31552 0x2ee443d8aa902de 0x2f3c08c80ab003e)) (q (w 0x73650886dd0dd2 0x222c36e86310e21 0x294450d437b94ae 0x166407288ed1ae6) (w 0x14240d3852f025a 0x1dc03e811b1192 0xdec0b7847500be 0x201440387bf116a))))) (q (q (q (q (w 0x3ec37489110316 0xcc40b7411b9342 0x2ac5dc887b1426 0x268408d810f022a) (w 0x46e50880fb039a 0x69e06383cb05a9 0x318a198c11b1a09 0x13840c187910a0e)) (q (w 0x62c488833109da 0x284c38486e906f6 0x112c50886dd034e 0x284436e81a71426) (w 0x2874261811a8663 0x22746a289b10a5e 0x14042898da90e2a 0x30ac3868941186e))) (q (q (w 0xdcc28d411b9342 0xc4a1b9c5011986 0x146a189c0e105e6 0x1e44442855b019a) (w 0x13b4270807700f6 0x1e421bdc46d08e6 0x28744d8837f9262 0x26844888b750727)) (q (w 0x10cc2158a210306 0x318c225859906f6 0x18843188aa91ae2 0x150c50085011282) (w 0x152c4f880391422 0xaac1c943a38a92 0x28840c189a11222 0x35c44a084330856)))) (q (q (q (w 0x140463185990896 0xbc2ad851a8727 0x13e4026807f0f22 0x11cc1bd84ed09c2) (w 0x318c225839308da 0x1fe28086411ae2 0xe7423981e102dd 0x1c44476802f111a)) (q (w 0x36a4695851b1436 0xe450886dd0ab6 0x2f5c3c8439382a2 0x3741b043a78a02) (w 0x2dbc28b89a111da 0x36a41c9852f0e1a 0x152c4f88151074e 0x1bac2a18a010a02))) (q (q (w 0x2c921c9c5491426 0x2254488816f100e 0x2ac38881150336 0x145c50e89a1019a) (w 0x284c37387050e1a 0x140466e85310a5e 0x284436e85431402 0x15242a589f10072)) (q (w 0x20a401f815e8337 0x8443f38aef0156 0xf4c1ec839f1116 0x86c38e871106c2) (w 0x1c143868a1d1342 0x286c36e8a01142a 0x2aa01fc5e50dd6 0xfc68288c3009a)))))))) (q (q (q (q (q (q (w 0x11bc23688ed02de 0x3743c884a30b22 0x144c28b856d0ab6 0xe45088a010a02) (w 0x23b201fc59913e2 0x84407681f30176 0x11ba05dc56d1436 0x341401f804d09c2)) (q (w 0x250405d8ac50156 0x27c401c8a111402 0x284c28085130dd6 0x150c5008a1b00fe) (w 0x2ee2a4854b13e2 0x15242a18d0d1401 0x544108888486c3 0xe7c1d1815c873f))) (q (q (w 0x284436e83610ada 0x27c44d08cc30072 0x152450085010a96 0x22721b0c6e90a86) (w 0x34141eb83030c52 0x288406a8533110a 0x1c344a084330856 0x11b206ac5011986)) (q (w 0x36a444e879109c2 0x28721d3c941186e 0x3541d38a1b06c2 0x27c40b780391342) (w 0x15242a18a010a96 0x5742b6851286c3 0xe8c03f8a130dd6 0x14044d08cc3073e)))) (q (q (q (w 0x280401c8a110dba 0x15242a589f10a86 0xe7c55482c282bb 0x150c500844d0896) (w 0xb0e2a4854b13e2 0xb0c682837b0a5d 0x2804280870502ba 0x27c40b780390a86)) (q (w 0x17da0aec5490a96 0xe7c072839d0746 0xd84161847300ee 0xe42a18a0102ba) (w 0x15242a589f102de 0x52c1e98a8282bb 0x2aea0a5ca1513a2 0x5c40a58c1f09fa))) (q (q (w 0x249c417818b0462 0x27442a1871d1176 0x7e452d8549142a 0x222c577886f049e) (w 0x1ea42f2880705de 0x1c444468863112a 0x52e2a586ef0dba 0x2b520b8ce051a55)) (q (w 0x1dc498879102de 0x5c44a08885158a 0x27c42a18a011362 0x1e42127c5490a96) (w 0xb0e1ac860f103e 0x356450886310175 0x2b742fc8d69049e 0x2504215860f0b22))))) (q (q (q (q (w 0x26c40b887050a02 0x152c4f885431402 0x160c57d40bb8e6a 0x93e4d881711262) (w 0x1e4405d8c371435 0x28044f889b1049e 0x2ee4a085430a96 0x1b741c881e11a79)) (q (w 0xf244c6437b8c62 0x64c08182e08753 0x1dbc50c43b39222 0x14c205dc0bb076b) (w 0x250444e87910b8a 0x2dbc06443bb8e6e 0x47a1e4c6d702d2 0x8bc30c43d3858e))) (q (q (w 0x2b14682422f889e 0x144c146846e87b3 0x24c43c88c370856 0xf0a146c9b10a02) (w 0x5a4653844b07ae 0x2b1412080390e2a 0x1164146844d09ba 0x26c428087051282)) (q (w 0xf863bb89b8851b 0x26c4215846706fd 0x11340268d0486ff 0x154c22d43e5873e) (w 0x32821f4c47f094e 0xfb610e81031716 0xfbe4f8854b0769 0xfc63b783a31431)))) (q (q (q (w 0x23b401c80d502b9 0x17dc4d083ef0176 0xf841c780e507e2 0x1dbc50c80bb11da) (w 0xeec1828ac882bb 0x286c1f8cc370e2a 0x26c428080bb02ba 0xdfc1cf415d87de)) (q (w 0x2ec0ae828d00ee 0xdfc1f2415d87de 0xdea146c705051a 0xe450c8a110dd6) (w 0x284c50d837f8ede 0x14041dd8a9d186e 0x346c017855c8777 0x1eec56c85451422))) (q (q (w 0x17c1dd80fb025a 0x23b414680e50366 0x1ed41bf8a128777 0x14041f8437f89f2) (w 0x23221f2c28d1362 0xf9450d837f1742 0x28442a28ad9101e 0x3941c783bb0072)) (q (w 0xf841f7815d051a 0xed205dc0bb11da 0x2ee05d8a010a86 0x28620aec2d706bd) (w 0xaac488428d8f12 0x356456d859906bf 0x1b621bfc0bb143a 0x5a42ed83c304a2)))))) (w 0x2ec1bf88850ac6 0x94650d81510a02 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419247152002633912475140212974032112369668),(2,2040039),(4,1769950938648330244),(6,100066162565253),(8,119860593524869),(9,15101255881),(11,119860593524871),(13,119860593524883),(14,20771337607270500553677534112361201693),(16,314471832627739589806016340009),(17,136901613223976),(18,1013431426019295304),(19,10920940888539839766533),(20,32039854985043498058162197),(21,128450877253388956818538501),(22,7674638256168252850309),(24,64986515060305552884154408),(26,17047003262),(27,136903560593494),(28,1876169),(29,100609676443681),(30,14161658060),(31,23021148774990059322270873026232657825918297489480),(32,8503915432530470034240835445642906287510115372999412241364157178759512082),(33,34894767849226803934991021842935812428190940774444),(39,1144032511308595272),(41,11602063193991935350354824634216382410221104119837),(42,139652406165625),(44,70126220915305778919956615),(45,9076694405056833142919),(49,11602063207603230047492104238926142863872901759005),(55,1117002668415320073),(57,2576128491969815615461235752165404),(59,110510113611816),(61,110510113595432),(62,110510650499112),(63,571996005928749350184985362528),(64,1044954973807870087),(66,84627131806909561951125512),(68,1207024624592855044),(69,8560158545545769582632),(70,15100780691),(71,968354193227153461),(72,123158725075040),(73,136904230830144),(74,108313439240333),(75,515044717463179285298995593348),(76,8301940153461960220805),(78,314474552489441279634735104029),(79,389300641935232441916208542080267184160785),(80,422001312795394800300169552841032769847337),(82,8264965591173184823392),(84,107598678058756990325628973),(85,9798992004),(91,1491011),(92,1116978477548445729),(93,17114595424),(95,940927521831035346569444827156),(97,136904768413748),(99,314471832627739592005039595561),(100,80273342496888),(101,547207885371119317704027594784),(103,8302034753246813479057),(104,136902620217416),(105,9076816018191837995155),(106,68917036827763318862569568),(108,139102315380893),(109,968374535534575763),(111,314474553264073912597447180310),(113,547226623795150881185602134048),(116,74961518288809287799062648),(117,63473212966842433501583026411140349968),(119,10000425012),(120,86321663090740),(122,824246153117728854),(123,10000310324),(124,702643465285042229),(126,1787965338030366724),(127,1026936177184374916),(128,314471831225602389870454767636),(130,1787965339640979460),(133,14130777965446639697951),(134,136903559970902),(137,520014601272855207361281402985826274959382),(141,5132014198089049122972927460294709),(142,117659959279767),(143,8560081975006121230376),(144,314467297384812425589882609684),(158,138553834045561),(159,136904567087156),(160,8080498149338322731155),(161,126035128867289459990110249),(163,7896071240446439505981),(164,17046683745),(165,37220960057518891868225543869320060981),(166,4685909879624235917343),(168,118210989957172),(169,1950128461331210271),(170,127008962437172),(174,1121531560634777640),(175,59489565134428437494847398675124396038),(176,16711123008),(177,15385147566805177770004),(178,9298154414233064145051),(179,37783433323410446352719904),(180,12013690932),(181,7932924208294592167999),(182,123155771826209),(183,15638011944),(184,113263187828869),(189,118211392823431),(193,1004420928095117408),(194,123154966519841),(195,1387177408263913501),(196,1121514518138241171),(197,1396185707164639263),(198,1108003719927357575),(199,7564070381167729320071),(200,1387177408666705956),(201,123155906043937),(203,2576175535806817837663254319800352),(204,1148544363515273416),(205,67708037144608448042705000),(208,386578382959305066761281567924922548912145),(209,38387859353240412939870237),(210,314474552489432272435614572573),(211,38387674881315867560681513),(214,38388006850631808145678353),(216,136353804124257),(219,11806208975237504278545),(220,37782510824075525559132180),(222,40878446649287331345998688989603840134),(224,11806353092076122742801),(228,125357748543540),(230,2542589881360473824627253071450406851435036725),(232,1116979577060073505),(233,63473212974265539158703144723340951583),(234,74961333834901890245099640),(235,9187478466033005797508),(236,7932964730244871258176),(237,94001324810660692282327078),(238,118210789040263),(239,15053034108739421585474),(240,126035128849273409461723177),(241,14093884494344469569567),(242,42208100647457215668807150002067906580),(243,1013430876330254481),(244,14020088513049668362285),(245,139101711081605),(247,292173496603562474858977927190),(248,89464348029149190027550728),(253,10773348927599706152964),(254,95118829191208),(255,14698127381),(256,90718635196456),(257,125905154768936),(258,314474552710815711071929016361),(259,107600485893721058993545284),(260,869295341517209652),(261,125905155432500),(262,69219305189670870863249510),(263,1026915284114505769),(264,13154541620),(265,1026915284114505781),(267,160950945486661509220533534742),(268,2150190453584585897409895756611588),(269,4686036011203080994878),(271,10920940922624901677063),(272,9150598493086072537208),(274,100617059360808),(275,96218475716648),(276,127005338427432),(277,100616522227752),(278,127005875298344),(279,8781695141206379520040),(280,940872213290302520503185481805),(281,14362935417),(282,9335052418625299865762),(283,74356059173765447081541684),(284,11363649245956354228265),(285,1035923583015108649),(286,864792845494951977),(287,314473646274736963220765335593),(288,896305396288897076),(289,7181353014),(291,106115556941876),(292,1693419988264484965),(294,1031445275376517253),(295,9408825884121255657629),(296,2810228770419143392331612050770885230608179252),(297,31133566403653505653219348),(298,544994935452770372),(299,2576123542324171682469133957726216),(300,11806479210458210877493),(301,101716033871912),(302,14905541226988472623148),(303,11843381716801947181111),(304,101715899654184),(305,1031445275578392782),(306,6789194543930004275240),(307,8560118009300832780328),(308,1116998273120780329),(309,8560118003803140194344),(310,8560118009300832550952),(311,1806001728584532012),(312,38387896246749454301323311),(314,15385147558008749203476),(315,11843381721201604542526),(316,100615985537171),(317,1032480380771010924905849700397),(318,11807303351597028188189),(319,102266259734690),(320,32039854985043498058162180),(321,75566055071195375877660806),(323,269902968788186869195566759985),(324,4686036004053637832735),(326,123158255304800),(328,118210654445701),(329,105016045478050),(330,846777896961876020),(331,139652339056761),(333,126038264890353077132386357),(334,15385147560757058314260),(335,515045019694647706352442474631),(336,945882908765635709908103430191),(337,4219176990841382905791989645017120),(338,1031427681042202664),(341,38388007003775639509983263),(342,21104030033899525819814915468903825468),(343,108203214755541699262930991),(345,3568263527607189246879915393821370851401130001),(346,136903559659584),(347,106114751766568),(348,963856087936049173),(349,11879686184),(350,2576168112700127722386565512773654),(351,11437553318590417379350),(352,16644751560),(353,8265069197056572915764),(354,8265109719557211693089),(357,1044949476249239623),(358,106114751782952),(362,3800484176835083935785),(363,136904835670056),(364,999917328065093779),(365,15638241320),(366,15638257704),(367,128108608430120),(368,255035295425001063863829135382),(369,136901614297128),(370,12953460776),(371,11879456808),(372,2576128492272046993798201084141572),(373,4686035992508765741087),(376,11363716799951167463444),(379,136902151184424),(380,14646976032994075500562),(381,12282388532),(382,12550823988),(383,846777896962129972),(386,8117513234125992140853),(387,869295894159401012),(388,2535593386949125638319018499899414),(390,1387141674136010772),(391,1026874047126208553),(393,1387172460461588499),(395,1121531562514907176),(396,125909114552392),(397,16712015912),(398,101715899752500),(399,828760198978109492),(400,846777896961998900),(401,106115288719400),(402,846774597487591476),(403,846777896022474804),(405,1396149973036613654),(406,4686035998005652791327),(408,37887541671996290453100601782317785129),(409,2810177),(410,21103725755664602793293956060455157782),(411,123709487816756),(412,106115287646248),(413,101717106917416),(414,1116998273119723561),(415,855785096552431766),(419,4259615217133407037070513791978543282880233516),(421,14020088505352818434077),(422,5387052824449145184297),(423,136901614297140),(424,1031448572635545640),(425,138555176222816),(426,532372554315810976548017905704),(427,76473708644070288323223672),(428,10537312308),(429,106115557072948),(430,2743284337150015106451476423829630713573376032),(431,4543650978658395358906692055842871),(432,9371954862285060898845),(433,1013431975908999325),(434,63641820868159523130697535260079857695),(435,127558718431396),(436,123709420126272),(437,1049454175321366676),(439,7416460413525533196328),(440,1030042585508132282575119261727),(441,66498853084087589239234692),(442,136903559987286),(443,314471832295536066892524675092),(444,69521167628617264081068182),(445,37783396506503285150490665),(446,2150173131189928875084353894891550),(450,13023973324872827199510),(453,14020088509750529450013),(457,569520125518123724543001305192),(460,123158792011872),(463,67707778903702215125106740),(464,869298643609600052),(465,1008875044128759861),(466,851275997957562420),(467,76473118388800024053579872),(468,287221736372633977464543240212),(469,4095636603756207259692),(470,139101174472756),(471,139100905775156),(472,138551887888481),(473,4543650971403770277837970224840745),(474,140202765910112),(475,314465182133594509408584589334),(476,103365100068916),(478,38387896201690914952224790),(481,9076816019291618295955),(484,7416397348285195419700),(486,16979329088),(489,8560036937908456136744),(490,136903559790678),(491,15436906723),(492,74356870911563984962470020),(495,311992928758686608703401328670),(497,1121496923536261172),(499,7121303503895436451997),(500,69520983183700023686955061),(501,74356022284786945529905204),(502,255035295166683587640348016648),(506,828760199582089268),(507,623979815286658157105034461236),(508,262463237744594295481530769412),(515,1121518367771648162),(517,127008492937366),(519,1013430326641557663),(523,1108007568822427783),(524,7563957791726800871560),(525,11806479192864413949969),(531,107598678045244540498288645),(532,1459208065542299652),(535,257522057164172480027539349524),(542,139102315061300),(552,968361341596360756),(553,1108009218089869462),(557,1035941177416278150),(572,15237582613718174720022),(573,1126021967331451037),(574,15053020595190753755202),(579,932334193106534532),(581,4095636594410358423596),(583,14093884496543895789647),(585,81922609283100),(586,9076766473647598149791),(591,609136020496080754006604038278),(592,76775349870719781284741294),(595,14094540948),(596,15385147558008749203492),(599,314474553190408538990710325280),(600,120960708747316),(604,2150170653798176453410861072367660),(605,1013428127618293917),(608,7268863942936511954996),(614,84672462872628),(616,1144052860663316666),(628,76775866172376164510892084),(631,846777895552704564),(639,1040449725516660871),(646,1112492474402766900),(661,8523364137141049639047),(664,122060220711062),(669,8782575547291691768124030245576745),(674,93091014645392451370721300),(681,85771907293237),(686,702644564997996597),(688,1441221704109490207),(689,14765154356),(690,70427677525886399354667060),(698,8449613206687204286623),(703,9224385467181551575197),(706,1139540462795194525),(717,4686035998005518434333),(719,11363649248705133256724),(732,13134550210372281212969),(746,14020097521897922011165),(749,103366442246196),(750,923345687764066357),(759,292173496603584993957834391574),(763,4464580473187998277652),(771,1031425481684066356),(775,112713432014996),(776,7932928714642998607924),(783,1040445876622377156),(793,2039934),(798,11363757335096324431892),(803,127008962355252),(809,37783285587324972227100694),(815,120960373202996),(818,4686035998005518549021),(828,107598678076773038438522948),(833,136354542370936),(834,37783433390982034291671069),(835,4686036011203080773682),(836,1135037413527888044),(840,11474167580812160262173),(841,314473344264642967556929617951),(847,1117016417478754424),(852,14094316844857841688631),(858,1387154319325175837),(864,7647018130938571280943393435738153),(872,1130507972356915350),(905,15089733919010300411908),(912,123709488029855),(927,1711436585126035516),(933,1139548159443869884),(938,1720444884026638398),(942,138555311251631),(943,138555311210687),(952,8301967182756440096913),(953,14020520895449146540148),(956,7932969247590541836447),(968,1008926177124515936),(969,1396185707164516383),(970,1751958533056086060),(971,1787965337157812228),(973,1823994134176776196),(974,1842008532686258180),(977,2576175539735826751410799137669158),(978,1769972931565568044),(979,3514653),(980,3547445),(984,3318029),(985,1108009218089869447),(986,1040449725382860936),(987,3481873),(990,3449113),(991,3514649),(992,3547417),(994,3318043),(996,262470492037476332793191841836),(997,3547421),(998,3383583),(999,3514655),(1000,3547423),(1005,3481897),(1006,3547433),(1008,14499618272979467206722),(1009,1783483730447679532),(1010,292173496529775496914872295446),(1012,1842030525603495980),(1017,7674624745370176069774),(1019,4686035980413466746909),(1022,1896033036785582088),(1027,3547447),(1028,314473344264642967556124311583),(1029,8523395679379462021252),(1035,3547457),(1038,3252549),(1039,14698127508),(1045,8412697197792869286036),(1047,126035018231867610875183154),(1048,14610298737421724516418),(1049,3318105),(1052,262470492148165809933201719312),(1064,10920936402533539455012),(1067,136904097587398),(1068,4686036011203080978492),(1073,3416421),(1074,3449189),(1075,3481957),(1080,3481959),(1084,8560329696077853892743),(1085,1044949476249747589),(1087,314474553264218049226603929629),(1090,1008886589873487968),(1102,8043748802220925706402),(1106,15790975927630359339028),(1113,74960817064825511073480744),(1115,38385793119740276307787798),(1127,1135030266232430748),(1130,126035128835757662777286697),(1132,13134545706772720951337),(1139,1134992872366907445),(1150,7010591510957521100935),(1174,14020088509750731038780),(1176,140202431144134),(1177,96718751479049958212427805),(1179,122060220457095),(1181,122060220211335),(1183,4686036011203483729982),(1187,936859236700397701),(1189,4686035992508765798431),(1190,1387177408264028189),(1192,2576128491667288936085707345477676),(1214,38387896273750158593155101),(1215,14765236371),(1216,1117012568181407864),(1218,1013431975908991133),(1224,123708548292741),(1225,125908510998661),(1228,609136020865056176126933139590),(1240,140202162643145),(1241,9076622340864584368191),(1253,314470321470415540720478142508),(1255,299617157098853693286393544736),(1257,14905446628855839596585),(1261,1144014365272825887),(1263,2804229396311583113222),(1266,1116972980930379896),(1268,8412616117600708796470),(1270,257511175503508768520681955336),(1276,1144051210120527998),(1301,314474552304843223513463783446),(1302,107598678058758090038738980),(1307,860288145685758111),(1309,8043685748527271575685),(1320,14093884498192558907423),(1321,1148536116574019785),(1322,3383639),(1323,3383607),(1324,14093884498192760234015),(1325,3416445),(1332,16846127252),(1333,11437512784544503603222),(1334,74357461301979076927676551),(1337,3383679),(1342,37782658519626953905217568),(1343,11363757332347545362452),(1344,108203214782563847118823494),(1346,14020088513050675093573),(1347,1044945627757289607),(1349,314474552489432272435614580767),(1361,999917328266420359),(1362,14093884496543291547703),(1364,8486529217774857560160),(1365,69219305189670870863904840),(1367,123708817088660),(1368,9076816018191838306482),(1370,1139548159443697773),(1378,7933005284632488460420),(1380,14765711508),(1383,139654620700759),(1384,139102315061396),(1385,13758783636),(1386,1044947826982305928),(1388,3416373),(1389,9076766473647195152519),(1390,112713432014995),(1391,860288146021327007),(1393,4686035992508765700127),(1397,11843381719552337100862),(1398,9150409306713055330424),(1399,3383655),(1400,314472437607126708736328433696),(1402,7932955736241568268438),(1403,122060220588179),(1406,36572293687334791498874900),(1410,74357498235995219993215048),(1411,11400650854583918886972),(1413,309521886338902304169849552916),(1414,109964048474176),(1415,108205022599511867673821254),(1417,38385793119740276106379296),(1418,314474553190408538990576066592),(1419,257511175503540295367743766536),(1423,1044947826982289544),(1424,127557107785864),(1426,11437553339481138208799),(1427,138551887888505),(1432,1720444882952634419),(1434,314474553190408538990575878175),(1438,38388007003754196415979542),(1439,1139531116677685405),(1440,11806488200064608370720),(1443,9076843046387410395302),(1446,14094442945647475408958),(1449,11363937507118831517716),(1450,1144037465621373086),(1453,11363649242107862130708),(1454,287221736446443471758726266900),(1456,9150598493085333971064),(1457,309521886338974364513270726688),(1458,4685909879623765975069),(1462,9371954918371362455710),(1463,115462211084421),(1464,14093884498194169970782),(1465,16711139452),(1467,314474553190408538988696821789),(1468,5152341173534926836467689682354326),(1471,11437553318590417354790),(1473,136904768676024),(1474,4686035998006323879967),(1478,1044961022799282309),(1480,10920927395334150496294),(1481,8117414157133750182035),(1483,900799095143669793),(1484,1126035161940942995),(1485,15348222528170928521238),(1487,135254830145686),(1488,1441187618913329169),(1492,139654687866976),(1493,14020088513050138124341),(1494,14430011540),(1495,1441220604597764125),(1496,3137893),(1497,936859236566360199),(1498,117661166739542),(1501,7674633752569565028488),(1507,13171538285660035973180),(1508,1040455223410835663),(1509,1108009218089869510),(1511,118210789040275),(1512,9150553435095270719608),(1513,9372080983420290474079),(1514,609126650177158998776142250116),(1516,1044958822098567304),(1518,1035937873579024425),(1521,11437512786193771044895),(1528,172884213794315999365151217887529065201710),(1530,855785096552194183),(1534,66497856797758229383905413),(1535,38387859407305049750503455),(1536,14020097521899197399100),(1541,16644636759),(1544,14093884498194169970750),(1545,1040455222470705287),(1546,9298194926832661831741),(1547,9298059818841827450941),(1548,14093884498192089202719),(1549,7932901679850289528979),(1551,1396180759832092691),(1552,269902968640626434001976442908),(1558,136352327540800),(1559,11437445230550092947487),(1560,1117012568382709880),(1563,139102650998985),(1565,9150589481488032718968),(1566,76473708644070288323240056),(1570,62871559003799854209179781),(1575,11437512784544503578655),(1578,14765670421),(1582,9150553421901131186296),(1583,14093884496544902029359),(1585,1040453574143393993),(1589,9298127387684947132540),(1590,1396146124343336982),(1594,16979525696),(1596,574474000446782233771974582422),(1597,1607818055877165076),(1602,11806488233050628382752),(1606,11806479192865621934111),(1609,10920940921525859852293),(1615,123709152665801),(1616,1396151622304055327),(1617,127007486189734),(1618,2150190453584401461496005454520324),(1619,9298167939327006572692),(1623,108202698242201285109932073),(1629,128108607766600),(1631,2576153250165031468994611160285204),(1632,74961592138865116760277112),(1633,968389382095954055),(1634,14093884496544365289527),(1635,9408956488510449180792),(1636,31133566412661804285370376),(1637,38386863053417298511839264),(1641,136352864600161),(1642,16644636769),(1643,136352394887288),(1646,127008492937417),(1649,4686035998005652668447),(1650,63473212966837899587181743815665393708),(1655,8228216242957416915008),(1658,74357424376962982666748038),(1661,7932969247040450379935),(1663,309520675531379683284700364822),(1664,1117019159478968419),(1666,135254360244374),(1670,14765711556),(1675,8302025738900263403679),(1677,125908511432852),(1678,14765670533),(1679,314474552489265612859512143894),(1684,127008962699471),(1685,120959769223301),(1688,1035953272043544681),(1691,51177428023221085793878941840464576518),(1692,14093884498192558989367),(1695,139104864895072),(1698,1108003719927685270),(1699,2474746160557239841457292339200020),(1703,139102650605716),(1706,1139548160517439645),(1707,123709487816852),(1708,1108007568553951367),(1709,136904097587335),(1710,2393557084698662332589892580884502),(1711,14698111124),(1712,1441187618913443871),(1714,124809670926537),(1716,125908847091913),(1717,1441187619047702557),(1720,127008023060630),(1721,16979828883),(1722,136904097587350),(1723,1108005919286091926),(1728,1139547059999326328),(1729,139103254282336),(1731,10330604571072852557832),(1739,125908712800453),(1742,139104864895063),(1744,140204376522848),(1745,136347898544224),(1746,136347898544215),(1748,16980336836),(1750,15200572009439448866836),(1751,1044948926493933704),(1754,123158724870231),(1756,8265123243003834048608),(1757,40878304570894211339735576678628859967),(1758,11437553330685716389941),(1762,14942159966418610831366),(1775,127008022913159),(1779,20771337599841348607198328976205774877),(1784,1108005919286091923),(1789,14429757573),(1791,519972560543226244764445460867938014035999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc2128207063d 0x81e0a88885073e 0xdfe28a87730641 0x144c467803f0335) (w 0x150c50081510a02 0x152c4f880391552 0x60c1af419b8c06 0x2c94132435f8b32)) (q (w 0x2a8c49d89371222 0x7b417f840d06be 0x66c212842b145a 0x81c1bf844d06b2) (w 0x1b34403886314b6 0x94444a888d0e3a 0x1bc41e682491436 0x280428080bb143a))) (q (q (w 0x180c55483d70a86 0x1b744dc82091342 0x152c4f880391422 0x22120cdc0931432) (w 0x2a8c2988207821e 0x171c215803e84a3 0x244421f82510306 0x201c5778793195e)) (q (w 0x1bc412488951116 0x150c50080bb143a 0x28442f286031552 0x8742a589f10072) (w 0x240548c92807f 0x4c40af88250f4a 0x6040bf80470266 0x1f6c43887cf195e)))) (q (q (q (w 0x200c40288630d1e 0x67c3c98371066a 0x60c48883db0206 0x280450a89d10b32) (w 0x2610e86dd0bca 0x66c19c83cd007d 0x5444dc82091342 0x150c500854b13e2)) (q (w 0x36e201fc0931432 0x9040b48c1b1abe 0x944442839f088a 0x11e0a889411546) (w 0x6f2049c0d5073d 0xdfc3c8807701de 0x8541768b0504da 0xce41728793189e))) (q (q (w 0x22b4318880714b6 0x1c7452882ab116a 0x24441ed83cd1436 0x2ec50e86e90306) (w 0x166422585010e12 0x284436e864119ba 0x26e410489a10072 0x152c4f885431402)) (q (w 0xfc50980051432 0x10ac02c839e8153 0x112c32080a90906 0x152c50089f11ae2) (w 0x284c0028a190a86 0xf3450d403f807e 0x286c1d1807e80b3 0x26e43c48a190f06))))) (q (q (q (q (w 0x32944a640a9807e 0x10fc476860b06c2 0x274400f839302e2 0x2ec50e86e9142a) (w 0x284450985e51552 0x37fc5b841338072 0x2bdc6bb85991222 0x153c09988850222)) (q (w 0x1c3419489d10912 0x1ea406a85011986 0x2bbc2f2827b112a 0x296c118888b14e6) (w 0x284c5548249111a 0x1ba401c8a110e3a 0x35120afc0bb143a 0x1e4444e84e1039a))) (q (q (w 0x1c3405d8a1d1282 0x10fc5878cfa82ff 0x2bdc5e7830316aa 0x5fc23f8133110a) (w 0x1ea413d8aef02be 0x92444a888d1116 0x330c3c180d51436 0x287437485010652)) (q (w 0x1e2450c8aa90176 0xe45088a130bca 0x11b421f814a8267 0x30dc21584ed1436) (w 0x2874198816f1422 0x24420cdc0390176 0x924128889502a6 0x2ec50e86e906be)))) (q (q (q (w 0x138443d805902a7 0x28444a08791113a 0x2ec50e833102de 0x2aa409989a10336) (w 0x28640548a130072 0x16601f89b90f12 0x10fc0a984330725 0x12241e68a1b0296)) (q (w 0x4cc4d0819b00b2 0x28640548a131552 0x287401c87891422 0xfe01f89b90176) (w 0xfc50085430519 0x152c146403f9372 0xfe4dc803f13e2 0x166216864d163d))) (q (q (w 0x25043c8889d1b5d 0x296c53981128153 0x2254446888b100e 0x2f540ee80c88227) (w 0x3dc6fd83e28267 0xd3c32581c90266 0x4ce37f80c305f6 0xe0418f82ed0f45)) (q (w 0x2b242b2836b0ada 0x332a0a5cb830a02 0x1664476816d072e 0x52c07b81d706b2) (w 0x286c10e8a110dc2 0x2e0c3bd831b0c96 0x1450980bb143a 0x150450081331342)))))) (q (q (q (q (q (w 0x25044f8854b1432 0x7d41fc414b807e 0x2dfc195885105ea 0xb3c43988070fba) (w 0x17946648caf0592 0x87431680710796 0x2844325836682a7 0x454682843f02a6)) (q (w 0x5b41f689110306 0x3bc0eb83590192 0x274406e831d01ee 0x2ec50e8a151282) (w 0x150450086ff007e 0x8c03880051426 0x65a0cdc54b1432 0x2874476816d072e))) (q (q (w 0x7ea0dec03f0176 0xb3c01387950fa6 0x64c1d983ed0ca6 0x200c3ed8a151222) (w 0x322013c21d0656 0x2144013810f02f6 0x3ec19588030fb6 0x6f440f87911a8a)) (q (w 0x286c38e823f0d1e 0x1bfc508843b0ef6 0x2ec50e83cb0de2 0x8743168071007e) (w 0x129c5d680051426 0x2804564856d0a02 0x9e2a58a190a82 0x341429781830019)))) (q (q (q (w 0x17ac0a980ff087e 0x8c0cd84a7004e 0x274409989a10296 0x2ec50e8a151282) (w 0x280428086ff007e 0x28640028a130a82 0x30a006c9f10a96 0x83c17340278cae)) (q (w 0x1fcc06083c9064a 0x29c2198449074a 0xd6423b84751776 0x6140b684f90586) (w 0xfc4a0819d0326 0x3401c86570e1e 0x23240db88ec81ff 0x11d427084f90586))) (q (q (w 0x21c44068caf087e 0x189c195880314ae 0x2ec50e83cb043a 0x9c4d08109007e) (w 0xe450885e50cae 0x145098a01001a 0x15c433a89ca8267 0x25f42578b630af2)) (q (w 0x1b8438e83cb072e 0x15b41c08a2a8297 0x23b41ac865f0a1a 0x1b2c50d86530296) (w 0x4cc01187190ef6 0x195c01c8a1101fe 0x1bc44e88a010212 0x2ec50e80051426))))) (q (q (q (q (w 0xfc00680271342 0x13e41658cae81ff 0xb4440188c910e2 0x87431382e10656) (w 0xf2c32b87190046 0x287400680271342 0x3fc37f803f0176 0x4ce0028a130bca)) (q (w 0x13e419581db08e9 0x1c64011821d0c4e 0x179409981850cae 0xf2c0028a130de2) (w 0x287400680271342 0x3fc37f803f0176 0x1c62099c00d0732 0x70c20c415385ae))) (q (q (w 0xb4432b88c90152 0x28743138257058e 0x14509803f0176 0x194402c80a88337) (w 0x24446bb819b1422 0x3ec09481270206 0x57401389a10266 0x16600680ff0dfe)) (q (w 0x101a094c77b1435 0xe5c2b68ccb0b32 0x2ec50e8941037a 0x23b40028a13043a) (w 0x164094803f02da 0x268407f86ff02ba 0x1b0202cc00d004e 0x9242a18a010012)))) (q (q (q (w 0x2ec50e803f0dd2 0x1cac55a82548013 0xe9c05484250b02 0x273c1c0800902de) (w 0xe45088aa90dba 0x2874374845f0796 0xfc0b688ed0176 0x342a18a01186e)) (q (w 0x2630180591432 0x140466180390125 0x3fe395874a8127 0x1ed41c080a90b02) (w 0x3ec48883b70c82 0x318c6b885990306 0x287461b80091426 0x24c4d085010176))) (q (q (w 0x16450c85431402 0x2601f816d001a 0x2aa40558631045d 0x18846b485631422) (w 0x12bc4e7868b0ada 0x1c7436d839712fa 0x23b40b680091436 0x26841e581510dd2)) (q (w 0x28642a18a010126 0x2ec50e800d00b2 0x130c3da4009807e 0x150c500850118c6) (w 0x16450c80090586 0x5bc0544133801a 0x2aa41af82490d82 0x286c50881331426))))))) (q (q (q (q (q (q (w 0x207c307843d1a36 0x24c4d0800906b2 0x150c3748a010a02 0x287400680591432) (w 0x2d72004c03f0176 0x4945398d750d52 0x100c2f7880d01f6 0x2ec50e83cb0dea)) (q (w 0x16600482ef007e 0xfc02c83910251 0x4a2099ca190012 0x29ac3ff8ad90c7a) (w 0x286409981270256 0x2ec50e83cb0dea 0x942099c009007e 0x30dc0f5889d0306))) (q (q (w 0x5b459e8a1b167e 0x28744a081270326 0x4cc004803f0176 0x1c446b48aa88337) (w 0x295c476888b0b26 0x14c407d8a6b03de 0x1bd44a08cdd046a 0xfc05d8a1d0796)) (q (w 0x66c09980090dbe 0xcc41178aa8836f 0x35a444286210d16 0x164c0f587110eaa) (w 0x23b444588b51ae6 0x2f8c0f78479100e 0x16640c189110206 0xf2c37a8c37036e)))) (q (q (q (w 0x1b7c01f80bb143a 0x6de0cd81330012 0x286c1c883a3139d 0x4cc36f819b036e) (w 0x2ec50e86f50796 0x5fa099c03f0012 0xdec0af816f1642 0xe41d18a1100fe)) (q (w 0x2ec50e86e90a02 0x4cc4d0803f0012 0x29f412e84ae80ff 0x2e0c28982e30ada) (w 0xe432b8a1101aa 0xfc05d8a1d142a 0x57e2a688330a02 0x4cc4d0851d08be))) (q (q (w 0x24371803f0722 0x66e50d807f1432 0x36a20dbc3771221 0x30dc01c817f01aa) (w 0x243bd8a190a02 0x54a0bfc1331342 0x5fc0cd41bd85c6 0x268403f80a482ff)) (q (w 0xfc0bf81930266 0x195c59080a880ff 0xb146bb807f1432 0x2684386817f0326) (w 0x329203fc03f0266 0xc3411c81e901ce 0x21a443387a91146 0x109421f88d90c16))))) (q (q (q (q (w 0x232427c847708ea 0x784407886d1742 0xe442f281f30c4e 0xe450d8a110e3a) (w 0x28544e886570ef6 0x2874379803f0012 0x6f40028a130176 0x28042a18a190e02)) (q (w 0xa6410940a580fe 0x15c02e811f017a 0x2c27c8a8705ce 0x1bcc06f812880af) (w 0xfc05289a10212 0x150c50c80bb143a 0x176004807f1402 0x286c6228d731109))) (q (q (w 0x18f427c82e700ae 0x674095818502da 0x284416a865700ba 0x36f43ff8ad90072) (w 0x284c05289a10796 0x28042a18a19000a 0x2405d8a1d00fe 0x49c15f4057807e)) (q (w 0xe4414d80590ffe 0x28743bd8a1b0e3a 0x140401f80090176 0x152c50c85411402) (w 0xa7a02cc05713e2 0x127c6ba818309e6 0x64c0c2816d058a 0x1bfc002803f033a)))) (q (q (q (w 0x2804280854b1432 0x268402b89f10a82 0x15b459a405d80b2 0x45c68e807f9222) (w 0x28745e78d050192 0x280428086ff0176 0x27c42a58a190a82 0x17402c89a100ae)) (q (w 0x24371803f0722 0x101c08b807e814b 0x29422d84c71a8a 0x1405d8a1d1282) (w 0x14042a58a190dfe 0x15c4f885411402 0xe4402e80591342 0x1fe00486e3007e))) (q (q (w 0xfa40728183036d 0xfc05d8a1d11da 0x280428080050012 0x27c42a58a190a82) (w 0xdda052c59900ae 0x287448885cf03fe 0x1664004803f0176 0xbb412982e28153)) (q (w 0xefc6dd8a1106f2 0x343465f8425086e 0x60c253859101ba 0x35142cc80a50152) (w 0x4646ad81dd031a 0xe44371807f0016 0xfc00480bb143a 0x150450085010dfe)))))) (q (q (q (q (q (w 0x152c50c80051426 0x1644d0805713e2 0x3cc064400980ba 0x4a2005cd4f1ae6) (w 0x27c42a58a190012 0x140467a400980ae 0x1660288d0480af 0x1bfc0028501093e)) (q (w 0x17408a820680bb 0x343468e81830856 0x14040048941080e 0x1fe019829080bb) (w 0x1b8c22f815f1341 0x8440b681890fee 0x2ec50e8885019a 0x2403f870f0a3a))) (q (q (w 0xfc4768397175a 0x1660268058814b 0x119c2c880a51435 0x34146bb889d0ef6) (w 0x250402e810f0312 0x1fc37f8059110a 0x3345bc405d8012 0x14045d68d0d03ae)) (q (w 0x119c68240a58dfe 0x286a054c6ff0312 0x7bc67f88ed0016 0x1450986f10e1e) (w 0x3ec50e891107a2 0x4444d0803f0326 0x2ec02e80a50152 0x1bfc02c88851282)))) (q (q (q (w 0x2d32005c00900fe 0x201c36c8599116a 0x119c61783d710ae 0x2c006815d0072) (w 0x2a408880d71342 0x17448883d1014a 0x1bc403f8059110a 0x250400286ff1426)) (q (w 0x2401f80bb143a 0x9a4130400b8a02 0x286a006c4c1064a 0xf2c0c984af0e92) (w 0x1b7401f80bb143a 0x1761c0856d1422 0x3402e8183008d 0x10ac2b180ef02d2))) (q (q (w 0x54401c839f110a 0x2864004803f07f6 0x4942f7400d8652 0x11e17783cb0202) (w 0xe3c4768d731435 0x1f40c280470722 0xcc21888850662 0x2ec50e86e90012)) (q (w 0x286400686df007e 0x36447640338016 0xfc1c8838f1436 0x17dc122807c80bb) (w 0x4ac0c28afd116e 0xcc02e8047024e 0x1404004800d0dbe 0xf2c0058a190dd2))))) (q (q (q (q (w 0x3601f80bb143a 0x3541bd811b1435 0x2874374803f1422 0xce4d080930176) (w 0xefc1a1825b15e9 0xc0c6b88aa9139e 0x1f444281850222 0x354019805d00f6)) (q (w 0x1c3404986df0072 0x2401f800d1342 0x2c50c86e90a02 0x286404880bb143a) (w 0x6144f6400d8016 0x1d410e862b1192 0xf2c2a589f100ee 0x14450981dd1342))) (q (q (w 0x2864006804d09fe 0x2ec50e85010016 0x2e004805f007e 0x2c50085431b05) (w 0x189c305400d9436 0x34e450885210bca 0x201c43888b50072 0x42410e832b1006)) (q (w 0x2ec50e86f30796 0x284c2a089f1007e 0x28042a18a19000a 0x100a019c00d0016) (w 0xc0c13c8dbb02da 0x85403a8079110a 0x1f5c5d0824b1192 0x189c0f981e1101e)))) (q (q (q (w 0x14509800900be 0xe444a589110e02 0x27c401989a1004e 0x28042a18a190a82) (w 0x287401f800d0016 0x15044f883990176 0x36d2006c00b1402 0x2c500800900fa)) (q (w 0x38c4bf4027801a 0x23b424988850a1a 0x1dc03d815d0046 0x28644f880df0296) (w 0x150c2a081090ca6 0x1bcc00489d1030a 0x9c006800b1402 0x1b8401f80bb143a))) (q (q (w 0x284c0028a188067 0x2c50080330a86 0x28042a083188067 0xce0198a110016) (w 0x8c2ed87490ac5 0x22146b988ed03de 0x4244f8807700f6 0x150c50c81850a82)) (q (w 0xfc1e580331436 0x2c50086f30012 0x9c00680bb143a 0x9e38081bc8013) (w 0x150c2a08a1913e2 0x2684006800b1402 0xb7413640098012 0xe24178400d845a)))))))) (q (q (q (q (q (q (q (w 0x29c0b880c88067 0xabc25c40478146 0x272c3a88a8116e2 0x13638e86f10bca) (w 0x1b8c33a81f70be1 0x1b8c1cd8675178e 0xe84112823680a3 0x1ec23b405d86b6)) (q (w 0x8ac045407f82de 0x22045c07702de 0x8a45a340918a92 0x152c4ce409385ba) (w 0x5c00880aa8147 0x3e456940118036 0x1ecc4cc40178606 0x8ac08c86108037))) (q (q (w 0x2ff419240a58676 0xbf455840a981e2 0x201c1c880a08177 0x2861e383c10f52) (w 0x14ea05ec0750155 0x160400840cd8722 0x80c16d811e81ab 0x3c00a80aa81af)) (q (w 0x1524005400f8032 0x2b1456e889c8017 0x3c4d88171049e 0x66079824c802b) (w 0x33206cc7750015 0x112c30f40a18142 0x198c662824281c7 0x5ac59840f18cce)))) (q (q (q (w 0x1a9c2c240f385da 0x40423a83811862 0x22cc56289ab0dca 0xd5c512897f01ba) (w 0xe456481eb02de 0x45600787691486 0x1dec0df856d19aa 0x30ec11a81d48237)) (q (w 0x3354092cc371a3a 0x1da45218b651236 0x15b4007850111ee 0xf5c069411b8236) (w 0x30dc6b480d38022 0x154c07c80571a8a 0x402093c5010aba 0x4a61c7893304be))) (q (q (w 0x1f9208dc77b0235 0x183c4c0412b8206 0x331c529824f01d2 0x3354099c00f0a02) (w 0x23dc2b68a430297 0x57608d8a410aee 0xba20afc27704b1 0x40406f815f01ce)) (q (w 0x1b8c1c883cb0dea 0x9e406440df837e 0x34ac06f89ab1986 0x5745c2891b19aa) (w 0x15cc4f18a350ada 0x2904280857711ee 0xea44d5415d8236 0x34143078bd101ba))))) (q (q (q (q (w 0x294c00a824f1302 0x5340d78a430e0a 0x4aa00ac00f0a02 0x1022095c2ef0dee) (w 0x203c02c818d07a6 0x3b40df8ad9011e 0x23ec01a89af0c7a 0x2e0c3b780dd05c6)) (q (w 0x1bfc2808ac91a3a 0x5742b683910636 0x151c4ce40358aee 0xb8c06e81bf0202) (w 0x22b20afc31b1706 0x5b6552816b8536 0x1b8c1c8815f1591 0x57e0ae856d006a))) (q (q (w 0x24140768adb011d 0x5b428086ff11c2 0x2b2468e80270b32 0x1c741c88501080e) (w 0x57c01a8b85001e 0xd60ae856d0aee 0x28dc13f83010685 0x2d4c08f415f801e)) (q (w 0x11d423c86ad0fe2 0x341402c818d01f6 0x23e40768ac5011e 0x26b437282ef0252) (w 0x166406e8b73144e 0x2b2468e8d69004e 0xc6c37f8501080e 0x15b402cc00f037e)))) (q (q (q (w 0x46c0ae80350762 0x1c3413c83d8806b 0x290c51780211356 0x246c62e81331ae2) (w 0xe46958a25002a 0x1b8c1c888f719aa 0x31ec46c4015801e 0x365c4f9802183e6)) (q (w 0x27d44ff81990b8a 0x141c88b850a8e 0x151c486411b884a 0x343456480dd0236) (w 0x339208dc00f080e 0x17940f08051115a 0x27fc4f9871d0c4e 0x365c2a389c913ea))) (q (q (w 0x16642e485c70b82 0x141c884071a1a 0x15bc00a811b001e 0x15b401a85770ae6) (w 0x3b466180aa8237 0x2e141d488fb135e 0x37428086e30722 0x59c5d88ce4823f)) (q (w 0x2424489871d11b2 0x42094c91f122a 0x4a424a815d8b82 0x1094215876f023e) (w 0x2b2468e8d690b32 0x1428084071a1a 0x6fc08d800f0dfe 0x15dc2b9856f002a)))))) (q (q (q (q (q (w 0x15d200ac56d006a 0x11e46d6411b8b8e 0x3744d580fb05de 0x2b241ab8d71144a) (w 0x1da45218cd50072 0x290401a856d0b32 0x47e51788f7002a 0x28bc08f8cdd19a9)) (q (w 0x1794212842e823f 0x3744d585130c4e 0xe45648357144a 0x15b447b811f19aa) (w 0x545208501006a 0x2b241828d70823f 0x4a60a7850119aa 0x144c0bfc4250041))) (q (q (w 0x28bc66a8039144a 0x47c1c780e50252 0x47e01a856d0a02 0x1400a877b1461) (w 0x3745644129823e 0x29cc07941858ada 0x236408c818d10c2 0x109404789ad04a6)) (q (w 0x34744bf81a70b32 0x1bfc28084071a1a 0x2dcc3bd800f0dca 0x5408f81850ada) (w 0xec2079c129006a 0x47c3bd8a270072 0x49a079c0f3002a 0x142808ac91a3a)))) (q (q (q (w 0x157402b41278dfe 0x2b2468e80390aa6 0x140938a270a02 0x15b409341858dfe) (w 0x3434072817e824f 0x61409388f911ce 0x5401a80f30ada 0x244200ac129023e)) (q (w 0xe4450883770236 0xd63c385990dc6 0xd43c3876f1439 0x843c38a12806b) (w 0x2b2421280dd006a 0xe4400284071a1a 0x1c740b64035801e 0x1e1c1718a1d1342))) (q (q (w 0x101c5c1876f0b32 0x3c18d83910a02 0x15b43bd8353006a 0x2bac2014035802a) (w 0x35a421580d281e7 0x157407c80571a8a 0x34345648d1d0aa6 0x34e37f80050a02)) (q (w 0x1ca08fc3d101e5 0xf4414480f3093a 0x278c51a891b03a2 0x34fa039c71d0722) (w 0x11ea093c015006a 0x13944c0801b0d8e 0x1cc2db84bb09e2 0x4c0a786030de2))))) (q (q (q (q (w 0x49c52080151432 0x31545ae401b806a 0x74403983d10d76 0xe442b687211236) (w 0xd450c85010dc6 0x34744054129802a 0x26ac37a80730b6e 0x15b400d8a2f0252)) (q (w 0x5450c8501029e 0x3c01a81271482 0xd400a8a190d06 0x290437181e48037) (w 0xddc3588af080e7 0x16dc521891b07a2 0x2e41c785990b6a 0x26aa093c8f701ca))) (q (q (w 0x28643fb81298e42 0xd400d88f7002a 0x204407d87fc82db 0x246c38685610a66) (w 0xe3c3fb816d1356 0x286409380e50172 0x6c47b8501002a 0x1c4c23e4127806a)) (q (w 0x1cc1e885ab16ba 0x5b403580651236 0x1dd44fd8a43024e 0x1b8c2b885790026) (w 0x278c51a87811482 0x23dc07280b9071e 0xd400a8a190036 0x6e1828514802b)))) (q (q (q (w 0x330c01acb0d1371 0x34c4bf808f0f12 0x196280856d1a3a 0xcb44838adb1619) (w 0x14044dc89c5132e 0x23c03287890dfe 0x140468e80d312fe 0x1963bd80150ada)) (q (w 0x1ae5778a730099 0x1714008842b1619 0x271c2038d0d0b7e 0x543c4800f0ada) (w 0xfe00a803f00ca 0x492032c01518e9 0x290a069c00f0a02 0xf9c0ca41258ed2))) (q (q (w 0x714087813b1726 0x2b14298410f801e 0x43e0078d2b021e 0x30ec56e88b31641) (w 0x34ac0b78c5d021e 0x4ee0e28354824f 0x10ac6a281411301 0xdcc5e8808f01d2)) (q (w 0xcb44d5870d1986 0x335469581271236 0x23dc00a89c30ada 0x286452085010aee) (w 0x5fe3848a6c82db 0x26aa0a0c1411139 0x28bc21580c706e6 0x31740878d711876))))))) (q (q (q (q (q (q (w 0x43e00a89c30ada 0x23c074842b0281 0x330c1b98bd10a6a 0x246c19689ab0e1a) (w 0xe46958a25021e 0x1b8c2b6816d19aa 0x2904280857711ee 0x3c01f8a1900ca)) (q (w 0x15dc0a588f6811f 0x15b450c80651482 0xfe01f808f1486 0x1962d785b304c5) (w 0x270a047c5ab0f91 0xfc00a810f8f1a 0x260200ac03f0f0e 0xfe6a285330ace))) (q (q (w 0x45c15b82cd02bd 0x4ee191870d0276 0x506618887b03a9 0x34c61d8581046a) (w 0x1020a5c00f186e 0x2b643df87cf0262 0xf6c3ff88051aba 0x3940da818b0b42)) (q (w 0x49408186e505de 0x278c51a814b1236 0x10601c8a2502de 0x104520866519ad) (w 0xbbc37b8cd50a8e 0xfec63a404191ee 0x2b14215807e8263 0x341418189811862)))) (q (q (q (w 0x45c3bc84951aee 0x3c28083230e1a 0x125c0d0883880ff 0x5640ad848f026a) (w 0x21fc3e58a7307ba 0x1684453889b013a 0xe742ea871d0de2 0x151c03f891b19ae)) (q (w 0x26ac3c18a4119aa 0x28d400a8a2f0082 0x39450c81b513c6 0x335450c404191ee) (w 0xc54176852a80ff 0x3413381ed0062 0x29fc4d58323045a 0xe742ea88a70f52))) (q (q (w 0x290c3c18a410dc6 0x394020877705ba 0x361728a1911ee 0xc63718b0714fd) (w 0x1062c885830021 0x16442c1889d0281 0x276007816f024e 0x49e1c4839b0fc5)) (q (w 0x3450c809d19a9 0x93c2c88010813b 0x4ce00781331362 0x246c1968a4319aa) (w 0x29040068a19013a 0x5c4660409d8262 0x4c6280847f16aa 0x10cc24484451475))))) (q (q (q (q (w 0x36a0a0c17100f6 0x2f44064803f01da 0x22c28081310282 0x1c3409d877719aa) (w 0x2864006809d1356 0xe443718b14801b 0x246c0a5878e8117 0x33540b78a4316ca)) (q (w 0x27600689c31432 0x4b408280fd07bd 0x1fac16980b10106 0xdb414287e30f2a) (w 0x2ebc0ac815b0552 0x229440787bb0f4e 0x1da452081b9053a 0xe3c072809d0e9a))) (q (q (w 0x6fc4f18a35002a 0x20e50c800d1386 0xd7204ec5930229 0x246c3868cc304f2) (w 0xe4458a8b351356 0x4cc521809d1482 0x5404188f70282 0x140400689c3037e)) (q (w 0x335401c8a250dca 0x30f44d5400d9432 0xe3c5b281011236 0x6d43b48a4318ea) (w 0x289437280e51432 0x20e47b807f0072 0x4e204ec7771385 0x2240008069010a)))) (q (q (q (w 0x2ebc4e987b10f8a 0x1c7c04e81b90836 0x56c1c5834b0e7a 0x1ea43d388a702b2) (w 0x229440787bb1486 0xe7414e859b030e 0x1b940f980831482 0x39403f8039144a)) (q (w 0x28d400a88f7036a 0x2aa000c00d1432 0x9e4661849502e2 0x3172041c5010e1a) (w 0x1c246b8849502e2 0x20c4d580c7145e 0xe451286e50a02 0x351400f8bd0810b))) (q (q (w 0x207446c89810852 0x1f24093848b0a9e 0x19cc1ee84d716e2 0x1ce459885d70d76) (w 0x296c539885f16b6 0x1ee43e08ad910c6 0x14044f18a350f76 0x2c2c1cd83890b42)) (q (w 0x5437281f30e3a 0x36c064401f8e1a 0xfc5b6817101d2 0x4c43868b9f1a8a) (w 0x4b201fc5011986 0x251c02f88d1003e 0x10cc22284e108de 0xfc07d8bd102e2)))))) (q (q (q (q (q (w 0x290419689ab0262 0x21448d81ab18ea 0xe40998a251486 0x3450c807f08be) (w 0x164c069401f8002 0x20c4d5808b1482 0x4844d54089802a 0x29041b283571662)) (q (w 0x246c5c283d10b42 0x4cc5128a430112 0x7c0df8cd50072 0x7e000800d1432) (w 0x22b412581e30431 0x5f204ec6f10fae 0x26c2ab87d50f9a 0xa44ef882f0496))) (q (q (w 0x236418586730432 0x218c46a81430322 0x1794028809d15b2 0x17c51788d10de2) (w 0x28ec07189470c42 0x12cc22284e108da 0x2f440b884330912 0xcb44d5803f01f6)) (q (w 0x1c7448d81ab0b42 0x290437281f3010a 0x4cc63a8a251486 0x5466a845f0072) (w 0x39c50c89e3146a 0x2e1448d402981c2 0x2b445218a410112 0xa40df8cd50266)))) (q (q (q (w 0x1404000801f01ba 0x9fa000c00d1432 0x3c243400d801e 0xa6007889c803f) (w 0x31e201fc00f0481 0x3c4054085801e 0x26e00782928113 0x2b1204ec00f0505)) (q (w 0x3c02e40b1801e 0x1760878000801f 0x246a063c7810001 0x1fdc59a89ab0e42) (w 0xe3c05c8001002a 0x1a0c371805d11ee 0x3260638a410002 0x290c4d5871d0061))) (q (q (w 0x14543ba8cc101ba 0x14042c5801900ca 0x1741c88001002a 0x32400087811482) (w 0xafc091808a8033 0x246c39089ab0c7a 0x205c40387a90ac2 0x1dd45218c01114e)) (q (w 0x1741c88001002a 0x289437280c71482 0x2b540ea40018032 0x136415940198162) (w 0xe1423c85d7101a 0x1762d083cb035e 0xfa200fc17b003d 0x2e6a063cd0d0b22))))) (q (q (q (q (w 0xf2c018829b0246 0xbbc38e86f50116 0x1c8448940318722 0x34e2c380108193) (w 0x300206dc5b300ca 0x1bd41c880cd114e 0xf0c01440cd8796 0xcb448340e38606)) (q (w 0x26e207ec2f7138e 0x1e2400041058f0e 0x4540828b0d022b 0xc451841058002) (w 0x267208aca33134a 0x4864ff89fd0062 0x28741a980311341 0xb8c09085470247))) (q (q (w 0x1e1c2808b830ef6 0x177400841278c96 0x35dc6a2811b00b6 0xefc6ba8d0500ae) (w 0xe4448684af022e 0x27fc4fe8b850dc6 0x1bfc00281bf0a8e 0x2e0c11e877b0a02)) (q (w 0x15e1fd81270c96 0x34140c1811b018d 0x158448881171aea 0xe4439e88a7102e) (w 0x28741a9871d0dc6 0x2e0c3bd823d00ae 0xfec37f80050a02 0x15e093864b0f0e)))) (q (q (q (w 0x1dec17185470241 0x31e18d85011706 0x1dec3c382e30245 0x46e18d85011706) (w 0x1dec00040c7818e 0x1f5c10f879a8243 0x12a407380e104ba 0xe4438e8b0b095e)) (q (w 0x7cc372862714fa 0x27dc4fa89f313fa 0x1409085471392 0x5400080c700ae) (w 0x3860a48105037e 0x39e000877d0011 0x284c4d287211229 0x48e3c389a08243))) (q (q (w 0x862064c0c91421 0x64418984270b72 0x7cc2f28b9103e2 0x48431681230192) (w 0x1f743d488650ac2 0x229c4508243102e 0x1b8c1c88c01019a 0x147403880e706a6)) (q (w 0x3440008005002a 0x5400080c700ae 0x45d480e1020a 0x15e000876f01c2) (w 0x2ac6ba8add19dd 0x1254471817103b2 0xbbc07e866515b6 0x9c2808153132e))))))))) (q (q (q (q (q (q (q (q (w 0x1e244e381610dfe 0x2b7407140c78002 0x2dbc0558bcf12fe 0x7cc661859b11c6) (w 0x1c641eb89bb047a 0x1bfc00280390a02 0x31c0b087890cae 0x15c0008789138e)) (q (w 0x31c00989b8818f 0x31e00080570f12 0x23e447380e50201 0x1644d686e50082) (w 0x6fc3bd8a27148a 0x144a02cc039004e 0x13b413986af0d12 0xa4268868b0942))) (q (q (w 0x34146bb860d0eba 0x3ec02580491aea 0xbb403086d9025a 0x1ea407583110006) (w 0x229c2f281f903ee 0x321407889a31616 0xc4378871d1802 0x102415482c70292)) (q (w 0x1eec43688ad04b2 0x195c28e8275101e 0xe41eb80b7037e 0x14013877b022a) (w 0x125402c83910dc6 0x2aa001c6ff0a02 0x10cc02085971be2 0x3745d68ac9094e)))) (q (q (q (w 0x1bfc56d84950006 0xe28085d10ef6 0x1c8c03e805d11a5 0xe341c183bd08ea) (w 0x276c08184e1088a 0x24744d68059029a 0x1dec5228a3917a6 0xc01380b70cae)) (q (w 0x22c095891e8063 0x2e1448240498722 0xc0188049135e 0x140138501022a) (w 0xe08d81bf0ef6 0x1d7c3ae823b15e9 0xbc07c80171732 0x35dc0088ca71642))) (q (q (w 0x45c24a80831aea 0x1401c83d70ef6 0x195c38c823d1986 0xbe28087890dfe) (w 0x25fc18183c30b9d 0x31ac0558d751a8a 0x24745b288f916de 0x330c2e886ff148a)) (q (w 0xc4c6e240318a02 0x1f743d48b0b043e 0x229c0f9862704ba 0x244c484891502ce) (w 0x2e1438e84af1802 0x5241c886e3037e 0xca4121802f0062 0xe438c83d7047a))))) (q (q (q (q (w 0x1dec37f80050a3a 0x174400187890cae 0x24440c98b348063 0x1b8c009802f143a) (w 0xc43bd83530722 0x15c00a80c70006 0x6000876f0002 0xb02001cb61019d)) (q (w 0x40d840158002 0xbc3c68a18805f 0x9f46f340319386 0x168c2d38c010542) (w 0x1ee45398a5b0722 0x39401987bf102a 0x2b644a686bb0dc6 0x1e9c0ad40338f76))) (q (q (w 0x169c4188579114a 0x1cea024c3910b46 0x12e38e8c011842 0x1e5c23e80870091) (w 0x25c053869e8093 0x15e46881cb0006 0x12202cc22d0109 0x1262d385a30f3a)) (q (w 0x27946a38c131a01 0xe3c00a80c505e6 0x12202ec0e50062 0xcc6c3806100ce) (w 0x289402e805701ca 0x2f64218842b0866 0x16a448d86f30a3e 0x17c38e86e309ea)))) (q (q (q (w 0x1e0452080331b0e 0x28d400a859d1432 0x2e447b80e513c6 0x1260008a0b0062) (w 0x8458584990501 0x2894517806903e6 0x124326864102de 0x1b8c38e80331b0e)) (q (w 0x169c50c87811482 0x28d44f1859d0b46 0x5422f80011416 0x394018838f0172) (w 0x3674505402191ee 0x846d240338002 0x2612010c0011416 0x16a450c891b09ea))) (q (q (w 0x842cc8a0b0b3a 0x3682010c001002a 0x845218049805e 0x1f2422085268043) (w 0x34dc3398571020e 0x295440a86b504fa 0x1efc56c816304ea 0x3941c787bb0f72)) (q (w 0x272c3208a2e80af 0x15e42b886710d5e 0x7a45d5868b058e 0x229c5b88baf1802) (w 0x2b643d48a73101e 0x286427a89e30fe2 0x5401c8a25005e 0x1c740008a0b159e)))))) (q (q (q (q (q (w 0x1b8c5218cbf078a 0xe3c05c80331482 0x8447b80e50062 0x149c1998bae80bb) (w 0x4b4030804505a6 0x34dc3ca81070fd6 0x17435a859f0a8a 0x32fc1e783c500ae)) (q (w 0x28d44f18a43159e 0xc41c780b90042 0x290437188f701ca 0x282c01c8a250066) (w 0x28643ba80150002 0xcc5204045805e 0x5bc19e833e8067 0x2d8421580811766))) (q (q (w 0xd8c2078aed13ca 0x26ac1df899104f2 0x1b8c1fd8101197e 0x290c00a84f50722) (w 0xc40108073038e 0x286402280330e6a 0x3a45574057805e 0x23442c58003031e)) (q (w 0xc403980570376 0xcc39a80450042 0x540178a1909ea 0x860178a190eea) (w 0xce0e38b6106c5 0x246c3c082eb1481 0x286427a8aaf0066 0x45058a43005e)))) (q (q (q (w 0x37402280150062 0x2ed200ac0490042 0x1dc05540218a7a 0x415a402f80f6) (w 0x103c0084031802a 0x37c2b9808a8067 0x40104045837e 0x2734022899f004e)) (q (w 0xc400a810d140e 0x1e1c50040278002 0x400a8027008b 0x9e00a800106ea) (w 0x280c2a3803913dd 0x2f406040498002 0x13e402381c3188a 0x70420488c7058e))) (q (q (w 0x9e401081e1101e 0x7cc313859b11d6 0x2e144cf890f0092 0x9c0028a05040a) (w 0x5408681bf0722 0x541ba80310002 0x400a80450002 0x9e29e80088003)) (q (w 0x600080150f0e 0x5aa00ac03901a1 0xc669c83910e3a 0x11652280d91419) (w 0x11e50080d91439 0x436f86ef0141 0x15e2a580008093 0x352028c5e500a1))))) (q (q (q (q (w 0x4c506405d8b1e 0x154507406193fa 0x15243c0800880ab 0x243c0806080cf) (w 0x1a602b80010a92 0x304a039c5490001 0x264404680ab005e 0x42a1806880fb)) (q (w 0x20601c8a0280d3 0x13a041c0131399 0x171c0ae404f81b2 0x27bc06c89fe810b) (w 0x22e0908a04810f 0x29a401e857f0021 0x25e2c58aaf1a2e 0x4c050c78d1369))) (q (q (w 0x15c0048369017b 0x306000854300e6 0x19e2062c5430001 0x27c2063ca850ce6) (w 0x4c4cf40c98142 0x25e0e38096819b 0x374009890f0572 0x16942d5804a819f)) (q (w 0x203c33080f314b6 0x6a42b0828907a2 0x1ba407283910dbe 0x283a068c71d0002) (w 0x13e02780d58eea 0x33a041c0831391 0x15c062808301a2 0x33e03480730182)))) (q (q (q (w 0x33c4f78d5711d1 0x15c06280e501ba 0x1cc0008057009e 0x13e0398009018a) (w 0x16ac52d80830095 0xddc40786610b4a 0x436f85610512 0x2c8401940cf8722)) (q (w 0x345c017816f09ea 0x162c04b81c701da 0xce00988eb121e 0x267408084fb172d) (w 0x243447484bb0e42 0x1b7c067803313de 0xd1a06cc3910002 0x296c18680bf0bda))) (q (q (w 0x12742d28a7315b2 0x68c59a880d101e 0x158414483d106ee 0x437483910dbe) (w 0x145205fc1b30e3a 0x27206fcaaf007a 0xefc151409d8da2 0x6c02c809d0576)) (q (w 0x154c1168011007a 0x3641c881b3029e 0x1cc06080c5009e 0x6e000805700d2) (w 0x3d400b89b30545 0x2c8430b807b0d4a 0x37c16f801b1aca 0x1c2c0a784f51946))))))) (q (q (q (q (q (q (w 0x4c487808b045a 0x6cc08080cd017e 0x36404183910dbe 0x1a403980c1009e) (w 0x6e062800100ae 0x1ec07a80170691 0x3cc00883bf1642 0x437485990b62)) (q (w 0x6c2be80d2802f 0x8b43858ca3002e 0x53c38e808b05be 0x1b7c0d98101019a) (w 0x4c48783910002 0x20c03980d9017e 0x3040278057018a 0xf14035401780d2))) (q (q (w 0x1442b885791116 0x188c42c8711139e 0x437483910dbe 0x4c00b80810e3a) (w 0x6cc08082430106 0x1b7c02b807301b2 0x3041c8804f0002 0x267200bc0c500d2)) (q (w 0x5c4f7890d0e42 0x3640d98101017e 0x15c00086df0106 0x314027839100e6) (w 0x1cc00480690182 0x11c00980d4802f 0x15c04380730037 0x5e06280170002)))) (q (q (q (w 0x4374837b0101 0x1a400b83690026 0x35ac025403d8026 0x3044407892d097a) (w 0xa6c01888a7116a 0x1ba436f80490796 0xc61c8871d0002 0x243406880bf019d)) (q (w 0x1744018899d0e42 0x27bc28089f70106 0x1a400b803d0142 0x150c000809100ae) (w 0x1dd402a40178002 0x404880170002 0x2aa000c0010a86 0xa42e3817b05b2))) (q (q (w 0x145c2c0805d0866 0x2aa00bc5011592 0xbc5ec8c130866 0x3ec205402982de) (w 0x9ac56f826c805f 0x30dc00b4031867e 0x41d78d54802f 0x3400080ba807b)) (q (w 0x34a404983511b2e 0x438485e70c8e 0x152c030800a8093 0x19c09e404b941a) (w 0x10f436b8324809f 0x1460008359075e 0xf62c98a690079 0x15e0008023062d))))) (q (q (q (q (w 0x13c52083b106a5 0x1bfc02b40598072 0x17607b899280af 0x34fc027803919a5) (w 0x1643bd8059009e 0x41ac803c809f 0x41058b8c807b 0x5a4077831e80b3)) (q (w 0x419c830680c3 0xdf452b879280cf 0x15c42bc8605101a 0x273c6b580f30d1a) (w 0x305c0d9897d162a 0x1c741e589f511d2 0x21c4fb8049066e 0x2dc39a803913de))) (q (q (w 0x1bbc02786db0652 0xe405080010ba2 0x176000805c80d3 0x150c048854b00d1) (w 0x1a401c807e80d3 0x1ce3488ca080d7 0x17c03782e701ad 0xe466a405f8002)) (q (w 0x19c400e873e80df 0x40c5cf86c90bfa 0xca405b804f01f6 0xa3c015401d8ba2) (w 0x17c21280dd0516 0x343428a80430f3a 0x15e40ef82150446 0xc24195856d0ae2)))) (q (q (q (w 0x296c60f801d1456 0x203c4098a5714e6 0x3cc346868f101a 0x1c741e5897d0806) (w 0xe451a80b70bd6 0xb6c1b382210a02 0x270c1cb80b90406 0x23dc02783290f1a)) (q (w 0x28bc37b806b066e 0x40348a0b0092 0x302c034806b0d06 0x4030401d8072) (w 0x30bc03188e88057 0x21c4fa83370796 0x1524048823313ee 0x201c19480b70a96))) (q (q (w 0x1b6c5ee8711112a 0xd32021c0010dde 0x273c0328563082e 0xf2c60b80251556) (w 0xcdc2808d290e12 0x152c0488233010e 0x1bbc02786db0e6a 0x18dc2f380590072)) (q (w 0x13c01c80430002 0x8cc19b88e88087 0x126000854b0122 0x10c0d980598072) (w 0x27c419b89ee8087 0x7202fc00111d2 0x242021c5430086 0x152c01c89ef017a)))))) (q (q (q (q (q (w 0x2e7c22980da80c3 0x150c021806080cb 0x23dc19b807e8087 0x18600080430072) (w 0x15e42a8828716c5 0x332c58b86b7097a 0xf2c589823f032e 0xca405b83970366)) (q (w 0x28d4087871d043a 0x1a0c4fd862d00e2 0xe400e804f0bd6 0x282c0378a1900c2) (w 0xfc5e5401d8086 0x1a7c10685150f66 0x7451787091792 0x282c280806f1432))) (q (q (w 0xe460580010086 0x24406680a2803b 0x2fd201fc543003a 0xcec133826b0136) (w 0x2ac16d80010456 0xbec19d86070056 0xae0008203054a 0x2432021c14f00b1)) (q (w 0xec60b87210d26 0xe406489ef010e 0x402786db0e6a 0x2aa02cc5490122) (w 0x19402e81110232 0x152c02c40618e1a 0x10e2a1803f0086 0xac021803917b9)))) (q (q (q (w 0xae000803f02aa 0x1fa01fc5a1023d 0x26ac01c8a0b00c2 0xe4605801d0056) (w 0x114400f8040803b 0x7e00085010cbe 0x305c4748577032d 0x874671890d003e)) (q (w 0x151c0df899d13ea 0xe400287350012 0x13c00e805d00ae 0x72002c01d0f0e) (w 0xda002c0050c66 0x16002801d0072 0xe43c387890069 0x72002c005003a))) (q (q (w 0x1429e8541002a 0x16000801d027e 0x2aa00ac5770349 0xc7a00ec07500f2) (w 0x4190402b8002 0xde0008324806b 0xd6201cc001064d 0x407740438002)) (q (w 0x15e00080f6809f 0xbea02cc00102d1 0x417e405d8002 0x19600083ac80c3) (w 0xfda034c00107e9 0x417c406b8002 0x1c6000830e80df 0x12c203ac0010529))))) (q (q (q (q (w 0x426640798002 0x1fe000815080f7 0x1432040c00109d1 0x427740838002) (w 0x24e00083368117 0x176a04dc0010ac5 0x41f5409d8002 0x2f600080c28177)) (q (w 0x197a05fc0010771 0x412340c18002 0x8e00080228187 0x802062c0010671) (w 0x401d40c98002 0x336000833a8077 0x292067c00103f9 0x400740a58002))) (q (q (w 0x600080a8801f 0xeaa054c10b1831 0x86c49f8387072a 0x152c04340d1855a) (w 0x34e1a98a40810f 0x286206ac3d51415 0x1bc3434047808e 0x1bd44d54007800e)) (q (w 0x1524520406f8dd2 0x2bc2b78a8a81af 0x1fac3e182d3026e 0x31b40c0879504de) (w 0x201c3e88b41183e 0x11e445a8395101a 0xfc3428d1f0ca6 0x40c37085a114b2)))) (q (q (q (w 0x28d4512891b0796 0x1bc38e800b1356 0x30c201fc005037e 0x2c4459847501fe) (w 0x1be0b7807f0136 0x11d413080bf1165 0x1bc6c084e1088a 0xe0466a807f02de)) (q (w 0x168423c880d1ac2 0x2c4d5891b0206 0x3602057c03f01ae 0x1bc05888b31b5e) (w 0x27466a807f02de 0x20346b0838100df 0x168401f847901ae 0x2c4d5891b0206))) (q (q (w 0xfe0028071015e 0x30b401f85491415 0x2a8c055403f8012 0x1fc00f40af80fe) (w 0x13c04280ae803f 0x1a1200bc017186e 0x23dc520871d0dc2 0x14512801f002e)) (q (w 0x2c4d583cb19aa 0x2445054017807e 0x26da00bc017003f 0x2400b89c30016) (w 0x27403a80aa8017 0x13c02b80aa802f 0x15c064802a807f 0x2ac02780ba8057)))))))) (q (q (w 0x334052802b17a2 0x174386809100e2 0x2e00f80050016 0x2ac02781110175) (w 0x17406680a50056 0x2c004401f8e1a 0x1d6062836e8017 0x1d201cc0c90071)) (q (w 0x5a03ac077044e 0x17438680a5001e 0x514653400f818a 0x2ac02b8038802f) (w 0x33c03a800c8073 0x2ac021803500c2 0x30c04580670192 0xd818a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8117414167029421940869),(1,614086269680406192556596142200),(2,229),(3,982962779199595713907602702390),(4,1835104),(5,1117015865776136278),(6,110513871888424),(7,118210453495848),(8,14631420108),(9,15101255881),(10,38388006895676051696115741),(11,623989487394078746854015795347),(12,5030612050871021793143035121401976),(13,905292802454978646),(14,110510717673609),(15,118210386386984),(16,14362935393),(17,16711622696),(18,1013431426019295304),(19,1835095),(20,1040455222470787112),(21,101167016222760),(22,7674638256168252850309),(23,127008492937239),(24,574459795568374736432311369768),(25,8301940103976084291612),(26,103366442500244),(27,103366039732372),(28,846777894814400552),(29,12281454625),(30,16980476061),(31,1220742),(32,14832746653),(33,1286293),(34,1134976383652405334),(35,1117015861346697302),(36,13422764060),(37,138546787590230),(38,34897343597550057887119129673395410492580658888748),(39,1220755),(40,16979886237),(41,11602063193991935350354824634216382410221104119837),(42,139646433435734),(44,1466515),(45,9076694405056833142919),(46,1499315),(47,900772707804184604),(49,11602063207603230047492104238926142863872901759005),(50,16980123837),(52,101167016550548),(53,76169411045734638318485652),(55,626472621212165255695965102120),(56,125350835830825),(57,2398346975799004094493),(59,110510113611816),(60,14765711517),(61,10335994003),(62,1040455222470877224),(63,14430052485),(64,9372053976120137269396),(65,135802304004244),(67,109959619485782),(68,1040453574142976132),(70,15100780691),(71,21103644603739337658778825546034151455),(72,1835129),(73,15101255837),(74,108313439240333),(75,1013420427748548756),(76,8301940153461960220805),(77,1802387),(78,12617973907),(79,389300641935232441916208542080267184160785),(80,123708480487488),(81,109963377582134),(84,38388006850630159817818143),(85,9798992004),(91,1491011),(92,1116978477548445729),(94,16712007863),(96,14765670557),(98,12953526312),(99,7708197100479039342841568797958221),(101,547207885371119317704027594784),(102,12416639016),(104,21104030033899525819814915468903825454),(105,138546787582048),(106,117655798071382),(121,314473646569839811512922243104),(134,136903559970902),(135,136354542321728),(137,7646782895129943990399186967650326),(142,117659959279767),(146,139104864944248),(148,9150598488684267241526),(163,7896071240446439505981),(164,17046683745),(169,1121531560635858984),(178,9298154414233064145051),(179,37783433323410446352719904),(183,15638011944),(191,8523395679382683246727),(214,38388006850631808145678353),(232,1116979577060073505),(233,63473212974265539158703144723340951583),(243,1013430876330254481),(244,14020088513049668362285),(245,139101711081605),(263,1026915284114505769),(267,160950945486661509220533534742),(269,4686036011203080994878),(277,100616522227752),(278,127005875298344),(289,7181353014),(312,38387896246749454301323311),(331,139652339056761),(342,21104030033899525819814915468903825468),(350,2576168112700127722386565512773654),(352,16644751560),(397,16712015912),(474,140202765910112),(481,9076816019291618295955),(491,15436906723),(519,1013430326641557663),(525,11806479192864413949969),(574,15053020595190753755202),(599,314474553190408538990710325280),(809,37783285587324972227100694),(833,136354542370936),(847,1117016417478754424),(912,123709488029855),(952,8301967182756440096913),(978,1769972931565568044),(987,3481873),(990,3449113),(996,262470492037476332793191841836),(1000,3547423),(1008,14499618272979467206722),(1009,1783483730447679532),(1012,1842030525603495980),(1027,3547447),(1028,314473344264642967556124311583),(1035,3547457),(1045,8412697197792869286036),(1052,262470492148165809933201719312),(1068,4686036011203080978492),(1073,3416421),(1084,8560329696077853892743),(1113,74960817064825511073480744),(1150,7010591510957521100935),(1176,140202431144134),(1177,96718751479049958212427805),(1183,4686036011203483729982),(1189,4686035992508765798431),(1192,2576128491667288936085707345477676),(1214,38387896273750158593155101),(1240,140202162643145),(1255,299617157098853693286393544736),(1268,8412616117600708796470),(1276,1144051210120527998),(1324,14093884498192760234015),(1325,3416445),(1337,3383679),(1367,123708817088660),(1393,4686035992508765700127),(1398,9150409306713055330424),(1399,3383655),(1418,314474553190408538990576066592),(1424,127557107785864),(1427,138551887888505),(1457,309521886338974364513270726688),(1467,314474553190408538988696821789),(1473,136904768676024),(1492,139654687866976),(1495,1441220604597764125),(1508,1040455223410835663),(1528,172884213794315999365151217887529065201710),(1535,38387859407305049750503455),(1536,14020097521899197399100),(1541,16644636759),(1546,9298194926832661831741),(1547,9298059818841827450941),(1582,9150553421901131186296),(1583,14093884496544902029359),(1602,11806488233050628382752),(1606,11806479192865621934111),(1615,123709152665801),(1619,9298167939327006572692),(1629,128108607766600),(1632,74961592138865116760277112),(1635,9408956488510449180792),(1642,16644636769),(1650,63473212966837899587181743815665393708),(1678,14765670533),(1679,314474552489265612859512143894),(1688,1035953272043544681),(1692,14093884498192558989367),(1708,1108007568553951367),(1717,1441187619047702557),(1745,136347898544224),(1775,127008022913159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732746 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20e201cc09d0071 0x12dc33a8673013e 0x1f4452d81810e72 0x347c45a88ad026a) (w 0x40c1ed8a59002a 0x6d4370871d0b42 0x22cc00c40158aee 0x5c03d401980fe)) (q (w 0x246c62e8019009e 0x5bc00688f7002a 0x29045128a3513c6 0x335403f85010a8e) (w 0x1450c800f1356 0x1c40488a0b0016 0x3600280911432 0x286403280c500dd))) (q (q (w 0x2445058a1900e2 0x2e002800b001a 0x3618d80231705 0x54c010400f8016) (w 0x8c07983810106 0x1bc4086871d037e 0x5638783cb01aa 0x1c6458a83810105)) (q (w 0x8c02180150ba6 0x280c08686e1037e 0x56005831b000a 0x5400bc0bd133d) (w 0x2c18d800f136e 0xd14115803e802b 0x205c49980168033 0x1b842bb8c01114e)))) (q (q (q (w 0x43450188eb028e 0xc6c00a800f136e 0x2802007c0050016 0x1e24007800b001a) (w 0x14038400b8016 0x2e004800b001b 0x3e066822b11f9 0xf40288681041d)) (q (w 0x2a00ac00503d6 0xa6401b400b804e 0x30428d86d7012a 0x6404040178086) (w 0x15e45f8401980ba 0x152c00989f28043 0x14501800b000a 0xf43c38a24807b))) (q (q (w 0x25a01ec0050016 0x150c01e40518086 0x28943c3800a807b 0x31a01ec005007a) (w 0x1f2402bc6230dba 0x317c25e85a501a2 0xf44404893f0436 0x32144458a7310c6)) (q (w 0x296c0f48895102e 0x1ba436e8711111a 0x74a030c03d0e3a 0x44c197805705ea) (w 0x2254403806102f2 0x223452d81e910c6 0x29cc69c83cb0e3a 0xf436e87111116))))) (q (q (q (q (w 0x4c00540578dd2 0x2c3c0804a80cb 0x174403180488097 0x2dc49f866300ae) (w 0x2c00983cb0652 0x44c0178c148093 0x16640498049055a 0x1c4449f821b0cc6)) (q (w 0xf436e86e90016 0x1cd419480b70796 0x14546ac803e805f 0x2f2407980250b32) (w 0x34c460b81b30e12 0x1404009809300be 0x1cd438e802f0c5e 0x2c2e883cb0096))) (q (q (w 0x9600286e9007a 0x1940058781164d 0x317c00387e2805f 0x6a45ff8c8d00c2) (w 0x222c5398895102e 0x1c444468a5b03d2 0xf438e86e90dba 0x1c842a5890c800f)) (q (w 0x90c003800b0146 0xbe017802500ca 0x18c4032801f13d1 0xf41fd8025005e) (w 0x152c050401f800a 0x7e00f800b00ca 0x14447581471ad5 0x15c44a890f102e)))) (q (q (q (w 0x1b74374800b0e22 0xf2c50389cd007a 0x6cc58a4025936e 0x26c47581470ada) (w 0x18c45028029011a 0x1b7400580250c46 0x7c4db804b007a 0x1e3400f870f0582)) (q (w 0xcc00540258016 0x26c00780aa805f 0x216401583bf0ada 0x3340178397139e) (w 0xec02e86dd0dd2 0x2a007c90f133e 0x281c003890f00a2 0xbe00f80250096))) (q (q (w 0x281400e86411641 0x13404d840f0022 0x15e42b881cb03ce 0x106c42c88c70ada) (w 0x3c01788eb028e 0x2bbc5398c8503d2 0x222c487881714b6 0x1c440038895111a)) (q (w 0x273401e86dd0dd2 0x944cf803b140e 0x7c4db804b0e3a 0x1aa003c00b09ea) (w 0xd04014807d009e 0x2814066870b045a 0x2c00386230c62 0x944cf805d007a)))))) (q (q (q (q (q (w 0xb0400f804b0e6a 0x2c3c6801f0e1e 0x34742be882a800f 0x5fc0448bc9007e) (w 0x3e00285010b6e 0x2c2e8878101a5 0x2a00fc0070023 0xac404740258126)) (q (w 0x3cc2bc85710cea 0xbe5b1807312fa 0x9447b8397162a 0x246c0e881030ca6) (w 0x1bd401e86e10e3a 0x1c51a8329016e 0x14a019c3cb003e 0x25f40798a2f0af2))) (q (q (w 0x2e41cb800f162a 0xcc0bb802511ee 0x1b8438e800b0ba2 0x28d419480b70dea) (w 0x7c01e800700ca 0x1c005810f0796 0x28ba007c00b0f0e 0x33046ef859919ca)) (q (w 0x140428a8d1d007e 0x15c433a880d14e6 0x2d8c201856d0af2 0x1c741e8839716ee) (w 0x67c08789e30dc2 0x26ac48d802511ee 0x7c003803d0016 0x7e0058787001e)))) (q (q (q (w 0x7c3c381290015 0x3e003800b001e 0xe5c5bb8653005d 0x40c0cf86e10e3a) (w 0x1e1c505401f87b6 0x1e007800b000e 0x2b400b400f8a86 0x162c02182d302e6)) (q (w 0x23dc3d2812f0fda 0xaf41538381072a 0x252c00f80a90ca6 0x246c0e885a915c6) (w 0x28d4379803d0016 0xf2c003810913c6 0x8407940178e3a 0xe5c3298b1516c6))) (q (q (w 0x1c37988f70172 0x1c741e589e3146a 0x302a010c03d0dc2 0x9c4010802580a2) (w 0x1c7400381090016 0xe5c065402f807a 0xa447b80b90136 0x28bc0058c0b00a2)) (q (w 0xf4370802f0053 0x1c3c08a41002e 0x26ac06289c30016 0x25f2019c00f019a) (w 0x23dc01083970d1e 0x2c31289fb00a2 0x1c740038109007a 0xf437080290093))))) (q (q (q (q (w 0x1c3c08a41002e 0x26ac06289c30016 0xce019800f019a 0x5c0148049005d) (w 0x3c008803d0dc2 0x10c47b4017800e 0xa61c08397006a 0x1a428a816500f5)) (q (w 0xac01c803f0156 0x8ac03b8030805f 0x174605816f005e 0x246c57680190d96) (w 0x17401580291296 0x1cd43a680171356 0x3c019801107f6 0x1e340054011800e))) (q (q (w 0x4600780111386 0x401b8299041d 0x6002804302ea 0x1ec0558cbb10f1) (w 0x4bc04c84fb145e 0x234447b821d1816 0x2a415e8541058e 0x16a457181ad003e)) (q (w 0xf448d81d1023a 0x4244f18a350de6 0x1e04520871d0796 0x1c28e89ab0022) (w 0x85a00bc00f0016 0xf2c05c80210592 0x1e045208017004a 0x26ac08480110016)))) (q (q (q (w 0x3c0878007001e 0x73c00040178016 0x252c0d6838111a2 0x2c00a858b1482) (w 0xe5c4a540019816 0x447b87811482 0x1e344e1891b0016 0x2c00b801100ba)) (q (w 0x4b2000c00f000e 0x1b416880b502ae 0x72c41d88d109b6 0x17843f087bd0f6e) (w 0x19cc2b688111026 0x16642d385a30a46 0x3cc5b184af0806 0x28d4379800b0ba2))) (q (q (w 0x1c74003854113c6 0x561cb803d0dc2 0x1d3c25a84bf0165 0x15c42bc847d12a2) (w 0x29cc52d87b70e7a 0x106c406880f1026 0x1c74379806d05a2 0x16a00cc7e9072e)) (q (w 0x327c237803f0d96 0xc00e8aaf0856 0x2eba001c05d0136 0x2bb440b802d058e) (w 0x30040538771114e 0x72c001856d0d3e 0xf3c1e2801911a2 0xe5c0b38015077e))))))) (q (q (q (q (w 0x1e04520871d0dc2 0x302c27a805111ee 0x28d40088007007a 0x1e344e1803b13c6) (w 0x5c007800b0002 0x152000c00b0f0e 0x402280910ed6 0x49452040038a86)) (q (w 0x6a001c0030002 0x404380010a92 0x2e0208078800f 0x145465380590785) (w 0x2c663803f0156 0x4c03f85011362 0x290c50587050e6a 0xc30183d70002))) (q (q (w 0xe66a8005000e 0x290c0018775008d 0x150c001c001000e 0x9c0008682801f) (w 0x1a001c003001e 0x26c400540078a86 0x282c3ba804719aa 0x2e00080071486)) (q (w 0x331c498803f194d 0x140452187690896 0x11c0058cd50002 0x28bc5218a0b0eea) (w 0x14f40008003000e 0xe00080071b46 0xc011831b13f1 0xe001876f0002)))) (q (q (w 0x522003c0011751 0x4c14b400b8002 0x290a007c00113fe 0x2c50e800f000e) (w 0x3400140078002 0x1c04883b5004e 0x2c3ba80068017 0xc29e8070800f)) (q (w 0x290a001c009000a 0x1c000854b0f0e 0x187750006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h28 h44 h76 h106 h120 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z923,Z4124,Z923,Z923⟩,(R (R Z1628 u28 28) u64 64),(R Z2593 u122 122)⟩,⟨⟨(R Z191 u76 76),Z3830,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R u120 Z2794 120)⟩,⟨⟨(R u12 Z517 12),Z3963,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2093 106) 121),(R u121 Z3029 121)⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,Z1500,(R u106 Z2361 106),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z4142,Z954,Z954⟩,(R u101 (R u65 Z1703 65) 101),Z2647⟩,⟨⟨(R Z323 u5 5),Z3876,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R Z563 u76 76),Z3981,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1337 u122 122),(R u44 Z2175 44),(R u57 Z3112 57)⟩,⟨⟨Z779,Z4056,Z779,Z779⟩,Z1527,Z2392,Z3331⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z4165,Z995,Z995⟩,Z1783,(R u120 Z2679 120)⟩,⟨⟨Z404,Z3903,Z404,Z404⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨Z651,Z4000,Z651,Z651⟩,Z1389,(R u44 (R u12 Z2232 12) 44),Z3183⟩,⟨⟨Z797,Z4074,Z797,Z797⟩,Z1554,Z2421,Z3439⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3775,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1029,Z1822,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z462 12),Z3945,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1222,(R u120 Z2043 120),(R u57 Z2951 57)⟩,⟨⟨Z705,Z4019,Z705,Z705⟩,(R Z1443 u76 76),(R u101 Z2311 101),(R u128 Z3242 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4094,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1580,(R Z2483 u108 108),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z927,Z4128,Z927,Z927⟩,(R (R Z1632 u28 28) u64 64),Z2616⟩,⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1895 101),Z2804⟩,⟨⟨(R u12 Z522 12),Z3967,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1288,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨Z761,Z4042,Z761,Z761⟩,Z1507,(R u106 Z2367 106),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z4147,Z969,Z969⟩,(R Z1734 u42 42),Z2655⟩,⟨⟨(R Z347 u69 69),Z3880,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3985,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,Z1341,Z2213,(R u121 Z3132 121)⟩,⟨⟨(R u12 Z783 12),Z4060,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1537,Z2401,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1011 u28 28),Z1798,Z2683⟩,⟨⟨(R u1 Z411 1),Z3909,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1187,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨(R Z665 u69 69),Z4004,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1393,(R u44 (R u12 Z2242 12) 44),(R u128 Z3200 128)⟩,⟨⟨Z811,Z4079,Z811,Z811⟩,Z1559,Z2427,Z3456⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3783,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1038,Z1850,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z476,Z3949,Z476,Z476⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u57 Z3000 57)⟩,⟨⟨Z717,Z4024,Z717,Z717⟩,(R u21 Z1449 21),(R u101 Z2320 101),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1591,Z2537,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4133,Z933,Z933⟩,Z1653,Z2636⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨Z554,Z3972,Z554,Z554⟩,(R Z1311 u28 28),(R u106 Z2161 106),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z771,Z4047,Z771,Z771⟩,Z1513,(R u106 Z2373 106),Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,Z4152,Z979,Z979⟩,(R u106 Z1752 106),Z2662⟩,⟨⟨Z365,Z3884,Z365,Z365⟩,(R u21 Z1142 21),Z1957,(R u57 Z2914 57)⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,(R Z1365 u28 28),(R Z2218 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z788 12),Z4065,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1542,Z2412,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3752,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1017,Z1808,Z2687⟩,⟨⟨(R u65 Z440 65),Z3915,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z677,Z4011,Z677,Z677⟩,Z1425,(R u37 Z2278 37),(R Z3233 u64 64)⟩,⟨⟨Z823,Z4085,Z823,Z823⟩,Z1563,Z2435,Z3467⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3789,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1060 85),Z1867,Z2753⟩,⟨⟨Z502,Z3954,Z502,Z502⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u57 Z3010 57)⟩,⟨⟨Z721,Z4028,Z721,Z721⟩,(R u85 Z1481 85),Z2339,(R u128 Z3296 128)⟩,⟨⟨Z896,Z4105,Z896,Z896⟩,Z1597,Z2563,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z4138,Z943,Z943⟩,(R u37 (R u1 Z1677 1) 37),Z2643⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,(R u85 Z1108 85),(R u37 Z1910 37),Z2852⟩,⟨⟨Z558,Z3976,Z558,Z558⟩,Z1316,(R (R u106 Z2168 106) u122 122),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z775,Z4051,Z775,Z775⟩,Z1517,Z2382,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,Z4158,Z984,Z984⟩,(R u106 Z1756 106),Z2675⟩,⟨⟨Z400,Z3897,Z400,Z400⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨⟨(R Z644 u5 5),Z3994,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1375,Z2222,(R Z3179 u64 64)⟩,⟨⟨Z793,Z4070,Z793,Z793⟩,Z1549,Z2416,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,Z1813,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z450 65),Z3941,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z694,Z4015,Z694,Z694⟩,Z1433,Z2299,Z3237⟩,⟨⟨(R Z829 u76 76),Z4089,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1571,Z2463,Z3510⟩⟩,⟨⟨⟨Z180,Z3817,Z180,Z180⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R Z2777 u56 56)⟩,⟨⟨(R Z506 u76 76),Z3959,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1256,(R u120 Z2056 120),(R u57 Z3015 57)⟩,⟨⟨Z731,Z4033,Z731,Z731⟩,(R u85 Z1488 85),Z2349,(R u128 Z3300 128)⟩,⟨⟨Z903,Z4109,Z903,Z903⟩,Z1603,Z2583,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z4125,Z924,Z924⟩,(R (R Z1629 u28 28) u64 64),Z2594⟩,⟨⟨Z258,Z3833,Z258,Z258⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R u120 Z2795 120)⟩,⟨⟨(R u12 Z518 12),Z3964,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u121 Z1277 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z3036 121)⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1501,(R u106 Z2362 106),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z956,Z4143,Z956,Z956⟩,(R u101 (R u65 Z1704 65) 101),Z2649⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,Z1128,(R u101 Z1933 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u12 Z566 12),Z3982,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1338 u122 122),(R u44 Z2177 44),(R u57 Z3117 57)⟩,⟨⟨Z780,Z4057,Z780,Z780⟩,Z1529,Z2394,Z3333⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z996,Z4166,Z996,Z996⟩,Z1787,(R u120 Z2680 120)⟩,⟨⟨Z405,Z3905,Z405,Z405⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨Z656,Z4001,Z656,Z656⟩,Z1390,(R u44 (R u12 Z2233 12) 44),(R Z3184 u64 64)⟩,⟨⟨Z805,Z4076,Z805,Z805⟩,Z1556,Z2424,Z3446⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3776,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1032,Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z470 12),Z3946,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u120 Z1224 120),Z2044,(R u57 Z2953 57)⟩,⟨⟨Z706,Z4020,Z706,Z706⟩,(R Z1444 u76 76),(R u101 Z2313 101),(R u128 Z3245 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4097,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1584,Z2488,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,Z4130,Z929,Z929⟩,(R u128 Z1641 128),Z2618⟩,⟨⟨Z284,Z3858,Z284,Z284⟩,(R u21 Z1083 21),(R u101 Z1896 101),Z2806⟩,⟨⟨Z531,Z3968,Z531,Z531⟩,Z1294,(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z762,Z4043,Z762,Z762⟩,Z1510,(R u106 Z2368 106),(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z61,Z3651,Z61,Z61⟩,⟨Z970,Z4148,Z970,Z970⟩,(R u106 Z1749 106),Z2656⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1938 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3986,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1362 u28 28),Z2214,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z784 12),Z4062,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1538,Z2402,Z3341⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3730,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),Z1799,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z415 1),Z3910,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1188,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R Z666 u69 69),Z4006,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1421,(R u44 (R u12 Z2243 12) 44),(R Z3209 u122 122)⟩,⟨⟨Z812,Z4080,Z812,Z812⟩,Z1560,Z2428,Z3458⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3784,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1039,Z1851,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z491,Z3951,Z491,Z491⟩,Z1229,Z2048,(R u57 Z3001 57)⟩,⟨⟨Z718,Z4025,Z718,Z718⟩,(R u21 Z1452 21),Z2325,(R u128 Z3293 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4101,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1592,Z2541,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z4134,Z934,Z934⟩,Z1659,Z2639⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨Z555,Z3973,Z555,Z555⟩,(R Z1312 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u128 Z3083 128)⟩,⟨⟨Z772,Z4048,Z772,Z772⟩,Z1514,(R u106 Z2374 106),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z4153,Z980,Z980⟩,(R u106 Z1753 106),Z2663⟩,⟨⟨Z378,Z3885,Z378,Z378⟩,(R u21 Z1144 21),Z1958,(R u57 Z2915 57)⟩,⟨⟨Z621,Z3991,Z621,Z621⟩,(R Z1366 u28 28),(R Z2219 u108 108),Z3155⟩,⟨⟨(R u12 Z789 12),Z4066,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1543,Z2413,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3753,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1018,Z1809,Z2688⟩,⟨⟨(R u65 Z441 65),Z3916,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1205 u56 56),Z2009,(R u121 Z2942 121)⟩,⟨⟨Z681,Z4012,Z681,Z681⟩,Z1427,(R u37 Z2285 37),(R Z3234 u64 64)⟩,⟨⟨(R Z824 u76 76),Z4086,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1566,(R u44 Z2436 44),Z3488⟩⟩,⟨⟨⟨Z164,Z3792,Z164,Z164⟩,(R u85 Z1062 85),(R Z1868 u108 108),Z2770⟩,⟨⟨(R u106 Z503 106),Z3955,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1245 57),(R u120 Z2053 120),(R u57 Z3011 57)⟩,⟨⟨Z722,Z4029,Z722,Z722⟩,(R u85 Z1482 85),Z2343,(R u128 Z3297 128)⟩,⟨⟨Z898,Z4106,Z898,Z898⟩,Z1598,Z2565,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z944,Z4139,Z944,Z944⟩,(R u37 (R u1 Z1678 1) 37),Z2644⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2858⟩,⟨⟨(R Z559 u76 76),Z3978,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1317,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3105⟩,⟨⟨Z776,Z4052,Z776,Z776⟩,Z1518,Z2385,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z4159,Z985,Z985⟩,(R u106 Z1758 106),Z2676⟩,⟨⟨Z401,Z3898,Z401,Z401⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u57 Z2922 57)⟩,⟨⟨Z645,Z3997,Z645,Z645⟩,Z1377,(R u44 Z2229 44),(R Z3180 u64 64)⟩,⟨⟨(R u12 Z794 12),Z4071,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1550,Z2417,Z3433⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z1814,(R u120 Z2692 120)⟩,⟨⟨Z455,Z3942,Z455,Z455⟩,(R u120 Z1218 120),(R Z2032 u56 56),(R u57 Z2947 57)⟩,⟨⟨Z697,Z4016,Z697,Z697⟩,Z1435,(R u101 Z2304 101),(R u128 Z3239 128)⟩,⟨⟨Z830,Z4090,Z830,Z830⟩,Z1572,(R u128 Z2464 128),Z3512⟩⟩,⟨⟨⟨Z183,Z3820,Z183,Z183⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u120 Z2790 120)⟩,⟨⟨Z512,Z3960,Z512,Z512⟩,(R u121 Z1265 121),(R u120 Z2057 120),(R u121 Z3026 121)⟩,⟨⟨Z736,Z4034,Z736,Z736⟩,(R u85 Z1490 85),(R Z2351 u42 42),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z908,Z4111,Z908,Z908⟩,Z1606,(R Z2588 u122 122),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z4126,Z925,Z925⟩,(R Z1630 u64 64),Z2601⟩,⟨⟨Z261,Z3835,Z261,Z261⟩,(R u21 Z1079 21),(R u101 Z1892 101),Z2796⟩,⟨⟨(R u12 Z520 12),Z3965,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u121 Z1280 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z3037 121)⟩,⟨⟨Z757,Z4040,Z757,Z757⟩,Z1503,Z2365,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z4145,Z967,Z967⟩,Z1712,Z2650⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,Z1129,(R u101 Z1934 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3983,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1339 u122 122),Z2188,(R u57 Z3118 57)⟩,⟨⟨Z781,Z4058,Z781,Z781⟩,Z1532,Z2398,Z3334⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,Z4167,Z1002,Z1002⟩,Z1796,Z2681⟩,⟨⟨Z406,Z3906,Z406,Z406⟩,Z1180,(R u101 Z1987 101),(R u57 Z2929 57)⟩,⟨⟨Z657,Z4002,Z657,Z657⟩,Z1391,(R u44 Z2240 44),(R u128 Z3187 128)⟩,⟨⟨Z806,Z4077,Z806,Z806⟩,Z1557,Z2425,Z3447⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3778,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1036,Z1847,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u12 Z471 12),Z3947,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u120 Z1226 120),(R u120 Z2045 120),(R u57 Z2955 57)⟩,⟨⟨Z707,Z4021,Z707,Z707⟩,(R Z1445 u76 76),(R u101 Z2316 101),Z3263⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4098,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1585,(R u57 Z2490 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z4131,Z930,Z930⟩,(R u128 Z1647 128),Z2620⟩,⟨⟨Z286,Z3859,Z286,Z286⟩,(R u21 Z1085 21),(R u101 Z1898 101),Z2823⟩,⟨⟨Z550,Z3969,Z550,Z550⟩,(R Z1309 u28 28),(R u106 Z2148 106),(R u121 Z3041 121)⟩,⟨⟨Z763,Z4044,Z763,Z763⟩,Z1511,Z2370,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,Z4149,Z971,Z971⟩,Z1750,Z2657⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,(R u21 Z1133 21),(R u101 Z1939 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3987,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1363 u28 28),Z2215,(R u121 Z3143 121)⟩,⟨⟨Z785,Z4063,Z785,Z785⟩,Z1539,Z2404,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1014 u28 28),Z1800,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z434 65),Z3912,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨(R Z670 u69 69),Z4007,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1422,(R u44 (R Z2244 u42 42) 44),Z3211⟩,⟨⟨Z813,Z4083,Z813,Z813⟩,Z1561,Z2429,Z3460⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3786,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1040,(R Z1865 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z492 106),Z3952,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1235,(R u120 Z2049 120),(R u57 Z3002 57)⟩,⟨⟨Z719,Z4026,Z719,Z719⟩,(R u21 Z1461 21),Z2329,(R u128 Z3294 128)⟩,⟨⟨Z883,Z4102,Z883,Z883⟩,Z1595,Z2554,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4135,Z936,Z936⟩,(R u37 (R u1 Z1666 1) 37),Z2641⟩,⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1908 37),(R u120 Z2838 120)⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,Z1313,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u128 Z3085 128)⟩,⟨⟨Z773,Z4049,Z773,Z773⟩,Z1515,Z2375,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z4156,Z982,Z982⟩,Z1754,Z2667⟩,⟨⟨Z379,Z3886,Z379,Z379⟩,(R u21 Z1145 21),(R u37 Z1961 37),(R u57 Z2917 57)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,Z1367,(R Z2220 u108 108),Z3158⟩,⟨⟨(R u12 Z790 12),Z4067,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1545,Z2414,Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1019,Z1810,Z2689⟩,⟨⟨(R u65 Z443 65),Z3917,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1206 u56 56),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z687,Z4013,Z687,Z687⟩,Z1429,(R u37 Z2287 37),(R Z3235 u64 64)⟩,⟨⟨(R Z826 u76 76),Z4087,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1569,(R u44 Z2448 44),Z3508⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,(R u85 Z1064 85),(R Z1869 u108 108),Z2771⟩,⟨⟨(R u106 Z504 106),Z3956,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1248 57),(R u120 Z2054 120),(R u57 Z3012 57)⟩,⟨⟨Z723,Z4031,Z723,Z723⟩,(R u85 Z1484 85),Z2344,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z899,Z4107,Z899,Z899⟩,Z1599,Z2566,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4140,Z945,Z945⟩,(R u101 (R u65 Z1692 65) 101),Z2645⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R Z561 u76 76),Z3979,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1328,Z2170,(R u57 Z3106 57)⟩,⟨⟨Z777,Z4053,Z777,Z777⟩,Z1519,Z2388,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z4160,Z989,Z989⟩,Z1761,Z2677⟩,⟨⟨Z402,Z3899,Z402,Z402⟩,(R u85 Z1168 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨Z647,Z3998,Z647,Z647⟩,Z1384,(R u44 (R u12 Z2230 12) 44),(R Z3181 u64 64)⟩,⟨⟨(R u12 Z795 12),Z4072,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1552,Z2418,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1026,Z1817,Z2693⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,Z1219,(R Z2034 u56 56),(R u57 Z2948 57)⟩,⟨⟨Z698,Z4017,Z698,Z698⟩,Z1438,(R u101 Z2307 101),(R u128 Z3240 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4092,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1573,(R u128 Z2469 128),Z3515⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨⟨(R u12 Z513 12),Z3961,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u121 Z1268 121),(R u57 Z2083 57),(R u121 Z3027 121)⟩,⟨⟨Z746,Z4035,Z746,Z746⟩,(R u85 Z1493 85),(R u106 Z2356 106),(R u128 Z3302 128)⟩,⟨⟨Z920,Z4112,Z920,Z920⟩,Z1609,(R Z2589 u122 122),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z4127,Z926,Z926⟩,(R (R Z1631 u28 28) u64 64),Z2615⟩,⟨⟨Z262,Z3841,Z262,Z262⟩,(R u21 Z1080 21),(R u101 Z1894 101),Z2798⟩,⟨⟨(R u12 Z521 12),Z3966,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1282,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨Z759,Z4041,Z759,Z759⟩,Z1504,(R u106 Z2366 106),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z968,Z4146,Z968,Z968⟩,Z1728,Z2651⟩,⟨⟨Z335,Z3879,Z335,Z335⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3984,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1340 u122 122),Z2196,(R u57 Z3124 57)⟩,⟨⟨(R u12 Z782 12),Z4059,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1536,Z2399,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1010 u28 28),Z1797,Z2682⟩,⟨⟨(R u1 Z408 1),Z3908,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨Z660,Z4003,Z660,Z660⟩,Z1392,(R u44 (R u12 Z2241 12) 44),(R u128 Z3198 128)⟩,⟨⟨Z807,Z4078,Z807,Z807⟩,Z1558,Z2426,Z3454⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3780,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1037,Z1848,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u12 Z473 12),Z3948,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u120 Z1227 120),Z2046,Z2999⟩,⟨⟨Z713,Z4022,Z713,Z713⟩,(R Z1446 u76 76),(R u101 Z2317 101),(R u128 Z3291 128)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1587,(R u121 Z2516 121),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z4132,Z932,Z932⟩,(R u128 Z1650 128),Z2630⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,(R u21 Z1086 21),(R u101 Z1901 101),Z2824⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,(R Z1310 u28 28),(R u106 Z2150 106),Z3052⟩,⟨⟨Z764,Z4045,Z764,Z764⟩,Z1512,(R u106 Z2372 106),(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z4151,Z972,Z972⟩,Z1751,Z2661⟩,⟨⟨Z363,Z3883,Z363,Z363⟩,(R u21 Z1140 21),(R u101 Z1940 101),(R u120 Z2908 120)⟩,⟨⟨Z618,Z3988,Z618,Z618⟩,(R Z1364 u28 28),(R Z2217 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z787,Z4064,Z787,Z787⟩,Z1540,Z2409,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1015 u28 28),Z1801,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z437 65),Z3913,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1193,(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z671,Z4008,Z671,Z671⟩,Z1424,Z2276,(R Z3232 u64 64)⟩,⟨⟨Z818,Z4084,Z818,Z818⟩,Z1562,Z2432,Z3465⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3787,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1866 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z495 106),Z3953,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u57 Z1239 57),Z2050,(R u57 Z3003 57)⟩,⟨⟨Z720,Z4027,Z720,Z720⟩,(R u85 Z1475 85),Z2332,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z894,Z4104,Z894,Z894⟩,Z1596,Z2562,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z4136,Z941,Z941⟩,(R u37 (R u1 Z1672 1) 37),Z2642⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1909 37),(R u120 Z2839 120)⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,(R Z1314 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 Z3096 128)⟩,⟨⟨Z774,Z4050,Z774,Z774⟩,Z1516,Z2379,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,Z4157,Z983,Z983⟩,(R u106 Z1755 106),(R u120 Z2674 120)⟩,⟨⟨Z396,Z3896,Z396,Z396⟩,(R u85 Z1156 85),(R u37 Z1962 37),(R u57 Z2918 57)⟩,⟨⟨(R Z643 u5 5),Z3993,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1369,(R Z2221 u108 108),Z3178⟩,⟨⟨Z791,Z4069,Z791,Z791⟩,Z1546,Z2415,Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,Z1811,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z446 65),Z3940,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,Z2020,(R u121 Z2944 121)⟩,⟨⟨Z689,Z4014,Z689,Z689⟩,Z1431,(R u37 Z2294 37),(R Z3236 u64 64)⟩,⟨⟨(R Z828 u76 76),Z4088,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1570,(R Z2459 u64 64),Z3509⟩⟩,⟨⟨⟨Z177,Z3816,Z177,Z177⟩,(R u85 Z1066 85),(R Z1870 u108 108),(R Z2776 u56 56)⟩,⟨⟨(R u106 Z505 106),Z3958,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1251 57),Z2055,(R u57 Z3014 57)⟩,⟨⟨Z724,Z4032,Z724,Z724⟩,(R u85 Z1487 85),Z2345,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z901,Z4108,Z901,Z901⟩,Z1601,Z2567,Z3568⟩⟩⟩,⟨⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z946,Z4141,Z946,Z946⟩,(R u101 (R u65 Z1698 65) 101),Z2646⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,(R u85 Z1111 85),(R u37 Z1915 37),(R u120 Z2888 120)⟩,⟨⟨(R Z562 u76 76),Z3980,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1336 u122 122),(R u44 Z2171 44),(R u57 Z3111 57)⟩,⟨⟨(R u12 Z778 12),Z4055,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1520,Z2390,Z3328⟩⟩,⟨⟨⟨Z88,Z3701,Z88,Z88⟩,⟨Z990,Z4161,Z990,Z990⟩,Z1765,(R u120 Z2678 120)⟩,⟨⟨Z403,Z3902,Z403,Z403⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨⟨Z648,Z3999,Z648,Z648⟩,Z1388,(R u44 Z2231 44),(R Z3182 u64 64)⟩,⟨⟨(R u12 Z796 12),Z4073,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1553,Z2420,Z3437⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,Z1027,Z1818,Z2700⟩,⟨⟨(R u12 Z460 12),Z3944,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u120 Z1221 120),Z2042,(R u57 Z2950 57)⟩,⟨⟨Z700,Z4018,Z700,Z700⟩,(R Z1441 u76 76),(R u101 Z2310 101),(R u128 Z3241 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4093,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1579,(R u128 Z2477 128),Z3517⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3825,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨⟨(R u12 Z515 12),Z3962,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u121 Z1271 121),(R Z2086 u42 42),(R u121 Z3028 121)⟩,⟨⟨Z747,Z4036,Z747,Z747⟩,Z1496,Z2359,(R u128 Z3303 128)⟩,⟨⟨Z922,Z4113,Z922,Z922⟩,Z1614,(R Z2591 u122 122),Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
