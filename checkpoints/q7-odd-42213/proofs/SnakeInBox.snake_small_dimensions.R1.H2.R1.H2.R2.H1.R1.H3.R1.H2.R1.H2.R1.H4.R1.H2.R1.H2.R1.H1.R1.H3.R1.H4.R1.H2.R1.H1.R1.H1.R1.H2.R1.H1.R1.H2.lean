import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2687977 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15771861020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 6241787981) (lf 1080995317913796814)) (node (node (lf 112710479093893) (lf 15771959336) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605713) (lf 8855446076609906966672) (lf 141304224686273)) (node (node (lf 14429905043) (lf 14362935368) (lf 14429905043) (lf 14429905043)) (lf 35738221912093) (lf 139103322218653) (lf 3440961)) (node (lf 35736342732825) (lf 1630403) (lf 62129454227529) (lf 3375485))) (node (node (node (lf 13221568645) (lf 15436333086) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 6376005711) (lf 141303419347153)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 120960574963860) (lf 3293443)) (node (node (lf 87971199090824) (lf 16644735060) (lf 87971199090824) (lf 87971199090824)) (lf 139101174472877) (lf 123710025195735) (lf 3195211)) (node (lf 88521223381137) (lf 125908377182341) (lf 136905372803301) (lf 98965710602256))) (node (node (node (lf 1368199) (lf 13423108168) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 1712209) (lf 2097401)) (node (node (lf 46732801187861) (lf 16912924796) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 14967087323) (lf 3522841)) (node (node (lf 85837127663781805736280076) (lf 138553498501216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115691405495) (lf 123710025212065) (lf 3342685)) (node (lf 1368227) (lf 1646665) (lf 1925347) (lf 92369177608216))) (node (node (node (lf 110511187370119) (lf 2031651) (lf 110511187370119) (lf 110511187370119)) (lf 12819243183) (lf 114912858284177) (lf 141304224768189)) (node (node (lf 117110136348821) (lf 1753155) (lf 117110136348821) (lf 117110136348821)) (lf 4228341787) (lf 68725987057693) (lf 3195179)) (node (node (lf 12819112095) (lf 16912449643) (lf 12819112095) (lf 12819112095)) (lf 106115691421873) (lf 1603338648727093284) (lf 3178861)) (node (lf 125906229436549) (lf 1044949476249731208) (lf 139104127590573) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 10603487262) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 7315628109) (lf 62129856946257)) (node (node (lf 87420906365063) (lf 12215287860) (lf 87420906365063) (lf 87420906365063)) (lf 62125695639569) (lf 14698602707) (lf 141303956119745)) (node (node (lf 14429905031) (lf 13422649416) (lf 14429905031) (lf 14429905031)) (lf 68723570810909) (lf 139103053652125) (lf 3547567)) (node (lf 53330676293661) (lf 55531042054213) (lf 1621357445551784008) (lf 3473789))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 1491011) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 14967038163) (lf 3449251)) (node (node (lf 10404369013426366930962) (lf 1884374) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905971869) (lf 122609976598687) (lf 3342667)) (node (lf 123705863938193) (lf 1630279) (lf 136904835899561) (lf 116557896908816))) (node (node (node (lf 40133852209159) (lf 1753251) (lf 40133852209159) (lf 40133852209159)) (lf 12684992677) (lf 53331750412305) (lf 16980598971)) (node (node (lf 117108257235091) (lf 14362869824) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136010772) (lf 16846119067) (lf 3359007)) (node (node (lf 121506840682637) (lf 131956697071716) (lf 121506840682637) (lf 121506840682637)) (lf 106115691307167) (lf 1153045214564942032) (lf 3440993)) (node (lf 29140078370853) (lf 99135754527527676485877768) (lf 62129722662989) (lf 10201096216))) (node (node (node (lf 110510650499205) (lf 98967321215016) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 123709085556937) (lf 139104127525053)) (node (node (lf 7822230218758660702340) (lf 15301640259) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819325083) (lf 105181121517887267174711324) (lf 3178801)) (node (node (lf 14966841503) (lf 16913465468) (lf 14966841503) (lf 14966841503)) (lf 106115557105825) (lf 1062977070778040484) (lf 3309935)) (node (lf 8412526040113556504708) (lf 1695949) (lf 8855504637150434525356) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 12215107614) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 14027432077) (lf 62129722499121)) (node (node (lf 927828394321764486) (lf 109963242962996) (lf 927828394321764486) (lf 927828394321764486)) (lf 91882494649641645491191824) (lf 51132995510293) (lf 1157563659344150720)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 9298167940976408625308) (lf 3293511)) (node (lf 53330676293649) (lf 125907840344261) (lf 128108608659657) (lf 3383707))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 16040730831) (lf 2056403)) (node (node (lf 29139004465171) (lf 1753270) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320616) (lf 53332287332425) (lf 3244303)) (node (node (lf 102814874558611) (lf 2031830) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 53332690051105) (lf 3424597)) (node (lf 123708011454609) (lf 127008023060679) (lf 132506789159081) (lf 15436218384))) (node (node (node (lf 22541666230281) (lf 15302156388) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 62128917192777) (lf 68726792364093)) (node (node (lf 86321931657349) (lf 12885778496) (lf 86321931657349) (lf 86321931657349)) (lf 103366241173652) (lf 68725987057755) (lf 3227943)) (node (node (lf 8117414157133615939732) (lf 1925350) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 1153045214564843680) (lf 3539297)) (node (lf 88255274378863047984037892) (lf 114912455614601) (lf 110016824881924623630434348) (lf 14362542104))) (node (node (node (lf 92919001391241) (lf 13087604776) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 123709085556881) (lf 1139548160517701820)) (node (node (lf 10671562887) (lf 1597547) (lf 10671562887) (lf 10671562887)) (lf 1548349) (lf 139103053766869) (lf 3424565)) (node (lf 53328528793629) (lf 1153027620231151792) (lf 128108608643271) (lf 3457393)) (node (lf 96218610196615) (lf 1695939) (lf 7584211023) (lf 13087506460)))) (node (node (node (node (lf 4630683653) (lf 116558836432926) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850316) (lf 125356405981236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 1531272257522401300) (lf 3187075)) (node (node (lf 1261056275853246472) (lf 15436775508) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 106115557138605) (lf 6510338127) (lf 3457353)) (node (lf 106113677910169) (lf 125907571875973) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 16040845519) (lf 1728691)) (node (node (lf 29138736029701) (lf 1491051) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 1794139) (lf 3408153)) (node (node (lf 981886983952621714) (lf 15033262176) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592303) (lf 12986944728738600452128) (lf 3359067)) (node (lf 1335331) (lf 127008023044231) (lf 893035) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 1335403) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (node (lf 117108257235077) (lf 138551351017536) (lf 117108257235077) (lf 117108257235077)) (lf 12819292339) (lf 68725987057749) (lf 3457321)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 1441187619047702560) (lf 1876069) (lf 3506533)) (node (lf 125906229469349) (lf 936859236700815496) (lf 139104396091597) (lf 10201423896))) (node (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (lf 35737416622097) (lf 132505178546321) (lf 141304224751857)) (node (node (lf 14429659271) (lf 2031683) (lf 14429659271) (lf 14429659271)) (lf 68723570860085) (lf 139103322218709) (lf 3178813)) (node (lf 35736342749201) (lf 1153027620096835744) (lf 1044962122311188646) (lf 3252619)) (node (lf 127005875298439) (lf 1925339) (lf 132507192058063) (lf 123155772080156))))) (node (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (lf 57727112224777) (lf 7315529805) (lf 1080995317913600174)) (node (node (lf 112711552835717) (lf 131952670539816) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446957) (lf 14430150867) (lf 141304224555201)) (node (node (lf 12282224775) (lf 123158724870216) (lf 12282224775) (lf 12282224775)) (lf 68723839311917) (lf 139103053717709) (lf 3473729)) (node (lf 53328528777241) (lf 1728707) (lf 62129454227497) (lf 3391869))) (node (node (node (lf 10000375941) (lf 10604077086) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 7449747535) (lf 141303419347121)) (node (node (lf 1269907) (lf 16644472884) (lf 1269907) (lf 1269907)) (lf 132504104607917) (lf 117112082825364) (lf 3326211)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 139101174472861) (lf 123710025162959) (lf 3244363)) (node (lf 106113677893785) (lf 7822338331541218279556) (lf 132506789388489) (lf 12214992912))) (node (node (node (lf 1630343) (lf 14227767331) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 53331750412361) (lf 2040040)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 169328817643556) (lf 16846135515) (lf 3326235)) (node (node (lf 85837127663781805736230924) (lf 15436906596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405471) (lf 141302345490593) (lf 3318163)) (node (lf 1466531) (lf 57729796874249) (lf 2056427) (lf 98966247473176))) (node (node (node (lf 110512261111943) (lf 2031779) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 132506252353743) (lf 139105067180253)) (node (node (lf 117110136283269) (lf 1753283) (lf 117110136283269) (lf 117110136283269)) (lf 12819341499) (lf 68725718556749) (lf 3244331)) (node (node (lf 10671579279) (lf 16913358972) (lf 10671579279) (lf 10671579279)) (lf 106115691421857) (lf 13134568226422339960868) (lf 3309933)) (node (lf 6641602578041397330052) (lf 647245) (lf 130307497500845) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 14027432133) (lf 62129856946225)) (node (node (lf 96216999387271) (lf 105565196386356) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446929) (lf 14430134419) (lf 141303419248833)) (node (node (lf 819742003801768070) (lf 15772221512) (lf 819742003801768070) (lf 819742003801768070)) (lf 95509714816837451367415836) (lf 9298167940976811344076) (lf 3227973)) (node (lf 35736342700049) (lf 97926090784102505085681668) (lf 1621357445551554600) (lf 3506557))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 7449731087) (lf 9445818464106941382832)) (node (node (lf 15944596496403) (lf 1597622) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 14430134471) (lf 3482023)) (node (node (lf 87421711769747) (lf 1753195) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 1008928926708908190) (lf 3178833)) (node (lf 123708011454621) (lf 1468216364241534982) (lf 128108474212521) (lf 14362476560))) (node (node (node (lf 40134925950983) (lf 15033172003) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 53331750395977) (lf 16846119099)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3522847)) (node (node (lf 103914386137229) (lf 16644866148) (lf 103914386137229) (lf 103914386137229)) (lf 105015911309471) (lf 1013431976714698912) (lf 3473761)) (node (lf 55528357437477) (lf 99135754527527676485861384) (lf 68727060930605) (lf 13087473688))) (node (node (node (lf 92919001325701) (lf 12215189544) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 132505178579145) (lf 1153060609606910172)) (node (node (lf 10671562899) (lf 15302418532) (lf 10671562899) (lf 10671562899)) (lf 16845889723) (lf 123709890978005) (lf 3211569)) (node (lf 8191210140627843104910) (lf 141300197728433) (lf 1044961022799544484) (lf 3342703)) (node (lf 1368103) (lf 1679555) (lf 9298240007368015970476) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 6493974569610265067656) (lf 116560312827956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783081) (lf 1531274456747122756) (lf 1157563658807279808)) (node (node (lf 1261025489527668744) (lf 14363033684) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399665309) (lf 1826911) (lf 3342663)) (node (lf 88521357631633) (lf 112713432342661) (lf 128108608659625) (lf 3408255))) (node (node (node (lf 4764803079) (lf 1490979) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 14966972615) (lf 2056371)) (node (node (lf 46732801122323) (lf 15033876576) (lf 46732801122323) (lf 46732801122323)) (lf 8855234388183685070992) (lf 53332287332377) (lf 3293455)) (node (node (lf 102815008776339) (lf 16913186940) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244511) (lf 53332689952801) (lf 3473749)) (node (lf 7084274890716363292816) (lf 118210990497927) (lf 136904835670185) (lf 15771762704))) (node (node (node (lf 40133852274697) (lf 1884195) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 53331750363153) (lf 208915598770268)) (node (node (lf 99516339658901) (lf 15772155968) (lf 99516339658901) (lf 99516339658901)) (lf 99517749035156) (lf 53332555816989) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 16108011632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356260913) (lf 1153045214430625952) (lf 3391845)) (node (lf 99517413531813) (lf 128106595147913) (lf 110016824868412175078228012) (lf 123155503644696))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 132505178579089) (lf 1153060608667254972)) (node (node (lf 12282224793) (lf 1925315) (lf 12282224793) (lf 12282224793)) (lf 35738222026805) (lf 121510733455517) (lf 3473717)) (node (lf 18144022437905) (lf 1153027620231151776) (lf 128108608413863) (lf 3482023)) (node (lf 127005338443943) (lf 1794255) (lf 7584210991) (lf 109961632350236)))) (node (node (node (node (lf 9463472261) (lf 14362591262) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 15906480269) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850312) (lf 15436513332) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 1531274456545656852) (lf 3195139)) (node (node (lf 1261056276323049480) (lf 14227955796) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 106115557138589) (lf 53332689936415) (lf 3490121)) (node (lf 106113677910161) (lf 125908377247941) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 1597475) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 14966972559) (lf 137454121795762)) (node (node (lf 46730922074117) (lf 1925302) (lf 46730922074117) (lf 46730922074117)) (lf 12550856883) (lf 6376104027) (lf 3424537)) (node (node (lf 1286173) (lf 15772418144) (lf 1286173) (lf 1286173)) (lf 4362592287) (lf 12986944728738332016672) (lf 3178845)) (node (lf 303139) (lf 7896134315035445444742) (lf 909419) (lf 86871619387416))) (node (node (node (lf 92918464454791) (lf 1925283) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 101553901350691461298487312) (lf 1711436585126035516)) (node (node (lf 117110136316053) (lf 13422362691) (lf 117110136316053) (lf 117110136316053)) (lf 12819292327) (lf 53332555767837) (lf 3506473)) (node (node (lf 10551960982613844549658) (lf 16108052592) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 11806208975238779502624) (lf 59930162274341) (lf 3539301)) (node (lf 125905424130181) (lf 8560226109437932765320) (lf 139104396091565) (lf 15771828248))) (node (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446959) (lf 132506252353681) (lf 141304224751841)) (node (node (lf 14429905049) (lf 2031811) (lf 14429905049) (lf 14429905049)) (lf 35738221977645) (lf 123709890928797) (lf 3350935)) (node (lf 53328528793617) (lf 565315) (lf 1071984270166769830) (lf 3449251)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 132507192058031) (lf 125354795368476))))) (node (node (node (node (node (lf 1204357) (lf 16644276252) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 918828891648401540) (lf 16644374568) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 14698586323) (lf 141303956250849)) (node (node (lf 14429708423) (lf 125357748158536) (lf 14429708423) (lf 14429708423)) (lf 68723839311901) (lf 121510330736797) (lf 3506497)) (node (lf 35736342732817) (lf 1859779) (lf 57731139051561) (lf 3416479))) (node (node (node (lf 11074117765) (lf 131951999451166) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 5436465167) (lf 9445818464107210014928)) (node (node (lf 1466515) (lf 138550545711156) (lf 1466515) (lf 1466515)) (lf 132503030833297) (lf 990909030104334484) (lf 3350935)) (node (node (lf 32437673631771) (lf 15034138720) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 123710025162911) (lf 3260747)) (node (lf 123705863938201) (lf 8412634141899923931268) (lf 132506789388457) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 62127843434569) (lf 17181909224)) (node (node (lf 83418980732527781374738436) (lf 109964048269376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328817643540) (lf 14832853147) (lf 3490077)) (node (node (lf 103914654638235) (lf 15301697636) (lf 103914654638235) (lf 103914654638235)) (lf 106115691372719) (lf 141302345474257) (lf 3375457)) (node (lf 1859747) (lf 99135754527527676485877828) (lf 1941613) (lf 12215058456))) (node (node (node (lf 84122371432581) (lf 16912449571) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 123709085573265) (lf 139105067180221)) (node (node (lf 6641530511650192507012) (lf 15033172035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685107355) (lf 68725718556701) (lf 3309867)) (node (node (lf 105014032031887) (lf 16644964464) (lf 105014032031887) (lf 105014032031887)) (lf 141300197744829) (lf 128108474179749) (lf 3211631)) (node (lf 8412490009117514285188) (lf 745551) (lf 139104127393965) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 92369580261406) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 14832771277) (lf 62129856913489)) (node (node (lf 96217938927759) (lf 12080144436) (lf 96217938927759) (lf 96217938927759)) (lf 91880723694654925561987088) (lf 1744981) (lf 1157563659344281824)) (node (node (lf 963857191877623942) (lf 131954818023496) (lf 963857191877623942) (lf 963857191877623942)) (lf 106115557187765) (lf 9298167940976811344028) (lf 3211591)) (node (lf 53328528744465) (lf 97926681115943859833552900) (lf 132506789404901) (lf 3539325))) (node (node (node (lf 13221798021) (lf 11275624488) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 29138736029715) (lf 13423263816) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607889) (lf 14967038151) (lf 3514795)) (node (node (lf 102815008792731) (lf 1925334) (lf 102815008792731) (lf 102815008792731)) (lf 7084401006900703232156) (lf 1843297) (lf 3293521)) (node (lf 106113677861009) (lf 118211393167559) (lf 136905372803273) (lf 123154966773776))) (node (node (node (lf 22541666164741) (lf 15033720928) (lf 22541666164741) (lf 22541666164741)) (lf 15906218149) (lf 62127843418185) (lf 1135045110511911098)) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 1810525) (lf 3227941)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015642808479) (lf 1153045214564941984) (lf 3490145)) (node (lf 55528894308389) (lf 128106595147973) (lf 68726792429613) (lf 109961363914776))) (node (node (node (lf 110511187370117) (lf 105564391079976) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 114912724066449) (lf 1153060609606910140)) (node (node (lf 12282175635) (lf 1884227) (lf 12282175635) (lf 12282175635)) (lf 16845856923) (lf 139103322218715) (lf 3244337)) (node (lf 1318945) (lf 141300197728417) (lf 1062975421309026468) (lf 3408241)) (node (lf 1324083581831888902) (lf 1794253) (lf 9298226494919463764140) (lf 12215091228)))) (node (node (node (node (lf 873787397950718084) (lf 13087522846) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 7674566190327676371080) (lf 14362771508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 12544200349672429617172) (lf 1157561459784024256)) (node (node (lf 10330573015638421438472) (lf 123159530176596) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139100906021045) (lf 6510338139) (lf 3408201)) (node (lf 106113677910173) (lf 125908377215173) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 4765048839) (lf 1491107) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 16040714439) (lf 1859795)) (node (node (lf 29139004497941) (lf 15302312036) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 48933972287513) (lf 3178773)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362592315) (lf 12986944728738600517712) (lf 3490133)) (node (lf 8264866511433774596240) (lf 127007083520135) (lf 8855486620552901755048) (lf 131951059927056))) (node (node (node (lf 40134926016521) (lf 1884323) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 62127843385361) (lf 208915598770236)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 68725718605909) (lf 3408169)) (node (node (lf 8117414155484147122316) (lf 2031846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11806208975238779502624) (lf 15504023779) (lf 3424613)) (node (lf 95119098552453) (lf 128106595131529) (lf 139104396091621) (lf 125354526933016))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 132506252353737) (lf 7449862207)) (node (node (lf 14429708441) (lf 16107044931) (lf 14429708441) (lf 14429708441)) (lf 35738222026781) (lf 139103053766813) (lf 3506485)) (node (lf 35736342749209) (lf 9445602264933595480224) (lf 1071984270166999238) (lf 3506545)) (node (lf 127005875314855) (lf 1925327) (lf 7449731119) (lf 116558702215196)))) (node (node (node (node (lf 10000343173) (lf 123155906297886) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 141303419363565)) (node (node (lf 7674638256168252833928) (lf 12080472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 12544200349672429617172) (lf 3227907)) (node (node (lf 10330573015638421438472) (lf 15772319828) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139101174472885) (lf 6510338079) (lf 3539273)) (node (lf 123705863954577) (lf 117111747289221) (lf 136904835915945) (lf 86871082516496))) (node (node (node (lf 1171591) (lf 1597603) (lf 1171591) (lf 1171591)) (lf 4094042157) (lf 16040714383) (lf 17181909224)) (node (node (lf 46732801155093) (lf 16107618416) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 6241869851) (lf 3473689)) (node (node (lf 51129237069845) (lf 131956428636256) (lf 51129237069845) (lf 51129237069845)) (lf 4228341791) (lf 12986944727638820388896) (lf 3277149)) (node (lf 319523) (lf 8486430125394151096454) (lf 1941739) (lf 10200834072))) (node (node (node (lf 110510650499207) (lf 16107044899) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (lf 104465887019174) (lf 68725987057741) (lf 3522857)) (node (node (lf 86441664369572614550798350) (lf 2031723) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1441187619047604256) (lf 1603340847951945796) (lf 3228009)) (node (lf 99517413499013) (lf 1044945627757707400) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 15436415016) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 8855446076609906966728) (lf 141304224751809)) (node (node (lf 12282224787) (lf 16913031292) (lf 12282224787) (lf 12282224787)) (lf 35738221977629) (lf 139103322218701) (lf 3375425)) (node (lf 53330676293663) (lf 581699) (lf 1071983720075411622) (lf 3187075)) (node (lf 8486285992611741450374) (lf 1679437) (lf 132507191861423) (lf 15436316700))))) (node (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 7315497029) (lf 1974385)) (node (node (lf 9961593105863934074886) (lf 138549740404776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446953) (lf 14295916691) (lf 141303956250817)) (node (node (lf 14429905055) (lf 15436677192) (lf 14429905055) (lf 14429905055)) (lf 68723570810925) (lf 139103053717661) (lf 3522881)) (node (lf 53328528777233) (lf 1613893) (lf 62129453998121) (lf 3441021))) (node (node (node (lf 13221601413) (lf 16644292638) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 1728659) (lf 12886392896) (lf 1728659) (lf 1728659)) (lf 106114751733905) (lf 120960574849172) (lf 3416479)) (node (node (lf 50029859676187) (lf 15302574180) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971885) (lf 122610245099679) (lf 3293515)) (node (lf 106113677893777) (lf 8412670172895966150788) (lf 136904835899593) (lf 109960827043856))) (node (node (node (lf 22541666164743) (lf 1753123) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 62128917192783) (lf 16980599003)) (node (node (lf 99516071190675) (lf 116561118134336) (lf 99516071190675) (lf 99516071190675)) (lf 169328347742228) (lf 16846151899) (lf 3522845)) (node (node (lf 103914654638229) (lf 15772450916) (lf 103914654638229) (lf 103914654638229)) (lf 106115691372703) (lf 141302345474209) (lf 3408225)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 92918464454789) (lf 16912769148) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 132505178595473) (lf 141304224522429)) (node (node (lf 7822122132367603810436) (lf 15033983072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16845873339) (lf 105181121531399715726917660) (lf 3326251)) (node (node (lf 12819095695) (lf 138554572243056) (lf 12819095695) (lf 12819095695)) (lf 106115691323553) (lf 1062977070778040516) (lf 3285391)) (node (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 98966650126366) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 15906513101) (lf 62129856716849)) (node (node (lf 113810124972175) (lf 13087703092) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 48933972254741) (lf 1157563659344281792)) (node (node (lf 963870386419810438) (lf 16644636744) (lf 963870386419810438) (lf 963870386419810438)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3227975)) (node (lf 53330676293657) (lf 117111747322053) (lf 136904835916005) (lf 3359103))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 14966989007) (lf 2056419)) (node (node (lf 46730922074131) (lf 14228570196) (lf 46730922074131) (lf 46730922074131)) (lf 7084346957107568115856) (lf 122060220809414) (lf 3547567)) (node (node (lf 120407194837147) (lf 16107880560) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 53332690051153) (lf 3391829)) (node (lf 123705863905425) (lf 113812943986823) (lf 136905372803241) (lf 125353990062096))) (node (node (node (lf 40133852209157) (lf 15301640227) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 62128917192781) (lf 2072701)) (node (node (lf 117110136283283) (lf 15436611648) (lf 117110136283283) (lf 117110136283283)) (lf 103366241173668) (lf 53332555817045) (lf 3211559)) (node (node (lf 8117288054694580748428) (lf 1884267) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 864796144299262110) (lf 9445746397716005126304) (lf 3514795)) (node (lf 55528088969221) (lf 128107132035271) (lf 110016382146554406048989228) (lf 116558433779736))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 132506252353741) (lf 1153060609606779068)) (node (node (lf 14429659283) (lf 1884355) (lf 14429659283) (lf 14429659283)) (lf 9224227824150620029082) (lf 123709890977949) (lf 3391797)) (node (lf 18144022470681) (lf 869299194305052832) (lf 1062977070777794724) (lf 3441009)) (node (lf 100617059377319) (lf 1925325) (lf 1957999) (lf 105563585773596)))) (node (node (node (node (lf 2483134469) (lf 109961766567966) (lf 2483134469) (lf 2483134469)) (lf 1044931881915957412) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 1531274456747122708) (lf 3162371)) (node (node (lf 1261056276323049492) (lf 125358553464916) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 139100906021021) (lf 53332690034719) (lf 3424585)) (node (lf 123705863954589) (lf 117111478853765) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 1122439) (lf 12885426211) (lf 1122439) (lf 1122439)) (lf 1532067) (lf 13893165199) (lf 1859763)) (node (node (lf 46731190542357) (lf 1884342) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 53332287234073) (lf 3375385)) (node (node (lf 981871590655615122) (lf 15436873824) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356146207) (lf 12986944728738600517664) (lf 3539285)) (node (lf 8265006124671624773784) (lf 127008023109831) (lf 9150666052578913616040) (lf 16644177936))) (node (node (node (lf 40134926082057) (lf 1925155) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 62128917192721) (lf 208915598639164)) (node (node (lf 99516071190661) (lf 16644571200) (lf 99516071190661) (lf 99516071190661)) (lf 103366241058964) (lf 53332555767885) (lf 3424553)) (node (node (lf 8117414157133615890572) (lf 16913318012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1441187619047702576) (lf 8634112179769926238370) (lf 3457381)) (node (lf 99517145063557) (lf 1044949476249747652) (lf 132507057823949) (lf 15436283928))) (node (node (node (lf 7379454317793297612932) (lf 14362673192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62125695688745) (lf 123709085524113) (lf 210014103650366)) (node (node (lf 12282175623) (lf 16107724912) (lf 12282175623) (lf 12282175623)) (lf 68723839311931) (lf 123709890928845) (lf 3522869)) (node (lf 53328528793625) (lf 1153027620231053472) (lf 1071984270166999206) (lf 3539313)) (node (lf 127005875364007) (lf 1794243) (lf 13503521126143666798638) (lf 14362574876)))) (node (node (node (node (lf 11074084997) (lf 125354929586206) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 5436465223) (lf 132507057856721)) (node (node (lf 1220755) (lf 15772057652) (lf 1220755) (lf 1220755)) (lf 132503030833321) (lf 120960574963908) (lf 3252619)) (node (node (lf 10805780629) (lf 131955623329876) (lf 10805780629) (lf 10805780629)) (lf 106115557073053) (lf 6375989279) (lf 3162443)) (node (lf 123708011454623) (lf 125907840311429) (lf 128108608430249) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 13422362659) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 8781650092566125265038) (lf 17181909224)) (node (node (lf 29139004465157) (lf 2031798) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 1558297154291458074) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 16644833376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228243487) (lf 141302345490653) (lf 3293533)) (node (lf 1351843) (lf 8486466157489704943750) (lf 1958123) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 132505178595529) (lf 141304224768237)) (node (node (lf 117108525670533) (lf 14228676692) (lf 117108525670533) (lf 117108525670533)) (lf 4094124059) (lf 53332555702301) (lf 3162411)) (node (node (lf 10805829787) (lf 2031851) (lf 10805829787) (lf 10805829787)) (lf 1441187618913386528) (lf 1603340847951945764) (lf 3342697)) (node (lf 125906229502117) (lf 1044949476249747592) (lf 139104127590605) (lf 16644243480))) (node (node (node (lf 112710479126669) (lf 11275165736) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 8855378520966094717072) (lf 141304224686305)) (node (node (lf 14429708435) (lf 116561655005256) (lf 14429708435) (lf 14429708435)) (lf 68723839311925) (lf 123709890863261) (lf 3408193)) (node (lf 18143888220177) (lf 1614019) (lf 1908841) (lf 3219847)) (node (lf 1384489) (lf 5436448837) (lf 131407143362735) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ae35d877b0e91 0x3740ee832505ad 0x3740eb82d692db 0x1aa43c3865292df) (w 0x16042b189718eaa 0x1d4a4b9c5c70712 0x2f416247538f0a 0x25de18d82d092eb)) (q (w 0x1d1c4bcc7850f05 0x14dc4bec65312f7 0x26063c8878e92ff 0x3ae07580f10029) (w 0x3c60c080b70225 0x260e07183970945 0xb124c2c9790ed9 0x175444c4987816a))) (q (q (w 0x232a4c4c8a1114a 0x23624c5c67d0cf6 0x262e4c589410d12 0x26361a183490471) (w 0x1d124c7c7850dfd 0x264629d878f0f22 0x1cba4c9c77b0de1 0x265e3a389958f0a)) (q (w 0x15e24ccc1f50af1 0x1d3c3a6499b8762 0x267e29d8705133b 0x263c377435b86b6) (w 0x268e3bd87309343 0x1cd435686f5058d 0x1a9c3a3853c934b 0xe3c24f49a78e5e)))) (q (q (q (w 0x26ae3c886fc9353 0x8e24d6c5ad0c89 0xa7411c49af83a6 0x26ce1c784a69363) (w 0x22ba4dac41b0ce1 0x190a4dbc88901b6 0x175433949b98b66 0x1b1635686c49377)) (q (w 0xf9c37287430e4d 0xae416849bd8452 0x524e0c0cf137f 0x1a9437349c38766) (w 0x1cbc24c46e78452 0x120c25049c58d4e 0x2726194866e938f 0x12824e5c6490471))) (q (q (w 0xad416849cd8a0e 0x1ab4382835c939f 0xf7a356c53b0e9a 0x8e23a6c3dd0816) (w 0x1e1437749d18486 0x218c47d801493a7 0x27562ec867291f7 0x1d3c37a49d78a12)) (q (w 0x12624edc73513b3 0xca416849a5934a 0x26ac3c749dd856a 0x26ae4d0835e8f1f) (w 0x1cd224ec9a70939 0xe044e147358e9e 0x277e154821e9387 0x19ca4f0c5430cdd))))) (q (q (q (q (w 0x191c26549e38b8a 0x279e27e854893cb 0x18aa372c6e50451 0x34c09049e98d16) (w 0x205400a49eb8346 0x3e407788159016 0x3ac40d49ed81ea 0x3ae4f6884911c6)) (q (w 0x27b62d882a90439 0x27be0d1832306f1 0xb144c9c9930f0d 0xc244f9c65713e3) (w 0x27de05a84e113eb 0x195a4fcc77b0f0d 0xb2a4fdc2cb1326 0x26ae0e682871356))) (q (q (w 0x195a4fec5730c85 0x14144d949ff89c2 0x5b402281209367 0x280e0c385389403) (w 0x186a502c5830abd 0x131c3264a078eda 0x224a11ac2350466 0x22ba504c8910962)) (q (w 0x1f3a505c8ad0962 0xb0a506c7cd0962 0x1bc63c386a90de2 0x171c48f4a0f8cae) (w 0x136446389170d0e 0xb0a508c6570caa 0x1d542af4a13839a 0x160c32987870d52)))) (q (q (q (w 0x263c3c14a158b8e 0x1c0250bc359131f 0x15aa50cc6d70ef6 0x192c31d4a1b872a) (w 0xc242708a0e8c97 0xac04f8014941f 0x120c261849f0942 0x287e0be87ba943b)) (q (w 0x28860be833b06b9 0x1d24511c77b0e2d 0x289e29d83c9144b 0x1a72514c0550f31) (w 0x43718a2b8ef2 0x15ac12685ea945b 0xc9c11c4a2f8ace 0x1b5e3bd86d69463))) (q (q (w 0xc545184a338ede 0x1c8a51ac2d11463 0x28ae1f380011456 0x195a51bc97d0a69) (w 0x195a3c1c6a70f06 0x28ee29e8a3992f6 0xb4a4d7c9af05a5 0x265c2494a3d856a)) (q (w 0x4bc27a84ca947f 0xc5c19582389483 0x1a8e35286a28657 0x1a96353872f0925) (w 0x26fa521c2bb0c75 0x73410349bf8196 0x2772523c583148b 0x191c31d4a4981ba)))))) (q (q (q (q (q (w 0x29364bd853c9497 0x1e1c35487310925 0x7342c285608d53 0x1aa61c486a88e63) (w 0x2312527c34106e5 0x22f2528c8cd0712 0x195a529c8b50b8e 0x26841ac4a17942e)) (q (w 0x14f252bc2c514ab 0x28e429b4a5988a2 0x296e4c786549473 0x1c6e36d874f0e35) (w 0x474360c6af0d81 0xddc18f898c94bb 0x14ea52fc19506f2 0x1d5c2af4a6188ae))) (q (q (w 0xe2424946ab8d56 0x299605b87ea94c7 0x125a533c9a30f0d 0x2534c78b0e6a) (w 0xdc234ec69f0d3a 0xb1a34fc26704be 0x103c2f64a6b8dde 0xf1a536c6270c56)) (q (w 0x171c4864a6f8b0a 0x147440d4a71920a 0x192e244864a94e7 0x2262537c05714dd) (w 0x27ca53ac8910712 0x22b253bc0bd05fe 0x194a53cc8b50712 0x15c3f94407880e)))) (q (q (q (w 0xad41674a7b8fd2 0x29fe15a889e94fb 0x125a36ec6af0db9 0xf22397c6a70e5e) (w 0x15c540c4510b0e 0x29a653486529507 0x125a542c12d02a5 0x1abc37b4a87817a)) (q (w 0x28b651682288d5f 0x14f2544c1df14f9 0x2f45354a8b944a 0x2a3e22883c4951b) (w 0x2522371c6e30451 0x1c8c1f34a918b0a 0x2a4e18682388e47 0xc9619283130471))) (q (q (w 0x197254ac8d30fde 0xb9c4d74a97931e 0x1dc24d7c5c30c66 0x2a663a587718ee6) (w 0xf1254dc53d0c36 0x47254ec3890b02 0x1e1435c4a9f808a 0x1d4c38a47858dde)) (q (w 0x2a8e1438a469543 0x29ae35c86a714d5 0x1d4c36a4aa5823a 0x2aa601482d0954f) (w 0xb1a555c24905a1 0x19e431e4aad817a 0x1c663b98718955f 0x2f45324ab18d7a))))) (q (q (q (q (w 0x2ace558811c94cb 0x2ad654e8ab1022d 0x55a55bca250a75 0x1c041ae4ab980f6) (w 0x15c029879e9577 0x15c5598a80957b 0x4744b5853c9567 0x2b061c38498957f)) (q (w 0x2b0e0c781830fdd 0x2562c9950d71 0x2a9234bc6990d2e 0x29c31d4699839a) (w 0x1b663b986d8954b 0x2b1408b4ac78d7a 0x2b1424b4ac9892e 0x2b360dd8aac9597))) (q (q (w 0x1c0435dc77b0d75 0xd74568c117159f 0x2b5615d82ee95a7 0x2a360e686a71519) (w 0x2a062288ab71501 0x28d255bc51d1031 0x28d60e081fb056a 0x46a56bc3a10ad5)) (q (w 0x15c08d4ad9959e 0x7342c2820895b7 0x2b7e095815095bb 0xb12570c07d0131) (w 0xb12353c6a70dde 0x46a377c6bf13b2 0x1e0c35c49d99562 0x2b8e1d084a68f07)))) (q (q (q (w 0x2b9640b80571019 0x2a4573ca5d0ea1 0x1bd41624ae98a6e 0x24c208847c8deb) (w 0x147440844118136 0xd6e19d835a95d7 0xb0a576c6790c55 0x171c3294a5594aa)) (q (w 0x172c183865495df 0x2bce142835e95e3 0x14da57ac3090fdd 0xc645494a3f947e) (w 0x2bde124832e9527 0x2be62b584150ad1 0xd7a57dc387094d 0x120c2514afd95a2))) (q (q (w 0xc140c0835e95ff 0x1c2437b82c69603 0x2b1c08e46f78f1a 0x2c0e02b85870416) (w 0x2a4a582c0570415 0x2c1e1bb8373052e 0xb3a584c09f01cd 0x91c33686330486)) (q (w 0x2c3627284969617 0x49609281271379 0x1902093cac50229 0x1a1431f4b0f8d12) (w 0xac2589c5951623 0x2c56130834f045a 0x2c5e115822d069d 0x2c662c785550af1))))))) (q (q (q (q (q (q (w 0x2c6e00280030219 0x2dc58ec1270931 0x27e43aa4b1f82de 0x2c862b1865513f3) (w 0x29f4591c2e3065d 0x12ba592c02901ba 0x2aa453e4b278a46 0x14842574aa9856a)) (q (w 0xe2424c4b298912 0x15c02887a68933 0xc3c18f82389657 0x2cb65658114863f) (w 0xb3a597c5a70c85 0x8b611682b703ca 0xb5a598c1ab06f1 0xa447d4b33838e))) (q (q (w 0xad41688a7d013e 0x2cde21a8602966b 0x15da59ccaa1078d 0x166c3214b3b8aaa) (w 0x2cfe3bd876e967b 0x35c090801f05a5 0xb2618482c89683 0xddc1bc8345063d)) (q (w 0x8e418f8a4e9687 0x293e5a182a30532 0x2d1627e84690aa5 0x26323aac77b0ea9) (w 0x1dee1b983790546 0x118c5a3c5230aa1 0x2d2e27f85529693 0x2d3629084ef0a99)))) (q (q (q (w 0x2c825a7c5c70ca9 0x1d5a590c3890b8e 0x163c32147578ee6 0x2d462ca86448ee7) (w 0xb4c16882e315ed 0x1c5e59f871695ef 0x2a4c4c6825f06ed 0xa844c64b3f8632)) (q (w 0x9c25a9c37306f2 0x2cfc4c68297011a 0x2cfe5a983191526 0xd041a282a30471) (w 0xb725aac37306f2 0xd0411c4b5783ee 0x7400f82d696b3 0x274613089d096b7))) (q (q (w 0x27425aec03b0af1 0xde416882d7056e 0x2d8606d84a296bf 0x261632989850c35) (w 0x194a5b1c0210ad5 0x11541e54a6794ce 0x2d9e2418b6096cb 0x25b4c40f0aa5)) (q (w 0x1541e546a38d46 0x2db614c8a9296d7 0x2a4a5b7cb571525 0x2dc61bc8377068a) (w 0x26a5b9c2890f55 0x8cc1974b758112 0x2dde0f082d2865f 0xf7a5bcc26905b9))))) (q (q (q (q (w 0x2aac1694b7b876a 0x14001810e9557 0x2df61788b32821f 0x2dfe14382850f69) (w 0x4825c0c5c714b5 0x1c243834b838a8e 0x2e1622a861a8e0f 0x55a5c3c47b0139)) (q (w 0x90c1584b89804a 0x128c1ca81e49717 0xa243d34b8d85a6 0x10416e4b8f921a) (w 0x2e4e22a87989723 0x8e25cac4f90941 0x15d25cbc3210622 0x842514b998aaa))) (q (q (w 0x1e9414488d49737 0x1b2e38486ca973b 0x2e7e46083050fd9 0x2e864ab83050ff9) (w 0x2e8e48883050fe5 0x2db65b88b6d16a9 0x2e96335862f0ad9 0x2d7c31985bd0cd9)) (q (w 0x2d7e18e837305a2 0x2e9e48883891299 0x6fc012824b03c9 0x19362e1864c9753) (w 0x1802302c5bf0c09 0xe041df46018b7e 0xef61c083bc877f 0xeea2abc3850aad)))) (q (q (q (w 0xdfc1d343bb8702 0xe8e1bf83a2874f 0x7ea1d2c37f0749 0x7040fe41fb8382) (w 0x180e2df860283fb 0x17aa2f4c5bd0bd1 0x16f42f345eb8b7a 0x16f62de85ec8bcf)) (q (w 0x78a0f2c1bf03c9 0x6fc0f341e3837e 0x7a60df81e883cf 0x2cda2f6c1bf13a1) (w 0x1a144d649d18b7e 0x25de0698976966f 0x17422e9c5b90ba5 0x16e42e745d18b72))) (q (q (w 0x7b60de81ec8b9f 0xeaa1c6c37b0719 0xdec1c543ab86fa 0x17de2dd85f68717) (w 0x2a520e8c1bb03a1 0x12dc5414a959072 0x2c2e1938b0a9507 0x2d4a116c2370459)) (q (w 0x16045904b538336 0x28761fb8a1c9643 0x259fc19b167d 0x1a6c00046a18d42) (w 0x1a6e36f82288003 0xf9a114c6e10451 0x1c841f346df8e3e 0x1c7e39283e68dc3)))))) (q (q (q (q (q (w 0xf9a390c72707cd 0x1ce425f43e78e52 0x1b263c886c8897f 0x1afa25fc791097d) (w 0x1c2436346bf8e9e 0x1a6e3be869a8d8f 0x236fc77d0dbd 0x1dfc11440018efe)) (q (w 0x1b863bf86e08453 0x1b42366c7790d99 0x1de438546d18ef2 0x1c2e3bc870e8e13) (w 0x1c7a387c7790eb9 0x1d0c359471f8ece 0x1c463a187108d67 0x1cfa392c7430e59))) (q (q (w 0x1d0c35047278e86 0x1c863a187208d43 0x1b4a361c6fb0d85 0x23cc00a46d38df6) (w 0xfc61f880148df7 0x521c1c3830029 0x20ec00a437f86fe 0x1cb647880148e53)) (q (w 0x521c0c3810029 0xfac00a4385870a 0xfde1fb801487d7 0x5239cc8710029) (w 0x237400a473f91d6 0x1d3e46f80148e87 0x523aec8c30029 0x23dc00a476791fa)))) (q (q (q (w 0x1df647180148ef3 0x523bfc8ab0029 0x1f2c00a479191de 0x20ee47380148f97) (w 0x52438c88f0029 0x4c1fd40158fe2 0x1fc641e83fa8027 0xfea004c00907f5)) (q (w 0x216c3f8400f801e 0x1bee42d86fa87f7 0x1ca22abc1c50aad 0x216439647298372) (w 0xe160e283848e5b 0x1cfa39cc82d0e71 0x21043a1473f90a2 0x1d3e422874e8e87))) (q (q (w 0x1d9a3aec8390eb9 0x217c3bc476790ce 0x1fc6424877c8ef3 0x1e423bfc8350efd) (w 0x1efc3e5479190aa 0x20b6426883a8f97 0x5241dc83110e1 0x73416340158fce)) (q (w 0x216e0e68562907b 0x21c617e82ff100d 0x11d42d1839507c1 0x2aac00f81e4911f) (w 0x274c50948ab85a6 0x3c00988fa9187 0x1bfa46ec95f0012 0x3b447d48df8d4e))))) (q (q (q (q (w 0x1bc432a48e381ee 0x19ba378c1cd0b8e 0x2e12473c5e9049e 0xb4a475c28b0b8e) (w 0x23c615a88ef83ae 0x23ce17f83050fd5 0x1522473c8e70cd5 0x121c1bf48f788c6)) (q (w 0x3dc076873891fb 0x28ce519861a9427 0xa240288457041a 0x1aae35586f2970b) (w 0xdcc14b82a116b1 0xbfc46b8b5986f2 0x2e1437887b705e2 0x7342c1895f0b8e))) (q (q (w 0x209c28e85389757 0xdcc3398347099a 0x2eb417882c2975b 0x1b5436d89d3133a) (w 0xa245c2820d0b8a 0x2eb6028818d08ae 0xa5c5d7c34506ed 0x1edc5d8cb59172e)) (q (w 0x14e25d6c95f175a 0xbc433a8673099a 0x1dbc1af835d0c32 0x1b6436b899d0e06) (w 0x2e1410685c50db6 0xa1c0c7805108ae 0x2ece25989208db7 0x2ed626685070a6e)))) (q (q (q (w 0x17a403f846d0139 0x2c5458b8bb50ce6 0x235c0c781590a3a 0x2ede0838826962b) (w 0x11402b890f162a 0x1c1436b899d041a 0x63c198835d0e02 0x73436d87b7050e)) (q (w 0x22144b2894b0b06 0x235c17e880505e2 0x2ee6319866e962b 0x291c5da81eb05ba) (w 0x1c0438286d7133a 0x63c28e833b06ba 0x201458a8bb7050e 0x235c4a582f105fa))) (q (q (w 0x1bfa523c88512ca 0x291c58ac35f1186 0x2eb446b818f050e 0x7342c18bab12d2) (w 0x22144a58965117e 0x2cd2523c7df1146 0x2eb645f8bab8212 0x24c5d4802305a5)) (q (w 0x424130826b11f6 0x22fc15a82dd0202 0x8343db81eb008a 0x252c2c186db040e) (w 0xbc41af87010dae 0xa1c49f818f175a 0x2962011c88512ca 0x29660c786db896e)))))))) (q (q (q (q (q (q (q (w 0x23ec25980e31241 0x40408480a9022e 0x71c45f82b505a6 0xd7c38086bb0046) (w 0x257c5d682f11462 0x25944428287031e 0xbc41af4023927e 0x9841358092976b)) (q (w 0x2ef601482ce9777 0x8e4116c22d056e 0xde41b98b0b04c2 0x8c46b831d16be) (w 0x2e041af402392be 0x2ea40ab4b5f850e 0x24840708b8185ae 0x157a5dfc4cd09b2))) (q (q (w 0x12cc5344bc18ea6 0xb5c05480e11242 0x20145df8a15038e 0x63c5af82f1060a) (w 0x28564a585c7110a 0x49404c80790281 0x2c1c14b882704d6 0x113c2f787b7167e)) (q (w 0x18542208457088e 0x257c4ae88610c36 0x22fa03cc25511f2 0x72c03c827316e2) (w 0x1b1c3aa8771140a 0x19743c687870f12 0x2a4c402818309c2 0x160c4af82f10636)))) (q (q (q (w 0x2d6445f40798b8e 0x1dc430d84570f6e 0xde4139895f0f12 0x13845df88048283) (w 0x235c03c81410ca6 0x8c4b485c7142a 0x25944a58583127e 0x24c449f8a47110a)) (q (w 0x2dc24a40238fbe 0x50622883ca80f3 0x248c5d3891100ae 0x136c05b849c84d7) (w 0x29ec1c481408d8f 0x1252502c7f50fe6 0x291e08e8a15958a 0xf2a562c4db016e))) (q (q (w 0x113c54d4a8b9516 0x63c5af4b078b92 0x19bc12389ca967f 0x9340f242478ce6) (w 0x18cc16782d10052 0xb425b8c6730cde 0x8e2116c2b7045a 0xf9a5dfc2a1052e)) (q (w 0x19c25e1c447089e 0x1fc16a85e90c66 0x2f160ab8ba900fa 0x14ea28bc5170a6d) (w 0xd7a5e3c6190cea 0x6ec1034bc9850e 0x12245204bcb837a 0x2efa520c6470a4e))))) (q (q (q (q (w 0x1ddc5e34bcd845a 0x1b0408d4bc78ea2 0x136c05b8496979f 0x1d8c2e94bd18966) (w 0x2edc45f45d38e42 0x24c25eac17717a7 0x160c4a54bad975a 0x133c28a853697af)) (q (w 0x145e267851697b3 0x1d1a5edc0af022d 0x2f7e29b8bdd8e5e 0x1a725f0c673099a) (w 0x2f3c026804717b6 0x1b0425985170e46 0xb525f1c44f088e 0x19ba5f2c0a9038e))) (q (q (w 0xcec5db4be78c92 0x25525f5c93117d3 0x14745db4bed8762 0x2c1e26b8b0697df) (w 0x1aec08e8be50419 0x64c3f74be58dae 0x3842504bf18f4a 0x2fd6241850717e7)) (q (w 0x12825fbc5031351 0x42447d4bf981c6 0x149c46e4bfb8202 0x260c47d4bfd8a52) (w 0x22fc5ffc1010212 0x4c3ae4c01921e 0x186a601c009001e 0x11441e5820d0ab6)))) (q (q (q (w 0x6dc0114c0580ae 0x24c434a88bf020e 0x2eb418e832910c6 0x181c0ff852d0222) (w 0x15c1c483ca8047 0x1ec034809c836f 0x2dd602e8b74975b 0x301e0c181070fd9)) (q (w 0x22d2604c1071159 0xd1c1b74c0b820e 0x303e227853c981b 0x213a608c0470235) (w 0x194a2afc1bb0abe 0x22bc4608a5309b2 0x5dc60387e294a7 0x136429e4c078306))) (q (q (w 0x305634683789827 0x14f25f9c48317e5 0x24c260bc6530c22 0x2dd447d4c1997aa) (w 0x69c60a4b75975a 0x2f4460ac8050636 0x14b432987871346 0xa243db82730c0e)) (q (w 0x25a426c828711ae 0x8c4b4894b0b8e 0x306e5e9893097a3 0x138460ecbf31009) (w 0x9cc60a4c1f899a 0x2bbc4a54c1591ae 0x308e28e8c1a9843 0xcf437384bf1785)))))) (q (q (q (q (q (w 0x306c09289810cee 0x14e4223844f0c1e 0x218461087811846 0x305460c88f912ba) (w 0x307c296827704fe 0x25a414487b7050e 0x248449886070046 0x248460f897d17a2)) (q (w 0x252c2e3893117a2 0x25a2092c02312d2 0x19d41ae433d95de 0x26745f18bd2897f) (w 0x2a6c19e878d0f16 0x257443084b317aa 0x25a42e3893111f2 0x12dc2288a9a867b))) (q (q (w 0x3fc08288fa8f03 0x30643c08c0092fb 0x2f5c19e89210906 0x25a44a585c71262) (w 0x2482092c1250046 0x133426c84e1183a 0x24c44b48125067b 0x2a408e40238046)) (q (w 0x1e063608c10824b 0x100c36f87610ba1 0x8222e8c5b9047e 0x1a6c3744761838e) (w 0x642b142918522 0x1a6e36f872a8033 0xec425746e988b2 0xdf41bd8a6e8e57)))) (q (q (q (w 0x42408087669537 0x6f40dd82089787 0x2f8e11e865c97a3 0x472600c2f70cad) (w 0x273a60ac04d0176 0xffc1c54c19863a 0x306e02b82088717 0x29f200cc1cf0031)) (q (w 0x2ac27441cf863a 0x1c7c34e873d015e 0x2ee416a40ab8e46 0x30761d885749773) (w 0x57260fc4830949 0x1b8c199835905be 0xd6216fcc110d3a 0x15c1e44c2185e2))) (q (q (w 0x173411e8654984b 0x309e19a8358847b 0x472614c02d06fd 0xccc1ac4c2b80ae) (w 0x2a416a4c2d85ee 0x30c628e8536985f 0x307a5f1c23f17c5 0x38c3b34c33870e)) (q (w 0x30de563820c986b 0x2a46194c39823a 0x8340548b329867 0x65409c4b33823a) (w 0x30a60df8c289877 0x2cce36086dd1665 0x205a601c8d31805 0xcdc1ae4c099812))))) (q (q (q (q (w 0x30fe2dc855c987b 0x310625184130a1d 0x119c2fc83b7087d 0xe0221fc529011e) (w 0x100c3294c438026 0x30445ed8a2a8807 0x173a515cc150a2e 0x17da2e7c7210ec6)) (q (w 0x2f6c51647638ed6 0x1b046168c151822 0x311613e82750e0e 0x300420184211379) (w 0x1e3429e85370a2e 0x9f413a8c450ea2 0xc0c5164c4589b2 0x30546088bdb066e))) (q (q (w 0x1b041ae835f185a 0x136429b87510e0e 0x311e4b5811a945b 0xbdc6134c498a6e) (w 0x9d413e86e4984f 0x2400787f09897 0xdc2626c92d0026 0x28941e54c4f868a)) (q (w 0x19da628c53b144b 0x1bf44c08c538bee 0x315e19e893098ab 0x2dd607f819316e9) (w 0x263c6164c59904e 0x263c6134c2d9802 0x28641054c5b9802 0x30944874a1986ba)))) (q (q (q (w 0x18a4211842908f2 0x19dc3b585ef0bee 0x9d41a987b70dce 0x25744308273050a) (w 0xd721a9c30312ca 0x194c2e2835317d6 0x1c1c4bc89811446 0x1d443a387450e92)) (q (w 0x316c61185371472 0x14b445f8c570d22 0xd4e46b864f0046 0xa1431684790f6d) (w 0x2fa41ae476b84e6 0x194c2e2876b17d7 0x1d1c38389790d22 0x22fc5f785370ea2))) (q (q (w 0x15fc46b864f0a5a 0x252c2c2890f067a 0x8c4b2893106a6 0x33c5558b8c86a7) (w 0x2ffa348c9830572 0x243c45f876b8906 0x2e3625984b71242 0xd621a9c93106a6)) (q (w 0x2ed45994bff8e0e 0xc043724b338e0e 0xd741af83350672 0x2ed65f788be8603) (w 0x13a417a8c5506b1 0x26f43b2873b066a 0x201217ac6e10dbe 0xbd4269c4d317ea))))))) (q (q (q (q (q (q (w 0x307a17ac4010886 0x1d441c386c1024a 0xbd4092c53b18a2 0x23e44ae8861091a) (w 0x13344a5858512d2 0x243c02b827504fa 0x305405542f591ae 0x2ae3608781023a)) (q (w 0x1744055875b0ab9 0x133c1c48c510886 0x218417a892109ae 0x252c2c288f912ba) (w 0x46a17ac90f00ae 0x2b6418045d18d76 0x1b7c390873b09d2 0x218424684d300ae))) (q (q (w 0xc064b488f912ba 0xc2c0e582410ac5 0x1c041ae835f066a 0x1b7c19486f917ca) (w 0x136c2678389100a 0x100422183011242 0x2ccc3a8875b0a76 0x23e44ae82bf05ea)) (q (w 0x15c4a5858512d2 0x90646b82b5121e 0x314a17ac0571891 0x1b844de8765066a) (w 0x308c12082f48603 0xd4c0118931117e 0x2b3c08e4241921e 0xb7c215867685eb)))) (q (q (q (w 0x1b04383833b17b6 0x1d144c087510d96 0x9cc62c827d04ea 0x201447c895d10c2) (w 0x10ae4e586708617 0x1d44383830b17d5 0x11e4026876b1242 0xb7a269c0510f6e)) (q (w 0x19dc3cb87070d96 0x9f413a804d17b6 0x260433b46f98676 0xcec37c86b70ecb) (w 0x2574430827318b2 0x1be602887b711f2 0x1e061ae878f0ced 0x14ec21184250df2))) (q (q (w 0x1443db847909a6 0x248426d880517d2 0x9f418046f98ed6 0x1c1c4c0835d04ea) (w 0x1ba429d87510e8a 0x133c26b8be90df2 0x259447c895d10c2 0x1443b589210782)) (q (w 0x142427a88dc8df3 0x64c16f88268f1f 0x9d413e809d010e 0x1ac43db895d04e6) (w 0x2fac43088f90d3a 0xca416a84d31752 0x2a405780b7100a 0x1c1c36086cb17be))))) (q (q (q (q (w 0x11e437c85370ea2 0x13402380510f6e 0x308c15a8969008a 0x235c1a981ff12ca) (w 0x22fc3b589210046 0x3052023c9310482 0x1edc3a8830b0d82 0x2f6c16f404d850a)) (q (w 0x1c1c36086cb182a 0x209c19d86770f2e 0x14ec211842516ea 0x9f43db8479009a) (w 0x2184139828504ea 0x13640288f912ba 0x10aa16fc6490ce1 0xa9414d82470c46))) (q (q (w 0x1edc19d882716ea 0x110421184490f02 0x1345e787510a76 0x133426d88050652) (w 0x24844b4895f10c6 0xc02026cc490ed6 0x9d413e86e91322 0x1c045f5430b850a)) (q (w 0x133c26b830b0ba2 0x312447c895d10c2 0x1dac4908047009a 0x25941a988bf1846) (w 0xf0446b89310046 0x11e4988b8d0482 0xf2a026c99d0a79 0x15f2120c6bd0e32)))) (q (q (q (w 0x3844e7430b876e 0x248440283538636 0x109662484d909c2 0x12dc0238c23117e) (w 0x2eaa215c90f00ae 0x25a445f84d3863a 0x10ae02389310856 0x28fa2e8c9f90ab9)) (q (w 0xcf63408969067a 0x2a4c015802d05ad 0x18ac20a85fb074e 0xf6c1c3833d0c5a) (w 0x257c43185970762 0x248425989551242 0xab402288bf0ed6 0x259402887b708f2))) (q (q (w 0x10942698968867b 0x1dac49084b3067a 0x120c395433d917e 0x8c19e8930884b) (w 0x8e611842b008e 0x11e26d80b717bd 0xcf62cb83b107bd 0x10ae22f846b11b9)) (q (w 0x8e4988bd50045 0x1474269cc451459 0x1ac62ca86428c47 0xe0432682e71551) (w 0x18ec0848101143a 0x19042418679095e 0x20fc31146f9856a 0x1cae02b88db1212)))))) (q (q (q (q (q (w 0x79412680a917c1 0xad453e8aa905a2 0x2dc35d81168ed7 0xca41ac8a7b0e02) (w 0x147419d876b05e2 0x2b9439589110cf2 0x41c02b88c503fe 0x1ac42ab86f911fe)) (q (w 0x1cae02b890b1082 0x131c32682e70459 0x19e42ca85570c76 0x272e32084830c86) (w 0x2444516c6790c81 0x20fc4628ae509a6 0x23fc28988db1212 0x242c15a872b1396))) (q (q (w 0x134e083805703fe 0x128425184130749 0x29ee00280cf0e57 0x22b2599c6490cd9) (w 0x134e02b802309a6 0x272c2ca85570df1 0x22b45c6c2b50c86 0x134c2598bab91fe)) (q (w 0x7fc02b88411216 0x1aec07844d38046 0xca41ac87f30e02 0x244433c876b05e2) (w 0x205c28e833b0c46 0x236c484883f118a 0x21044858b8d11fe 0x1dae456810703fe)))) (q (q (q (w 0x8c411b834f05b9 0x170437c434f8382 0xd3c55b86f9971a 0x291a55bc1ff056a) (w 0x71c2978a3d0152 0x1b6438c8209036e 0xb740f5811b0d7a 0x2e361c48585056a)) (q (w 0xbc41ac86a50dfd 0x136452380a905a2 0x2f8628e882897ab 0x292419481e514f9) (w 0x2f9428e87e297cb 0xcc45ea8b1717c2 0x2adc1c48ac5171a 0x308255bc2b503fe))) (q (q (w 0x1d3c35d8aa90e02 0x2e3608481010236 0x1be45eac8190676 0x2f860ff82b5069e) (w 0x9d413e84cf0601 0x2f441058a9b0a6e 0x1b6438c8749187e 0x1af435d87531302)) (q (w 0x7ac08d86b90d6e 0x112c22182b505ba 0x2a6e2c2838918a2 0x2fae53e8aa903c9) (w 0x30861788ad906b1 0x2a6c1988b1717d6 0x2f84611c60703fe 0x188c4a64ab7956e))))) (q (q (q (q (w 0x23a442789450cf2 0x2f8617a835c91d3 0x23a431f85951285 0x207c37c891711d3) (w 0x21460ff8ab710a2 0x2ade0e382f114f9 0x42a428c10710a1 0x120c53d84af0086)) (q (w 0x17bc1398aec984b 0x2604380867706ba 0x165408d86b70d76 0x2bb628e8c510882) (w 0x30445ed8c150d39 0x230457688b69823 0x22bc53c833b0c46 0x20cc0888811184a))) (q (q (w 0x22d42c288b91152 0x8c269876b10a2 0xf1e1c383c695db 0x1af407187190946) (w 0x4141d4811b0702 0x30562418a7b095e 0x2a2c38e84d70155 0x124a61fc585036e)) (q (w 0x158a622cbcf0e6e 0x26f43ad85c50396 0x133426780ab0ce6 0x13646224c539892) (w 0x315e33c88c118ab 0x16146288519187d 0x88c3cb8300987f 0x14bc2218c530156)))) (q (q (q (w 0x176c11c8255187e 0x135c4e486730c92 0x161430384cd099e 0x230462280ab8652) (w 0x2b143f68c5718aa 0x2bb460a88af14f2 0x20d445488b90b0a 0x214445a88331176)) (q (w 0x214601184d30ed6 0x37436c87611479 0x7ac08d875d0d7a 0xad416e81090202) (w 0x2bb628e8a388ec3 0x291c05482d105e2 0x2f9261fc2b509b2 0x204c61f88d9162e))) (q (q (w 0x1d840838ac50fde 0x29443b0cac50fde 0x229c2c286f9118e 0x7fc42888cd1072) (w 0x1be601184d30ed6 0x272c2e185c10c75 0x2faa428c2b50906 0x2f5446348d9962e)) (q (w 0x21460ff810710a2 0x272e42885131845 0x21444e588e9103d 0x16143b048e9820e) (w 0x214447488cd14a2 0x28e23b0c76b03fe 0x21463f68b9f09c2 0x28e2474c0090749))))))))) (q (q (q (q (q (q (q (q (w 0x128c26680e1173e 0x23024e5c8c1093e 0xc085485190a2 0x3842508413074a) (w 0x29ec28989cb10a2 0x165445b410b8906 0x44408586790c7a 0x104c250410b914e)) (q (w 0x272c42888e901c2 0x104c47448519176 0x21424e5c4a10946 0x42c2938529145a) (w 0x42e45385130906 0x315446080ab1891 0x29e456287ed18ae 0x22a445c810b115e))) (q (q (w 0x229c41988bb106a 0x1be42898761116a 0x2ae26980230ed6 0x1c82085ca5b06b1) (w 0x1c8a269c5190a2a 0x2ee237cc5190a2a 0x1d943a247618652 0x128c2668ae88ed7)) (q (w 0x272a41ac483093e 0xca44eb485181c6 0x242c5d54ae98cf2 0x2ac25984b71082) (w 0x2142055c02303fe 0xedc31d8743143a 0x12bc2da85710212 0x2104241864314f6)))) (q (q (q (w 0x28aa428c2b51216 0x1c0438286bb133a 0xcec3c0835d0be2 0x41c572851d143b) (w 0xa1c42888ff160e 0x242446d88ad0b06 0x2414462890d107e 0x23fa515c1ff00ae)) (q (w 0x2092428c8ad10a2 0x1c64541885f182a 0x12bc1d4811b0d7a 0x161c5484bab8906) (w 0x2b1e563811a9523 0xb740f58bb98416 0xcc45c64bd5856a 0x247c457828717aa))) (q (q (w 0x20d438c83c6971b 0xea408d851d0d7a 0x2e342418bab095e 0xf1e0ff88511522) (w 0xcc4428cad906b9 0x22b4143858317aa 0x6da60ac905121a 0x41c4124c2393b2)) (q (w 0x41c40f4c3f917a 0x11446118c53916a 0x2a6a62aca91187e 0x259c4018be5162e) (w 0x22f41c48623158a 0x252447a895910ba 0x188e28e815903fe 0x188c14384510d59))))) (q (q (q (q (w 0x315428e86238676 0x2ac51583c7182a 0x147451343c78046 0x120c5d584af0752) (w 0x1ab461188c68d5b 0x2354462858508a2 0x8c51583c7119a 0x30a425143c78156)) (q (w 0x1d0c0718a3d0d5b 0x23d62418a7b0212 0x41c5838a1d15c9 0xa1c2c188f511fe) (w 0x20fc48488db115a 0x15c48288c5121a 0x305446248db83fe 0x289e1c38c50943b))) (q (q (w 0x2a6e2288a2b906a 0x30a4572c0e31479 0x22f441a81090ef2 0x2e342418a7b1536) (w 0x2a6c4634b079522 0x28745488b0711aa 0x188c62a4a9b91b6 0x29442288c508c47)) (q (w 0x2a4454d862311aa 0xf1c28988db143a 0x5645d540ab8156 0xf1e5488111184a) (w 0x1b5c51187711809 0x11f2311c7010e06 0x58404a48db885a 0x23d4456416182ce)))) (q (q (q (w 0x12cc25b88ff02cf 0x136429b40ab8156 0x2876343864091eb 0x2c72528c4d91471) (w 0x8e254dc9cf0152 0xb3a151c2a30532 0x2aa583c1c3037e 0x31125c6c023143a)) (q (w 0x115c4c24be58712 0xdac04e87a7171e 0x133416b847d06da 0x30a41ce80270042) (w 0x29c407184a3138e 0x14b448689110e86 0x15fc2418a7b0cfa 0x2aa41bf447d8c86))) (q (q (w 0x14741b28835160e 0xf1c5d582b505ba 0x27f423e84b700ae 0x15fc2da83b9076e) (w 0x120c3218a7b095e 0x147460443c783fe 0x194c3c5899d0a6e 0x24442598a7109b2)) (q (w 0x25ac29d447d91fe 0x2e3e28e8835823a 0x273c40c8bab8152 0x4143a74c05820e) (w 0x211407f898d12da 0x3014457474f923a 0x247c2288057096e 0x1e2c270804c92db)))))) (q (q (q (q (q (w 0xbc418d8a110fea 0x247c491845112da 0x12dc011867d06a2 0x2a6c26c88c0809b) (w 0x25b625b838917ca 0x207c2288bab139d 0x25b44a488b51816 0x25b623e8057096e)) (q (w 0x1f9c40082b516dd 0x305a54dc31b0fda 0x2f544a489790e92 0xe245d386b90d76) (w 0x2dc562811d14f2 0x15c25b8a9b09b6 0x25ec5084a9b9522 0x253422884d90a7a))) (q (q (w 0xd9454d4a119292 0xf1c23e804d12da 0x2e3405580230cfa 0xe2456287fc809b) (w 0x284418d8057096e 0x13448c896d05e2 0x19f41e3847d096e 0x2e3401180ab06a2)) (q (w 0xf1e28e8046809b 0x136011804d0c81 0x13844e380e11005 0x11444b38c49099a) (w 0x59c25b80571456 0x19f428986430afe 0xe2426c8a3e82cf 0x25b625b891f12ce)))) (q (q (q (w 0x25b42288c470a75 0x22d24b6c4b70cfa 0x1b0408e80a9139e 0x14ec51c875105e2) (w 0x245c4a6845109b2 0x12dc02b896d1292 0x144c33e816708fa 0x2ac5c6804d0c82)) (q (w 0x289429a404d8046 0x204c08388a68157 0x11f60bb818f02cf 0x524b6c4d90d49) (w 0x1e6a508c0e101c6 0xdac0138021013a 0xb5c1d288db0636 0x128c4e38c290826))) (q (q (w 0x29ec34383b91422 0x4143f1436b8906 0xb5a46dc0e11422 0xe94287802d0636) (w 0x128c4e384130982 0x16d41b584af11b6 0x1a1c241864314f6 0x5dc604436b8cfa)) (q (w 0x206408388ae944b 0x25e45294a2b82ee 0x9ac4148715020e 0x12dc51584d912ce) (w 0x6341b58a251522 0x7fc0b6818302ee 0x11f4343867d0a5a 0xdba135c023009a))))) (q (q (q (q (w 0x20643d48bcd0e9e 0x1d3e18d8b07123a 0x1c540db8451187d 0x12dc0bb83890d4a) (w 0x2a44135874f18a6 0x5dc0c6836b144a 0x14b40ff816d0306 0x8c026847d0d0e)) (q (w 0xe244b6871484d7 0x200c3fd8807140a 0x2a4413584b70fea 0x1a1c33e836b144a) (w 0x8c0ff852d08fa 0x6340bb818302da 0xc6c583404d809a 0x134320426b8fce))) (q (q (w 0xecc621404d8046 0x14ac257436b875a 0x1d3e14d809888fb 0x256c009800f0ef1) (w 0x281606783808f53 0xd7a512c4831305 0x172e18185cb152e 0x12ba515c98f06bd)) (q (w 0x1dfa51fc3ad0a52 0x289407f8a53820a 0x2a6e15b82d4952f 0xf7a562c05d07bd) (w 0x142400483ad08c2 0xca403480dd178a 0x1d341d383dc96df 0xdfa5d5c05d171b)))) (q (q (q (w 0x236c251838f07f6 0x564257852701fe 0x236e2418a3f144a 0xfea508c0cf1421) (w 0xe3c00a838109e6 0x236c50884a3138e 0x3fc2418a3f144a 0x11e403483de802b)) (q (w 0x15d413481fa91b7 0x1aec55d41fb8af2 0x2a5454d82389577 0xf8404682a5005a) (w 0x37403d8095013a 0x1fbc5f8847900d2 0x2a5600388d30f4a 0x1fbc5f88a4116dd))) (q (q (w 0xf7a54dc8d30f4a 0x12025b7c05d08f2 0x155a3a6c3df0e9a 0x841eb45578b82) (w 0xe9c1eb4bc587be 0xe041f8847c874f 0x4241a7869107ee 0x11f65128483056a)) (q (w 0x1a4619d851d0f01 0x7fc296847d116d 0x13401186430b36 0x11f40838a9688fb) (w 0x33c251447d809a 0x14ac55483f0952f 0x12bc31d84c70cc2 0x2f5608082b50212))))))) (q (q (q (q (q (q (w 0x200c1e3c4b3078d 0x1ff25f2c91f104a 0x24642598afd016e 0x2aa41788be5050e) (w 0x1fba5f2c3831492 0x292440988c7078e 0x4045ea838317ca 0x14b4349859b0aae)) (q (w 0xad41a786430b5a 0x198455443c78212 0x40425583810c76 0x155c1a78109078e) (w 0x14b434982b50b36 0x8c08386430b5a 0xb421a7c47d009a 0x166c45b43c7977a))) (q (q (w 0x1340118643069e 0xf3454b8380869f 0x11f651284830766 0x1a41c9846d07b1) (w 0x8c1a786408957 0x8dc261864c869f 0x120c1e6847d093e 0x193411b83f0879b)) (q (w 0x40425784c70a56 0x41c084863b079a 0x22dc5128483056a 0x28e21e6c5570a5a) (w 0x2c1c28e84d905e2 0x11f61c088150ece 0x20844ab851d14a1 0x11f4330caa905e2)))) (q (q (q (w 0x190433e84af0202 0x42408386430b36 0xd9416e447d8966 0xd9615a81c1160e) (w 0x11f424586610705 0x166c33e89190966 0x19041b281070c86 0x8b4326447d8212)) (q (w 0x170c11a84c71526 0x8d4254863a846b 0x7fc15a836508fa 0x166c2ab86410cfa) (w 0x19f41e688b70c86 0xd3c321859b0c82 0x1d7211ac04d0046 0x1d721a7c8db16de))) (q (q (w 0x1a4c5fa8a9b1756 0xd3e07f87a5069e 0xe0454a8a9b0d25 0x20e431e834f0766) (w 0x166c467434f81fe 0x14b45618813069e 0x5dc0c7818303fe 0x41400a434f831a)) (q (w 0x2efc0b4836e802b 0x5a61c086fb095e 0xfbc2368bbf1759 0x55c0a6812f0a16) (w 0xd9618d80dd00f6 0x24a0b4c10502d1 0x1745d481e50486 0x18e41c182cf0112))))) (q (q (q (q (w 0x8b407f836502d2 0x14b43d18c070636 0x9ac0c6816d03fe 0x208400a81070306) (w 0x1904321867d0b36 0x8d40c18177069e 0x26200ac023009a 0x2d5a026c29b011a)) (q (w 0x190c0114169869a 0x8d42ca8928846b 0x2f1a135c0150046 0xa1c311835d179e) (w 0x1614135892f08a2 0x249c48084b700ae 0xd3e00a88c9031e 0x8d41b2c59b1251))) (q (q (w 0x8d600a8023069e 0x19021a7c57f0c85 0x2f3460643cd8d26 0x1fdc40d87ab0636) (w 0x5b40c18177031a 0x1fda23ec849125a 0x1364270891306a6 0x1b6c1b289008953)) (q (w 0x190c329878b133a 0x24bc2e381ff08fa 0x8d4254892704d6 0x1902135c023002a) (w 0x9ac49983658cfa 0x8e00a8023046a 0x25ca11ac4310c05 0x1c4c1d5426b89b2)))) (q (q (q (w 0x5401188b088fb 0xf14213853a802b 0xbc461740238886 0x12dc48744a9822e) (w 0x170e1d484ae898f 0x262311c4150749 0xd7a330c09b0036 0x146c29d47138502)) (q (w 0x204e0f782dc8a37 0x13ac04f80090701 0x10c24f84a309ee 0x10cc25683ba91b7) (w 0xbac32644338086 0x14441f6850c85d7 0x1446270897e8a1b 0x16b4326c6870c89))) (q (q (w 0x289622e855092e7 0x482528c67b0c81 0x2782036c06d01ae 0x19fc33549e18a82) (w 0x2a6e2ea866a952b 0xc445cb82a3175d 0x22ac0904ac396aa 0x1e1c4d1849a96ab)) (q (w 0xe601c8b5c8937 0x14e24d1c5d70c59 0x1a045614b5d92f6 0x2dbe03281209587) (w 0x14f2509c0651425 0x12725d5c6191532 0x15940f2449d8712 0xdc0904bbd805a)))))) (q (q (q (q (q (w 0x4841b682d6979b 0x19725e7c021005a 0x2aac0f24a4d949a 0x15da5f2c2d317ab) (w 0x18fa4fec57513fa 0x97c0494bf18b42 0x12cc47a4bf5811a 0x9b61368b7891eb)) (q (w 0x2de63208667138d 0x301607180cf0e71 0x2e42603c1f91631 0x19e45f84b91856a) (w 0x1e61c480789813 0x297a0fec04103f9 0x27f2187c30f177e 0xf5a52fc58f0aaa))) (q (q (w 0x120c24f4c0b8762 0xc3e1878b52982b 0x2d4e0cd8bbf06dd 0x17b260bc05316c9) (w 0x19ca611ca7d0682 0x11d43164c2589f2 0x2ec60d88bb0985f 0x2dda03cc4b500f1)) (q (w 0x120c3564c3f81ba 0x2f8c1af46ad8202 0xba42f64be38606 0x1bc2174c37906e6) (w 0xac2504c4385fe 0x285408b4c47893e 0x60c26d84b318a7 0x136c24a4c55816e)))) (q (q (q (w 0x11d42a44c57816e 0x37c1cb84a698b3 0x19fc23d854e98b7 0x148c22e854a98bb) (w 0x318606082c498bf 0x19ca631c24d03c5 0xc8c3374c658646 0xba617482d698cf)) (q (w 0x128a634c1d905ad 0x141c3384c6b872a 0xe9e5e283a698db 0x30be61784750bb2) (w 0x1542637c6af0589 0x1abc3ad4c7188ca 0x18f2639c2c70eb7 0x12cc62b4c758b36))) (q (q (w 0x128420984a298af 0x310662084a098ef 0x14da63cc78d0cad 0x163c31e4c7b82fa) (w 0x31ce0e68c7298fb 0x2a3a63fc043095d 0xdee1bd837d0962 0x15a2547c48318fd)) (q (w 0xe8c2b54c818baa 0x32160cb854c9907 0xe92398caa10e61 0x46a643c5d50bb2) (w 0x17c10e4c8980a6 0x32362418bf69917 0x120c647c0d51399 0x324e22f83e09923))))) (q (q (q (q (w 0x31b264ac1770a6d 0x2da43394c978b8a 0x326627d84a096d3 0x128264dc17506b1) (w 0x17545994c9d890e 0x327e2438c6a9667 0x15ea4f2c52113c9 0x328e2cf8ca18762)) (q (w 0x190a652c24f0bd5 0x288c3804ca78b3a 0x32ae14386189953 0x15e2656c2ff0585) (w 0x166c1d881fb0082 0x26464c8867683f7 0x271a0fdc55503f5 0x1fc04e4caf81aa))) (q (q (w 0xf5a659c4731963 0xeb422f85a3072a 0x32de0c48358996b 0x130465cc3bd095d) (w 0x32ee63b850f07e6 0x32f60d180d302a1 0x305265fc0db138d 0x18d42b34cc1872a)) (q (w 0x15ac63185669987 0xf82662c63518c7 0x32464f4cc788ea 0x238407d88a8993f) (w 0x332627c849e91c3 0x14aa665c0db05a5 0x16843214ccd87da 0x334636881ec999f)))) (q (q (q (w 0x28f2099c13305dd 0xca416a4cd383b2 0x76415b82ce99ab 0x26c614989b099af) (w 0x78a66cc4d912fd 0x15a42b38249005a 0x17544dd866b0c5e 0x38416942498cf2)) (q (w 0x63c50f4cdb856a 0x8e419582de943f 0x3c00987ca85bf 0x279266ec7db0012) (w 0x3a4f2c4ed0912 0x1ea266fc45d08d2 0x8523d4c95b0012 0x85200dc0250036))) (q (q (w 0x27fa670c029003a 0x6ec65649ff8612 0x211c07d8832995b 0x339638d83ca99c7) (w 0x211a673c77310a5 0x27c3944ce981f6 0x28c4675caa905a2 0x6e45c882dd03de)) (q (w 0x23c2676c2b510ae 0x42442348f199c2 0x33be528884a99c3 0x33843948101108d) (w 0x35c5bb48f191e2 0x3dc076872919e3 0x2cec4294cf3856a 0x1c0436b8bcb0afe)))))))) (q (q (q (q (q (q (q (w 0x33cc3de817506ba 0x33d6604885d050e 0x212c00a8ce90f79 0x20ac67a8a5119d3) (w 0x98441b880911e2 0xd14136834d04ce 0x1ca2133c331056a 0xb4404f88f199c2)) (q (w 0x28c455482b519eb 0x99e0dc885704ce 0xa1c57e84b319dd 0x1f9442188370302) (w 0x292407182f1063a 0x2a404f87291552 0x2174676882b1722 0x99c67987bd1812))) (q (q (w 0x33be0fb885295fb 0x2e4442b8afd146a 0x99c67682b505ba 0x20ac33d8ce8946b) (w 0x19041338ced146a 0x40c06e872884cf 0x5d40c088090fca 0x3744784809813e)) (q (w 0x265458648f1813e 0x214a51ac1170d72 0x2bf625a883f167a 0x1ca40718843146a) (w 0x202447887e519c2 0x99c43280a9013e 0x211c08486ac9013 0x157a356cafd1086)))) (q (q (q (w 0x16042e38b4f13f2 0x2cf441f8ce7109e 0x2194342885d10a6 0xad416882f104ce) (w 0x2cfc42e48f18c82 0x16cc2d6884f1056 0x2d7c42749f98b4e 0x16742c7885d1056)) (q (w 0x63c31f88530b2a 0xb4417888f11096 0x20241338865056a 0x2bf62d78692946b) (w 0x20ac02b8ac717a1 0x63c1a8857f15fa 0xb9c5214afd9096 0x7dc3948239014e))) (q (q (w 0x2e4416e81e10aaa 0x1614198884f10a6 0x1b64382820906b2 0x15c08d86bd0d7e) (w 0x6ec42b81b9037a 0x23c4425818f1556 0xad416882f10d5a 0x46a521c809147a)) (q (w 0x1c0410e86bb008a 0xcc417183590bda 0xbc415a885705ba 0x26bc2ab8aa4961b) (w 0x1040f781f50e52 0x20ac66981d7161a 0x212c0c781b91486 0x1ab44788a3515fa))))) (q (q (q (q (w 0x99c4048a3d05a2 0x27e432146ad856a 0x23c442586ad107e 0xad440482d105e2) (w 0x2a4a356c26710ca 0x20dc42b81b919de 0xad40208ceb0d5a 0x2a4c5548cf49013)) (q (w 0x6e440482dd068a 0x1ab441b82b510ae 0x1ab61a288128373 0x2026028828517c1) (w 0x157a42bc59510a5 0xa1c2e38bcb154e 0x16742c7882b109e 0x1a1442e88530afe))) (q (q (w 0x190c5878641106e 0x194a478c26710ca 0x25dc3c487e509c2 0x19042af86930eae) (w 0x163c42e884f0b8e 0x214c321857f0b2a 0x6e43de88f11096 0x6e615a826710ca)) (q (w 0x213c2e389710abd 0x6ec0de8c1a84cf 0x23be07188ee91e3 0x15820dcc1b910c1) (w 0x2cea4b8c1bb0712 0x14408e497783ee 0x27e631c82d2935f 0x307251ac48318d5)))) (q (q (q (w 0x10541d14a438aaa 0x213c2e3855e954b 0x2a9e1868cd68abf 0xeea0dcc1b91065) (w 0x17a257ec577086a 0x303a20dc41b04a2 0x25c44274b0d89ae 0x338c3de4971907e)) (q (w 0x6e44178acd0f7b 0x2bee0548afa959b 0x13a259dc42f0aa5 0x136463c4b3f8802) (w 0x219442586af05fe 0x190433c8685159a 0x1ca25afc1b9105e 0x271c62380cd0212))) (q (q (w 0x1e343f28657099a 0x32b43578a0f1066 0x1a14432884b05fe 0x210c24181bb0cf2) (w 0x6e4417884716be 0x20cc42b863c9067 0x20cc32688369067 0x12dc672483390ae)) (q (w 0x215e228805711e2 0x215c41f85a704cd 0x141c27d88651096 0x12843f28387099a) (w 0x20bc05480b50946 0x120c419885d0372 0x99e163857f108e 0x190a3f2cbc706b9)))))) (q (q (q (q (q (w 0x6e441781bb04ce 0xa1c1b2883684cf 0x157a425c83310ba 0x20fc4258865165e) (w 0x20cc42e8bcb11e2 0x99c37987570db2 0x16744294267869e 0x99e133882b0c86)) (q (w 0x1d5c2af858f10a5 0x15fc419885d0de6 0x99e13387bc8abf 0x4041ee83990e51) (w 0x214c1d881fb180e 0x15fc2c38045107e 0x2a8c5e58205109e 0x6ec0de81ff050e))) (q (q (w 0x217442381b9105e 0x6e637986d91066 0x25c20ddc4d913e5 0x210c2bf85a90b66) (w 0x6e4415864304ce 0x21920dcc6f30eae 0x190c320867d0abe 0x210a0dcc1b9106e)) (q (w 0x6e60dc8267159a 0x18b20dec02d0745 0x2da20fdc5d908de 0x120c5ca420589fa) (w 0xe8e19189d684cf 0x1f220dcc1b910c1 0x1a041d1455f91c2 0x1bce18d8cbc8747)))) (q (q (q (w 0x6da394c58111d5 0x16e42e941b78b0a 0x1a460be86908ba7 0x2ec23dec02b179d) (w 0x62c40447c98d06 0x1b1e0c186c69013 0x11a2e5c2830b95 0x19fc61740478306)) (q (w 0x20be2438a7a9057 0x9220dbc4b5036d 0x12cc36342498b42 0x100e27184028d8f) (w 0x1eda023c4b3008d 0x23ea039c88500e6 0x73a419c88500c6 0x135c1f3483783a6))) (q (q (w 0x28a43e6483f899e 0x106c0ab48439656 0x2722425c673108f 0x233a427c64709ea) (w 0x214e33c863f0b2a 0x158242bc5af0c7d 0xe922b0c2c70eb6 0xe0a2b2c02d0aca)) (q (w 0x18e400f88ab00be 0xc9c339475b837e 0x2f043a343278bb6 0x281242ec5c70db6) (w 0x35c5b7486181c6 0x36c5ea8cca90cb 0x2a4c0f98cba91c3 0xda41fc810f042a))))) (q (q (q (q (w 0x4846238c410332 0xad40358003000e 0x75c16b831b063a 0x23bc31c898301b6) (w 0xdfc28784a4821f 0x1d6c0ccc3eb07ee 0x8523adc1bf01b6 0xdb432041f183e2)) (q (w 0xe944dc88be91d7 0x273c31c8c770946 0x23c606d8c6905a2 0x48447588e3117d) (w 0x43c47880db0426 0x874645875a8427 0x76418d831d021e 0xda410881208eb7))) (q (q (w 0x1d6c03a882e8423 0x36c10881d9043a 0xfcc1df874c8eb7 0x9a40f98c4114da) (w 0x8e4243882f01de 0x104322895f11f6 0x83c09081ad06da 0x76410982110eb6)) (q (w 0xc7418c80db037e 0x43c478831b061a 0x26c40f88238841f 0x31040cc83f900be) (w 0xb4c0e186390572 0xc74186831b041e 0x43c06d88f10632 0x1e740c387e2821f)))) (q (q (q (w 0x5c40bd879a8333 0x2cec2a641998332 0x11bc27f854e83e3 0x8460c58712841f) (w 0xd5a109c3b11651 0x22389c78d0e0e 0x14da3a6c47108ca 0x1a5a3adc53b0802)) (q (w 0x6e400046978372 0x1a8e0dc86a28003 0x1a8234ec1b90d39 0x6e437246a18372) (w 0x1b9e0dc86e68dcb 0x8a2371c1b90dc5 0x6e418042298372 0x1e6e0dc89bc8603))) (q (q (w 0xa42475c1b91895 0x6e460842918372 0x23c6221879a8373 0x22144b8c595155d) (w 0xcec64d49bd90fa 0x42404f87389393 0x21d424189c7188e 0x14ec29c84b3099a)) (q (w 0x183e28e86770c1e 0x1d34009800f0e71 0x154c10281f10c8e 0x19ec28081a90cde) (w 0xa2c3cf860f10f2 0x221443589bd1106 0x5d419d888110ee 0xbfc17e88870fd2))))))) (q (q (q (q (q (q (w 0x1e4c4e4835d05e2 0x5d419d86ff0e8e 0x2f42598bde83e3 0x816266850710ea) (w 0x81444382ff0cad 0x2d425087e9099a 0x25e428e81750152 0x21d443b848303e2)) (q (w 0x424435460f8966 0x273462380cd0e72 0xbf444387e9040a 0x120c28e817505fe) (w 0xb1443b84b310ea 0x7c60f889d30c1e 0x254a102c5a90c85 0x1c7c39e460f8be2))) (q (q (w 0x4f609e815a8f27 0x2cfc059812902b5 0x1b7c361873b027a 0x14ec3ad842307ce) (w 0x1bf436485bb0a6e 0x290a094c705133a 0xa043cd413d8b22 0x21c0ae42818dd2)) (q (w 0x7346538874810f 0x271c48c8a5f122e 0x734653887682bb 0x5744948a5f124e) (w 0x1c144ce8537099a 0x5f452a80a906b2 0x147419d86770bde 0x14dc26684a082bb)))) (q (q (q (w 0x120c1ac8705133a 0x2a40ae89311242 0x57628e833b02fa 0x22fc361c0fb0fbd) (w 0x24a239dc9310dbf 0x167445b87d701f6 0x57452b49bd8c86 0x295a0aec33b02fa)) (q (w 0x2cf448249f3817a 0x2cbc4a14a0594be 0x18242ae8a05120e 0x894180860d08a2) (w 0x124421181290446 0x14dc29d875b09b2 0x1c143a9899d0a2e 0x17bc1ac8a570dfe))) (q (q (w 0x27cc2af86770b76 0xcec0be851d02ba 0x22140e68a548253 0x89607d89308447) (w 0x5744f981290e75 0x1b0a094c33b02fa 0x1cea0aec13d098e 0x328c26343018222)) (q (w 0x88c0fa83010fbe 0x255445f815d1296 0x26e4483415d9262 0x57465389bd096e) (w 0x147433b85ef0252 0x241a111c33b02fa 0x12cc25b8919146a 0x7344a180fb0fae))))) (q (q (q (q (w 0x182643e88b71252 0x183649381cd10ed 0x24120f8c1f10f81 0x7c40e687d5096e) (w 0x7c652f8b3d01f6 0x7c443581cd1169 0x2a43048a5f0c1a 0x5741118a5714aa)) (q (w 0xcec33b85ef0252 0x1e5a094c17d0a3a 0x5f419d812917fe 0x9409c81548253) (w 0x18620aec0050052 0x3c41641f188a2 0x88e49d80130012 0xdd2304c31f1661))) (q (q (w 0x7c10b4375834e 0x18cc33549bd843a 0x1f745c987cc940b 0x21d425a8872941f) (w 0x290e25a89209453 0xcb2536cb390ab9 0x17da196c22b0466 0xbf463045f784b2)) (q (w 0x2b3626c8c7a94f7 0x9aa595c0e30949 0x734106426b839a 0x2ce604f81209663) (w 0x1bea59dc0bd0231 0x32e259ccb3901f2 0x2ce259fca8f0906 0xb725afc12101b2)))) (q (q (q (w 0x166c48541fd83fa 0x1a2411189fd096e 0xfe41fa83ef0b7e 0xb721fac95f0b82) (w 0x8340f581cd14fe 0x841d243f98416 0x1706587893a8b7f 0x27f601580a10701)) (q (w 0x3322470c2b511c1 0x120c6234a7f8906 0xd725b7c4f916d3 0x1b9a5c9c33b02ea) (w 0x28625d8c2f305f6 0xd725e3c18f00ae 0x13543294bcb831e 0x2f4602b820c979f))) (q (q (w 0xd7a5eac07b0129 0x136453b4be18582 0x301e0e382ca97ff 0x219437d80591671) (w 0x247202cc1ad01de 0x261426684d9197e 0x16602c87b30512 0x3545af85bf0945)) (q (w 0xc2424188010346 0x227c13586f1123a 0x15fc1f7892d00b2 0x258c2e385590c86) (w 0x166485845106ca 0x12bc2dfc3a91505 0x28dc5e085130e2a 0x127a37dc4510b8e)))))) (q (q (q (q (q (w 0x1bec2668c47074a 0x734135891d0906 0xfd44968015113e 0x256c32080590fb6) (w 0x166c2ca88811216 0x190c2bf83ef0b3a 0x25442ac836512c6 0xbc459040598b82)) (q (w 0xfd62c7895087df 0x190c02c85c1928e 0x1bee05e86a680b3 0x1ece2ae8aa10789) (w 0x190c440859d12a1 0xbfc5f5889e9003 0x164469822f05e2 0x2542117c80103fe))) (q (q (w 0x2206321895b0b2a 0x2476321859b12a1 0x1b6436e87030fc9 0x73400a889e8fcb) (w 0x12dc3f2820d0ab2 0x15c2bf8451031e 0x190c2e082871216 0x247402c88d31002)) (q (w 0x3ec45d45c19102 0x170649685c10fb6 0xfe23f2c2f506bd 0x1c1c36e83570662) (w 0x15fc1178b4f0f1a 0x234c44082870c86 0x22ec4a3880100b2 0x25442cd890b00ae)))) (q (q (q (w 0x29444b188010c86 0x194a02cc5c11276 0xfd402c422f8d52 0x3ec3ed40598c86) (w 0x16649688bb00b2 0x2d3a1facae70db5 0xfc1de43f98e26 0x170638583aa807f)) (q (w 0x1aa61c484d50925 0x72e0e5827d0419 0x14f222dc69b08b5 0x1a6e22583cb080a) (w 0x13c02480010dd5 0x17c430c47db851e 0x220602b83ca9003 0xd5a44fc4770a95))) (q (q (w 0xbe432a48bb850e 0x14f2485c79b11a7 0xcd4372491d89ae 0xd1c1bb492d8672) (w 0x251e01081209277 0x2546341850118c9 0x55a4adc0df15c5 0x11243cd4963804e)) (q (w 0x29ee3578a7a9543 0x1d8202cc05912bd 0x139a3b0c67f0a02 0x195238fc71f0e7a) (w 0x95c0f645cd8b9a 0x39a39ec209041a 0x39e60c81cf0052 0x2dc24afc0510419))))) (q (q (q (q (w 0x2562571c31d0d06 0xc0c2e64ae78c26 0x165c23a83d68b9b 0x2d7e2cb83d69673) (w 0x303e2ea85a30c59 0x15e2608ccd10dc5 0x10a43094c1b83f2 0x9dc371441f883e)) (q (w 0x1354391442984fe 0xbe41614c2f89c6 0xccc19b86e28587 0x1b4e36981ec8667) (w 0x310641485010fc5 0x312e0e181c105b9 0x31862aa858d0acd 0x226444d89891142))) (q (q (w 0x8e602c82389313 0xcaa4c6c0591319 0x164192432b80b2 0x28be02c8a2e864b) (w 0xc7a549c0591525 0x1645a1431f80b2 0x1dee02c877a9687 0x17b25b6c05916d9)) (q (w 0x1645cb45ed80b2 0x28c602c8a30972f 0x2d62004c0590011 0x1641234b5980b2) (w 0x2efe02c8bbe848f 0x4a007c059001d 0x1644e5401380b2 0x23a602c88e89397)))) (q (q (q (w 0x236a151c0590545 0x16456148db80b2 0x293e02c8a4e9587 0x2d4a1b5c05906d5) (w 0x1641744b5380b2 0xc3e02c830e85d3 0x308a3e4c0590f91 0x1644d84c2380b2)) (q (w 0x31a602c8cde9363 0x1d3216fc05905bd 0x164304474d80b2 0x182618d89ce80b3) (w 0x20ea5b6c68b16d9 0xa1c30d4c798012 0x1d9e009876698f7 0x11a422e8c690012))) (q (q (w 0x4c007879098d3 0x3c63c4c8b8012 0xc444d84c798026 0xdcc1a089b09937) (w 0x26c45d74ca386f2 0x2ebe6518311172e 0x1972656c0bd0f89 0x3c3b3465d85fe)) (w 0x7678012 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1026920227352682521),(12,107598382910851807147368453),(13,792726454290980997),(17,7140220300586809573380627290947616),(28,1044962122310688903),(31,1035941177416278159),(35,436900846605934617),(38,72845455265533977341075596),(44,77379554359460933263442077),(54,905323041642455173),(57,1117003217700716560),(60,102762421323924269040902169),(67,389327891109150983242244042177918917541894),(85,2109610787560546446077945300156424),(115,626461740068109465145184551058),(117,10268737566),(120,10330559522981749661704),(133,4612172442925433061408),(135,8265100717857529208985),(146,2453374650066725551208453027053666773846138888),(147,12581075792630986735624),(148,436884902009806879),(153,75564874335441879278280851),(158,1071983720276877513),(160,812122821762973238486863740936),(174,544759510679549850211432243333),(176,7674705809612907577480),(179,118210385412126),(180,1040432131183337631),(204,711654512695975969),(219,99135643833552435346219033),(220,983009019246974761539977084953),(221,4612122914324513988628),(222,954875284611965093),(229,89464348029149190027550728),(231,1139516820879220900),(232,10773348923201055662084),(241,810742502202318980),(242,1026915284316102788),(243,1026919682362613892),(244,1026919682631049348),(246,161631296610310),(248,111225344864159682557190192),(253,77380587593332632860598448),(254,8486358058452854882472),(258,16711983273),(263,77380144799411770892746909),(264,11806208974138261053457),(265,1040455223679312073),(273,1008926177124515936),(274,16644497561),(276,1769972931565568044),(278,1026924081684324520),(279,37782916814591228778291273),(282,131957436063918),(284,102266259734690),(286,1711436584655921197),(288,84930876147055783683063816),(291,77380587498732848208527522),(292,76473745654667421699965096),(307,1139534415213011092),(309,309519165702428380786294431785),(310,131403921899695),(320,1248986025796747394734326425294449235749904430),(328,277330607695589446404865884176),(337,1085473625552068770),(353,1387177408666705956),(356,11363757328497979400212),(367,76473265944715673285705885),(372,77378373745324965554774164),(373,138555311210687),(378,11843206029682604670984),(384,2031769),(389,8781690634858913194150),(391,9445602249538486378641),(399,869298643609600157),(402,851279847053607069),(403,9445872508950931742893),(405,1139514621251829917),(406,864795044384989340),(407,9298023808193663434908),(409,14610298723676822274079),(414,8892371093253386739848),(423,2039913),(425,959372835784401053),(429,1967626490880917485955164131295263),(434,16980582593),(437,65894390187793823386845316),(442,77378373754336014173970577),(445,99136086640987943949901891),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,11953868506667541897220),(454,11953940565911115702276),(465,1139543210634780829),(466,1026932878649892996),(467,70126110207823587592184006),(469,179225630400518),(477,963883583378350214),(478,1035941177416278150),(479,1035945575865442438),(483,103366241173637),(486,1135044011402985664),(499,15053020595190753755202),(501,923326993851793540),(503,57126357171771944827691044),(504,932334193106534532),(506,2292152473388800928553180386721800),(507,986377388634980484),(508,37783101282017120721797168),(509,119860593524899),(513,1711436583582441549),(515,1711436584052170821),(520,4868332964281059952614886513688712),(525,131957302001805),(527,13577312604388730724423),(530,1040453574143418569),(532,14610330271413866733609),(533,1117025213370474697),(537,14966915271),(543,8892371093253319286929),(557,2271892347914856037619194541916176),(574,224305607139334),(588,12544240882069075992596),(589,1715922041267847188),(590,2048763558144980937535400400125972),(596,693301132460930044875759681561),(597,923348437818286213),(607,11806416158963915948064),(611,1117002665260949529),(617,14942340134597927993410),(646,1135030266232471708),(648,37782916796577929780002845),(651,106389051204313617334009887),(653,106389051190798420002734111),(683,15436906723),(687,548888),(688,3837377668280903565332),(690,1049450876786745509),(734,1135037413527748780),(735,99139259521501017833545753),(736,218258293186566),(737,122060220809287),(741,4612194975767178092576),(742,1711436584656052269),(743,2271899778577775274351287710793772),(744,1715930838636208196),(745,307042076661112988414421516332),(755,1135039063399366828),(756,1080994217999302828),(757,1135039063399170220),(758,105015844151461),(763,1648379043718479921),(768,131957436235982),(769,131957436039342),(770,131407076245678),(772,869295345544437908),(774,1026938374059368485),(775,131956831281231),(785,1067478469435760772),(805,1017933926738911410),(806,136905372795073),(814,14020088505352482988085),(816,7674638256168252850309),(840,495449289687171103),(843,1751936540138848260),(844,250090486259217874363265220616),(845,7140220300586809573379527779024904),(846,1787965337157812228),(847,1153027620096827559),(848,1823994134176776196),(849,1842008532686258180),(850,1878051628054650948),(851,229252201357332),(852,102763306808175503287689289),(853,1391671665465532452),(854,869295345343258793),(855,3547445),(856,16712081639),(857,3318031),(861,3449113),(863,3514649),(864,3547417),(865,136353871749144),(866,3514653),(867,3579051200253008257049),(868,3383583),(869,3547423),(870,3252517),(872,3252519),(873,224853215207430),(875,3449129),(876,3481897),(877,106389641527147772021833753),(878,3547433),(879,16644759576),(880,14499618272979467206722),(881,1783483730447679532),(882,1819512527466643500),(883,1842030525603495980),(884,2271892346101135253292025345753104),(887,154485410668564),(888,4612194980714644938793),(889,8117436686676624883865),(890,235299515310100),(891,209460522156052),(892,14610298741271156064322),(893,1878047777884643353),(899,3547457),(900,3252549),(901,3252551),(903,3252585),(904,3318087),(905,1715907196317302832),(907,3023177),(908,3481929),(909,2695465),(911,2515281263158786803703400460992540),(912,14942340130748496445506),(913,14610298737421724516418),(914,3318097),(915,3318109),(916,111225787599526599590420497),(917,8412674679794329354372),(918,80273342496875),(919,1878051628054650900),(920,12138412504199987634217),(922,3514709),(924,756685010740740136),(925,2031640),(926,89471357805394803795492870),(927,1026900988382969956),(929,900800198816596040),(934,1013429776952729733),(935,72845455265533976401526924),(937,3416421),(938,3449189),(939,3481957),(941,12986944728738331992096),(942,864771401797632064),(944,76473450434678256271859860),(945,1837530228068040750),(946,227056533880894),(947,1135026966690889852),(949,194071185047614),(952,3481969),(953,16711999717),(956,1080944183911415920),(957,77380144655277888233537695),(958,963859390498128004),(959,100065357119620),(960,4058707070319363227680),(961,154489773064252),(962,2531609),(967,1139547059999326365),(968,126453636186244),(969,12876304794493026664514),(973,262470492037476332793191841836),(980,1080983771162443888),(985,267426484283590783378655854660),(990,9482513769128321556613),(996,9335065917328345809041),(997,684627416702812184),(1005,152458630924802334858062705820768063848457),(1010,217897094172621145327458746376),(1016,117657543164036),(1024,13577312602188096856112),(1028,26598766387497142648471569),(1033,855784546461147305),(1034,711649014467035166),(1045,5132046386948918436923737523142832),(1046,1008886589873487968),(1047,1026937826452086931),(1049,9150490364358582894632),(1050,240188780625111979652970348552),(1051,9334921796642577686697),(1053,810728206269186100),(1054,1387164214124421140),(1055,123314344747336099095494722),(1057,900803498021822473),(1059,594282856124500891624589729940),(1061,5192923328738667914020240177209492),(1063,1153060607526084765),(1064,26598766387500991408971784),(1065,1139547611097202752),(1067,140754200436905),(1069,107598382910851808959569961),(1070,20771479603946580280266979521916567577),(1072,7859209291242790887558),(1074,815239503753126021),(1080,1134992872366907445),(1088,812120101089506725772176728089),(1095,8892362091552025682056),(1103,8302034753246343725201),(1109,8412530547011919970441),(1117,11806425149670295044137),(1121,1878056573977665577),(1129,1711436585125765173),(1132,564558693400977921058842935454),(1133,68009936612167476147945634),(1134,136354073264332),(1135,176475643224084),(1136,68916630855267512113897604),(1137,136351724019844),(1139,77380587633869427754893516),(1140,8412697195593711812805),(1141,14905446628855839596585),(1143,959366238378991749),(1144,17614238560735380151456110419145769004),(1145,810733703222796349),(1146,106390084249006641368006681),(1147,9445818456959444811983),(1149,136349240836228),(1150,7859263343234412232836),(1157,517249969098023311461261407400700556984364),(1166,106389051190801168849281056),(1174,1819512527936544812),(1181,9445602261084499345567),(1187,887297097791078533),(1192,1139540463197888669),(1197,1031445275242373253),(1199,89464347790445215033270289),(1201,66498188942734347585355909),(1205,2892057),(1206,15385147560759407583300),(1207,846776247090651269),(1208,139104932995303),(1209,136905372541121),(1210,1387155418501259289),(1211,8781695141208258961583),(1212,3416445),(1213,3121505),(1214,136353871552644),(1215,37782916796577930048897056),(1216,3383679),(1217,959382182841196677),(1218,37783101313563760603562032),(1219,1387141674135953433),(1220,7231934393004308856884),(1221,1157562001754161216),(1222,869299742987010207),(1223,3121473),(1224,33249039131139350811099168),(1225,3121461),(1226,3416405),(1227,2892117),(1228,8560329705973257527465),(1229,8560329705974398525606),(1230,3514721),(1231,11843246596168339816480),(1232,2629941),(1233,77380144830940816776732848),(1234,3247009800328159985684),(1235,12581116358017210253344),(1236,990909030104408265),(1237,279804976653788186213557207060),(1238,140754200436937),(1239,84628054184646193696636945),(1240,869296994543542434),(1241,959379434061930644),(1242,9335178522163913654413),(1243,819739254820864052),(1244,16711753897),(1245,9445872508951536042172),(1246,1044931881915957381),(1247,103366241001619),(1248,117110606307475),(1249,7933005284632488460420),(1250,1878049428829929492),(1251,120960709206164),(1252,1441187618913247257),(1253,68916815457832183499653268),(1254,1139527817807241364),(1255,103366375415956),(1256,131957435981998),(1257,3416373),(1258,9445872508950931939516),(1259,9445872508949925167261),(1260,1481732658064203784),(1261,2793781),(1262,1139511323186667668),(1263,8892375584755768656008),(1264,9335178524913900683425),(1265,1153060607593250925),(1266,1139534415481462938),(1267,9445872500154973159629),(1268,72846562326919316090921136),(1269,869294244422164616),(1270,8892235973167320187016),(1271,9445872482559699689625),(1272,209460992057364),(1273,25692072022796618007052313),(1274,563000534513197076),(1275,563003283292266521),(1276,116010624778388),(1277,4612100382582011887636),(1278,7342691439533838475398),(1279,1711436584387518493),(1280,84122571907081),(1281,106389051217826614903808017),(1282,1153060608667254963),(1283,15348200035464847687728),(1284,7822320306140880773172),(1285,954873084379930713),(1286,7822320290747717984280),(1287,8855337958878606925848),(1288,959366236432547868),(1289,6752265019837465567272),(1290,10367484548974702526484),(1291,4612100385331395133472),(1292,257511175503540295367743766536),(1293,8560320698775009566884),(1294,16712081601),(1295,711652310518341665),(1296,1441205211434975263),(1297,3449161),(1298,9445746397715132653728),(1299,3995892212767469942516154976436232),(1300,7822320299543273734169),(1301,1715907196182986784),(1302,16980582641),(1303,76171182117838041390874820),(1304,1139514621721690274),(1305,10957874945921974403120),(1306,1031442526463664276),(1307,37782916796577930048897104),(1308,37782510954696409776357408),(1309,37782510945687010961489952),(1310,100617461989524),(1311,968389382498754719),(1312,1139531116677685405),(1313,1117009261793714201),(1314,89464348029142593159110694),(1315,227807566732794247322431291400),(1316,1139511323186667653),(1317,1139534965237235890),(1318,309517654397557393561750044704),(1319,77380144655275139454468253),(1320,16980582625),(1321,968373986114289796),(1322,2398355985748044578848),(1323,2398355985748044546068),(1324,106389641527147772022104089),(1325,176480005750844),(1326,15975276702193544232968),(1327,136905171460325),(1328,106389641527148872540094481),(1329,12544240884268300673097),(1330,810733700538114069),(1331,187475122028636),(1332,4612172457770585071636),(1333,154484940767252),(1334,267426484283590779530163814408),(1335,812119194395110487953636663321),(1336,8855464086055177527368),(1337,117658348167263),(1338,8412616116498780954676),(1339,4612100396326712680473),(1340,1026930678417760325),(1341,1950105372258115613),(1342,103366375415972),(1343,1139534415213011140),(1344,2292152473993263838381386768842760),(1345,99136086609449551411879961),(1346,66497856896837421320347788),(1347,12544200349672429494297),(1348,1031427681043259565),(1349,2109610786955935926285395390889992),(1350,15385039467768931754009),(1351,122060220833927),(1352,1080989261941514281),(1353,869298644079460514),(1354,9335178533710866424028),(1355,959382182505652371),(1356,3023201),(1357,9445872513900143747292),(1358,812122821652252239999162458182),(1359,10330793722806957973524),(1360,17614238560735380151424580822902341649),(1361,89464680070542517336350758),(1362,1067469673342738564),(1363,1031430430090764457),(1364,103366375415941),(1365,99517749108884),(1366,1387155418031357977),(1367,139104932995304),(1368,2695449),(1369,2292152472179321693110489315483668),(1370,18777394181735045063180685702429089812),(1371,100617461145637),(1372,66497856775238581375606917),(1373,1265547233580154912),(1374,756683907134595081),(1375,240188176162202172338382995464),(1376,1531332181107580948),(1377,9335137974922383736992),(1378,8560226109437932347527),(1379,1337617469988347912),(1380,3394597273061157969940),(1381,1265562078732263444),(1382,871547570167862407739535269919),(1383,2629913),(1384,1445703861045239828),(1385,26598766387500991408971796),(1386,9224227824150620070042),(1387,8560320698775009263749),(1388,1445703861045239816),(1389,10330573038179483648025),(1390,89464237222577360865640456),(1391,66497856775239681491239059),(1392,62870636653085369849487502),(1393,76472970819353782246613160),(1394,959367338091905157),(1395,111230030337156604477898832),(1396,9335174030109158318237),(1397,100066162122847),(1398,37782510945687009619083295),(1399,1711436585461653596),(1400,1711436585461260333),(1401,11806208974137992675345),(1402,7084252354570109820981),(1403,76169411045732989051043988),(1404,1044961022799618212),(1405,120960573808661),(1406,574474002033391393989526339718),(1407,118211795779732),(1408,11806479192864883712025),(1409,2292130184724220264900957787332628),(1410,89464347903039054343880729),(1411,12617949347),(1412,954848893111279748),(1413,1153060604975915181),(1414,106389641527145573804253216),(1415,16711950529),(1416,136905372795105),(1417,136905372786913),(1418,30527775292244086824968224),(1419,105565935476894),(1420,1121523316177813670),(1421,117658348617861),(1422,26599504284276740992434184),(1423,26599504284276191505096712),(1424,37783101282028116576272420),(1425,9298023809294114586780),(1426,623979815286653655155748282501),(1427,1013428127752904902),(1428,123709756727494),(1429,8117526774614708363397),(1430,27808540860917006089748488),(1431,16711983305),(1432,89464348029142593159110664),(1433,9445872508951535780027),(1434,1116996073963298950),(1435,136905372737737),(1436,8892371098750475092164),(1437,10330573044777358663688),(1438,16711999689),(1439,8486502191235465855176),(1440,815249399827603589),(1441,77378373722804218773110941),(1442,9445872500153832251552),(1443,9445746393866909114528),(1444,9445818456958974943392),(1445,9445746390018416705693),(1446,9445746396066401747101),(1447,1711436585461653564),(1448,140754200436967),(1449,58337681405932862709162129),(1450,68915450241121649203290260),(1451,1040435979809603759),(1452,77378373745326065200660625),(1453,103366240837765),(1454,14056855885013754445856),(1455,8892371089404626256068),(1456,959382182505652377),(1457,8560320698771720708229),(1458,812122821762932697843544236040),(1459,968391031027835033),(1460,120960709206149),(1461,812120101089506725772176728081),(1462,72846082535909922618753184),(1463,1139534415213011077),(1464,77380587534779238151790760),(1465,963849492678189097),(1466,614083246923103757624075853969),(1467,1031423832416747653),(1468,9335174015816044093588),(1469,8560329696077853819015),(1470,99515734925349),(1471,1080943079768596521),(1472,564567155771003225575670390932),(1473,9482639885309171630216),(1474,279807093712985176152765308945),(1475,72846082459336082153635976),(1476,66497856797758229383905413),(1477,8855301943827497287845),(1478,70126110207819738898301060),(1479,240186966941018479197985865736),(1480,104465887043719),(1481,1441187618107940889),(1482,1139534415078768788),(1483,1139516821281816738),(1484,1071984270167023814),(1485,959382179284066437),(1486,8855301925678172479529),(1487,1135007172125007933),(1488,1135033560404074557),(1489,9298059818841827450941),(1490,77380587570812985120686244),(1491,9298185943824139460677),(1492,125355601207437),(1493,2292184663456931934276724996833312),(1494,62871559003799854209179781),(1495,77380587377132908953485472),(1496,15089914069593136472110),(1497,1117009262330716185),(1498,136353871044703),(1499,136353871749150),(1500,257518126310462718574569136136),(1501,7047444454062500708488),(1502,1049447026616762533),(1503,869296994543485073),(1504,1878060425221546020),(1505,1135025315879354492),(1506,1044949476249747589),(1507,2109610781212689651809977171755033),(1508,11806425149670160670752),(1509,11806353092076257017881),(1510,87971199090823),(1511,1711436585126027349),(1512,89464347903039054343864345),(1513,16644759582),(1514,62870046285209169761992837),(1515,1117018059497611305),(1516,12986944727089064615968),(1517,10330573044775949377555),(1518,1589821251902939156),(1519,29319919527920164816551956),(1520,96716463884617087231197205),(1521,114859759342597481028755488),(1522,8412530547011919970436),(1523,1153060607593251003),(1524,1117010917369323583),(1525,8412562074958963245224),(1526,136353871896775),(1527,1117010917369585759),(1528,140754200436965),(1529,990910129817165981),(1530,52896666541324006669254792),(1531,1139527817807634633),(1532,990909030104211589),(1533,136353871749252),(1534,1117015317564457119),(1535,4612122914324849532953),(1536,1711436584052072507),(1537,981897982156210240),(1538,7859128219301800099880),(1539,1387199398966370324),(1540,139104932995301),(1541,8560329699926614810820),(1542,7121289989798958989471),(1543,77380587593330982452273328),(1544,3910970977696532979718),(1545,106390084249003342833516576),(1546,120960709206212),(1547,812122821762932697843544301585),(1548,1139516820879220884),(1549,8560329705973257527431),(1550,8781695141208057897161),(1551,990910129817288852),(1552,57124991896516264173182984),(1553,7121303503347090104497),(1554,9445872506202488479932),(1555,1441220604597854240),(1556,108312969494662),(1557,84628054328766330044620820),(1558,4612100385331193577503),(1559,119688268305299409180672066),(1560,12986944727638819995679),(1561,990910129816248341),(1562,76170185763930494244798588),(1563,10367538570177045364744),(1564,2109588490735310581555671108583432),(1565,65893578449967793822720146),(1566,11806208967541325561887),(1567,1031423832416821381),(1568,8302030215556687446044),(1569,4612194980714980483113),(1570,27808540860936797768851464),(1571,120960574963845),(1572,29319919527920161259724808),(1573,12752183459),(1574,119861130412236),(1575,9445602263833748308143),(1576,2109610787560398836092709978243080),(1577,27808540860936797768851476),(1578,436895897662758937),(1579,12544222866020157857817),(1580,9445818456959444811977),(1581,990909029500035205),(1582,76473450434700800018350225),(1583,8302025743298712903840),(1584,1085497268072390852),(1585,70126147164355531113824388),(1586,9445872506202152771741),(1587,9445872513898734166173),(1588,9298172442926567202940),(1589,1031441426750709908),(1590,9335178530960543547549),(1591,238048294379540),(1592,9445746397715132317841),(1593,1607840595865575444),(1594,140754200355017),(1595,117112082899092),(1596,981897982156111924),(1597,111225344855152482161532969),(1598,140754200355045),(1599,122060220809351),(1600,9335137996365948010660),(1601,574473397570472581674774593668),(1602,9445746397716004724893),(1603,9335137999112780685444),(1604,10330573038178879610897),(1605,126458468614348),(1606,1139528917520589001),(1607,1139527817807241369),(1608,1139528917520195737),(1609,8892375592454497796232),(1610,106389051217826615440695321),(1611,9335178518314481852525),(1612,1013427028240867476),(1613,9334921799940844101794),(1614,120960574455955),(1615,1031441426146336915),(1616,8781695141207319584934),(1617,77378373745326065670439072),(1618,1135039063399170237),(1619,16711999657),(1620,2695489),(1621,111225344864159681416273961),(1622,819738700769828885),(1623,990910129816969369),(1624,62871706577752443885592712),(1625,72845344589573134576918664),(1626,8892362086054467592393),(1627,11806353092076257116189),(1632,1031445275377049801),(1633,1062977070777917636),(1634,70126147096801536703266948),(1635,8892375602350102446216),(1636,1139534415078768836),(1637,959366238378950809),(1638,1008928925903593630),(1639,16712081637),(1640,218256145440774),(1642,9334867750697129189524),(1644,37782916796577929780437024),(1645,959367338091905181),(1646,981897982155882520),(1656,1031423832416788613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687977,get4 s2687977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e617982fb0dc9 0x32ee3ee80bd1141 0x29943dc80c10f85 0x32fe05e87d4997b) (w 0x19c403e807f0bd1 0x171c2b14cd382ae 0x1f4096823899af 0x337e195815702a2)) (q (w 0xd2e1a6834b0471 0x334a49dcc9b1275 0xb4416b863303b2 0x3743e54c9b8652) (w 0x8e2669c7b90196 0x18cc4da4ce18682 0xb4464d81d3010a 0x2164b782d702ae))) (q (q (w 0x219a0e9c09f1075 0x328a4b7c1bf039e 0x67e341819f1276 0x2a9c2d589b1043d) (w 0xd1467041d983b2 0x3f4081882c9277 0x2bc05d86a2905b 0x19fc231854e8d47)) (q (w 0x26d63458a4e8a9f 0xc7a527c5f30c29 0x2a9e6518b430526 0x326e0df8a3d1061) (w 0x328e08180fd11f5 0x15da57ecafd0af1 0x2dc3ef4ce193a2 0x2a6430c4ce3900a)))) (q (q (q (w 0x1fe405b87d28c33 0xad43568a9299cb 0x339e2ce863e8d5b 0x2372674c5fb0aed) (w 0x11c446e4ceb89de 0x4c411c4ced88ca 0x33ce2fe862899df 0x269e5318451134d)) (q (w 0x8e267ac6db121d 0x69c1b74cf78bc2 0x15ac552856899f3 0x136c0c489a699f7) (w 0x33f63838776934f 0x2a924cbc99714c5 0x2a962b585690056 0x4a67fc4d91591))) (q (q (w 0xd72680c4ef09fe 0x108c30a4cfd99fa 0x90408d4d038c36 0x32162808c848483) (w 0x33aa553c1ab154d 0xe442b74ceb89fe 0x9ec5274d058bae 0xf8421683be949f)) (q (w 0x31bc39b4d0787ba 0x342623488dc98df 0xe02685c6b90231 0x17c43cd4d0d8086) (w 0x138c26a879a9a1f 0x63422b853c9a23 0x345623785529a27 0x53a68bc46b0c59))))) (q (q (q (q (w 0x13f446e4d19825e 0x24ec1b84d1b89da 0x347e15485db1a3b 0x91a690ca51126d) (w 0x171442d4d2384c2 0x265e4cb85349a4b 0x26ba5b5c45316d5 0x29844b58d27831a)) (q (w 0x1b442144a61831a 0x2efa368c73d041a 0x66c5ac83770622 0x30dc08c473d868e) (w 0x34a6357883c986f 0x34ae16e869f03f9 0x8e2696c5a70c79 0x17cc3cd4d2f8bfe))) (q (q (w 0x252c2c089649a63 0xe640f0856a9a67 0x25de13289769a6b 0x24ea69bcce10af1) (w 0x11d46074837906e 0x1e163c282ca981f 0x19ba599cb330545 0x176c11c4d3989ea)) (q (w 0x191c27a86709a77 0x17141d487b289eb 0x98c15847b38882 0x30e2131c09d012a) (w 0x343a69ec0510316 0x1bfc1ab4d0f8be6 0x192467b4d3f9186 0x63c02b883499ef)))) (q (q (q (w 0x2ace0c78ab29a83 0x19ca473c40f11cd 0x33de195866f19ee 0x31ea473c8e70cd5) (w 0x6043f24d438b8a 0x9ec65c47e580ae 0x1c6e38d81409a8b 0xcca6a3c50119ed)) (q (w 0x26aa199c33719a2 0x34455c43378302 0x2ae615a8cf09357 0x7ea668c5a31a09) (w 0x19fc60741fb8cfe 0xd861b08c22981f 0x26d24c4c64f1311 0x1a0468f49b58356))) (q (q (w 0x20ae607882a9847 0x33fa042c3290109 0x160442e4c0f8966 0x33c619489be90bb) (w 0x34ea67fc58712a5 0x341633786730c92 0x14c08e4d1f8656 0x11740044d3b8316)) (q (w 0x60408b4d4988d2 0x1440c588509a97 0x353602283da90a3 0x1f9e3df80b70fcd) (w 0x1e0238dc71b0419 0x9ec3734d4f8be6 0x334c4ee4d518506 0x2f9c11c49dd8f72)))))) (q (q (q (q (q (w 0x241c24be79462 0x19ba6a9c00f0026 0x274c41e4d558c5e 0x24b46a786e49aaf) (w 0x351417982fb0dcb 0x1b3c01881ec9a9f 0xbcc17d825b0452 0x7b630c853a8063)) (q (w 0x186606684871399 0x45a367cd570d71 0x61c3dc4d5992d6 0x1cf41b987990646) (w 0x61e0b687bf068e 0x1ee43cc832316b1 0x61c3dd817102f6 0x31920bdc7bf02da))) (q (q (w 0x114441a41878a0e 0xa4253473d80ae 0x35761d08ad71ab7 0x8e26afcd571295) (w 0x35141ae4d6183ee 0x55a6a2c92d06b2 0x2526b1c07b01be 0x58e09781630e9a)) (q (w 0x1d361b98d2306f1 0x85c4de824d03d1 0x13c428188dc9a47 0x98613082389acb) (w 0x339a6b3c2f11391 0xa0c4964ce78cfa 0xe141c089988507 0x1ec0cb81629333)))) (q (q (q (w 0xd64141835e82c7 0xa0c1108cb88507 0xa0e35082219a8a 0x23ea56fc0cd15bd) (w 0x338458c4d45819a 0xb2c11d835e9633 0x16446af423b85f6 0x35a62ff857c99c3)) (q (w 0xdfa62ec1a918b9 0xe6c1fd800f0026 0xe0c2524d6b8742 0x3c00488e90026) (w 0x7dc68f48e987f6 0x24b45e54d6d8382 0x35c60d5874c9adf 0x35c26b9c1eb1609))) (q (q (w 0x8326b8c3230d06 0x160c4824be197c2 0x23aa548ca91121a 0x35d61af8359066a) (w 0x2f8638386dd17c1 0x35de01380210129 0x157c34b86b50189 0x1a5e0c98cde818b)) (q (w 0x1ad6143828b0f3d 0x3a66fc0890129 0x1d8a6bcc40b0862 0xe9466447638dce) (w 0x168c6618c6a9993 0x127a661c5d5072a 0x7426bdc4f1090a 0x1d44f64017802e))))) (q (q (q (q (w 0x27b631c82dc83a3 0x243a6bec2a906e1 0x188a6bfc7b700a6 0x9143144623800a) (w 0x95c1484d818bb6 0x2d43c2811c8523 0x141c633478585fa 0xf264ec83c898cf)) (q (w 0xad40e783c703c9 0x2e5c68249d9863a 0x70c18e82ce9a0b 0x311c66442cf837e) (w 0x11742a44cc989f2 0x361604f80e49b07 0x357e6af8ae31145 0x1e1261dcc3b02a9))) (q (q (w 0x8323c2c181039a 0xe0a6c3cb7f1086 0x33fc4834d8987f6 0xc9e1938be699ff) (w 0x1f5a5f3c299172d 0x14f26c5c7fd0306 0xd7226fc44b09be 0x8e26c6c33904ea)) (q (w 0x9141584d8f8536 0x36460fc82dc8563 0x13a2583cb071061 0x74442047938f26) (w 0x16ec57341d18382 0xe541ed4ae78b72 0x1a046be45ab8b56 0x78a41bc31d106e)))) (q (q (q (w 0xec1eb4025804a 0xd8c409403b87c2 0x1f2a409c639172e 0x11ac0044d7d81c6) (w 0x6a444f4d9388be 0x257e144895e913f 0x19c256ac34115a9 0x8cc1934415882a)) (q (w 0xe842b64237846e 0x1a0446b432783c2 0x156c10646718cf2 0x1144143814118f6) (w 0x156e3b887190db2 0x6246cac2fd1629 0xec42cf85789b2f 0x25642288ae69b33))) (q (q (w 0x366e17f810a95cf 0x1582534c4d914d1 0x15860e685850712 0x2dda6cecb2f0029) (w 0x2f8408e4d9f81c6 0x120c2574da18d82 0x36962ce894e9b47 0x27326d3c0fb1171)) (q (w 0x19044ae4da98906 0x36ac33d895c9b57 0x2e662fc8b989b57 0xbc455482ff1139) (w 0xcec0ba810a9b5b 0x25842dc8dad1b5f 0x36b458788d09b5b 0x1cb26d6c1071046))))))) (q (q (q (q (q (q (w 0x4046d68db18212 0x36c60808db09b5b 0x25726d9c1071045 0x24ac6d387d91b5a) (w 0x366a6d5cdab1172 0x27226cdc1750676 0x1e5c38386c10952 0x73c468833b0cee)) (q (w 0x208c0f081770a3a 0xad42dd81071b62 0x12a649c87d9096e 0x246c3ff838918a9) (w 0xad46d888ef1492 0x12a44a2801510fe 0x12a63ec892b1272 0x5dc28e8cd91235))) (q (q (w 0x41c6d8882311de 0x24ac2dc801510fe 0x2caa477c4b7056a 0x246c26684830742) (w 0x5dc28e8cd912fe 0x16e40838db11046 0x12dc254896111de 0x12a63ec892b1272)) (q (w 0x25746ce89b910fd 0x24e43ec84a91212 0x13340bb8c488953 0x41c2898c471046) (w 0x40408484af0e5a 0x30244ac472d8906 0x5dc66c873d12c2 0x12dc2dc81071046)))) (q (q (q (w 0x15844a2895d10fe 0x208e44e887f017a 0x208c477c51d1b65 0x21fc02b872d1236) (w 0x3694321472d896e 0x36ca396c95d0e5a 0x2a044ac482382ee 0x12dc43f824900ae)) (q (w 0x2a0c4b889588493 0x14dc3a4894f1446 0x81443f8249099a 0x253a124c3a9096e) (w 0x127c066837f0772 0x1ffc24189c7188e 0x336427084cd1236 0x9244b087ff92fe))) (q (q (w 0x92625b88590b72 0x1ffe42c85b90ffd 0x160429d8a9915cd 0x253c4b8895908a2) (w 0x9244a287ff12c2 0x208c48484b711de 0x9264ae89090e5a 0x1cb625980bd022d)) (q (w 0x25741248b3d129d 0x1f646d589390952 0x12a645c892b1b4e 0x259a3ecc59b0ae9) (w 0x18523ffc9410d0a 0x158a411c5c70b06 0x51409a48598b06 0x19bc0af80a305ca))))) (q (q (q (q (w 0x187c55740a393ca 0x34b4473414588fe 0xfb41f9814508ea 0x51632384ed0cd6) (w 0x13b42a686470145 0x51623d81448147 0x5142f48c7d1251 0x24c4337866b049e)) (q (w 0x152432383ed0146 0x5d43ce40a389da 0x148405141458316 0x19ca0afc6830147) (w 0x24c2172c5db0642 0x4720afca5102be 0x187e0bf85e98dde 0xb72335c9b106e1))) (q (q (w 0x2ccc159869f8d3e 0x1a0c0ef893b06e2 0x1f240e782b5063a 0x39a159c64f12de) (w 0x294449846ef8202 0x239e1d684ae90ff 0x19cc5d283210049 0x11a41c885df083a)) (q (w 0x148c6c140258d06 0x24c45b78bfa91df 0x2944490490994a2 0x290c48749099212) (w 0xaec16c866a9237 0xdc417789b085b3 0x18ec2b8855685df 0x1bc48d4557895e)))) (q (q (q (w 0x1142ab8383165a 0x17841268217042a 0xbbc49d836705b6 0x19b44f0866f099a) (w 0x2ebc0b68a51091a 0x57c0cf8aa7026e 0x4de34182d90212 0xe040ea801b04a5)) (q (w 0x18c42a08663095e 0xf4c216847e8037 0x2d9216cc4af0a92 0x1edc4b2890f0712) (w 0x45435e87191296 0x237429182d885df 0x17941268d23042a 0x6c3398d050bc2))) (q (q (w 0xdc41a2893b05b6 0x4dc31886491362 0x2ebc3e48a5102be 0x4243418aa714ca) (w 0x10d4138401b8202 0x12bc1c08009086e 0x2209bc4fd0a82 0x12bc2a4842d081e)) (q (w 0xd9e246891a85b3 0x36641b38d7f05dd 0x9c42ec85df0c02 0xb6429180910012) (w 0x23ec52889bd0afe 0x4dc532816d14a2 0xb7431b8137140a 0xda45cb881303de)))))) (q (q (q (q (q (w 0x404084801b06c6 0x67c5d787c90dde 0x12340af8683154e 0x6e52888631212) (w 0x1f7a048c4350c51 0x24a200dca510036 0x6e00d893119ce 0x1d3209bc6ab1079)) (q (w 0x5b40b9817f1882 0x2e5c1a386830c9e 0x28409c419f868a 0x211c12880a182a6) (w 0x25440d58d471a3e 0x9465cb86830a02 0x1a0c33985e11abd 0x9c61a28b971276))) (q (q (w 0x252c0e78d571145 0x239a16cc5e1049a 0x71c16342ef8a46 0x252c159856d1146) (w 0x18c4177890f0712 0xe1c16c866d0c5e 0x9c42668d1b148e 0x338c08e86b913a6)) (q (w 0x1a0c0cf864104a2 0x21fc00d890902be 0x2e5c49d8341068e 0x2cb20cfc051068a) (w 0x1334280880502fe 0x91a0bfc0bd00a2 0x19bc1b886330d3e 0x9c6028861e84a3)))) (q (q (q (w 0xbc4138831d1145 0x35c44028ce304a2 0x67c52889090d06 0x2764585837084a3) (w 0x5fc451831d0566 0x6c484868304a2 0x5fe52887b7033e 0x154a0cfc0bd0ac1)) (q (w 0x57c67681b10d06 0x946528886302fe 0x33b41288b471a35 0x57c341817f0362) (w 0x5fe43f8a5110c6 0x44c35c8ce112a9 0x2f1445187b700a2 0xe0c073816d0362))) (q (q (w 0xbbc08481010aa2 0x338c291845d075a 0x123434185011a36 0x22140bf836710c6) (w 0x242443f8a510036 0x355c35c811281cf 0xafc05e80251296 0x6c43db805102da)) (q (w 0x39c47788dd168a 0x24241b3868302be 0x294400d888502fe 0xacc571402590fe) (w 0x6c07380251146 0x2f141c1401b94a2 0xeb417781090202 0x6c3ef402588ba))))) (q (q (q (q (w 0x7046b0401b94a2 0x21ca073c5550afa 0x28920afcabd1086 0xdac59c417f8a46) (w 0x243d48c8b06fe 0x892128c00f0026 0x12ba00dc01b14a2 0x6c45f42258c6a)) (q (w 0xace341864104e3 0xb1e1c08383095d 0x19da16cc52318e1 0xdfa1b1c5190be2) (w 0x19ca1e9c1090202 0x163c2ba440f8d2a 0xc844c645418aaa 0x192418881328643))) (q (q (w 0x35ac27b849e8267 0x9e413d86e88623 0x15c631c84ae8aaf 0x4a22f0c6850c81) (w 0xc2437845e585fa 0x19ae07d89128c3f 0xa8a336c2ff0251 0xbfc1ab466f8576)) (q (w 0xdcc1b08b428d07 0x2bca34fc1ab0636 0x7142bc46ab8316 0x168463146e98382) (w 0x7140e0857c8ddf 0x1f2607d877e8f53 0x204e00680070022 0xa1c39c48479092)))) (q (q (q (w 0x239e2c78b1890ff 0x2bf23dfc8470f7d 0x211e0e281c1001a 0x23be0e281bf0ad1) (w 0x286a484c5df0ad9 0x246e0e281bf0b46 0x170a495c99313fd 0x10b41de45c38a26)) (q (w 0x20c418e8b06928b 0xbc417f8b0692a3 0x7140df8af892b3 0x25be67e81f092c3) (w 0xa1c5418ca906b9 0x134c49649b1831e 0x21fe43f896e937b 0x3400880070f21))) (q (q (w 0xea44d8873893b3 0x442bb857d0b3a 0x7140e0800d000e 0x167443f49b18f7e) (w 0x3400380110afe 0x1ba243fc7bf031e 0x26c42f7887f13a2 0x218c118860713b2)) (q (w 0x1dfc083880a90ff 0x3400380110676 0x4400387f11017 0x1ce243fc87f001a) (w 0x1ea42ce83a91506 0x19dc2f788550aee 0x1d143a489811446 0x204c3e581770a76)))))))) (q (q (q (q (q (q (q (w 0xcc422881c50382 0x312c1a388150a3a 0x1dfc431887f1072 0x2124008800d000e) (w 0x1ea425b87be8f53 0x21542cd8d368f53 0x23ec11881c50382 0x3400380110c0e)) (q (w 0x20c23d4c7a91082 0x2a405e87e719aa 0x1f9e08881bf0386 0x204e0c782871871) (w 0x20e63d48b0f1099 0x34da420c4fb094d 0x8c40e281c10c0e 0xe2425a8a6c90ff))) (q (q (w 0xc1416a8a11108a 0x1d740df81c305e2 0x15c00680070022 0x20c440583f90f7e) (w 0x1d7414385c71886 0x3400380111072 0x70c52888668387 0x166c3a1857f0752)) (q (w 0x1cfc43f859d0e72 0x8c43d4884d11ce 0x4430381c1038a 0x2b220e1c00d000e) (w 0x13340b684b50fce 0x368c2a48551108a 0x8c430182350a46 0x7142be87bf0cf6)))) (q (q (q (w 0x202c1ab42358382 0x208c3bb870712b2 0x15f42f7823510ce 0x1d0c39c82870386) (w 0x1cfc43f859b0b3a 0x7140e0860711ce 0x1d743d4884d0462 0x3400380111072)) (q (w 0x1c00887911092 0x13ac2a641c3801a 0x62c1af41c58a42 0x62c4d742318516) (w 0xfe627d8bf2846b 0x1c00681c311f5 0x1494257400d8022 0xe0c1c08175102a))) (q (q (w 0x1f2466e41c3801a 0xfc41fb81c30a9b 0x33720e1c00d07d6 0x88c0c7817d01d6) (w 0xfac1f883f70386 0x14ac16340eb801a 0x1d0c5488d728387 0x1b5c3ec85410afa)) (q (w 0x1e0438087910bde 0xe14303828706ba 0x26622a0c00d0702 0x150439c87910b3a) (w 0x205419d84af0a26 0x3ac00683830702 0x153447d877f020e 0x341fb83f107d6))))) (q (q (q (q (w 0x2bc05d86a081d7 0x15d413486028177 0x15c59d45418af2 0xfdc08381c28a9b) (w 0x70e296800d07e2 0x300c0e18b0f0445 0xfac1fb83f101d6 0x70e47d877f001a)) (q (w 0x3132111c4fb093d 0xfac1f883f70386 0xb0432a4551801a 0x1d4c4bc84990ac6) (w 0x31fa2cec389132a 0x104c20a473f8a42 0x36425144158c5e 0x3b407b87f08e87))) (q (q (w 0x1dfe06d82d08ebb 0x2f223d4c05d19bd 0x60432c87d9931e 0x159425147e7860a) (w 0x202e16b856598ee 0x2e6240acac70419 0xb46ad4839876e 0x21fe1ca8cc4908b)) (q (w 0xc7a473c68717e1 0x21fc6354959852e 0x7c5c1884490ff 0xa1c341499981b2) (w 0xb401484a28d07 0x12408d49af8906 0x15c5638adc9363 0x1414279800893a3)))) (q (q (q (w 0x27861db8b2693b3 0x211427b84eb0011 0x28164c6836e93cb 0xb22508c4f71a29) (w 0x131409c42c9816a 0x13162438a968273 0x14f429b842108b1 0xc140c2835e8843)) (q (w 0x118c3428548830b 0x289625b8ada88b3 0x1d0a536c5271ad5 0x13cc2504743872e) (w 0x210606a88409503 0x2a5e24380cf0941 0x311c2518547128d 0x128401088fc928f))) (q (q (w 0x13ec4208bcd0242 0x3ec4994841834a 0x2a6652888fd9182 0xf5405285651995) (w 0x151c5e6812106fe 0x129a052c4a116c2 0x332c5e68bbd0a8e 0x18e424383831556)) (q (w 0x27e44a340a5814a 0x1902052c0a51332 0x23ac61e43d59316 0x112c22187210f36) (w 0x30045f1853d0a2e 0x1b044bc87050ea2 0x289426c86b90d7e 0xfcc2874947831e)))))) (q (q (q (q (q (w 0x12cc609499987d2 0x12062178480954f 0xdae1b583ad0011 0x14ec563c96b1449) (w 0x2b8e2758c7895b7 0x2252573c7731135 0x2222579c88901f6 0xcec50b4af981f6)) (q (w 0x2bf6589889a942f 0x2c1e321859b1135 0x285a2cac5951135 0x17c46884b0b860a) (w 0x2c9e07988889633 0x1be2583cb071121 0xb1a595c53b161a 0x226a163c10501fe))) (q (q (w 0xe1c4c44b2d994e 0x49c26d8c5700f2 0x2c1c02b84b7114a 0x181c0c18b2d10d2) (w 0x49e3f58111197a 0x136c09383f51141 0x15c25b8111197a 0x60c5968869160e)) (q (w 0xea41e441278fd6 0x2b6a4c4c483095e 0x161c22889890a26 0x2c1c02b84b71142) (w 0x2ce644a8b2d10d2 0x226a59dc00301c9 0x1fac0c18b3912e2 0x49e45281271126)))) (q (q (q (w 0x1f0a5a2cd850e55 0x49e44a812715f2 0x1f0a57cca631131 0x224c59c8b479922) (w 0x265452f8af91673 0x14f45d587470bde 0x161c0938895114a 0x22842288b2d10d2)) (q (w 0x26545314af9960e 0x1f0c07a880e9707 0x2be45d2c18f02fa 0x21a44508287112a) (w 0x63c08d4af9965a 0x1b0443487c300ae 0x8c2e04baf8eee 0x203a011c4511656))) (q (q (w 0x12c011817d164e 0x226453a8a9d0282 0x2ebc64887731126 0x1dbc3ba8a23133a) (w 0x229444e888d1956 0x161c09388950782 0x2cb44348b0708a2 0x50402583aa8047)) (q (w 0x17062288587153a 0x14ea3bacba51129 0x1c64383874b097e 0x1c342e044bf8e3a) (w 0x133c26b8a750dc2 0x22641e0889d111a 0x297c3ba84bf1672 0x2be401185ef0be2))))) (q (q (q (q (w 0x11440938895114a 0x21a44508287160e 0x2d1c5044023965a 0x8a25fc3c1096e) (w 0x225409384bf12e2 0x222a011c8a5160e 0x226c452802306ca 0x8c52888968047)) (q (w 0x13943f34023914a 0x23cc52d8b00824f 0x1c5c63d44bf8fd6 0x1b8659e88908b83) (w 0x224a337c66f06e1 0x144c3a88989154e 0x15c5128adb0d82 0x1c5e0118587096e))) (q (q (w 0x1c5a3bac68716a1 0x203c0bb8b0708a2 0x228c07d81070f86 0x1fae1c38afe8e2f) (w 0x1c5e44a87171111 0x1c5c45087751135 0x2cb445147179146 0x2d6238bc71710d2)) (q (w 0x225a3bacb4312b2 0x1c5e4518717161e 0x222614c8b971665 0x31e2479c4490a69) (w 0x175c63043118622 0x14f24b8cd6b12b3 0x311c0e949899ab2 0xc44275873f0942)))) (q (q (q (w 0x1a720e9c48313c2 0x142a188c04f0092 0x10341f9842d1b46 0x280e22b8a028a17) (w 0x282628e833b0ced 0xf5a444c6811111 0x296e646839506d6 0x297e28e81770a75)) (q (w 0x15542c882690af1 0x180630086030762 0x1072301c3e91999 0xdd2040c3930102) (w 0x8c4514375855a 0x20e62c688388727 0xf141e580330755 0x18c1d785aa8067))) (q (q (w 0x2be606c8b9a8b57 0x21a583c6b11135 0x48c3598729005e 0x1b9436487710386) (w 0x3342f885f302a6 0xc0c17b86fd0e06 0x2e4c25f878105e2 0x227443482870216)) (q (w 0x74c44c85c70dc2 0x1f0c0ba833b0046 0x329c38b888b15e6 0x203c623849f082e) (w 0x14fc2a18c791396 0x278428985210a4a 0x74c37083c10906 0x193c32087170d26))))))) (q (q (q (q (q (q (w 0xfaa043c0231142 0x311c4e383a5013e 0x104c57141238906 0x12bc54788db0246) (w 0x74c4f083c1010e 0x1a4c24188310dc2 0x8c32786410e2e 0x27c1c040879136)) (q (w 0x21a091cda3151e 0x147464a4087960e 0x2e0058b3a83a7 0x12fe24f89fd0995) (w 0x3462043c0871145 0x634644454389e6 0x1b2618f836e8d67 0xa5c5df831f1509))) (q (q (w 0x1b961d08c1e852f 0x120c6238123138d 0x203e0d4854a8dfb 0xf4a28dc4430a35) (w 0x34c3e648db872e 0x12624e5c8910fe6 0x91413049e1932a 0x11b43d4424585c6)) (q (w 0x57e0af811884c3 0x22543e880b50fed 0x1ea61da8c1a85c7 0x77c2b4824f14f9) (w 0x77c67d85910aaa 0x27c4e749fd8aaa 0x1554053863b05ce 0x49c4b240a7856a)))) (q (q (q (w 0x201446b87df110a 0x33c4fe4a859242 0x77c2b4824f05aa 0xad42aa81f70472) (w 0x27f60538011000a 0x77c2b4824f05a9 0x2b8c136823895c7 0x29c4fe8577013e)) (q (w 0x4615a85550022 0x78469a8aa516ed 0x2a943d4837e814f 0x77c571856b0056) (w 0x27f600882b50aaa 0x2b8e0fc80430af1 0x29c00887f10aaa 0x211a053c2b50aaa))) (q (q (w 0x211e006885f1236 0x10e2fc80430775 0xeee2b58ad706fd 0x7e41dd81e10fe1) (w 0x155400880430af2 0xeea021c0a7108e 0x15d40fc838103c2 0x211c00885550aee)) (q (w 0x15443bc4ad7814e 0x2c9e1dd81e1160f 0x211c008855515c6 0x34d43f840a7814e) (w 0x2b5c05380430f52 0x23ea021c0110aaa 0x15d4053c61d0c7e 0x78461483810ace))))) (q (q (q (q (w 0x155400883bb164e 0x187431f88628777 0x3442f88ef0aee 0x7062aa83bb0382) (w 0x17aa1ddc3b91835 0x15a400483150bf2 0xac614839f05aa 0x1de218ac55506fe)) (q (w 0x159c0f081c3014e 0x8e432583150ad6 0x15d437481f713fa 0x70400882b50af2) (w 0x29e2aa80430776 0x7dc67486650bd5 0x192c24482390c76 0x2a941cf82d50012))) (q (q (w 0xe040f0856b0ad2 0x70400882b513fa 0xedc1d885550776 0x320a008c043014e) (w 0x4400381bf12c2 0xeec0e080a70762 0x217a008c5550086 0x163c4b2400d801a)) (q (w 0x292a021c0110b1a 0xe7c48440a78912 0x70a0e0c1e10012 0x29c0e083158202) (w 0xedc1dc82b50aaa 0x30fc68640a78086 0x163400682b50202 0x2a144b441c18022)))) (q (q (q (w 0xad416e45698b8a 0x15a22b9c0110ae6 0x442c685930b1e 0x15b20e0c0a70382) (w 0x18ea1cfc1e1073e 0xe7c0e1848b05d6 0xee415a85550382 0x15cc02180a707da)) (q (w 0x178c04182528383 0x4046868a9303be 0x7041a2893b06c2 0x442c6800d0ae6) (w 0xac652856c8107 0x34340f08b77078e 0x3415a85550202 0x194a0e0c0110b1a))) (q (q (w 0x77e3f08cd309ca 0x20e05380830381 0x10c0418ab90629 0x163c49840438772) (w 0x10e02180838022 0xc9c26184190011 0x4041c040a78dca 0x120c430863b014e)) (q (w 0x10c04183b9076e 0x163400682b50aaa 0x70c3bc40438022 0x198c20c8ca48107) (w 0x1b940f0832705aa 0x40404140a781c6 0x18ec08480a70107 0x163415a85550906)))))) (q (q (q (q (q (w 0x9b407340a78022 0x2aac1868a9301cf 0x163400682b5139e 0x24c20e0c0430022) (w 0x29e008858f014e 0x70e49d8a931511 0x3415a8d9104da 0x7e42be80110b1a)) (q (w 0x39a136c0430aaa 0xf1c1868a930632 0x704136809f160e 0x442c6800d056a) (w 0x41c40640438086 0x32c06e8b0681cf 0x163c55c88e28383 0x5d456c426d8022))) (q (q (w 0x41c41382eb9726 0x1f7c498836700ae 0x259446b826d050e 0x16444908885121e) (w 0x442c9858f0b1a 0x2e72008c043014e 0x10e421820b16fe 0x29e0478465012d)) (q (w 0x2a105cd6b0acd 0x1214251849f09e6 0xc360678d7c84db 0x15420c2c2850309) (w 0xb5c0f082d10572 0x14ec26888f0864f 0x23721b0c75b0a6e 0x5aa1cfc4eb09ee)))) (q (q (q (w 0x246c006412d825a 0x7460e8800c82d7 0xc321f6c0fb0eb9 0x6844d5430d81b6) (w 0x130e2808c5c8917 0x4ca167c2cf106d 0x16345cc41338686 0x1226244873e8687)) (q (w 0x34120e1c3450385 0x12d42a644d18d02 0x142e217850a8a9b 0x1d8a2b4c4b70d65) (w 0xfec12845738b76 0xa5e0d3829684a3 0x34f21fdc4b71565 0xa14428458f850a))) (q (q (w 0x89e11385568b77 0x35020afc11102bd 0x12dc39e4557896e 0x187625b8ada8bc7) (w 0x156a113c2270501 0x2f44e242818b0a 0x1f8405e88a48ab7 0x192e1c889588c77)) (q (w 0x2c1a331c3871a99 0x4bc09586658012 0x8ae115832e825f 0x2472197c5af0c99) (w 0x24ec16e46b38896 0x1cf618489868dd3 0x1cfe2aa85911335 0x9823adc0d705ad))))) (q (q (q (q (w 0x1f40a9426180fe 0xc7e1a4898d063e 0x15421a4cca7120d 0xb5c5e68121003e) (w 0x2e8c4df89cb034a 0x224408882f1060a 0x19ec4888689118a 0x205a3aec685121a)) (q (w 0x1c1c1ab833b01e6 0x29c432a878d115a 0xa1c3ae89070ee6 0x2444486834910e6) (w 0x1a2433d8685118a 0x19fc61243498c82 0x1d8e0668c9c8ebb 0x1d3a3bcc5a11621))) (q (q (w 0x148c2a5474f88f6 0x149437e47f188ca 0x221c6538956906f 0x211e2c28b309087) (w 0xe9a2e0c5c1036d 0x20a21d3c3d70826 0xa1c499810705d6 0x12d4320898b0ffe)) (q (w 0x244402b88c10a5a 0xbae54c87e11086 0x104e4b38b1312ad 0x20bc0848c351479) (w 0x211c1068023038e 0xa1c5c987010dae 0x24cc08388290826 0x1614175892307aa)))) (q (q (q (w 0x15c460852d129a 0x2a643f088431222 0xbac008895685d7 0x2d43f244139182) (w 0x1d9a428c80710e2 0x1bf41cd85230a42 0x120c43384fb0446 0x201c05a81128447)) (q (w 0x2e4c38086bb0446 0x24cc083882902ea 0x244402b8413114a 0xf541438a990fc2) (w 0x210c29688c105d6 0x8c55b8c388447 0x21440c080b70fca 0xe6e25a8057100e))) (q (q (w 0x104e15a8c3f1785 0x5d43b3c1071051 0x23041ea8a990fc2 0x2e4c3b347e58a5a) (w 0x1f9408e86bf0e0a 0x15c1cd84130c76 0xbac1ea82870b0e 0x12d4421852d1182)) (q (w 0x1f8448882231246 0x2fc2111c9331532 0xbac11189670ffe 0xf4c1eb42238a5a) (w 0x84c63482eb978a 0x2304433859b0762 0x88e49989570446 0x122a1cdc4cd1701))))))))) (q (q (q (q (q (q (q (q (w 0x88c4b443d5899a 0xbc41cd44139282 0x4744f086b88737 0x18ee38a8b648917) (w 0x1d9e02b89e11a15 0x116e26a84e308b5 0xc9458d81691251 0x212415a82d117ca)) (q (w 0x2d3a3f2c55903fe 0x22c23ffc7570f12 0x67c44a81110fca 0x1d9c05b87f70152) (w 0x1a8c23e4767896a 0xcd4389865488fb 0x21c44a46a385ee 0xed456240879126))) (q (q (w 0x6dc57987c2876b 0x160c30d876f1446 0x20ea0dbc3930b8e 0x1ec03e825519de) (w 0x5440ab86e7005e 0xbc417b83030d3a 0x2bc2668c2f07ce 0x1aa432a80a90032)) (q (w 0x1d4c4bc89e10d4a 0x223444e8831132a 0x12d41c985c70b06 0xbdc68884928033) (w 0x15743ac87ff0e6a 0x2c140e5882304ba 0x171c2c186d50eda 0x2be25a8057050e)))) (q (q (q (w 0x278453281a90031 0x2bcc3e184b5015e 0x111422a88970f42 0x29d40db8451089a) (w 0x1564446889d1122 0x302a00cc2870726 0xf0437041518b36 0x226c45180870032)) (q (w 0x21e0c78aa68033 0x6600c87171115 0x363a0abc39d094d 0x65c5a541b7854a) (w 0x6459688688397 0x2bf44508ae71132 0x19042ca86928033 0x1c5c00c864f0c86))) (q (q (w 0x7c50d40198046 0x1732011c635198a 0xbde181827d1456 0x28ba181c6b10799) (w 0x46a1c9c5670832 0x146c5ed87230622 0x10660bb85170d66 0x228a112c2251839)) (q (w 0x10dc01f40198032 0x200c05b87dc807f 0x222411682a2886f 0x2dc2151c2a9063a) (w 0x2a4c00c44939376 0x146e18e80188a2f 0x248a203c405080d 0xec4112455d89b6))))) (q (q (q (q (w 0x165633f89e6844b 0x4b22e6c525124d 0x4b65df82a1131a 0x1aa66a581811575) (w 0x55a359c8db07b9 0xad4665415789ee 0x1c4e50e890c8dc3 0x254a38bc0fb125d)) (q (w 0x1c4e3898973167a 0x1d665f280c7160d 0x10de0548609086d 0xa8e18e82a306f1) (w 0x2c1a304c4d9092d 0x6ea3b7c0df019a 0x1bdc32941bb817a 0x5ce0b981128f43))) (q (q (w 0x303a3e1c51d17bd 0x24ac16447e5817a 0x20c607c8b068fff 0x1b6036883b81de) (w 0xf5a421cbcd160d 0x42404143af875e 0x212638989648107 0xf5a337c66f1a55)) (q (w 0x42408083d30702 0x21462908c5887a7 0x1a04167831d0925 0x12943118c3a859f) (w 0x55431884c905da 0x2a5c422838282ab 0x121c08642ed8942 0x124e47e87e0863b)))) (q (q (q (w 0x1fd20eec1dd0eb5 0x2862264c4d909c2 0x1b6a311c05702ea 0xbcc4ba485f97ba) (w 0x363465c8d7490c3 0x19ae33587ce90cf 0x1fda434c67b0145 0x21dc48987d1024e)) (q (w 0x2502438c8c9125e 0x1dac29b48898446 0x222e5688bca8ed7 0x22366b18adf0aa1) (w 0x1364117c5c7045d 0x224e26982209123 0x225629d89e10e8d 0x2a405a89cd0fd9))) (q (q (w 0x20445cf8dae912f 0x193c458883707f2 0x1fb241bc8b50b8e 0x20dc26684fb0fce) (w 0x1f9e45a85c710d6 0xa261448a3312bd 0x2a0a41bc1cd1781 0x1c5456e86d1006a)) (q (w 0x73402b85830daa 0x316c3b185509133 0x227623885529137 0x2bba450c0550e35) (w 0x160c2e048a38dee 0x1954054839a8b83 0x25e44f086a50352 0x171c09380af0fda)))))) (q (q (q (q (q (w 0xe2445388b91152 0x22d40cf8019096a 0x1144459844510d6 0x23021cdc4550f46) (w 0x1144459839b14a2 0x54459439b8ee6 0x1702454ca51114b 0xe6c45488c10b8e)) (q (w 0x1dcc45a819f0032 0x22b21cdc8a710d6 0xe6e1cd88a9967a 0x67c00c8b0f1149) (w 0x31d2452c86b116a 0x229445448b98d12 0x1dcc45e8ca70736 0x160c639885a8737))) (q (q (w 0x5e43d148a58b8e 0x3ac17880650216 0x3bc0908bcd1702 0x13943f681a501a6) (w 0x5e645a85c7099a 0xcec0bc849b15dd 0x229400c8b0f114e 0x22d452888c110d6)) (q (w 0xd5c5be8cd68937 0x1e343c387070eaa 0xcec143817915de 0x21ac2c18b0f114e) (w 0x2a452888c1116a 0x2c3c45341798936 0x20440bc80191886 0x22d452880f51182)))) (q (q (q (w 0xe6c3e2886b117a 0x329c4588b3d14f2 0x3d440841798ee6 0x1d2c29d817d06af) (w 0x344075449b8e32 0x684077812101f2 0x5045b580450f46 0x14741ab40eb8b06)) (q (w 0x269c3f680eb0936 0x23041b288a708a2 0x5e44598a0b1122 0x22c459e88ad14f2) (w 0x21ac246839b0f8a 0x1dcc45a88bd194e 0x68c648869281d7 0xd5e2f2801882f3))) (q (q (w 0xd945bc88a71016 0x5e43f68aef1182 0x5b429c874712f2 0x3646238121099a) (w 0x3d43e4881115f2 0x1dcc45a80f901de 0x22b445e88b308a2 0x120c3208643167a)) (q (w 0x3d457580eb115e 0x368a06cc8b11166 0x1e1c2898a230b7e 0x12dc2288aef146e) (w 0x294c30141798b8e 0x127c3f683a50ec6 0x133427086fd188e 0x21ac45a800d02f2))))) (q (q (q (q (w 0x1f144588483115a 0x22f459e88b301b2 0x3ac4578773194e 0x1af444b811c82f3) (w 0x63c00a82810032 0x5e4460867d114e 0x22d432088b10906 0x21ac02b88bd0ee6)) (q (w 0x3643e284b7194e 0x3ac4578b3d115a 0x343f340d99166 0x1a244538c430032) (w 0x329c43588bd0c82 0x22bc06c8a511182 0x5e63b988b501d6 0x5e43e289b70149))) (q (q (w 0x1a244538c430032 0x294432086431182 0x21ac07588af01b2 0x343b988b5117a) (w 0x36c05240d9994e 0x26141318a0e814b 0x211426685450a8e 0x2aac4558be51752)) (q (w 0x190415a85c7147a 0x4243e840db961e 0x2942bf80db061a 0xa1c00686410c86) (w 0x190432180a50f82 0x190c05287c7001a 0x1dcc3208b0f167a 0x29606c8ca7001a)))) (q (q (q (w 0xc243f780d51081 0x1a2443687c70de2 0x284c09040db8c82 0x3ac05482c481d7) (w 0x1dc4394879f035e 0x2d3c3c687890d5e 0xbfc3e08b3d10e6 0x29400c80db1886)) (q (w 0x29665380d9001a 0x195206dc9f1169d 0x21da075c7350f16 0x329c62187c101f6) (w 0x2c841a4417981b2 0x98c59087cc84c7 0x28f416881c705e2 0x98e00c82b50cd6))) (q (q (w 0x77a06bc0d707d9 0x1f441c481090ba2 0x171c32780d70f9a 0x190c2bf8263167a) (w 0x19ac0bc8019167a 0x2322052c0d9014a 0x36405287c701f6 0x3ec49340a5961e)) (q (w 0x6940698b5482f3 0x2940bc87d483bf 0x1a7a052c0d90ee6 0x71c51e41798d12) (w 0x1d4c4f08cd70152 0x3ac24c42638712 0x2032075c5c7096a 0x1c1c43b81071392))))))) (q (q (q (q (q (q (w 0x2d3c62182ff0f1a 0x11dc1da434985fe 0x226c08489268737 0x41c493449b89f6) (w 0x1c0435d81128a8b 0x207c0ba8bc90a8f 0x13ec25080a90a8a 0xbfc24d890500ae)) (q (w 0x126c24189268937 0xed45e283148937 0xc562cd84770762 0x207c0ba82f51791) (w 0x241402b84b5020e 0x2f417f8927062a 0x8c217ac49b122e 0xed60c580510a8e))) (q (q (w 0xbfc1da82f50f5d 0x21ec24d8917017a 0x2c3c46642f58692 0x6ac3ba434985ea) (w 0xed646287a70d12 0x22e43d283151191 0x355c36a895f076a 0x342c181cd033e)) (q (w 0x281a18ac0bd01b2 0x1e7c2c0845513c2 0x2d6413988731452 0x1a240d58b431172) (w 0x34178831510da 0x3641a485c705ea 0x2f42468773194e 0x2af431d4315814a)))) (q (q (q (w 0x15fc3cf86fb0712 0x19143ba88731452 0x21b434481ab1172 0xbd400683150de2) (w 0x1dcc65380d90692 0xe6a18ac0a5091a 0x1b4402b88c50b36 0x1e946b18551005e)) (q (w 0xbe441b86d512be 0x160c2e386f105e2 0x1d8c4688349039a 0xbd418a88c709f6) (w 0x1dcc65380d9014a 0x355c57d885a805f 0x1e944af86d50ea6 0x231c27d802f0352))) (q (q (w 0x160c18a85c705ea 0x3640528349039a 0xbe5878773194e 0xbd40178b0f10d9) (w 0x29406c8ca70ee6 0x3844228be4805f 0xbd615a8cdb09f6 0x28f416881c707dd)) (q (w 0x42443b4315856a 0x21cc43d83150382 0xc5617a8875167a 0x23344628b21118d) (w 0x361c0d48bba8693 0xd2445d87010dae 0xbc41928b570662 0xb4445581c71752))))) (q (q (q (q (w 0x340bc82b5147a 0xd2659e8a9105ea 0x244c48084b502bd 0x51c0a583251776) (w 0x6a4049415f8152 0x71c5d485ed1b0e 0x1aec0af8a7d045a 0x3445d87010dae)) (q (w 0x57e1988a910222 0x5e40af82f111b1 0x7045c882f5001a 0x12d41318d0a82bf) (w 0x233446288c700ae 0x40c01e803702be 0xd2405481c10212 0x2cf417a83151522))) (q (q (w 0x1dcc017801902f2 0x44465380d9001a 0x299c03c402f814a 0x231c0afc5c709ca) (w 0x2c3c46688c50fde 0x2cf43b9802f014a 0x1e3436e804282f3 0x2d3c5c580a703d6)) (q (w 0x26bc4f289ed021a 0x2ea4178822b0006 0x2f942b288ab15ee 0xad43278a3d05a2) (w 0x2c3c321882f1522 0x154408488c88087 0x2c3c466804301c6 0x329c3b98179105e)))) (q (q (q (w 0x2cf401780a50222 0x2c8c5f5410d81b2 0x5e65c88103162e 0x28f44d78043124d) (w 0x20bc0bc855101c6 0xd4459e81110c9e 0x1fd41c48cd68087 0x1c0c58087fb0fe6)) (q (w 0x81c36a86d90ea6 0x2bdc0e382dd03d6 0xd4415a864f147a 0x171c4384207850e) (w 0x1fca116c9270222 0x3ae2e380eb024e 0x2064093c33b0c45 0x49c40f431591fe))) (q (q (w 0xa1c18a80eb120a 0xb7458b8b2481d7 0x8b408380eb03d6 0x2a41a882b50c9e) (w 0x2a440868043040e 0x329c052802f167a 0x36455482f10ee6 0x43402182071612)) (q (w 0x44465387731522 0x36459e802f014a 0x158c55b865a8087 0x1ccc39a87570f16) (w 0x21d41c484e500f2 0x1ad458040eb90e6 0xac418e8707014e 0x2ea44d789e50456)))))) (q (q (q (q (q (w 0xb442b288ab0f1a 0x1ce41828655147a 0x2c3c0bc886d180a 0x1604075882f0c86) (w 0x21ec3f488730b8e 0x1dcc15a8b3d0086 0x4443278ca701b2 0x36a021c02f014a)) (q (w 0x21ec3f480b50612 0xa1c46f8b00814f 0x1fec62187ee81b7 0xc2405a80da81d7) (w 0x36c37888cc81b7 0x29c58780eb0612 0xbc0528ca70ee6 0x3212017c0430032))) (q (q (w 0x294411140438a4a 0x2402017c02f014b 0x249c3e88913033e 0x2c3c46a40a790ee) (w 0x3ae38b87dc81b7 0x252400c890d033e 0x11a4175410d9106 0xec4109802504a2)) (q (w 0x247c086859b125e 0x14fc24f410d801a 0x31d421288db0906 0x1e3435782c8824f) (w 0x133427d86571006 0x49c49741eb85fe 0x120c4974127801a 0x2740448076840f)))) (q (q (q (w 0x67420584170132 0x127c6238825074a 0x1bfc17f81eb1392 0x1b545e882731b0e) (w 0x24344a481cd0fba 0x2c3c46a88831522 0x4340938717040e 0x230c00c8a510446)) (q (w 0x88c58788d505fe 0x220c4a4801914a2 0x28f44d7892e8113 0x20bc0bc8b0701c6) (w 0x2cf45288b0f05ea 0x60452340998112 0x2722086c4e5016e 0x46c41286bf0e0a))) (q (q (w 0xb44178832502d2 0x24ba093c2b5001a 0x200c09381c10212 0x12d45288223021a) (w 0x25241c4888300ae 0x247c0448b3d121a 0x40c58341278132 0x5a41928aa9137e)) (q (w 0x200c0938175104a 0x345288223021a 0x15c4a48389056a 0x2cf448684b51106) (w 0x36c04c891f0112 0x6bc432875881b7 0x1e3438381850f6a 0x235418284e50cae))))) (q (q (q (q (w 0x2c3c11181791006 0x36c3ee8a5103be 0x22415a8099123e 0x329c3b9802f1106) (w 0xd145ab402f81b2 0x220c00a893c8113 0xbc1e6409981d6 0x67c07d87dc81b7)) (q (w 0x43659e890d01d7 0x20a093c0fb01b1 0x200c0b4c507188e 0x1f7425b80570f0a) (w 0x43448f8483024e 0x235406d8b3d121a 0x64441893d1292 0x329c06c802f0132))) (q (q (w 0x74a06dc92f0ee6 0x2094086c177158e 0x20c62384cd020e 0x120c09387dd096e) (w 0x3640178883127a 0x36c424892f194e 0x5e4075891e82f3 0x6449780db1092)) (q (w 0x252406c802f0132 0x26665388830ee6 0x36e4998c43124d 0x186c1788631192d) (w 0x1ddc2838bc9094a 0x2a41718703070e 0x204c140871b17c2 0x249c22884b700ae)))) (q (q (q (w 0x36c480860d014e 0x29e00c8287031e 0x83206dcd290ea1 0x2f241ae8aa30062) (w 0x160c0e686ff0daa 0x36a43354031850e 0x2c405980eb8f72 0x30c07540b18152)) (q (w 0x312059c0a9017e 0xa1c58a40bf9b2a 0x11042f98baa8187 0xe2424887cd02a2) (w 0x1be43c040c5891e 0x157c2e4892d0be6 0x21641c380c481d7 0x30c17d8cb901d6))) (q (q (w 0x157c350869d017e 0x2c41438583039a 0x2c662187e10166 0x5a2059c5610f99) (w 0x355c01840bf8906 0x241462189108187 0x18742e183c8818b 0x21ca075c057096e)) (q (w 0x21ec2598b3d1122 0x28dc28e80e682a3 0x114425b8c47099a 0x2cf424188730106) (w 0x221c2e3815110ea 0x1794406415190f6 0x199c53e81070032 0x1fa404189af188e)))))))) (q (q (q (q (q (q (q (w 0x120c05f864110da 0x8fc146417986ca 0x107c50481f1067e 0x1c341d585f106c6) (w 0x2a7418880010dda 0x2604511877117b6 0x14c02780490d82 0x1d443a287490e96)) (q (w 0x160428e8a5f18a2 0x5dc1c484b708a2 0x5e443a80e710de 0x21ec0a88b3d10e6) (w 0x407d87c08003 0x26406c8ca70ee6 0x13e25889968003 0x5f428e899f1441))) (q (q (w 0x12c3a980b081cf 0x283444887cc8097 0x2c63ea848d167a 0x1faa0a8c30d1479) (w 0x1d543dc8cd701be 0x2bbc29c878702e2 0x7345e087470a3a 0x133422881510032)) (q (w 0x120c4d78c470f9a 0x171c058866b167a 0x1ee2058c7d50b06 0x2fc0a887c706ae) (w 0x1c6a0a8c9af06ca 0x5f401880b30096 0x160c25487c7050e 0x5443358389141a)))) (q (q (q (w 0x2c43f08b3d0f9a 0x73404c81090106 0x1dcc06c80fb0faa 0x31943dc404b8002) (w 0x216c26684db0b8a 0x14ec3a387531706 0x12c33e817b0a3a 0xe2450684510b06)) (q (w 0x2cf43e681510cd6 0x42404180b10fc2 0x3ec3ea80990002 0x13a025c77301b2) (w 0x644ee84db0a3a 0x11440a8866b0096 0x2c43f08b3d0f9a 0x3ec08480830faa))) (q (q (w 0x404c80d90ee6 0x13e08387ba8097 0x12c02740b181f6 0x62025c12701b2) (w 0x2a424c404f802a 0x2f406140b3932a 0x231400a818f0032 0xa1c40a40c38952)) (q (w 0x54602b84b7031e 0x5dc0bcc48301d5 0x7340a88167118e 0x2b920b3c4510b06) (w 0x17943f9417b935e 0x23fc40b80c5017e 0x63c0bc40c5918a 0x11440b388cd122e))))) (q (q (q (q (w 0x26400a8019018a 0x2a4406c81070096 0x3160008773167a 0x2ee40e480350665) (w 0xa1c0a883fb15a6 0x67c466881f031e 0x54605e84b300ae 0x13a061c0c31209)) (q (w 0x26406280c302a2 0x364083804b0952 0x43b98b3d1522 0x2aa40448a928187) (w 0x147430e40c5856a 0x241440f845102ee 0x5dc0bc892282a3 0x24444148451033e))) (q (q (w 0xd46084167929a 0xf244e8881504ae 0x73422884b700ae 0x35dc21d8da282f3) (w 0x276457f83b70a16 0x120c62380df034e 0x5e447f87f30f4e 0x2e14254802f0fca)) (q (w 0xbe418381cd0b8e 0xd940b386f10612 0x12c0838b3d1522 0x643b980990002) (w 0x36404180c3018a 0x20dc44c4179801a 0x5e40bb8817030b 0x12a42e386f105f2)))) (q (q (q (w 0x31400c836502ce 0x2a4400680830186 0x12c06c8107167a 0x54404c87730002) (w 0x40258107167a 0x604c80d90ee6 0x612025c773124e 0x1bc417c85c70952)) (q (w 0x29ac08c40c38132 0x54602b84b7039a 0x61c425841b02a9 0xb8c191850718ce) (w 0x24cc33e81510152 0x30c0cf88c91226 0x408880a70096 0x2a446538099057e))) (q (q (w 0x12e00089010ee6 0x1b540188a01108d 0xcd469f40a7850e 0x3cc40d40c385e6) (w 0x34920aac12902a3 0x129c6368753070e 0x3542838631014e 0xbc417e87f7191e)) (q (w 0x12a43e888c902aa 0x240454883030cd6 0x2643b9802f0002 0x1542053c0d90096) (w 0x4845e680ed00ca 0x249a032c0d50342 0x29e3b98001014e 0x2c545c182f107a9)))))) (q (q (q (q (q (w 0xfb440d817d0062 0x1eac06087f701e6 0xa1c38d80550ac2 0xe243e884a91192) (w 0x29c2588927039a 0x402589011522 0x1563b980d90132 0x1dd413988a10f55)) (q (w 0x1582053c1a313de 0x19f405387f70182 0x9ac1c489330fa2 0x186a053c1cd0962) (w 0x1fdc3b6806516e6 0x171c3788309106e 0x19ac3e883651266 0x1144548800d014e))) (q (q (w 0x402580551202 0x249c3b980d90132 0x21dc59e80010ee6 0x662025c001194e) (w 0xdc01e8c0d0126 0x29f42a88ba90486 0x2f9454980cf17d6 0xad4062808906a6)) (q (w 0x5443e8403d82da 0xf4464801502fa 0xc0c33382ec807b 0x3dc370877f0c82) (w 0xad400a87d101ae 0x40c5c7881a80ab 0x33c25b80570aa2 0x23845f287d10152)))) (q (q (q (w 0x114401e8055018a 0xad40068b3d1202 0x171c534403d90ee 0x166c31f867d1266) (w 0x1f443b384b31202 0x3145f280a901ae 0x1564938913056a 0x206c539817d06b5)) (q (w 0xbc407984510962 0x35c59e82d11202 0x232400a82870fa2 0xf415a891300aa) (w 0x12c00c8877001a 0x36465387730002 0x20a000c099005e 0x12d4354401582f6))) (q (q (w 0x3ec19887d319ca 0x232c3fc8b57050e 0x2aa40628a491462 0x2cf448182b5001a) (w 0x21e40418015122a 0x1114057403d924a 0x160c25a85c104c6 0x1f4a025c5c70712)) (q (w 0x232c025805581f6 0xf44448083018a 0x2cf44818015122a 0x239449a800d124a) (w 0x15200ac8791272 0x249459e8903033e 0x5400c8879126a 0xbc0938924807b))))) (q (q (q (q (w 0x4e40a6404b8002 0x4040418c4701be 0xd0403e89250906 0x69c1b783471276) (w 0x2f444af82730f5a 0x160c00688370daa 0x171c59e8903039a 0x1fe41788c431196)) (q (w 0xf448a86f10612 0x6443c804b0fa6 0x26465380d9002a 0xbc3b98001126a) (w 0xbf405a833680ab 0x2fc4c587f900cb 0x1544a089250c82 0xf448a804b0fa6))) (q (q (w 0x26406c80150032 0x443c8773126a 0x63588ca7005e 0x2f435589a10595) (w 0xcec0ba8a56802b 0x17e41db857a805f 0x12e201879a807b 0x6202ac24f0b79)) (q (w 0x35e41ef40938f7a 0x154204cc3dd0af6 0x29e6d4861901be 0x343a057caf11215) (w 0x171c2ce40bf85f6 0x12c444840c18b02 0x3bc5ad8842818b 0x68c4f580d30636)))) (q (q (q (w 0x3662428a8081af 0x2f1201cc03916f5 0x246c440ed9a92 0xdc02080988013) (w 0x38c42289f88083 0x3c332409997f2 0x3de2898da281e7 0x13fc68084ef01e5)) (q (w 0x4e00980f2824f 0x4a079c1a91139 0x6a40798b4d05b2 0x546238880e8273) (w 0x1c54222841f0789 0x1ec23f41558eda 0x4be001812f029e 0x23fa0a7c5f11321))) (q (q (w 0x220b3c4b3096e 0x1c1c5e54009801e 0x95c12e896e82f3 0x6162fa899082f7) (w 0xbcc52b41998886 0x13c42818012833b 0x6be23480128343 0x77e693896b1a25)) (q (w 0x241a0f5c4410511 0x44a941f18002 0x88e2e6881e840f 0x22da115c0010fad) (w 0x4467422d8002 0x90e0008942847f 0x3ca127c001126d 0x12fc25040f389fe))))))) (q (q (q (q (q (w 0x21f212bc64709e2 0xc6c00c42638002 0xa0624182ee84d7 0x62144cd6b1829) (w 0x165c650428d878e 0xddc5f383728563 0x98e13188848593 0x1da076c21301d9)) (q (w 0x23a2165c09b0cc2 0x307c372839d0a86 0xb660c989d900f6 0x62171c3f90031) (w 0x148c22c40e181c2 0xbb6237859485d7 0x62069c0d30031 0x2aa400c42b98572))) (q (q (w 0xb9634082e485eb 0xc0e0c080b50475 0xc3603f804d0655 0xa845708165063d) (w 0x11341e54165931a 0xb4c00c4311880e 0xb46168801885a7 0x6218ac3190031)) (q (w 0xb5c00c42d585aa 0x39615f80e485af 0x62074c2bf01d1 0x32c00c40dd81ba) (w 0x31e06380188197 0x62067c0cf0031 0x75c00c40e381c6 0xad615a801883af)))) (q (q (q (w 0x62166c2cd0031 0xc4c00c42b7856e 0x7860f080188627 0x79a0f1c2bf03c5) (w 0xafc0f441e7857e 0xc66194801883d3 0x6218dca7d0031 0xc9400c431d9492)) (q (w 0xc9651e8018863f 0x62194cb5b0031 0x2d9c00c433196c2 0xcde55580188667) (w 0x6219fca310031 0x2d0400c4341966a 0xd1e5bb8018868b 0x621a4cc190031))) (q (q (w 0x273c00c41cf839e 0xd5e574801886a7 0x621adc82f0031 0x2e4400c43639306) (w 0xdde5c0801886e7 0x62174c2e90031 0xafc662439b8de6 0xeae4278018874b)) (q (w 0x62087c10f0031 0x2ae400c43b590ca 0xcb615f832c878b 0x621e3c7610031) (w 0x76400c43c98d5a 0xf2e669801883b3 0x621eac2bf1975 0x2db400c43df937e))))) (q (q (w 0x216042801887df 0x621fcccf10031 0x8dc00c44079a6a 0x102e15f86ee846f) (w 0x3612124c2bf0491 0x131400c441f857e 0x11364e080188877 0x6222ac2bf1689)) (q (w 0xafc13641c38386 0x7060e0801884db 0x62005c2bf0015 0x367c00c4327864e) (w 0x8b3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(4,981900731069595794),(5,702645114753835061),(6,1966243),(7,119860593524871),(8,127008962437301),(9,131956026753228),(10,210469453936931386624741416977),(11,10773348923201055662093),(12,1474612),(13,139103321989303),(17,4706086068968265568331064403099785),(18,70125999540869394259697826),(23,2398346974699022655508),(24,1030000268751005144916731174944),(25,812187197062827180696059584580),(28,8560329705973928763527),(29,1044949476249731207),(30,8892375605649576943782),(31,126457260597391),(32,8560329701575412465799),(33,9445872500154502996125),(35,436900846605934617),(37,517249969057418876661654349337364661649452),(38,72845455265533977341075596),(39,1026874044844417049),(42,1135037413527748797),(44,77379554359460933263442077),(50,34155880939179279103795225),(54,8855405539813536039065),(57,1117003217700716560),(60,102762421323924269040902169),(64,71334740861516989435453573),(65,131955825238148),(66,626470203544907885590135078964),(67,106390084249001693230407705),(68,1040437629077045423),(72,77380144848943670346965168),(73,9482513769126442344500),(76,120960574726277),(80,4462669911486872350414054800662668),(81,1153060607929049303),(82,16711950460),(83,9335020892325443321969),(85,2109610787560546446077945300156424),(87,517249969199440316075822910370519823327278),(88,118209781153816),(89,15385255649349487730761),(93,14942245541958624911366),(95,18777597050398434003827652823878156341),(96,1032479775865289179032518729781),(97,3726535069304258691113),(98,4612194980717128228937),(99,84122639949876),(101,86321663205428),(103,117107988783156),(105,86321931657268),(107,8855405535415489503385),(108,120410818715796),(109,1589826197356093460),(110,86321663090740),(112,117108525670452),(113,117107988668468),(114,5756068780064155664437),(115,3579064711051689197599),(116,7822104116319625445429),(117,4361238031037259339522879969820697),(118,70126220946838673094656133),(120,10330559522981749661704),(121,1153045213423575185),(123,118211795796063),(133,4612172442925433061408),(134,29319845722921222178856985),(135,8265100717856723771444),(145,8191322759755786788996),(146,2453374650066725551208453027053666773846138888),(147,1080987620459790493),(148,436884902009806879),(150,4503172830366779974592985813885070),(151,326707630253518710233325391745822972084357),(153,9334921798841399500947),(155,32644834507255021478117396),(156,77380107905922524633079953),(158,1071983720276877513),(160,812122821762973238486863740936),(162,711647910324084761),(167,279803768798005843495060226080),(168,8302034753246612136081),(170,1030000268824805644656580304964),(171,1013427027905249413),(174,544759510679549850211432243333),(175,37783101282028116576018457),(176,7674705809612907577480),(177,68007944125088694094856325),(178,4462645154197428393775879282729105),(179,954873078675611673),(180,76473413496171707852316829),(181,125908377215139),(185,10330316306611035054088),(188,15975317252734615683097),(189,2292169806059954760060801288298528),(191,9445746393866841956512),(194,240188780625112005493976850464),(195,9445872506201683009693),(204,240188780625107498595814596640),(206,2398355985198288732180),(207,3726625148993387438105),(208,1139542661952872654),(215,8855450585157538005193),(219,1085469776657268881),(220,983009019246974761539977084953),(221,4612122914324513988633),(222,954875284611965093),(224,1080950232232017972),(225,8449478085502699847732),(226,9445746396066402181280),(229,9445746390018416697501),(231,1139516820879081524),(232,869287647755051080),(233,12986944727638819987481),(235,92919806599220),(236,69218419633342799179481140),(238,846776247359053957),(239,279803768724218845756121055249),(240,125905155432500),(241,774711505958502453),(242,1026915284316102788),(243,1026913085091250229),(244,1026915284114505781),(245,517493092560658185006933549073),(246,2292184663456931943283924251574304),(248,16711745608),(253,9335137996365679403184),(254,8486358058452854882472),(258,16711983273),(259,16712073328),(261,71335183677961896652873934),(263,77380144799411770892746909),(264,11806208974138261053457),(265,1040455223679312073),(272,122113314206249757130006560),(273,1026944425064693790),(274,8781695141207789461705),(275,152464114477142015958780081212701322723377),(276,1769972931565568044),(277,16711352344),(278,2039990),(279,37783101282031965873807433),(280,11806425149670160539665),(282,84628054292737532555853841),(283,9445872508950931791924),(284,102266259734690),(285,96725429056282854917668884),(286,1711436584655921197),(287,16711680064),(288,257518127491198470972730712072),(289,16711975012),(290,105016045478050),(291,77380587498732848208527522),(292,64987142326133364151984153),(295,16711942240),(296,68010121102126211715899504),(299,626464763342024317485643481222),(304,61964864567030738534408327),(305,1376296),(307,1139534415213011092),(309,106115556941876),(310,8080633278767754698805),(312,139104865755329),(320,1013428127954231497),(321,53171412006145085557749886066492489732),(324,8449599697538193727694),(326,103366039478324),(328,277330607695589446404731625488),(331,544751954487240799467821211788),(337,77380587593311189430714528),(344,8892402627247341117606),(345,16980385985),(346,12282388532),(347,12550823988),(348,12013690932),(353,1387177408666705956),(355,999917325649174660),(356,77380587593311190034694304),(357,4219236426774196490002951008534662),(358,103915862663220),(359,9335137989766461972661),(360,103366039601204),(361,97867541938228),(362,846774597487591476),(363,103365100077108),(364,4361245489508903837087314719416453),(367,76473265944715673285705885),(369,1013428127953821748),(370,1139543211641413805),(372,77378373745313420347080756),(373,9187564039927376830671),(374,1139543211977195725),(375,1013428127752904905),(378,103366375022644),(379,4612140917726900461600),(384,2031769),(385,96725429056282854917644313),(389,8781690634858913194150),(390,42041723942457465297727444645611544721),(391,9445602249538486378641),(392,7708127775836507266100854308544520),(393,103916399468596),(394,106115557072948),(396,139100905775156),(397,103366375276596),(398,1139511321575858228),(399,851275997957562420),(400,9334921801041160978591),(402,100616321007668),(403,8449455543861774262324),(404,103363288014900),(405,1139514621251829917),(406,864795044049289269),(407,136905372475561),(408,959382182505422900),(409,968391031027605556),(411,97868145918004),(414,8892371093253386739848),(415,1139514621251829812),(416,1116996073962913844),(417,1085494519158923462),(418,801728704870916148),(419,1031422181135917108),(420,1139516820878950452),(421,860288145685758111),(423,2039913),(425,103366375145524),(427,9335174030109158121524),(429,1026937826451808308),(432,3925101313739088712783034078501311690052042784),(433,959382182840803380),(434,16980582593),(435,1117002664724045849),(437,8043748802220925706402),(441,104465886666804),(442,77380144655278989489971345),(443,564567155770944674382266662964),(445,99136086640987943949901891),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,11953868506667541897220),(454,11953940565911115702276),(457,76171182117838041391014084),(461,8117436673482284015668),(463,1117016417478811854),(465,1139543210634780829),(466,70126147096801535897665589),(467,70126110248358183530209478),(469,1153060607525888052),(471,8560226112736668975239),(474,720660062750679092),(477,8560329705974398378119),(478,1035941177416278150),(479,1035945575865442438),(482,1031424930250530868),(483,76473450434668909953187892),(484,7121294493398116614196),(485,5608481308422950846488),(486,1135044011402985664),(489,70125630574459422934057092),(490,8855121764102300934165),(495,103364630306868),(499,15053020595190753755202),(501,923326993851793540),(502,12282175620),(503,72846082535909921343668276),(504,932334193106534532),(506,2292152473388800928553180386721800),(507,986377388634980484),(508,139098758209588),(509,279803768023161519357078741012),(513,1711436583582441549),(515,8560320698774203703348),(517,616566985794377865345715175477),(519,626472622134718654160500687036),(520,4868332964281059952614886513688712),(521,16912449632),(522,1139535514053419196),(524,58491711151697928902122291996607635481),(525,131957302001805),(527,702645114753810485),(528,58492846981491014014678061379697770512),(530,1040453574143418569),(532,14610330271413866733609),(533,1117025213370474697),(537,14966915271),(539,594269556280102503889909751829),(541,117111142899764),(543,8892371093253319286929),(550,117110606028852),(554,564565040962561201013148123189),(556,1031441424602669108),(557,20771459326487225480858085001590751248),(574,25692551678678227757473798),(576,8855446084306689687696),(580,123709756727431),(581,250090487439953610268752379912),(585,16912449560),(588,12544240882069075992596),(590,2048763558144980937535400400125972),(596,107),(597,923348437818286213),(609,9335137992517186986129),(611,1117002665260949529),(612,954848891298914397),(616,9335137989766461898914),(617,14942340134597927993410),(623,106389051190796770332639261),(634,1139540462795194525),(645,9298167940976609992911),(646,1135030266232471708),(648,37782916796577929780002845),(651,869298643609600052),(653,139101174472756),(672,8855482117502896029894),(678,10330559527381406916633),(679,76473450434700800018735264),(683,240188780329932567419241570324),(685,15384980920974782668825),(686,9298113844446847803421),(692,1261061226876837905),(696,122060220711091),(697,4132570614954423861292),(711,257518126937652015980712460305),(725,69218862422775455957721223),(733,3246919725036272295953),(741,4612194975767178092576),(743,2271899778577775274351287710793772),(745,307042076661112988414421516332),(752,16712081633),(753,279803768797938268057018507284),(754,436884901539864605),(755,1135039063399366828),(756,26598581879519061104295944),(757,1135039063399170220),(763,1648379043718479921),(768,8855513641600037798089),(769,123160269267102),(770,131407076245678),(772,12544348973408136634388),(775,131956831281231),(782,29319919473868719998107673),(783,4612194980714175078429),(805,1085494519158907081),(806,136905372795073),(814,14020088505352482988085),(816,7674638256168252850309),(817,8560226109437931724809),(822,563003284097769503),(823,5192893615154119108663922715328674),(824,141304224686144),(833,96718677764131257546350633),(840,495449289687171103),(843,626464157218677831915835392145),(844,250090486259217874363265220616),(845,7140220300586809573379527779024904),(849,563009331411771440),(850,1878051628054650948),(851,229252201357332),(853,11806208974137992618001),(855,3547445),(857,574469165850439041660637954184),(861,3449113),(863,3514649),(864,3547417),(865,136353871749144),(866,3514653),(867,3579051200253008257049),(868,58337681351883070110957725),(869,3547423),(870,3252517),(871,1265567024185417748),(873,224853215207430),(875,3449129),(876,3481897),(877,106389641527147772021833753),(878,3547433),(879,16644759576),(881,1783483730447679532),(882,8449599695888791535749),(883,1842030525603495980),(884,7121267469051774681250),(888,4612194980714644938793),(890,235299515310100),(891,209460522156052),(893,1878047777884643353),(894,999920077985456290),(899,3547457),(900,3252549),(901,3252551),(903,3252585),(904,3318087),(905,136902150586440),(908,3481929),(911,2515281263158786803703400460992540),(912,14942340130748496445506),(913,14610298737421724516418),(914,3318097),(915,3318109),(917,8412674679794329354372),(918,10330613577174005055513),(919,1878051628054650900),(920,12138412504199987634217),(925,2031640),(926,1387177408263856153),(927,1040457422434017446),(929,959382182840967301),(934,77380587498735597725696160),(935,72846082454832482526281868),(938,3449189),(941,846776246755074181),(942,9335137998564702724284),(945,120960574529683),(946,227056533880894),(949,33249039131141550371225632),(951,1080981019094589574),(952,3481969),(954,77378373722796522057474193),(956,136905372770529),(957,77380144655277888233537695),(958,963859390498128004),(960,4058707070319363227680),(961,154489773064252),(967,1139547059999326365),(968,126453636186244),(969,2515281262251981731506388558430236),(973,262470492037476332793191841836),(976,4612172457768235859988),(980,8560329705973458854023),(985,586846752337617685905454735428),(991,1335320),(993,29319845722927818644643860),(996,968358042323173508),(997,684627416702812184),(1004,14056927926662725967904),(1005,152458630924802334858062705820768063848457),(1013,118211795386437),(1016,8302025743298712567953),(1023,4612122896730717134873),(1024,13577312602188096856112),(1028,26598766387497142648471569),(1041,111225787599531549271654441),(1045,626470506219336877185846263984),(1046,1008906932516323424),(1048,1080982118337757316),(1049,9150490364358582894632),(1050,240188780625111979652970348552),(1051,15385071003414905135145),(1052,1085494519158989007),(1053,131955824992388),(1054,1387164214124421140),(1055,123314344747336099095494722),(1060,131954348261448),(1061,5192923328738667914020240177209492),(1064,77380144799410672321093833),(1065,1139547611097202752),(1067,140754200436905),(1070,2535581005434293326926520235851801),(1071,2292152473388800982618916373340180),(1072,11363577191111498047513),(1075,122113314174702018944639008),(1076,1139547610023682263),(1087,574473397090807682966138028164),(1088,812120101089506725772176728089),(1092,138555176222816),(1093,240186966387751274321839071252),(1094,4462657532085520261415322724122737),(1095,8892362091552025682056),(1097,53171412006154455839760145351451254816),(1098,2048763558749443847342714987479060),(1103,8302034753246343700625),(1105,37783101282031963524595732),(1129,1711436585125765173),(1133,7933059328929877647522),(1134,136354073264332),(1139,136905372770497),(1141,14905446628855839596585),(1145,106389051217826615441088529),(1146,106390084249006641368006681),(1147,9445818456959444811983),(1149,136349240836228),(1150,16912687228),(1174,1819512527936544812),(1181,869299743725289634),(1186,1035942826683719814),(1187,170158797699025016560496725929642284015641),(1192,139101174259764),(1197,1031445275242373253),(1199,89464680084040120937947153),(1201,66498188942734347585355909),(1206,15385147560759407583300),(1208,72846304058987637320040653),(1211,8560329707621518287023),(1212,3416445),(1213,3121505),(1214,136353871552644),(1215,37782916796577930048897056),(1218,37783101313563760603562032),(1219,1387141674135953433),(1220,29319845722925069865525268),(1223,3121473),(1224,33249039131139350811099168),(1225,3121461),(1226,3416405),(1228,1135030266232430748),(1230,3514721),(1233,77380144830940816776732848),(1234,3247009800328159985684),(1235,279804977834505925314868682781),(1236,990909030104408265),(1238,140754200436937),(1239,118211795525765),(1240,10330573038178879610887),(1241,959379434061930644),(1242,8892344059559316570269),(1244,16711753897),(1245,9445872508951536042172),(1246,262472608284849956900842233900),(1249,7933005284632488460420),(1251,120960709206164),(1252,1441187618913247257),(1254,1139527817807241364),(1257,3416373),(1258,9445872508950931939516),(1259,9445872508949925167261),(1260,995412629462950021),(1261,2793781),(1263,8892375584755768656008),(1265,1153060607593250925),(1268,72846562326919316090921136),(1272,209460992057364),(1273,25692072022796618007052313),(1274,563000534513197076),(1275,563003283292266521),(1277,4612100382582011887636),(1279,1711436584387518493),(1281,106389641527148872808505361),(1282,58337607564905675761123487),(1284,1720435537305149471),(1286,7822320290747717984280),(1288,9445818456958840709280),(1290,10367484548974702526484),(1291,4612100385331260686367),(1294,16712081601),(1295,711652310518341665),(1297,3449161),(1298,10330613570576129982489),(1299,3995892212767469942516154976436232),(1302,16980582641),(1306,1031442526463664276),(1307,37782916796577930048897104),(1308,37782510954696409776357408),(1309,37782510945687010961489952),(1311,968389382498754719),(1312,1139531116677685405),(1313,1117009261793714201),(1314,89464348029142593159110694),(1315,227807566732794247322431291400),(1318,309517654397557393561750044704),(1319,13577312604388730609711),(1320,16980582625),(1322,2398355985748044578848),(1323,2398355985748044546068),(1324,106389641527147772022104089),(1325,5132024103121147955450897218740386),(1326,15975276702193544232968),(1327,12986944725439259861017),(1328,279803768798005822050959261713),(1329,12544240884268300673097),(1334,69219231389185426411004063),(1335,812119194395110487953636663321),(1339,4612100396326712680473),(1341,1950105372258115613),(1343,1139534415213011140),(1345,99136086609449551411879961),(1347,12544200349672429494297),(1349,2109610786955935926285395390889992),(1350,15385039467768931754009),(1351,122060220833927),(1354,9335178533710866424028),(1357,9445872513900143747292),(1359,10330793722806957973524),(1360,17614238560735380151424580822902341649),(1366,1387155418031357977),(1367,139104932995304),(1368,2695449),(1370,18777394181735045063180685702429089812),(1375,240188176162202172338382995464),(1376,1531332181107580948),(1377,9335137974922383736992),(1380,3394597273061157969940),(1381,1265562078732263444),(1382,871547570167862407739535269919),(1383,2629913),(1386,9224241334949502181530),(1391,66498779238544706425299091),(1392,62870636653085369849487502),(1398,37782510945687009619083295),(1399,1711436585461653596),(1402,7084252354570109820981),(1407,118211795779732),(1408,11806479192864883712025),(1409,2292130184724220264900957787332628),(1411,131951194325124),(1412,954848893111279748),(1413,4612100385329381629981),(1414,106389641527145573804253216),(1415,16711950529),(1416,136905372795105),(1418,30527775292244086824968224),(1420,20771479621279251839931340023090495532),(1422,26599504284276740992434184),(1423,26599504284276191505096712),(1428,123709756727494),(1431,16711983305),(1435,136905372737737),(1439,8486502191235465855176),(1444,9445818456958974943392),(1446,9445746396066401747101),(1449,58337681405932862709162129),(1454,14056855885013754445856),(1455,8892371089404626256068),(1457,8560320698771720708229),(1460,120960709206149),(1463,1139534415213011077),(1466,614083246923103757624075853969),(1474,279807093712985176152765308945),(1475,72846082459336082153635976),(1476,66497856797758229383905413),(1478,70126110207819738898301060),(1479,240186966941018479197985865736),(1481,1441187618107940889),(1482,1139534415078768788),(1488,1135033560404074557),(1491,9298185943824139460677),(1492,125355601207437),(1494,62871559003799854209179781),(1496,15089914069593136472110),(1497,1117009262330716185),(1498,136353871044703),(1499,136353871749150),(1503,869296994543485073),(1506,1044949476249747589),(1507,2109610781212689651809977171755033),(1508,11806425149670160670752),(1511,1711436585126027349),(1512,89464347903039054343864345),(1513,16644759582),(1514,62870046285209169761992837),(1515,1117018059497611305),(1516,12986944727089064615968),(1518,1589821251902939156),(1519,29319919527920164816551956),(1520,8782540869556344792471200375939080),(1524,1117010917369323583),(1526,136353871896775),(1527,1117010917369585759),(1530,52896666541324006669254792),(1531,1139527817807634633),(1533,136353871749252),(1534,1117015317564457119),(1535,4612122914324849532953),(1539,1387199398966370324),(1540,139104932995301),(1546,120960709206212),(1547,812122821762932697843544301585),(1550,8781695141208057897161),(1551,990910129817288852),(1552,57124991896516264173182984),(1553,626470506403660189539518193826),(1555,1441220604597854240),(1556,108312969494662),(1557,84628054328766330044620820),(1558,4612100385331193577503),(1559,119688268305299409180672066),(1560,12986944727638819995679),(1561,990910129816248341),(1563,257518126310462717474587705352),(1569,4612194980714980483113),(1570,27808540860936797768851464),(1571,120960574963845),(1575,9445602263833748308143),(1576,2109610787560398836092709978243080),(1577,27808540860936797768851476),(1580,9445818456959444811977),(1581,990909029500035205),(1583,8302025743298712903840),(1587,9445872513898264404125),(1589,1031441426750709908),(1591,187470759501844),(1599,122060220809351),(1600,9335137996365948010660),(1603,9335137999112780685444),(1605,126458468614348),(1606,1139528917520589001),(1608,1139528917520195737),(1609,8892375592454497796232),(1612,1013427028240867476),(1613,100616253898804),(1615,1031441426146336915),(1617,136351724068996),(1621,111225344864159681416273961),(1622,819738700769828885),(1623,990910129816969369),(1624,62871706577752443885592712),(1625,72845344589573134576918664),(1626,8892362086054467592393),(1627,11806353092076257116189),(1628,14905446628856040955950),(1631,8412399899736201928725),(1632,1031445275377049801),(1633,9335137994715606622356),(1635,8892375602350102446216),(1636,76472970819349935096955080),(1639,16712081637),(1640,1085493418036633764),(1643,107599010140684363212816420),(1644,37782916796577929780437024),(1649,1116978479696093205),(1653,1117016417478754461),(1657,77380144848943670346776751),(1658,871584748436930410112016973849),(1659,77380587539282836839481501),(1660,7121298999746992775313),(1663,1080990367828746281),(1665,13577312604388730724400),(1667,70126184003803232857030790),(1668,9150598490336890831049),(1673,106389641527147773028409361),(1675,77380144848956864352297136),(1677,1139547060267884750),(1678,77378373745326066140283042),(1680,139104932905056),(1683,84628386437713650757304337),(1686,140754200338633),(1687,8818584112559025389730),(1688,2292187139941215097370564656316460),(1689,1117024664284897353),(1691,8855482117502895767718),(1692,9445872513898667016349),(1693,84628054328779523714351121),(1697,111229919670200760267186217),(1698,9150544413602230616196),(1703,1000289707808124493122297569312),(1704,15089945617330784911409),(1705,124809201172684),(1706,1153060608063275196),(1707,1878056573507805204),(1708,1589819049121095700),(1710,8560320698775479427205),(1713,66498779238544706290983045),(1714,1139547059999383758),(1715,1441255788969713689),(1716,8523413689382341042342),(1718,633901773564576422044139577501),(1719,1000352269719303060980098236441),(1725,139102919499972),(1727,1117002668414541833),(1728,77380587593335930254500013),(1733,1035913686403522593),(1734,1441187618040913952),(1737,1085487370991116421),(1739,30528955906382802373124125),(1741,4612172442924828844057),(1744,71946574860354445309009380895604547592),(1745,122060220833990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a008c0110031 0x1d6c00c4023857e 0x1b6036801888d3 0x62151c2a30031) (w 0x77400c4437886e 0xb3e167801883bb 0x6215fc2bf10fd 0x26400c40d781ae)) (q (w 0x26600089188033 0x4494447f9242 0x12463838892891f 0x154a0d7c45d035d) (w 0x5fc6758b4d1a12 0x243c1b38c2a82ff 0x384521811888bb 0x2d744ff449b8152))) (q (q (w 0x316c6a244bf89c2 0x13be1828656898b 0x140e62d80cd07d5 0x1f7a29fc4831351) (w 0x1e422a1c827005e 0x1516080810916d2 0x94612886070025 0xbbc29f85450426)) (q (w 0x84c45b453f8906 0x26a414082510a7e 0x212446a42518906 0x120c17780128a7f) (w 0x4e12884f709d6 0x4c59b8281073d 0x13f41b5401384a2 0x65c107425189da)))) (q (q (q (w 0x2dbc6438a7e841f 0x2552140c0130eba 0x2c7a177c8bf0022 0x25921cfc0570712) (w 0x6c167893f0282 0x6ac0598376859f 0xb3c4b484d9127e 0x201413586a5099a)) (q (w 0x1ae435e8719073e 0x161402b81ff0712 0x126c1bb40b39296 0x201449f826b0356) (w 0xb3e26684e509b2 0x338c4da822f12c9 0x15c08888630232 0x338c135835286ef))) (q (q (w 0x24fc0bb81150152 0x7fc08882cf06ee 0xb3e059894b00ae 0x24fc05481770229) (w 0xb3c4b4801b0692 0xd0200dc0570166 0x2ce43183c90212 0x22fc498801b110a)) (q (w 0x5c4618401b85de 0x24c400d86c282e3 0x290c361401b917e 0x24c445f848d0036) (w 0xb2e23d82ca8037 0xb3e5a48d1b0aa5 0xe442eb85a30acd 0xd4e26983608683))))) (q (q (q (q (w 0xf821b0c48f1261 0x1dea1bbc5a31b26 0xb2634082c90642 0x1a9a190c48306c1) (w 0x16444aa43918612 0x3e41b0439f87ba 0xc843a18c9f160e 0xf7403a840a8793)) (q (w 0x5ac1c088fb070a 0x1d0c1ca8331193e 0xc861e485a30642 0x1841ee83b306c1) (w 0xf241ca85a30642 0x354c2ea820a80c3 0x7420f420b8a1e 0x117c105848518d6))) (q (q (w 0xf741eb840d08ea 0xc862d18061072a 0xe546468d7b0415 0x31aa198ccb50b46) (w 0xe54037801d0046 0x60c5da84be8047 0x1f7c4b4893f100a 0x15bc22086210c7a)) (q (w 0xe5400e802907c2 0x4c51a85a300c2 0xa651a816b0246 0x143c66881c70ffd) (w 0xf2600983310982 0x24fa1f0c5a30c85 0x1f7c4b488050792 0x4c198802907c2)))) (q (q (q (w 0xcc6498802980c2 0x26642ea86790c49 0xefc1e88435166e 0xa419880011a0e) (w 0xa62d183950642 0x18c1a0888f0a1d 0x31ac66182bf0c6a 0xa4001800b04da)) (q (w 0x2e2d18061072a 0x18d42438d5d01c9 0xe54005849f094e 0x3a005c5a300c2) (w 0xe0c1a080631926 0x1d8c31a8485074a 0xe540b5849f12b6 0x16aa014c00b0b46))) (q (q (w 0x241d2838308be 0x168c1ca816b090e 0x3c22f83ae80c3 0x18844d688fa801f) (w 0xe041c283d70ace 0x5ac0308c6b019a 0xa428284f3001e 0x1861ca85a30016)) (q (w 0x13cc030802306ed 0x168c1ca800b0052 0x3c20383f08017 0x31ac06c86350012) (w 0x168c0b580e11366 0x261ca800b0876 0xf5c24f84750415 0xe041f583f10706)))))) (q (q (q (q (q (w 0x2c21d85a302d6 0xea004c009072a 0xd8a007c00f08d6 0x22011c4070c6a) (w 0x2c0118395001e 0x31fc1b040098b46 0x5ac2d1802307ee 0x2c24f84c10876)) (q (w 0x260048485072a 0x28d2005ccc11261 0x22fa007c931013e 0x740078b070212) (w 0x3e0048931146a 0x25542aa85910725 0x2e0058009072a 0xe7a011c69519ed))) (q (q (w 0xe546608d65075a 0x2e498800b001e 0x358a007c25d0ae5 0xa62838323034e) (w 0x63c01dc4511321 0x18e27284ee80c3 0x159a04fc0bd1a75 0xef206cc0bd1582)) (q (w 0x3162072cb290912 0x10741b5420b8cfe 0xfcc072426d879e 0xc6433940e58002) (w 0x13f44ea42bf8cfe 0x23740008c8a8643 0xd0629088dc8663 0xb5a1b1c3670fbd)))) (q (q (q (w 0x37c16c436783ae 0xdde07a893085b3 0xe5c1ec801d15fd 0x1574403401d885e) (w 0x15c1fa43818992 0x7b424887768707 0x23ca1c2c2871956 0x364c1ec43938a32)) (q (w 0x87e10f8262873f 0x22fa1d2c24f127d 0xd841d280fb161e 0xefe28d82d0875f) (w 0xde21e4c63705a1 0x77214cc68b0532 0x1a0415141dd862a 0x31c15c83be8547))) (q (q (w 0xae60f08468818f 0xa8e4a882a300d9 0x7640eb89c31719 0x1d42d881d113be) (w 0xe6a0e8c3c101de 0x34c13581a305d2 0x1334296868d0702 0x216069808485d3)) (q (w 0xa8c08f83671061 0x280a063c0c70a36 0x1edc28e8aef12f6 0x252c47e82e9100a) (w 0x14fc06b81ad104e 0x1d407a81d9018e 0xd441e089b900da 0x1d6006852d021e))))) (q (q (q (q (w 0x2462063c1f1121d 0x14b40878943018a 0x12c411740d38002 0x31c06989211296) (w 0xebc03a852d021e 0x3d4412407586c2 0x25b4401874702e2 0x2524258838901ae)) (q (w 0x1d44b28713123e 0xebc296810f06c2 0x2ce05988be80eb 0x1d61b08075040a) (w 0x1d447e83650165 0x68c042407586c2 0xd9449084db100a 0x216266852d021e))) (q (q (w 0x1d404280d70701 0xebc296810f06c2 0x248400d8bd280eb 0xcbc487852d021e) (w 0x43c1b0807503a2 0x22fa00dc3af0a5a 0x5645e9407581f6 0x3bc1da8830810b)) (q (w 0x2ce3208687035a 0x34e32086871075 0x12b4301848107b1 0x15c4265826c821f) (w 0x179c5d48135021e 0x18cc31c82b70b6a 0xa3415c84690652 0x2cc00088550c86)))) (q (q (q (w 0x143407a81dd000a 0x35c1b280930666 0x15c2059c6410d0e 0x17ac1f48603077a) (w 0x16d431b82cd0ada 0x2cc1b6806d068a 0xc0ee809301ea 0x1904321868701a6)) (q (w 0x6c180800106ca 0x6e1d7852d06c2 0x98a036c20504c5 0x3ec45b405f80be) (w 0x2ce1b080938002 0x34e0ff85b50c85 0x24da06bc0f51041 0xd8207ac001161e))) (q (q (w 0x3e43e4410f81f6 0x4d610d8262823f 0x120c646825706d5 0x9f437341718766) (w 0x2ec41ac835f066a 0x22433741a39b1a 0xb942688c231276 0xee01d8964835b)) (q (w 0x74627081831475 0x287c40e81750fa5 0xca40b1814c83b3 0x63c3d6414d80f6) (w 0x6443e941638f32 0x2fd416e41dd8316 0x1ec1a5831f003e 0x81619b82d105a6))))))) (q (q (q (q (q (q (w 0xad43df83cb0f96 0x374102421b8276 0x86c0c7884d105a 0x7740b1810301fa) (w 0x43c0b682b503b2 0x11dc093812e82c7 0x19843a7846508e2 0x49e04680dd00f6)) (q (w 0x328c5838b370595 0x40c0f7825f024e 0xd3416e808d01fa 0x3740a6408d856a) (w 0x40c083831f0efa 0x1dc0b0412781fa 0xc6c0a5885703fa 0x11ec59b86850002))) (q (q (w 0x6fc00688631936 0x40c0468127000e 0x44104007856a 0x5d43ef400d904e) (w 0x5d44104077904e 0x58c00380770002 0x1da046c10f02da 0x58c003808d0456)) (q (w 0x1f7a003c16d021e 0x40e087808d8456 0x62c0a281070f55 0x1f7a003c0070206) (w 0x1ff2093c8050302 0x49c00081030302 0x94a003c10f000e 0xafa081c40f054a)))) (q (q (q (w 0xc82087c5010bb6 0x224c29d412f8cfe 0x52e0008854828b 0x1e420a6c8fb06fe) (w 0x218a0b0c8630002 0x1b3c693414b8296 0xfc41fb833082c7 0x98a0b0c16107d6)) (q (w 0x11d40d741758b62 0x59e0b38a0c8317 0x2cfa099c2bd0265 0x469041af8002) (w 0x7660c98260837f 0x5420eec3e912e1 0x69c3ba415189fe 0x81615a86e883fb))) (q (q (w 0x269a10dc0131055 0x5ac52d42578962 0x97e1be847c82d7 0x10da130c5b90b9d) (w 0x64c446426d87aa 0x4b60ca812c8547 0x116a04fc4b5013d 0x96c0bd42a589b2)) (q (w 0x96e25b894682f7 0x106215bc18f1115 0x16bc13142b98966 0xa7614e8262857b) (w 0x98a14fc29f04c5 0xa4c13141d583aa 0xa9e15382628527 0x98a154c2a904c5))))) (q (q (q (q (w 0x16cc13142bf8b52 0xb362d282628597 0x98a168c59304c5 0x167c13142e98b32) (w 0xaae15582628603 0x98a14ac29504c5 0x1ac131407180e2 0x19e033826280d7)) (q (w 0x98a02dc05b04c5 0x7bc13141d783ae 0x7ce0f9826283df 0x98a0fac1f504c5) (w 0x1bc13141db83b6 0x85e10b826280df 0x98a10ac21504c5 0x864131421d843a))) (q (q (w 0x7960ff81e48433 0x79a0f1c1ff03c5 0x7fc15741e783fe 0x7fe0ff85b684c7) (w 0xf5a157c4b50ab5 0x9340f1431b8316 0x1b220f1c56b0ace 0x8f4148424d9276)) (q (w 0x2e1a104c20d0412 0x83603d82ab0352 0x7c11ec10102c1 0xb740ea893a8523) (w 0x2ec24b431f826a 0x191c1918d388177 0x14ec28c883e8643 0x5340f143298a7a)))) (q (q (q (w 0x10c43d48bad0202 0x155409e85910c02 0x4de0e68136829b 0x78e00080b30fad) (w 0xa7e14f82950471 0x259420784511a85 0x26ea197c351127e 0x148c1a043338ce2)) (q (w 0x273408484c4866f 0x24821a0c4830a0e 0x1b0445f83410e5a 0x201433689690f2e) (w 0x37c25243458bca 0x1e3c4908483073a 0x1f4126434b87d2 0xa9c10a809d03de))) (q (q (w 0x8e40988160849b 0x582098c1f703f2 0x171c41b40cd819a 0xe45e2816083f3) (w 0x16442aa86010862 0x129a01cc3b1027a 0x316a066c109019a 0x37c091434d93b2)) (q (w 0xc041d886b286cf 0xde6623841e86db 0x190a1bec3a115fd 0x287406942cb8596) (w 0xea407b437f8002 0x8e415d831e81ef 0x4d414e829303d2 0x4d618081f5043a)))))) (q (q (q (q (q (w 0xc920f4c10902c1 0x87214ec0e3135e 0x291218fc1f505d2 0x97613b882304ba) (w 0xe321cdc2f90589 0xaf4557438d8e12 0xb741228216873b 0x24621680908743)) (q (w 0xc5428b81ef0409 0xc560ba8d16840b 0xebe27e84ed0661 0x159c64081fb0379) (w 0x2a6c173862f053e 0xb342ea814b1376 0xb9e29188f6837b 0x15ec31387b30c55))) (q (q (w 0xba40f985fb052a 0x360413186288767 0x24425742638c0a 0x11bc2ee86288123) (w 0x7145088330876b 0x1ac0b041c59692 0x35441f3405f80be 0xef6047833080d7)) (q (w 0x2f3c681804b0c35 0xefe4ca86088097 0x91616d82450429 0xaba16dc2a719f1) (w 0x3143ea42af8712 0x872062c7cd0fba 0x876174829503e6 0x176034805d0479)))) (q (q (q (w 0xb5214ac4ad0955 0xc9a1e5c0dd1712 0x1f6a193c26b0382 0x19c58343cf80a6) (w 0x37c37243d180b6 0xf8617f8af487ab 0x107a1f4c3b116bd 0x1bc20684a10a06)) (q (w 0xec41ee83d70082 0x1060a5838f0906 0x24ea1ebc2cd1345 0x93416d809d0496) (w 0xef404d424b854e 0xdd204dc1931966 0x26a126c6810646 0x119c19843758556))) (q (q (w 0xef61558cb30136 0x146429881a3107d 0x14cc0d183e687bb 0xae20d1c5150896) (w 0x1c1435d82b9933a 0x17c403043e78e02 0x1d440a240618a32 0x1cb435f86c10e0a)) (q (w 0x1144258800111da 0x5162548bb7031e 0x2c20a7c519029d 0xdea058c4d7028a) (w 0xbcc3a4806b1446 0x39c0be853b029e 0x2c428e833b0252 0x12a426b84cf08a2))))) (q (q (q (q (w 0x81c4b240b18962 0x1cb2058c0b1028b 0x53e29d87510d82 0x1aa1bdc18f0966) (w 0x2fc4c88781088e 0x2eda05fc19d14ae 0xfae05880c70596 0x2fc06382cb11f1)) (q (w 0x63c1f5851d0676 0x135c26784b3017a 0x1b0a1f5c0b10952 0xfac06383f18596) (w 0xb2c4b240c78162 0x2c605880c7121a 0x2c4063c22d117d 0x1140c983bc8163))) (q (q (w 0x66628c819887d7 0x209c0388a410779 0x5b40c8817d0f6e 0x2c41ce88be877b) (w 0x4741f587b687eb 0x110c19443eb9a76 0x1d4411d879b0dce 0x1afc36089d30e0a)) (q (w 0x209c52083eb0d72 0x23e44ae83350676 0x1bfa194c0bd0962 0xa3c0bc43eb8df6) (w 0x20d429d80530ea2 0x8a426984430dd6 0x27cc17d8cb90f36 0x25743038329033a)))) (q (q (q (w 0x14e05e84b111f2 0x1e5c3ca86c10571 0xf9c1ae85f70cee 0x181c5f78107104e) (w 0x1da41fa80530672 0xe744ae88f90e42 0x66426784d70162 0x243c25880530672)) (q (w 0x133c26b80b1073a 0x1f7c07d83f482f3 0x5e6058839d02f2 0x6660c783bd0fbd) (w 0x26e039809b0f6d 0x1bfc1af821104e6 0x20fc3cd8bb10d4e 0x23e44ae84d7099e))) (q (q (w 0x2fa2108c42b017a 0xae61fa80b1073a 0xca641f8bb114ad 0x108c224828f0d21) (w 0x1bac083882706f6 0x146452b82fb0452 0x23e44ae86070652 0xfc405e82b9033a)) (q (w 0x2c41ce819902f2 0x9e404d422987ea 0xadc04dc42b04e6 0x9e605e84b31482) (w 0x1a440fa85ef0561 0x14741bd822712aa 0x135c2678279104e 0xf0447c895d0c0e)))))))) (q (q (q (q (q (q (q (w 0xfc405e8199033a 0x209c520809a84f3 0x17d433b8781068a 0x8a404dc2790a32) (w 0x6640bc83f10572 0x2c6058839d07ea 0x135c26780530d85 0x2972029c8bf0332)) (q (w 0x28244c887970786 0x14741f38b9304b2 0x1b7c05e8107104e 0x12c40cc88f912ba) (w 0x2c402988bf0672 0x1cc1ba87b680a7 0x11240a741798856 0x2904108851902f2))) (q (q (w 0x66419a833b104e 0x243c45f83f10966 0x2ec43af414f80a6 0x25740a7858b14ae) (w 0x2f405881990c0e 0x14c48788bf07e2 0x53c19c809a829f 0x14c48788bf07e2)) (q (w 0x2ed401d40538332 0xcec5e9403b8962 0x15dc2f7803b0137 0x133434a8cf703e6) (w 0x15542bf852d06a2 0x2c448789551a66 0x8a01dc14b00a6 0x1c4208414f8296)))) (q (q (q (w 0x99413787b70fbe 0x5b40c8818f076e 0x7cc01d85790aee 0x34cc4aa8555029e) (w 0x14b41a884cd121e 0xee02980b10afe 0x1dc419589e30c2d 0x1ac38182550be6)) (q (w 0x146429788930652 0x133c26680bf033a 0x2fa4035c14b09ae 0x22fc1f884b3017a) (w 0x257429683510d2a 0xec029896511f2 0x1f7c1bb88268077 0xd3c01d818f02fa))) (q (q (w 0x35fc120403b8162 0x243c52088dd087e 0x1c60948bb680a7 0xbec5d8892d0309) (w 0x110c3a0872700e2 0x1e4c27480718a32 0x492058c8f912ba 0x243c3db8d7f08a6)) (q (w 0xd2c5fd4125898e 0x5f60fa803d11ba 0x61625c895505d2 0xbcc0c8c2590ae5) (w 0x4a4073899105f6 0x666413851d0676 0x1014225895500a6 0x61405883e307fa))))) (q (q (q (q (w 0x193c48784c7117e 0x32443ef818f0276 0x2c601d89210c0e 0x22fa0c2c341117d) (w 0x25743c984e900e2 0x29040cc407191f2 0x25540fa803d11ba 0xf8c1fe844b117e)) (q (w 0x15fc263890f0c0e 0x1f7c0c781850162 0xf601d89211922 0x12e445f817d12a9) (w 0x2c42bf803d00e2 0x193c0c2890f098e 0x32443ef818f0276 0xca01ec03b1242))) (q (q (w 0x353c3a487111446 0x63c28e812914be 0x1e4c2028bb708a2 0x23e44ae813b00c2) (w 0x1f7c4b284c7121e 0x2fa432789211922 0x18601e803b117e 0x307c038c1090edd)) (q (w 0x1c4445f8033070e 0x1d243838a230442 0xf9428a853b0ea2 0x243c263845100c2) (w 0x1f7c0c7895d099a 0x259401d89211922 0x1dbc2504061807a 0x53c0f985790772)))) (q (q (q (w 0x15fc69989550aaa 0xf40c2890f00c2 0xd4426689210906 0x18f201ec03b0a5a) (w 0xe7401e4061857a 0xee01d847e8163 0x114425b8d590a75 0x8ac2898001120e)) (q (w 0x3244115818f1922 0x271c05482070596 0xf4058803b0dfa 0x25f201dc14b099a) (w 0x32408f403d988e 0x3265fd88be8163 0x20142f2803d104d 0x201426d89210906))) (q (q (w 0x1ff208fc03b099a 0xec23f800109b6 0x43fe411f823e 0x311c058841e829f) (w 0xec08f8483138e 0x354250403b899a 0x19b45e9411f8fbe 0x42407e816082fb)) (q (w 0xec0be896881fb 0x6664be882682fb 0xf320cecc5b0252 0xec0be83510a5a) (w 0x84615e86428077 0x237201dc03b02fa 0x28920bec83903ba 0x9f41a941dd8d76)))))) (q (q (q (q (q (w 0x309c1af88671b1a 0x131c0ee87010e92 0x23e44ae82ff031e 0x674241811f121e) (w 0x47e17f8921100a 0x63c02b84b70bd1 0xbfc4e380a9120e 0x137408f847f0002)) (q (w 0x133401d84d909c2 0x28fc2938330833b 0x30541c7866d1042 0x52c00084830dfa) (w 0x137408f819d08fe 0x133401d84d909c2 0x1ff406a87d6833b 0x8a62948a6c81ab))) (q (q (w 0x11fc00080d5138d 0x138426e811f033a 0x47e01d84cd09b2 0x39a0cecbe10ea1) (w 0x13a4221872711d6 0x161c0c8422b8f26 0x112c628899101ce 0x95619d83e3080a)) (q (w 0x1a540ff8d550ae9 0x1a440078bc683ff 0x1b2c0ad400f8676 0x644504879702b7) (w 0x7fc303800f801e 0x63c296894b0b0a 0xcec487835112aa 0x4a417982fb05e2)))) (q (q (q (w 0x33dc0fb88be8323 0x5f42aa86950afa 0x255429683510322 0x14ac21c83b70296) (w 0x8ac1f284b9097a 0x4a417d82f304aa 0x23e44ae852d02b2 0x2554402848d031e)) (q (w 0x133408f89690a26 0xec4878057098e 0x252c0be896482b3 0x25f20bec5850b0e) (w 0x5644138bfd0696 0x47c4b48805091a 0x201408f8969030a 0xa1c22880e682b3))) (q (q (w 0x12f40be800f01cf 0x95411583e50972 0x4a419d82fb05e6 0x23e44ae811f0a3a) (w 0x15c263848d031e 0x25540ac8425121e 0x368438e400f8076 0x114460f83871102)) (q (w 0x63c4b2876f050e 0xb64163419180ae 0x6440c78125087e 0x131c0828a4102fa) (w 0x7fe0a58425121e 0x1e4c1fe840500a5 0x7fc28a852f0a32 0x2904082817d0322))))) (q (q (q (q (w 0x243c263800f104e 0x13344aa8159084a 0x63c47c895d0076 0x201408f8969091a) (w 0xb7c0f38102801f 0xde44e340538656 0x4ec24181110207 0x362007c4cd001e)) (q (w 0x5662aa858d0baa 0x161c5e482f1065d 0x1dc4382815912ca 0x1af435f894b132a) (w 0x243c22e819f0d72 0x56605e818f0a5a 0x23e44ae809b017d 0x135c2678bb3031e))) (q (q (w 0x25940078921017a 0x1ac33a83848137 0x257429683510d2a 0x136c40284d711f2) (w 0x63c04d852f12ca 0x3c4908bb3017a 0x1ae01d811f12d2 0x4f439f82690045)) (q (w 0xd444b2806b17ae 0x56426d88050a5a 0x3c4908bb312aa 0x133401d811f12d2) (w 0x198c34c40238296 0x2f40c781cd134a 0xf6c1cc894a80d7 0x11e402e8bfb00d6)))) (q (q (q (w 0xcec45f88090f6e 0x5642cb83b1017a 0x20402680528137 0x10fc46e85d900fe) (w 0x7342c787b70326 0x290421583510ab2 0xd0c198404d8296 0x2904026894b0c96)) (q (w 0x26c413404d8762 0x56405e852d009a 0x54c0958160809b 0x176403f81d90102) (w 0x11e4520819311ba 0x192c27a833080a7 0x1ac4a583430baa 0xbc440487b708f2))) (q (q (w 0xec405e81290676 0xce4550406b8b2e 0x202406182fb106a 0x63c142801500a2) (w 0xcc203fc1cd017a 0x10fc0298193061a 0x14e0a58a410856 0x1624224870f0e45)) (q (w 0x1edc028807f106a 0x2574035882700a6 0xf0405e818f11f2 0x255402681590c0e) (w 0x14c11a87b6809b 0x147438088270d76 0x2574011804d07ba 0x2f426b84cf11f2))))))) (q (q (q (q (q (q (w 0x25540ac84db100a 0x25a400789211766 0x3e266803b023e 0x120c2508c470161) (w 0x13601c894a8047 0x2082007c00f0dbd 0x2c544a185e50452 0x155c06a82fd0312)) (q (w 0x30544e385130152 0x114414380010dfa 0x39c4a940538296 0x2f43eb80d70002) (w 0x1ae00089070962 0x5ec01a86d3107d 0xfec5818557084e 0x12c42288287031e))) (q (q (w 0x1f5c07380d6806b 0x11fc258806b006a 0x13344838cff00a6 0x254c476894f0076) (w 0x22da01ac00f0002 0x14e00080a70212 0x250c0298d970ff9 0x44a982871982)) (q (w 0xbcc3078d3080a7 0x253c094869105f6 0x22da035c95311da 0x206000807f820e) (w 0x133c26b806b1042 0xa1c01a805308fe 0x255c01d84cd12a6 0x28b40078001023e)))) (q (q (q (w 0x3c000811f12ae 0x1f5201ac1bf001f 0x39201dc223005e 0xea035c68510a2) (w 0xbc410403b85fe 0x93c29282ff0fae 0x437e89c70152 0x26e23f814b1112)) (q (w 0xd404d8caf08fd 0x1aaa04dc00f099a 0x93a053c235159e 0x32fc01d40b1801e) (w 0x1eec00a879c8077 0x5419d8a54802b 0x5b417f803b039a 0x3cc2a481cb0aa6))) (q (q (w 0x1a14035833108de 0x56266877905d6 0xee23284710661 0x22b43d184b5014d) (w 0x39401d87c5195a 0x152c17f8107165e 0x310c4a9403b8a4a 0x401d894280d7)) (q (w 0xee000819700d6 0x1f5c41080bd005d 0xec17f800100d7 0xd444484cd002a) (w 0x24c058809b001e 0x4040806a802b 0x3440b0403b85fe 0x3bc02f812101f2))))) (q (q (q (q (w 0x2c400a803b034a 0x3c04d80351112 0xd62418102802b 0x6dc1da403b88fe) (w 0x98c32482390c0a 0x11bc0978a95065a 0x417583310bb2 0x17e0a588690cf6)) (q (w 0x1ae1278a511111 0x20603584e5029d 0xec03584e50ff9 0x54000800f099a) (w 0x204011847e8077 0x3c26680150076 0x19fc0a381c4802b 0x22fa011c2670502))) (q (q (w 0x2dbc011803b8106 0x3c00a893f1242 0x295c05484a080d7 0x41c41380770676) (w 0x248424182ff099a 0x1ac4b488bf002a 0xfac1aa406b802a 0x3cc17887b7050a)) (q (w 0x1dc46e833b13ae 0x10c05182e7104e 0xcc2021c67f0fbe 0x14940cb820f0a9e) (w 0x1ae404f40818cfe 0xc544a5890f055e 0xc5c3db829f07ae 0x275c2ec846f01e6)))) (q (q (q (w 0x19fc05182e711ba 0x1dc54f409b8296 0xaac29283371966 0x27c3db84c30352) (w 0x26a053c7df017a 0x132021c7df0086 0x22fc4aa8101107a 0x1c044e986bb08ba)) (q (w 0x209c03b8b930dfe 0x1f7c05e804d810a 0x1ac0218965050e 0x54266800f127e) (w 0xd74567845c8137 0x21441380770676 0x155421985408163 0x56c39b40bf85a2))) (q (q (w 0x12f405f894b0932 0xff46a7872709ce 0x144c291833714ae 0x2f44ae800f127e) (w 0x243c19d89650c9e 0x2d8c10c40bf802a 0x34dc0b0897703b6 0x7d416885550776)) (q (w 0x2ca41d48ab48187 0x5442a583310882 0x2ac460b40d18352 0x1fc406840d5813e) (w 0xe2406a87b70352 0x404061894b1a66 0xd8c45f8955017e 0x26c05e813b121e)))))) (q (q (q (q (q (w 0x2594042882700ee 0x24fc3ef806b0086 0x2fe00a84cd001e 0x1cc3db81a91961) (w 0x1e040c582730516 0x3462898521066e 0x1c7c20084090c2d 0x1c0c25d851f0ee2)) (q (w 0x1edc1458b930f02 0x24fc26680d1113e 0xcec09d88f912ba 0x7cc195841481a3) (w 0x15ec18d8c1d066e 0xec41098301044a 0x2fc06885ef12aa 0x1f7c042882700ee))) (q (q (w 0x1ac02189650c9e 0x54266800f127e 0x212007c14b0136 0x1f7c05e8543002a) (w 0x3c4b4806b05fe 0x1ae408b400f802a 0x5403a800e80d7 0xbe0178826801f)) (q (w 0xbb405182e70661 0x214017409b8cfe 0x20143ef80b505fa 0x1d400a800f005f) (w 0x2874467400f802a 0x187200ac00f0002 0x1a1c03040bf88a6 0x426c895680c3)))) (q (q (q (w 0x8fa068c47f126e 0x178a06ac00f06ca 0x25206bc51d02ee 0x212a04ac03f128a) (w 0x286339841b0142 0x1334038c071138d 0x133401a8001116e 0x136448c4015802a)) (q (w 0x5406840e792ae 0x35a200ac00101aa 0x23744aa83b703ee 0x61c1908cf70bbe) (w 0x133446b83231aaa 0x35b418540d18296 0xe8c46e85fd12aa 0xc8c6aa832109a2))) (q (q (w 0x41c05040d58296 0x25945c287b7034e 0x252c0e6858501aa 0x1714324890f01a2) (w 0xc840c38c670682 0x235c49f84cd0646 0x35c5db40a1801e 0x40a06ac96501a3)) (q (w 0x120c3ef84cd0142 0x28600a88bf002a 0x1d243c987190d35 0x77428a85190d7a) (w 0x23e44ae85e3023a 0x3be2c38057091a 0x6343db81090545 0x133406b882701de))))) (q (q (q (q (w 0xc8c09d89650c9e 0x131c487800f11ae 0x3f441340d78682 0x50438c874b14be) (w 0x2a460f86e5070e 0x15c26384cd01ae 0xd0448784510b0e 0x35448740d792ca)) (q (w 0x1cc40a040d58682 0x3540548c1f070e 0x15c2c380d71296 0x13341a0890f098e) (w 0x1f7c49f88bf12ca 0x5400780a10ce2 0x2c068890e8143 0x1334050803481a3))) (q (q (w 0x3561498c4e8143 0x235c1918cf7117e 0x147409240d78296 0x243c413816d1a66) (w 0x41c0d6874d03fa 0x18cc0c383230682 0x35c45f814b18ce 0x35e00788d7099a)) (q (w 0x2554061c1010185 0x1dbc372816081df 0x3be07788be81e7 0x24fc00780d70ce2) (w 0x5844b18c1e81f3 0x65456f81050ede 0xea07ec4cd0646 0x243c69981250052)))) (q (q (q (w 0x61441381770a3a 0x19c446b84cd01fa 0x3e4007893f01ae 0xf6241803c81af) (w 0x28406b84cd0069 0x3ba050c0150fbe 0x114444a40d7802a 0x4d44aa40f9817a)) (q (w 0x2f45d98835008a 0x92a07ec14b1242 0x115c3db8073034e 0x3e448780fd0882) (w 0x252c4b28bb31242 0x5dc5db40f98296 0x22fc5f780f901fb 0x248426d88050646))) (q (q (w 0x3e600788d7127e 0x4d4080806f1065 0x4164aa81038296 0x35c07c4117921e) (w 0x35e00a80a10fbe 0xa5c34b807b01d1 0x2d4c1b782330266 0x3a60a581950646)) (q (w 0x3e600a8bb5127d 0x7b430d85f10ba5 0x2ab40e482010406 0x1d443a586af0ee2) (w 0x47e05e853b106a 0x2b54098805d17a9 0xa84123843d0cbe 0x18042ff80d9177e))))))))) (q (q (q (q (q (q (q (q (w 0x155439f8591029a 0x1ae44ca8955027a 0x110422387230372 0x25742f1890f023e) (w 0x69c191864f11f2 0x259405e8a610f6e 0x248407e814b0ab2 0x17649f87df1766)) (q (w 0x6e206cc0db0a75 0x36422387230d9e 0x135c26788f912ba 0x3f405e894b12ca) (w 0x35c45f80f900ba 0x2ecc00788d7099a 0x20143ef84d7099e 0x24fc050892109b6))) (q (q (w 0x347445f405d802a 0x52c17283230552 0x9340b187b681af 0x252c06b88bf1276) (w 0x17433882e50666 0x1f7c05e8bb3099a 0x248426d88050646 0x5446b893f0142)) (q (w 0x3ca02ec14b001e 0x28616885550776 0x40c4878d330249 0x5dc4aa81010142) (w 0x22fc08381fd104e 0x3c46b84cd176a 0x138440284d91242 0x307a050c9690296)))) (q (q (q (w 0x15c2c38451144e 0x2c068890f0152 0x69c6b1808281a3 0x1bc45c282f10f6e) (w 0x252c5eb85c7039a 0x41c413817701a2 0x235c26680f9117e 0x201426c8921001e)) (q (w 0x2844b2896909c2 0x24fc3ef805d0d1a 0x236c06640a1802a 0x2842638c5b117e) (w 0x138440287df099a 0x1744b484d91242 0x2860a58015127e 0x85a066c3d517f5))) (q (q (w 0xba40fa831f003e 0x7e5fd82a912aa 0x34600788d7117e 0x2fa06bcc5b121d) (w 0x5404240bf831a 0x1b64161820881b3 0x1ae435e89d312f2 0x15c2c280bf144a)) (q (w 0x5dc303895d001e 0x25a44a581cd104e 0x136449084cd01ae 0x2fec4b484e1100a) (w 0x138440284cd019a 0x3445da84d91242 0x1f7c06c88bf0142 0x5402e8969127e))))) (q (q (q (q (w 0x17606688be802b 0x120c2668c470191 0x201427289210143 0x3c46b827112d2) (w 0x148c14440bf802a 0x1abc39e40cd8a42 0x311c5fd40d18f1a 0x110401940d78906)) (q (w 0xce03d8067013a 0xcc03dc10103d1 0x30bc3db870b054e 0x30438a8155182e) (w 0x171c5218d330712 0x259449088bf1296 0x3c46b895d11f2 0x6ac07788bf022e))) (q (q (w 0x25a43ef80bf0142 0x5400788d704e2 0x274c1cd879a8067 0x153461b86b90392) (w 0x2c6204ec057017a 0x25e446980a18be6 0x27435c827f0c16 0x13542f985f10a9a)) (q (w 0xb1204ec58709c6 0x1dc430980c18ca2 0x2f435c86bd13a6 0xe6a06cc54d0b0e) (w 0x18443cd80af1326 0x1852057c27704fe 0x1af44e987710182 0x15342c380bd0d72)))) (q (q (q (w 0x27406c8445015e 0x27647c895d1486 0x1f7c05e89650066 0x25a449084e309aa) (w 0x5400788d704e2 0x16443008224815f 0x174057890f18be 0x2fc0d584cd12aa)) (q (w 0x2be00a800f11ae 0x248426a80bd0139 0x180409e8954813b 0x3341fe809d121e) (w 0x13340578523066e 0x25a44b280330fbe 0x5400788d704e2 0x128406f80c8815f))) (q (q (w 0x13340cf89210906 0x152c0f587b68183 0x1334060890f113e 0x9c44b485c70356) (w 0x7344b2800f11ae 0x1334038809c8183 0x9c44b48965117e 0x4da038c00f11ae)) (q (w 0x243c0098921017a 0x30419b83fd00e2 0x2bc4a58bd70b8e 0x9c44b487df017e) (w 0x259400a800f11ae 0xd449040338066 0x2760a589b480e3 0x235c00a80bf117e)))))) (q (q (q (q (q (w 0x2c3c019c033001e 0x400788cf002a 0x78c03a800f8066 0x1c2007c00f0222) (w 0x252c3a3899500f2 0x30c081890f0db6 0x1f7c4028183001e 0x5649f88bf12ca)) (q (w 0x2fea019cd7f0229 0x267467a407183aa 0x27fc061878b0206 0x2be4b28183001e) (w 0x15f200ac01512a9 0xb7431b82bb1a5e 0x854038814b1276 0x1b0401982a707a2))) (q (q (w 0x243c26386db0ea2 0x7d406181010206 0x3c0d083b7117e 0xce05a818312ca) (w 0x40c48784510939 0x2ecc45f80c31296 0x3c4aa80331242 0x2d449f818312ca)) (q (w 0x5600a87df100a 0x25a44aa80af117d 0x24fc3ef8805002a 0x120c0b488be802b) (w 0x2f400787c28067 0x22fc083882702ee 0x1f7c01989211766 0x10200ac015127e)))) (q (q (q (w 0x10941808bfd0a4e 0x252c2e3897e8067 0x3c4b280c30a3a 0xe4081404182ee) (w 0x25540808041098e 0x25a445f8107104e 0x5649f87df002a 0x5c42158bc512f9)) (q (w 0x323401e8bfd09e2 0x16c148403d8296 0xc7c5618217036a 0x52c17482a903ea) (w 0x544aa8085117e 0x7d460382168083 0x27fc3c686af117e 0xba402089690612))) (q (q (w 0x1f7c40280b512aa 0x10600a82a9127e 0x52402dc07104a5 0xdc449d82e50bb6) (w 0xc8c33888bf1586 0x10400a82a906a2 0x114c55f40718296 0x2be48787b71afe)) (q (w 0x2fe17c83070dc5 0x41c4138177171d 0x243c3db8d7f08a6 0x24ec03e805a8183) (w 0x16e0a582a905b6 0x4140048bdf1241 0x25fc2e2805b0182 0x5dc57682f10a3a))))) (q (q (q (q (w 0x1f60078107104e 0x3063db8569121d 0x248406080090209 0x1b0402d807d017a) (w 0x25fc17887510b8a 0x5dc0078aed03a6 0x2608388270a3a 0xe5c1f983ad073d)) (q (w 0x2fec02dc34d00de 0x22fc00484c71766 0x54020807112d2 0x2622004c93f0fbe) (w 0x262200ac18f016a 0x243c4b28451031e 0x106007893f11ae 0x2e405689b10505))) (q (q (w 0x1c1c360818f0082 0x243c4b28a590ea2 0x257447c893f11ae 0xcc4aa4041801e) (w 0xcc2f288268067 0x24846378a868067 0x3c17e80b50066 0x224c29b40718fbe)) (q (w 0x1e2c2278707133a 0x171c32e8a4d0f1a 0x2c4b4894b05fe 0x23e44ae800f0682) (w 0x24fc46b8965031e 0x2c34269853680fb 0x1b0438287510442 0x63c060c72d0d7e)))) (q (q (q (w 0x1c4402807d1242 0x3c4b288bf0082 0x2446b88f912ba 0x26f2020c93f0fbe) (w 0xc0c65b853709be 0x1b044e987050ea2 0xbf40c786b90d7e 0x63c6ac81d280e3)) (q (w 0x46a03ec00f176e 0x1b045c98259079e 0xbec3b587510e0e 0x4a419d851d03a6) (w 0x1f40568bd3031e 0x24fc46b88f9001e 0x10445f890f0c0e 0x2eda03ec7df0012))) (q (q (w 0x2b645f88d70bca 0x2b4402805b0191 0x134c1138d6e8193 0x14f45ec839307fe) (w 0x8ec43084950a6e 0x274c4ca87050ea2 0x63c35c86bf0d82 0x29040bc872d017a)) (q (w 0x63c47c895d001e 0x2ffc4b483c10c0e 0x36e3e1882681b3 0x32449080bd01b2) (w 0x201446b818f001e 0x1f7c020807d015a 0x2552020c009127e 0x1c1c118807306da))))))) (q (q (q (q (q (q (w 0xbfc2e3865d0f1a 0x20140c28969117e 0x235c00789650066 0x2ecc005894b0012) (w 0x1f7c49f8041098e 0x27dc4b440338296 0x2ecc2f28827007a 0x104263803302ea)) (q (w 0x1f7c00488d7127e 0xbfc50b8198807b 0x201402d818512d2 0x63c0078033007a) (w 0x131c5d9800911ae 0x263ef893f0082 0xce48784c70705 0xdac257801d17f5))) (q (q (w 0x22fc01a84f10342 0x252c30f8969191a 0x60c05a80330016 0x24fc3ef800f100a) (w 0x52c24189650012 0xcc6198a8a803b 0x161c2288057098e 0xa44be4035921e)) (q (w 0x5dc0c688270f6e 0x1f7c0078507006a 0x10a2014c009127e 0x21745e88311071a) (w 0xb0436e89791446 0x1d443a3874905f2 0x1b6c5458a3b0172 0x15c263895d0066)))) (q (q (q (w 0xd6487858708a2 0x634413830f0f6d 0x25a4346803502ee 0x2594004800f0052) (w 0x1f7c49f801d091a 0x5dc29c40298296 0x144c5fe838b104e 0x2e42128cd71366)) (q (w 0x1bdc4aa87550152 0x12340078aef0f0e 0x1c24005894b0782 0x1d1c3b6825d017e) (w 0x25a40fc86f10daa 0x252c5eb81cd030a 0x257400e80290016 0x2594004893f0fbe))) (q (q (w 0x1cbc35c872c8053 0x2ecc01ac183017a 0xf649f800f1242 0x11840968ae11409) (w 0x69c46e8bfd011e 0x1060a58a410646 0x1424236816501d1 0x52c3db81a70082)) (q (w 0x77c01980db0083 0x3c5d98921017a 0xf4402893f12ca 0x1f7c00488d70052) (w 0x1cbc35c854c80b7 0x209c0208073921e 0x2f40ef805b02ee 0x25940078bb31242))))) (q (q (q (q (w 0xa401e8805127e 0x1063ef800911ae 0x1f0a02dc14b061d 0x1a3402d882702ee) (w 0x2f40ef87b70082 0x25940078bb31242 0xa401e8805127e 0xa63ef800911ae)) (q (w 0x6144a58c4312d1 0x67201ec9650016 0xcc02b8a590b0e 0xce143818f121e) (w 0xa4019803d0039 0x1f7c49f800912ca 0x2574060401d801e 0x259449f818f11f2))) (q (q (w 0x744908bb3001e 0x7649f80290fbe 0x209c46b819b0591 0x1d444b481d300e2) (w 0x47435c86c10722 0x243c26380af00ae 0x2447c895d001e 0x2d449f8183003a)) (q (w 0x252a014c14b0fbe 0x2552005c00b0d9e 0x1443db8479067a 0x240058113008a) (w 0x1f7c05a893f0306 0x2e00e88050052 0x131c042810d104d 0x2552014c00f121e)))) (q (q (q (w 0xd341cb845f07d2 0x24fc01488bf17f6 0x110c38381a28053 0x195c51d8a390f1a) (w 0xa4005403385fe 0x2e00e80090fbe 0xd2014cacb08b9 0x1f7c49f8bb3001e)) (q (w 0x1ca01ac00b1242 0x24fc5d98009001e 0x1f7c0058921017a 0x52c0ca82c8807b) (w 0xffc28c82608083 0x194c47a853d17b2 0x26544bc8751092a 0x1ae46ab86b90d82))) (q (q (w 0x181c47c800f0e5a 0x16e0dd8307017a 0x2dd2038c0bd0e5d 0x1edc23c88d7055a) (w 0x1044b4805b031a 0x24fc5d9801d0012 0x20143ef800b1242 0x2601e88d7006a)) (q (w 0x209c0e980710e8d 0x24fc5d9800f0012 0x263ef800b1242 0x240c7808501b5) (w 0x2c4908bb3017a 0x2649f87df001e 0x1f7c18480d10cb1 0x9c44b489650b8e)))))) (q (q (q (q (q (w 0x3bc4a5800f0012 0x13ec06b400b900a 0x2e0058009117e 0x3c11780ef1295) (w 0x2594004827112d2 0x2c490890f1486 0x27d2005c7df11ae 0x734451401d801e)) (q (w 0x13ec02e80359296 0x25a4007801d100a 0x764b2800904e2 0x2a405a8c991009) (w 0x2424187df003a 0x3c05e8aca803b 0x1f7c4878a430a9a 0x235c005801d1242))) (q (q (w 0x255406181028017 0x7646b800b117e 0xcfa01ec14b0a2d 0x52c1b540418296) (w 0x1660a5805880b7 0x92038c14b07dd 0x52c09140258296 0x1f60a581c280e7)) (q (w 0xf4a047c14b0df9 0x52c12840ad8296 0x2e60a58366815f 0xa7a05fc14b0489) (w 0x52c10240c38296 0x3460a583a08193 0x2552028c05102e5 0x2f401a81010072)))) (q (q (q (w 0x25943ef80131242 0x22fc007827112d2 0x235c005801d0012 0x1abc4c387de8017) (w 0xc2400786570f1a 0x2446b827112d2 0x2c45f809d100a 0x331a005c00911ae)) (q (w 0x584037821f1852 0x6ac0bf401d82ea 0x99c5b7841e806b 0xb144ed80ba8073) (w 0x12439786ff0442 0x1cbc35c811d0093 0x3c01c89211486 0x243c00488f912ba))) (q (q (w 0x1f7c05a812712ca 0x1be005880505fa 0x1b8c366801713f5 0x2c041ac827b05c2) (w 0x1b1437f813f0286 0x25a437a86a70b96 0x2574007855900de 0x1f7c05a812712ca)) (q (w 0x5e005880505fa 0x24842418b6f08a9 0x124523406f8012 0x3c03783630712) (w 0x49c48788f912ba 0x201417e87df016a 0x1972024c94b0016 0x1244b485c713e2))))) (q (q (q (q (w 0x2d417e80171296 0x1f7c005800f100a 0x31fc3b7401792ca 0x24842418267019a) (w 0x2b22024c0090a02 0xd8c3ef80bd001e 0x21403b80170092 0x2dbc01d40bb8016)) (q (w 0x1dc629403b8012 0x290c05e8389010a 0x2c007803b1242 0x2ec4a5890f0fbe) (w 0x35e53b89208177 0x17600484fb00b9 0x8c43db868f0271 0x171c32e878d0e0e))) (q (q (w 0x35c27d805d1296 0x5c05d896905fe 0xd44004800f12ca 0x26a00bc7df0016) (w 0x1eda05dc4f9019a 0x118c04f862d0556 0x6f437d8d1b0d72 0x19fc2ea80bb1242)) (q (w 0x243c3ef800b0012 0x2f4a04fc017059a 0xbf4093800f142e 0x2ee4b4800b100a) (w 0x2c40282fd013e 0x1e453d8736813f 0x2ea03cc7df121e 0x27c4a5807900de)))) (q (q (q (w 0x1be005800f100a 0x1404011867f0379 0x25a402e80d680f3 0x2c004800f00f2) (w 0x17603780170fbe 0x2f41c48a15014d 0x3c01189211486 0x1e600580090fbe)) (q (w 0x1e3438389c917a5 0x1f7c007809f8cae 0x29e4b4800b05fe 0x1bc02e894b00f2) (w 0xa200bc90f002e 0xa648789211486 0xa405d80390011 0x3c4028127016a))) (q (q (w 0xa63ef80170016 0x1f7c02480bd0161 0x2c4b282870052 0xec4904039802e) (w 0x1f7c01c894b033e 0x248200bc017121e 0x140400b80230086 0x29c014800b0012)) (q (w 0xa6017800a802f 0x28c0fd805b0435 0x2bc1d3402f8cfe 0x5c18089548073) (w 0x1261d880ec8077 0x424080816112aa 0x2400b88bf0076 0x2594143804c8077)))))))) (q (q (q (q (q (q (w 0x4c49080bd0016 0xec3ef8009002e 0x2c28080428077 0xa401d80131242) (w 0x27a004c009002e 0x2c004896905fe 0x2603a800f0fbe 0xcec32b898f0d05)) (q (w 0x2f7429e400b85fe 0x5e05e818f08a2 0x217a014c30903a1 0x1fc410403b817a) (w 0x401d81770087 0x13600080428077 0x142c01f86610e55 0x2e40d7816d0f62))) (q (q (w 0x1b6c689808f095e 0x1ff44ce82730a26 0xa43c58985146e 0x120c2c08aef0b8e) (w 0x24644ab894308a2 0x12dc296800112a6 0xfe03683650053 0x12dc000803b12a5)) (q (w 0x1f5c0078009007e 0x262201dc0090002 0x120c0c789cd0152 0x254c22880150ffa) (w 0x18f200ac001096e 0x543498029057e 0x233c4a980171232 0x3c25b852d0002)))) (q (q (q (w 0x43eb803b0012 0x3dc29a40158012 0x1b0438c87511506 0x5e22884b70d7a) (w 0x2a3c0b080ff1041 0x128c1c380ab0a26 0x5dc08c80a906fa 0x12dc000801701d6)) (q (w 0xa6241845100ae 0x15c25b80170231 0x467f8028802f 0x2afc0bb804c8053) (w 0x15c25b8099017a 0x2543d8403b88a2 0xc05585131b46 0x1cac1c38021004e))) (q (q (w 0x2a40b6818d0946 0x120c014801701d6 0x467f84510076 0x44a98057096e) (w 0x400780150fae 0x7c400440158012 0x1f6432b4015802a 0x6fa00bc18f05fe)) (q (w 0x2082010c009002a 0x22dc2e381071b36 0x1b407a88cf1286 0x43eb88890002) (w 0x1c1c4e48824804f 0x195c45e878d020e 0x24f458788d505fe 0x3c44480270fba))))) (q (q (q (q (w 0x9e01080150012 0x250c48c84b5045d 0x233c53b89188053 0x334039403b8002) (w 0x93c5ca8b6f09f2 0x13dc198403f8906 0x2082026c523019a 0x285a005c8cf0016)) (q (w 0x200c46a88250302 0x2c3c08383e10016 0x13404784fb116e 0xfc444824f01ca) (w 0x240008015001e 0x401380d3004e 0x2400087d70012 0x2224587803a8017))) (q (q (w 0x54007824f0042 0x43eb800b0012 0x2e00480b30012 0x5ac02d842f1b45) (w 0xe546608d7b0342 0x2200ac48317ee 0x2462010c00b0596 0x2a405e8cd70fd6)) (q (w 0x171c3c387a10eaa 0x250c0e6858315de 0x233c1b28957165e 0xf0429f800103c6) (w 0x24dc58788ce804f 0x3c013403b8002 0x9e010800b0012 0x24640c784b30181)))) (q (q (q (w 0x5400088ed0fae 0x12a469685a70d26 0x14a00ac3510a5a 0x2a3448c403f8a0e) (w 0xc44ab87fd007e 0x250c00b818f00ca 0x5425480010fae 0x84000800f12a6)) (q (w 0x5601380090016 0x250a00bc009037e 0x2cbc00b88891886 0x2400580210002) (w 0x241038027002a 0x233a005c0090166 0x2c15e80010c9a 0x67c48c40158012))) (q (q (w 0xdfc00440179286 0x2c00485a1002a 0x2400586870c7a 0x560048001119e) (w 0x86476803312ad 0x9e0048a2d0015 0x12dc11682490041 0x240c78001001e)) (q (w 0x8440008027120e 0x8600a80090016 0xe9401184f900bd 0x9e1a8800b0012) (w 0x1e3438389c90085 0x9c44482ff0cae 0x8440048001001e 0x8400a80090016)))))) (q (q (q (w 0x333c0008016801f 0x3c00089070422 0x43eb80090016 0x16b4321400f8012) (w 0x2cc004800b001e 0x2e49880098012 0x260058009091d 0x1f72005c0b30f9d)) (q (w 0x11cc198400f8166 0x5e5208080802b 0x242010c4f90135 0x9e19880550a46) (w 0x27a2018c0431251 0x2417740338552 0x73c0f08082807f 0x8b401f40438012))) (w 0x116403d848e809b 0x2401f804d056a 0x9b 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(3,100609676443681),(4,53),(5,136903425425432),(6,1294366),(7,136905304703000),(8,127008962437172),(9,123709488275657),(10,1085487370991157393),(11,76473450434699700171169949),(12,120960574332980),(13,12953264180),(14,72846082571934868997980200),(15,9150670546280587386920),(16,9335137992517187461333),(17,9335137992516717682845),(18,8560302678328783478967),(19,348491019297533494584579875637581779017904),(20,569521334664975459651408175129),(23,76473450466227646342176944),(24,1884190),(25,72846562326919316090921000),(26,77380403053824954267607197),(28,5132024102819174781986969403130057),(29,16710893632),(30,106115557081140),(31,2031845),(32,139100905914420),(33,9335133491116113404087),(35,436900846605934617),(36,8560329705424642711685),(37,34714767393885434938667962935482419152891448508460),(38,1876181),(39,1026874044844417049),(40,10330361345906179211281),(44,9445746381770133455005),(45,981902929958609095),(48,136905372475432),(49,1711436583582310429),(51,79723788017704),(53,1873545825645436948),(54,16711983144),(56,8892344059559316553780),(58,16644759705),(59,1116979579207557153),(62,1031430430359216180),(65,131955825238148),(66,16644759711),(67,106390084249001693230407705),(68,1040437629077045423),(70,1245208),(71,122060556394709),(73,16711868569),(78,1085491218207924381),(80,2535581008456939921866618655162412),(81,1153060607929049303),(82,16711950460),(86,8560257638483816276100),(95,7047507517102942650408),(97,132503634845736),(98,594280135008082811167705833496),(99,182),(100,869298644212678696),(101,86321663205428),(103,117107988783156),(104,70124671231164953828556840),(106,9445602263833748299816),(110,86321663090740),(112,117108525670452),(113,117107988668468),(114,1121520016971981000),(115,1135033564162433117),(120,10330559522981749661704),(133,4612172442925433061408),(135,9335137992513898651700),(147,1116978479695929377),(151,1139543211977056444),(162,1966192),(171,1013427027905249413),(174,544759510679549850211432243333),(175,37783101282028116576018457),(176,9798992004),(179,954873082366664793),(186,132506789158952),(197,123709689569481),(215,9187478466036428816584),(220,983009019246974761539977084953),(224,1080950232232017972),(226,9445818456958974992544),(233,12986944727638819987481),(235,90718635196456),(241,2039832),(242,1026915284114505769),(244,118209782104196),(247,100617059360808),(248,16711745608),(250,127005875298344),(259,16712073328),(261,9335137992517187502281),(262,72846082373759442292351016),(264,16712081448),(270,1085494515534463016),(278,2039990),(279,37783101282031965873807433),(283,9445872508950931791924),(286,118209782005892),(288,257518127491198470972730712072),(289,16711975012),(299,34155881083312061513474077),(301,20771337609743357579739415999789916185),(303,3136297812335899353094),(307,1139534415213011092),(309,106115556941876),(310,72542670444332504578695189),(312,139104865755329),(320,9335137992516717682876),(326,103366039478324),(328,968374536272683142),(330,8228216243507776594053),(332,8892344059559652221088),(334,968391030155026484),(338,2535578531065224425210870703341584),(340,132504104607784),(345,16980385985),(346,12282388532),(357,16711753768),(359,633901773822875877823273894048),(361,97867541938228),(362,846774597487591476),(363,103365100077108),(369,1013428127953821748),(372,132506789404712),(373,9187564039927376830671),(378,103366375022644),(379,4612140917726900461600),(393,103916399468596),(396,139100905775156),(398,1139511321575858228),(402,100616321007668),(403,72543998654944558195810356),(408,14631420108),(411,1117016417613045964),(419,1031422181135917108),(420,1139516820878950452),(427,9335174030109158121524),(429,1026937826451808308),(432,214),(433,1117002668951937109),(434,16980582593),(441,104465886666804),(448,1135023664799686749),(462,139104932995112),(466,1835104),(469,1153060607525888052),(471,139103322218702),(473,42540184497812980477325503523682025512),(479,15385147560759407583252),(482,1031424930250530868),(483,76473450434668909953187892),(484,124807187431476),(485,66497856856305024539598900),(486,1135044011402985664),(495,103364630306868),(502,12282175620),(508,139098758209588),(513,1711436583582441549),(521,16912449632),(528,58492846981491014014678061379697770512),(550,117110606028852),(558,693321382779709518946624544788),(581,250090487439953610268752379912),(583,2040022),(585,16912449560),(596,107),(648,37782916796577929780002845),(653,139101174472756),(733,3246919725036272295953),(752,16712081633),(770,131407076245678),(849,563009331411771440),(861,3449113),(864,3547417),(865,136353871749144),(867,3579051200253008257049),(875,3449129),(881,1783483730447679532),(914,3318097),(917,8412674679794329354372),(925,2031640),(946,227056533880894),(949,33249039131141550371225632),(952,3481969),(956,136905372770529),(961,154489773064252),(1024,13577312602188096856112),(1041,111225787599531549271654441),(1060,131954348261448),(1065,1139547611097202752),(1139,136905372770497),(1141,14905446628855839596585),(1199,89464680084040120937947153),(1212,3416445),(1226,3416405),(1228,1135030266232430748),(1230,3514721),(1240,10330573038178879610887),(1259,9445872508949925167261),(1297,3449161),(1308,37782510954696409776357408),(1313,1117009261793714201),(1315,227807566732794247322431291400),(1319,13577312604388730609711),(1320,16980582625),(1329,12544240884268300673097),(1335,812119194395110487953636663321),(1343,1139534415213011140),(1382,871547570167862407739535269919),(1398,37782510945687009619083295),(1399,1711436585461653596),(1412,954848893111279748),(1413,4612100385329381629981),(1415,16711950529),(1416,136905372795105),(1422,26599504284276740992434184),(1428,123709756727494),(1431,16711983305),(1435,136905372737737),(1463,1139534415213011077),(1481,1441187618107940889),(1488,1135033560404074557),(1491,9298185943824139460677),(1497,1117009262330716185),(1499,136353871749150),(1513,16644759582),(1515,1117018059497611305),(1519,29319919527920164816551956),(1524,1117010917369323583),(1526,136353871896775),(1527,1117010917369585759),(1533,136353871749252),(1540,139104932995301),(1550,8781695141208057897161),(1552,57124991896516264173182984),(1556,108312969494662),(1558,4612100385331193577503),(1570,27808540860936797768851464),(1580,9445818456959444811977),(1636,76472970819349935096955080),(1639,16712081637),(1644,37782916796577929780437024),(1649,1116978479696093205),(1657,77380144848943670346776751),(1715,1441255788969713689),(1727,1117002668414541833),(1733,1035913686403522593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xb4a029c3bf0d71 0x2416a40558012 0x17e00482d680bb 0x33a032c00901c1) (w 0x24071406f8012 0x1e600482b480e7 0x146a03dc0090625 0x2418c407f8012)) (q (w 0x246004831c8103 0xbd204ac0090649 0x2401e40998012 0x1060048040807b) (w 0xd2204dc009068d 0x241ab409f8012 0x2ae004835a814f 0xdca027c009009d))) (q (q (w 0x2414640af8012 0x2ce00483aa8163 0xf1a05ac0090789 0x2403840b98012) (w 0x2ee00483de80e3 0x8da05ec00907f1 0x2417140c18012 0x33e004844c819b)) (q (w 0x4203ec00900f9 0x2406540118012 0x6600480188197 0x702069c00904d5) (w 0x2406e40d78012 0x6e004801a81b3 0xf2206dc009021d 0x240eb40dd8012)))) (q (q (q (w 0x1e004800681bf 0xa72064c0090191 0x2419340e18012 0x2600483ca81c7) (w 0x83206cc0d902c1 0x1114400406780ce 0x233c587895481d3 0x3b61438b9281d7)) (q (w 0x31c008804d1231 0x1b6036803e81df 0x20a079c4b30749 0x3d606380790136) (w 0x5604b84670029 0x1d4404384030841 0x6e435c86c112f2 0x136447586e30e4a))) (q (q (w 0x96c142827d04ea 0xfb2043c4d9185a 0x30243ee8097816a 0x168448640b5818e) (w 0x3de1d286430962 0x2d41e68ccf007d 0x255a05ac03f06a2 0xfc06380111812)) (q (w 0x3e6063801112a6 0x12a40038087126d 0x3e4476806d016a 0x3bc01f8b2f01ee) (w 0x24da043c0c70022 0x74c49b40fd89b2 0x267407e80c70022 0x440438b930e0a))))) (q (q (q (q (w 0xfc0638b2f01ee 0x21e07c80b501de 0x3405ac107018d 0x25c0634087810e) (w 0x1de40088952812f 0x21e01f8087018e 0x241c02b84b50239 0x3bc5c987010d76)) (q (w 0x181c07a80a9165e 0xa1c01f80970fae 0x44003808700da 0x4405a8821018e) (w 0x1f5a043c361018e 0x25e0638011012e 0x233a05ac38115d9 0x21e0638011010e))) (q (q (w 0x5dc4b380530229 0x9b40218057096a 0x2094424800f127a 0x1b4026891f125e) (w 0xfc04388e70036 0x10c4ab400f818e 0x21c4738011091e 0x2d2021c0c7007e)) (q (w 0x452029c64f02ee 0x5bc27280570f06 0x2a402987f91206 0x20c04c809b05e2) (w 0x1b403c804d165e 0x31c01f808711ce 0x38c008892901e6 0x21c03e80af11ce)))) (q (q (q (w 0x3bc04b80c7007e 0x44410800f0086 0x21c01f8b0f018e 0x3c0838928801f) (w 0x582007c0c70022 0x582008c0cf0162 0x15201fc06f00e6 0x2fec021c07301be)) (q (w 0x248407d87df009e 0x24c400788bf00f2 0x424021823c809b 0x13449f404380f2) (w 0x2f40488160809b 0xba460e890e80a7 0x255406e896514c6 0x2a417885c7132a))) (q (q (w 0x28e466c87470bde 0x2b3426c876b17be 0x209c4b4833b0a3a 0x252c003810700a6) (w 0x11a036c00f0212 0x13c036880517de 0x235c49f86c301e6 0x24c4007804d117e)) (q (w 0x58406f805e808f 0x4240648010809b 0x14c584401180f2 0x1e4084809f0162) (w 0x132036c07f0036 0x37c11e404d81ae 0x1f606580d880df 0x2ecc03fc011117d)))))) (q (q (q (q (q (w 0x24fc023801b0fbe 0x1f7c49f804f1262 0x21e00780470036 0x33642e3801f12c9) (w 0x440bb851d1242 0x6c3ef88bf17a6 0x3c49f89691296 0x24c449f8087009e)) (q (w 0x3c023801b0fbe 0x1fc03688be803f 0x13c023801f1262 0x11c00d893f0fbe) (w 0x1bc04a401f801e 0x8b4023c10900fa 0x1b600f848f003e 0x7a037c00f0485))) (q (q (w 0x1fe00f83cd0422 0x123c021822d003d 0x95c48c4087803e 0x448389530ffa) (w 0x21c037839d0596 0x233c036801f00fe 0x449b801f0002 0x26640d7406d803e)) (q (w 0x184103406f811e 0x120c032872a80ff 0x8bc4ab4065801e 0x59c45780e71286) (w 0x13400181f100ca 0x406980470176 0x1fc03082cb0036 0xe007801f00da)))) (q (q (q (w 0x362c25b85c70a21 0x78c4a189570ffa 0x40378513120e 0x1b403f82cb0036) (w 0x1960078003003e 0x6c24980c50015 0x1b1c403400b801e 0xa40078923174e)) (q (w 0xe0448384510016 0xb2c000800300ca 0x7c036807f00c2 0x7c0008937001e) (w 0x123c036801f06ca 0x13c3eb4003803e 0x6e07081e88017 0x2a014c093003d))) (q (q (w 0xa4001801f0002 0x7c0008937001e 0xe462c400386c2 0x8433f847502ea) (w 0xebc060400b801e 0xbc00580c30a46 0x2e40ae81e48017 0x3c121894a803f)) (q (w 0x5e28080168053 0xebc334846319e5 0x22f2017c0410cfe 0xc03a85e101f6) (w 0x29c17583308073 0x13e59b80e50a02 0xbe020829b005d 0xe61b080390119))))) (q (q (q (q (w 0xce23a81750065 0x1e408480b10479 0x36083800c80c3 0x17a005c67f0015) (w 0x58406180df00f6 0x76080807d003a 0x11d42cb80490159 0xc084801c8093)) (q (w 0x34c14c8058803b 0x166154868b0356 0x82a005c1750015 0x140404089d7066e) (w 0xa6c00a40658cfe 0xfc0d980370116 0x7146648041082e 0x120c1408a7f04ce))) (q (q (w 0x56007867f0146 0x338c09380570915 0x235a01bc111121e 0xecc4aa406d90a6) (w 0x1044908a430712 0x243c45f80610086 0x19fc0148a510016 0x2e001852d0826)) (q (w 0xf64016802b00b9 0x28c23a812f00b6 0xa5419b402d8cfe 0x1a4016802f0416) (w 0xb3c03281b317f6 0x104c33f8b3708ea 0x22fc08380790a5a 0x2a400f402d966e)))) (q (q (q (w 0xd8c1c48057163a 0x2484060890f00ee 0x20406d804f0166 0x19fc08880230a02) (w 0x290c01b401f801e 0x1904014890f1242 0xa400f80150047 0x2c29684130cfe)) (q (w 0xc0888351005a 0x5c0108022802b 0x2c01680150a4a 0x104c33f811106a2) (w 0xb2005c0030a5a 0x14b42098b3704e2 0x2c159806c802b 0xc29684130072))) (q (q (w 0x7d414880d08017 0x4244aa8041043a 0x243c03c858500c2 0x15fc5888015117e) (w 0x14b420983610016 0xe408880290006 0x561c48a468017 0x19c02f8d7f1841)) (q (w 0x1f41b18bfb01be 0x42446b801d17d2 0x334490811100b2 0x1244aa40178006) (w 0xe200fc003003b 0x1d92010c33b0b76 0x90435b82a50846 0x15c01483890236))))))) (q (q (q (q (q (w 0xa9412040238676 0x23e401080230a3e 0xe402b811106c6 0x3114014890f0712) (w 0xe402b811106c6 0x7c014890f0712 0x27446b8077002e 0x44400180cd1242)) (q (w 0x22fc254800b0072 0x3543024021904e 0x5d401280c90066 0x8e001868b0092) (w 0x120c2508109007d 0x2c2c26684e51242 0x338c2728014804b 0x201408889211486))) (q (q (w 0xda42758026802b 0x2c4039801902ae 0x5424180ab03d2 0x1a2c03881b11afe) (w 0x7c487802511ae 0x1e4010880502de 0xa400188bf104e 0x3c005864f0072)) (q (w 0x21200cc0030bc2 0x6600180190bc2 0x16401a8585121d 0x74487401f8d16) (w 0x1dc45f80170b0a 0x7c46b80390222 0x21400180290032 0x243c6bf8014802f)))) (q (q (q (w 0x1c40d880230022 0x12407540118006 0x235c0088585121e 0x209c0b788bf004a) (w 0x5c04288050006 0x64014800b0072 0xc00c857f1622 0x1cea005c14506c2)) (q (w 0x359c006401183c6 0x3645f801100c2 0x3c406f8045017d 0x20140f782dd17f6) (w 0x18402989210082 0x5603c81090086 0x6a40e3895f0f6d 0x140403e800900ba))) (q (q (w 0x3c0058bd70006 0xac02a40098102 0x1e403483d91852 0x4240b08b290316) (w 0x1eda00bc0030202 0x24671801700a2 0x1e4088810902c2 0x40400989210dae)) (q (w 0x1c0435d801517da 0x442968413001a 0x22fc5db8003117e 0xc5b780828013) (w 0x29ba009c00b0c0e 0x11741c489b104be 0x252c00989211486 0x243c074800f121e))))) (q (q (q (q (w 0x545eb82870012 0x1c0c51186bb0ee2 0x14b4209800d0e02 0x1c008800b0006) (w 0x132004c00f117e 0xc144028bfb000a 0x4245f4810b05e2 0x252c2e380070c0e)) (q (w 0x12a002c00f0016 0x25e43b88921149e 0x201437f8703019a 0x23e4001802501da) (w 0x1a8c00382f717ae 0x252c2e38005050e 0x245db800f0016 0x1600888bf0952))) (q (q (w 0x12004c0a50005 0x25e4035400d845a 0x241403180b7096a 0x3c00389170ff6) (w 0x193c5d0810a8027 0x206200ac00b0b8e 0x41c3f1881702be 0xb2c00980150676)) (q (w 0x40058043008e 0x12009c0070012 0x208a007c00f0486 0x25e43b88aef0142) (w 0x1bfc38188ed1232 0xa1c2e386a301da 0x3c17b80310016 0x12a400981010036)))) (q (q (w 0x4004800d000e 0x61b08011000a 0x4296803b11ad 0xf403040058006) (w 0x1e400280eb0112 0xd840008003018e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h59 h63 h64 h75 h92 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687977 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u37 Z1907 37),(R Z2853 u127 127)⟩,⟨⟨Z291,Z4029,Z291,Z291⟩,Z1196,Z2061,Z3305⟩,⟨⟨(R u75 Z554 75),(R Z4104 u43 43),(R u75 Z554 75),(R u75 Z554 75)⟩,Z1514,Z2371,Z3616⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),Z2659,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u37 Z1960 37),Z2899⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R (R Z2166 u108 108) u122 122),Z3325⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4121 u60 60),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1541,Z2409,Z3663⟩,⟨Z814,Z1758,Z2684,Z3901⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3994,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1085 21),Z2011,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z478,(R Z4063 u27 27),Z478,Z478⟩,Z1305,(R u101 Z2304 101),Z3439⟩,⟨⟨Z695,Z4139,Z695,Z695⟩,Z1580,Z2465,Z3749⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,(R u101 (R u85 Z2745 85) 101),Z3922⟩⟩,⟨⟨⟨Z176,(R Z4011 u60 60),Z176,Z176⟩,(R u85 Z1157 85),Z2044,Z3188⟩,⟨⟨Z504,(R Z4083 u43 43),Z504,Z504⟩,(R u21 Z1461 21),Z2345,Z3519⟩,⟨⟨(R u75 Z756 75),Z4158,(R u75 Z756 75),(R u75 Z756 75)⟩,Z1634,(R (R Z2565 u49 49) u58 58),Z3810⟩,⟨Z929,(R Z1870 u108 108),Z2797,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3961,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),(R u37 Z1913 37),Z2862⟩,⟨⟨Z331,(R Z4034 u27 27),Z331,Z331⟩,Z1201,(R u121 Z2102 121),Z3309⟩,⟨⟨(R u75 Z558 75),Z4108,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1519,Z2375,Z3620⟩,⟨Z793,Z1726,(R (R Z2668 u51 51) u60 60),Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3979,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2909⟩,⟨⟨Z459,(R Z4051 u27 27),Z459,Z459⟩,Z1226,(R u75 Z2209 75),Z3333⟩,⟨⟨(R Z643 u5 5),(R (R Z4126 u43 43) u51 51),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1545,Z2426,Z3670⟩,⟨Z818,Z1765,Z2688,Z3907⟩⟩,⟨⟨⟨Z150,(R Z3998 u43 43),Z150,Z150⟩,(R u85 Z1107 85),Z2020,(R u121 Z3138 121)⟩,⟨⟨Z489,(R Z4069 u43 43),Z489,Z489⟩,(R (R Z1313 u25 25) u58 58),(R u101 Z2322 101),Z3460⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,Z1587,(R Z2482 u108 108),Z3760⟩,⟨Z894,Z1843,Z2765,Z3926⟩⟩,⟨⟨⟨Z180,Z4017,Z180,Z180⟩,(R u85 Z1168 85),Z2048,Z3204⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,(R u85 Z1487 85),Z2354,Z3545⟩,⟨⟨(R u75 Z769 75),(R Z4165 u60 60),(R u75 Z769 75),(R u75 Z769 75)⟩,Z1646,(R Z2589 u122 122),Z3824⟩,⟨Z934,(R u101 Z1889 101),Z2802,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3965 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1027,(R u101 Z1935 101),Z2875⟩,⟨⟨(R Z348 u69 69),Z4038,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1206,Z2135,(R Z3313 u127 127)⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,Z1530,Z2381,Z3649⟩,⟨Z797,Z1750,Z2676,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z465,(R (R Z4055 u27 27) u43 43),Z465,Z465⟩,Z1230,Z2234,Z3385⟩,⟨⟨Z650,(R (R Z4130 u43 43) u60 60),Z650,Z650⟩,Z1553,Z2439,Z3710⟩,⟨Z823,Z1799,Z2692,(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,(R u85 Z1112 85),Z2028,Z3178⟩,⟨⟨Z496,Z4073,Z496,Z496⟩,(R (R Z1337 u92 92) u122 122),Z2332,Z3501⟩,⟨⟨Z720,(R Z4149 u51 51),Z720,Z720⟩,Z1606,(R Z2486 u108 108),Z3764⟩,⟨Z906,Z1851,Z2777,(R Z3930 u43 43)⟩⟩,⟨⟨⟨Z184,Z4021,Z184,Z184⟩,Z1180,Z2052,(R Z3209 u122 122)⟩,⟨⟨(R u75 Z543 75),Z4093,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1500,Z2361,Z3566⟩,⟨Z781,(R Z1654 u92 92),Z2623,Z3829⟩,⟨Z968,(R u101 Z1894 101),(R u63 Z2814 63),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨Z403,Z4042,Z403,Z403⟩,Z1217,(R (R Z2141 u41 41) u58 58),Z3318⟩,⟨⟨(R (R Z589 u11 11) u28 28),(R Z4117 u51 51),(R (R Z589 u11 11) u28 28),(R (R Z589 u11 11) u28 28)⟩,Z1537,(R u63 Z2390 63),Z3656⟩,⟨Z809,Z1754,Z2680,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z473,(R Z4059 u27 27),Z473,Z473⟩,(R u121 Z1271 121),Z2276,Z3433⟩,⟨⟨(R Z670 u69 69),Z4135,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u63 Z1562 63),(R Z2459 u64 64),Z3733⟩,⟨Z830,Z1811,(R u37 (R u21 Z2710 21) 37),Z3918⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,(R u21 Z1133 21),Z2034,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,(R u75 Z1379 75),Z2341,Z3512⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,(R (R Z1629 u28 28) u64 64),Z2541,Z3782⟩,⟨Z924,(R Z1866 u108 108),Z2793,Z3934⟩⟩,⟨⟨⟨Z247,Z4025,Z247,Z247⟩,Z1190,Z2056,Z3301⟩,⟨⟨(R u75 Z547 75),(R Z4097 u60 60),(R u75 Z547 75),(R u75 Z547 75)⟩,Z1507,Z2367,Z3598⟩,⟨Z785,(R Z1658 u92 92),(R Z2644 u123 123),Z3854⟩,⟨Z982,(R u101 Z1901 101),Z2838,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1005,(R u37 Z1908 37),(R Z2856 u127 127)⟩,⟨⟨Z292,Z4030,Z292,Z292⟩,Z1197,(R u121 Z2093 121),Z3306⟩,⟨⟨(R u75 Z555 75),Z4105,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1515,Z2372,Z3617⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),Z2660,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3975,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),(R u37 Z1961 37),Z2900⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z4047 u60 60),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1223,(R (R Z2167 u108 108) u122 122),Z3327⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,Z1542,Z2413,Z3665⟩,⟨Z815,Z1760,Z2685,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3995,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1103 85),Z2016,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z2310 101),Z3449⟩,⟨⟨Z697,(R Z4141 u51 51),Z697,Z697⟩,Z1582,Z2471,Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),Z1837,(R u101 (R u85 Z2746 85) 101),Z3923⟩⟩,⟨⟨⟨Z177,(R Z4012 u60 60),Z177,Z177⟩,(R u85 Z1158 85),Z2045,Z3192⟩,⟨⟨Z505,(R Z4084 u43 43),Z505,Z505⟩,(R u85 Z1475 85),Z2346,Z3521⟩,⟨⟨(R u75 Z761 75),Z4159,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1635,(R Z2567 u58 58),Z3816⟩,⟨Z930,(R u37 Z1873 37),Z2798,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),(R u101 Z1932 101),Z2863⟩,⟨⟨Z332,Z4035,Z332,Z332⟩,Z1202,(R u121 Z2106 121),Z3310⟩,⟨⟨(R u75 Z559 75),Z4109,(R u75 Z559 75),(R u75 Z559 75)⟩,Z1525,Z2376,Z3635⟩,⟨Z794,Z1734,(R (R Z2672 u51 51) u60 60),Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u37 Z1974 37),Z2910⟩,⟨⟨Z460,(R Z4052 u27 27),Z460,Z460⟩,Z1227,(R u75 Z2211 75),Z3335⟩,⟨⟨Z645,(R Z4127 u43 43),Z645,Z645⟩,Z1546,(R Z2432 u127 127),Z3689⟩,⟨Z819,(R (R Z1791 u43 43) u51 51),Z2689,(R Z3908 u43 43)⟩⟩,⟨⟨⟨Z151,Z3999,Z151,Z151⟩,(R u85 Z1108 85),Z2022,(R u121 Z3150 121)⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3467⟩,⟨⟨Z714,(R Z4145 u60 60),Z714,Z714⟩,Z1591,(R Z2483 u108 108),Z3761⟩,⟨Z896,Z1844,Z2768,Z3927⟩⟩,⟨⟨⟨Z181,(R Z4018 u27 27),Z181,Z181⟩,(R u85 Z1169 85),Z2049,(R Z3205 u122 122)⟩,⟨⟨(R u75 Z539 75),Z4088,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u85 Z1488 85),Z2356,Z3546⟩,⟨Z774,Z1647,(R Z2591 u122 122),Z3825⟩,⟨Z936,(R u101 Z1890 101),Z2803,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,Z1213,(R (R Z2138 u41 41) u58 58),(R Z3314 u127 127)⟩,⟨⟨(R (R Z586 u11 11) u28 28),(R Z4114 u43 43),(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1532,Z2382,Z3651⟩,⟨Z805,Z1751,Z2677,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3985 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z469,(R Z4056 u27 27),Z469,Z469⟩,Z1231,Z2236,Z3388⟩,⟨⟨Z656,(R Z4131 u43 43),Z656,Z656⟩,Z1556,Z2444,Z3712⟩,⟨Z824,Z1800,Z2693,Z3913⟩⟩,⟨⟨⟨Z159,(R Z4003 u51 51),Z159,Z159⟩,Z1128,Z2029,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,(R (R Z1338 u92 92) u122 122),Z2333,Z3506⟩,⟨⟨Z721,(R Z4150 u51 51),Z721,Z721⟩,Z1608,(R Z2487 u108 108),Z3776⟩,⟨Z920,Z1854,Z2778,Z3931⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,Z1182,Z2053,(R Z3210 u122 122)⟩,⟨⟨(R u75 Z544 75),Z4094,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1501,Z2362,Z3568⟩,⟨Z782,(R Z1655 u92 92),Z2630,Z3830⟩,⟨Z969,(R u101 Z1895 101),(R u63 Z2815 63),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3971 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),(R u101 Z1941 101),(R Z2885 u64 64)⟩,⟨⟨Z404,(R Z4043 u51 51),Z404,Z404⟩,Z1218,(R (R Z2142 u41 41) u58 58),Z3319⟩,⟨⟨(R (R Z590 u11 11) u28 28),Z4118,(R (R Z590 u11 11) u28 28),(R (R Z590 u11 11) u28 28)⟩,Z1538,Z2391,Z3658⟩,⟨Z811,Z1755,Z2681,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u101 Z1999 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z474,(R Z4060 u27 27),Z474,Z474⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3434⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,(R u63 Z1563 63),(R Z2460 u64 64),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,(R u37 (R u21 Z2716 21) 37),Z3919⟩⟩,⟨⟨⟨Z173,Z4008,Z173,Z173⟩,(R u21 Z1140 21),Z2035,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z501,Z4079,Z501,Z501⟩,(R u75 Z1384 75),Z2342,Z3514⟩,⟨⟨(R Z747 u11 11),Z4155,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1630 u64 64),Z2560,Z3783⟩,⟨Z925,Z1867,Z2794,Z3935⟩⟩,⟨⟨⟨Z284,Z4026,Z284,Z284⟩,Z1191,Z2057,Z3302⟩,⟨⟨(R u75 Z548 75),(R Z4098 u60 60),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1511,Z2368,Z3613⟩,⟨Z786,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3861⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),Z2839,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u37 Z1910 37),(R Z2858 u127 127)⟩,⟨⟨(R Z296 u69 69),(R Z4031 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,(R u121 Z2096 121),Z3307⟩,⟨⟨(R u75 Z556 75),Z4106,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1516,Z2373,Z3618⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z2663,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3977,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u37 Z1962 37),Z2906⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4048,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1224,(R Z2168 u122 122),Z3328⟩,⟨⟨Z621,(R Z4124 u43 43),Z621,Z621⟩,Z1543,Z2415,Z3666⟩,⟨Z816,Z1761,Z2686,Z3903⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,(R u85 Z1104 85),Z2017,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z481,Z4067,Z481,Z481⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2311 101),Z3456⟩,⟨⟨Z700,Z4142,Z700,Z700⟩,Z1584,Z2475,Z3758⟩,⟨(R u85 (R u65 Z875 65) 85),Z1839,Z2753,(R Z3924 u27 27)⟩⟩,⟨⟨⟨Z178,Z4013,Z178,Z178⟩,(R u85 Z1159 85),Z2046,Z3193⟩,⟨⟨Z506,Z4085,Z506,Z506⟩,(R u85 Z1481 85),Z2348,Z3524⟩,⟨⟨Z764,(R Z4162 u60 60),Z764,Z764⟩,Z1636,Z2583,Z3820⟩,⟨Z932,(R u37 Z1879 37),Z2799,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3963,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1015 u28 28),(R u101 Z1933 101),Z2865⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,Z1203,Z2117,(R Z3311 u127 127)⟩,⟨⟨(R u75 Z560 75),Z4110,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1527,Z2378,Z3644⟩,⟨Z795,Z1737,Z2674,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2911⟩,⟨⟨Z462,(R Z4053 u27 27),Z462,Z462⟩,Z1228,(R u75 Z2214 75),Z3337⟩,⟨⟨Z647,(R Z4128 u43 43),Z647,Z647⟩,Z1547,Z2435,Z3694⟩,⟨Z820,Z1796,Z2690,Z3909⟩⟩,⟨⟨⟨Z155,Z4000,Z155,Z155⟩,(R u85 Z1109 85),Z2023,(R Z3155 u127 127)⟩,⟨⟨Z492,Z4071,Z492,Z492⟩,Z1319,Z2329,Z3491⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,Z1596,(R Z2484 u108 108),Z3762⟩,⟨Z898,Z1847,Z2771,Z3928⟩⟩,⟨⟨⟨Z182,Z4019,Z182,Z182⟩,(R u85 Z1170 85),Z2050,(R Z3206 u122 122)⟩,⟨⟨(R u75 Z541 75),(R Z4089 u51 51),(R u75 Z541 75),(R u75 Z541 75)⟩,(R u85 Z1493 85),Z2358,Z3547⟩,⟨Z777,Z1648,(R Z2592 u122 122),Z3827⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1891 101),Z2804,(R Z3945 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3968,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1036 u92 92),(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z401,(R Z4040 u43 43),Z401,Z401⟩,Z1215,(R Z2139 u41 41),(R Z3315 u127 127)⟩,⟨⟨(R Z587 u11 11),Z4115,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1533,(R u63 Z2385 63),Z3653⟩,⟨Z806,Z1752,Z2678,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3986 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z471,(R Z4057 u27 27),Z471,Z471⟩,(R u121 Z1265 121),Z2238,Z3412⟩,⟨⟨(R Z665 u69 69),Z4133,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u63 Z1557 63),(R Z2456 u64 64),Z3713⟩,⟨Z825,Z1801,Z2696,Z3914⟩⟩,⟨⟨⟨Z160,(R Z4004 u51 51),Z160,Z160⟩,Z1129,Z2030,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,(R Z1339 u122 122),Z2335,Z3509⟩,⟨⟨Z722,(R (R Z4151 u51 51) u60 60),Z722,Z722⟩,(R Z1627 u28 28),(R u121 Z2516 121),Z3778⟩,⟨Z921,Z1860,Z2790,Z3932⟩⟩,⟨⟨⟨Z187,Z4023,Z187,Z187⟩,Z1187,Z2054,(R u63 Z3231 63)⟩,⟨⟨(R u75 Z545 75),Z4095,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1503,Z2365,Z3569⟩,⟨Z783,Z1656,(R Z2641 u123 123),Z3831⟩,⟨Z971,(R u101 Z1896 101),(R u63 Z2826 63),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3972,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),Z1957,Z2887⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,Z1219,(R Z2143 u58 58),Z3321⟩,⟨⟨(R Z591 u28 28),Z4119,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1539,(R u63 Z2392 63),Z3660⟩,⟨Z812,Z1756,Z2682,Z3897⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3992,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z475,(R Z4061 u27 27),Z475,Z475⟩,(R u121 Z1280 121),(R u37 Z2285 37),Z3436⟩,⟨⟨Z678,Z4137,Z678,Z678⟩,(R u63 Z1569 63),(R Z2461 u64 64),Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,(R u101 (R u85 Z2736 85) 101),Z3920⟩⟩,⟨⟨⟨Z174,Z4009,Z174,Z174⟩,(R u21 Z1142 21),Z2042,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z502,Z4080,Z502,Z502⟩,(R (R Z1389 u92 92) u123 123),Z2343,Z3515⟩,⟨⟨Z748,(R Z4156 u60 60),Z748,Z748⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2562 u49 49) u58 58),Z3795⟩,⟨Z926,(R Z1868 u108 108),Z2795,Z3936⟩⟩,⟨⟨⟨Z287,(R Z4027 u51 51),Z287,Z287⟩,Z1193,Z2058,Z3303⟩,⟨⟨(R u75 Z550 75),Z4100,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1512,Z2369,Z3614⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3866⟩,⟨Z985,Z1905,Z2842,(R Z3954 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),(R u37 Z1911 37),Z2859⟩,⟨⟨(R Z323 u5 5),Z4032,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1200,(R u121 Z2100 121),Z3308⟩,⟨⟨(R u75 Z557 75),(R Z4107 u51 51),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1518,Z2374,Z3619⟩,⟨Z792,Z1712,Z2666,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u37 Z1969 37),Z2907⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z4050 u27 27),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1225,(R (R Z2169 u108 108) u122 122),Z3331⟩,⟨⟨Z622,(R Z4125 u43 43),Z622,Z622⟩,Z1544,Z2421,Z3668⟩,⟨Z817,Z1763,Z2687,Z3906⟩⟩,⟨⟨⟨Z149,(R Z3997 u43 43),Z149,Z149⟩,(R u85 Z1106 85),Z2019,(R u121 Z3137 121)⟩,⟨⟨Z488,Z4068,Z488,Z488⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 Z2316 101),Z3458⟩,⟨⟨Z709,Z4143,Z709,Z709⟩,Z1585,Z2477,Z3759⟩,⟨Z883,Z1842,Z2764,Z3925⟩⟩,⟨⟨⟨Z179,Z4014,Z179,Z179⟩,(R u85 Z1166 85),Z2047,Z3200⟩,⟨⟨Z507,Z4086,Z507,Z507⟩,(R u85 Z1482 85),Z2353,Z3525⟩,⟨⟨(R u75 Z767 75),Z4163,(R u75 Z767 75),(R u75 Z767 75)⟩,Z1640,(R Z2588 u122 122),Z3823⟩,⟨Z933,(R u37 (R Z1888 u5 5) 37),Z2801,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3964,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R u101 Z1934 101),Z2869⟩,⟨⟨Z335,Z4037,Z335,Z335⟩,Z1205,Z2132,(R Z3312 u127 127)⟩,⟨⟨(R u75 Z564 75),(R Z4111 u60 60),(R u75 Z564 75),(R u75 Z564 75)⟩,Z1529,Z2379,Z3645⟩,⟨Z796,Z1749,Z2675,Z3880⟩⟩,⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z463,(R Z4054 u27 27),Z463,Z463⟩,Z1229,(R (R Z2217 u108 108) u123 123),Z3339⟩,⟨⟨Z648,(R Z4129 u43 43),Z648,Z648⟩,Z1550,Z2437,Z3708⟩,⟨Z821,Z1798,Z2691,Z3910⟩⟩,⟨⟨⟨Z156,Z4001,Z156,Z156⟩,(R u85 Z1111 85),Z2025,Z3158⟩,⟨⟨Z495,(R Z4072 u51 51),Z495,Z495⟩,(R (R Z1336 u92 92) u122 122),Z2330,Z3500⟩,⟨⟨Z719,(R Z4148 u51 51),Z719,Z719⟩,(R Z1603 u127 127),Z2485,Z3763⟩,⟨Z899,Z1850,Z2776,Z3929⟩⟩,⟨⟨⟨Z183,Z4020,Z183,Z183⟩,(R u85 Z1171 85),Z2051,(R Z3207 u122 122)⟩,⟨⟨(R u75 Z542 75),(R Z4090 u51 51),(R u75 Z542 75),(R u75 Z542 75)⟩,Z1496,Z2359,Z3564⟩,⟨Z778,(R Z1653 u92 92),(R Z2593 u122 122),Z3828⟩,⟨Z967,(R u101 Z1892 101),Z2806,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3969,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u92 92),(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,Z1216,(R (R Z2140 u41 41) u58 58),Z3317⟩,⟨⟨(R (R Z588 u11 11) u28 28),Z4116,(R (R Z588 u11 11) u28 28),(R (R Z588 u11 11) u28 28)⟩,Z1536,Z2386,Z3654⟩,⟨Z807,Z1753,Z2679,Z3886⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3987,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z472,(R (R Z4058 u27 27) u51 51),Z472,Z472⟩,(R u121 Z1268 121),Z2241,Z3432⟩,⟨⟨(R Z666 u69 69),(R Z4134 u51 51),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1561,(R Z2458 u64 64),Z3715⟩,⟨Z826,Z1808,Z2699,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,(R u21 Z1130 21),Z2031,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z499,(R Z4076 u60 60),Z499,Z499⟩,(R (R Z1340 u92 92) u122 122),Z2340,Z3510⟩,⟨⟨Z723,(R Z4152 u51 51),Z723,Z723⟩,(R (R Z1628 u28 28) u64 64),Z2537,Z3780⟩,⟨Z923,(R Z1865 u108 108),Z2791,(R Z3933 u51 51)⟩⟩,⟨⟨⟨Z191,(R Z4024 u43 43),Z191,Z191⟩,Z1189,Z2055,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u75 Z546 75),Z4096,(R u75 Z546 75),(R u75 Z546 75)⟩,Z1504,Z2366,Z3570⟩,⟨Z784,(R Z1657 u92 92),(R Z2642 u123 123),Z3832⟩,⟨Z980,(R u101 Z1898 101),(R Z2829 u51 51),(R Z3951 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3973,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u37 Z1959 37),Z2897⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4045,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1221,(R (R Z2164 u108 108) u122 122),Z3322⟩,⟨⟨(R u75 Z592 75),Z4120,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1540,(R u63 Z2402 63),Z3661⟩,⟨Z813,Z1757,Z2683,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3993,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),Z2009,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z476,(R (R Z4062 u27 27) u60 60),Z476,Z476⟩,Z1288,(R (R Z2299 u41 41) u61 61),Z3437⟩,⟨⟨Z694,(R Z4138 u60 60),Z694,Z694⟩,(R u63 Z1573 63),Z2464,Z3747⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R u101 (R u85 Z2742 85) 101),Z3921⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,(R u85 Z1156 85),Z2043,Z3186⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,(R u21 Z1455 21),Z2344,Z3517⟩,⟨⟨(R u75 Z751 75),(R Z4157 u60 60),(R u75 Z751 75),(R u75 Z751 75)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2563 u49 49) u58 58),Z3800⟩,⟨Z927,(R Z1869 u108 108),Z2796,(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z288,Z4028,Z288,Z288⟩,Z1195,Z2060,Z3304⟩,⟨⟨(R u75 Z551 75),Z4103,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1513,Z2370,Z3615⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),Z2647,Z3868⟩,⟨Z989,(R u37 Z1906 37),Z2851,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
