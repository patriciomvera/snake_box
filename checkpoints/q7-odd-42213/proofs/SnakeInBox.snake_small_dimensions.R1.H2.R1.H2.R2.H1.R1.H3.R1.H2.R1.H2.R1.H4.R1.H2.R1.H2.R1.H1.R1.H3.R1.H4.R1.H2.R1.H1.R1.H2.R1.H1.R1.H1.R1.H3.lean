import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 57349) (lf 57349)) (node (lf 35736342749201) (lf 116558433779736) (lf 35736342749201) (lf 35736342749201)) (lf 141300197630113) (lf 14698569883)) (node (node (lf 110511187370117) (lf 3211529) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782949) (lf 109964048269376) (lf 2751782949) (lf 2751782949)) (lf 14564270279) (lf 123710025097375)) (node (node (lf 29139004497941) (lf 3522881) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 16175128805)) (node (node (lf 7969714099905612644488) (lf 3457383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824091) (lf 135804653068439) (lf 62129856946225))) (node (node (node (lf 9463472261) (lf 114852565098911132447113276) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910169) (lf 123155772080156) (lf 106113677910169) (lf 106113677910169)) (lf 11953940561512800755716) (lf 51132995575837)) (node (node (lf 918828891648401540) (lf 3277083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1532079) (lf 138551887888456) (lf 1532079) (lf 1532079)) (lf 6241755205) (lf 12986944728738600452128)) (node (node (lf 86321931657349) (lf 3260747) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 8855378520966094717072) (lf 16712081609)) (node (node (lf 981871590655615122) (lf 3506545) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 48934106505241) (lf 958547))) (node (node (node (lf 2617434119) (lf 1720442135247568958) (lf 2617434119) (lf 2617434119)) (node (lf 8264866511433774596240) (lf 136350046027806) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 56630687899719) (lf 123709890863261)) (node (node (lf 927837191354318991) (lf 3522857) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 1695823) (lf 9445746397716005191840)) (node (node (lf 47830433718279) (lf 3408215) (lf 47830433718279) (lf 47830433718279)) (lf 3557072917) (lf 48933972369477) (lf 68726792429645)) (node (node (lf 103914386137229) (lf 3441021) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472861) (lf 123709622509769) (lf 2056403))) (node (node (node (lf 40133315338245) (lf 3162371) (lf 40133315338245) (lf 40133315338245)) (node (lf 1026915284316102788) (lf 117659824472116) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1035945575865450695) (lf 6510338135)) (node (node (lf 3422740499) (lf 3473717) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 14966972559) (lf 13134604257418382180388)) (node (node (lf 18143619768341) (lf 3473761) (lf 18143619768341) (lf 18143619768341)) (lf 4362412057) (lf 990910679573217428) (lf 1957999)) (node (node (lf 88521357615255) (lf 105562780467216) (lf 88521357615255) (lf 88521357615255)) (lf 105015844126878) (lf 9150593986187843240136) (lf 2023543)))) (node (node (node (node (lf 1106053) (lf 1007707) (lf 1106053) (lf 1106053)) (node (lf 35736342732817) (lf 126454038577176) (lf 35736342732817) (lf 35736342732817)) (lf 9445602264933595480224) (lf 68725987057755)) (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670245) (lf 125357211287616) (lf 3288670245) (lf 3288670245)) (lf 14027399305) (lf 1008928926708973726)) (node (node (lf 29139004465157) (lf 3342661) (lf 29139004465157) (lf 29139004465157)) (lf 97318524493969) (lf 114912858284177) (lf 16712081639)) (node (node (lf 972865490711117960) (lf 3342701) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738222026805) (lf 9076770979996205891734) (lf 13577312605488510795824))) (node (node (node (lf 10000375941) (lf 139104127525053) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454623) (lf 136349911810076) (lf 123708011454623) (lf 123708011454623)) (lf 112713432342661) (lf 105181121531399715726917660)) (node (node (lf 9961593105863934074886) (lf 3522845) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094042157) (lf 126458065109076) (lf 4094042157) (lf 4094042157)) (lf 100344827939109294114897932) (lf 141302345490653)) (node (node (lf 117108257235077) (lf 3359055) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 1728595) (lf 1117024664420122824)) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 53332287332377) (lf 974899))) (node (node (node (lf 10134560903) (lf 141304224751841) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 105564391079976) (lf 55528894308389) (lf 55528894308389)) (lf 56630687883271) (lf 139103053717661)) (node (node (lf 82209907429028706310520840) (lf 3309867) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8707709976289488437388) (lf 136354743648356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6375989319) (lf 6913040483)) (node (node (lf 10256777027746147745798) (lf 3539287) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103915996881045) (lf 48933972254741) (lf 13429788191944442740780)) (node (node (lf 8117288054694580748428) (lf 3359103) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 119311441666201) (lf 1728691))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613383) (lf 131953475846196) (lf 56627600613383) (lf 56627600613383)) (lf 1035945575865442438) (lf 6510338079)) (node (node (lf 14161191059) (lf 3326265) (lf 14161191059) (lf 14161191059)) (lf 12819226767) (lf 62127843434569) (lf 15369543845)) (node (node (lf 84628054144109948558278664) (lf 3228003) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1405158271601672216) (lf 1761367) (lf 7584211023)) (node (node (lf 105014032031887) (lf 123154966773776) (lf 105014032031887) (lf 105014032031887)) (lf 35738356260897) (lf 9150593986187708924056) (lf 974951)))) (node (node (node (node (lf 1089541) (lf 138555311210682) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 86871887822876) (lf 53330676293657) (lf 53330676293657)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 9887797121270329483268) (lf 3277079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318121808009) (lf 138551351017536) (lf 97318121808009) (lf 97318121808009)) (lf 1695949) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3375433) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849681) (lf 123709085556937) (lf 16711999657)) (node (node (lf 10404369013426366930962) (lf 3285391) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860085) (lf 53332287348821) (lf 16175177937))) (node (node (node (lf 13221666949) (lf 1139548160517701820) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893777) (lf 105563719991326) (lf 106113677893777) (lf 106113677893777)) (lf 117111747289221) (lf 123709890977949)) (node (node (lf 96217938927759) (lf 3244321) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 14027432077) (lf 141302345490593)) (node (node (lf 117110136348821) (lf 3293521) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 6107619411) (lf 1117024664285675688)) (node (node (lf 51131384569877) (lf 3473785) (lf 51131384569877) (lf 51131384569877)) (lf 103916399665309) (lf 66526963769417) (lf 811091))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (lf 118211393167559) (lf 9298167940976811344028)) (node (node (lf 7674638256168252850316) (lf 3211569) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 7449731087) (lf 1876069)) (node (node (lf 118208171548823) (lf 3178845) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 102762974726248130400632852) (lf 139104396091565)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 4362592315) (lf 123709622493337) (lf 8121131093))) (node (node (node (lf 110510650499207) (lf 3326211) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005338443943) (lf 1736788) (lf 127005338443943) (lf 127005338443943)) (lf 48933703852101) (lf 52232641437727)) (node (node (lf 14161240211) (lf 3244351) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 62127843418185) (lf 61029808365639)) (node (node (lf 88520954929289) (lf 3391845) (lf 88520954929289) (lf 88520954929289)) (lf 4228341811) (lf 103366625961301253300994070) (lf 13503521126143398363182)) (node (node (lf 8191210140627843104910) (lf 136349106503696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11806208975238779502624) (lf 6376087635) (lf 16712130775)))) (node (node (node (node (lf 2483134469) (lf 14020088513050675347548) (lf 2483134469) (lf 2483134469)) (node (lf 88521357631633) (lf 105563585773596) (lf 88521357631633) (lf 88521357631633)) (lf 55530236715013) (lf 68725987057741)) (node (node (lf 112710479126669) (lf 3408153) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 125357748158536) (lf 792726454291169416) (lf 792726454291169416)) (lf 1679437) (lf 53332555735073)) (node (node (lf 117108257235091) (lf 3490121) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 132506252353737) (lf 16175112361)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 53332287348809) (lf 17248952497))) (node (node (node (lf 1543577607) (lf 7986864223) (lf 1543577607) (lf 1543577607)) (node (lf 123705863905425) (lf 123155906297886) (lf 123705863905425) (lf 123705863905425)) (lf 1026937276964839556) (lf 123709890928845)) (node (node (lf 113810124955783) (lf 3227943) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686285) (lf 136353804124246) (lf 11879686285) (lf 11879686285)) (lf 15906611405) (lf 123709890896033)) (node (node (lf 7822230220957683957892) (lf 3473749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187621) (lf 14295916691) (lf 62129722662957)) (node (node (lf 88521223397525) (lf 3219847) (lf 88521223397525) (lf 88521223397525)) (lf 106115557138589) (lf 123709622509781) (lf 2056439))) (node (node (node (lf 7305658333200028598407) (lf 141303419248833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 1474612) (lf 99517413499013) (lf 99517413499013)) (lf 127008023109831) (lf 1826911)) (node (node (lf 1543675923) (lf 3309875) (lf 1543675923) (lf 1543675923)) (lf 7449468943) (lf 14966972615) (lf 13134604257418382426180)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120705077) (lf 121510599237829) (lf 1135039063399366828)) (node (node (lf 34636696838159) (lf 85771570872336) (lf 34636696838159) (lf 34636696838159)) (lf 4228243487) (lf 136904298930377) (lf 8389566517))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (node (lf 126455515512999) (lf 1884262) (lf 126455515512999) (lf 126455515512999)) (lf 12101460469257547055112) (lf 123710025195735)) (node (node (lf 46730922074131) (lf 3375425) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446957) (lf 62128917192777) (lf 13208400238163494748198)) (node (node (lf 119307817394325) (lf 3539301) (lf 119307817394325) (lf 119307817394325)) (lf 16845873339) (lf 103367511432038389123694614) (lf 131957436235950)) (node (node (lf 18144022470673) (lf 98966247473176) (lf 18144022470673) (lf 18144022470673)) (lf 141300197744801) (lf 14832853147) (lf 1693419988264583256))))) (node (node (node (node (node (lf 155653) (lf 1024123) (lf 155653) (lf 155653)) (node (lf 53328528793617) (lf 117657945423896) (lf 53328528793617) (lf 53328528793617)) (lf 869299194305052832) (lf 9224371956933029675162)) (node (node (lf 110512261111941) (lf 3178765) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 116561118134336) (lf 22542605918217) (lf 22542605918217)) (lf 13490512009) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (lf 91880723694654925561987088) (lf 101553901350691461298487312) (lf 16711999717)) (node (node (lf 972865490711134356) (lf 3506535) (lf 972865490711134356) (lf 972865490711134356)) (lf 16845856923) (lf 9076798002144061571270) (lf 62129856716849))) (node (node (node (lf 10000343173) (lf 14020088509751603462204) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954585) (lf 125354795368476) (lf 123705863954585) (lf 123705863954585)) (lf 11953940565911115702276) (lf 68725718556701)) (node (node (lf 918828892453732493) (lf 3326235) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12483674284) (lf 117661971955796) (lf 12483674284) (lf 12483674284)) (lf 7315497029) (lf 12986944728738332016672)) (node (node (lf 99516339658901) (lf 3293515) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 8855446076609906966672) (lf 16712081577)) (node (node (lf 981886983952629915) (lf 3359091) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810925) (lf 66526426882073) (lf 1007735))) (node (node (node (lf 4764917767) (lf 1720439936224313406) (lf 4764917767) (lf 4764917767)) (node (lf 8265006124671624773776) (lf 138549069316126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 47833655336967) (lf 139103322218653)) (node (node (lf 26939175854089) (lf 3162411) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992653) (lf 136354475212896) (lf 12684992653) (lf 12684992653)) (lf 5436465223) (lf 9445746397716005126304)) (node (node (lf 47830836371475) (lf 3424599) (lf 47830836371475) (lf 47830836371475)) (lf 33538661720085) (lf 51132995625029) (lf 68726792429613)) (node (node (lf 121506572181645) (lf 3473789) (lf 121506572181645) (lf 121506572181645)) (lf 103915996946589) (lf 136904298930391) (lf 2056371))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (node (lf 1026919682631049348) (lf 123157382692916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 963883583378350214) (lf 53332690001951)) (node (node (lf 10134659219) (lf 3506485) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 8781650092566125265038) (lf 130307497681061)) (node (node (lf 1677910037) (lf 3490145) (lf 1677910037) (lf 1677910037)) (lf 8120705065) (lf 972894631594852500) (lf 7584211047)) (node (node (lf 88521357615247) (lf 109960827043856) (lf 88521357615247) (lf 88521357615247)) (lf 1581121) (lf 8265118743802991411352) (lf 991351)))) (node (node (node (node (lf 1204357) (lf 1007675) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 131951596797976) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231053472) (lf 53332555816989)) (node (node (lf 7379454313395251101828) (lf 3326229) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670217) (lf 126456722931776) (lf 3288670217) (lf 3288670217)) (lf 7969930299079227113608) (lf 1008928926708908190)) (node (node (lf 46731190509573) (lf 3211591) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849705) (lf 132506252353743) (lf 16175128777)) (node (node (lf 32437673631771) (lf 3211631) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 9076798002144061472918) (lf 1657386792661942320))) (node (node (node (lf 11074117765) (lf 1153060609606910172) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 138548935098396) (lf 88521223381137) (lf 88521223381137)) (lf 125908377215173) (lf 105181121517887267174711324)) (node (node (lf 87420906365063) (lf 3359007) (lf 87420906365063) (lf 87420906365063)) (node (lf 7315267629) (lf 131955623329876) (lf 7315267629) (lf 7315267629)) (lf 14027432133) (lf 123710025212065)) (node (node (lf 117110136316053) (lf 3490127) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5839167571) (lf 1080990369708572840)) (node (node (lf 33537319477275) (lf 3408249) (lf 33537319477275) (lf 33537319477275)) (lf 106115557187765) (lf 66526426865737) (lf 1007715))) (node (node (node (lf 11208302727) (lf 141304224751809) (lf 11208302727) (lf 11208302727)) (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (lf 12027664488512367419398) (lf 139103053652125)) (node (node (lf 6493974569610265067656) (lf 3326251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1433647) (lf 138553766936676) (lf 1433647) (lf 1433647)) (lf 7449731143) (lf 194620404039779)) (node (node (lf 87421443301523) (lf 3359067) (lf 87421443301523) (lf 87421443301523)) (lf 103366241173668) (lf 51132995510293) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401632412) (lf 136903762043033) (lf 1126035161941164210))) (node (node (node (lf 79790579942186610048679940) (lf 3260675) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266567) (lf 136351522422836) (lf 56628003266567) (lf 56628003266567)) (lf 1646665) (lf 6376087639)) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 62128917192783) (lf 130307497435301)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (lf 1405189057927249944) (lf 52232775721031) (lf 7584210991)) (node (node (lf 7010483411371519295630) (lf 125353990062096) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4362592305) (lf 1794139) (lf 974935)))) (node (node (node (node (lf 1409359877) (lf 2072701) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293649) (lf 92369446043676) (lf 53330676293649) (lf 53330676293649)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 86321394720901) (lf 3293463) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879653541) (lf 116561655005256) (lf 11879653541) (lf 11879653541)) (lf 1794253) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 3408201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 114912724066449) (lf 15503794345)) (node (node (lf 87421711769747) (lf 3309935) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860061) (lf 48934106603593) (lf 16175177905))) (node (node (node (lf 13221798021) (lf 1153060608667254972) (lf 13221798021) (lf 13221798021)) (node (lf 123705863938193) (lf 109961766567966) (lf 123705863938193) (lf 123705863938193)) (lf 125908377182341) (lf 139103053766869)) (node (node (lf 113810124972175) (lf 3309861) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307602444) (lf 125358687682646) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14832738501) (lf 123709890961617)) (node (node (lf 117110136283269) (lf 3375445) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 5839151123) (lf 1941613)) (node (node (lf 85837127663781805736280084) (lf 3506553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 53332287234073) (lf 811059))) (node (node (node (lf 11208417415) (lf 141303956250849) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 113812943986823) (lf 9298167940976811278492)) (node (node (lf 7674638256168252850312) (lf 3309873) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (lf 100949364644900102929432590) (lf 59930162520133)) (node (node (lf 118207768879239) (lf 3277149) (lf 118207768879239) (lf 118207768879239)) (lf 103366241058964) (lf 102762974708232082422267924) (lf 139104127590605)) (node (node (lf 34636831121435) (lf 3506559) (lf 34636831121435) (lf 34636831121435)) (lf 4362592303) (lf 136903762026697) (lf 8121131061))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (node (lf 127004935774343) (lf 1753174) (lf 127004935774343) (lf 127004935774343)) (lf 12101460473106039095364) (lf 6376054815)) (node (node (lf 7748434236364146507923) (lf 3309887) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446959) (lf 44535388905489) (lf 61029808136231)) (node (node (lf 119307817394327) (lf 3424613) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124558541550665754) (lf 103367511432038939215151126) (lf 132507192058063)) (node (node (lf 8191210140627843072142) (lf 138548129792016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691421873) (lf 104576584825608357357961242) (lf 16577781975)))) (node (node (node (node (lf 4630618117) (lf 14020088513050675347516) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910173) (lf 109961632350236) (lf 106113677910173) (lf 106113677910173)) (lf 55531042086981) (lf 53332555702301)) (node (node (lf 112711552868493) (lf 3473689) (lf 112711552868493) (lf 112711552868493)) (node (lf 163831125229612) (lf 126457259802696) (lf 163831125229612) (lf 163831125229612)) (lf 5436448837) (lf 12986944728738600517712)) (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 123709085524113) (lf 16711983305)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 35738221912093) (lf 66526963769431) (lf 9445818464107209818288))) (node (node (node (lf 4764803079) (lf 1720442135784570974) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454617) (lf 125354929586206) (lf 123708011454617) (lf 123708011454617)) (lf 1630279) (lf 139103322218709)) (node (node (lf 783713206245908614) (lf 3309863) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 14832738445) (lf 141302345474209)) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 14698602707) (lf 68727060930637)) (node (node (lf 103914654638235) (lf 3375485) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472885) (lf 119311441764553) (lf 2023635))) (node (node (node (lf 1122313) (lf 1157563659344281824) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (lf 118211393151111) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 16040714439) (lf 13134604257418382426148)) (node (node (lf 963857191877664914) (lf 3375457) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557105689) (lf 121510599237781) (lf 1080994217999302828)) (node (node (lf 86441664369572614550798358) (lf 86871082516496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11732417495893935505438) (lf 123709622395033) (lf 7852564565))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 126455515504774) (lf 1966192) (lf 126455515504774) (lf 126455515504774)) (lf 12101460473106039095304) (lf 123710025195679)) (node (node (lf 29139004465171) (lf 3408193) (lf 29139004465171) (lf 29139004465171)) (lf 35737416572945) (lf 53331750363153) (lf 13208400242012120989734)) (node (node (lf 119307280490633) (lf 3359079) (lf 119307280490633) (lf 119307280490633)) (lf 12819325107) (lf 122610110882003) (lf 131407076245678)) (node (node (lf 35736342749213) (lf 1245208) (lf 35736342749213) (lf 35736342749213)) (lf 106115557105825) (lf 14967070931) (lf 16712130777))))) (node (node (node (node (node (lf 155655) (lf 8389615707) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 1153027620231151792) (lf 1810525)) (node (node (lf 92919001391241) (lf 3326223) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670247) (lf 117660629778496) (lf 3288670247) (lf 3288670247)) (lf 14564270277) (lf 122609976598687)) (node (node (lf 46730922074117) (lf 3178821) (lf 46730922074117) (lf 46730922074117)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 15504023753)) (node (node (lf 972861642219094152) (lf 3178861) (lf 972861642219094152) (lf 972861642219094152)) (lf 9224227824150620029082) (lf 8191327264458147414166) (lf 1657386792662171728))) (node (node (node (lf 11074084997) (lf 141304224768189) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910161) (lf 126454307012636) (lf 106113677910161) (lf 106113677910161)) (lf 117111747322053) (lf 68725718491165)) (node (node (lf 918828892453707908) (lf 3375389) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 7315628109) (lf 12986944727638820388896)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 8855446076609906933904) (lf 16174882985)) (node (node (lf 981886983818403986) (lf 3391859) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810909) (lf 53332287332425) (lf 974947))) (node (node (node (lf 4765048839) (lf 14093861976347205419070) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 56629748359175) (lf 139103053717709)) (node (node (lf 44533509398543) (lf 3195179) (lf 44533509398543) (lf 44533509398543)) (node (lf 15906349229) (lf 126459138850916) (lf 15906349229) (lf 15906349229)) (lf 6376005711) (lf 9445746397715736690848)) (node (node (lf 47830836371463) (lf 3473751) (lf 47830836371463) (lf 47830836371463)) (lf 93091568025196665124454420) (lf 51132995624981) (lf 13429734148748914294828)) (node (node (lf 121508719730837) (lf 3506557) (lf 121508719730837) (lf 121508719730837)) (lf 139100905971885) (lf 123709622509721) (lf 1859795))) (node (node (node (lf 40133852274697) (lf 3195139) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 1035941177416278150) (lf 6510338127)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (lf 11745419407) (lf 1712209) (lf 15906676933)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (lf 8120705049) (lf 990909030104334484) (lf 62129856897103)) (node (node (lf 105014166282395) (lf 116557896908816) (lf 105014166282395) (lf 105014166282395)) (lf 4362592317) (lf 9150562459341049888920) (lf 8121147495)))) (node (node (node (node (lf 1204359) (lf 16980599003) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 136349643374616) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620096835744) (lf 68725718605909)) (node (node (lf 24740957921293) (lf 3211543) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920688686960707141640) (lf 131954281152576) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 745549) (lf 1008928926440472734)) (node (node (lf 46732801187861) (lf 3227975) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783057) (lf 123709085573265) (lf 16175128745)) (node (node (lf 50029859676187) (lf 3244399) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311931) (lf 9076798001593970114710) (lf 1657386792527724592))) (node (node (node (lf 13221601413) (lf 1153060609606910140) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893785) (lf 98966650126366) (lf 106113677893785) (lf 106113677893785)) (lf 117111478853765) (lf 123709890978005)) (node (node (lf 96216999387271) (lf 3440927) (lf 96216999387271) (lf 96216999387271)) (node (lf 4094009381) (lf 136353669906516) (lf 4094009381) (lf 4094009381)) (lf 14832771277) (lf 123710025179297)) (node (node (lf 99516339626117) (lf 3178833) (lf 99516339626117) (lf 99516339626117)) (lf 1378133375302656018) (lf 6107603027) (lf 1117019166727536808)) (node (node (lf 15944730714125) (lf 3424633) (lf 15944730714125) (lf 15944730714125)) (lf 106115557187741) (lf 48933972287513) (lf 1007699))) (node (node (node (lf 13355786375) (lf 141304224686305) (lf 13355786375) (lf 13355786375)) (node (lf 10773132750418941878276) (lf 116559507521576) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12027736546106405347334) (lf 9298167940976811344076)) (node (node (lf 7674566190327676371080) (lf 3391789) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 5302181903) (lf 15504023779)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (lf 103366241173652) (lf 102762974726248130400632900) (lf 132507057823949)) (node (node (lf 8117414157133615939724) (lf 3408255) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298010295745849426076) (lf 123709622493385) (lf 8389599349))) (node (node (node (lf 84122371432583) (lf 3293443) (lf 84122371432583) (lf 84122371432583)) (node (lf 1324083581899038726) (lf 1572928) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 44535120453701) (lf 6376087583)) (node (node (lf 14161207443) (lf 3178813) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715618958) (lf 53331750412305) (lf 1062975421309026468)) (node (node (lf 84122774184073) (lf 3342691) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 52232641372183) (lf 7449927759)) (node (node (lf 8191075032088930599054) (lf 126453501706256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4362592289) (lf 6376104027) (lf 7986798679)))) (node (node (node (node (lf 4630585349) (lf 68727732019293) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 98966515908636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 95117487743109) (lf 3326231) (lf 95117487743109) (lf 95117487743109)) (node (lf 11342749833) (lf 117661166649416) (lf 11342749833) (lf 11342749833)) (lf 1794255) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 132506252353741) (lf 16712081637)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977645) (lf 66526426882133) (lf 132507057660081))) (node (node (node (lf 7231862348606289805445) (lf 8255299679) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454621) (lf 116558836432926) (lf 123708011454621) (lf 123708011454621)) (lf 954875284611965060) (lf 121510733455517)) (node (node (lf 113811198713999) (lf 3326245) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686309) (lf 126458199326806) (lf 11879686309) (lf 11879686309)) (lf 15906480325) (lf 141302345474265)) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 14430150867) (lf 68727060930661)) (node (node (lf 85837127663780156267462668) (lf 3539321) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139100906021021) (lf 66526963769369) (lf 679987))) (node (node (node (lf 13355901063) (lf 141303956250817) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063557) (lf 131952670539816) (lf 99517145063557) (lf 99517145063557)) (lf 127008023060679) (lf 9298154428528259072156)) (node (node (lf 7674638256168252833928) (lf 3326257) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (lf 14027448519) (lf 59930162520101)) (node (node (lf 118208171532435) (lf 3342685) (lf 118208171532435) (lf 118208171532435)) (lf 4362510377) (lf 102762974726246480931749908) (lf 139104127590573)) (node (node (lf 34636831121431) (lf 3539327) (lf 34636831121431) (lf 34636831121431)) (lf 4362592287) (lf 119311307448473) (lf 8389566565))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005338427527) (lf 1835104) (lf 127005338427527) (lf 127005338427527)) (lf 99135164195684672269221896) (lf 6375989279)) (node (node (lf 1220629) (lf 3326271) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 62128917192781) (lf 13208400242012121219142)) (node (node (lf 119307280507017) (lf 3457381) (lf 119307280507017) (lf 119307280507017)) (lf 12819341499) (lf 103367511405016791359471638) (lf 132507191861423)) (node (node (lf 1318945) (lf 85772107743256) (lf 1318945) (lf 1318945)) (lf 106115691421857) (lf 14967087323) (lf 136356019618006)))) (node (node (node (node (lf 2483200005) (lf 14020088513050675216444) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (lf 55531042021381) (lf 68725987057693)) (node (node (lf 95118293049477) (lf 3522841) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433773) (lf 131954818023496) (lf 1433773) (lf 1433773)) (lf 6241787981) (lf 106389051217826615441096736)) (node (node (lf 117108525670547) (lf 3195211) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833297) (lf 132506252353681) (lf 16711983273)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311917) (lf 53332287348761) (lf 1007733))) (node (node (node (lf 1543626759) (lf 1720442135784570942) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454609) (lf 126454441230366) (lf 123708011454609) (lf 123708011454609)) (lf 47834058006599) (lf 123709890928797)) (node (node (lf 927828394321764486) (lf 3326247) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 15906480269) (lf 9445746397716005191888)) (node (node (lf 47830433718291) (lf 3539285) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 14430134419) (lf 68727060930605)) (node (node (lf 86322065875085) (lf 3391869) (lf 86322065875085) (lf 86322065875085)) (lf 106115557073053) (lf 136903762043093) (lf 2023603))) (node (node (node (lf 40133315338247) (lf 1157563658807279808) (lf 40133315338247) (lf 40133315338247)) (node (lf 125905692565637) (lf 109963242962996) (lf 125905692565637) (lf 125905692565637)) (lf 127007486173319) (lf 6510338139)) (node (node (lf 3422724115) (lf 3391797) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 13893165199) (lf 13134604253569890156580)) (node (node (lf 963857191810515078) (lf 3408225) (lf 963857191810515078) (lf 963857191810515078)) (lf 8120606761) (lf 121510330671253) (lf 1135039063399170220)) (node (node (lf 86441664369572614550798350) (lf 98965710602256) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691405471) (lf 136904298930329) (lf 7852564533))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 1384489) (lf 2031736) (lf 1384489) (lf 1384489)) (lf 12101460473106039078920) (lf 123710025162959)) (node (node (lf 46731190509587) (lf 3473729) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446953) (lf 62127843385361) (lf 16040911075)) (node (node (lf 119307817394313) (lf 3408231) (lf 119307817394313) (lf 119307817394313)) (lf 12819325083) (lf 135804653084887) (lf 1974385)) (node (node (lf 53328528793629) (lf 105563317338136) (lf 53328528793629) (lf 53328528793629)) (lf 141300197728433) (lf 16846151899) (lf 17249018073))))) (node (node (node (node (node (lf 141838207991812) (lf 8389615675) (lf 141838207991812) (lf 141838207991812)) (node (lf 53328528777241) (lf 125354526933016) (lf 53328528777241) (lf 53328528777241)) (lf 1153027620231151776) (lf 53332555817045)) (node (node (lf 110511187435657) (lf 3522833) (lf 110511187435657) (lf 110511187435657)) (node (lf 2751782921) (lf 123158187999296) (lf 2751782921) (lf 2751782921)) (lf 13490495625) (lf 1008928926708973774)) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 132505178595529) (lf 15504023721)) (node (node (lf 972865490711134344) (lf 3309933) (lf 972865490711134344) (lf 972865490711134344)) (lf 1548349) (lf 9076798002144061571222) (lf 1657386792662171696))) (node (node (node (lf 13221568645) (lf 141304224522429) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954577) (lf 131951865233436) (lf 123705863954577) (lf 123705863954577)) (lf 125907840344261) (lf 105180088500219139439820828)) (node (node (lf 1171471) (lf 3440925) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 125358553464916) (lf 3288703013) (lf 3288703013)) (lf 7315496973) (lf 123710025212121)) (node (node (lf 99516071190661) (lf 3391821) (lf 99516071190661) (lf 99516071190661)) (lf 8855234388183685070992) (lf 8855446076609772716176) (lf 16711753897)) (node (node (lf 981886983952621714) (lf 3252619) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570745373) (lf 66526963769429) (lf 974931))) (node (node (node (lf 9597689991) (lf 141304224751857) (lf 9597689991) (lf 9597689991)) (node (lf 55528357437477) (lf 1376296) (lf 55528357437477) (lf 55528357437477)) (lf 56630687948871) (lf 121510330736797)) (node (node (lf 82208726765350394861289480) (lf 3244331) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 15906218125) (lf 131956697071716) (lf 15906218125) (lf 15906218125)) (lf 7449747535) (lf 9445746396616225063072)) (node (node (lf 10256524826167014998022) (lf 3490135) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103915996995749) (lf 51133264076821) (lf 13429788193594314162220)) (node (node (lf 6936696433977169445004) (lf 3539325) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 136903762043081) (lf 1859763))) (node (node (node (lf 40134926016521) (lf 3227907) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628003282983) (lf 126455917625396) (lf 56628003282983) (lf 56628003282983)) (lf 1035945575462789254) (lf 53332689936415)) (node (node (lf 12013707411) (lf 3227961) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 53331750412361) (lf 15906676901)) (node (node (lf 2214797321) (lf 3539297) (lf 2214797321) (lf 2214797321)) (lf 8120508441) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 87421577519247) (lf 117657408552976) (lf 87421577519247) (lf 87421577519247)) (lf 35738356260913) (lf 9150593986187843141784) (lf 8121147479)))) (node (node (node (node (lf 9798992004) (lf 16980598971) (lf 9798992004) (lf 9798992004)) (node (lf 53328528744465) (lf 138548666662936) (lf 53328528744465) (lf 53328528744465)) (lf 1613893) (lf 51133398294557)) (node (node (lf 42333143965709) (lf 3227927) (lf 42333143965709) (lf 42333143965709)) (node (lf 11342766245) (lf 136352327729216) (lf 11342766245) (lf 11342766245)) (lf 181425459019852) (lf 1004422578034032798)) (node (node (lf 46732801122309) (lf 3342663) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607919) (lf 132505178595473) (lf 16711999689)) (node (node (lf 10404368998033204142098) (lf 3260783) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504349) (lf 1777753) (lf 132507192107217))) (node (node (node (lf 11074183301) (lf 1153060609606779068) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938201) (lf 1294366) (lf 123705863938201) (lf 123705863938201)) (lf 125908377247941) (lf 139103322218715)) (node (node (lf 113809185431687) (lf 3522847) (lf 113809185431687) (lf 113809185431687)) (node (lf 7315234853) (lf 138552693194836) (lf 7315234853) (lf 7315234853)) (lf 15906513101) (lf 123710025113761)) (node (node (lf 117108525670533) (lf 3211601) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 5704933395) (lf 1117024664419893416)) (node (node (lf 51129237069845) (lf 3449251) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472891) (lf 66526426865689) (lf 1007667))) (node (node (node (lf 10134610055) (lf 141304224686273) (lf 10134610055) (lf 10134610055)) (node (lf 10773348923201055662084) (lf 123156577386536) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12027736550504854511622) (lf 8265136760400524181660)) (node (node (lf 7674638247921714299016) (lf 3178801) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 7449862223) (lf 15436906723)) (node (node (lf 87421443301511) (lf 3440987) (lf 87421443301511) (lf 87421443301511)) (lf 99517749035156) (lf 102762089264516544363790356) (lf 139104396091597)) (node (node (lf 8117414157133615890572) (lf 3441023) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 136904298930389) (lf 8121131109))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218610196615) (lf 1638472) (lf 96218610196615) (lf 96218610196615)) (lf 48933166964805) (lf 6376054863)) (node (node (lf 12013756563) (lf 3211583) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 53331750395977) (lf 1892455)) (node (node (lf 119307280507029) (lf 3375461) (lf 119307280507029) (lf 119307280507029)) (lf 4228358203) (lf 103367511432038939215151174) (lf 7449927727)) (node (node (lf 8191210140627843104918) (lf 131951059927056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575921) (lf 8255152219) (lf 16712130791)))) (node (node (node (node (lf 1409392645) (lf 68726792364093) (lf 1409392645) (lf 1409392645)) (node (lf 88521357631641) (lf 1277980) (lf 88521357631641) (lf 88521357631641)) (lf 46734143692805) (lf 53332555767837)) (node (node (lf 95118293082253) (lf 3375385) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653513) (lf 123158724870216) (lf 11879653513) (lf 11879653513)) (lf 14631420108) (lf 53332689952801)) (node (node (lf 99516071190675) (lf 3457353) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 123709085556881) (lf 16175112393)) (node (node (lf 120407194837147) (lf 3375473) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977629) (lf 48934106603545) (lf 17248952529))) (node (node (node (lf 1105927) (lf 8255299647) (lf 1105927) (lf 1105927)) (node (lf 106113677861009) (lf 117658348077086) (lf 106113677861009) (lf 106113677861009)) (lf 1026932878649892996) (lf 139103053766813)) (node (node (lf 96217938911367) (lf 3211559) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 13758931085) (lf 123709890961569)) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094074931) (lf 14698586323) (lf 62129722662989)) (node (node (lf 85837127663781805736230924) (lf 3187075) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557138605) (lf 66526426767385) (lf 111830139851395718072385586))) (node (node (node (lf 13356032135) (lf 141303956119745) (lf 13356032135) (lf 13356032135)) (node (lf 125906229469349) (lf 136350717116456) (lf 125906229469349) (lf 125906229469349)) (lf 118210990497927) (lf 9298167940976408625308)) (node (node (lf 1204243) (lf 3195187) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 14966989007) (lf 55531981545509)) (node (node (lf 118208171532423) (lf 3211615) (lf 118208171532423) (lf 118208171532423)) (lf 4362510361) (lf 102762974726248130400518164) (lf 139104127393965)) (node (node (lf 34636696870935) (lf 83572547584016) (lf 34636696870935) (lf 34636696870935)) (lf 4228341791) (lf 136903762026649) (lf 8389566549))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 95668787273862) (lf 1867876) (lf 95668787273862) (lf 95668787273862)) (lf 12101424440460528091144) (lf 105784551419033653416149022)) (node (node (lf 15944596496403) (lf 3350935) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 53331750395921) (lf 13208400242012121219110)) (node (node (lf 88520954912905) (lf 3506533) (lf 88520954912905) (lf 88520954912905)) (lf 12685107355) (lf 103367511432038939215052822) (lf 131957436235982)) (node (node (lf 18144022470681) (lf 86871619387416) (lf 18144022470681) (lf 18144022470681)) (lf 141300197744817) (lf 16846135515) (lf 2039929)))) (node (node (node (node (lf 4630683653) (lf 14020088513050138345532) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 117658213859356) (lf 88521357598865) (lf 88521357598865)) (lf 11953868503918762827780) (lf 68725718556749)) (node (node (lf 918820095555379332) (lf 3162395) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1532077) (lf 136352864600136) (lf 1532077) (lf 1532077)) (lf 7315529805) (lf 12986944728738600517664)) (node (node (lf 117110136283283) (lf 3244363) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 8855446076609906966728) (lf 15369576617)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 66526426882121) (lf 958563))) (node (node (node (lf 2617368583) (lf 1720442135784439870) (lf 2617368583) (lf 2617368583)) (node (lf 7084274890716363292816) (lf 131951999451166) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 56630151028807) (lf 139103322218701)) (node (node (lf 927837190414786694) (lf 3457321) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11611185293) (lf 126458870415456) (lf 11611185293) (lf 11611185293)) (lf 8707854109071898083468) (lf 8302034753247350751392)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 1744981) (lf 62129722466349)) (node (node (lf 121508719763613) (lf 3416479) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472877) (lf 119311441764505) (lf 2056419))) (node (node (node (lf 40133852209159) (lf 1157561459784024256) (lf 40133852209159) (lf 40133852209159)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (lf 127008023044231) (lf 53332690001999)) (node (node (lf 1812127763) (lf 3424565) (lf 1812127763) (lf 1812127763)) (lf 11879702671) (lf 16040845519) (lf 107598678076771388835266596)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (lf 8120606745) (lf 990910679573217476) (lf 1135037413527748780)) (node (node (lf 86441664369572614550765582) (lf 1179664) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 136903761928345) (lf 7852433461))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663461) (lf 2064508) (lf 26940786663461) (lf 26940786663461)) (lf 14027399367) (lf 123710025162911)) (node (node (lf 46732801122323) (lf 3506497) (lf 46732801122323) (lf 46732801122323)) (lf 62125695639569) (lf 62128917192721) (lf 9076870067985174806694)) (node (node (lf 720660063086346376) (lf 3424615) (lf 720660063086346376) (lf 720660063086346376)) (lf 16845889723) (lf 122609976533143) (lf 62129856946257)) (node (node (lf 53328528793625) (lf 109961363914776) (lf 53328528793625) (lf 53328528793625)) (lf 141300197728417) (lf 14967070875) (lf 140754200477912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4a56cc363148d 0x15ba56dc5b10b4e 0x29d256ec4410b32 0x3a56fca730b36) (w 0x2b8e0368ae180f2 0x2b96096825506a5 0x15ca573c803107d 0x1eb42a64ae98a56)) (q (w 0x270449c8aeb9032 0x25cc4ba887710f2 0x21e639a84150dc2 0x2bb63d387ad107d) (w 0x2bbe03a8081001d 0x2664578c9bf12e1 0x15dc3d3857095e7 0x15de1dc834c8ae3))) (q (q (w 0x244457ac9cb127d 0x110423c857115ef 0x2bee4df89bc95f3 0x2bfe40c8afd92ba) (w 0x1d8c41e4b018d3e 0x29405780ce9607 0xc421b4b05892e 0x157c2b0874b160f)) (q (w 0x2c2629b880d1056 0x6e60dc80e5033d 0x125a585caf5112d 0x1582586c6810cf6) (w 0x1542587c82b0f82 0x3a588c52b0b26 0x2722589c117024e 0x2c5e4dd8b159396)))) (q (q (q (w 0x1fac339881d107e 0x53c0074b199006 0x162a58ec14b1637 0x11442c2c5850f76) (w 0x10b42b1458b8cfa 0x2bec4cc4b1f8266 0x2c8e3c288191643 0x2c9643f89c91085)) (q (w 0x2c9e4258849150d 0x1ffc594c7b91055 0x88c0c34b2b964e 0xf741ef82a2965b) (w 0x2cc61108186965f 0x2a4a599c6c90de9 0x2ab259ac5d70bbe 0x2cd659a8a9f0baa))) (q (q (w 0x28344ff85d31401 0x177454b4b37966a 0x176c54f4b398bbe 0x281259ccb391586) (w 0x2ce450689ff0bb2 0x27244e589a89673 0x2cf609585609677 0x24ca592cb2511f1)) (q (w 0x2d0649f8b3f9396 0x2d0e295856f0a9e 0x2d1643f89c91089 0x24725a3c9bf11f5) (w 0x88451c4b499372 0x2d360c38b4b8476 0x256a5a2cb4511b5 0x2d464e48b4f9396))))) (q (q (q (q (w 0x2d042a94b538d46 0x21fc4d187b696ab 0x2d5e2cd86a29347 0x28c25a6cb4d150d) (w 0x61c5a6823b0446 0x2d6622b8058969b 0x26045adc99f1289 0x2d165a2834496bb)) (q (w 0x29f45afc72714dd 0x2d8e3d886dc96c3 0x21125b2cb61148d 0x2d9e4bf8877139e) (w 0x25745b4c9bf1269 0x2d3e5a7893e96d7 0x25944b14b6d8ade 0xfc435188ff12c7))) (q (q (w 0x2dc64b186a096df 0x200c41d4b7393a6 0x2dde4d7893696eb 0x15bc5bcc7ad1075) (w 0x2df643d89d296f7 0x24d443a895d0d49 0x2e06212855e96ff 0xa8a5c1c8031079)) (q (w 0x115c2c24b8584a2 0x29bc2ea8a70970f 0x2e2e1168a109713 0x51a5c6c9cb1375) (w 0x4ac50e4b8f911a 0xc4c1514b91942a 0x2e56190840c9727 0x20c25cbc21703d9)))) (q (q (q (w 0x14643634b99897a 0x286c2ed8a209737 0x2a4c0958a5c973b 0x2e864e58996973f) (w 0x4ac5384ba392f6 0x2ab25d3ca59174b 0x1b725d4ca6b0256 0x1d2c4194bab8f56)) (q (w 0x21be4378892975b 0xa6a449c7c31059 0x248a1c7c3a1071e 0xa6c24788c912b2) (w 0x2ebe3f887fe8743 0xd325d8ca9f152a 0x2ed608f8bb38662 0x2dea5dbc11f001d))) (q (q (w 0x10125bdc4cd09a2 0x115c0074bb98642 0x2ef612883529777 0x155a5dfc3bb105d) (w 0x232a2a7c54f0f42 0x1582465c29b10e6 0xf1c4174bc18a6a 0x2f1640782a29787)) (q (w 0x297a447c9a7111d 0x2e465c88123024a 0x22525e3c6490ac1 0xad4151489590e6) (w 0x23764df88dc9793 0x192c5e5c74f1065 0x17242ef8ab8979b 0x2a7c2e58a94979f)))))) (q (q (q (q (q (w 0x267c49c4bcf979e 0x154c5e9c97517a3 0x17fc3454bd58dba 0x2f661e3834c97af) (w 0x24ea2abcb7f0aad 0x1d541514bdb92ca 0x2f7e30a8a0e97bb 0x2f86531823b14b5)) (q (w 0x2f8e552823b1505 0x2f96117822d150d 0x28e25f3c6b1105d 0x26b25f4c22f042e) (w 0x2da44d54beb935e 0x2fbe316849697db 0x272c4bd4bf18c72 0x2fd6404883e97e7))) (q (q (w 0x180a5fbc7af107d 0x99402c4bf9901a 0x18fc35e4bfb88ae 0x2ffe31b849697fb) (w 0x2722600c8c90535 0x300e41e8ba19742 0x125a602c6431785 0x30262fa8c078966)) (q (w 0x15ca605cbed0ff1 0x21fc49f89c915da 0x30362cd86a312b6 0x54c607c14d001d) (w 0x8b409181889823 0x30363308c0c9827 0x305611683c10819 0x2eda60bc9af1381)))) (q (q (q (w 0x187440e4bb78266 0x306e401881c9833 0x206a60ec20b0d41 0x16945574c1f9006) (w 0x30242b04c219542 0x1e8c40e4c098ac6 0x29bc2d28a709847 0x27fc2d28a00984b)) (q (w 0xb8c16d8402984f 0x30ae08a800e9853 0x16945264c2d8242 0x2d1c4de4a4d9496) (w 0x30be0908188968f 0x1a1a0dec1bd0195 0x21f44e346878bfe 0x19842b74c31903a))) (q (q (w 0x30d64d789429867 0x245261bc56f139e 0x30ee4af8c39935e 0x30fe3518c3d88f6) (w 0x19c43b891508f5 0xf6414d4c4192be 0x269c4334c4387ae 0x311e00388c7188b)) (q (w 0x31261d983c50545 0x123c0038c45123d 0x312e4b186a2988b 0x207257fcaff0d35) (w 0x2072626c875137a 0x31463528c4f95fa 0x247a629cb85069d 0x1fac6194c55934e))))) (q (q (q (q (w 0x24d44df891298af 0x65c31b860298b3 0xed41e482a298b7 0xf263258bfe876b) (w 0x1a8c5ffcb51107d 0x21c262ec3d50cd2 0x1ec436c487190e6 0x24d44b8854d10e7)) (q (w 0xe7c1f84c5f90ea 0x274c4b1869a98c3 0x319657a89ba98c7 0x2eca633c965128d) (w 0x200441f4bb38236 0xfa45734c69879e 0x26ec4e7869f103a 0x250c43f887712b6))) (q (q (w 0x14ac3f5856f127e 0xfa630a87d71006 0x1f2a43fc8031031 0x4342a84c6b901a) (w 0x1a92636c7df0c2e 0x92436e4c6f95fa 0x2db65b6869e98e3 0x31ce54484151501)) (q (w 0x31d653b873514f5 0x1a7a63bc4f90d49 0x2d3c34f4c79989e 0x31f64b2891898f7) (w 0x2cba63fc87d1139 0x86c206840b077a 0x320e27f86a29903 0x2852642c4150a99)))) (q (q (q (w 0x2ddc4e04c878206 0x20743d685509913 0x21ec4e0893b1917 0x21ee46f88e310ee) (w 0x21a64348867000d 0x154243dc7d710f5 0x11d243bc877126e 0x30ca23ac54f18b2)) (q (w 0x14ac3f585511682 0xb8c16d840491bf 0x30ce1ad89fa926f 0x32363308669146d) (w 0x323e52e841514c9 0x29ba4cac8cb1329 0x2062648ca77082a 0x95c5234c938946))) (q (q (w 0x21f44604c9594b2 0x325e1ab8a589183 0xa8a64cc331001d 0xf3c41e4c9b84e2) (w 0x327617787810806 0x327e03484f908f5 0x2a62472c87d11c9 0xa6a650c41d082e)) (q (w 0x30ec3524c47988e 0x329627c84729947 0x1542463c8c70535 0x1b62653c8191912) (w 0x247c2474ca98f56 0x32b61d582a29957 0x1b74657c24506a5 0xf0c1d882a29963))))))) (q (q (q (q (q (q (w 0x1f0c1bc8c528763 0x15343d6881c86f3 0xf0e43a8935137a 0x2584629c99f1339) (w 0x32d6352878d1967 0x1a9465bcc3b08e5 0x32ee27c84151973 0x244a65ec41508e5)) (q (w 0xaf41a64cbf95e2 0x330e1b08a6c9983 0x325c5364cc5948e 0x331e4238a7a992f) (w 0x226c664c99f122d 0x321e0838c869137 0x278a665cc590aa5 0x2262666c4f909fe))) (q (q (w 0x184c2a64ccf96d2 0x218c430800699a3 0x21d449a855090c3 0x21d630b855090c7) (w 0x1a7a669c6170d3d 0x19841f44cd5840e 0x198463d8c5687d3 0x21f643e893c99af)) (q (w 0x28ba66cc617142d 0xf444ca4cdb827e 0x20ec41f82d70ee2 0x337e3348a3499bb) (w 0x3a670c84b1989 0x14e40074ce3804e 0x339e019800e99cb 0x161a618cc311201)))) (q (q (q (w 0x64c0e54ce98cb2 0x33b604b80d099d7 0x1a8a44fc9b7113d 0x207a677c571169e) (w 0x26428f481f9006 0x33c611580cb01a6 0x4343ef861711bd 0x32c258851e99e7)) (q (w 0x2140694cf581a6 0x33e61aa8a4699ef 0x61a67dc84b14d9 0x7f463c4cfd843e) (w 0x206267fc7d9074a 0x26543b84d018e6a 0x340e29a8586932b 0xe061c183810f95))) (q (q (w 0x341639e83a31035 0x255e2478b4912ad 0x177c5a4c0890311 0x342609d85749a0f) (w 0x270a685c30107e1 0x52c0d24d0d933e 0x3402687c1f303e2 0xedc6564d11938a)) (q (w 0x33de1918cf6995b 0x344e41d8ba10f0d 0x10544118c890a99 0x345e29a85629a2b) (w 0x341a68cc9cb12dd 0xf5441f4d1b842e 0x322440e4d1d8ce6 0x4343118b111a3f))))) (q (q (q (q (w 0x982690c7d9074a 0x10340968d23856a 0x8d41dc834d0696 0x29fc63a87889a4b) (w 0xd3424583bb09ca 0x9840178033004a 0x1f5440d4d2794f6 0xeec53f880318ea)) (q (w 0xf82694ca77070e 0xa7c20684050452 0x349c695c2b5053a 0x27044cd8d290696) (w 0xbc69582609a5b 0x2c846934d2b869a 0xaf669582bd1a52 0x29fc63a87d50db5))) (q (q (w 0xa0415e834b0776 0x26bc4b9897f0dee 0x29ec36487631a5a 0x1c843de87e114ee) (w 0x29e442b87ff0e36 0xd6c13e8a59198a 0x300c3c342bd8bb2 0x110433985709807)) (q (w 0x1ec437a4d278b42 0x1e2a698c5751a5f 0x26bc53d899b0ec6 0x11ec24b89150a16) (w 0x1b0427286390c5a 0x29c411485cf0d8a 0x15c42958a2f0cb2 0x1fb442b85751a4e)))) (q (q (q (w 0x32b2699c4410b42 0x34d62058407061a 0x20f44ef83cf047a 0x34de401876309fa) (w 0x5a469cc103142d 0x2c4269dc1f5046a 0x34fe0818d3d8c46 0x3506364871514ed)) (q (w 0x138a6a1c7151921 0x56c0278497161a 0x38c5db86390c5a 0x1ffc3dd85630abe) (w 0x1d846a18a710b9e 0x34dc53d8d410dea 0x1fb42b4885702be 0x13942078a6f0882))) (q (q (w 0x1ffc3dd855e82b7 0xd2a6a0c5cf0c76 0x1ef46a1c82d0dce 0x28ba6a2c7ff0f72) (w 0x21146a3cb2f0ce6 0x1bd44ef87ab0632 0x1c5453d876309fa 0x101c2068d49879e)) (q (w 0x35045388c911a76 0x103c0ad8a7f0776 0x273c4c1847908f6 0x26bc4b288971222) (w 0x24fc4a189471396 0x1fb409d88571a66 0x56e53784410b42 0x34ea5d7c5c3175d)))))) (q (q (q (q (q (w 0x1b0a699c22919b6 0x58c32c8b110c0a 0x11ec2ba856f09ca 0x26bc48889331286) (w 0x20f44e489cf1396 0x101c1e788030ec6 0x14ac22085a10fda 0x21f469f46c38fae)) (q (w 0x8d46998a17113a 0x11ea43ec7d70b42 0x26fc48989cd1a6e 0xee450b8d3f126a) (w 0x324438a8a7b0d86 0x1f5c22085a10fda 0x1ffc2e78a7110fa 0x29bc42b8baf14e6))) (q (q (w 0x154c0b185748d87 0x245c4cf8939128a 0x1fb43eb86c308f2 0x14ac53784410b42) (w 0x29cc3ff85cf14e2 0x3242361c857175e 0x11ec203840d1a92 0x273c4c18d3308f2)) (q (w 0x26bc4b288971222 0x24fc4a189471396 0x29cc22085a10fda 0xeec5378857175e) (w 0x1f0c15a834a913b 0x2cbc4a3c2bb105a 0x28bc1148407081a 0xeec44e8575027e)))) (q (q (q (w 0x29c429586c314fe 0x16843f687ff0b9e 0x215c5d78a730882 0x2c2c0b446c394de) (w 0x28bc09f81f71a4e 0x351435b8407165e 0x3d469582c1142e 0x20bc1a6834b0c86)) (q (w 0x29cc2d083bb105a 0x29ea44ec857175e 0x324469b8b0b8e2a 0x24444e7847908f6) (w 0x24fc4a189cb135e 0x11042d087ed0aea 0x215c5d78a730a56 0x96c5974d3394de))) (q (q (w 0x34de1a584071a56 0x244c69dc4fd08f5 0xc3c4df89df14f6 0x34fc2058935061a) (w 0xee46568a1707be 0x34cc09f8a2f1a6e 0x11042d087d710fa 0x29bc42b8baf14e6)) (q (w 0x69408f8c089a67 0x7cc0f586810cf6 0x19ee1ef840b05be 0x158c44b80f502d1) (w 0x2be449f840f1396 0x4fc0fb86731a4e 0x19ea604c5a100d2 0x285c6048a2f0452))))) (q (q (q (q (w 0x19ee1dc8cad0756 0x302451782291a6d 0x19ec1a68131142e 0x29fc6998a710b9e) (w 0x1ee43dd87bd113a 0x2ebc539815b0d86 0x29e4537885700d2 0x9f415e8a59198a)) (q (w 0x347c2a8415b86b6 0x347e40186230cf7 0x2c40694d498fae 0x35363b1883a9a97) (w 0xe826a7c6230aa1 0x27220c5c18b031a 0x2e843c54d519a32 0xb7c17084e29aa7))) (q (q (w 0x1a9c35b84970816 0x159431c862d0d6a 0x5a423d80f509ca 0x103c4e588971222) (w 0x349c6048af9127e 0x4fc03485a10882 0x20ea353c67303ee 0x333c0b44af99aa6)) (q (w 0xd9c0ad8a7c999f 0x349e4d789ce82b7 0x2b9a6aac5cf0ffd 0x22640b44b7d96fa) (w 0x244c23e4899937e 0x277c49a84fd137e 0xc343ed80691a7e 0x29bc6488a7f142e)))) (q (q (q (w 0xeec1dc8cad14e2 0x101c2c785cf0bb2 0x215c11487ff0816 0x29646628a7714f6) (w 0x1c0c3f7835b04fa 0x316423e4d578e12 0x3d427e85531ab3 0x1f6c034835313be)) (q (w 0x324415a83190a56 0x17642068a7114de 0x1ffc1db858f0b9e 0x29dc53d8857165e) (w 0xd6c13e8a59198a 0x356e13e8cc50452 0x1fbc38487031aae 0x333e66785529aaf))) (q (q (w 0x1bfc6aec2eb07c1 0x333a1bdc7c706f6 0x101a667c1f70206 0x8d41dc8d2506f6) (w 0x1f6c0348ccf142e 0x29c45378c910a56 0x1ffc2c785cf0bb2 0x29dc5178857027e)) (q (w 0x9f46ab8a59198a 0xdee38187ef06b6 0x29cc667c857175d 0x305c4b94d57998a) (w 0x3586370881b1abf 0x355a6b1c67d0b05 0x9f40ad8a7d06f6 0x19e42c1415b86ce)))))))) (q (q (q (q (q (q (q (w 0x2d8c2a9437b8a76 0x16226b2c7db082a 0x2062356c58d0d5a 0x40c68f4d678f56) (w 0x2d042a84d1f8fae 0x19cc5744d6995d2 0x34fe3eb8d3e9ad7 0xef61d683bd0545)) (q (w 0x154a6b6c40f0dd9 0x1d8c37d4d6f8fb6 0x2e344bd4d718882 0x1cd437b881b171b) (w 0x2d742ba4d738d92 0x1f546b94d758df6 0x1eec3538a709ae7 0x285c361887d145e))) (q (q (w 0xee4034822914fe 0x24dc537840b0776 0x29e415e82db05c6 0xd6c52c8d5704f2) (w 0x29f413e8cc510ae 0x347c50b42bd86ce 0xe1c1dd83b914fe 0xcbc130834a8d4f)) (q (w 0x356c1f04d1f853e 0xd9c53e827d1aae 0x8d409b83529aef 0x35dc2028407056a) (w 0x340048d1f0546 0x14ac353893704ee 0x1c0c2c785cf14e2 0xaf43f787090ffe)))) (q (q (q (w 0xd6c52c8d5702be 0x29f413e8cc510ae 0x8d420642bd86ce 0x56e15e815a9aef) (w 0xaf623d889b02d1 0x1ffc24086c314f1 0x34ac1a546c390ae 0x245c5ad85749137)) (q (w 0x32445178479027e 0x1b0c38487031ab6 0x29bc53880690a56 0x1ffc2c784810b9e) (w 0x355c52c88570876 0x9f41ad836714fa 0x30246998a7096b7 0x1eec13e846b00d2))) (q (q (w 0x1fec3f78a790f7a 0x17d426c868e9a57 0x29bc23f86c70d8a 0x29fc5978a2f1a56) (w 0x285c1dd83b707ea 0x215c13e8d251136 0x356e3fd87bd0ad2 0x8a450b8d2b145d)) (q (w 0x22743628a7f046a 0x118403484d909aa 0x1fec6ad871b14de 0x1ee42b4885704fa) (w 0x2d6c3f78a790f7a 0x29f46ab87eb14b2 0x2d6e13e835b06ce 0x29c450b8c09145d))))) (q (q (q (q (w 0x1b1469982350452 0x227426c84d514fe 0x9f4235806908c2 0x1eec3dc856910ae) (w 0x1fbc53c87fb0f7a 0x30264df897c913b 0x1b246948b8d0de9 0x29ec53b889b0ec6)) (q (w 0x227453787210e36 0x9f43de87ef14f2 0x22763f588570876 0x1adc43e882f14fd) (w 0x1a9c44d84070f86 0x1a429586c30e06 0x12042e78a6f14e2 0x2d6c44e87ff0b1e))) (q (q (w 0x29f452c8d5710ae 0x12061b3835b04fa 0x1a9e3b6876f0741 0x11e20adc48102b5) (w 0x26bc4cd448195ee 0x21f64bf87870d87 0x56e13e815b1989 0x110437a87b10af1)) (q (w 0x1cd443e86f6913b 0x200c3b18d7290fb 0x2c445a0857496b7 0x14ac3f684410b26) (w 0x1b243b1887c971b 0x624012834e90fb 0x88c58e8d29824e 0x356e57987869a67)))) (q (q (q (w 0xc3c2054d738db6 0x34dc1db8cad165e 0xa1c37c4d798452 0x26fc489897d08f2) (w 0x10542c98c7112e2 0x1bd2143c7ed0d92 0x1d8c3c34d7b8ec6 0x35fe3d586f49afb)) (q (w 0x8a459783b71a6d 0x18fc28886c69a6f 0xb7c5868d0e9b03 0xa8c11d8b2f0816) (w 0x360e0c685f29a1f 0x36162aa8c891041 0x361e3ea841b0e82 0x1b6a6c4c9af12e5))) (q (q (w 0x1d0c12388211abe 0x7e404842478faa 0x6d40d985550036 0x226a00dc8a51266) (w 0xd3a048c3bb1a8a 0x1b620dac5630dd2 0xa046b94d8b97a6 0x1b2443e87d50e6a)) (q (w 0x6340d942818ec6 0x232448f838f091e 0x21b44338959134e 0x35c4ef800703f2) (w 0x10742458aef010e 0x4342aa840f0836 0x28bc5388a170a56 0x2c34302863b0c86)))))) (q (q (q (q (q (w 0x99c27286c50d8e 0x24e437b878914b2 0x25f44cc88a71a5a 0x25d44df89af133e) (w 0x1b2413e897112e6 0x360453d876314ee 0xeec44d438f8476 0x1b241c786da8aab)) (q (w 0x9f42aa8a590492 0xca45a2438f94ee 0x219e14d8c431016 0x360c4a589cb0035) (w 0x248c2478809031a 0x23244db89591106 0x28bc33988671186 0x29c4687852b021a))) (q (q (w 0xb2c302863b0c5e 0x1d6c50b82a31656 0xe1c1df83c1075e 0x1f842ee88570d22) (w 0x20b200dc7f114e6 0x1ce400d88678e66 0x1f843dc838f0e6e 0x29ec3b187f114e6)) (q (w 0x9242ee823b1b02 0x215c3de855514b2 0x29643ee8a7704fa 0x29ec1408a7f0aaa) (w 0x29bc38d872114ee 0x29cc22384410892 0x27ec42b827d0876 0x1fc43f087bd02b6)))) (q (q (q (w 0x29fc2aa8a58871f 0x21f636887d50fba 0x28bc2c986731685 0x35e43118c9114de) (w 0x29ec07a8ba70e42 0x29fc1308281069e 0x34942aa83b7142e 0x9f452c8d291136)) (q (w 0x1b4411d85dd10ae 0xca46c186a68aab 0x20841a287410f6a 0x27044a788e10dea) (w 0x26fc4d7899f12fa 0x1b244b8897312ea 0x272c45248219006 0x6346c181b31296))) (q (q (w 0x310c42248838a62 0x25644d788c9139e 0x123c37a892312fe 0xdb40fc88830d4e) (w 0xc6c19283cd13be 0x142c36284df0f36 0x18e431684970982 0x1ccc3a0840f0abe)) (q (w 0x91c41086db0dba 0x204c12483350d92 0x19cc0d483871006 0x158428a8b06908b) (w 0x22963dd86c70abe 0x6242b18027086d 0x211450b48a78f76 0x2c345178605038a))))) (q (q (q (q (w 0x18b424b850b0d8a 0x25fa422c0f50c72 0x2d9c37a48c99a4e 0x220c36d87410d4e) (w 0x91c1b681f91042 0xc941d283e113be 0x103450b83cf05ba 0x3d4422863d080e)) (q (w 0x19645868a2f114e 0x18b424b850b0d8a 0x29c445286050c72 0x29ec3908a6f050e) (w 0x8ec2ee88030502 0x21f436486d10f76 0x1554124827d10ae 0x1ef43f087f114e6))) (q (q (w 0x29c431d88a4848f 0x29cc3908a6f050e 0x125a140c6d10fe2 0x6c317836d8982) (w 0x1cdc39c882d1656 0x272c4b786db0e66 0x1d8c6c086f512f6 0x29fc1408a7b0e56)) (q (w 0x21f42aa8249048e 0x9f434886d10d92 0x27ec11d85dd10ae 0x1f843de87b902b6) (w 0x1fc45398a6d071e 0x139432c86c48037 0x250423d856f048f 0x61c4df805b1226)))) (q (q (q (w 0x2e34588813b126a 0x164c29587df021a 0x29641dd8d448aab 0x190c5388a170aaa) (w 0x8ec2ee88570c76 0x250468445558c0a 0x26f407a89bf0306 0x14ac401881d1a92)) (q (w 0x2cfc4e448218fae 0xf3c07a883d1622 0x1f843de8407069a 0xee44108a1690fb) (w 0x1f5c2c9887d070e 0x6d2410c8030fc2 0x29644108a71174e 0x20ea0dac7bd0f76))) (q (q (w 0x26644e6878b048e 0x18f453842479006 0xe9419f8a171622 0x26fc49a89bd103a) (w 0x200c0da87d9048e 0x215c302855514fe 0x29cc3f0823b0bba 0x1d8c38d8a6f0fe2)) (q (w 0x2be20dac71514f6 0x25142b742479006 0x29c44cf852b0b26 0x1b943c48d41133a) (w 0x91c53f8b2b0e66 0x1b04363865909ca 0x29bc53d8763036a 0x6c53b871b0e2a))))))) (q (q (q (q (q (q (w 0x177442b869114e6 0x1f840ad89fb0476 0x6e536838f0fe2 0x2463de88570121) (w 0x101c206831b165d 0xe3e4cf8980836b 0x24d22aac6231719 0x110414347899812)) (q (w 0x142c33e86c4850f 0x19e431886c09043 0x215c00d87fe8c63 0x56c53689fb0bba) (w 0x122c2bf84688037 0x4e424884290012 0x17d407181c50caa 0x1b1436381870312))) (q (q (w 0x30ba0e2c51b010e 0x215c3ff44298102 0x188c58c46558bba 0x220e39a881a90fb) (w 0x1bfa00dc01b14f1 0x1952453c7610876 0x1cd46b046558fde 0x1eac41f491f882a)) (q (w 0x25ce4cf897492e3 0x25d60c380230305 0x1bfa4cec12306a5 0x45c5714af980aa) (w 0x2c1e11c81870306 0x6e00d865514d9 0x1e3432ac6c31229 0x245603384fd08fa)))) (q (q (q (w 0x2cbc595c2db0815 0x2cba59fc3b7195a 0x2d0e203840d0632 0x2cbc18680b105d9) (w 0x2d0c1db8cad167e 0x2d163e1834c967f 0x154c30280f5105e 0x219c3704b678a9a)) (q (w 0xd4c1a682450f86 0x56c00d89fa971b 0x207460b89ac9813 0x1f344018c178ff2) (w 0x342657a89a89887 0x167c22087f90ae2 0x16543118c429a1f 0x3b46734d258fc6))) (q (q (w 0x1fe2693c5610ace 0x34242b94b3b9676 0x16542958d098ff2 0x18ec32181369a5b) (w 0x240068851105e 0x35860ca8384826f 0x35ce3f18b3b15cd 0xd4a681c5b91a05)) (q (w 0x32ba6bcc023004a 0x56c4fd4d8381ea 0x2fb65f6855082b7 0x1f342ca8d8d8ff2) (w 0x363e311852b0fc6 0x29c453f8a73142e 0x171407a812314fa 0x12c0c3817f0ba2))))) (q (q (q (q (w 0x101c428827700a6 0x30a611d827d1852 0x61a6c8c3b9142d 0x1f8c621804b0b1e) (w 0x36441c386231626 0x29f41dd8ba514fe 0x14c5894ba58476 0x29c25d2cc29174a)) (q (w 0x163c2e88c430c46 0x2045374d918fc6 0x29cc6218c110b56 0x364e3f18d250c46) (w 0x1f241988ce30ac5 0x22fc686881c99c7 0x914693828d0c0a 0x364c5388ce3069e))) (q (q (w 0x60c0c4805300b6 0x285c3e688031b22 0xe1c132823b14fe 0x2e9453e83b90776) (w 0x12c13b48bf9852 0x14c13b4ba582fe 0x363c53f4c2985c6 0x302c5884d0d90a2)) (q (w 0x1f9c3e886231b2b 0x20cc4078bdc9b2f 0x154c3028c91105e 0x2f762958a6f1622) (w 0x2f726ccc74b1059 0x34346cb8a7f1816 0x1f445398a6f0fce 0x163c2e285db142e)))) (q (q (q (w 0x61c07a8123174e 0x9dc656804b174a 0x30a4171823b066a 0x1d8c554427784fa) (w 0x19cc6b94ba59556 0x2adc2208a9c97bb 0x22fc13b8a7c9853 0x22fe2e28a7284ef)) (q (w 0x174445f852b14e1 0x1b7468c893e917f 0x1b2422084150aea 0x366e12d83529a33) (w 0x353c2a680f51922 0x28bc4df8b2f126a 0xe1c3fc86731356 0x163c3118d911ae6))) (q (q (w 0x1f442ed87e7079e 0x3326cec5d114e2 0x2941938497015e 0x1d4c3a5862f0d66) (w 0x20bc093817b1626 0xdfc1a6889b105a 0xb744a382a3065e 0x29fc42883bb081a)) (q (w 0x1ace11d8a171b3a 0x2f22602c8511809 0xafc6a34d9d85ba 0x103435a81cf1ae6) (w 0xcbc6028a7f1b3a 0x48c1a683530f86 0x29c43e886b30772 0x17442c7823b04fa)))))) (q (q (q (q (q (w 0xcbc6ce46b3879e 0x1ad6206834d06a6 0x285a6a3c6b314f9 0x343607a81231a1a) (w 0xd341a9832f1791 0x8ec65684071a1a 0x259448c847a9793 0x1fe437f89b30876)) (q (w 0x367e1a687bd0f8e 0x29fc6d0cd25142d 0x367c1c383bb0772 0x176c53787e70b1e) (w 0x367e2e88a710fa2 0x29fc48b8bd11a9d 0x101c21d83bb08f6 0x2c4c6868a1700b2))) (q (q (w 0x3d4091816f02f6 0x29ec03384fd1b3e 0xb8416f830f13be 0x163c11d8bc9061a) (w 0x29bc2e88a710fa2 0x364450b416f8bb6 0xe1c1dd83b914fe 0x29f40b7817b8806)) (q (w 0x9dc45f823b1a8e 0x5ee11d817a82df 0x1fe213bc3bb14fd 0xb7e48c89651366) (w 0x29ec03384fd08f6 0x2f24186830f13be 0x29e43e8844102f6 0x1f9c3598a7114de)))) (q (q (q (w 0x29f42ed85d10b1e 0x171453988bf02de 0x22fe3f38d2c82df 0x22fa48bc12b0ac5) (w 0x143406648bf8fa2 0x294027874b064e 0x5b45898261092e 0x18fc31782dd0576)) (q (w 0x103420386b50696 0xeec602882f105a 0x2df248cc23b10a2 0x285c6a7893b0ce6) (w 0x1f4435a80f50246 0xf3c2ca852b0fc2 0xee443e8a169277 0x21f61e787d1070e))) (q (q (w 0x21f41a68d0d1275 0x285a43ec7bd0476 0x15dc0c483871b26 0x30445398d0d069a) (w 0x368249dc23b1a52 0x24ec20383870772 0x29cc48c8a7f10fa 0x9f458e8c11145e)) (q (w 0x8ec3de8d290f72 0x1f841c38c4290fb 0x19646b9493b8b56 0xf3c6cb8a730b0a) (w 0x16ac3e8893b080e 0x1d8c123493b8c46 0x1fcc2c28a790cb2 0x343453d8a7309fa))))) (q (q (q (q (w 0x3d43f0893b10b2 0x48c50b8b0713be 0x2bbc5378b13009a 0x21f40c18117030e) (w 0x1d2c193493b8476 0x103415a826105ba 0xeec41684070696 0x2c1c49d8a7f10a2)) (q (w 0x1ee43de8d2910fa 0xc9a15ac23b04fa 0x2464416874b160e 0xa8c197837f1a3e) (w 0x103409382dd128e 0x29fc1dd84070d6a 0x30240b7827d0476 0x214453f487d87c6))) (q (q (w 0x2c843c6487d90fa 0x1b3437f49199032 0xd346bc8c989277 0xf8c6048a7c96fb) (w 0x34346088a729793 0x61c0c48127174e 0x5ba5e8c23b066a 0x982602c3e31812)) (q (w 0x29c4671834f1a52 0xee41db8a171b26 0x34b6024816d070e 0x351e024816d16f9) (w 0x10ac6c8c59f14dd 0x3b430285631886 0x30440078d2714e6 0x29c46718d29069e)))) (q (q (q (w 0xee46968a171b26 0x5b40248d47070e 0xad449d40ed8fc6 0x31d43b0876314f2) (w 0x13f432c8919048e 0x1345398a6f0b0a 0x285c57786230096 0x2e9c5898d0d13be)) (q (w 0x60c5838123022e 0x200c6028bd101da 0x2f243e68a7b0fc6 0x8ec19a827d10b2) (w 0xad63e3834a848f 0x24d44df89411ad5 0x301627e847c9277 0x245a686c7c7069d))) (q (q (w 0x12e43af4d2d8a6a 0x35ae3cd86c71a8f 0x35ac28e85190115 0x364e187840b05d6) (w 0x2926cbc4af0d8d 0x1474068879b097a 0xba417587170116 0x1a6cfc30f0816)) (q (w 0x2340c5487190e2 0x2360fc81b3036e 0x1e6a0d9c6790b09 0x3686187840b05d6) (w 0x11f26d1c8031231 0x24ec6a74da580ce 0x28bc3f385950a56 0x2e9c6088b1d14e6))))))))) (q (q (q (q (q (q (q (q (w 0x4ec50b80f5024e 0xcd40c38c130312 0x60a49dc7cd0476 0x24ec11d827d01da) (w 0xe1c1e784069b4f 0x1f8c6218d731b53 0x36ae3e685850cb2 0x36ac53987e71b29)) (q (w 0x188c0268a6f0b56 0x2c4c0b68a1715de 0x3d40918117174e 0x8ec19a893b1b4e) (w 0x2f74517493b8f9a 0x2f761e787cd165e 0x91c5e4816f1275 0x5be43e83e31812))) (q (q (w 0x91e5898ae30311 0x29f243ec9990f09 0x367c6c94bc9975e 0x32b4597815d0016) (w 0x1241db83b90776 0x624206840b1792 0xbfc4f84bc98476 0x3c56980791813)) (q (w 0x364e024814d175e 0x1f5c3118b191481 0x28a455c8aad165e 0x188c50b4d95879e) (w 0x272c4dd881d1b3f 0x29ec3b1883d1392 0x369e53888030fae 0x1ffc3f087ef14f2)))) (q (q (q (w 0xedc6c983cf1b2a 0x102c20683870772 0x62413e82ef1792 0x3426c9c16f0476) (w 0x18b405284970a1a 0xd3c4f88d270c72 0x338c17f82e91a52 0xee42058ad3195a)) (q (w 0x124177840d076e 0x982286c23b0312 0x34a41a78d278dd2 0x1ffc3dd87bd0ac6) (w 0x10341db827d0a1a 0x2f246c982ef0476 0x14360b782ef04fa 0x1f5c5208b191571))) (q (q (w 0x2ab45978c110c46 0x29ba5e4c3cf1452 0x29cc3eb8a170aaa 0x8ec20683b90e42) (w 0x1556538813b05de 0x364e53d8b5b14ed 0x15546cac7e11b4d 0x2ebc3ff87ef14f2)) (q (w 0x3d4093812b1792 0xedc1dc83870a1a 0x8ec20583cf081a 0x11d2286c16f05de) (w 0x29bc31185930882 0x1c845398a171922 0x35ac2728a710e2a 0xeec2058cad05d6))))) (q (q (q (q (w 0x4ac07a83b70772 0x8ec2068715175e 0x29f43848a7905de 0x8ec28681830516) (w 0x2c1c604447582de 0x4ac6ca455595a6 0x15543ff87ef14f2 0xe1c286818308ea)) (q (w 0x102c1e7840d0772 0x29fc0b782ef0476 0xbbc11d840d0776 0x534123447582de) (w 0x215c53e424782a6 0x29f223ac4750a1b 0x9da23ac4750bba 0x9de11d840d1276))) (q (q (w 0x3b417f8b0713bd 0x21645e88a7f14f6 0x8ec13e827710a2 0x14ac35940ed85de) (w 0x17140bd8a7114e6 0xbbc23a80ed0ba2 0x1fac68e40ed82de 0x5ee1ea8b1882df)) (q (w 0xd3a13bc6231039 0x6bc0ed447584be 0x24cc45685530a9a 0x24fc4a189cb135e) (w 0x14ac2c984150ae6 0x2c941f845558fb6 0x195423d46b38ec6 0x13f43b186558f16)))) (q (q (q (w 0x24ee36486f6915b 0x26b249fccc1069d 0xd8c53646c38d86 0x2c6607689ad94fa) (w 0x2c96005800902b9 0x14ac4e98c670af1 0x1d8c2208a711086 0x1ba453d8a6f122e)) (q (w 0x24fc13087150e36 0xbf43594579869e 0x29dc2aa8a6e9793 0x1d6a2aac7150e42) (w 0x20bc6a282c10c7e 0x1ef41a587b9105a 0xe7c53f4bd18ffe 0x2f245e8c38717a2))) (q (q (w 0x285c0fd855514f6 0x2c942bc8123174e 0x34cc517867307aa 0x4ec5368a7314f2) (w 0x2ebc076833504fa 0x1fbc3f087bd0f76 0x29b22bccb190ffe 0x1acc53d4bc981da)) (q (w 0x28bc38a867307aa 0x88c012838704c2 0xd3c1a6893f03ea 0x11e2604c183030a) (w 0x164c0338cc19996 0x29bc64887db0882 0x14ac38a872114ee 0x19cc1ea86b29997)))))) (q (q (q (q (q (w 0x164c27e86549ad7 0x16c5778a6f0882 0x2f446b58a2f165a 0x8246658a7b0ec6) (w 0x48c08b8ba7142e 0x277c17d8c0901ea 0x2f245398a79160e 0x1ef43f087ef0af2)) (q (w 0x9f458c8baf0ffe 0xe1c65742fb866a 0x188c3eb817a8af3 0xd8c53e4655873e) (w 0x21c44e8a6e9633 0x29e40c489df0ec6 0xfc438181f50402 0xd3449f838704c2))) (q (q (w 0x1fac17e827d069e 0x285a44ec3d50ce6 0x22740918ba70caa 0x26bc47c894312fe) (w 0x5bc4e489cf1396 0xcd46998a2f164a 0x29fc401885314f6 0x3b44d68bc91092)) (q (w 0x19562b4813b05f6 0x29ec63a8c911229 0x1104456489d94de 0x22743818a791287) (w 0x277c5378a710b26 0x16c5718aef19c6 0x2459282230312 0x2276198856914f6)))) (q (q (q (w 0x272c50b88f918c1 0x6244e481f5045e 0x28bc02483d502de 0x200c44e8b1d001e) (w 0x29ec17e884914fe 0xbec07689ad10a6 0x195632a83311792 0x188c1cf817b145d)) (q (w 0x2e9c50b8b1d0fae 0xcd432a8123024e 0x26b44248bc914fe 0xfc20bdc2fb01da) (w 0xe1c3ea881b168e 0xd3453b8c7503ea 0xfc232ac4751a52 0x285c1cf86231862))) (q (q (w 0x22763eb81f5045e 0x206c39986ed18e9 0xfc447d89bf137a 0x9c4ef83870402) (w 0x6241238b7d004a 0x19543e387d7113a 0x91e60881531626 0x2cf44e4c6bb0311)) (q (w 0x1f241238a7119c6 0x2c4c51783d50caa 0x29cc0a981511822 0x212453f880302f6) (w 0x26b44298a7b05fa 0x5ee5e482fb01da 0xfc4123c9031201 0xf540b7839f13aa))))) (q (q (q (q (w 0x88c1178a2f142e 0x352232ac80303ea 0x14ac1cf8a6f0b26 0x45c5d38a1715de) (w 0x60c0c380f50246 0x29c232ac3350caa 0x161c1ea8535113a 0x200c11186b1145e)) (q (w 0x23ec1ea83f0913b 0x26f433f89bf145e 0xe7c104881d0b0a 0x285c3eb8623009a) (w 0x61c0918ba71626 0x29cc3f8889d0306 0x5ec58389df0caa 0x29fc53d880305fa))) (q (q (w 0x26b442488531792 0x5ee076833505f6 0x1be217dc4fd0f19 0x19563f684410d92) (w 0x3b40bd85dd1359 0xee469289f481db 0xd9c4fd417b870e 0x11046ba489d81da)) (q (w 0x982480c7eb0ec6 0x26f61a785630856 0x278a583c5a1153d 0x28fa596ca9d05fe) (w 0x33144fe4b478e6a 0x8a4597840a96fb 0x4fc0fb88989793 0x40c69f8a2f126a)))) (q (q (q (w 0xedc53f8a171792 0x29ea44cc3bb0772 0xbfc33987eb0aaa 0x285c51789df027e) (w 0x7d411a8229047a 0x2264202840d079e 0x173c2ec8a7114de 0x215c17787ff0b1e)) (q (w 0x1c6c3908d928aab 0x2f245178d2b14de 0xe1c1dc83b7142e 0x1fbc53c87e110ae) (w 0x9f43fd809114fe 0x285c6958b2c8bb3 0x8f438a871b145e 0x103444d8d37046a))) (q (q (w 0x24453f85d9080a 0x355c2aa87bd0ff6 0x2df453e885713f6 0xbbc1458285113a) (w 0x246076827d02b6 0x25fa0adc7d7123d 0xd844fd428b935e 0x24607680910aab)) (q (w 0x1f342ca852b1a9d 0x176631d856081db 0xa8a3fdc6590d81 0x35ca44cc3bf075e) (w 0x4346a7489b8f9a 0xa841e6489d8fbe 0x14ac6b443cd853a 0x24d60138562923f))))))) (q (q (q (q (q (q (w 0x2cb63dd81290312 0x34825e8c4410add 0x240c4574c099006 0x30c61ae8a7c915f) (w 0xba444c4c6194b2 0x146c0e280d3195f 0x1034205870f010e 0x2fc20e2c5dd10ae)) (q (w 0x1b1c36280d309c2 0x296228dc0870a36 0x21142b14bf18122 0xa04452840f14fe) (w 0x25bc3ff8c710f76 0xa1c4bd8a711396 0x29bc3f684410caa 0x1c2453c86c90e42))) (q (q (w 0x215c38a8a770fba 0x244630835514da 0xa1e5d78a728503 0xbbc20682850502) (w 0x29b442b823b0036 0x24463085dd06aa 0x15bc30287fa8503 0x3d449989451622)) (q (w 0x26040c189cb133e 0x240437d813b12f6 0x1fbc53c87630882 0x29bc2c987ff0fc2) (w 0x14fc29587df038a 0x215c17782850bba 0xbfc4ef8a6d0476 0xd5400d828114f6)))) (q (q (q (w 0x7165f8809118c2 0x18ec6a086e51055 0x1fec5c18a7e8ff7 0x1bec4bf89af139e) (w 0x29e439587630882 0x29bc3dc87e10fde 0x714538851b0ffe 0xf3c2ee828504fa)) (q (w 0x215c11d82ef0816 0x29ec17f89df14da 0x31841aa801b0502 0x215c1438bf10122) (w 0x31845f8835514da 0xd9c535401b8122 0xd6c506409193f2 0x2fc2048c09106ba))) (q (q (w 0x347200dc01b1866 0xe7c50b41c59006 0xe7c512428194fe 0x3154483428595a2) (w 0x1032143c421091e 0x1bb228dc3b70636 0x1ad420347fb8f7e 0x105456546b58776)) (q (w 0xcc40ae48459542 0x24063398ae6914b 0x241e01582bf04c1 0x34b22c5c5c10b15) (w 0x48c2bb497b8b7e 0x25fe3de834c8aef 0x2c0a4c0c7ed15b9 0x1f8c41f499f8fd2))))) (q (q (q (q (w 0x2b762d98c9e935f 0x251a0e2c7eb0389 0x1f8c6214947878a 0x24063f589009623) (w 0xfa246fc59111bd 0x8945a143e98b22 0x2e0e30f8d869687 0x2dea43cc7d510f1)) (q (w 0x1f9c6064b7b8cde 0x2fc62d28cba975f 0x329a606c61d19fd 0x1fb46874c438fae) (w 0x245617f891498ab 0x1aca638c7ed1ad5 0x89459f46b38fd2 0x327e3f68d18967f))) (q (q (w 0x1a436c86d000d 0x21ac003486590ca 0x21ae461829a800f 0xaca14dc8c50535) (w 0x235c19642b3919a 0xcb646c832c9187 0x123a1b9c8eb06e5 0x247424748c59236)) (q (w 0x235e490848e919b 0x123a46cc923091d 0x249c254448f924a 0x23ae49484d28953) (w 0x17ca269c92b09a5 0x25342f9491b9296 0x17ce4a785f2923b 0x1b2a490c9690d95)))) (q (q (q (w 0x25ac365492392da 0x1ede4d287b68d97 0x23aa455c9cb1155 0x272c48d48eb9396) (w 0xace4df82b29237 0x2472254c9bf0951 0x26fc3db491d937e 0x134e4b284d28f6f)) (q (w 0x221a454c9031151 0x240c1b948879206 0x21ae4db886a86e7 0x2192462c9b71189) (w 0x26e414d48659372 0x230e4dc88c28537 0x22e2466c9b91199 0x269c47348b9934e))) (q (q (w 0x240e4d3890c91cf 0x263a486c9a71241 0x264400349219322 0x235e4c888d6800f) (w 0x21b2492c9591261 0x256446c486d92b2 0x23d647b88f491b3 0x22d2442c8f71109)) (q (w 0x23dc45148b591ee 0x22f647b88bc9147 0x2352445c8f71115 0x23dc47448d591ee) (w 0x23de2c88cf291d3 0x2c22493c7e916b5 0x1fac5bd49298926 0x24c61028c5c9257)))))) (q (q (q (q (q (w 0x1bb24a5c0091609 0x1b824a6c8230e66 0xe64515494f8492 0x941304959872e) (w 0x220a4b2c34f127e 0xb1441748838faa 0x12d43e089698eb6 0x18ec58785610ace)) (q (w 0x95c198834e92d7 0x263e094800e92db 0x1cd417d49918232 0x1f3c55342fb8602) (w 0x128c1d049a58fa2 0x269e36d86dd0556 0x21a24dbc35914b1 0x15cc2b885330886))) (q (q (w 0x23c27984a88a67 0x12a63a086250826 0x13ce534876314cd 0x20aa4dcc255069d) (w 0x1f3c565496992d2 0x142c35e49bf8f9a 0x2c166728b3c9397 0x2c263e787d314c9)) (q (w 0x2c3e2af84b512d1 0x13f43fc86c30f19 0x2dee207856496b7 0x32a62ec5b318ed) (w 0xd2a63bc2dd05d2 0x347c1978ca7805e 0x251c16e82a31977 0x332e35a840d080e)))) (q (q (q (w 0x338e1a98907039d 0x2bc457d8d670db5 0x14b46224cf38faa 0x40c2a74cff8a5e) (w 0x346627c847c9a1f 0x347630b81030aad 0x1b72651cca308f9 0x1ec46584d1f848a)) (q (w 0x1f6c2a7854d01ea 0x3486160875a9963 0x32c65b48af11961 0xd2c695c4b91a41) (w 0x1ee43de882d105e 0x34ce32c858c9a5b 0x20cc41782bb1789 0x1fc42de87fe8577))) (q (q (w 0x332e1dd8cca978b 0xd3401782c104c1 0x20cc41787c30696 0xcbc65d834c9a6f) (w 0xc6418682a29977 0x35061e784029a7f 0x123a6a7c65d17e9 0x16226abc4eb09ea)) (q (w 0x14ec62d4d678f82 0x3ca62dc80d0d06 0xcc46b4c53d02aa 0x277a6b5c11b0326) (w 0x261c3a44d739a7e 0x2d4434f4d7591b2 0x181c32e8d4f1b0f 0x3656303854c9b27))))) (q (q (q (q (w 0x181c6d3c65d0d3d 0x2c5457685509b57 0x1a7c4ae895b16d2 0x36be36989a29b5b) (w 0x369a6d8c80f105d 0x12dc0524da78c16 0x36d601984369b67 0x15826dbc4530915)) (q (w 0x19145c04db98262 0x36f609985609b77 0x36fe3428683092d 0x3706034841508f9) (w 0x1f6049807d01a9 0xf6a6e1c7330f09 0x1b246bd4dc59016 0x2ac04b80ca9af7))) (q (q (w 0x372627a86a49b8f 0x2e1a6e5c3d7107d 0x1cd436c4b8782ae 0x373e40188829b9b) (w 0x10da1d4c8ed0751 0x1594476c4b7005a 0x15826e8c131039e 0x37560988dd38b76)) (q (w 0x20726ebc6850b09 0x376e1c98dd9900e 0x37763ea873510fd 0x377e16782d11079) (w 0x378616782d11085 0x1d1a6f1c7610f35 0xaac3a3c8c5130a 0x24b6462892c930b)))) (q (q (q (w 0xb9c6244de58a02 0xe361c68dd89bcf 0x24ea6f4c0430df1 0x1bd26f5c2d1059a) (w 0x28aa6f6c4c9099e 0x37a26f7c3bb0772 0x126c20f4de98082 0x37c636486d8883f)) (q (w 0x29fc536884f14f5 0x3e407b862a9be7 0x32ac46b886912a6 0x374e29a8dd281ef) (w 0x20ba6fac751165d 0xeec6fbc3510f86 0x261625289849bf3 0x37ee1e8880b135d))) (q (q (w 0x20aa6fec4a50db1 0x131c41d4dff8e66 0x3752700c6650d46 0x32a440d4dd58a6a) (w 0x38163a882609c07 0x24ea703c6690d3d 0x9143704e098fca 0x29ec19289de9c17)) (q (w 0x26364c687709c1b 0x194a707c80b1079 0x1d12708c5630966 0x311a709c8d9130e) (w 0x30ec23e4e15873a 0x26f270bc6a31877 0x2c7c198811f127e 0x30f661e86a4937b)))))))) (q (q (q (q (q (q (q (w 0x210270cc52d0a99 0x2c54420c8430f46 0x386e46488409087 0x1dc270ec41908f1) (w 0x1ccc6f149939326 0x38866af86d89c3f 0x1f543a0849b1032 0x389644280a89c47)) (q (w 0x389e1c383cf0809 0x15842b184b3086d 0x38ae005811f1c53 0x2b9a716c80f1059) (w 0x1d444164d879b0e 0x562717c2a31892 0x38c62c3858300aa 0x19a4719c80318f1))) (q (q (w 0x158460385629c6b 0x199432e88d8980f 0x199432e8caa9c6f 0x36562968d949c73) (w 0x1582421c84312b5 0x2f3271dc5350b7a 0x32b25e6c847078e 0x2d0c59f8d3505d6)) (q (w 0x185434f4b3f844a 0x184c27b86a49c7b 0xc6c18782a29c7f 0x390627d89e48637) (w 0x20b2721c61514fd 0x1a6a695c7c31a56 0xe1c1e14c3b9876 0x1cd462f4e459962)))) (q (q (q (w 0xd4a723c7db0c2a 0xc942064e498772 0x393622884969c97 0x1e34727ccb30d41) (w 0x394e29a8b1e9ca3 0x153a72ac8051031 0x47c2b14e5796d6 0x396e5b585509cb3)) (q (w 0x329c1a64e5d8d3e 0x24ec13f8786994f 0x3a72fcc530db6 0x2d4441d4e618a7a) (w 0x2c40684e638d3e 0x38141a54e658622 0x1ee43de882d194e 0x39a630a88789ccf))) (q (q (w 0x139c23984c90d45 0x39b625a84369cd7 0x112a6f6cded0d45 0x106c5754e6f808a) (w 0x2bec5b487d50e82 0x131c26186f49ce3 0x3a6f6cded1ce7 0x34c06a80ab0126)) (q (w 0x39de222826c9ceb 0x342722c7d51c89 0x1a8a73cc0d30042 0xabc12646678cce) (w 0x1e9c3d68c16849b 0x39ee5f587f8982f 0x1a7c63c895f0f46 0x1fc42e587fe9cfb))))) (q (q (q (q (w 0x195c24986509cff 0x195e4b189b28ca3 0x4ac1a64e818d3e 0x3a1630e8b009d07) (w 0x2f663de812317b1 0x1b12669c5a719a5 0x1a063408e878a0a 0x3a263b188031645)) (q (w 0xba405f4e8b8e6a 0x344a05fc1ef03da 0x344e3f487631006 0x1ffa746c62f092d) (w 0x21c0c44e8f9092 0x12ec0e180a49d23 0x33406982b90052 0x1cd44018c028053))) (q (q (w 0x16542958d8c819b 0xae603a800e8387 0x300e0c18187022e 0x363604081270311) (w 0x214435a4c039806 0x2f9e3558be69d27 0x1d2c74ac84d1055 0x3a6631d85669d2f)) (q (w 0x2f6c3fc89c51845 0x2c42611cb691356 0x361274dc5ab0c46 0x1fe26c2c7ab0f62) (w 0x105423c4e9d8b56 0x3a8602684649d3f 0x3a8e2c385890cfa 0x125a752c73d0741)))) (q (q (q (w 0x2bf43504ea78a2a 0x1cd471088229d53 0x15ca755c7dd0732 0x1b62756c69f169e) (w 0x1f8c3fc4eaf8e66 0x1fe432b86a29d63 0x19a44018c0c9d67 0x313662689cc981b)) (q (w 0x18741d28ae71006 0x3ade32b87f89d6b 0x22741d287ad18f1 0x1a7c4ae8b690fbe) (w 0x13e47594eb98c2a 0x3aee03c81889d67 0x212c3ff4ebd8242 0x3b0642387fe9d7f))) (q (q (w 0x3b0e2c384d908c9 0x3b163f8853d0b12 0x6240a5814f15c1 0x61a763c21f0306) (w 0x1b410f8ec9829e 0x1d9421f86f49d97 0x3b3e3b188409d9b 0x1a92768c3d50cd2)) (q (w 0x155a769c78b1966 0x36346084ed5882a 0x3adc6694c039806 0x3b660a981869daf) (w 0x399c6964edb80da 0x3afc1dd8d451ccf 0x349e0198d269dbb 0x3b7e0c180490311)))))) (q (q (q (q (q (w 0xcc0c483ff06a5 0x5440c14ee1804e 0x31be63788229dc7 0xd3c772c93f04c1) (w 0x284e1e08a129dcf 0xe82774c7551061 0x20fc265876b1016 0x2bd458a856f1082)) (q (w 0x32163ed8c849dd7 0x15ca776c9811682 0x1fac5734eef95ea 0x38f62d48e3c9de3) (w 0x2ba2779c5350b11 0x209c71d4ef58fda 0x1eb47774ef7978a 0x1fac351893112b6))) (q (q (w 0x3be61f18cc49ddf 0x1ccc77dc4e50f35 0x343e20a8d0e9dfb 0x3ab44ae816310c5) (w 0x34fc64041638d3e 0x2ffc34f43ad875a 0x3bfe4258bc490c7 0x1012780c7691075)) (q (w 0xabc3a34f038f26 0x4f40a08870855f 0x32ac24785331e0b 0x10f449588ea9e0f) (w 0x23ae58a8af50ed2 0x3532495cb5d0de9 0x1f546e64d4d8fd2 0x35e40674dcd8d92)))) (q (q (q (w 0x1e12784c2e904c2 0x1d8c6a68ba19742 0x3c3629a855e9e17 0x349a1d6c3ad1685) (w 0x10545ea4f0f927e 0x3c4e3ed8f118d92 0x3c562e6842b0abd 0x301278bc5b91781)) (q (w 0x2fcc6984f1980ca 0x13943c54d3195ea 0x244423d4f1b8d7e 0x3c7e31d88329e3b) (w 0x34ea790cd8b0aa5 0x16b46874d3b80ca 0x169420a854e9a1f 0x3c9636486da9e47))) (q (q (w 0x17c62f685f10aa1 0x1034203837d1b39 0x157c01885609e4f 0x3cae03f8c2e9e53) (w 0x339a796c2070d49 0x339e1a9834d0662 0x185c2a74f2f8aca 0x83434f4f318206)) (q (w 0x3cce2c886610c2e 0x320a79ac84b177d 0x174459e4f378406 0x4bc21685669e73) (w 0x3cf61cf8c1a9e77 0x1afa79fc25706a5 0x141435f4f4189ca 0x200c4d14f438cfa))))) (q (q (q (q (w 0xddc1dc81a49e8b 0x8b411081a09e8f 0x3d2e3f985889e93 0x30527a6c3c11065) (w 0x8840c14f4f8642 0x3d4e04481849ea3 0xd4a7aac3c1105d 0x10ac2b14f279e4e)) (q (w 0x3d6632488309eaf 0x4840e780210301 0x161c26c85888043 0x177411d81829eb7) (w 0x1fc42de85869ebb 0x162426c868a9ebf 0x175c75f4f618b0e 0x87c042817e9ec7))) (q (q (w 0x3cc62d48f309ecb 0x3d9e2b084b30ac5 0x60a708ce110ac1 0x232437a4f69845a) (w 0x160c02a85869ed7 0x3dbe25a875a9edb 0x16127b8c1f503b9 0x3dd60ab8f7388b6)) (q (w 0x1fc429a85bd1ed9 0x3de60ab858c9eef 0x1e127bdc0530b11 0x1b02579c6d915e6) (w 0x1d3c21b4f7d843a 0x209c1a64f7f8e96 0x4ac48b85670f92 0x16ec6dd4f818baa)))) (q (q (q (w 0x83c6414f838a6a 0x2f1e0928bc69f0b 0x100a7c3c5350b7e 0x7d434f4f89965e) (w 0x7fc34f4f8b8c0a 0x1ee43e08f6c9f1b 0x365e6cb88329f1f 0x3e46428823b0d81)) (q (w 0x72a7c9c67f170d 0x159a7cac2350772 0x3ca7cbc12b0856 0x53408b83310a7a) (w 0x3e6e29c85609f33 0x3dca716c74b1c59 0x3e7633e8f7382a6 0x3d5a7cfc2c70eb9))) (q (q (w 0x19e45fc4fa18a72 0x3e8e4288bbe97f3 0x20aa7d2c31f0819 0x12ac257855f0f82) (w 0x3ea6111868e9f4f 0x3eae18084fd0f15 0x1ffa7d6c53b1ed9 0x21022e3c7f10b8e)) (q (w 0x2244b24faf96a6 0x3ec613e872c92cb 0x1d47d9c4d70915 0x160a7dac1530b0a) (w 0x12542fa8fb788ca 0x72a7dccf670ca6 0x3e5a7ddc22d0246 0x302c2a64f978baa))))))) (q (q (q (q (q (q (w 0x4ac2df8bc09817 0x3c362158f0c9783 0x25b27dec53b0b0d 0x4647d04fbf822e) (w 0x3f0603a81869f43 0x3a727e1c22f0305 0x175c3ff4fc58fa2 0x1b643028dfe9f8f)) (q (w 0x3f2619e87b69bff 0x3f127e5c5f50d15 0x18ec2af4fcd8fc6 0x3f46095834e9f9f) (w 0x3f4e01380310309 0x61a7eac4930d15 0x3f662ed8fd78112 0x6127edc1f5030d))) (q (q (w 0x6641c2496592ca 0x161c22f8e609fbb 0x3a730c7f30b0a 0xcbc1a54fdf8242) (w 0xc1c5c94fe184ae 0xc42ae84389727 0x110414184789fc7 0x17b42474fe58caa)) (q (w 0x200c5804fe7894a 0x28627f4c7d70c2a 0xb541364feb878e 0x398a7f6c6f50df2) (w 0x3fc630a8fef9006 0x3fce109820513b5 0x20ca7fac35713f5 0x21c27fbc3c1109e)))) (q (q (q (w 0xf0a7fcc0ff021e 0x14ec5fc43c38c2a 0xdf40d24bf98c5e 0x141428884969ff7) (w 0x3ffe1ba82a29ffb 0xa62800c59b0d3d 0x7b2801c02f0046 0x4642b14ffb9ff6)) (q (w 0x3062802c7bb0bae 0x207260cc803074a 0x17540c450078746 0x80c35150098112) (w 0x21c2f0500b89f6 0x2e02806c17f0306 0x2c540b74b818c72 0x327e2958c9ea01f))) (q (q (w 0x110432a8b5d0ae1 0x18741cf8c7896bb 0x404e27c8c3ca023 0x26e280ac5d7122d) (w 0x16ec72949b98266 0x405e20a86dc9ca7 0x15ca58fc5d5163d 0x18ec5e04b7996f2)) (q (w 0x406e3e4834ea033 0x407631f875b1059 0x101a80fc66116b9 0x16ec7ab50218442) (w 0x128c23950238a6a 0x409e0938352a04b 0x102a70dce1b0ded 0x19846a650298476))))) (q (q (q (q (w 0x198441d502b9006 0x26ac7e2502d9006 0x1a92817c4151c8a 0x14e44de503189f6) (w 0x40ce1108f88937b 0x5fa7f0c3ab1fc1 0x176c5cd503580e6 0x12f4163875a9737)) (q (w 0x2d262ed8b48a06f 0x60c0bf80890bc1 0x37263098dc8a073 0x20ba81dc6610d35) (w 0x2240c0503d8c86 0x410626b86c6a07f 0x1032821c49d0c55 0x1fc0c45045846e))) (q (q (w 0x365e31f8d96a08f 0x3e7a824c8c91a99 0x12cc7f14f9f897a 0x3d7e29a8f5e9fc7) (w 0x3c327c9c5c11f25 0x17547d04f0d8b76 0x3e9e2568fa69f43 0x3eea7a1c5c11e85)) (q (w 0x18cc4944fbb8772 0x253e3ee894e9253 0x3b12738c61f1ce1 0x1f6460c4ec5801a) (w 0x39a62d28e689833 0x317a64fc593193d 0x12747114c5f8fb6 0x70e3f381c29c47)))) (q (q (q (w 0x305a611c7cd1845 0x1e7c6c24c178f42 0x3b860188ee09b0b 0x3472698c7ed1a61) (w 0x1f547014d1d840e 0x3ace2d88eb29c07 0x23aa73ac2191ce9 0x1fac5bc48eb8cde)) (q (w 0x39f63e68e7c96f3 0x40ba777c6611ddd 0x1244292502f8b56 0x125434645258a4e) (w 0x1fa46bd45278d12 0x1a3629c8e2a8d13 0x327a6bdc7eb2059 0x16b46e04c9f8fb6))) (q (q (w 0x70e3e881c29b83 0x3ad268ec5a91a39 0x13a44754e2b8fb2 0x386e3f48e1a91d7) (w 0x3ad63038613091d 0x1b2412487dd0db9 0xf1c5a28bc2a05b 0x154a825c6490262)) (q (w 0x40dc0e7504d9f92 0x1532827c833206f 0x18dc5e150519ab2 0x1b3c3e54bc3901a) (w 0x41563c48654a0a7 0x25cc82bcfe50db9 0x24cc49c8bf31992 0x1b242c9852b190a)))))) (q (q (q (q (q (w 0x12d441950598fb6 0x245c7878fd0a0b7 0x4ac3ff87bb0f7a 0x1ba421b4f0f8bae) (w 0x245c7b3905d8066 0x1cd4637505f8256 0x1cc007506189f2 0x419622086f4a0c7)) (q (w 0x14a45bd50678d92 0x26a457a856f08e6 0x20ca834c9b318fa 0x1af2835c751078a) (w 0x3f12836c5190b9a 0x1e7c3d285ab17da 0x13645eb4bed8f62 0x1a9226cc5890b0e))) (q (q (w 0x4e232bc7f90cae 0x31125ebc00d0012 0x3bd42b7813d088e 0x1fb42208574827b) (w 0x104c39b86d89deb 0x1532837c7b10f42 0x2bec5b4861f1926 0x207400f8e14a0e3)) (q (w 0x2bec5b485510a9a 0x218444481109c2b 0x3aee0938eba90c3 0x41ce0a681170305) (w 0x3b960958ee51fa1 0x41d62e8823b0311 0xa6465682711f71 0x61411083fb164a)))) (q (q (q (w 0x1fc00481891e52 0xd4c1dc83bb0f7a 0x1f2458f812b04aa 0x12ec0514fb99372) (w 0x38d2051c559006a 0x28dc4df85598c3a 0x28de55c8a1f1576 0x31f44c1865514ed)) (q (w 0x156283bc44108e6 0x2a6451985598faa 0x28f283ccaa11436 0x28945688ac50ab2) (w 0x139451b907920ee 0x9c417387290f36 0x13ec32b4a3784ca 0x1d7c51b8caca0ef))) (q (q (w 0x159420784330862 0xfec1ff82990146 0x1fc0fa82370442 0xee41dd83b7070e) (w 0x2c7c095825506a6 0x16fc2c789b90f92 0x2e4c20540a38bae 0x31e43308ab8946f)) (q (w 0x289283dc8031622 0x407e50d8a1f203e 0x41ee3ea861d20f5 0x41f64df866118a9) (w 0x2b5c5508abb15a2 0x41ee83d901ea0ff 0x2acc564907d1589 0x2c444f8507d9532))))) (q (q (q (w 0x407c83d861d0416 0x9ec732907f20fa 0x99442d870d0f2e 0x2451b83fd0532) (w 0xee41dd838704aa 0x9ee592813b0b1e 0xa62732c61d1621 0xb9e6568b9305ce)) (q (w 0x2c94597832f04f5 0x9541a983b71372 0x32b417281f084f7 0x12ec32985f50bf2) (w 0xa6413d802d0aca 0xcbc3e48a3707fa 0xee44dc8b25165e 0x9541a983b70776))) (q (q (w 0xd438c8f9e84f7 0x5fa172c4330dda 0xb9453a80a304f6 0x2c7c7dc85bf0bae) (w 0xd4c68687c90776 0x4ac03f82551372 0x9ee32985648147 0x1bfc14c83210e51)) (w 0xb9c007805300aa 0xd3c68687bd0662 0x2e58756 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,1843241),(16,544758906216522944908151144581),(20,66800826099900788803485832),(62,62871559003799854209179781),(70,47189460025189667374672626098035130385),(72,136351522684969),(81,67707705080688879280005253),(95,549707643026093256057979797638),(102,37783285803525794974646320),(118,102763306898245296610058260),(123,2515249074903823188992562502352900),(155,626473226044032464684051505287),(158,31240913382126718609381001687943051324623807365124),(173,309521886228262385869476298788),(177,160632552960248328125008472478079298830361),(183,1720442133703827487),(189,3914973049549123976342588940263448),(197,23576857594774246954082331),(217,8302021240249378193558),(218,9445818439364976574623),(220,837758051981418645),(222,435803256654214220941869826184),(225,544986138285875220),(226,1720443782971269151),(291,3547457),(294,10773389459995748507652),(315,114852565098911130903347229),(317,5111721883152137225038637510656148),(320,138548934615101),(322,9298194926832661831741),(323,30226466255621554296102916),(325,3449191),(333,216057927548972),(343,37480832969667857997201445),(345,126034501461787381667758092),(346,124807187701924),(348,905307647540011140),(349,9445872497403912134830),(350,1785050137593111554417577196421128),(367,1481750805778169944),(370,2765602775371044033101554237386849083659976836),(381,111225787599526599590420497),(397,132504104681649),(406,1819486138784964626),(438,14631403599),(441,130870721258093759498174490),(444,9261116804849248575636),(445,9076811514592278274246),(448,1108009767241474203),(454,14020088509750529499195),(455,3481959),(464,3320765255823988736044),(468,117268165960611931365933084),(470,1153027618150523025),(472,103915996954781),(474,139100905914525),(478,106115557081245),(481,1032479775975951629076266516540),(484,139103053660317),(486,1135011022027219100),(500,4612122915425703477313),(527,11953868506667541897220),(532,7969898751339095335045),(570,1031423832416747653),(576,12654862791468833603592),(583,224306412503116),(596,126035128835749417312296977),(617,129661352860747545828704270),(620,609134207144267343705889005718),(633,1080990366486618164),(646,141302345244792),(653,9445818439364506919072),(658,1080987069898621072),(659,123160269340830),(665,8052963399303364421297108674592772),(679,12544200349672429617172),(682,10201079849),(683,2352999702199755993894608833871892),(684,309515538777355038165800575005),(696,12617996333166656798742),(699,869294245831483545),(700,99515734925349),(706,999917878962077846),(709,1013428127551529110),(739,140754200223945),(748,9335065929974743187604),(760,102762974739760578751537172),(761,126941712488478997090025498),(792,77379554476576516559077533),(808,1135030266232471708),(810,13208332683068834390054),(811,299617157098822182934153920544),(819,106389051190798420002734111),(829,2535603292888287801877792377241620),(832,77379554463060768935116959),(835,1008928926440472731),(836,1612350795918647366),(838,8412688192242479177875),(851,4095641104608263618604),(854,74357239909522245437104278),(857,279805582186631672750512930848),(858,9445872482560035258516),(865,3088753),(869,222108194734179),(931,37480832969667857997201452),(964,2941269),(987,126035018231867610875183154),(1021,1130533264211607716),(1039,1711436585126035516),(1040,77380144799408473029337248),(1056,210014103650366),(1057,194071185047614),(1058,9298185943824139460677),(1072,15717068780756244143063044),(1073,302093036476403157884106948640),(1074,216055242866692),(1075,1153060609606516845),(1076,218254266122244),(1077,213858904293420),(1078,222652312633348),(1079,3318039),(1080,224851335888900),(1081,13134604257418382303300),(1082,841834289141892124979079913492),(1083,127243722573444371188432916),(1084,309519165702405864438230491172),(1085,93394131665628081068408852),(1086,1873559574775955536),(1087,1711436585663037532),(1089,14020088513050473963580),(1090,3350799),(1091,3547409),(1093,3350805),(1095,3252503),(1097,1153060608666992819),(1098,3350807),(1100,139101174472878),(1101,563016480183746622),(1102,102763306749625409194074141),(1103,3186971),(1105,3350811),(1106,7896021713497137275014),(1107,9076838540034976899143),(1108,3547421),(1109,3383583),(1110,279805581965306777060258226184),(1111,3547423),(1114,3350821),(1116,3252519),(1118,3350823),(1119,544987237797502998),(1120,3547433),(1121,1769946542883889170),(1122,213861052039244),(1123,217707194990636),(1124,3137895),(1125,224854020571180),(1126,216060075294796),(1130,3350833),(1131,220458121805900),(1132,222657145061452),(1134,3416373),(1135,35062427851553545898213396),(1138,3547445),(1139,3252537),(1140,3350841),(1141,15237519560026333241417),(1142,125357748953229),(1146,3350847),(1147,3579060210201176481821),(1152,1720443782971244575),(1153,3252551),(1155,125355601207437),(1158,218259904036963),(1162,34156139297190099395354641),(1163,7969952822025031950489),(1164,309521886338996906152921006128),(1165,124826092304153396034289690),(1166,126035018123768025208995866),(1167,2393611563733162676467502080507924),(1168,3285359),(1169,224307217989731),(1170,3318097),(1171,4612194981816908087334),(1172,77380587593325485431103688),(1173,12654997919800834670662),(1174,185273749717068),(1176,36876591366745133018521631),(1178,7969952822021810364549),(1179,1153027620096827559),(1181,13208400242012121243686),(1183,99517749108884),(1185,279805581965369829104308854792),(1187,1153060604975915181),(1189,4422080338314117699579800034803847),(1190,7707882694237168135828367953592380),(1191,13134568224770857803817),(1195,192970331111500),(1196,1134992872366907445),(1201,3514721),(1202,564565947324798962360032346260),(1204,77380587633869427754893516),(1205,633901773527669425848832401556),(1206,1031423831812767891),(1208,1720439935486115902),(1209,3481957),(1210,972865490711134341),(1213,968391031027835033),(1215,135802303979668),(1216,103366958043230825345597513),(1218,37480832969669508069965873),(1222,14610325770565971460142),(1223,959350843269857414),(1224,117108257235078),(1225,14905473675745324285998),(1226,33854018585804027250196524),(1230,846776246755106969),(1231,1720442135448969278),(1233,124826092412252981700476978),(1234,125358553636981),(1235,59152998822036289876981211935808012324),(1238,16644571177),(1239,1720442135985766462),(1243,12080586817),(1244,959366238378991749),(1246,7969952817076222886035),(1247,138553766912117),(1252,77681785940487368946647176),(1253,77380144799411771899838671),(1289,9334921799940239065116),(1307,9445602264933461205152),(1318,7822320299543811006504),(1388,11275280449),(1389,954873080286290009),(1390,99136086609449551411879961),(1391,123159664599129),(1392,689131017068421254),(1393,84122438606985),(1394,846776247090651269),(1395,1720443785051881534),(1396,103367511432038939215175702),(1397,7708157486397560813708492415868996),(1398,210013029818430),(1399,110511187443849),(1400,3416421),(1401,287236245327382477558554165316),(1402,3383639),(1403,2810185),(1404,74357719596934549868830855),(1405,3416445),(1406,3121505),(1407,2535603292888878138225496202870864),(1408,2535603292888878138225496202870816),(1409,14093861976347406819390),(1410,66498890031610683836121220),(1411,9150485846462082768921),(1412,125356406153333),(1413,16711983216),(1414,123710025072799),(1415,42540427933789595742189732397735125202),(1416,563016480049528892),(1417,99516071190662),(1418,3383679),(1419,3137917),(1420,16643530793),(1421,716156463526068356),(1422,87421443301508),(1423,7859258841835083341957),(1424,3121521),(1425,309521886338996907253506474064),(1426,117658348609669),(1427,1157564209166024768),(1428,1153060609405583580),(1429,9445602264932722991264),(1430,9113664467040757555333),(1431,106115691282591),(1432,7969862721992052097160),(1433,13208400242012121243718),(1434,977365239832674376),(1435,977347095474798616),(1436,977347096280104984),(1437,1724945185656176728),(1438,8117540287063797440665),(1439,1153027619626934417),(1440,2810197),(1441,1153027620096696465),(1442,138001327235220),(1443,8855148792848501743646),(1444,8301940149613870915732),(1445,869283249036984350),(1446,65287639638491247896166430),(1447,2892119),(1448,3137889),(1449,14130642861308324216864),(1450,103669669072943054303297556),(1451,106389936675054051826204704),(1452,64987179143083960426365063),(1453,2454463750954141690464541191045137),(1454,255046176938117856474140295190),(1455,16711491656),(1456,11342381128),(1457,13134604253568883523620),(1458,8053653544),(1459,56497382744171945496208457852261122116),(1460,3416405),(1461,2892117),(1462,2393564522011669832017055712854048),(1463,1967626490880917485956264448360480),(1464,15827743316089871400992),(1465,14130642861308592652320),(1466,1720443785052012638),(1467,3449173),(1468,115465033841591145481297942),(1469,990909030103941189),(1470,105564391800896),(1471,12581116358017210253344),(1472,8302007727800893153481),(1473,309521885785468468857410125844),(1474,837769048171552933),(1475,8191327264457543114887),(1476,119307279958088),(1477,7121168378863580069916),(1478,7221171720671603667255884100968516),(1479,14462382474972792766470),(1480,689132662241525788),(1481,106115355779241),(1482,9445818439364976648352),(1483,67101249760377172994998414),(1484,9335178522163913654413),(1485,77380144799410671112683673),(1486,8006589573650897764380),(1487,7379386762146062336052),(1488,1724940787072729168),(1489,3023207),(1490,1080990368634101844),(1491,84122639433780),(1492,9150274193224595308596),(1493,13134635787013820284964),(1494,9445872508951536042172),(1495,36573585103549984395231254),(1496,9445705853218019000392),(1497,103366241001619),(1498,117110606307475),(1499,117110136283270),(1500,9445818439365111021737),(1501,968384434159108228),(1502,846776247359185044),(1503,9445872513898734166197),(1504,990910129817165977),(1505,1153060607526084765),(1506,140754200223957),(1507,9335025395928627650713),(1508,9445746381770133438623),(1509,9445872508950931939516),(1510,9335174030109158318237),(1511,977365239832690760),(1512,846786653983331405525146026057),(1513,2924885),(1514,2353009607533459006359851300585492),(1515,954862087519248519),(1516,1139546507558756505),(1517,3514709),(1518,58337718227329878233645143),(1519,9297843613625530097688),(1520,6641553030194527731764),(1521,7822144650911939199040),(1522,725165861937872960),(1523,9335178524913900683425),(1524,725165861937872926),(1525,3449209),(1526,4464557972784060899348),(1527,1013431426489106636),(1528,279804977834523939713378205728),(1529,3383655),(1530,1720439935150547006),(1531,1720439935150309427),(1532,1139534415481462938),(1533,64987179071021967939264551),(1534,77380587521269540660576461),(1535,1589837746590695486),(1536,222105241501740),(1537,7969961824275477561497),(1538,99136086568917154631131144),(1539,8043753310768959438996),(1540,4612077878329112698909),(1541,299617157098799662736792502340),(1542,4612122915973311488029),(1543,968358042658717828),(1544,118207768879236),(1545,7969862734086948462728),(1546,9445872482559699689625),(1547,4612231004565740871740),(1548,1711436584387518493),(1549,1711436585662906428),(1550,106389051217826614903808017),(1551,1711436585663037500),(1552,9298113886230101631065),(1553,12581242474749963731004),(1554,116561655111769),(1555,7822320290747717984280),(1556,8855401035659521876039),(1557,707149264137011332),(1558,86321931657350),(1559,7969714102104837128325),(1560,16643432489),(1561,10200981545),(1562,3449175),(1563,115759001083088888255889478),(1564,3449161),(1565,240188780772721987431166410760),(1566,240188176162202194881391362056),(1567,240188780625112002195978715144),(1568,106690950568276104610914321),(1569,309521886043754414385807376404),(1570,3320765255821304053764),(1571,2140029502323630850052),(1572,139100905971886),(1573,15827743316089602965536),(1574,14130768977492932526140),(1575,13023964333070359429180),(1576,2535603292888472287334577115463712),(1577,3481969),(1578,36574286151890077655572502),(1579,12618009843965539008582),(1580,2793801),(1581,1139531116677685405),(1582,106389641527147772021833753),(1583,126034501646459158531842116),(1584,16644472873),(1585,14130642861308592717904),(1586,3121495),(1587,3514711),(1588,1720513059183575134),(1589,9335160511064878760114),(1590,102762273731957281459183645),(1591,2535588435190149223542019976560672),(1592,279805581928377254618262143007),(1593,8412616123095850721344),(1594,131956697178221),(1595,7047444454062500708488),(1596,2535603292888472296343975930331168),(1597,12654903335411828588576),(1598,3514697),(1599,3547417),(1600,1153027619291390109),(1601,106389641527148872540094481),(1602,102762421323925919114084425),(1603,810733700538114069),(1604,3121493),(1605,7708157486397560741648699153154068),(1606,117658348167263),(1607,8412616116498780954676),(1608,125357748035653),(1609,114852565098911131373248581),(1610,125905154768936),(1611,12886376473),(1612,99517815898244),(1613,1040433780048076967),(1614,7748358370275519288229152630349873),(1615,31133566489239492302766102),(1616,1026930671908069381),(1617,240188176162202194881257144328),(1618,99136086609457797950652484),(1619,103366241173637),(1620,13134635787014290317380),(1621,217709342736460),(1622,106115557138606),(1623,1139516821416157327),(1624,1032498818955705305665744052292),(1625,3023201),(1626,279807093454708266964170965024),(1627,13023797676791516676164),(1628,240188176162202194881391656992),(1629,1026924081684324520),(1630,99135643847065983477424198),(1631,2924873),(1632,2352977417163207257746481992597512),(1633,12885237785),(1634,12886278169),(1635,141304224751728),(1636,3481929),(1637,77380587534764394274947232),(1638,900799097895395409),(1639,136904298913985),(1640,841834289141892124979080306756),(1641,106389936675054051691593757),(1642,106389051217826615440678937),(1643,29319845722928921512034336),(1644,85768417288277),(1645,86867257270295),(1646,7748182561631967943457841244282924),(1647,954849988931477588),(1648,1157564209166614553),(1649,564567155771003225575670390932),(1650,117112149426308),(1651,887312492832915590),(1652,9076770979996205498463),(1653,66497856775239681491239059),(1654,62870636653085369849487502),(1655,240188780625143531241661005846),(1656,39881383643390443131807643919503704200),(1657,15385147566807594008612),(1658,4868332964281059952614886513688712),(1659,72845455238512379174199438),(1660,11274821685),(1661,141304224751680),(1662,7969709596305985249416),(1663,3136320334185749331972),(1664,114852565098911132782731356),(1665,9076811516241478590614),(1666,114852565098911132782338093),(1667,9187383865151929393300),(1668,299617157098808669936181461014),(1669,96718234826099057001496593),(1670,124806717800596),(1671,102762421323924269040902169),(1672,129359674934286682879205468),(1673,4612194984565821653040),(1674,20771540461078911365075845027415531580),(1675,972895731307806868),(1676,99136086609457797950636040),(1677,75263048623324056102576276),(1678,35062427820024499074736153),(1679,13134824938198170091588),(1680,1080994217999302821),(1681,1026918033095172228),(1682,4612231001816760287261),(1683,108313439436965),(1684,7969808689242353901701),(1685,633901773527669423647929819301),(1686,77380587620358628872519861),(1687,13208400242012121096262),(1688,124825649622825824359596054),(1689,9076766473646993752159),(1690,9445602264933125587089),(1691,77380587534779238151790760),(1692,85767611424789),(1693,99136086568917154765414417),(1694,841837009925958029095454613524),(1695,106115355779217),(1696,869298093987987519),(1697,77380587633863377756266674),(1698,77380587629359780008001717),(1699,1135037413527888044),(1700,37782178872765186920652820),(1701,62870636662092569238446216),(1702,1720442135448969310),(1703,1720439935351873598),(1704,3137893),(1705,1724940787072499760),(1706,1153058410315129045),(1707,1837530776884428881),(1708,12581075819022487420936),(1709,1607847196761096240),(1710,131404458836126),(1711,3121509),(1712,75564874335441879278280861),(1713,74357239914028594649227462),(1714,881516070392496665598707925012),(1715,9261373529272213880982),(1716,7932901679850289528979),(1717,968373436358566035),(1718,1062975421308764229),(1719,102762421305909871135719444),(1720,108203214796074095171149862),(1721,106115355779088),(1722,37480722248671019093557292),(1723,9445746381770938777757),(1724,103366240837765),(1725,1720443784515035223),(1726,1657386792527913008),(1727,13208422764408774385734),(1728,77380587521266241387438240),(1729,103366240018453),(1730,309517654471344368206515503124),(1731,309520676712115439533501693984),(1732,3449189),(1733,12581201935207095877700),(1734,7969898762884168753285),(1735,4612231001816760033300),(1736,109959283679319),(1737,35666890756857810613944352),(1738,102762974748767778006278212),(1739,77380587521266241387331744),(1740,9445872513900143747260),(1741,1031427680908976276),(1742,105015844151461),(1743,85770296336469),(1744,77380144848943669407244448),(1745,37783212016548400020979760),(1746,99135164195684672134782993),(1747,12986944727089064181789),(1748,1153027618216861757),(1749,12986944727089064615968),(1750,2352999702804366491168060356165652),(1751,8376937259345317332081841661321266),(1752,1153060607593251003),(1753,887303695062114436),(1754,1026932878649893029),(1755,65289669037080275546341511),(1756,8117540287063797440669),(1757,9335025395928628043977),(1758,8117540287063797440645),(1759,122609976574111),(1760,99135643833552435346219033),(1761,1657454962584436816),(1762,11732683208822041722910),(1763,435807185773826451725500874887),(1764,106389641527145573804253216),(1765,14093861976346131390495),(1766,13134644792563942072388),(1767,1711436585461653564),(1768,4624934147632914851794182187778205),(1769,990910129817329812),(1770,8117535783463566090397),(1771,7969961827575153287318),(1772,14020088509750529458235),(1773,14020088509750529450013),(1774,1711436585461653596),(1775,1720442135784071215),(1776,1720439935150202927),(1777,9445818463005818880111),(1778,33853243727977340482420752),(1779,1139542110049312935),(1780,13208400238163494363143),(1781,13208400238163695902767),(1782,7261974183562067068803485467795488),(1783,869298644079050780),(1784,13134604257418516668484),(1785,141295566585920),(1786,9335137999112310874271),(1787,77380587498732848476881044),(1788,77380587498735597255950484),(1789,1720441584417775675),(1790,107598678045244541840760900),(1791,7221171720673890770761208575008836),(1792,945892579987693649463685537824),(1793,114861087508179586625601596),(1794,76473450488747290592059524),(1795,12986944727638819995679),(1796,13208413752811003355174),(1797,13134824938198639878212),(1798,106114751266832),(1799,1720439936224051259),(1800,623989487689483388551901184148),(1801,33853944789827131569438764),(1802,38091780385588636199186320060911211887806214455302),(1803,240188780625112002195844497416),(1804,102762974726249779869425732),(1805,4058747620860099018790),(1806,99135643847059385736036357),(1807,9445818447610508075117),(1808,14056941461103860006980),(1809,4612235513113841639501),(1810,15089787958355189424134),(1811,1153027619290603581),(1812,68916741670855888258367620),(1813,37783285731459402226376733),(1814,9445872508951535780027),(1815,77380587633869974691815598),(1816,609133602681357536391301628050),(1817,309520072249205632218914324512),(1818,309520072249196622818757050399),(1819,222657614962764),(1820,217709812637772),(1821,1121517267924459668),(1822,106390084249006641368006681),(1823,106389051190801168647585809),(1824,7822068058931142991945),(1825,138544975421525),(1826,1032496701269485643809218535492),(1827,1032479775865289183980522479684),(1828,869294244891959444),(1829,9445818439364976574609),(1830,981902929958609095),(1831,13614134027244725207072),(1832,279807093454717276362448961568),(1833,968391031363379333),(1834,14020088509751603462235),(1835,13023815695588877959188),(1836,7969952822025031950483),(1837,106691983639995675218427924),(1838,2352999702804366491168061698342932),(1839,4739395698190227625454252254087537728493994025),(1840,8523395679932774531204),(1841,302093036956032015699217678368),(1842,4612231007314519752733),(1843,77380587620352029118341288),(1844,37783101282034714451451940),(1845,871608923153180823623779778592),(1846,1067478469435760772),(1847,12027664488512367419431),(1848,15385147562958430838861),(1849,13208400238163494838351),(1850,62870636590033325060661384),(1851,88859848099756237056704551),(1852,7674638256168252850309),(1853,1896081971496255576),(1854,309521583406480150505382707232),(1855,140754200223897),(1856,13909281932424078098464),(1857,959370086871089305),(1858,2535603292888878138225495933976605),(1859,77379554490087314904653984),(1860,37783212016548400759275600),(1861,37783212016545651845988432),(1862,1139534415615606988),(1863,1139547611433017560),(1864,7969898751338826858641),(1865,9335065917328211574932),(1866,9335178533710866424028),(1867,9335178533710396661980),(1868,9335065929974743072916),(1869,4612231000716443353117),(1870,13872496543863466008649),(1871,99135643847065983007637512),(1872,1035941177416278153),(1873,4990042282926429514369593045598345),(1874,309519165997544756920166334510),(1875,1085491219885859022),(1876,14056855885013754445856),(1877,309519165702432888233877053493),(1878,2393564522011669832017055712542742),(1879,13135149197371340767300),(1880,206716307144792),(1881,299617157098894243277373513760),(1882,1837521980522930254),(1883,1589837196835061848),(1884,309514329740854972839673200669),(1885,7969808679346279424133),(1886,7969714102104837202053),(1887,1139547611432943809),(1888,1139547611433148632),(1889,4990042280206309504225034221305990),(1890,75264118746180302954217619),(1891,972864940955304081),(1892,7969714103204348756103),(1893,972864940955279495),(1894,108203214796074095909396553),(1895,1720437186975481918),(1896,14093821435703349223455),(1897,279807697917618074278758318112),(1898,19275854702439425138042737774465122324),(1899,2454463750953551331603788507381789),(1900,7969961801733609947271),(1901,7969961801733610020999),(1902,77380587629352631638859944),(1903,972865490711117959),(1904,77681453790995008613195909),(1905,7969961801734012739732),(1906,68916630846258663591714948),(1907,8412530547011919970436),(1908,9335178527112722612397),(1909,562166078558473214294722552173522621808684),(1910,17115859209289541455071325853751853129),(1911,240186967199489087704200896534),(1912,1720443783441211454),(1913,9076770979996407218326),(1914,103366958002694580072947734),(1915,9335174015816044093588),(1916,11274821657),(1917,9445818464107209556049),(1918,9445818464103182475345),(1919,1139547609352544449),(1920,14093861976347406745679),(1921,9445818463554568175804),(1922,1842020078028251140),(1923,465525885967551004076928298734546093023236),(1924,2542568099300901199494519804879232591740412044),(1925,4501514520123564343376),(1926,1031445275377049801),(1927,9445854479156642119833),(1928,2353014560200310512591923113656340),(1929,255046176716743414041964478484),(1930,8449622216635707965641),(1931,1013430876867567764),(1932,99136086568917154631196689),(1933,7464483874264993666006132504510512),(1934,15200513477489243766792),(1935,9445872506202488479932),(1936,2353026939601072314788595049725972),(1937,102762421346446116274118676),(1938,13134604257418516668452),(1939,77378373745324965554774164),(1940,990910679573217413),(1941,7969754636151019479173),(1942,106389051208817216625811481),(1943,66498779337639292866560134),(1944,12544222866020157857817),(1945,12986944724889839869981),(1946,9335178538107838931125),(1947,106389641527148872540086289),(1948,8302025742199402438809),(1949,8117540287063193264261),(1950,14020088509750529499165),(1951,1031427680908943508),(1952,8302034753247350358097),(1953,8302025743298712903840),(1954,124826203092717423957786674),(1955,8043649714781443809426),(1956,8043649699386536173714),(1957,8523368657784919343254),(1958,9445872506202152771741),(1959,77380587593311188625367193),(1960,7969862721992052097172),(1961,7969898756286629200020),(1962,9445872513898734166173),(1963,8449581680390569533588),(1964,9335178530960543547549),(1965,9076770979996205965462),(1966,9187491964736656031892),(1967,1121518367436087446),(1968,609134207218058826352623337622),(1969,9335174032858474356889),(1970,6235715653377287422097),(1971,972894631594926228),(1972,7969862720892540469396),(1973,14130737445697598799942),(1974,9076798002144061571207),(1975,1080994217999245484),(1976,86444136377410172380987406),(1977,8191327264457945718919),(1978,8191327264457945768071),(1979,1121518367436087431),(1980,74357129229057803179778183),(1981,74356907868128918665224327),(1982,77379554490089514531545245),(1983,9335137999112780685444),(1984,77682818922118456211316889),(1985,1139528917520589001),(1986,106389641527148872540037137),(1987,1139528917520195737),(1988,7121289985950399856799),(1989,12987503211926369583192),(1990,106389051217826615440695321),(1991,1130525566757953671),(1992,76472860125378542650794137),(1993,1013428127148531847),(1994,68010194790009567702106260),(1995,8449599694788474871961),(1996,968373436022988947),(1997,990910679572709523),(1998,8302007728900203028615),(2000,1031441426146336915),(2001,9335178524913699397813),(2002,9445602263832808652945),(2003,9445872495206566863053),(2004,68010305583082145873928345),(2005,13577312605486161862673),(2006,9076798003793396162695),(2007,33249039131139350811099168),(2008,1117019166727536681),(2009,67405584369311056089612424),(2010,534855084371945943980223701127),(2011,4990042282019735149658621567631494),(2013,8117436686676624883865),(2014,9076798003793396162710),(2015,1031423831812808851),(2016,7969898751338826875015),(2017,8302007697010741919892),(2018,1693419988264329289),(2019,1153058410315030681),(2020,8458066897759923964227587458506773),(2021,1008928926910234782),(2022,206716306890825),(2023,9335065929974743187652),(2024,959366238378950809),(2025,972885831676248197),(2026,1008928925903593630),(2027,7969898756287098986646),(2028,8301940149613870915734),(2029,972861642218995745),(2030,75564874335441879278280851),(2031,707149264137109638),(2032,1031430430090764457),(2033,125359158239381),(2034,59489605696771159777096836939048624165),(2035,1837528577726980174),(2036,37782916796577929780437024),(2037,9334917296341484306460),(2038,886453928529969478109954899974),(2039,309520677191744297348612423712),(2040,309520677191744297348343963680),(2041,711647912471830561),(2042,10201079861),(2043,9335137998564367016093),(2044,1842018980395655174),(2045,4503234731599910820776388678795406),(2046,123709689569481),(2047,105016045453484),(2048,106389936675054052161806368),(2049,792726454291046533),(2050,9187591054926460166291),(2051,114852565098911131373051949),(2052,7859218291844841676948),(2053,106389051217824415410806801),(2054,5030592243528567605032049909596305),(2055,1860053722152312863),(2056,2535603292888472296341775363342365),(2057,279803768724218863351327096840),(2058,9187437930889862357145),(2059,107598678045244541303857188),(2060,9335065929424987136153),(2061,116010624778388),(2062,5192923331761425220963724221186220),(2064,9445602264933595340953),(2065,1031442526463664276),(2066,99135938994968413849854022),(2067,846776246755074181),(2068,9445746381771072995481),(2069,14093875484396838723671),(2070,13134545706772720951337),(2071,448172077617814162800445661257),(2072,106389051208817216156074001),(2073,7121289985950399848601),(2074,6235720156976914792583),(2075,594282856124500891624589729940),(2076,5030592243528567645568295047970964),(2077,12986944727638820446288),(2078,9445872513899069669533),(2079,65289410611503914898604180),(2080,77379554494593114159308960),(2081,105181121517887267174752284),(2082,9445602263833278357649),(2083,7969754636150751002757),(2084,1616859344019447902),(2085,1153060607123431581),(2086,4650168178185767948605416452004964240816775205),(2087,5192923328738667914020240177209492),(2088,2352987321590326626501989864341512),(2089,9224480048822248685746),(2090,12581143384562709635110),(2091,3992318007128177800448616884762115963963867177),(2092,255046176864326375480163336233),(2093,9445872497405053149372),(2094,112163609419941),(2095,65289853518031260761759897),(2096,20771540473458311942415104560675127328),(2097,761192459464155268),(2098,108203214782563297027350601),(2099,108203214782563297228677193),(2100,513182367407178999585488098445418220298310),(2101,9445872508950931742893),(2102,77380144799411771899814089),(2103,13134590742770001485897),(2104,1032479776197398126353701290061),(2105,7969961813278951940243),(2106,8301994206003069091976),(2107,2454463750953551322596588447334417),(2108,41875306751838256617174518728753643552),(2111,5111781307901353802470126133190678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c2fb84370ac9 0xb9e1d583bb1022 0x1c3417387f50f95 0x17de0fe8eb287fb) (w 0x2b545158a431542 0x29f4408c9bf1136 0x216c20583cf191a 0x216c2054f9f8fc2)) (q (w 0x1f2c37f837905d6 0xa4c1fe87291f3e 0xde61a383b90776 0x20421fec3ab1725) (w 0x323453e88118fc6 0x1c3437e82ed079e 0xff41bc86cf195a 0x53c029804f00aa))) (q (q (w 0xee41dd85bf0b1e 0x175c0ba82e502e6 0xde609580a30baa 0x7f430e87d518dd) (w 0x2b2459a84f90e6a 0x29045698ad71452 0x418454a43fd8b1e 0x39f43318ab3156e)) (q (w 0x28bc50b81fd0c3a 0x163c1fe89bf14fe 0x28cc0fe907887fb 0xee41dd83871436) (w 0x31543868a248dfb 0x39f27cfc3b9143e 0x19a47cf81fd0c3a 0x39945084f9f870e)))) (q (q (q (w 0x39961dc83871f3e 0x1fd638687f520a5 0x1bf41dd89bf1cc9 0x2b240fe85589ccb) (w 0xb9c3fa45599452 0xde4007814b07fa 0xeec1c385bf0a7e 0x5d417283470772)) (q (w 0x4ac05185d50bae 0x29042ac8ad685cb 0xb9e1dc83bb070e 0x2aec568866918a9) (w 0xb9c4df8e651486 0x53c1fe86fd0e1a 0x14fc1728539001e 0x16fc2ea858f0146))) (q (q (w 0xee41dd83870bae 0x2e4c14c42e58276 0x3efc12b800f00a6 0xeac051817505ca) (w 0xa641378cac82eb 0x3c039817f07f6 0x28c095834f0662 0xb9e30e8a1685cb)) (q (w 0x29fc1dc83871cfa 0x163c53e8c8d0776 0x8840fa85d70b7e 0xde6095817502fe) (w 0x29ca13dc43704f5 0x18744f943fd8fce 0xa541bc455993b2 0x3a0bac17505ca))))) (q (q (q (q (w 0x4ac1a6833104de 0xde63e78a7685cb 0x257c5f586fd8ff2 0x29f4732c69f0feb) (w 0xff453e4f9f8b1e 0x3ee46468f9e9f73 0x5741758af8a03f 0x216a57cc17f0806)) (q (w 0x159421b84b51062 0x2be40fa901f0c0a 0xb9414a87292066 0x16fc2ea80a3060e) (w 0x1f0c3de8f3f0bae 0xd3419887c90f8e 0x4ac0ba835304a2 0x9441a6832f0546))) (q (q (w 0xb96095817506a6 0x2b5a57ccb930819 0x2efc4088a290c3a 0xf3c6468f9f0c0a) (w 0x8b41108b93080a 0x17542c78af903ea 0xd3419787c31e7e 0x175c09581751f72)) (q (w 0x33da172c2e50b7e 0x226c83f47978f2e 0x33ba408c403079e 0x27c422084fb0406) (w 0x290459a8ab9159e 0x1c340bf813b1022 0xba43cb800f00e6 0x17542c7853f0806)))) (q (q (q (w 0x4ac1a683311e7e 0x323442783210bae 0x187450d47978b7e 0x258c35184fb1542) (w 0x39943fc85591366 0x8b411b8a7d137e 0x213c646879703ea 0x3cfc2ea858f0146)) (q (w 0xa8c2df85d71f72 0xc84819834d065e 0x4ac1a9825105ca 0x125413d479782ea) (w 0x3c02c84610922 0x29f46468e6480b3 0x1c3402c8bbf0c0a 0x8b40b9817d05d2))) (q (q (w 0x2e54202893703ea 0xc8415190330f2e 0xcbc1288fb905ca 0xd4c3e187c90662) (w 0x4ac0ba8f3f069a 0x16fc2ea858f0146 0xa6202cca750bae 0x52c007417584de)) (q (w 0x1c9c3dd905e84f7 0xfec1ff82991f8e 0x10dc3938a7c85cb 0xd343e48f670ac6) (w 0x29f2230c12b1e7e 0xa3c14a818905ca 0x28c02c84610256 0xfec148818885cb)))))) (q (q (q (q (q (w 0x2e4c0ba82a28f2f 0x5d6198800f00e6 0xedc1d582e5069e 0x164051812b08c2) (w 0xedc1d5817485cb 0x28c0958353069e 0x21f2147c28f02eb 0x279c27f873519e6)) (q (w 0x2d1c6794461956e 0x1fe473289ab0cc6 0x1fdc7dc84610b36 0x323456f8e6488c3) (w 0x8840c281531f72 0x181476f807303ea 0x1f241988b3d001e 0x164051812b069a))) (q (q (w 0x95c17287f714ea 0x1d84176481182ea 0x2acc55d82a308c2 0x13fc51f4461937e) (w 0x399432b866313b6 0x11842cd87f71f72 0x166c6844461937e 0x287c30e8aba90fb)) (q (w 0x2cf42948c8d10fa 0x3ee44df84610c0a 0x16c473e49378fee 0x287c55d8a950c3a) (w 0x417c2948c8d10fa 0x13c7dc89370e4a 0x9143fb8a7502a6 0xee41d5838704a2)))) (q (q (q (w 0xb941dd89bf0f2e 0x88411b81f504ae 0x61409d818907ea 0x5d41478811052a) (w 0x118249bc0590256 0x38443928495017a 0x181429c868d029a 0xfd449b8b05001e)) (q (w 0x6140fa82370442 0xee43cb82950312 0xa3c40883bb0756 0x5d4122825704a2) (w 0x28c02c8a7505ca 0x82c50840598256 0x80c4ec40a393b6 0x2a72051c0a303fa))) (q (q (w 0x1b0205ec4ff09f6 0x2d3c5744175a082 0xa3e30a85910d36 0xb9616682d50f15) (w 0x11863d687a71e01 0x35d23cbc5b91f9d 0x20463c2878b0556 0x207249bcb531a99)) (q (w 0xb0c7ff49e7873a 0x2e5c0e481cb05d2 0x25b43464a1f83de 0x15c2c24abb823e) (w 0x1342c24adf80a6 0x354c4204b058092 0x128c39c83a0968f 0xdea5a7c6dd0db6))))) (q (q (q (q (w 0x20ea1bdc7f308aa 0x2de222ac8090cd6 0x11325cbc13f0ce6 0x19bc1d0490f921e) (w 0x127434f4cf78cd6 0x1ea45fb4d098d46 0x2fde3f88ec08f53 0x1c545594d5394fa)) (q (w 0x1b7c53d8d531572 0x1eac3ce855f081e 0x2ae47608ab69aa7 0x354e6a987bb0a6a) (w 0x39f650685bf1571 0x39f42de85d71405 0x39f46a98a7e9cfb 0x1c8c53d4d538c0a))) (q (q (w 0x105438c8ac89e03 0x3c045568ad30aa6 0x14043b889811aa6 0x24bc4c582f7054e) (w 0x131c46689850742 0x1a7c3518d090f06 0x1a824c2c2d10f3a 0x1e0c3b488cb1d6a)) (q (w 0x2b124c5c2d105f2 0x1b646a9c7110e3a 0x1e0435083a10942 0xbe476887830ed2) (w 0x1eac3ce8d4f040a 0x2104168883f1016 0x1a827cfc66907aa 0x3e1c2778a270c36)))) (q (q (q (w 0x2adc55586a71fff 0x269c2cc85a5054e 0x2b345638a9d0eda 0x1c743938a0b15aa) (w 0x29f47cf87230e22 0x23ec1f882d1130a 0x2bd44b98bdb12c6 0x236c47088e311ba)) (q (w 0x2b9c4208aed040a 0x202c3d5879d1a9e 0x236e1ea8669107e 0x2aac30d8f87144d) (w 0x16642d286a1156e 0x2b3454e80bd0d4e 0xa6c46883051416 0x3e1c512429b85a2))) (q (q (w 0xe842cc861b156a 0x2aa45048a9b0d42 0x3b443c187691316 0x202c6a782050536) (w 0xf5442082d1107e 0x3b44568429b8cd2 0x104c36c430595aa 0x1e046a98a9b0742)) (q (w 0x1e746a78ed10ed2 0xb4441f880b0f56 0x1c4433483d51082 0x6dc51347818e4e) (w 0x1b647c384a5094e 0x16942098ab71556 0x2b1c54e86a70b32 0x2bc43c08a0b159a))))))) (q (q (q (q (q (q (w 0xa6c4b3895d1152 0x1c4438e8727060a 0x2b9c42082050e46 0x202c3d5879d1a9e) (w 0x129e1ea8669107e 0x234655185cb1401 0x23763b4876d1599 0x2574578878114f5)) (q (w 0x1c4446e83a11a12 0xb4415384a70e46 0xd144058d4f1082 0xd5c1aa8a4711b6) (w 0x1e743d4820506b2 0x129e1ea8669107e 0x92c55b8fff0741 0x2b34563876f1302))) (q (q (w 0x23e457a8a0b153a 0x238646e88ff12c6 0x13e41d087370f19 0x1dac6a98a9b0496) (w 0x23745d288e10d66 0x1c4438e8727060a 0x2b9c4208aed0e46 0x236c1a2880b1a9e)) (q (w 0xd641ab8355148e 0x19a441f879d0f52 0x129c1f888fd18a6 0x2a6a46ec20507aa) (w 0x1a9a470c6b309f2 0x23845668ac70496 0x23fc4b18b6f1a12 0x1acc54d48e187e2)))) (q (q (q (w 0x1c9c47085a5153a 0x237439187110e3a 0x202c6a78841094e 0xd5452388db068a) (w 0x1ea4102835906ae 0xf54334883f0f3a 0x254a253c35914fa 0x237682188db91ae)) (q (w 0x21c2470c341094d 0x3ec0ed81dd007a 0x77207dc109035e 0x64401ec1db007a) (w 0x3ec82180ff1ff2 0x123c46288a312a2 0x1a7c3518d09098e 0x23fc4b188f91156))) (q (q (w 0x26161ac8a7c91c7 0x262e528871b1499 0x2fdc4d3c71d158d 0x1c5455b4a4d8b1e) (w 0x262e4c58a4d1566 0x293643688bb04d9 0x2932528c0d91bd2 0x76c0ef80db007e)) (q (w 0x36c0ed403f94a2 0x227c44440db81b2 0x772089c1130322 0x3ec24784d189a2) (w 0x29fa07dc61b035e 0x235c24f86df1316 0x228c3508d57098e 0x16442a385491142))))) (q (q (q (q (w 0x44e08981910a7e 0x126c36f8723134d 0x2b1a0d7c4f5093e 0x126e391871d0dba) (w 0x1e0c3bf82b31801 0x11c420f42b38ed6 0x236448282b30936 0x1a8426381af118a)) (q (w 0x44c08680fb035a 0x19a406d8001007a 0xf647f896311f6 0x1a8426381af1955) (w 0x36c08480fb10d2 0x7c159849a81f7 0x123c46c8871002e 0x1342084c4c7035e))) (q (q (w 0x254444f88c50322 0x3b446a941ad8c56 0x1284252849b0dbe 0x210408486a1035a) (w 0xf54334820501b6 0x22340a481da8213 0x164408788650226 0x258c01e80fb0212)) (q (w 0x2b9c42088fb11fe 0x261440587ab1a9e 0x238467c835506ae 0x129c06d883f0f3a) (w 0xf61ea8669040a 0x1c8c38e86db158d 0x1be207dc2ab05f2 0x2a744368445007e)))) (q (q (q (w 0x1c44393801f159a 0x30043c0849b0e46 0xf41f882d101f6 0x261440587ab1082) (w 0x1e744708cf906aa 0x22ac06d8bf3107e 0xf543348205094e 0x1c9c14d8304807b)) (q (w 0x2b9c3be82f90e22 0xfc478083d50cd2 0x25e44bb824712c6 0x3c0201fc3d5040a) (w 0x23e44ad83f11f3e 0xd5467c803f007a 0x26141ea820506ae 0x379417b83a0807b))) (q (q (w 0x234201fc6a31a12 0x1e0206dc7f71cfa 0xbe4351895d15e2 0xf5442082050f06) (w 0x238c1f88f010cd2 0x2b9c420820519f2 0x19a441f880b1a9e 0xf44c284a707aa)) (q (w 0x3ee3888a78807b 0x29f467c803d0fd2 0xa6201ec03d0fc6 0x24ec4ef8265010a) (w 0x29ec53b87630602 0x29e43f487230e3a 0x3c02084c2ef0e22 0x19a43518b5f09f2)))))) (q (q (q (q (q (w 0x1a2423786dc8227 0x29dc53787dd0d92 0x1c743938a7b14f2 0x91408987230e22) (w 0x27345788ff50212 0x274c4b189cf0516 0x27541238cf907e2 0x29f410283d5007a)) (q (w 0x1d8c70d403d86b2 0x22e413641098d92 0x170c7474113918e 0x6b627c8b468293) (w 0x39720d7c4f90f15 0x61a14dc65b0c0e 0x10f423942b380e6 0xef46bb430589ce))) (q (q (w 0x11c61188408883f 0x193a24dc4b320b5 0x129e4168833101a 0x15ba268c7410741) (w 0x24452345478b3e 0x16dc2d68aac8123 0x41c0808a1c8a93 0x8ec2e286c68203)) (q (w 0x1be63ea8d148dbf 0x1e0616382c5039d 0x3c607886010349 0x54c56f8b0516b1) (w 0x20ec26287848c03 0x314c4d48b150ed2 0x1dbc37d47839362 0x3fe4486844304d6)))) (q (q (q (w 0x9ae1d0848f1956 0x1f8c337843d0a8d 0x110c7fc89228a8f 0x21945c7489f8882) (w 0x234606c88609157 0x238632f865b1955 0x159a471c4111889 0x10b409488ff8baa)) (q (w 0x19cc09f8572921b 0x13423149238fd6 0x26163e4891688c7 0x4ac76f834d19ce) (w 0x32ac481844c9317 0x293622f8f78934f 0x2a8e0c380e30311 0x2c0a559c4ff0cad))) (q (q (w 0x1d8c0664ab79006 0x2c0e30b8656819b 0x1fc47bb85351f6d 0x4640a6818296df) (w 0x2fde21d8688971f 0x11ca68ac12920e9 0x4ac5a44d4f8882 0x243e438890e9aa7)) (q (w 0x6126bbc01b148d 0x3a6f2c14d0232 0x1e5a018c03101ca 0x14d479440e58a6a) (w 0xac436d47978c76 0x5440bf42ad855a 0x39f620a902c9c37 0x3de6402860d1031))))) (q (q (q (q (w 0x3e7e65e877f20cd 0x3dea7dbc7bd0695 0x15c2324f7b80ae 0x1eac5f9906480af) (w 0x13e4351893712b6 0x3ffe33087630fd2 0x1a9a09ec41d0279 0x10ec56e501f8c12)) (q (w 0x2fcc6c48e5e95bb 0x1b244dd89c11386 0x410622086889cbf 0x4192821c7e9156d) (w 0x30d414589810f62 0x1fa43308d7b139e 0x19a40ff8936a0a7 0x13e42cc903aa0b7))) (q (q (w 0x1e1c1f3899ea0bf 0x2bec4cb89d11106 0x1cd44be8bf3071e 0x11ca1f3c8030ec6) (w 0x3ffa4e8c6d9197e 0x4940c14fff8b32 0x1ce439b83a0a0f3 0x41f66448c84a0f7)) (q (w 0x30de3f48c371a99 0x398283fc3e70d11 0x4206111815112ea 0x4192841c4f10f19) (w 0x30dc4e787b10516 0x11043b187e91a9a 0x421e0368186a10b 0x40ba844c05108c9)))) (q (q (q (w 0x93436c508b8c2a 0x1db441d424d8dba 0x183470c508d8cca 0x140e49685029c33) (w 0x1e2a496c3d11c1d 0x4246262908f8ed2 0x206a849c06908f9 0x353284ac8070722)) (q (w 0xaac3c250979006 0x187466a50998f16 0x426e30986a499ab 0x1e1284ec49d0f19) (w 0x2bec39d8819093a 0x427e4d88c531356 0x42861e983d11801 0x41c2851cd7f133d))) (q (q (w 0x190c7a650a58a56 0x22f41364f4d90a2 0x42a60919038a14f 0x1bda3a3cdab0e8d) (w 0x1d8c6a690ab8f56 0xb4c16b86f6a15b 0x42c62e48f52a15f 0x41e2859c4f90d35)) (q (w 0x10546585079845a 0x2d8e20a8b62a16b 0x21a285bc04d0b19 0x183c46650b9821e) (w 0x42f602188d0a177 0x37f620d8dfd0a99 0x18a646b89530c51 0x400426186071955)))))))) (q (q (q (q (q (q (q (w 0x1f9c5ab856f1a12 0x206a4a9c5950a56 0xeec7f550bf8e86 0x430640489a29fd7) (w 0x291a861c3710659 0x201c40d50c586ce 0x43263b18810a18f 0x432e10d82351471)) (q (w 0xf6a866c19503d5 0x2dd444d836f05ae 0x429424750cf9622 0x4346335866f1006) (w 0x42fa869c8f507b5 0x9fc49d50bf873a 0x48c1dc8ce284ff 0x105c21e8c44a1ab))) (q (q (w 0xeec428840ca1af 0x111c13383a0a1b3 0x22540018146a1b7 0x181c2508eb5050e) (w 0x435611690d48007 0x4376116823713b1 0x29b44fd90d5142d 0x318430b86050da2)) (q (w 0x2b6453a90c50fee 0x288a86fc1c30036 0x97c15c50e1a1aa 0xd4c0bf80ef0bc2) (w 0x3eec11685770306 0x43842b48a170246 0x1fdc45f813b13f6 0x37bc30290c50a7e)))) (q (q (q (w 0x437c53686150c2e 0x3be00d8ad914ea 0x37be4178c69080d 0x70c3fb80ef18c1) (w 0x37dc3998e0a81df 0x18846224df79066 0x276a310c10b0c1e 0x1e12622c2230472)) (q (w 0x29d2705c4c30996 0x104424750df8036 0x29d411d8e92a1c3 0x202c6e550e393f6) (w 0x132c404848e9b97 0x18a2872c841107e 0x26bc42088090996 0x435c44f90c0a1cf))) (q (q (w 0x3fc29584150822 0x42c0fe88aa913f 0x2362860c0d919a6 0x1ea441d90c30996) (w 0x75435147a98f5e 0x20fa861d0e50986 0x3ad2874c80b06de 0x3ad2861c6132186)) (q (w 0x20ec0a384cb112a 0x43ae021880b1b96 0xf6c10a8de10191 0x21bc44788f31162) (w 0x130c26681470d46 0x10c75a90c321ca 0x277a064d0eb0c26 0xa3210ac9fb201a))))) (q (q (q (q (w 0x85216acde105aa 0xa32054c0a91ee2 0x402c17a844d0de6 0x210416a8c010152) (w 0x437410a40a98d22 0xbd4063421593f6 0xf640ea81d91802 0x2364466890b0152)) (q (w 0x1a8a054c0430276 0x85405482030986 0x228c44a8191028e 0x29b487580c9110a) (w 0x742a68d950c26 0x2184009801f002e 0x3bc86080f501b2 0x15bc0218ad906ba))) (q (q (w 0x2da457a8b1512c6 0x4ec46088af110e 0x26d44d589a91366 0x437c34887f9117e) (w 0x15a43e8853f0fee 0x43142ca852b0fce 0x110446c86ca802f 0x1b2c4d140a9887a)) (q (w 0x285c1e08a6c818f 0x187c3068caa8193 0x2a5c3218a1a81df 0x2a2438b8a8083b3) (w 0x43842a64215951a 0x15bc00f90bc851b 0x26a45b48af50a9a 0x1f443fc88bf1356)))) (q (q (q (w 0xb562ca852b0fce 0xbd6208844321ad 0x4272266c2231421 0x42442f68629094a) (w 0x19c40a385748de7 0x1c24788910992 0x3fc087852b1ff2 0x5e3308016800f)) (q (w 0x31e41a8763018d 0x11f2310c0fd0c41 0x5a338c49d0026 0x364455401784fa) (w 0x269c0548f44910b 0x21842ba80dd0992 0x442430caf5110a 0xa1c4458ef501b2))) (q (q (w 0x437a443c01f091e 0x8a44fb4017802e 0x2882458cb4b140a 0x3bd2460c22d0476) (w 0xbbc2014de18276 0x279c85283a09e8b 0x1f4457d838d0b2a 0x33cc2bc88229ee3)) (q (w 0x36be40a8dae8af3 0x154a1d4c86b0751 0x85c517500d8c42 0x26ac57d8578a123) (w 0x32122bcc7350ff2 0x146c5e4509d96d2 0x3bd285ec8590642 0x8a45084b419682)))))) (q (q (q (q (q (w 0x2532860d0cb1442 0x95c1a98d0d070e 0x34365c98402929b 0x8845c550c3965e) (w 0x3f84407901c9717 0xc1c4a38b930576 0x40761dd90d9172a 0x53c05c8ffb03e5)) (q (w 0x296408389fa9ff7 0x27dc0838a2ca197 0x37a66f48feca1af 0x29da411c3991045) (w 0x1e324a6ca7f129a 0x29ea86cc2f90e72 0x1b442bc8c910e4a 0x3d400b8a47129a))) (q (q (w 0x15342078afb0386 0x1f9c3fc89ab16d2 0x25362ca87d10a56 0x40fa86ec08513c5) (w 0x41c531503f8bb6 0x110c2ba50e1940a 0x286c1118b48a1d7 0x1b2436e50ed9422)) (q (w 0x27d408689f8a1df 0x41c5034c87990e 0x25c04c875aa1e3 0x3a879c1cf1062) (w 0x6540c982a3013a 0x288204ec1cf0396 0x2762266cbe9099a 0x276a5f4c217043e)))) (q (q (q (w 0x43d65f48a110456 0x293a87bc36513f5 0x1cd437050f9a072 0x2242ed8184a1f7) (w 0xed418480caa1fb 0x24c0e481cf03ce 0x2761da809c8393 0x79e5c582171461)) (q (w 0x28ba184c3010de5 0x65468643b58452 0x1f0c12b90f29a1b 0x43ce1e3834d06a6) (w 0xb5287fc10f1109 0x14ac2a89001041a 0x40e216ac5950fa2 0x258c34f910183ea))) (q (q (w 0x1fe40e189b301ea 0x1f443fb85690a7e 0x440e34885950fce 0x8ac35184ff13c1) (w 0x4ec881510583ea 0xd6416a5103917e 0x26cc4b189ab16d2 0x1f9c2ca87d10ff2)) (q (w 0x441e27f89de85ab 0x43fc434820512a5 0x15bc02180d9021e 0x442629587e70b2a) (w 0x22fa69ccd3913f5 0x64c50f510b8276 0x46c096800ea21b 0x4446402891ca21f))))) (q (q (q (q (w 0x1fc4f58fbf001d 0x3a4f5c073010a 0x287c03f80730326 0x1c64648511382fe) (w 0xbd4806511594f6 0x16543e8852b087a 0x1c94291500d8c1e 0x8e44ec51178916)) (q (w 0x3f645505119845e 0x3b608180eca237 0x123a88ec017148d 0x36ac6848f050986) (w 0x19840b081050d46 0x258c33088bf13f6 0x26a457a8c571366 0x14ac3f387d10ff2))) (q (q (w 0x1c4c53c4f058b2a 0x29e409e8a76a23f 0x14ac4fd87130e3e 0x1b6a09ec5950fce) (w 0x2bd409e51218e66 0x16543e887f91352 0x315c0218a6f0fce 0x198445f89a915ea)) (q (w 0x154430385530942 0x26ac5b4852b1e0a 0x1f9c2ca87d10ff2 0x3c1c4fd413da23a) (w 0x198409e8547082e 0x154c25089a915ea 0x14ac78285510c0e 0x1f443fc89ab16d2)))) (q (q (q (w 0x2e6209ec7e70b2a 0x43cc12880a10f86 0x2b941a981cf069a 0x34043028f949733) (w 0x3c53d8a770326 0xee457290bd1e7e 0x1f4469c8a75145e 0x32ac434803701ea)) (q (w 0x3e4852866f0cd6 0x27ec07690c1020a 0x2da488e880315f6 0x16543e887f91356) (w 0x29b4339813d0fce 0x34042a590fa81db 0x3cfc1a98a07048a 0x282c0bd80f50fa2))) (q (q (w 0x28144fb88b1217a 0x26ac57d8af11006 0x1f9c2ca87d10ff2 0x28bc5ee8d0c82f7) (w 0xd4c0e582511a1b 0x181488e8a170772 0x26ac5b4852b0aa2 0x1f442ca87e70ff2)) (q (w 0x3c166c786732182 0x2f740f8804f03dd 0xa620f8ca2f1a1a 0x1bfc22e871308c6) (w 0x20f453c876104e6 0x3edc20183cf156e 0x7c41288313056a 0x28bc00790bd14f6))))))) (q (q (q (q (q (q (w 0x19643f3856914ea 0x4b41dc88030ce6 0x26a458a911d0236 0x1f442ca87e70ff2) (w 0x3c1450b86732182 0x3b60768d8f027a 0x94408dc1952185 0x4b61dc8f9506a6)) (q (w 0x72a076c0ed14d9 0x3b452c41958236 0x7c6071800e81db 0x100c25d831f0141) (w 0x46c5978195038e 0xed61da8a74832b 0x29fa22ec8512039 0x12ee53a84639d26))) (q (q (w 0x29d455bc45d14fd 0x3b4686c3b517bb 0x29b488e813d0ce6 0x3bc86740ed94b2) (w 0x5ec082886911e2 0x132c45f804301b2 0x15bc4018b151076 0x1f443fc89a915ea)) (q (w 0x5ee29587e70b2a 0x22fc0bd813f13f5 0x29d4860846282f7 0x23c609f88be88c7) (w 0x3d44fd810308c6 0x4474076813d02f6 0x268c37886ca82f7 0x43a486383711b5e)))) (q (q (q (w 0xdc64018b151076 0xbd44d186f1134d 0x1f441ed81430f52 0x236447982d70086) (w 0x15bc58a883b0996 0x14ac3f3859515ea 0x20ec26588d906e2 0x2bd458a85530ade)) (q (w 0x187c3068b6915f6 0x70c45f89ab1352 0x14ac401889b0ff2 0x118e2ca87e70fa2) (w 0x118c88e813d1a19 0x2efa09ec0ed02f6 0x27ea0bdc3bb168a 0x29b4076813d11e2))) (q (q (w 0x4b450b40ed94b2 0x29d451786050c46 0x19cc4098b4b129a 0x21c4146412d8cc2) (w 0x4b425d413d8c42 0x19843398b4b01ea 0x2a605489a2851b 0x363c0968123142d)) (q (w 0x44745a58bdd051a 0x4b6339866101da 0xa36039814f02fd 0x4f225dc14b2219) (w 0x29b209ec10b01fa 0x2cba096ca59025a 0x408420686f18626 0xebc5c98bc88f53))))) (q (q (q (q (w 0x23c642887a9077e 0x29d41168cd92205 0x4b4076911d0476 0x4ec8548a16929b) (w 0x1a4488188bf0c2e 0x2d163fb85690a7e 0xa461a982910805 0x110446c8c051325)) (q (w 0x2e744ec860d0a96 0xe1c1dc8d251622 0x21426582d70522 0x60c2b78b7500b6) (w 0x2bd458a8c7d02fe 0x26a44d9813b214a 0x1fe445f83cf1356 0x14ac401889b08c6))) (q (q (w 0x2d142ca87e70fa2 0x4474076812d129a 0x14fc88590f88523 0x2adc00b87f70ad2) (w 0x4b44a68b450522 0x29d2148d11d01da 0xa624c9cab7168a 0x2e4c55bc26f00e6)) (q (w 0x3d42318992968b 0x3b488e894d0522 0x3b652c8a6d025a 0x4b614c871904c5) (w 0x21c2148c41711c5 0x3b207cc0f9020a 0x3741964105a1ee 0xe3443f86d31346)))) (q (q (q (w 0x1f4400f854b050e 0x2d9a196c8d91006 0xf1c3218b99109a 0x118e3b5883c871b) (w 0x21fc20a90a10e8a 0x152c19689e71ee2 0x2c5457d87e70a56 0x165485288d9130e)) (q (w 0x29ba196c8030fa2 0x31d2471ca751692 0xe1c368881b0e1a 0x3c0088ae510c2) (w 0x285c53c828d0976 0x13340af8659145e 0x15d44718ef50886 0x19ac4018af515f6))) (q (q (w 0x21863308673099a 0x3640a380010221 0x1534302862310c2 0x2da44d4852b065a) (w 0x19bc3358673223a 0x22544458803214a 0x26ac082815f21a2 0x16543f380ed0ff2)) (q (w 0x1c1c53c40018fa2 0x11ac77a8c91065b 0x133447185950a56 0x27ac27e911490c3) (w 0x222e02d841508f6 0x43b451984bb001d 0x5fc03f80731116 0x4ec2b6903921fa)))))) (q (q (q (q (q (w 0x363c30284cd10c2 0x14fc00081c30aa6 0x2da43fb852b0ad2 0x31f44d48af51356) (w 0x16543e887f91366 0x19cc33086590fce 0x29fa000c105223a 0x6242f08a17071a)) (q (w 0x14fc235847d00b6 0x2da43fb852b0ad2 0x1fe44d98c7d1356 0x238c3f385950fa2) (w 0xe362668629093a 0x110c2ba803908f1 0x26cc63e89a915ea 0x28bc11188e28887))) (q (q (w 0x1884221847994ea 0x1fe4295854b071a 0x19843f385950fa2 0x4474337866b0ce6) (w 0x44522b6c001020a 0x268c23688351022 0x44406c80dd0aea 0x231444386cb1112)) (q (w 0x11ac208841511b2 0x26c462989a915ea 0x57c88e866f0cd6 0x153400f8001020a) (w 0x1fe44d58b690ada 0x16543e8852b0fce 0x19cc33084cd11c6 0x277a000d11d020a)))) (q (q (q (w 0x28bc88a8f6509fa 0x15d409d803908f6 0x2bd4235813d05ea 0x19cc4d98c7d1352) (w 0x41488e866f0cd6 0x26ac5b4856d0a9a 0x1f4429587e70ff2 0x11e400080fd0b2a)) (q (w 0x447408286730cc2 0x5fc6f08a788003 0x3efc007807f0e0e 0x28bc6488223051a) (w 0x11e4295846b14ea 0x2da429580010aa6 0x1fe44d48af51356 0x19843f385950fa2))) (q (q (w 0x688e81050ce6 0x9b200fc7ab133d 0x1eac37d899f07a6 0x29e42208fed0ec6) (w 0xdc38c8a7b0e0e 0x5c2358c91001e 0x45c4d48b1517e6 0x14ac07a8553024e)) (q (w 0x1f9c3fc89ab16d2 0x3b2206ec7d10b2a 0x3c11180890bb6 0x37453a8a2f14de) (w 0x154c25088d91176 0x3d408b81270386 0x26ac5b4852b0002 0x16543e880ed0ff2))))) (q (q (q (q (w 0x19ac33986610fce 0x6082911d0cde 0x133450d8b9d1fad 0x223c0778e148223) (w 0x200c44d814707a6 0x2c546fd89ab038a 0x2bd4295856f0086 0x16543e887f91352)) (q (w 0x1b8223cc8bf0fce 0xb5c36587710efe 0x17bc22a89a321ca 0x11f44618921091a) (w 0x2254437854d071a 0x4c00e888d1122 0x22ac0a384170216 0x31f44d58af116d2))) (q (q (w 0x2c546fd911d1366 0x11e42b784410086 0x14ac2a388bf01b2 0x1f443fc89a915ea) (w 0x40af87e70b2a 0x19c4873438d81da 0xa4409e854d11a2 0xe340b783d51012)) (q (w 0x31f458a89ab16d2 0x11e42b780431366 0x14ac2a388bf01b2 0x1f443fc89a915ea) (w 0x40af87e70b2a 0x2eac4f5413d81da 0x385c0a384fb02de 0x6140fa8013003a)))) (q (q (q (w 0x40e4468854b112a 0x3ccc16a8eb50bc2 0x14fc06c813d0d22 0x26ac57887f70ad2) (w 0x4ec4d98963162a 0x445f856f0086 0x151c235911d02be 0x1fe44d48af50a56)) (q (w 0x1f9c2ca87d101da 0x200c30680a8827b 0x2a63f387d10a56 0x5fc146807f001d) (w 0x22ac06b8a2f0446 0x439a1c6c15f0276 0x7141ea8143201a 0xe360218a75071a))) (q (q (w 0xe34348910116ad 0x154c250841708da 0x15a429f813d0386 0x2c544d58b690fee) (w 0x14ac2b789b312c6 0x1f443fc89a915ea 0x22fc09d87e70b2a 0x4f688e80ed0002)) (q (w 0x37450b90bb116d 0x48c4d48af50a8e 0x3d42a981c30942 0x1fe44d58b690a56) (w 0x3763e885950fce 0x4f21c6cf33142d 0x37688e80ed01ba 0x29ba09ec4cd11c5))))))))) (q (q (q (q (q (q (q (q (w 0x447423cca7521fa 0x445f80dd0276 0xe1c79f8a76891b 0x1b74062856d87e2) (w 0x64428087ab03ba 0x24bc768816f07aa 0x23344d381471146 0x254c261888f1d6a)) (q (w 0x152c0fa801d16ae 0x184c303903911a2 0x12343488f3305aa 0x1fdc2b4853f01b2) (w 0x2bc44da88af048e 0x37ec4d989631356 0x15bc021813b162a 0x1fe44d48af50a56))) (q (q (w 0x22fc3f385950fa2 0x44740af80ed0002 0x4ec23c401d81ba 0xfc15683f0818b) (w 0x1b24420876f0d4e 0x11e6136893a85ab 0xb52246c3d3106e 0x1b243db848d1d9e)) (q (w 0x2bc40a3800301c2 0x15b2001c6070942 0x210416a876f007e 0x269c0018ed107aa) (w 0x254c261888f1172 0x181c81c81f516ae 0x154c25080c50d22 0x15a429f801d0386)))) (q (q (q (w 0x26d412380170fee 0x2fcc4d58af116d2 0x2c546fd89b312c6 0x14ac2b780430276) (w 0x1f443fc89a915ea 0x445f87e70b2a 0x37488e815f01da 0x767ec8a6e8007)) (q (w 0xfe53a8a2f0446 0x446c6148e971531 0x27ba062c1870bb6 0x31411c89e30e4a) (w 0xfc417b8a7513d6 0x107476786a70736 0x132c0fd8871134e 0x202442090e721ca))) (q (q (w 0x5bc1ea81431002 0x91c2b4803f038a 0x4ec58a8dfb136a 0x2bd4295856f0086) (w 0x16543e887f91352 0x128430288bf0fce 0x48c0e18553071a 0x2da406e800301ea)) (q (w 0x44744d989631356 0x3b43fc852b0002 0x4143f385950fa2 0x353440486288003) (w 0x452c4003888e 0x27f41848a0a8003 0x11f40358851109a 0x127444086c1141e))))) (q (q (q (q (w 0x1c432821d0c3e 0x43c64390e121ae 0x154c08380ff021a 0x2da457a8c7d18a6) (w 0x26a44d989b10886 0x1f4429587f91356 0xcd400b85950fce 0x19cc33086590002)) (q (w 0x15a42f286050cd6 0xfe29f846b0fee 0x29b2062c70d14f5 0x1bcc18080dd91e2) (w 0x220453c806b018a 0x219477a8a7f08fa 0x43c87f861f093a 0x154c00380ff021a))) (q (q (w 0x2da457a8c7d18a6 0x26a44d989b10886 0x1f4429587f91356 0x400b85950fce) (w 0x29d4111815f0cd6 0x19cc01f8a2f0cc2 0x1f9c3e8852b1816 0x13340bf40078b2a)) (q (w 0x201fc0f5021a 0x3d4471406b86b2 0x1fe44d58b690aa6 0x31653a82230fa2) (w 0x314070c35f13f5 0x1f9c2958007145e 0x19cc33080010b2a 0x9aa003c017148e)))) (q (q (q (w 0xcac05440c58da6 0x3202054c41505ea 0x33da076c8590642 0x205c3c386fb059a) (w 0xd1406386cb0722 0xdc148832b1346 0x444c0908115001e 0x3b453d8d05049e)) (q (w 0x29b405485750276 0x5c20b841506b2 0x19cc51782230cb2 0x26d4472866114ea) (w 0x26a45f98af515f6 0x429446c89b118a6 0x22d4335866f1006 0x2da444e8a1721a2))) (q (q (w 0x1f9c3e887f91356 0x181429580010b2a 0x2c6a076c0070a96 0x238c7ec80e30242) (w 0x28bc11180ed14de 0x285c3308a750ce6 0x1fe44d58b69113a 0x42ca87e70fa2)) (q (w 0x31447140ed8a56 0xcec1c880f51346 0x2c440e1887f200e 0x2bec8528bf301da) (w 0x200c3fc89ab1352 0x16543f387d10a56 0x1c337866b0002 0x29d43398a2f0446)))))) (q (q (q (q (q (w 0x88c06e40078cc2 0x1c53f806b018b 0x19cc3308a2f14ea 0x3763b58786800f) (w 0x291c000800701c1 0x21a40774007802e 0x154c2a680ff021e 0x230400e8a7481db)) (q (w 0x206c3a1821513f6 0xf6c84b83a3027e 0xdc422683591802 0x2364054890311de) (w 0x18340778615119a 0x200c8528afb0276 0x132c07682d7113a 0x15bc0218b1516ea))) (q (q (w 0x16543f38b6915ea 0x311a00ec52b0fa2 0x401c87480ff021e 0xb5c00e8b110aa2) (w 0x2c542b78b750086 0x26a45b48afb15ea 0x226c3fc88bf1356 0x1f9c3e8852b1006)) (q (w 0x7600380010b2a 0x2a622084810add 0x3b6510835917c9 0x73c25e87810141) (w 0x21453680c91e9a 0x18140bf835900fe 0x3d40868a17045e 0x26ac09d8b690aa6)))) (q (q (q (w 0x1f4429587f9117e 0x1c00085950fce 0x40e2077c01d14fe 0x442407a8a6d045a) (w 0x2da457a89630aa6 0x26ac4d489b30276 0x185c3fc88bf142e 0x14fc0af80ef14ea)) (q (w 0x1f443fb852b0ad2 0x1c00085950fce 0x3d3a077c00101c2 0x2a8454e8a1b109e) (w 0x213c20241059502 0x51480680c8828f 0x28bc2b78def0286 0x2bd458a823b10a2))) (q (q (w 0x26a453680c516d2 0x1fe445f806b1356 0x16543f387d10a56 0x7453f8605000e) (w 0x84159800e842b 0x285c06480d7045a 0x181c30b856f05ea 0x29b453a85e115ea)) (q (w 0x1ac10a89a90276 0x14fc23587f9117e 0x1f443fb852b0ad2 0x181400385950fce) (w 0x8600e8a7f01de 0x1ae13688b91955 0x42b4364860f215e 0x29dc22380031d9e))))) (q (q (q (q (w 0x10c389871f14f2 0x2bd45f98b150ade 0x29ec3fc88bf1352 0x1f4429586910e4a) (w 0x1c00b85950fce 0x29bc07784a1003a 0x3d3c53d40038042 0x35e5368a7f1be6)) (q (w 0x429a077d11f14dd 0x3b3c8568eb505a6 0xd6406b80ef088e 0x2fcc58a856f0086) (w 0x22fc50b89a915ea 0xc53a86170ff2 0x1f9c3e8852b0042 0x1c00080170b2a))) (q (q (w 0xe00080e1003a 0x43943d781d71235 0x10442a3889f0522 0x3fe458a80ff0a9a) (w 0x1f9c57a856f0086 0x14ac2ca87d10aa2 0x4340769038803b 0x70c881813b01ea)) (q (w 0x1fdc2b4853f117e 0x8bc81f40218002 0x43fc00e8a6f0042 0x2bd450b856f0086) (w 0x4ec07a810d16d2 0x22fc0e189ab1352 0x27ec00387d10ff2 0x1654000800306be)))) (q (q (q (w 0x3d12000c52b0fce 0x291a001c78b079e 0x11ca000c0170002 0xc6c2044007893a) (w 0x7618383bc802f 0x60a010c2950311 0x1e2a06bc22f0bba 0x7f471a40ed9966)) (q (w 0x70e15883a881df 0x20641b781d785ae 0x18545738b75103a 0x185c72d42159006) (w 0x40f210ec52b1e66 0x177c7eb426b9092 0xb563c486888567 0x306a17acb211105))) (q (q (w 0xbde1cf862320fa 0xee45728bbd0329 0xc261099030832b 0x2dfa19dc7750f35) (w 0x32121b8cc8509f2 0x371a1c6c52b1682 0x10f478e43a380de 0x1d8c6bf43a991d6)) (q (w 0x11361e3899c8887 0x1172240c00114f9 0x8c4201448d8476 0x35c146827a897b) (w 0x20722a3c2230246 0x3cac2a3456da0fa 0x22922a3c5dd0446 0x8bc06b834f1dbe))))))) (q (q (q (q (q (q (w 0x35e2ee81230a8e 0x215c1c38fb70ffd 0xbdc3118a6d0ada 0x14ac2b480d7142e) (w 0x8206bc8030bba 0x151e2ee822f0246 0x285c31188791e01 0x29bc06b82450a8e)) (q (w 0x134206bc48114fe 0xb2c40288070e86 0xe1c1d8856d0df2 0x100a1d8c12306a6) (w 0xe1c1e781f50642 0x3bc434f8a7b14da 0x198482f82f70ada 0xbde30a852b1006))) (q (q (w 0x31d4268cca91a01 0x8522a3c6d114f6 0x1b243a1866119ba 0x1b7437087a50f56) (w 0x27340d483b1048a 0x1df47228913060a 0x25cc5ed89c50a8e 0x18542958c851272)) (q (w 0x85417b8a16842b 0x1854722895d139a 0x29fc5378c9114ea 0x29da06bc0d70da2) (w 0x35c24082158e3a 0x35c3eb8a7e81af 0x3a3a06bc4810e4e 0x8347ff42f78bba)))) (q (q (q (w 0x29d45368a7b0763 0x151e5378a1714f2 0xdc630b820d06e1 0x285c53a8a6d14f6) (w 0x1c442a3459594de 0xeec22687230bcb 0xd3c3de82f706a6 0x110416a85528c43)) (q (w 0x29bc53c8c9114f6 0x1af216ac7db0a56 0x124c25786c71f52 0x19c64b4882b0922) (w 0x1c8c17b87ef05a9 0x5e41978af88d97 0xeec75f884b0696 0x179622687230bca))) (q (q (w 0x3edc1dd87230a8d 0x1b2c22685e50fde 0x151e53b862101ea 0x110436e8cbf1979) (w 0x13e407d87db0d92 0x29bc6488a7514f6 0x2d9a2f2c72305ee 0x18863ed8b8d17a6)) (q (w 0x3ccc365cb6b1909 0x14ac5138a8d0c2e 0x3bac4cc90d88da7 0x417a379c96f15e2) (w 0x179237ccc8516d6 0x120406b8547048a 0x2fcc52886548ee3 0x327c36e810b12de))))) (q (q (q (q (w 0x29e450b86c91e22 0x9f420a87db0a56 0x12043f787e1048a 0x25fc62482cb078e) (w 0x151c3b88a6f01ae 0x29e23b8c48101ae 0x1fbc3ed852b1e22 0x1dc407a85e514de)) (q (w 0x120406b8547048a 0x1c9c240871d14ee 0x164c53740d78902 0x29b483f8a7a8a8f) (w 0x151a2f2ca7f14f2 0x120406b85478e4e 0x29e422085e481af 0xb5469c83b914de))) (q (q (w 0x3d416a45e586a6 0x35c24087230bca 0x1796240871114ee 0x414a3b8c7db1e41) (w 0x29d453d8a790ec6 0x43aa3c0ca7f14de 0x123c2a980f90282 0x25dc57a88eb17b6)) (q (w 0x1b8430f860d12de 0x31d453d88790fd6 0x1f6c2958a7f13f6 0x377c06e4141882a) (w 0x91406b81408f13 0x1c8c53b8a6f0bca 0xf1c31041418902 0x205e07a8d390bcb)))) (q (q (q (w 0x24e45f98cc91f3d 0x205c3b885531266 0x1b24220872314f6 0x21243888a790fda) (w 0x205e20a87db0a56 0x3ffc054816505a9 0x1c8c53d80fb0dde 0x205c53a87eb0cc2)) (q (w 0x120420a852b13f6 0x29dc537814101ae 0x25fa0a0c4810e3a 0x205e07a8d390772) (w 0xd341a9832f1709 0xe8e18a83a2906b 0x3a9241bc1ff1d59 0x1c9c0a048618e76))) (q (q (w 0x165c4fd41418902 0x153206bc0d70282 0x1eac68841419b16 0x1f5c2a6814117b6) (w 0x198c41b48658e6a 0x21be3d58b4e906f 0x21e63ed8dff0a99 0x220650a83c114b5)) (q (w 0x3df206bc0d714b1 0x2c947e948878c86 0x179609185e49113 0x502445c5f50c9d) (w 0x18fc24b4141882a 0x1d54597488d8c5e 0x4132447c82d080e 0x3bd464f894116d2)))))) (q (q (q (q (q (w 0x10542c987df0a56 0xcf436e48918d92 0x2da457887b70aa6 0x2714411433d8fbe) (w 0x1f7c44e862317b6 0x5bc348813c8dbb 0x1b7407a834102b6 0x26ec58a852b0e6a)) (q (w 0x63a09ec3991106 0x269c1948373000a 0xbcc1f5876319ee 0x13943c6878505f2) (w 0x196446b86bf1142 0x14ac2ba8ae91c16 0x4440398c2a800b 0x4ec0c389750306))) (q (q (w 0x1a440e284cd000a 0x14ac06b86dd0732 0x154c302860d082a 0x1f7c09e8b831886) (w 0x271c29587350bba 0x2ddc4dd8b1515ea 0x220c4e18c531382 0x372002c0d70732)) (q (w 0x1453d40dd85e6 0xd5c50540059006 0x147fa80d68223 0x120453f87eb10a6) (w 0x4f6240854714ee 0x4f40adc71d14f9 0x84c280413d8002 0x306c6328ae8831f)))) (q (q (q (w 0x285a194c6150cc2 0x21da1a0ca6f1a36 0x306c02189c121fe 0x1f7c29583e9007a) (w 0x32f21b9c6150732 0xdcc19443e99226 0xe82194c3990fbe 0x43410e437385b2)) (q (w 0x14ac77645018fbe 0xc1457b8ae88aeb 0x3fe44348eb511c2 0xc1630980ff021e) (w 0x14ac20a8b551301 0x1ede09e8a748dbb 0x1fac06b83570651 0x29d23dbca7f0f6e))) (q (q (w 0x4f43db88238b22 0x29d442b8a6c827b 0x214e09e87b78902 0x27f443bc335192d) (w 0x187c30683a0912b 0x227e1c38d40913b 0x274c450c81d15ce 0x7d44a08c6715f6)) (q (w 0x216c7568ae90642 0x14ac3f588030cc2 0x185454786910fbe 0x105443248ab95ae) (w 0x35c09d88aa90cb 0x22ae4298001027a 0x2f6c58a89c51141 0x40e407a85511266))))) (q (q (q (q (w 0x200c29585690a7e 0x8b475c8a289143 0x198419088a103ea 0x185434887df10b6) (w 0x214c06b8a0d15ae 0x22ac000813d151e 0xe1c0fa84029143 0xc8440e8e3d079e)) (q (w 0x216c401866115ce 0x24cc58a8a8f0d22 0x2f6c4e28b6912ba 0x2b5c30a81070aa2) (w 0x35c45087df0a56 0x1fac4298001027a 0x22ae09e8a6c9143 0x200c6bd877f1031))) (q (q (w 0x25046338afb13a6 0x437245acae9051e 0x243a45fc17f1a0e 0x335c7f889370ed2) (w 0x28cc05e8203028a 0x18542958d07117e 0x1dfc62148c39006 0x185429588031af6)) (q (w 0x2da458a895d0d36 0x22d2468c5511266 0x1f7c09d86150cc2 0x2284455885514f6) (w 0x22fa45ac0d710a6 0x3d40fa84f909fe 0x14ac48f8ead051e 0x1c0c53b428f8c2a)))) (q (q (q (w 0x11ac4328781117f 0x1e0630a86910a56 0x234630a852b11a1 0x235e08680f50681) (w 0x235c461822d142d 0x3d407f810d021e 0x1f7c147878111a2 0x22ac42a80d70cc2)) (q (w 0x22d44fd88531142 0x2284455885514f6 0x1eac495428f94fe 0x421422089810f03) (w 0x234245ac7630cc2 0x13fc35248c38cc2 0x230c53d48d1841e 0xa3c53f81070fbe))) (q (q (w 0x214c06b88ab10aa 0x425a147c7eb1142 0x16443db48539aa2 0x1b6209ec13d051e) (w 0x1054448838d102a 0x250457887df0d92 0x247a147c52b1dea 0x2dac34d47b78276)) (q (w 0x145436348a18aa2 0x1a6c3b08efc9157 0x200c3308d7b1032 0x23861ab8a8091af) (w 0x29da471c7230901 0x1fac240871d000a 0x1fb453c400593f6 0x238c0028a6c91df)))))))) (q (q (q (q (q (w 0x1606b887714fe 0x35c477832914e9 0x35c1ab84810e22 0x1653f8a6d000a) (w 0x61c07a805b1981 0x27ec2ee823b1eba 0x110420a87df0a56 0x3ec3f6828f0276)) (q (w 0x92c1d0428f94ea 0x41478b608653 0xa3e240800501ae 0x235a471c61510c9) (w 0x25745ed89c50642 0x32144998b1516d2 0x29ec29587df0c2a 0x238c002813d01ae))) (q (q (w 0x12045af852b051e 0x4f607d8480800b 0x1b443648c750ee1 0x4f4083852b082a) (w 0x35c00284810e46 0x4f65af8480800b 0x29fc2408215000a 0x142c9813c800b)) (q (w 0xa3e4648ece800b 0x34a46bc4ff0f15 0x198456148f18166 0xd12487ca8f10a2) (w 0x246e3ef8bd50f66 0xc1423e803b08e5 0x248619f803c860b 0xefc1d78b2f146d)))) (q (q (q (w 0x3b3a495c2210f52 0xc1c15d492f87aa 0x28124a6cc150782 0x212453a495386ae) (w 0x19844c3c0050902 0x26761098c829327 0x2c7482f86050391 0x21410f8f650682)) (q (w 0x277c4fd8a17145e 0xcfc01e8a7b133a 0x261c0028481108e 0x256c06b810d01ea) (w 0x1fac4c98ae915ea 0x417c2a58304867f 0x44146838a8109f2 0xcfc4fe8a8d1432))) (q (q (w 0x251457a8cc912b6 0x1204423884b15d2 0x1fac4c98987000a 0xc1606b810d01ea) (w 0x3d45178f6513bd 0x2bd44ad899d0276 0x1fac87f80430ade 0x29ec49090cb0a56)) (q (w 0x142408847066a 0xc1406b8993130e 0x14240884b14da 0x146638480860b) (w 0x21042758372867f 0x3bbc6e5839503be 0x1fac102803d07aa 0x2c7409081c88683))))) (q (q (q (q (w 0x1c0c53c41c9810a 0x29bc64888b506e7 0x277c5f481c90566 0xd044fd8a17145e) (w 0x14240833f133a 0x181c30986170c0a 0x25244578987123e 0x319c4e98af512b6)) (q (w 0x2ba44a08b690aa6 0x1f7c29587eb1326 0x212c536830501ae 0x37219fc0050902) (w 0x21c4465841d1aea 0x154c3518d5709d6 0x3bac499895b132e 0x36b41ca83890c26))) (q (q (w 0xf540a281430536 0x1f7c2958205007a 0x261c002881301ae 0x267206ec7eb1326) (w 0xa6e27f830101da 0xacc53788b501f5 0x27ec50b8a2f042e 0x14ac2808a7b01ba)) (q (w 0x14240884701ae 0x4ec18287eb130e 0x12044258a6d067e 0x37606b8357000a) (w 0x120406e8cfb0009 0xace780848081bb 0x43844fa888713ed 0x15342788628860b)))) (q (q (q (w 0xcfe499891108e6 0x139453a85dd0d89 0x410419f84111022 0x34c44a28997071e) (w 0x204c3ef852b1dea 0x1334335866f0cb2 0x1d8c06b810d0ce6 0x1c4453c84410566)) (q (w 0x14240866101ba 0x27a41808942867f 0xfc01c85dd010a 0xcfc09d88850306) (w 0x1204266871114f2 0x43c086810701ea 0xacc339866101ae 0xe606b83352196))) (q (q (w 0x133454b81d90d81 0xe459c83050e4e 0x432c86610ce6 0x3742408005066a) (w 0x1606b810d020e 0x110461b87810add 0x3ec01cc7eb0ec6 0xacc00284810a56)) (w 0x16240872714de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,911182206521532697968395288639),(2,6235395861515497644053),(3,99135348699156405608300612),(11,77380144655278989490208928),(13,1843241),(14,869298643810984093),(15,1720437186975522878),(16,7969754638899999875220),(20,66800826099900788803485832),(24,108312298430598),(28,34155954856779207676674121),(30,436884902009806879),(43,1035941177416278183),(44,8265100717857529208985),(53,27203708975703518253211654),(62,62871559003799854209179781),(70,47189460025189667374672626098035130385),(72,136351522816152),(78,626464157218668824716580651142),(81,711654512695975969),(84,2393579377291993678121415815495688),(94,1080973868241920017),(95,549707643026093256057979797638),(98,9335065904132595589184),(99,68629589668065069503092998497706328114),(100,139100905013276),(102,37783285803521946683949104),(107,92914571714612),(109,1121515609998917656),(110,1157518018873057365),(112,10201538613),(114,1139534415213011140),(118,1589832798251384880),(119,309520072249196622818757042205),(120,116010960257179),(123,2515249074903823188992562502352900),(124,1842018978516606982),(125,16711491686),(128,954848886466486293),(130,495227098475293022528681279516),(132,4169428086951623770150),(136,1080947480969355317),(137,2140029502325107515398),(141,477901681024119831346986328219),(150,596741507091464576815783280772),(155,626473226044032464684051505287),(158,92914571714632),(160,2353026939601072332804643028090953),(163,9335137974922853712048),(164,1139547611433017559),(173,15369314424),(177,160632552960248328125008472478079298830361),(183,1720442133703827487),(186,9445746396616225054880),(189,9445872497404247711892),(197,23576857594774246954082331),(199,6815166954715201037145109479039009),(202,58337349278956849164689556),(214,34156213124710336087703600),(215,13577312605487772540976),(217,8302021240249378193558),(218,9445818439364976574623),(220,837758051981418645),(222,435803256654214220941869826184),(225,32945590042491546430193692),(226,1720443782971269151),(228,5131994374424177737559942561456273),(235,274855634311405921422960656412),(243,5940558740992907526172),(248,83023128215684),(266,16711491684),(270,287231408812352695408152256532),(291,3547457),(294,7221260810945512785523048309915652),(309,9335178538108174434461),(315,114852565098911130903347229),(317,716156463525970052),(319,886400735498758530894773166117),(320,138548934615101),(322,9298194926832661831741),(323,30226466255621554296102916),(325,3449191),(326,6235720160275651002503),(327,1616854395545960510),(328,27203967239142594794635270),(333,34156213124710337094361105),(342,13134604253569890099245),(343,37480832969667857997201445),(345,92916249452629),(346,124807187701924),(348,905307647540011140),(349,9445872497403912134830),(350,1785050137593111554417577196421128),(362,4868347826210623047249087399895060),(367,1481750805778169944),(370,1657386790648406055),(371,85770296369245),(378,13614260143428863828028),(379,1139547611433017497),(381,111225787599526599590420497),(388,106389051208817216156344337),(397,132504104681649),(404,250091091644622525645818544165),(406,15369314406),(413,77380144848943670346776751),(414,69288484026444763643155880793652887605),(438,14631403599),(440,2292162378420272540184352588832797),(441,16711983206),(444,15301812341),(445,8523409192380991725769),(448,1108009767241474203),(454,255046176864330880180107681814),(455,3481959),(464,3320765255823988736044),(465,52292277418492987725455495),(468,34155401422927400415076360),(470,1153027618150523025),(472,34155954870289455863308317),(474,106113677393950),(478,106115557081245),(481,1032479775975951629076266516540),(484,139103053660317),(486,1135011022027219100),(499,13245325257006199382081),(500,125732011878587825320960070),(510,14362288247),(527,9445746381770133455005),(532,7969898751339095335045),(545,13208422764408975712326),(550,1139510222534189209),(554,1720439936224288855),(558,9335065917328211648672),(560,1720437186371412047),(561,14093861976347406483503),(568,77378373754336014173970577),(570,1031423832416747653),(572,7261830582517768241628823444324358),(576,16643711061),(582,9335065917328211648665),(583,224306412503116),(589,1153060606586691772),(595,633901773380077451713015414940),(596,126035128835749417312296977),(605,549711874266461908909560070291),(606,7121298999746992775313),(616,7708197100478817968404084290191428),(617,129661352860747545828704270),(620,609134207144267343705889005718),(633,1080990366486618164),(641,33853465129440271045066768),(646,141302345244792),(653,9445818439364506919072),(658,1080987069898621072),(659,123160269340830),(665,8052963399303364421297108674592772),(675,1121489221921202261),(676,1117009261793714201),(679,12544200349672429617172),(682,10201079849),(683,2352999702199755993894608833871892),(684,9297861653862831333392),(694,20771662175343573903664473109309235260),(696,12617996333166656798742),(698,2089338282383977228402261456756809),(699,869294245831483545),(700,30076785510776646253013871270763921496),(706,999917878962077846),(709,1013428127551529110),(714,4868332962467375985183331432702034),(739,140754200223945),(748,9335065929974743187604),(754,42540427762928782010425216793840336964),(760,102762974739760578751537172),(761,126941712488478997090025498),(763,2454463750954141640928243824713757),(768,67103352950436192794558599),(784,42540427780267195930870787680380796996),(792,77379554476576516559077533),(808,1135030266232471708),(810,13208332683068834390054),(811,299617157098822182934153920544),(819,106389051190798420002734111),(824,42540427933789595410134828272081092761),(829,2535603292888287801877792377241620),(832,77379554463060768935116959),(835,1008928926440472731),(836,1612350795918647366),(838,8412688192242479177875),(851,4095641104608263618604),(854,74357239909522245437104278),(857,279805582186631672750512930848),(858,9445872482560035258516),(865,3088753),(869,106691430237673463931879497),(873,39880734482462523214502665503610937417),(878,19275895277163664134315589687122141204),(879,77379554481079565961142425),(888,869299743322611871),(889,32611071180736897927665397035607406883042897698878),(892,2292162378420420127650490731872329),(894,1693478812338012248),(931,479138177930515798609710892115968888504352),(952,267425577478545610713900548116),(961,13909394535610311344207),(964,115465993126339369723854895),(971,9335065929974877429893),(980,77378373745318368485040281),(987,3062936039062990754850564668563476),(1018,1589896020908490840),(1021,1130533264211607716),(1032,7464233777429770628539699872514124),(1035,9113560866656604561429),(1039,1711436585126035516),(1040,77380144799408473029337248),(1041,123151275712597),(1050,846776247426293908),(1051,2393564521407059343750799619727382),(1056,210014103650366),(1057,194071185047614),(1058,9298185943824139460677),(1065,1607853794032148574),(1072,37783101318059662709833774),(1073,302093036476403157884106948640),(1074,309519165702405864438230564937),(1075,1153060609606516845),(1076,218254266122244),(1077,213858904293420),(1078,222652312633348),(1079,59153140836046250494941566485804728356),(1080,224851335888900),(1081,13134604257418382303300),(1082,841834289141892124979079913492),(1083,12885336089),(1084,484618587878160562652740293350855581253700),(1085,93394131665628081068408852),(1086,299617157098822184033598455830),(1087,1711436585663037532),(1088,9334903780586948034588),(1089,14020088513050473963580),(1092,7969957318475283374213),(1093,8265145769249046364316),(1094,139103322218702),(1095,633901773896608793328585277599),(1096,2474746156628341630705933153116182),(1097,1153060608666992819),(1098,105563317338165),(1100,139101174472878),(1101,563016480183746622),(1102,37782363340203724858834988),(1103,869291495843684413),(1104,2352999702804366491168061698736148),(1105,3350811),(1106,7896021713497137275014),(1107,9076838540034976899143),(1108,3547421),(1109,77380144799410672119685280),(1110,279805581965306777060258226184),(1111,3547423),(1112,869283245211238424),(1114,292188005226220034882752102473),(1116,3252519),(1118,3350823),(1119,16711999588),(1120,869283249036984348),(1121,309520072839514951177411928084),(1122,213861052039244),(1123,217707194990636),(1124,3137895),(1125,224854020571180),(1126,216060075294796),(1128,106389641527147773028409361),(1130,3350833),(1131,13577312605487772336145),(1132,222657145061452),(1133,191870819483724),(1134,307037240588872628475169177628),(1135,35062427851553545898213396),(1136,900825483422638105),(1137,309519165702428382436367417417),(1138,3547445),(1139,3252537),(1140,3350841),(1141,15237519560026333241417),(1142,125357748953229),(1143,15436013655),(1144,62871780364728738858016904),(1146,3350847),(1147,3579060210201176481821),(1151,8117526769666905809044),(1152,1720443782971244575),(1153,3252551),(1155,125355601207437),(1158,990909029500002437),(1159,77682819079699906169593920),(1162,34156139297190099395354641),(1163,7969952822025031950489),(1164,309521886338996906152921006128),(1165,51177326578992369538975435597315080212),(1166,126035018123768025208995866),(1169,12617969311018800898073),(1170,3318097),(1171,4612194981816908087334),(1172,77380587593325485431103688),(1173,9445872482559229943961),(1174,1720439936224075835),(1175,14093821435703147896863),(1176,36876591366745133018521631),(1178,7969952822021810364549),(1179,302091525540503080380547072032),(1181,13208400242012121243686),(1183,99517749108884),(1187,1153060604975915181),(1189,4422080338314117699579800034803847),(1190,77380587498735596450586777),(1191,13134568224770857803817),(1193,1008889885857685557),(1195,192970331111500),(1196,1134992872366907445),(1201,3514721),(1202,564565947324798962360032346260),(1204,77380587633869427754893516),(1205,633901773527669425848832401556),(1206,1031423831812767891),(1208,1720439935486115902),(1209,3481957),(1210,972865490711134341),(1213,968391031027835033),(1215,135802303979668),(1216,103366958043230825345597513),(1218,7969952814327443906713),(1221,7969952809929397239961),(1222,14610325770565971460142),(1223,959350843269857414),(1224,117108257235078),(1226,33854018585804027250196524),(1231,1720442135448969278),(1233,124826092412252981700476978),(1234,125358553636981),(1238,16644571177),(1239,1720442135985766462),(1243,12080586817),(1244,959366238378991749),(1246,7969952817076222886035),(1247,138553766912117),(1252,77681785940487368946647176),(1253,77380144799411771899838671),(1256,2353026939601072314785845666693188),(1289,9334921799940239065116),(1295,4503239673990855957787666187206804),(1318,74357461301979076927676551),(1320,59485346390753484682204906975591047172),(1361,972865490711109768),(1369,2454463750954141640927145319727121),(1371,6494042136800291659911),(1373,7969952816526467080339),(1388,11275280449),(1389,954873080286290009),(1390,99139259521501017833545753),(1391,999917878961823879),(1392,689131017068421254),(1393,84122438606985),(1395,1720443785051881534),(1397,7708157486397560813708492415868996),(1398,210013029818430),(1399,110511187443849),(1400,3416421),(1401,287236245327382477558554165316),(1402,3383639),(1405,3416445),(1406,3121505),(1407,2535603292888878138225496202870864),(1408,2535603292888878138225496202870816),(1409,2454463750953551304580541140172829),(1410,999917878961578119),(1411,9150485846462082768921),(1412,125356406153333),(1413,16711983216),(1414,123710025072799),(1415,42540427933789595742189732397735125202),(1416,563016480049528892),(1417,99516071190662),(1418,3383679),(1419,3137917),(1420,16643530793),(1422,87421443301508),(1423,7859258841835083341957),(1425,309521886338996907253506474064),(1426,117658348609669),(1427,1157564209166024768),(1428,1153060609405583580),(1429,9445602264932722991264),(1430,9113664467040757555333),(1431,106115691282591),(1432,7969862721992052097160),(1433,13208400242012121243718),(1434,977365239832674376),(1435,977347095474798616),(1437,1724945185656176728),(1438,8117540287063797440665),(1439,1153027619626934417),(1441,1153027620096696465),(1442,58337533773424132162265223),(1443,4169459608299785142320),(1444,8301940149613870915732),(1445,869283249036984350),(1446,65287639638491247896166430),(1447,59152998851747757809397008875869552676),(1448,3137889),(1449,14130642861308324216864),(1450,103669669072943054303297556),(1452,64987179143083960426365063),(1453,2454463750954141690464541191045137),(1454,255046176938117856474140295190),(1455,16711491656),(1457,107598678045237394344058916),(1458,8053653544),(1460,3416405),(1462,2393564522011669832017055712854048),(1463,616563660990074482535658275016),(1464,15827743316089871400992),(1465,14130642861308592652320),(1466,1720443785052012638),(1467,3449173),(1468,115465033841591145481297942),(1469,990909030103941189),(1470,105564391800896),(1472,8302007727800893153481),(1475,8191327264457543114887),(1476,119307279958088),(1477,869283249036443676),(1479,7969961830871137984659),(1480,689132662241525788),(1481,106115355779241),(1482,9445818439364976648352),(1483,115465033841587846878847001),(1484,5132043907440586469611377580548244),(1485,77380144799410671112683673),(1487,7379386762146062336052),(1488,1724940787072729168),(1489,3023207),(1490,1080990368634101844),(1491,84122639433780),(1492,9150274193224595308596),(1493,13134635787013820284964),(1494,9445872508951536042172),(1495,36573585103549984395231254),(1496,9445705853218019000392),(1497,103366241001619),(1498,117110606307475),(1499,117110136283270),(1500,9445818439365111021737),(1501,968384434159108228),(1503,9445872513898734166197),(1504,990910129817165977),(1505,1153060607526084765),(1506,140754200223957),(1507,9335025395928627650713),(1508,9445746381770133438623),(1509,9445872508950931939516),(1510,9335174030109158318237),(1511,977365239832690760),(1512,846786653983331405525146026057),(1513,2924885),(1514,2353009607533459006359851300585492),(1515,954862087519248519),(1516,1139546507558756505),(1519,9297843613625530097688),(1520,6641553030194527731764),(1521,7822144650911939199040),(1523,9335178524913900683425),(1525,3449209),(1526,4464557972784060899348),(1527,1013431426489106636),(1528,279804977834523939713378205728),(1529,3383655),(1530,1720439935150547006),(1531,1612398075589746789),(1532,1139534415481462938),(1533,64987179071021967939264551),(1534,77380587521269540660576461),(1535,1589837746590695486),(1536,222105241501740),(1537,7969961824275477561497),(1538,99136086568917154631131144),(1539,8043753310768959438996),(1540,4612077878329112698909),(1542,4612122915973311488029),(1543,968358042658717828),(1544,118207768879236),(1545,7969862734086948462728),(1546,9445872482559699689625),(1547,4612231004565740871740),(1548,1711436584387518493),(1549,1711436585662906428),(1550,106389051217826614903808017),(1551,1711436585663037500),(1552,9298113886230101631065),(1553,12581242474749963731004),(1554,116561655111769),(1555,7822320290747717984280),(1558,86321931657350),(1559,7969714102104837128325),(1560,16643432489),(1561,10200981545),(1562,3449175),(1563,302091525540489566283062984774),(1564,3449161),(1565,240188780772721987431166410760),(1566,240188176162202194881391362056),(1567,240188780625112002195978715144),(1568,106690950568276104610914321),(1569,309521886043754414385807376404),(1570,1013398437112299536),(1571,2140029502323630850052),(1572,139100905971886),(1573,15827743316089602965536),(1574,14130768977492932526140),(1575,13023964333070359429180),(1576,2535603292888472287334577115463712),(1577,3481969),(1578,36574286151890077655572502),(1579,12618009843965539008582),(1580,2793801),(1581,1139531116677685405),(1582,106389641527147772021833753),(1583,126034501646459158531842116),(1584,16644472873),(1585,14130642861308592717904),(1587,3514711),(1588,1720513059183575134),(1589,9335160511064878760114),(1590,102762273731957281459183645),(1591,2535588435190149223542019976560672),(1592,279805581928377254618262143007),(1593,8412616123095850721344),(1594,131956697178221),(1595,7047444454062500708488),(1596,2535603292888472296343975930331168),(1597,12654903335411828588576),(1598,3514697),(1599,3547417),(1600,1153027619291390109),(1602,102762421323925919114084425),(1603,810733705034899477),(1604,3121493),(1605,7708157486397560741648699153154068),(1606,117658348167263),(1607,8412616116498780954676),(1608,125357748035653),(1609,114852565098911131373248581),(1610,125905154768936),(1612,99517815898244),(1613,1040433780048076967),(1614,7748358370275519288229152630349873),(1616,1026930671908069381),(1617,240188176162202194881257144328),(1618,99136086609457797950652484),(1619,103366241173637),(1621,217709342736460),(1622,106115557138606),(1623,1139516821416157327),(1624,1032498818955705305665744052292),(1625,3023201),(1626,279807093454708266964170965024),(1627,13023797676791516676164),(1628,240188176162202194881391656992),(1629,1026924081684324520),(1630,99135643847065983477424198),(1633,12885237785),(1634,12886278169),(1636,3481929),(1637,77380587534764394274947232),(1638,900799097895395409),(1639,136904298913985),(1640,841834289141892124979080306756),(1641,106389936675054051691593757),(1642,106390084249006641569308697),(1643,29319845722928921512034336),(1644,85768417288277),(1645,86867257270295),(1647,954849988931477588),(1648,1157564209166614553),(1649,564567155771003225575670390932),(1650,117112149426308),(1651,887312492832915590),(1652,9076770979996205498463),(1653,66497856775239681491239059),(1654,62870636653085369849487502),(1655,240188780625143531241661005846),(1656,39881383643390443131807643919503704200),(1657,15385147566807594008612),(1658,4868332964281059952614886513688712),(1659,3505273228957730586668),(1660,11274821685),(1661,141304224751680),(1662,7969709596305985249416),(1663,3136320334185749331972),(1664,114852565098911132782731356),(1665,9076811516241478590614),(1666,114852565098911132782338093),(1668,12986944728738331992096),(1669,96718234826099057001496593),(1671,102762421323924269040902169),(1673,4612194984565821653040),(1674,8301994206003068993669),(1675,972895731307806868),(1676,99136086609457797950636040),(1678,35062427820024499074736153),(1679,13134824938198170091588),(1680,1080994217999302821),(1681,1026918033095172228),(1683,108313439436965),(1684,7969808689242353901701),(1685,633901773527669423647929819301),(1686,77380587620358628872519861),(1687,13208400242012121096262),(1688,124825649622825824359596054),(1689,9076766473646993752159),(1690,9445602264933125587089),(1691,77380587534779238151790760),(1692,85772108210197),(1693,99136086568917154765414417),(1694,841837009925958029095454613524),(1695,106115355779217),(1697,77380587633863377756266674),(1698,77380587629359780008001717),(1699,1135037413527888044),(1700,37782178872765186920652820),(1701,62870636662092569238446216),(1702,1720442135448969310),(1703,99135717634043377827258436),(1705,68009936571621333592703129),(1706,1153058410315129045),(1707,1837530776884428881),(1708,12581075819022487420936),(1709,1607847196761096240),(1710,131404458836126),(1711,3121509),(1712,75564874335441879278280861),(1713,74357239914028594649227462),(1714,881516070392496665598707925012),(1715,9261373529272213880982),(1716,7932901679850289528979),(1717,968373436358566035),(1718,1062975421308764229),(1719,102762421305909871135719444),(1720,108203214796074095171149862),(1721,106115355779088),(1722,37480722248671019093557292),(1723,1843368),(1724,103366240837765),(1725,1720443784515035223),(1726,1657386792527913008),(1728,77380587521266241387438240),(1729,103366240018453),(1730,309517654471344368206515503124),(1731,309520676712115439533501693984),(1732,3449189),(1734,7969898762884168753285),(1736,109959283679319),(1737,35666890756857810613944352),(1738,102762974748767778006278212),(1739,77380587521266241387331744),(1740,9445872513900143747260),(1741,1031427680908976276),(1742,105015844151461),(1743,85770296336469),(1744,77380144848943669407244448),(1745,37783212016548400020979760),(1746,99135164195684672134782993),(1747,12986944727089064181789),(1748,1153027618216861757),(1749,12986944727089064615968),(1752,1153060607593251003),(1753,887303695062114436),(1754,1026932878649893029),(1755,65289669037080275546341511),(1756,8117540287063797440669),(1757,9335025395928628043977),(1758,8117540287063797440645),(1759,122609976574111),(1760,99135643833552435346219033),(1761,1657454962584436816),(1762,11732683208822041722910),(1764,106389641527145573804253216),(1765,1720439935150284831),(1766,13134644792563942072388),(1767,1711436585461653564),(1768,4624934147632914851794182187778205),(1769,990910129817329812),(1770,8117535783463566090397),(1771,7969961827575153287318),(1772,14020088509750529458235),(1773,14020088509750529450013),(1774,1711436585461653596),(1775,1720442135784071215),(1777,9445818463005818880111),(1778,7969961830870668173448),(1779,1139542110049312935),(1780,886453928529969478109954899991),(1781,13208400238163695902767),(1782,7261974183562067068803485467795488),(1783,7748514370367727743964418759639134),(1784,13134604257418516668484),(1785,141295566585920),(1786,9335137999112310874271),(1787,59155838735751448907120173001361629252),(1788,77380587498735597255950484),(1790,7221379653189284182040435957055565),(1792,945892579987693649463685537824),(1793,114861087508179586625601596),(1794,76473450488747290592059524),(1795,12986944727638819995679),(1796,13208413752811003355174),(1797,1657386792527716423),(1798,106114751266832),(1799,1720439936224051259),(1800,623989487689483388551901184148),(1801,33853944789827131569438764),(1803,240188780625112002195844497416),(1804,102763306875729497698246724),(1805,7932820615056929751176),(1806,99135643847059385736036357),(1807,9445818447610508075117),(1808,14056941461103860006980),(1809,4612235513113841639501),(1810,15089787958355189424134),(1811,1153027619290603581),(1812,68916741670855888258367620),(1813,37783285731459402226376733),(1814,9445872508951535780027),(1815,77380587633869974691815598),(1816,609133602681357536391301628050),(1817,309520072249205632218914324512),(1818,309520072249196622818757050399),(1819,222657614962764),(1820,217709812637772),(1821,1121517267924459668),(1823,106389051190801168647585809),(1824,7822068058931142991945),(1825,138544975421525),(1827,1032479775865289183980522479684),(1828,869294244891959444),(1829,9445818439364976574609),(1830,981902929958609095),(1831,13614134027244725207072),(1832,279807093454717276362448961568),(1833,968391031363379333),(1834,14020088509751603462235),(1835,13023815695588877959188),(1836,7969952822025031950483),(1838,2352999702804366491168061698342932),(1839,7727890247903576009709022910128169),(1840,8523395679932774531204),(1841,302093036956032015699217678368),(1842,564537232274045250129065869344),(1843,77380587620352029118341288),(1844,37783101282034714451451940),(1845,871608923153180823623779778592),(1846,1067478469435760772),(1847,12027664488512367419431),(1848,15385147562958430838861),(1849,13208400238163494838351),(1850,62870636590033325060661384),(1851,88859848099756237056704551),(1852,7674638256168252850309),(1853,1896081971496255576),(1854,107598198429891477224464425),(1855,140754200223897),(1856,13909281932424078098464),(1857,959370086871089305),(1858,2535603292888878138225495933976605),(1859,77379554490087314904653984),(1860,37783212016548400759275600),(1861,37783212016545651845988432),(1862,1139534415615606988),(1863,1139547611433017560),(1864,7969898751338826858641),(1866,9335178533710866424028),(1867,9335178533710396661980),(1868,9335065929974743072916),(1869,4612231000716443353117),(1870,13872496543863466008649),(1871,99135643847065983007637512),(1872,1035941177416278153),(1873,4990042282926429514369593045598345),(1875,1085491219885859022),(1876,14056855885013754445856),(1877,309519165702432888233877053493),(1878,2393564522011669832017055712542742),(1879,13135149197371340767300),(1880,206716307144792),(1881,299617157098894243277373513760),(1882,1837521980522930254),(1883,1589837196835061848),(1885,7969808679346279424133),(1886,7969714102104837202053),(1887,1139547611432943809),(1888,1139547611433148632),(1889,4990042280206309504225034221305990),(1890,75264118746180302954217619),(1891,972864940955304081),(1892,7969714103204348756103),(1893,972864940955279495),(1894,108203214796074095909396553),(1895,1720437186975481918),(1896,14093821435703349223455),(1897,279807697917618074278758318112),(1898,19275854702439425138042737774465122324),(1899,2454463750953551331603788507381789),(1900,7969961801733609947271),(1901,7969961801733610020999),(1902,77380587629352631638859944),(1903,972865490711117959),(1904,77681453790995008613195909),(1905,7969961801734012739732),(1906,68916630846258663591714948),(1907,8412530547011919970436),(1908,9335178527112722612397),(1909,562166078558473214294722552173522621808684),(1912,1720443783441211454),(1913,9076770979996407218326),(1914,103366958002694580072947734),(1915,9335174015816044093588),(1916,11274821657),(1917,9445818464107209556049),(1919,1139547609352544449),(1920,16711491696),(1921,9445818463554568175804),(1923,465525885967551004076928298734546093023236),(1924,2542568099300901199494519804879232591740412044),(1925,4501514520123564343376),(1926,1031445275377049801),(1927,9445854479156642119833),(1929,255046176716743414041964478484),(1930,8449622216635707965641),(1931,1013430876867567764),(1932,99136086568917154631196689),(1933,7464483874264993666006132504510512),(1935,9445872506202488479932),(1937,102762421346446116274118676),(1938,13134604257418516668452),(1939,77378373745324965554774164),(1940,990910679573217413),(1942,106389051208817216625811481),(1943,66498779337639292866560134),(1944,12544222866020157857817),(1946,9335178538107838931125),(1947,106389641527148872540086289),(1948,8302025742199402438809),(1949,8117540287063193264261),(1950,14020088509750529499165),(1951,1031427680908943508),(1952,8302034753247350358097),(1953,8302025743298712903840),(1955,8043649714781443809426),(1956,8043649699386536173714),(1957,8523368657784919343254),(1960,7969862721992052097172),(1961,7969898756286629200020),(1962,9445872513898734166173),(1963,8449581680390569533588),(1964,9335178530960543547549),(1965,9076770979996205965462),(1967,1121518367436087446),(1968,609134207218058826352623337622),(1969,9335174032858474356889),(1970,6235715653377287422097),(1971,972894631594926228),(1972,7969862720892540469396),(1973,14130737445697598799942),(1974,9076798002144061571207),(1975,1080994217999245484),(1977,8191327264457945718919),(1978,8191327264457945768071),(1979,1121518367436087431),(1980,14020088509751603454037),(1981,9076770979996205637767),(1983,9335137999112780685444),(1984,77682818922118456211316889),(1985,1139528917520589001),(1986,106389641527148872540037137),(1987,1139528917520195737),(1988,7121289985950399856799),(1989,12987503211926369583192),(1990,106389051217826615440695321),(1991,1130525566757953671),(1992,76472860125378542650794137),(1993,1013428127148531847),(1995,8449599694788474871961),(1996,968373436022988947),(1997,990910679572709523),(1998,8302007728900203028615),(2000,1031441426146336915),(2001,9335178524913699397813),(2002,9445602263832808652945),(2003,9445872495206566863053),(2005,13577312605486161862673),(2006,9076798003793396162695),(2007,33249039131139350811099168),(2008,1117019166727536681),(2009,67405584369311056089612424),(2010,534855084371945943980223701127),(2011,135802303979684),(2012,16644751479),(2013,8117436686676624883865),(2014,9076798003793396162710),(2016,7969898751338826875015),(2017,8302007697010741919892),(2018,1693419988264329289),(2019,1153058410315030681),(2020,8458066897759923964227587458506773),(2021,1008928926910234782),(2022,206716306890825),(2023,9335065929974743187652),(2024,959366238378950809),(2025,972885831676248197),(2026,1008928925903593630),(2029,972861642218995745),(2030,75564874335441879278280851),(2031,707149264137109638),(2032,1031430430090764457),(2033,125359158239381),(2034,59489605696771159777096836939048624165),(2035,1837528577726980174),(2036,37782916796577929780437024),(2037,1139514621720789020),(2039,309520677191744297348612423712),(2040,309520677191744297348343963680),(2041,711647912471830561),(2042,10201079861),(2043,9335137998564367016093),(2044,1842018980395655174),(2045,4503234736435614099234905578946695),(2046,123709689569481),(2047,4169428084752130842656),(2048,106389936675054052161806368),(2049,792726454291046533),(2050,9187591054926460166291),(2051,114852565098911131373051949),(2052,7859218291844841676948),(2053,106389051217824415410806801),(2055,1860053722152312863),(2056,2535603292888472296341775363342365),(2057,279803768724218863351327096840),(2058,9187437930889862357145),(2059,107598678045244541303857188),(2060,9335065929424987136153),(2061,116010624778388),(2063,309518561313305554164793163820),(2065,1031442526463664276),(2066,99135938994968413849854022),(2067,846776246755074181),(2068,9445746381771072995481),(2069,14093875484396838723671),(2070,13134545706772720951337),(2071,448172077617814162800445661257),(2073,7121289985950399848601),(2074,6235720156976914792583),(2075,594282856124500891624589729940),(2076,5030592243528567645568295047970964),(2077,12986944727638820446288),(2080,13208377720165559361609),(2081,1720443784716410942),(2082,9445602263833278357649),(2083,7969754636150751002757),(2084,1616859344019447902),(2085,1153060607123431581),(2087,5192923328738667914020240177209492),(2088,2352987321590326626501989864341512),(2089,4612181471017757761609),(2090,12581143384562709635110),(2091,3992318007128177800448616884762115963963867177),(2092,255046176864326375480163336233),(2093,302091525540503077081474916377),(2094,112163609419941),(2095,12987016787981905879113),(2096,20771540473458311942415104560675127328),(2097,761192459464155268),(2098,108203214782563297027350601),(2099,108203214782563297228677193),(2100,513182367407178999585488098445418220298310),(2101,9445872508950931742893),(2102,77380144799411771899814089),(2103,13134590742770001485897),(2104,1032479776197398126353701290061),(2105,7969961813278951940243),(2106,8301994206003069091976),(2107,2454463750953551322596588447334417),(2108,7969952812676565639318),(2109,34156176249234388490338350),(2111,4612194981816908169281),(2112,69823768117495883099267225),(2113,13577312604386918735920),(2114,36876406926329292759162953),(2115,7969714099905612619911),(2116,1035941177416278159),(2117,448172077617814162800781205577),(2118,14093861976346735681615),(2119,1657386790648668208),(2120,88521223381022),(2121,99135164195684672134783001),(2122,14020088509751603191861),(2123,1720443784716410974),(2124,1657386792661942317),(2125,106389051190801168849281056),(2126,126034243351507530727178313),(2127,113945870734200160901775437),(2128,222105711403052),(2129,945894393228826607967466471486),(2133,13208422764408774385702),(2134,115465624173440747573067814),(2135,13208400238163494690863),(2136,7933005268139210096788),(2137,106389641527148872808988745),(2138,1032498818955705305665744052297),(2139,74357129229057799958372487),(2140,14647097629632178044934),(2142,72846082535908822301802655),(2143,114852565098911131977130029),(2146,11275280409),(2148,7464233777429512374122667938791500),(2150,57430876234641815261855886),(2153,15089724917309073899550),(2154,68916889154720540321357977),(2157,2089311044680134223620899460161575),(2159,786473),(2161,9334921795540850835480),(2164,1720439935150301243),(2167,13134604254669603110948),(2168,8412399899736201928725),(2170,725163654659670032),(2171,10201538625),(2173,107599010154200109897252900),(2179,79172421296209),(2183,99516339626118),(2184,126035128804232467466305562),(2187,37222765392544992020978127761417830536),(2188,1013398437112283152),(2192,13135149197371340767268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df438e82d514ed 0xacc07d86ef08d6 0x44a002c481000a 0xfe1e883d305f2) (w 0x21e2002c0050279 0x25044008b6915e2 0x1fb42958ef51122 0x21e209ec6c9082a)) (q (w 0x2da4578833d1002 0x2ccc3b38a5083b3 0x4f40ec897d0caa 0x1fb429584150d92) (w 0x2cca09ec10f0882 0x244c4be8cbd0efe 0x1054364877103b2 0x1e1465986a28567))) (q (q (w 0x9f409e821485ab 0x4f41598214827b 0x11043f58f010a56 0x76207dcb5f01f6) (w 0x3ea09ec6c9082a 0x101a06ec0d701ba 0x1bc420340fb965e 0xaea0ecc21b1902)) (q (w 0xf0413542b385ba 0xbdc3dc87ef144a 0xcf600d8a04860b 0x29e419fc70f14dd) (w 0x1814365869a8683 0x8b453d904f09f2 0x29e450b80c90e12 0xd0433080f50da2)))) (q (q (q (w 0x29e220ec52b021a 0x27ec20e84cd917e 0x27ec086830514ea 0x107627d8da4860b) (w 0x13ae4ef8d732089 0xe1c416880f083a 0x9244a7891b0e66 0x25cc664893d11ca)) (q (w 0x1f7c20a85531272 0x7d45098dee8a03 0x417c35186050c2e 0x294c3848a5509f2) (w 0x2da458a895d0a02 0x14ac20a85531266 0xd0433087eb0fbe 0x1c2438a8ac48683))) (q (q (w 0xd061a084cc8a03 0x1fbc266c2f714e9 0x27ec182834114f2 0x177c537430581ba) (w 0x149c27184968683 0x2ec31b864b0ef2 0x2c742418489010e 0x62476f904f05ba)) (q (w 0x1c842038f690852 0x29bc60a822d0bbe 0x250205dca170192 0x1b4405d8981027a) (w 0x3d4377852b0ad2 0x29ba09ec691021a 0x15a405d84898e36 0x29da05dc6910dde))))) (q (q (q (q (w 0x2ec45a86299616 0x1fac2958661027a 0x43407a830513f6 0x285c064826a827b) (w 0x4f426687b914ea 0x1eda09ec9fb021a 0x1d415d81870c0a 0x101c2ef800f05ba)) (q (w 0x30541168121022a 0x2ec50b80c914de 0x436a05dc6610fd6 0x42b422a883b1016) (w 0x106c53d87390ec6 0x92481687210db6 0x1fac3ef8a4714de 0x2c544b986c90cc2))) (q (q (w 0x23dc499893917e6 0x37429580bb18da 0x1c6c53b40bb8fbe 0x2ee05d826b94de) (w 0x2ec45a86dd0c51 0x1fac3ef852b0cc2 0x2ee09e830513f6 0x2ec09ed0df148d)) (q (w 0x3afa05dca6d01ba 0xeec52c43058682 0x12247338a588683 0x3744fd8341060a) (w 0x1adc2f143058176 0x1ad40bd897f1d7e 0x1be220dc9f90776 0x8b482744898a56)))) (q (q (q (w 0x12243028617142a 0x13365318a6514d2 0x5ec1a98d2b0699 0x105431044cd899a) (w 0x1c242808a670c43 0x33241c790568a03 0x1b244a0894515e2 0x29946478c570fb6)) (q (w 0x11ac2958a4514c6 0x188453b46378882 0x14ac26685010c6e 0x1b9c44944cd85ee) (w 0x29a2280c353069a 0x18865338a63116a 0x133438a87030a02 0x133617b852b0fd6))) (q (q (w 0x1224533870914d1 0x14065318a650c6e 0x1c0c53488b514cd 0x185c3f585010e2a) (w 0xf041dd8a1514c6 0x14ac17b84cd0c6f 0x192e4bf8a58899b 0x14fc20d8341099a)) (q (w 0xaea20dc46b0ad2 0xb7466585010c0a 0x1882266c40d080e 0xcbc6a145018fd6) (w 0x14044a382a3101e 0xb7426687150e06 0x18dc2958407081a 0x14ac75f82f702f2)))))) (q (q (q (q (q (w 0x291482c8a6685bb 0x11ac7338a65191e 0x29ec45a8a7485ef 0x29646a285dd14f2) (w 0x20bc30282f71b32 0x1fbc3f087b90a56 0x106c4fd834105ba 0x29b405d80dd060a)) (q (w 0x434c6ab40bb99f6 0x115434d82671016 0x25748568d4d1d9e 0x24cc5b48bf3162a) (w 0x19843f5852b0aa2 0xd6c52342dd8ec6 0xc1605d80dd05ef 0x1f6c0fa860502c5))) (q (q (w 0xeec1358ccb1a6e 0x178c52c846b0e36 0x14ac2b4853f0ffe 0x1a443f5884b02be) (w 0x2ec06e83050cc2 0x398a0b1c0dd027a 0xb74447879d03ea 0x1d8c33087eb145e)) (q (w 0x20da16ecd9914f6 0x399c30282dd027e 0x205c53c83bb177e 0x57c06e852b14b2) (w 0x1ee43f5884b0176 0x291c18281630fde 0x37409e416381ba 0x331405d416382c6)))) (q (q (q (w 0x1dc205dc16301ba 0x1fb483240dd882a 0x12346a28cca82c7 0xeec425823b0bba) (w 0x20b46fa840485bb 0x106e13e82f6860b 0x21ba05dc0bb0901 0x210441f876b0ed2)) (q (w 0x1d40bf44cd9b96 0x178e0078b1d0a03 0x291a310c4fb0d39 0x45c1a6463786ba) (w 0x19be4ae869a8cab 0x1ade5f98b152159 0x23e0db808f0119 0x296200bcb2f002d))) (q (q (w 0x4fc1da46cb86be 0x1b9e716831a8dbb 0xa8a378c3610175 0xc446a546f98ea2) (w 0x29641aa80ba8ee3 0x356c7924781948e 0x205e1158e908f6f 0x28ba41bc8d92141)) (q (w 0x1d8c1b9486f87aa 0x21e63ce8e6286e7 0x22343608d811619 0x12bc4b446818d02) (w 0x221e3f68bd0910b 0x20aa442c8851055 0xfb4625488f9002 0x13e40d781ad1342))))) (q (q (q (q (w 0xfb60168db2835b 0x5221bdc5c106f5 0x16e43cb41498fe2 0x79e0d481e68f2f) (w 0x180222ac7eb08a9 0x16fc6f246018b92 0x22d63f18b749123 0x401a43fc7cd10fd)) (q (w 0x1fb483348bf8fb2 0x246e3e687f891ef 0x2dba066c7e90199 0x1f64682491f8b7a) (w 0x250e3f4908c9243 0x34024a4c7d521f5 0x164c1c6494f8faa 0x261e3348f36871b))) (q (q (w 0x41c21e1c7d70785 0x19fc84049938fae 0x3160628a46933b 0x3fea10ec5910439) (w 0x8843d449a7801a 0x15d62c885748f53 0x21f235bc7e90d6d 0x85c50f487d8fce)) (q (w 0x27ae3ed8bd493cf 0x46a509c7db1bf9 0xf1c5cc411b8436 0xea627483a8943f) (w 0x722063c839018d 0x1f3c2bc41c98432 0x20e62d08f068af3 0x3baa1fec3fd1cc9)))) (q (q (q (w 0xf1c5d94a378fd6 0x12d42428436948b 0x1bac79780090ac2 0x1f0c41887c90aca) (w 0x4c41a98649069a 0x1c843ad4485878e 0x3ca421b882f058a 0x1eec2af84b50dca)) (q (w 0x1ee431d882b0b9e 0xe8a372c8491aaa 0x105482c43a38432 0x21262e2899c8dd7) (w 0x42f24cec495134d 0x45425d49a78452 0x65610d81948977 0x35ba528c7d520c1))) (q (q (w 0x14ac82a8a55882a 0xa6c40b89de94cb 0x48c3908a7b0ec6 0x2ec3ed821d142e) (w 0x27ec13585df0cc2 0xcfc53c8a6f0de2 0x876523878121be 0x14ac789828314c9)) (q (w 0x324453c86610152 0x1c543848a7514ee 0x2a623587eb0a56 0x1222141c6d31581) (w 0x1c0c53b8ce30c0a 0x29e41e390910246 0x14ac53a86610072 0xa0c56346d394f6))))))) (q (q (q (q (q (q (w 0x202483d80dc8507 0x210441f876b0f56 0x37652a8933162a 0xa0a40bc46b1921) (w 0x27ac06e8245089a 0x20fc21e87ab1016 0x24cc57a8b150ade 0x1fac1f1852b14aa)) (q (w 0x37640b8a770176 0x1652141c66114e9 0x11ac1f1852b0da6 0x2ec1ea8d770152) (w 0x37437889fb14ee 0x2a437889fb0506 0xdcc0d640dd9aee 0xa0c53d82fd14ea))) (q (q (w 0x37405d8d770152 0x2a63c0821d148e 0x20bc419880f0df1 0x2a400280ba81bb) (w 0x876339892e8153 0xa0e406862f0ce1 0x19c605485910279 0x29f433885470151)) (q (w 0xf8c4d68a568153 0x7be0cb81ee8ce3 0x27d2378c8090741 0x2ea37cc20d0422) (w 0x164450248179df2 0x205c4fd45978b2e 0x336475645978b2e 0x62409d81f50456)))) (q (q (q (w 0xa6c4ef8087030a 0x14ac53c8a7b0ec6 0x177c07a866111de 0x29d405d87210e1e) (w 0x2a641185970152 0xa6e2c88593152d 0x324437585e519b1 0x14ac5378a7914ee)) (q (w 0x211c3848715148e 0x1bcc5d545e58536 0x184c12283d51262 0x13e422686d30c0e) (w 0x29ec3ed85950912 0x14ac5378a771922 0x2ec33087eb07c6 0x6b2244c5e50536))) (q (q (w 0x29bc53d837305fa 0x291c14d80bb0cc2 0x1e0453a85e50912 0x2a62cb80a90536) (w 0x2b0c2c88b190175 0x32ea054c0a914ae 0x43450b41ad8766 0x2a66bb80a88913)) (q (w 0x2a42a380bb000a 0x312441a400594fa 0x1600080048153 0x2ee6248db10545) (w 0x25a22a3c7bf105d 0x3b43514595901a 0x291c1ad8a5881db 0x159a2f2c9fb0b2f))))) (q (q (q (q (w 0x4bc0e746d3805e 0x135c06946f38126 0x10323c0c0b303e6 0x125a159c4070566) (w 0x2a1a3dfc6330c8a 0x1c4453e481786ae 0xd6454145e58bca 0x14c440485f29047)) (q (w 0x12ac21b45f38cd6 0x27ec36585e48957 0x1b2e08e8cea8bcb 0x125a41ac5a3160d) (w 0x132c4c6442f885e 0x1fac2b88b790a66 0x27ae11a82b2931b 0x2bb2211c9050845))) (q (q (w 0x26345bc857305ae 0x21444f549058fd6 0x2c54482498d8782 0x14c42b9490595ea) (w 0x51429949eb8cd6 0x186c1d0414590d2 0x20ec453856e94cb 0x3e443398a30914f)) (q (w 0x21441594ae58cb2 0x2bde11d8a6c95d3 0x5d434787070505 0x31411d88511f22) (w 0x18ec52389b714da 0x29d46308a7d0ba2 0x3a9a347c5e50ad2 0x2e6c36381751252)))) (q (q (q (w 0x2be642685d10c76 0x8ec583c35914d9 0x1a3c2f28a7d15f2 0x203c3a880169617) (w 0x29d200bc82f1066 0x26dc5f04b0b9616 0x2c2c5318a6b15f2 0x3f3a347c5e50d1e)) (q (w 0x1c4467c4b0b886e 0x3afc3728a63150e 0x179434785d70fde 0x2c363998d6c8d1f) (w 0x102c20682e31131 0x20a41fd833a9633 0x14dc2af4b1b9132 0x4640074b218c66))) (q (q (w 0x20a477d869c9673 0x86c00b469d8c0a 0x1a1c0f940178c92 0x1a1e058878103d6) (w 0x1f0c3c0c2510695 0xc845dc8305165e 0x1344a54b418776 0xa7414f83e096af)) (q (w 0x2d9e736855e96c3 0x20b25b5c82b1e52 0x13946204b6f9e06 0x8dc58d869d13be) (w 0x7f4220840b0eea 0x291c537831b1132 0x28bc24b80c914f2 0x1ee41f18b6f075e)))))) (q (q (q (q (q (w 0x23a58dc569191a 0x277c4b380f51152 0x10dc287869d0ac6 0x2cb46d082cb05d6) (w 0x20a41fa83f31132 0x125c2608605070e 0x1ee45b586451252 0x2f1c50b81fd0e42)) (q (w 0x23e2eb8f630f76 0x8dc4b1862113bd 0x1e4c792840d12ee 0x7f4047882d0e66) (w 0x291c53787dd0492 0x28bc53b8a79142e 0x1c242b48c8d1636 0x19143028bc71252))) (q (q (w 0x3d8c3dc87bb16d6 0x1032047c5d70e42 0x7aa1f9c82d0f26 0x3c5978899016e) (w 0xefc1d781a5163a 0x2cb421b900507e6 0x2dac322808f0442 0x1eec38a8929178e)) (q (w 0x175c7b187210f72 0x23c17b89fa811f 0x2de3248f54811f 0x9020d2cd211059) (w 0x38bc3a887911e12 0x1f0c483882d060a 0x156c202834d06a6 0x332c0d68d370636)))) (q (q (q (w 0xeec76e8f0f2096 0x69217bca6d0e2a 0xd340d2c3530f86 0xeec69b86450ab6) (w 0x8ec57c43059dba 0xfd62cf8a9687e7 0x438a310c7c10abd 0x1e4e502869d8256)) (q (w 0x1f041dd8b7b1bed 0x226406e4967977e 0x168c2cf89fe81bb 0x1f244dc84369637) (w 0x174479c812b1d32 0x2d5c23349b98c76 0x3ca4585446789c6 0x2d42334b0b8c76))) (q (q (w 0x125a05ac4950922 0x8ec36382831f4e 0x5d2141c63b0ba2 0xd2a233c5d10476) (w 0xeec5df82570f86 0x141628286bc96af 0xa0a5b5c0e30269 0x3c7a141c63b08ce)) (q (w 0x1f0c1dd87810eb6 0x2c2a233c63b12d2 0x41ac05d47818f82 0x2c2e187889892d3) (w 0x5a1fac59b07e9 0x31a405b40178782 0x8dc0648a170812 0x332a05bce0d13be))))) (q (q (q (q (w 0x4ac4b384099f16 0x1f040998b6696df 0xeec5df89671066 0x28941038a0892cf) (w 0x2dee5b78a6c96cf 0x259a5bfc207142d 0xd9c4fe44098812 0x29645bd85e70812)) (q (w 0x26ac57887f70ad2 0x291c3fc89b312c6 0xfd431b87cf0cc2 0x1a92204ca750fce) (w 0x10224b3c4ef0c36 0x23c2204ca7715b2 0x28ba478c325010e 0x1df405b8b7b83fa))) (q (q (w 0x2e0e1038a10816f 0x2e165168b6f13ed 0x37418783df0815 0x412c5c14b8d8442) (w 0x27725c1ca2d170a 0x125c272820b11e2 0x18cc322869b142a 0x2dbc5c686050c92)) (q (w 0x2dbc52c48f183ea 0x2e0c10180b696df 0x2de5c181ff13f6 0x2dbc04883bb1a6d) (w 0x27e2048c69f0c0a 0x7d405b8ccb11e2 0x18dc1b38a6d0122 0x2bc458a89630cc2)))) (q (q (q (w 0x1fe44d589a91366 0x1f9c3fb87cf148e 0x2b6453a8a770812 0x18dc34e8a628123) (w 0x2442cd85a3140a 0x102656c8a86816f 0x246048859b016e 0x291c3fb83bb18c1)) (q (w 0x1a7c1e78bfe816f 0x3184523469d880a 0x23c474189fa91e3 0xd9c05b8d990f86) (w 0x291c4d687f7148e 0xa8a048c0910fee 0x1fdc63040b78622 0x26b2478ca470623))) (q (q (w 0x1fdc52388f10776 0x22067f5888093f3 0x2dbe7678dc51a99 0xe25c1c1fd0191) (w 0x261201cd0850f5a 0x39424c2ce830baa 0x13ac39984ff05fe 0x1f0c1978605105a)) (q (w 0xc440958e8302f6 0xd9c4fd8a7b0cc2 0x2464fc8091148e 0x1ad2188c621105d) (w 0x27ec0fa8c61174e 0x24431b8a4706ce 0x2922048c7f7000a 0x2463fb8091135a)))))))) (q (q (q (q (q (q (q (w 0x242275c2650d6d 0x694741409195b2 0x1e4c54341a58256 0x18dc1b1836714c6) (w 0x23b2048c091149e 0x1f045e385650baa 0x8b481b81cf1eb2 0xd8e1e08649024a)) (q (w 0x50e29981430289 0x29620a2c8db0c55 0x11ac39846218256 0x186c34d462b8fee) (w 0x111c599473189ea 0xb4c5b747938eca 0x236e58a86b71d9e 0x11043d88de90ae1))) (q (q (w 0x2bb444348ed910e 0x23fe21588fe93f3 0x244409877d1be5 0x18ac524cad90d22) (w 0x262c4b18f8a8c57 0x1f245c489b3167a 0x23c41dd8e830dfa 0x1fdc002885f0c56)) (q (w 0x1a44048859b0fce 0x291c1b389fb1492 0x2bd458a88a68c57 0x1a8c3ce87a112b6) (w 0x13e42cd87e71d66 0x35cc8198a2e914f 0x9d4453820b03fa 0x97c1518a79001e)))) (q (q (q (w 0xcbc198803904b6 0x285c1a9897f0f8e 0x166c53d83bb1d06 0x121409586611492) (w 0x29bc5c48f5684eb 0xeec74182750f92 0x14478812b10be 0x19843158a490fee)) (q (w 0xd9c4fd86910122 0x182c6ab4091948e 0x100a13ac6a30d3e 0x32bc205462b9132) (w 0x21411b80d3081a 0x24ac51748a7863e 0x28a478c3e31706 0x7d449588f11f4a))) (q (q (w 0x61c027800e91e3 0x29bc5c4890d1546 0x214343862a92ff 0x4a458e462b863e) (w 0x2248048a2f030e 0x285c5378b8903fa 0x23b453c468783ea 0x277c5d38f6491db)) (q (w 0x2c7400889049493 0x1df45178a490276 0x7260e48f64920b 0xc8460a884f11e1) (w 0x213c49548f1909e 0x292602c8a2d14d2 0x2c243e780591511 0x213c45389de949f))))) (q (q (q (q (w 0x29b453d84fb09ca 0x3acc4d989630d46 0x1a443f38a4f0ff2 0x23b2531c0910b36) (w 0x9f424788bd0e1a 0x1f9c476cbf315ea 0x1a8c2738d090122 0x274c0b74a878b36)) (q (w 0x1c34562898118ce 0x1fe43ce87a10f9e 0x2443f38a871352 0x288a4c0c59b14c6) (w 0x1fe458487cf090a 0x182c2f7900f1352 0x1a7c53187e71302 0x221c48245ef8b36))) (q (q (w 0x1457a88ed0a62 0x24164d486fc91db 0x13ec53d85ef11da 0x1a8c68484f909ce) (w 0xd64048859b0fce 0x166c3f387f514c6 0x1641b18a148bdf 0x296c2428a188feb)) (q (w 0x23c453647f58fea 0x26062f7809111db 0x7f41b1c363142d 0x298e2f7898114da) (w 0x4ec58e80110a65 0x2bb41528a368023 0x4431583cf165e 0x277c51788eb1956)))) (q (q (q (w 0x4658a8af50ad2 0x1fe44d481f514f6 0x166c3488091149e 0x82c4c08a630fce) (w 0x42cc30585ef0c36 0x26cc4b18a6d14f6 0x1a440488a4f0ff2 0xa964c087e70b36)) (q (w 0x2604152836314d9 0x28b40e489dc854b 0x2e4450b8649090a 0x726106821306b2) (w 0x142f782a5040a 0x2c544fc42a58122 0x221c196436395ea 0x1e84351895b15ea))) (q (q (w 0x1c6453d8eb309f2 0xa94048859b0fce 0x13c24a8cf08a67 0x3ac1be800f034e) (w 0xc7c427817f0806 0x25340e586f3010a 0x296c50a89dd0c92 0x80c5c888811e7e)) (q (w 0x7d434881d103fa 0x17be5248a8c86fb 0x17bc01c870714cd 0x14235837d0e32) (w 0x81447645ef8d22 0x18ae53d80910a66 0x49483484410659 0x18ac27c8a170c92)))))) (q (q (q (q (q (w 0x7f41be87d30ff2 0x166c3f38005040a 0xa94299846b0122 0x18ae4788a7a86fb) (w 0x82c398860b0021 0x13e434d81f50d22 0xa3414e809c8023 0xf040e58a2f0236)) (q (w 0x18140088a17024a 0x29b431584f90d36 0x1fe44d489b312c6 0x2442cd87e70fa6) (w 0x461be853303ea 0x442f7805914d9 0x14cc048859b0d22 0x14cc1be81c9054a))) (q (q (w 0x2a02008c091000a 0x29ba04eca5d00b2 0x25fc069411b8e4a 0x2244ef8237063e) (w 0x46c53d84ff14de 0x13940088091000a 0x258c34f86050d46 0x1f9c3e987f91366)) (q (w 0x29ba0e4ca6d0b36 0x9d43fa42a58e3e 0x258c348811b14f6 0x1f9c52787f91366) (w 0x23a4008859b0d22 0x57c048827d06d2 0x244348809d0e3e 0x3d4a04ec1c90022)))) (q (q (q (w 0x2a64095813b0baa 0x1e843e78b090ae6 0x4453741c98fce 0x14a409d887c86d3) (w 0x26dc0958b3d030a 0x7241b485d50112 0x44048859b15ea 0x166c3f38905013a)) (q (w 0x2fac0e487f8813b 0x40044ad895f15ea 0x166c3f3809d0c0a 0x24415280110122) (w 0x494343409d8022 0x27453781f52012 0x198404880050022 0x2764278b408023))) (q (q (w 0x1fe20e4c01113f5 0xd7c0e442a58f9e 0x9b4704436994b2 0x125c39280b486fb) (w 0x20cc40682eb0e9e 0xc845df80dd20d6 0xff205ac3bb1772 0x139405a86050e32)) (q (w 0x336c12083cf175e 0x2e548258bb90a4e 0x29ec6f983bb013a 0x1a442b4881314da) (w 0x72400880910b36 0x236a008c6ef06d2 0x26a457a8b15172e 0x1c7c53b87cf0ff2))))) (q (q (q (q (w 0x166c3f3827511ea 0x2d67ff8a6f0ec6 0x2fac6a6879d0ff1 0x2d44ad895f162a) (w 0x166c3f38485142e 0x441b481c90122 0x4633081c906ca 0x29ec27c871314dd)) (q (w 0x26cc4b186a30e1a 0x1c1c53b87cf0ff2 0x29e4048859b0fce 0xd9453640118022) (w 0x463308010816b 0xc7c00783a31f11 0x277c32486f30d96 0x29b450b80c9145e))) (q (q (w 0x81c10881f50122 0x724008820f03fe 0x19cc3d688868023 0x24658a8af502de) (w 0x3f3a06ec01114e9 0x11cc443840f0a52 0x1b1c36084e50cb2 0x110431d823b0ba2)) (q (w 0x4ac2e8896a8393 0xe8e6bb80dc86d3 0x1a02141c8510505 0x13cc5cb8a2d0452) (w 0xfcc53644f394b6 0x29b2293c0dd13f6 0x149c06e85690506 0xeec21283108507)))) (q (q (q (w 0xa0c4fd452788ce 0x14ce3398c548507 0x269c66d8a2f14de 0xa0c1af87cf14b2) (w 0x1c9453b80dd0746 0x29ea2f7ca6d0746 0x26a45f98a6f2082 0x168c3f387cf0ff2)) (q (w 0x18ec293462b94ee 0x13ca293c5cd10a2 0x26a457a8b1506be 0x17342938b090ff2) (w 0x1f9c31580dd10a2 0x17bc14185a30746 0xb9439b806a8507 0xa0c536406b8f0a))) (q (q (w 0x13ce1118d528507 0x1d3c39289b914b9 0x5bc1ac88011d2a 0x26a458a863b0122) (w 0x88c14183a3145e 0x2463f386fd15f2 0xe8c048859f0235 0x35f2048c0dd13f6)) (q (w 0x41ec5a78113054e 0x1e4c49d84550892 0x1f9c53d87630d12 0x26ac57886c90f9e) (w 0x314c4d48b1517e6 0x9f41e883d31362 0x2c5410e8a7a8237 0x19647a0806a82df))))))) (q (q (q (q (q (q (w 0x88c49d84550892 0x1d8c3448ecf0f26 0x5bc3f38a7b145e 0x2fcc58a8c530236) (w 0x1f9c3fc89a91362 0x1ae3e785d104fa 0x28bc53784f3136d 0x103c68f8fd08237)) (q (w 0xda479c8f810f92 0x1f3c31d8a6f136e 0x29ec10e89cd15e2 0x167c08d859f0d92) (w 0x27ec53b863b00d6 0x37414183a30122 0x2460318e1c80d7 0x1ae141836500d5))) (q (q (w 0x2bd453688510391 0x26a44d98c7d14de 0x1c7c6c887e70ff2 0x1f4c4fd83a300d6) (w 0x1cfc6be411b81ba 0x44c45b82f9119a 0x34c437d804104da 0x2fcc3f3844111d6)) (q (w 0xf4458a876308aa 0xd6408d404187a6 0x7e00f81628237 0x5be534848d1519) (w 0x2a020e4c8c902c5 0x2b9210eca5d091a 0x8742cf8039018a 0x18ec08d827d02de)))) (q (q (q (w 0x1c7c06e85d10e32 0x3ce2062c3a300d6 0x29745cf82572036 0x1fe43618040843b) (w 0x1f9c5f981630f3e 0x3c6a020c7630b3e 0x265c7d58c4507d6 0x19cc32c87630082)) (q (w 0x7a020c59f0072 0x7e3b18bf3162a 0x1e743cf81c9133d 0x10400f89a90ff2) (w 0x8742cf8a7b0ec6 0x142e8871f018a 0x18ec08d827d0fce 0xe8c03580dd0e32))) (q (q (w 0x1064288b56803f 0x296200fc01f13f5 0x37431d8a6d0082 0xe8c035801f06be) (w 0x7e53c801f06ca 0x10600f80110d1d 0x1f043ad849b0ac9 0x37e47d188330582)) (q (w 0x1ae31d88510776 0x10c40078af71dbd 0x4ac4dc868d1d32 0xe8c02080dd0ba2) (w 0xa844b440c593f6 0xe8c386801e8237 0x3740358a6c8393 0xaf2035c1c90082))))) (q (q (q (q (w 0x29ec4ef806509fa 0xbac37f843b14de 0x326c5c980bb080a 0x8f436e880f0eae) (w 0x20cc2a38d2d03ea 0xeec22e8fa308ce 0x18ec00f801110a2 0x168c1d1804101ba)) (q (w 0x72403580f514da 0xe8c00f8713018a 0x13f43b08b468023 0x1bfc1ea86730602) (w 0x29ec02a8a2f13be 0x614111823914de 0x3c13880731dbe 0x2a43dd87c50862))) (q (q (w 0x3ce44dc868d1d32 0x7c4fd863b0ba2 0x441d1804101ba 0x4ac4fd406b8392) (w 0x441b2804100d6 0x4600f83a30e26 0x10612f84330dd9 0x7c00887070745)) (q (w 0x211c4278a8e8023 0x1ae01c8a8c803f 0x2b3c569890f0071 0x2a02054c01f153e) (w 0x212c3308a8b00d6 0x7e00f80a9164e 0x1ae5618599153d 0x2c9c42585991501)))) (q (q (q (w 0x296200fc01f00d6 0x166404740a999f2 0x29b453a8a5914de 0x2a4396872b108e) (w 0x2a63308038811f 0x23a05dc661187d 0x4453e408f9aee 0x37678789fa818b)) (q (w 0xbda0e4c08f018a 0x23c0e480c51df2 0x6943228d368393 0xec454741a58776) (w 0x445148ad3034a 0x81c05d41a5a096 0x13e40d28a0d00d2 0x295c0358ad31452))) (q (q (w 0x412c22080111586 0x331406e808e8177 0x23c0e480bb060a 0x7c42386708177) (w 0x7e39580110176 0x282405dc36105ed 0x294c0088acf1e1e 0x6961828cc481bb)) (q (w 0x23c7878a0901ba 0x37600f8011159e 0x3740e4c8470e55 0x7e008801f159e) (w 0x3c3c4ff80bb1495 0x27fc0d28011153e 0x4454f808f1e1e 0x7c54f81c9003e)))))) (q (q (q (q (q (w 0x179200fcd770022 0x7c06287ef1f8e 0x2ee2aa8a46811f 0x23e062808f1e1e) (w 0x36d206ecbf50999 0xd343e489171ece 0x69609585d706a6 0x159c3e48d271fa1)) (q (w 0x6941e28827167a 0x33e452c85d70256 0x1e413d40bb8176 0x31405d808e834b) (w 0x23c67d80c4811f 0x17941828b7c8177 0x7c06280bb011e 0x3143f780bb1f8e))) (q (q (w 0x7c0628709003e 0x23e20a8e46803f 0x31e205dc5290b19 0x187452840c5874a) (w 0x8761d5831a8393 0x9b628d81b51792 0x67a138c2e31655 0x78407583770376)) (q (w 0x148215ec82f0507 0xb0624984951252 0xb0428c8f151109 0x1612160c62f101a) (w 0x2fe415e82f788fe 0x18bc35e86c1101a 0x2ab429b82c0860b 0x1b2439989d08583)))) (q (q (q (w 0x20ac56787db082a 0x3a5c3f9843b1592 0x14847de85850a92 0x2fe418281e1153e) (w 0xb0429f80051572 0x20342498495141a 0x89c11186bd09ca 0x1482160c62f0d82)) (q (w 0x20ac24984950f22 0x2212182c80d0c5e 0xc141b4c5190e36 0x1af4160880d0c5e) (w 0xb0631786c1044e 0x4450083651505 0xd945014305800a 0xc1417b83a3950a))) (q (q (w 0x78435e82230582 0xbde31786c10452 0x15c1d8c2ed0545 0x12547de85850fe6) (w 0x14843ca878f0746 0x7840f281e305ee 0xc142498495033a 0x89c11482230582)) (q (w 0x20bc16286bd0d82 0x15e406862f1056 0xc1402b8bf90745 0x1b0411482230582) (w 0x1c7c6bb40578c5e 0x14644068885033b 0x29820f0c62f0d7a 0x6ec41741e386be))))) (q (q (q (q (w 0x161400684648377 0x20bc1bb8283033e 0x2a04639847283cb 0x1fe44d98c7d136e) (w 0x29bc2d587e30fa2 0x3ac21d819f0236 0x7943f98fbd0b06 0x15c272853b17f2)) (q (w 0x148474b822f1f22 0x125435e86c10472 0x784249862f101a 0x2fe208dc00514e6) (w 0x18bc40686c10376 0x89e00283a28377 0x15c360823f0376 0x18bc35e851d0236))) (q (q (w 0x16bc2d589fe8507 0x3db407581588583 0x2fe40f287f31f7a 0x125450180eb8a76) (w 0x20340f0800500ae 0x18bc3608283046a 0x125407542f78236 0x1b0411a8057101a)) (q (w 0x2efc17b81e30c5e 0x14317880d0506 0x3ef2075c1e10236 0x78e0f287f3057a) (w 0x8f4119822717f2 0x78408d80eb0a42 0x1af44068493092a 0x3ae02b862f0d82)))) (q (q (q (w 0x1b04406849503c5 0x6ec5fc80570c5e 0x29f208dc00514e6 0x1af4406811b06d2) (w 0x35da075c0eb0c5e 0xd7c500411b8e46 0x180c1bb81b88377 0x18bc40685370bb2)) (q (w 0x1b04406882f14e2 0x15e07580570c5e 0x1412075c4510b05 0x2bc46f841b98cfa) (w 0x78e20a8df083c3 0x3ae33e85c101d5 0x3a1a0f2c3d908c5 0x292113c5c10cfa))) (q (q (w 0x2c6463b85172006 0x6241df8899114e 0x214206840b182a 0x8ce11d8851063e) (w 0x11940d9c1b3092d 0x4b43868bd702da 0xa7422e85c507e6 0x21441838c1504e2)) (q (w 0x1b7a096c23b1aee 0x8cc09685211d1a 0x4b64288d770b8a 0x26942d582df08ed) (w 0x29bc5388c910fc6 0x10ec272870714fa 0x16c59485891d46 0x4e40a68aa30a7a))))))))) (q (q (q (q (q (q (q (q (w 0x18fc36f8fa7095e 0x171422e8e7f025a 0x35dc4288307182a 0x3b7c607412d8476) (w 0x8ec2e2812d0306 0x4b48019046825b 0x8ec428830704e2 0x15a096cd770b8a)) (q (w 0x22646cb40578cf2 0x125c11d88510b8a 0x17144288057025a 0x16ac4338b5a825b) (w 0x1f8c53789df14f6 0x4e653e8a710fa6 0x297c2d587d116b5 0x29ac52e816f13ba))) (q (q (w 0x117473f83e30272 0xbbc0ba863b0466 0x1ccc4108d77081a 0x1714096823b105a) (w 0x1f8c53e413990a2 0x2e4c1bf813902db 0x39fc44c840d080e 0x4e611d88511aee)) (q (w 0xbc18382710531 0x3c09c807f208e 0x13542c28153029a 0x35dc096867d0d8a) (w 0xbe42885c50476 0x171402b8d81092d 0x214411d802f044e 0x122c0ce8438805f)))) (q (q (q (w 0x6e433e863b160a 0x39340078ffd092e 0x4b642885c100ae 0xfec13182991aed) (w 0x126c21383bf0776 0x144402480530916 0x115c2e088511b02 0x5be3dc8d668273)) (q (w 0x1dc6bb419d9056 0x18fc0ce84b50916 0x115c28885c110a2 0x4b6096800f0272) (w 0x16142c485fb0d15 0x19943b488408273 0x89e2d28556833b 0x1b6a060c4e10181))) (q (q (w 0x273c578828b04fe 0x425c3b18d13139a 0x8ce39a87d50d92 0x21c040827b13b5) (w 0x28cc0d289e284e3 0x6240c18edf04e2 0x9c61df8b2e834b 0x9fe14f82a1064d)) (q (w 0x160a141c1311e2d 0x3a7a150c7bd0f92 0x1453842bd8b56 0x1d2217bca7305bf) (w 0xf2182c8cb1312 0x20144304327872e 0x16640544369900e 0xe5e1ab8a008153))))) (q (q (q (q (w 0xe8e298866b110d 0xf1600280111549 0x110427c859919dd 0x109e217843687e7) (w 0x19da003c4a1000d 0x10fc239442f92ae 0x3d9c21b44319ce6 0x1f442d3887488ab)) (q (w 0x123626483a088cf 0x622257c0ff2171 0x305c2a844b581ea 0x13ce192840a899b) (w 0x19ba27ecb3b1169 0x141627c8615011e 0x2042288ce570d35 0x1cec575451798a6))) (q (q (w 0x1e7473d451d8822 0x1f8c34f8e6312be 0x1bdc73786f48a43 0x151e3048e548a4f) (w 0x425a2ecc7271aed 0x18f42b345e58cb2 0x200c17a87868bdf 0x133217ac7350ec6)) (q (w 0x18f414144cd8fa2 0x17ee306881c8507 0x1b62282c5a50a09 0x187c28e446d88da) (w 0x18ae76683a08a3b 0x3a2a337c5bd0ac5 0x149a338c4f90fb6 0x103233bccab1206)))) (q (q (q (w 0x157a340c4071b3a 0x23c1f446878b72 0xd0c701408f89f2 0x2bc457d8a550dc2) (w 0xfa620a87df16d2 0xe820b1c76302c5 0x18441c983a70f12 0x9946b8468f8c4a)) (q (w 0x13e432d869a8d7b 0x17be2e885ee8d87 0x3db2362c67d1ed9 0xe9c40d46cb8cf2) (w 0x50236dc8cb10c2 0x5063d687ab0f3a 0x220a36ec1290ac5 0x200c43f87830d1e))) (q (q (w 0x2c544d58afb0e6a 0x1a3e4d88c531352 0x40ba370c1411031 0x111467f46f38c46) (w 0x3d9c82e85628dfb 0x19ea39fc3530e63 0x21ec1a287af0f6a 0x20941a6467b8fae)) (q (w 0x2d8c2a647498f86 0x1d5e3ed8b6915e2 0x11562eb84552029 0x1e3e27786190d49) (w 0x3ef2369c0330da5 0x198c1f946838d06 0x320400e81d887e7 0x7663d78882803b)))))) (q (q (q (q (q (w 0x125a337c5350cdd 0x358a31ac6470c6a 0x22aa323c7f308b2 0x17e40d347918c72) (w 0x1e4e29c8e58834f 0x1e561d3873d103d 0x1e7e3e6861d20ed 0x12ea15fc2bf07d9)) (q (w 0x82c3cf43ed842e 0x1e7e18d885a8977 0xd123d7c6791f79 0x25cc47289c303b2) (w 0x1cd43ec8f2512f2 0x1b7621686dc83b3 0x15822f7c1250bdd 0x29fa3dac539023e))) (q (q (w 0x1cc6bb47f58dca 0x9c6724807830e 0x17bc76f81890ac2 0x30022f7c22f0c7a) (w 0x5342c448259c6e 0x124424a865290cf 0x21ee3308e3290eb 0x1582291c4d70a45)) (q (w 0x14fc302861d1722 0xbd46d480cc90fb 0x206c58b90429103 0x10342058387079e) (w 0x1f5439a888105de 0x4840c048819006 0xdd61ba83e09107 0x76a442c0d71aed)))) (q (q (q (w 0x20246a6418b8316 0x242c48188cd1c72 0x37246f6867683b7 0x229e0a881868cef) (w 0x39840ab8155001d 0x236e00481349157 0x392a474c52919d1 0x142c75348ed8462)) (q (w 0x1b0436388f18cf2 0x20843c88bee91eb 0x3c923c8c5b911ea 0x1f3c39c8d7d054e) (w 0x36242368b32854f 0x1b244dd89c117e6 0x23d639a8f0a88db 0x39a40a082891231))) (q (q (w 0x1cd43ea84f90c2a 0x1f5c2958e5c8283 0x313c34d42898c2a 0x149a482c7d70c2a) (w 0x2fcc58a890f83b6 0x6d418783bc9233 0x255e3d88e20929b 0x1b9e18788990dcd)) (q (w 0x1f2a25dc5b10975 0x38c07385870bfa 0x14d42df858281cf 0x26cc4b1903a8f97) (w 0x1f2a4b4c59b0ff2 0xbbc20647cb8fe6 0x14d42c1496b8f16 0x19344bcc7f10b7a))))) (q (q (q (q (w 0x1356256849509aa 0x1d8c5f98b152145 0x133661184cc92ff 0x1b9a4c0c4ff1839) (w 0x7f429046e7909e 0x54459845218cd2 0x19a40ff86a2934f 0x19de6d58676936f)) (q (w 0x11c24dcc4911fa9 0x10446684471864a 0x20ec265847293bb 0x3f1241dc66509ce) (w 0x2da45f58c850f4e 0x16c434f895d12be 0x11f401d844e93f3 0x139c34d444f88e6))) (q (q (w 0x75c45a4a038cca 0xdbc57d8b151032 0x226c58889ab1352 0x75e3f188030ff2) (w 0x33fa161c2c30149 0x117c7a5483b9076 0x24d60948934942b 0x3520f0c1e11331)) (q (w 0x1e12516c237064a 0x19a42fb4a379746 0x21745e245f78fc6 0x3ddc0f88f5e9493) (w 0x6660cc8d6883e3 0x3e32525c20703ad 0x8445254a4f8cd2 0x1fe44d989630d3e)))) (q (q (q (w 0x292e3f185b50f9a 0x43a41d0839d07b5 0x200c41f8b7505ae 0x292a1cec8d911e6) (w 0x3446d43db8c3a 0x157c018860291b7 0x23ce3e68c1e8063 0x16f479481f11c75)) (q (w 0x139c3334a4b8a6a 0x18743ec80c48ccf 0x2bec70140c59006 0x7843c34a5195e2) (w 0x88481c41e18ec6 0xb425b843494a7 0x1cd44398a54805b 0x10d65788b69082a))) (q (q (w 0x12de49788c90d11 0x3a822a4c5491401 0x120e7ad85890906 0x86469f83dd2199) (w 0x2326106901090e7 0x37a22a3c7d50a8d 0x2bd42b8856f0f62 0xe7c50e4a5b97e6)) (q (w 0x14ec6354a5d9506 0x2c6c2db8a9494bf 0x1bb241ac8351572 0x80451c402d805a) (w 0x1834888420193d2 0xdbc0e14a618a5a 0x97c64c834c8387 0x127c8124a6386a6))))))) (q (q (q (q (q (q (w 0x26ac57d800710fe 0x1f8c3fc89b318fa 0xb5c5ba40078f9a 0xfd40354a679de2) (w 0xfd64258e7e80d7 0x20d20ccc3330331 0x884146433382be 0x20d62e68b80851b)) (q (w 0x42520dcc5c10371 0x14ec3654a698fb2 0x219e29e88668d97 0x2632535c7d71ef1) (w 0x213c00b46438c86 0x78e3ed81e2802f 0x23a4c6c7db202d 0x135c26a408f8b4a))) (q (q (w 0x27762d289dc89ab 0x1152136c85904d9 0x164414444558256 0x1d5e20a87568513) (w 0x25fa0a0c5a50281 0x127446e497f8fd2 0x1b863ed86e0893b 0x218436d862710fd)) (q (w 0x254424788030f9a 0x1455346db918a 0x58461a857291bb 0x1d8c6a68e63139e) (w 0x5862ce86610fd6 0x411a2b9c4ef2135 0x131c4ca4951824e 0x1a6c35382d70efe)))) (q (q (q (w 0x3a3bfc89b116a 0x25c0e6499582a6 0x7361ef8b2f077a 0x3e6a1dec84d1e3d) (w 0x215c2034a85823a 0x41fc53b4a878772 0x1de254aca7f14da 0x116c0f984e305d6)) (q (w 0x132c45a445b82ae 0x131445a44c98992 0xb5c37d44c7898e 0x85c0f742d385a6) (w 0x14ac5aa8ef483df 0x220e04088828997 0x103465d8d9d06a5 0x2bc46b248b5950e))) (q (q (w 0x3b7c0074a8796d2 0x11543e48ee49573 0x3ce222ac70f0e06 0x406a56cc5370c5a) (w 0x4ae0958935004a 0xa42572cbeb1f99 0x153c2a8852d0a5e 0x54c2e48fc095d7)) (q (w 0x2be638a885c95ef 0x33fa584cc8d0d3d 0x10542a78a55094a 0x183430f85029633) (w 0xee442b88b48a07 0x253c21048b5846a 0x2c6e09281888843 0x2bc43a182ad11e5))))) (q (q (q (q (w 0x6ac0eb42ad95f6 0x18242f9869f1622 0x166c4d9896317d6 0x198453341ab8cc2) (w 0x17ce207894883af 0x218a05bc31d016d 0xc761ea82050cd2 0x1b863708d5f03c5)) (q (w 0x193624884950c99 0x726106839f0391 0xe7e273843d187d 0x2c9e273843f1971) (w 0x14c632d853116d9 0x2624247874514d5 0x21fc0e1881c8e8b 0x3cb24c4c8030f9a))) (q (q (w 0x3a72595c4f90c3a 0x1a8a59dc7d10fca 0x127c40c4b3d89ce 0x1d1224fc6190d36) (w 0x17244d347459196 0xaae15583049683 0x2ea182c4f90cad 0x2da465e8a550876)) (q (w 0x2ee4d98c7d1356 0x1e1a5a7c06308f9 0x311a5aac81b0552 0x13748444b5781fa) (w 0x2d6e551800e89bb 0x12c428f84d71339 0x2ac03680d30196 0x195619886548197)))) (q (q (q (w 0x31dc06984b10149 0x101a052c29d061a 0x102a186c3bb1096 0x87642a8407043a) (w 0xeec3738cbb0635 0x2eb469b44b18642 0x26766568a588dcf 0x324a5b1cfe114b1)) (q (w 0x1d8c0764b6d8942 0x2cbc6568d9a96df 0x1b1424b43df87be 0x185c55746c58d96) (w 0x2df64268bfc8d97 0x384a46ec01111b9 0x20f426783a108c6 0x280c57544cf95ce))) (q (q (w 0x1f9c2cf87f89703 0x110e2218d4c9707 0x31425c2c1531429 0x1f5c1d28c6d0f5a) (w 0x1854352895d16d2 0x25364a68c809713 0x9ec5c6c0751d91 0x212c6a28d2c9723)) (q (w 0x29ea5cacebf0776 0x2e665378b978e42 0x2e6e1dd84b10819 0x3a5cec6150aa1) (w 0x293a5d1c12f023a 0x19841444bab92ba 0xbae175877a8513 0xae644182b90301)))))) (q (q (q (q (q (w 0x954529828d04f5 0x1724601477b86a6 0x294e6738d169107 0x2ebe08b814d2161) (w 0x138a5dcc5a71dad 0x2ad2271c4510cfa 0x35da55ac7e70fca 0x1d343964bbd8e4a)) (q (w 0xe94266472d8f36 0x2f263348ae68e9b 0x2f466368c891831 0x127c3bf81d314c1) (w 0x19a444d90e90d3e 0x258c4d48b151006 0x2bec43f82b11366 0x1f8c3e887f91356))) (q (q (w 0x3ba0e9c6150b4e 0x29a41d040ef8c3a 0x2f567178a5894c3 0x2f5e1eb83d90741) (w 0x1dfa5edc7d11771 0x2c544b1887f093e 0x26a44d981ab15f6 0x1fe41d383931356)) (q (w 0x1f343f1859b1622 0x409a0d5c61d1006 0x227c588425984b2 0x187450e477f9136) (w 0x8c007489f8c2a 0xf161e28ab097bb 0x28ba558c619203d 0x19a451746638cc6)))) (q (q (q (w 0x2f9662c854e97c3 0x15c2421c8430d3d 0x14a42c1457198f6 0x1414432843b0cb2) (w 0x2c02047c615011e 0x32c2282c8050cb6 0x244c1dd8d370c0a 0x13e420d8dc114b2)) (q (w 0x163c53a8a6f1922 0x212c75f8ccf0e1e 0x29dc52387ef05ee 0x196e662853f0e06) (w 0x29dc667814114e9 0x35cc4898f188283 0x103407a8cbb086a 0x285c11a88b50772))) (q (q (w 0x29d442b88650c46 0x504539852b11c6 0x105420d85ad14b2 0xcfc53b87db148e) (w 0x1c44662865b14fe 0xcfa0a0c70314f6 0x14ac30a859110ca 0x1c0c53b800514fe)) (q (w 0xcfe53d8711027a 0x41ea20dc7111aed 0x2bb423083d107a6 0x32f44e88911162a) (w 0x161c2c486590876 0x14b44988a2f02a2 0x1f6c3d387ad0f62 0x544517446189f2))))) (q (q (q (q (w 0x7d410281830cb7 0x25842a986a301ea 0x22d64898cc916d2 0x624471c1531fbd) (w 0x10ec11588670b12 0x107465e805b13be 0x161a498c4f91a32 0x22d432c86690cb6)) (q (w 0x11841b88a171262 0x22aa230c4f90fb6 0x28bc0a8821712ea 0x61a498c6590cd2) (w 0x8ac471c18911c6 0x346420e805b13be 0xdc450b8931116a 0x29b423085290a7a))) (q (q (w 0x13e40478a7f07ea 0x324420d8a75184a 0x29cc38785cb14de 0x1f6c0a089fb067e) (w 0x1c4452387ef0a7e 0x5063818a7714f6 0xcfe1168f8710b9 0x29b439f832714b1)) (q (w 0x377453f83f51dee 0x257457d833f142e 0x62430281f50d42 0x28bc49a81291e52) (w 0x54c0a68151001e 0x29d427c870314ee 0x175c3878a6f14f6 0x29c429a87ef1f8e)))) (q (q (q (w 0x2ce471443278282 0x4a4337433f8a6a 0x1c0c50a833f1fa6 0xcfe29a85d70e1e) (w 0xcfc0a88be1064d 0xc9e0a08a7114ea 0x24540c4821f13bd 0x38a420789351112)) (q (w 0x40ea19fca6f0ac6 0x285c30e8cf312ba 0x29c45d381250492 0x2b844ef44618e6a) (w 0x8b448a81891dbe 0x18742b38a17081e 0x19844018aff0c0a 0x14e42cc85d709f2))) (q (q (w 0x34a40df86d2916b 0x285c22a8fd11d06 0x29b41aa81c914b2 0x118419f87c9116a) (w 0x166453f87350faa 0x175c1938a73003e 0x1c44523870314ee 0x29bc53d8a7509f2)) (q (w 0x7260a08a710e1e 0x2bec58a839d1c05 0x244c48881ff15e2 0x182403490931c2e) (w 0x16cc4018aff0c32 0x4c42cb43278faa 0x285c193840f0ace 0xea457f86050c3a)))))))) (q (q (q (q (q (q (q (w 0x1f543f586611006 0x29dc00f8a7f0e6a 0x291c03484f914e2 0x25e2193ca6f0b66) (w 0x270432c8c3915ba 0x16cc27c8ddd15fe 0xcfe40187d50e6a 0xea600781571429)) (q (w 0x285c21b8a851372 0x18745258f290abe 0x291c53b833f0c0a 0xc9c539853514de) (w 0x1c3c53a81c913f6 0x29c4381871114f6 0x338453f43278282 0x1c443f787ff064e))) (q (q (w 0xe82193c1c913f6 0x10f41d3839305e2 0x31bc2828cb50826 0x18741038ca32026) (w 0x1cd42d9806909f2 0x1fac41c433f8faa 0x1a8c21e895b15ea 0x16cc03484f9187e)) (q (w 0x277c1d68a2e887b 0x151a22ac20f03fe 0x104c4ae843d15f6 0x115470b86a30832) (w 0xcfc50b86610ffa 0x7c53f8735198a 0x16cc19385bd14e6 0x13e40e489fb00d2)))) (q (q (q (w 0x29ec3888a4714ea 0x1c3c537870314ee 0x50620d814114e2 0xe1c1dd8e3514fd) (w 0xc9e4e18dce8393 0x230a19fc20b0189 0x1e8c62843bb8fae 0x1f5c3ea8aa68827)) (q (w 0xe7e2cc839e8833 0x1d7a0a0c7090281 0x47c1a842c5858a 0x191c603441b8662) (w 0x2bc457d84d0887b 0x296222ac7350faa 0x16f42af44619dc2 0x4c472444d18a6a))) (q (q (w 0x9ec0c1450594b2 0x1c0e4908a608b2f 0x268c1a286d71b09 0x20744e389bb11ca) (w 0x1f5c311810d074a 0x15b63eb856c868b 0x115421a854507d1 0x357c6ee43e98e6a)) (q (w 0x1cd420a8a5088ab 0x1b5e76d800e8a8b 0x2962384c9951cc1 0x1694047470f94a6) (w 0x1c240a68e60811f 0x10743ab89128e13 0x3c02381ea8e23 0x25d44d390731e8e))))) (q (q (q (q (w 0x375a3afc22102a2 0x35e455c47ef82a2 0x304c09183b920e6 0x258c8054839845a) (w 0xd361a68a58916b 0x165a461c8030639 0x165e10f8ecb1d76 0x41cc0918ebb1571)) (q (w 0xe1c1e148e58b96 0x296248ac6151962 0x406a472c22b11ca 0x1b4e6de81330da6) (w 0x2192498c65912f1 0x1cd43ed8ddd12ae 0x13a4705847290cb 0x2a4a49ac9991226))) (q (q (w 0x360a4abc5a90b66 0x151421a8949070e 0x10d620a87db15e2 0x1854432c41510c9) (w 0x27ba4bcca3f1486 0x1f6c68e40bd817a 0x86c42a894c9347 0x28ec4bc8a32929b)) (q (w 0x23142114979946a 0x231658b8dce8847 0x8ec44049d1a12e 0x50453c4a1590ae) (w 0xfe224803e94a3 0x1d8c3ea86c915e5 0x29ec53c8a7718ea 0x26ec27a891894a7)))) (q (q (q (w 0x1d8c39a894f1646 0x246640186c90fd2 0x18643498a37121d 0x1fa484b89431232) (w 0x243e39a88030d92 0x16a429581610775 0x243a0b0c8030c2a 0x92c3db490f8ec6)) (q (w 0x15323dbc2f90e72 0x246629585910c2a 0x253e0028d3d14fd 0x3aa51bc3b914b1) (w 0x1652075c7f10a6a 0x318c84b44938926 0x96c1db834a8b2b 0xcbc1ee8d6094c3))) (q (q (w 0x14a445043b98772 0x21c762800e87bb 0x3b2c4d3815100f2 0x3c3c52c48a18282) (w 0x262e4c58a58950b 0x1f544878b171bb9 0x124e3198492921f 0x3d4255cc7ad1cc5)) (q (w 0x329c52c4add82a2 0x18540e98b1095c3 0x11443f741d38b4e 0x102c58584068fdf) (w 0x5560aa85849617 0x2962228c4511f69 0x4c452c42838506 0x2c8e28a8b7c8263)))))) (q (q (q (q (q (w 0x2962298c6090a61 0x1fa446141238246 0x2df627c8cb69187 0x3b9a198c33114b1) (w 0x159c369901b0dd2 0x2772374c5610f92 0x377c3c549dd96d2 0x7a40e64be98ed6)) (q (w 0x736597831919da 0x7a65b684f108f9 0x1f5c49e89c71915 0xc6445481b68633) (w 0x94452c41b78c46 0xc662bb8a5884a3 0x29621a5c34b14b1 0xeac52c434f869e))) (q (q (w 0xede1db8a588757 0x29621a8c35114b1 0xcd409a435386a6 0x45e08b8a58826b) (w 0x296208fc11f14b1 0x4cc52c4127824e 0x95612a8a588267 0x29621a3c34714b1)) (q (w 0xecc52c432f865e 0x95e12b8a588767 0x296212dc25b14b1 0xcd4131425f84be) (w 0xd261a48a5884c7 0x29621e3c3c714b1 0x351452c45779826 0x146e28d8a58927b)))) (q (q (q (w 0x29625b6cd7914b1 0x25ec52c4917922e 0x251e4a38a5892f7 0x296249fc93f14b1) (w 0x34a452c4bef9892 0x11d623a8a5897eb 0x29625fccd3514b1 0xcd41e642b5856a)) (q (w 0x2ff66b58a58879b 0x29625ffccbb14b1 0x34b452c46b58d6a 0x300e6588a589803) (w 0x2962452c8a514b1 0x374452c496d92da 0x2f365e68a589817 0x2962346c68d14b1))) (q (q (w 0x379c52c49bd937a 0x2cfe59f8a589827 0x296260bcd8d14b1 0x3e5c52c4c1d9baa) (w 0x308e7978a58983f 0x2962614cf3f14b1 0x3c9c52c4c2b99ce 0x2efe5df8a58986b)) (q (w 0x296261ccf3514b1 0x3e6452c4c419f46 0x311e80c8a58988b 0x2962589cb1314b1) (w 0x3eec52c496592ca 0x312e7298a589893 0x296258fcb1f14b1 0x2f0c52c4bc19782))))) (q (q (q (q (w 0x16602c8a589787 0x2962627d07314b1 0x40bc52c4c599d76 0x2aee55d8a5898c3) (w 0x29625dbcbb714b1 0x422c52c4c639f6e 0x31a686a8a5898cb 0x321a2bcc57914b1)) (q (w 0x117452c4c6b866a 0x287e50f8a5888bb 0x29620bdc17b14b1 0x113452c4195832a) (w 0x2ece5d98a58889b 0x2962242c48514b1 0x2f6452c42dd85ba 0x29165228a5897b3))) (q (q (w 0x29620d6c1ad14b1 0x27452c4c6d9d06 0x26164c28a58813b 0x2962020c04114b1) (w 0xcd45b5426d84da 0x1ed63da8a5896d7 0x296239fc73f14b1 0x3b9c52c4c6fa02a)) (q (w 0x1d263a48a5898f7 0x29623c9c79314b1 0x443c52c4bb5976a 0xcd619a88da9907) (w 0x296246dca6314b1 0x254452c4a6395b2 0x2b6680d8a5892a3 0x2962642d02714b1)))) (q (q (q (w 0x1bcc52c412b8256 0x1dee3bd8a588de7 0x2962441c88314b1 0x87452c4b9b9736) (w 0xf7e1ef8a58843b 0x2962186c30d14b1 0x96452c441b8836 0x12c62588a5884b3)) (q (w 0x2962373c6e714b1 0x2ebc52c46558caa 0x7260e48a58975f 0x29625cacb9514b1) (w 0x1d7c52c4c87a16a 0x20e641c8a588ebf 0x29622cbc59714b1 0x1b4c52c4915922a))) (q (q (w 0x10d621a8a588da7 0x2962644cdb914b1 0xee452c4a6194c2 0x1ba63748a588773) (w 0x296655681411551 0xca25a4cb491aed 0x2da43e880dd1426 0x1eac57689ab15e2)) (q (w 0x21043b58769107e 0x149a06ec9a9162a 0x1c0a194c6c90ec6 0x1cd43c18a6b0f12) (w 0x2c544d58afb1006 0x149e4d88c531352 0x2f5a3a6c6230e99 0x149a3c4c6750cda))))))) (q (q (q (q (q (w 0x132423d45279ce2 0x188c26644c7898e 0x78c5e98d0e899b 0x20b441787330c0a) (w 0x13f63f184fc9427 0x17ba0d1c5f90345 0x1e8c85545ef8ba2 0x18747548c188bf3)) (q (w 0xdee1bd8a788f47 0x14d42e0864714f1 0x2bb41bd849695db 0x29f21bdc535106a) (w 0x14d441a4aed81c2 0x340c7948b6a906b 0x162c018849697a7 0x17043dc8f2916d6))) (q (q (w 0x2f4c018c8350a6a 0x3e4c32c85350b82 0xd2a5e9cf93176e 0x1e6406782c3057e) (w 0x2c143de8585009e 0x14642e086c508ae 0x216411f800f019f 0x20d428c906d0d7e)) (q (w 0x157c6258bd30cb2 0xafe2e087b50a6a 0x23345f9890b0651 0x294c6e68e2312de) (w 0x2d40968a7f1006 0x28bc33a866d0d92 0x29f453b8a7b13f6 0x3c52586c50fc2)))) (q (q (q (w 0x157c3da840f057e 0x170423585691896 0xdec3778f0d0a6a 0xafe5e98659106a) (w 0xc468180e302b1 0x19645e982bf066a 0x1ebc7268588857f 0x5662e086c502b2)) (q (w 0x115c2e0858b0365 0x2164067823e8367 0x20d428c906d0d7e 0x170429a855f1e52) (w 0x2b5c4298948819f 0x43bc53b42c39592 0x29fa194c9cd15e2 0xb0c4df8329212e))) (q (q (w 0x29ec161c34b048a 0xa7c1bb8f6f1062 0xb0a194c40f033e 0x8fc0968a7b07fe) (w 0x1de414e82e11296 0x3ff40dc8f4309c6 0x33c1948603092e 0x6cc2c08049009e)) (q (w 0x157c09a840f001e 0x1ee43de87f11e52 0x3c3429a85c102b2 0xafc41a837b0dde) (w 0x19e40188fbc819f 0x1ed4071858b092e 0x3641a85c1001a 0x4d2018cf93176d))))) (q (q (q (q (w 0x3406780311e52 0x3a006c5350b82 0x54c0d940318d8a 0x20d44868119001e) (w 0xa0c3f88aec819f 0x47401880cf001a 0x1704067800d1e76 0x17042b088350a6a)) (q (w 0x1c9463d400d8a6a 0xa84075800b15da 0x393433e9023029a 0x125c2c580e30b82) (w 0xc600686390c5a 0x29ec53f84551b99 0x29e420780cf94ee 0x38c81185630062))) (q (q (w 0x170424b858b0c8e 0x18b431d86050a6a 0x2f72018c00d0c72 0x3d5c071c48b160a) (w 0x38a075c5350856 0x3ac06740e38aba 0x29e429a8563081e 0x393433e864701c6)) (q (w 0x14d42e084971ffa 0x18e4316863b0c0a 0x365de8031001a 0x2e345c88b130305) (w 0x2cd45ca4031982e 0x88401840e3955a 0x2f8c44f890e8063 0xf8c2358aab1106)))) (q (q (w 0x172404485770ad2 0x392075c725154e 0x341de87971efe 0x4b600882f6823b) (w 0x126c21341598ad2 0x2264428805702ea 0x3431d87970452 0x28bc53685b901ca)) (w 0x29fc53a8a7114e6 0x5660ac8a7e81cb 0xe581ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,911182206521532697968395288639),(2,16979255381),(3,4612231002365979336774),(6,123709488275657),(8,139102516093015),(11,9335137985918171078813),(13,1843241),(14,1153027618821628061),(15,9335079439123485098071),(16,7969754638899999875220),(20,66800826099900788803485832),(22,71335072983978957723697293),(23,1139534415212847257),(24,7969898769481171410996),(28,4169428083102930624585),(30,436884902009806879),(31,2292167327157487853287933605117991),(32,8707894651364685422644),(43,9445872500154771898583),(44,8265100717856723771444),(53,1117015866312695895),(62,62871559003799854209179781),(70,47189460025189667374672626098035130385),(71,4990007617579657207836815506710601),(72,99135643847059385736175621),(78,9335137974921444188212),(81,711654512695975969),(82,3914977999496187675971710406951044),(84,508963389251969097),(90,12885893145),(91,132503634845841),(93,513186687580872880631869121923691695382548),(94,8855337954478413062225),(95,549707643026093256057979797638),(96,1004398385019617423),(98,37782510954694208404062237),(99,8377635456922900705291778294169650),(100,139100905013276),(101,39881383628527908515178591336019402887),(102,4612194981816908103728),(103,9298240002411421466692),(107,92914571714612),(109,1121515609998917656),(110,34437981685325965693753933373532810295574884950047),(112,10201538613),(113,5132043905022919171695123624427572),(114,52592848490754986176151582),(115,609134811717862121814629720211),(117,310373245934651144499535269562085249024052),(118,279807697917627081478013059104),(119,37783211944479808718888989),(120,116010960257179),(123,2515249074903823188992562502352900),(124,1842018978516606982),(125,9445602263833009979551),(128,954848886466486293),(130,495227098475293022528681279516),(132,4169428086951623770150),(136,1080947480969355317),(137,2140029502325107515398),(139,84122639949876),(141,16712081633),(142,9335137992516717682876),(143,117107988783156),(145,86321931657268),(147,84122639835188),(149,7969952790684990742580),(150,139102583201879),(152,117108525670452),(153,117107988668468),(154,5756068780064155664437),(155,626473226044032464684051505287),(156,609134207144267341509550129302),(158,1376352),(160,2040039),(161,8052963399303364421297108674666500),(162,37480131907821365579317276),(163,9335137974922853712048),(164,139104932864215),(170,8191327264457341788307),(172,8322490455),(173,15369314424),(176,37783101291041913840508953),(177,13208377720165358035017),(182,2031735),(183,1130522268155822230),(189,9445872497404247441460),(197,389298647768720209674456344162082752798742),(199,6815166954715201037145109479039009),(202,7121204408210624249908),(204,968376734893375635),(206,1720437186572705854),(209,995397782834741403),(210,65287897906425674170875920),(211,995397782834733202),(213,309521583406480147754992959517),(214,1139536062601035828),(215,13577312605487772540976),(218,9445818439364976574623),(219,309511609325593316669022961676),(221,954846692007116853),(222,435803256654214220941869826184),(225,32945590051500394952376348),(226,1720443782971269151),(228,3914973029902050117119824806281247),(230,544756488549490769625015885969),(233,563016480385048607),(235,14093875487145215057967),(236,309519165776233357734404456468),(237,115464480452784681483092044),(240,35063018219430295808540720),(241,13134568225872584286281),(242,14093861976347406360607),(243,725165861937610782),(244,63144982739655388049826785218536218632),(247,67103463518287554891948182),(248,9187478466036428349572),(256,8264852992934283845665),(266,16711491684),(270,9187564022333177069620),(275,2352999702199645290908320149012500),(281,37783285803521946684211241),(291,3547457),(294,7221260810945512785523048309915652),(296,95119098552372),(298,92919806599220),(299,125905424130100),(300,846771847970201652),(301,125905692565556),(303,125905155432500),(305,1026915284114505781),(309,16710926408),(310,8892344059557773041716),(312,1139516821416157343),(314,1010265461698397453190225461277),(315,114852565098911130903347229),(317,716156463525970052),(319,1080966726785761424),(320,138548934615101),(321,1013428127953821748),(322,9298194926832661831741),(323,30226466255621554296102916),(324,4612122915425703165972),(325,3449191),(326,7121204408210355814535),(327,1616854395545960510),(328,27203967239142594794635270),(333,1008916273667170389),(336,999917878962077875),(338,1693419988264460376),(339,111234310031324049505558573),(341,37480722248663321169764398),(342,126035128925842852216061997),(343,37480832969667857997201445),(345,9445872497404247769248),(346,124807187562548),(348,534850851397385166723711402130),(349,9445872497403912134830),(350,99136381775375726545518600),(352,900803496478711893),(354,1135037413527748797),(361,13208400238161615642671),(362,279807698323468965197577322528),(366,9335174021312259760180),(367,16980279383),(370,1657386790648406055),(371,85770296369245),(373,131407076245695),(378,4612194981816908087344),(379,16980295892),(381,111225787599526599590420497),(386,2454463750954141640927145320063008),(388,106389051208817216156344337),(390,9335174003719872446516),(392,77380587498748243787415740),(396,869292595154722868),(397,132504104681649),(398,36876591366747332578648095),(403,1909594969065955388),(406,15369314406),(407,12550823988),(408,12013690932),(409,1117010368754556953),(410,702645114753835061),(413,77380144848943670346776751),(414,83569326497816),(415,37782510954694208404037649),(416,139101174472756),(418,20771662180297450013018200686637498397),(419,103915862663220),(420,103914923008052),(421,103366039732276),(422,103366039601204),(423,97867541938228),(424,846774597487591476),(425,103365100077108),(433,124825391327876395779563582),(436,4612240023311276949550),(438,14631403599),(440,2292162378420272540184352588832797),(441,136904566513775),(442,105016045453470),(444,15301812341),(446,7261830583424462606339795325353990),(448,1108009767241474203),(454,31133566511758590756855830),(455,3481959),(459,954846689523933237),(462,7748189989271539518900845339451422),(463,29319919505397218072068104),(464,3320765255823988736044),(465,12618036867212637823049),(468,69823436044574056642658436),(469,106115557187636),(470,1153027618150523025),(472,71938096867584744782872718),(473,139100906020916),(474,106113677393950),(475,106115557072948),(476,9224241334397867106356),(477,37783101264015368273960980),(481,126035128817741066922393660),(482,1139533865389334624),(483,139100905775156),(484,139103053660317),(486,1135011021691519029),(493,37783396411923843812401177),(494,4279875657779536195596811435114516),(495,8449478085501089120308),(499,13245325257006199382081),(500,69288544868725441329164939864987697205),(502,8191345248066774179987),(505,279805582297411222430007156758),(506,1139547609352380569),(510,564565339910031754699635097632),(516,1008911880922538080),(521,2535595865248236575052927720718368),(524,125358553669749),(525,959370085729984564),(526,99135496273106795925676049),(527,9445746381770133455005),(528,63144901610016973332370042797693640708),(529,30226466282644251840389124),(532,7969898751339095335045),(535,29017724957496355706208286),(536,7261914762440181370545341903478852),(538,1032479775865289179032518729780),(542,571996308270952321763145040020),(545,115465624173440747573067846),(550,1139500876215558196),(551,6653437517734217381477503140962372),(552,65289927291497307480203399),(557,39881505377466680951602715807198593159),(558,9335065917327406268468),(560,77681453790995006733983796),(561,14093861976347406483503),(563,102763159216205216163799060),(566,7727890247903465320234632484626505),(568,77380144655278989489971345),(570,1031422181135917108),(572,7261830582517768241628823444324358),(576,16643711061),(577,74357424381469331744276617),(578,139102516387892),(580,85767611654165),(582,28715308972093318854197292),(583,224306412503116),(585,9445872508401713111253),(589,1153060606586691772),(590,37480131907821365780660252),(591,7708187196958725059795520710180941),(595,633901773380077451713015414940),(596,126035128835749417312296977),(597,1026935627428962436),(599,1787975784867209222),(600,1139543209829343284),(602,972865490711019541),(603,34155954888307702462160927),(605,37783396506501086663909393),(606,7121298999746992775313),(611,945885326543469931981370368008),(612,1720443785253085255),(613,2353014556271264705351282738774036),(614,37783396371386499900612628),(615,519972228317374269924244002286638545190956),(616,1121517267924459716),(617,129661352860747545828704270),(618,76171514123198172359172303),(620,609134207144267343705889005718),(622,126457260597391),(629,1860078462909079646),(633,9445818439365110792337),(638,4612231017761356890200),(640,7416311777694326096007),(641,309518863286488021993932832784),(642,959372834509135924),(646,141302345244792),(648,240188780772721990180415242260),(651,8620331124837915842704693195817036),(653,9445818439363969941556),(654,7708157486397560836224291328073801),(656,36574064763938495931867165),(657,8855446084306689687696),(658,1080987069898621072),(659,8458698249295653547034124026028085),(664,309520676712101926535529283616),(665,36574286151886228425007126),(674,126035128889805807785943100),(675,14020088505353087230043),(676,9150539907249797234761),(679,12544200349672429617172),(682,10201079849),(683,2352999702199755993894608833871892),(684,9297861653862831333392),(694,2535603288354815978322932972199996),(696,240188780772721991279255486486),(697,106389051190801168647921696),(698,255046177048825345263880806473),(699,7969862720892540354612),(700,3002106142924628551719135365234740),(706,999917878962077846),(714,309519165776215362030210318416),(715,7969709596305851031604),(739,140754200223945),(748,16711950537),(753,60754426109895166410244228),(754,1720497661591560295),(759,1013427024684064916),(760,102762974739760578751537172),(761,13134969058334853603364),(763,36574286196927722256850973),(764,1612356293946564646),(765,114852565098911131306205244),(768,8191322753158112985223),(784,117108257234996),(788,16711024740),(789,487303957835889037671412652044490075652140),(792,77379554476576516559077533),(794,121510330744989),(795,11275280437),(801,139103321989277),(805,135802303709236),(806,1135030266232471759),(808,1135030266232471708),(810,103364361871412),(811,299617157098822182934153920544),(813,118207768879134),(817,86867928932439),(819,106389051190797869844267039),(823,1121514519011033236),(824,309519165776233378077987217481),(827,32705024227065948947923876781898579902540806684704),(829,309512818362206001125912772628),(832,9445602263833949544608),(833,9076784491345179041942),(835,8302025743299115630788),(836,1612350795918647366),(838,8412688192242478899252),(839,113945870729697660785958941),(846,348481215165968094938863262662740004241440),(851,4095641104608263618604),(854,74357239909522245437104278),(857,279805582186631672750512930848),(858,9445872482558625873972),(859,1860048775423967270),(862,108205022599516815476056137),(865,871543943390394558302225358921),(869,9298113844446847803421),(873,990910679572586548),(875,65289927079801733359214724),(877,517249969361711969283114605550971835072558),(878,7969952822025367265413),(879,77379554481079565961142425),(880,309517654618958857042471329865),(882,139104932864213),(883,77380587593326033307500596),(884,8117540287060978597940),(885,31133566511758590756855849),(888,4538250364688819142700),(889,309521584181274922949278072861),(892,702645111263600673),(894,255041340828965986292243947524),(897,63140865403075486146672815893079564334),(900,8523395679932774555780),(903,65289927318511755197464628),(904,16783471068323683840258472132265410577),(918,42540326499458052055446463126814720168),(920,7969952822025300254868),(927,65289853518031261231382580),(930,63140865378312755503447191163391819820),(931,479138177930515798609710892115968888504352),(932,1157564209300668468),(934,37783396371386499430850580),(939,126034243351507530727104548),(943,4422100148679919539985870950178868),(952,72845455265533977341075592),(957,337597330710413533495830922504601859162164),(959,477898053803740949861989318744),(960,626473528386311963368935227592),(961,13909394535610311344207),(964,427883750270271519),(967,106390084249003342296588320),(968,9445818456958974992544),(969,972894630654926900),(970,14020088508101261893661),(975,77682782186268939932614833),(977,37782510954689810357551133),(980,9445602263832808644761),(987,287236245327359959558202499117),(991,139103053717710),(997,8523395679382884892825),(1015,7969961827575354613913),(1018,136904298897532),(1021,1130533264211607716),(1027,8302007698660009361543),(1032,7464233777429770628539699872514124),(1035,1008911876090142745),(1039,1711436585126035516),(1040,77380144799408473029337248),(1041,954868682239672373),(1042,3579096234049587757100),(1051,3320765255824458637356),(1052,7969961819875820380212),(1053,34897009079565269332275619612012537698494179229700),(1056,210014103650366),(1057,33249039131141550371225632),(1058,9298185943824139460677),(1060,1040455223410417817),(1072,37783101318059662709833774),(1073,302093036476403157884106948640),(1074,37783101282031965873807433),(1075,9076770979995400216723),(1076,218254266122244),(1077,213858904293420),(1078,222652312633348),(1079,10603733055),(1080,224851335888900),(1081,58337201659966613343051918),(1082,1135030266232430748),(1083,12885336089),(1084,292189214410294069842731008032),(1085,309520072249196622820569219104),(1086,534854480019500388186961190964),(1087,1711436585998581852),(1088,77378373619193386508279909),(1089,968384431541919796),(1090,123700897292340),(1091,103366958029716727928602697),(1092,7969957318475283374213),(1093,8265145769249046364316),(1094,139103322218702),(1095,1153060608667254907),(1096,968391028141875336),(1097,1153060608666992819),(1098,105563317338165),(1100,139101174472878),(1101,563016480183746622),(1102,37782363340203724858834988),(1103,954848891298914397),(1104,75263602232830542080057489),(1105,3350811),(1106,7896012694752540540980),(1107,7969961801734012739720),(1108,3547421),(1109,8523395679932774604932),(1110,279805581965306777060258226184),(1111,3547423),(1112,869283245211238424),(1114,129660873245406027023900689),(1116,3252519),(1118,3350823),(1119,14020088513049064284205),(1120,869283249036984348),(1121,37782732329136093173129247),(1122,1724947384343765052),(1123,217707194990636),(1124,309521886338924840862033125405),(1125,224854020571180),(1126,216060075294796),(1128,106389641527147773028409361),(1130,3350833),(1131,13577312605487772336145),(1132,222657145061452),(1133,1031427678694064180),(1134,1139536058171293783),(1135,35062427851553545898213396),(1136,900825483422638105),(1137,65289927079803932852240520),(1138,9187446908949172985908),(1139,3252537),(1140,9076770979992178516051),(1141,15237519560026333241417),(1142,9445818439364976550033),(1143,15436013655),(1144,1085491220221452497),(1145,1711436585998581820),(1146,37783433377474536360624208),(1147,13208364209366677250121),(1151,8449599694788474642580),(1152,1720443782971244575),(1153,3252551),(1154,309521885637935051963451965500),(1155,125355601207437),(1158,990909029500002437),(1159,309519165776233378077987225672),(1162,1032479775422549306864979968052),(1163,7969952822025031721012),(1164,102763306875732796166021188),(1165,1693422187489181784),(1166,126035018123768025208995866),(1167,75264118773201901591314632),(1168,14020088513050473570349),(1169,12617969311018800898073),(1170,3318097),(1171,4612194981816908087334),(1172,77380587593325485431103688),(1173,9445872482559229943961),(1174,1720439936224075835),(1175,14093821435703147896863),(1176,1121514519011049567),(1178,125732454690519236097941572),(1179,302091525540503080380547072032),(1181,13208400242012121243686),(1182,77380587629359780008001588),(1183,97868145918004),(1185,1720442134777831503),(1187,1153060604707446836),(1188,13134644792563807584292),(1189,4422080338314117699579800034803847),(1190,1121528811319713949),(1191,102762974703728482190598164),(1192,7969754636150750879796),(1193,1008889885857685557),(1195,954873078675611673),(1196,1134992872366907445),(1201,3514721),(1202,564565947324785437817053544500),(1203,106389051190796770332639261),(1204,36574359997414817252696144),(1205,911201247287785195743283626064),(1206,1031417233333706804),(1208,1720439935486115902),(1209,3481957),(1210,972865490711134341),(1212,5111761500255671967694568114815006),(1213,968391031027605556),(1215,1860048775423770686),(1216,106389641527148872808505361),(1218,7859218306690127700020),(1219,12987016787981636984849),(1220,7707625170970856638685789620125724),(1221,7969952809927987896372),(1222,13134536697925339783204),(1223,959350843269857414),(1224,117108257235078),(1225,126035128930331057606770765),(1226,968358042658816132),(1230,106115557081140),(1231,1720442135448969278),(1233,30528955996469639669587993),(1234,125358553636981),(1235,7969961819875954598024),(1238,16644571177),(1239,1720442135985766462),(1243,12986944725439259861017),(1244,123160269267102),(1246,7969952817075350298676),(1247,138553766912117),(1252,77681785940487368946647176),(1253,77380144799411771899838671),(1256,4612194981816908365884),(1262,126034796776346090681770057),(1267,549711874229559411913618800788),(1269,12618104421207048380438),(1276,299612018463099035160114962464),(1281,12986944727638820380745),(1289,42540427933773874762235299084995108889),(1290,616562148762605031712776577125),(1295,626470203544907885590135078964),(1302,72845455346594921403482248),(1307,106115556941876),(1314,139098758209588),(1316,76171514195257415664574656),(1317,1121518367771648213),(1318,74357461301979076927676551),(1319,12986944727638819987481),(1320,2039910),(1322,102762421305909871135760404),(1324,116556286443604),(1325,8377363110718351819989349611126824),(1326,7822284264151601283133),(1327,9335160511064878801074),(1328,1031430429486719028),(1329,1013430326977044532),(1330,240188478467435059386320781341),(1331,14093875487145013731375),(1332,1711436585125765173),(1333,1711436585126027349),(1346,9445854479155769581620),(1347,126034243333491482144571412),(1354,9298185939425354899526),(1361,972865490711109768),(1368,37783027504065619404734508),(1369,2454463750954141640927145319727121),(1370,126458199482487),(1371,6494042136800291659911),(1372,292187098310480886426564714528),(1373,7969952816525661593652),(1388,116009483796532),(1389,954873080286290009),(1390,7969961819875954598036),(1391,999917878961823879),(1392,103366039478324),(1393,84122438606985),(1394,231455318515785),(1395,1720443785051881534),(1396,9335065932172424085664),(1397,6896306495139223013308140112478214),(1399,110511187443849),(1400,3416421),(1401,287236245327382477558554165316),(1402,3383639),(1403,968384431541919879),(1404,9482761497897374318784),(1405,3416445),(1406,3121505),(1407,2535603292888878138225496202870864),(1408,2535603292888878138225496202870816),(1409,2454463750953551304580541140172829),(1410,999917878961578119),(1411,12885893173),(1412,106393368044172988675457056),(1413,9445872508949119877280),(1414,1031448570488528965),(1415,42540427933789595742189732397735125202),(1416,563016480049528892),(1417,84122639843380),(1418,3383679),(1419,3137917),(1420,56494400853596210070464161118846763012),(1421,7969952794534623781000),(1422,87421443301508),(1423,7859258841833204129844),(1424,1139531116745236676),(1425,9335137992517187469517),(1426,117658348609669),(1427,255044967938511261152081117216),(1428,1153060609405583580),(1429,871547570758171728896317431833),(1430,9113664467040757555333),(1431,106115691282591),(1432,7969862721992052097160),(1433,13208400242012121243718),(1435,977347095474798616),(1436,959350843269759108),(1437,1693419987257696329),(1438,106389051217824415813804064),(1439,1153027618150424628),(1440,7933005281333752307848),(1441,1153027620096696465),(1442,58337533773424132162265223),(1443,4169459608299785142320),(1444,1013420427815624852),(1445,869283249036984350),(1446,65287639638491247896166430),(1447,99135164195684672134651909),(1448,3137889),(1449,14130642861308324216864),(1450,7708226811039982191973114649083949),(1451,210467337800197687965095346180),(1452,64987179143083960426365063),(1453,7969714099904673005700),(1454,255046176938117856474140295190),(1455,16711491656),(1456,12819210398),(1457,1031430430090666036),(1458,8053653544),(1459,8486204919017993150497),(1460,3416405),(1461,5756068781163868618805),(1462,103363288014900),(1463,279805582297442755876957323296),(1464,15827743316089871400992),(1465,14130642861308592652320),(1466,1720443785052012638),(1467,3449173),(1468,115465033841591145481297942),(1469,86867928424477),(1470,106691872982049230292566084),(1471,85768416796697),(1472,58492928121032948935642804315765243910),(1473,1693419988130127945),(1474,8523368657784918974599),(1475,8191327264457543114887),(1476,309514329519480530407497400349),(1477,869283249036443676),(1478,7969898751339229552775),(1479,7969961830871137984659),(1481,106115355779241),(1482,9335174029560140800052),(1483,16711753840),(1484,16711024712),(1485,9445872508949119631412),(1486,841837009926003066741801500692),(1487,7379386762146062336052),(1488,1724940787072729168),(1489,117108525670534),(1490,1080990368634101844),(1491,84122639433780),(1492,9150274193224595308596),(1493,15348127969073642594329),(1494,9445872508951536042172),(1495,7933005268139210072116),(1496,9445705853218019000392),(1497,103364630306868),(1498,117110606028852),(1499,117107988676660),(1500,299617157098822184033463828509),(1501,968384434159108228),(1502,16175079625),(1503,9445872513898734166068),(1504,990910129816936500),(1505,1153060607525888052),(1506,140754200223957),(1507,9335025395928627650713),(1508,14093875487145214853151),(1509,9445872508950931939516),(1510,9335174030109158121524),(1511,977365239832690760),(1512,37782510927670963318726685),(1514,77380587633869974691758132),(1516,1139546505948110900),(1517,36574359911844774595002397),(1519,9297843613625530097688),(1520,10603995231),(1522,12138371980050819481620),(1523,9335178524913900683425),(1524,115465993126339369723625519),(1525,3449209),(1526,4464557972784060899348),(1527,139100905914420),(1528,279804977834523939713378205728),(1529,3383655),(1530,7969795168547397214260),(1531,1612398075589746789),(1532,9445602264931716177972),(1533,64987179071021967939264551),(1534,968361341596360756),(1535,1026924081684217908),(1536,77380587620358628872519732),(1537,1032498816004185719276344737844),(1538,99136086568917154631131144),(1539,8043753310768959438996),(1540,4612077878329112698909),(1541,4624934147632914851794180778467380),(1542,4612122915973311488029),(1543,968358042658717828),(1544,118207768879236),(1545,1139542110049198132),(1546,9445872482559699689625),(1547,7969898751338826735668),(1548,1711436584387518493),(1549,1711436585662906428),(1550,8117535783463565893684),(1551,8449599694788474642484),(1552,9298113886230101631065),(1553,66498779337639290651852852),(1554,116561655111769),(1555,7822320290747717984280),(1556,1031427680103465012),(1557,887312490618208308),(1558,86321931657350),(1559,7969714102104837128325),(1560,16643432489),(1561,10200981545),(1562,77378373745313420347080756),(1563,302091525540489566283062984774),(1564,9335178538107838930996),(1565,240188780772721987431166410760),(1566,240188176162202194881391362056),(1567,240188780625112002195978715144),(1568,9335178524913699397684),(1569,309521886043754414385807376404),(1570,968358592548855860),(1571,9335065929424986906676),(1572,8117436673482284015668),(1573,968391031362986036),(1574,14130768977492932526140),(1575,7969961801733610037300),(1576,2535603292888472287334577115463712),(1577,3481969),(1578,36574286151890077655572502),(1579,12618009843965539008582),(1580,7969714099905276977204),(1581,1139531116677685405),(1582,106389641527147772021833753),(1583,126034501646459158531842116),(1584,309521584181274926798374248500),(1585,135802303840308),(1586,309521584181274929547153317940),(1587,3514711),(1588,68916889154713392757547060),(1589,702645110458195989),(1590,959370086669557812),(1591,9187437930889862127668),(1592,279805581928377254618262143007),(1593,8412616123095850721344),(1594,131956697178221),(1595,7047444454062500708488),(1596,2535603292888472296343975930331168),(1598,3514697),(1599,3547417),(1600,1153027619291390109),(1601,86321663098932),(1602,846766900167876660),(1603,1032498816004185719276344778804),(1604,8117540287063797243956),(1606,117658348167263),(1608,125357748035653),(1610,125905154768936),(1614,7748358370275519288229152630349873),(1616,1026930671908069381),(1617,240188176162202194881257144328),(1618,99136086609457797950652484),(1621,217709342736460),(1623,1139516821416157327),(1626,279807093454708266964170965024),(1630,99135643847065983477424198),(1633,12885237785),(1636,3481929),(1638,900799097895395409),(1639,136904298913985),(1641,106389936675054051691593757),(1642,106390084249006641569308697),(1643,29319845722928921512034336),(1644,85768417288277),(1645,86867257270295),(1647,954849988931477588),(1658,4868332964281059952614886513688712),(1659,3505273228957730586668),(1662,7969709596305985249416),(1663,3136320334185749331972),(1668,12986944728738331992096),(1669,96718234826099057001496593),(1671,102762421323924269040902169),(1673,4612194984565821653040),(1674,8301994206003068993669),(1675,972895731307806868),(1676,99136086609457797950636040),(1678,35062427820024499074736153),(1681,1026918033095172228),(1687,13208400242012121096262),(1689,9076766473646993752159),(1692,85772108210197),(1693,99136086568917154765414417),(1695,106115355779217),(1699,1135037413527888044),(1700,37782178872765186920652820),(1702,1720442135448969310),(1703,99135717634043377827258436),(1706,1153058410315129045),(1708,12581075819022487420936),(1710,131404458836126),(1716,7932901679850289528979),(1722,37480722248671019093557292),(1723,1843368),(1725,1720443784515035223),(1726,1657386792527913008),(1730,309517654471344368206515503124),(1731,309520676712115439533501693984),(1732,3449189),(1737,35666890756857810613944352),(1738,102762974748767778006278212),(1740,9445872513900143747260),(1742,105015844151461),(1743,85770296336469),(1745,37783212016548400020979760),(1747,12986944727089064181789),(1749,12986944727089064615968),(1755,65289669037080275546341511),(1757,9335025395928628043977),(1759,122609976574111),(1761,1657454962584436816),(1765,1720439935150284831),(1766,13134644792563942072388),(1767,1711436585461653564),(1769,990910129817329812),(1772,14020088509750529458235),(1773,14020088509750529450013),(1774,1711436585461653596),(1775,1720442135784071215),(1777,9445818463005818880111),(1781,13208400238163695902767),(1782,7261974183562067068803485467795488),(1784,13134604257418516668484),(1785,141295566585920),(1792,945892579987693649463685537824),(1794,76473450488747290592059524),(1795,12986944727638819995679),(1796,13208413752811003355174),(1798,106114751266832),(1799,1720439936224051259),(1800,623989487689483388551901184148),(1801,33853944789827131569438764),(1804,102763306875729497698246724),(1805,7932820615056929751176),(1807,9445818447610508075117),(1810,15089787958355189424134),(1811,1153027619290603581),(1812,68916741670855888258367620),(1813,37783285731459402226376733),(1814,9445872508951535780027),(1816,609133602681357536391301628050),(1818,309520072249196622818757050399),(1819,222657614962764),(1820,217709812637772),(1821,1121517267924459668),(1823,106389051190801168647585809),(1824,7822068058931142991945),(1825,138544975421525),(1827,1032479775865289183980522479684),(1830,981902929958609095),(1831,13614134027244725207072),(1838,2352999702804366491168061698342932),(1839,7727890247903576009709022910128169),(1841,302093036956032015699217678368),(1845,871608923153180823623779778592),(1846,1067478469435760772),(1848,15385147562958430838861),(1850,62870636590033325060661384),(1851,88859848099756237056704551),(1852,7674638256168252850309),(1854,107598198429891477224464425),(1855,140754200223897),(1856,13909281932424078098464),(1858,2535603292888878138225495933976605),(1860,37783212016548400759275600),(1863,1139547611433017560),(1869,4612231000716443353117),(1877,309519165702432888233877053493),(1878,2393564522011669832017055712542742),(1879,13135149197371340767300),(1880,206716307144792),(1881,299617157098894243277373513760),(1882,1837521980522930254),(1883,1589837196835061848),(1886,7969714102104837202053),(1887,1139547611432943809),(1888,1139547611433148632),(1889,4990042280206309504225034221305990),(1890,75264118746180302954217619),(1891,972864940955304081),(1893,972864940955279495),(1894,108203214796074095909396553),(1895,1720437186975481918),(1896,14093821435703349223455),(1897,279807697917618074278758318112),(1898,19275854702439425138042737774465122324),(1900,7969961801733609947271),(1903,972865490711117959),(1905,7969961801734012739732),(1908,9335178527112722612397),(1912,1720443783441211454),(1913,9076770979996407218326),(1914,103366958002694580072947734),(1919,1139547609352544449),(1926,1031445275377049801),(1932,99136086568917154631196689),(1937,102762421346446116274118676),(1938,13134604257418516668452),(1940,990910679573217413),(1944,12544222866020157857817),(1947,106389641527148872540086289),(1950,14020088509750529499165),(1956,8043649699386536173714),(1960,7969862721992052097172),(1965,9076770979996205965462),(1967,1121518367436087446),(1968,609134207218058826352623337622),(1969,9335174032858474356889),(1971,972894631594926228),(1973,14130737445697598799942),(1974,9076798002144061571207),(1977,8191327264457945718919),(1978,8191327264457945768071),(1979,1121518367436087431),(1981,9076770979996205637767),(1985,1139528917520589001),(1986,106389641527148872540037137),(1987,1139528917520195737),(1988,7121289985950399856799),(1991,1130525566757953671),(1998,8302007728900203028615),(2000,1031441426146336915),(2006,9076798003793396162695),(2007,33249039131139350811099168),(2008,1117019166727536681),(2009,67405584369311056089612424),(2012,16644751479),(2017,8302007697010741919892),(2018,1693419988264329289),(2019,1153058410315030681),(2020,8458066897759923964227587458506773),(2021,1008928926910234782),(2022,206716306890825),(2025,972885831676248197),(2029,972861642218995745),(2030,75564874335441879278280851),(2033,125359158239381),(2034,59489605696771159777096836939048624165),(2035,1837528577726980174),(2036,37782916796577929780437024),(2039,309520677191744297348612423712),(2040,309520677191744297348343963680),(2041,711647912471830561),(2042,10201079861),(2043,9335137998564367016093),(2044,1842018980395655174),(2046,123709689569481),(2048,106389936675054052161806368),(2050,9187591054926460166291),(2053,106389051217824415410806801),(2057,279803768724218863351327096840),(2068,9445746381771072995481),(2069,14093875484396838723671),(2070,13134545706772720951337),(2073,7121289985950399848601),(2074,6235720156976914792583),(2081,1720443784716410942),(2083,7969754636150751002757),(2084,1616859344019447902),(2088,2352987321590326626501989864341512),(2089,4612181471017757761609),(2093,302091525540503077081474916377),(2097,761192459464155268),(2103,13134590742770001485897),(2106,8301994206003069091976),(2108,7969952812676565639318),(2111,4612194981816908169281),(2113,13577312604386918735920),(2115,7969714099905612619911),(2119,1657386790648668208),(2120,88521223381022),(2121,99135164195684672134783001),(2123,1720443784716410974),(2124,1657386792661942317),(2126,126034243351507530727178313),(2127,113945870734200160901775437),(2128,222105711403052),(2135,13208400238163494690863),(2136,7933005268139210096788),(2137,106389641527148872808988745),(2139,74357129229057799958372487),(2143,114852565098911131977130029),(2146,11275280409),(2148,7464233777429512374122667938791500),(2159,786473),(2164,1720439935150301243),(2167,13134604254669603110948),(2168,8412399899736201928725),(2170,725163654659670032),(2171,10201538625),(2179,79172421296209),(2187,37222765392544992020978127761417830536),(2188,1013398437112283152),(2192,13135149197371340767268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11720bac00514fd 0xbc1da89fb06be 0x14fc09e8a7505ee 0xf6453680e514fe) (w 0xd3a072c2cb07a6 0x8e462c41b38542 0x8fe3de834e8373 0x9da15fc5930071)) (q (w 0x79213bc7d7074a 0x7f470341e58fc6 0x208444686c68587 0x17240a9818085c3) (w 0x213c585418180ea 0x2c2c13881b48653 0x8fc3ff41b5909e 0x267c70786f084e3))) (q (q (w 0xbe427484f1162a 0x784579896f05e6 0x1b2420a87db03c6 0x410a1bdc7630fd2) (w 0x1eec39843bd918a 0x109e3108fc704e2 0x19c222ac7350dc1 0x3b3486444e38c2a)) (q (w 0x16063b18fae8abf 0x243a2c5c97321dd 0x25d2271c61509c6 0xbfc5a345c1964a) (w 0xd32316c76309fe 0x1d7231cc3c70246 0x48c0c446479052 0x9b6114826c8ce3)))) (q (q (q (w 0x97437682c70069 0x9766188a46806b 0xd42163c71f0e36 0xb1c12f80410c8e) (w 0x264400788ff006a 0x1f143e4849108a6 0x2bbc2ea87170916 0x61201ac42b1f42)) (q (w 0xd423480550c42 0x10ac24587050a6a 0xd67d08aef0baa 0x10650b83a514fd) (w 0x1c7c38d825d0069 0x15638d8a7c806b 0x1e2a12ec4ad0ca5 0x11a63b186611c9e))) (q (q (w 0x28a4105864785fe 0x2b0c5698acf13e2 0x18143248a7314ae 0x2a3c10984688c93) (w 0x1394324825d0632 0x2b3c5618a730c0a 0x295c56989f105fe 0xc644b484088c93)) (q (w 0x4453f825d0f9a 0x2ad4539860509ca 0x141c28487050c92 0x307c256871b092e) (w 0xd47fe871f058e 0xd63e485370a6a 0x18da12ec5091b6d 0xd42ea89170e3e))))) (q (q (q (q (w 0x29ca01ac0550856 0x47c1a7405599b6 0x976038825c858f 0x102657a8b1516f1) (w 0x10ae33087631fdd 0x2bd45f98d2f0add 0x111e32f8765088e 0x21c229bc6610355)) (q (w 0x19a46e5403b8076 0x19265b9892e8adf 0x112a01cc5a10071 0x11408941db83b6) (w 0x44e27c8784808b 0x112e036815302fd 0x1fa45f482e50bf1 0x26a458a8bf30ec6))) (q (q (w 0x17e22d0c9b118a6 0x1afe3f48ddf059a 0x11fe23f84bf1c99 0x2baa25fd0af0c55) (w 0x19da257c7df095e 0x26a44d98bf312c6 0xee2315c7e90ec6 0x3abc41843b9901e)) (q (w 0x89a33bc8010f56 0x89e30b820d09f2 0x18fc317836d15d5 0x18fc5e5436d8c0a) (w 0x18fe5b084048c5f 0x152233cc679092d 0x2a4a2a4c7f70b56 0x2802160c5490582)))) (q (q (q (w 0x20b2080c10118d6 0xd322a4cd991c0a 0x1b1e19886c58682 0x35da370c25506a5) (w 0x1e02114c22908ba 0x18ec188882f0936 0x117682486888623 0x126e0428087003d)) (q (w 0x1634371845f0d9d 0x12e4327853b14be 0x162c49c445f8ca2 0x12e63ed8f23082a) (w 0x162e6e78b170389 0x2fcc58a85f9133d 0x8c68b45f98ec6 0x18ee2cf82a48047))) (q (q (w 0x1bc633485b11135 0xea2fdc8050bf5 0x4e23e84730026 0x28aa01dce4314e1) (w 0x29c2365c89f0d96 0x4539470599b2 0x8ec823477994e2 0x125432747818b8a)) (q (w 0x894205464f8922 0x2ae472e47979a7e 0x1ebe5d0883c8f33 0x28dc1d581a31889) (w 0x25ec5e08c2b001e 0x1ed631085bf15ba 0x17d432583410ca5 0x8ec0268b051de6)))))) (q (q (q (q (q (w 0x54c76f818520f2 0x25ec25985bf0c42 0xc6c20544b39782 0x29d43c08d768ca7) (w 0x3a3c0ca73024e 0x1f162e2823b189e 0xd4a402c84f0d69 0x1f1453a4835946e)) (q (w 0x11423c0ca730f02 0x114488b47c58872 0x115c004871f0872 0xc3c206443980ea) (w 0x1714403430f90b2 0x1e040a98a750476 0x1f241a6445194e6 0x201e09188348f03))) (q (q (w 0x20d608b8331069d 0xe1c1a64853801e 0xec08b83311622 0x16c440987b5001e) (w 0x82c20948c594de 0x227c50b84fb0976 0x201c1c3897b13be 0x945b6802700f2)) (q (w 0x29bc46285b10f9a 0x104e08b800e80f3 0x324463087a720a1 0x231653787cd14ee) (w 0x1a6c32587c91a65 0x285c4b181230632 0x1f9459d84bb1366 0x2b944cd48ff89f6)))) (q (q (q (w 0x29ec3b082ff035e 0x1fcc36687010dfe 0x12ec51b8a168d9b 0x1b3453c87e511fe) (w 0x29c44ef84fb118a 0x13456d8a6f0076 0x54c259806d0096 0x16c4098a4700f2)) (q (w 0x1e60e98a2e8097 0x1724538841315ba 0x12c03a80810f6a 0x2ee2025c45114e6) (w 0x161432c8e5d0f4e 0x2e9c00785a708ae 0x61407a8127022e 0xedc12c40818b92))) (q (q (w 0x312c0e98a7084b3 0x2040a68153001e 0x285c517861d03fa 0x17244d385770f9a) (w 0x206025845114e6 0x1e9c3f28b9d1551 0x257c5b48beb0ff2 0x2baa209c7cd12ba)) (q (w 0x2aa454d803709ce 0x1e9c3fc4457801e 0x257c5b48beb0aa2 0x2da45c0457792ba) (w 0xdc75887cd1356 0x188444f80f50f9a 0x2c4c53784510246 0x2b6c091889f0aee))))) (q (q (q (q (w 0x11443e680f50c42 0x32c1fb81f28aef 0x15dc53846cd8156 0x29c22bbc0810c42) (w 0xf3c37846ff8966 0x28bc2d881c8918b 0x16fc37f870f14de 0x269c0c4887d03ea)) (q (w 0x1f3453885bf0a6a 0x8dc72086568dff 0xc1247fc7cd03ea 0x288c51d8ac703fa) (w 0x2f666680bc860b 0x242e53784f914f5 0x1e4497c2211c35 0x12c04085770dfe))) (q (q (w 0x2762025c45114e6 0x1054601841d0c2e 0x2064d98c7d1356 0x288c51d86170585) (w 0x20453b45778b4e 0x291c3f187f914de 0x169c0258a7f0682 0x22a040c7d108a2)) (q (w 0x24bc3428b6d216e 0xf240e381a702a2 0x2f6463487c9120e 0x8b45228639089a) (w 0x29cc0d680810246 0x2060258a7f0682 0x20c40e787530141 0x163432c869b0c0a)))) (q (q (q (w 0x26cc0bf8963009a 0x2f400787f902a6 0x1d243e4825f04b6 0x2f643f186b5100a) (w 0x8b45228639089a 0x1f442d383410246 0x1964382869a8143 0x258c0bf804d0b1a)) (q (w 0x1fe400789b302a6 0x1f8c3e4833104be 0xd0436283530c96 0x2843e885a70a7e) (w 0x185c5c041cf817a 0x26cc5b48963142e 0x1f8c53787f91356 0x3c01b87d10b4e))) (q (q (w 0x28407a8127022e 0x29cc0258a7f0102 0x2c0c50b43c988a2 0xf240e787e303ea) (w 0x2843e885a7017a 0x11440258a7f0102 0x357439641cf94e6 0x10141108701095a)) (q (w 0x2e6c71686e7094e 0x73c42784b10e96 0x1a4453980810142 0x29fc1a087f708a2) (w 0x2e6a040c53f0096 0x35f422b40a1909e 0x117c3f98a7b0f1a 0xd2c41681530e66))))))) (q (q (q (q (q (q (w 0x45c197837f001e 0xbbc69f80f5024e 0x1ad4302864f1f96 0xacc59f8bf9081a) (w 0x2da429f83410d22 0x1fe44d88c531356 0x1f8c2d382370142 0xb0c50d41cf8fa2)) (q (w 0xb0c51f437f9466 0xf261bf84f9144e 0x258c1e48be10d35 0x8dc05087f91366) (w 0x2043e887e30b4e 0x115e228804b14fe 0x1b1a22fc2370d99 0x97c64244a7822e))) (q (q (w 0xa4256888a8d6b 0x115c0a880ab08be 0x1b429f86910c0a 0xd0435a800f0896) (w 0x73c11b80a1094e 0x11440258a7f0102 0x1b8c418402994e6 0xcbc1c183810696)) (q (w 0x34fc0f5857b0afa 0x32c055845f07ee 0x3c0a9806d030e 0x28425383410d6a) (w 0x1c1422b40ab846e 0x1a440e780290156 0x12c53f84510a7e 0x292014c08114e6)))) (q (q (q (w 0x1b406583e1015a 0xa8a036c2370012 0x321401580a598ee 0x1b40078b6d04b2) (w 0xa40d68d3f0806 0x129c1a084510d22 0x29fc04082370142 0x29420140298096)) (q (w 0x34fc5b682590056 0x1134225832f001e 0x8dc01481230c72 0x129c1a08a730102) (w 0x1c3a014c04b14fe 0xae31085bf0966 0x12c53f834114e2 0x19a451e408194e6))) (q (q (w 0x258c2bb869f1e4a 0x1fe44d589b315e2 0x20b439987d10b4e 0x321457082450f86) (w 0xba4300870b001e 0x181432783e11f96 0x1c5c3738405035a 0x1f8c253884f0962)) (q (w 0x1a441a0802b045a 0xae44181f50442 0x8b45c5898713b1 0x13fc4ed40a5846e) (w 0x29430b86570586 0x29ec3fc89b312c6 0x88411b87e30056 0x1f442d3888303ea))))) (q (q (q (q (w 0x29fc22880810052 0x29c2014ca730096 0x2fac3fc87a70aa2 0x1a944ae895f16d2) (w 0x1a7a015cadb017a 0x3ac554404b8826 0x196402580818b4e 0x2eec38f87130b0a)) (q (w 0x61407a869100b2 0x2ebc0fa812702d6 0x2c42025c0890b92 0x1b844038387113e) (w 0x16456d812704aa 0xe9c35340a58d22 0x14b420886f71bb6 0x153c5f68a23158a))) (q (q (w 0x2bec5b48c610aa2 0x1fe44d48bf31356 0x20943bf40ab8f9a 0xe9c70487410ede) (w 0x2aa447f887f1bb6 0x2fcc0558a1d154e 0x1fe44d58afb1352 0x33fa055c7cd113e)) (q (w 0x39c44a180371942 0x3c2a8854f1006 0x2ac5cf8a991536 0xe1c1a980f5022e) (w 0x26a45b48b151622 0x9943f187f91356 0xc8414c870d0e32 0x1c9405287cd15b6)))) (q (q (q (w 0x1a440148059113e 0x31842bb40ab88a2 0xe1c819837f14e2 0x1fe44d989631622) (w 0x2b644f87cd15b6 0x2ac12882570fc6 0x1a4402c87250642 0x5fa055c4510052)) (q (w 0x2ac091822d1822 0xa42288725014a 0x1d5c4f240a594e6 0x1fe432b89ab09f6) (w 0x32e3348bb88157 0x26945538a231476 0x4140658a3281d7 0x2b6c07580ab1526))) (q (q (w 0x1c943be83e3134a 0x2744278321182a 0x1f8c34880590e32 0x29fc050823703ea) (w 0x20347b040cb848a 0x5e40b587b90f82 0x2f52075c17b177e 0xd2c17187c3065e)) (q (w 0x3ac30280cb0532 0x213c04e80a1080a 0x29cc0528a7f0682 0xa419084510d22) (w 0x32e253800e814b 0x4160e486690d39 0x28cc50884bb13b5 0x1f343f18803020a)))))) (q (q (q (q (q (w 0x31120bccadb020b 0x192c007853d09b2 0x32c53f817907fe 0x8840bb817102fa) (w 0x1c9419081f5045a 0x1fc039869100b2 0xa541a940cb810a 0xedc0564171822e)) (q (w 0x164392832102e2 0x1f8c08b896d0d22 0x1cc00783310632 0x114401480a500fe) (w 0x48c0ca40ad94fe 0x32c05080ac82e3 0x294014845114e6 0x27407580a0814b))) (q (q (w 0x2314201409d909e 0x8b40b88a93146a 0x29fc3658615146e 0x1c940528605013a) (w 0xa402c8a730642 0x312204ec4510d22 0x48c51b822d186a 0x1814348885b0d96)) (q (w 0x2b60918a1e814b 0x1b8400781532069 0x286a065c4a70682 0x1ca2075ca930c2e) (w 0x40cc128829904e6 0x2b4382417180e6 0x1a4402c80a50c0a 0x265485841778fee)))) (q (q (q (w 0x26e42c241798dc2 0x5ac0078bbb0872 0x8b4382417b824e 0x5de348805902ee) (w 0x2d040bc823702f5 0x1642e488830112 0x2e9a0bdc4a70682 0x16407a802b0fa2)) (q (w 0x269432b402b8d22 0x2f43f1802b1852 0xd040bb81f5046e 0x1a4402c817b15b6) (w 0x48c051802a832b 0x1a6c3ab8cde8057 0x258c1bf83c9060a 0x1fe412289ab1366))) (q (q (w 0x2d8c19789a50696 0xac18f840300da 0x1a4402c8adb0682 0x129c093800f0246) (w 0xb4164402b8fc6 0x5c41288755056a 0x6ba016c3412066 0xd2a036caab174a)) (q (w 0xb45c9832f0526 0x32c093800f0056 0xd04253817b032a 0x5dc3fb869100b2) (w 0x28c14988068057 0x1f340bb87e30cae 0xeac3d4831f14fe 0x1a44015885b1726))))) (q (q (q (q (w 0x2b6c18f80bd0fee 0x412016c69100b2 0x10340fa822d046e 0x2b6c58883870f52) (w 0x5dc016869100b2 0x29fc3fb869110b6 0x204588402d8056 0x12c0bc83870e26)) (q (w 0xb45d788830e3e 0x2740bb802b14fe 0x1a44539802900b2 0x2bf44c0402988a2) (w 0x28a44f886691bba 0x29045648a7f014a 0x5ec53d8839046e 0x220c0448b410e3e))) (q (q (w 0x1a4402c85c90e4e 0xb64878a9a8057 0x12e54f8a990282 0x1cd40478e891551) (w 0x25d4831408189f2 0x5444d38c4f013b 0x19a44bc80cb8442 0x2a9c56285a50b2a)) (q (w 0x16420c88130102 0x172c0a084f90d22 0x169443240818fe2 0x12c0408aad1592) (w 0xa4015869100b2 0x28fa015ca7308a2 0x289c4ae82c30196 0x169420a8839122a)))) (q (q (q (w 0x2e645558ac70b96 0xa4539802b15a6 0x56c228869100b2 0xfd453e402b8052) (w 0x29cc014802b14fe 0x28a411680ac8057 0x1641fa8aad0c2e 0x20e2025c6050d22)) (q (w 0x12c05286cb0b96 0x1640148a730056 0x29f2015c4510d22 0xae014802b0e46) (w 0x1034203832f1b39 0x8b440383190097 0x29625987b48103 0x155a014c02914f9))) (q (q (w 0x1f6c2d2841509f6 0x169420a8710815b 0x313c62c86d68197 0x3972082c5cb046e) (w 0x28c53887d7184a 0x9fc078415b8d96 0x2cbc3af81eb2066 0x14ec32c8a6102b6)) (q (w 0x120c58287c90a52 0x3b7c0c380f5008e 0x313c395800f02a6 0x29441c8a7f1106) (w 0x5c6197838481e3 0x5c4151825b0591 0x17fc2fe82ed013e 0x14434587771372)))))))) (q (q (q (q (q (q (q (w 0x16247ad85870e66 0x1eb429488191ef6 0x6143e48482813f 0x1fc42e58141069a) (w 0x1e8457d809e82ef 0x1a44350815b12ba 0xa8a04fc0bd0d96 0x5c402882ed14c2)) (q (w 0x16143bb8f490f92 0x3eb47b68adf1f1e 0x1c6c04f86591ee6 0xfd453f81410fe2) (w 0x7d405281051072 0xfe420085cb0442 0x3c0a9817701ea 0x39fc1ff88550caa))) (q (q (w 0x4e44dc87c480a3 0x1443958bbb0b0a 0xffc32a800f02a6 0x1a4405280f10442) (w 0x5041fa87f10b96 0x1460828e7f10aa 0x15fc4dc85230915 0xa84301847e813f)) (q (w 0x1d64483819f013e 0x1f0c3e4832f0e56 0x1ad46428b6d02ee 0x2c082814115c2) (w 0x19440938add04b2 0x20e41fa846112f6 0x27e2e58e7f10aa 0x12444dc84650541)))) (q (q (q (w 0x1f1c1a386ed0eba 0xffc4418bf50e56 0x9642308add013e 0x21540288009024e) (w 0x5042e583f51cfe 0x1a44539802b0052 0x8dc843402988a2 0x1343c085888057)) (q (w 0x2ada028c153030a 0x376c5ab409f860e 0x3a052c7d70f2a 0x164443d40f1982e) (w 0x53c28041058fae 0x3c76f85e10273 0x198444d415b8ad2 0x29f453a81718b36))) (q (q (w 0x88420183cf0052 0x348c0ad801114fe 0x56e1a980290442 0xa42b480590ef5) (w 0x442f08ede82ef 0xcbc18d885b001e 0xf7c1a69033080e 0x15a4110815b04b6)) (q (w 0x178c0bb83530052 0x216a0adc6550442 0x26145ff831b05ee 0x88420380290ad2) (w 0x445ff879e82f3 0x62420381790bc2 0x2db40198b2f2066 0x8840ad82590d6a))))) (q (q (q (q (w 0xd4c0bb80290ad2 0x1f0c1a6415b94fa 0x71c0d38c6882ef 0x2bc42f9856482f3) (w 0xa942bc89ab0c0a 0x3cda0bdc7e70b36 0xd44f18a3312c6 0x1fe453b8eb31366)) (q (w 0x1f9c2cd817b0146 0x5ee0008a710f9a 0x656014801114e1 0x296455280a901c5) (w 0x3d8c53e40e38052 0x5d40ca864b01c6 0x2aaa071ca7f0052 0x6540718ad31ec6))) (q (q (w 0x192c0148a7f02ea 0x1f242eb873e81c7 0x294453e419598da 0x9aa0cfc0290152) (w 0x1fac3938a470466 0x2a4c2c8842a834f 0x286c0ca81fd0c3a 0x1fac52881a71466)) (q (w 0x67c53e80290cc2 0x69e38e8a46833f 0x38c53d819f14e9 0x29d4330817a833f) (w 0x1f241978681046e 0x1fdc42d8a7b069a 0xa40718813033e 0x3b7a071c353048a)))) (q (q (q (w 0x1b840bdc00f0ffa 0x67e32a8081045a 0x8b41a9890702f1 0x5e435a817a82f3) (w 0xd3432a832f033e 0x38c040822d10b6 0x142428a708103 0x1601480e30102)) (q (w 0x29f4040c5690ef1 0xd320bcc02901c7 0x15a476f8183114a 0x5ee002823b0052) (w 0x5ec2e885dd02f1 0xcc47ee4005800a 0x2cbc819800f1726 0x5dc12886e1051a))) (q (q (w 0x5e66bb800506a6 0x3c609c85df01e1 0x3b7c0c48025001d 0x5e40ad87fd0273) (w 0xd3419783310d02 0x161a980050442 0xf3c86f817114f9 0x291c197831b0806)) (q (w 0x5c62f0805918da 0x140508a7f0ad2 0x195400741798052 0xd4c01281791dbe) (w 0xd3442a804a804b 0x940b881888097 0x15a40508a7f0096 0x9600283530052)))))) (q (q (q (q (q (w 0xd4c53887c90e61 0x5c601281730097 0x26cc50888b51435 0xff43fc861d0ab2) (w 0x70a0b9c8130f9a 0x218c63c8b010356 0xb9c16587cd1006 0x29f40b9825b0546)) (q (w 0x16452390df191a 0xf8c0b881850bc2 0x88411681f50ad2 0x1ac3f58025046e) (w 0x12041a9832f0052 0x2ac54941718052 0xf1400889a511ba 0x36643028a7d0ad2))) (q (q (w 0x29fc0ba884f105e 0xd4c122817702e2 0x9411b81f5000a 0xd34014806b0fd6) (w 0xd34000804a8157 0x2ac012817d0052 0x1b2c431404b94fa 0x29fc53a8803191a)) (q (w 0x163c20283cf05be 0xcbc47787ff0636 0x5041a68855032a 0x7d411682210096) (w 0x192c0148569004a 0x12040144025800a 0x231c08588688097 0xb5c1b781c30086)))) (q (q (q (w 0x335c75680d90562 0xa247f48ff1020a 0x10e30a852b1b0e 0xff2055c7210095) (w 0x262c43e8a7d03ea 0x31b401a85d50f92 0x29d464680ab14e2 0x14012872102b6)) (q (w 0x29f2055c0290ad2 0x1c8401480d98b36 0x1401280ab14ea 0x152458f82f68157) (w 0x213c36287c90e4a 0x15a401280ab14fe 0x141a981770052 0x1a04197834c804b))) (q (q (w 0x14012823b10b2 0x8ec5a4400586a6 0x2aec0959062804b 0x215c07190750ba2) (w 0x2ae6bb80250052 0x8ec2ee802104e1 0x57455d80e28043 0x102c59780290ad2)) (q (w 0x3b7c0c48183052e 0x2ac010823b076e 0x9600280251aee 0x12c01285d114e1) (w 0x866bb80ab0042 0x28e451081f913d1 0x1f3452c40258146 0x2bec58a881d1a9a))))) (q (q (q (q (w 0x19844c0895d12b6 0x28744f2889f1006 0x1f342cd86568097 0x3ee427f820b14fa) (w 0x29fc30e80290ad2 0x2a1450b89df0682 0xe1c014804b00b2 0x29d41a08a7f146e)) (q (w 0x4160108a748157 0x200c33091071209 0xa405581050b22 0x841a08a7f070e) (w 0x313477840ab800a 0x15a430a8c8d1006 0x2a4a0adca750fae 0x21c042806b150a))) (q (q (w 0x1ae2c785990312 0x29f2043ca8514e1 0x29fc043c0871136 0x8dc5fc83cf0682) (w 0xa42b48b3f191a 0x57402c8a7082bb 0xf3c0ad8a7500d6 0x2ac11b8b3f17f2)) (q (w 0xd0453f83870052 0x622055c021000a 0x16404287230bc2 0x8dc01485690e4a) (w 0xf3c646806b010e 0x2cfc5fc8a7b14ea 0xd0453f80290ad2 0x8dc0558021000a)))) (q (q (q (w 0x102c1e7815a80d7 0x29fc1c38a7b064a 0x2ac01080050682 0x2cfc014806b046e) (w 0x29ec597865280d7 0x2cbc10e8a7a810f 0xeac1db808682b7 0x21e11080ab000a)) (q (w 0x28dc1c382e710f5 0x166c1a08a7f0f9a 0x21c0128a750052 0x1451b802100d6) (w 0x164542415d94fa 0x32340218a7082e3 0x5c453a85990ad2 0x5740a08b9911de))) (q (q (w 0x2ac0358087004a 0x29fc51b802907c6 0x9601080050682 0x29bc27c85991875) (w 0x18144de8793081e 0x1704374800f00b6 0x1642eb8edf0312 0x15a40828c8d07fe)) (q (w 0x843be885b0052 0x10e0028341004a 0x26ec58a8d4d14f1 0x29c43eb8803103a) (w 0x216c0a08043113e 0x29fc51b83870efa 0x1401280210682 0xa42b48105191a))))))) (q (q (q (q (q (q (w 0x29ec42a8a7c8087 0x28ba021c0250086 0x166c3e68a1701de 0xe1c01481050086) (w 0x141a08a7f146e 0x166c1c38b108087 0xd0453f8a3705ce 0x22a02cc029000a)) (q (w 0x165c76f81890256 0x141ff85d70062 0x2aaa035c0250086 0x3c405e89050096) (w 0x12e2cb81830296 0x2e9452c90531525 0x241427c8a6e810f 0x12c2ef808702b6))) (q (q (w 0x200c1ff83b7070e 0x21540a080290cc2 0x28dc1a08a7f004a 0x10c02c8a7d00d6) (w 0xc4549404b800a 0x12c2c785990b22 0x16453e802900d6 0x254413d40318086)) (q (w 0x1401283ff1ea2 0xc43fe8043051a 0x29d4012805914fa 0x19cc4e840058042) (w 0x188404080288043 0x22145554025800a 0x367c37586288063 0xc43918a4714e2)))) (q (q (q (w 0xa416e8a7f1732 0xc600286210246 0xa401884811751 0x29f2018c025000a) (w 0x8546bb4025804a 0x9416e8a7f142a 0x7f414440318062 0x3d453a8a17174e)) (q (w 0x16441dd40438246 0x16651c8a350097 0x162035c2211719 0x1ac31080f50086) (w 0xa42ef8b9514fe 0x45c007877d0062 0x12021c005024e 0x12c5614059974e))) (q (q (w 0x10c02c81750002 0xc4014800501ea 0x11ac5cc8a7c8087 0x29c402180290002) (w 0xa92021c0050c42 0xb4c267404b8d1e 0x1cec67b8bf3162a 0xe9c1c989330cd6)) (q (w 0x110415f84551886 0x2a5c3118d49129e 0x1fb440183bb1442 0xa6c0ba87d70a56) (w 0xc4002812301ea 0x20601480590086 0x1f5c043c89f11bd 0x146c59740ab82ea))))) (q (q (q (q (w 0x19cc51c8b4b043a 0x253c4998af5110e 0x3d40558a211582 0x14ac00286210246) (w 0x16414d81750fae 0x2e6422080310086 0x2b02077c0290102 0x11040778855010e)) (q (w 0x48c07a80811732 0x1f5c01880050c42 0x206014805902ea 0x2ac2208001153d) (w 0x14310812301ea 0x204014804300b2 0x140008ac2800b 0xa401880590102))) (q (q (w 0xa60398a46800b 0x160028a510049 0x18a43918e7d148d 0x2bc44e9909714f6) (w 0x96443894118ce 0x29bc53c86730b26 0x5040028c81145e 0x19cc01240318a56)) (q (w 0x164c0a08a790a56 0x10e03388ac804b 0x253452389df14f6 0x94517801d075a) (w 0x29bc53c84410b26 0xc41778141000a 0x22041354025942e 0x942358b9914f2)))) (q (q (q (w 0x16646080318282 0x10aa040c0a914f1 0x7d41168a250fda 0x942358b990062) (w 0x50402c85910c2a 0x24242108918804b 0x13d47fc8b6915f6 0x35342ca8449139a)) (q (w 0x14ac3ef80a9186e 0x43c33088030c2a 0x50453c85910776 0x43a43a24031800a) (w 0x207445f8a0303ae 0x2bec4c9895b13a6 0x15d44a08af518ce 0x1fac401866118ae))) (q (q (w 0xc45cc8acd0882 0x1f7c0a085910c2a 0x9442a852b000a 0x96012885714ea) (w 0x425c2b5868904d5 0x14ac1d28d490b26 0x26ec58a8bf3021a 0x94002880304ee)) (q (w 0x2afc2ec8a9a8063 0x5046a485930062 0x9408683a50a56 0x30245cc4031800a) (w 0xc601280050062 0x94018859117a1 0x29d2012c52b000a 0x29dc50a803189c6)))))) (q (q (q (q (q (w 0x2e640a0871b14f2 0x3a02cca6f004a 0x50476289750056 0x2e22043c2370b96) (w 0x5442d284f916f6 0x190428a86de8157 0x3c6391813c81df 0x25cc1c389c31039)) (q (w 0x383473e8237081a 0x9240658a7913be 0x291c078861514ee 0x1df442a87230e2a) (w 0x16400287df0282 0xc453c40cb9006 0x5043ff885714f6 0x9453987f10b96))) (q (q (w 0x3b1404e40318196 0x5041108151134e 0x534762409d8b96 0x28fa078c5cb0282) (w 0x50451e8a39142a 0x32e0658a7a820b 0x2b7424180f507b9 0x165451e8151134e)) (q (w 0x172c00287df0282 0x16940128a730fe2 0x16406584f90c2a 0x25d4582808a821f) (w 0x10a045c221134e 0x22c51e89db05fe 0x172c0a085850876 0x10e32d8a4708d6)))) (q (q (q (w 0x22e38e809d1475 0x2ac6088ebd1421 0x10c11b80871142 0x1408786590116) (w 0x11ac0128a730b96 0x1642d280cb0062 0x19a42ca8a788063 0x169430a84f90062)) (q (w 0xc606580590282 0xc4021cccf14e9 0x29fa012c02514e6 0x5d4539803187ea) (w 0x120c4d34025804a 0x1fc42e5814102a2 0x21e587882a80b3 0x18fa04ec889086d))) (q (q (w 0x2ae414875b0626 0xebc44c82631689 0x2644055882d077e 0x191404e85630252) (w 0x1c8c495871d010e 0x212c2eb8031000a 0x29fc7b187bb0f72 0x29ec0408a74813b)) (q (w 0x27400f871514de 0x1fd40188a730282 0x1394323401f94fe 0x114c12e848b13be) (w 0x175c802800f00ea 0x277a04ec14114f2 0x25dc11b89631302 0x3f8c243902d0312))))) (q (q (q (q (w 0x29dc3028005081e 0x7f40358a2e8157 0x2ac802809d001e 0x29d453c8661142e) (w 0x2f1c3fa8a730282 0x291c2358b990dba 0x124c6dd84970e4e 0x1c8401a80870c0a)) (q (w 0x3d8c3dc87bb003e 0x29fc018884b0bae 0x29c200fc02514e2 0x1df463a4025804a) (w 0x2af2018c71d003e 0x215c54c878509f2 0x1eec6e68fc70e3a 0x7c2b38561081e))) (q (q (w 0x1032043c0250bae 0xbbc4608a2110ae 0x286c3c2878709f2 0xe943028087024a) (w 0x265c40d8819070e 0x7c3ec89bb12de 0x28ea043c025000a 0x2d340a781050e3a)) (q (w 0x3c53980731af6 0xf8c08c812903e2 0x1ce01285d7003e 0x3c29c871d1c51) (w 0x57c45890471dbe 0x160a04ec0250bae 0x1fc4045853517ee 0x1cc04e866114e6)))) (q (q (q (w 0x2fcc3be80250bae 0x21c58a90970cb2 0x200c3b187270062 0x10c5394073803e) (w 0x425c03986690ce6 0x1c9c0188087162a 0xc63b1801f1006 0x10cc0074043827a)) (q (w 0x49407881530cde 0x29dc50b803520f2 0x8cc4e68afb1832 0x14d402c8be1212e) (w 0x942eb801f000a 0x10c0188a470fd2 0x29dc01a8a6e80e7 0x19840548233010f))) (q (q (w 0x291c021807314e6 0x9400f87e90062 0x10e5af8d768063 0x29e202cc53500b1) (w 0x38a2018c1410062 0x175c1168125165a 0x215438a8fc70f76 0x303450b4073804a)) (q (w 0x1664002808b945e 0x9442a8bc514e6 0x2e642358073003e 0x2760188a7b0062) (w 0x92055c03114f5 0x13cc4ef402580b2 0x285c715833f079e 0x21542cc86610fd2))))))))) (q (q (q (q (q (q (q (q (w 0x9453980ab00e6 0x7c002809d0442 0x29440188b9908d6 0x17ba00fc723027a) (w 0x7c53d4025824a 0x24a453d401f8062 0x12ec2fb8a7f1be6 0x28bc50b89df14de)) (q (w 0xf8c3f187d314ea 0x8ec0159079000a 0x2eec3458a7d030e 0x7c7b68ef31eb6) (w 0x3c0a981870476 0x402a018c9a71122 0x16653785b11d6e 0x18144cb8dc31061))) (q (q (w 0x13fc4c087630d6e 0x1ce44c872514f6 0x13b427b88a90119 0x1e8c30e83d9138e) (w 0x29fc0208e2b1832 0x1ca046c669142e 0x19a44ef80c117f6 0x98c04f4073945e)) (q (w 0x256a04ec005053a 0x1cc5ac8a7b09d6 0x23404e80c10e4a 0xd45dd85850c6e) (w 0x277c3e9866900b2 0x29e453a8a2f142e 0xc43dc87e114fa 0x6140fa823b01ea)))) (q (q (q (w 0x54c83c81870056 0x224400f8005001e 0x22440078b85134e 0xc63928a468057) (w 0x118a02cc36f1c1d 0x40c266407381ca 0x18741038c50811b 0x248425f9042813b)) (q (w 0x2bec5f98b1514d2 0x18643048999132e 0x1cd43648e890f0a 0x1fa427c88030fb2) (w 0x1864744409f8ec6 0x81450840ab8e76 0x3fcc10040c1841a 0x396426862e8197))) (q (q (w 0x291a082c12d14e5 0x1c1c862401d803a 0x1fcc047810f94ee 0x496538800114e6) (w 0x3a094c15f01c1 0x16141a8815704be 0x59423d843b0542 0x111423d412d81ea)) (q (w 0x3b34297829102ce 0x2fb42a8854f0be2 0x26ac5b487e50fa2 0x26cc63e89a917e6) (w 0x324423e413d9676 0x4f4096c165025a 0x19640948bfd146e 0x258c5178a170d36))))) (q (q (q (q (w 0x26cc0ff820718fa 0x11ac3f28b3b0cae 0x29cc3e885a509f2 0x57c87b8a6d0002) (w 0x11ac083812c827b 0x4b4791810e825b 0x1a6c32c88ab0016 0x3245b48c7d12c6)) (q (w 0x81c4d589b3145e 0x169432b87f903fe 0x29c40008a730fa2 0x29e40928a7f0fc6) (w 0x29c427c90f7027a 0x18c41d400b82be 0x154c68c87ad00be 0x26a458a89ab16d2))) (q (q (w 0x16943fc89b318fa 0xea4397410f8fa2 0x32443fd825704be 0x49641887c1081e) (w 0x44c3b1832d2189 0x1df464881250e66 0x29f40008a7308d6 0x39ac07b41258c0a)) (q (w 0x43c02f806302ca 0x28bc5fe81251a32 0x314c09483c7136e 0x26cc4d88c7d12c6) (w 0x181c01d816d0ff2 0x2c38286150c26 0x11ac348815f0bd2 0x29cc3e885a509f2)))) (q (q (q (w 0x2e5388a7d0002 0x291a02fcb1903c5 0x255c61340638e46 0x4962e487ee821f) (w 0x247a094c6851ee9 0x175436e412d8282 0x53e3eb8e18827b 0x17ea0adc7e70c75)) (q (w 0x1fa4119415d8fae 0x59e3f58a6682cb 0x42fa0b8c5a50ae5 0x187416141738faa) (w 0x5ee3e684fc82f3 0x39a0bec5a506e1 0x164c26540e781d2 0x6563e782ac81d3))) (q (q (w 0x1eda0cfc65f073d 0x1fb422341ab8fba 0x70e16886be835b 0x1a3a0e3c7d70a39) (w 0xd7c1ed41c98fc6 0x75e30a8502839f 0x19da0f5c7e90885 0x1fb452d41f98f3a)) (q (w 0x85605c845a8403 0x3f2210ec7d907d1 0x1fb41c681e3102a 0x3f9452380d70d92) (w 0x3a44a2838f1992 0x3bd44a08af121de 0x5d43eb852b0b26 0xc4c52340d7882a)))))) (q (q (q (q (q (w 0x8ce18a8a4681d3 0x291a124c317148d 0xc1c523425184a2 0x96618f8a4684af) (w 0x291a12dc321148d 0x1c6452342638e4e 0x9c63838a4684d7 0x291a139c71f148d)) (q (w 0x1c4c523427b8e1a 0xa261918a4684ff 0x291a146c30b148d 0x21452342918526) (w 0x2260448a46810b 0x291a03fc07f148d 0x1bc523407b80f6 0x1de03b8a4680df))) (q (q (w 0x291a12ac255148d 0x94c523426f84de 0x20e0418a4684a7 0x291a149c295148d) (w 0x9f413c42958532 0x98613e826084f3 0x3c8a13ec27d0e55 0x2da43ab83c30686)) (q (w 0x17a14bc4150c2a 0x1ec06a405f887e 0x3ad204ac0950466 0xa6635286a30cca) (w 0xa6e0a88bcf0b09 0x504504801f1515 0x92414682a2855b 0x274c4c181ea8493)))) (q (q (q (w 0x2fcc58a81ea857f 0x11dc06181af132e 0x13ec15f8c7d09a6 0x19e2061c765087e) (w 0x14d434341eb8cfa 0x35402380d085a3 0x3463bc8a7c808f 0x1cec84142d390ae)) (q (w 0x255446786270606 0xaa416ec8cb10d6 0x12843c690931e32 0x21fc479862509e2) (w 0xf5c4f588610db6 0x23ac63e8c530ed6 0x102444d8afb15ea 0x26ac4d489b31362))) (q (q (w 0x29ec517891b0ce6 0x1a441f18a6f14fe 0x29cc29f885110b2 0xccc16980551f72) (w 0x15642b8a7d10ae 0x23cc40e861110c1 0x2bec0128a170082 0x26ac1ec83d70ed2)) (q (w 0x19cc5c1889b02f6 0x167c3e68803000a 0x27ec3bc8a7b145e 0x14345398a6f14fe) (w 0x156428885900aa 0xf5c3b48afb0db5 0x5ec4d586110c4a 0x167c48d8b111136))))) (q (q (q (q (w 0x1fc68a42a98ce6 0xe1c1548a1685a7 0x8ec2e8840720f2 0x7547598a7500aa) (w 0x29c407087e30276 0xf3c33981670002 0x15a40828a7f1202 0x1f4c5c189a9162a)) (q (w 0xe9403082dc80ab 0x23cc40c849f03d2 0xd643e988610742 0x756401892106ba) (w 0x754536805513d5 0x59c49088c70286 0x372c0828a7f1006 0x23ac63e896318a6))) (q (q (w 0x26c457d8af5162a 0x44d589a91366 0x1f8c3e9859f1706 0x15633983590ad2) (w 0x29ba0a1c029001d 0x3a02aca2f00aa 0x8ec1698b85171e 0x29c44fd8a750a6a)) (q (w 0x163c1ac835d14da 0x59e2d585b10b6e 0x61a0eac0290055 0x4bc0f841e9810a) (w 0x60c0428242825f 0x3b0c77941f1830a 0xce419b81d88553 0xb762198d1683b3)))) (q (q (q (w 0x2d3216fc43b1261 0x13740f942e38052 0x14d40ea41f38b0a 0x10cc4bd41d58012) (w 0xba6093847485cf 0xbfe093825506a5 0x10ec32c828f0d11 0xa3e3f88ef31ebe)) (q (w 0x3bca154c5350551 0x9c011404d809a 0x136024804c8047 0x1a341988c95069d) (w 0xc1e03f8188860b 0xa403f829310a5 0xc2e4b983268527 0x2ccc5ba90af0919))) (q (q (w 0x1fa436486a7107a 0x96c60a43139006 0x43bc21882ae862b 0xa5218bc6c903c6) (w 0x2f54137855b009a 0x1f0c197800f105e 0x318c1a9834b0266 0x13612d83410836)) (q (w 0x3fda18cc3411059 0x19f44e5431b8e66 0x1e6c7d88248863f 0xc8611d840c8493) (w 0x208431880ef092d 0x83432b40ef8476 0xa403f800e8647 0x29ec00589fa864b))))))) (q (q (q (q (q (q (w 0xc9e3fb8a7514de 0x4e07f854b0025 0x34c04c80af092d 0x4343a64047808e) (w 0x1860308c048133 0x235a057c22d185d 0x84c55940ff8602 0xcb61178670821b)) (q (w 0x12f2199c5db0112 0xc940c3433784b2 0x282c0478a068673 0x105410e434393fe) (w 0x6240a58324843b 0x25c11980d48297 0x6e438442198432 0x2c3453542338b8a))) (q (q (w 0x53e57d8b69029e 0xd1e51b8c8311b5 0x26b41a8c00513f5 0xd461a88a6c86df) (w 0x37621b8c005140d 0xdc4544437f8722 0x209c028870e86e3 0xe062df8bc10c42)) (q (w 0x1be037807b001d 0x1ee177805b0529 0xe0e448898f0311 0xe0a1c6c0b513f5) (w 0x16fc0fa80a3010a 0x16fc3108f668147 0x7f451843838a6a 0x2f82060c0c11432)))) (q (q (q (w 0x1f8c7598a7f18b6 0x28d21c7ca7b0fa6 0x1b433482ef1902 0x13e475986a50c2a) (w 0x26c462989b312c6 0x204c42d87e30ff2 0x384a1c8c6910fee 0x280c1cfc87f117e)) (q (w 0x2aac14b86151006 0x258c1c7878f0722 0x1fe44d589b315f6 0x17ac56d87d30fc6) (w 0x73405f438f960e 0x5440cb8a4d03de 0x195c32c860517c2 0x1f4c27c87e31d66))) (q (q (w 0x1fcc116853b092a 0x77406f8190839b 0x33d41e780a703be 0x228c0428259066e) (w 0x5c4351848f017a 0x258c334856f0cce 0x26cc51f88af162a 0x316c3f189b51352)) (q (w 0x2aac56a8fcd0782 0x125456d8691039a 0x2c1c11681a90bd6 0x30b44f340a7871e) (w 0x28d40a88197149a 0x196433486050c2a 0x13e43f18eb30cae 0x2f206fc7f30a76))))) (q (q (q (q (w 0x1f8c51f8657075a 0x37c555861503a6 0xe3c053881310b6 0x1f4c34887f7160e) (w 0xd6450c40a795b6 0x24b453240df8c2e 0x2e9450e81c305f2 0x37c0368a831552)) (q (w 0x26a458a8bf30cca 0x3acc3fc89b118a6 0x1f8c3e984f90cae 0x184222805e81bf) (w 0x204418184150d12 0x1d8c2d081af2132 0x3ad451288d50026 0x2bc45b481710c2e))) (q (q (w 0x31f44d48bf31356 0x26c462989b312c6 0x39dc49d405f89f2 0x3f9c6ba88bd0d12) (w 0x70c08990990c36 0x1b45548ba5143a 0x37c1f1866500be 0x2fcc27c8eb30cae)) (q (w 0x26c462989a9162a 0x17e3e987e30ff2 0x13e402f889f0cad 0x2b6c3e987e314f6) (w 0x9c4511405f8bd6 0x13e456d8617197a 0x5442c6843b14e2 0x26cc32c8c7d17c2)))) (q (q (q (w 0x1f8c3fc8eb30cae 0x14ec56d87d309f2 0x29c53d805f0fe6 0x283c62d89f480bf) (w 0x19a430a861713ee 0x1f8c27c8eb30cae 0x147c02f8a011416 0x2b6c3e98691092a)) (q (w 0x1ccc59480ba80bf 0x5443b181131022 0x217c5488a311516 0x314c27c86910fee) (w 0x2f8475940619362 0x7b2036c7d30fc6 0x2e42928873037a 0x24bc090800f042a))) (q (q (w 0x1b40a883ed064a 0xd6400981e700c2 0x1a4430a86131d6a 0x18142f686590982) (w 0x1fe433489b318fa 0x3acc56d84f90cae 0x2a0a053c7d30fc6 0x12941ac81450722)) (q (w 0x314c0538ba50226 0x3acc32b89b10bda 0x2b6c3e987e30ff2 0x29e27c81a90982) (w 0x54405d827114ed 0x13e414c8be10026 0x258c63e86590fe6 0x3acc32b8a711366)))))) (q (q (q (q (q (w 0x1f4c05387e30ff2 0x29ec07084f915b6 0x13e43828656814f 0x34a05cc7e30fa6) (w 0x87c0598a8d04b2 0x2f451f8359010a 0x185c32b82c309ca 0x2e45558a0b144e)) (q (w 0x1f8c3fc89b312c6 0x1f4c02f8497014e 0x17e1af8a6f15b6 0x1d8c2d084791021) (w 0x26c462989a917e6 0x1f8c27c8a79014f 0x1844978c2d006e 0x1f4c3f187f90932))) (q (q (w 0x30b2030c3ed064a 0xcac0bf8871006e 0x105c2a18811018e 0x1bbc3f9844f0176) (w 0x5441f6832500c2 0x26a42b481e700da 0x314c30286690cb2 0x22e471b83591362)) (q (w 0x4c30a8e391206 0x197424784f90cae 0x31f475986650932 0x1f4c3f187f91366) (w 0x29c402f8adb01c2 0x40ca009ca6f14f6 0x18604d80b11132 0x2a3412c80d501a6)))) (q (q (q (w 0x28fc1ac8085043e 0xb0c56a84e5017a 0x289c30b80990cae 0x258c05c8aab1416) (w 0x1f4c3f187f91366 0xd7c009805f15b6 0x33d403080d480db 0x87c1ac8a8104b2)) (q (w 0x139405e8a33010a 0x2f6c32b8aa10cd2 0x3ac3f189ff0132 0x1b4549835f1436) (w 0x1a4402f84910026 0xc52009cadb0fa6 0x18653f805f909e 0x195c30a835914da))) (q (q (w 0x662036c7e30fa6 0x39d43b882a3022a 0x278404282890432 0x26e0d490f51462) (w 0x15443d6839f00c1 0x2bec5b4877d1e46 0x1f4c3f187f91356 0x24c51640618cca)) (q (w 0x24bc0bf89db1822 0x2fa058c1a921ea 0x30441f681930c9a 0x21403f832513b6) (w 0x17c03080f50162 0x12bc01b83590136 0x26ac5b486911c72 0x26cc4b181711b56))))) (q (q (q (q (w 0x19643e987e30ff2 0x43d434984e50cca 0x19a40d4806d09f6 0x18656d801301c2) (w 0x5fc0e08df30819 0x21451680931822 0x96c116805f13e6 0x1394536806d8efa)) (q (w 0x1fe44d989630d46 0x1b62049c7d30fc6 0x281c1e7841512e2 0x3fdc5d684710e66) (w 0x275c507884f0782 0x75c1ac809313fa 0x1a7c27d84e70c0a 0x4c3be80610d46))) (q (q (w 0x26a458a89ab15e2 0x1f8c3fc89b312c6 0xd7c5388adb0fa6 0x3364352406194de) (w 0x24e7e689b312c6 0x28bc04dc2210369 0xa5c1cf40b1960e 0x3f344d58afb1006)) (q (w 0x29fa059c65d0cca 0x2cc07086690162 0x5c43be80930d26 0x1847e689b312c6) (w 0x1032049cadb0026 0x213c0698329195e 0x21414480b1846e 0x27d44ec8a191456)))) (q (q (q (w 0x139427d84e703ae 0x1a8c669869f06b2 0x3f344d989630126 0x184009877d15b6) (w 0x26c411409386be 0x30645578669146a 0x1f8c3fc89ab15f6 0x2a0a059ca1d0fa6)) (q (w 0x21414483590162 0x1a8c27284fb13ca 0x2abc4d989630166 0x1fe44d58afb1832) (w 0x6ec50e87d30fc6 0x1840098adb0126 0xdc007401394de 0x454090806195d6))) (q (q (w 0x29e2049c7d301ea 0x3b3c53b80b184e2 0x277c19b83cf01ba 0x32453d89870ade) (w 0x2b6c5368a2f14fe 0x26a458a87e30352 0x18547e689b312c6 0x2ce00986950c0e)) (q (w 0x29e422782711921 0x31f42b48037014e 0x64c19240a79366 0x29a05cc92f0396) (w 0x3ad465588bd1206 0x29e30986070c2a 0x29c0ce87690005 0x32453d80b9185a)))))))) (q (q (q (q (q (w 0x1f8c0d48a6d14fe 0x26c462989a9162a 0x2cc30a86051f9a 0x4c34c835903ea) (w 0x17c01d400395b6 0xe001835914da 0x10ec07987bd0b19 0xc9423d853d0326)) (q (w 0x28bc497815100b6 0x196434b866914da 0x96c3bf806c80bf 0x139427d890b14da) (w 0x7d4049805f0d36 0x280c63e89ab16d2 0xc7e689b312c6 0x27ec1ac8adb0026))) (q (q (w 0xe538835f14de 0x204402fc7630161 0x1044648809b14f6 0x2642a78f2314fe) (w 0x12244fd8a2f14da 0x26ac5b48a6f142e 0x1f8c3fc89b118a6 0x19a432e86650fa6)) (q (w 0xc1ac86950d2e 0x29ea036cadb0026 0x29fc51784f90136 0x29b404c81fd0d36) (w 0x29bc50b89fb0e0a 0x26cc4b1806d15b6 0xd643e987e30ff2 0x2dfc56d80130006)))) (q (q (q (w 0xe53880030026 0x5442e580f10671 0xf8c43b4013842e 0x24e10b88a680db) (w 0x28bc33482051f5d 0x3c43b183250126 0x5044fd8a790b96 0x13e42d2846b14fa)) (q (w 0x4c517409380da 0x24c1ea8a7d13f6 0x1b653d846b00da 0x2d92049c26314dd) (w 0x18c53e406d80da 0x1db47d7406d80da 0x20c204dc66509ce 0xd5c4ff40a78f86))) (q (q (w 0x1b60368a708163 0x13e42d98b7d0d45 0x1b47c38ff48167 0x39a05cc70500db) (w 0x3c3405dc4970d9e 0x4d41548f5b1f06 0x2f629a8b6b066a 0xa3c06181ab106d)) (q (w 0x24c53b89df0ec6 0x285c3058a7b14f2 0x54c24c89b91d96 0x464131800f086e) (w 0x103c03180bd034e 0x16f471d8f290cb2 0x2e429a8a4b09a2 0x1b453e81410fe2))))) (q (q (q (w 0x2922036c6910c0a 0x2a9a05cc3e30d22 0x2964549809f034e 0x29f405c86151556) (w 0x2f653e826300da 0x81433483d50b01 0x2a8427c80b91842 0x50405e8ad115aa)) (q (w 0x283a05fc06d14fa 0x2fc52183570026 0x29f405c80bd0d96 0x18c53e826300da) (w 0x2dba009c35514fa 0x9e2036c2fd09f2 0x4c53a40b985b6 0x10a457b8b5a817b))) (q (w 0xc9447140bf8112 0x3fd411780bf01e2 0x2f605e85c306aa 0x3d6c78684250175) (w 0xcd45b581350552 0x13442de8e3b1e52 0x2ee3f881410a6a 0xbf872e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,64987585124560023427915816),(2,12953264180),(3,4612231002365979336774),(5,9150539885809857273881),(6,123709488275657),(8,139102516093015),(9,7932640436982947258421),(11,9335137985918171078813),(13,1843241),(14,1153027618150522920),(15,16711688345),(16,37783101291044112863559711),(17,972895731307323525),(18,123709353599129),(20,84121834545192),(21,534855084593347402509719765124),(22,4665449422638699631652542366793800),(23,1139534415212847257),(24,16174882856),(26,125908377215129),(28,4169428083102863400985),(29,138552692973661),(30,436884902009806879),(31,2292167327157487853287933605117991),(32,138548934582325),(33,16711950408),(34,2619698892536864374823),(35,539804727765020336780639010951),(37,37783396506509884636463133),(38,5192923329040419722055532677595176),(40,609131789255612997773428842548),(42,7379409264752982679605),(43,9445872500154771898583),(44,1720439936224043067),(47,125901665591336),(48,56495151379512290357000186244283047956),(49,16712081448),(53,7969898769481171411079),(54,2292167330180651056140187242668064),(55,80274080735272),(57,945823671215989137946159349807),(59,110510113611816),(60,711637468722241621),(61,747687701385641993),(62,62871559003799854209179781),(63,84121834528808),(64,1035890043212456009),(65,110510113595432),(66,84122371432488),(67,117108256833608),(68,110511187370024),(69,5829873757560075124789),(70,37783396371386499900612633),(71,4990007617579657207836815506710601),(72,99135643847059385736175621),(73,16710697000),(74,7674624745369370665000),(76,4612231002366516043805),(77,31133418919787203719053344),(78,2535603292888472269315779217039385),(79,37783101291044113534754869),(80,1139543209829204020),(81,4361245475000170661199032611045409),(82,63140865380786217730234581425758191620),(83,1139540462862303411),(84,508963389251969097),(85,37783212016545651577454669),(86,250093207781356225952315768849),(87,7969862720892540354693),(88,900803493190180917),(89,279803768797938284002353086489),(90,12885893145),(91,132503634845841),(92,126455716831273),(93,75263749806794126671413301),(94,75263565078093479669145653),(95,616560638417000778309871083573),(96,864778000343506977),(98,37782510954694208404062237),(101,1008893187613794337),(102,4612194981816908103728),(103,9298240002411421466692),(104,16644751572),(107,3800484190580992712726),(108,136345952133207),(109,1121515609998917656),(113,16644735063),(114,1139543211977056444),(116,106114751766568),(118,279807697917627081478013059104),(119,633898146196754211055391187097),(120,1121514518138265747),(123,2515249074903823188992562502352900),(124,1842018978516606982),(125,9445602263833009979551),(127,13577312605487772475409),(128,954848893110493205),(130,16980295801),(132,4169428086951623770150),(134,2454463750954141640927145319997457),(135,954873082366664793),(136,1080947480969355317),(139,84122639949876),(141,16712081633),(142,9335137992516717682876),(143,117107988783156),(145,86321931657268),(146,968387732828315801),(147,84122639835188),(148,972895730904850567),(149,7969952790684990742580),(150,9187478466036428816584),(151,9187478466036428415125),(152,117108525670452),(153,117107988668468),(155,626473226044032464684051505287),(156,7969736621752241520786),(158,959382182840967301),(160,2040039),(161,689131016531509288),(162,37480131907821365579317276),(163,9335137974922853712048),(164,139104932864215),(165,65287897933450026016735272),(167,1032511212105847067167311986773),(170,8191327264457341788307),(172,8322490455),(173,1693419987123494985),(174,1711436583985127484),(176,37783101291041913840508953),(177,13208377720165358035017),(178,4612194981816908365865),(179,8523364102500124270645),(182,2031735),(183,1130522268155822230),(185,14020088513049668362285),(186,8322211925),(187,138001326964788),(188,12987070831177165430813),(189,563016481257537624),(190,279804977834492412866719129629),(192,7933005263191407755399),(197,389298647768720209674456344162082752798742),(199,6815166954715201037145109479039009),(202,15385147573954419638317),(206,1720437186572705854),(207,3579060206902842753032),(209,995397782834741403),(210,65287897906425674170875920),(211,16711983144),(213,34156213151735781605679149),(214,124825760303295214486478927),(215,13577312605487772540976),(217,67103352950434544265363508),(219,309511609325593316669022961676),(220,8302007694811181654068),(225,1720571877149515823),(226,1720443782971269151),(227,940937193163751225972681711689),(228,13909408048058460839965),(231,4612231007314922151961),(234,65289927318514504312086568),(236,37783101291044110581784596),(237,63472928966059913287019987789740040198),(240,35063018219430295808540720),(241,13134568225872584286281),(242,14093861977996673802271),(244,7969714099905612619816),(245,123710025162956),(248,4543794599349214674518097890803752),(249,4665503919507254166315983365726358),(252,107603732989098573951705156),(256,1022627332297918448244508639272),(270,1032479775865289179032518729781),(275,2353039317792059666067457017356308),(276,1139534413736173620),(281,69823768117495329182588980),(287,135800693096500),(291,3547457),(292,42540326499458052276906483848052277434),(294,7221260810945512785523048309915652),(296,95118829191208),(297,125905692565544),(298,90718635196456),(299,106114751782952),(300,106114751537192),(301,132504104607784),(302,7969925795479465107591),(303,125905155432500),(304,1026915284114505769),(305,16711753768),(309,16175112232),(310,1085491218207727668),(311,96218475716648),(312,15504023592),(313,15369576488),(314,1010265461698397453190225461277),(315,14020088513048594522141),(316,126455515504681),(317,16175128616),(318,1080990369708572713),(319,15503794216),(320,138548934615101),(321,1013428127953821748),(322,9298194926832661831741),(323,30226466255621554296102916),(325,3449191),(326,132503030849576),(328,11879620648),(329,84121833865256),(330,792724804889280552),(333,549710364511139938023779254344),(336,999917878962077875),(338,1693419988264460376),(339,111234310031324049505558573),(341,37480722248663321169764398),(342,136896043286552),(343,37480832969667857997201445),(345,9445872497404247769248),(346,124807187562548),(348,534850851397385166723711402130),(349,9445872497403912134830),(350,99136381775375726545518600),(351,1927602769834524742),(352,954873082366861401),(354,1135037413527748797),(355,959364588171845684),(360,1013430876867567812),(361,8301994206003068969000),(362,279807698323468965197577322528),(366,8449581681490282053765),(367,1121514519010205767),(368,633901773564549398249499918496),(369,534836343918515799165768106014),(370,1657386790648406055),(371,8449577176787116400692),(372,1031422181471461428),(373,131407076245695),(378,4612194981816908087344),(379,16980295892),(381,111225787599526599590420497),(383,846760851511083048),(386,65289853472966674903105576),(387,7969714099905478303784),(388,106389051208817216156344337),(389,1607853794032132156),(390,9335174003719872446516),(391,8892344059559652221088),(392,633901773084934052332917293244),(393,7748766871445798781374069129822252),(395,2194800035308558795624231751238143719144850545509338259524),(396,9445872513899807907892),(397,9335137989766461759597),(398,36876591366747332578648095),(399,77380144799410672119767247),(400,9445746381770938777753),(401,2454463750953551322596588917366813),(402,84122438541352),(403,8855446078258771329145),(406,8302007697010741805108),(407,12550823988),(408,12013690932),(409,8301940143016330559528),(411,7121298999745717608488),(412,7969714099905612628008),(413,77380144848943670346776751),(414,83569326497816),(415,37782510954694208404037649),(416,139101174472756),(417,334877730515001240240842055395069353697304),(418,20771662180297450013018200686637498397),(419,1031430428077113396),(420,103914923008052),(421,103366039732276),(422,103366039601204),(423,97867541938228),(424,4295393304),(425,103365100077108),(433,124825391327876395779563582),(436,4612240023311276949550),(438,56497321827628463581024879284966293510),(439,136342931841048),(440,1026875694917255192),(441,136904566513775),(442,105016045453470),(444,15301812341),(445,279807093676109726595594854462),(446,7261830583424462606339795325353990),(447,14020088509750529450037),(448,77682819070744941636558900),(449,968391031631585332),(454,12886147193),(462,7748189989271539518900845339451422),(464,3320765255823988736044),(465,12618036867212637823049),(472,71938096867584744782872718),(473,139100906020916),(474,106113677393950),(475,106115557072948),(476,9334921798840124416052),(477,37783101264015368273960980),(478,4612194981816908103740),(483,139100905775156),(486,1135011021691519029),(499,13245325257006199382081),(505,279805582297411222430007156758),(524,125358553669749),(525,959370085729984564),(526,99135496273106795925676049),(527,9445746381770133455005),(529,30226466282644251840389124),(531,77380439906779605461311540),(535,29017724957496355706208286),(538,1032479775865289179032518729780),(542,571996308270952321763145040020),(550,1139500876215558196),(554,309519165776233375328939712585),(558,4501514517374651056198),(563,102763159216205216163799060),(564,279805582297433748127946768416),(566,7727890247903465320234632484626505),(578,139102516387892),(580,85767611654165),(583,224306412503116),(589,76472970765273749857050711),(590,37480131907821365780660252),(591,7708187196958725059795520710180941),(596,126035128835749417312296977),(597,1026935627428962436),(600,1139543209829343284),(602,972865490711019541),(603,34155954888307702462160927),(604,255046177048816334215395442708),(605,37783396506501086663909393),(611,945885326543469931981370368008),(612,1720443785253085255),(616,1121517267924459716),(618,76171514123198172359172303),(622,126457260597391),(625,37783101291044113534861397),(642,959372834509135924),(648,240188780772721990180415242260),(651,8620331124837915842704693195817036),(656,36574064763938495931867165),(659,8458698249295653547034124026028085),(664,309520676712101926535529283616),(665,36574286151886228425007126),(667,37783396411919996327198749),(674,126035128889805807785943100),(675,14020088505353087230043),(679,12544200349672429617172),(682,10201079849),(683,2352999702199755993894608833871892),(687,4103824421484492980727261049865411836412264521),(694,2535603288354815978322932972199996),(696,240188780772721991279255486486),(698,255046177048825345263880806473),(700,3002106142924628551719135365234740),(706,999917878962077846),(709,37783101282029215551029279),(714,309519165776215362030210318416),(720,1697919188838514735),(739,140754200223945),(754,1720497661591560295),(763,36574286196927722256850973),(764,1860048775423705126),(784,117108257234996),(788,16711024740),(789,62642161468694643503783423150672904224),(790,34155954870293303415611409),(794,121510330744989),(796,1139508572796952628),(799,9445602263833278521502),(801,139103321989277),(804,2292167330180651074158434042773535),(805,135802303709236),(810,103364361871412),(811,299617157098822182934153920544),(817,86867928932439),(829,309512818362206001125912772628),(833,9076784491345179041942),(836,1612350795918647366),(838,8412688192242478899252),(851,4095641104608263618604),(854,74357239909522245437104278),(857,279805582186631672750512930848),(859,1860048775423967270),(862,108205022599516815476056137),(865,871543943390394558302225358921),(866,1139516820543406132),(869,1135023664799686749),(873,990910679572586548),(882,139104932864213),(888,4612231007313513136159),(889,309521584181274922949278072861),(892,702645111263600673),(894,255041340828965986292243947524),(897,63140865403075486146672815893079564334),(898,116558702321757),(903,65289927318511755197464628),(927,65289853518031261231382580),(931,479138177930515798609710892115968888504352),(939,126034243351507530727104548),(956,14363033721),(961,13909394535610311344207),(964,427883750270271519),(968,9445818456958974992544),(971,9445602264933461123217),(972,19608465969717661281411912662908141588),(983,36876591438814823563526206),(991,139103053717710),(997,8523395679382884892825),(1032,7464233777429770628539699872514124),(1035,1008911876090142745),(1039,1711436585126035516),(1050,90170222338100),(1056,210014103650366),(1057,33249039131141550371225632),(1058,9298185943824139460677),(1060,1040455223410417817),(1072,37783101318059662709833774),(1073,302093036476403157884106948640),(1074,37783101282031965873807433),(1075,9076770979995400216723),(1078,222652312633348),(1079,10603733055),(1082,1135030266232430748),(1083,12885336089),(1084,292189214410294069842731008032),(1087,1711436585998581852),(1088,77378373619193386508279909),(1089,968384431541919796),(1094,139103322218702),(1095,1153060608667254907),(1097,1153060608666992819),(1098,105563317338165),(1101,563016480183746622),(1102,37782363340203724858834988),(1103,954848891298914397),(1107,7969961801734012739720),(1111,3547423),(1121,37782732329136093173129247),(1124,309521886338924840862033125405),(1125,224854020571180),(1126,216060075294796),(1128,106389641527147773028409361),(1132,222657145061452),(1133,1031427678694064180),(1136,900825483422638105),(1138,9187446908949172985908),(1139,3252537),(1140,9076770979992178516051),(1142,9445818439364976550033),(1144,1085491220221452497),(1145,1711436585998581820),(1146,37783433377474536360624208),(1147,13208364209366677250121),(1158,990909029500002437),(1159,309519165776233378077987225672),(1162,1032479775422549306864979968052),(1163,7969952822025031721012),(1165,1693422187489181784),(1166,126035018123768025208995866),(1168,14020088513050473570349),(1169,12617969311018800898073),(1170,3318097),(1171,4612194981816908087334),(1174,1720439936224075835),(1178,125732454690519236097941572),(1179,302091525540503080380547072032),(1181,13208400242012121243686),(1182,77380587629359780008001588),(1183,97868145918004),(1185,1720442134777831503),(1187,1153060604707446836),(1188,13134644792563807584292),(1189,4422080338314117699579800034803847),(1190,1121528811319713949),(1193,1008889885857685557),(1195,954873078675611673),(1196,1134992872366907445),(1201,3514721),(1202,564565947324785437817053544500),(1203,106389051190796770332639261),(1205,911201247287785195743283626064),(1209,3481957),(1213,968391031027605556),(1215,1860048775423770686),(1216,106389641527148872808505361),(1220,7707625170970856638685789620125724),(1222,13134536697925339783204),(1224,117108257235078),(1226,968358042658816132),(1230,106115557081140),(1231,1720442135448969278),(1233,30528955996469639669587993),(1234,125358553636981),(1235,7969961819875954598024),(1238,16644571177),(1239,1720442135985766462),(1244,123160269267102),(1247,138553766912117),(1252,77681785940487368946647176),(1256,4612194981816908365884),(1262,126034796776346090681770057),(1276,299612018463099035160114962464),(1281,12986944727638820380745),(1289,42540427933773874762235299084995108889),(1307,106115556941876),(1314,139098758209588),(1317,1121518367771648213),(1318,74357461301979076927676551),(1319,12986944727638819987481),(1320,2039910),(1322,102762421305909871135760404),(1326,7822284264151601283133),(1329,1013430326977044532),(1332,1711436585125765173),(1333,1711436585126027349),(1347,126034243333491482144571412),(1354,9298185939425354899526),(1361,972865490711109768),(1368,37783027504065619404734508),(1370,126458199482487),(1388,116009483796532),(1389,954873080286290009),(1390,7969961819875954598036),(1391,999917878961823879),(1393,84122438606985),(1395,1720443785051881534),(1396,9335065932172424085664),(1397,6896306495139223013308140112478214),(1400,3416421),(1401,287236245327382477558554165316),(1402,3383639),(1404,9482761497897374318784),(1405,3416445),(1407,2535603292888878138225496202870864),(1410,999917878961578119),(1411,12885893173),(1412,106393368044172988675457056),(1416,563016480049528892),(1418,3383679),(1421,7969952794534623781000),(1422,87421443301508),(1424,1139531116745236676),(1425,9335137992517187469517),(1427,255044967938511261152081117216),(1429,871547570758171728896317431833),(1431,106115691282591),(1432,7969862721992052097160),(1433,13208400242012121243718),(1435,977347095474798616),(1436,959350843269759108),(1437,1693419987257696329),(1438,106389051217824415813804064),(1439,1153027618150424628),(1441,1153027620096696465),(1447,99135164195684672134651909),(1448,3137889),(1449,14130642861308324216864),(1450,7708226811039982191973114649083949),(1452,64987179143083960426365063),(1454,255046176938117856474140295190),(1458,8053653544),(1459,8486204919017993150497),(1460,3416405),(1464,15827743316089871400992),(1467,3449173),(1471,85768416796697),(1473,1693419988130127945),(1474,8523368657784918974599),(1475,8191327264457543114887),(1476,309514329519480530407497400349),(1478,7969898751339229552775),(1483,16711753840),(1484,16711024712),(1489,117108525670534),(1491,84122639433780),(1493,15348127969073642594329),(1496,9445705853218019000392),(1497,103364630306868),(1498,117110606028852),(1499,117107988676660),(1501,968384434159108228),(1502,16175079625),(1503,9445872513898734166068),(1504,990910129816936500),(1505,1153060607525888052),(1506,140754200223957),(1507,9335025395928627650713),(1508,14093875487145214853151),(1510,9335174030109158121524),(1517,36574359911844774595002397),(1519,9297843613625530097688),(1522,12138371980050819481620),(1523,9335178524913900683425),(1525,3449209),(1526,4464557972784060899348),(1527,139100905914420),(1528,279804977834523939713378205728),(1529,3383655),(1534,968361341596360756),(1536,77380587620358628872519732),(1537,1032498816004185719276344737844),(1538,99136086568917154631131144),(1539,8043753310768959438996),(1541,4624934147632914851794180778467380),(1542,4612122915973311488029),(1543,968358042658717828),(1544,118207768879236),(1545,1139542110049198132),(1547,7969898751338826735668),(1548,1711436584387518493),(1549,1711436585662906428),(1550,8117535783463565893684),(1553,66498779337639290651852852),(1554,116561655111769),(1557,887312490618208308),(1561,10200981545),(1564,9335178538107838930996),(1566,240188176162202194881391362056),(1567,240188780625112002195978715144),(1568,9335178524913699397684),(1570,968358592548855860),(1571,9335065929424986906676),(1573,968391031362986036),(1575,7969961801733610037300),(1576,2535603292888472287334577115463712),(1577,3481969),(1578,36574286151890077655572502),(1580,7969714099905276977204),(1581,1139531116677685405),(1582,106389641527147772021833753),(1583,126034501646459158531842116),(1585,135802303840308),(1586,309521584181274929547153317940),(1591,9187437930889862127668),(1592,279805581928377254618262143007),(1593,8412616123095850721344),(1594,131956697178221),(1596,2535603292888472296343975930331168),(1598,3514697),(1599,3547417),(1600,1153027619291390109),(1601,86321663098932),(1603,1032498816004185719276344778804),(1604,8117540287063797243956),(1608,125357748035653),(1610,125905154768936),(1614,7748358370275519288229152630349873),(1617,240188176162202194881257144328),(1618,99136086609457797950652484),(1626,279807093454708266964170965024),(1633,12885237785),(1636,3481929),(1638,900799097895395409),(1639,136904298913985),(1642,106390084249006641569308697),(1643,29319845722928921512034336),(1645,86867257270295),(1662,7969709596305985249416),(1668,12986944728738331992096),(1669,96718234826099057001496593),(1671,102762421323924269040902169),(1673,4612194984565821653040),(1676,99136086609457797950636040),(1678,35062427820024499074736153),(1692,85772108210197),(1693,99136086568917154765414417),(1695,106115355779217),(1699,1135037413527888044),(1703,99135717634043377827258436),(1706,1153058410315129045),(1708,12581075819022487420936),(1716,7932901679850289528979),(1726,1657386792527913008),(1730,309517654471344368206515503124),(1731,309520676712115439533501693984),(1732,3449189),(1737,35666890756857810613944352),(1738,102762974748767778006278212),(1743,85770296336469),(1745,37783212016548400020979760),(1747,12986944727089064181789),(1759,122609976574111),(1767,1711436585461653564),(1769,990910129817329812),(1774,1711436585461653596),(1777,9445818463005818880111),(1781,13208400238163695902767),(1782,7261974183562067068803485467795488),(1784,13134604257418516668484),(1785,141295566585920),(1792,945892579987693649463685537824),(1796,13208413752811003355174),(1798,106114751266832),(1799,1720439936224051259),(1800,623989487689483388551901184148),(1801,33853944789827131569438764),(1807,9445818447610508075117),(1810,15089787958355189424134),(1811,1153027619290603581),(1812,68916741670855888258367620),(1816,609133602681357536391301628050),(1818,309520072249196622818757050399),(1819,222657614962764),(1820,217709812637772),(1821,1121517267924459668),(1823,106389051190801168647585809),(1827,1032479775865289183980522479684),(1830,981902929958609095),(1839,7727890247903576009709022910128169),(1841,302093036956032015699217678368),(1846,1067478469435760772),(1852,7674638256168252850309),(1855,140754200223897),(1856,13909281932424078098464),(1858,2535603292888878138225495933976605),(1860,37783212016548400759275600),(1863,1139547611433017560),(1869,4612231000716443353117),(1877,309519165702432888233877053493),(1881,299617157098894243277373513760),(1887,1139547611432943809),(1888,1139547611433148632),(1891,972864940955304081),(1894,108203214796074095909396553),(1895,1720437186975481918),(1896,14093821435703349223455),(1897,279807697917618074278758318112),(1898,19275854702439425138042737774465122324),(1900,7969961801733609947271),(1903,972865490711117959),(1905,7969961801734012739732),(1908,9335178527112722612397),(1913,9076770979996407218326),(1919,1139547609352544449),(1932,99136086568917154631196689),(1937,102762421346446116274118676),(1940,990910679573217413),(1944,12544222866020157857817),(1950,14020088509750529499165),(1965,9076770979996205965462),(1967,1121518367436087446),(1973,14130737445697598799942),(1974,9076798002144061571207),(1977,8191327264457945718919),(1979,1121518367436087431),(1985,1139528917520589001),(1986,106389641527148872540037137),(1987,1139528917520195737),(1988,7121289985950399856799),(1991,1130525566757953671),(1998,8302007728900203028615),(2006,9076798003793396162695),(2007,33249039131139350811099168),(2008,1117019166727536681),(2009,67405584369311056089612424),(2017,8302007697010741919892),(2018,1693419988264329289),(2019,1153058410315030681),(2021,1008928926910234782),(2025,972885831676248197),(2029,972861642218995745),(2033,125359158239381),(2048,106389936675054052161806368),(2053,106389051217824415410806801),(2057,279803768724218863351327096840),(2068,9445746381771072995481),(2069,14093875484396838723671),(2081,1720443784716410942),(2093,302091525540503077081474916377),(2103,13134590742770001485897),(2111,4612194981816908169281),(2119,1657386790648668208),(2120,88521223381022),(2123,1720443784716410974),(2124,1657386792661942317),(2126,126034243351507530727178313),(2127,113945870734200160901775437),(2128,222105711403052),(2137,106389641527148872808988745),(2139,74357129229057799958372487),(2159,786473),(2164,1720439935150301243),(2167,13134604254669603110948),(2168,8412399899736201928725),(2171,10201538625),(2188,1013398437112283152),(2192,13135149197371340767268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c061c14914fd 0x4c30280bf1b3e 0xc9476c40bf817a 0x3f1c08c800f0d62) (w 0x14d45258e3b1e52 0x29c4063c5cb0fe2 0x10ba064ca7506aa 0xef44e88ecd07aa)) (q (w 0x1fa402186c907ce 0x187c5128a271446 0x29fc4ac86230c1a 0xd5403181a70292) (w 0x2f405f80c914ea 0x4c30285690282 0xb8447886c08027 0x4c53e40bd909a))) (q (q (w 0x15c18f84968027 0x7a205fc84d1646 0xec53a40c98472 0x356619806281a7) (w 0x4c2de8ebf1129 0xf6415540dd8fe2 0x3ebc16a80ed1016 0x19a43b181ff20b6)) (q (w 0x1fa43b187ae81bf 0x29e482d8a2e81c3 0x200410d8231199a 0x285c1e0882f0566) (w 0x163c538861714f6 0x5043028ebf0b8e 0x37444a884b0fe2 0x29d44fd801301aa)))) (q (q (q (w 0x29bc2d98ca481bb 0x29ec53c82bf18fa 0x27c50340e78282 0x283c50589ff01d7) (w 0x39e0a080e71412 0x2b0455e880308b9 0x10ec0738abf14fe 0x10dc4dc81571de6)) (q (w 0x2e8c6198263034e 0x3ca405d8659081e 0x292c26885bd1c76 0x1fc40a086050a6a) (w 0x2aa205dc0d501ba 0x280206acad10c2a 0x11415f40e797be 0x37ac02240f38d6e))) (q (q (w 0x37405d80d28227 0xb3c07940bb94fa 0x256c4b1880b0e72 0x24dc16a80ed1f5e) (w 0x250a069c7630d46 0x293206ec4e716a6 0x105c5a740ed8fe6 0x4862378b3281e7)) (q (w 0x2ec09acccf14f9 0x30e0618a7c82e3 0x11b438141918176 0x24d4579897d1bd6) (w 0x1b2439a821d03c2 0x16b40d38a8918e6 0x2a343b187e91502 0x200c3ec81411516))))) (q (q (q (q (w 0x292c541861f0c1a 0x44a0c9c2630c0a 0x117449d8d1314d2 0x24840d38a890e6a) (w 0x27344e78afb0516 0x200c0c98659212e 0x2a343f487630322 0x4c0b889fd1516)) (q (w 0x2ec00d8a7d0282 0x2ee05d8a7d0236 0x44e0c1807f1821 0x17140ea82d31671) (w 0x171442c80ee82e3 0x64600f8a6c81df 0x4e00980bb14fa 0x125a05dc66901a5))) (q (q (w 0x2f9407941938d06 0x94c16440f3882e 0x4641924097812e 0x5445988add0233) (w 0x13bc3a38df0832f 0x155c593897312ba 0x1054125893916d2 0x16943ef84b91e46)) (q (w 0x81433486488333 0x60c08a8324836b 0xc940574115830e 0x2be08a814d1822) (w 0x4564a18b511405 0x25743b789dd0741 0xe541c4809b0f5a 0xc746c9869f1086)))) (q (q (q (w 0x814334803d07aa 0x3e7201ec7df0fd2 0x71c1d0409b8b8a 0x1f7c5b48afb06fe) (w 0x1ee132807a8377 0x24ec68c878b048a 0x314c3b187e90972 0x24e45b38bf31992)) (q (w 0x105479185571266 0x29dc3ef81bd89f2 0x29ec5378a7114ea 0x4042e1858f0282) (w 0x2ea0e0c1a70b7a 0x2a9c51a81ff09f2 0x28045548aab1526 0x1fa433487988397))) (q (q (w 0x2b1c0e6c1ff0ec6 0x74e5038ac51476 0x2584332865d0a2d 0x75e3cc84150822) (w 0x320410d80e901f5 0x1f7c87881d281f7 0x7d4629896a83a7 0x3c8c2ab87631272)) (q (w 0x13e43ef810714f2 0x1e620eec9fb082a 0x7320f0c66903fe 0x27fc54d8a33020e) (w 0x29ec3ef80fb03ba 0x69c07d81cb03a6 0x163c0a083c11096 0x29d40e088950b7a)))))) (q (q (q (q (q (w 0x157c50441c18b86 0x1e9c3d8852d06ae 0x2da45f98c530aa2 0x10444ae895b12c2) (w 0x1f7c27c85570d4a 0x29f42de8a708397 0x84476a81ca839b 0x72e27c87df020e)) (q (w 0x24ec49682e51195 0x2fcc58a8c53091e 0x24cc49c86650cba 0x1d8c27c8f230a22) (w 0x27ea0e9c4150fd2 0x204c2c781410396 0x4c0e681110162 0x29f42e1895314fa))) (q (q (w 0x70653e80130382 0x72e3ec83a50139 0x2d9c5128b8915a1 0x42640dd8810839b) (w 0x2fcc58a8c530386 0x199432e84150822 0x3b4c4ae895b12c2 0x1f7c62e87990aae)) (q (w 0x6ee3f4876309f2 0x50427c81cd16fe 0x7760d38a06839b 0x50400981cd037a) (w 0x3cc20dec7df14fa 0x13d45bb8019050e 0x19ec0db84c50cba 0xe9473181cb1382)))) (q (q (q (w 0x243c4018c19040e 0x2a8450d87630fd2 0x15a40de89ff1536 0x29ec53e81410026) (w 0x163c2de8a710202 0x25c597401994fa 0x31d44ef8259066e 0xe1c517873314da)) (q (w 0x38dc459824f0cf6 0x16540558e890e7a 0x3cc1078a7f08aa 0x1d8c3f481bb03c2) (w 0x1f7c2c7810714a2 0x16f453889fb09f2 0x4c00c8a7b14de 0x27c0ee401994fa))) (q (q (w 0x5041ab8a09141e 0x29f400c81110162 0x29f42e18a750382 0x1a940eb85568033) (w 0x35642a7409789f2 0x6661980188163 0x135426e8e791c51 0x4bc09681f513da)) (q (w 0x31744688a4b0b06 0x28944b182ef0cb2 0x72c4e28da315fe 0x1f644018ddd0e6a) (w 0x2b4456284f90a6a 0x1fc40a08acd1552 0x29da079c5b30d22 0x69c75f8a7f013e))))) (q (q (q (q (w 0x69c0798a7b0fe2 0x29da04fc7f11d7e 0x27c53d8a7f011e 0x640d38ebf0026) (w 0x283a047ca7d0fe2 0x23c5048a0b01d6 0x1fc40a08ebf034e 0x23e43b801914fa)) (q (w 0x11204fc3571519 0x24ec34480eb925a 0x256c1798bf3162a 0x6ac3f486a51da6) (w 0x23c4fd40f38ec6 0x3afc470408f9866 0x29f44ff80190fe2 0x69c54c4101811e))) (q (q (w 0x15a40808aa1121e 0x29f40a08a9b0026 0x27fc1ad808f153a 0x52440b408f811e) (w 0x52450287f11d7e 0x6653e8019011e 0x1d8c3f4846d1d11 0x2a2c080c7351bba)) (q (w 0x40455e41079512 0x4460a08ccf157e 0x69c0888357020d 0x27ec53f87d90282) (w 0x2b04667809e8223 0x29f400981111416 0x219200cc019011e 0x27e5628aa90b5a)))) (q (q (q (w 0xd6c00cc01914dd 0x6600c808f067a 0x10ec0fa8b71057d 0x3d7c32c8ef3030e) (w 0x28ba047c5cb0fe2 0x23c0a88191036a 0x4c5288a7b09f2 0x29f400c80f1064a)) (q (w 0x3cc0a88fda811f 0x6d46128a77145e 0x7c2e58a5114da 0x13e40788325034e) (w 0x29f400c801301e7 0x7d407a81988223 0x28fc0a88187030a 0x2a3456385a5007a))) (q (q (w 0x23c0888acd1556 0x172c0a080131026 0x7c0788325034e 0x29ea01eca7d0032) (w 0xf442e8bc501e6 0x29f400c801f0026 0x26440c4403d94ea 0x1aa435d8f77011f)) (q (w 0x172c3f88d55018e 0x622063c0f1064a 0xbec1a280f52232 0x1ecc3d287b11b0a) (w 0x151439a8eab1332 0x2aa45628803082a 0x40453b40f38732 0x29ec3ec810701e6))))))) (q (q (q (q (q (q (w 0xc940d3801f0282 0x1fc47478a7f01e2 0x4c01e80c70b96 0x4e537801914fa) (w 0xf600781531eb5 0x7ca063c3550321 0x3ce0a8867f0446 0x29f400c80c70025)) (q (w 0x4c2358b648027 0x19647b590968033 0x1fa42c485870876 0x30cc00c41078ec6) (w 0x44606382628033 0x4e53e80130032 0x19a471a8e271b0d 0x18c009401983fe))) (q (q (w 0x18a097cc3314fa 0x29f4009812f018e 0x12942508af28027 0x382063c145093a) (w 0xfec15d412f879e 0x2c6a0ccc40104ae 0x110461f41ab8baa 0x19e03384fb036f)) (q (w 0x26440c141bb8426 0x187480941bd85c6 0x72e0548a6e8383 0x4c53981410101) (w 0x29d45378a7b14fa 0x75e0098a72839b 0x776235835b16c9 0x7340ee811113f5)))) (q (q (q (w 0x7c4fd411194fa 0x280400f8a82839b 0x7863728a7083bb 0x79e53f81d702ea) (w 0x22020f4ca7d0222 0xe453b8673076a 0x50453c8691034e 0x29bc53681ed90ae)) (q (w 0x29f40f4801b14f6 0x29f20ebc11103ae 0x73453e41e783ce 0x2a520e6ca6d03ae) (w 0x110440983e3034e 0x29f40f3801b14a2 0x4c53981cd0222 0x162c51e401394de))) (q (q (w 0x4e0098a7a839b 0x4c235804314f9 0x97424b40138222 0x142424b40439642) (w 0x75e0ba8a708223 0x1de0418077001d 0x20e30c84ef1879 0x175c59b80a91411)) (q (w 0x7a604389fa83cf 0x7e518801f13ed 0x4a06ec66501b9 0x29d2009ca7d00c6) (w 0xd6c00941ef8b3a 0x285c00b8a2e83e7 0x81c0ff8a6d05ee 0x6440f989fa802f))))) (q (q (q (q (w 0xd54009419194fa 0x63c34d40138322 0x6462d88a74831f 0x7ce1818e3711a5) (w 0x84e4fd835f0025 0xebc1df8b2f0f2d 0x182436142159686 0x8763f98a788433)) (q (w 0x1bda118c43b1de5 0x4a11bc6f5008a 0x41453f424b86b2 0x38dc59e88d8820b) (w 0x207a127c9671b4e 0x13bc30c84730946 0x9760068a7084a7 0x11a088c5130221))) (q (q (w 0x34fc03e800f00e2 0x1f8c29340478222 0x29ca038c9ab0026 0x16d453a407d84ba) (w 0x4a40aa800e8223 0x1efc2168e4d0d0a 0x16ec6e985630c66 0xdd419041558a6a)) (q (w 0x212412d88592052 0x9741e6832084bb 0x84c077825b10b2 0x9760098813160e) (w 0x99653f802f14d9 0x29ec125825d0426 0x3a6c554425d94e6 0x28943c88a9b074a)))) (q (q (q (w 0x8ec018885915a2 0x92c545802f01de 0x84c009825d159a 0x1582077ca7514e6) (w 0x29c429a81710c7a 0x1fe40e48071142e 0x99453b8a6f02ce 0x3bc3e9827f160e)) (q (w 0x1f8c53982130b8a 0x29d453c824b0026 0x2be057821280e3 0x1c653c827100e1) (w 0x6f2077c27b14f5 0x28bc11d82d3163a 0x59e10985d114da 0x59c0e8827f00a9))) (q (q (w 0x1c41258a750026 0x1c42b4877901de 0x30144ef40718026 0x61a042c05b010a) (w 0x46610981830232 0x6aa038c07114f1 0x1ac0474171845a 0x6ae1258a6c811f)) (q (w 0x285c53d801d00a9 0x1fdc13d885b0026 0x1c400980110d22 0x2c4202ac1ab0dde) (w 0x166c02a861d074a 0x15637780710026 0x7d403589910349 0x303419f80c5145e)))))) (q (q (q (q (q (w 0x17540448171142e 0x4c2cd805508d6 0x84c37780710cc2 0x4c0088a7f0356) (w 0x1ae11680ae80ab 0x23e2ea8221011d 0x285a02ac05514e5 0x28bc2d88c0d00d6)) (q (w 0x1542df819714de 0x29b437780710026 0x3ba057c2130496 0x28bc7c38a170bee) (w 0x16fc0cb8a7f14de 0x4c3e980af00aa 0x92c53686ef00e2 0x29c402ac27f0426))) (q (q (w 0x4a000c0130002 0x453940af8ef2 0x54409281928003 0x9fc00140ef8b92) (w 0x1bbc03880550002 0xe8c46640018026 0x1c1008af5116e 0x5ec22089a90eda)) (q (w 0x198453c8a6f0ff2 0x400987d30b36 0x29bc2998166800f 0x8ec2e881190276) (w 0x1f4c003807114ea 0xf8c0098001156a 0x4c08282130356 0x4c2cd808a800f)))) (q (q (q (w 0x21c020802080ab 0x29d40188a7b02ce 0x23c0b8805500e2 0x4c00881ab07c6) (w 0x84c003808908d6 0x2bc5398013020a 0x1c0358212800f 0x14d409e802a8043)) (q (w 0x7f43348bdb14e2 0x844d38a17145e 0x6ac3f185c90112 0xae00980070426) (w 0x1fe433486051d01 0x26440518a2f0ac2 0x7540cb8f870322 0xc53785bf0a6a))) (q (q (w 0x6ac3f187d30056 0x1a4400980070426 0x285c33480c48083 0x64401080a3145e) (w 0x29bc2df81d5032e 0x10453f802b0006 0x4c00382130356 0x15041a240038d22)) (q (w 0x29dc0678c7503b2 0x264244862304e6 0x15a4018807d14f6 0xbc0008a790fc6) (w 0x4c1f182651006 0x29d42e28021142e 0x6ac10980070006 0xb4c60781188057))))) (q (q (q (q (w 0x17140d5823b03aa 0x84c003800314ea 0x2cec0158a6e805f 0x29c413b89c117d6) (w 0x844018a17005e 0xc53a85c504ca 0x84c0d583e314f2 0x600980070002)) (q (w 0x131a001cf8302a9 0x26cc63e89a9162a 0x23dc1d186a6800f 0x4c1ae80008043) (w 0xc1411f803c8003 0x16fc01a8621192a 0x4e00082e70a6a 0x2e1422c8867001d))) (q (q (w 0x144d6402b8fe6 0xbe5e087bf0026 0x473f87f10701 0x29fc000802f007b) (w 0x29fc0088a72805f 0x69c53e4011805e 0x211c2eb84268083 0xd453e80558002)) (q (w 0x21c0408a7a806b 0x1b4401a8a7d0282 0x4402090df14e6 0x132008ca7f005e) (w 0x156c094402f909e 0x47c099800f0f7e 0x401740358002 0x13600889fa805f)))) (q (q (q (w 0xa5432c8049216d 0x1ccc12b826f05aa 0x318c77480a70546 0xd041a5832f0f86) (w 0x28ba024c001192a 0x12430280350a42 0x3c2428a170a6a 0xd045da83530266)) (q (w 0x29ec1398a6f09f2 0x17c0008c95005e 0x3c09b8a75040e 0xd2c53d81330f86) (w 0xd040178bb506a6 0x29bc05a8a170b6e 0x1341b38c9504e6 0x453f84850022))) (q (q (w 0x4cc16e4011820a 0x460088a7c806b 0x3bfc5364049834e 0x124661804c80bf) (w 0x29bc01c862880d7 0x29cc0a086d114f2 0x124026836100be 0xd04425893d0ba6)) (q (w 0x40088a7f00d6 0x29cc3728a750cc2 0x124026836100be 0x3eb2008c01114fe) (w 0x20d424b800f0bea 0x16fc5e082e7047e 0x464a86210026 0x612009c0010706)))))))) (q (q (q (q (q (q (q (w 0x3c014829500a6 0xcbc1e58433056e 0xd3c0128835122e 0x18842e8835315b2) (w 0x464a80111026 0xa5412b899c8053 0x3db45828adf18c6 0x8141f940398002)) (q (w 0x13619882c68093 0xd202fc0010a09 0x402640358002 0x4e00989fa809b) (w 0x108a035c6d103d1 0x11ec6a78253002a 0x13e40d682190882 0x9ac1388a7b14f2))) (q (q (w 0xa41a98a75070e 0x14fc3688621000a 0x26a42cf8c950022 0x258c63e89ab15f6) (w 0x1ac4fd80011366 0x1ac5c1801314e6 0x443e6801314e6 0x384a009c00106de)) (q (w 0x2c4443f865d0562 0x2cac10389671c02 0x2bec401861d19aa 0x258c4d48b151356) (w 0x1f342db87f91366 0x179401c40158fc6 0x29ec138800f14f2 0x29d42dc826b006a)))) (q (q (q (w 0x1fe44d48b15002a 0x14d41398a6f0b6e 0x1f343688a730fc6 0x17c50b804d0022) (w 0x14da00ac001192a 0x1af414a40298002 0x34ec4ef825900de 0x29ec1388a790882)) (q (w 0x31f41398a6f04d6 0x1fe44d489b317e6 0x2d400a87e70b46 0x325402680110f9a) (w 0x4e009800106ce 0x4fc63c8b150739 0x33542b887a112b6 0x335c06e85310106))) (q (q (w 0x81c22088030cc2 0x4c53e40158c3a 0xd618e8a3c8027 0x3222026c1a70025) (w 0x4a035c0010c7a 0x198c0db406f8e2a 0x60c02d81f5042e 0x4a038c599030a)) (q (w 0x20e53d81cb0e36 0x204c5398af91789 0x21e1f180130022 0x4ec58e8049145d) (w 0x7d40e08a168093 0x6140c1807100b6 0x16e27c84410b32 0x97c2198ad918dd))))) (q (q (q (q (w 0x18842eb805b0092 0x29e403789fb14f6 0x21c026836103d2 0x4c0a080110da2) (w 0x1cfa024c0010d22 0x16e0008131146e 0x1c6000804906a1 0x187461e82df126d)) (q (w 0x1a427c8803040e 0x29bc3148a170b66 0x14d42de871b00b6 0x1c453c8a7314da) (w 0x50400886d1009a 0x20a008c0490026 0x5040088a7900de 0x437c02640118026))) (q (q (w 0x2b6c5d840118022 0x2ab2009c58f0022 0x2b6c00980498b4a 0x13687b8a0c8027) (w 0x9cc56d8049153d 0x13e440840498022 0x1d8c1068da712ce 0x285c5378a7b1406)) (q (w 0x258c629870514f2 0x1f443fc89b31362 0x1f8c00886d114e2 0x124139827114fa) (w 0x9ac64a8a7f089a 0x9cc00940498002 0xec58840138022 0x48c1a983871026)))) (q (q (q (w 0x2c4202dc0010022 0x16c44f88130502 0x1240098a7d0022 0x9ac64a83e310be) (w 0x26b402680010d22 0x2ff415c401387c6 0x5442e48123042e 0x45c03040498002)) (q (w 0x16e00080f5024e 0x4e000801306a1 0x4c2b480110ef1 0xd9c135401394fa) (w 0x41dc40618026 0x57c139832680df 0x4434880610026 0x316c037804680c3))) (q (q (w 0x11e000821b17fa 0x4e009836700c1 0x1e62030c0f915d5 0x4c53e406f90f2) (w 0x3a038c7150027 0x48c1158edf18b2 0x1c453d40838002 0x21e2e58ee280e3)) (q (w 0x113409182170271 0x239406540898002 0x41f186910182 0x22c0448a168117) (w 0x83400985cb01e2 0x1a4442e8e7e8113 0x4e2047c3e30efa 0x266000844d0246)))))) (q (q (q (q (q (w 0x5444f08ae3030d 0x1450c80c10416 0x7a051c00103ea 0x20c04389e10406) (w 0x172c07880a30246 0x7e00081f5000a 0x10fc20b80a515d5 0x2da43eb90131946)) (q (w 0x1854352895d15f6 0x1c6c00940a389f2 0x1c148488098814b 0xdcc0368ed30cd2) (w 0x29bc27c8011184a 0x3c42e5814114f2 0x4c0d382fd014a 0x41a8807113f6))) (q (q (w 0xe1c02888da80db 0xda45b4805b18a2 0x32d44ae87670eca 0xec3eb86a51da6) (w 0x3094538806d14fe 0x29453784f90022 0x172c3f8814114f2 0x27ec00981a705fa)) (q (w 0x16e000835100e2 0x4c02d8089011d 0x2944fd835100e2 0x2a4539405b8002) (w 0x29e40528a6f00b6 0x16e03880130282 0x4a036c17514e5 0x16c1b08089834e)))) (q (q (q (w 0x32044a38b2e811f 0x410d884b061a 0x26406f8a2e8133 0x1b4401d86150c26) (w 0x13e40a08a790b52 0x44538871b14de 0x4c0478a6d00b6 0x104465140a580e2)) (q (w 0x26451781ff01be 0x16a40a08a7914fe 0x32740d7409989f2 0x24cc49c8b1518a6) (w 0x123c51780610436 0x3a2408a905b0cba 0x1f5c40180ab0b2a 0xd1c01b80a50132))) (q (q (w 0xdcc2d486d1146e 0x13e40a08a790fd2 0x29c438d8a6f00d2 0x23c53680710022) (w 0x402d80890026 0x314c051881080c3 0x19744b0844505e2 0x404c76984110cca)) (q (w 0x81c058806f18ba 0x18450b87051a72 0x1c6c53784f900d2 0x57c36883730fd2) (w 0x16c0088a710b52 0x50453c80710112 0x41a540138026 0x186000834e80b7))))) (q (q (q (q (w 0xeda037c0010699 0x41a940718002 0x23e00081308113 0x47a04cc001022d) (w 0x409940a38002 0x2be0008330814b 0xcba062c00106d5 0x41d940cb8002)) (q (w 0x37e000834881bb 0xf1a08bc0010681 0x45d341198002 0x496000899c823f) (w 0x24fa093c00112f5 0x45f741298002 0x4ce00082b48263 0x300209bc00117f9))) (q (q (w 0x460141398002 0x4fe0008c0a827b 0x1a320aac0011799 0x460941678002) (w 0x61e0008c1682e3 0x308a0c8c0011839 0x461541938002 0x6960008bbe832f)) (q (w 0x31020d5c0011871 0x462241ad8002 0x7060008964837b 0x2f020e5c0011895) (w 0x432541d18002 0x7660008bc283ab 0x318a0f4c001189d 0x463241fd8002)))) (q (q (q (w 0x80e00085788403 0x2eca105c0010899 0x452242138002 0x88600082828433) (w 0x1cfa116c0010909 0x45da423b8002 0x8a60008228847f 0x2eda125c0010499)) (q (w 0x44c4424d8002 0x9660008ad884a7 0x1bca095c0010255 0x4387425d8002) (w 0x28600080a084bf 0x106a132c0011105 0x4258426f8002 0xa0e0008c8884ef))) (q (q (w 0x298a143c001188d 0x464342898002 0xa5e0008914851f 0x48a14cc001167d) (w 0x431041238002 0xaae00086d28553 0x320a158c001146d 0x421a42b58002)) (q (w 0x9b6000826c856f 0x6ca0dcc0010371 0x431c41b38002 0xaee0008c948573) (w 0x1952002c0010009 0x436242c38002 0x5de0008176858f 0x952028c00100a1))))))) (q (q (q (q (q (q (w 0x412842558002 0xb26000842684a3 0xa4a167c0011069 0x417f42938002) (w 0xb56000833285a7 0xc6216dc0010659 0x417442dd8002 0xb86000837085bf)) (q (w 0x8ca171c00106a1 0x41c042338002 0x6000838285cb 0x2c7400780990305) (w 0x29ea04ccb8d030e 0x4c53a801b04d6 0x9ae158806e830f 0xa840a982df001d))) (q (q (w 0x1eac37a843b0b0a 0x1d8c767883d0cb2 0x4ca16fcbf3162a 0x2bec0ae814f070e) (w 0x22744308b548267 0x63448e414f8fae 0x2024336860f0a5a 0x636274908e82bb)) (q (w 0x48c117811305b5 0x82468541138b8a 0xf540798a2e8413 0x9c453c82df079e) (w 0x29bc2d587f91352 0x29f43f187d104e6 0x61c15d81a7059e 0x1714171801114e2)))) (q (q (q (w 0x6c0098a7513f6 0x17e2079c01314ea 0x2c543b1897f01d6 0x19d40a7825281d7) (w 0x425c09981e507ae 0x190c53f88032086 0x29d40088a710352 0x1d8c5368afb0026)) (q (w 0xe9c3c4414f830e 0x410c84b909f011a 0x2c542d787d11006 0x1bd20f2c7631352) (w 0x18141b68bed088a 0x45c02d87c3035a 0x285c69c81e514fe 0x9c453c8763029e))) (q (q (w 0x4c53a836514da 0x16bc3e882bb02be 0x2c545f989ab16d2 0x3f144d88c531352) (w 0x443f18a71030e 0xd9453e414f94de 0x79607981a7035b 0x1c0c6807b0df5)) (q (w 0x4cc3b1842f0992 0x29fc53c9097038e 0x794536822904e2 0x2c54629814f145e) (w 0x26c45b48afb17e6 0x29bc7e289ab1352 0x29f43f185af04e6 0x29c40c382bb034e))))) (q (q (q (q (w 0x15a40098a750022 0x4c53a801b01e6 0x1ec3bc804080f7 0x4c53a801b0022) (w 0x4e2d38a748023 0x252a020c3d71c1d 0x90c13c80b9053a 0x1d60c0807516b2)) (q (w 0xa7c1bb826104dd 0x440e881bd0346 0x3dcc270807480f7 0x141c03d800f02a6) (w 0x3ec400082a90396 0x440e886330f7e 0x1dd4287824880eb 0x37441388290486))) (q (q (w 0x4ac16981890262 0xaa429a80311c52 0x1d400881d10f7e 0xb4c0df818880eb) (w 0x14d40188e290256 0x440e885bf0552 0x26fc1408c1a80f7 0x1f5479e40b98022)) (q (w 0x4405c8ac91452 0x3ce1ea8bc88173 0x2e44dd8b15145e 0x2e60e8860502da) (w 0xb8a03dc9ad00f5 0x1ee53f807b0172 0x135c3cd80b70485 0x1f2c06e88290312)))) (q (q (q (w 0x1164172825f0256 0x1fcc5c2802b0ee6 0x1ec5e387bf00ea 0x14d415481d10b7e) (w 0x29d45398a7b13f6 0x6b4536402b94e2 0x3a015c02b00eb 0x1ee0e585bb170e)) (q (w 0x38a407787bd0381 0x42df81511fa6 0x4429a82a9024e 0x5fa05cc9fb016f) (w 0x48c10b82550286 0x3760a8820b026e 0x2e653980b914e1 0x3e0c0518dbf00f5))) (q (q (w 0x1d405c40038006 0x954030402b8056 0x6fc0ea4061814a 0xc1a03ac1831eb6) (w 0x5340cb800f037e 0x14d431a807502a6 0x16fc09381d10552 0x3c0e58a6e80eb)) (q (w 0x1d40f88153029a 0x1ee15485bf016e 0x16c427c83790cad 0x2dc03a80c100f6) (w 0x26b400881d10c0a 0x29f4015816d21ee 0x29b453a8a7314e2 0x91489080a68057)))))) (q (q (q (q (q (w 0x1c1410582b90232 0x1a7c53f87ab0c0a 0xf5433480f3135e 0x26ac5788a77040a) (w 0x26cc4b189a9162a 0xaba03ac0110ff2 0x1d5c501820d12ce 0x3743828a1718be)) (q (w 0x29bc6ca829714fe 0x1d451780311922 0x26ac4d98b6912c6 0x29dc3e8853f0ff2) (w 0x26b487b801114f6 0x29d4015801302da 0x87c08689de80f7 0x12602482650e0a))) (q (q (w 0x3743828323142d 0x29bc72384f914fe 0x26ac51780491922 0x29dc53a82a500ea) (w 0x14fc03d89ad21ee 0xac3e8801302da 0x22cc125402b8022 0x25743d6909c8093)) (q (w 0x1d62d288630d3e 0x317c43686d50091 0x3f402e8af10eae 0x2b4651895d0216) (w 0x185c3ed84fb0612 0x12620a85a5041a 0x29cc536802b14f9 0xac410d8f888057)))) (q (q (q (w 0x1ee1f182e280bb 0x694418884f0eb5 0x1efa056c011022e 0x944056855d1f66) (w 0x16140b781d503fa 0x8fc5dd80771de6 0xbb205cc1cb022e 0x1a2c15184df04ae)) (q (w 0x2b4406880f1f1e 0x3a41288294815b 0x95c12084028183 0xe142ae82a30086) (w 0x38c41508f8f03aa 0x3045dd8535000a 0x72c00780b900a6 0x8fc31981a100ee))) (q (q (w 0xec2021c003022e 0xb1c04480cb0522 0x135c26f848b1fc6 0xc05687bf0086) (w 0x14c060804f1776 0x1dc0e5800f0172 0x10e0088117047e 0x13e08b825b028d)) (q (w 0xbc0278251165d 0x3c12a8088805f 0x1de11f824d00a7 0x3e1413a82d91c49) (w 0x258c0ef8841033a 0x26a44d988af162a 0xa940ff8669136a 0x29ec53b8a2f142e))))) (q (q (q (q (w 0xdc09d83cf0062 0x3e0c00780b90086 0x4443f181cb0b76 0x4408b823f045a) (w 0x20fc40081a48087 0x13c52783cf0c0a 0x29ec6f98b1512c6 0xa942fb89a91366)) (q (w 0x285c53787cf0cd2 0x8b40218a77145e 0x4443f183e314fe 0x66c70840438022) (w 0x22605780a31ad2 0x94442d825b00b9 0x37b40ed405d81f6 0x28e3f186c90d12))) (q (q (w 0x29e42d0876306f9 0x2fcc53b803701da 0x64a056c0111352 0x22ec056800f014a) (w 0x195c4b18605049e 0x3acc27c89b30cb2 0x29bc53d8207054a 0xc017823f142e)) (q (w 0x29fc3e78117045a 0x1f8c29a804314ee 0x44015807b0222 0xbe15a80528007) (w 0x62001c00314e1 0x644018860510b6 0x94415182571026 0x23c03780cb00be)))) (q (q (q (w 0x402c4ef40198562 0x26cc1e78963066e 0x6453782a50de2 0x28bc50b86690562) (w 0x1f3408887e314ee 0x19a40e740198022 0x17200cc019145e 0x285c021c05f0562)) (q (w 0x73a029c8130032 0x3a02ecb870cb2 0x72c2dd805d0112 0x3a02ec5351026) (w 0x29e459780ed012a 0x89411f83130806 0x13942778bf3162a 0x19741c383a70726))) (q (q (w 0x72470689df0cb2 0x73c58886571352 0x17453782a50976 0x14c103861d14ee) (w 0x1f8c29a80190086 0x443e688130222 0xac03d800314e2 0x66047826a8007)) (q (w 0xb8a001c00314e9 0xac021c3e306ce 0xc442d40038006 0x224c02d401d803a) (w 0x13c59782510ea2 0x29fa029c117109e 0x9fc53c405d80f2 0x258c68480a300f3))))))))) (q (q (q (q (q (q (q (q (w 0x26a44d98bf3162a 0x29ec01782a5006e 0x45c3f1846b0062 0x4410c866914ee) (w 0x2c540fc883e8113 0x26a430283cf15e2 0xa944fc804f1356 0x145378c91064e)) (q (w 0x45c009853f0fc6 0x285a027c01114ee 0x19a4027808917b6 0x1f8c02e8a2f03fe) (w 0x29ba027c07b0026 0x1f8c53b82010062 0x12c53d405d8022 0x29bc00e8a1700ba))) (q (q (w 0x4c3f18a7f0402 0x28a00ec01114ee 0x29e401b820f1c7e 0x11c13f802f13be) (w 0x2fcc08b807b026e 0x26cc4b189a9162a 0x1f8c0298a7b054a 0x1e2023c01114ee)) (q (w 0x119c10387b10c56 0x2da40238d39142e 0xc9c00582a51356 0x29dc00e805314f6) (w 0x1f8c002807b009e 0xac00180130a7e 0xac0218a750022 0x232a001ca7d14e6)))) (q (q (q (w 0x29da005c3a70726 0x18c00140138022 0x25746d38316803b 0x13bc5f98cc912e6) (w 0xae499893916d2 0x10e71c88e70189 0x281c50484e31415 0x11e008814101b6)) (q (w 0x29e4027cc91019d 0x2f142e3803b14e2 0x217453980110282 0x7653a8003003a) (w 0x3ddc525882700ed 0x16cc0694053978a 0x29ec4fd8a7909f2 0x18c0a086f90126))) (q (q (w 0x14c32c803d045a 0x4c536800314e6 0x48c0284053803a 0x2732028c7f10b96) (w 0x267c07a8245150e 0x29c400817700b6 0x1e74070405d9062 0x1b240a280c70e6e)) (q (w 0x1ccc02e40798ec6 0x204c302807906f6 0x236407c90a103a6 0x199439b8739091e) (w 0x10540698af30cba 0x29c43b184f90fb6 0x27ec1088a7b14de 0xdc0d480130d92))))) (q (q (q (q (w 0x18c0178051021e 0x29cc13181190432 0x29e40298003003a 0xde53680030282) (w 0x1d2028c15119f9 0x14451f866907aa 0x12430b829313de 0x2aac51385cb041a)) (q (w 0x1fa41318a0b153a 0x1d6049800280bb 0x172c0fa88a70115 0x34c39b804280f3) (w 0x1f6c20a85a515e6 0x1fdc149807914e2 0x17427c87630d92 0x1cdc37e404380c6))) (q (q (w 0x2bcc5f88b270216 0x10540be8617044e 0x1be450089f50fb6 0x1d427c8043021e) (w 0x98c364805d0ec6 0x29cc029801300c6 0xd2021c0370006 0x27b43d387ad00a2)) (q (w 0x5f430b85a50526 0x289455485cb0092 0x10c5048a9b159a 0x4c03182630282) (w 0xdc0018a7300a6 0x343c0158d1c806b 0x1fa43ed84150c2e 0x2a745668aab144e)))) (q (q (q (w 0x347450b402b92ae 0x13e453887db082a 0x4c108802b0126 0x504131881300c6) (w 0xc00e8053006a 0x5440c2402b806e 0x25c05d80f51462 0x27f42e5801f0526)) (q (w 0x169427c86171a3a 0x2a343f487630fb6 0x2a0c5408c731432 0x4c01b802b1516) (w 0x18c409814100a6 0xc00e8a7304c6 0x4b200eca750022 0x29ea00fca4b10ea))) (q (q (w 0x23c71d402b80c6 0x243c27186051526 0x50454c8aa11536 0x23c71440358022) (w 0xde00885350b7a 0x10e008803b009d 0x354562886515a1 0xdc0878a710086)) (q (w 0x84c0178009006a 0x98c00281410562 0xc00e802b00c6 0x1874487402f8022) (w 0x2a645508a9b1436 0x200c47a40358022 0x10e00882e114fe 0x2b2c511861d0b29)))))) (q (q (q (q (q (w 0x81c05940498022 0x3bcc083843b1456 0x103c21b89b902ae 0x38ec79484d1049a) (w 0x1b242de85350fe2 0x196427c85b30092 0xafa024c011003e 0x9344b181570462)) (q (w 0x17d4859868b1c22 0x16cc024860510ea 0x16f429a87f10086 0x10e27c801f0cb2) (w 0x200c39a87d51d09 0x2b445128b670b66 0xd402182ad158a 0xf8c0a0801f0cb2))) (q (q (w 0x740158263000a 0xd6008802f0006 0x4454c802d1541 0x11c1a181dc805b) (w 0x1fc400283e314fe 0x268c51540438022 0x4455788451596 0x2fcc58a81c2808f)) (q (w 0x2744ad8ed30016 0x123c5118b2b040e 0x45408080ab0cba 0x200c27c87630b2a) (w 0x11c20c809f0022 0x1b2c01684f90086 0x5040178035021e 0xac0318263000a)))) (q (q (q (w 0x29d40088003003a 0x1f0c122805a8017 0x1012016ca130972 0x20040cc8733025e) (w 0x45c0d582b31066 0x70c0f9402f9096 0x1ce478c90b3035e 0x25f44cc89cd0e6e)) (q (w 0xa3c579891312ba 0x1b2453887db082a 0x27ec01786050026 0x45c00283e30ec6) (w 0x29bc0a08a7909f2 0x3afc2c78a7b14ea 0x98c031800b1dfe 0x29cc00e80030fe2))) (q (q (w 0x765cc80028017 0x624017ccc313f5 0xdc011823b037e 0x14d4005808f0506) (w 0x7423580030b7a 0x74443a8fca8047 0x2c00f802f016e 0x3b0413e401f8006)) (q (w 0x2c0a08023003e 0x11ac00185bd0fe2 0x9f200fc011003a 0x11ac00f8bc510aa) (w 0x2c0018141003a 0x85c043401f8022 0x230c51740238246 0x29c42d2861514f2))))) (q (q (q (q (w 0x9f473f884714fe 0x44011846b0282 0xd6001800b14da 0x7401a85550015) (w 0x23a201aca6d003e 0x28bc2b688c902a2 0x29fc1408a1714ee 0x200c46180110b4a)) (q (w 0x29c453c85a514fe 0x106436585cb0fe2 0x9f473f884714fe 0xde008846b0282) (w 0x27845188ae300a1 0x244c4ae841d02f2 0x286420a85a5052e 0x29fc01b8a891506))) (q (q (w 0x39fc078827d108e 0x4423581410b96 0x2c00e8035005e 0x39a00ec01f0006) (w 0x4f40f186050636 0x275c20e891315e2 0x282442a88ed082a 0x5045008a0b140e)) (q (w 0x145cc846b021e 0x28ba017c0110562 0xec4a682971756 0x11ac0878a7b14fe) (w 0x4c5cc8415000a 0xaba017c02f14e2 0x36540f1898d0c26 0x244c5b48af1027a)))) (q (q (q (w 0x107426086c90fb6 0x277c24b8a771922 0x76413e88ed02aa 0x29c401788131096) (w 0x2e64235810f0282 0x29e400882b1000a 0x1ec00e402f8282 0xde00f8a70806b)) (q (w 0x277c5278299145d 0x2c414b84fb12ba 0x10540028d3914fe 0x43c00188550026) (w 0x2c034800508d6 0x7c0178a7b0d96 0xc00e8b99006a 0xb201dc0370016))) (q (q (w 0x34e450b8a770e0a 0xdc01d81171096 0x740178b99000a 0x2c01a8003003e) (w 0xc0a08a790022 0x18b44ef401d94ea 0x29e433483d50456 0x9f4517826514da)) (q (w 0x443be81410046 0x74005800313f6 0xe8200fc00b1986 0xe6c1c5826702ba) (w 0x4244e684c309ea 0x3b4425b81b50d66 0x1c14517866907aa 0xa6a011c2fd142e))))))) (q (q (q (q (q (q (w 0x1a244c0843b0cb2 0x265c4d08bf312c6 0x8c10f89df01fe 0x1c1450b81f50ec6) (w 0xf4538801314da 0x9f442e846b04ca 0x1df43fb81411cfe 0xc005801d003e)) (q (w 0x50453c89fb0022 0x7e0058cc30006 0x50442585c704f9 0x181452540238022) (w 0x196472f881914e2 0x1f540b28c7509c6 0x1fa43be8a7f1006 0x8c00980110ec6))) (q (q (w 0x2c00e877d003e 0xc0a08a790006 0x29f2001ca7314ea 0x76001800b82b2) (w 0x84492818f2001 0x258c24f90a11562 0x2bec0ca8af517e6 0x26a44d983d10eda)) (q (w 0x1fe444d817b1356 0x200c33087eb0d92 0x4453b87cd0b36 0x8613d8a78803f) (w 0x29f4536801f14f6 0x7e0158003003a 0x29dc50b87d51191 0x85c04c40238022)))) (q (q (q (w 0x27ec50b8a2f0bbe 0xb640188c9063a 0x29dc53c857514dd 0x19843f5802d0022) (w 0x164430a84190282 0x29b4016c01114e2 0xd64d6801e805f 0x1f2412c812904c1)) (q (w 0xde008890d0ac2 0x2e5c4fd805514f5 0x7c1b0803514fe 0x2e5c01a403b94da) (w 0x10e2cc8a6e807b 0x29e404181bb13bd 0x175c0b3802314de 0x10c4fd80110282))) (q (q (w 0x7c0018661007a 0xd8401d8803006a 0x75a011ca6d003e 0xc01a8023005a) (w 0x7e536801f06c2 0x285a011c7c91c51 0x29ea014c3e30052 0x954011402d8062)) (q (w 0x4402f808f0032 0x7c01480028047 0xb42f3802314fa 0xc00f80050ad2) (w 0x7c03d8367003a 0x75c001402394fa 0xc01180e28053 0x2d7413480f68047))))) (q (q (q (q (w 0x2c240b480911b4e 0x225c488895b19b6 0x13bc4ef8363042a 0x67c0db8067079e) (w 0x5c2208a17080a 0x29e408b822d04ee 0xf8c330856914fe 0x21540a080690b32)) (q (w 0x2e640158a7b0026 0x15a40368a7100f6 0x5e001801f0046 0x28bc4ef81ff00cd) (w 0x285c158894d11da 0x19843f58a79002a 0x215403485990282 0x29ec5cc807b0056))) (q (q (w 0xc00f8023002e 0xe840b98a6c802b 0x373c2a390e9093e 0x2bec58a896305ae) (w 0x26cc3c1889b02f6 0x1fac15289ab1352 0x1cd43ea88030cc2 0xc00980d914fa)) (q (w 0x248a00bc01d002a 0xe841ce81950f62 0x373c2a390e9093e 0x2bd458a896305ae) (w 0x1e0c44d817b15f6 0xa944d589a91366 0x1f5440186610fd6 0x24a00fca7d0e6a)))) (q (q (q (w 0x62a011c1410102 0x27541cd8267115e 0xf547688c710212 0x3b1c0c28a2f0276) (w 0x13d427f89df0936 0x18143df84690982 0x2a41068a6f006e 0x29b453c8a1705fa)) (q (w 0x8b40a086610552 0x8c00989fb0022 0x1fdc0a08a7f03ce 0x8c00b402b8a7e) (w 0xaa016c003002a 0x54001802d1986 0xb244ff402b802e 0x14fc3fb8b3704c6))) (q (q (w 0x28242eb82c8806b 0xde0a0846b0152 0xbf453c8c751a25 0x19845368037006a) (w 0xd600881410efa 0x217401a8cc30045 0x5c015877d1026 0x9f2015c003002a)) (q (w 0xac01440358ba6 0xee0b08a70806f 0xd8454481651515 0xac01b802d005e) (w 0xc33080170282 0x7200bc011002a 0xae00a80030046 0x212c09c80351d7d)))))) (q (q (q (q (q (w 0x740a08a7f022e 0x5c00a877d0056 0x7c009401d8022 0xc03d801f83de) (w 0xae00e8017002a 0x8c009816514f1 0x198400e802b0282 0xa400ec0150006)) (q (w 0x283481582ac8047 0x3d44dd8203162a 0x39c2c883bb1bba 0xf8c3f582e11402) (w 0xa60088813000a 0x5c00e8023003e 0xa200fc003002a 0x5c00e80230076))) (q (q (w 0x50453c8003002a 0x10f2001ca75003e 0x171429a82a90512 0x5e0a58182802b) (w 0xb0c24b809b001d 0x213402b80e505a6 0x7a419c401d8b8a 0x7e2e2822302a2)) (q (w 0x2234414850b0675 0x612011c131109a 0xa5412a80df1822 0x1d3c3cd829302e2) (w 0x2f405f81eb0d5e 0x74098828d0046 0x17140a48ad3109a 0x6cc0b585848053)))) (q (q (q (w 0xb60918fc28057 0x472017c0710c7d 0xd65368a7f022e 0x8d4158830f083d) (w 0x206201bc25b10b2 0xee401883d1c3e 0x27ec01ec01b0225 0xf487b8a7c8087)) (q (w 0x6c01b8a6d0006 0x1d3c44740378006 0xc7c32c8497135e 0x26a40118b15017e) (w 0x4c41ea8fc5051a 0x29c45178a6f00ae 0x27ec2e28287003a 0xc00d8031109a))) (q (q (w 0x8e0148a0c803b 0x6c01187e30039 0x136c124401d8006 0xac16280cb0d76) (w 0x19f416980610312 0x38a401380330a16 0x49c0008015180e 0x29c429a828903a2)) (q (w 0x285c537825d023e 0x6c4fd85c50062 0x5b453e801114fe 0x7400980370006) (w 0x39b4175879a8003 0x16e4168831f0956 0x360088003001a 0xa2c87781210549))))) (q (q (q (q (w 0x27344e78af117d6 0xe43b08245107a 0x351c35586b90f36 0x96c3e786ef001a) (w 0x1e442dc85350036 0x44004800310b2 0x600082e28013 0x14a40fe843b0d59)) (q (w 0x295412282bd0276 0x2da45438c7d02d2 0x26ac4d9806518fe 0x40c7e289df136a) (w 0x28453882c1047a 0xd40188a6f022e 0xc00d801314fe 0x2d41b287e302be))) (q (q (w 0x196410e8e30801b 0x10141e7889b0012 0x96c01787e300ee 0x200c40988590036) (w 0x2600185b90a6a 0x12ac1eb8de31c1d 0x1d0c16882ab0742 0xb2c30286110e66)) (q (w 0xe1c0928b1111e6 0x12a458a80070012 0x26ac4d4806515f6 0x16dc11e87f913be) (w 0x29bc2dc81670f22 0x1f8c0af807d14e2 0x96c42c80130f9e 0x34001801b016a)))) (q (q (q (w 0x1e0088a2f03ee 0x2c5420283cf0075 0x26a41c3851915f6 0x1fe40468a6f1356) (w 0x1c2d7862304ba 0x216412d81f7001a 0x6c05a8a17145e 0x4c3e787e30006)) (q (w 0x601b800114fa 0x9b400d801f0719 0x29cc0008a7d0006 0x653d80030236) (w 0x1e15489c903a1 0x15a451781c50209 0x174415480168013 0x1f2409f400d8446))) (q (q (w 0x28d406b8a3c802b 0x765de8002802f 0x29bc4e78beb02b5 0x29f400080130012) (w 0x27ec001801b001a 0x15a4068801d035a 0xc00d80630002 0x19cc62a80208013)) (q (w 0xc466d8a2f14de 0xc00d80b504da 0x4c00587d514fa 0x18c000800905c6) (w 0x62000c0030036 0x44158863d002a 0x60008a7a8013 0x2e2a681b10aa5)))))))) (q (q (q (q (q (w 0xf8c52e837b0509 0x2f9a00ac0010e6a 0x2eec0a9858502de 0x6c16182d3001e) (w 0x314c153401d8b8a 0x23ec47e80eb15e2 0x4c41f882cb11f2 0x277c180801d070e)) (q (w 0x99413f823914f2 0x28bc1ea800114ee 0x44001801b003e 0x41bc03983a0803b) (w 0xe2c005818d0f5a 0xc34883ef0736 0x26ac5788b690b56 0x26c462989a9162a))) (q (q (w 0x2652005c0011f8a 0x8e406481b91546 0x2140058d0b13be 0x26cc123815d18fa) (w 0x3f142d589b51356 0x7ec00e8a6f1922 0x285c5178a7107aa 0x171400089a514ee)) (q (w 0x29fc143801b003e 0x5b453e80110006 0x8ca005c0030086 0x82457389df0cb2) (w 0xef41238b1514f2 0x373c1ea89c71376 0x29dc50b8281145e 0x204c001801f0002)))) (q (q (q (w 0x6c021800b0022 0x29cc026816d0006 0x361411c84b48017 0x105410486d913da) (w 0x28941238d890c46 0xef44e389c11552 0x106400180151b9e 0x21bc00880010e6a)) (q (w 0xf414980070026 0x1ffc0a0801b003e 0x170c3f8814914fe 0xfbc1de40078006) (w 0x27ea00ac001019a 0x2c1318a6f000e 0x1e001801b14e6 0xc53f81490359))) (q (q (w 0xbd2005c00714e6 0x541f2801d87d6 0x440008a7714f2 0x400e8014803f) (w 0x6b40a0801e803b 0x541f2801c803f 0x1c00f800a802b 0x1f42dc8310800f)) (q (w 0x214408b8a7314e2 0x2e0088a6d14fe 0x7600087631c11 0x285c15b822114e1) (w 0x860038a6c803f 0x20046be873305b9 0x10411b8073059a 0x1d8c364801d054e))))) (q (q (q (w 0x214400087e30d22 0x8f4574401d8006 0xa3c78c860513be 0x29e413f8a6f1922) (w 0x2c5463e8c53003a 0x26cc4d88af117e6 0x28bc3fc89ab1352 0x2c11481170b5e)) (q (w 0x43f1801b14fe 0x27ec00380130f9e 0x440108003000a 0xc4a002c0030186) (w 0x2c546e78a6b00b2 0x427c57d819517e6 0x16bc3fc89ab1352 0x1cd43e687e31006))) (w 0x2e36480010ec6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,112),(1,224),(2,14429421654),(3,704577),(4,8301994209854044242077),(5,4612231010613927256089),(6,1013427024818282536),(8,229),(9,100),(10,68726389776449),(11,569516496969340540488094302230),(12,117110941827229),(13,1843241),(15,8458321942724799987176743056777244),(16,1572950),(18,123709353599129),(22,1013428673951506582),(31,2292167327157487853287933605117991),(34,2619698892536864374823),(37,37783396506509884636463133),(53,1013428677710069917),(55,12617924756),(62,123708547711060),(63,84121834528808),(71,14295474325),(73,16710697000),(90,12885893145),(145,10537345173),(154,123709488111736),(160,2040039),(172,8322490455),(177,13208377720165358035017),(186,8322211925),(214,16643530777),(228,13909408048058460839965),(230,4665345435675399664215249155268668),(235,14228095063),(240,139104932864084),(246,5050877122662227348065446791544857),(272,123709488275613),(300,14161313940),(305,16711753768),(319,15503794216),(320,138548934615101),(322,9298194926832661831741),(353,12617719955),(362,1013420427614298152),(365,1013428673951506568),(369,524312),(378,4612194981816908087344),(389,1607853794032132156),(478,4612194981816908103740),(499,13245325257006199382081),(709,37783101282029215551029279),(882,139104932864213),(956,14363033721),(1165,1693422187489181784),(1171,4612194981816908087334),(1188,13134644792563807584292),(1422,87421443301508),(1903,972865490711117959),(2111,4612194981816908169281),(2171,10201538625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2693879 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x29bc50b85b70095 0x2c538807d0442 0x4002800305c6 0x2e00380130fc6) (w 0x29e4001801b04fd 0x72400f400b8016 0x29bc2db891b1356 0xc00982e30016)) (q (w 0x1f8c0008005000e 0x1409a8020800b 0x564002ca730006 0x28bc140858a800f) (w 0x1de453b800d004a 0x204c00285690002 0x43dc001801b000e 0xe1c2c5400b8022))) (q (q (w 0x643e4806a803b 0x285c11a80090b9a 0x168c05a87f90392 0x1f3400287eb0006) (w 0xb8c0008013000e 0x142b487790016 0x1c3728a7c800f 0x5400940098006)) (q (w 0x732005c00914fe 0x2824012800d050a 0x29fc00280010282 0x1c53e400d8006) (w 0x54005800c802b 0x2e0d680090026 0x9141c3830b1291 0x1f2412c840f00de)))) (q (q (q (w 0x18f4047806b0ace 0x3600185cf0002 0xbd483f803f0779 0x341408a79124e) (w 0x2453f800b0282 0x6c00980050002 0x75c00240098006 0xb0c00e80168017)) (q (w 0x1fc09d800f163a 0xb6c0168edf14de 0x1774091822f05aa 0x2c00280010006) (w 0x2453b89fb0282 0x112006c011002a 0x249c1e983d105f2 0xa0483f83bd05ea))) (q (q (w 0x504006801314f2 0x40058813002a 0x24a006c1ad0012 0x29e436483e702c6) (w 0x504002800114ee 0x44004800d0016 0x29f2004c0030036 0xc0ba8a7f03c2)) (q (w 0x29ba003c007000a 0x29b4171826303da 0x1c00280010006 0xc00d80150012) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h63 h64 h91 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z785,Z3929,Z785,Z785⟩,Z1652,(R u101 Z2320 101)⟩,⟨⟨Z182,Z3352,Z182,Z182⟩,⟨(R u28 Z991 28),Z4067,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u116 Z1852 116),Z2417⟩,⟨⟨Z471,Z3619,Z471,Z471⟩,Z1202,Z2034,(R u116 Z2674 116)⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,(R u85 Z1490 85),Z2215,Z2863⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3183,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z809,Z3952,Z809,Z809⟩,(R Z1735 u33 33),Z2347⟩,⟨⟨(R Z296 u69 69),Z3446,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1066 85),Z4112,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1910 37),(R Z2459 u64 64)⟩,⟨⟨Z496,Z3666,Z496,Z496⟩,Z1226,Z2060,(R u116 Z2690 116)⟩,⟨⟨(R Z666 u69 69),Z3831,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1517,Z2232,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u63 Z3235 63) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z825,Z3978,Z825,Z825⟩,Z1773,Z2370⟩,⟨⟨(R Z350 u69 69),Z3515,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1109 85),Z4137,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1958,Z2484⟩,⟨⟨Z521,Z3718,Z521,Z521⟩,(R u28 Z1302 28),Z2119,Z2770⟩,⟨⟨Z714,Z3876,Z714,Z714⟩,Z1542,Z2254,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z154,Z3317,Z154,Z154⟩,⟨(R Z932 u81 81),Z4040,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1812 u97 97),(R u63 Z2388 63)⟩,⟨⟨(R u1 Z420 1),Z3568,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1159 85),(R u101 Z1999 101),(R Z2567 u52 52)⟩,⟨⟨Z566,Z3761,Z566,Z566⟩,(R u28 Z1411 28),(R Z2166 u122 122),Z2806⟩,⟨⟨Z751,Z3903,Z751,Z751⟩,(R (R Z1605 u91 91) u127 127),Z2270,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u57 Z3117 57) 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,Z3933,Z791,Z791⟩,Z1656,Z2332⟩,⟨⟨Z187,Z3412,Z187,Z187⟩,⟨(R u28 Z1000 28),Z4071,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u116 Z1863 116),(R Z2431 u127 127)⟩,⟨⟨Z476,Z3641,Z476,Z476⟩,Z1214,Z2044,(R u116 Z2678 116)⟩,⟨⟨(R Z617 u92 92),Z3817,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1501,Z2220,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3204,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z813,Z3958,Z813,Z813⟩,Z1751,Z2353⟩,⟨⟨(R Z323 u5 5),Z3458,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1078 21),Z4117,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1931,Z2464⟩,⟨⟨Z500,Z3680,Z500,Z500⟩,(R u57 Z1242 57),Z2064,(R u116 Z2694 116)⟩,⟨⟨Z671,Z3858,Z671,Z671⟩,Z1521,Z2236,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3302,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,Z4019,Z898,Z898⟩,Z1785,Z2374⟩,⟨⟨Z376,Z3524,Z376,Z376⟩,⟨Z1128,Z4145,Z1128,Z1128⟩,(R u37 Z1969 37),(R u57 Z2490 57)⟩,⟨⟨(R Z536 u27 27),Z3724,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1331,Z2132,(R Z2778 u53 53)⟩,⟨⟨Z719,Z3880,Z719,Z719⟩,Z1546,Z2258,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z161,Z3322,Z161,Z161⟩,⟨Z946,Z4046,Z946,Z946⟩,(R Z1817 u97 97),(R u63 Z2392 63)⟩,⟨⟨(R u65 Z441 65),Z3587,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1169 85),Z2017,(R u116 Z2583 116)⟩,⟨⟨Z587,Z3769,Z587,Z587⟩,(R u28 (R Z1415 u27 27) 28),Z2170,(R u63 Z2814 63)⟩,⟨⟨Z764,Z3909,Z764,Z764⟩,Z1609,Z2275,(R u63 (R u57 Z3010 57) 63)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3155 u117 117) u127 127),Z35,Z35⟩,⟨Z796,Z3940,Z796,Z796⟩,Z1723,Z2339⟩,⟨⟨(R Z270 u5 5),Z3427,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1027,Z4077,Z1027,Z1027⟩,(R u101 Z1889 101),Z2435⟩,⟨⟨Z480,Z3652,Z480,Z480⟩,Z1218,Z2048,(R u116 Z2682 116)⟩,⟨⟨(R Z643 u5 5),Z3823,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1507,Z2224,(R u116 Z2897 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3209 u122 122),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z817,Z3966,Z817,Z817⟩,Z1756,Z2359⟩,⟨⟨Z334,Z3471,Z334,Z334⟩,⟨(R u21 Z1085 21),Z4124,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1935 101),Z2471⟩,⟨⟨Z504,Z3694,Z504,Z504⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u116 Z2699 116)⟩,⟨⟨Z690,Z3862,Z690,Z690⟩,Z1532,Z2240,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,Z4026,Z920,Z920⟩,Z1796,Z2378⟩,⟨⟨Z403,Z3546,Z403,Z403⟩,⟨(R u21 Z1133 21),Z4152,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1974 37),Z2541⟩,⟨⟨Z545,Z3742,Z545,Z545⟩,(R Z1339 u122 122),Z2140,Z2794⟩,⟨⟨Z724,Z3884,Z724,Z724⟩,(R u63 Z1557 63),Z2262,(R u57 Z2949 57)⟩⟩,⟨⟨⟨Z174,Z3327,Z174,Z174⟩,⟨Z969,(R (R Z4054 u27 27) u91 91),Z969,Z969⟩,Z1829,Z2400⟩,⟨⟨(R u65 Z450 65),Z3609,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1189,Z2023,Z2606⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,(R u21 Z1458 21),Z2192,(R Z2829 u53 53)⟩,⟨⟨Z774,Z3915,Z774,Z774⟩,(R Z1630 u64 64),(R u37 Z2287 37),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3179 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,Z3946,Z805,Z805⟩,Z1728,Z2343⟩,⟨⟨Z288,Z3433,Z288,Z288⟩,⟨(R Z1036 u92 92),Z4106,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1905,Z2450⟩,⟨⟨Z489,Z3658,Z489,Z489⟩,Z1222,Z2054,(R u116 Z2686 116)⟩,⟨⟨Z656,Z3827,Z656,Z656⟩,Z1513,Z2228,(R u116 Z2903 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3228 63),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z821,Z3972,Z821,Z821⟩,(R Z1763 u97 97),Z2366⟩,⟨⟨Z344,Z3501,Z344,Z344⟩,⟨(R u85 Z1105 85),Z4130,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1939 101),Z2476⟩,⟨⟨Z510,Z3712,Z510,Z510⟩,(R u28 Z1290 28),(R u121 Z2100 121),Z2766⟩,⟨⟨Z698,Z3868,Z698,Z698⟩,Z1538,Z2250,(R u121 Z2935 121)⟩⟩,⟨⟨⟨Z139,Z3310,Z139,Z139⟩,⟨Z926,(R (R Z4034 u27 27) u91 91),Z926,Z926⟩,Z1808,Z2382⟩,⟨⟨(R u1 Z408 1),Z3560,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1145 21),(R u101 Z1995 101),(R Z2562 u52 52)⟩,⟨⟨(R Z559 u91 91),Z3756,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u28 Z1407 28),Z2154,(R Z2801 u117 117)⟩,⟨⟨Z741,Z3896,Z741,Z741⟩,(R u63 Z1573 63),Z2266,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z178,Z3335,Z178,Z178⟩,⟨(R (R Z984 u81 81) u91 91),(R (R Z4058 u27 27) u91 91),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,(R Z1842 u52 52),Z2409⟩,⟨⟨Z463,Z3614,Z463,Z463⟩,Z1197,Z2028,(R Z2618 u52 52)⟩,⟨⟨Z604,Z3783,Z604,Z604⟩,(R u85 Z1482 85),Z2196,(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z779,Z3923,Z779,Z779⟩,Z1642,(R u101 Z2311 101),(R (R Z3073 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 (R u57 Z3106 57) 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z786,Z3930,Z786,Z786⟩,(R Z1653 u92 92),Z2325⟩,⟨⟨Z183,Z3372,Z183,Z183⟩,⟨Z992,Z4068,Z992,Z992⟩,(R u116 Z1854 116),Z2421⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,Z1203,Z2035,(R u116 Z2675 116)⟩,⟨⟨(R Z614 u92 92),Z3791,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1493 85),Z2217,Z2869⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3184 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z810,Z3953,Z810,Z810⟩,(R Z1737 u33 33),Z2348⟩,⟨⟨(R Z297 u69 69),Z3449,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z4114,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,(R u37 Z1911 37),(R Z2460 u64 64)⟩,⟨⟨Z497,Z3668,Z497,Z497⟩,Z1227,Z2061,(R u116 Z2691 116)⟩,⟨⟨(R Z668 u69 69),Z3833,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1518,Z2233,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u63 Z3236 63) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z827,Z3979,Z827,Z827⟩,Z1774,Z2371⟩,⟨⟨Z359,Z3517,Z359,Z359⟩,⟨(R u85 Z1110 85),Z4138,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1959 37),Z2485⟩,⟨⟨Z525,Z3719,Z525,Z525⟩,Z1305,Z2122,Z2771⟩,⟨⟨Z715,Z3877,Z715,Z715⟩,Z1543,Z2255,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z156,Z3318,Z156,Z156⟩,⟨(R Z934 u81 81),Z4041,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1813 u97 97),Z2389⟩,⟨⟨(R u65 Z434 65),Z3569,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),Z2009,Z2574⟩,⟨⟨(R u28 Z568 28),Z3762,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u28 Z1412 28),(R Z2167 u122 122),(R u63 Z2811 63)⟩,⟨⟨Z752,Z3906,Z752,Z752⟩,Z1606,Z2271,(R u63 (R u57 Z3000 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u57 Z3118 57) 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z792,Z3936,Z792,Z792⟩,(R Z1657 u92 92),Z2333⟩,⟨⟨Z190,Z3420,Z190,Z190⟩,⟨(R u28 Z1006 28),Z4072,(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z1866,(R Z2432 u127 127)⟩,⟨⟨Z477,Z3644,Z477,Z477⟩,Z1215,Z2045,(R u116 Z2679 116)⟩,⟨⟨Z621,Z3820,Z621,Z621⟩,Z1503,Z2221,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3205 u122 122),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z814,Z3959,Z814,Z814⟩,Z1752,Z2354⟩,⟨⟨Z331,Z3460,Z331,Z331⟩,⟨(R u21 Z1080 21),Z4120,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1932 101),Z2465⟩,⟨⟨Z501,Z3686,Z501,Z501⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R u116 Z2696 116)⟩,⟨⟨Z674,Z3859,Z674,Z674⟩,Z1527,Z2237,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3303,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z901,Z4022,Z901,Z901⟩,(R Z1787 u33 33),Z2375⟩,⟨⟨Z400,Z3525,Z400,Z400⟩,⟨Z1129,Z4146,Z1129,Z1129⟩,(R u37 Z1970 37),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z539,Z3733,Z539,Z539⟩,(R (R Z1336 u92 92) u122 122),Z2135,Z2790⟩,⟨⟨Z720,Z3881,Z720,Z720⟩,Z1550,Z2259,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z162,Z3323,Z162,Z162⟩,⟨Z955,Z4047,Z955,Z955⟩,Z1818,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z443 65),Z3596,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1170 85),Z2019,Z2586⟩,⟨⟨Z592,Z3773,Z592,Z592⟩,(R u28 (R Z1418 u27 27) 28),Z2175,(R u63 Z2815 63)⟩,⟨⟨Z771,Z3910,Z771,Z771⟩,(R u28 Z1611 28),Z2276,(R u63 (R u57 Z3011 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3158,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z797,Z3943,Z797,Z797⟩,Z1724,Z2340⟩,⟨⟨Z284,Z3428,Z284,Z284⟩,⟨(R u116 Z1028 116),Z4103,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1891 101),Z2437⟩,⟨⟨Z481,Z3653,Z481,Z481⟩,Z1219,Z2050,(R u116 Z2683 116)⟩,⟨⟨Z645,Z3824,Z645,Z645⟩,Z1510,Z2225,(R u116 Z2898 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3210 u122 122),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z818,Z3969,Z818,Z818⟩,Z1758,Z2361⟩,⟨⟨Z335,Z3495,Z335,Z335⟩,⟨Z1102,Z4125,Z1102,Z1102⟩,(R u101 Z1936 101),Z2472⟩,⟨⟨Z505,Z3707,Z505,Z505⟩,(R u121 Z1280 121),(R u57 Z2080 57),Z2753⟩,⟨⟨Z694,Z3863,Z694,Z694⟩,Z1533,Z2241,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3307,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z4027,Z922,Z922⟩,Z1798,Z2379⟩,⟨⟨Z404,Z3550,Z404,Z404⟩,⟨(R u21 Z1140 21),Z4162,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1983,Z2547⟩,⟨⟨Z547,Z3746,Z547,Z547⟩,(R (R Z1340 u92 92) u122 122),Z2141,Z2796⟩,⟨⟨Z727,Z3885,Z727,Z727⟩,(R u63 Z1562 63),Z2263,(R u57 Z2950 57)⟩⟩,⟨⟨⟨Z175,Z3328,Z175,Z175⟩,⟨Z972,(R (R Z4055 u27 27) u91 91),Z972,Z972⟩,(R Z1839 u52 52),(R u63 Z2401 63)⟩,⟨⟨Z455,Z3611,Z455,Z455⟩,Z1191,Z2024,Z2613⟩,⟨⟨Z598,Z3778,Z598,Z598⟩,Z1470,Z2193,Z2838⟩,⟨⟨Z775,Z3916,Z775,Z775⟩,Z1634,Z2299,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3180 u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,Z3949,Z806,Z806⟩,Z1729,Z2344⟩,⟨⟨Z289,Z3436,Z289,Z289⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z4107,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,(R u37 Z1906 37),(R Z2456 u64 64)⟩,⟨⟨Z491,Z3661,Z491,Z491⟩,Z1223,Z2055,(R u116 Z2687 116)⟩,⟨⟨Z657,Z3828,Z657,Z657⟩,Z1514,Z2229,Z2909⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u63 Z3232 63) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z822,Z3973,Z822,Z822⟩,Z1765,Z2367⟩,⟨⟨(R Z347 u69 69),Z3505,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1106 85),Z4131,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1940 101),Z2477⟩,⟨⟨Z512,Z3713,Z512,Z512⟩,Z1294,(R u121 Z2102 121),Z2767⟩,⟨⟨Z700,Z3873,Z700,Z700⟩,Z1539,Z2251,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z141,(R Z3311 u127 127),Z141,Z141⟩,⟨Z927,Z4035,Z927,Z927⟩,Z1809,Z2383⟩,⟨⟨(R u1 Z411 1),Z3563,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R Z2563 u52 52)⟩,⟨⟨(R Z561 u91 91),Z3758,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u28 Z1408 28),Z2156,(R Z2802 u117 117)⟩,⟨⟨Z747,Z3897,Z747,Z747⟩,(R Z1574 u27 27),Z2267,(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z179,Z3337,Z179,Z179⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z4061 u27 27) u91 91),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R Z1843 u52 52),Z2412⟩,⟨⟨Z465,Z3615,Z465,Z465⟩,Z1199,Z2029,(R Z2619 u52 52)⟩,⟨⟨Z606,Z3784,Z606,Z606⟩,(R u85 Z1484 85),Z2197,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z780,(R (R Z3924 u27 27) u91 91),Z780,Z780⟩,Z1646,(R u101 Z2313 101),(R u116 Z3086 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3111 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,Z3931,Z787,Z787⟩,(R Z1654 u92 92),Z2329⟩,⟨⟨Z184,Z3390,Z184,Z184⟩,⟨(R u28 Z994 28),Z4069,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u116 Z1858 116),Z2426⟩,⟨⟨Z474,Z3632,Z474,Z474⟩,Z1205,Z2042,(R u116 Z2676 116)⟩,⟨⟨(R Z615 u92 92),Z3810,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1496,Z2218,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3188,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z3954,Z811,Z811⟩,Z1749,Z2349⟩,⟨⟨(R Z298 u69 69),Z3451,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,Z4115,Z1076,Z1076⟩,(R u37 Z1913 37),(R Z2461 u64 64)⟩,⟨⟨Z498,Z3670,Z498,Z498⟩,Z1228,Z2062,(R u116 Z2692 116)⟩,⟨⟨(R Z669 u69 69),Z3835,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1519,Z2234,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3237 63),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,Z4017,Z883,Z883⟩,Z1775,Z2372⟩,⟨⟨Z363,Z3519,Z363,Z363⟩,⟨(R u85 Z1111 85),Z4141,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1960 37),Z2486⟩,⟨⟨Z530,Z3721,Z530,Z530⟩,Z1313,Z2124,(R Z2776 u53 53)⟩,⟨⟨Z716,Z3878,Z716,Z716⟩,Z1544,Z2256,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z159,Z3319,Z159,Z159⟩,⟨Z936,Z4042,Z936,Z936⟩,(R Z1814 u97 97),(R u63 Z2390 63)⟩,⟨⟨(R u65 Z437 65),Z3570,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1167 85),Z2011,(R u116 Z2579 116)⟩,⟨⟨Z576,Z3763,Z576,Z576⟩,(R u28 Z1413 28),(R Z2168 u122 122),Z2812⟩,⟨⟨Z753,Z3907,Z753,Z753⟩,(R u28 Z1607 28),Z2273,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3137 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z3937,Z793,Z793⟩,(R Z1658 u92 92),Z2335⟩,⟨⟨Z261,Z3424,Z261,Z261⟩,⟨(R Z1012 u52 52),Z4075,(R Z1012 u52 52),(R Z1012 u52 52)⟩,(R u37 Z1875 37),(R Z2433 u127 127)⟩,⟨⟨Z478,Z3645,Z478,Z478⟩,Z1216,Z2046,(R u116 Z2680 116)⟩,⟨⟨Z622,Z3821,Z622,Z622⟩,Z1504,Z2222,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3206 u122 122),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z815,Z3964,Z815,Z815⟩,Z1753,Z2356⟩,⟨⟨Z332,Z3463,Z332,Z332⟩,⟨(R u21 Z1081 21),Z4121,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1933 101),Z2468⟩,⟨⟨Z502,Z3689,Z502,Z502⟩,(R (R Z1256 u17 17) u27 27),(R u57 Z2070 57),(R u116 Z2697 116)⟩,⟨⟨Z676,Z3860,Z676,Z676⟩,Z1529,Z2238,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3304,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z904 u17 17),Z4023,(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z1788 u33 33),Z2376⟩,⟨⟨Z401,Z3528,Z401,Z401⟩,⟨(R u21 Z1130 21),Z4150,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1971 37),(R u121 Z2516 121)⟩,⟨⟨Z542,Z3735,Z542,Z542⟩,(R (R Z1337 u92 92) u122 122),Z2138,Z2791⟩,⟨⟨Z721,Z3882,Z721,Z721⟩,Z1551,Z2260,(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z172,Z3325,Z172,Z172⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z4050 u27 27) u91 91),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,Z1819,(R u63 Z2398 63)⟩,⟨⟨(R u65 Z447 65),Z3598,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1180,Z2020,(R Z2592 u122 122)⟩,⟨⟨Z593,Z3774,Z593,Z593⟩,Z1447,Z2188,(R u63 Z2823 63)⟩,⟨⟨Z772,Z3911,Z772,Z772⟩,(R u28 Z1612 28),(R u37 Z2278 37),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3166,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z798,Z3944,Z798,Z798⟩,Z1726,Z2341⟩,⟨⟨Z285,Z3430,Z285,Z285⟩,⟨(R u116 Z1031 116),Z4104,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1895 101),Z2439⟩,⟨⟨Z486,Z3654,Z486,Z486⟩,Z1220,Z2051,(R u116 Z2684 116)⟩,⟨⟨Z647,Z3825,Z647,Z647⟩,Z1511,Z2226,Z2901⟩⟩,⟨⟨⟨Z87,(R u63 Z3225 63),Z87,Z87⟩,⟨Z819,Z3970,Z819,Z819⟩,(R Z1760 u97 97),Z2362⟩,⟨⟨Z336,Z3496,Z336,Z336⟩,⟨(R u85 Z1103 85),Z4126,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1937 101),Z2473⟩,⟨⟨Z506,Z3708,Z506,Z506⟩,Z1288,(R u121 Z2093 121),Z2764⟩,⟨⟨Z696,Z3864,Z696,Z696⟩,Z1536,Z2242,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3308,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z923,Z4030,Z923,Z923⟩,Z1799,Z2380⟩,⟨⟨Z405,Z3551,Z405,Z405⟩,⟨(R u21 Z1142 21),Z4163,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1985 101),Z2548⟩,⟨⟨Z551,Z3749,Z551,Z551⟩,(R u28 Z1405 28),Z2142,Z2797⟩,⟨⟨Z730,Z3886,Z730,Z730⟩,(R u63 Z1563 63),Z2264,(R u57 Z2951 57)⟩⟩,⟨⟨⟨Z176,Z3331,Z176,Z176⟩,⟨Z981,(R (R Z4056 u27 27) u91 91),Z981,Z981⟩,Z1840,(R u63 Z2402 63)⟩,⟨⟨Z459,Z3612,Z459,Z459⟩,Z1194,Z2025,(R Z2615 u52 52)⟩,⟨⟨Z600,Z3780,Z600,Z600⟩,(R u85 Z1475 85),Z2194,Z2842⟩,⟨⟨Z777,Z3918,Z777,Z777⟩,Z1635,(R u101 Z2304 101),(R (R Z3050 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3181 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z807,Z3950,Z807,Z807⟩,Z1732,Z2345⟩,⟨⟨Z290,Z3439,Z290,Z290⟩,⟨(R u85 Z1060 85),Z4110,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1907 37),Z2457⟩,⟨⟨Z492,Z3663,Z492,Z492⟩,Z1224,Z2057,(R u116 Z2688 116)⟩,⟨⟨Z660,Z3829,Z660,Z660⟩,Z1515,Z2230,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u63 Z3233 63) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z823,Z3974,Z823,Z823⟩,Z1770,Z2368⟩,⟨⟨(R Z348 u69 69),Z3506,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1107 85),Z4133,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1941 101),Z2482⟩,⟨⟨Z516,Z3715,Z516,Z516⟩,Z1296,(R u121 Z2106 121),Z2768⟩,⟨⟨Z702,Z3874,Z702,Z702⟩,Z1540,Z2252,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z148,(R Z3314 u127 127),Z148,Z148⟩,⟨Z928,Z4038,Z928,Z928⟩,Z1810,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z414 1),Z3564,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R Z2565 u52 52)⟩,⟨⟨(R Z564 u91 91),Z3759,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u28 Z1409 28),Z2161,(R Z2803 u117 117)⟩,⟨⟨Z748,Z3901,Z748,Z748⟩,Z1582,Z2268,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z180,Z3339,Z180,Z180⟩,⟨Z989,(R (R Z4062 u27 27) u91 91),Z989,Z989⟩,(R Z1844 u52 52),Z2413⟩,⟨⟨Z466,Z3617,Z466,Z466⟩,Z1200,Z2030,(R u116 Z2621 116)⟩,⟨⟨Z609,Z3786,Z609,Z609⟩,(R u85 Z1487 85),Z2202,Z2859⟩,⟨⟨Z781,Z3925,Z781,Z781⟩,Z1647,(R u101 Z2316 101),(R u116 Z3095 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z3112 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z790,Z3932,Z790,Z790⟩,(R Z1655 u92 92),Z2330⟩,⟨⟨Z185,Z3399,Z185,Z185⟩,⟨(R u28 Z997 28),Z4070,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u116 Z1860 116),(R Z2429 u127 127)⟩,⟨⟨Z475,Z3635,Z475,Z475⟩,Z1213,Z2043,(R u116 Z2677 116)⟩,⟨⟨(R Z616 u92 92),Z3816,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1500,Z2219,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3200,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z812,Z3957,Z812,Z812⟩,Z1750,Z2351⟩,⟨⟨Z300,Z3454,Z300,Z300⟩,⟨(R u21 Z1077 21),Z4116,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u37 Z1915 37),Z2462⟩,⟨⟨Z499,Z3672,Z499,Z499⟩,Z1231,Z2063,(R u116 Z2693 116)⟩,⟨⟨(R Z670 u69 69),Z3854,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1520,Z2235,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3301,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z896,(R (R Z4018 u27 27) u91 91),Z896,Z896⟩,Z1782,Z2373⟩,⟨⟨Z374,Z3521,Z374,Z374⟩,⟨(R u85 Z1112 85),Z4144,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1961 37),Z2487⟩,⟨⟨(R Z533 u27 27),Z3722,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1319,Z2130,(R Z2777 u53 53)⟩,⟨⟨Z718,Z3879,Z718,Z718⟩,Z1545,Z2257,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z160,Z3321,Z160,Z160⟩,⟨Z943,Z4043,Z943,Z943⟩,(R Z1815 u97 97),Z2391⟩,⟨⟨(R u65 Z440 65),Z3583,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1168 85),Z2016,(R u116 Z2580 116)⟩,⟨⟨(R u28 Z582 28),Z3764,(R u28 Z582 28),(R u28 Z582 28)⟩,(R u28 Z1414 28),(R Z2169 u122 122),Z2813⟩,⟨⟨Z761,Z3908,Z761,Z761⟩,Z1608,Z2274,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z3138 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z795,Z3938,Z795,Z795⟩,Z1712,Z2336⟩,⟨⟨Z262,Z3425,Z262,Z262⟩,⟨(R u116 Z1019 116),Z4076,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2434 u127 127)⟩,⟨⟨Z479,Z3651,Z479,Z479⟩,Z1217,Z2047,(R u116 Z2681 116)⟩,⟨⟨(R Z640 u5 5),Z3822,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1506,Z2223,Z2888⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3207 u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z816,(R (R Z3965 u27 27) u91 91),Z816,Z816⟩,Z1755,Z2358⟩,⟨⟨Z333,Z3467,Z333,Z333⟩,⟨(R u21 Z1083 21),Z4122,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1934 101),Z2470⟩,⟨⟨Z503,Z3690,Z503,Z503⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u116 Z2698 116)⟩,⟨⟨Z678,Z3861,Z678,Z678⟩,Z1530,Z2239,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3305,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z906 u17 17),Z4025,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1791 u33 33),Z2377⟩,⟨⟨Z402,Z3545,Z402,Z402⟩,⟨(R u21 Z1131 21),Z4151,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1972 37),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z543,Z3737,Z543,Z543⟩,(R (R Z1338 u92 92) u122 122),Z2139,Z2793⟩,⟨⟨Z723,Z3883,Z723,Z723⟩,Z1553,Z2261,(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z173,Z3326,Z173,Z173⟩,⟨Z968,(R (R Z4053 u27 27) u91 91),Z968,Z968⟩,Z1820,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z449 65),Z3608,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,Z2022,Z2594⟩,⟨⟨Z595,Z3775,Z595,Z595⟩,(R u21 Z1449 21),Z2191,(R u63 Z2824 63)⟩,⟨⟨Z773,Z3914,Z773,Z773⟩,(R u28 Z1617 28),(R u37 Z2284 37),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3178,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,(R (R Z3945 u27 27) u91 91),Z804,Z804⟩,Z1727,Z2342⟩,⟨⟨Z287,Z3432,Z287,Z287⟩,⟨(R u116 Z1034 116),Z4105,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2444⟩,⟨⟨Z488,Z3656,Z488,Z488⟩,Z1221,Z2052,(R u116 Z2685 116)⟩,⟨⟨Z648,Z3826,Z648,Z648⟩,Z1512,Z2227,(R u116 Z2902 116)⟩⟩,⟨⟨⟨Z88,(R u63 Z3226 63),Z88,Z88⟩,⟨Z820,Z3971,Z820,Z820⟩,(R Z1761 u97 97),Z2365⟩,⟨⟨Z343,Z3500,Z343,Z343⟩,⟨(R u85 Z1104 85),Z4129,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1938 101),Z2474⟩,⟨⟨Z507,Z3710,Z507,Z507⟩,(R u28 Z1289 28),(R u121 Z2096 121),Z2765⟩,⟨⟨Z697,Z3866,Z697,Z697⟩,Z1537,Z2243,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3309,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z924,Z4031,Z924,Z924⟩,Z1800,Z2381⟩,⟨⟨Z406,Z3555,Z406,Z406⟩,⟨(R u21 Z1144 21),Z4165,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1986 101),Z2551⟩,⟨⟨Z556,Z3752,Z556,Z556⟩,(R u28 Z1406 28),Z2143,Z2799⟩,⟨⟨Z736,Z3895,Z736,Z736⟩,(R u63 Z1569 63),Z2265,(R u57 Z2952 57)⟩⟩,⟨⟨⟨Z177,Z3333,Z177,Z177⟩,⟨(R (R Z983 u81 81) u91 91),(R (R Z4057 u27 27) u91 91),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R Z1841 u52 52),Z2404⟩,⟨⟨Z460,Z3613,Z460,Z460⟩,Z1196,Z2026,(R Z2616 u52 52)⟩,⟨⟨Z602,Z3782,Z602,Z602⟩,(R u85 Z1481 85),Z2195,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z778,Z3919,Z778,Z778⟩,Z1641,(R u101 Z2310 101),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3182 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,Z3951,Z808,Z808⟩,(R Z1734 u33 33),Z2346⟩,⟨⟨(R Z295 u69 69),Z3441,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1062 85),Z4111,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1908 37),(R Z2458 u64 64)⟩,⟨⟨Z495,Z3665,Z495,Z495⟩,Z1225,Z2058,(R u116 Z2689 116)⟩,⟨⟨(R Z665 u69 69),Z3830,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1516,Z2231,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u63 Z3234 63) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z824,Z3977,Z824,Z824⟩,Z1771,Z2369⟩,⟨⟨(R Z349 u69 69),Z3512,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1108 85),Z4134,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1957,Z2483⟩,⟨⟨Z519,Z3716,Z519,Z519⟩,(R u28 Z1300 28),Z2117,Z2769⟩,⟨⟨Z713,Z3875,Z713,Z713⟩,Z1541,Z2253,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z150,(R Z3315 u127 127),Z150,Z150⟩,⟨Z929,Z4039,Z929,Z929⟩,Z1811,Z2387⟩,⟨⟨(R u1 Z417 1),Z3566,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1158 85),(R u101 Z1998 101),Z2566⟩,⟨⟨Z565,Z3760,Z565,Z565⟩,(R u28 Z1410 28),(R Z2164 u122 122),(R Z2804 u117 117)⟩,⟨⟨Z749,(R (R Z3902 u27 27) u91 91),Z749,Z749⟩,Z1587,Z2269,(R u57 Z2956 57)⟩⟩,⟨⟨⟨Z181,Z3341,Z181,Z181⟩,⟨Z990,(R (R Z4063 u27 27) u91 91),Z990,Z990⟩,(R u116 Z1850 116),Z2415⟩,⟨⟨Z469,Z3618,Z469,Z469⟩,Z1201,Z2031,Z2646⟩,⟨⟨(R Z612 u92 92),Z3787,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1488 85),Z2214,Z2862⟩,⟨⟨Z784,Z3928,Z784,Z784⟩,Z1648,(R u101 Z2317 101),(R (R Z3101 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
