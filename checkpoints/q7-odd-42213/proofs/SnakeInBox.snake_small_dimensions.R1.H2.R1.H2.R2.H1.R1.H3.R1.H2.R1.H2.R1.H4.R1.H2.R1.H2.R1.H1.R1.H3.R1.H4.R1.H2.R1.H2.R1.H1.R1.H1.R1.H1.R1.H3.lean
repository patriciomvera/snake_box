import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10200834072) (lf 155653) (lf 155653)) (lf 1044931881915957384) (lf 15906611405) (lf 111830139851395718072385586)) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (lf 12282388627) (lf 118211661586583) (lf 139104999932092)) (node (node (lf 100615985488019) (lf 12214730806) (lf 100615985488019) (lf 100615985488019)) (lf 35738221977629) (lf 6376054815) (lf 3227943)) (node (node (lf 1368227) (lf 136354475212896) (lf 1368227) (lf 1368227)) (lf 7822338331541218279556) (lf 66528037642281) (lf 3277149))) (node (node (node (lf 4630585349) (lf 10201464856) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 1712209) (lf 8389566565)) (node (node (lf 12013756563) (lf 1925283) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 48934106505241) (lf 991297)) (node (node (lf 10330573028832560988168) (lf 13422362691) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7084401006900703232156) (lf 55531981545509) (lf 3375413)) (node (node (lf 99517145063557) (lf 16644923512) (lf 99517145063557) (lf 99517145063557)) (lf 127008023109831) (lf 893035) (lf 3539303))) (node (node (node (lf 2617434119) (lf 125354795368476) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 5839151123) (lf 7986667575)) (node (node (lf 99516071190675) (lf 125355600674856) (lf 99516071190675) (lf 99516071190675)) (lf 1107986125593821334) (lf 68725718605909) (lf 3293443)) (node (node (lf 10478164998020038557708) (lf 16913031292) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 860289795624386718) (lf 61029808365607) (lf 3178821)) (node (lf 56628540137479) (lf 114912455614601) (lf 139104127393965) (lf 3539321))) (node (node (node (lf 22541666164741) (lf 116558836432926) (lf 22541666164741) (lf 22541666164741)) (lf 62125695639569) (lf 121510330671253) (lf 8389615707)) (node (node (lf 7822230220957885309060) (lf 12080472116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279119897) (lf 123709890928797) (lf 3375385)) (node (node (lf 15101075615) (lf 14227996756) (lf 15101075615) (lf 15101075615)) (lf 46734412161093) (lf 66527500755045) (lf 3342667)) (node (lf 1384489) (lf 1925327) (lf 7584194609) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 876589) (lf 6375989319) (lf 2023603)) (node (node (lf 43432789811215) (lf 14227767331) (lf 43432789811215) (lf 43432789811215)) (lf 31339638464533) (lf 999917328870719638) (lf 909407)) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187765) (lf 123710025097375) (lf 3457321)) (node (node (lf 29140078370853) (lf 15772450916) (lf 29140078370853) (lf 29140078370853)) (lf 47834058006599) (lf 128108608659657) (lf 3342691))) (node (node (node (lf 78582687194285503361908741) (lf 10469269532) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879686309) (lf 53331750363153) (lf 7852564533)) (node (node (lf 46730922074131) (lf 16644333688) (lf 46730922074131) (lf 46730922074131)) (lf 93694038668630720082395158) (lf 66526426865689) (lf 8389533793)) (node (node (lf 32437673631771) (lf 14362894422) (lf 32437673631771) (lf 32437673631771)) (lf 4228341815) (lf 107598678076773038304280612) (lf 3522869)) (node (node (lf 125906229436549) (lf 16912449648) (lf 125906229436549) (lf 125906229436549)) (lf 8486466154191170060422) (lf 1941739) (lf 3441009))) (node (node (node (lf 11208302727) (lf 10469900316) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 14295916691) (lf 16577781975)) (node (node (lf 117110136283283) (lf 11275206696) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 53332555767837) (lf 3416479)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 12953575601) (lf 108203214782563847118569510) (lf 3211591)) (node (lf 96218610196615) (lf 936859236700815496) (lf 62129856897103) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 126454441230366) (lf 40134926016521) (lf 40134926016521)) (lf 797232803100295312) (lf 990909030104334484) (lf 8255135803)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 4228358203) (lf 139103053717661) (lf 3490073)) (node (node (lf 15100780689) (lf 125358687682646) (lf 15100780689) (lf 15100780689)) (lf 55530236715013) (lf 62129454243913) (lf 3490133)) (node (lf 89464347826477860678582308) (lf 1679437) (lf 974965) (lf 109960827043856)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 14966989007) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 15033172003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568007182266614972436) (lf 53332287348821) (lf 7449862207)) (node (node (lf 7896026205551422750854) (lf 123158187999296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557138605) (lf 15101321425) (lf 3195179)) (node (node (lf 55528088969221) (lf 15435915366) (lf 55528088969221) (lf 55528088969221)) (lf 56630687948871) (lf 128108608430249) (lf 3457381))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 123709085524113) (lf 8121147495)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730989123407757334) (lf 6376104027) (lf 8121098305)) (node (node (lf 837756402579759250) (lf 15435874371) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228309023) (lf 130307766132901) (lf 3473719)) (node (lf 1368103) (lf 57729259986953) (lf 1941613) (lf 3506547))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 64327403610133) (lf 113643491687329514818043960)) (node (node (lf 117108257235077) (lf 105565196386356) (lf 117108257235077) (lf 117108257235077)) (lf 35737953558553) (lf 105181121531399715726917660) (lf 3547567)) (node (node (lf 10671579287) (lf 13422690376) (lf 10671579287) (lf 10671579287)) (lf 581699) (lf 9076870068535266394310) (lf 3408201)) (node (lf 127004935774343) (lf 1044949476249731208) (lf 131407143362735) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 138549069316126) (lf 92919001325703) (lf 92919001325703)) (lf 3557187603) (lf 52232641372183) (lf 2072701)) (node (node (lf 47830433718279) (lf 109963377180726) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 1826911) (lf 3440927)) (node (node (lf 15101075609) (lf 14362214486) (lf 15101075609) (lf 15101075609)) (lf 97926681079912863791333380) (lf 57731273269289) (lf 3424599)) (node (lf 89464347826477860678565896) (lf 6241755205) (lf 974931) (lf 125353990062096)))) (node (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 16040714439) (lf 8389599349)) (node (node (lf 10403094675) (lf 15435874339) (lf 10403094675) (lf 10403094675)) (lf 103366241173652) (lf 53332287348809) (lf 1024097)) (node (node (lf 10330428896601853558792) (lf 15772155968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 139101174472861) (lf 106993846205060452603936802) (lf 3326251)) (node (node (lf 88255274414894044026257412) (lf 138553901154406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 127007486189767) (lf 136904835670185) (lf 3408231))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 5839167571) (lf 974935)) (node (node (lf 29139004465157) (lf 109962437656616) (lf 29139004465157) (lf 29139004465157)) (lf 135801968320663) (lf 14967087323) (lf 3195139)) (node (node (lf 1286173) (lf 1597552) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 1062977070778040484) (lf 3277117)) (node (lf 30239321546759) (lf 99135754527527676485877768) (lf 68726792429645) (lf 3408249))) (node (node (node (lf 40133852209159) (lf 105563719991326) (lf 40133852209159) (lf 40133852209159)) (lf 26941055115281) (lf 102762974726248130400632852) (lf 16712122600)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 35737953542185) (lf 139103053766869) (lf 3358995)) (node (node (lf 12953313433) (lf 123159530176596) (lf 12953313433) (lf 12953313433)) (lf 1630403) (lf 9076870068535266164902) (lf 3195211)) (node (lf 127005875298439) (lf 1794253) (lf 62129856946257) (lf 83572547584016))) (node (node (node (lf 110512261243017) (lf 12080930868) (lf 110512261243017) (lf 110512261243017)) (lf 12282405043) (lf 103367511405016791359471638) (lf 139105067180221)) (node (node (lf 47832446984199) (lf 125356540198966) (lf 47832446984199) (lf 47832446984199)) (lf 1548349) (lf 6376087639) (lf 3260709)) (node (node (lf 319523) (lf 126458870415456) (lf 319523) (lf 319523)) (lf 117111478853765) (lf 66527500738633) (lf 3359067)) (node (lf 128104984289417) (lf 14832771277) (lf 1007667) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 10939990040) (lf 155655) (lf 155655)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 2056439)) (node (node (lf 24740957888517) (lf 1597603) (lf 24740957888517) (lf 24740957888517)) (lf 6863008549520194945170) (lf 122609976533143) (lf 1139548160517701820)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 33538661785629) (lf 123710025195735) (lf 3309863)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 8412634141899923931268) (lf 62129453998121) (lf 3342685))) (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (lf 4094009381) (lf 53331750395977) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 917539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 66526426882073) (lf 925793)) (node (node (lf 10330573028832560971784) (lf 13423370312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1564735) (lf 57731139018789) (lf 3391797)) (node (node (lf 125906229469349) (lf 16912449643) (lf 125906229469349) (lf 125906229469349)) (lf 127007486173319) (lf 909419) (lf 3178861))) (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 6107586579) (lf 16712130791)) (node (node (lf 117108257235091) (lf 126455112319016) (lf 117108257235091) (lf 117108257235091)) (lf 1107989974220062870) (lf 51133398294557) (lf 3326211)) (node (node (lf 10537361557) (lf 116561655005256) (lf 10537361557) (lf 10537361557)) (lf 1581121) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 88858040197222780681601030) (lf 128106595147913) (lf 1067481769849749676) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 117658348077086) (lf 40133852209157) (lf 40133852209157)) (lf 91882494649641645491191824) (lf 120960574963908) (lf 8389615675)) (node (node (lf 1237015) (lf 15772057652) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 139103322218701) (lf 3408153)) (node (node (lf 12953297049) (lf 136353669906516) (lf 12953297049) (lf 12953297049)) (lf 55530505183301) (lf 57731273498697) (lf 3375445)) (node (lf 31338833174565) (lf 1794243) (lf 62129722499121) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (lf 876603) (lf 7449731143) (lf 2056419)) (node (node (lf 9961593105863934074886) (lf 14228414548) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 93089501971846011145191444) (lf 1108007568553951382) (lf 909375)) (node (node (lf 118209782145159) (lf 109964048269376) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472891) (lf 1004422578034032798) (lf 3506473)) (node (node (lf 55528357437477) (lf 15301738596) (lf 55528357437477) (lf 55528357437477)) (lf 56630151028807) (lf 128108608659625) (lf 3375461))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 62127843385361) (lf 7852433461)) (node (node (lf 29139004465171) (lf 16912449571) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855654) (lf 53332287234073) (lf 8389533761)) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (lf 4228341791) (lf 107598678058756990325784612) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 138555109113976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486466157489704943750) (lf 1958123) (lf 3482023))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 14698602707) (lf 16577781943)) (node (node (lf 99516339658901) (lf 136350717116456) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 68725718556749) (lf 3449251)) (node (node (lf 10551960965571011592206) (lf 126457259802696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12953559217) (lf 128108608643271) (lf 3227975)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 62129856897071) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 10604077086) (lf 40134926082057) (lf 40134926082057)) (lf 1466419) (lf 120960574849172) (lf 16980599003)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 4094124083) (lf 139103053652125) (lf 3522841)) (node (node (lf 15101075613) (lf 126458199326806) (lf 15101075613) (lf 15101075613)) (lf 55531042086981) (lf 62129454243881) (lf 3539285)) (node (lf 89464347790445215167578120) (lf 5436448837) (lf 958563) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 116558433779736) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 16040730831) (lf 1859763)) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (lf 93091568025196665124454420) (lf 48934106603593) (lf 14093861976347205419070)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 106115557138589) (lf 15101305041) (lf 3244331)) (node (node (lf 55528894341157) (lf 15772467302) (lf 55528894341157) (lf 55528894341157)) (lf 56630687883271) (lf 136904835899593) (lf 3506533))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 941365585509941392) (lf 8121147479)) (node (node (lf 29138736029701) (lf 105564391079976) (lf 29138736029701) (lf 29138736029701)) (lf 93696104730988573316399126) (lf 8255152219) (lf 14167657960940944228416)) (node (node (lf 981871590655615122) (lf 15436636262) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228243487) (lf 128108474179749) (lf 3506487)) (node (lf 30239724216359) (lf 57729259970569) (lf 68727060930661) (lf 3539315))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 51132995510293) (lf 16712122600)) (node (node (lf 117110136316053) (lf 13087703092) (lf 117110136316053) (lf 117110136316053)) (lf 31339772715033) (lf 105181121517887267174711324) (lf 3383707)) (node (node (lf 10671595673) (lf 136352864600136) (lf 10671595673) (lf 10671595673)) (lf 680003) (lf 9076870068535266394278) (lf 3457353)) (node (lf 100617059360903) (lf 12175328519692063703106) (lf 131407344877774) (lf 3506559))) (node (node (node (lf 110512261111943) (lf 11274616867) (lf 110512261111943) (lf 110512261111943)) (lf 3959873587) (lf 103367511432038939215151174) (lf 68727732019293)) (node (node (lf 47832447000599) (lf 116560447045686) (lf 47832447000599) (lf 47832447000599)) (lf 16845889723) (lf 53332690001999) (lf 3490079)) (node (node (lf 15101075601) (lf 136353804124246) (lf 15101075601) (lf 15101075601)) (lf 117111747322053) (lf 66528037642341) (lf 3473751)) (node (lf 92919941079177) (lf 7315497029) (lf 974899) (lf 126453501706256)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 13893165199) (lf 8121131109)) (node (node (lf 14161191059) (lf 15436374118) (lf 14161191059) (lf 14161191059)) (lf 99517749035156) (lf 66526963769431) (lf 1024065)) (node (node (lf 10330573011789929414664) (lf 12885819456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 139100905971885) (lf 15504023779) (lf 3178801)) (node (node (lf 99517413531813) (lf 917611) (lf 99517413531813) (lf 99517413531813)) (lf 127008023060679) (lf 1117020816129425608) (lf 3424615))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 6107603027) (lf 974903)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 51129237069845) (lf 16643981379) (lf 51129237069845) (lf 51129237069845)) (lf 106115691372703) (lf 1044961022799544484) (lf 3244351)) (node (lf 56628540153895) (lf 99135754527527676485861384) (lf 110016824881924623630434348) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 10603749406) (lf 13745036271621) (lf 13745036271621)) (lf 62125695672361) (lf 102762974708232082422267924) (lf 2040040)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953542169) (lf 139103053766813) (lf 3391763)) (node (node (lf 15100797081) (lf 125358553464916) (lf 15100797081) (lf 15100797081)) (lf 1728707) (lf 9076870067985174806694) (lf 3244363)) (node (lf 6715398561535624495238) (lf 1925325) (lf 62129856946225) (lf 86871082516496))) (node (node (node (lf 6198790635083801870468) (lf 12214255651) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550840499) (lf 103367511432038939215052822) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026805) (lf 52232909938719) (lf 3309861)) (node (node (lf 417827) (lf 15033262176) (lf 417827) (lf 417827)) (lf 125907571875973) (lf 66527500738601) (lf 3391835)) (node (lf 792726454291169416) (lf 15906513101) (lf 811091) (lf 138548129792016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 1695823) (lf 2023651)) (node (node (lf 1171471) (lf 13422362659) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 135804653068439) (lf 139104060407996)) (node (node (lf 100615985488007) (lf 138550679928886) (lf 100615985488007) (lf 100615985488007)) (lf 68723570810909) (lf 123710025162959) (lf 3375401)) (node (node (lf 1859747) (lf 126459138850916) (lf 1859747) (lf 1859747)) (lf 8412670172895966150788) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 44535388905489) (lf 8389566517)) (node (node (lf 1220629) (lf 1335408) (lf 1220629) (lf 1220629)) (lf 31339772698647) (lf 66526426865737) (lf 925761)) (node (node (lf 84122707067016) (lf 14228676692) (lf 84122707067016) (lf 84122707067016)) (lf 4362592311) (lf 59930162274341) (lf 3473717)) (node (node (lf 99517413499013) (lf 16913358972) (lf 99517413499013) (lf 99517413499013)) (lf 7896134315035445444742) (lf 876643) (lf 3342701))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 7449468943) (lf 14430150867) (lf 16712130775)) (node (node (lf 99516339626131) (lf 11275165736) (lf 99516339626131) (lf 99516339626131)) (lf 9076653868811560468630) (lf 68725718605853) (lf 3350935)) (node (node (lf 12684861595) (lf 117661166649416) (lf 12684861595) (lf 12684861595)) (lf 35738356260913) (lf 108203214782563847118798886) (lf 3260741)) (node (lf 88859811120685952352403462) (lf 128107132035269) (lf 1135037413930401964) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783081) (lf 120960574963860) (lf 1007707)) (node (node (lf 17044108140563) (lf 12080513076) (lf 17044108140563) (lf 17044108140563)) (lf 66524816023593) (lf 139103322218653) (lf 3424537)) (node (node (lf 15100780697) (lf 138552693194836) (lf 15100780697) (lf 15100780697)) (lf 55531042054213) (lf 57731273498665) (lf 3391829)) (node (lf 22542605918217) (lf 1925339) (lf 7583965233) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 7449862223) (lf 2056403)) (node (node (lf 927828394321764486) (lf 14362001443) (lf 927828394321764486) (lf 927828394321764486)) (lf 93091568025198314593337380) (lf 1108003719927611542) (lf 778303)) (node (node (lf 6715326495144419672198) (lf 116561118134336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021045) (lf 1843297) (lf 3522857)) (node (node (lf 29139809902597) (lf 136354743648356) (lf 29139809902597) (lf 29139809902597)) (lf 56630687899719) (lf 136904835915977) (lf 3391845))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 123709085573321) (lf 2023543)) (node (node (lf 46732801122323) (lf 16912769148) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407855638) (lf 66526963769369) (lf 8389402689)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 34638307647519) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 8412490009117514285188) (lf 1646665) (lf 1925347) (lf 3359091))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 14430134419) (lf 16577650871)) (node (node (lf 117108525703317) (lf 138549740404776) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136309) (lf 51132995575837) (lf 3482023)) (node (node (lf 10551960982613777399830) (lf 13422649416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115624304816) (lf 128108608413863) (lf 3342663)) (node (lf 100616656707719) (lf 1044945627757707400) (lf 7449927759) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 10604118046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3691421747) (lf 1761367) (lf 16980598971)) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (lf 8254890043) (lf 9298167940976811278492) (lf 3391773)) (node (node (lf 12953264273) (lf 14362173526) (lf 12953264273) (lf 12953264273)) (lf 55531042021381) (lf 66527500755017) (lf 3359063)) (node (lf 89464347826474012186542088) (lf 6241787981) (lf 958547) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 14027448463) (lf 1728691)) (node (node (lf 82814444134824463330082835) (lf 15301640227) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025198314593222676) (lf 66526426882133) (lf 1024121)) (node (node (lf 13745439023113) (lf 126456722931776) (lf 13745439023113) (lf 13745439023113)) (lf 139101174472885) (lf 123709958095056) (lf 3260715)) (node (node (lf 55528894275589) (lf 15435956326) (lf 55528894275589) (lf 55528894275589)) (lf 98531217785703672605851654) (lf 136904835899561) (lf 3539301))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 1008921229322190992) (lf 8121147447)) (node (node (lf 46730922074117) (lf 11274838056) (lf 46730922074117) (lf 46730922074117)) (lf 105015642841239) (lf 6376087635) (lf 3162371)) (node (node (lf 981886983952629915) (lf 1597547) (lf 981886983952629915) (lf 981886983952629915)) (lf 96111964126363120197550110) (lf 130307497435301) (lf 3522871)) (node (lf 25841275035655) (lf 99135754527527676485877828) (lf 62129722662989) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 98966650126366) (lf 13745036271623) (lf 13745036271623)) (lf 26941189333009) (lf 102762974726248130400632900) (lf 16712122600)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (lf 66524279136297) (lf 123709890978005) (lf 3178761)) (node (node (lf 12953313437) (lf 138551887888456) (lf 12953313437) (lf 12953313437)) (lf 811075) (lf 8781695141208057757862) (lf 3490121)) (node (lf 127005875364007) (lf 1695949) (lf 131407344681134) (lf 3539327))) (node (node (node (lf 92919001325701) (lf 11275624488) (lf 92919001325701) (lf 92919001325701)) (lf 3691405331) (lf 103366625961301253300994070) (lf 8389501021)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 12550824091) (lf 6510338135) (lf 3522847)) (node (node (lf 864778000343957648) (lf 138552827412566) (lf 864778000343957648) (lf 864778000343957648)) (lf 125907840344261) (lf 62129454227529) (lf 3490135)) (node (lf 128104447402149) (lf 7315628109) (lf 1007715) (lf 15771762704)))) (node (node (node (node (lf 1409359877) (lf 10201423896) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 16040845519) (lf 8121131093)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 53332287348761) (lf 991345)) (node (node (lf 10330573028832560988180) (lf 136352327729216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 139100905971869) (lf 8634112179769926238370) (lf 3277107)) (node (node (lf 95119098552453) (lf 1925232) (lf 95119098552453) (lf 95119098552453)) (lf 118210990497927) (lf 1117020816129425576) (lf 3457383))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 5704933395) (lf 7986798679)) (node (node (lf 46732801122309) (lf 117659019165736) (lf 46732801122309) (lf 46732801122309)) (lf 1107989974220161190) (lf 1810525) (lf 3252619)) (node (node (lf 51131384569883) (lf 16644595832) (lf 51131384569883) (lf 51131384569883)) (lf 105015911309471) (lf 1062975421309026468) (lf 3350935)) (node (lf 56627600613383) (lf 114912455614661) (lf 139104127590605) (lf 3473785))) (node (node (node (lf 22541129293829) (lf 13087522846) (lf 22541129293829) (lf 22541129293829)) (lf 35737416572945) (lf 102762974726246480931749908) (lf 2056315)) (node (node (lf 7822122132367603810436) (lf 125356405981236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339638497305) (lf 123709890928845) (lf 3522835)) (node (node (lf 12953313425) (lf 126458065109076) (lf 12953313425) (lf 12953313425)) (lf 1859779) (lf 1908841) (lf 3260747)) (node (lf 8486322024707362447522) (lf 1695939) (lf 7584211025) (lf 9663963152))) (node (node (node (lf 7379382255801213173892) (lf 12215148598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12148170899) (lf 103367511432038389123694614) (lf 139105000063196)) (node (node (lf 100615582834823) (lf 12214689846) (lf 100615582834823) (lf 100615582834823)) (lf 33539064504349) (lf 6376054863) (lf 3326245)) (node (node (lf 811043) (lf 15772418144) (lf 811043) (lf 811043)) (lf 125908377247941) (lf 57731139051561) (lf 3178845)) (node (lf 1044931881915957412) (lf 14832738501) (lf 811059) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 483373) (lf 6376005711) (lf 2023635)) (node (node (lf 25840603766799) (lf 13423108168) (lf 25840603766799) (lf 25840603766799)) (lf 29140480991253) (lf 1108007568553951430) (lf 1007711)) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (lf 95509714830349899919622172) (lf 123710025162911) (lf 3408169)) (node (node (lf 1351717) (lf 15301697636) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 62128917192777) (lf 7852564565)) (node (node (lf 15944596496403) (lf 16643981347) (lf 15944596496403) (lf 15944596496403)) (lf 34638307581975) (lf 48933972287513) (lf 794689)) (node (node (lf 17044376608787) (lf 14362001475) (lf 17044376608787) (lf 17044376608787)) (lf 34638576148511) (lf 107598678076773038304280644) (lf 3506485)) (node (node (lf 125906229502117) (lf 16643981424) (lf 125906229502117) (lf 125906229502117)) (lf 8486430125394151096454) (lf 1007723) (lf 3285391))) (node (node (node (lf 10134560903) (lf 15771861020) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 14698586323) (lf 16712130743)) (node (node (lf 117108525670547) (lf 15771959336) (lf 117108525670547) (lf 117108525670547)) (lf 35737953558581) (lf 53332555767885) (lf 3375365)) (node (node (lf 8117414155484147122316) (lf 123158724870216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575613) (lf 108203214755541699262988326) (lf 3293509)) (node (lf 100617059377319) (lf 1044949476249747652) (lf 7584211047) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 125354929586206) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766697) (lf 117112082825364) (lf 1007675)) (node (node (lf 30238247673875) (lf 136351522422836) (lf 30238247673875) (lf 30238247673875)) (lf 66524279021593) (lf 139103053717709) (lf 3473689)) (node (node (lf 12953297041) (lf 123159664394326) (lf 12953297041) (lf 12953297041)) (lf 46734143692805) (lf 66528037642343) (lf 3473749)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 111225344864161882050265136) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 14027448519) (lf 2056371)) (node (node (lf 26939175854089) (lf 14362632278) (lf 26939175854089) (lf 26939175854089)) (lf 93091568025198314593337364) (lf 1108007568553853078) (lf 8255168575)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021021) (lf 15101321437) (lf 3162411)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 47833655336967) (lf 136904835915945) (lf 3424613))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 123709085556937) (lf 991351)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 93696104703966975552176150) (lf 66526426767385) (lf 8121098337)) (node (node (lf 120409073901723) (lf 15302418532) (lf 120409073901723) (lf 120409073901723)) (lf 4228309039) (lf 130307766132933) (lf 3424567)) (node (lf 8412526040113556504708) (lf 40136939708425) (lf 2056427) (lf 3391859))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 1744981) (lf 2039929)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 35737953558569) (lf 68725718556701) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 15772221512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 565315) (lf 127008828350631) (lf 3375433)) (node (lf 127005875314855) (lf 1044949476249747592) (lf 7449927727) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 136350046027806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959857203) (lf 48934106488855) (lf 1135045110511911098)) (node (node (lf 30238247673863) (lf 13087719478) (lf 30238247673863) (lf 30238247673863)) (lf 3959840795) (lf 9298154428528259072156) (lf 3440925)) (node (node (lf 15100747921) (lf 15772336214) (lf 15100747921) (lf 15100747921)) (lf 97926090784102505085681668) (lf 66527500754985) (lf 3408215)) (node (lf 89464347826477860678582280) (lf 7315529805) (lf 958515) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 14966972615) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 103366241173668) (lf 48934106603545) (lf 1024113)) (node (node (lf 31337759301641) (lf 12885778496) (lf 31337759301641) (lf 31337759301641)) (lf 139101174472877) (lf 6913040483) (lf 3309867)) (node (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 118211393167559) (lf 128108474212521) (lf 3359079))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 1728595) (lf 974951)) (node (node (lf 46732801155093) (lf 13087604776) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 3187075)) (node (node (lf 981886983952621714) (lf 917571) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405495) (lf 1062977070778040516) (lf 3178813)) (node (lf 56628003282983) (lf 99135754527523827993837576) (lf 62129722662957) (lf 3375481))) (node (node (node (lf 22541666164743) (lf 100066161770526) (lf 22541666164743) (lf 22541666164743)) (lf 62125695688745) (lf 102762089264516544363790356) (lf 2040054)) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (lf 66524279136281) (lf 139103322218715) (lf 3326223)) (node (node (lf 15100797085) (lf 117661971955796) (lf 15100797085) (lf 15100797085)) (lf 1614019) (lf 9076843046387410583718) (lf 3162443)) (node (lf 127005338427527) (lf 1679555) (lf 7584211053) (lf 3342721))) (node (node (node (lf 110512261111941) (lf 12080021539) (lf 110512261111941) (lf 110512261111941)) (lf 92484965266054652776169490) (lf 103367511432038939215151126) (lf 139105067180253)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 9224227824150620029082) (lf 53332690001951) (lf 3178789)) (node (node (lf 303139) (lf 125359358771296) (lf 303139) (lf 303139)) (lf 125908377215173) (lf 62129454227497) (lf 3539287)) (node (lf 128104447385737) (lf 14027432133) (lf 1007699) (lf 9664593936)))) (node (node (node (node (lf 2483101701) (lf 15771828248) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 14966972559) (lf 8121131061)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 103366241058964) (lf 66526426882121) (lf 991329)) (node (node (lf 84628054252196339615170568) (lf 138551351017536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100905906333) (lf 1876069) (lf 3309875)) (node (node (lf 125905692598437) (lf 16643981419) (lf 125905692598437) (lf 125905692598437)) (lf 127007083520135) (lf 1049465172316979368) (lf 3506535))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 6107619411) (lf 7986798647)) (node (node (lf 83417800140907063963435012) (lf 123156577386536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1107989974220161174) (lf 53332555817045) (lf 3260675)) (node (node (lf 10478164998020038606868) (lf 16912449603) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 105015642808479) (lf 1892455) (lf 3547567)) (node (lf 56628540203047) (lf 128107132035271) (lf 139104127590573) (lf 3506553))) (node (node (node (lf 40133315338245) (lf 109961766567966) (lf 40133315338245) (lf 40133315338245)) (lf 62126769446953) (lf 102762974726248130400518164) (lf 1024123)) (node (node (lf 7822230220957885309074) (lf 126455917625396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 66524279119913) (lf 139103322218709) (lf 3178773)) (node (node (lf 15100797073) (lf 15772319828) (lf 15100797073) (lf 15100797073)) (lf 1613893) (lf 62129454243941) (lf 3293515)) (node (lf 8486285992611741450374) (lf 1794255) (lf 7584210993) (lf 10939924496))) (node (node (node (lf 24740957921293) (lf 12885426211) (lf 24740957921293) (lf 24740957921293)) (lf 12550856883) (lf 122609976631495) (lf 139105000063164)) (node (node (lf 118207768879239) (lf 15772074038) (lf 118207768879239) (lf 118207768879239)) (lf 35738221977645) (lf 52232641437727) (lf 3211559)) (node (node (lf 1351843) (lf 15033303136) (lf 1351843) (lf 1351843)) (lf 125908377182341) (lf 66528037642313) (lf 3244381)) (node (lf 1044928033423917192) (lf 15906480325) (lf 679987) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b61c6849908e5 0x26be47d85671201 0xaee15d86090585 0xa7a161c279057d) (w 0x11da4d8c0d50342 0xa6447349b38872 0x16441e549b58c56 0x26e63e3878c936f)) (q (w 0x11d623d85f108e9 0x11ee37086d30eda 0x2dc14749bb8242 0x1db24dec26d0c56) (w 0x11d43a789bf8f96 0x27061c68571076e 0x1ccc2a385fd055d 0x1dd436686cf0f3a))) (q (q (w 0x15c40dd84750ee6 0x1caa366c641071a 0x270e37086cf8f96 0x2716136811d055a) (w 0x6cc15549c7816e 0x1c4c0cb820d065e 0x1aec35b86bd0dee 0x272631d80050d6a)) (q (w 0x272e07984970239 0x50e0a180990261 0x11dc4e6c9bf0dc1 0x17cc2ff8476939f) (w 0x19f4306846493a3 0x10e4249845893a7 0x124c07b847893ab 0x123a4ebc4390c82)))) (q (q (q (w 0xe5c244c4890c0e 0xde4233448f8a0a 0x2bc14749d981b2 0x17d62fa869293b7) (w 0x19f24eec67d1355 0x58443849df8c06 0x150a4f0c983123e 0x1f1c37649e38a2e)) (q (w 0x27962cc865a8ddb 0x279e47388d5115e 0x27a63b687cb0ec5 0x260443781611239) (w 0x17d62fa854293d7 0x27b60b8815910c9 0x11cc4f7c9e908b5 0x27c621c861d092a))) (q (q (w 0x1eb636987ad0c01 0x1dca388c7c50e21 0x1c824f9c79d0f56 0x279447849f58d9e) (w 0x27e6458890313ef 0x1b2c4fdc7cf0d25 0x1f1c3b246cb8f36 0x24742ca891293fb)) (q (w 0x164c41149ff9166 0xa42500c8111032 0xe6c2464a03859a 0xdce1b98462940b) (w 0x27c2503c39d0911 0x58c41349f18c66 0x282e30482989413 0xaaa506c2670431))))) (q (q (q (q (w 0x9b45014a0f8e56 0xa542f7828a9407 0xa5632386588517 0x1d7a508c0d30249) (w 0x8341e987170f0a 0x285632286569427 0x7341604a17928a 0x286e32386569433)) (q (w 0xa6250ec6991355 0x1a8c4104a1f84fa 0x288e06480189443 0x1a02512c5990cb1) (w 0x17b422f4a27862a 0xbe4340445788ae 0x1c62514c4bd08bf 0x196238cc20d0d8a))) (q (q (w 0x1f1c3dc4a2b8c8a 0x73415d4a2d8e46 0x28c618e8680945f 0x1192519c66d0431) (w 0xfdc1e74a3589d2 0x1f1c3914a37879a 0x22a449e80189473 0x28f63c387269477)) (q (w 0x116c1488a3f8ed2 0x18ac13682c71483 0x1e443d587669487 0x291e295845b148b) (w 0xaea524c31d0531 0x1e1c3b44a4b838e 0x236c0b888d08ed3 0x293e0b8890e949b)))) (q (q (q (w 0x58c4884a5192ce 0xf9a52ac16514a7 0x54c4324a57885a 0x6040ff4a5982ca) (w 0x16c43424a5b82fe 0x297e3e5879694bb 0x298630386150581 0x25fa531c66b0975)) (q (w 0x1a7448d4a658d3a 0x29a635289a694cf 0x832535c5ff08b5 0x1a944a847178e2e) (w 0x29be35288c894db 0x7441004a719166 0x13945184a738b22 0x99c0cd820294eb))) (q (q (w 0x29e6301868094ef 0x1c8c15686c90e59 0x187c50182cd04da 0x9941004a7b8c6a) (w 0x9ec0888219009a 0x29de53b8a5b013e 0x2146428885d0031 0x194a42ec0d91445)) (q (w 0xc941554a238c86 0x29fe27a847294fb 0x2a063e787bb0ee1 0x1f62397c7bb0e5d) (w 0x1ed435d406980d2 0x2a1600287131507 0x14dc29d82330b89 0xc3418d82188b8b)))))) (q (q (q (q (q (w 0x14541875a861b 0xbcc3374a8387a6 0xbce1408617057e 0xa322a6c54d1445) (w 0x1ed43ad4a8784da 0x2a2e31c8a7e9513 0x2a363b287c70ea1 0xaaa547c5bd0a71)) (q (w 0x18ec1638a9184da 0xc3c18f82189527 0xc7e36286c2861f 0x1154361c5fb0a4d) (w 0x1b1636487650f1a 0x1ccc364c7870ee9 0x287e0628a1e952b 0x86254bc18f03d1))) (q (q (w 0xc945494a9984fe 0x2a6e33586169527 0x18ac26480bb08b1 0x244c1b2890a953b) (w 0x2a863208472953f 0x2a8e47c85b31201 0xaba550c4391541 0x1e1c3aa4aa5952a)) (q (w 0x1baa553c70b0eab 0x2aae0918aa98da2 0x20ba556c36508a9 0x1aec0024aaf8162) (w 0x1b4c50746bb8d7a 0x11644f48a7e8d7b 0xd32507c4390c72 0x116253fc24b048e)))) (q (q (q (w 0x482558c2910bfe 0xd9446e4ab380ca 0x2a6415f4ab591aa 0xa5a55bc18103aa) (w 0x1b443864ab984f2 0x1cd636887348e1b 0xa4255dc1cb0431 0x2af605b82cb04da)) (q (w 0x832394c6d10e51 0x69c55c4a85950a 0x1c4e389820c957f 0xf4a560c57d1315) (w 0xc2410c475b8eb6 0xd942ba83b49587 0x1c8c3e386e2958b 0x2b1e4dc87508e47))) (q (q (w 0xa62564c6a312a1 0x8bc14c4acb806a 0x18ac05b8290959b 0x3ac19889c6959f) (w 0xc744244ad18c76 0x1d4e3d5875295a7 0x2dc5574ad58dce 0x2860508282955f)) (q (w 0xa72141ca8d08b5 0x19c3f04a8d84d6 0x16fc29c4ad780d6 0x18ec07582b095b3) (w 0x2b764fe86e295b7 0x1ad635b86b50009 0x1c2235bc33115b5 0x2b7e37387098f56))))) (q (q (q (q (w 0x3cc4e589cd08f1 0x11e2570c4390c82 0x1a9c48f4ae3954a 0x2b9e071847495cb) (w 0x2ba622c8add0239 0x482575cadd08b1 0xb8c4584aed81de 0xb4c4594aef91d6)) (q (w 0x1daa577caef05a2 0x17cc15446d18da2 0x3b442b42a98562 0x2bc635188e48563) (w 0x246a579c6a312e1 0x1c8c1484af58d46 0x2be63e186f695ef 0xaba57dc37f0a75))) (q (q (w 0xa3a369c6d30e56 0x17a451ec6e9147a 0x2bfe1bf846a95fb 0x283a580c4f51179) (w 0x283e05d862b0992 0x1cac581c7cb0e09 0x2b8e3208ae28e57 0x2c162948a4508b1)) (q (w 0x11e2583c4450915 0x2a5632082b3152a 0x2362561c3111585 0x2c2640388d7092e) (w 0x7a2553caa7076d 0x11142334b0b8e1a 0x2c3e3e5878a961b 0x2c4614885fd0a51)))) (q (q (q (w 0x2c4e19880f71529 0xa6404b80350031 0x75413c8ac31572 0x2c5602883590302) (w 0x160c0f78adf0245 0x125c5704b1780d6 0x160c03581ee95c3 0x241455185e69633)) (q (w 0xa641e483150842 0x6b401a8039005e 0x2412210c90110fa 0x179e48083150d2e) (w 0x8441a681610681 0x108458dc229041e 0x10863d485e7052e 0xa6401a8b1b0359))) (q (q (w 0x179e43e85e70f53 0x241455186210a51 0x78c2f38297062a 0x1eec3c7879b0a8a) (w 0x240428b85c70842 0x164c304862d11f2 0x23ec32d86570aba 0xb740f088cf15de)) (q (w 0x1a5c47241e385a6 0x179e0b580dc8843 0xa6455c8035012e 0x2c6e13c8ac30f1f) (w 0x12841c6850108e9 0x11e42fd8542963b 0x2c8634b8900963f 0x2c44184b23920a))))))) (q (q (q (q (q (q (w 0x2c9e0b5811b164b 0x2ca605884cf13a9 0x137c32b860708c5 0x19fc29882969657) (w 0x196c32b86030c12 0x5841588b26965b 0x1bac3688b28964f 0x12840b58b271062)) (q (w 0x8a414b46d18c46 0x1bae116867f0c1e 0x2c74593c9cd0235 0xa5c59687a89653) (w 0x46a597c87d062a 0x1f2c23386e1014a 0x2c744e0876d06be 0x128403580ed0a02))) (q (q (w 0x2c8e5978b229383 0x233c57786570c12 0xb4c16e81e11436 0xa6c01c8466965f) (w 0x1a5c4d34b3190ba 0xc5459ac9ab1667 0x9e45658ab8966f 0x41400c8b371597)) (q (w 0x22a419d82bb0202 0x1dbc23b4101927a 0x11643b287c70a02 0x212c31184cf0162) (w 0x3b418a83131356 0xaea082c4970872 0x27723c7c2790f1e 0x14a422c84bd0cea)))) (q (q (q (w 0x263428b85650c4e 0x61c11981a7014a 0x9e43018ab90532 0x2ce626784588ceb) (w 0x1e2c33a8b1b0581 0x11dc3b687cb0ec6 0xcdc19c82190a02 0x10e424b81050f1e)) (q (w 0x22a44d08113089e 0x21bc076863d04f2 0x242082c91d0202 0x2144a987f90862) (w 0x53c029806b00ca 0x1eec37086f10236 0x2163b687710f96 0x1a4c048c5c7134d))) (q (q (w 0x10c41e446758bee 0x14c032835f0ff2 0x1b843c5811b0a56 0x17b433a87c90f96) (w 0x21458e847712a6 0x145c28080ed0c7a 0x4ac50946758aca 0x2c3c3e4478f8252)) (q (w 0x197c31086930a56 0xd7c23086851356 0x145c0f0859d078e 0x1f264cb898d0aca) (w 0x1a1459dc6971355 0x2443e48513134e 0x263433a84a112a6 0x8a40d382310a02))))) (q (q (q (q (w 0xcdc19c82190466 0x18f445489a10646 0x29455c8187132e 0xb4c48182790532) (w 0x144e17382dd11ce 0xf2426e84d514ad 0x2ca233ac37708c6 0x19d44a9806b0942)) (q (w 0x181c1a68229035a 0x144c15d82bd008e 0xa64052885d01b2 0x22a44d081e11572) (w 0x3b413c8997127a 0xb4c481810110de 0x1f2617382dd11ce 0x2cd21e6c59d0799))) (q (q (w 0x258c3e4831505ce 0x239c4cb891d020a 0xb9c597890305ba 0x2b7408d47c985a6) (w 0x6960d28ab894af 0xce451d8ac30432 0xaf40858103066e 0x1f244b9864d0582)) (q (w 0x2474473890304f2 0xb7459789a11152 0x28ea3e4c2d305ce 0xb040858103034a) (w 0x268419c82191586 0x192c15e83371152 0x1eec3e741a584f2 0x26cc54086929653)))) (q (q (q (w 0xf2423085149503 0x175458d842d083a 0x26ca597c8a91342 0x277259ec497010a) (w 0x2cf44b184610d2e 0x29428086390792 0x258c26a846288c3 0x10bc1e283e7167a)) (q (w 0x18444d38461085a 0x2cbc2ac855b0c16 0x29404b810f008e 0x8cc31c893d0226) (w 0x140455c82310452 0x6944b9833b10de 0x2b0c16080e30646 0x22a44d083390432))) (q (q (w 0x9e432582bd066e 0x1c4437f43c5923a 0x4a412281c5041a 0x53c0a6869303d6) (w 0x17dc37887cf0e16 0x1ba423b87bb0f0e 0x267c08d80850dca 0x9162808639114e)) (q (w 0x914230c16b1095 0xec03584a10afa 0xf144c6810f12a6 0xa640d380a5012e) (w 0x2ae40c382290462 0x86410d81a512e6 0xcdc19c886f1586 0xaf407183230676)))))) (q (q (q (q (q (w 0x240c13c864b0582 0x2684454891d11ce 0x155a01dc53f0226 0x69632185870a36) (w 0x43a10dc6430cad 0x116a122c009000e 0x23d21e2c0b114ae 0x14142434711942a)) (q (w 0x1f2410d803a93bb 0xee16982e705ba 0x14ac1b28b0d12c5 0x7ac38387c70f1a) (w 0x145c2b2895300d6 0xbc4c683cd0c42 0x40c51d81a90072 0x92c0ea82bf132e))) (q (q (w 0xc5456189ab03a6 0x78414d8299030e 0x9e44d081810362 0x2be438743cd8c9a) (w 0x8941b2820d0332 0x4fc0f584570252 0x1bbc38587650282 0x1b8c3dd87870f8e)) (q (w 0x129c08d86e50dd2 0x121a094c06b0ae2 0xf9c112c44b0a06 0x254c1e4842d085e) (w 0x38c084886f0252 0x75426782bf132e 0x2b0c4d582390496 0x2ae442582f9062a)))) (q (q (q (w 0x354016803712c6 0x6c400d80d9006a 0x24f44d0899f0302 0x2943268279114e) (w 0x1232094c8e7079a 0x193408186e5889a 0x123422285e68e17 0x28ea3c6c64d0e16)) (q (w 0x295e02687c98206 0x44c1e681290f1a 0x286c48e897311ce 0x4a601d82e705ba) (w 0x24f428981d910b9 0x9e419d886f0532 0xb74473824b1586 0x76617389a10302))) (q (q (w 0x2940ec8b3d12c5 0x2ae414c82310452 0x86407686390a02 0xcec19b8ac310de) (w 0x26840c083230496 0xb9c16e88e704f2 0x43c04b829883b3 0x13413c81610226)) (q (w 0x144e28089ea879b 0x1d943e3876f1366 0x133c4cb84590c7a 0x212c0ea86230162) (w 0xc541898ac31356 0x143421c8497079a 0x24744d0846d0302 0xf3613c82bf01c6))))) (q (q (q (q (w 0x112433a89c112a5 0x914087807b035a 0x14340b089eb02e6 0x2684236811303c2) (w 0x916117891d127a 0x265a3c6c4491475 0xa6456181d5048a 0xf344b1885d0536)) (q (w 0x26840c082bf009a 0x91613c891d127a 0x11921e6c93d1661 0x584109813509aa) (w 0xc4c1e68a3b0146 0x7840ef885d0532 0x1db21e6c93d0302 0x15c458e81eb1606))) (q (q (w 0x6b433a895300d6 0x21bc076834d0452 0x2b0c55c818702c2 0xf34003804903a6) (w 0x26840c081b103c2 0x1264cb8279127a 0x74c56185e70531 0x9e40c0800f000e)) (q (w 0x26cc4f4845883a7 0x179e53f891c879b 0x3b433ac5011365 0x1d943e3876f13d6) (w 0x188c05884cf08b2 0xc5418989ab1096 0x125c0e981df0bce 0x192c02489630872)))) (q (q (q (w 0x914303862d0572 0x268448e88e703b2 0xb7408981e10a1a 0x4a401d818105ce) (w 0x1ac03287e88093 0xc544d28ac28253 0x76621088e883a7 0x116a122caeb0235)) (q (w 0x164c489493d8c4e 0x286c0244aeb9216 0x2be62c986588093 0x2c362a489f308f1) (w 0x215c30389c111e5 0x58448286570da2 0x29fc478831500d6 0x6040ee88fb03c6))) (q (q (w 0x2bbc16e88cf0e22 0xb4c173890303c2 0x9ec0d6829683bb 0x86c0ee41e38422) (w 0x12416982e71206 0x2b5408d403b8076 0xa5a0eec3b90093 0x195c48146d18f52)) (q (w 0x2c8a388c2d305ce 0x1c443d4c60903c2 0xb4c1738903119e 0x1f1c3cc471185ba) (w 0x1ea63d486569383 0x2b0c58d885d0531 0xaf41608339009e 0x7aa56ac27906b2)))))))) (q (q (q (q (q (q (q (w 0x129c2be8365154e 0x8644b181a7131a 0xa6419b818710ba 0x2c5456182c3052e) (w 0x2b540d8805103aa 0x9e41ac83870226 0x1ac50d88a91342 0x13c02882c083d7)) (q (w 0xce452b82c2954f 0x2b5414d81df0352 0x9e455388a91342 0x1204337861694af) (w 0xce453f82c3062a 0x9e455381df0426 0x120627785148427 0x295c28e821315a9))) (q (q (w 0x84e45489a106b2 0x13be45489a115a9 0x29fc18a83130901 0x84c42e84ef03be) (w 0xf541ef8417081e 0x7840f583a70752 0x286c45483590226 0x7ae1d68279154e)) (q (w 0x2ae404b80351475 0x1752109c2790532 0x2b1c1db44818832 0x1c4417381ea89df) (w 0xce4561821283d7 0x22a44d082bd0582 0x1c4450d8279154e 0x286c599466f85ce)))) (q (q (q (w 0x119c0d4878c94af 0x22a442e83770536 0xb9c52b87108f1b 0x8c41148b3c94af) (w 0x86431c80ed0a02 0xcec19b897310de 0xb0c4b1839b0646 0x84c052885d03be)) (q (w 0xc5414c8ab914fe 0x254c3378a571356 0xd640f08aa703d6 0x286c45489a104f2) (w 0x7ae173803b0e22 0x1440ef8b370bcd 0x265c45481e1020a 0x1eec32f89fa8bcf))) (q (q (w 0x150c33f879b1356 0x263404885170aca 0x2b0c55c81a70466 0xcdc19c85010432) (w 0x40415d886f0646 0x24650d88a91342 0x21742f3c5e712c5 0x6b2337c8a906b2)) (q (w 0x22a43c684670072 0x19bc2f3878d8536 0x24402881df041e 0x9e41ac838703c2) (w 0x24650d89971152 0x29411882290109 0x86456182991572 0xce40768501163a))))) (q (q (q (q (w 0xaec4378323066e 0xea425080510202 0x9e41ac809112a6 0x25cc4cb88a91342) (w 0x1e344b140859436 0x4141d4866f0622 0x21415c804f0426 0x192c326899712e6)) (q (w 0x7ac30186070c5a 0xb9c0f082791436 0xee01d871106b2 0xec4738a1b0e21) (w 0x196201dc2e705ba 0x286c57740858b1a 0x784173803b123a 0x27544f484788077))) (q (q (w 0x10e431e838d0926 0xacc2ff847c8123 0xaca080c7310ee6 0x1f3c39886930bf2) (w 0x1e6c3ce87bb0f56 0xe3428b8aea820b 0x171c08285490a8a 0xcc407b85011236)) (q (w 0x56c42c41eb8aba 0x23ac0dd81eb0573 0x18b43228647121e 0xec40589150cae) (w 0x1e7c2a343a98cb6 0x179e3ba85fd0f0e 0x2082337c5c70a85 0x1c4618a88250d2e)))) (q (q (q (w 0x2a523bac5c71041 0x179e31e84790bce 0x1dd62ae87750a91 0xcc407b85010201) (w 0x1e360b087fe8203 0x1dd43ce87ab0202 0x1b423bac8090376 0xe3440885930e22)) (q (w 0x202416488070eea 0x18b43228647102a 0x78440186570c12 0x1a5c45647118cb6) (w 0x41608285448eeb 0x2cb414b817f0da1 0x1e1c3c946d1862a 0x217652285268f9f))) (q (q (w 0x1c4601d81710e21 0x1e6a4fdc5b10cfd 0xc54596479b9652 0x1c4638883a894af) (w 0x1b4632386090da1 0x1d923cec7ab0f39 0x1a5c45247659382 0x1e5e58187969383)) (q (w 0x2652043c0870f1d 0xb2447d4a958d2e 0x195c32386d111be 0xea43888a951332) (w 0x1a5c4a843a983c2 0x1c4634b89708da3 0x262a553c6971339 0x1eac3c84ac78d2e)))))) (q (q (q (q (q (w 0x190c2c386588f23 0xea610d83a88f57 0x1a0456ac60f0531 0x115422d84bd014a) (w 0x183c4fd852c95d7 0x2c0e14f8299030e 0x37258ac9bf0f6d 0x3c34084df09ca)) (q (w 0x153c1794b1b800e 0x153e34e882085e7 0xea401d8b239046 0x2ca634e89008077) (w 0x2cbe4b085c712b9 0x2cc64b8838d12a1 0x1db259bc5c70a89 0xd9423c852b161e))) (q (q (w 0x119a587c517071a 0x184c14b4b3d81a6 0x2d0621583ba967f 0x1e3a18fc31f0009) (w 0x1fe09f814100fe 0x12225a1c1bb132d 0x15ec4c54b458a06 0xe342f34b478b02)) (q (w 0x240407b886c9693 0x115409d814c9697 0x1eec3b186f108b6 0x11dc3b687710f96) (w 0x189c21c849306ca 0x1bc612682bc8277 0x9e4161824b0581 0x1db6534891c8497)))) (q (q (q (w 0x92c10c477182e2 0x247a3ddc6030cda 0x145c2a24b4d8d2a 0xb940b88a66969f) (w 0x192c16142e58ee2 0x2b36566829a96a3 0x44600480070221 0x170a5a9c6a51201)) (q (w 0x1a04596823309c6 0x182414b86030cfe 0xb3c5a94b558cae 0x2d66130891a96af) (w 0x5c41d4816f0fca 0xa0c1db4b5b85ca 0x191c5ab8b5a8507 0x2472172c2e50cae))) (q (q (w 0x145c2a34b5794ce 0x2d7631e838d16b7 0x20825afc2330d09 0x1f660b987d904c2) (w 0xb9401d82e71016 0x2d8450d891c96c3 0x171c1c68b0c96c7 0x9844b04b658c72)) (q (w 0x1b2c5a74b678fd6 0x2da60b987f88d97 0xec50d89a704c2 0x2d8e5b18b6105ca) (w 0x254a5b5c6971235 0x1f3c2954b6d8942 0xf1408d85fb0dd2 0x2bbc40547cf8c4e))))) (q (q (q (q (w 0x208c169890296df 0x1f6416987a896e3 0x2d845b18b6f16e2 0xee17281e10076) (w 0xb8c3d4c6a51041 0x2ce201dc2e50076 0x186630c84950872 0x23925b0c4df08c9)) (q (w 0xc2c10c4b638d3a 0x156c4cb4b6f862e 0x10e41e64b73870e 0x2dd62e38996879b) (w 0x11ca5bbc67f1675 0xcec15d4b79871a 0x2df60b8891c96f7 0x23aa37ac73f0de9))) (q (q (w 0xb9c4734b7f82e2 0xb744114b81900e 0x233a5c0cb8105be 0x2e0440382d31436) (w 0xea25c1c03b05ca 0x2e0416c880b0fb2 0xb945c182dd0076 0xf4c54487428077)) (q (w 0x16044a842e586e2 0x3dc48243a98b0a 0x182c29e47d990e2 0xd944c74a898cfa) (w 0x8c40d64b8392aa 0x174a118c17f0066 0xd641d545d38b56 0xe9e1ac83a68757)))) (q (q (q (w 0xe9228ec35d0a39 0xd5c1c243a586b2 0xe061ab8380870b 0x76a1c1c3570705) (w 0x6040ef41db8302 0x17562d585d483bf 0x6b22e1c5a90b85 0x5fc0d541ad82fe)) (q (w 0x6be0bf81ae8357 0x2825c2c6470585 0x16ac24040a185ea 0x12062d085ba85eb) (w 0x7120e1c1790385 0x5ec13b41c582f2 0xdc61a7837084ef 0xdba1cac3510729))) (q (q (w 0x169428c436f869e 0x65e0bb81968a33 0x26f20ccc1770331 0x187c50145ab8596) (w 0x26f60398a728b77 0x212501c62b1579 0x158c5ae40858c86 0x26b631e89ac94e7)) (q (w 0x29f24dac61d1369 0x3b458e4a7d8c76 0x2c763118b38957b 0x40218dc31b0dd5) (w 0xb2c56841018c76 0x2ade3258ab68dd7 0x271a0f1c21703c5 0x18f458649c78596))))))) (q (q (q (q (q (q (w 0x17d631b85f495a3 0x412586c56916c9 0x18dc0f541058c7e 0x1f3e05887ce83d7) (w 0x2722587c63d161d 0x1b0400249c982ee 0x1ae635c80048d83 0xa2002c6bf0009)) (q (w 0x1b6404a40298d8e 0x1b1e36d80948d7f 0x83204ac6dd0129 0x1c5410646d98e1e) (w 0x1b6e38e8276841b 0xf4a13bc71f04ed 0x1d641e946dd8eae 0x1c563ae83d28e1f))) (q (q (w 0xf4a38ec75f07a5 0x1de425b43d38ec2 0x12de3bd84b68e3f 0x180228cc7890a31) (w 0x1ecc30047578f5e 0x18063d886008eb3 0x1c7a35fc7cb0d7d 0x1f1c363471f8f96)) (q (w 0x12de3e384b68d8f 0x1ba23abc7c70ead 0x1e1c37946e98f0e 0x25639f80948de7) (w 0x1b7236cc7c30db1 0x1f1435c46dd8f86 0x1c3e3e2870e8d73 0x1d0a380c7b50e01)))) (q (q (q (w 0x1ed43a5473f8f6a 0x1be63d386f88e87 0x123a2c7a70e89 0x1e9c10640058f4e) (w 0x1c563d38714841b 0x1b023a3c7850e8d 0x1e1438e46c18f0a 0x1b5e39e86d68e3b)) (q (w 0x6237ec73d0df9 0xd6c00c43dd87ba 0xd5e1ab801886b7 0x6239ec9350031) (w 0xd7400c435986b2 0xf5e1eb801886bb 0x621f1c3e30031 0x24bc00c474b916e))) (q (q (w 0x1d7e49180188ebb 0x623b0c9250031 0x250400c47799212 0x1e1649c80188ef7) (w 0x623c3c9290031 0x24cc00c478991de 0x1ebe40780188f4f 0x623d8c92d0031)) (q (w 0x1f9c00c47b391a6 0x6641b80188f6b 0xf9a00bc01707cd 0x341f347c39106) (w 0x4e00983e6801b 0x14721f3c8a10f85 0x60c050451d830a 0x1cf644f873c8143))))) (q (q (q (q (w 0x14620c2c18506b9 0x21d43a5435d82fa 0x1d2e44b875c8a33 0x1d823aec8870ebd) (w 0x22043bc475f9116 0x1de6456877a8ec3 0x1e1a3bdc8a50f09 0x21f43c44785911e)) (q (w 0x1e2644d87a68f0f 0x1ec23d3c8030f5d 0x21e43d947af9126 0x1ece3ef87b48f63) (w 0xaea00cc82b0031 0x124450747b5956e 0x1f1613c8a768f87 0x2c423e3c563161d))) (q (q (w 0x63c29647cb831e 0x16142bd89488a5b 0x9c41378a848fbf 0x1f9e145828f031a) (w 0xa6c566802f0359 0x4c00b8a3a901f 0x155a415c9a1001a 0xab241bc1cf0c96)) (q (w 0x8d434048798e6a 0xffc30688838b86 0x137c4e9846508d6 0x7fc11481ae910f) (w 0x8a60e88591137a 0x284a44dca2d051d 0x14ac2d0822107e6 0xe3446f489f8a52)))) (q (q (q (w 0xe3c35d48a191aa 0x22de23b84750882 0x13fe27f84fb0e39 0x1c7647285c711bd) (w 0x9e4469c1a10535 0x15cc2bf894891df 0x18cc24a89b29213 0x15842b989949247)) (q (w 0x29840e6835a924b 0x220e441867c839b 0x24a630d861f11b9 0x1afe13881270d7d) (w 0x2240a68087029d 0xd414b4087829e 0x78e0f1827b125b 0x2a0a497c74106dd))) (q (q (w 0x115a499c43d0876 0x2b7422b49358162 0x8cc2e149398246 0x1a0414b89418802) (w 0x274e30186090cfe 0x28e44fe8a6b051d 0x1a041168a32941f 0x6f45424a2d8d0a)) (q (w 0x8cc0d641b7836e 0x183c14b8299006a 0x1aea519c6850d02 0x6ec2a240e781ce) (w 0x1232530c5170b8e 0x6ec5a74a6b8c1a 0x5e40bb81e894ef 0x2c3e13a82ac956f)))))) (q (q (q (q (q (w 0x2c462c085771319 0x11642ff85f10559 0x1b8c37089fd0d9e 0x29822f8c0eb023a) (w 0x139c1b94a618c76 0x171c31b85429673 0xe1c1cd89970a2e 0x1ac1b283ba96bb)) (q (w 0x2e1e0dc82ae96cb 0x39a337c5170cdd 0x3ac15640e781de 0x41e0838a0681df) (w 0x12023e4c10b0f91 0x281e2d086dd0f46 0x98e13186d90e35 0x120238dc3290555))) (q (q (w 0x9cc38d4b898442 0x2e2e13c82988e37 0x14a2546c1871519 0x10c2a34b8d8b4a) (w 0x8fc11d8b4e8087 0x18405a8122847f 0x10362068542971f 0x2e4618a83131099)) (q (w 0x10a5c9c3151715 0x2aa43e040418082 0x2e5632881210087 0x2ae25cbc5170a4d) (w 0x29c2694b99862a 0x1c5435d87810152 0x183c34040a78eb6 0x134e18a829d853a)))) (q (q (q (w 0x149a5cdcb91053d 0x18c45ad4b9d87ea 0x2d6e2d8867c8c63 0x2e325cfc06b0771) (w 0x1ac0914b8d8b42 0x2bb602b8aec9743 0x1d2a011c02303d9 0x1d2e00680170026)) (q (w 0x7ba5d1c4451409 0x2b7c0f84ba58e12 0x22b40e94adf8246 0x2d7c0d641d3862a) (w 0x2d7e5c98b99006a 0x1b125d3c0e30911 0x149a1f5c3eb07de 0x13b21f7c5a10b4a))) (q (q (w 0xd62362c46707fa 0x4c3c24ba9802e 0x2eae4b78017001a 0xd325d6c3390699) (w 0x1f242454baf8676 0x42c24647c98c9a 0x11525d8c64d073a 0x156c5a14bb38876)) (q (w 0x2ed631f8a769687 0x10a437387530775 0xda41db4bb78242 0x2eee0dd81ec9773) (w 0x159453b840b0a8d 0x102e0dd863f0a2e 0x3ac09089c30d6d 0x1a8c34f89a694ef))))) (q (q (q (q (w 0x119c1fe8382977b 0x240648bbf88ca 0x6d60da81ee9783 0xaa25e1c7350f41) (w 0x1c125e2c1211386 0x26e41f746bd8d7a 0x1ccc3748118978f 0x2b062c18ac09793)) (q (w 0x25825e5c6a715e9 0x1a644d44bcd8d46 0x2ef25e8c6a3179f 0xe745d44bd3942a) (w 0x4c3bd4ba9872e 0xd625eac99d002e 0x2a6c1f34bd78192 0x6160c283590306))) (q (q (w 0x155c2a8824d03b5 0xf3c51b843483b7 0x10d62d6851c849b 0xc61e78031078d) (w 0x119a12ec25d16b1 0x24b414c451d8192 0x24b617c89fa8b5b 0x12224fdcbc30551)) (q (w 0x218a5acc39d0216 0x1cac0f64bd981d6 0x2f765e98af297b7 0x149a5efc4130ba9) (w 0x16e631083630b72 0xaba5f0c3ff0705 0x71c15e4be38382 0x2f9e30e83cc97cb)))) (q (q (q (w 0x22c25f4c6971199 0xc545f44beb9436 0x2fbe34e88c897db 0x14041e64bf19196) (w 0x2fd634a88cc97e7 0x29c25fbcb551199 0x143c3404bf982e2 0x2ff619185f497f7)) (q (w 0x20b25ffc52f1105 0x285445e4c018626 0x233434b88c89807 0x17ec1528546980b) (w 0x26fc52f847308ea 0x301e35188c8854b 0x22fa5fccbf9117e 0x15cc4644b019602))) (q (q (w 0xe2c2a145739182 0x14cc0d6438b8b92 0x1d041b845c98072 0x2b340d647418d6a) (w 0x1a8c45f4c098536 0x30362bf88c89817 0xa2622d82890a55 0x15362a8854d0aa5)) (q (w 0x189c4fe89b90511 0x2ab63138aac8513 0x26ca378c24f0de1 0x32428c4c0f8c7a) (w 0xd9449a4c1181b2 0x304e02681de926b 0xaf404b804d0a31 0x146c2a64c15857e))))))))) (q (q (q (q (q (q (q (q (w 0x46a2a6c6430b0e 0x3cc23b4c1780ce 0x191432388bd1162 0x3a4078831e9833) (w 0x306e3ad83d3116e 0x11d460ec9f30a85 0x3086307867c983f 0x118a611c9f30a8d)) (q (w 0x18e41e64c25888a 0x172656685c8984f 0x2e2a614c365148d 0x305613c85ad182a) (w 0x2d02615c37708c5 0x297c58f4c2d80ce 0x2fb44644b1f937e 0x22f40768bf297db))) (q (q (w 0x77c28182f2985f 0x193438582c10916 0x19c42678c2f001e 0x22fc5fc8805118e) (w 0x122c61742f3980e 0x1a144e984bd0a1e 0x25c04d82f3119a 0x8cc0b5882d01ba)) (q (w 0xcdc10c8853034e 0x21d446383390676 0x29413c85ad1572 0x20142548bed1716) (w 0x18bc45d861d17f2 0x301c45f8a1b1196 0xaec12381de8137 0x5ac06e800f012e)))) (q (q (q (w 0x26c60a834d0c96 0x2fe413c8b8b0b5a 0x26e5f68c07117e 0x5ac4168b1d17ed) (w 0x27f45f68299014a 0x214c2808c190ede 0x18ec463860902c2 0x285445e84970872)) (q (w 0x195c45d8c07117e 0x26c45882d71196 0x301204dcbf9100a 0x182414c8c111636) (w 0x22fc5fc86570c06 0x91e5f6809b180e 0x2c7c179c74f0771 0xe34033842b0b8e))) (q (q (w 0x164c45c88c90942 0x83c1a044cf8aba 0x230c26781e3035a 0x190c2d68299052e) (w 0x195c45e865b0c12 0x18ec07588cb142a 0x2fe440288b105ae 0x137c34241e390a6)) (q (w 0x286c4658bf5099f 0xce419b82190466 0x21d446381e31572 0x5cc3f0809b17da) (w 0x78e60388bf02c2 0x233460a84df14f1 0x232c16b86951162 0x2fe440281e3048e))))) (q (q (q (q (w 0x26c5f68c07117e 0x232c1658bea8137 0x201404d88af05c2 0x217422d409b97f2) (w 0x26e04d8a7083c7 0x2c32123c4a71269 0x1b0c22d485d8872 0x145c2af8528926b)) (q (w 0x2c76216851494e3 0x12d422c4beb8a0a 0x5ec15544b58962 0x3cc23c4bed82f2) (w 0x118c01b846497eb 0x2fe6057811c97ef 0x16aa608ca3f051d 0x11aa22fc72908be))) (q (q (w 0xa7a60ac0d706f2 0x2ec1474c198346 0x30c618c8684985f 0x1a02502c6491409) (w 0x14d42344c338632 0xddc2334535899e 0x14d626f8534986b 0x1dda61bc69d126d)) (q (w 0x2c2c3ca487990f2 0x30e630186569617 0x119a61dc7290f29 0x273408e4c3d8c0e) (w 0x122c20b848c987f 0xd4432084789883 0x19142454c4386a6 0x1eb4390828e988b)))) (q (q (q (w 0x312616582ac988f 0x119a625c26d01d6 0x1192626c46507fa 0x307462146c58d8a) (w 0x24c407984a10b8e 0x195c50a8643124e 0x307631d835506a2 0x122a621c3311895)) (q (w 0x241a027c487009e 0xffc2e14c4b8d4a 0x1914222804e989f 0x314e1ff867c98a3) (w 0x196a62ac0670241 0xc545aa4c578aba 0x316e038820098b3 0xf1a62ec4451671))) (q (q (w 0x33451a4c5f8aba 0x318661b893a819b 0x318e301860d009d 0x41a632c26d0ead) (w 0x9b414741078a0e 0x31a61bb846a98cf 0x18d416a857b0ca1 0x187424a865098d7)) (q (w 0x298e2818a6298db 0xd62608cc1108b5 0x183433e4c6f809e 0xfdc1fd846318e3) (w 0x31ce0ad850a87ef 0x19ba63ac6070cad 0x196c49d466f8abe 0x58442d4c77986e)))))) (q (q (q (q (q (w 0x1a940dd89070202 0x5c46254c7986a2 0x27944908c1d101a 0x28544938c79116a) (w 0x18fc2e385430f3a 0x24ec476835506a2 0x203663b855d186e 0x24ec406821b1261)) (q (w 0x24aa406c937186e 0x203649b880d0d46 0xf7c25c83a7090d 0x309225ccc4d09da) (w 0x112c24548ed86ee 0x318450d880c9243 0x24c63dc86509257 0xd443288b1508f1))) (q (q (w 0xbd260ec63306a6 0x2d6a378c8370de2 0x1d5a5adc527097a 0x137c2314c25850e) (w 0x312e0e782c0986f 0xa6a630c0d30535 0x20d263bc1a30182 0x124c4b248358626)) (q (w 0xe1263cc95512ea 0x31ee1e3803107fe 0xaba63ec0b71395 0x5c3af4c7f93a2) (w 0x32064af8013001a 0xa5a2eac2490ba9 0x2832641c1a304f6 0x192c15e4a0d84ca)))) (q (q (q (w 0xe340f283b6990b 0x19245d14c8794e6 0x322601c81aa9747 0x70a645c31d1065) (w 0x9062a185470482 0xe2a646c51b106d 0x17a4156438b8ad2 0x5c3d345e98bde)) (q (w 0x323e40f800d0026 0x298e26b844b14c5 0x3246216842f0025 0x324e2b6857f1329) (w 0x3256170861f0ca1 0x3cc32089d10559 0x258264bc9bf0d9e 0x2bc05b884909d2))) (q (q (w 0x26740068bd49933 0xcc01581fa97ab 0x32362c58c8c8057 0x11e264dc4dd06e5) (w 0x1cd44df82af008a 0x327607c87c10f6e 0x2ada64fc63b10f5 0x228c12f8a7d0e56)) (q (w 0x1cae0bd81790aba 0x97c2a38797156d 0x161c44c88a3071a 0x32860be81790aba) (w 0x1942651ca9310fd 0x1f1a652c11d0086 0x27cc23a47c78872 0x228a653c38d14e6))))) (q (q (q (q (w 0x329c44c4ca98d2e 0x5e42cc858f110a 0x21fc35288a29957 0xc54352887e995b) (w 0x32c619c8be4995f 0x5e431e838d0a8d 0x3644694cb382fa 0x28660858a1891a7)) (q (w 0x5f40bb83650a55 0x32de1308ab6996b 0x229c65cc69d1145 0x194265eca1b1977) (w 0x33c4774cbf8c5e 0x23be34f8890819f 0x48a660c6951155 0x171c45140438086))) (q (q (w 0x1940914cc38a8a 0x5ec0bc8a7c998b 0x331e3ce854494fb 0x15740be81791985) (w 0x228c6578b549987 0x5644274b55913a 0x1ac443f4caf90fe 0x2d5445388a302e2)) (q (w 0x32e432d88a696ab 0x32e462b88a69993 0x3164395887e9997 0x332465c88a7113a) (w 0x21ec5aa880105a6 0x3cc157472b997a 0x22241af8b2a913b 0x2fd42f684390a56)))) (q (q (q (w 0x1e643cf89b90d92 0x18fc539838d0942 0x221444a8899111a 0x16642ca858f142a) (w 0x332c664872b10e6 0x2d544008cb9114e 0x21ec0be817702f2 0x13d4653472b997a)) (q (w 0x2cae0bc86431132 0x2cac32a84f51955 0x2d562ca865a9657 0x21ec0798b2b112a) (w 0x1cac44884ab197a 0x316650a888c8957 0x279444244ab8956 0x14c50844ab8956))) (q (q (w 0x1d5456283b91112 0xe3421380e30f3e 0x228c24c8b2b14e6 0x163c44288951132) (w 0x5e42ae85990b2a 0x2854446872b1122 0x109e32d84ab1002 0x2262255c1a715b1)) (q (w 0x22142c68a119986 0x1c243ce81ed00d6 0xb4c07982af0e62 0x21cc0bb817b02f2) (w 0x190432d855d084e 0x53a595ccbd10f6 0x1f7407b84f7011e 0xc8c0ac816d109e))))))) (q (q (q (q (q (q (w 0x32f443d8315069a 0x23e129872b1122 0x23c43f825f1145 0x1c2437981ed156e) (w 0x5dc0bc87310e66 0x196c2ae842710e6 0x21fa047cb2b1002 0x3dc4278a7d02b2)) (q (w 0x5e4047825f855e 0x32f443d864102f6 0x213a047cb2b1002 0xb3c43f81590662) (w 0x21cc65e887b011e 0x29f65958801084e 0x32ae2c989d30cad 0x2214659821b1131))) (q (q (w 0xacc398879d1956 0x56442780f714fa 0x23c167887f062a 0x5e43208b2b1002) (w 0x21cc65e887b02f6 0x23e32d855d084e 0x23c3958bdd1121 0x229c39588ee811f)) (q (w 0x32f464f408f811e 0xe061ff83808567 0x109e04786991155 0x195c3218a110cb5) (w 0x288c44c472b94be 0x1e2c2948a710aba 0x5dc31085b30e56 0x574427472b82fa)))) (q (q (q (w 0xabc65b80f70fba 0x32cc3d087350e1a 0x21cc44c88850076 0x5e42ca85870b26) (w 0x196c2ae82b302f6 0x32f443d8a15111a 0x213c3958894909f 0xace159808f1156)) (q (w 0x1cae3ab876f17e9 0x21fa159c2b31145 0x23c45582b30d36 0xacc21388908567) (w 0x5f40bc8b368567 0x229c0478cc0884f 0xc24641408f8566 0x213e1fd85368567))) (q (q (w 0x223632184271131 0x5ec0bc82cb1139 0xa4a448c08f10ee 0xbe452e489d85f2) (w 0x284617c834c91df 0x161c4428cb51129 0x1e2c21388990b1a 0x19743ab87ad0f32)) (q (w 0x21dc315817d02f6 0x20a2213c55d011e 0x12f405d86810632 0x1e4c3b48aad08b6) (w 0x21dc3158cb506ca 0x1a3c5504a7d811e 0x1cd43ab86c917da 0xb243d087990f3e))))) (q (q (q (q (w 0x2264439838d1966 0x29f444a85870b2a 0x109c2ae817d02f6 0x23c43b862b1146) (w 0x32a445584391976 0xc8c1298a10884f 0x1ca45f68ab7051a 0x5dc0bd87350e1a)) (q (w 0x284604788770592 0x226450887a11985 0x22142cc858d10e6 0x21dc315855d084e) (w 0x32ec32d8cbb011e 0x29f66508884884f 0x1e8439a8a111945 0x15744518873111a))) (q (q (w 0x5e432b865b13ca 0x1a02508c08f10ee 0x284443d4b2b89ca 0x18ac24988851436) (w 0x284665d808f10ee 0x109e50884271959 0x32ec2138a1b10f5 0x20a62748828884f)) (q (w 0x284632d859314f9 0x2bc17c88290d09 0x14a4148828d0b62 0x19fc052889c9053) (w 0x14a41af85b108ce 0x1e6439489b90a56 0x181c44686290f42 0x195c44a88a30c06)))) (q (q (q (w 0x5ec16488730b2a 0x23c43b817d02ee 0x30f432b488d8aba 0xa4429580a506be) (w 0x1e843cc87291372 0x225444c862914e6 0x16642ca858f110a 0x5f40bb817b02f2)) (q (w 0x22342ae808f10ee 0x222432d8a1b10f6 0x227665488ab084e 0xa3407b8345195d) (w 0x1ca45f682af156e 0x5ec0bc87350e1a 0x1574047887702ee 0x196c50d887b111a))) (q (q (w 0x22744398ca91156 0x97a1a2c4271112 0x29414887210d9e 0x14ac1af8c7508ce) (w 0x5ec0bc83450f2a 0x2224446817d02ee 0x22ac50d887b084e 0x18a432d855d1952)) (q (w 0x20a20bcc08f10ee 0x22443968a391372 0x5ec31481791002 0x23c43b817d02ee) (w 0x21ec2138889111a 0x157465488ab1436 0x5b43ee408f8cb6 0x1c344488cb71002)))))) (q (q (q (q (q (w 0x21fc65987a10e6a 0x28444518899110a 0x23c44a85870b26 0x21ec446889d10e6) (w 0x22ac32d855d1436 0x32ec21388891952 0x5de51f8458811f 0x23e62c8639011d)) (q (w 0x228c047869d114d 0x5e63178c94811f 0xd720bdc44516c1 0x1114622417d86aa) (w 0xd162b0863084bf 0x31aa1aec63318d9 0xfe41fb44278c36 0xfe63268a1887ef))) (q (q (w 0x2982318c0ab0d7d 0x18a429646bf8ad6 0x1f761698aec8a5b 0x31f2400c64117e9) (w 0x124c3e348298596 0x8a600382288f8f 0x2d92439c62b141d 0x189c1f548778afa)) (q (w 0x21ee3198be687d7 0x2c7a42ec49310b9 0x190464e487f8c7a 0x1f2e31487ca910b) (w 0x31fa152c63f0549 0x2407048898c82 0x18142ac40df81be 0x9f463b40e18aaa)))) (q (q (q (w 0x15662b28bb48aab 0x2f02337c6370cdd 0x189c3e3488d8892 0x8a603982288f8f) (w 0xfaa43bc4a710ed 0x125443d43eb87da 0x232c0398a3a90f7 0x1b9604b86e49123)) (q (w 0xf4a44ac19b1731 0x204244cc4bf098e 0x116a034c12900d2 0x21cc3dc4129984a) (w 0x226a44ecc9505c2 0x226e30f8c9505c2 0xba404980411509 0x7a4148828d047a))) (q (q (w 0x1c343948a91055e 0x6ec31f826d0e6a 0x87c14648a3811e 0x1c3439488a303d2) (w 0x7a210fc1bb04da 0x159411f82430d7a 0x8fe2ac81bb0c7e 0x9402080930d81)) (q (w 0x1b3c148852b055e 0x1c1c3828a391372 0xa84406826d0c52 0x15940c7863f0a2e) (w 0xa42012c08f0376 0x9b4394821f003a 0x1d6210fc2a1101a 0x1b041b78661087a))))) (q (q (q (q (w 0xebc1f985db1712 0x14ac294889f0042 0x7a401f821f0f2a 0x1d1c3d1802503da) (w 0x203431487170db2 0x15942a3840b0542 0x8fc28b863f0376 0x15642d1818f04da)) (q (w 0x110c3ac4025811e 0x24cc3ac423f8cd2 0x281c39f866306de 0x90e04783f30eb6) (w 0x1d6435a843b125d 0x941218669047e 0xebc1f985db0442 0x87c3ca852b0a52))) (q (q (w 0x102c150880d0c52 0xfc0f485590b46 0x6ec2b2854703da 0x87e04785170c7e) (w 0x1d0211fc17d0f59 0x28fc1454243811e 0x19fc25e82f908b2 0x55c09b436f8cfa)) (q (w 0x8c40d681470012 0x51e3078a48826f 0x28c2118c4e51065 0x14aa1f9c66b09b6) (w 0x297c3a98791190e 0x10e455687630ece 0x102e31385170926 0x3182221c3ff0d09)))) (q (q (q (w 0x181c3048b3d0b92 0x222226dc0d30cae 0x11e22e4c6cf137e 0xe34250844101d2) (w 0x30ec29545db8c7a 0x26ca331c6290522 0x242334c11d139a 0xbac15546bd81e6)) (q (w 0x14cc1c142ab85d2 0x34c59e8c4d0072 0x203c038835a8073 0xba60bf8615005e) (w 0x145c175c38d0a85 0x150e079811e8a67 0x1a544d446d985ae 0x26243a5473f8d3a))) (q (q (w 0x1d1e01e81c28e83 0x11cc07483911505 0x11e23a5c08f181e 0x149a3acc63d071a) (w 0x17ec2f683630b6a 0x1e8e06c8bd68b6b 0x9d607a8275055d 0x23c35a86df017d)) (q (w 0x87610e8198817f 0x3cc21385c90f6d 0xd7216ac2d50946 0x12e2213c923162a) (w 0x4440fd8ac30396 0x1b140ac834b07ca 0x1c0058bf7024a 0xc5413c860900ea)))))))) (q (q (q (q (q (q (q (w 0x34c0d0829f0626 0x1d6469861513b2 0xf8c1ab84ed08d1 0x1abc4d444b987ae) (w 0x15e44a844ed8d2a 0x12e2357c9091316 0xba60bf80d305d2 0x1b7e319863511e9)) (q (w 0x1b7c481864112e5 0x222634a89808dbf 0x260a44fc1c903f5 0x223418a89e51112) (w 0x34c13e85550532 0x279430380388aab 0xd2c10081fb0cae 0x1f1451280389113))) (q (q (w 0xa6414f86090c2a 0x13453289811112 0x1ebc038812501fe 0x34c4be81590aaa) (w 0x2ddc4d3403980ea 0x119c1c18a250b86 0x183c30a819b189a 0x306414c829f0c12)) (q (w 0x222450e446781a6 0x119c18a81f503ee 0xba20fac0750072 0xc5403a820118b6) (w 0x22320fbc1a30626 0x68c10081f700f2 0xeac12640798696 0x3ec0e586c507be)))) (q (q (q (w 0x28ec10c8449111a 0x5b4026865b1342 0x7d403c81f3024a 0xc44069817f0346) (w 0x119c1898309062a 0x227c10c407980ea 0x12e41f28071141a 0x60c30a827d0d8a)) (q (w 0xc2418980790536 0x34c2338311062a 0x1a7c01c407180ea 0x5c3d9403980e2) (w 0x1c63fa8013001a 0x1ca403ac9b90f95 0x2dc64a87c10f72 0x122203cc2df0952))) (q (q (w 0x892069c0470096 0xaa207dc6490736 0xe520b6c33101ee 0x13f450941838e9a) (w 0x19f20f9c08f09f2 0x1e3a0fac8830b7e 0x23c03f41f7811e 0x89604787e680ff)) (q (w 0x1ad20dbc08f036d 0x23c002424d811e 0xb7e04786b8800b 0xc7a174c08f1265) (w 0x23c35d4309811e 0xc7e04786c08623 0x21a1d5c08f0e2d 0x23c38c4087811e))))) (q (q (q (q (w 0x12e6047871288cf 0x22da106c08f0419 0x23c5094555811e 0x98e04782628d6b) (w 0x39a053c08f014d 0x23c60d40e7811e 0x163c2ca8984811f 0xb6616c809a8d73)) (q (w 0x10418f87030385 0x2cc44ca40938126 0x154a0e1c58f0b32 0x1aee28d81cf0b16) (w 0x1b064b4818f1179 0x19b416081c70431 0x1b52362c6030c1e 0xa243cc4713849a))) (q (q (w 0x18f428b853306ca 0x1c5e28b8c288513 0x1c6632080f30cd1 0x1e3e35286a712fd) (w 0x5c00680130f5d 0xc241e947af92fa 0x1f9e2fe85448f8b 0x113432681030915)) (q (w 0xff61fe84428feb 0x7f2221c18f0521 0x250a017c201005e 0x23c446a885f0dd6) (w 0x22365c0809a9113 0x227e25784a712c5 0x20ea451c62f1135 0x154a453c0b7015e)))) (q (q (q (w 0x22ae30986090b22 0x149a45bc1811575 0x125c4d944ef89de 0x2426076866891a7) (w 0xaec15f81c71531 0xc0461749238c8e 0xd843e243018c56 0x24ce3258c4a925f)) (q (w 0x3461bc80d108d5 0xde4235802d0791 0xb2c07982ac805b 0x2ac24e6c26d0c82) (w 0x1f043dc872913fa 0x19fa503c18f197e 0xe52507c5a90b5e 0x2423a1c75b0e86))) (q (q (w 0x1a744d04a11897a 0x284e0dd8a909343 0x2b6a50cc6a30f5d 0x6ec5e24a318376) (w 0x292655389a4947f 0x2be2530caa9023d 0x26844ce4a7d8c8a 0x2a0e2c9865a9343)) (q (w 0x297c14785fd05d5 0x11643b587630e52 0x18ac21c84930176 0x137c541895f129e) (w 0x19f425e8a0f05f2 0x2862175c5af0b52 0x2a161f283e107b6 0x9216ac1bb05a9)))))) (q (q (q (q (q (w 0x284c1468329044e 0x1b3c51c863704da 0x26e4294870514be 0x159428b818f0e0e) (w 0xaf460982be8e0b 0x2a9e58585289533 0x8544d281d3141d 0x8563748bf883a7)) (q (w 0x1c140f44ab78e4e 0x267401d8a189577 0x231c1f083db07ca 0x3cc23a43db8b1e) (w 0x60e184818287c3 0x2b9a1f2c1b10d6d 0x192c2ad82c5070e 0xabc2ff8800858b))) (q (q (w 0x14e464485369433 0x2b9e01d809a95b7 0x26601b809906b1 0x2fc26184cd0eb5) (w 0x163c51140bf8622 0x2c2e2228c3695db 0x2c5626f844517ed 0x2c7e1a284710551)) (q (w 0x246648c86a51339 0x6ec0c786291575 0x1c4c0374abb8aca 0x6ec58f82d480df) (w 0x1edc52f87c10e6a 0x2b142ec853285ab 0x2c7e30482968e27 0x2d3a028c051074d)))) (q (q (q (w 0x26723cbca970f2e 0x5c44be4a978d46 0xbac5424b37952e 0x196c2ae899d0b8e) (w 0x125c21c817685d7 0x137c057895f051e 0x2a5c59b897d103e 0x9b417589890c52)) (q (w 0x191c32288ff12de 0x86c4c986570c5a 0xbe425e884711c6 0x283c33e8319062a) (w 0x5de52485a90b5e 0x2172175c38d0cdd 0x196a40fc1bb01e6 0x23fa1edc17707b6))) (q (q (w 0x74c47182c91436 0x124c1444847918e 0x25bc4af85c70872 0x19f44718a1509be) (w 0x16a42d789a503a6 0xf6c4c981770aba 0x253c2ca8989133a 0x2a5c4be865b0b32)) (q (w 0x211c0e9c99d0d2e 0x2b9c4be86a902ee 0x5de4ce817703a6 0x24620e9ca5f0d7d) (w 0x18a4146417782ee 0x39c25c4289831e 0xa3601a81aa81cf 0x8021edc4f507c1))))) (q (q (q (q (w 0x2eca1f0c1b100a6 0x47a2d4c3650982 0x14aa2d7c0e90152 0xd120c8c19106da) (w 0x1d6a1a2c1bd0726 0x211e18884f909fa 0x227242ec4fd07a5 0x1ac1dd489d816e)) (q (w 0x5de0bb89a0918f 0x238e07480f10611 0x28621b1c3630769 0xf6079803f007a) (w 0x2bfa47fc4e51861 0x5641a040d781ae 0x15c078811e9233 0x257e02281ee929f))) (q (q (w 0x1152177c2ef0e3d 0x1eb238fc36b173a 0x82e2d3820b0db6 0x1d6c3a583910819) (w 0x10e400283110416 0x1342206ca5f137e 0x217236dc7150f02 0x15c4af471591c6)) (q (w 0x1d2e471830908f2 0x29a105c5a50415 0xe3c1f583ef0962 0x10e443b8365155a) (w 0x1d543dc89b913fa 0x29e20480b50f7e 0x1d341e985a90729 0x168c3e245a98612)))) (q (q (q (w 0x1d360dd855904ea 0x1d240f28b8d0e1d 0x1d340c1839504ea 0xfc41b2836d007a) (w 0x116422d86d9096a 0x1f0455487350c3a 0x297c3dc89b913fa 0x10e440084091256)) (q (w 0x26fc07988d3092a 0xf6319835d0f6e 0x29c1f583ef0b51 0x27f40c1887706ca) (w 0x1efc3aa87b91372 0x29e05480b50812 0x20c44198b9116bd 0x16a6173812287d7))) (q (q (w 0xfac28f831d1465 0x16741e543eb8a3e 0x260c3fd8b830862 0x16a4029806507d6) (w 0x12fc26184c106be 0x193c22c845b097a 0x1f0455486a10a3e 0x18cc239853f070e)) (q (w 0x1ee44fe87b7137e 0x10e424a82e706ba 0xc5464543cb8c3a 0x14ac54687ac87d7) (w 0x26e43db84530966 0x9da2d4c0a50f72 0x1eb2177c5f905de 0xfac2d482ef0cca))))))) (q (q (q (q (q (q (w 0x10e431982850c3a 0x21322d4c35d0f6e 0x17e648f887102aa 0x130433082ef0f59) (w 0xf2c05885a90bf2 0x64438f831f081a 0x10e4319861d0a2e 0x1edc3508285092a)) (q (w 0xd743dc89b913fa 0x109c07680f101d2 0xc5451942ef85ce 0x16a634e891b0797) (w 0x1b66325833b0585 0x12f4350851f0b51 0x18743dc89fd08b2 0xb9c1ae8439092a))) (q (q (w 0x247c36c88708b53 0x1b6634a8999120a 0x3b407186a10b52 0x16a617782e7084e) (w 0x7b40f8823b0389 0x8ee1f5829e838b 0x61c05880a50d42 0x2d416f86ff038a)) (q (w 0xbbc2d4811501d2 0x1f04386842701e2 0xbbc36c82e706ba 0x1a8421380e301da) (w 0xd406e42ef85ce 0x13422d4cb931732 0x3a465246d98d2a 0xa1431984b5081a)))) (q (q (q (w 0x1edc52f834505de 0x26e428b871f0322 0xb9c1ae87b913fa 0x1d3630e8439092a) (w 0x10323fdc06503e1 0x1c7c3a680a909f2 0x187428b83450322 0xa1424a84390c66)) (q (w 0x297c3dc89b913fa 0xbbc173835d0f6e 0x32944718898868b 0x187422c863309e6) (w 0x1ee44fe8439092a 0x15c08f44f386ba 0xe523a6c8e30612 0x1d343a484790006))) (q (q (w 0x13f41e9870f11c6 0x2aa431989170007 0x12d43db89bf0f82 0x187422c845b07e2) (w 0x1ee44fe8439092a 0x2e621cac2e706ba 0xc5c688fd030e 0x1f045548633072a)) (q (w 0x12d43db89bf1372 0xdb41b2845907e2 0x1ee44fe843908b6 0x187424a82e706ba) (w 0xc34a89a2872b 0xfc41b2836d072a 0x187422c845b096a 0x2aa424a84390c66))))) (q (q (q (q (w 0x26fc3dc89fd0f82 0xe173835d0f6e 0x15c23c804503d9 0x4540e2404581e2) (w 0x29c16f84790dfe 0x1f043868439008a 0x2a405a87b7137e 0x29411d8b4c822b)) (q (w 0xc08a81870162 0xd7417783450d42 0x1874319849505ce 0x61c34a8b9a8477) (w 0xc0588115014a 0x18cc24a82e706ba 0xbbc1a2823b0c3a 0x20d414f40038d42))) (q (q (w 0x14ac05280b1030e 0xd3c1aa890708b6 0x156208ac9b913fa 0x234c52f82d50d22) (w 0xd743db89bf01e6 0x7ca11dc2e70c66 0x7bc0c5823d0e3e 0x11415485fd04e6)) (q (w 0x29c0dc888500ae 0x1c3439a861d0476 0x1ee44dc89fd0f82 0x125421c8801007a) (w 0x1edc4df80f311a6 0x15e31982e706ba 0x168c2ac87dd014d 0x200401e88d300ae)))) (q (q (q (w 0x297c08a800301e6 0x1ee43db8aa9137e 0x1874173835d0f82 0x1a8424a84390c66) (w 0x130451388cc8007 0x116c25e836d081a 0x22d4142843908b2 0x145c30180f101d2)) (q (w 0xcec161864b1186 0x22c407180ed10a6 0x2c46008b8a807b 0x145c38f803d014a) (w 0xcec161864b1186 0x109c07180ed10a6 0x125421c86330c3a 0x26e44fe86a11166))) (q (q (w 0x26c1ae87b70f72 0x20b201ec0031162 0xf2c466861902d6 0x12f41b684f3117e) (w 0x10e430e845908b6 0x231445a851f092a 0x26c1ae87b913fa 0xf435080031166)) (q (w 0x29e0b58b0080af 0xf402b80b1105a 0xc35088b308da 0x20b423680a6807b) (w 0x1f0455489cb0162 0x1edc4df80f311a6 0xf4319809b06ba 0xe35080031166)))))) (q (q (q (q (w 0x1eb40cc820704ed 0x1bfc37d84b3038a 0x5f40358389011e 0x238c12182df063e) (w 0xd4407880e901e6 0x82c1f889bf08e6 0x3c407480f3000a 0xf64df847306a2)) (q (w 0x90a02bc6a114cd 0x1f04554838d171e 0xd4421380f101d2 0x1edc4df863308e6) (w 0x187422c845b07e2 0x1ee44fe8439092a 0xf2047c2e706ba 0x2aa4142808f171e))) (q (q (w 0x18cc21387c10e1a 0x187422c845b0f6e 0x1ee44fe8439092a 0x17e201ec2e706ba) (w 0x554418408f8d2a 0x23c053cb9310ae 0xd0c01e80a50162 0x109c07980ed00ae)) (q (w 0xf4a01ec2e70006 0x90c1058b9f080e 0x3cc1a788e3000a 0x2e3c047c47101d2) (w 0x1edc00182850c66 0xf425a87bf0eaa 0xfc43e08aa9129e 0x125430e845908b6)))) (q (q (q (w 0xd743dc89fd0872 0x18cc30e8ca505ce 0x20ca08ac2e7092a 0x1a8442c891102ae) (w 0xf427a80ed0317 0x21920f9c1150162 0x17e211dc15502d6 0x1a54053c343014e)) (q (w 0x3cc05880a503e6 0x1120f9c11501da 0x1bf43a58309043a 0x140cc8044843b) (w 0x26fc104820b0df2 0x454058818a800b 0x62c27a803c8317 0x29a0c5c03d0a02))) (q (q (w 0x87400283d30996 0x12c421c8285137e 0x6663c186d8800b 0x1c344428a8d0089) (w 0x1163db89bf0f82 0xaa415786910fcd 0x11602281830376 0x140cc84cb1722)) (q (w 0x10242588a5f0e6a 0x187460e821d08f2 0x1f0438687b7137e 0x125414282e706ba) (w 0x2c6330872 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,448185073570311969668955021337),(2,5328758209405405020082446387717803555549559878017186640046793887678873604),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,732891937394475107831146151941),(18,7261357684282907819923501408944169),(20,124521868339641412000743429),(21,792726454290980997),(22,8117526773515532419205),(23,1044931881915957381),(24,1044949476249747589),(28,8265100717857529208985),(29,15099961385),(30,3671532122687995624002882143330329),(32,108203214755541699262603271),(33,13909241379132213985288),(34,46878149008051619881358323736595730295607348911377603861373033638725529456378352521854980),(36,12138353931013465473032),(39,1108007568553951367),(40,1035941177416278183),(43,1572985),(52,900803498021822473),(55,178283313818643190094904737796),(56,981897982155816976),(58,8458527408431780868292013197697044),(60,2454463748535957978315108068433945),(63,3166850113202627131669033295454382120826470417),(66,16711999689),(67,389300641935232441916208542080267184160785),(71,11402790371259574782052797678131376636837948560358489948922428479445712900),(72,287233222348656069942127542292),(73,32702415020820246538968495897277609186466591842308),(74,130869245464505973024653331),(76,7342691439533838475398),(77,11274756136),(80,100067639189659),(83,58337349184361458733137948),(95,144295177574126863061208438789530416365572),(102,1139527817807241369),(103,824258248953766021),(104,990909029500002437),(105,122060220211335),(107,1031445275242373253),(111,954862087519273109),(112,1071984270166769830),(115,2150098843603716468584700197396484),(119,767558489956262898957153460249),(125,1040455223679312073),(128,15643230826159879274527),(130,2231322579063310946018978504687638),(131,1013428127148531847),(136,963870386419851397),(138,3671532122687995592476582287187988),(148,4650168178185767948605416452004964240816775205),(155,310374907631947240924395466014091417723028),(157,19608161693956502602547372067463077910),(161,102265185853589),(163,1139548706582012052),(182,11437373169657520111647),(187,235),(188,13872496536165005303833),(189,1139534415213011092),(190,224307217989731),(194,5132058759699407531524040141357188),(197,3894670828974691033359844485963801),(200,881448370657337264749968433157),(203,10773348923201055662084),(204,123314898145154711090200604),(210,1121523316177813670),(213,810742502202318980),(214,1026915284316102788),(215,1026919682631049348),(218,732891937394506637977682247687),(219,2150190453584585897409895756611588),(225,9187528005079620517959),(226,49187399129987718734583325122975825926),(230,63777589254200074196631684),(233,15237519568273609777193),(236,16912908340),(237,609136625549358428175966994566),(238,2109588500407897883211960756109320),(239,1035923583082487942),(241,19275996696640531701773557191911440404),(245,5050896929399812685400708760256543),(249,3671532122687995592476582287187991),(250,1139548159443828909),(251,2150128559605231334346751075393563),(262,1806001728584532012),(265,74960337616136971368841336),(266,129660541032856670005567510),(269,2040039),(270,20540773553589399870352129573728727136860286616572341489123332),(271,487333532955966191557898434356806246760452),(274,3434472669205577010997255577311419464090288134),(276,8523422693281852891271),(280,9335065932722111774748),(285,106113408958494),(287,8377645362256788207715756328763442),(288,59488916131983744046680402108340305926),(289,247610980104290664207699984388),(290,2352987321590326626471749871632392),(291,102762421323924269040902169),(293,1107986125795221654),(294,1751936540138848260),(302,105556404936721),(303,1121518367436087446),(305,277330607695589446404865884176),(314,93696104843579114092019731),(321,19275915527383199544317861489042161672),(324,93091014622876103306788905),(325,11363464596172608667668),(326,810742502202318997),(330,16712007863),(334,9335043396581295685780),(338,8376892688969619483514553105850423),(340,11437260579666835849238),(341,93696104726487173115076646),(344,6715326459403781218327),(345,1031430430090764457),(348,1013415479542808606),(349,104465886920854),(353,1107989974220185750),(354,465545827166514644037136952800634645184599),(364,92363339276341),(367,1769950938648330244),(370,2150183033198643116711202311913476),(372,262468981064678267941168398340),(373,13208377720165559361609),(377,124523196739434889154707464),(378,16040648878),(384,93090424349583742737989661),(388,1842008532686258180),(390,9335106447525834768546),(391,9335106447525364908189),(392,1787965337157812228),(397,139100369068205),(399,1823994134176776196),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,13872496536164938457144),(433,812120101569158104334538973254),(439,344407298485793898796376122307242885414932),(440,11953940561512800755716),(441,990909030104408265),(448,1067469673342738564),(449,1026932878649892996),(450,1026937276964839556),(453,108203214796074095909396553),(466,963883583378350214),(467,1035941177416278150),(468,109959283810345),(469,1819512527466643500),(482,2352977417163207235205940981710856),(485,9335079442971306139816),(486,2393611563733162676467502080507924),(489,15053020595190753755202),(491,923326993851793540),(493,103366736641765694752874521),(494,932334193106534532),(496,1044931881914916873),(497,986377388634980484),(498,11437733457627709693977),(499,119860593524899),(501,1139514621720789020),(503,13134604256868827963460),(505,139102919237789),(507,139102516814029),(508,968374537145360519),(510,139101979844796),(517,2109625644956638050465994297081897),(528,12080619572),(531,36573843389496063554945046),(538,15436906723),(545,762606126775057607192803090452),(555,12544200349672429617172),(559,1072132547803592818863674662937),(560,1117016415599001628),(563,1842030525603495980),(570,12617996333166656798742),(573,10367493556174091501590),(576,13429788193594314162220),(580,122060220711062),(583,1013428127551529110),(597,9335097462319832539309),(602,102762974739760578751537172),(603,126035018123768025208995866),(604,1783483730447679532),(615,1139540463198052540),(617,9335043399330074755220),(621,9187528004530670469273),(630,16912425057),(631,19275996696640531701773550594036367368),(639,122407650373614628820762655),(649,9150125545298156249152),(652,756685010740740136),(654,959382182505652371),(662,107598382910851808959569961),(665,886400735498763035597402202185),(666,626466879183569571970475663508),(673,693273021577830176428195479560),(678,136905171460325),(679,10201538584),(682,65969876167093161339265914265216925700),(697,1026913082138239016),(724,626461740068109465145184551058),(725,11363577188362450542617),(726,103366241173637),(727,693273021577960781367145029640),(730,107598567378292547061915721),(732,107599010100150317097787465),(733,11363739315200122454036),(737,130307430383788),(738,76170960756909156876255428),(740,1022566885453503851782761398294),(745,16040902862),(746,16040706225),(749,12618036865012607426579),(755,17282053251296826546188019068156821526),(756,11437508280944943357974),(760,19275672138467954986326441731159171092),(762,945894392933638166542572634174),(768,129359564235807841105625138),(792,124824616379946375282081811),(817,2109620692288900960889202582781972),(820,2393557092557860909344880322592788),(823,1612350795918647366),(826,103367511405016791560478742),(855,125357748330601),(858,262470492037476332793191841836),(859,11437233557518174904345),(860,1121524411662123108),(861,9076870067985376010409),(862,2353014557480190524965911041089556),(863,13208377720165559099433),(864,8412679160296561352741),(865,107598678076773038304157764),(866,626473528607483716876891340950),(867,126033542186047456325828627),(868,3514711),(869,2474746158744072567562368006471718),(870,2089320948503085798942478038278166),(871,3383607),(872,13422796872),(873,124825944559043676800860182),(875,3350799),(877,2515281263158786803703400460992540),(878,14352044320389790793794),(879,136353804632183),(882,1108003719121903763),(884,3514649),(885,3247009793181334364185),(886,3416349),(888,609138741206458775315808665769),(889,3514655),(890,3547423),(896,3252519),(898,735371445984768881072695320617),(900,3481897),(901,118210789040275),(902,3547433),(904,14362320982),(905,32704756618123566560166246141011056930231182499910),(906,2150170653798582304298478604574724),(907,19275915564526236647572706930163220500),(908,232759326963799319106684133396),(909,11437512782895303286822),(910,126455917699124),(913,2531609),(916,3547445),(917,166077403523357974550123977616926748065817),(919,3449143),(922,3547447),(926,80273342496875),(927,2064505),(928,1026940575633997924),(929,2150187984958800258232302042628102),(930,3285317),(931,10846928735012546469897),(934,556748477047575264919157388119639979081732),(937,3481929),(938,3514697),(939,126035018231867610875183154),(940,103366958002694580072947734),(941,14610298737421724516418),(942,900800198816596040),(943,954843394345042004),(944,864771401797632064),(946,2941269),(948,3514709),(950,16644571256),(952,136354542592120),(954,16912769137),(956,1134987379439861884),(957,80273342496880),(962,963850593599782998),(963,819735405523927094),(964,1035908187637710950),(966,1013416029231235096),(967,1835073),(968,3481957),(971,19608344260406572546786495825784938534),(973,3137895),(974,3481959),(977,7859209291242790887558),(979,684627416702812184),(980,10201079832),(981,16711999717),(982,124826092412252981700476978),(983,1008926177124515936),(984,810728206269186100),(985,657604719426961424),(986,8634116662475879710870),(989,626473528607483721824894992534),(993,3579060210201176481821),(994,262470492037476332790507159556),(995,31133566489239492302766102),(996,74961592138865116760277112),(997,7221300422609028972431230869250068),(999,17282012686477014263275389263913598984),(1004,9297978755151536250903),(1007,1026930674324283433),(1018,122060220588179),(1021,732891937394506634678811959313),(1024,103366404595866019574505497),(1030,1491011),(1031,8412530547011919970441),(1039,279805581928467333758104969241),(1044,10330568541177865740313),(1045,1117012568181407864),(1051,8560329705973257527465),(1059,262472003526792244403747471364),(1063,8560320698774741164228),(1064,711649014467035166),(1070,123314344738327250707513410),(1081,1032468592268291441402105470996),(1084,103669742742809814099181590),(1085,36573474445607390108893204),(1087,1022571721747150195846537592854),(1089,1139548159980830924),(1091,1139536065151541396),(1092,524947029663407545646492221465),(1094,1116991674909917241),(1096,74960817064825511073480744),(1098,9334921796642577686697),(1101,2454463747326441678224943078383636),(1102,2454463747326441790823180771172377),(1103,1117009261793714201),(1104,8486403092793753395252),(1105,299612924825269208975067521044),(1107,954848886466486293),(1109,8781690621112601616550),(1115,8634116660276118233255),(1123,812120101089506725772176728089),(1129,103367511432038389324652566),(1137,15089828501747556081668),(1142,1031445275377049801),(1143,139102985756733),(1151,1139540463197888669),(1156,2393557092557860909344880725270548),(1164,7121303502247511310489),(1168,1108007568822427798),(1169,616564868735153834017265303702),(1170,126451958227045),(1172,125356406153333),(1173,67),(1174,139104999022653),(1175,17614096571487847391846150224063021060),(1176,125732749883475806565105720),(1177,1040432131183288470),(1178,59157542118928731860879054290394054676),(1180,227807566732794260516570824712),(1182,102762421305909871135719444),(1184,130307430523045),(1191,693273021577830168731614085127),(1238,103366958043230825345597513),(1239,1035927977974374454),(1240,846776247090651269),(1241,103367511432038939215175702),(1242,9150431835156351197269),(1243,69823140833611887920095368),(1244,3416421),(1245,232759326963731765110260285448),(1246,1040442026653720711),(1247,3383639),(1248,1335421),(1249,2547993),(1250,2393542229418227824044283816755220),(1251,292180448775607012665684336662),(1252,28317776298905680239081928889019472716925268705284),(1253,84628017489329626034675732),(1254,11437373172956055117849),(1255,84931392682915844300881942),(1256,12617996333166656643094),(1257,1139546510713127093),(1258,102762974726247580644745236),(1259,103366367693365725098336287),(1260,959382182841196677),(1261,762606125262424593148619759641),(1262,9076811512392852299974),(1263,139104798736604),(1264,1134975282261262366),(1265,108203214782563847118823494),(1266,16711753897),(1267,810713908456620072),(1268,2810197),(1269,1116958684728524830),(1270,106113140523038),(1271,103669669072943054303297556),(1272,36573474423088291454156820),(1273,2941271),(1274,2548021),(1275,1121496374115369014),(1276,819721107711377448),(1277,13245041498890371907606),(1278,3416405),(1279,8597047495454515265576),(1280,8596867351469420511256),(1281,11363577185613537116185),(1282,1040449725517078678),(1283,164715941505293788072680647035595744682004),(1284,869281599769002012),(1285,135802303979668),(1286,8633945523490613698722),(1288,547204560013328044837371559956),(1289,767558491468922935149192454185),(1290,2040023),(1291,136902620135496),(1293,2039991),(1294,138555109081185),(1295,103366241001619),(1296,10201341976),(1297,16712007911),(1298,136905708085417),(1299,1139548159443738805),(1300,139104998891581),(1301,16712007895),(1302,76473192157747075364536482),(1303,855784545856962695),(1304,767553956484439344097144332313),(1305,9335079442970970595496),(1306,1139527817807241364),(1307,1044947826982305928),(1308,3416373),(1309,1116972980930379896),(1310,84931318742799567664070676),(1311,2089306085363452767678477977698312),(1312,19275591001400993670928681107156402196),(1313,1785062519713513864012229450694676),(1314,2924885),(1315,19275915559573569796066474858350149652),(1317,855784546259771542),(1318,810732052009189428),(1319,1013427574170894400),(1320,963854439339966528),(1321,1008892638462214208),(1322,86321931223104),(1323,1139547610291904693),(1324,86321931223070),(1325,127554691555464),(1326,139102986403949),(1327,3383655),(1328,130869466852455905547681800),(1329,1139534415481462938),(1330,15033376864),(1331,12885893184),(1332,16643981377),(1333,1130538760830238870),(1334,13422362689),(1335,11274821672),(1336,107598678099293235598630948),(1337,13208332683068834390054),(1338,1139548159779184797),(1339,26598434314576969620201480),(1340,139104798605500),(1341,36572293687334791498874900),(1342,136904567349449),(1343,106115489980583),(1344,2474746158743703565119202219507734),(1345,16711983305),(1347,93091568025198314727579684),(1348,9335115476717939490980),(1349,12618009843965539008582),(1351,9335097462319832735908),(1352,93696104730989123407880230),(1353,1396151622304178214),(1354,15436062822),(1356,74357424264358147099312296),(1357,9335160511064878760114),(1358,102762273731957281459183645),(1359,8412616123095850721344),(1360,103366625961301253502320695),(1361,1026920778988101686),(1362,103669742715787666243502102),(1363,19275996696640531701629421660118761508),(1364,3547417),(1365,15975276715387683766280),(1366,102762421323925919114084425),(1367,810733700538114069),(1368,56498437090246746967971529794016018452),(1369,84628054252205135909535761),(1370,8412616116498780954676),(1371,93392766444417794764382230),(1372,103366375415972),(1373,31133566349611409837785129),(1374,12618036865012607475737),(1375,1031427681043259565),(1376,125351372595241),(1377,8633945525140149616802),(1378,812122821652252239999162458182),(1379,15301845092),(1380,13422567496),(1381,103366375415941),(1382,99517749108884),(1383,93090424309049696622772249),(1384,2231322579062941979623303044972566),(1385,1139514621721182236),(1386,138001327235220),(1387,756683907134595081),(1388,9335097462319832473764),(1389,71335183677961894102401192),(1390,2793753),(1391,2109588493153420497722158551826440),(1392,26297272838393479106338836),(1393,1785067471473744751977227037753366),(1394,138551351017569),(1395,15100870713),(1396,2352987321590326626488792503205908),(1397,6896645719727638112269359454502980),(1398,16711999657),(1399,864791195288018969),(1400,12080390196),(1401,14362091606),(1402,12885696576),(1403,84931318724783519685705748),(1404,136905708314825),(1405,8560320698775009263749),(1406,84931429423264009921380372),(1409,7221164273386064983183097988948036),(1410,157908964938879235701076567981177285410836),(1411,1108007568553975958),(1412,7896161325634938413108),(1413,1139534415213011140),(1414,279805581965369834053789073430),(1415,93696104730989123407626259),(1416,1117018059497611305),(1417,217903744076384856869003640863),(1418,1139534415213011077),(1419,2292130184724515444332984201846804),(1420,732894658104826098746225115161),(1421,76473782476075430529114247),(1422,1013431976714690761),(1423,135802303979684),(1424,12214837302),(1425,16644243480),(1426,6715317451105014849557),(1427,12654862765077332918280),(1428,12214804534),(1429,1139548159779242141),(1430,1139547610291863733),(1431,126458065182804),(1432,963880278937100359),(1433,16644022392),(1434,16913465464),(1436,1139527817807634633),(1437,138555109081201),(1439,124807187701924),(1440,812122821762932697843544236040),(1441,41211057931422660685249863994376003623),(1442,1013430327111630998),(1443,125352446599209),(1444,17282053251296826546201529867038933014),(1445,819742001116930071),(1447,108203214782563847118823462),(1448,1040435979809628310),(1449,12214345782),(1450,16711983273),(1451,16644571200),(1452,999917328266616967),(1453,7221164292122016912313637610954820),(1454,7261716721353962852075719434764389),(1456,1139534415078768788),(1457,12080586804),(1459,954842291477291049),(1460,1117016415599001616),(1461,12885925952),(1462,9150485846462082768921),(1463,9335106449725394895010),(1464,9150404799263056273449),(1465,614092617205122999913261350983),(1466,1117019159479066735),(1468,846786653983331405525146026057),(1469,869295344537821334),(1470,1117016412914647104),(1471,1013409981984669750),(1472,1116991673835397161),(1473,9298185943824139460677),(1474,1121500773102297238),(1475,767558489734897463723628347399),(1477,103366375415956),(1479,84628054382817772514254853),(1480,869298644079050780),(1481,1139516820879220884),(1482,2454463750953809558981626464223240),(1483,107598678076773038438522948),(1484,1139516820879220900),(1487,812120101089506725772310945817),(1488,84628054328774576985808916),(1489,1040449725718405270),(1490,128452205509049651562856456),(1491,122060220710935),(1492,579421832775745762476176982148),(1493,981902380337037398),(1494,869298094457880751),(1495,869298094457880735),(1496,968389382095954055),(1499,17281931556834972879224919380707123208),(1500,812120101569158100485777981445),(1501,732891939128536614101445804040),(1502,2031713),(1503,8412674679794329354372),(1505,2941239),(1506,217896187330714010261827797000),(1507,15385107033861393260612),(1508,11474127029171845758984),(1509,1572961),(1510,14227873876),(1511,16912351329),(1512,2064481),(1513,1761377),(1514,119860593524848),(1516,7895918079571503816727),(1517,93997819650028871591690248),(1519,16040730798),(1520,1067478469435760772),(1521,767558491468895913001336619015),(1522,9076653868811560542377),(1524,138549740314664),(1525,1013430876867518665),(1527,11275280424),(1528,16644374568),(1529,2393611563128552188202895053864980),(1531,120960574963845),(1532,84628054252211733247762454),(1533,1139548159779528892),(1534,945894395922037728631644209222),(1535,76473782530143369633038533),(1537,136900472651816),(1538,16912810024),(1539,11275083816),(1540,8412530547011919970436),(1541,123156577525800),(1542,756671264898752552),(1543,103366958029716727928627222),(1544,19275591001400993670946697155134767124),(1546,990909029500035205),(1547,84628054328757533280469009),(1548,1031427680908943508),(1550,299616552193149982703702442006),(1551,19608344260406572436277187413438677014),(1552,139104060407987),(1553,103669742931986839857840166),(1554,8458066897759923964227587458506773),(1555,287230502265566441726428758036),(1557,1031445275242807497),(1558,812122821762932697843544301585),(1559,762606126184779812882075762717),(1560,1139540462862344349),(1561,1139548159443738781),(1562,1031441426750709908),(1563,1139534415078768836),(1564,2056441),(1567,12654862782119964491796),(1568,1108003719927685270),(1569,11437512780696078508057),(1571,20273120547284908781218140492195577876),(1572,767558489956258394258014412822),(1575,130307430326444),(1576,1121518367436087431),(1577,1139548159443837125),(1578,84628054328774575912042513),(1579,2039913),(1582,1139528917520589001),(1583,936859236700815465),(1585,138003609215111),(1586,1032478869355459468289500438581),(1587,93091568025198314727579668),(1588,1031445275242733716),(1591,609133602644441524198700105860),(1592,139104060408019),(1593,8302039255747332259993),(1596,9298122900031526633561),(1597,71637415128354257066598598),(1600,981901280825409620),(1601,1031427681311695017),(1602,1040435979809603750),(1603,487338849888236706186831970438570788069413),(1606,1040457421293019305),(1607,981897982155882520),(1608,8634089656273023344775),(1609,126451958227017),(1610,113643491687322916674248729),(1611,1022566885453503855081363529753),(1612,9335047858390890127381),(1613,1013427028241260745),(1618,2454463750953809558981626464223252),(1619,255046176938117856474140295190),(1624,9076667379610442653865),(1631,13872496542763149099064),(1634,84628054252205135909519377),(1635,128452722261108885795127334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1446383ed0331 0x1efc3aa84530962 0x307410e80b1014a 0x26fc05a80a90c3a) (w 0xd743e0870d0f6e 0x10e424a828505ce 0x11405340058c66 0x297c39a86951722)) (q (w 0x26fc60e84790812 0xd7431987c10f6e 0x125430e843905ce 0x29e34e899a808b) (w 0x1141b084f907a6 0x1ee44fe800508aa 0x11e420480b1014a 0x2a430e8c1d043a))) (q (q (w 0x1c343db89bf016a 0xa14173835d0f82 0x14043198439092a 0x4540f9818b09ea) (w 0x90a001c003007a 0xb92002c021075e 0x47c2048021075e 0x234c25a803d88f2)) (q (w 0x10e422c845b07e2 0xe0018bee808b 0x2a6183820d0e71 0x2d605b86a111a1) (w 0xa2c113869d0901 0x1ca45b18079031e 0xd4447187a50f82 0x1edc4df863308e6)))) (q (q (q (w 0x116422d83f1084e 0x27f421c84950c3a 0x48a08ac35d0f72 0x1f045548115000a) (w 0x18cc239835101d2 0x109c07887b7137e 0x187422c845b07e2 0x1ee44fe8439092a)) (q (w 0x2d8a08ac69506ba 0x12545c78115016e 0x22341ae87c11552 0x45632781130006) (w 0x1684138874d10b9 0x1e603c818f159e 0x26fc470808f0079 0x1eb201ec34f129e))) (q (q (w 0x142d385a504e2 0x23e23c811f008a 0x90a0c1c8e10e29 0xd3c4a780e91742) (w 0x253c4df803d011e 0x116c1f8834f096a 0x329201ec43908b2 0xfc41a784b50306)) (q (w 0x27f421c845908b6 0x18cc24a835d0f72 0x12d439480790c3a 0x116422d83f1069e) (w 0x1efc3aa803d0872 0x1f0455487b913fa 0x18cc24a835d0f6e 0x44c001888d0c3a))))) (q (q (q (q (w 0x2d201ec1150c9e 0x236c0b5803d0006 0xc01e80b7155e 0x1f045548495171e) (w 0x44c001888d06ba 0xe5f7869f0c9e 0x6ec121802703d9 0x1f12002c005071a)) (q (w 0x25fa01ec3670712 0x15c34e807982e2 0x1eb2001c0030a9e 0x1a7c001408f85da) (w 0x2d634f8a648007 0x86208ac1770f75 0xb0419b83390302 0x8a0c0c177057e))) (q (q (w 0x5c447b4023803a 0x62e5c988090307 0x25e20ccc2550971 0xbfc14541f382e2) (w 0x6244e442098312 0x2022105c18f04da 0xdc2106c8071726 0x1e0436e87450712)) (q (w 0x8761f884d10efa 0x89e12d82570971 0x20e20ccc2590331 0x244211ec94709ca) (w 0xfc412142318462 0x211212bc45908b6 0xf212cc97b09ca 0x209a01ec361071e)))) (q (q (q (w 0xc0c145425b82b6 0x3d412642778312 0x134410e877d08f2 0x1a442a442d587e2) (w 0x8fa176c1bb1426 0xabc15681bb0d1e 0xbbe0dd8548847f 0x23dc4888b9911b5)) (q (w 0x182c29b43459306 0xd7607a8b0e86ab 0x8621b8c5bf0355 0x5dc3da421982ee) (w 0xc3e0bb830e871f 0x2b0a1cac1770b89 0x5dc5b743af82ee 0xc360bb830c87db))) (q (q (w 0x28b2006c1770019 0x5dc009440d82ee 0x5e0bb80168027 0x2832229c1771751) (w 0x5dc648448182ee 0x12ce0bb89228963 0x1b1225ac177116d 0x1c6c0cc417782ee)) (q (w 0x24ac188806f03ce 0x23e139808e80df 0x6664f6878d102d 0x79e0b18171107d) (w 0x236a139c00d0f61 0x21220c5c9830316 0xf1a260c91b02aa 0x49c04a44cb8b22)))))) (q (q (q (q (q (w 0x102420383b4812b 0x10264f48758880f 0x8ec41f8161104d 0x5c009827289e7) (w 0x293405d81e684e7 0x3400b851883cf 0x15660ac8a088a33 0x20222e2c5170a51)) (q (w 0x21522fcc8cf016e 0x90230cc7ff016e 0xfc23c468f8082 0xbec17f83aa8d23) (w 0x205c05b88da8d8b 0x1b7628b852a8db3 0x23920e4c1c903fd 0x201a37cc821016e))) (q (q (w 0x1bf655787fd0176 0x1c3e46e80b71031 0x96e52c825b107d 0x28ba38ac7650a65) (w 0x3b45fc40fd81fa 0x15640a988588e37 0x1c7e0b0885682a7 0x18cc17080ed1949)) (q (w 0x1d160d18ab88e73 0xcf619f833d0431 0x29d219fc76508b5 0xb5c21347498c1e) (w 0x4c00c474b81e6 0x1a123a6c00d002e 0x2c94404422f845e 0x12de33084b68efb)))) (q (q (q (w 0xd3204ac2710129 0x1462133c267062e 0xcdc10c42718026 0x198613c89328a33) (w 0x16444998613106d 0x202c10688248f03 0x1e0e2d88528841b 0x13ce27980b10331)) (q (w 0xfac41987490531 0x2444405891f0162 0x23da1f5c0a509e6 0xb5c65244f38e3e) (w 0x2e4c38fc4f301e6 0x1d26319819913c2 0x1e3647b8b931305 0x1d2624a861d0e91))) (q (q (w 0x1d1404b89d30301 0x113c13c88950b52 0x278438f83150476 0x1254319861d0332) (w 0x5fc5cc88ac8477 0x8ee11d87488e3f 0x1a7c280869507d6 0x1bf21f5ca670006)) (q (w 0x58442a474982d6 0xfac46d88d10f4b 0x20c21f5c5010d3e 0x2c40b5884d1726) (w 0x1e36052820d0f1a 0x1e343a5c74b0a9d 0x1e361f5869f0d2a 0x1a54001869f0475))))) (q (q (q (q (w 0x2b54513423b8f1a 0x12f439f87ad862a 0x187410680ed184e 0x16c4582420d892a) (w 0x19fc28b87b5897a 0x19840bb881b144e 0x1d140c380971032 0x5ac5cc88950b52)) (q (w 0x200c4128809062a 0x2eb20bbc44f102e 0x1eee33682190902 0x1cfc18a8895144e) (w 0x1a7425e89010e3e 0x8340bb80ed184e 0x125430e84390476 0x1e3434a869f0006))) (q (q (w 0x299c1f5874b07d6 0x5c405a400396c6 0x83619c851882ef 0xa07ec89501fa) (w 0x2baa001ca6702ee 0x24ba11dc76f13fa 0xbd435d43eb86ce 0xa28cc64b191a)) (q (w 0x58448a40038d42 0x96e05d825a8d77 0x1a8434e81611235 0x1e3634e886c8e97) (w 0x13d4532874b0a02 0x1f760b880568e97 0x3b43f3c16110d9 0x208241ac91b1042)))) (q (q (q (w 0x1a7441a842705c2 0x1d2c00187dd0d42 0x2c44114003816a 0x27cc3ac44279096) (w 0x237c450863d13c6 0x2c440b474b875a 0x93c17a4835907e 0x1e0449988ab0576)) (q (w 0x2c43ff42f5839e 0x32c41d74781904e 0x21761f5845a904f 0x13ba413c279104d) (w 0x27f442e48718a2e 0x67e0cf8ad890bb 0xa640c380a5148d 0x2b744e54877852e))) (q (q (w 0x2002442c43908b6 0xdac36d48999846 0x10e42048aac8db7 0x1ba436480448813) (w 0x22ae396873313fa 0x72245bc5bf0431 0xdc1ab82191122 0xa5c29d8ad904fa)) (q (w 0x784641829f167e 0x7262cb81a31152 0xf641fd8c730a29 0x231e441867d07aa) (w 0x19bc491c15b10d9 0x17641da492f871a 0x2c0c5228aea92bf 0x7405f496f8c4e))))))) (q (q (q (q (q (q (w 0x2a841db8aad080e 0x1e4c4df87550ed2 0x14ac07a80f90f16 0x145c1c687170f8e) (w 0x2fe1b286270872 0x274c18a86a51215 0x195c32d89510b2a 0x208432f872a880f)) (q (w 0x2092395c6391352 0x1d5c364865f1002 0x1cac33787990f3e 0x2082395c5170c72) (w 0x26fc52f88010cde 0xd941c6845b0ec6 0x7fa4bec6270872 0x189c0f141ff8362))) (q (q (w 0x262605f881a83c7 0x1dda4c9c72d0559 0x3cc3e3499d94c2 0x1df418e896e9343) (w 0x1d4c38949a5814a 0x116c3b1876714be 0xe3448089a503c6 0x2bb447d863d0a2e)) (q (w 0x1c4e1b286270872 0x221605882d11109 0x20e40a3c14714e9 0x21024d2c0a50162) (w 0x27a605280b1028e 0x14ec29c80370701 0x1814304829b006f 0xe4c0e085e68703)))) (q (q (q (w 0xf541c289b693e7 0x38412485d517be 0x1cc0e889bd073e 0x61c05287b483a3) (w 0x282c28b867f144e 0xc544bc8603163e 0x24443138aed0caa 0x61c0ff424992ee)) (q (w 0x189c3b2845483ff 0x237455a866f097a 0x180c2ca88e5118e 0x10e423686570cb6) (w 0x279457688a111be 0x189c5ad84548bab 0x386070899688ab 0x17a23b2c02108b5))) (q (q (w 0x17d23dac6e10d9e 0x1dcc364879d0fa6 0xe4427e85cd08e6 0x26de0018b329143) (w 0x208c4dec7711301 0x2402506c0031413 0x286634b8a0f9436 0x191c2ca88c71209)) (q (w 0x28b632b865b0c06 0x68c34283d70b85 0x225407e80cf0182 0x260c0c58345062a) (w 0x28b447b88931222 0x21da060ca0f0d4a 0x145c1b2880b062a 0x204440c86a50c4e))))) (q (q (q (q (w 0x9e44f285951042 0x202440d8825052a 0x2bb421c846d0182 0x23da060ca19097a) (w 0x283c3528a1b16fe 0x38c125830c819f 0x10241b2887701fb 0x204440c86270a2e)) (q (w 0x9e432389e50b2a 0x200c40d8825052a 0x30450c80cf1012 0x306506843915da) (w 0x1a0406e80970229 0x33e13c8b8b0b5a 0x33a0c5c00314d1 0x33e18a889502d6))) (q (q (w 0x113c067818b1239 0xc4d588a90226 0x1e4428b87828497 0x4543b389970cfe) (w 0x189c04b84590cc2 0x26340c3819b01ba 0x1d145c58ab90b5a 0x109c13c88a9089e)) (q (w 0xc36352891c822b 0x139408a83150ed9 0x26dc4d5824b097a 0xc21c89031302) (w 0xd9443b41158226 0x262c4a888270a2e 0x92e13c891b132a 0x2bb421c869b0d2e)))) (q (q (q (w 0xa542cc85950c46 0x2c844e081150c8e 0x92c313898a868b 0x19bc058833e8497) (w 0x2a7c48a8833071a 0xcfe31384391216 0x1952330c71f1101 0x1d162ca81a30702)) (q (w 0x2794478871311f2 0x4541a28a1b120a 0x30622780c10226 0x282432b864713f1) (w 0xc06084970926 0x1a8c4d340c183c2 0x92a1a2c003022b 0x1aa635686a9114a))) (q (q (w 0x1a9c33086a30495 0x191c2ca85990d52 0x2bb42488439052a 0x1a8c480424b868a) (w 0x306060824b068b 0x46c37089bf0ce9 0x1f12125c49700ce 0x16c02a81270112)) (q (w 0x1bd408d814d029e 0x1ddc26184cd1552 0xcc428089b3184e 0x125c150880d0c82) (w 0x2634313866181e6 0x1fe412589530392 0x5cc079884b084e 0xc5441189eb02d6)))))) (q (q (q (q (q (w 0x26ac0c5891d02e2 0x26040608641136e 0xd94575424b8006 0x2cfc01b46758c4e) (w 0x45412546a99832 0x1a944d4424b8006 0x24ba389c69b0d5b 0x2ab407b876314be)) (q (w 0x231c4c584bd0812 0x196c30184930b2a 0x26544f2865712a2 0x2bb421c846d0f1e) (w 0x1a94060824b0e26 0x19d44428ad28f07 0x209e24b843906ca 0x17a441387451315))) (q (q (w 0x1ddc3b7873513fa 0x3cc16889510eb2 0x265441089e5092e 0x113c19286a50f06) (w 0x92c3898aed0872 0x2a544cc47138182 0x297c4eb892e8f07 0x29422d8763137e)) (q (w 0xd9405f81870536 0xa844068439071a 0x255205fc6270226 0x2b1c4c748278da2) (w 0x182441380bf10ef 0x113c4f287450cae 0x92c57687830182 0x221634b897e9103)))) (q (q (q (w 0x124c413492f9306 0x92c49789e51102 0x61c4d089889103 0x1cac052826b0536) (w 0x203421c862712fa 0x21dc1c684930542 0x1e0c4f28745104e 0x3041258aed089e)) (q (w 0x2fc4ff48779102 0x18244e98315122a 0x195c3a2865b080e 0x784001844f13ca) (w 0x1c4c43b8aed0182 0x1c5433a40bf8496 0x113c3a2894712ee 0x19d657689790872))) (q (q (w 0x25fc48885c7062a 0x30432080bf12f2 0x2794389887715da 0x124c20340bf8496) (w 0x21dc12589e5017e 0x1404198813a817f 0x5ac0b0884310d2 0x206c4c2891501e6)) (q (w 0x246a09dc6411296 0xc5418e880b067e 0xd944be80a512de 0x1b8460b433f8872) (w 0x3cc0b9887f0fe2 0x262c40c89e90b8e 0x4ec1c6833f1226 0x2bb44f2844f0e8a))))) (q (q (q (q (w 0x217c33087e88277 0x5ac0b081731072 0x242c4a489a50c4e 0x27943a2813b1022) (w 0x68c58f413b889e 0x166432a8249067f 0x24442e383150cea 0x190409d897912fe)) (q (w 0x204209dc43915da 0x92624b849313ca 0x92c06080bf0276 0xf1205fc8770e26) (w 0x2f4405f40c180ce 0xd9418a823a8277 0x262c48d89ad0c4e 0x27943a2899512a2))) (q (q (w 0x12445768439089e 0x4ec35386a309ea 0x76405fc24b017e 0x76635288e48277) (w 0x1d2c40380ed0f49 0x2354249871d0baa 0x2bb446e843913ca 0x236a11dc00311ce)) (q (w 0x764468823b0d46 0x239c09d8b5511ca 0x4a205fc003017e 0x1d643e3876f13fa) (w 0xd94249862b0872 0xa1c29541298a2e 0x27f44dc875708b6 0x654521413b8c56)))) (q (q (q (w 0x13f401f87428477 0x1dbc08f88d308f2 0x307a01fc4390dc6 0x92e31c84fd0722) (w 0x2ec38781651081 0x10bc4154287850a 0x1da402243c5885a 0x1c8439389bf0dd2)) (q (w 0x12ce19e84b2808b 0x252a295c6050a75 0x47233ac58f0b32 0x27bc4d6470f8e46) (w 0xbca389c43906ca 0xbce2e3838d10fe 0x162c15781ff1405 0x18ac4c688ab008a))) (q (q (w 0x9b416580b71276 0x162e39a89cc83ff 0x116a38ac5950cb1 0xa0451d47438a42) (w 0x102433985268e97 0x18ac28b83650252 0x10e43ac876f1372 0x1fa63158c108f8f)) (q (w 0x2cd243bc6991301 0x10e457448818006 0x25be07680b70c56 0x16ac3f483650089) (w 0x190405b862b0872 0x1daa4c4c0f304da 0x165414a49a19556 0x26de34d8b6a934b)))))))) (q (q (q (q (q (q (q (w 0x78a4e0c25b03c5 0x145c1c6853312be 0x1d4c57689990c7a 0x116c3b1876714be) (w 0x27944c78b8312aa 0x247a4afc439134a 0x1b424f4c9b70d5a 0x2bb43c146d193ca)) (q (w 0xe3421c872a8f07 0x18ac0b8880904da 0x2702395c7831436 0x16cc4bf49c186ca) (w 0x205c47b80f71382 0x286c21c87c70e56 0x1cae3c185170c7a 0x1e0e44089e5104d))) (q (q (w 0x22044f480bf0e56 0x163e2c789948e57 0x210a395c6990e55 0x21b24e0caed02d6) (w 0x6c42d98aa316f6 0x78c40080e301da 0x145c1c687c714e6 0x297c4df851f0c7a)) (q (w 0x10e41b2845b0ec6 0x2a522d9c0b70c56 0x22044f485b315da 0x279441380bf0e56) (w 0x58c42045b39102 0x1f1e4f289488e57 0x16cc32d8595158d 0x2d543e345b39102)))) (q (q (q (w 0x27e635189a88f8f 0x20940b88a099306 0x28662d989e993d2 0x24124afc95f1351) (w 0x1dac554895f1052 0x2b3a414c0b70c56 0x3cc1658187008a 0x1954482852b04da)) (q (w 0x2e0c1b28595134a 0x2554414845b06be 0x2204315843913ca 0x2dc31c85b3127e) (w 0xa522d9c0bf1432 0xe443e248298b32 0x124c3c147c58726 0x7c1db45b38b66))) (q (q (w 0xbec39a87531392 0x1fa43b5876705fe 0x9b43158a4308b6 0x9c22d401f858e) (w 0x28e44fe829104ae 0xbfc0cb42578c56 0xf217dc28f0522 0x1b6c22c42ff897e)) (q (w 0x28e44fe830108b6 0x9c10e46db8c56 0xa4422d845908f2 0x28e44fe86c90602) (w 0x10e4156872d0e66 0x8ea013c26d0c56 0x21e44d9421d86da 0x1dbc348811e8477))))) (q (q (q (q (w 0x265a156c0f10dc6 0x264a23cc387191a 0x13f427c83250db6 0x1a46163826d0872) (w 0x1e0e26b84e31055 0x21e60e0839315c5 0x190427c8325004d 0x4545064027858e)) (q (w 0x140448448818006 0xd5433e495f8c72 0x1c621aac5bd06ea 0x269a4c9c2db016e) (w 0xa4c2fe85290b6e 0xccc09e83ab0326 0x2240a7814b0656 0x16c184831f07a6))) (q (q (w 0x2544dc811b00aa 0x1dbc55486f50e52 0x234c26684c30eee 0x18ac21c8639184e) (w 0x212c05f80b71276 0x3b40b987f902d6 0x58443785011102 0x226001818b123a)) (q (w 0x15402d80670485 0x2544fe811b08b6 0x13343bb876f1552 0x10e431c8c2711a6) (w 0x52e07680b70c56 0x220449d80bf0112 0x5cc3fc816b1096 0x24740b0886f0a02)))) (q (q (q (w 0x16aa044c0030316 0x5844c0418b8606 0xcae0b589808487 0xcb451c818b0755) (w 0x271c37184ff064e 0xcac4258bf9099a 0x24ec121886f12de 0x2a20c5c2cb01e6)) (q (w 0x2244c040a98446 0x22600181150006 0x3cc013c691004d 0xc9e21483b88487) (w 0x140412dc25b1041 0xcae05f80b709ea 0xcaa196ca1b11f5 0x3dc12d432b8d4a))) (q (q (w 0x9b416383250476 0x18e40448a1b1202 0x96e19580bf016e 0x231a195caed0659) (w 0x251c11e851f0c06 0x8f64f287c70cae 0x23ea12dc6a504b5 0x96a196c58f052a)) (q (w 0x1094036425b8d4e 0x1b541e983b7076a 0x1b6c12683090ea2 0x24ac1f5801f043a) (w 0x11c400fc2c704da 0x13e401380f901ea 0x2fc0f0843909fa 0x96c31c85b30ce2)))))) (q (q (q (q (q (w 0x163c32d40279256 0x1a4c2a08a9280db 0x199439a87d30eae 0x7c3bb876f0d92) (w 0x1b41c688a11542 0x9c11d80f901ea 0x9b4163832512a2 0x10e408989e5141e)) (q (w 0x19c405f862b03c2 0x96c31c85b30112 0x286c0138900803f 0xa5448040278112) (w 0x22410ec58f00db 0x10e461f8758858f 0x145c17d433385b6 0x1bec38182410bfa))) (q (q (w 0x1d4c1db8063063e 0x1d8c3b3872914be 0x18ac1f5845b0ed6 0xccc07480f105b6) (w 0x78421c82c7071a 0x24dc12d8639017e 0x90c01384f909fa 0x18e433880bf004e)) (q (w 0x9e2d9893704b6 0xd94163c30902f9 0x18ac3f48c4706ce 0x7e00f882085b7) (w 0x262a10ec9930439 0xd9448082fb934a 0x11cc3b789fd08b6 0x7c4c9821d071a)))) (q (q (q (w 0x2fc3158439004e 0x9e12d86390112 0x27dc3238a2512a1 0x8741218992843b) (w 0x19c405f8027003e 0x22449b825b0c72 0x1c4c196401f8b66 0x7a013caed05f6)) (q (w 0x286c4fb401f8d4e 0xa5451188fa843b 0x1a9400f42438cea 0x27f44dc8454803f) (w 0x1d64094876f0cba 0x145c1b2863d0872 0x4ec32e84548253 0x24a09dc9fd1372))) (q (q (w 0x1e6453989e30b96 0xd9428b81290276 0x2f41c6863d0872 0x269414389768127) (w 0x2b142ec89e284b7 0x78c09d87510f32 0x1a3a143c3650a2e 0x3c418f87990e06)) (q (w 0x4a40ca813b01d2 0x10e438b83650a2e 0xe3431e80b70c56 0xeae5aa88f88667) (w 0x24e0f0809304b6 0xa1c32b86470755 0x283c49584390126 0x874195838d0c72))))) (q (q (q (q (w 0x96e50d88088127 0x4ea195c72b1225 0xd1209dc51706ca 0x1dbc09d832b134a) (w 0x10e41c689ad0f86 0xcb2195c63909ea 0x96c576832b0d46 0x24e10e80bf0126)) (q (w 0x212435181631235 0xe3405f87c30d46 0xcac35189948657 0x2b22195ca2115da) (w 0xcae195832d93ca 0x12f442f80f717e5 0x8f446381590176 0x180c40889471216))) (q (q (w 0x1f1c32b89e50a3e 0xeae320862b08da 0x1dbc261809510b9 0x2444f988a10eee) (w 0x1ffc07b833113ae 0x10e43fe86fd02c2 0x24ac05f862b050a 0x2bb440d838d0c82)) (q (w 0xeac405881702d6 0x24605f80930656 0x4a407b817110c9 0x3dc50888c68253) (w 0x210443386030176 0x11b409489770cae 0x2fc5aa81590c56 0x196c14389fe8253)))) (q (q (q (w 0x4a441980bb1236 0x190432781e10872 0xcac1d5838d0122 0x231a049c0bf0126) (w 0x195c301865b0b2a 0x4e40b189110462 0x244195846d0126 0x24c0f989148127)) (q (w 0x246048832b15da 0xb2c07980b70cd1 0x18f4094c4f50127 0x1a8c0e1806c8463) (w 0x20e2036c46d0f86 0x217a0e1c8311052 0x3b40aa88571052 0x12f461c8680850f))) (q (q (w 0x70c18c8287079a 0x13d405b862b00da 0x23ac414890a80db 0x1b6118863d00da) (w 0x1b435180271201 0x8c405b862b09ea 0x23ec3208128804f 0x9e50d8aed004e)) (q (w 0x11dc25e845f0eed 0x2dc3158439079a 0x58442f406d8c82 0x140432d8599128e) (w 0x4a41c68ae08253 0x4a605f82cb016e 0x12f417c8a790e29 0x25f435e89891226))))))) (q (q (q (q (q (q (w 0x18ac09489e51216 0xb2c01380b70226 0x2fc04886410126 0x21a2094c2a1101a) (w 0x24544bc81610a02 0x9c32080930252 0x24e57680bf0122 0x1aca094ca1b11ed)) (q (w 0xee419a85f50bba 0x65c08b8207040a 0x9042fe8293051e 0x1f5c39d86f70dfe) (w 0x238c188824d05be 0x18e407880e901da 0x26944334117871a 0xf84586419790ae))) (q (q (w 0x23e42ca89010236 0x21040a587f08387 0x65c0e189a502e6 0x1ddc55481610902) (w 0x18e41c684731256 0xc6418580b70872 0x21f44d288968387 0xbe408b81c2840b)) (q (w 0x4a40f0864f0ce2 0x1d4c3bb8729004e 0x1b243e987730f3a 0x27f422d83671256) (w 0x4ec102862b016e 0x18e41c684730ede 0x171c5fe41178872 0x1c54240898b069a)))) (q (q (q (w 0x45c34086030cda 0x1f4c22c84bd040a 0x1b244fe813b0f3a 0x10e4239876f0ee6) (w 0xe3431c80b70c56 0x216c1998196822f 0x45c280816103c2 0x9c0498129043a)) (q (w 0x27fa08bc091017e 0x241c48582950666 0x784327811711d6 0x24405f809313ca) (w 0x3b41b280c0822f 0x5cc43486b90fe6 0x90c35d89c1052a 0x2bb421c891511f6))) (q (q (w 0x18ac04981170252 0x9e05f8091004e 0xdb4048ca5f043d 0x1c1414886630e42) (w 0x9b4315818f0a2e 0x131c22c40938592 0x1fa439380050ed2 0x9b43158439051e)) (q (w 0x63410540058592 0xd3412981e90183 0xc8c194800505f2 0x1c1c3b78a131516) (w 0x3d407c82570e5a 0x6ec13686390872 0x11da002c0930592 0x2f0c0374117954a))))) (q (q (q (q (w 0x2aec38281ed043e 0xb240dd826d031e 0x65e2ac86fc8277 0x2ec0cb81631441) (w 0xb2408b80f7000a 0x10e427a8c070376 0x9b431c82851256 0x20140b888be800b)) (q (w 0x27b20e1c005032f 0xfc4172420581ee 0x95c22c845b0002 0x1cb41c884f913fa) (w 0x21e41578ae3022e 0x10e40498a01040a 0x9b431c862b1256 0x21e2102c2c90376))) (q (q (w 0x79c500420781f2 0x2f405682070276 0x196c0e182c9040a 0x9c3278439000a) (w 0x9b431c862b050a 0xbbc3458a12800b 0x1cd43ce88c90592 0x1a8c54587770ee6)) (q (w 0x70e1c686390872 0x26fc52f82ed08e5 0x81616486390d9e 0x65c0dd8b130331) (w 0x10e4002838d0386 0x230a002c26d004e 0xd9452041978436 0x25da0e1c62b031e)))) (q (q (q (w 0x206a105c9790f56 0x82c0b888190f56 0xb2413684390386 0xa140f34197832e) (w 0x8743a486d8843b 0x2a2a0cbc285032e 0x1c8433289bf007a 0x10e414787e905b6)) (q (w 0x116a10ec6390c56 0x1da4545845905fe 0x10e43908727137e 0x1cd404780c08463) (w 0x23e164876b0ec6 0xf430086c908e5 0x116c18384bf0cce 0x1cdc0478a9d08b2))) (q (q (w 0x634184824d02fa 0x87411882910446 0x18e431580f501f2 0x9b416481c309ea) (w 0x2a4148417d8872 0xcbc3bb8729051e 0x8ec4d984c90652 0x18e4315817d079a)) (q (w 0x2a616484f504da 0x5f607b80bb0ab1 0x5f410ec21b1035 0x8c6198855882fb) (w 0x2ec10e817d0476 0x13d460382c90152 0x24ac0138671032e 0x2a6002826d0c72)))))) (q (q (q (q (q (w 0x195c32181f31035 0x230c04288b882fb 0x634163808e832f 0x1dac394828f0522) (w 0x1562047c2c904da 0x18ac04781f3953a 0x20e40428842811f 0x1c9c3b481f2843b)) (q (w 0x10e4047818f0522 0xb2413686390c56 0x23e07c80f701ea 0x7ce40880851035) (w 0xf3411d84c90461 0x9b431c862b011e 0x872047c2c909ea 0x7cc04780bb02c6))) (q (q (w 0x14054817d032e 0x1d92002c92b004e 0x7b4393806f0ed2 0xca4060829103d2) (w 0x95c39687071426 0x6ec136862b1256 0x86c48a406f8126 0x45c07b8152811f)) (q (w 0x6ec405863909ea 0x22cc16480bb1066 0x20cc52a843904da 0x14405808f0176) (w 0x4f416a40a9804e 0x1b24147845908b6 0x13e451c89fd0d8e 0x9d408b872d0e66)))) (q (q (q (w 0x18ac21c800101ea 0xae2000c26d0c72 0x4037838d1626 0x2a40498af51222) (w 0xb2404782070376 0x9b4002880b1166 0x24ac01386710872 0x286c1a240018c72)) (q (w 0x191c0c140058002 0x412d80050cae 0x1450d88ea800b 0x1c3404840018002) (w 0x63c29487950f16 0x2502002c26d0a2e 0x183c32a867f0b26 0x1eb414f82991416))) (q (q (w 0x1be4038811062a 0x84411689190699 0x196c2c985c3041e 0x1a0433f88d50802) (w 0x1a8c0f3408f8532 0x191c047831511ca 0x1bc32b86030c12 0x274a047c001014a)) (q (w 0x24618a8657165a 0x74c47240a9900e 0x237c31384590ec6 0x274c46e88af119e) (w 0x1a0425e86470c86 0x2cb446a40f58c06 0x195c21c80f51506 0x132446388da81eb))))) (q (q (q (q (w 0x1e644fe8459097a 0x189c28b871d0a8a 0x23540dd8a8311ba 0x20bc45788cf11be) (w 0x191c07a8319062a 0x195c301862d0c86 0x10e4236808f0152 0x236a047c001004e)) (q (w 0x3d647286a302e2 0x102c46f413d862a 0x274c46e8ab5115e 0x6ec2f34153875a) (w 0x5f646489011696 0x12f40a98b2d01e9 0x195c32186030d02 0x23c054813d01eb))) (q (q (w 0x2442000c001004e 0x7ac42c86a302b6 0x245432388eb0376 0x22cc04286570cb6) (w 0xae2047c91b004e 0x6ec4888ad101ee 0x23ac1c686a30b8e 0x195c3218647122a)) (q (w 0x22cc48d808f1216 0x9c21c80011016 0x2dc27a87188003 0x23e35188e51202) (w 0x116c0f285211181 0x1ca44fe811f1406 0x1dbc36486011552 0x26cc08b865d0eee)))) (q (q (q (w 0x10e4079826d00da 0x26a054c0b70c56 0x331c3b9413d85ba 0x3cc08b89b30bfa) (w 0x237c467871d0376 0xd120a9c6390872 0x17f4523418385a6 0xdac22d41978386)) (q (w 0x1c9c51c8769007e 0x63c501403f9406 0x74e39688ab1472 0x2dc31580f3139a) (w 0x63c0e1803e83cf 0x2dc31586390872 0x47a01fc26d01e6 0x1ddc5018aa903ca))) (q (q (w 0x9b44d98045022e 0x2dc315843901e6 0x7a64ce89b28387 0x7140f88701044d) (w 0x47c11f86e083e7 0x280c0c481e508ce 0x114194832f055e 0x3cc13681e71156)) (q (w 0x2dc31586390872 0x63c1b28196808b 0x1140e141978c56 0x2dc049803e808b) (w 0x11631c8044807f 0xfaa0e1c99d0eb1 0x207c47241e5869e 0x79e46f88cf11aa))))))))) (q (q (q (q (q (q (q (q (w 0x81e57382d311ed 0x9c09e8285011d 0x23e32b86470002 0x23ea0a9c4f502a5) (w 0x17bc08b421d8e32 0x10e407981bb079a 0x12f4052821d068a 0x54c18a8a270532)) (q (w 0x190c30486030c72 0x40c184f50c8e 0x45e04786570c8e 0xa6407980a50cd1) (w 0x22bc04d88b1062a 0x9c27a808f022e 0x191c30486390002 0x13e401f408f8cae))) (q (q (w 0x4f431c80450152 0xa2c5148458807f 0x1e543c987290ed2 0x145c1b785b10a52) (w 0xfc47d88f9031e 0x2dc315880d0872 0x257c279403f827a 0x180c01f851f008a)) (q (w 0x195c323880d0c86 0x409e80b7011e 0x584429403f804e 0x3cc0368501008b) (w 0x9c01f88bf1162 0x195c32386030002 0xc544e9403f811e 0x12f45578ae880db)))) (q (q (q (w 0x3cc21c86811656 0x2abc4af87a48153 0x237431380a90632 0x2a6301806d11b6) (w 0x45e28083310475 0x2a45418a5703cd 0x1b2054c6470c86 0x233c0a9c315165a)) (q (w 0x195c32380010152 0x9c103803f011e 0x23c32b86470002 0x23c0a988ae811f) (w 0xfe0138657007e 0x23e15e8a7f1531 0x892054c4f71211 0x74c157415384ee))) (q (q (w 0x60e079862b04da 0x74e14588ef0f95 0x60a0f3c03f15e9 0x9745d24183816e) (w 0x4743f286e700ca 0x2c44af885902be 0x60c4688a751066 0x6ec07981e71222)) (q (w 0x191c48a88eb15de 0x195c301862d0c86 0x401f88b3120e 0xd940f14001804e) (w 0xa9c3494027930e 0x1e643e684770a8a 0x18ac632403f8ede 0x68c07a894c8307))))) (q (q (q (q (w 0x116431389871506 0x182414c8b1f014a 0x289c25e831513fa 0x191c47e818311c2) (w 0x10e42d385a50c5a 0x68c46240f58c06 0x189c38c898705a6 0x2c7c40e80a508b2)) (q (w 0x289c25e80f51416 0x27f40c188e1062a 0x169c21c84f5007e 0x18b430185a50b46) (w 0x191c47e86431322 0x14041988a80807f 0x2074079816110d6 0x23f401f897b02e2))) (q (q (w 0x245c32b862d0c8e 0x600085a70b46 0x116a01fc0c10521 0x1ca44fe8a030a46) (w 0x3cc4d987770ede 0x30605b862b0872 0x45a000cc570001 0x408a40f581ee)) (q (w 0x60e0b88980822f 0x78e29b83710a75 0x441181170305 0x60e2ba89a6822f) (w 0x6a429d41e7931a 0x74451d420786f6 0x8762c189a683a3 0x3212113c1151301)))) (q (q (q (w 0x45a118c20d0502 0x2d1c2b9423b8a9e 0x19ac26b8680847f 0x90e1d488b88483) (w 0x45e08b81770475 0x5de52d84810401 0x8ee46185811329 0x1c243ce8191043d)) (q (w 0x189c39687311372 0x936136818f0a2e 0x1fe0a0808100fd 0x5544c080a910dd) (w 0x2aa4662408182d6 0x57454e87f90ed6 0x212c4af886f13d6 0x2e0405b84390102))) (q (q (w 0x2a631c8113050a 0x62a0a0c001022e 0x62e31c899f09ea 0x3040f4805303fd) (w 0x2dc07982cb0316 0x30631c899f0112 0x14c642833702ed 0xbd408d810f013e)) (q (w 0x1ddc28f8aa90452 0x212c3fc89b30296 0x5840b980ed0a02 0x73c4c089eb02d6) (w 0x18e40608903022a 0x449d811308da 0x164408b80b7050a 0x265c4a981411196)))))) (q (q (q (q (q (w 0x1a8c4c0410f8002 0x506089842702d6 0x1c640c5c4f50a25 0x9ac07a886e83ff) (w 0xa644818b7102aa 0x18e405284271726 0x2d4419d886e81eb 0x2ba448180e301da)) (q (w 0x28cc31381ff097a 0x45c0008439131a 0x16a404b838e8453 0x2040ff89031726) (w 0x45c0898001089e 0x7fc48140818c72 0x146c2558081041a 0x22a408b82290b12))) (q (q (w 0x3b443740818002 0x12f418d8c27175e 0x263451981ad0c4e 0x13410941ff9732) (w 0x69c1068181190a 0x192c27a85ad03fe 0x2dc44c082791732 0x44c07a808115ce)) (q (w 0x265c4a988a9022e 0x784000810f11ce 0x287c4d881d08103 0x1fe20e8c1c90b22) (w 0x26040b989eb0cc2 0x44cf8117022a 0x83464242298c4e 0x95e13c81cf112a)))) (q (q (q (w 0x74442584270451 0x263408b8113089e 0x22a412b89030392 0x239c04088cb0002) (w 0x44cb8953021e 0x2a605488e68103 0x4040810f862a 0x8c444841d1822e)) (q (w 0x3040bb802f1206 0x232c2c884b50902 0xc2c18a88e703a2 0x22a408b8081062e) (w 0x206000899712a6 0x2a600080a9022d 0x269c351890913d5 0x408b811301ea))) (q (q (w 0x2a431e80010316 0x74657382268183 0x30600081e10182 0x269a114c16110dd) (w 0x7244c682318abe 0x8c40a541c991ce 0x5cc280884b0ff2 0x4544c089eb02d6)) (q (w 0x267c044893b022e 0x232c04481c90002 0x254c000899f0182 0x45a060c0810002) (w 0x43e00080c1021e 0x257c4378161044d 0xc5418c8117155e 0x38c33441c98002))))) (q (q (q (q (w 0x2c9c60742319496 0x804071850100a6 0x8340e38a4b13d6 0x7241658903022a) (w 0x232c04484810aba 0xc5c040899f021e 0x2abc45483ed0616 0xc5447381170632)) (q (w 0x1f9a040c0010182 0x3062c0897f0b02 0x2122087c5811149 0x25fc2c081c982d6) (w 0x2c400185810d3e 0xb9c319866884b7 0x3b434f80c084bb 0x30612d800304ba))) (q (q (w 0x13d412dc7e712fd 0xc2c0825d8a02 0x257c12d40c18182 0x34009875c84b7) (w 0x2dc12d4287802e 0xa4e34f88e505c2 0x198425e80cf1201 0x212407680b110f6)) (q (w 0x5cc0b5886d0fee 0x266c464897f02c2 0x44c22782930d3e 0x1a7445280c10c3a) (w 0x2292060c69d04ba 0x30404040cf8d3a 0x8341184081822e 0x262c2b389848183)))) (q (q (q (w 0x65e2be81968463 0x60e4cf81830111 0x212c3fc85010295 0x26040b5817313d6) (w 0x2a44658183022a 0x45c000893b11ce 0xec44f840a98102 0xb5c00181e90766)) (q (w 0x16943ab414b81e6 0x1a1c4e6872d1156 0x2dc136814b0d1a 0x15e430e86390872) (w 0x203407982d70006 0x67c060414b8542 0x1abc480851b0a32 0x232445286391926))) (q (q (w 0xc2bf855d0b0a 0x13d412d40c1875a 0xb8405b814b0182 0x2a4001857f11ca) (w 0x269a054c081022e 0x1ac31c81e90282 0x40c582d301e6 0x2b7a060c1170102)) (q (w 0x8341a6825303a2 0x7844548315034e 0x5065cc818700d6 0x16b40a0818b03fd) (w 0x304481827901ea 0x45c08981e1043a 0x405483150102 0x3d60d186a88183))))))) (q (q (q (q (q (q (w 0x2a418a855d03ce 0x224040844f075a 0x44cf80c11196 0x232407a898a8113) (w 0x161418a83ad089e 0xc2ae85790afe 0xe04080a90112 0x2d5a040c2cd18cd)) (q (w 0x1a9c000c0010006 0x2261268a128007 0x1712054c3250aca 0x211c23940c18aca) (w 0x2aa44df82ad0b5e 0x10e43b5876313fa 0x82411241178c72 0x52e3c780008283))) (q (q (w 0x24a0c1c08512a1 0x1a940c1418b8aca 0x26540548a0e833f 0x7fe352800083a3) (w 0x7fc31c81d10001 0x896352898a8413 0x416c819f0412 0x74635281d0833f)) (q (w 0x82621685090a29 0x67c0ffc1ff1191 0x96e33688b6833f 0x9762de84eb0cf9) (w 0x67c0008a8314d9 0x67c0ec8000833f 0xa4e1fd8882833f 0x2ec37c81651091)))) (q (q (q (w 0x1a0412d8684854f 0x18f45bc425b861e 0xa4e149867c855b 0xb640cb87ab0449) (w 0x2b6215cc4390002 0x2117c5bf045e 0x65e21c8197044a 0x1c8427c89bf0559)) (q (w 0x1dfc4ea814109a2 0xc7c18881170d8a 0x3c4074836106ce 0x1ac11c81c30506) (w 0x208412d8571071a 0x22944cd8937132a 0x18ac00086710872 0x43528139032e))) (q (q (w 0x3c60b2850d09ca 0x9b410287210601 0x21244808571071a 0x286c3528439132a) (w 0xb640a582b901e2 0x1a9437c40f18002 0x1a9415341178002 0x29bc0a580f10002)) (q (w 0xd7c0f140f18002 0x50664b86e08273 0x7620cbc4e504b5 0x3c6000819f01e2) (w 0x16d20cfca690001 0x190413a41e38aea 0x9d6320835c840b 0xba2040c61f0101))))) (q (q (q (q (w 0x18f4299428386a6 0xab61698a30854f 0x2aea15cc63f1425 0x18fc17742c78592) (w 0x646313819085ab 0x25216cc49d07b5 0x124c20440958156 0x9616480248157)) (q (w 0x1c1216dc4a91139 0xd4401e42dd8592 0xb961a887c4807b 0x932173c49712bd) (w 0x18f460f424d8592 0xbb62b2879685d3 0x12177c0af0e71 0x12840e140058aca))) (q (q (w 0xbd62b18c868387 0x196a10fc18f043d 0x181c23183ff17fe 0x195c30184df0cfa) (w 0xa9e2b182a685ff 0xb7215cc2c90571 0x2c417342dd8c52 0x9362b2824c85cf)) (q (w 0x12177c4a305dd 0xb2410f40058c52 0xc1e0358542843f 0xafa187c3651279) (w 0x69c06e833d012e 0x191c55c8acb0532 0x32c505432b84f2 0x3cc0e140cb863a)))) (q (q (q (w 0x1394519433380d6 0x14c43424335863a 0xcf618e84e51572 0x26521a2cb530001) (w 0xd46000834f8d4a 0xaa439986e91395 0x3cc19283510376 0xd140428001059e)) (q (w 0xd4e536800086a3 0x180c329435186a2 0x5b435f892286bb 0x1dac3b1873514be) (w 0x6ec21c862708b2 0x231c25e834f044a 0x11b40a586570c06 0x2a0c00087a9059e))) (q (q (w 0x286c1a28351010a 0xc3a167c1ff06a6 0x161c352898b1342 0x4171806b0872) (w 0x3f41954345852a 0x2654452886d0386 0xcf435286470226 0x113c14a83450b3e)) (q (w 0x257c03583ad0872 0x2d4c0a5800105c6 0x6944c840fd8002 0x116c1c3803d130e) (w 0x9d42f488010362 0x1b3c4df830f0552 0x1b8c37084f913fa 0x3cc183833303d2)))))) (q (q (q (q (q (w 0xb8c03580fd064a 0xf631c80010872 0x407eca1b16a5 0x190c2cf865a8387) (w 0x7a63d583ad0cae 0x26541c6815b02f9 0xc9421c86a50542 0x7a43d4865b0aba)) (q (w 0xf400081c30296 0x160c2b88994807b 0xb3c01e81fe82fb 0x253400f403d81e2) (w 0x432d855d0b32 0x9a0f4c03d0387 0x165400f85a10b4a 0x7a432d84390aba))) (q (q (w 0x1ea2013c001007a 0x18e40e8403d892e 0x7645738a6f010a 0x9c2498a6d0f1e) (w 0x766541881883a3 0x164c11241e99022 0x20e20ffc1d10cb6 0x1cb451c830102ca)) (q (w 0xc943d5894b0572 0x2354478894904da 0x7a450d81ff1172 0x124c3c78ae703a2) (w 0x25da0e8c027092e 0x2a0c47b855d0126 0x21450d89790cb6 0x24e45f894711b6)))) (q (q (q (w 0x7a652f8709043d 0x1e64157846f05a9 0x7620ffc1bb0e5a 0x206c50d88090316) (w 0x2c244028811010a 0x124c24b846d089e 0x286c5bf41d9804e 0x62c0b8891484eb)) (q (w 0xb3c0b888b2859f 0x24c04281d904ea 0x9c249849103a2 0xcc438e810484eb) (w 0x15940dd80f70a02 0x233c46f88550a2e 0x9d44688161115e 0x7440498a1b010a))) (q (q (w 0x41601384930922 0x62c32b86431295 0x41445c88d511e2 0x41601384931436) (w 0x196c2c981711225 0x62e24984910126 0x62c13ac1711215 0x74404981d9020a)) (q (w 0x24e01384910926 0x1e64154846f0a8d 0x9a082c63d0e5a 0x2a0c4e9403d807a) (w 0xf440583150cae 0x9c24b84931022 0x1b432b403d8126 0x196c48885930317))))) (q (q (q (q (w 0x124424989470f1e 0x4ac172854683a3 0x1cc409f879d024e 0x2d2c436836b0552) (w 0x26e40ad845d0322 0x266c42486ed13fa 0x189c28b86a5020a 0x8940dd83250872)) (q (w 0x18b450d80fd069e 0x12f432d855d0c86 0x195c301846d118e 0x274c17c8a6f1506) (w 0x195c0658ae71506 0x32e2498a6d03a2 0x56c0dd81eb10b1 0x1b448a88b311d6))) (q (q (w 0x190c32d8a1b1506 0x74406582750cae 0x9c2498093007a 0xf41248026807b) (w 0xf44f289468127 0x32e01384910926 0x4fe4a886a504e9 0x124c04980cb13ca)) (q (w 0x101a013c03d004e 0x9c0cf403d93ca 0x32e5e185468127 0x29a20c8c6d30dc1) (w 0x125c4118b7d004e 0x9c04984911302 0x208c24889bc804f 0x17f45714093892e)))) (q (q (q (w 0x76607986411132 0x7ae24b8491102d 0x8960dd89fb0d7d 0x294a13ac1eb0295) (w 0x236c05d883f0f1e 0x9c0a5849103a2 0x124400141d184ea 0x4da001c1d11302)) (q (w 0x1a1414e866d0466 0x139453a831d07e6 0x6b40ad8110826f 0x203c14d8acd024a) (w 0x44650d86570c12 0x405886a51091 0x44400081d18f52 0x9c052813708da))) (q (q (w 0x1df209bc0f10006 0x51e05281471436 0x17442a981b11789 0x5c0c281da84eb) (w 0x29b403582750026 0xa840008ae7064a 0x2f6c154418581e6 0x76c0dd834e83b7)) (q (w 0xc94536806b02fa 0x457380f3030a 0x180c306860b07e6 0x65c3d48a6f14ea) (w 0x6a457c85bd0a62 0x180c342817f030e 0x139453a831d053a 0x15c45a441858002)))))))) (q (q (q (q (q (q (w 0x2a0c40841978376 0x51c0c281d083b7 0x40018027014a 0x2d2a078c13701e2) (w 0xd3a0a3c15b0d4a 0xc9421c8147032e 0x1eac07e8a6d14de 0x4dc0788a1b1506)) (q (w 0x222078c0010006 0x159450d85f90662 0x2140ab881b0c32 0x206440386fd0c72) (w 0x22657388051022 0xaba07ec6a50ec1 0x22209bc13b01f2 0x4ee24b849302ca))) (q (q (w 0x51e46780bb1061 0x56e41c80bb11a9 0x59646f80bb1085 0x61646e80bb1081) (w 0x190435280a911c9 0x93442281368153 0x2ec05680bd04da 0x19042288493092e)) (q (w 0x2a452685650376 0x59450d81470a1a 0x614249815b010a 0x20b405d89e68153) (w 0x9c044813b0152 0x124c24b800315ce 0x1ea4405408981e2 0x124c052828500de)))) (q (q (q (w 0x11b40448111092e 0x9c0788003014a 0x76c541813e80df 0x3c424b849300de) (w 0x125c0cf406f8006 0xc3b8806f1046 0x45c013400380de 0x231a037c0030492)) (q (w 0x180c05d801f04b2 0x195c2ea855d0b2a 0x40a5850d0cb6 0xc037802708da) (w 0x279c05d823c8113 0x1bc04484910926 0xc0f0802708da 0x1be0e18002804f))) (q (q (w 0x189c1b28bc70f31 0x168c4c88987054e 0x1bc32d855d003e 0x44f2874515da) (w 0x1be0018027089e 0x9c03784930079 0x170400640038006 0x24c001819e804f)) (q (w 0x1f7c45c40038006 0x12543508000807b 0x15bc46440018006 0x15e446040038ace) (w 0x90a01ec7df007a 0x21d2037c3a9181a 0xe7c1ac4089821e 0x2a649282308127))))) (q (q (q (q (w 0x237a056c60b0d01 0x252a05dc8e50ace 0x74a05ec9510ace 0x3c60c78a391372) (w 0x472087c9cf0239 0x28e403a411188f6 0x45e042896280eb 0x20aa09bc653134d)) (q (w 0x112451a413b888e 0x13a4618413f818e 0x2bec01a846a828f 0x3b44f5414b86fe) (w 0x1945b4415b823a 0x27ac076811902cb 0x61648e89811196 0x65e4c68b1101e1))) (q (q (w 0x1e441dd85e30a59 0xa4416f872506d2 0x714074826f0dfe 0x253c08f81f103e6) (w 0x63c37187070ea2 0x267c4c681970c52 0x3a62c1806b1276 0x7f40178233035d)) (q (w 0x19ac59c882a833f 0x2fdc04941c38c1a 0x184c30a8281106e 0xf4422383c48127) (w 0x7161bc807717ee 0x2b430786f10aa5 0x7460e7864b0d02 0xaf401780470e95)))) (q (q (q (w 0xd1c1a581771496 0x192c0e8830b07da 0x2bb445484df039e 0x10fc0f1875a82ef) (w 0xaf20e9c4770aaa 0x137c0e88093068e 0x24e2c881cf0c96 0x26320e7c6290885)) (q (w 0x7462ae858900ea 0x11dc2f68441007d 0xa8440684f50652 0x9b432082af0372) (w 0xedc0038138807f 0xe1c20c83a50b06 0x161c0d281370aa6 0xeb432189770a36))) (q (q (w 0x4e62868198826f 0x142c20e84170ab5 0x696301860b0cd6 0xd5a0dcc4a316d9) (w 0xdf41f38013002e 0x15dc4a441db86fe 0x4820f9cac112a2 0x3cc15842318dc2)) (q (w 0xcbc0d98a90847b 0x90e13081ee8367 0xe3a07cc0f9170d 0xe0c61b4249841a) (w 0x1a8c0c189a6849b 0x4120c1c4990936 0xa2451c81ff0d16 0x6ec13685650a2e)))))) (q (q (q (q (q (w 0x45624d8114820b 0xae20ffc9e5180d 0xd343d083230e6a 0xbf412982f9004a) (w 0x212416381050606 0x181c54180cd1316 0x208448d82c90cae 0x18e43518a0f132a)) (q (w 0x127408a81ff0306 0x1264564850d0f1e 0x196c26d8af0804b 0x196a066ca21065a) (w 0x33408a410589b6 0x9624e8499004a 0x18a417685d7154d 0x118a066c517031e))) (q (q (w 0x172208ac4d9088e 0x64408e41838376 0x7fe079826d0376 0x1e740e780b9043d) (w 0x1cb43988a390e12 0x20212cc2c904da 0x206166811d0e46 0x11dc4e885ed051d)) (q (w 0x1b8c3708a39137e 0x3b40578bf904df 0xa14411888d04eb 0x9be137811c8523) (w 0x60a13ac2e104e9 0x854399418381ee 0x85607b89cd0596 0xa20ffc0af03fd)))) (q (q (q (w 0x22c05c836900be 0x1b5c18480830326 0x4ac09383d303ee 0xa421183628053) (w 0x17e07886e28053 0xa5a041c0f31565 0x19c4a9408b8336 0x8441a040b98ff2)) (q (w 0xb2404d4127841e 0x4742f98afc8137 0x36c234419384de 0x5c006801306b6) (w 0x66e2de81db07ce 0x19f45fb8be108c5 0x856198821483ef 0x1c343948023039d))) (q (q (w 0x63c00280c10f2a 0x6ec13686290aca 0x8e106808e800b 0x12e4131805d0621) (w 0x3e40d982210652 0x1454881ed040a 0xb74163856504b2 0x203413686410376)) (q (w 0x73a02ec18f0542 0x325a047c0af0e1e 0x28e436789bf007e 0xa2201fc6e30dc2) (w 0x3061368005125a 0x162a07cc4e91865 0xb6417487770d16 0x13d428b8563071a))))) (w 0x20581e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,92367097765991),(2,32644797613768524266119209),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,51081027056884454653599809),(17,4990042273253989795651649772257442),(18,1139527810223382615),(19,9335119974269313196165),(20,1388572190055578153659747486623246455219821742190058298094996213063686),(21,792726454290980997),(22,8117526773515532419205),(23,1044931881915957381),(24,1044949476249747589),(27,70126147164364328548991125),(28,8265100717857529208985),(29,15099961385),(30,1026930677478531177),(31,25668804577164683203320776468117646953780466597908),(32,108203214755541699262603271),(33,13909241379132213985288),(34,1013416030305058846),(36,12138353931013465473032),(39,1108007568553951367),(40,1035941177416278183),(43,1572985),(46,152464114740862861127463512146516010934301),(47,5699983562780755248014565010907156),(52,900803498021822473),(54,1139546510713168053),(55,109962438058089),(56,981897982155816976),(58,1032474637598514405937420509204),(60,106113140654176),(63,386578382959305066761281567924922548912145),(64,299608088088950564330819207188),(65,693273021577830176429269262353),(66,16711999689),(67,389300641935232441916208542080267184160785),(68,92369916469353),(69,846776247694762153),(71,2048741264342649994426199587364886),(72,139104932602037),(73,5132021626031959034573589572821154),(74,130869245478019521155612691),(76,7342691439533838475398),(77,92362802389045),(80,100067639189659),(83,991339),(84,126459139006569),(85,31133566511758590756855830),(86,139103456428220),(90,1835129),(92,9150485859658302169097),(93,1035926878462746676),(94,1035937873579024456),(95,6235476935654773530676),(96,6247608631146257103082712321138729),(101,93998336375069806460190758),(102,19608405107635383501797767667538796582),(103,1335417),(104,990909029500002437),(105,122060220211335),(107,1031445275242373253),(111,954862087519273109),(112,74962182511230070920511590),(115,2150098843603716468584700197396484),(116,12706374318629132948923248738501569635378247027882438718332948),(119,767558489956262898957153460249),(120,8458391268877382425671391185805332),(122,70126147101307335890870441),(124,1139548158973976733),(125,1040455223679312073),(126,864771401797632113),(128,15643230826159879274527),(130,1121513417351692441),(131,1013428127148531847),(135,2393557092557860895834081440481300),(136,232759326963731765110260285460),(138,139102919499972),(139,1040448075644993620),(147,105015575683230),(148,136904230830134),(155,16472666025487030271735660093073206624962457079615995014094856),(156,123708010381336),(157,9150544443292870344824),(158,92362802372633),(159,139102516387987),(160,695750715082163462507994734617),(161,102265185853589),(163,1139540462392582301),(165,8560320698775479427205),(169,3434472669205577010997255577311417814017540102),(173,46528010187188388061079208432706461716),(178,74961702720200879661850633),(182,11437373169657520111647),(187,5132024103725869110657047690813560),(188,13872496536165005303833),(189,1139534415213011092),(190,126450884223017),(192,9076667379610442629270),(193,8376890210369236453171560085528607),(194,46528010306037885682541307777423450132),(197,1139547610224795829),(200,84931392511760914035556374),(201,1906764406486521684917171431587860),(203,567633029890094203880265632958585738960916),(204,106109314777112),(205,42041642864817066882996140408101372056),(207,71637415128336662732808358),(210,76473819396604421326815390),(213,810742502202318980),(214,1026915284316102788),(215,1026919682631049348),(217,93696104703966975753576489),(218,732891937394506637977682247687),(219,2150190453584585897409895756611588),(220,1117002664724062233),(225,76473819473160116897390712),(226,5030612053894037561679027683500152),(228,123708011053084),(230,63777589254200074196631684),(231,93091014604860055328464916),(232,567632198818368116150908058314126972493844),(233,266422067352974076714173375407685570973149247089852420),(236,17282053251296826546188015769621938201),(237,1031444175731146949),(238,2109588500407897883211960756109320),(239,1035923583082487942),(241,13134590742770001485897),(242,262470492295739760873408970758),(243,1117018059967373385),(244,8621046651157975999391358970568708),(245,1008889885388103765),(249,125357748199465),(250,1139548159443828909),(251,76473782489603825691410632),(255,19608202243920428364471430647598260249),(258,2089338282383755844947130320330777),(259,8560320698774204096645),(260,1013430876330598559),(261,1121519459363487840),(262,869299743725289634),(265,74960337616136971368841336),(266,26599578012717785949642777),(268,102266259734690),(269,2040039),(270,1116958685332578345),(271,7261835529744121302002566739337220),(274,279805582444872575684694056982),(275,16644833400),(276,1117016415599001630),(279,9335097462319832858797),(280,15200513464291882614792),(285,1035920281392980070),(286,819741999438700567),(287,125355600846953),(288,139103322202300),(289,732894659248524227467725119496),(290,2352987321590326626471749871632392),(291,102762421323924269040902169),(292,8523265057398753345686),(293,272378244514564321168350371862),(294,626466576952114668314256015492),(299,76473081355682694657548450),(300,93997782959210404992327709),(301,9335083946569658286237),(302,1139548160047816861),(303,1121518367436087446),(305,277330607695589446404865884176),(307,1139516821348917417),(312,981897982156013608),(313,981897982156111924),(314,20106966993339410438466835027513810969),(315,93089354384378223936118804),(321,32039670540121858879045636),(323,981897982156275784),(325,11363464596172608667668),(326,810742502202318997),(328,2765521099626134241445978514297290581627625501),(329,1139548159980830929),(330,16712007863),(338,8376892688969619483514553105850423),(339,13208364209366677250121),(340,11437260579666835849238),(341,93696104726487173115076646),(342,93695551328666361425813529),(345,1031430430090764457),(348,11437445230550093045801),(349,104465886920854),(353,1107989974220185750),(354,465545827166514644037136952800634645184599),(355,3800484172986658979881),(364,12618009843414642122777),(365,299617156656046268773577433113),(366,10957829906074121445417),(367,1769950938648330244),(371,3210116305582194663449),(372,2231322579063310946033274303594518),(373,13208377720165559361609),(375,299616552193145460409961259033),(377,2292169807873896990894045488398344),(378,59489605696771159777096836939048624165),(381,1121496923871510628),(383,139104932864213),(387,5679292592766211999118377204523028),(388,1842008532686258180),(390,136352327729265),(391,102762421305909871135760404),(392,1787965337157812228),(397,139100369068205),(399,1823994134176776196),(403,812120101421584147896101642248),(410,9335079445719279796381),(415,1112515014659842217),(426,9335097462319430082761),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,16846364904),(441,990909030104408265),(448,74659729681894429093699748),(450,1026937276964839556),(453,108203214796074095909396553),(458,9298203974172413624516),(467,1035941177416278150),(471,869298644079460514),(485,9335079442971306139816),(489,15053020595190753755202),(491,923326993851793540),(494,932334193106534532),(497,986377388634980484),(498,11437733457627709693977),(499,119860593524899),(502,1139516821281816738),(503,13134604256868827963460),(507,139102516814029),(508,968374537145360519),(510,139101979844796),(518,9335043396581027332258),(528,12080619572),(531,9150287705672744869909),(538,15436906723),(553,65894390187793823386845316),(555,12544200349672429617172),(560,1117016415599001628),(570,12617996333166656798742),(572,74961850249144416401670215),(576,869296994543542434),(580,122060220711062),(583,1013428127551529110),(600,1013429776953188487),(601,75262384554053699334561942),(603,126035128804232467466305562),(608,87418691125276),(613,8523332621290513662121),(615,1139540463198052540),(617,9335043399330074755220),(630,16912425057),(631,19275996696640531701773550594036367368),(654,959382182505652371),(661,1112516666678870180),(666,626466879183569571970475663508),(678,136905171460325),(679,10201538584),(724,626461740068109465145184551058),(725,11363577188362450542617),(726,103366241173637),(732,107599010100150317097787465),(733,11363739315200122454036),(737,130307430383788),(745,16040902862),(749,12618036865012607426579),(760,19275672138467954986326441731159171092),(792,124824616379946375282081811),(817,2109620692288900960889202582781972),(823,1612350795918647366),(839,59488916131983744046680402108340305943),(854,16912449601),(855,125357748330601),(858,262470492037476332793191841836),(859,11437233557518174904345),(863,13208377720165559099433),(864,8412679160296561352741),(865,107598678076773038304157764),(868,3514711),(869,2474746158744072567562368006471718),(870,2089320948503085798942478038278166),(871,3383607),(872,136900540080200),(878,107598678058758090038738980),(879,136353804632183),(882,1108003719121903763),(884,3514649),(885,3247009793181334364185),(886,3416349),(889,3514655),(890,3547423),(894,810733705034899477),(900,3481897),(901,118210789040275),(902,3547433),(904,14362320982),(906,136905708314793),(909,693273021577830175329086578713),(911,869295345544487036),(913,2531609),(916,3547445),(919,3449143),(922,3547447),(926,80273342496875),(927,2064505),(928,1026940575633997924),(929,6896306497859711949325325142630420),(930,9187509989583680348329),(931,10846928735012546469897),(934,981897982155915292),(937,3481929),(938,3514697),(939,126035018231867610875183154),(940,103366958002694580072947734),(941,14610298737421724516418),(943,954843394345042004),(948,3514709),(950,16644571256),(954,16912769137),(956,1134987379439861884),(957,80273342496880),(960,5829873772402676318229),(961,9335169517714511872120),(962,963850593599782998),(963,819735405523927094),(964,1035908187637710950),(966,10604191774),(967,1835073),(968,3481957),(973,3137895),(974,3481959),(977,7859209291242790887558),(979,684627416702812184),(981,16711999717),(982,1139531664957284500),(983,1008926177124515936),(984,810728206269186100),(985,657604719426961424),(986,10367597124669789364246),(989,626473527094873226878360297634),(996,74961592138865116760277112),(999,17282012686477014263275389263913598984),(1004,9297978755151536250903),(1006,15100747897),(1011,123708011053086),(1018,122060220588179),(1021,732891937394506634678811959313),(1030,1491011),(1043,16913072200),(1045,1117012568181407864),(1050,8264843990133075779605),(1063,8560320698774741164228),(1064,711649014467035166),(1080,19275996696641136275363822350881030152),(1081,1032468592268291441402105470996),(1083,136354475253880),(1087,1022571721747150195846537592854),(1089,1139548159980830924),(1090,15033409632),(1091,1139536065151541396),(1092,524947029663407545646492221465),(1096,74960817064825511073480744),(1098,9334921796642577686697),(1101,2454463747326441678224943078383636),(1103,1117009261793714201),(1105,299612924825269208975067521044),(1107,954848886466486293),(1109,28409253977494771330067935834976720441966164361236),(1142,1031445275377049801),(1151,1139540463197888669),(1168,1108007568822427798),(1172,125356406153333),(1175,16913268832),(1176,125732749883475806565105720),(1177,1040432131183288470),(1178,59157542118928731860879054290394054676),(1180,227807566732794260516570824712),(1191,693273021577830168731614085127),(1239,1035927977974374454),(1242,9150431835156351197269),(1243,1572989),(1244,3416421),(1245,232759326963731765110260285448),(1247,3383639),(1249,2547993),(1250,2393542229418227824044283816755220),(1254,11437373172956055117849),(1257,1139546510713127093),(1260,959382182841196677),(1261,762606125262424593148619759641),(1262,9076811512392852299974),(1263,139104798736604),(1264,1134975282261262366),(1266,16711753897),(1268,16912449560),(1269,1116958684728524830),(1271,103669669072943054303297556),(1274,2548021),(1276,16912449633),(1278,3416405),(1281,11363577185613537116185),(1282,1040449725517078678),(1283,164715941505293788072680647035595744682004),(1284,16913268860),(1287,16711024694),(1290,2040023),(1291,136902620135496),(1293,2039991),(1294,138555109081185),(1299,1139548159443738805),(1301,16712007895),(1307,1044947826982305928),(1308,3416373),(1309,1116972980930379896),(1310,84931318742799567664070676),(1311,2089306085363452767678477977698312),(1314,2924885),(1317,855784546259771542),(1319,1013427574170894400),(1320,963854439339966528),(1326,139102986403949),(1327,3383655),(1329,1139534415481462938),(1330,15033376864),(1332,16643981377),(1333,1130538760830238870),(1336,107598678099293235598630948),(1337,13208332683068834390054),(1339,26598434314576969620201480),(1341,36572293687334791498874900),(1342,136904567349449),(1343,106115489980583),(1345,16711983305),(1347,93091568025198314727579684),(1348,9335115476717939490980),(1351,9335097462319832735908),(1352,93696104730989123407880230),(1354,15436062822),(1357,9335160511064878760114),(1364,3547417),(1365,15975276715387683766280),(1367,810733700538114069),(1368,56498437090246746967971529794016018452),(1370,8412616116498780954676),(1371,93392766444417794764382230),(1374,12618036865012607475737),(1375,1031427681043259565),(1383,93090424309049696622772249),(1387,756683907134595081),(1389,71335183677961894102401192),(1393,1785067471473744751977227037753366),(1394,138551351017569),(1395,15100870713),(1396,2352987321590326626488792503205908),(1398,16711999657),(1400,12080390196),(1401,14362091606),(1403,84931318724783519685705748),(1404,136905708314825),(1405,8560320698775009263749),(1411,1108007568553975958),(1413,1139534415213011140),(1416,1117018059497611305),(1418,1139534415213011077),(1419,2292130184724515444332984201846804),(1420,732894658104826098746225115161),(1421,76473782476075430529114247),(1422,1013431976714690761),(1424,12214837302),(1425,16644243480),(1428,12214804534),(1431,126458065182804),(1432,963880278937100359),(1433,16644022392),(1434,16913465464),(1436,1139527817807634633),(1437,138555109081201),(1439,124807187701924),(1440,812122821762932697843544236040),(1441,41211057931422660685249863994376003623),(1442,1013430327111630998),(1445,819742001116930071),(1447,108203214782563847118823462),(1450,16711983273),(1452,999917328266616967),(1454,7261716721353962852075719434764389),(1456,1139534415078768788),(1457,12080586804),(1459,954842291477291049),(1465,614092617205122999913261350983),(1466,1117019159479066735),(1474,1121500773102297238),(1481,1139516820879220884),(1482,2454463750953809558981626464223240),(1483,107598678076773038438522948),(1484,1139516820879220900),(1487,812120101089506725772310945817),(1489,1040449725718405270),(1491,122060220710935),(1493,981902380337037398),(1496,968389382095954055),(1499,17281931556834972879224919380707123208),(1500,812120101569158100485777981445),(1501,732891939128536614101445804040),(1502,2031713),(1503,8412674679794329354372),(1505,2941239),(1508,11474127029171845758984),(1509,1572961),(1510,14227873876),(1511,16912351329),(1512,2064481),(1513,1761377),(1514,119860593524848),(1516,7895918079571503816727),(1520,1067478469435760772),(1521,767558491468895913001336619015),(1522,9076653868811560542377),(1524,138549740314664),(1525,1013430876867518665),(1528,16644374568),(1531,120960574963845),(1532,84628054252211733247762454),(1533,1139548159779528892),(1537,136900472651816),(1538,16912810024),(1540,8412530547011919970436),(1541,123156577525800),(1546,990909029500035205),(1552,139104060407987),(1554,8458066897759923964227587458506773),(1557,1031445275242807497),(1558,812122821762932697843544301585),(1559,762606126184779812882075762717),(1562,1031441426750709908),(1563,1139534415078768836),(1568,1108003719927685270),(1569,11437512780696078508057),(1572,767558489956258394258014412822),(1575,130307430326444),(1576,1121518367436087431),(1577,1139548159443837125),(1578,84628054328774575912042513),(1579,2039913),(1582,1139528917520589001),(1583,936859236700815465),(1585,138003609215111),(1588,1031445275242733716),(1591,609133602644441524198700105860),(1592,139104060408019),(1596,9298122900031526633561),(1597,71637415128354257066598598),(1600,981901280825409620),(1607,981897982155882520),(1609,126451958227017),(1610,113643491687322916674248729),(1611,1022566885453503855081363529753),(1612,9335047858390890127381),(1613,1013427028241260745),(1618,2454463750953809558981626464223252),(1619,255046176938117856474140295190),(1631,13872496542763149099064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec00285e10199 0xabc2fd80ca819b 0x17c18340cb95c6 0x1b340ac8b4a80bf) (w 0x1744c58a8312a2 0x190c07c89951092 0x13d441086570c06 0x176150891b1336)) (q (w 0x59c1af8bb70fed 0x1ac02f80a508d2 0x2654042895103e6 0x3e42d8860d000a) (w 0x23c42484e9028e 0x23e079826d1316 0x254407c859306b9 0x3cc0ff86cd1092))) (q (q (w 0xfc18341f3811e 0x2f5201fc0f309ea 0x16f42e881ff8cd6 0x212456d825b01f2) (w 0xfc64c80af045e 0x161c2a6851b12a2 0x23c0f98995010a 0x13d431c809b00ba)) (q (w 0x232448d88a51336 0x2ef401286a3141e 0x12ca01fc50d0f1e 0x1014014405d84ce) (w 0x7040df814d029e 0x329c37a875317aa 0x26fc42484d909ce 0xcc44c587770ee6)))) (q (q (q (w 0x165423a80f903ee 0x180c30389010aba 0x286c32d8b4b10da 0x13d441081590cae) (w 0x2cc44a8899b126e 0x2bb44ca846d13ca 0x3e45fc88488053 0x1ddc38a8aa90c06)) (q (w 0x3cc16582d91316 0x27945988951040a 0xa4576899508da 0x1a8c286878f1236) (w 0x945de8af1007e 0x21b419d805c811f 0x17645280e301da 0xb7c43684410129))) (q (q (w 0x1d1c3fb86ff02ba 0x46c02c806300ce 0x2565548937015e 0x59c3fb8067064d) (w 0x173c3a980951092 0x329c17487770ee6 0x157428b805d08ea 0x23c480829505f6)) (q (w 0x26544a88b310052 0x1a8c48d8aed13ca 0x2bc401f81e109ea 0x94286846d0f1e) (w 0x17fc0654025977a 0x24448d402983b2 0x945de86a70d46 0x1ca44a78152804b))))) (q (q (q (q (w 0x9d201fc7c11552 0xa34234405d8a02 0x6ec539408f8a7a 0x2e642d681ac812b) (w 0x43a065c31504f2 0x5040ad410f8a02 0x2d0a0a0c5010662 0x53607b82a90362)) (q (w 0x176251863300b9 0x53e251849f1021 0x56e26f8bf70499 0xcfa014c0f30051) (w 0x29944c041ad862a 0xa20ecc025037f 0x220a0f9c1bb071a 0x2bc0e4420583fe))) (q (q (w 0x8be4c580f10393 0x1ee411783cb11c9 0x208430d822f8ca2 0x18cc26f88c91316) (w 0x5c434e823f15ce 0x128c2a7424d83b2 0x9360ec8171049a 0x2bc30f803f1929)) (q (w 0x2124472806f0472 0x289c61582f907da 0x19ac223868101f2 0x2324573863309be) (w 0x128c452899b126e 0x182c306808e807f 0x133c33e8317062a 0x2f540ed85bd011f)))) (q (q (q (w 0x1a7426f8821007e 0x76402b824d0fba 0x186c251822e807f 0x18cc464898b1042) (w 0x137c0b8823f15ce 0x8be0ec80570d3a 0x239402ec05d0fcd 0xbe418c83151092)) (q (w 0x2aa40e48122849b 0x18cc4728c950f82 0x1ac03784a315ce 0x1a043068c2b12a2) (w 0x72641088c909be 0x11b40dd8b310051 0x183429a84d284cf 0x156a137c4df0d02))) (q (q (w 0x75e2e881d70746 0x265413380231201 0x36406483dd03ae 0x86403781c904de) (w 0x1834307866d1856 0x1a0405685bf0c06 0x2084251824d099e 0x2b9c31988c9114a)) (q (w 0x15c34e84df02e2 0x8e0ec803f045e 0x212447282ef0fcd 0x2f664980bc807f) (w 0x187c34e816b007d 0x584285403f850a 0xf64117c5150393 0x11b434e820507ee)))))) (q (q (q (q (q (w 0xa5a102c1d909be 0xc5451381a30c1e 0xfe01f88e484cf 0x16f40ff42758d3a) (w 0x7fe26f84cf0d02 0xbe418c805d1091 0x99c34e88e503fe 0x137c0b8854f040a)) (q (w 0xfa02ec02303b2 0x93426785c30116 0xf54441860f0d3a 0x1740b880230a9e) (w 0x9d201fc1d909be 0x8c2a7803f04ce 0xfe0ec84df02e2 0x10b42a8841d0a29))) (q (q (w 0x2a435781ff8732 0x72c2a942058aba 0x30ac10c80bd0ba2 0x183433682050b7e) (w 0x133c34080ad0c06 0xfc2ae869d049a 0x1740b880cf0a9e 0x15c01181d909be)) (q (w 0xfe04b80da8047 0x1766158b1d0275 0xf440e284491121 0x15d446589531672) (w 0xa4c4c68b1107fe 0x15744d384df1106 0x177c0b281ee8277 0x1f540d286930362)))) (q (q (q (w 0x1cc439a89970e12 0x2b9c465814d044a 0x208c079898d0c72 0x269c352891d02e2) (w 0x1974305860308da 0xcc420b841d09e2 0x19ac415850910de 0x8c0ec84df1106)) (q (w 0x22c2e184ce829b 0x137c441860f062a 0x15442c8815a8117 0x1f5434985c7132e) (w 0x22c47389cd0e6a 0x105c4378331029a 0x18e42788509083a 0x1a9448e81711046))) (q (q (w 0x18343058603134e 0x220c335882b0cba 0x53601181d909be 0x5960b580af1095) (w 0x6e44a988e700be 0x17e4658ae71046 0x134c052814113d5 0xc5426785c30466)) (q (w 0x263448e8ae700be 0x19ac4158b1d0372 0x17e41184df1106 0x5ac425821513d5) (w 0x17c04588e70283 0x20ac0a68b1d0372 0x137c01288830cd6 0x1a9448e81711046))))) (q (q (q (q (w 0x17e01181d9134e 0x269c35281c91239 0xf54011846d03b2 0x8c20a6c05f07b2) (w 0x21bc2808331192e 0x254c0dc816100d6 0x2b9c0b8882301e6 0x10bc28a41a59196)) (q (w 0x6e40128140838b 0x7140a0c1711046 0x247402f84df029a 0x76401189a70d4a) (w 0xbcc5b981dc8393 0x19c2158a7f049e 0x12043fc8219069a 0x19b40b985c1014a))) (q (q (w 0x133c05689d30f5a 0x7244738315144e 0x7144a981b9034a 0x137c079805f029a) (w 0x24740b888231152 0x8c0ec89a70d4a 0x7c42f28b9e80bf 0x1e843cf870d0eaa)) (q (w 0x53603582eb071a 0x63c0a6816501d1 0x254c02f898d09be 0x24740b888230372) (w 0x76457389a70d4a 0x239a074c0231196 0x137c074814d8796 0x269c352891d03b2)))) (q (q (q (w 0xda45a040e98046 0x26e44df875303a6 0x1b8c37086e702cb 0x3b405780670236) (w 0x239c42587f90a02 0x22c0b5817313d6 0x944a981b901d2 0x263431c899f1276)) (q (w 0x1a9448e81711046 0x19ac4158405134e 0x8c0ec84df1106 0x5360cb814c834b) (w 0x2b9c46581850dc6 0x6c43654185923a 0x171c15f82c10646 0x24c06d8997012e))) (q (q (w 0x5ac05281850116 0x2c744438bf709e2 0x1974335882b034a 0x220c301860d0c1e) (w 0x18e445484df004a 0x24740b88823131a 0x240c0ec89a70d4a 0x592049c02300be)) (q (w 0x1b8c37086e70712 0x239c057811b03ba 0x10ac179899704ae 0x1fe428080ed00ce) (w 0x5ac0b989eb1096 0x944a981b901d2 0x18e4454899f1276 0x24740b88823131a))))))) (q (q (q (q (q (q (w 0x240c0ec89a70d4a 0x142a02fc02300be 0x17c4f581c50292 0x11b404983d507b2) (w 0x1a940ec84df004a 0x247202fc023134e 0x7644d386a50282 0x26ea049c02311ce)) (q (w 0xe344f5850101da 0x1ac57381b9004a 0x1a9448e81711046 0x232c4a981d9134e) (w 0x174416240e98046 0x864106882b03aa 0x16fc307866d0cd6 0xbe44df84cf0d02))) (q (q (w 0x137c38d82910dc2 0x146c57388231152 0x5ac42589eb0a02 0x24c48180e9132e) (w 0x17c31c802511ce 0x24740b888230372 0x8c0ec89a70d4a 0x75c07489968127)) (q (w 0x28ec2df882b0432 0x180c336866b01b2 0x9bc06484cf015a 0x137c0498315144e) (w 0x1a9448e805f1152 0x24e01181d9134e 0x24c2de837d011d 0x1a9448e81d909be)))) (q (q (q (w 0x23e02f8023134e 0x24e114821508c1 0x239c0b888230372 0x3a626f891d04ce) (w 0x10ac0ee82f308f1 0x1fe407680af00ce 0x5ac0b989eb1096 0x3a44814141923a)) (q (w 0x23c13388e70282 0x254c0b888230372 0x24740ec84df004a 0x17c01189a70d4a) (w 0x5c401680da811f 0x1744158411082e 0x19f407c8a270b7a 0xddc08a860d0892))) (q (q (w 0x17c0478c691856 0x1a9448e81d909be 0x240a02ec023134e 0x99c0bb88e70126) (w 0x232c4cb898d0372 0x160c2b485751046 0x269c26f895302e2 0x70a02fc55d123a)) (q (w 0x137c301860b03fe 0x23c09d867c811f 0x137c4c6855f132e 0x36a047c55d134e) (w 0x3e4513814b02e2 0x30ac30686110892 0x157402f808f18d2 0x269c352891d00ba))))) (q (q (q (q (w 0x8e0ec84df0046 0x3cc4e6868d05d1 0x180c30381f680bb 0x11d202fc0230cae) (w 0x1e741c682a70d12 0x23e39986c90e62 0xc1a049c78f1221 0x9b40c780af15ee)) (q (w 0x3a616988db0c52 0xcc434985f708f9 0x1f4428080f781ee 0x1e7c3ce88650d92) (w 0x171c175838d02b2 0x18b432188f712f2 0x25dc4a386571436 0x244074411592fe))) (q (q (w 0x3a62508977117e 0xe342e3808f00b9 0x62c4bc88db0a2e 0x8c07980e915da) (w 0x1284012897f12ee 0x8c08a88170252 0x251c02f84e9107e 0x1760128093004a)) (q (w 0x15243ce81010331 0x23dc1c681bb0b8e 0x195c50d862d0416 0x4dc4bc405f917e) (w 0x1d4c15781b10376 0x11b437086e70d9e 0x9b432088bf0c9e 0x147c079812111b6)))) (q (q (q (w 0x4f445f806b0942 0x3b4432408f91b6 0x17743f7887f02ba 0x1b9c3a98b9f0856) (w 0x3a61c684a10dc2 0xaf208ac0af0245 0x96c53f860f0672 0x45441f831901f2)) (q (w 0x23dc323820b01d2 0x1ac2508893011e 0x25fc02f813d117e 0x8c4a3805d0a3e) (w 0x452047c02511b6 0x13a441f820b01d2 0x1284035813d011e 0x251c01188db00be))) (q (q (w 0x22fc4bf805d0a3e 0x24440118091004a 0x1740118b55004a 0x3344bf405d8f1e) (w 0x22fc47b88db0136 0x17e4f28a1b020a 0x16c412c8147107d 0x9b40dd8005055e)) (q (w 0xb4c46d863d01e6 0x2144bc88bf0122 0x24c4f28a1b11ee 0x25e431e805f102e) (w 0x8c02e8977010a 0x8c02e8a83004a 0x30da012c02318ae 0x1e74080405d8c1a)))))) (q (q (q (q (q (w 0x1a04297805c80bf 0x30da02ec4df099e 0x137c0ed819b18e2 0x4c1f3835a811f) (w 0x4fc06b860d04ba 0x137c0ed808f186e 0x1a0402e835c811f 0x15ac4a540d789be)) (q (w 0x230a074c17d12a2 0x3a446488b90ad2 0x8c17f802481d3 0x1e8439480c08047) (w 0x257446b80950136 0x191c321806d11e6 0x22ec4b1895b0c06 0x2562012c0230002))) (q (q (w 0x1b60008023179a 0x258c04ac69d12c1 0x40601180010183 0x456250864103e5) (w 0x9632780250cad 0x48648686a512c1 0x40808943004a 0x286c47940258046)) (q (w 0x4ee352890c826f 0x1f4450d80f711e5 0x14043cf879d0d92 0x58443082eb165e) (w 0x25741c6863d12b6 0x8c000896115da 0x40401289610276 0x4011894300da)))) (q (q (q (w 0x3de2b88114804b 0x2b9c08a81711025 0x250c03689610b06 0x45601180011176) (w 0x40408a87ab12b9 0x4dc0118001004a 0x48408080230002 0x25208ac0010046)) (q (w 0x258a09bc0230002 0x9408a813716aa 0x258a012c0230002 0x33446b41158d3a) (w 0x404042895d0122 0x1b457380250c82 0x22ec4b0895b0aee 0x452036c0230002))) (q (q (w 0x258403688f31436 0x258a036c0230002 0x401281371506 0x8c090806d0046) (w 0x27944b1406d8002 0x940118001026e 0x3cc5fc402380da 0x1b60d18b98804b)) (q (w 0x33641c857f1091 0x22ca080c00d06b5 0xcc0d54045808a 0xfb41a38be48067) (w 0x329208ac6150c0e 0x2ee2090c2e1015e 0x9843fd413780c6 0xe6c2c885568277))))) (q (q (q (q (w 0x4fe2228486827b 0x1942053c0a7133d 0x285405340438086 0x5061b283ee814f) (w 0x310a053c0a712d9 0x51409841478c76 0x2760a8809d05e2 0x81c51d41498d02)) (q (w 0x52e08383bf0526 0x5661ec83df0865 0x19ac0ac8c2b0525 0x52c190416589ae) (w 0x1224302868103ea 0x524096812f1242 0x55c33583d914c6 0x52e26b851502c2))) (q (q (w 0x258c0b2c44702c9 0x25cc0a5843282ef 0xf641ef81770002 0x52e26b815f0a2a) (w 0x243c0bec6a512e1 0xa4c57c8645030b 0x8c33584d702b2 0x57c0b085150296)) (q (w 0x1ac44b8414b89ae 0x5fc0d483e282b3 0xef41df89210a56 0x243a0c5c1070912) (w 0xa4c0c5819782b2 0x4b428a814b0046 0x55c097832102a2 0x1a0433e823502c2)))) (q (q (q (w 0xf7c219866b09ae 0x135c28a815f07b2 0x4b45318196825b 0x4b60b0814b0046) (w 0x4be33583d91105 0x1a040a28a6302b1 0x10c40ba80010cd6 0x4b426b83430a2a)) (q (w 0x54610b81308297 0x1a0417881430249 0x298c0a484890782 0x135c28a812d0cd6) (w 0x40a58159024b 0x14340928a508297 0x57e0758ca482b3 0x40c5c69d12e1))) (q (q (w 0x47407589ae8333 0x1ee42a784a9192a 0xa2c3938a390dd2 0x233c254815e8337) (w 0x18740cd88070176 0xb8416688088177 0x201c16b88ce8337 0x61c3c680bb0336)) (q (w 0x1a04149853b05f2 0x18b432683bd077e 0x122c24486fd0c0a 0x10c40ba8149144e) (w 0x51434040bb8a2a 0x298c07d80bb0337 0x52c0ac81990896 0x135c000812d0cd6)))))))) (q (q (q (q (q (q (q (w 0x122400783a68177 0x1a04178809d0262 0x3ee3178042813b 0x135c335819b14c5) (w 0x12a425288108297 0x65e000819682b3 0x27432481491241 0x5a40cb8a63013b)) (q (w 0xf7c05d843302e6 0x135c28a866b07b2 0xf7c04e40bb825a 0x298c09684d70cd6) (w 0x1a94487409d8296 0x274219897102e6 0x135c28a83d907be 0x2a0c149414b8002))) (q (q (w 0x51c4fa85aa82d3 0x5140ba8a2711ce 0x1934340890305f2 0x112c53181490916) (w 0x5a4411886f12e6 0x1454335814b0862 0x2ec000812d09ae 0x5a40928972828b)) (q (w 0x2ec00085150cd6 0x5bc21984d7028a 0x14541ec83df028a 0x8c4ab40bb89ae) (w 0x5162bf8120824b 0x2d8425d82f10285 0x49426b866b088e 0x135c335809d0d02)))) (q (q (q (w 0x5da04ec0bb025a 0x135c14984311506 0x5944b0869d0cd6 0x145404e80bb0862) (w 0x24d446e409d89ae 0x5cc3f140bb956a 0x2354317804300ce 0x50e00a8150825b)) (q (w 0x52631780650085 0x1a0204ec5030139 0x446c414b822a 0x14c40d7415191ae) (w 0x28f20b2c20103f6 0x38c15e811904d6 0x2c5a0b4c24903aa 0x286c4b9416f84c2))) (q (q (w 0x18e4076810e82ef 0x5dc04e818a821f 0x222a0bbc023013a 0xb20cbc88f0002) (w 0x12041a6419b882e 0x25c58d8784834b 0xaf415d86030c9a 0x8341a6826914fe)) (q (w 0xd413c8315034e 0x1c7c0b98b931732 0x1fd42d440358ce2 0x137c2878957034f) (w 0x8c01a83350796 0x12bc50289428357 0x7b438487bd192a 0x1940c7857b0c5e))))) (q (q (q (q (w 0x22ec4b1895b11ae 0x2f820e1c8130fd6 0x70c58584cf1746 0x83c18b81b103be) (w 0x113408181810582 0x6ac573864d142a 0x70e140800f0012 0x3c4383813b12e1)) (q (w 0x20f40e2c57b015e 0x137c17f816b12e6 0x22f43f689690d82 0x70c46c8957102a) (w 0x5cc0d58ae70046 0x7261cb84868387 0x3064ab8a150181 0x36c5b041cb8046))) (q (q (w 0x7120e9c445162a 0x25a44b9883d0d82 0x236440a88bd0fda 0x137c17f816b03a6) (w 0x8c0b981c30396 0x74a0e1c1ab15ce 0x54447888b02d6 0x2a2418b8032838b)) (q (w 0xdd42de84030d0a 0x14140474033885e 0x25cc2228b150f92 0x4fc3fa8c6e83ab) (w 0x111458a808f0a0a 0x62c0ea41d78c9a 0x72c0bb81d705fe 0x8c0d581c50386)))) (q (q (q (w 0x251425781448357 0x4545258c2b01c6 0x5ac41e834707da 0x187c4b884df0c5e) (w 0x1eea0a2c06d11b2 0x51426786810b7e 0x7540e281d7102a 0x6ac011817700da)) (q (w 0x25ca036c2ff09be 0xbfc0a2c0230316 0xc541fe808a8387 0xd1c1fe80168117) (w 0x40c3fa82bf0a0a 0x22c0b581d30502 0x1b40e1864d1616 0x602036c1ab02ee))) (q (q (w 0x9e444a85a90206 0x8c03680c08117 0x22e326808a80db 0xafc05183370269) (w 0x1934140844d0206 0xd6401386848183 0x123c245848d0a1e 0x3ee05480fa804f)) (q (w 0x26344cb866f134d 0x48c3708a5f01f6 0x158c1b284ee81f7 0x26344cb89530a2e) (w 0x235443888de8357 0x2a41708ab511ba 0x122a07dc0fb0356 0x9c24680510a0a)))))) (q (q (q (q (q (w 0x254a013c64d02ee 0x3ec028c4a9113e 0xe1c2cd820300a6 0x16fc0068489091e) (w 0x2fec0ce84e30b62 0x18340e6814b0cfe 0xd1c1a489b5004e 0x24cc15f81810582)) (q (w 0x2854326844f07f2 0x5ac0b080c1155e 0x292c1f6402782ee 0x2fec24540fb868e) (w 0x9c307861501f6 0xad40d240278c9a 0xbdc24040fb84fe 0x152c21a414b869a))) (q (q (w 0x1420c0c4870c2e 0x10dc1ad824500ee 0x7f40fd80530302 0xd2415b85bf0466) (w 0x1a0425e814b041a 0x1934227867f17f6 0x5840b58133142a 0x3ec08580e302ee)) (q (w 0x67401582368297 0x143c33b848706b2 0x103c219402b8c1a 0x60624385150786) (w 0x9cc254862f0241 0x2d02090c74d1056 0x1fe44d3895306ca 0x1efc05d8179131a)))) (q (q (q (w 0x1ba44fe89b90ea6 0x2ee08d86e30dce 0x157409085050301 0x1704119819f03f6) (w 0xadc01586850b7e 0x19b4240834d041a 0x19340bb814b0c1a 0x5ac5578173142a)) (q (w 0x3ec4da810b01c6 0x5840b580c1142a 0x942015c02702ee 0xd64006841b0832) (w 0x3ee271850f090e 0x145420783fb0019 0x113c028414b890e 0x5e645187e280a3))) (q (q (w 0x5e403388a311a9 0x189c4c641798172 0x1440bc80bb1252 0x9442de85d3027a) (w 0x52c282808d001a 0x16c450a802f0aba 0x144462f8120805f 0x594243861d00fa)) (q (w 0xd641ee83d71476 0x2abc50a802f06ae 0xd945cb402f81f6 0x3ec0178c2080fb) (w 0x71c15e826b0c26 0xd1c1a583ed022a 0x42c01582f9062e 0x37c060802701c6))))) (q (q (q (q (w 0x5ac0b081730116 0x1934036844f02ee 0x15fc0338042804f 0x9c06788a88057) (w 0x28545914027942a 0x25ca013c027005f 0x286c4b880010d3a 0x9c045c06d0002)) (q (w 0x16fc0a689a6804f 0xfb41068ae70d0a 0x1d4473408d8672 0x16fc119898d1732) (w 0x14140e440bb8b62 0x61c3158ab08183 0x263401a853d11ce 0x1834060895306ca))) (q (q (w 0xd7c05d867f0c16 0x23425e87831272 0x48c3718a3913fa 0x450a816b084e) (w 0x19340138ae700da 0xce41f6820d0116 0x9540da408d80ca 0x254c1b081e50d6a)) (q (w 0x10ec14780c105fa 0x11642ff8437087a 0x28e44fe870904ee 0x48c49c86e30dce) (w 0x13943c1884b080a 0x18ac032893b097a 0x29fc15e40fb816e 0x1a041a6860f081a)))) (q (q (q (w 0x6f412189a6822b 0x18ac0b48153132e 0x19340368001014e 0x2340458a151276) (w 0x1b9c38486e31472 0x1940138ae70246 0xc5447341218472 0xbe418b83ed0242)) (q (w 0x5ac4258427022a 0x22c50a864d00da 0xc6c1a64115811a 0x239c18a80350196) (w 0x4053811501f6 0x19340138ae700da 0x22c50a87f9011a 0x22c50a88a902e6))) (q (q (w 0x9840db81ee811b 0x8e403f89a705fa 0x2ec0e88219132e 0x24ec33f82f70b62) (w 0x28e413b86ed1152 0xfb411c807e8197 0x2ec106407f85f2 0x1c2403f867f0196)) (q (w 0x1b8437386ed0c62 0x1fe403281190dc6 0x27ac00d803111ce 0xd6c2d4813302e6) (w 0x4243068615086e 0x3045ac87f501c6 0x1414216848f072e 0x1e0c4258427080a))))))) (q (q (q (q (q (q (w 0xd0c28684bd09ca 0x4053844f02ee 0x22a449d864d15ce 0x9c465808d00a2) (w 0x6e036808b142a 0x3c4383813b134d 0x2dc019898d031e 0x5cc3fc8ae7050a)) (q (w 0x5dc00d8beb1056 0x232c046806d00a2 0x2360458a15004e 0x23447380350795) (w 0x9c03680010036 0x269a00dc08b142a 0x2fac415408d9622 0x269c2c1895306aa))) (q (q (w 0x2362ae88cb011a 0x2d643fa803106b5 0x193421683970182 0x8744a940318a0a) (w 0x2343c18031014f 0x6c454855d02ee 0x285401388cb1046 0x2c4021401b8116)) (q (w 0x23630e88410c5e 0x2ee4fe87b9197d 0x32e30e8aaf08ae 0x22c036844f034d) (w 0x32c5038ab481f7 0x232065caaf0c3a 0x236065894900d6 0x22e446080bb048d)))) (q (q (q (w 0x1874573808d105a 0x281c40c408d807a 0x23440386fd100a 0xf40ac861d15ce) (w 0x9c036850501f6 0x139425e801b0116 0x5c2d480ca811b 0x2341388c8f0e82)) (q (w 0x5dc25e84e309ca 0x1b40ac8ae7089e 0x236013801b007a 0x2ee31780f11261) (w 0x32e4028819100e 0x32c3dc80f10259 0xf404683cb0dfa 0x6c036861d02b2))) (q (q (w 0x2b9c65f802715ce 0x6c01e81590c3a 0x10a07dc02700da 0x3ec4a4862f00d6) (w 0x2341e586fd0196 0x1b430e8159007a 0x3ee0138ae70036 0x1a1422d85b10d85)) (q (w 0x1ee417c89fd1372 0x18bc1b2865105b6 0x187445788b91182 0x1bf406580fb007a) (w 0x1b40ac861d15ce 0x2341e5801b007a 0x22e201ec16b004e 0x153c0218ad700d2))))) (q (q (q (q (w 0x2b9c0b9862f00de 0x1bf400d81590c3a 0x9c01e803502d6 0xca01ec06d0002) (w 0x524038403389c6 0x38c21b8ae880e3 0x2fac24780c1097a 0x2340388270811b)) (q (w 0xd437e803300e3 0x9c573800102ee 0xf430e808b0c9a 0x5cc00d806d0952) (w 0x2b9c038403582d6 0x2aba038c4a90c3a 0x1f8a046c0a51726 0x2ee0a487f10176))) (q (q (w 0xe6c46185170d1d 0x183462940cb870e 0x1c0c065848d0792 0x38c0728a5f063e) (w 0x1edc029805500b6 0x18bc3288043194a 0x22d446080450fc2 0x138c21783cb0176)) (q (w 0x5ac01a808d00e2 0x5dc150834302e6 0x1874326802715ce 0x1b4254808b007a) (w 0xd544c540358036 0x16042bd8bd509c6 0xd5411f40458aba 0xc4022827109c6)))) (q (q (q (w 0x9c0bb855d0112 0x9e045803d0036 0x6c01380350a9d 0xb1c479401b82e2) (w 0x22ec5b388d712ba 0x4c1d3402792b6 0x2ca44814031881e 0xf65b188e6806b)) (q (w 0x1e9c0a3816110a1 0x11600d878702e2 0x6c02ac1610219 0x1b6283810c80b7) (w 0x1c63248a05090e 0x434246860317f5 0xc5400d81710a0e 0x22402d84888113))) (q (q (w 0x1160b880450f62 0x1edc328856717a9 0xb5c30e80450d9e 0x1e1c31d87a70952) (w 0x1e2404e8c371902 0x11600d817100e2 0x1914243806d0919 0xd5c1ee80451056)) (q (w 0x27422981710036 0x51c39786ee808b 0x212c3fc88e700fe 0x240c4cf886f084e) (w 0xc5440689631046 0x187430f88d680b7 0x1fe26f809480db 0x1bf4044c4a91949)))))) (q (q (q (q (q (w 0x137c03684e500fe 0x12f400d805b0a9e 0x1fe18a84e509be 0x15742cb867f15ce) (w 0xf241e783850a5e 0x34c071862d0c8a 0x30426f817318c6 0x10145f58505091e)) (q (w 0x11408384b10026 0x11604e817108a6 0x441f38055091d 0x16c317807e80ab) (w 0x2b9c27284bd0036 0x15742c985970cfe 0xf241e783850a5e 0x123c0b980d301c6))) (q (q (w 0x4c2028beb0a0a 0x11141ad81070962 0x15422980450c1a 0x11604e81710036) (w 0x2064198818f14f5 0x202409c8805100e 0x5ac00d86fd0112 0x1cb202ac62f15ce)) (q (w 0x2bc02dc14701e2 0x23cc430883b12b6 0x1fe40988d71176 0x263202ac06d00a9) (w 0x21bc46588e700b6 0x15402dc8231206 0x7ec573807f0dfa 0xc541a581af142a)))) (q (q (q (w 0x15741fe8375062e 0x11c0268a370792 0x138c0b8801b01c6 0x5ac0b0842f18ba) (w 0x285402d404d873a 0x138c0b8801b0066 0x28e42d5403382c2 0x51c1fe872d05f2)) (q (w 0x240c43788e70792 0x1562cc80731046 0x1bf402a8ae70065 0x58421781710036) (w 0x29aa019c39d02d6 0x166401340558c06 0x258c08b864515f2 0x5cc62e801b0066))) (q (q (w 0x138c1ce8055144e 0xce02a867c804f 0x153c02dc4a90085 0x18bc036807f0dfa) (w 0x5840b8801b004e 0x157402a8a2702d6 0x14c62e85bd18f6 0xffc1e4807315ce)) (q (w 0xe7421784e30066 0x88c0434027809a 0x28e43798acf0b56 0x9b40a3872d0e66) (w 0xcc426987b10596 0x1ecc00c817f01d6 0x1e1c39e875f10a2 0x37401383d70f4e))))) (q (q (q (q (w 0x5840b9816b09e2 0x138c62e842f0a2a 0x6c406804507d2 0x5c006801982e2) (w 0x1c0864027813a 0x7041c980288067 0x137423140298c82 0x121a022c28703b6)) (q (w 0x65a026c6090c2a 0x3f2036c2ff142a 0x229400a800b0022 0x224c036877480ff) (w 0x28543c2406d8d46 0x5434c88ad0046 0x1a7c45480110016 0x22c0b888928117))) (q (q (w 0x1c9203fc07f1006 0x22e136872103d2 0x2c03680cf1475 0x1c2005c011002a) (w 0x297429340118736 0xbe422b85fb097a 0x1a7451d406d861e 0x23634b877880e3)) (q (w 0x1c205dc26d1891 0x8c0464071942a 0xf5c1ee80711756 0x13a038c00b07c6) (w 0x140c027408d8a0a 0x32e01189aa809f 0x2ada067c84f0729 0x2bc17085bb01d6)))) (q (q (q (w 0x3960358bba81a7 0x3ee32483a113b9 0x147207ec5170cc5 0x63c07e41158892) (w 0x45e281892081fb 0x32622480c908c9 0x2412090c2ff0d59 0x5c448f41239436)) (q (w 0x32090c2ff0242 0x36a096c453072e 0x28540a84007800e 0x235a099c8e9089e) (w 0x2bc446d813305fe 0x2c1a099c42111d2 0x462084c64d0212 0x27c30b4139814a))) (q (q (w 0x18c02c8310813f 0x18e322813e80b3 0xd62020c04117c5 0x18c628825f012e) (w 0x1e007800680c7 0x26623180990975 0x20f209ec89f1025 0x229209fc815015e)) (q (w 0x2bec1ab400b8016 0x1c43bd41498a76 0x5260a481a90297 0x2a6a0a6c73f134d) (w 0x110402c41518896 0x53c257894480b3 0x2afa0a7c1b912e6 0x1db20a9c20d075e))))))))) (q (q (q (q (q (q (q (q (w 0x3540a5416580ae 0x440a40c5818a 0x29c46540d59026 0x44b9406f80de) (w 0xb4c04140a792c6 0xa6413e80708107 0x8ea038c29f0352 0x141c08440038006)) (q (w 0x53e089814e8213 0x3da002c2c90009 0x189c0a040f785a6 0x13e225804e8283) (w 0x6ca0a9c33902a5 0x189c03e41698592 0x20e24e808280fb 0x92a0bbc26d043d))) (q (q (w 0xb2c01241798b9a 0x3962b880e4804b 0x16a07ec56501f9 0x1874044405b8c3a) (w 0x10631f80408113 0x22aa015c4af0055 0x1584433417f892e 0x439f418190d2)) (q (w 0x9b40bf82ae832f 0x217c2bf886c82ff 0x67e006814a833b 0x6964b4800112b5) (w 0x69e0118697131d 0x9b41658625051d 0x189418289da8353 0x8400e86628357)))) (q (q (q (w 0xb7454381ed0116 0x63c28b826d0376 0x250c0008826803b 0x121c21783a68043) (w 0x180c1ea851518c6 0x1ed42f841af8c1a 0x1260248c2c8367 0x6d621c89ef0eb1)) (q (w 0x6de0b886a5123d 0x268c00f8161123d 0x3cc091401f919a 0x7c4b28121104a) (w 0x12840908824803f 0x255400f81b998f2 0x233432d855d0b32 0x286c3ec401f92ea))) (q (q (w 0x263a00fc975003e 0x1dcc5aa879d054e 0x25520dec4390eb2 0x171c0de81c193ca) (w 0x233457689a91332 0x6f64b2801f12ea 0xc2401482d113c1 0x1d642ed81e307a6)) (q (w 0x1e7c28084f90d92 0xa9c09b817905d2 0x1654482898f0a2e 0x24fc4d1865b1436) (w 0xe3443f878b0e9e 0x26642e389750ad2 0x20944d481c115da 0x233428681bd0242))))) (q (q (q (q (w 0x6e44aa401f803e 0x25d4466801f13ca 0x86c4cc401f942a 0x4860db89a88053) (w 0x209407b8a1512e9 0x5da09bc01f0242 0x7b439880610f3a 0x15940c782dd055e)) (q (w 0x73c059817680c3 0x1e74384872d1472 0x5b44f040b38e62 0x6ec28686ad0076) (w 0x5b650a8975003e 0x2a0c4d486bf131d 0x1e7409b8955003e 0x48c014816d0e62))) (q (q (w 0xa62708c14803f 0x48e22384d51855 0x68c159848103f9 0x7c0cb89aa826f) (w 0x3cc0dd817e82db 0x22a0bbc62b0c7a 0x5b4504408b86da 0x5fe00f8a0882db)) (q (w 0x41627681051355 0x414090c1211305 0x41401c8ae4820b 0x26aa01cc1210a1a) (w 0x25d4082c73f142a 0xe601c896502da 0x115c18783f50505 0x4cc01e412186ca)))) (q (q (q (w 0x4ce1f3812c807b 0x6de42480b11041 0x4a0dcc3150079 0x2a42027c04f011a) (w 0x58c191884904b2 0xb1c17c8253069a 0x265431481bb003a 0x16344c588c90136)) (q (w 0x196c54189e50aba 0x2364a889010c76 0x5c404dc69912fd 0x23401e80911352) (w 0x5b44b2408d9436 0x2445e7416392ea 0x181c1bb8c36837b 0x6ac57c8961003e))) (q (q (w 0x2cc51c898b02ee 0x266c0dd82af0e5a 0x3cc13680af126e 0x706042899482ef) (w 0x1904424882102ee 0x73c04580fc82ef 0x194131408b84da 0x1860dd806081fb)) (q (w 0x8840b482ab01f9 0x2cc00e81ed0b42 0x159400282c705ba 0x6ec1368637031e) (w 0x194c322896a803b 0x1ba409c8c088167 0xab44b0873313b2 0x182419882e700ca)))))) (q (q (q (q (q (w 0x21b43fb89950c0e 0x2a0c04286571092 0x25fc0b5816102e6 0x279446482d3037a) (w 0x234410895101e6 0x19450a897080cb 0x1bac4364065941e 0xb2c0b5817681fb)) (q (w 0x4e641089e51192 0x28e40d580231351 0x9b416580250dc6 0x702012c821007a) (w 0x13dc04186e10306 0x13040b3886d0fee 0x25fc24e80251092 0x232416583430272))) (q (q (w 0xf450d890113ca 0x2544046882100ca 0xb2c31f8060804b 0x744ca406184da) (w 0x29f44c58629010a 0x2794464802512e2 0xf450d89010596 0x2344a8882100ca)) (q (w 0x2fac5ea401d8686 0x9604e84df18ba 0x25c44bf89610e7e 0x19625184ad0952) (w 0x944b0816101f9 0x1a7c4bf802312e2 0x25444d380650e7e 0x944b84065803a)))) (q (q (q (w 0x2ef2012c73f0046 0x208403c8083803a 0x19c439f406580ca 0xc1f28136810b) (w 0x157416b800b0152 0x12f405685568007 0xcc435b85f10362 0x3ac08e86e10d9e)) (q (w 0xc5400186490736 0x1b8436780851352 0x25c4044811d0aba 0x18742548197036e) (w 0x21b4075802512c2 0xf431a816b02c2 0x1940b8882105ae 0xe00e89a712a2))) (q (q (w 0xc012c08312fd 0x240400d873e8007 0x740018025134e 0x962228c9a8007) (w 0x40c38581170259 0x8c0c540658c9a 0x21600f89828107 0x20f2044c00112cd)) (q (w 0x260a046c83b0002 0x28544b340a98046 0x3f63528910815b 0x2f62044c08912b1) (w 0x12c4080410381e6 0x67a080c42f085a 0x47a096c0170026 0x271208fc7330dd2))))) (q (q (q (q (w 0x10bc09641378596 0x59e57989668273 0xb2c08e87230351 0x60e368801e82ef) (w 0x28544a180011289 0x60e4f2818305fe 0x209a010c021142d 0x2ca010c02105fe)) (q (w 0x86c4cc895d0002 0x62e189803c8167 0x2fa20cfc0011809 0x23240cf88bb05fe) (w 0x6a60ed8462833f 0x3020cfc19f1805 0x302a0d5c645088a 0x198a0cfc8c9033e))) (q (q (w 0x4ba0cac36d032a 0x16b401e412f89b2 0x57e31a815e837b 0x17f42fd8743159d) (w 0x1ee44fe87c10e52 0x67c5f841c1816e 0x7165c2803c833f 0xf20e3c27d0079)) (q (w 0xa6c01e41c9852e 0x73e161803c839b 0x36a0e8c29f0079 0x36401e40db850a) (w 0x6860d0803c81b3 0xf20e9c27b0079 0xa1405041a38346 0x756109803c8143)))) (q (q (q (w 0xf20ebcb3f0079 0x1e8c01e41d9944e 0x37e14280de83b7 0xf20efc2851111) (w 0xa1437e41e38796 0x7a63d6803c83cb 0xf20f6c3810079 0x3d401e41ef8e8a)) (q (w 0x7c6103803c81eb 0xf20d6c1ad0079 0xa1404740918122 0xfe142803e811f) (w 0xf2064c0c90079 0x54c01e4115822a 0x5260a4803c82a7 0x1a062c0c50079))) (q (q (w 0x1c401e4007850a 0xe601c803c80e3 0xf64b1821b12b9 0x39a0f9c26d185d) (w 0x39e13682af02d2 0x25d208fc11f055d 0x5cc3f641698d2e 0x1a8c58c896704c2)) (q (w 0xc8c15c87310e12 0x39a0fac1bb0596 0x6241658a910652 0x4fc14740e7831a) (w 0x25120c4c2f90632 0x25ac0fa818d9506 0x2c640c641f58436 0x6240fa834d04a6))))))) (q (q (q (q (q (q (w 0x1c243ce85450bd6 0x1a5c4ba80e70e62 0x44c493896d0b8e 0x6ec165826d0c7e) (w 0x25ac2b581e10d82 0x59a0c6c9710436 0x634501895705fe 0x91a0c6c97102d2)) (q (w 0x16c425e807d148a 0x149a0fac67f0d02 0x1da4020838b0242 0x1c9c39687990f22) (w 0xbe40c488730e4a 0xd9428b819503ea 0x9b431f811312da 0x129c31585690596))) (q (q (w 0x1045aa89688083 0x251410d896b12ae 0x39c07240418c06 0x1c8439286cf0e12) (w 0x249c4b681bb031a 0xb2c10d896b0c7e 0x3945aa88bc81cb 0x171c5a78969128a)) (q (w 0x18fc52f89450ad2 0x25c4390821b12d6 0x39e541896881cb 0xbfc4b889e50081) (w 0x44c0b5813f107a 0x22c07380e48083 0x10445e81bb031a 0x5ac17f813f12ae)))) (q (q (q (w 0x25ac089871112ea 0x218a020c2cb0436 0x4e2045c8610002 0x11140d440e5885a) (w 0x5243088c3481cf 0xf1c1e8804b03b6 0x2f240a3404b822a 0x11141b941158596)) (q (w 0x4e634e80028243 0x6c50d83ad1356 0x2fdc51d41498d2a 0x286c2228bb10292) (w 0x5401280648293 0x48403241498292 0x10c40ba4065802a 0x3428181758a2a))) (q (q (w 0x304084802901a2 0x4840a484450c9a 0x1942228bb10296 0xa639f8b3a801b) (w 0xa40a640658006 0x5404c80168053 0xfc06d848f0912 0x94222860317ee)) (q (w 0x247400c8b3a802b 0x123204cc9a70d4a 0x13c08681170266 0x140c25d41098182) (w 0xd5c247814307ce 0x4360848603021a 0xe742478b450025 0x5d41d680648027))))) (q (q (q (q (w 0x8441788c4f0d06 0x2fac09640658262 0x4c24280650976 0x19145fb8463021a) (w 0x23b422281090c06 0x2482006c025001a 0x123c00b8503002a 0x9400780c9012e)) (q (w 0x11145fb814a802b 0x3600a800d020e 0x118c1ab80ff0025 0x44c06880c300fe) (w 0x15a009c025088a 0x31c60a809902d6 0x56009800d0c8a 0x31c00a804f0295))) (q (q (w 0x1114009800d182a 0x362228465004a 0xa2001c0031235 0x135426f812d0356) (w 0x115a006c00d09ba 0x4e43087810952 0xf200ac0830079 0x40b64017812a)) (q (w 0xa600d8b28804b 0xf60b3817d149d 0xf2032c02312e5 0x40c47a407f8046) (w 0x3cc0bb4097847a 0x6c40dd80e08133 0x4740d881908187 0x14540d78030818f)))) (q (q (q (w 0x92018c60d090e 0xb5c0af40d18d36 0x5c4011881481c3 0x1b940de801881ff) (w 0x121424181e90c1e 0x40e0dc850f17f6 0xbe07f8171005d 0x180c306850f090d)) (q (w 0x1ea07fc67f0d0a 0x15402380110012 0x1cb2008c39b0c1a 0x27ac4c6814700ea) (w 0x440ec80b700b6 0x67c573855d00a6 0x132c00b8c7b0792 0xa8410d853f0736))) (q (q (w 0x44c31d83430a1a 0x10bc2d8800d005e 0x5cc1ff85bd09c6 0x5e50a859c8023) (w 0xc8c08c89c30175 0x19e402a834d01c6 0x121404f40478596 0xc2c09a4075889a)) (q (w 0x123430486810146 0x37c453804700ea 0x762023c44d0226 0x64023810300aa) (w 0x14c00b807703f2 0xbc31d8c7b0792 0xffc0b0809d001a 0x5ac21784e30a2a)))))) (q (q (q (q (q (w 0x5e2de8011086a 0x11e349869d16e9 0x2184437818100b5 0x29c202ac11901d6) (w 0x258c4c689970c4e 0x2aa44dc805505ae 0xc8c02387d50f9a 0x37c0e4834d030e)) (q (w 0x1dc00c80a3014a 0xbc089863b00a6 0x1561d68183001a 0xcc45ae879b008d) (w 0x1a7431d89eb131a 0x120402a83d10aba 0x19743368679026a 0x16c404e850d0c1e))) (q (q (w 0x5ac1ff85bd02c2 0x13c41a180030016 0x5c23f84830022 0x60c21784e30a2a) (w 0x2f0c5ae4047875a 0x265c19880ef0abe 0x9b434e89eb131a 0x60c02381d90596)) (q (w 0x16f4017863b0a1a 0x138c1a183ad0006 0x21a00bc0170022 0x261c42087f104ee) (w 0x1ccc51c80f10de6 0x3ac19880ef0e5a 0x9b431d82a1101a 0x21a40028866808f)))) (q (q (q (w 0x2c42002c8a7008e 0x11e2ae856b0166 0x2b9c023800503c5 0x13c40088017033e) (w 0x14540b581730006 0x10bc0b084e30b7a 0xeb41a1867107d2 0x162d8800d005e)) (q (w 0x7e42e181270699 0xe1400783c900f6 0x19ec0b081730032 0x10b41cb8c7b17d6) (w 0xca008c00d004e 0x4c43740098012 0x1b844fe86cf028e 0xd7c02981190dc6))) (q (q (w 0xb2c45383c7079e 0x4e08981ad0b2e 0x1ec1e4852f079d 0x113453e80c10026) (w 0x2400c8011001e 0x584071816b097a 0x10b42478beb02e6 0xa840028027072e)) (q (w 0x16006802f0226 0x16ac19889f501dd 0xb2c31d896313d6 0xc34e800984da) (w 0x3fc17c81b9142a 0xeb41a1850d072e 0x3e002800d005e 0x6e432b81390011))))) (q (q (q (q (w 0x138c34289df05f2 0x34002800f004e 0xbc1d683430a1a 0x195a004c083000b) (w 0xbc011800d8082 0x2440028009014e 0x260028009014e 0x180c32b800500c9)) (q (w 0x20c00484df03b2 0x60c0a2400f800a 0x23a008c3ad000a 0x39411740138246) (w 0x1f6a00bc4df025e 0x1cb438381470276 0x66165818f01e2 0x157400c81a712d1))) (q (q (w 0xb4003807b079e 0x29420b816b02e6 0x221c58e842d0412 0xeb41a18003002e) (w 0x137c002802f0226 0x440cf800f0012 0x3e40cd80da800b 0x18342248101163a)) (q (w 0x30ac0918c690026 0x137c00780050016 0x1601781130012 0x53c040819312e5) (w 0xb2c00282f905fe 0x1e0b082a1012e 0x67c0378c950185 0xabc0d8825104ca)))) (q (q (q (w 0x1ba419186cf0f7e 0x86408e81370dc2 0x1b7c0a7800b0013 0x17406b85bf0cda) (w 0x25c00384cf0d02 0x141420f841d082e 0x9b400282a109e2 0x1e26f81610596)) (q (w 0x19b436f814f0011 0x1a0402e80d70b7e 0x9b400282a1099e 0x2600582cb09be) (w 0x94436f814f018d 0xd1c1a583ed05fe 0x1415080970012 0x2c0b082cb04da))) (q (q (w 0x3e01f84888013 0x104c2078009162a 0x5c40038515082a 0x1e05284df02d6) (w 0x1c0ad860d1105 0x1e26f83d5000a 0x2044b9810f13d5 0x8c09f40098596)) (q (w 0xbe417f814f0012 0x10dc2228681012e 0x58400384650c1a 0xd0c28682a102d6) (w 0x1e26f8171000a 0x1454232840f001d 0x141458a844502d6 0x5c40038023102a)))))))) (q (q (q (q (q (w 0x5c42a7400789be 0x79403681f28013 0x208a007c3650ffa 0x1c06a8011942a) (w 0x8a2004c1710012 0x258c02880138dd6 0x5a00cca15002f 0x5e0048007000a)) (q (w 0x9e0008a150019 0x23425082150011 0x9c50a816b12ae 0xb60048017000e) (w 0x9c016816110c1 0x1c00280170042 0x1c04a80178012 0x1f6c015886c8043))) (q (q (w 0xb2c0b98161004f 0x2dc00b861f0c6a 0x262a015c0090042 0x12bc375402d8d3a) (w 0xac00b80210012 0x12a40b081de8043 0x2400b80211286 0x1e00282a1000e)) (q (w 0xa004c55d1455 0x4e44a940178d3a 0x1400089450012 0x27402286ae8013) (w 0x860118945088a 0x8601082ff12a5 0x1401080091285 0x2840a84009800e)))) (q (q (q (w 0x34c0ce402194c6 0x23fc0c38161019a 0x8409685bd151e 0x1abc05e851b0c92) (w 0x157400380050542 0x15fc0b88821095e 0x66400a40218012 0x56004856d0042)) (q (w 0x1aba010c02312e1 0x840b8809d011e 0x1c002857f002a 0x23c0f340158012) (w 0x5c42ae8a2b013a 0x208c44f80128043 0x54010817112c6 0x4e50a80070012))) (q (q (w 0x242ae865b03cd 0x2d540744009802a 0x19400480050436 0x442004c0150026) (w 0x129409e40138a02 0x5644a140158c9e 0x7042934015802a 0x26e442f886706ca)) (q (w 0x5044c340218f72 0x12bc00b402b929a 0xff417c854f1136 0x2d8404e80a5025a) (w 0x9b41a18b0b088a 0x20c31a8009000e 0x8c17f8972802f 0x3ac08a402f802e))))) (q (q (q (q (w 0x29443788230172 0x5cc443816105fe 0x5c017809d011e 0x6200bc007000a) (w 0x19ac0964019800a 0x5c00c402f8d02 0x7cc3fe40118022 0x3a00cc2f90632)) (q (w 0x1a142de881902d6 0x1ee44dc89fd09c6 0x1ca440980191022 0x5c00a86510f82) (w 0xb340048635000a 0x904096400f8c3e 0x204c00c800f0067 0x19443e08729000e))) (q (q (w 0xb340028017002a 0x3e004861f0c6a 0x16c429385bd0059 0xbe422b84bd0d0a) (w 0x17ec3e087290b56 0x26e44fe80b708b6 0x18d416686510f72 0x12f401780090c3e)) (q (w 0x1ee44fe800708ae 0x2dc39485ab05f2 0x5432887c1001e 0x18d41668005002e) (w 0x6600880090c3e 0x16ac17c80070065 0x19443e08729001e 0xb340028017002a)))) (q (q (q (w 0x44004861f0c6a 0x51c0b08866800f 0x1c27186850b7a 0x3c2d582f90e6a) (w 0x5432887c10e52 0x18d41668005002e 0x1e00880090c3e 0x147c05b80e10041)) (q (w 0x187c16686350ca2 0x8429280188043 0x1ca4501800702c2 0x5c00a86510f82) (w 0x187c31a82cd000a 0x254008800f0012 0x25ca003c0170022 0x3540008199001a))) (q (w 0x1c0928017000e 0x72a003c171002e 0x13c1ab40098386 0x2c2c58a83fd0192) (w 0x180c306800b0012 0x6e40e584df03b2 0x9800e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,7516782656),(2,1139534414273323063),(3,1139534413735321653),(4,1139534413735559223),(5,163),(9,217903743633599935509373829140),(11,76472860084831298301386805),(13,139103321989303),(14,136902150586440),(15,138555177050236),(17,2072663),(18,8322211925),(19,26255173883352171429105314592716955668),(20,1139534413735862326),(21,13135108711154585501781),(24,5091493946537434346100435472539848),(26,16644489270),(27,70126147164364328548991125),(28,138548733771828),(29,15099961385),(30,14362550358),(33,2454463750953809558981626464206856),(36,18777455028960228797795056716431368200),(37,574473397090839219710280876084),(38,122060220711091),(40,1117002664724045849),(43,1572985),(44,119989097704059676727123977),(47,13245154096577637564447),(48,31133566345106709893292054),(49,75263823593770421912248452),(52,900803498021822473),(55,136352864993385),(56,8449455543861774262324),(60,106113140654176),(62,107598382910852910686052425),(63,16980295833),(66,138555176222816),(68,1139533865390080096),(69,1139528367697281054),(70,1139528367697264668),(72,139104932601908),(73,15033958496),(75,963870386418819095),(76,309511609399380305609855541268),(77,15033409648),(78,139103322202327),(83,1139547059529613432),(84,123153624596567),(85,31133566511758590756855830),(86,136904230830166),(90,1835129),(92,9150485859658302169097),(95,6235476935654773530676),(98,86321663098932),(101,136347764326487),(103,9298203974172413665476),(104,5839167553),(106,1139528367697231896),(108,117107988668468),(115,8449599697538193727694),(122,70126147101307335890772020),(123,3800421132487614603289),(125,1040455223410835663),(126,123158188138592),(130,16913195132),(143,19607897928538539447156311339269521416),(148,136904230830134),(150,14631420108),(151,139103523528917),(169,8449478085502699847732),(172,900803496478711893),(175,2454458795566284518690543208964116),(177,138552828133500),(178,2031808),(179,15034138710),(180,138552827322454),(183,2292130184724515412806136670355473),(188,31435871780660690543042582),(189,1139534415213011092),(191,16913473660),(194,14362869846),(197,106115556941876),(203,8120885333),(204,139102583201877),(207,1376296),(208,92919806599220),(209,125905424130100),(210,1139536064413335652),(217,382492668326148873133813451566622949163028),(218,2353014556271264705351282738774036),(219,702645112270397461),(220,139101174472756),(223,16644833376),(226,1121500773102043188),(227,12013690932),(228,103366039732276),(230,97867541938228),(231,1107989974219931700),(232,103365100077108),(233,12550823988),(234,74960337616120477553459252),(235,124807187562548),(236,1139548159443738676),(238,2109588500407897883211960756109320),(243,1117018059967373385),(245,1008889885388103765),(246,74659729681894429093560372),(247,9187509989583680249908),(248,8560320698774203703348),(250,42041906434595768041286038295475888153),(268,102266259734690),(269,2040039),(275,16644833400),(338,8376892688969619483514553105850423),(378,59489605696771159777096836939048624165),(390,136352327729265),(531,9150287705672744869909),(603,126035128804232467466305562),(679,10201538584),(732,107599010100150317097787465),(855,125357748330601),(878,107598678058758090038738980),(906,136905708314793),(927,2064505),(937,3481929),(939,126035018231867610875183154),(940,103366958002694580072947734),(941,14610298737421724516418),(960,5829873772402676318229),(967,1835073),(974,3481959),(983,1008926177124515936),(999,17282012686477014263275389263913598984),(1011,123708011053086),(1043,16913072200),(1050,8264843990133075779605),(1083,136354475253880),(1090,15033409632),(1175,16913268832),(1243,1572989),(1244,3416421),(1268,16912449560),(1276,16912449633),(1290,2040023),(1293,2039991),(1294,138555109081185),(1311,2089306085363452767678477977698312),(1330,15033376864),(1332,16643981377),(1337,13208332683068834390054),(1339,26598434314576969620201480),(1342,136904567349449),(1345,16711983305),(1354,15436062822),(1365,15975276715387683766280),(1374,12618036865012607475737),(1395,15100870713),(1404,136905708314825),(1418,1139534415213011077),(1424,12214837302),(1433,16644022392),(1434,16913465464),(1437,138555109081201),(1482,2454463750953809558981626464223240),(1491,122060220710935),(1502,2031713),(1503,8412674679794329354372),(1509,1572961),(1512,2064481),(1513,1761377),(1554,8458066897759923964227587458506773),(1568,1108003719927685270),(1578,84628054328774575912042513),(1582,1139528917520589001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x180c28280fb0061 0x144411400d8c1a 0x79c024400f82b2 0x2e4213836501d6) (w 0x21bc4a989a70ff2 0x46007898d1046 0x18d40af802710bd 0x1a740db401585ae)) (q (w 0x562a7861d002a 0x4b42de80110d5e 0x3c0b5817302c2 0x1a1400281710012) (w 0x76400680070372 0x2740038a15000a 0xcc40d98c54801b 0x21bc4a987f9084e))) (q (q (w 0x1e0200cc00f1046 0x153c5ca804301d6 0x1a400786350c3a 0x21bc07580188043) (w 0x2b9c03780211046 0x240b88005033e 0x5cc27284bd142a 0x13200cc161001a)) (q (w 0x15740e481dd070e 0x3ac21580f50346 0x1fe405c84270022 0x208c4378953134e) (w 0x1aba008c00f089e 0x4400a855d01ea 0x14140b981610032 0x3427284e3025a)))) (q (q (q (w 0x3c22781b9013a 0x5c40048007142a 0x1ac51f400d800a 0x7bc0cf8ae70662) (w 0x25ac0028945094e 0x35415080970436 0x29c0b0808b02e2 0x113c00080070332)) (q (w 0x1f3a007c00d0012 0x5cc0c387ed00ce 0x158c0fa860f0392 0x23400781a506ca) (w 0x25ac0b0816b012e 0x251405384a70436 0x400680d50332 0x6e40b88009089e))) (q (q (w 0x161508005000e 0x23d2003c56300f9 0x6140b380050036 0x36101819e8013) (w 0x6fa007c6951665 0x67a008c03d142a 0x5c400840158346 0x445e9803c8023)) (q (w 0x67a008c0390046 0x1a5c04d40198e2a 0x460b880110043 0x9e0bf8a1500fd) (w 0x1a64013402d8d2e 0xbe02f8a72804f 0x9e016802700f1 0x6d2016c0230011))))) (q (q (q (q (w 0xe3401740318926 0x1c3398c24805f 0x2fc28b863d0156 0x1e743a982f5033e) (w 0xeb428f802b0ee6 0x1dbc4dc86dd0062 0x158c21c84930eb2 0x1e1b280250c46)) (q (w 0x67a015c265033d 0x16640cf40318b2a 0xe62cb819e8067 0x67a01ec073033d) (w 0x7842cf403f8342 0x10e019865a8083 0x12a40f580ad1301 0x181406740458226))) (q (q (w 0xddc2c98af90096 0x28542508966808f 0x1a5c04889828093 0x12400e404b9222) (w 0x760df89110096 0x4ba025c69d1301 0x1962026c98315f2 0x1a5c02640338066)) (q (w 0x256453289810c8a 0x25da026c97f008a 0x2be447b80e300c2 0x286c01989791882) (w 0x1ebc025821b0c8a 0x134442898318ba 0x1144ac844512fe 0x1840214033803a)))) (q (q (q (w 0x2a0c4bb404381e6 0x7432388f70086 0x128c4c0821b12f2 0x2602022c03312ce) (w 0x4a2025c4a315f2 0x11402589770086 0x128c4c0821b12f2 0x7600e803312ce)) (q (w 0x251c25780491301 0x9c0df401d803a 0x1e3c488801d102e 0x1400d88f2803b) (w 0x140144033921a 0xa639f80b500ae 0x10e11682330019 0x1c201bc1d7006d))) (q (q (w 0x240a022c18b018a 0x39a024c0050036 0x2cea025c5030a0a 0x269c113891d0092) (w 0x13e0058218809b 0x54a028c00b00c5 0x2c02340538016 0x11e534804c8017)) (q (w 0x12c028404d942a 0x25ca025cb1509be 0x4ac25b40518196 0x134016405589f6) (w 0x15c5e8892e80af 0x16e01189f880af 0x176026802d0109 0x1344b8800902d1)))))) (q (q (q (q (q (w 0x176286805c80bf 0x262030c04700ae 0x1a5c00189010942 0x17c0578061060a) (w 0x11a02fc0471436 0x15c34b805d80ba 0x246c013882080c7 0x11c02f806300cb)) (q (w 0x17c34d806080bf 0x15c355805c80bf 0x5c00d883080bb 0x1a5c4264017811a) (w 0x11c0268027002e 0x5c02e8832802f 0x5e02b805f1092 0x196a004c00912e9))) (q (q (w 0x5ac48d40278062 0x15c031869b008f 0x22200bc061002e 0x2592000c0010066) (w 0x6c48040338066 0xa400b401b800a 0xce0198958802f 0x5ea015c02b009d)) (q (w 0x5945e580930096 0x124113404b820a 0x285401481050096 0x12c01480508097) (w 0x12c016404d82fe 0x13634d804b809a 0x152027c1d70a71 0x12a028c43f098a)))) (q (q (q (w 0x1a5c0254055801e 0x9e013805480af 0x25c202eca1500a9 0x2a02ec05d00ae) (w 0x5c02a804b0ce2 0x15402b80648017 0x3dc005882680af 0x17402b804b0ce2)) (q (w 0x12c54a804d004e 0x12c59080550436 0x13a005c0551436 0x54006822b0086) (w 0x74c006802b002e 0x62c02281c9007a 0x3600b8039002a 0x2582013c029134d))) (q (q (w 0xdc0e8402b8016 0x9450a8008806f 0x2ef434c800b12c2 0x5c0058036807b) (w 0xde00b80150062 0x2201ec6a30079 0x5c0e44009804a 0x11600b81cc8087)) (q (w 0x362025c01703a1 0x5c0e3404d802e 0x15600b81b8809f 0x75202bc0170389) (w 0x5c0eb405d802e 0x18e00b81ce80bf 0x7c2033c01703d9 0x5c0294069802e))))) (q (q (q (q (w 0x5600b801480a7 0xfa008c0170021 0x28544d34017802e 0x1b64b8803f8052) (w 0x26da012c02b004a 0x9601288210022 0x2582037c6450031 0x19a038c00b01a2)) (q (w 0x3dc00c80150062 0x86c4ca8003075a 0x2c4b08197134e 0x9401f897100e2) (w 0x4407e40199202 0x4601e8019102e 0x372012c6a50031 0x2c006803900d2))) (q (q (w 0x3401b81be801b 0x17c0258043009e 0x54012891100aa 0x44089803d0032) (w 0xa453e8980801b 0xb4c53b4015807a 0x5bc3f7403180d6 0x21940aa815d106a)) (q (w 0x86c4bc81bb0062 0x544a380291302 0x3416980251222 0x2c4ac80191306) (w 0x44089803d003a 0x24ba006c0190d2e 0xf4005800d0112 0x26ac002830c801b)))) (q (q (q (w 0x1bc00c80290d2e 0x285448e4011801a 0x344f48005004a 0x2144d540158052) (w 0xe1c5d3811e803b 0xc62a285490bfa 0x2c40188aab0f41 0xec28381571066)) (q (w 0x242c03584a70376 0x29dc42c4031800a 0x242c253806b0062 0x29f40dd85c70ad6) (w 0x74002891d122a 0xa400a80250066 0x18ec00c803d0016 0x4600680110076))) (q (q (w 0xa400e80051239 0xf4008821b004a 0x1600c8697001a 0x2c34b802d02c5) (w 0xd2002c019000a 0x62006c005142a 0x3447980090d2e 0x9a002c0050016)) (q (w 0x22006ca150d4a 0x1a94006802b0d36 0x17402a8a1c801b 0x14c32680630216) (w 0xa448e89731302 0x2cd2008c00d000a 0x44014891d0092 0x21dc0044011801a))))))) (q (q (q (q (w 0x11b4005802912c6 0x3c0b140098022 0x11b4004850d0002 0x286c006800b0022) (w 0x5c0224001800a 0xa41134005809a 0x16c004c167142a 0x2a4004400b8d32)) (q (w 0x262a004c0210016 0x8c00e400b8002 0xa434d80090a1a 0x4c3f3400d80da) (w 0x3cc4ca838d0942 0x1b40328a1b1202 0x143038bbf014a 0x86c00183ad0082))) (q (q (w 0x2432b86090cb6 0x4013800d1236 0x16e402c875a801f 0x1e2c02887570236) (w 0xa943b782a30dc2 0x21b42808abd005e 0x2efc052800f02c2 0x1884424800502f2)) (q (w 0x3cc30386090cbe 0x195c00f80470082 0x12842b1838d1202 0x286c00d865b075a) (w 0x3448d800300ca 0x24dc03686390012 0x86c4ca85171336 0x6000800b004e)))) (q (q (w 0x2404436833b00ad 0x1c07180f301da 0x3448d800300ca 0x86c4ca800112c2) (w 0x6005806d004e 0x434b802900c1 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h63 h64 h80 h92 h108 h120 h122
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3920,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1040 u92 92),(R u101 Z1939 101),(R u57 Z2929 57)⟩,⟨⟨Z262,Z3988,Z262,Z262⟩,(R u121 Z1277 121),Z2211,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z550,(R Z4061 u120 120),Z550,Z550⟩,Z1512,(R u63 Z2401 63),Z3501⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4138,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1760,Z2665,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3936 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),Z2011,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2232,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z590 u16 16),Z4079,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1547,Z2551,Z3563⟩,⟨⟨Z923,Z4157,Z923,Z923⟩,Z1808,(R u37 (R u21 Z2710 21) 37),Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨⟨Z488,Z4026,Z488,Z488⟩,(R Z1391 u92 92),Z2335,Z3325⟩,⟨⟨(R Z697 u16 16),Z4100,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1605 u127 127),Z2607,Z3632⟩,⟨Z956,Z1851,Z2799,Z3864⟩⟩,⟨⟨⟨Z155,Z3970,Z155,Z155⟩,Z1201,Z2161,(R u57 Z3111 57)⟩,⟨⟨Z511,Z4044,Z511,Z511⟩,Z1410,Z2368,Z3432⟩,⟨⟨(R u80 Z813 80),(R Z4120 u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,Z1723,Z2649,Z3670⟩,⟨Z989,(R u101 Z1896 101),(R u64 Z2874 64),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨Z309,Z3995,Z309,Z309⟩,Z1302,(R Z2218 u108 108),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z557,Z4066,Z557,Z557⟩,Z1527,Z2417,Z3512⟩,⟨⟨Z894,Z4143,Z894,Z894⟩,Z1770,Z2676,Z3774⟩⟩,⟨⟨⟨Z61,Z3941,Z61,Z61⟩,(R u85 Z1103 85),Z2029,(R u57 Z2955 57)⟩,⟨⟨Z463,Z4012,Z463,Z463⟩,Z1362,Z2239,(R u64 Z3278 64)⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,(R u63 Z1566 63),Z2563,Z3570⟩,⟨⟨Z929,(R Z4163 u120 120),Z929,Z929⟩,Z1815,(R u101 (R u85 Z2736 85) 101),Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3957 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨⟨Z495,(R Z4030 u120 120),Z495,Z495⟩,Z1396,Z2342,Z3331⟩,⟨⟨Z724,Z4106,Z724,Z724⟩,(R u80 Z1640 80),Z2619,Z3644⟩,⟨Z968,(R Z1866 u108 108),Z2812,Z3880⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,(R Z1231 u120 120),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z516,Z4048,Z516,Z516⟩,(R u21 Z1449 21),Z2374,Z3437⟩,⟨⟨(R u80 Z818 80),Z4125,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1728,Z2653,Z3713⟩,⟨Z1011,Z1905,(R u57 Z2914 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z402,Z3999,Z402,Z402⟩,Z1312,Z2224,(R u63 Z3231 63)⟩,⟨⟨Z564,Z4070,Z564,Z564⟩,Z1537,(R u80 Z2470 80),Z3519⟩,⟨⟨Z899,Z4148,Z899,Z899⟩,Z1782,Z2683,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),Z2055,(R u57 Z3001 57)⟩,⟨⟨Z472,Z4018,Z472,Z472⟩,Z1366,(R u37 Z2278 37),(R u64 Z3282 64)⟩,⟨⟨(R Z665 u69 69),Z4089,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u63 Z1572 63),Z2580,Z3577⟩,⟨Z936,Z1828,Z2753,Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2133,Z3076⟩,⟨⟨Z500,Z4035,Z500,Z500⟩,Z1400,Z2353,Z3339⟩,⟨⟨(R u80 Z751 80),(R Z4110 u120 120),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2641,Z3653⟩,⟨Z972,(R Z1870 u108 108),Z2851,Z3884⟩⟩,⟨⟨⟨Z175,Z3979,Z175,Z175⟩,(R u57 Z1245 57),Z2188,Z3158⟩,⟨⟨Z521,Z4053,Z521,Z521⟩,(R u85 Z1481 85),Z2382,Z3463⟩,⟨⟨(R u80 Z822 80),(R Z4129 u120 120),(R u80 Z822 80),(R u80 Z822 80)⟩,Z1735,Z2657,Z3719⟩,⟨Z1015,(R u37 Z1910 37),(R u57 Z2921 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z437 65),Z4003,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1337 u92 92) u122 122),Z2228,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R Z586 u16 16),Z4074,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1542,Z2511,Z3525⟩,⟨⟨Z908,Z4152,Z908,Z908⟩,Z1797,Z2693,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u57 Z2067 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z476,Z4022,Z476,Z476⟩,Z1387,(R u101 Z2304 101),Z3319⟩,⟨⟨Z671,(R Z4096 u120 120),Z671,Z671⟩,Z1584,(R Z2589 u122 122),Z3602⟩,⟨Z944,Z1843,Z2770,Z3859⟩⟩,⟨⟨⟨Z150,Z3966,Z150,Z150⟩,Z1194,Z2140,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,Z1405,Z2361,Z3401⟩,⟨⟨(R u80 Z809 80),Z4115,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2645,Z3663⟩,⟨Z982,(R u101 Z1891 101),Z2862,Z3895⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R u121 Z1265 121),Z2194,Z3193⟩,⟨⟨Z532,Z4057,Z532,Z532⟩,Z1500,(R u63 Z2394 63),Z3493⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1753,Z2661,Z3733⟩,⟨Z1034,(R u101 Z1933 101),(R u57 Z2925 57),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3921,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1041 u92 92),Z1957,(R u121 Z2935 121)⟩,⟨⟨Z264,Z3992,Z264,Z264⟩,Z1282,Z2214,(R Z3209 u122 122)⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,Z1517,Z2409,Z3505⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4139,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1761,Z2666,Z3749⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1081 21),Z2022,(R u57 Z2952 57)⟩,⟨⟨Z455,(R Z4009 u120 120),Z455,Z455⟩,Z1343,Z2233,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R Z591 u16 16),Z4080,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1553,Z2557,Z3564⟩,⟨⟨Z924,Z4158,Z924,Z924⟩,Z1810,(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3954,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u57 Z2083 57),(R u121 Z3027 121)⟩,⟨⟨Z489,Z4027,Z489,Z489⟩,(R Z1392 u92 92),Z2336,Z3327⟩,⟨⟨(R u80 Z698 80),Z4103,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1606,Z2615,Z3635⟩,⟨Z957,Z1854,(R Z2802 u120 120),Z3866⟩⟩,⟨⟨⟨Z156,Z3971,Z156,Z156⟩,Z1206,(R (R Z2164 u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1411,Z2369,Z3433⟩,⟨⟨(R u80 Z815 80),Z4121,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1724,Z2650,Z3707⟩,⟨Z991,(R u101 Z1898 101),Z2875,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨(R Z323 u5 5),Z3996,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1309,(R Z2219 u108 108),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z558,Z4067,Z558,Z558⟩,Z1530,(R Z2434 u127 127),Z3514⟩,⟨⟨Z896,(R Z4144 u120 120),Z896,Z896⟩,Z1771,Z2677,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),Z2030,(R u57 Z2956 57)⟩,⟨⟨Z465,Z4013,Z465,Z465⟩,Z1363,Z2241,(R u64 Z3279 64)⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,(R u63 Z1569 63),Z2565,Z3572⟩,⟨⟨Z930,Z4165,Z930,Z930⟩,Z1817,(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨⟨Z497,Z4031,Z497,Z497⟩,Z1397,Z2346,Z3333⟩,⟨⟨(R Z746 u16 16),Z4107,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u80 Z1646 80),Z2623,Z3645⟩,⟨Z969,Z1867,Z2813,Z3881⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,Z1235,(R (R Z2169 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,(R u21 Z1452 21),Z2375,Z3439⟩,⟨⟨(R u80 Z819 80),Z4126,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1729,Z2654,Z3715⟩,⟨Z1012,(R u37 Z1906 37),(R u57 Z2916 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3929,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4000,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1313,Z2225,(R u63 Z3237 63)⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,Z1538,(R u80 Z2476 80),Z3521⟩,⟨⟨Z901,Z4149,Z901,Z901⟩,Z1785,Z2687,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3946,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R Z2060 u120 120),(R u57 Z3002 57)⟩,⟨⟨Z473,Z4019,Z473,Z473⟩,Z1367,(R u37 Z2284 37),(R u64 Z3290 64)⟩,⟨⟨(R Z666 u69 69),Z4090,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u63 Z1573 63),Z2583,Z3578⟩,⟨Z941,Z1834,Z2764,Z3841⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z1182,Z2135,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z501,Z4037,Z501,Z501⟩,Z1402,Z2354,Z3341⟩,⟨⟨(R u80 Z804 80),Z4111,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2642,Z3656⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),(R (R Z2853 u120 120) u127 127),Z3885⟩⟩,⟨⟨⟨Z177,Z3981,Z177,Z177⟩,(R u57 Z1248 57),Z2191,Z3166⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,(R u85 Z1488 85),Z2387,Z3465⟩,⟨⟨(R u80 Z823 80),Z4130,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1749,Z2658,Z3721⟩,⟨Z1018,(R u37 Z1911 37),(R u57 Z2922 57),Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z1076,(R u101 Z1997 101),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z441 65),Z4004,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1338 u92 92) u122 122),Z2229,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R Z587 u16 16),(R Z4075 u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1544,(R u121 Z2516 121),Z3545⟩,⟨⟨Z920,(R Z4154 u120 120),Z920,Z920⟩,Z1799,(R Z2694 u120 120),Z3787⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,(R u21 Z1130 21),(R u57 Z2070 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,(R Z1388 u92 92),Z2325,Z3321⟩,⟨⟨Z678,Z4097,Z678,Z678⟩,Z1585,(R Z2591 u122 122),Z3609⟩,⟨Z945,Z1844,Z2777,Z3861⟩⟩,⟨⟨⟨Z152,Z3967,Z152,Z152⟩,Z1195,Z2141,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z506,Z4041,Z506,Z506⟩,Z1406,Z2365,Z3403⟩,⟨⟨(R u80 Z810 80),Z4116,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2646,Z3665⟩,⟨Z983,(R u101 Z1892 101),Z2863,Z3897⟩⟩,⟨⟨⟨Z188,Z3985,Z188,Z188⟩,(R u121 Z1268 121),Z2195,Z3204⟩,⟨⟨Z542,Z4058,Z542,Z542⟩,Z1501,Z2395,Z3495⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4135,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1754,Z2662,Z3735⟩,⟨(R Z1036 u92 92),(R u101 Z1934 101),(R u57 Z2926 57),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3922,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),Z1958,(R u121 Z2936 121)⟩,⟨⟨Z300,Z3993,Z300,Z300⟩,Z1288,Z2215,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1519,Z2413,Z3508⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4141,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1763,Z2667,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),Z2024,(R u57 Z2953 57)⟩,⟨⟨Z459,(R Z4010 u120 120),Z459,Z459⟩,Z1349,Z2237,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4082,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u63 Z1560 63),Z2560,Z3568⟩,⟨⟨Z926,Z4159,Z926,Z926⟩,Z1813,(R u37 (R u21 Z2719 21) 37),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1145 21),(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,Z1393,Z2339,Z3328⟩,⟨⟨(R u80 Z700 80),Z4104,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1608,Z2616,Z3637⟩,⟨Z962,Z1856,(R Z2803 u120 120),Z3868⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z1213,(R (R Z2166 u108 108) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z513,(R Z4046 u120 120),Z513,Z513⟩,Z1412,Z2371,Z3434⟩,⟨⟨(R u80 Z816 80),Z4122,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1726,Z2651,Z3708⟩,⟨Z992,(R u101 Z1901 101),(R u64 Z2879 64),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨(R Z348 u69 69),Z3997,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1310,(R Z2220 u108 108),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z559,Z4068,Z559,Z559⟩,Z1533,Z2435,Z3515⟩,⟨⟨Z897,Z4145,Z897,Z897⟩,Z1773,Z2681,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2042,Z2999⟩,⟨⟨Z469,Z4014,Z469,Z469⟩,Z1364,Z2242,(R u64 Z3280 64)⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,Z1570,Z2567,Z3574⟩,⟨Z932,Z1818,(R u101 (R u85 Z2745 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨⟨Z498,Z4032,Z498,Z498⟩,Z1398,Z2347,Z3335⟩,⟨⟨(R Z747 u16 16),Z4108,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1654 u92 92) u128 128),Z2630,Z3651⟩,⟨Z970,(R Z1868 u108 108),(R u63 Z2823 63),Z3882⟩⟩,⟨⟨⟨Z162,(R Z3977 u120 120),Z162,Z162⟩,(R u57 Z1239 57),Z2170,(R u121 Z3138 121)⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,(R u21 Z1456 21),Z2379,Z3452⟩,⟨⟨(R u80 Z820 80),Z4127,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1732,Z2655,Z3716⟩,⟨Z1013,(R u37 Z1907 37),(R u57 Z2917 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z429,Z4001,Z429,Z429⟩,Z1314,Z2226,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z567,Z4072,Z567,Z567⟩,Z1539,(R (R Z2482 u108 108) u128 128),Z3522⟩,⟨⟨Z903,(R Z4150 u120 120),Z903,Z903⟩,Z1788,Z2688,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R Z2061 u120 120),(R u57 Z3003 57)⟩,⟨⟨Z474,Z4020,Z474,Z474⟩,Z1379,(R u37 Z2287 37),Z3317⟩,⟨⟨(R Z668 u69 69),Z4093,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1574,Z2586,Z3579⟩,⟨Z942,Z1839,Z2765,Z3854⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,Z1188,Z2138,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z502,Z4038,Z502,Z502⟩,Z1403,Z2356,Z3351⟩,⟨⟨(R u80 Z806 80),Z4112,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2643,Z3658⟩,⟨Z980,(R u101 Z1889 101),(R (R Z2856 u120 120) u127 127),Z3886⟩⟩,⟨⟨⟨Z181,Z3982,Z181,Z181⟩,(R u57 Z1251 57),Z2192,(R u64 Z3172 64)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,(R u85 Z1490 85),(R u63 Z2388 63),Z3467⟩,⟨⟨(R u80 Z824 80),Z4131,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1750,Z2659,Z3722⟩,⟨Z1019,(R u37 Z1913 37),(R u57 Z2923 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3934,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u101 Z1998 101),(R u57 Z2949 57)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1339 u122 122),Z2230,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R Z588 u16 16),Z4076,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1545,Z2537,Z3559⟩,⟨⟨Z921,(R Z4155 u120 120),Z921,Z921⟩,Z1800,(R Z2695 u120 120),Z3789⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨Z479,Z4024,Z479,Z479⟩,(R Z1389 u92 92),Z2329,Z3322⟩,⟨⟨Z681,Z4098,Z681,Z681⟩,Z1591,(R Z2592 u122 122),Z3613⟩,⟨Z946,Z1845,Z2796,Z3862⟩⟩,⟨⟨⟨Z153,Z3968,Z153,Z153⟩,Z1199,Z2142,Z3105⟩,⟨⟨Z507,Z4042,Z507,Z507⟩,Z1408,Z2366,Z3410⟩,⟨⟨(R u80 Z811 80),Z4117,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3666⟩,⟨Z984,(R u101 Z1894 101),(R u64 Z2867 64),Z3898⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,(R u121 Z1271 121),Z2196,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1506,(R u63 Z2399 63),Z3496⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4136,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1755,Z2663,Z3742⟩,⟨(R Z1037 u92 92),(R u101 Z1936 101),(R u57 Z2927 57),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨Z308,Z3994,Z308,Z308⟩,Z1296,(R Z2217 u108 108),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z556,Z4065,Z556,Z556⟩,Z1524,Z2415,Z3509⟩,⟨⟨Z883,Z4142,Z883,Z883⟩,Z1765,Z2675,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3940,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),Z2028,(R u57 Z2954 57)⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1358,Z2238,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z619,Z4083,Z619,Z619⟩,Z1565,Z2562,Z3569⟩,⟨⟨Z927,(R Z4162 u120 120),Z927,Z927⟩,Z1814,(R u37 (R u21 Z2720 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨⟨Z492,Z4029,Z492,Z492⟩,Z1395,Z2340,Z3329⟩,⟨⟨Z722,Z4105,Z722,Z722⟩,(R u80 Z1635 80),Z2618,Z3639⟩,⟨Z967,(R Z1865 u108 108),(R u63 Z2811 63),Z3875⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,Z1219,(R (R Z2167 u108 108) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z515,Z4047,Z515,Z515⟩,Z1414,Z2372,Z3436⟩,⟨⟨(R u80 Z817 80),Z4124,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1727,Z2652,Z3712⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),Z2882,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z359,Z3998,Z359,Z359⟩,Z1311,(R Z2221 u108 108),(R u63 Z3227 63)⟩,⟨⟨Z560,Z4069,Z560,Z560⟩,Z1536,(R u80 Z2465 80),Z3517⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,Z1774,Z2682,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2048,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,Z1365,Z2243,(R u64 Z3281 64)⟩,⟨⟨Z660,Z4088,Z660,Z660⟩,(R u63 Z1571 63),Z2579,Z3575⟩,⟨Z934,Z1822,(R u101 (R u85 Z2746 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2117,Z3052⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,Z1399,Z2348,Z3337⟩,⟨⟨(R Z749 u16 16),Z4109,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u37 (R u1 Z1666 1) 37),Z2636,Z3652⟩,⟨Z971,(R Z1869 u108 108),(R u63 Z2824 63),Z3883⟩⟩,⟨⟨⟨Z163,Z3978,Z163,Z163⟩,(R u57 Z1242 57),Z2179,(R Z3155 u127 127)⟩,⟨⟨Z520,Z4052,Z520,Z520⟩,(R u21 Z1464 21),Z2380,Z3454⟩,⟨⟨(R u80 Z821 80),Z4128,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1734,Z2656,Z3718⟩,⟨Z1014,(R u37 Z1908 37),(R u57 Z2918 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1336 u92 92) u122 122),Z2227,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z573,Z4073,Z573,Z573⟩,Z1541,(R u57 Z2490 57),Z3524⟩,⟨⟨Z906,Z4151,Z906,Z906⟩,Z1796,Z2689,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,Z2064,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z475,Z4021,Z475,Z475⟩,Z1384,Z2299,Z3318⟩,⟨⟨(R Z670 u69 69),(R Z4095 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1580,(R Z2588 u122 122),Z3598⟩,⟨Z943,Z1842,Z2766,Z3858⟩⟩,⟨⟨⟨Z149,Z3965,Z149,Z149⟩,Z1189,Z2139,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,Z1404,Z2358,Z3390⟩,⟨⟨(R u80 Z807 80),Z4114,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2644,Z3661⟩,⟨Z981,(R u101 Z1890 101),(R u64 Z2861 64),Z3892⟩⟩,⟨⟨⟨Z183,Z3983,Z183,Z183⟩,Z1256,Z2193,Z3192⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,Z1496,Z2389,Z3488⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4133,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1752,Z2660,Z3724⟩,⟨Z1031,(R u101 Z1932 101),(R u57 Z2924 57),(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u101 Z1999 101),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1340 u92 92) u122 122),Z2231,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z589,Z4077,Z589,Z589⟩,Z1546,Z2541,Z3560⟩,⟨⟨Z922,Z4156,Z922,Z922⟩,Z1801,(R Z2696 u120 120),Z3791⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R Z1390 u92 92),Z2330,Z3323⟩,⟨⟨(R Z694 u16 16),Z4099,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1596,Z2594,Z3620⟩,⟨Z954,Z1850,Z2797,Z3863⟩⟩,⟨⟨⟨Z154,Z3969,Z154,Z154⟩,Z1200,Z2143,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z508,Z4043,Z508,Z508⟩,Z1409,Z2367,Z3412⟩,⟨⟨(R u80 Z812 80),Z4119,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1712,Z2648,Z3668⟩,⟨Z985,(R u101 Z1895 101),(R u64 Z2868 64),Z3899⟩⟩,⟨⟨⟨Z261,Z3987,Z261,Z261⟩,(R u121 Z1274 121),Z2207,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1511,Z2400,Z3500⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4137 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1758,Z2664,Z3745⟩,⟨(R Z1039 u92 92),(R u101 Z1937 101),(R u57 Z2928 57),Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
