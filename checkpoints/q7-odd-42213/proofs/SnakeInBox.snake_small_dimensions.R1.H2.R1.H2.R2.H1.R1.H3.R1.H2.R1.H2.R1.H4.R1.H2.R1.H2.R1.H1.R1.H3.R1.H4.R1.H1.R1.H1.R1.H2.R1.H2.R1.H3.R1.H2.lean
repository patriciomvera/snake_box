import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2732016 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 106115557105825) (lf 57731273269289)) (node (node (lf 86321394720901) (lf 139648446742556) (lf 86321394720901) (lf 86321394720901)) (lf 1925307) (lf 1925327) (lf 1908945)) (node (node (lf 10256777031044682629126) (lf 123157382692916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 14698602707) (lf 2072701)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 53332690001951) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 13758963909) (lf 136904835899561)) (node (node (lf 113810124955783) (lf 139648580960286) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488437388) (lf 13758931085) (lf 2056439)) (node (node (lf 118209782145159) (lf 12214689846) (lf 118209782145159) (lf 118209782145159)) (lf 11437512784544503578662) (lf 103367511432038389123694614) (lf 17114718399)) (node (node (lf 8191210140627843072142) (lf 138553901154406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905971885) (lf 140202699579599) (lf 3522869))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 127008023060679) (lf 1941613)) (node (node (lf 1543675923) (lf 15301640227) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 14966972559) (lf 8523800631)) (node (node (lf 101165808386184) (lf 139650862661696) (lf 101165808386184) (lf 101165808386184)) (lf 136901614297269) (lf 14832853203) (lf 3187075)) (node (lf 123705863954589) (lf 69823216705567) (lf 1013431976714698912) (lf 3547567))) (node (node (node (lf 13490004103) (lf 10469269532) (lf 13490004103) (lf 13490004103)) (lf 6789194545579406164104) (lf 128106595147973) (lf 13503516619794991923246)) (node (node (lf 12147990677) (lf 109962437656616) (lf 12147990677) (lf 12147990677)) (lf 11879686289) (lf 123709085556937) (lf 16712016057)) (node (node (lf 51129505521691) (lf 17046683715) (lf 51129505521691) (lf 51129505521691)) (lf 9150449853405433594024) (lf 123709890977949) (lf 3277079)) (node (lf 417827) (lf 140200551768223) (lf 1892455) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 565315) (lf 128108608659657)) (node (node (lf 112711552966797) (lf 100066161770526) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 1679437) (lf 974965)) (node (node (lf 10671546503) (lf 15772057652) (lf 10671546503) (lf 10671546503)) (lf 11363716796102272647188) (lf 14832672917) (lf 14020088513050138345532)) (node (node (lf 86441664369572614550798350) (lf 15772418144) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810925) (lf 69825364418639) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 13490495621) (lf 15638012073)) (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 5436465223) (lf 2056403)) (node (node (lf 12416376981) (lf 139650191573046) (lf 12416376981) (lf 12416376981)) (lf 93696104730988573316399126) (lf 1108007568553951382) (lf 2089209)) (node (node (lf 35736342749213) (lf 16912449643) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 9371954918371161194702) (lf 3473719))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 57727649128485) (lf 118211393151111) (lf 13429788191944845393964)) (node (node (lf 12013723795) (lf 1925283) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 53331750412361) (lf 17114800375)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614297257) (lf 16846151899) (lf 3260675)) (node (lf 123705863954577) (lf 106115691405495) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 100066027552796) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123400) (lf 936859236700815496) (lf 16040911023)) (node (node (lf 1482901) (lf 126455112319016) (lf 1482901) (lf 1482901)) (lf 3691421747) (lf 123709085556881) (lf 8389615707)) (node (node (lf 85837127663781805736280084) (lf 125357748158536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819341499) (lf 16980386013) (lf 3490077)) (node (lf 1466531) (lf 9371810785588483047582) (lf 128108608413863) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 1614019) (lf 15638257833)) (node (node (lf 25840603766799) (lf 109961766567966) (lf 25840603766799) (lf 25840603766799)) (lf 11879686309) (lf 5436448781) (lf 974931)) (node (node (lf 14429642887) (lf 105565330604086) (lf 14429642887) (lf 14429642887)) (lf 103915996995749) (lf 120960373522580) (lf 16980353213)) (node (node (lf 105014166282391) (lf 126459138850916) (lf 105014166282391) (lf 105014166282391)) (lf 103916399665309) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 125907840311429) (lf 893035)) (node (node (lf 44533509398537) (lf 1335363) (lf 44533509398537) (lf 44533509398537)) (lf 7449468943) (lf 7449862223) (lf 1728691)) (node (node (lf 12416458901) (lf 117660629778496) (lf 12416458901) (lf 12416458901)) (lf 9076653869361651925158) (lf 23086153800) (lf 16980582625)) (node (node (lf 53330676293663) (lf 16913465468) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 9371954918370892693662) (lf 3391803))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 8486430125394151096454) (lf 16980484269)) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 53331750363153) (lf 17114783975)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 1810525) (lf 3350935)) (node (lf 106113677893777) (lf 140200686117047) (lf 107598678076773038304280612) (lf 3342667))) (node (node (node (lf 11342585993) (lf 109961632350236) (lf 11342585993) (lf 11342585993)) (lf 1433773) (lf 745549) (lf 140203773255855)) (node (node (lf 12147925125) (lf 138549740404776) (lf 12147925125) (lf 12147925125)) (lf 3691405331) (lf 14027399313) (lf 8255135803)) (node (node (lf 121506572230805) (lf 138551887888456) (lf 121506572230805) (lf 121506572230805)) (lf 1548349) (lf 14832738461) (lf 3490079)) (node (lf 55528357437477) (lf 1441187619047702560) (lf 9076870068535266394278) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 1613893) (lf 16712016101)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 11611185293) (lf 14832771277) (lf 1007667)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 846776247694688404) (lf 5839151127) (lf 14093884496544902529086)) (node (node (lf 7010483411371519295630) (lf 139653278580836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557138589) (lf 123710025097375) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 56630687899719) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 14362001443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 14966972615) (lf 7852564533)) (node (node (lf 87970997764232) (lf 12885778496) (lf 87970997764232) (lf 87970997764232)) (lf 9076653868811560468630) (lf 6376087579) (lf 2040001)) (node (lf 53330676293649) (lf 35738356146207) (lf 6510321697) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 16644177936) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222823) (lf 40136939708425) (lf 9298226494919463764140)) (node (node (lf 1220755) (lf 100066832859176) (lf 1220755) (lf 1220755)) (lf 106114751766697) (lf 114912858284177) (lf 16577781943)) (node (node (lf 981886983818403986) (lf 2031683) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526441) (lf 53332555702301) (lf 3383707)) (node (lf 15101075617) (lf 140200551866527) (lf 1062977070778040484) (lf 3408215))) (node (node (node (lf 7379454313395251101828) (lf 126454307012636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433763) (lf 1679555) (lf 1958065)) (node (node (lf 30238650327047) (lf 12080144436) (lf 30238650327047) (lf 30238650327047)) (lf 12550856883) (lf 6107586579) (lf 17114816731)) (node (node (lf 6936696433977169445004) (lf 126458199326806) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 53332690034775) (lf 3309861)) (node (lf 55528894341157) (lf 106115691389105) (lf 9076870067985174806694) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 12953559201) (lf 57731139051561)) (node (node (lf 95118293082253) (lf 10940039198) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430754) (lf 1794243) (lf 1908913)) (node (node (lf 10671546515) (lf 125356405981236) (lf 10671546515) (lf 10671546515)) (lf 11363464594523139899412) (lf 14430134419) (lf 14020088513050675347548)) (node (node (lf 34636696870935) (lf 125359358771296) (lf 34636696870935) (lf 34636696870935)) (lf 35738221912093) (lf 69825498701903) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 125907840344261) (lf 128108474212521)) (node (node (lf 927828394321764486) (lf 11275624488) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433647) (lf 15906611405) (lf 2023651)) (node (node (lf 7896026205551422750854) (lf 15772074038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512784544503578646) (lf 118211661586583) (lf 17114587327)) (node (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971869) (lf 122609976598687) (lf 3359031))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 8486322024707295297670) (lf 118210990497927) (lf 68726792429645)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 16040714383) (lf 7986798679)) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 16846135515) (lf 3195139)) (node (lf 10805829777) (lf 69823216672815) (lf 1859683) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 10940022812) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123428) (lf 110514274869385) (lf 13503584176538449985582)) (node (node (lf 1286293) (lf 117659019165736) (lf 1286293) (lf 1286293)) (lf 12953460905) (lf 14027432137) (lf 136905708339384)) (node (node (lf 51129237069845) (lf 17047249022) (lf 51129237069845) (lf 51129237069845)) (lf 4228358203) (lf 16980353243) (lf 3293463)) (node (lf 811043) (lf 9371810785588751548590) (lf 108203214782563847118798918) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 581699) (lf 128108608659625)) (node (node (lf 918828892453732493) (lf 105563719991326) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315267629) (lf 5436448837) (lf 1007733)) (node (node (lf 12282224791) (lf 16644472884) (lf 12282224791) (lf 12282224791)) (lf 93091568025196665124454420) (lf 14765670596) (lf 14020088509751603462204)) (node (node (lf 86441664369572614550765582) (lf 16644833376) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570810909) (lf 69825364418591) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 125907571875973) (lf 136904835670185)) (node (node (lf 44533509398543) (lf 12215148598) (lf 44533509398543) (lf 44533509398543)) (lf 4228243495) (lf 7449747535) (lf 2056371)) (node (node (lf 10805764233) (lf 12885450816) (lf 10805764233) (lf 10805764233)) (lf 101717107859607) (lf 1108003719927611542) (lf 2089185)) (node (node (lf 53328528793629) (lf 16913358972) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 8265145767599913156766) (lf 3506487))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 10920688686960707141640) (lf 127008023044231) (lf 16980484325)) (node (node (lf 7748434236364146507923) (lf 2031651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 53331750412305) (lf 16712130791)) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (lf 16711622839) (lf 14967070875) (lf 3293443)) (node (lf 10805813393) (lf 106115691405471) (lf 1876069) (lf 3195211))) (node (node (node (lf 11342520453) (lf 105563585773596) (lf 11342520453) (lf 11342520453)) (lf 8560118009301034107016) (lf 1044945627757707400) (lf 16040714415)) (node (node (lf 99516339626117) (lf 11275165736) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 14027432081) (lf 8389615675)) (node (node (lf 85837127663781805736280076) (lf 126457259802696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685107355) (lf 15101304989) (lf 3522845)) (node (lf 1859747) (lf 1581121) (lf 127008828350631) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 1630403) (lf 136904835915977)) (node (node (lf 43432789811215) (lf 117658348077086) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 7315497029) (lf 974899)) (node (node (lf 14429905047) (lf 12214362166) (lf 14429905047) (lf 14429905047)) (lf 846777897163571364) (lf 14765555860) (lf 1139548160517701820)) (node (node (lf 122608365609119) (lf 15772450916) (lf 122608365609119) (lf 122608365609119)) (lf 139100906021045) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 15369543813) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 1597603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 7449731087) (lf 1126035161941164210)) (node (node (lf 12416360585) (lf 123158187999296) (lf 12416360585) (lf 12416360585)) (lf 9076653869361651925142) (lf 23086235720) (lf 2072801)) (node (node (lf 35736342732817) (lf 17047683198) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211759) (lf 9371950412022486253726) (lf 3522875))) (node (node (node (lf 22541129293831) (lf 117657408552976) (lf 22541129293831) (lf 22541129293831)) (lf 10920940892388331913224) (lf 8486466154191170060422) (lf 15906480301)) (node (node (lf 1243008891726479364) (lf 17046683683) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11879702697) (lf 12396576851988690042896) (lf 17114783959)) (node (node (lf 102815008776339) (lf 15436636262) (lf 102815008776339) (lf 102815008776339)) (lf 12416622761) (lf 68725987057755) (lf 3416479)) (node (lf 123705863938193) (lf 106115691307167) (lf 107598678058756990325784612) (lf 3178833))) (node (node (node (lf 13490069641) (lf 117658213859356) (lf 13490069641) (lf 13490069641)) (lf 1417379) (lf 745551) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 15101206673) (lf 17114833147)) (node (node (lf 121508719730843) (lf 139651399532616) (lf 121508719730843) (lf 121508719730843)) (lf 35738222026805) (lf 16980353181) (lf 3522847)) (node (lf 29139809902597) (lf 11806208975238779502624) (lf 8781695141208057757862) (lf 3514795)))) (node (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 55530505183301) (lf 15638241481)) (node (node (lf 96217938927759) (lf 15771877406) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 15906513101) (lf 811059)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (lf 846777897163456660) (lf 6376054855) (lf 14093884496544902398014)) (node (node (lf 8191075032088930599054) (lf 15435915366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472885) (lf 140202699612375) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 118211393167559) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 14362632278) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 16040714439) (lf 2023543)) (node (node (lf 101165808402580) (lf 15772155968) (lf 101165808402580) (lf 101165808402580)) (lf 106115288719541) (lf 8255135771) (lf 1843393)) (node (lf 10805829789) (lf 69823350956079) (lf 12986944728738600452128) (lf 3440961))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (lf 101716168335497) (lf 5436416071) (lf 1957999)) (node (node (lf 10537312403) (lf 105564391079976) (lf 10537312403) (lf 10537312403)) (lf 97318390276241) (lf 15101206735) (lf 16577650871)) (node (node (lf 981886983952621714) (lf 2031811) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184553) (lf 68725987057693) (lf 3326221)) (node (lf 8265006124671624773776) (lf 105015642808479) (lf 1044961022799544484) (lf 3424599))) (node (node (node (lf 1155085) (lf 15771861020) (lf 1155085) (lf 1155085)) (lf 1532079) (lf 1794253) (lf 1941737)) (node (node (lf 47830836371463) (lf 13087703092) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 1761491) (lf 17114816699)) (node (node (lf 8117288054694580748428) (lf 15772336214) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 69825498701915) (lf 3211559)) (node (lf 55528894275589) (lf 12953575609) (lf 1908841) (lf 3424613))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 7121298999747529801888) (lf 15638257893)) (node (node (lf 112710479126669) (lf 92369580261406) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 1925339) (lf 1712305)) (node (node (lf 12282159251) (lf 126455917625396) (lf 12282159251) (lf 12282159251)) (lf 11363716799950764785700) (lf 14698569875) (lf 14020088513050675347516)) (node (node (lf 86441664234464075638292494) (lf 126458870415456) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311917) (lf 69825498701855) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 112713432342661) (lf 16712016073)) (node (node (lf 927837190414786694) (lf 12080021539) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 15906480269) (lf 2023635)) (node (node (lf 10805764245) (lf 16644489270) (lf 10805764245) (lf 10805764245)) (lf 11437512780695877238806) (lf 1108007568553951430) (lf 9408965512754617893054)) (node (node (lf 1318945) (lf 2031723) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 140202699579551) (lf 3408183))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 127007083520135) (lf 68726792429613)) (node (node (lf 10403094675) (lf 15435874339) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 8781650092566125265038) (lf 7986798647)) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (lf 12953526455) (lf 14832853147) (lf 3227907)) (node (lf 12953329823) (lf 69823216672799) (lf 6913040483) (lf 3293509))) (node (node (node (lf 9731907717) (lf 92369446043676) (lf 9731907717) (lf 9731907717)) (lf 8560081976655523119240) (lf 128106595131529) (lf 17114718439)) (node (node (lf 12147925125) (lf 123156577386536) (lf 12147925125) (lf 12147925125)) (lf 11879653521) (lf 114912724066449) (lf 2056315)) (node (node (lf 51129505521685) (lf 117661166649416) (lf 51129505521685) (lf 51129505521685)) (lf 8254873627) (lf 14832853149) (lf 3293467)) (node (lf 1351843) (lf 9371810785588751548574) (lf 108203214782563847118798886) (lf 3293529)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 680003) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 10603749406) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 6241787981) (lf 958515)) (node (node (lf 14429708439) (lf 138550545711156) (lf 14429708439) (lf 14429708439)) (lf 11363716799950764670996) (lf 14765670548) (lf 16980599005)) (node (node (lf 105014166282395) (lf 138553498501216) (lf 105014166282395) (lf 105014166282395)) (lf 106115557187765) (lf 69825364353055) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 15369609413) (lf 9150634525732254580904)) (node (node (lf 44531361882121) (lf 12885426211) (lf 44531361882121) (lf 44531361882121)) (lf 7449468967) (lf 6375989319) (lf 1859795)) (node (node (lf 12416458903) (lf 13087801408) (lf 12416458903) (lf 12416458903)) (lf 105015642841255) (lf 1108007568553853078) (lf 2089153)) (node (node (lf 35736342749201) (lf 17046683755) (lf 35736342749201) (lf 35736342749201)) (lf 35738356244535) (lf 9371954918371161194654) (lf 3522871))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929636) (lf 8486466157489772093634) (lf 15906676941)) (node (node (lf 1220629) (lf 2031779) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 53331750395977) (lf 16712130775)) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 14698569883) (lf 3318163)) (node (lf 12953329821) (lf 106115691372719) (lf 59930430971941) (lf 3244363))) (node (node (node (lf 13490004101) (lf 10469531676) (lf 13490004101) (lf 13490004101)) (lf 385069) (lf 1044949476249747592) (lf 140203773452495)) (node (node (lf 10537312389) (lf 15771959336) (lf 10537312389) (lf 10537312389)) (lf 3557187603) (lf 15101206729) (lf 8523833435)) (node (node (lf 85837127663781805736230924) (lf 15772221512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 123709890863261) (lf 3359007)) (node (lf 1351717) (lf 11806208975238779502624) (lf 131407143297191) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 1728707) (lf 136904835915945)) (node (node (lf 43432789794823) (lf 123155906297886) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 7315628109) (lf 1007715)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163571348) (lf 1761367) (lf 2089087)) (node (node (lf 122606218076303) (lf 16644866148) (lf 122606218076303) (lf 122606218076303)) (lf 139100906021021) (lf 140202833862871) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 8412634141899923931268) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 13422362659) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 14027448519) (lf 8389566565)) (node (node (lf 12416458889) (lf 125357211287616) (lf 12416458889) (lf 12416458889)) (lf 9076626847213796245654) (lf 1794139) (lf 2072769)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211743) (lf 1843297) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 123154966773776) (lf 40134925950983) (lf 40134925950983)) (lf 101716168335525) (lf 8486466157489704943750) (lf 139104127590573)) (node (node (lf 10537312403) (lf 17046986878) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 123709085573321) (lf 17114783927)) (node (node (lf 120407194820755) (lf 1925187) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 68725718605853) (lf 3514795)) (node (lf 12953329809) (lf 105015911309471) (lf 128108474179749) (lf 3342673))) (node (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 1532077) (lf 12175328519692063703106) (lf 1958125)) (node (node (lf 30238650327059) (lf 100067638165556) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 1728595) (lf 16980599003)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026781) (lf 9298167940976811278492) (lf 3178789)) (node (lf 55528894308389) (lf 1441187619047604256) (lf 9076843046387410583718) (lf 3539297)))) (node (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 55530236715013) (lf 15638241449)) (node (node (lf 113810124972175) (lf 16644292638) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 14832738501) (lf 679987)) (node (node (lf 118208171532423) (lf 125356540198966) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 6376054807) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 15772467302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 122610245099679) (lf 3473717))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 8486322024707362447522) (lf 127007486189767) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 15033172003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 13893165199) (lf 8523800679)) (node (node (lf 101165137297544) (lf 16644571200) (lf 101165137297544) (lf 101165137297544)) (lf 101717107974313) (lf 104576584825608357357961242) (lf 1144052860462039232)) (node (lf 88521357631633) (lf 69823350956063) (lf 15101321437) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 139647641436176) (lf 110510650499207) (lf 110510650499207)) (lf 97318121808009) (lf 5436416069) (lf 69826438291535)) (node (node (lf 12147925139) (lf 11274838056) (lf 12147925139) (lf 12147925139)) (lf 11879686313) (lf 123709085573265) (lf 16712130793)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 68725718491165) (lf 3178773)) (node (lf 303139) (lf 140200551833775) (lf 1062975421309026468) (lf 3473751))) (node (node (node (lf 42333143965709) (lf 16644276252) (lf 42333143965709) (lf 42333143965709)) (lf 1925295) (lf 1695939) (lf 1941713)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 1794259) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 16644751446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 53332690001999) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 12953575585) (lf 57731273498697) (lf 3457381))))) (node (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 1597507) (lf 136904835916005)) (node (node (lf 112711552868493) (lf 98966650126366) (lf 112711552868493) (lf 112711552868493)) (lf 3288703013) (lf 1053962173398220994) (lf 1071986469257216176)) (node (node (lf 14429642899) (lf 12080472116) (lf 14429642899) (lf 14429642899)) (lf 11363716799950764785684) (lf 14161584277) (lf 14020088513050675216444)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311901) (lf 69825364451415) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 15369576645) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 12080930868) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 1695823) (lf 2023603)) (node (node (lf 10134659209) (lf 138550679928886) (lf 10134659209) (lf 10134659209)) (lf 11437512784544503480342) (lf 999917328870719638) (lf 2089213)) (node (node (lf 18144022470673) (lf 2031851) (lf 18144022470673) (lf 18144022470673)) (lf 9298023808194401697964) (lf 140202699514015) (lf 3424567))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 127008023109831) (lf 13429720636300764741676)) (node (node (lf 12013707411) (lf 15436374118) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 1712209) (lf 7986667575)) (node (node (lf 50029859676187) (lf 14362001475) (lf 50029859676187) (lf 50029859676187)) (lf 12416639145) (lf 14967070931) (lf 3252619)) (node (lf 15100813471) (lf 69823216607263) (lf 15504023779) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 98966515908636) (lf 92918464454789) (lf 92918464454789)) (lf 8560118005452542083208) (lf 1044949476249747652) (lf 16040911055)) (node (node (lf 1220741) (lf 125355600674856) (lf 1220741) (lf 1220741)) (lf 1466419) (lf 15101206733) (lf 8523849851)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (lf 94905178124558541550665754) (lf 15101305037) (lf 3391773)) (node (lf 1368227) (lf 9371810785588751483038) (lf 108203214755541699262988326) (lf 3342681)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 811075) (lf 15638257865)) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 7315529805) (lf 1007735)) (node (node (lf 12282159239) (lf 139650057355316) (lf 12282159239) (lf 12282159239)) (lf 101716973740181) (lf 14094467220) (lf 16980484317)) (node (node (lf 88521357582479) (lf 139653010145376) (lf 88521357582479) (lf 88521357582479)) (lf 106115557187741) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (lf 100616656707719) (lf 13758931077) (lf 1925227)) (node (node (lf 26940249612297) (lf 12886237248) (lf 26940249612297) (lf 26940249612297)) (lf 7449600047) (lf 7449731143) (lf 1859763)) (node (node (lf 12416376969) (lf 109964048269376) (lf 12416376969) (lf 12416376969)) (lf 7010591510958326464662) (lf 6510272585) (lf 2072825)) (node (node (lf 53328528793617) (lf 17047576702) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244511) (lf 9371954918371161129118) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940888539839889416) (lf 7896134315035445444742) (lf 15906676909)) (node (node (lf 29139004465171) (lf 16912449571) (lf 29139004465171) (lf 29139004465171)) (lf 11215908654132681342992) (lf 53331750395921) (lf 16712130743)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 12953526453) (lf 9224371956933029675162) (lf 3326211)) (node (lf 15100813469) (lf 106115691372703) (lf 107598678076773038304280644) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 13087506460) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 1044949476249731208) (lf 131407143362735)) (node (node (lf 12147990677) (lf 16644374568) (lf 12147990677) (lf 12147990677)) (lf 3959873587) (lf 123709085524113) (lf 8523833403)) (node (node (lf 121506840682651) (lf 16644636744) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150620029082) (lf 16980353229) (lf 3408159)) (node (lf 29140078370853) (lf 1441187619047702576) (lf 9076870068535266394310) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1859779) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 125354929586206) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 14027432133) (lf 1007699)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 828761849185206420) (lf 6376054867) (lf 14093884496544902529118)) (node (node (lf 122606218043535) (lf 138553766936676) (lf 122606218043535) (lf 122606218043535)) (lf 106115557138605) (lf 123710025162911) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 1630279) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 13423108168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 14966989007) (lf 8389566517)) (node (node (lf 828750302433935496) (lf 126456722931776) (lf 828750302433935496) (lf 828750302433935496)) (lf 9076653869361651826838) (lf 6376104027) (lf 2040033)) (node (lf 53330676293661) (lf 69823350956087) (lf 53332690051105) (lf 3375425))) (node (node (node (lf 22541129293829) (lf 125353990062096) (lf 22541129293829) (lf 22541129293829)) (lf 92919941079177) (lf 1646665) (lf 130307497500845)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (lf 11879702673) (lf 14027448521) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 1925315) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622837) (lf 68725987057741) (lf 3547567)) (node (lf 15100813457) (lf 140200551866551) (lf 1062977070778040516) (lf 3359063))) (node (node (node (lf 13490266249) (lf 125354795368476) (lf 13490266249) (lf 13490266249)) (lf 1925293) (lf 1695949) (lf 1958097)) (node (node (lf 47832446984211) (lf 105565196386356) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 6107619411) (lf 16980598971)) (node (node (lf 121508719730829) (lf 125358687682646) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311931) (lf 1826911) (lf 3227941)) (node (lf 55528088969221) (lf 1441187618913386528) (lf 9076870068535266164902) (lf 3375461)))) (node (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 11953832472922519257092) (lf 136904835899593)) (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 15906480325) (lf 111830139851395718072385586)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 5839052823) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104910) (lf 16644882534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 103915996946589) (lf 140202699612319) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 113812943986823) (lf 2056427)) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 16040845519) (lf 8523800663)) (node (node (lf 101165808402568) (lf 138551351017536) (lf 101165808402568) (lf 101165808402568)) (lf 12416639157) (lf 14967087323) (lf 3162371)) (node (lf 106113677910173) (lf 69823216705591) (lf 15101304993) (lf 3522881))) (node (node (node (lf 11342520455) (lf 86871887822876) (lf 11342520455) (lf 11342520455)) (lf 128104447385737) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 10537312389) (lf 13087604776) (lf 10537312389) (lf 10537312389)) (lf 12953460909) (lf 14027448465) (lf 16712130745)) (node (node (lf 18143888236565) (lf 16913031292) (lf 18143888236565) (lf 18143888236565)) (lf 16711622825) (lf 15101305051) (lf 3211543)) (node (lf 319523) (lf 140200551833759) (lf 1062977070777794724) (lf 3539287))) (node (node (node (lf 9887797121270329483268) (lf 138548935098396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532067) (lf 1794255) (lf 1941681)) (node (node (lf 47832446984199) (lf 117659824472116) (lf 47832446984199) (lf 47832446984199)) (lf 6863008549520194945170) (lf 1728659) (lf 9372081034554964132026)) (node (node (lf 8117414157133615890572) (lf 138552827412566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977629) (lf 69825498701911) (lf 3309863)) (node (lf 99517413531813) (lf 12953559225) (lf 57731273498665) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26de0d483b507e1 0xdfc389857310f9 0x1a9c19b49b986e2 0xbcc199432f865e) (w 0x26ee373871a866f 0x1c6a4dec6c1078a 0x52348c6910d2e 0x1fe24dfc06100da)) (q (w 0xd3c18a47f99056 0x1b4c2d085249383 0x1f5e41a87d69387 0x26f24e2c8350f45) (w 0x20ac41449c78b0a 0xc824e5c7ef1393 0x7f413783c30432 0x1d043a387750f1e))) (q (q (w 0x1b04000873f0e8a 0xafe15f80a48eeb 0x273635386af0be1 0x121c0468099016d) (w 0x5fc1b5815a8133 0x1a6419149cf82f6 0xb3447749d18e36 0x274e02d805f10b2)) (q (w 0x143401680db0029 0x1aa428649d58a16 0x3f4174832293af 0x276e369852893b3) (w 0x20d441949dd821a 0x1c6c4f0c82713bf 0x1b9c35f858b0e0e 0x40c084801493c7)))) (q (q (q (w 0x149c352852c93cb 0x279e2c9843b0a4f 0x3c44f4c4290a1d 0xbec17c815893d7) (w 0x24f41af88da93db 0x27c60e3813e93df 0xf2e1e583d30505 0x178a1e9c1c5027d)) (q (w 0x20ac3b349f38b8a 0x27d6074850c8ecf 0x27ba4fbc82b0f71 0x20943e549f986ba) (w 0x27e41ac88ee8f97 0x20d43f649ef93de 0x206434f49f99066 0x1b2c37148198eb2))) (q (q (w 0xd5c47749fb8c26 0x71c09c49fd86a6 0x1e6e410879a93ff 0x1e5a500c443009d) (w 0xf7c1994a03938a 0x188c2eb4a058daa 0x1fc63f987f0940f 0x16ea504c9f70f31)) (q (w 0xd940a44a0b8fe2 0x1fbc2dd43658a76 0x2836220852a8a77 0x142a507c5970a51) (w 0xd7c4854a118842 0x14b24fec9fd11ae 0x14b636985a50886 0x1eda509c3b70e35))))) (q (q (q (q (w 0x27143db4a15906a 0x28660748866942f 0x40250dc6a70629 0xb64141475f8ebe) (w 0x287e2108512943b 0xc82510c1bb0335 0xba41814a238f46 0xc343468302944b)) (q (w 0x1b2436689808607 0x289e07488d6861b 0x242a514c6cf0dc5 0x1d343b14a2b81d2) (w 0x1d563aa87688e9b 0x1f3a3b1c0e9121d 0x9bc23a87910fd6 0x37417b83148ed3))) (q (q (w 0x28be31586e2945b 0xcca518c4430029 0x1d443c94a338756 0x13ec286479384de) (w 0x28de36a8332946b 0x26ca51cc69b0ba5 0x16944ee4a3b8d7e 0x16ec4fc89bc93bb)) (q (w 0x28f60dd813893f3 0x143250cc0e31431 0x15c42434a3f8ae6 0x6ec4424a418aca) (w 0x11ac24b846c9487 0x291e1488282948b 0x52524c82b0f31 0x24924adc8cd12b6)))) (q (q (q (w 0xa0a525c34706be 0x28544194a4d87ae 0x28c2527c3f5142b 0x6ec44a4a318826) (w 0x79c1334a51839e 0x73c09c4a5383ca 0x295e2cb852694ab 0x1fdc52cc8351001)) (q (w 0x2976376871a94b7 0x297e35286b10669 0x153a52dca5b0bcd 0x3140cc4a618dea) (w 0x29963148a5294c7 0x262a3c8c79104dd 0x121a533c8e506be 0x153a534c53f093a))) (q (q (w 0x52535c50502a2 0x52536c111020e 0x41c441c883111e 0x224a447c10d0222) (w 0x223c45d894913ca 0x279636d8334911f 0x29be0f381e91156 0x29c631482e304d1)) (q (w 0x20b2539ca1707e1 0x29044ea4a758f36 0x2906410882c93ab 0xc0c53bca750e0d) (w 0x29ee394898094f3 0x1c1a53ec3f1076e 0x150c3594a7f8ab6 0x2a0e2b88a1e9503)))))) (q (q (q (q (q (w 0x108423784990a25 0x13f427f8487137e 0x2a1632c8686937f 0x109c22f84870ac6) (w 0x26fc287850d0842 0x36400a445f8826 0x104c22f89bf81ce 0x2a1e166885288bf)) (q (w 0x117a544c0730271 0xd2c11d82710566 0x79c36586e306be 0x10f42f685e9009a) (w 0x29ea545c44112f6 0x1cc09f4a8d8dce 0x25ec3808a84951f 0x4bc0d04a858b96))) (q (q (w 0x6c442988930176 0x1c12548c1a50372 0x7b42ec8641151a 0x1d4c3cc8829060a) (w 0x2a1453e89770f72 0x1cbc4bf86b70702 0x9c415b82b31522 0x8ec49888ff05d2)) (q (w 0xd2c1ae83571232 0x12d425c86e306be 0x104c2278477097a 0x1c1a53ec04d03ce) (w 0x19043434a858aa2 0x2a46219850e951b 0x275421785430ae9 0xbfc359850f0a1a)))) (q (q (q (w 0x4a408389d594da 0x143c534850c94db 0x285c18f49bf937e 0x209a534c3b5136e) (w 0x148c4ea4a93938a 0x16d42098129020e 0x26fc2944523863a 0x16e438349bf89f6)) (q (w 0x20d43db882707e2 0xedc36083210f46 0x148c4df49d58dce 0x9f413d841306ae) (w 0x1c1c5498320952b 0x2a4e37383b70d82 0x79c18e8a950475 0x23d254ac245009a))) (q (q (w 0x29b254bc34b06ae 0x248c11d89bf04f6 0x16d427d81e70696 0x2a5454b8301048a) (w 0x1aca536c04d0826 0x41c28682ff0e1a 0x4a627d89bf0252 0xc82386c72f14d9)) (q (w 0x1c343714a6d876e 0x17ac5458a7d088e 0x1c3636585e90bda 0x1b041db8a730641) (w 0x26fc0948522952b 0x236411d88ed04f6 0x1b8c1a5835706be 0x111c02681e70826))))) (q (q (q (q (w 0x17b42f58a8b14fa 0x4a638686cb0bd2 0xfc4291c9f71051 0x1c3606f81408bd7) (w 0x26fe3c288210f75 0x1340f3843d08bd 0x275222fc5ed0bd2 0x25c42f6c3810d6e)) (q (w 0xba4394872f12e6 0xacc22f8917042e 0xd7c11d827104fa 0x1b8c02681e70696) (w 0x4a429785e90d96 0xacc22f88fd125e 0xd7c11d827104fa 0x79c1ae834b06ae))) (q (q (w 0x1b8c094852f009a 0x176a094c5e90d96 0x1d5c418445f884e 0x138c23749f78e0e) (w 0xc12545c42114fb 0xe2c2ad8a7794ee 0x1f2c4084a998d6e 0x1f6a3e5c66108ea)) (q (w 0x20843d347db9042 0x1c6c19087a79072 0x1e3c40f87449537 0xe841414a9d8002) (w 0x1e164108784953f 0x1c1a1c9c393153d 0xc1254fc7531052 0x20a43824aa185d2)))) (q (q (q (w 0x2a9617983169547 0x1b04553c2e90641 0xe541d282829553 0x66c1b683e2872b) (w 0x1d443a743a58342 0x1d4617b80ca8e9f 0x81c2ec867f04d5 0xa5c1414aab86aa)) (q (w 0xcdc18b831507aa 0x7d41264aad85e6 0x2ac617c8282955f 0x2a6a554c3b71551) (w 0xf1454d4ab3876e 0x2ad637386c10b0a 0x2ade0fa86030ba5 0x1c1a55cc8270e0d))) (q (q (w 0x28241f84abb8bd6 0x276255fc307157b 0x96411d49d98d8e 0x1bec14142598566) (w 0x2b0e29187049583 0x2b161c086b707ee 0x2551c7531545 0x288a3a2c7470e8a)) (q (w 0x5340ce47478eb2 0x2b1e3c988149447 0x79c11b8ab10665 0x2b2617983129563) (w 0x1e22565c4d11091 0x1d5c3d647898eae 0x2b3611682828f5b 0x9ba3abc7570f41))))))) (q (q (q (q (q (q (w 0xd0455247a1953a 0x2a96394890e953b 0xc823c7c78f04dd 0x1f3423a4acf8d36) (w 0x2b461c682828f9b 0xe7e1cf83910505 0x26d2569c729135d 0x2b5e3948ad58e5e)) (q (w 0x167c56cc14f0a9d 0x192c2ec4adb8df2 0x2b7e015831495bb 0x29b2570c2970629) (w 0xd045644a6d8d82 0x2b961a0833695c7 0x2573c6990e35 0x67239fc7410e7e))) (q (q (w 0x1ee41fb47418296 0x1e1e40b878695d3 0xfc2560c63f1581 0x79c12c4aeb870e) (w 0xc9c349831e84b3 0x19841d88ac6863f 0xc9e38b871b055e 0x1432563c2e90649)) (q (w 0x23ca576c0cd0aa2 0x10cc2ed4aef8e52 0x27de4fb87be95e3 0x2a541db868d1575) (w 0x180c1274af38dce 0x1e8c1924af583ea 0x29cc55347598eb2 0x2be60a5817c95ef)))) (q (q (q (w 0x1c1a57dc0830171 0x2bfe1838afd8d32 0x1d4e3a987991052 0x24a23ccc3ab157d) (w 0xb8405c48298e52 0x2c0e21985129603 0x2c16471857f11e5 0x36c583c14b0195)) (q (w 0x20bc3cf8afe9613 0x19405a4aff8d6e 0x2ace3608ab29617 0x5f2586c8350f01) (w 0xd7c4784b0f829e 0x2c4e1748ab49623 0xc1258ac3b5154d 0xd7c3714abd957a))) (q (q (w 0x2c6627d8528962f 0xe9a58dc0811615 0x2c760bd829306d6 0x50258fc2b90149) (w 0x2c8e1af8b2180ee 0x21aa592c2cd07ed 0xd5c3714b278716 0x2b461cb8ad09653)) (q (w 0xc1a595c2970751 0x285c18f4b2d9406 0x1762598c3f5165f 0x10642894b33893e) (w 0x2cde25a85c0966b 0x4a459cc737131d 0x2cf627d850e9677 0x1e8c59fc8350fed))))) (q (q (q (q (w 0x2c8e0dd8b228f47 0x1c6a59dc7291675 0xcca5a0c58b077a 0x1b8a5a1c34b0216) (w 0xae40534b4586ba 0x2d1e31286e2814f 0x1da25a4c09b0175 0x20ca0a3c145028e)) (q (w 0x208441c4833967e 0x9c413a83e6967f 0x181c2e385f49697 0x29043fd4b4d8d96) (w 0x14925a7c7051483 0x2b7c5714b518b26 0x163c2924adf85e6 0x140c2954ae38a02))) (q (q (w 0x256a5a9c6db0232 0xe741414b558232 0x13419a438f871e 0x197c3b4439d8096) (w 0x13b42374b578cba 0x2d6e15b823e96b3 0x2d763588a5f0666 0xcd4199839d16b5)) (q (w 0xc5a5adc1130a56 0x2d7e07281410046 0x14824dec58b1379 0x20843fd469d8d3a) (w 0x2d86312896c8ff7 0x201a59fcb3f1009 0x44c5374807902e 0x20025adcb5b16c7)))) (q (q (q (w 0x1b43864801961a 0x2460488146961b 0x44c29585e90669 0x1ff640b87fc8bd3) (w 0x205e09f80210275 0x2d9636586070dc5 0xc5c18a83691655 0x8de11b83309657)) (q (w 0x5f25b3c14d06dd 0xad45234b69829a 0x2dae02085f4948f 0xc5a5b6c0e90a1d) (w 0x13ec5b64b6f8d5e 0x2dce252808c96e3 0x17c23a7c74f0001 0x163c2934b758da2))) (q (q (w 0x2de604d81a096ef 0x278a5bdc36907cd 0xf745264b7d877a 0x293613d83a887bb) (w 0xcd25bfc20d062d 0x2e061798337056e 0x8da5c1c5c50bc9 0x2e045bd42378db2)) (q (w 0x11142364b7b866e 0x2b865708316970b 0x48a2cac59513b5 0x1efa5c3c0050006) (w 0x20fc1f987bf8f82 0x2e2e1ee83369713 0x5fa5c6c4f30179 0x17142f34b8f804e)))))) (q (q (q (q (q (w 0x2ab45bd4b918872 0x2ab617983151702 0x2e425c5c6d51715 0x1b9c3834b918d86) (w 0x143c21382109727 0x183c2364b95862e 0x20844024b9789da 0x208618e8b62900b)) (q (w 0x17ba5b1c5690a19 0x942874b998b8e 0x1b9c5c48b409737 0x1dca5cec6bf077a) (w 0x42c09d47738f82 0x2e863738718973f 0x2d025cbc445172d 0xe1c4344b418dce))) (q (q (w 0xe1c43c4ba3924e 0xef45274ba59342 0x42c5024a4f9682 0x3f44934a0585e6) (w 0xbdc0914ba7913e 0xa641084ba985e6 0x130c15f4027804e 0x29e02280a6857f)) (q (w 0x9a022c045163d 0x79c120402783ca 0x8f60f3823c8483 0x1bfa17fc1e905fd) (w 0x18ec33946ff8c7e 0x115620984548ce7 0x1142226c4130899 0x105c2e444518826)))) (q (q (q (w 0x113e209844e8b93 0x8ea21ac4110869 0x79c121423b83ce 0x8fe0f3823e8487) (w 0x1962229c41308a5 0x79410846598c72 0x83e0f2820e8423 0x852109c1e50425)) (q (w 0x1b3c572421583ca 0x2c7e36686e295cb 0x291a502c33f1409 0x18c43244a4783ca) (w 0x191e31886468c93 0x89a112c1df0449 0x18cc331422783be 0x107e204841e8cc7))) (q (q (w 0x7f2330c6330cc1 0x47429641fd83ba 0x2b7e1a08ade8a5b 0x2c6a5a1c6cf1685) (w 0x17f45c84b1b8396 0x284e3608a129723 0x2d0255bc6b9156d 0x1b645584b418d7e)) (q (w 0x2d763528b5c9563 0x17a254dc6c11535 0x1afc52745e98dae 0x2d5e3198b56949f) (w 0x2625adc31d16b5 0x7743ba4099801e 0x1d2e3a580008eeb 0x23a1c7430001))))) (q (q (q (q (w 0x1e2c13740018e92 0x9be3c6826e8e93 0xd9a3c5c7af06cd 0x1ecc1b3478d8f62) (w 0x1ebe3e4847486cf 0x11d23d8c7cf08e9 0x1fa429e44758fa2 0x1ece40d869e8a7b)) (q (w 0x1db234fc81d0d3d 0x20d43c5476d906a 0x1e36415878c8f17 0x1dc23d9c82b0f65) (w 0x1fcc29e47718fe6 0x1dae3e0876a8a7b 0x1d221b3c7c106cd 0x208c3d747499046))) (q (q (w 0x1d0e41287428f5f 0x1dda137c82504dd 0x207c3be4777903e 0x1f0640f87c28efb) (w 0x23e1c81f0fc5 0x1fac3b240019026 0x1f163f587c48ecb 0x1d2a3e4c7eb0fc9)) (q (w 0x1fac3d8474b8fd6 0x1d6e3da875a8f63 0x523dac9570029 0x105400a447d88fa) (w 0x10462088014882b 0x52203c4070029 0x105c00a44138826 0x11e623c8014882f)))) (q (q (q (w 0x52241c4830029 0x253c00a47cf91be 0x1f8e4a280148fa3 0x523f2c92d0029) (w 0x258c00a47e992be 0x1fce4a480148fd7 0x52409c9150029 0x253400a481b92a6)) (q (w 0x207e47d8014903b 0x52411c84f0029 0x4c243401590de 0x209645984868027) (w 0x121a004c009090d 0x2324412400f801e 0x1ed646487b4890f 0x101a2e4c1eb0b91))) (q (q (w 0x7ac20b44079162 0x1f3e45187ce882f 0x1f8a3e8c8c30fa1 0x22bc3f247e3916e) (w 0x1fa646887e88fcb 0x1fca3f5c8d50fd5 0x22ac40947f39176 0x206e463881a9027)) (q (w 0x207a40ec8bf1039 0x2114411481f914e 0x5643180149047 0x2aaa412cab1065d) (w 0x1b6c5ad482b8c42 0x2660018098906b 0xed44ec8a1707d9 0x7d451c8304908b)))))))) (q (q (q (q (q (q (q (w 0x218e0308b96909f 0x21be1bf838110fd 0x22be17682eb0f41 0x22ce181830703e6) (w 0x237e30d842708dd 0xc5c57080230421 0x29243fc884e91f7 0x4c4ad49158d72)) (q (w 0x24b64d38009001e 0x251608781050821 0x2526087810512b5 0x25361da80fd0645) (w 0x176417a864f0751 0x81c5b7831b062e 0xea418a494f8c3a 0x1aae35586fb15c2))) (q (q (w 0x1bee10382f7062d 0x1f3a4a9c3dd146d 0x24a24abc0d901ce 0x11aa4afc3bd076a) (w 0x41408789450826 0x28de102831692c7 0x28e61c0838710cd 0x27d4555c4ff0821)) (q (w 0x2440c54ab18a26 0x2460c58093030e 0x2762422c37f1089 0x2cb61da82e9165a) (w 0x2d6e08781050f9d 0x2e5e0878105103d 0xc4a5d5c9bf0499 0x15ec52e4bad8056)))) (q (q (q (w 0x2ebe10e8b8294bb 0x32a5b3c2f516cd 0xc8a5d8c503022e 0xcec5644bb385e2) (w 0x2ede2cd892c976b 0x1c7a5dcc21d0bcd 0x14325ddc3c50b0a 0x2efe2b98bbd81de)) (q (w 0x28425e0c43b1385 0x3c42864bc38ade 0x168c2ce892c978b 0x1b6c08f8529178f) (w 0x1f925e4c4fb1786 0x2f2e004800f0026 0x1faa5e6c21b0649 0x2f3e4d78009001e))) (q (q (w 0x2f4604080690179 0x27425e9c33b0665 0x1fd43f687ad13be 0x18dc38289a893a3) (w 0x18dc3814bd58c62 0x2f662d1852697af 0xdec5edc6eb0e0d 0x2f76214846e86f7)) (q (w 0x256a5efc5711259 0x2d525f0c117023a 0xaa438c4b558242 0x20343244be3854e) (w 0x1e52324c6310f5e 0x1492167c2cf0e92 0x1f1a3cac6d70882 0x743d7c41f0e9e))))) (q (q (q (q (w 0x18d42e844098812 0x1f1e34d85e68c6b 0x1c2a5ebc63117ad 0xddc5ed4be58512) (w 0xee01d85e697b7 0xaa615482a51705 0x173a01dc0390075 0x11c42694b838b8a)) (q (w 0x18cc38b447188e6 0x11042f744738c6e 0x18d231bc6650c1e 0x13ec5de46358c62) (w 0x2f4e1798bd297cf 0xfc25f4c02f0821 0x93a5f5c377075e 0xa2c5f24bed8036))) (q (q (w 0x2fbe332872497cb 0x2f4a5f3cbe710d1 0xeac38d4bf18db6 0x2fa60f28be897e7) (w 0x2f2a5fac11f0671 0x1d6c3ea4bcb9276 0x1fe248807f09a6 0x15d2248c6ef0e31)) (q (w 0x2e2269c50f093a 0x104a3adc09d09be 0x203c32347d58026 0x20543304bf78f62) (w 0xb14164879097f3 0x2400787f297f7 0x9425fec97b0026 0x14a25ffc3f5137e)))) (q (q (q (w 0x2e525aac6db16aa 0x27ac17b80dd15c2 0x110c090852a9803 0x10842344c038db6) (w 0x166c01e892d09c6 0x1b4c5e085250a56 0xfc2602c44309f6 0x85c1274c078f7e)) (q (w 0x1eec1f84c098672 0x1c7c347871c9817 0x1c7e1fa8a150e3b 0x62a37bc6f70e25) (w 0x2f1c29347718ee2 0x1a645094be197c2 0x30364e289df0646 0x942607c6c5175d))) (q (q (w 0x277c38d48019002 0x1c0c52085ce9823 0x122e35a86430916 0x17fc5d784af0bcd) (w 0x12be10e86c50b8a 0x2da3cac4fb0f29 0x11b20c7c0bd031e 0x24b2520c60f0882)) (q (w 0x10d25d7c4d709c6 0x304e286850f093a 0x2d260ac00501ba 0x27426f8575037a) (w 0x17ac5c94c1788fe 0x2b2456f82108bd7 0x2b945bd8b4b0682 0x2dee0078be89593)))))) (q (q (q (q (q (w 0x127460cc0090869 0x202a60dc50d0a1e 0xe1c55d4c1d8f5a 0x2b0c1f84abb8ab6) (w 0x160c2bd87b09587 0x160e3a387808af7 0x2f3a1f6c9bf07d9 0x1c624dfc9af0026)) (q (w 0x277c4dd4bcf8d82 0x16742d18bca983f 0x87440085e69843 0x20062ff85c50d8a) (w 0xb7e16f82d50505 0x308e0f481e50625 0x1f5621d84430fa9 0xc8a612c6c51771))) (q (q (w 0x3032613c7b7138a 0x3742094c0d8d82 0x274636089d09853 0x11ba615c4fb13d5) (w 0x168c2924425884a 0xedc6064c2d8876 0x17bc15d823a981b 0x18f42e44c2f8bea)) (q (w 0x11b401284668b93 0x30343db83f49863 0x8745984c33876e 0x30de06e850e986b) (w 0xc5261cc21d17fd 0x140c20a4bad975a 0x30f626385ba9877 0x2e261fc6e70e2d)))) (q (q (q (w 0xc52620c2d70136 0x1c7a621c0ef073e 0xc8238fc585077a 0x311636283b30442) (w 0x178a623c2230649 0x2e2624c4ab0952 0x9a2625c0bb003e 0x166c2924c4d842e)) (q (w 0x199430785ee989f 0x18de369863698a3 0x1c542f78b3b0be1 0xe043824b3b8d92) (w 0x3156213821098a7 0x2e405d801f0119 0x315e26785ba803f 0x6740cd82bd0149))) (q (q (w 0x31663d98836814b 0xf961f2827b07d1 0xfa603680e50281 0x316e08181090f9d) (w 0x2a1262ec1130275 0x1042284a8586e2 0x283e0868a0e98bf 0x211a5b5c03f16d5)) (q (w 0x272c2dd4c6189a2 0xcd401f813c9397 0xad434080b698c7 0x76c1f3847b011a) (w 0x1c8c0c985af1696 0x13402382f9065e 0x14ac294839d0892 0x44c294472389f6))))) (q (q (q (q (w 0x1b9c54f883698cb 0x156c1c589bb153f 0x31a6032814098cf 0x2d6a635c6190dc5) (w 0x18343714b5b80ca 0x44c52f852a98db 0x31c6030841498df 0x1142639c6191651)) (q (w 0x14ac2948c758972 0x31e6366850318ef 0x40c08480650f9d 0x31f6084813e98f7) (w 0x84263fc05b0386 0x502640c02f0baa 0xc6a641c13b007a 0x9401781410806))) (q (q (w 0x31562148c54990b 0x321e18b8ae10421 0x1762644c0830179 0x17c2645c64f0416) (w 0x1762094c5ef0252 0x171c2eb4c8d8b8e 0x1afc4dd4c8f8c0e 0x324e27d852a9923)) (q (w 0x8fa64acc550a25 0x171c0944c978092 0x2c7a64cc6cb0c0e 0x13ec2854c9b8c4a) (w 0x327e213850a993b 0xfda650c1211925 0x14325f2c38517ca 0x1c32651c50b005a)))) (q (q (q (w 0xbdc5f44ca580d6 0x2582653c31b062a 0x1cbc4ae4ca98e52 0x3b421485129957) (w 0x2fbe3688bee995b 0x2772657c43d0bdd 0x206455c4cb189f6 0x103c20682e90702)) (q (w 0x2cde2c98b369573 0xd82659c4db0b81 0x32d609c813b00ee 0x32de0098009080d) (w 0x329c65cc6b116d9 0x71409d4cbb862a 0x32fe36b852a997b 0x4f2660c29b041d))) (q (q (w 0x1b5c5064cc380ee 0x103c2058bb8941b 0x81c1a6831a9773 0x3316213850e869b) (w 0x28ba663c5730e25 0x1d5c3ff4a2f86be 0x14a425c852a9993 0x2a260e18a889997)) (q (w 0xc52666c3570629 0x1274287435186a2 0xb941344ccf8a1a 0x134e269850c99a3) (w 0x2ee2669c4471385 0xfc25dcc6c50c02 0xb341fa4cd5984e 0xe045398b1499af))))))) (q (q (q (q (q (q (w 0x1b9c5094cd9876a 0x31663738c5919b7 0x14a266ec5670a25 0x149a66fc5250096) (w 0x338608e84498892 0x338e1da81b107e9 0x339636684fb19bd 0x2c7a673c7371295)) (q (w 0x14040074ce986be 0x29142958527096e 0xfc02486cd08da 0x33b6024852a99d7) (w 0x2cea677c657041d 0x1eb45364b3b8cca 0x15fc66d4cf19016 0x1ce44b0892b19e7))) (q (q (w 0x1adc1834cf58e52 0x3341834cf785d2 0x17c1ac826899f3 0x1ac4388831499f7) (w 0x33f60748b6d0a26 0x28fa67fc4fb1785 0x340e27d8d0181c6 0x15362a685450a19)) (q (w 0x337a682c44508d5 0x27d2683c6a10d52 0x109c2894d0989f6 0x140c0654d0b81d2) (w 0x343608380d705ee 0x9ac13382d30485 0x344627f850c9a1f 0x32da689c4fb1419)))) (q (q (q (w 0x17aa65bc955001e 0x4442244d15876e 0x345e27f8cc48893 0x2ae268cc5990b81) (w 0x11042fb4ab98dce 0x2ee44a84d1b8dae 0x2546312860d1286 0x25625dcc3b70645)) (q (w 0x140466f4d1d8e6e 0x348606c84069a3f 0xc12691c6150dc5 0x140c5064d258702) (w 0x30bc67585f49a4f 0x33ae30984410d9a 0xc8a690c0e71a41 0x18945944d2981e6))) (q (q (w 0x1b0455c4d2b8d9a 0x1ce4394892b12c2 0x1d5c67c8a349573 0x1adc55c869f0aa2) (w 0x257436086e70702 0x1ce439789611256 0x34ac47c82e90e52 0x33e6489840f081a)) (q (w 0x103c206857f18b1 0xba43638d1d1296 0x251c65486b71226 0x1dc47d440f99f2) (w 0x1a943538cc518b3 0x2ca41ab80e9027a 0x20e43ed852101e6 0x1ca44b0857f19b6))))) (q (q (q (q (w 0x1034205840f11f2 0x1b1c3128d1d1296 0x32ac4898cf9128e 0x102c39c892a8817) (w 0x103629789468817 0x22344a3810d1631 0x336c4e38cf50aee 0x1ca436e895d12c2)) (q (w 0x2544403883b0e5e 0x252c489862711ba 0x103e39c892b1a3a 0x21b441dc0e31469) (w 0x1adc55c85510ab6 0x244c3668b2911f2 0x25742078d1d1296 0x34744a5840d0e5e))) (q (q (w 0x2f2205c40b1286 0x119a206c4eb010a 0x914316440f884e 0x21b60db83f08c5b) (w 0x1492446c0e71521 0x11fc29f88f988a2 0x2f02489cccf0aea 0x102c4ac492b89f6)) (q (w 0x25461a586e28817 0x14a24aec3ab0671 0x39c09e4ab98a02 0x1b6c0898b189953) (w 0x176c66085d69957 0x256267ac6ad1983 0x34762058cf98696 0x318a68bc0d91a2d)))) (q (q (q (w 0xff43914c63821e 0x16f4391c13f065e 0x32846728041009a 0x177a2dec10f0d9e) (w 0x1b6c19c4d2b8c9e 0x14bc5a389429a5b 0x2564697c40b0d9e 0xcba67cc40b19f2)) (q (w 0x64c09f43d187a2 0xe7401f8ac90a4e 0x1b6c11f87390e52 0xcb615b832d0226) (w 0x39c07185bd1a41 0x1b8c27d850f0a16 0x256468e840b0db6 0x16f66738cf9128e))) (q (q (w 0xc5a2cac4fb0b29 0x16f44ac4ce781d2 0x94016813c8b7b 0xfc0208c6e99f3) (w 0x11ec2d74d1d8db6 0x2d4c2308b1e9a63 0x13ec60144618696 0x44c67c8461080e)) (q (w 0x102c4ac834b0b7a 0x101c6978946880f 0x252c20589590696 0x34740268722880f) (w 0x33e43718d2101c6 0x13ec29585bd0696 0x102c4ac86cf0226 0x101c4a1852f128e)))))) (q (q (q (q (q (w 0x14fc65b44619296 0x12e42308a35199e 0x44c27d85290a56 0x101c4a1852f128e) (w 0x102c4ac86cf1296 0x2542203c9590e6e 0x189c37144618d9e 0x2542391c6cf0b7b)) (q (w 0x17624a1c6cf0c3e 0x35c18b4b538cea 0x316409e4cb7840e 0x5460a880ca98b3) (w 0x193c2ec4d218a0a 0x34ce1c083f09a5f 0x2d9a034c06908d1 0x2b041cf8b6787b2))) (q (q (w 0x34d617082d70506 0x149c294844b1875 0x18644a84c3b8dae 0xb4450e49518db6) (w 0x34de36c8330943b 0x34e624a853708e9 0x34ee33286d10bed 0x210a69ec02f041d)) (q (w 0xc8a69fc1b90362 0x1bda6a0c68d0d12 0x1d421cac283072a 0x56237bc4ff01ba) (w 0x13840074d4386da 0xda41414d4589aa 0x31c18782fe86d3 0x6c3a78d38861f)))) (q (q (q (w 0xc1438383070e0a 0x10c08580a29a73 0x10e0228345065e 0x313a022c8af060d) (w 0x28f2051c6d30a02 0x350c0cd48af8212 0x1b9c1c58a7e989f 0x350e1c4870694ff)) (q (w 0x28426a3c1130a4d 0x2f340fe4a118ace 0x1e3c3a5877701fe 0xa3438547778f22) (w 0x27245248389060a 0x2f3639488d2851b 0x34960ee81e11a49 0x233a6a4c6cd1631))) (q (q (w 0x1adc6924d4b8e5e 0x353631288b49a4b 0x77c36184390bcd 0x10645b64d4f83c6) (w 0x1fe43d985d309ea 0x1ece0f181dd03c2 0x44c637832d15c9 0x353c2f388b9086e)) (q (w 0x22d435a87b31006 0x189c30c86251182 0x1b3c0f181df0bf6 0x1cbc46786e70682) (w 0x1ca446988c50d7a 0x78e1a086cf0dc6 0x78c30683411451 0xcb6089852a83c7))))) (q (q (q (q (w 0x20d20f1c1e31195 0x3c451b45e98bd2 0x22d60d483f0906b 0x2ea572c4fb1989) (w 0x4fa6a8c4f303ae 0x15a46844d539a3a 0x17ec6a78d4c8ad3 0x353e35883169a9b)) (q (w 0x232a6aac7ad0649 0x1b045e64d578e5e 0x1c625e6c1e31152 0x1ad43d94d598f4e) (w 0x1b8c2fd86191182 0x1b9c1ab86cd179a 0x1e946ab88cf11a6 0x22a439488d314da))) (q (q (w 0x1ece0ef81e103c6 0x1ecc460c7391159 0x1b8c3538ce68f67 0x1b9c2bf8716979b) (w 0x1b9c2bf8ab29ab7 0x7840ef872911a6 0x1ecc45c81e31152 0x355c4678737117a)) (q (w 0x15ac4fa41e39182 0x3a459047b389f6 0x13fc6004ab383b2 0x78e0f188ca9803) (w 0x232a6abc4bb089d 0x232a6aec8ad0e72 0x34946ae4d5f86ba 0x35760f188a51492)))) (q (q (q (w 0x2aa446987291195 0x22a40f188a5115a 0x357c0ef8d5d0f4a 0x357c1a588ca9abf) (w 0x35863658c6c9abf 0x1ce44548aa91159 0x23146a686e30d9e 0x77c39488d31ac2)) (q (w 0x200c3d281e3114a 0x77e4658d5f1aba 0x22a636783490dc5 0x352a456c0cd1669) (w 0x2cea0efc8cb03be 0x154441d48c58c1a 0x20c44308b93166b 0x349437387571532))) (q (q (w 0x22f446986b70702 0x1cbc39b8729119e 0x77c45c81dd03c2 0x77646081e3114a) (w 0x134a0efc1071a4d 0xff419741e181ce 0x1d643cb41e3827e 0x7760ee88ca8eb3)) (q (w 0x3282094c6cb0251 0xd1c39148618db6 0x22961a98cb68e47 0x2eea45cc3571799) (w 0x1b1c4a648bd8d82 0x21160d488449183 0x3002355c6f30d55 0x1b6c63746f38022))))))))) (q (q (q (q (q (q (q (q (w 0x233e0058c789197 0x2ac2469c6b714fd 0x6dc55d494d81d2 0x122e246848a94ff) (w 0x3212246c1b10e3d 0x11dc60b471f805a 0x2aee1a08ac89563 0x16b62d6847f0b61)) (q (w 0x16c62f986a30bed 0x303a2f9c2f71149 0x13fc60a45f78bfe 0x2b2635f8d5a914b) (w 0x319a38fc34f0e3d 0x1b3c55d4b3b8d6e 0x7d435c85d29577 0x4c5bd4bbb8b8a))) (q (q (w 0x30401d87a096f7 0xc2418282a706c6 0x1d5c5538325049a 0x1b1417487ad0f12) (w 0xc121b1c1dd043a 0x1d5c1b1824d0512 0xa2610e82e90f12 0xaa415785830499)) (q (w 0x17dc10e86c50bfe 0xec060874a8553 0xc242e98325003a 0x1e0452487f9138a) (w 0x102c17486b90f06 0x7d436285c5063a 0xee0ee821d0bfe 0x1d5c14480170611)))) (q (q (q (w 0xa2618e840b05d2 0x11641b1c493083d 0x1ffc2e985d10032 0x1f1401d824f0512) (w 0x17fc2f386b90f22 0xaa42e286c5043a 0x17dc31981f505d2 0x13e434f403b83ba)) (q (w 0x1f0420f42a98de2 0x1eba20fc4930f9a 0xa2c01d841f0552 0x174c2e884590926) (w 0x102c35c82890ffe 0x17dc31984af063a 0x179c1278035049a 0x1714362821d0bfe))) (q (q (w 0x7ec184403583ba 0xaa62e486b28513 0x1ae41848cc90ba5 0x116656785e4883f) (w 0x12be01785d50869 0x8c47d805f0829 0x267a27cc1e50d62 0x10e42f145838d86)) (q (w 0x17c11782668bc7 0x1e86307846a8de3 0x1ebe08881070fd5 0x1f0628680f11851) (w 0x6840d181bb02b1 0x3dc178832482b3 0x2f360728c68959f 0x502600c0e9190d))))) (q (q (q (q (w 0x8b44894c0f83b2 0x12145c3826115a2 0x4f426981c50802 0xc00381411946) (w 0xe6c17986a700d6 0x3a4102831b0732 0xd3c41a86b113d6 0x10442ba85109227)) (q (w 0x260260ac4790906 0x228260bc5850b02 0x305e60b88930afe 0x79407484f91829) (w 0x2494363897c89f3 0x319e11582609853 0x1dc09e804914e1 0x333c28784350822))) (q (q (w 0xc5461186b105ee 0xd361a780e9069a 0x97c611c4030281 0x244c1a6834f01d2) (w 0x9a467d84f898d3 0xe641cd8913069e 0x9740a044f9840e 0x1dc45244018802)) (q (w 0x1004103826909f2 0x308a200c0e9069e 0x3a4634840104ae 0x1006489834d069e) (w 0x17c50e8c670505 0xbdc2698c15090a 0x100418b81e90d62 0xe5c1cd838d0732)))) (q (q (q (w 0x244c1a780e9069a 0x210c0da885e869b 0x6ac0d788408803 0xba42f641af8802) (w 0x13e61c287068803 0x1b041748c2707dd 0xa741b445ed876e 0x28840bd817d057a)) (q (w 0xe408042bd833a 0x22921b4c3230642 0x149a37dc0dd0df6 0x2b8a489c03d0082) (w 0xc7a50ec6d70882 0x1a2571c3c501fa 0x161c38b40698852 0x16243b446ed8dda))) (q (q (w 0x222c3c1dd0b0e 0xc9a274c4e909ba 0x7740a3432783ba 0x2d5e0ee8b56828f) (w 0x1cfa459c1dd1165 0x774000473f83ba 0x1d0e0ee87428003 0x1d123a7c1dd0e9d)) (q (w 0x7743a5474583ba 0x1e460ee87908e97 0x1e4a048c1dd0121 0x7743c7479383ba) (w 0x1d260ee87488f1f 0x1da2137c1dd04dd 0x7745fd476983ba 0xb3e0ee82ce97f7)))))) (q (q (q (q (q (w 0x112204c1dd0811 0x77469c404583ba 0x7760ee8776982b 0x2b9a2d5c53f0b55) (w 0x1c8c49346938d26 0x194401782148eef 0x1a1c135846f0c96 0x36420846518c52)) (q (w 0x13f4286850b1946 0x9a45d7822f0ac6 0x1dc53286290ca2 0x17c11782688ca3) (w 0x36421a895b0c3a 0x158c286850b1946 0x14a425c85af08f6 0x13ec08986db0a56))) (q (q (w 0x19444b7852f12fa 0x1c544d889250b6a 0xb0c4dd865b0302 0x19462c283bd0e3a) (w 0x22a437186cb123d 0x173c24a85ba94cb 0x7e43b4841b099a 0x25bc4ca865d0cbe)) (q (w 0x1844314861d133e 0x1ee43de87f90fe2 0xfce2fd863307e6 0x44c09f8d0303b5) (w 0x16d40c0852f12fa 0x37c4ad441b8152 0x4fc0ed84cd81aa 0x25f408985cf827a)))) (q (q (q (w 0x308e214846a95cf 0x3cc4b18521086e 0x2afa2e7c5b50b9e 0x1c6c34586930362) (w 0x2b9a4b1c3bd0b0a 0x216420d896f0b9e 0x1bc41358a5305ca 0x106e2c285b50302)) (q (w 0xc7420d865107e5 0x1c74348830107d6 0x1bbc34a868b14ba 0x1edc3eb81ed0e36) (w 0x26c420381b107e2 0x106e1de85851376 0x99c13082c307e5 0x106c4928aa9042e))) (q (q (w 0x1a543458a5d0e3a 0x7b42c2871b0dde 0xef41f887b7138a 0x25f220dc4070362) (w 0x16ec2978551146a 0x1dc42c896f09a2 0x15441ca45cf80e2 0x7ac09c85bb03b6)) (q (w 0x192c42c85d9099e 0x99423a82e505a6 0x89c1f989950cba 0x1dfc142828703f2) (w 0x1d143a5874f0f1e 0x30407c8217055a 0x292c6068aa901e6 0x269c4d885cf0836))))) (q (q (q (q (w 0x18cc2da818107d6 0x1a2c52e89bb0e3a 0x161438d86ef0d2a 0x6c0f68245019a) (w 0x1ef43f887b7138a 0x6c41de896307e2 0x1dfc1134265880e 0xdc0c443958e96)) (q (w 0x1e6c1824037830e 0x1a4c38d868b04ca 0x6c460583bd0b0a 0x14fc2d74187877a) (w 0x14ac1f9c4b904cb 0x14a41f9850c8837 0x13ec29586db09f6 0x1c5436d811307e7))) (q (q (w 0x186c22f44758b6a 0x25bc66286ad0b9f 0x3e43ba46518a5e 0x11d44928c0d0182) (w 0x7bc4ca865112fa 0x60420388ef03ea 0x1bbc38e86330d26 0x3341de85850e36)) (q (w 0x6c0f687b7138a 0xfc43dc8a49060a 0x1a2c34981b1030e 0x258c1de85850e36) (w 0x8745888b1e830f 0x249c4608aa912fe 0x32644d0861908c2 0xef438e865b0d26)))) (q (q (q (w 0x1d2c3c844758b0a 0x30407c82ad0ca3 0x18cc2c28c0d1552 0x7d44788777138a) (w 0x1c7423a899703f2 0x271400d8585077a 0x1bc61af8a6488eb 0x1c6c377872f08e9)) (q (w 0x101c1de85851376 0xef40d883f10f6e 0x6c455e818712c6 0x161438d868b0d26) (w 0x273419a4187877a 0x44c06683f288eb 0x25f449285b5157e 0x185630a86f087e7))) (q (q (w 0x185448f83490b79 0x1afc35e86c107e6 0x1a4c0c386bb0d12 0x6041de81b10b0a) (w 0x2d7454843498e2a 0x4f44678d1d1036 0xd2c08988211286 0x247c4bc81f51322)) (q (w 0xcac2d845bd91d2 0x238a195cd130882 0x27ea30ac97703ea 0x33e2195c6130656) (w 0xcac21a834b0226 0x326427d850f199e 0x23640fa891c8657 0x16f464c86150656))))))) (q (q (q (q (q (q (w 0xd2455f8abd019a 0x1afc35e86c107e6 0x196c0c386bb0d12 0x60438a871d0d26) (w 0x61e0d88585077a 0xcae315807704d5 0x20fa1a4c6730d0d 0xef40c383f3980e)) (q (w 0xa4434341878362 0x1d2c3bc45bd8536 0x1df411241fd83fa 0x1b2c4d142258f1e) (w 0x1a6c2f246f18d92 0x2a9a3a7ca59064a 0x88432f83c31ab2 0xc260fa83088eef))) (q (q (w 0x2b323bcc49908d1 0xcfc5c0477d83ce 0xc1c00d81fc8eff 0xd3c1f441fd860a) (w 0x39419f8b7e8f37 0x258e14f808a9043 0xed41918a17136d 0x10a407385129497)) (q (w 0x2a46020844e94cb 0x94a566c6050be1 0x320c65d4ae783ea 0x1342f74b1181d2) (w 0x44c19a4b5d8be2 0x2e0606c813a96ff 0x301e09f80c30281 0x2a9a605c0e70281)))) (q (q (q (w 0x109c2eb4c27843a 0x269a633c63d0c72 0x4443da4c698e72 0x23e23dacc07027e) (w 0x23e63668ce509f6 0x1ed60a080e70f69 0x31be06c81070275 0xc141df828f0075)) (q (w 0x292435e82e9184e 0x17443c08a59138a 0x17140fa87830ff2 0x325c199428f8bfe) (w 0x325c1984c798662 0x30025e9c2f317a6 0x39c6074c8593d6 0x325e147824c981f))) (q (q (w 0x2fe2559cab30699 0x331c43d4bf98f26 0x7b42ec487b9356 0x176469e85d69943) (w 0x18f431c8277196f 0x12c02381589977 0x40c09d41598016 0x31761a28c5c998f)) (q (w 0x33ee08380d90279 0x4a4692c7371311 0x18f431d89a70c1a 0x34e6089813e9a4f) (w 0x15fc07e81b11865 0xb406284129867 0x37c06a8412818b 0x300269ec1cb0272))))) (q (q (q (q (w 0x27c26a5c2f3067e 0xe0443d49f18216 0x18e431f837106fe 0x21ee02584548c7f) (w 0xcba6a6c729134d 0xdf43c94d59823e 0x28241f74d5b86e6 0x1c440ba83a89abb)) (q (w 0x27d412e8141062a 0xa0413b88b901d2 0x1b8c35386a518d2 0x162460a425d86be) (w 0x18bc37386b719b6 0x26aa317c2e912aa 0x29244e4862f0e5e 0x1ee407b80ff13be))) (q (q (w 0x18fc1f785ed0f6e 0x248c1db825d1212 0xb0c58f88a912f6 0x9761af8c691276) (w 0xc4c18b80e10751 0x353412e89ae8c5f 0x3a45ca425d934e 0x26244bd852f12da)) (q (w 0x1cdc35286a70d9a 0x32ec13b88c90dc6 0x18e42ec85d7005e 0x18e665d83570c7a) (w 0x8740fa86b9192d 0xd5c484463f8bfe 0x23b431c89930c7e 0x22a61618d27133a)))) (q (q (q (w 0x25b445c8c5516d9 0x1b344c4897b0a5e 0x22a437187370d4a 0x18e44c9863f1212) (w 0x9dc693899d0586 0x1cc236427791da 0x9dc23089228c73 0x1d0c3af425d84ba)) (q (w 0x97612e89a684ef 0x1a0c12e8d4d135d 0x1d0e3e3832084bb 0xedc44d8d591245) (w 0xc4a3afc3ab077a 0x317c09c43138d4e 0x13443047c78a56 0x33b2454c23f047a))) (q (q (w 0x13422848c9809a 0x28a6514892292ab 0x134c60081751641 0x319c4f589f5199a) (w 0x25b435286a701d2 0x2c7c4bd852f0dc6 0x25b62da872f090a 0x23b418281ed04c5)) (q (w 0x20fc10b821d0eae 0x97466d82e90802 0x15fc51483810d6e 0x1ce449d8b1f12f6) (w 0x4a44ce872f1356 0x1ca44d7863d0c76 0x2b4a12ec96d1212 0x23b4484821d0802)))))) (q (q (q (q (q (w 0xd2c1af83571246 0x18ec094899d04ba 0x26ac39c893b0c7a 0x2d5a12ecd250e5e) (w 0x14bc5b045538aa6 0x18f621a850a8c77 0x142c28780e30ae9 0x97431388ec9213)) (q (w 0x25b6071813a91db 0x97439b863b1311 0xe741f181588c77 0x14a429386b108a2) (w 0x15dc2c2889b021a 0x1214240828104fa 0xcbc4914159935e 0x179c3da821d0326))) (q (q (w 0x201421b84510082 0x1c6c08688390a56 0x22a447c875f0b5e 0x18ec4bd815909f6) (w 0x26244d586bd0dce 0x1ca439b872f135e 0x26744c985c50dba 0x9f430686190c4a)) (q (w 0x9742fd84850902 0x23b412287391276 0x9f602d813e82b3 0xa060fa86b90609) (w 0xfba1f1c3b71871 0x11c2284481942a 0x9743708158890b 0x97619d8bd282b3)))) (q (q (q (w 0x203231dc2eb0609 0x1d2c5fd46dd8e92 0xbec08a8b088ebf 0xec4248411589fe) (w 0x1e3c10d87448923 0x226e025844e8f6b 0x1e423c6c2eb0f19 0x144a476c3bb0762)) (q (w 0x3b45814923804a 0x22be02d88ae9277 0xc7a4bdc6d71631 0x1a542f24989842e) (w 0x267607f87449327 0x26ae1f78247154d 0xaae15582af0bc9 0x61b480010ec1))) (q (q (w 0x25b21b4c61d0429 0xbec58345e5839a 0x25b60dc8cd68ec3 0x269a4d7c0470335) (w 0x1914382415982b2 0x7d41bf8302934f 0xdf40fc83029453 0x269e1c289a695a7)) (q (w 0x1fa2584c2ef0f21 0xd141e84b6180c2 0xf340f3828287a3 0x56419983350792) (w 0x2f4e00b8bec972b 0x94a5f6c60f1a75 0x7bc3ba4bfb8516 0x13a3bac1f505d2))))) (q (q (q (q (w 0x1b5419c4c15812e 0x319e1a2813a9873 0x1e3a31dc3790c75 0xb02634c3af0772) (w 0xd3c18d42c185ae 0x32ee0e3885e992f 0x33360f481e70661 0x1b442e386651599)) (q (w 0x33b608787e8959b 0x2eca692c6050bad 0x641274bb381ee 0x243c56689049a4f) (w 0x19541074acd9206 0x59c0b283f08cab 0x34962e38d2482cf 0x262141c1590505))) (q (q (w 0x5641e5409982b2 0x20960ac88248797 0x2b421cfc159073d 0x5641c74ad182b2) (w 0x291e0ac8a46871f 0xe4a1eec15907b9 0x564556439382b2 0x2e2e0ac8b8a955b)) (q (w 0x224a9c15912a5 0x564007400982b2 0x4e0ac8012801f 0x306260dc1591835) (w 0x5646214c1982b2 0xb7e0ac82de9887 0x33aa3eac1590fa9 0x56469a4ceb82b2)))) (q (q (q (w 0x34ee0ac8d449a6b 0xaf2274c15909d1 0x5645bd42bd82b2 0x5660ac877c96f7) (w 0x207a3bec1030fd1 0xecc3c84d458012 0x2400988129a9b 0x357e00987e89ab3)) (q (w 0x3516009800f1a89 0x34be30e82031a5d 0x80e30e82031a55 0x34ae00480130f9d) (w 0xa0a6b1c5c50ba1 0x313c0d043e187c2 0x1c2a627c1090142 0x1a641824d658702))) (q (q (w 0x240078d5e9acf 0x7f414383ee9abf 0xe1c43241fd860a 0x359e6b38706850f) (w 0x35a60f481e5062d 0x21d26b5c5c50ba5 0x2102528ca511976 0x210a65dc1bb0386)) (q (w 0x32ee65d885f0396 0x9a2521ca4310c9 0xa0a6b6c2e50c52 0xa0a6b7c2d305ba) (w 0xaf21eac3db07aa 0x33b449343db8296 0xdf40fc830499db 0x34ae0078d2a9ae3)))))))) (q (q (q (q (q (q (q (w 0xa0a6acc00f1ab1 0x40c1ed43c98792 0xf261e683c887b7 0xda6130836904d1) (w 0x19821edc01107b5 0x288c1414661855e 0x2f8c1f74a2387aa 0x42c0e3813a97c7)) (q (w 0x35d64a48b8a9ae7 0xbcc5708b951559 0xc541c98b2a972b 0x1d603a8d6c9aef) (w 0x35b6081810912b5 0x24b26bcc6690be1 0x2b045b34d7b8ac2 0x8ac1344ac18506))) (q (q (w 0x16644964b6785a6 0x35fe2cf892c9afb 0x148215ac2b50341 0x40c4094d818fae) (w 0x1ac02f87e89b07 0x3841cf831a9b0b 0x348e3658d2281c3 0xc6c17a81ff0505)) (q (w 0x26ba6c3c39f062a 0xab438c49af8096 0x35ee2b68d7a9b13 0x362e32684230bbd) (w 0x35e22d3c5a71afd 0x2f8a0acc28302b2 0x4243be4be38776 0x11bc25a84548efb)))) (q (q (q (w 0x196c2d84d7988d6 0x363635185da9aff 0x1faa6c1c1091b05 0x90a6c7c1090206) (w 0x12f42344d918566 0x365631086e29b27 0x24b236ec6dd0c8d 0x27846794d9789b6)) (q (w 0x200c5c84d999726 0x367617488c09b37 0x367e36186c7123d 0x1da26d0c14f02f5) (w 0x10dc6bf4da383f2 0x369639a893c9aff 0x2ee26d3c09d0175 0xeb46a64bb985d2))) (q (q (w 0x40c08487e49a9b 0x36ae52c80349b53 0xe923bac1f30ee9 0x130e33784bf0986) (w 0x1ffc3fb87891b55 0xba42e281f50ba2 0x355e6ab8c2e8cdf 0x178a6d5c6190bbd)) (q (w 0x199c2d845e38d86 0x175c32a85da9b5b 0x36be07e889c8cab 0x256a6d8c6031329) (w 0x1242fa4db380c2 0x22dc03b8a529b6b 0x36de21e85b094a7 0x6840cc859113d9))))) (q (q (q (q (w 0x36b621e8dac9b73 0x36ee306860f12dd 0x11d25a4c2d71691 0x22449644758db2) (w 0x2260be817f029e 0x32ba6d9c06d1b65 0x17fc6b14caf8cce 0x285650a86929ac7)) (q (w 0x36f61db8a9507e2 0x1c6c38b83b116ad 0x2fce4ef8bf29b7f 0x284a1ecc3d907c1) (w 0x85c2d843e193be 0x370e08581389b83 0x18d2646c6051919 0x4fa31ac4731066))) (q (q (w 0x2e7a419c34b0216 0x2a2442e4b9f8696 0x1dd63ba83049b8b 0x2afa6e3c1ef0609) (w 0x35741834a15942a 0x256a6e4c2e9076e 0x12944b14dcb80b6 0x2086179882092c7)) (q (w 0x362a6c1c10b1b05 0x183c6d64d8b8c36 0x2eee2ff8bba9b5b 0x2b3a376c6bf0dd9) (w 0xd3c5594acf8d8e 0xcae1af832a9567 0x2ee25d9c6c71765 0x183c6574bb98d82)))) (q (q (q (w 0x350e35b8d42995f 0x309a144c6b90511 0x1ae46b84c278d8a 0x2b061cf8ac09ae3) (w 0x3592629c6b718a5 0x35a46c34d658d6e 0xa3635b828c9b0f 0x313a3bbc6c10eed)) (q (w 0x19b42614c4f8016 0x2ab66b48aac8987 0x35da15ec1bb0579 0x17fc3374d779ad2) (w 0xd60fa80348cdf 0x242193c473064d 0x1af46df4091834e 0x77636381dc834f))) (q (q (w 0x15cc18a86b10a19 0xa3a239c3a301de 0x11fc627428f8d72 0xf6e06a83da989f) (w 0x502337c6b90cdd 0xbcc5a14dbf8396 0x6ec6c1813e9687 0x280e5018c269b9b)) (q (w 0x373e52c87870069 0x200c18f851f0bcd 0x27626e8c6c30f4a 0x16446be4dd38f4e) (w 0x226e25d889a9afb 0x288a6eac06108d9 0x22511c3d516f2 0xfc2270c4e109aa)))))) (q (q (q (q (q (w 0x2b846ba4a15942a 0x233419f82f31042 0x2de603281389043 0xe926bac7a7063d) (w 0x201c3a142b5856a 0x1d0e3ef87dd0f5a 0x2dd226ac4d51a31 0x79c0f588d50cca)) (q (w 0x1f7e39788cc8fbb 0x112583c4ff160d 0x1ae4569830303f6 0x1c3c0158c94808b) (w 0x117c2eb86550536 0x13742e04655884e 0x36c27f8a3e89bb 0x2b4e0158512947f))) (q (q (w 0xcd25bac43315e2 0x5fa64ac1e903ce 0x68268cc08101da 0x37662cc8dd7813a) (w 0x376e2e3860908bd 0x24b24f6c9ed0331 0x2bc26eec5630ade 0x1e42104c5c70412)) (q (w 0x10d26efc3750706 0x36c57c4de1892e 0x378e06d895a95f3 0x1432184c6b90611) (w 0xb341294de58d5a 0x3c00984109bcf 0x37a6219842d090e 0x306400984150a21)))) (q (q (q (w 0x1446243800f0012 0x7760fa81ef03b9 0x13fc27e84870825 0x10f422284290842) (w 0x184c236846f0a1a 0x2dac0f384149833 0x118c35684ff0bea 0x30642868513004a)) (q (w 0xf2a60cc6cb0c26 0x7460e883f915f6 0xc7420582e903b9 0xa401280b483bb) (w 0x1cfc3ae80d28797 0x86455340d3880e 0x25c6dc43f98786 0x2c2c26085c08ebb))) (q (q (w 0xa421984e90a22 0x143427e8513085e 0x946e189ce89d3 0x39c40e45118052) (w 0x25c05a49cf81b2 0x2454456830295f7 0x20961e48824915b 0x22ca6dcc35f1a45)) (q (w 0x357414048b38066 0x370e17482809abb 0x14326f5c4fd0a19 0xd744a04ded81b2) (w 0x1a943538c849bdf 0xd741ab88f6990b 0xa2606882889be3 0xbb618182ed0811))))) (q (q (q (q (w 0xd2204c4fd0a15 0x1e1c403830901a2 0xba43d287a91492 0xd6403b8a709be7) (w 0x29c627e86b286b3 0x1e243ab8bd30611 0x7d43378d630ffe 0x87417486b90bfe)) (q (w 0x7ac46288c68cdf 0x2f4e66483028f13 0x27025c8c21d1721 0x10742e949c181d2) (w 0x332630185d383ee 0x21126fac4d708d9 0x121c20a4845859a 0x9c416b801e890f))) (q (q (w 0xfd616283f49bef 0x31c26f3c0591bcd 0x2994286813909fe 0x7e04e801e9bf3) (w 0x144c08481030821 0x15cc6fdca651bf2 0xeec1fa4dfd81c6 0xb5e16b828287eb)) (q (w 0x11a26ffc0cd0605 0x1cc2374e0180e6 0x32e665c89c09c07 0x3a419f810b1729) (w 0x381e1a78b109c0b 0x7d414082ed1229 0x26e04d8df685db 0x37de1c182c907ed)))) (q (q (q (w 0x11ba330c6610e2d 0x1943f14e098c12 0x38361e3871c9c17 0x383e28989450279) (w 0x37f24cec0f71339 0x13646d34dfd8376 0x384604b87ea9b4f 0x33d26f6c4ff1bd9)) (q (w 0x13f456d4e1381ce 0x385608d833895b7 0x311a45ac37f1169 0x35343c7874b133a) (w 0x3f46064c47875a 0x138c0044e178b16 0x8e470a4e1989ae 0x83421985dc8473))) (q (q (w 0x386e3978da49c2b 0x25ba70ec52f125d 0x38864c58e1f8a5e 0x388e4d1866f1331) (w 0x38961bf81b71579 0x2382713c52f11f9 0x6e44204e298a5e 0x28241404e2b836e)) (q (w 0x28260db837f07ee 0x38b647983b711b1 0x257248ac91515d1 0xefc38d495d842e) (w 0xdcc1824ae98dde 0xe543bd81fb04de 0x3fc6b886b9044e 0x1d5c5538bb30646))))))) (q (q (q (q (q (q (w 0x2832113c2e90f5a 0x28c70c477b8226 0x38c64aa832e9c5f 0x1492719c06d1951) (w 0x199c5cc4e3589f6 0x38de08f8b189733 0x14aa71ccc310821 0x19cc2de4e3b8faa)) (q (w 0x38f6138847709c6 0x2b5c44f886f030d 0x1c645664e3f927e 0x8744828c990cb6) (w 0x27144ef8321042e 0x1a2434683f10f6e 0x2b3635a89030d16 0x23dc56683b71549))) (q (q (w 0x2a5c1af88d706ba 0x34545524acd86ae 0xe1c0db855b159a 0xd5c1ae88f7152e) (w 0x2b3439b8900959b 0x39061ab8867121a 0x2a9c3dac2190f69 0x34a721c68f0dd6)) (q (w 0x101c3a287cd0aaa 0x391639b88748f9b 0x1ed439f80f9063d 0x58c323878b101a) (w 0x390c6298707092a 0x1edc4e280cf01a2 0x2af40f781f5116a 0x2f5417486b70352)))) (q (q (q (w 0x6a417486b7157e 0x1cfe45a87b91392 0x1ed2406c7371319 0x2af454a878b03de) (w 0x58c0b381650f6e 0x59e06880cf05d2 0x1eb43ab83670ee9 0x2a4c418815f0436)) (q (w 0x33c0b38b931a2a 0x57e37386b705d2 0x12540b0878b0ed1 0x2e4c62985370962) (w 0x277c4188cdb0e32 0x1e5c3ab82c50592 0x57c55f83071b92 0x1ca44c786e70d82))) (q (q (w 0x203435b8737130e 0xba443784071c8a 0x1cdc472415f9c82 0x17020afc35f02be) (w 0x142a0b0c5910abe 0x13720b3c5131c26 0x1ca459c421b8b32 0x246a0afc15f076e)) (q (w 0x57e1a5815f0e6e 0x21bc44481871051 0x23cc1da873e89bb 0x6dc2ad8d151142) (w 0x61c440473f8d6e 0x1ca471f873f10be 0xd7c1ae840709ba 0x57c720886f0696))))) (q (q (q (q (w 0x336c2db8b9282bf 0x1e5c3ab89df1062 0xdb4170828289bb 0x376404e819b1aa2) (w 0xdb60eb84db1692 0x14a429585a308a1 0x1dd602683388b6f 0x20a62ec8299196d)) (q (w 0x17e2196c6db0659 0x384e36b85250d5a 0x38fe25a800f08a1 0x1c2a721c4e71a89) (w 0x16ba384c7090d16 0x3916293852b0a8e 0x350256dc56515b5 0xedc2f583f1142e))) (q (q (w 0x391e5ed878e9a83 0x392627882e10179 0x144c28785410ae9 0x212403988fc8a83) (w 0x210c08188229c97 0x382a411c07300da 0x208c44888510206 0x208e0a0813b1906)) (q (w 0x333a428c3891b8d 0x4640654dc78d62 0x1faa705c50305f6 0x393632d86650e32) (w 0xdc41c38a190629 0x30443db4e4f8602 0x39461bf81869823 0x61a2edc6070bb5)))) (q (q (q (w 0xfb41294e538702 0xd22129c2cd00b2 0x17d21a4c477092e 0x1b5c22081e703d6) (w 0x166c6a243ed9176 0x232471c44978b42 0x110436b81df08ce 0x330630c8cc08beb)) (q (w 0xe0414084dd1579 0xedc17481f50d72 0x38e639b88be89bb 0x7940f482730c5d) (w 0x61c71c427384fe 0xe0439488d51106 0x1f943668b29103e 0x18be00680070022))) (q (q (w 0xe4060801b0729 0x2a841838247054a 0x1eb43ab83ef1772 0x1004726883f0f7e) (w 0x4436083b705d2 0x1b9c458800d000e 0x30646383810d6e 0x44409834b14dd)) (q (w 0x22fa123c00d000e 0x17c4060c7370182 0x1b340f581e7118e 0x33a4451439591aa) (w 0x1cdc45f8401043a 0x18bc0868247072a 0x443f28b29103e 0x2354366800d000e)))))) (q (q (q (q (q (w 0x280c55043958e52 0x44c123462f876e 0x3400380111026 0x1f3c0fa862e848f) (w 0x4430c86270fa2 0xe0435b800d000e 0x1f4430688c68fa3 0x229c1ab82728fa3)) (q (w 0x1f9438083950fa2 0x235400680070022 0x2342123c2470e52 0x2e42123c2470e5e) (w 0x22fa139cc27183a 0xf9a1cac7370a5e 0xd2c6668c951b06 0x1c00888130d9e))) (q (q (w 0x9e613f8279001a 0x22fc3e784dd11a1 0x4439b8a530e5e 0x22dc312800d000e) (w 0xdcc403803a84ff 0x18fc31787a90592 0xd7c3e781f5184e 0x4435c839504fe)) (q (w 0x9fe1db800d000e 0x7940f4835719cd 0x235413f827887cf 0x207c12388bb0fca) (w 0x44003800d07ce 0x304468427f8e52 0x17c43c488d50fbe 0x7ac46686cb0c1a)))) (q (q (q (w 0x1e2413c88c703ce 0xf9c40f87e504fe 0x44003800d119a 0x1b2c33a85f08183) (w 0x79430c85d903ce 0x275445f427f83d6 0x1cdc46a82e9043a 0x28bc39488130f9e)) (q (w 0x3400380111286 0x192c46883810d6e 0x7ac0f286190bb2 0x13741ca87e289bb) (w 0xe5600680070022 0x2ecc613822303f9 0x1efc3d687571552 0x1b9c17487051062))) (q (q (w 0x1b2446a8279076e 0xe0413f881b072a 0x190432588d10d6e 0x30446186190bb2) (w 0x1f9445881eb03ca 0xf9c40f82471176 0x44003800d119a 0x3066f484348023)) (q (w 0x14aa0fec60f07d9 0x1b6c0898cab18ea 0x333c21a424789f6 0x9fe256876884f3) (w 0x149c05284bd0335 0x7ac0f285ce872b 0xf9e25a845083d7 0xfb646687390021))))) (q (q (q (q (w 0xd3c0f281e919cd 0x373c3ce41e9914e 0x93a256c2e90f2e 0x15ac28944dd851e) (w 0x18be0868a568b9f 0x1e26174838119a9 0x1da23e8c613185d 0x1b2c3e847df8afa)) (q (w 0x16640e38c4e8fa3 0x206e0d68a4e8fc7 0x143a458c6f914e1 0x223420b48b781ce) (w 0x1a8c2948cdf020e 0x3943f9488d8d5a 0x43c3f948c381ae 0x3a418a48c7820a))) (q (q (w 0x19402d87f293ab 0x17c03587f29407 0x17602e8afa8fe7 0x293e3dc89c90e11) (w 0x12be66784af0a1d 0x27246b34a538636 0x272457e828094af 0x6e45924a6f9492)) (q (w 0x295e5248a5694e3 0x260257ec6411919 0x16b42624b259a12 0x1b8c3128a529723) (w 0x2ece4ea8a1b0d62 0x14bc4b94c4f86ae 0x31d64c086e30c4a 0x143c5b8898f0d4a)))) (q (q (q (w 0x321c5af802f0b7e 0xc46627831106ae 0x263a635c6a518d5 0x1b8c18687370a5e) (w 0x2db46628c8112e6 0xa5c1ab831118d6 0x32043714311989e 0xc4428685130d4a)) (q (w 0xc461ab8c4f052e 0x1d413d80490485 0x5d46c783a903b6 0x2c846618ab30b7e) (w 0x27d45b68ccf086a 0x1b8c23086a51436 0x2db203ac3571a46 0x189c03a427984f2))) (q (q (w 0xc44103820503fe 0x1d648787630e5e 0x25ca188c4471731 0x1bc46364b998c02) (w 0x186458f46f19346 0x1d603a89b2989f 0x2b4a563c21d158d 0x109c67a4ad3805e)) (q (w 0x1a9427d8c7498d7 0x31b6073802f0a1e 0x2602635cc6b1989 0x313c1094c758a5e) (w 0x31b430c8212989f 0x31d44b94c958602 0x1b8c35185d7084e 0x83c14d8c4f192a)))))))))) (q (q (q (q (q (q (w 0x313e1808c6d0426 0x4e405980d91c21 0x2e641274c6d8386 0x2174636805100e6) (w 0x2c5453880f31142 0x27143c387b9064a 0x2a843cb879d1492 0x87456b86b70702)) (q (w 0xba44a088f30d8a 0x31d62ce8ab89733 0x130c6178de91522 0x109c2e3813516d6) (w 0x2b5c3728a988987 0xc3c28388810d66 0x24a4174813901c6 0x2b5a187c6df0696))) (q (q (w 0x1ee45248aa10d6e 0x6ec440837f14e2 0x130c636885d061e 0xd2c494894111e6) (w 0x32642e386e10dbe 0x1adc1c08abc861f 0x6c44af8ad70987 0xc3a283c92905d2)) (q (w 0x323c28388a11b1e 0xa6c14c8b991346 0x84c10782750522 0x1ce44a0830103da) (w 0x84e627834b1252 0x14bc4b98e1908dd 0x13ec4c084fd0dc2 0x8c01780e70a1e)))) (q (q (q (w 0x26cc59c8c4f0426 0x257c17484c28427 0x22840d887231252 0x1cdc0f68ad5131e) (w 0xc3e39c89408523 0xa4610989b30522 0x1b8c4b9852f0619 0x97e1af825f00ee)) (q (w 0x4f4287802f1b1d 0x2a641b281688a0f 0x353456b87650ab6 0x1e7c3aa82e90596) (w 0x29243dc83f107ee 0x2b3a1b2c37f0606 0xfdc1b282c3189a 0x1ee463f885d1c56))) (q (q (w 0xc0c3cb8a49138a 0x22041e9894106fe 0x39c3f580e31b1e 0xc3428380cd01b2) (w 0x118437189290d4a 0x6041af81ed135a 0x189c39b898f04be 0x84e10989b30522)) (q (w 0x1faa12fc8311ac9 0x143a08ec117023a 0xa4627d802f0056 0x37a203ac21300e9) (w 0x30ec295853f0972 0x1492109c6d709f6 0xd9636b85ef097e 0x141e25d84bf0a4d))))) (q (q (q (q (w 0x2236fcdb5185d 0x2d42370c5710aca 0x107a372c6d7088e 0x13fc61b4a918b8a) (w 0xf6e0dd83da95ab 0x2ce61c381b307ed 0x2a425a8c3451aa5 0x163c55c4a9183ea)) (q (w 0x176e2e385da9733 0x332c61bc59d1bd1 0x13ec219811d1a92 0x128c6d54c4d8d9a) (w 0x3524665859d137e 0x142c03a86cd023a 0x343a08ec4fb189a 0x1dc66182670092))) (q (q (w 0xc742f0835f0093 0xc1c0668aa103da 0xa0447986270d6e 0x1d5c4cc82e90702) (w 0xc0128d0e989b 0x2c5c3528c130a1e 0xc742f0862706be 0x33414088f303da)) (q (w 0x2a844cc82e9060e 0xe0435b87ff0eae 0x313c3158048989f 0x7b418e85e106be) (w 0x1adc18380cd1542 0xe044cc828111e6 0x26cc3ff875705d2 0x343c026846c8093)))) (q (q (q (w 0xcac03b868504ce 0x2c7c4c0852f12e6 0x178403a87230c4e 0xeb46e8432b8de2) (w 0x19144058a490076 0xe043378c4d0502 0x17fc45c890f05d2 0x24a44cc821d0b8a)) (q (w 0x1b3c186894108be 0x189437187390d46 0x1bc403a897315ae 0x174a626c32b11e6) (w 0xe0414084ad0092 0x171435a860105d2 0x29a444040499332 0x3cc08681751142))) (q (q (w 0xb9c1b88cf90282 0x339c5298279004a 0x243c3b18b2516e2 0x115c03a821d0092) (w 0x1264c084fb163e 0x6941c080cd0f31 0x4fc4878c13065e 0xbcc00188c91a3a)) (q (w 0x17a4123811305ce 0x250435a80491252 0x186456b87391332 0x26041868b1f09f6) (w 0x23cc62684570a5e 0x12637885e10656 0x26ca195c429116d 0x19f423740498092)))))) (q (q (q (w 0x1ab428785df0266 0x12430d845f084e 0x38c44045d380ea 0xb342878a090bd3) (w 0x138c4df885d09fa 0x266423784d709e2 0x37bc1af88f30ba6 0x1894230892905d2)) (q (w 0x1244d98357121e 0x1d8e2b2850c8de3 0x2824440879981c6 0x26fc42e84fd059a) (w 0x174c4cc84d709e2 0xba46f7835f11e6 0x243c31284611252 0x22de02489b306ae))) (q (q (w 0x1cfc1668d8f1b89 0x220443789b51412 0x23cc4b085650ac6 0x87452d473f85d2) (w 0x25862ff85c51776 0x1fac06c873f1bd5 0x268c21e8445137e 0x22dc236843712c2)) (q (w 0x1bc420c84290842 0xd7c47985d31332 0x1241ab890f1bde 0x189423089290d8e) (w 0x6f19366 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(4,119860593524869),(7,119860593524871),(8,1573027),(9,119860593524883),(10,702641815212294172),(15,4219253766397522424581977686638737),(19,125355601207437),(26,7261835529744121302002566739337220),(27,86441664369572614550798343),(29,886396201694690895436865437737),(33,7600927857562304512143),(34,51177428023221085793878941840464576518),(36,139650325790817),(46,62871558931741709610090631),(52,936859236700397701),(58,17047003262),(63,24483625863555102978187268),(68,5030582337589516297595698359279764),(72,389300641935232441916208542080267184160785),(76,4422080338314117699579800034803847),(77,62871669679760696973426833),(81,140202431144134),(82,549707643026093256057979797638),(83,113260906135695),(96,8043708269824212246660),(98,7342691439533838475398),(105,126112335646474244),(112,6789217066326187851933),(138,100615985537171),(142,76775977055520182789767294),(148,9187550532977523703905),(163,2150128559605231334346751075393563),(168,66196437058138960729112723),(172,609136625549358421578226147490),(175,9298280511172259315777),(176,1013430326641557663),(179,8560320695475333660840),(195,4685909879624235917343),(199,62870636590030026458628232),(211,63473212966837899587181743815665393708),(215,711654512695975969),(232,4219219100147745516543516301467790),(238,421967749017621098016838501415330152333316),(239,127008023060627),(240,9298167939327006572677),(241,7121271975399778336904),(244,12953346100),(245,15369576611),(254,127007083225174),(257,125907236135081),(260,1044962122512277637),(263,810742502202318980),(264,1026915284316102788),(265,571997517307447887335921991812),(266,1026919682631049348),(269,8302025738897511932049),(274,262460819745340580137078677510),(275,39553203948530946810815529063941601174741299085352),(283,8523251547150365376687),(284,74357461157846294518292615),(285,819750800968704134),(286,1035927981531660455),(287,1035923583082487942),(288,1035927981128999046),(289,1035927981531652230),(291,1035946125218472070),(297,2109551357672841624852033526038545),(300,833265998501306502),(302,609136019684333933426464112808),(303,15938549889018276356149),(306,9371954918371362455710),(311,1769972931565568044),(313,255046176679795871702692831273),(315,25994340227052891329839108),(316,8412661163496614035588),(318,828750302433910919),(319,2150170653798176453410861072367660),(320,11363649245956354228265),(321,102266259734690),(323,6198808639032118452264),(324,11363649242107862032389),(326,15385147558008279416877),(327,89767428043307229095829545),(328,14429757573),(340,9224480048822248685746),(341,108203214755541699262930991),(346,5152281742740121750094793346826382),(350,549711874340248885204465402004),(351,131401304367238),(352,8781505959233355653262),(359,32038895664264827462058000),(363,837766849014022289),(367,106115355779234),(374,69292256519968720942135276702116683782),(383,837769598330101906),(385,1387141674136010772),(388,11363649242107862130708),(390,136905774579798),(391,139654687866944),(392,9076843046387612049615),(393,1112492474403037348),(399,1396149973036613654),(403,7748194942241507977804103924850732),(405,14094508165),(406,118211594469559),(407,855785096552431766),(411,9076653869361651949718),(420,628944875140655633598753669294),(422,123158255804585),(424,9187347846801680384148),(428,110513871986854),(433,1459226207484157956),(434,70126220951342273326080198),(435,130870721258093759498174490),(436,455616342612931225477283119236),(438,557140120699091452700432408712),(445,14020088509750529450013),(455,869298643609600157),(457,1139514621721690274),(458,549710363109187388973622886534),(462,9076694401758298259591),(463,851279847053607069),(466,5152281742740121736583994464714894),(484,869299743725289634),(485,7674732831760427630725),(488,1148524020133838998),(489,869295893823799432),(490,860288145685758111),(492,1148522919883980959),(493,999920074226901139),(494,1148522920622260386),(496,15237582629113283747895),(497,2576123542324171682469133957726216),(498,1144019871287656606),(499,1035942826683719814),(500,905324692319240325),(502,163),(505,1724914395572043808),(506,11806488200064071442464),(508,93696437024583479422476329),(512,38388006895667805359087654),(515,67),(516,14765744324),(517,1491011),(518,7563957791726800871560),(519,1044961021591625926),(520,887298196832829572),(521,896305396087570564),(522,950348591616016516),(523,124804368744580),(525,5152341173534926836467689682354326),(527,257522057164172478927826354196),(530,8560226111637156855941),(538,1026932878649892996),(548,122060220784775),(550,1035945575865450695),(551,963883583378350214),(552,1035941177416278150),(553,1035945575462789254),(554,1035945575865442438),(556,7261870196599025378302320429162534),(559,1044961022799585444),(560,16712007863),(568,1513259508011958288),(569,139100570427549),(570,71939646596753318401589398),(572,923326993851793540),(574,932334193106534532),(576,1724914395572043824),(577,986377388634980484),(578,1035941177416278159),(579,65894242622850078675615876),(581,37783433336941040001228877),(582,4685968444011913281567),(584,14093884494345342033979),(587,9408843898519966613556),(598,93393320049403090404974596),(599,1049454175321366676),(609,37781330218939061262123040),(614,136349979156614),(617,9298167939327006572692),(618,8302025738900263403679),(622,21103604058730494755186195042805252104),(624,1013429776953188485),(628,68010194821523219617554565),(636,114852565098911131373150253),(643,131406069620886),(648,4462669914206844764081977826623621),(657,3121473),(659,122060220711062),(662,1148536115969646727),(669,15348127970173423058976),(670,129661795582611912733114394),(672,9298167931629485654164),(678,14698111124),(681,21104030009139818081447655068085469228),(692,139103322169525),(701,122408425186410819356295234),(705,136354877857879),(707,2576128491667288936085707345477676),(714,140202833797270),(723,1148554259388268703),(725,8265145769249180598430),(726,1144037465621446814),(728,1071984270166769830),(731,609136020496080754006604038278),(734,1071984268623061157),(740,15436906723),(743,123708212748436),(745,1144040212923400289),(749,1121523316177797284),(753,108202919607636519910301769),(754,106115221397654),(756,139647976980508),(757,314474553190408538990710325280),(758,38385793119740276307787798),(761,125906229469331),(762,574474001627545014367587459234),(763,13208364209366676987945),(778,8412679160296561352741),(790,9150634525732254580777),(791,123709488152735),(794,314472437570291788827159412772),(795,1148544913740849353),(796,1044949476249747601),(797,11363757363134139375652),(798,8412706204991989809284),(799,38387195256937462955900969),(803,1639370194458083372),(804,37480722203628425615786028),(808,262463237744553761983627837444),(810,76473118411324069504254120),(812,1135037413527748780),(816,7748786679091591310108375009312831),(817,1648386740299874350),(823,3984960646211910934569),(825,1144045712428351662),(840,1720444882952806462),(841,1720444882952634419),(846,103367511432038388318232598),(847,130568490055422470280331314),(853,77078282130749907755303060),(878,32947139744644019507281964),(879,609136625549358428175966994583),(880,121509860581509),(882,1040455223410835663),(886,1720444884026613847),(888,9371851287744800890967),(889,905324692319305875),(891,99516138307731),(893,900821092691943571),(895,1144052860663316666),(900,1711436585126035516),(902,828750302903599237),(910,1720444884026638398),(911,108314848829573),(913,16711606441),(927,23203803023093275144288109985773170334341806874677),(928,67102393472023290916814995),(929,849262534098836176721727119398),(930,1787965337157812228),(931,15237542063728671211558),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,8377402724799867251619418779992086),(936,7748447747163028619411),(937,126035128903311657187844116),(938,3514653),(939,3547445),(940,11400619292548458135574),(941,7637744768021773295756),(942,37388391492415612455351320516559511687),(943,2150098845719447346883892655210500),(944,63475357754257671850197139),(945,120410617389204),(946,3318043),(947,3416349),(948,262470492037476332793191841836),(949,3547421),(950,3383583),(952,129660762420795607546511374),(953,3547423),(954,74356280566225577106915463),(955,4686022490505305563183),(956,8154384229017440518280),(957,1040449725517078711),(958,1134994527406293116),(959,1107986125795221654),(962,3449129),(963,3481897),(964,309520675531379683284700364822),(965,124826092160020613624643610),(966,126035017979635242799374362),(967,1783483730447679532),(968,1819512527466643500),(969,1842030525603495980),(970,127008492937417),(972,14698561693),(973,905329640121565317),(976,1040442028130336904),(977,2924855),(979,3137847),(982,3547447),(983,1144032512986611838),(984,14942340130748496445506),(985,123709488013469),(986,2150098843603716459575852614696964),(991,3547457),(992,8117513257767505510534),(993,3252569),(994,3318085),(995,4990042279903893563866238705385620),(996,3318105),(997,274854729019115366590001463342),(998,2535563671855190644012429787316228),(999,756685010740740136),(1000,616563963369035775440288284806),(1002,65894390187793823386845316),(1003,3383639),(1005,3449175),(1006,127558852305022),(1007,17614238573117501033245926504272347180),(1009,1013423726283423879),(1010,864771401797632064),(1012,1134987379439861884),(1013,1143994578694602878),(1016,3514721),(1017,963863238788849750),(1020,3416421),(1021,3449189),(1022,3481957),(1024,31133566412661804285370376),(1026,3449191),(1027,3481959),(1030,138555176222816),(1033,819735405523927094),(1035,101165808402565),(1036,124826092412252981700476978),(1037,38388006850631808615440401),(1038,1008886589873487968),(1039,810728206269186100),(1040,9408956496205822992532),(1041,6789122476434186813456),(1042,69822587354720235020370070),(1044,71335183677961894102368397),(1045,9187509997278986576008),(1049,1121496923267915912),(1050,828761849185247365),(1053,14765711517),(1058,215421213909605466986906886161),(1063,7221300425026880611667086758289449),(1064,93091900318791571029205033),(1072,118210789040263),(1073,127008694149255),(1078,11806353092076257116189),(1079,1134992872366907445),(1085,1035945575865442455),(1089,711649014467035166),(1094,125909316911319),(1095,83021986971678),(1101,1076477972109123735),(1106,125357748822163),(1108,1035946123473518759),(1110,8458527442281703817503829112725540),(1111,716158662347989127),(1112,1148553160078090418),(1113,419250309122047034703644909542538930888724),(1114,11806208975238309601309),(1116,136904768397476),(1118,14093884489946423025695),(1120,11437373174605322534943),(1121,963869836059918422),(1122,140204444541154),(1123,963870935705747542),(1124,1108003719927357575),(1125,968382783885336742),(1127,9187514494832574906515),(1129,14020097521897922011165),(1135,125908041670792),(1142,14905541226988472623148),(1148,9187514498681872695496),(1149,68915560935102388437680265),(1156,9298167939327006965956),(1161,122060220211335),(1162,2109620683221846651329439890481184),(1169,120956212289669),(1173,140202162643145),(1174,136354073264332),(1181,125908846616709),(1185,136904567234743),(1186,887309742778802308),(1188,136351724003460),(1190,990891434696556676),(1191,623990997887383082222459519124),(1192,136904567349431),(1193,77075810226508334890238102),(1194,1035941177416278183),(1195,92368977051688),(1197,136349240836228),(1198,9076622340863509913639),(1199,1144014365272825887),(1200,292184982837762413827774128169),(1201,130302598054029),(1206,11806353092076256960529),(1213,127008492937366),(1220,1396207697866973206),(1225,108203399286036679835312166),(1230,14647106643980540108804),(1235,114852565098911131977130029),(1237,53175407670547263537568700017148239909),(1239,8191250673024489439367),(1243,11806208974138932191261),(1244,76473782579684604398510133),(1245,14093884498194169839678),(1246,14093884498192089145375),(1248,106115490029746),(1249,1148536116574019782),(1250,3383607),(1251,14093884498192760234015),(1252,3416445),(1253,14056855885013754445856),(1254,1071984270166614182),(1255,123155302629472),(1256,13023973324872827199510),(1257,1116968033194614833),(1258,103366442524850),(1259,16846127252),(1260,11437373172956055117855),(1261,1148539965200285846),(1262,140202162667679),(1263,3383679),(1264,3137917),(1265,314474553190408551085338230815),(1266,7932928714643804045462),(1267,1013428127551529110),(1268,115462211010693),(1269,115462211281029),(1270,4422035766125953499335997233741966),(1271,12415664168),(1272,1013411083510341768),(1273,108203214782563847118823494),(1274,14765670581),(1275,11843372712352948125756),(1276,2576175533993503016825790451154975),(1277,136904701452472),(1278,12415565864),(1279,1013397337400311944),(1280,64987179143083960426365063),(1281,963850594338021462),(1282,140200014946463),(1283,8707894651363880632489),(1284,250093206785087918140614320157),(1285,15827743316089871400992),(1286,1040449725517078678),(1287,1108009217821393055),(1288,123709152665801),(1289,14093884496543291547703),(1290,2576153250165031468994611160285204),(1291,2629943),(1292,9999646748),(1293,1112492474403037332),(1294,1040455223679312073),(1295,120960038019220),(1296,8191070527389791600782),(1297,4503148070054836992469201363058833),(1298,11363464595622852853780),(1299,92368976379944),(1300,93091014645392451370721300),(1301,16644218932),(1302,103366442524819),(1303,136905708085417),(1304,7933005284632488460420),(1305,9076626847213796114495),(1306,14765711508),(1307,6789217068525546537093),(1308,810733703222796349),(1309,139654620700759),(1310,716158662482231432),(1311,16979828883),(1312,1040449725382860936),(1313,756693250768879644),(1314,1044947826982305928),(1315,105015844151461),(1316,3416373),(1317,292173496529775496914805170198),(1318,9298023808193663434908),(1319,1445724207111176252),(1320,88517128732700),(1321,70427677525886399354937492),(1322,1013396237888684168),(1323,126035128903311657187844132),(1324,3383655),(1326,14093884494344469831742),(1327,950360688727212182),(1328,9335052421375286984858),(1329,57429880105953286979477646),(1330,14765596805),(1331,123157718237224),(1333,9224371956933029240979),(1334,11437553318590417354790),(1335,1032479775975969645672121409577),(1336,11806353092076122742801),(1337,1400655222401368096),(1338,3121461),(1339,309521886338902304169849667620),(1340,309521886338902304169849552916),(1341,136903559987286),(1342,1044947826982289544),(1343,37783433390982034291671069),(1344,9076816019291618558130),(1345,112713432014996),(1346,14020520895449146540148),(1347,7895855029177391915049),(1348,905310946343420049),(1349,127557107785864),(1350,1071984268623085677),(1351,905324690909872273),(1352,257522661737762750684671057940),(1353,2576175539735826751410799137669158),(1354,38385793119740276106379296),(1355,136901613240372),(1356,37783433305389451108974621),(1357,38387896201690914952200230),(1358,1121496924677243028),(1359,14130777986341454708796),(1360,11363716799950899028004),(1361,15385147574505182167100),(1362,136901278285876),(1363,11437512784544503603238),(1364,11437553318590417379366),(1365,950367834143244420),(1366,628947895979257966596365402260),(1367,89464348029142593159110694),(1368,623989487800123290906336002184),(1369,110513872085161),(1370,38388006895662307465281567),(1371,107598124629397786098835497),(1372,1108007568822427798),(1373,5152348602382944499075917903282326),(1374,287221736446443471758726299680),(1375,287221736446443471758726266900),(1376,77075699505508196780597405),(1377,309521886338974364513270726688),(1378,37783433354935644281241632),(1379,93696104915636158239940630),(1380,14093884498193632993367),(1381,6641476438213530296372),(1382,9187311783364406968349),(1383,1396163716931960851),(1384,869298644079460514),(1385,14765301893),(1386,13154820243),(1387,16711139452),(1388,75566055071195379098968221),(1389,140202430685341),(1390,1139538264443338916),(1391,1121499673590669445),(1392,828761849185280148),(1393,11437553330685045162015),(1394,125908511432852),(1395,89464348029142593159110664),(1396,14093884494344268242999),(1397,11806479192865823260701),(1398,14093623317),(1399,136900472979496),(1400,1044961022799282309),(1401,314474552304843223513463832608),(1402,89464237222577360865640456),(1403,292173496603584993958035767328),(1404,8117414157133750182035),(1405,62870046294216368882516103),(1406,127008962281581),(1407,15790975927630359339028),(1408,7674624745369370738828),(1409,125908846542981),(1410,9371909852130196578344),(1411,6567757048903082606739),(1412,14905446623357811671084),(1413,7674566190327676371077),(1414,905324690909929605),(1415,66499000599473590939918484),(1416,103366442524832),(1417,38388006895662307666608159),(1418,93696104744499372399837215),(1419,136905708339369),(1420,135254830145686),(1421,936835043887792261),(1422,41875144472763756836151099224833032332),(1423,136904768676024),(1424,905324691513933972),(1425,9187383865151862317204),(1427,7084252354570109820981),(1428,136905708339381),(1429,623979815286658158755778363540),(1430,287228385649131817761157406740),(1431,1445689568937689110),(1432,19647332212727234408218646),(1433,8560320698774472663204),(1434,14429691997),(1435,8302025743298712887456),(1436,11806479192864883712017),(1437,314474553264218049226603929629),(1438,14430011540),(1439,3137895),(1440,14093884498192089227295),(1441,1121500773102297247),(1442,136905708339393),(1443,136905708085432),(1444,7674633752569565028488),(1445,1144019871287582878),(1446,1121523316177813670),(1447,13171538285660035973180),(1448,7932969247039242289287),(1449,1076487869660151972),(1450,9150584977888808198276),(1451,314470321470415540720478142508),(1452,1044958822098567304),(1453,6752265018737953939496),(1454,9076870068535266394247),(1455,828761849185173637),(1456,9298064316948259307644),(1457,139103322128532),(1458,136904701681848),(1459,8560118008751278063751),(1460,66497856896837421320347796),(1461,9076843046387410083975),(1462,14094467253),(1463,1022418282630906004),(1464,14430011573),(1465,1067447680156934276),(1466,1044961022799741061),(1467,1013430327111630998),(1468,720658413684662405),(1469,981897982156251301),(1470,314474553190408551085539557407),(1471,9076766459352336187558),(1472,101165808402579),(1473,107598678076773038438522948),(1474,8560329696077853819015),(1475,963870386419851397),(1476,14130498728526183006240),(1477,77075810226509984157679766),(1478,8301827554674377588872),(1479,66497856797758229383905413),(1480,5152321366493966170438770516803726),(1481,14020097521899197399100),(1482,628947895684105556716598509716),(1483,824257697989820468),(1484,1108009218089869462),(1485,115458654150789),(1486,314474552120375782775898505247),(1487,1121496923267915924),(1488,14093884498194169970750),(1489,9297978754048064987190),(1490,9298194926832661831741),(1491,9297978755151536250903),(1492,7896021713497137275014),(1493,11843278096073809510436),(1494,846777897163571333),(1495,136354073288905),(1496,7932901679850289528979),(1497,1121499673657778324),(1498,869298094457921700),(1499,9408956492909435797708),(1500,11437553318590417379350),(1501,13134545706772720951337),(1502,120960373399709),(1503,139102315258013),(1504,1148536116574019785),(1505,139102315454665),(1506,120960373399685),(1507,1117015317564457119),(1508,9335169512215611367583),(1509,981897982156210240),(1510,828761847977091205),(1511,14093884496544365264951),(1512,62871559003799854209179781),(1513,1607818055877165076),(1514,1711506404651393084),(1515,1711436585663029340),(1516,968387732626989206),(1517,14020088509750529499195),(1518,1044949476249239685),(1519,1117014218254172317),(1520,9150553446643297149060),(1521,945882908765622199109221318703),(1522,940931148534666665823371108384),(1523,8117535766419792642076),(1524,108312969494662),(1525,11806479192865621934111),(1526,1148544912062988454),(1527,1148555359436914878),(1528,7932969250889076744342),(1529,15237870862240094011486),(1530,74356870862035935812698271),(1531,269902968788186869195566759980),(1532,33551602663459632861003820),(1533,89464532510089730620424200),(1534,981902380337037398),(1535,257511175503540295367743766536),(1536,8412544059460740776068),(1537,968389382095954055),(1538,1148554258851373191),(1539,101165808377992),(1540,49186425787276915460773513362661474312),(1541,101165808287877),(1542,15237582613718174720022),(1543,1013416031379587205),(1544,11843381719552337100862),(1545,1026936177184374916),(1546,59847953106111429574983815),(1547,1144031963700273247),(1548,9187519001181518635156),(1549,8412697197792869286036),(1550,2941239),(1551,15237582630764162039870),(1552,8228216242957416915008),(1553,1044945627757215877),(1554,108202698242201285109932073),(1555,11437445230550093045801),(1556,136353804632183),(1557,118210990350469),(1558,9076766473647598149791),(1559,609136625549358428175966994566),(1560,1044949476249747589),(1561,38386973832963681350451231),(1562,255035295425001063863829135382),(1563,8449613206687204286623),(1564,9408695262138332397718),(1565,8523395679379461947524),(1566,12987449133546267705376),(1567,14093884498194169970782),(1568,7674633752569565028492),(1569,6789217068525882196125),(1570,11437445232199360462895),(1571,231980319633815932900298316118758548457986450704711684),(1572,108203214755541699263078479),(1573,7674638256168252850309),(1576,9408947490108965724358),(1577,14020088513050138124341),(1578,905331838540906661),(1579,106389051217826614702506001),(1580,68916188137913343383093396),(1581,756692158707171368),(1582,968380035038970004),(1583,1035941177416278153),(1584,6198754580444501057576),(1585,9076626847213796098183),(1586,1108007568553951415),(1587,869295344135094420),(1588,14610298723676822274079),(1589,70126147051756743531069572),(1591,118209849327763),(1592,7785431311700773118084),(1593,136905708314805),(1594,1108005919286091926),(1595,74357424376962982666748038),(1596,609136019573626447386241253544),(1597,6198822164130021056552),(1598,828750303037816967),(1599,101165741252743),(1600,1049447026616762533),(1601,101165808386183),(1602,9113718503640827076776),(1603,68915560935102388437680260),(1604,62870636653085369849487496),(1605,1044961022799421613),(1606,129757876101284),(1607,1121526065091354820),(1608,14093884498192559169598),(1609,135254360244374),(1611,869298094323564692),(1612,1121527164602982497),(1613,136903627710648),(1614,14765711556),(1615,125908847050953),(1616,1062977070778040357),(1617,14765670533),(1618,828755250907422853),(1619,7268863942938726662278),(1620,101165137199237),(1621,14899929271),(1622,120959769223301),(1623,1108012517094449353),(1624,17114521759),(1625,1013431976714690720),(1626,614079015092353729869428998292),(1627,71335183677961894102401192),(1628,107765093073077),(1629,88512699531280),(1630,869295893823799444),(1631,1040449725517054102),(1632,75264081897717705106325636),(1633,905324691513852052),(1634,125908175888532),(1635,828750303037915283),(1636,107598678045244540498288645),(1637,1108003719927685270),(1639,14094540948),(1640,8560118005452541927560),(1641,1148544913002610895),(1642,292173496603584993957834391574),(1643,11806208975237504303121),(1644,309520675531348156986790510623),(1645,14093884498192558989367),(1646,123708817047700),(1647,1108007568553951367),(1648,999917328669073543),(1649,11806353092075787255839),(1650,136904097587335),(1651,101167217918116),(1653,75264155684704446714396840),(1654,9297839136966555172918),(1655,71637304344289428509073540),(1656,13245334237813953413158),(1657,115457101809195093984813111),(1659,11363757332347545362452),(1660,108314244595845),(1661,118209849221256),(1662,139101375758517),(1663,139102650998985),(1664,16980263069),(1665,16980304029),(1666,8560329692229227577479),(1667,138003609215111),(1668,14765711541),(1669,125908846977205),(1670,118209647952019),(1672,14765162643),(1673,127008023060630),(1674,314474553190408538990576066592),(1675,15369576595),(1676,8117414157133615865989),(1677,8781695141207319584934),(1678,968375087236456583),(1679,1108007568822427783),(1680,8080475631340185878675),(1681,136904701313193),(1682,129757876101316),(1683,89464347885020807342358533),(1684,11437661434119002185778),(1685,981897982156013608),(1686,7932955736241568268438),(1687,125909249401001),(1688,9371954918370355814558),(1689,11806479192865823432736),(1690,77075699519013497903227025),(1691,8523251547150365376678),(1692,968375087236645000),(1693,1013429776953188487),(1694,60150036978055297937506438),(1695,711647912471830561),(1696,314474552304843223513463783446),(1697,14020088513049064284205),(1698,981897982156111924),(1699,122060220711095),(1700,136904097587350),(1701,1026921332502495364),(1702,14905446628856175190060),(1703,950360688592978068),(1704,1013406682913554568),(1706,15975411822828426936342),(1707,40878608940755437874414784485063458950),(1708,981897982156128310),(1709,15089914069593136472110),(1710,250083535267882063511752671273),(1711,1135026966690889852),(1712,16711999672),(1713,107598678076772488547999780),(1716,101167217795220),(1717,107598678058758090038738980),(1718,136350113390724),(1719,102266461036706),(1720,11363649248705133297709),(1721,1013411083510341780),(1722,1724912745834659862),(1723,475426708082689692630238068884),(1724,70126184003803232857030790),(1725,1117016417478754461),(1726,1117016417612955807),(1727,1044962118283944007),(1728,124825944730198056974729238),(1730,1135000024628928636),(1731,6789217066326523355284),(1732,115457101795695838296924199),(1733,125907840344228),(1734,1112516666678870180),(1736,1035927981732978822),(1737,7674777890300112265352),(1738,1121531562514907305),(1739,1117016417277452492),(1740,2576175539736011340463570250334263),(1741,15348154995619142377510),(1742,11437373174605322559519),(1743,126456051982423),(1744,66499000473372251483439244),(1745,17614319690372888063741565640496234533),(1746,16980574272),(1747,62569327548896197049720968),(1748,864778549764063296),(1750,127007486189734),(1751,1116979574845399063),(1752,1117018058960478249),(1753,136352931922057),(1755,8781695141206782714022),(1756,16711999657),(1757,15638257736),(1758,38386863053417298511839264),(1759,828748653032251528),(1760,1071984270166769703),(1761,11363649245956488470569),(1763,13758783636),(1764,314471831225602389870454898708),(1765,1116972981668618372),(1766,6789117977786657570870),(1768,1029997548557217048855180664870),(1769,14130597807717649653791),(1770,1044949476249747591),(1771,67103020796430335752716433),(1772,68009715161141307633746065),(1773,127008962584740),(1774,139104865722574),(1775,14905446628856040898589),(1776,1026935627428962436),(1777,1116979029250982020),(1778,15235514516),(1779,89464347903048400192700433),(1780,125908712800453),(1782,1802387),(1783,1144051206965936192),(1784,136901613322292),(1785,93997782959210404992327709),(1786,1044948926493933704),(1787,11806208965891655467037),(1788,8117472705028484677780),(1789,8117472705028484751508),(1790,1139521217516265629),(1791,1387190602873348132),(1792,936859236700815505),(1793,1044949476249731217),(1794,9372053975570247336095),(1795,106115490029728),(1796,8523427200731180466312),(1797,968374535534575763),(1798,14093884489946221633567),(1799,66497709304871531907711108),(1801,8781690632659889864870),(1802,1062975421308903557),(1803,15237582609869884022815),(1805,2072640),(1806,900825485100638272),(1807,136352864411735),(1808,136354475868247),(1809,628943061603883831368224251945),(1810,287231407963689860433635999773),(1811,900818888030871604),(1812,900812290961104936),(1813,702640713217089569),(1814,9371765736939972976680),(1815,9408807866424211587205),(1816,569514685130579030131716055190),(1817,110513267851397),(1818,135254830145734),(1819,1108007568553730207),(1821,4990012569342950705732991761694852),(1822,76775349870719781553152165),(1823,8486484173537817460935),(1824,1135044007711440948),(1825,8302016732800855998516),(1826,628947897159989211547749826710),(1827,8032775075259130361906439567818796),(1828,7416370328337436999816),(1829,810723254305456144),(1831,6789217068522593067069),(1832,4685909879623765975069),(1833,4686035998006323879967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732016,get4 s2732016 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732016 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0452b87b914e1 0x28244408d01136a 0x37e416684ff0aa2 0x4bc09a885d0fd6) (w 0x1b4099807300c2 0x1ae40fa82e90de2 0x1184479890f1252 0xd7c6f783570c4a)) (q (w 0x266402488d51366 0x1ebc71d41358ba6 0x28d466784290e7e 0xfac1b0830d0a1e) (w 0x174c4cc804911aa 0xc0409a898109f6 0x4bc61146f1863a 0x11043078a0d0f5e))) (q (q (w 0x37bc4d9473f89f6 0x1bc602482450de2 0x1e7425687871a4d 0x17fc06683091522) (w 0x1cfc4d1821d0de2 0x7d409a89810092 0x4d617485d31332 0x174e4408d011369)) (q (w 0x4d4494834b1365 0xdfc2e941358092 0xd7c4d945d38702 0x4d609a88f30092) (w 0x4d448783571365 0x107425641358092 0x1b14174828112c2 0x1bc6071850c883b)))) (q (q (q (w 0x1cbc2d7815f0a7e 0x1ebc6a484fb023a 0x268c22587ea823b 0x2664609841d01b2) (w 0x14ac6658437023a 0xd2c49489730f5e 0x243c2e9835f11e6 0x2b5a08ec4fb06ae)) (q (w 0x20c455b86950e0e 0xa043ce87570ffa 0x106421989990d72 0x39c651850f0aa2) (w 0x243c17485d3023a 0xd7c1ab892911e6 0x13ec6f7830d0696 0x25cc29789811366))) (q (q (w 0x1262da8049026a 0x4ea08ec0e30b9d 0x37428641358696 0x382422a428189fe) (w 0x1c62186c00300da 0x277c3e68cdb0962 0x1edc00d80cf0072 0x130c55f8cd50aba)) (q (w 0xba454a8d1507e2 0x1adc1db86c10dce 0x9455545cf870e 0x47464181410a1a) (w 0x28a22e9c1cf0ad6 0x6b466b473f819a 0x1ff6083852a8f5f 0x217623b847f0ae9))))) (q (q (q (q (w 0x22207c61f081d 0x35123eac7d50876 0x220629f84b70932 0x15442ad8a190a19) (w 0x23562168cdc916f 0x258651c8a9f19b5 0x2ce24dfc0df0271 0xef42f54a5b949e)) (q (w 0x2a4634c8cd494d3 0x207a40dc2cd1035 0x207a54fc111020e 0x1ab427f86df0096) (w 0x158c2b28e409557 0x351421e8df495af 0x333c609850d15ae 0x1b2c371812f1556))) (q (q (w 0x2c963068b971b72 0x2aac36f8cc51135 0x2c9464c86070b8e 0x1cdc4808b97153e) (w 0x23fa44dcdb90d96 0x2c962238aab8a5e 0x2e5e47e8aab1201 0x2c2c3db896d1091)) (q (w 0x220426083b5181a 0x1494443890f0aee 0x2c945cb810d1386 0xa42148d4511fa) (w 0x328c2878ccf15ae 0x235c07987371202 0x2d1447b889b1b72 0x1b2c371812d152e)))) (q (q (q (w 0x299424c846e95af 0x12ec6a2844f085e 0x13ec27e86df0252 0x11840978ad70d5a) (w 0x1b2c39b89010dc6 0x226e44d80031b72 0x226a4e8c9d10b75 0x364c58d489b8c1a)) (q (w 0x1de226cc06d09b2 0x1cbc486477988aa 0x1eb44028458921b 0x2b5e26d8e4288b3) (w 0x23d2585c6db1c6d 0xbbc3da4b25823e 0x20fc22c88388f6b 0x242a22cc6c10e32))) (q (q (w 0x2e244dd4b458e72 0x14a42a486b29713 0x1aca063c0c3018e 0x143c2a182130192) (w 0x1b5c27d80c70a1a 0x1b5c18842138b8e 0x150e3268d248623 0x1410945499bd2)) (q (w 0x28c68f8450972f 0x313636d8c649847 0x38d256bc55f15ad 0x16144fc4c4f8dae) (w 0x2b5e56b890093f3 0x2fe25e7c3b7179d 0x12cc1588bdb09f2 0x26ec38e86890d7a)))))) (q (q (q (q (q (w 0x1dcc4e489df0316 0x16ec3fa87ef0fda 0xac63738585077a 0x13e6366810d1571) (w 0x1a260db856510cd 0x23d23f6c6cd1c69 0x1b24367890f19e6 0x193c6924c65921a)) (q (w 0x23d434084608c9f 0x1a242dd4c6d9216 0x15fc679883d0fe2 0x131c6a28aa50aa2) (w 0x242c4868ad70932 0x1a266368b4511ee 0x1a2456b84d71c4d 0x31b625a87ec8d13))) (q (q (w 0xac46a08b25110d 0x219c51c80f3036e 0x154448385651a92 0x35142638aa5121a) (w 0x1a2447f849918da 0x242c5a288f715ae 0x43454442b19102 0x22063ea85268d13)) (q (w 0x34c2483c06d18e1 0x18141884a3988ee 0x1986330871a8623 0x2c8256bc05b15f5) (w 0x112c65f4afb9432 0xbec08c8334964b 0x39c5cd4c718db6 0x248e07389229737)))) (q (q (q (w 0x2a7c09380251679 0x14fc23180c0824f 0x36451a8b3d199e 0x14ac6658041103e) (w 0x242c3668d491736 0x2a92060c12709f6 0x2c6c42484d113f2 0x444228885d097a)) (q (w 0x226c380811311ea 0x13ec65182b10aa2 0x2d1447b81b1121a 0x43444387371202) (w 0x242c59e842911fa 0x2b2a093ca9f01ce 0x243c26089f91636 0x14fc24b85af0aea))) (q (q (w 0x6c447e81270a4a 0x240421485510562 0x328c47b8701199e 0x24343668737167a) (w 0x39c27d890b168a 0x23d40868887153e 0x38c52a41278226 0x219c50c8a3c88a3)) (q (w 0x16be552890a892f 0x286424b82650a19 0x209c5f9832e892f 0x1ad44b08b9311ea) (w 0x24144aa89030d7a 0x1b8c6b086250c32 0xe1c566890d0dce 0x16bc38a849702ba))))) (q (q (q (q (w 0x332c2bb8901116e 0x352439b88f70a56 0x242c5a2890d0d9a 0x30627d80c1024e) (w 0x104a093c62508dd 0x1fb46728d490186 0x207e0a98bb0892f 0x2b62443c2ad0f21)) (q (w 0x3142a7489b8aca 0x15946d040c58a16 0x328c24b8a34920b 0x74c2e04a3d89f6) (w 0x25b61db896c94ab 0x2dc05d81cb0119 0x23b424a87b0953f 0x1c6438287070b12))) (q (q (w 0x277c41886ed187e 0x1b9c35f87970eae 0x1bb608683d28b13 0x334202ec4e500b9) (w 0x1d22272c07106be 0x2a021d7c3b9075e 0x10c42ee45058a0a 0xe8418c4431841a)) (q (w 0x1b6411c43a18416 0x2b441058bb48473 0x22c400745dd8792 0x254c55647498cda) (w 0x2252458c2f315c2 0x175a540c855035a 0x33bc2ed4aa59bd2 0x181c2e38de9154a)))) (q (q (q (w 0x364073847c955b 0x157c2b38d2a9597 0x291e17c8a4695b3 0x2ce25daca9713f5) (w 0x28147024bf3859a 0x193e213864e992b 0x32bc233830d041d 0x171c6ed84270c9e)) (q (w 0x104c20887a08c9f 0xa9c24787688f43 0x2f6c1fb83f10e16 0x11ec2d4470b97ca) (w 0xa2c3824bdb88ee 0x30fa5f2c38507de 0x24b2157cc91055e 0x2e4a65fc55f0ace))) (q (q (w 0xedc1c383ef0a46 0x333615c823a8a47 0x2a6a0cfc14d033d 0x822668c2e9078a) (w 0x1b3459442098c16 0x231e08988c68c17 0x13e2585c5971615 0xbf440f44f98b3a)) (q (w 0x335e0e48dd8903f 0x1ff2574c6c115d1 0x1b6c5fa47fd8a06 0x226e27e889a97eb) (w 0x1772272c62709c9 0x1adc42845dd879a 0xd96223836490a3 0x31b25a8c10f16a1))))))) (q (q (q (q (q (q (w 0x18cc5fc4c6d896e 0xd6174803497f3 0x1d0a5cacd691729 0x6f451147438d8a) (w 0xd2624f83489447 0x9e20f3c1e70be9 0xd140f1427981d2 0x17d635b8a5683c7)) (q (w 0x13a2458cd691161 0x46c3ae44e994ca 0xdb62cc836c8237 0x296a3aec6b514dd) (w 0x332c3e34a57870e 0xb601685108f8f 0x89a176ca4905d9 0x1b0c62342278d8e))) (q (q (w 0x1c2e5eb870a8a23 0x17022a1c4230a85 0x348252dc5b514a2 0x136c2624a6f85f6) (w 0x278e2ad89e297af 0x204a526c2711499 0xcb62098415065a 0x311e37485370e0d)) (q (w 0xcc619d83c90661 0xcee08381111039 0x107a02ec08500b9 0x93c2568019002e) (w 0xba410e828f1542 0x344200bc1f50b8a 0x6441f2441f81b6 0x33761748abe8323)))) (q (q (q (w 0x26fa573c60315cd 0x16d440649bf80da 0x33be2198b3c99d3 0x28de179833d146d) (w 0x153e0a785610a9d 0x158603b86fb1b09 0x1bee3d687bf1355 0x30ba4d5c0831c91)) (q (w 0x3114288444f889e 0x2d860368b608a23 0x1b8a5ffc2cd17fd 0x41467643418682) (w 0x1a1a51bca3719db 0x19cc0ed84f105ca 0x2c8432c885d0efa 0x9e466789f518b2))) (q (q (w 0x1a9435381ff040a 0x2ecc58b88b9149a 0xd343138729129e 0x253e1a98d2319d2) (w 0x26c251bca37124d 0x29341414b21929e 0x1d445168ae106d6 0x12ba67ac4ff05ee)) (q (w 0x1ac43718b6d08ca 0x100c4ea8a1b0636 0x11964d8813b027a 0x1152687c7391361) (w 0x1ac45af4d118c1e 0x33b44934d1f9736 0xfa464187e899db 0x14bc4c64d218de6))))) (q (q (q (q (w 0x348e4b889b119d2 0x3496032805b0fd1 0x349e08881070fd1 0x26dc1b88bb31361) (w 0xed418f89c50f6e 0x9e43588c009a63 0x26c4600c9fb16ca 0x3cc698821d1342)) (q (w 0x2c84478877d113e 0x26c2590cced02ba 0x2c865908d3186ae 0x354e27e855f13e9) (w 0x33a64c68ce91361 0x347c6938d2312fd 0x3a409d81411a42 0xd4c2b081409a43))) (q (q (w 0x14bc4bf435381d2 0xd4e1a98d208ac3 0x134a690c3ab10d9 0x13fc3a881550296) (w 0xd4e69883528ea3 0x4f466186f316c1 0x348e6988b6181d2 0xa04516817519e9)) (q (w 0x13ec0ba8a5299eb 0x14bc4bf8d09163e 0x26c467a8d2503b6 0x33a42da88d107d6) (w 0x4f4691897106a6 0x119267ac0e91a62 0x33d449f446581d2 0x26c2232cd3108ca)))) (q (q (q (w 0x2cac5268c791ac2 0x143c0ba86a51a1e 0x2eb46738be915a6 0x33b41798105021e) (w 0x4b40748927146e 0x23e251bc35308ca 0x2174269853f1ac2 0x349c2148ca702ea)) (q (w 0x34245b884fb0222 0x4b467485b501d2 0x2cc25d6c35308ca 0x72c10e885b059a) (w 0x2c84600887f1342 0xed44d88bad170e 0x227c0d280e9127e 0xd4c232812d01e6))) (q (q (w 0x343c4788a37063a 0x2d9c0ba894c9643 0x3a46c3862b1766 0x2ece297897096cf) (w 0x25fc5c3894f16ce 0xc7459089b1175a 0x1194096812b146e 0xd4c67480e911a2)) (q (w 0x21743bc854088cb 0x2ecc532842913f6 0x4b40848ce90b6a 0x4344bf877d0256) (w 0xd4c23281bb01d2 0x2d845d9477d9362 0x353a3becce90efa 0x23460748b9b0046)))))) (q (q (q (q (q (w 0x26c23becd310ef9 0x25fc27d84d309f2 0xd4c23281bb0efa 0xd4e67485b501d2) (w 0x242a232c2f313c9 0x293c1fb477d8e52 0x253e16483850c8a 0x19624f2c0e30281)) (q (w 0xaba252c29f094a 0x7545474a378afe 0xddc1778cd4949f 0x10be217851285df) (w 0xb5a34ec69d0645 0x50c06542d785c2 0x2a3e312846c85c3 0x2c8622180731a79))) (q (q (w 0x2d8641f87bf12d9 0x59c28586a5145d 0x187c213846f0562 0x10dc079869c945f) (w 0x13c40e5846d0272 0x219c50c896d1092 0x29fc3df87ad0fb6 0x33cc1db883f1072)) (q (w 0x243c36386e70afe 0x1894230877d11ea 0x2d1447b87371202 0x240c35a80c111fe) (w 0x36fa34ec90d145e 0x33ca3bec8671432 0x392c2d787db96c2 0x2a5c29788fd0d3a)))) (q (q (q (w 0x2d1447b890d13fa 0x30447f87371202 0x2124725877c8b5f 0x243423088f50fb6) (w 0x1cdc4808b4511ee 0x23f4394890f0c4a 0x1a7606088ff0b5e 0x1c0c25d8d6f1519)) (q (w 0x1b9c2368d4506de 0x15940ba816f1392 0x243c0c886b50562 0x240c45b850d106e) (w 0x31943648afb1986 0x28bc35086a50d4e 0x2c5c0718a8308c2 0x1a7446b80770c56))) (q (q (w 0x1cdc48088a711fa 0x23fc5a288f7121a 0x14bc2d788670182 0x30447f87371202) (w 0x24040608aaa8323 0x2d1c47e42b18e6e 0xedc43642b18562 0x23d448787bf0b5f)) (q (w 0x319436786c9107e 0xe1c06088ff0562 0x24340c88b4511ee 0x64456687371202) (w 0x30648687371202 0x351a0c8c0831601 0x242a158c4470b26 0x37c5bc40c18182))))) (q (q (q (q (w 0xa7e14f8b728d3b 0x562121c03f0485 0x1b262e386fd1a5e 0x1212381c56b14a9) (w 0x347c4a64485897a 0x1df63738a98897b 0x302424cad10181 0x1814645439b8736)) (q (w 0xcfc45848678b8e 0x3e406948a78d4a 0x34e66a801b01ea 0x4e409d807106c1) (w 0x23d62b28b0e91af 0x26ec38c84b117ed 0x1d5c37d8aa091ef 0x23f659f8c248df7))) (q (q (w 0x2f2a47fc5a1176d 0x159c21749018a92 0x240e0888b24885f 0x347a355c6ab0181) (w 0xbc43da490b8256 0xbcc19f8ce685e3 0x24360308c7c8f6b 0x100c1a88125066d)) (q (w 0x1b3c1ae82f307fa 0x3b607689e8866f 0x331422f802b1981 0x350a1a8c625084e) (w 0x153a1fec85114ea 0x29ac518445f8b22 0x2ae22a7c6f90b36 0x287a428c6d30b36)))) (q (q (q (w 0x287e074890f8ace 0x134a517cca71679 0x13040cc4a5590a2 0x128c32c419d833a) (w 0xfc01e832e94d7 0x1966138865894eb 0x2a3608280d918cd 0xb5416f838f16d1)) (q (w 0x2b4c20a41bf837e 0x11f2140c50d0502 0x1244c742d58042 0xe3e2ab855285bf) (w 0x24622a9c5c71a5d 0x1e5c22589df1592 0xb9c17e83051026 0x1b2427e8b4d0d66))) (q (q (w 0x2a9410481ed04aa 0x196c33a86670bb2 0x246c35b83810252 0x1cdc0ac8929124e) (w 0x24442a987290e5e 0x1b2c1aa835b0182 0x2d9445586070b8e 0x32ec4828aa482b3)) (q (w 0x3342ad8a7110d2 0x162418185f50f7e 0x7b4444883f106e 0x17647298ac9050a) (w 0x199c4948829196e 0x24441c087290cea 0x246c094865b06ba 0x248420586070b8e)))))))) (q (q (q (q (q (q (q (w 0x24640ac88d916ca 0x1cdc49380c10d6e 0x8241808a968413 0x1b7c592420996ca) (w 0x2b5455642558896 0x204c1098d591bd2 0x13ec12a83651156 0x1b2c2e3860702b2)) (q (w 0x5641488af082b3 0x1cbc10486070b8e 0x564303846082b3 0x82627e835082b3) (w 0x13ec60980d90659 0x4d45ad814085fb 0x292445643518696 0x15443ae435b83ea))) (q (q (w 0xf3411b455386b6 0xf36230891a846f 0x183423045578c1a 0xd061a080c08b13) (w 0x24622abc7370aad 0x14bc2ab46b38c16 0x306c07382fc8d93 0x43427c8b251996)) (q (w 0x24a44888e531112 0x246427d87290e72 0x155c0ac86cb0d92 0x30217ec4571156) (w 0x183417e852f0d66 0x138c6ac42fd8aae 0x4bc52046b389ae 0x1b2c30686e30d66)))) (q (q (q (w 0x1b2648c89171a26 0x394c53f8be70181 0x14fc2ce888912be 0x1ad42ab87950d92) (w 0x1ce44888159123a 0x246439489290dce 0x3562364c2fd122e 0x11bc236843d0842)) (q (w 0x96c01f8ccc8dbf 0x35643338dad098a 0x1b2c23386e30842 0xbf448b86b30dbe) (w 0x13fc48347958c1a 0x1b8c09988ab0a1e 0x1b2c36f879508c6 0xbf448b86b30c1a))) (q (q (w 0x1e5627e87988267 0x2b2419384ab0b75 0x277c3f888d91bee 0x209c417835f0f7e) (w 0x6dc2ad87071062 0x1b8c3ca88691746 0x1b9c2bf86bf0266 0x1b2c2f087291252)) (q (w 0x247435a87010c1a 0x155c39c891102b2 0x28a446c41338d92 0x20c41af8bb50eae) (w 0x2e8c066855b0e0e 0x151c3ca850d10d2 0x247435a87010a7e 0x155c39c891102b2))))) (q (q (q (q (w 0x1b9c30686e30266 0x245c36587291252 0x1964343432785fa 0x196612c823b0a8f) (w 0x36b436f803f04b6 0xc9c2d486b30cce 0x1b2c371872917b6 0x155c2da860d02b2)) (q (w 0x145417e89170e02 0x249a099c1330d92 0x4ce09981598e5e 0x16c212dc6e11945) (w 0x304a17ec667088e 0x36e12d87e501b6 0x32b43568caf0dc1 0x1624099432781da))) (q (q (w 0xfc33b846c8267 0x4cc18e8b4d0fa2 0x37418c45578b8e 0x1cdc16f40dd85ee) (w 0x1a7402d84148b13 0x353c28645a98272 0x1b9460d46b386ae 0x1b7e38f80c08d93)) (q (w 0x1622372c6950e0d 0x96c609471f8e52 0x1e561c08cf684b7 0x89a177c3ad05dd) (w 0x9da113c3ef054a 0x389455f801b019e 0x17c432d8bce84ef 0x2a4c413821713be)))) (q (q (q (w 0x1d2a152c6e71726 0x35c46a680ff0036 0xc945678305060e 0x102c3d68757154e) (w 0x1e6636382e9063a 0x3352152c5510549 0xbc418f47d181e6 0xbc618e840b0646)) (q (w 0x16241db87371265 0x1f9639c87290266 0x9b41628d5d0c8d 0x12c43d887cb101e) (w 0x336c38c8537092a 0x20fc5c9870504db 0xba435b86fb1062 0x1b2c2f08b290182))) (q (q (w 0x261c3f2831d0816 0x4cc3608db911ca 0x162439c89330dce 0x302323c60d0e52) (w 0x191c1c087059652 0x1ce449986cb0c1a 0x191c397880c8c8f 0x2f541368c528c8f)) (q (w 0x1bec418883f1726 0xc7420586c10dce 0x9b635b838105d2 0x2fe43e585390f15) (w 0x1cdc32345398962 0x36448184108c8f 0x13ec51a8c9d1946 0x203e51780c08fcb)))))) (q (q (q (q (q (w 0x1f94497852f1261 0x21ac2b880e31506 0x162417481f50efa 0x1ca46f88935127e) (w 0x4cc6b089010e5e 0x36e446d847b08ee 0x191a409c6470022 0x3062455c9311c3a)) (q (w 0x234c066886b0aca 0x24d43ab89c90612 0x2b24327883f106e 0x32bc32d86771796) (w 0x204c46d86470252 0x1624397893f1262 0x2ca406082e90e52 0x1b2c0998db91156))) (q (q (w 0x375432c464f8c1a 0x199c26b843d1b5a 0x14342b28bcb0cb3 0x7d43be886b01c6) (w 0x193c35685c7126a 0x204c46d831d1ac2 0x1624323872f127e 0x2ca406082e90e52)) (q (w 0x36e4365860d1156 0x19dc6e0464f8266 0x4bc4458a41156a 0x1ab4292852b1842) (w 0x1b2c675844113f6 0x24fc4098647063a 0xba439485890e5e 0x1834327860b0182)))) (q (q (q (w 0x222a455c1331b72 0x16c46108217156a 0x112c06d45258a4a 0x199c06d444b888e) (w 0x112c29585250222 0x24d40fa877d10d6 0x236c36586ad0b8e 0x182c06082e91026)) (q (w 0x24fc0998db90c1a 0x1ca42c486470e5e 0x1f9206dc8ab0c9e 0xc8c07985290a7e) (w 0x271c1e2883f0f5a 0x2f2c27c85011116 0x1b0406d81290cce 0x30449f858905d2))) (q (q (w 0x193c305872f0e52 0x1b2c008860d1026 0x2f6206dc6470266 0x1ce406d444b821a) (w 0x37a4063841081b7 0x28d45ba825506ca 0xc7436584fb193a 0x181c2e38db90266)) (q (w 0x149627e8762818f 0x1adc06083571ac1 0x1d8e0e18ad68c9f 0x355c03986790179) (w 0xc7436585c71932 0x18343238db90266 0x19e61db826c817b 0x1ca459485890182))))) (q (q (q (q (w 0x1b2c2f088e70c1a 0x1c0406d8db90266 0x70c3b180bd0fcb 0x2ca433a8828817b) (w 0x326430385c70d96 0x2f43f286471b72 0x181c2e38b52817b 0x33ca3f2c6471932)) (q (w 0xc142c4879713be 0x3043a482e90702 0x1b2c13a820b05fe 0x171c06d8133063a) (w 0x7b400586471932 0x82e594820e8017 0x36e436587e50016 0x1b2c105400b8c0e))) (q (q (w 0x2a92105c6071b72 0x181c2e3820b0cae 0x176a105c47b08ee 0x355c005820b1666) (w 0x36e4099831d0d96 0x191c64c86070b8e 0x82e5b58b848017 0x5542cf87210345)) (q (w 0x108c6798b7b0b12 0xa6c3cb8c8f13be 0x7b41078103060a 0xafc3f2843d0826) (w 0xba41c0820b185e 0x1b2c0058b290182 0x446dc8133063a 0x181c2e380db07d6)))) (q (q (q (w 0xc32005c6471932 0x30bc6ab843d0856 0x181c64c800b0006 0x4cc18e86cb0b8e) (w 0x1c7a005c6471b72 0x239c42b81558fb6 0x36e432780bd0016 0x2e323813301b6)) (q (w 0x36c6dc815511cd 0x25a205ec6470266 0x2f3460041558a5e 0xedc13680c106ae) (w 0x215c0e187290b12 0x4cc2f088e7017a 0x2f638080db1b72 0x2f432386771931))) (q (q (w 0x1b2c594400b8016 0x9b444240bd8c0e 0xedc05e80c11ca6 0x17842e388c50b12) (w 0x36c3238db90266 0x27ec0aa420b8e02 0x3f43c480c106ae 0x82c44b83b50362)) (q (w 0x191c09986c70016 0x2f44bb400b81b6 0x19e42c440bd8016 0x1c0409985e1118a) (w 0x25dc2e380bd0182 0x36c6dc800b11c6 0x1784136871e8017 0x4cc6dc88e30e02))))))) (q (q (q (q (q (q (w 0xedc38f40bd81b6 0x1c120aac0db0266 0x1b2c3068155017a 0x82e0718864817b) (w 0x21943ab855b04bd 0xe0406680e3060e 0x23ac3df822684bf 0x33cc200826d107e)) (q (w 0xe04380831d0816 0x36e409985e10e3e 0x2f400580db0c8e 0x1b2c306870502aa) (w 0x2f638086788017 0x14ac2d880f31311 0x1834305800a844f 0x5ec35782a4857f))) (q (q (w 0x11e40ca80d51762 0x21461d87630172 0x434695869d09d6 0x211c43282fd09f2) (w 0x10041368217110a 0xfac00886cb0bc2 0x1ad4306800b0e02 0x6c40d2886d05d2)) (q (w 0xfbc16183f10372 0xafc06083810c8e 0x4cc6dc80db02aa 0x12241568538810b) (w 0x34ac4dd87191ae2 0xbf427c89df1492 0x23ac44287b70f72 0x10041368085042e)))) (q (q (q (w 0x162436086e7030e 0x30417483810e52 0xc7420585e1057e 0x191c38081331b72) (w 0x554306800b01b6 0x13e433a8aa4810b 0x221417e85c71932 0x1004136821711ce)) (q (w 0x178430580c11ca6 0x191c38081331b72 0x554306800b01b6 0x265a005c71f010a) (w 0x199c64c80858e5e 0x21205cc6470016 0x128c484417b8016 0x37a455284fb0e1e))) (q (q (w 0x4432385b5018e 0x181c2e380db07d6 0x2ab2063c17b0172 0x113c001800f1652) (w 0x4cc18e86cb018e 0x181c2e380b91b72 0x19546af40b982f6 0x32642ab84bb0a86)) (q (w 0x2c3238db90b8e 0x184c59480850c26 0x21600586cb0172 0x36e43658b290411) (w 0x5ec30385c7010a 0x1cbc5d9897e8173 0x2e605c86470016 0x323c017821317d1))))) (q (q (q (q (w 0x140412a86750bb2 0x171c3038c990172 0xc74365808502f6 0x443238db90266) (w 0x304a042c0db07d6 0xc2407980cd0d3a 0x1eb43ab81cb1772 0x22f4166883f10b6)) (q (w 0x140427c889f091a 0x172c32d86671abe 0x1ca42c48e2510fe 0xba40aa86b901b6) (w 0xd4c06081f50266 0x191c6dc88f1010a 0x3540a840b98016 0x2c9466587e91abe))) (q (q (w 0x1e8c11340c79a4e 0x96c20c8447156e 0x170c06380df167a 0x2e409486af0d5a) (w 0x18344b885cb0d96 0x1ae406d8e2510fe 0x7d409982e902aa 0x23c404283530182)) (q (w 0x2e600586471b72 0x21fc2e584fb04b5 0x55435c80db1c4a 0x2140fa813305d2) (w 0x2c3238db911e2 0x21fc07180b908ee 0xba40aa86b91c4a 0x23c41a980c103ea)))) (q (q (q (w 0x36e406d800b010a 0x191c2b086470266 0x2e6397800b12e2 0x149454186591abd) (w 0x554712887f01c6 0x172c06d8647063a 0x2e436586130dc6 0x7d435c813305d2)) (q (w 0x23c404283530182 0x2e0058db90e5e 0x121a042c4e11861 0x16f462a40b98012) (w 0xa1c47840c781ba 0x3c45698d4e81b7 0x36c46d40f1978a 0x24c41c3887281b7))) (q (q (w 0x2d414a808c8253 0x3c05c408d8176 0x1ad41db8a7e8173 0x25fc43989310dce) (w 0x1ce4497413392ee 0x130c3208ca082a3 0x5561c086b71586 0x3020bdc3b50f11)) (q (w 0x594183419586aa 0x1adc17485cf1726 0x1b9c5624165870e 0x84e2af84088413) (w 0x14a2113c56b083d 0x1e2212ac503022e 0xedc55f426d876e 0xc635428785d2)))))) (q (q (q (q (q (w 0x1a944838b291af2 0x109c30f800b0a1e 0x34840d142959a2e 0x1ee429f854511ca) (w 0x2214524800f15b2 0x126425a804b008e 0x11bc2358b2d060e 0x1adc174816710ca)) (q (w 0x3a407180610702 0xa540668957144e 0x187c4a1842711b2 0x1f7a14ac5151146) (w 0x190c32285bb0dd2 0x6dc2ad837b0e0e 0x219447588dd04be 0x20c43cf87f101c6))) (q (q (w 0xe0435a83070eae 0x84c69d425f819a 0x11bc263825f11ca 0x2714622895700c2) (w 0xe0435a83070f2e 0xba400588e9019a 0x35e2109c46111b2 0x15cc656425f8852)) (q (w 0x158c062850c854b 0xe6406040c58dea 0xbfe1f589ee857f 0x302182c9af08a9) (w 0x43465e430d9622 0xe660718a8286ab 0x112a204c6e114c9 0x183c68d444f8876)))) (q (q (q (w 0x346457c87ce890f 0x59e21381668947 0x30225dc1a90b9d 0x3bc06044e18f66) (w 0x1c0406d838101df 0x5143c5450391b6 0x269c21688e6828b 0x1c5c2a8838f193a)) (q (w 0x2374418883f1726 0x1b9c00588e90d7a 0x35242bb8a150762 0x221414388d9023e) (w 0x33435b83811ca6 0x1ce446d84fb199e 0x362c37f82a88a73 0x34b4454895504f6))) (q (q (w 0xc0c18381ed05ce 0x28541d585390eae 0x47c6498d490aee 0x11dc005828711b2) (w 0x1adc1c086cd08f6 0x1ca44798e53110a 0x33439c88db11e2 0x82a08fc4fb199e)) (q (w 0x13ec667811f036e 0x306a08fc73911b6 0x11ec23b84fb01d2 0x30430586250c32) (w 0x1adc3a9411f823e 0x31e43948e2c8417 0x21945958a4d10da 0x2ca464085130ae2))))) (q (q (q (q (w 0x339c5708e4f0d4a 0x27f46e38ccf13aa 0x30439c88db0016 0x2bba13dc8f1144e) (w 0x293463c88d919e6 0x320428985711656 0x339c57086a51652 0x27f46e38ccf13aa)) (q (w 0x238c39c88db0016 0x23c408f8a270182 0x9ee13d87b713be 0x13fc4838499024d) (w 0x10844518ccf0a26 0x49c3128212824f 0x236c14a88e70842 0x238c29788e10e72))) (q (q (w 0x47e08f88f104f6 0x1d5c4188b9315dd 0xfc41fb82a7008a 0x156c0db820b0f72) (w 0xa54019886511ce 0x140c4ab80e30d6e 0x23742978a2711c2 0x1ce446d88f111d6)) (q (w 0x394c4424127819a 0x34ac2cd859d11e6 0x255c66f81111996 0x34aa109ca2709f6) (w 0x84a13dc4f9089e 0x47c09388e30d9a 0x49e478873911b6 0x302109cc1f0f6d)))) (q (q (q (w 0x16a43e342a798e6 0x211c086827b119e 0x6dc0dc888510ca 0x2c45181a50362) (w 0x9ee366873911b6 0x308a154c1c316f1 0x2ca223dc47f0b36 0x3044fe837114a6)) (q (w 0x3cc46c826d1a82 0x1ce446d8d49189a 0x28d42a884fb0d9a 0x9b600588e90d7a) (w 0x236458d8c6113f1 0x44408988850f9e 0x31b42d184c1020e 0x14fc69584d31996))) (q (q (w 0x1b342da88f104da 0x154427d811f04f6 0x1ca44798127146a 0x168c695426d91c2) (w 0x32428245038a7e 0x33943f687cf0faa 0x32636688a31a92 0x3043e78371018d)) (q (w 0xef4729803d0bd6 0x332c63684bf08da 0x140c69587d5110a 0x1ad431280c90a7e) (w 0x2b9421488e70b92 0x154439488f304da 0x9ec27d8b3d146a 0x2c47888a30d9a))))))))) (q (q (q (q (q (q (q (q (w 0x49c08f873911b6 0x16d462d85ac818f 0x241c23440c98e52 0x32400280ed0852) (w 0x32625b84b91146 0x2a3a076c6251861 0x12dc25c826d80c2 0xbde17b80c084f7)) (q (w 0x236406083811b31 0x23cc2d681150ea2 0x3b413d87cf0e52 0x103c47386b50192) (w 0x49c39c88db11e2 0x15d42a880c711c6 0x34ac25b84b90b6a 0x238c714811f0a7e))) (q (q (w 0x12f40a040c9818e 0x228c0d289fd1906 0x175464340ed8182 0x144c35286b10dc6) (w 0x9ee35980f113ea 0x2a3a207c34b18c5 0x12dc25c88a3120e 0x34ac714850d09fe)) (q (w 0x47c064850d09fa 0x32606388e3024e 0x38a414a8c85168d 0x30439c88db13fa) (w 0xa547298aee852b 0xa5639c88db110a 0x12f60638e2911c5 0x34ac21f84d704d9)))) (q (q (q (w 0x32b4292841f0f9e 0x1544093811f097a 0x9b6478855b10ca 0x248c0148b1d0165) (w 0x144c25183010f9e 0x22bc0d280ed07b6 0x31c47180c9052a 0x211c0db886511e2)) (q (w 0x49c39c88db0372 0x288463d80b281db 0x2ce04181730526 0x52c3e780651561) (w 0x16d404180b302f2 0x3b40db8865115e 0x23c40648295013a 0x6e442381a5024e))) (q (q (w 0x31c471873911b6 0xa0c33882c08107 0x23cc04183d9033e 0x228c1c086b71b32) (w 0x90446c809d04da 0x238c0648295115e 0x6dc43288f1018e 0x211c0d2812706a2)) (q (w 0x2c39c88db0372 0x4ec5e68c5a8107 0xa5404180c113fa 0x23c409380c711c6) (w 0x236c0dc8847034a 0x149469540838e72 0x236c0db88650106 0x20e093811f0e72))))) (q (q (q (q (w 0x50409d88d118b5 0x2bba059c0c113fa 0x2cc1c086b71a2a 0x236c5218b9f11b2) (w 0xa540ae81810e72 0x23c409380c711c6 0x38b2041c08304da 0x1ce446d83ab1686)) (q (w 0x2cc109886c8167 0x1ce446d88f3160a 0x2c47488e30d86 0x238c14a80c10e52) (w 0x32631284608167 0x258446c852f11c2 0x1adc39488f3160a 0x1ce446d80b30602))) (q (q (w 0x20c06d886511c6 0x1ce447880c704da 0x2ce56f80c08107 0x29fc0db8699157d) (w 0x10ba063c6b706fe 0xd3c06040db81ce 0x47e70380c081db 0x302093c1111a25)) (q (w 0xd5c060417383fe 0x7fe18b80c0833f 0x302109c3150181 0xe5c0604241871a) (w 0x3a607480c084db 0x302149c3190181 0x3ac06042958636 0x35e06b80c081d7)))) (q (q (q (w 0x302072c0e50181 0xcf40604205840a 0xc5619f80c08583 0x302179c2f30181) (w 0xe4406042f585ea 0x81e10380c0862f 0xd82106c20d0181 0xc0410743198602)) (q (w 0x8561808214841f 0x30218dc301074d 0x27d4060433d8746 0xd3e41580c0867f) (w 0x3021a8c39f0181 0x28140604357953a 0xe365b680c086c3 0x3021c8cb710181))) (q (q (w 0x2cac060439795c2 0xe4e1c980c0873f 0x3021d1cb8b0181 0x2dbc06043a796be) (w 0xf6e5df80c087b3 0x30220fc94d0181 0x23ec060442f9752 0x12f65f880c08947)) (q (w 0x30225fc8a50181 0x27ac06045038de6 0x150e62180c08a73 0x3022abcabb0181) (w 0x342c06043e987d2 0x166e67e80c08ac3 0x3022cecca70181 0x15a4060459f9a1a)))))) (q (q (q (q (q (w 0x16b641a80c08ad3 0x3022e1cc590181 0x30ac06045d58dee 0x181e68480c08bb7) (w 0x3022f9c5f30181 0x1f04060460d9a6a 0x187e45c80c08c27 0x3021a6c34d0181)) (q (w 0x2acc0604647979a 0x19563cd80c08c9f 0x30212ec25d0181 0x352c06043138626) (w 0x19663bf80c08caf 0xda2338cb950181 0x2b0406043698602 0x19de6bb80c08ceb))) (q (q (w 0x30233cca1b0181 0x11cc06040e181c2 0x1ace41080c088e7 0x302365c9c10181) (w 0x32e406046e1990a 0x1bd670a80c08de7 0x330237bce4f0181 0x325c06046ff8602)) (q (w 0x1c7e1808cb48e2f 0x302305c60b0181 0x9e4060472193aa 0x1d26180896084f3) (w 0x3023a8ca530181 0x17740604753945a 0x1dfe45880c08bbb 0x3023c5cc950181)))) (q (q (q (w 0x322c06044318862 0xe861d080c08f37 0x3023d1cd530181 0x119406043318662) (w 0xd4e1a980c088cb 0x3023d9cd4f0181 0x1ed406047c191a2 0xcde19b80c08f6b)) (q (w 0x3023e7c8c30181 0xc0446b47df914e 0x37606e80c08fcb 0x3023f6c90b0181) (w 0x287c06042818502 0x208643380c09027 0x302078c0f10181 0xc040b34829977a))) (q (q (w 0x30613d80c082cf 0x1f3a0bdc0fd02f5 0x9ee09d813f00c2 0xa4a180c7b91671) (w 0x55a3e7c2f5062e 0x296461241578a8a 0x20d634789929057 0x211e2ad89cb11a5)) (q (w 0x2bca42bccad1bc5 0x39c5814865843a 0x2b0c2e684c290cf 0x1b9c35a83b705d2) (w 0x13ec50845cd8702 0x279c5bb800e910b 0x142c20881110886 0x13ec53280d907da))))) (q (q (q (q (w 0x221627d850d110a 0x157c009810713cd 0xb522afc8850ace 0xb5628484691226) (w 0x13ec16a89e908f9 0x164c22483ed0876 0x32fc276855f110a 0x309216ac8850e6e)) (q (w 0x11a652c83210d36 0x9b44b184310115 0xc41ec81cd03aa 0x1954036842b0e2e) (w 0x7fa106c0ed041a 0x60c55344318d4e 0x2fea284c2e9064a 0x186c2eb41ef83de))) (q (q (w 0x4e22afc4230c9a 0x33522b3c0610222 0x21ca326c2e906fe 0x9dc06686151646) (w 0x335455f8abd0446 0x25e435e8947152a 0x224c1db82e90016 0x9de4bb86b9030e)) (q (w 0x2a247018429111d 0x21cc42980e309e2 0x189413b81b70372 0x1ca44c081871126) (w 0xac14d820e84ef 0x1a946c685d70a1e 0x118448c402b8d46 0x143e10e84008537)))) (q (q (q (w 0x26044bf89750536 0x25e4394872f0e6e 0x1b8c1ae89310016 0x143c48c86cf11c6) (w 0x364501429b91c6 0x214c0e181351066 0x25dc2a987b914e2 0x17ec1c0810b0c32)) (q (w 0x394c449850f1232 0x4d64be88e30536 0x4d44bc800b12f9 0xa6e39c8930826b) (w 0x6612780191775 0x20d21aec73712f9 0xedc22c869919e2 0x26dc50b8b148baf))) (q (q (w 0x8741db84588c2b 0x17cc3f9834e88b3 0x6e42728852869f 0xba42008155042e) (w 0x1b9c1db835d12ea 0x25f41a7897d0c4e 0xd3c35186e2869f 0xd3e4be862706be)) (q (w 0x10064be8627162d 0x209c44789df138d 0x16b413c8b930b86 0xd7c4ba86f701d2) (w 0x100435386a50d6a 0x24c41ae834f12ee 0x1a944ba88b712fa 0x304a272c35d0802))))))) (q (q (q (q (q (q (w 0x9dc0dd80e3194a 0xe0472981331126 0xd3c20086a509ca 0x25f41af835d12ea) (w 0x304a099c7011262 0x1ca44be427789fe 0x4cc200c981069f 0x1396397897c8267)) (q (w 0x4ce09985ad92fe 0x4cc48c872312f9 0x17ce39c897c8267 0xe0457b41338266) (w 0x25f409a829a8cab 0xd3c4c085ad0266 0x2a1a14dc35d12ea 0xdc40138b89016e))) (q (q (w 0x62c0598357011e 0x3cc46381250256 0x186434086830aae 0x26ec41f87730e0a) (w 0x238c19b8931077a 0x60460b81a50266 0x260400589790d7a 0x16b41ae8975069e)) (q (w 0x9e4be86cf0536 0x36f442981cb0251 0x1efc2f9893112da 0x246410e89c7107e) (w 0xd3c4c08c17004e 0x2c4bc81810b5a 0x238c1ae897512fa 0x1e2a013c1a50266)))) (q (q (q (w 0x24c409988bb026a 0x1b3c1ae8975038a 0x29ec013889312fa 0x219453d408f92fa) (w 0x4a40d2800b12f2 0x23c48c897d0ab6 0x4cc47181bb10e6 0x9c44981c51262)) (q (w 0x25fa013c35d12ea 0x9e4be80270e5e 0xc245dd801d0069 0x4d4200403585d2) (w 0xd744ba84e512fe 0x2864060408f8266 0xd744ba85510ab6 0x2ce4be819f0266))) (q (q (w 0x137c04f866b1721 0x114c5fe82d70eb6 0x15c40bb87ed00f2 0x320c394831706a2) (w 0x1494060813b0282 0xd7400588bb061a 0x25f40cf80270266 0x30622b808f01de)) (q (w 0x246410e8a9514f5 0x238c04782e705e6 0x25f400589790266 0x6dc2d683eb0252) (w 0xd744ba80c110e6 0x9c1d38656824b 0x25f4099808f033e 0x23c4be86cf054e))))) (q (q (q (q (w 0x219448c4125824a 0x6dc1a78981024a 0x25e406088730252 0xd744ba897d0016) (w 0x2cc1f5813311c6 0x35d2059c08f0b5a 0x24641de89c7043a 0x260407988c7111e)) (q (w 0x25941a7827b07d2 0x2c4bc85ad0166 0x4cc471835d12ea 0x25f4047819f004e) (w 0x9c2f98930804f 0x23e17b8b06804f 0x3312059c0ef0281 0x33dc49240c181c6))) (q (q (w 0x241c46f4125868a 0x59a094cd1703d6 0x135c05c412b8c36 0x13f409481338932) (w 0x156c10541359a2e 0x4d409541678716 0x126c25a80b88257 0x109c3118a0708d6)) (q (w 0x7ac48384fd0d5a 0x4ae09581291a2e 0x4a409581330ac1 0x3412094cd1709fa) (w 0x160429d412b8c12 0x26c444e81670356 0x104a099c98b10fa 0x4d6237846700c2)))) (q (q (q (w 0x105c23580770dfd 0x345c0f5841312b6 0x4a41958427071a 0x1a141b441778c36) (w 0x2c4a0c5c20306be 0x24fc49b8933043a 0x57c46d89111116 0x4c42ef830500ea)) (q (w 0x62c01586e30cfa 0xe3439c87291286 0x4ac2768cc50182 0x3c2b185450a7e) (w 0xcac09a84d70932 0x4a464f81eb1a2e 0x184235804d0886 0x4ca015c4270c36))) (q (q (w 0x9c0668131060a 0x3f43ac8cf68263 0xf4449282e9043a 0x76c2c088471366) (w 0x262c42c81b5113a 0x31a0c5c87d0716 0xf4c0d1893d0756 0x23bc098813f0316)) (q (w 0x21f44cf898b019a 0x4c64d880270b06 0x31c09983ab0345 0x26c40988359127a) (w 0x9c015898b10fa 0x110c025804d008e 0x11ac29f85450ac6 0x5dc030800f0256)))))) (q (q (q (q (q (w 0x331406680c1071a 0x327c24c84c70aa2 0x4d426b84f109da 0x345c094832b0c36) (w 0x2e2015c1eb084e 0x1dd205cc4ff09fa 0x8d419840c18096 0x1a1a094c2f304ba)) (q (w 0x37a46f0412b8cd6 0x4ce0e485c08263 0x4d630680810eb5 0x23ba0bbc1111995) (w 0x3f4326418b8e6e 0xef41f941a3876a 0x1cbc04141b59682 0x20e0c588e511de))) (q (q (w 0x12420c5c6cf0681 0x7ae5fb86dd0962 0x24b2027c0a1009d 0x1ccc71042038b1e) (w 0x68a12ec457046b 0xf820d1c6c70352 0x147413dc7b70d16 0x1b1c66a83f1050e)) (q (w 0x24b214dc2e9076e 0xc542e1430591ea 0x2a9a184c0e905e6 0x1b044e289df1b12) (w 0x7ac0d343178786 0x860108b3c834f 0x1c1a175c2eb06cd 0x1645ff433195da)))) (q (q (q (w 0xd062a88b7c866f 0x6221a7c6030aa5 0x375a049c58d0126 0x110c64943518386) (w 0x14e416a84110676 0x193c01586e10a06 0x13ec1c881e901da 0x3a436f8c1286af)) (q (w 0x9c1ab839109f6 0x9040ab859e86af 0x7a42ce8411057e 0x3b41aa83910c0e) (w 0xe6c2ba424181d2 0x244c649853f0cf2 0x4f42f281d90082 0x3a407681111906))) (q (q (w 0xd663038391093a 0xd64120843306ad 0x20a1abc0270722 0xb8c041426b84d6) (w 0x81e103808285c7 0x7fa1aec6b10425 0x1e821b3c0d705ee 0x177425e41fd83fa)) (q (w 0x3a41ac880e86d3 0xd4c1cd838d81da 0xf8660e8c2487a3 0x9a1b4c11306d1) (w 0xac4b743f3871a 0x227442c89f909a2 0x10060d281c503aa 0x2162120c3590481))))) (q (q (q (q (w 0x6ac4fc84d10c8e 0x156c0768355113a 0x8344b7435981ca 0x100412080e506b2) (w 0xafc1a9887d0ab6 0xda449283f30736 0x23341ab8027132a 0x44c32c420d9366)) (q (w 0x22744e389250db6 0x1c1c41389df06aa 0xafc424887d0ab6 0x39446680ed06e2) (w 0x9c35a838d0dce 0xd5e01383d106ae 0xd66083811112b5 0x9021b4c09712b5))) (q (q (w 0x9c4d9820d06ae 0x9f2106c72d0e72 0xd74295424183aa 0x9f6088813d0082) (w 0x19d21abc4df1259 0xd765a4860d1912 0x1ee434686991545 0x256a1c6c3f119aa)) (q (w 0x387c281890d07d2 0x8340e285b5069a 0x71408f43d181da 0xfce6ca8082823f) (w 0x100639c8e210419 0x109e07682f30e41 0x21f442c84cf0121 0x1dcc45b828513f2)))) (q (q (q (w 0x31540d281cd03aa 0x1bcc186883f0d62 0xf1407e834d0d96 0x269444e8925137a) (w 0x3b42038c170092 0x1ce4213820d0a2a 0x1ce408f87171316 0xd4a08fc72d0802)) (q (w 0x47e39d811f0e6a 0x144c2868c550f65 0xf461e8898a861b 0x1ad4200c02b1329) (w 0x109e1e289e31c42 0x1cec233c7391315 0x2494213887c88d7 0x83439c89b3113a))) (q (q (w 0xe6c1a982bf06e2 0x1cb4235873b023e 0x1cec39c83d0884f 0x21743bc43d1884e) (w 0x31542a084a30252 0x25bc01586e1061a 0xafc1cd820d0a2a 0x9b41e487b5069a)) (q (w 0x47c0f48849046e 0x1ce41e882f301da 0x1ce44c5820d0a5e 0x2432076c0e90e76) (w 0x17c041411f838a 0x4a6313808280bf 0x7a63aa850902d1 0x33da106c585108d)))))))) (q (q (q (q (q (q (q (w 0x1adc52489c90662 0x24740158916846f 0x15fc655802684db 0x14bc01342bf8aee) (w 0xcc607185d2861b 0xd361c5855b0e11 0x1ce446481e31249 0x33ec1f6832d0222)) (q (w 0x78c36d892483c7 0x27140f441e38e72 0x26ca0f4c7970f3e 0x3b4423832d8e5a) (w 0x13442f2887d034a 0x4fc0ec898b12de 0x444120873910b2 0xfac70d42418aee))) (q (q (w 0x1ce4120839b9362 0xf4620187128483 0x100e28584350c96 0x100a133c2670105) (w 0x377428583d1093e 0xf142c28b3b1362 0x276c68384491366 0x22744c586c50482)) (q (w 0x1ce4076887d133e 0x179448181e30dda 0x906088813f03b2 0xf462b78563001d) (w 0x22741e28b3b0735 0x4fc0ec898b0dda 0x15dc07685e510fa 0x1b4c4d986bb0a4e)))) (q (q (q (w 0x3467d8a311926 0x78c12087390222 0x14540ef81fc801b 0x44c18a83a283c7) (w 0x33fc06287d483fb 0x1e4a062c44309f6 0xfc41fb83b10592 0x1eaa120c3f51ab6)) (q (w 0x16044ec80fd0ee2 0x30a400589788747 0x472201c31d0d8a 0x4140878015128a) (w 0x5221ac7ed084f 0x217a235c81d036e 0x4ea248c1b70362 0xc5409d449981de))) (q (q (w 0x6cc03288428937 0x210224ec85f1106 0x6a40d6801500ca 0x320c0a08105093a) (w 0xc5407481a50276 0x540748d72802b 0xe5c1ea4015862a 0x4ea24ec2f314ea)) (q (w 0x3bc18a849f834a 0x4418a8435002a 0x50400a815d07d6 0xc540d2801501de) (w 0x20740d88882802b 0x128e69f8a80886b 0x43c08284350c8e 0x5418a81a50216))))) (q (q (q (q (w 0x21540d98874886b 0x10c432c80e11c56 0x39409b80650046 0xfac0088315034a) (w 0x2072011c435002a 0x4dc3ef849d0ec2 0x46008831501de 0x4de0d284350935)) (q (w 0x35c235cc7f08d5 0x21d40d98855026e 0xc540d288950022 0x8c21a801507d6) (w 0x12442358e2a8023 0x5418a80ef01ae 0x10d4008849f0046 0x126443a4011862a))) (q (q (w 0x10d400881a90362 0x460d28315002a 0x104200ac4f11c01 0x1cbc4ad402387da) (w 0x18a404141378fd2 0x100e36384028823 0x233a21ac5a319c1 0x2c47c446b8016)) (q (w 0xfe636083f88933 0x17224dc1cb0d39 0x3b43ef405d837a 0x4be09787ec837b) (w 0x152224ec6b70c75 0x1b4c23d449f88ee 0x86e0e4821a88f7 0x28da157c6bf055d)))) (q (q (q (w 0x79414044b18d7e 0xa06367840e83cb 0x13a2207c6310db9 0x72408d44b583ae) (w 0x7261c086f68237 0x2fda25ec6330f95 0x1adc3a444e58c62 0xc26015830889d3)) (q (w 0x5a002c0050059 0x1ae43cc40178bfe 0x140e3738be2805b 0x5ea284c1cb0b51) (w 0x1c09a417b8d8e 0x49639c8124800f 0x20a09ac1f303b9 0xb6404141dd86be))) (q (q (w 0xb6616d808283e7 0x20a16dc2dd0105 0x5cc04142018402 0xb46168808282e7) (w 0x20a16ec6210105 0x1874041435f8c56 0x14e630880828a57 0x20a29dc6170105)) (q (w 0xb9404143438686 0xb4e169808285cb 0x20a038c0710105 0x1ac041407780ee) (w 0x19e033808280d7 0x20a031c0630105 0xd1c0414205840a 0xb061608082868f)))))) (q (q (q (q (q (w 0x20a114c2290105 0x8b4041422b8456 0x8ce1198082845b 0x20a118c2310105) (w 0x95c041406f80de 0x8be117808284af 0x20a0cac1950105 0x984041426384c6)) (q (w 0x20e134808284c3 0x8ea11ec2450479 0x91411f423b848a 0x8461228210847f) (w 0x1e2107c245041d 0x91418c4079848a 0x9a631888f6848b 0x1b8a18cc2e30105))) (q (q (w 0x24ba29fc6cd03ba 0x31422a0c9350056 0x1543af45458da2 0xbcc18a87208a93) (w 0x105423c89088aaf 0xfb424187010046 0x8e09b895b0e6e 0x19943ee84130bdd)) (q (w 0x4de29c87eb082e 0x18640c544138da2 0x104e20987ea882b 0x20417281d31719) (w 0x74e1a183188103 0x99a18cc0770105 0xf2220bc34700ee 0xd0c1338d370402)))) (q (q (q (w 0x1b6c1a38b7e8403 0xf2611780228687 0x1ce423cc72f127d 0x2c39c89368907) (w 0x163616d826a8ac3 0x163e16d82d30505 0x180c57a8549155d 0x2334440896e8a93)) (q (w 0x232a2d4c47f08ee 0x4f42668443045e 0x110e1a380770226 0x11b212fc00304bd) (w 0x80a2d6c0770822 0x1b0419142038b26 0x1ac60745d3876e 0x4fc08780228bbb))) (q (q (w 0x29d401145ef980e 0x17c01145f38bde 0x8a308c5ef0c13 0x205c5a8861781aa) (w 0x44c1a281cd18ba 0x18860358ca88c3b 0x38c2311c05f0019 0x1b6c27d8c931996)) (q (w 0x18a6038813e8c4f 0x4fc09d8d1d0c2d 0x36401146178226 0x28c2b2854e8c57) (w 0x8a2a7c92b0812 0x8a318c10f020a 0x3372319c1090206 0x1ca44c5463b876a))))) (q (q (q (q (w 0x193e16e853e8c8f 0x2964192851f1849 0x195e10e86c3138a 0x19662b8842d0a25) (w 0xba46e186570f2d 0x189a32bc5ff0b8a 0xa0401146278226 0x309233ac6b109fe)) (q (w 0x1d5c52c88310dca 0x8cc2d8467d8f2e 0x40c0654233888a 0x134c195854d026e) (w 0x1c542f889cd0d5a 0x4de33282330da2 0x76a2a6c2050f69 0x16c609e813b00e2))) (q (q (w 0xb6404384eb016d 0xb9413540b783b6 0x17c61af870485b3 0x84a233c4671265) (w 0x32340c50d150a 0x13ec1a280031a3a 0x13ec17f86228d3b 0xf8461346238006)) (q (w 0x1aee71e820e87c3 0x802365c9cf0281 0xb4410a828305f2 0x8c4041826703e6) (w 0xbe42c741f38a76 0x8061a383430106 0x72c1de87af10a9 0x191c4c7887514a2)))) (q (q (q (w 0x186c53e42d188ce 0x10cc1c843438846 0x263468188748847 0x39410284308867) (w 0x42417480230be2 0x145c44a869f0206 0x26ec3738a67137a 0x2c4c286bd107e)) (q (w 0x263c23383b71316 0x2c7c4ba45178c8e 0x2bac528453b9316 0x26f428b813f034a) (w 0x1eb43db883f0a76 0xedc5338967138a 0x14ee2338647131e 0x4fc0d285cd01d1))) (q (q (w 0x119c323898f027a 0x17fc397898d14ce 0x17364c5800b130a 0xdc402587530045) (w 0x8143df83ef0b5a 0x99c28b82c30d0a 0x182c10b89750106 0x17340798bb9063e)) (q (w 0x191c4c783b70a76 0x17f44b385c508ce 0x1cbc4c686b514ce 0x2c4c285fb0bfe) (w 0x17ec4c583cd1316 0x263c14d80e88097 0x69406684670c8e 0xe1c07788748537))))))) (q (q (q (w 0x1b344ba829b0702 0x119c371813d027e 0x262c2fd84611236 0x4e406687948537) (w 0x19543d281a51492 0x7740cf821d184e 0x2c4c286bd0536 0x17ec230891b076e)) (q (w 0x119c323898f1316 0x29241248aa08537 0xe0435b87a50bda 0xedc0ee819f184e) (w 0x2ee411b87a48493 0x263c37384670702 0x12542c343cd8c8e 0xb241c682c51b7a))) (q (q (w 0x30d4177821d10ca 0x19e40d2820706e2 0xedc35e814103fe 0x25d41e680e90d4e) (w 0x92437186a50d9a 0x261c4a5829b01e6 0x26142338647131e 0x260c230891b0016)) (w 0x12e4c585fb0096 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(2,66498963746530484617977989),(3,631411987850383259507547480116),(4,119860593524869),(5,2040039),(6,64987511306093168432308356),(7,119860593524871),(8,100609676443681),(9,119860593524883),(10,110514207752337),(11,314471832627739589806016340009),(12,59156649663194098976360092661241380869),(15,4219253766397522424581977686638737),(16,118210654445701),(17,9798992004),(19,1753174),(21,1876169),(22,8782545832198088765692615363829798),(26,7261984144513478249273217291558953),(27,86441664369572614550798343),(29,886396201694690895436865437737),(33,7600927857562304512143),(34,51177428023221085793878941840464576518),(36,17046683745),(37,1008881091711148128),(39,62569216823395208158838919),(46,7564070381167729320071),(47,9195020328),(49,110510113611816),(51,79723788017704),(52,936859236700397701),(53,9195003944),(55,110510113595432),(56,9731907624),(58,17047003262),(59,13490004008),(60,7379346223155702169641),(63,24483625863555102978187268),(64,8301741978034516303912),(65,8560118009300832550952),(66,8560302679977648242821),(68,5030582337589516297595698359279764),(70,515044717463179285298995593348),(71,5866771763054439981108),(72,389300641935232441916208542080267184160785),(73,708140088780875086135868735505),(76,4422080338314117699579800034803847),(77,62871669679760696973426833),(81,140202431144134),(82,549707643026093256057979797638),(83,113260906135695),(89,828750302903599156),(91,37222542251367660101591111394470723624),(92,14161658060),(94,38388006918185803495940137),(96,9076694405056833142919),(98,9335052418625299865762),(99,37782510824075525559132180),(100,16711753911),(105,160624078421806672051872830817179434975253),(107,10000425012),(109,15101173893),(110,103365100068916),(112,6789185535631103860788),(114,10000310324),(116,1220660),(117,86321663090740),(118,1581108),(119,10537312308),(120,120958628175924),(138,100615985537171),(141,557130448407167381323044233351),(142,15101100189),(143,905329640322883719),(146,93094409386773552906543124),(147,127008023060615),(148,16712015912),(149,8707908152267560583343),(151,83022322901044),(152,8043721781722605985924),(153,8302034753246813479057),(154,51509734987502575441508606129801043986),(155,347129889647315481635238190767392911687720),(162,1022575346974888866813080494109),(163,2150128559605231334346751075393563),(168,136902620020800),(170,38552257109148477736890652134115524640),(171,995397782834741403),(172,136901412487222),(175,9298280511172259315777),(176,1013430326641557663),(178,7708078258839841491549495354630173),(179,15385147560757058314260),(185,95118829191208),(187,1108003719927685255),(189,37782141889190203077427231),(195,4685909879624235917343),(197,136904768413748),(199,62870636590030026458628232),(200,7674624745370176069774),(202,136901613223976),(206,7637807818416556556438),(207,16711622708),(209,3210026233041367851037),(211,285857938265479718896299063692115115473367367099465772),(215,711654512695975969),(218,38388006850631809420754975),(222,950360136756658228),(223,66498041319243261653786772),(228,828760196360183869),(232,4219219100147745516543516301467790),(233,8560158545545769582632),(238,16711622696),(239,127008023060627),(240,9298167939327006572677),(241,8523364146483743998084),(242,990882637664010292),(243,70126220901799928511668391),(244,420608613493348021315209816303284129079316),(245,34894767849226803934991021842935812428190940774444),(247,89464532510094128935411720),(249,38386083265389311663699432132508557352),(254,9408807852128613974068),(255,828760198978109492),(256,70125630461850189386809384),(257,1117016417613045964),(258,90718635196456),(259,125905154768936),(260,38388006945207401125904416),(261,15385147558008749203476),(262,314474552489378214395135647773),(263,774709854475821097),(264,1026915284114505769),(265,846777896961998900),(266,1026915284114505781),(269,1013430876330254481),(274,262460819745340580137078677510),(275,15100780691),(276,100617059360808),(277,96218475716648),(278,127005338427432),(279,100616522227752),(280,127005875298344),(281,8781695141206379520040),(282,139104865550423),(283,126038264890353077132386357),(284,8523251546600273862791),(285,819750800901324841),(286,1035927981531652137),(287,1035923583015108649),(288,1012731670886960647221872500768),(289,1035927981531652233),(290,9150449853405432553513),(291,1035946125218472070),(297,2109551357672841624852033526038545),(298,1108007568553533587),(299,91820295004200),(300,833265998501306502),(301,8412661166796424061076),(302,139104864624713),(303,8560325195776761331845),(304,6789194543930004275240),(305,8560118009300832780328),(306,9371954918371362455710),(307,8560118003803140194344),(308,4259615217133407037070513791978543282880233516),(309,8560118009300698333224),(310,100062269603894),(311,1769972931565568044),(313,255046176679795871702692831273),(315,1026930676136566916),(316,1026936177184243764),(317,11843381716801947181111),(318,74356870853029284300251188),(319,2150170653798176453410861072367660),(320,1121496924475785351),(321,102266259734690),(323,314471831225602389870454767636),(324,11363649242107862032389),(326,15385147558008279416877),(327,89767428043307229095829545),(328,14429757573),(329,846774597487591476),(330,846777896022474804),(335,130302598029444),(338,139101711081605),(339,136905708314676),(340,716154814057291909),(341,108203214755541699262930991),(343,14093884498192559169583),(344,1040455223410811063),(346,5152281742740121750094793346826382),(350,549711874340248885204465402004),(351,100613837561951),(352,101717106917416),(359,32038895664264827462058000),(360,11806925102007772848156),(361,11879702568),(362,15101255881),(363,102266460979345),(364,8560118002702353498152),(365,11879686184),(366,136904835899432),(367,17047486590),(368,7748434234164989026331),(369,12953460776),(370,11879456808),(373,130870721258093759498199066),(374,8458022326779099100543935393898502),(375,37783285587324972227100694),(376,6287839163020111044943508718927876),(377,12282388532),(378,12550823988),(379,12013690932),(382,1044962121573064870),(383,12953526312),(384,15348254055017117622289),(385,1387141674136010772),(386,614080526692377116527507513492),(388,110513200742452),(390,14362091593),(391,139654687866944),(392,127008962699471),(393,1112492474402897972),(394,12416639028),(395,15237582629110666403887),(396,8560194574893215694888),(397,9298023808194401632309),(399,1396149973036613654),(403,1108012515416318085),(405,14094508165),(406,16644579454),(407,855785096552431766),(408,123707407483037),(411,257513593465923039463133675537),(413,1008924524165496928),(414,139100905775156),(415,14765670452),(416,547207885371119329798991085599),(417,125907840344200),(419,12416639016),(420,76775349870719781284741294),(422,14020088505352818434077),(423,126035128835747217416822825),(424,8191286718314182787217),(425,16912449588),(426,968380035106070676),(427,1117012568382734481),(428,136353871487108),(429,126038633730647414276530217),(430,5172529480954918044955637892317236),(431,136904835670056),(432,140200014766132),(433,1459226207484157956),(434,8560329705974398599375),(435,101166076813364),(436,9150301213174770294916),(438,68009715035039967707537544),(445,14020088509750529450013),(455,2576175538225075449395465035399212),(456,14430011444),(457,1139514621251829812),(458,549710363109187388973622886534),(459,828760199582089268),(460,13758963869),(461,16644579452),(462,9076694401758298259591),(463,623979815286658157105034461236),(464,9335083923479846879284),(465,240186664045584383773675610126),(466,5152281742740121736583994464714894),(467,828760198709551156),(471,14352044306644888551455),(484,824250550828695592),(485,7674732831760427630725),(488,139103053660295),(489,869295893823799432),(490,860288145685758111),(492,1022418281489924148),(493,139102315061300),(494,1148522920622260386),(496,257522661627091298389806456873),(497,2576123542324171682469133957726216),(498,1144019871287656606),(499,1035942826683719814),(500,905324690909732916),(502,163),(505,1121531562514907176),(506,11806488200064071442464),(508,11437553313092724973609),(510,37783433282871452972195881),(512,16644644964),(513,14362271799),(515,67),(516,113263187828869),(517,1491011),(518,7563957791726800871560),(519,4021840609816753848364),(520,15638011944),(521,8523053361275547402280),(522,136904567087156),(523,8560194574342788775976),(525,5152341173534926836467689682354326),(526,255046176163273525740431646761),(527,990880987457028148),(529,125908510875700),(530,8560226111637156855941),(531,8301859080971683397660),(535,7896012694752540540980),(536,1112490274037334068),(537,1008924522353262620),(538,118211392823431),(545,9150553444993023057960),(548,122060220784775),(549,118211393142943),(550,1035945575865450695),(551,118211393167519),(552,123705595445384),(553,1035945575462789254),(554,1035945575865442438),(556,314473646274736963220765335593),(559,9224385467181551575197),(560,16712007863),(562,7932928714642998607924),(563,15033172032),(564,68627683121558699099494753616242483238),(565,1121514518138241171),(568,1513259508011958288),(569,139100570230836),(570,71939646596753318401589398),(572,136902083575872),(573,1148544363515273416),(574,932334193106534532),(576,1724914395572043824),(577,16711123008),(578,126457260597391),(579,1071983719337238694),(581,37783433336941040001228877),(582,4685968444011913281567),(584,711654509541597217),(587,9187478466033005797508),(588,1121518367436030152),(589,86321730297989),(590,1387177408666705956),(591,127008962724045),(593,1008893187613794337),(594,138554371768461),(598,93393320049403090404974596),(599,1049454175321366676),(600,14093884498192760496175),(602,1013430872370716805),(605,314474552821352054828417933341),(606,33551455035463848864268334),(607,125357748543540),(609,37781330218939061262123040),(614,136349979156614),(617,9298167939327006572692),(618,8302025738900263403679),(620,7637857377803532640389),(622,21103604058730494755186195042805252104),(624,123709487816756),(626,32946918338680239438708780),(628,386275680263920817619081814069),(636,136903896260767),(641,945882908765635709908103430191),(642,9076816019291618295955),(643,131406069620886),(644,63776814436899185663033489),(647,314474552710815711071929016361),(648,3456759802611396243640586916833859183545827332),(657,314474553190408538990240464925),(658,14698127508),(659,122060220711062),(661,15638241320),(662,1148536115969646727),(668,15638257704),(670,129661795582611912733114394),(671,136904768675880),(672,105559827742784),(673,6789203555527171481652),(674,1148544913740734662),(675,623993719446414914264226988207),(676,3300654585889090928969156612836980741860638724),(678,100614239846440),(679,9408825884121255657629),(681,126035128849273409461723177),(683,12617965620),(687,125909249663177),(688,16710942784),(691,968384431541878919),(692,139103322169396),(701,122408425186410819356295234),(705,136354877857879),(708,17047691390),(710,8560118007651430891560),(711,102266460979240),(714,140202833797270),(717,139101375758388),(718,7268863942936511954996),(719,118207835955252),(723,1148554259388268703),(724,9150584977888606601288),(725,8265145769249180598430),(726,114362699792424),(727,96718751479049958212427805),(728,554655172828305338993407590440),(731,609136020496080754006604038278),(734,1071984268623061157),(737,68916188137911692236587060),(740,15436906723),(743,314474552821352054828417941533),(745,11437553318590417354774),(746,84672462872628),(747,38387453524891682856165414),(749,118210989957172),(750,1013416031379562536),(753,108202919607636519910301769),(754,106115221397654),(756,139647976980508),(757,314474553190408538990710325280),(759,828762947488645252),(761,7010591510957118341252),(762,15385147558008749203492),(763,13208364209366676987945),(771,14765711412),(772,80273543823400),(774,77075551877505264414498868),(776,6789226065827652993064),(777,8117513257766230212660),(778,292173496529775498564542390301),(779,7932928714642596012164),(782,118210453495965),(783,136904768258100),(784,101165137174568),(785,118210453102632),(787,8486470657790193369271),(788,828750302433910824),(789,10000318596),(790,9150634525732254580777),(791,123709488152735),(792,12282159236),(793,10671546500),(794,314472437570291788827159412772),(795,1148544913740849353),(796,1044949476249747601),(797,287221736372633977464543240212),(798,8412706204991989809284),(799,38387195256937462955900969),(803,17114595424),(804,37480722203628425615786028),(806,292173496603562474858977927190),(807,136904567349288),(808,262463237744553761983627837444),(810,309520675531379683284700413984),(811,31133566489225747199598633),(812,125907839983764),(816,945896811412547767347213746254),(817,1648386740299874350),(823,3984960646211910934569),(824,76775866172376164510892084),(825,1144045712428351662),(826,1121512317974118532),(827,475426708082676179631124676660),(828,1112492474402766900),(830,51343966925626357035674394081697914921),(832,7707835639821290030580068273520692),(836,968384431474770065),(840,1720444882952806462),(841,1720444882952634419),(846,118210453495943),(853,77078282130749906077515828),(857,9408956496205822722100),(861,5152306513026551402355797151621161),(868,571997215223580456966013124756),(869,8264970095323373420640),(888,14765670557),(890,1062975421308510260),(893,8782575547291691768124030245576745),(897,1013431975908974737),(898,136905708339252),(901,4237577169922017619586524747367021285474795552),(902,828750302903599237),(910,1720444884026638398),(911,614079015092353718873641615413),(912,103366442500148),(927,93092785694959711948185629),(928,67102393472023290916814995),(929,103669226418631032005124134),(930,1787965337157812228),(931,15237542063728671211558),(933,1823994134176776196),(934,3318039),(935,8377402724799867251619418779992086),(936,70427677525886399354667060),(937,103366442246196),(938,3514653),(939,3547445),(942,126035128835757662777286697),(945,936836143399403655),(946,3318043),(947,3416349),(948,262470492037476332793191841836),(949,3547421),(950,3383583),(953,3547423),(955,4686022490505305563183),(957,1040449725517078711),(958,38388006895661207953637405),(959,74356022284786945529905204),(962,3449129),(963,3481897),(964,309520675531379683284700364822),(965,1107986124520022068),(966,126035017979635242799374362),(967,1783483730447679532),(968,1819512527466643500),(969,1842030525603495980),(970,11363757335096324431892),(973,1044961022799355956),(977,15101288500),(979,3137847),(982,3547447),(983,11806208975237504294929),(984,14942340130748496445506),(985,950360687451996212),(986,12282265652),(991,3547457),(992,101164264759348),(993,3252569),(994,3318085),(995,609136020496080754006671147156),(996,3318105),(998,2535563671855190644012429787316228),(999,842263300809064500),(1000,373893557574219460328368259104),(1003,3383639),(1005,314474552489409746191140593681),(1009,1013423726283423879),(1010,614076294640225619794312962101),(1016,3514721),(1020,3416421),(1021,3449189),(1022,135254360244371),(1024,31133566412661804285370376),(1026,3449191),(1027,3481959),(1030,138555176222816),(1031,7932946729590055813172),(1033,123708817088564),(1035,101165808402565),(1036,124826092412252981700476978),(1037,38388006850631808145678353),(1038,1008886589873487968),(1039,968376734893375635),(1040,127008962355252),(1041,6789122476434186813456),(1042,69822587354720235020370070),(1044,120960373202996),(1045,124825428261902436262141993),(1049,1121496923267915912),(1053,14765711517),(1058,215421213909605466986906886161),(1059,314474552489441279634735104029),(1063,7221300425026880611667086758289449),(1064,140202431144086),(1067,9150575962989415014534),(1070,1135030266232430748),(1072,118210789040263),(1073,127008694149255),(1074,2576175535806817837663254319800352),(1075,15369732229),(1078,11806353092076257116189),(1079,1134992872366907445),(1085,1035945575865442455),(1091,14905469169393964777511),(1094,125909316911319),(1101,1126021967331451037),(1113,419250309122047034703644909542538930888724),(1114,11806208975238309601309),(1115,945824647734861876),(1120,11437373174605322534943),(1124,1108003719927357575),(1129,14020097521897922011165),(1130,125909182554260),(1142,14905541226988472623148),(1146,8080520668986331078804),(1150,115758484614792717451845673),(1151,1148554259388358860),(1153,127008023134343),(1154,8080394567646874599564),(1155,950370033166598281),(1158,905324690909945991),(1159,123708817088660),(1162,2109620683221846651329439890481184),(1169,14765072517),(1173,140202162643145),(1174,136354073264332),(1181,125908846616709),(1188,136351724003460),(1191,37782658519626953905217568),(1192,136904567349431),(1193,77075810226508334890238102),(1197,136349240836228),(1198,9076622340863509913639),(1199,1144014365272825887),(1206,96718751479049957876768785),(1213,127008492937366),(1230,14647106643980540108804),(1237,7416370328338242347144),(1243,11806208974138932191261),(1244,76473782579684604398510133),(1245,14093884498194169839678),(1246,14093884498192089145375),(1247,905311496569012357),(1249,1148536116574019782),(1250,3383607),(1251,14093884498192760234015),(1252,3416445),(1254,1071984270166614182),(1255,123155302629472),(1256,2576106208444534829790038247866390),(1257,1116968033194614833),(1259,16846127252),(1260,11437373172956055117855),(1261,1148539965200285846),(1262,140202162667679),(1263,3383679),(1264,3137917),(1266,101165808459912),(1270,4422035766125953499335997233741966),(1271,12415664168),(1272,1013411083510341768),(1273,108203214782563847118823494),(1275,11843372712352948125756),(1276,314474552489432272435614580767),(1278,12415565864),(1279,1013397337400311944),(1280,64987179143083960426365063),(1284,250093206785087918140614320157),(1285,15827743316089871400992),(1286,1040449725517078678),(1287,1108009217821393055),(1289,14093884496543291547703),(1290,2576153250165031468994611160285204),(1294,1040455223679312073),(1297,549700692145365843257385468049),(1298,11363464595622852853780),(1300,93091014645392451370721300),(1301,16644218932),(1304,7933005284632488460420),(1305,9076626847213796114495),(1306,14765711508),(1308,1144037465621373086),(1309,139654620700759),(1310,1121518367771648162),(1311,16979828883),(1312,1040449725382860936),(1314,1044947826982305928),(1315,860288146155643045),(1316,3416373),(1317,292173496529775496914805170198),(1318,1135012671898640540),(1319,905329640322810001),(1322,631425590627289396237514752148),(1323,37782916774043986040168465),(1324,3383655),(1325,8302034753246812422172),(1326,14093884494344469831742),(1327,950360688727212182),(1328,9335052421375286984858),(1329,57429880105953286979477646),(1330,14765596805),(1331,123157718237224),(1332,314474553190408538990575878175),(1333,1135037413527888044),(1334,11437553318590417354790),(1335,8080498149338322731155),(1336,11806353092076122742801),(1337,1400655222401368096),(1339,309521886338902304169849667620),(1340,309521886338902304169849552916),(1343,37783433390982034291671069),(1345,112713432014996),(1348,905310946343420049),(1349,127557107785864),(1350,106115154313363),(1352,304568915374238164934017155094),(1353,2576175539735826751410799137669158),(1354,38385793119740276106379296),(1356,37783433305389451108974621),(1357,38387896201690914952200230),(1359,515044718053547153251739172996),(1360,11363716799950899028004),(1364,11437553318590417379366),(1370,38388006895662307465281567),(1372,1108007568822427798),(1375,287221736446443471758726266900),(1379,93696104915636158239940630),(1380,14093884498193632993367),(1381,113810326331526),(1383,1396163716931960851),(1385,14765301893),(1389,140202430685341),(1390,1139538264443338916),(1393,11437553330685045162015),(1395,89464237222577361335427080),(1396,1720444882952609847),(1406,127008962281581),(1407,15790975927630359339028),(1412,14905446623357811671084),(1413,123709488029855),(1414,905324690909929605),(1420,135254830145686),(1421,936835043887792261),(1423,136904768676024),(1424,64987179291709346206105745),(1427,7084252354570109820981),(1431,1445689568937689110),(1432,19647332212727234408218646),(1434,14429691997),(1435,8302025743298712887456),(1437,314474553264218049226603929629),(1438,14430011540),(1440,14093884498192089227295),(1445,1144019871287582878),(1447,13171538285660035973180),(1450,9150584977888808198276),(1451,314470321470415540720478142508),(1452,1044958822098567304),(1454,9076870068535266394247),(1457,139103322128532),(1470,314474553190408551085539557407),(1472,101165808402579),(1473,107598678076773038438522948),(1475,963870386419851397),(1479,66497856797758229383905413),(1481,14020097521899197399100),(1483,8523427206779433664659),(1484,1108009218089869462),(1485,14093983877),(1486,314474552120375782775898505247),(1487,1121496923267915924),(1488,14093884498194169970750),(1490,9298194926832661831741),(1491,9297978755151536250903),(1493,11843278096073809510436),(1495,136354073288905),(1496,7932901679850289528979),(1501,13134545706772720951337),(1504,1148536116574019785),(1505,139102315454665),(1507,1117015317564457119),(1508,9335169512215611367583),(1512,62871559003799854209179781),(1513,1607818055877165076),(1515,8781663611061588770958),(1517,1144037465621446861),(1518,1044949476249239685),(1519,1117014218254172317),(1520,9150553446643297149060),(1522,940931148534693700615275003949),(1524,108312969494662),(1525,11806479192865621934111),(1526,1148544912062988454),(1527,1148555359436914878),(1529,11806479192864413949969),(1530,7932955736241568268447),(1532,4095636594410358423596),(1537,968389382095954055),(1538,1148554258851373191),(1539,101165808377992),(1540,49186425787276915460773513362661474312),(1541,101165808287877),(1542,15237582613718174720022),(1544,11843381719552337100862),(1545,1026936177184374916),(1546,59847953106111429574983815),(1549,8412697197792869286036),(1550,2941239),(1552,8228216242957416915008),(1554,108202698242201285109932073),(1555,11437445230550093045801),(1556,136353804632183),(1558,9076766473647598149791),(1560,1044949476249747589),(1561,38386973832963681350451231),(1562,255035295425001063863829135382),(1563,8449613206687204286623),(1564,9408695262138332397718),(1566,12987449133546267705376),(1567,14093884498194169970782),(1568,7674633752569565028492),(1570,11437445232199360462895),(1571,14020088509750731038780),(1572,108203214755541699263078479),(1573,7674638256168252850309),(1574,122060220809399),(1575,127008492937414),(1577,14020088513050138124341),(1579,106389051217826614702506001),(1583,1035941177416278153),(1587,869295344135094420),(1588,14610298723676822274079),(1591,118209849327763),(1592,968375087236694163),(1594,1108005919286091926),(1595,74357424376962982666748038),(1599,101165741252743),(1601,101165808386183),(1606,129757876101284),(1608,14093884498192559169598),(1609,135254360244374),(1613,136903627710648),(1614,14765711556),(1617,14765670533),(1621,14899929271),(1623,1108012517094449353),(1624,17114521759),(1625,1013431976714690720),(1629,88512699531280),(1631,136354543149262),(1635,828750303037915283),(1636,107598678045244540498288645),(1637,1108003719927685270),(1639,14094540948),(1640,38387896201687066527186975),(1641,1148544913002610895),(1642,292173496603584993957834391574),(1643,8301967182756440096913),(1644,309520675531348156986790510623),(1645,14093884498192558989367),(1647,1108007568553951367),(1649,11806353092075787255839),(1655,125908510998661),(1657,115457101809195093984813111),(1659,11363757332347545362452),(1660,108314244595845),(1661,118209849221256),(1663,139102650998985),(1664,16980263069),(1665,16980304029),(1672,8597146621932096512134),(1674,314474553190408538990576066592),(1683,1135025313731870844),(1684,11437661434119002185778),(1689,11806479192865823432736),(1691,8523251547150365376678),(1692,968375087236645000),(1696,314474552304843223513463783446),(1700,136904097587350),(1702,14905446628856175190060),(1704,1013406682913554568),(1706,15975411822828426936342),(1713,107598678076772488547999780),(1717,107598678058758090038738980),(1718,136350113390724),(1721,1013411083510341780),(1725,1117016417478754461),(1726,1117016417612955807),(1727,1044962118283944007),(1728,124825944730198056974729238),(1733,125907840344228),(1736,1035927981732978822),(1739,1117016417277452492),(1740,2576175539736011340463570250334263),(1741,15348154995619142377510),(1742,11437373174605322559519),(1743,126456051982423),(1745,17614319690372888063741565640496234533),(1746,16980574272),(1747,62569327548896197049720968),(1748,864778549764063296),(1750,127007486189734),(1751,1116979574845399063),(1752,1117018058960478249),(1753,136352931922057),(1755,8781695141206782714022),(1757,15638257736),(1758,38386863053417298511839264),(1761,11363649245956488470569),(1763,13758783636),(1764,314471831225602389870454898708),(1765,1116972981668618372),(1766,6789117977786657570870),(1768,1029997548557217048855180664870),(1769,14130597807717649653791),(1770,1044949476249747591),(1774,139104865722574),(1775,14905446628856040898589),(1776,1026935627428962436),(1778,15235514516),(1779,89464347903048400192700433),(1780,125908712800453),(1782,1802387),(1785,93997782959210404992327709),(1787,11806208965891655467037),(1789,8117472705028484751508),(1790,1139521217516265629),(1791,1387190602873348132),(1793,1044949476249731217),(1797,968374535534575763),(1798,14093884489946221633567),(1799,66497709304871531907711108),(1801,8781690632659889864870),(1803,15237582609869884022815),(1805,2072640),(1806,900825485100638272),(1807,136352864411735),(1808,136354475868247),(1809,628943061603883831368224251945),(1810,287231407963689860433635999773),(1815,9408807866424211587205),(1817,110513267851397),(1818,135254830145734),(1823,8486484173537817460935),(1826,628947897159989211547749826710),(1827,8032775075259130361906439567818796),(1832,4685909879623765975069),(1833,4686035998006323879967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732016 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c124c72f1319 0x302c2f7404b9316 0xb26124898a8537 0xe3663f81c30d95) (w 0x272411b80e90d01 0x85c1618082879b 0xf343dc8dd107de 0x1b341db89750392)) (q (w 0x1b8c48d86a50d4e 0x263c373846708c2 0x12c0948a670c8e 0x262c00589850b8a) (w 0x187a28bc2c90d6a 0x1474648453b840e 0xba43d288370ba6 0xedc0e4853b046e))) (q (q (w 0x25d448d86a50d4e 0x260c32784610dc6 0x263c37384670a2e 0xb240948a670c8e) (w 0x11844c542379316 0xef41c688948a2f 0x1ee46f383f110aa 0xc0c3ce8a490f0e)) (q (w 0x4f409f80cd034a 0xe04323898f0096 0x8dc0fa82c908ce 0x2d041a78836871b) (w 0x44c0858975112a 0xd2c11b898f071a 0x145c30c89830702 0x191c233898b0592)))) (q (q (q (w 0xe343128966871b 0x25d21c6c98b0a2e 0x1dfc44a8113036a 0x22fc074878b0392) (w 0x441f58647131e 0xd2c1c682f308ce 0xe36164898b0d9e 0x5040798b2f05a1)) (q (w 0xedc43a80ef027a 0x8742338647131e 0x2c4c2838d1236 0xb464c5819f046e) (w 0x3cc0d28a73063d 0xe1c074813d0282 0xedc164819f05a2 0x8742338647131e))) (q (q (w 0x2c4c2838d1236 0x7aa168c2371316 0x1edc6298be5092a 0x2714418883f188e) (w 0x5c37d8a9b1526 0xe0435b82e9184e 0x87422c865f05a2 0x8dc1c6891b076e)) (q (w 0x252c02582c90dce 0x261435e8467130e 0x191c4c7898b0016 0x7ae16e84608097) (w 0x8de07282050529 0x3a43da8675095d 0xd044ba418b8316 0x72444a829115a6))))) (q (q (q (q (w 0x22fc3c587b50316 0x1b3c2338647131e 0x31da0c5c2f31316 0x10464942d189f6) (w 0x2c27d85b7071b 0x9401045178d9a 0x964e78b3c8043 0x9201ec03d0719)) (q (w 0x45c2358c9308c6 0x84366803d103a 0x30c20d40258096 0x13ec59e8c9d092e) (w 0x118c64940c38d9a 0x30c19d86cd08d6 0x8401e881d004a 0x12c32388bf0d9a))) (q (q (w 0x30e18a8670804b 0x12fc17b820703fd 0x944c5411793fa 0xccc15b823e804b) (w 0xbec08c8c71056f 0x271434683208677 0x93c3c18781079a 0x1a9435381c903da)) (q (w 0xc86382819f0c3e 0x314c5f2849509c9 0x271441885370f6e 0x309c37d8a931536) (w 0xc8435b838105d2 0x87422c865d0c32 0x144233894b076e 0x263c37386bf0096)))) (q (q (q (w 0x26144b386010c8e 0x260c015898b0016 0x1182190c02512ea 0x262c190891b0c32) (w 0x9264c582491306 0xcd2190c72f1315 0x207408282fb056e 0x1b3c005806100da)) (q (w 0x273c5cf42b78696 0x215444a805b0386 0x1e0c41b8de71682 0x62c1c081f5069e) (w 0x26142ff82b712ce 0x25d4025800b0696 0x119c323898f004a 0x924190898d0d6a))) (q (q (w 0x30343c0418b9316 0x2004128851b0a3e 0x12fa15bc21d0bfe 0x16c4b3881d04e6) (w 0xb3442a807300ca 0x262c0058985056e 0x172c0c5891b076e 0x119c323898f0492)) (q (w 0x944ba804b00a2 0x62c038804a8317 0x20744e782768493 0x12c02f807700d6) (w 0xade2e582738316 0x5540d28cc70945 0x273c29d86a305d2 0x388453382dd0dc6)))))) (q (q (q (q (q (w 0x17c03b806b103a 0x12c37382b71306 0x9240c5802512ea 0x119c323898f076e) (w 0x7ac71041558592 0x55448d807704e6 0x12c01289750316 0x5560358140804b)) (q (w 0x62e1358d9104cd 0xcbc19a8a470105 0xcbc114828283d7 0x9264a983dd05f2) (w 0x4140ea80790279 0x7561a28023151a 0x9ce11885390105 0x99a15bc35f0dc5))) (q (q (w 0x8bc03181eb83d6 0x19e03382d88593 0xb661dd865f1741 0x27cc61f82ab04fd) (w 0x1af42e28b570e32 0x7e42e8427f8dce 0x19145a786b70c8a 0x74a155c6b70712)) (q (w 0xc860318411045e 0x8ce20886650465 0xfc141817304d5 0x4c011403f8456) (w 0x18aa004c009001e 0xfc13140139206 0x8ae26d8008807f 0x2a341a285dd0c21)))) (q (q (q (w 0x1ac011435f83b2 0xbec1e6c05f071b 0x8bc090846487bb 0x103400441218582) (w 0xfc1c6826a8583 0x3bc07087cf05a6 0x81c4fe83670a56 0x3861a38d38807f)) (q (w 0x221c6c1cd0e19 0x106e227810d10a2 0x2ca0b9c1730b19 0x1340c540b3839e) (w 0x38bc0f1404d84ce 0x8cc29c807703ce 0x1ab42208665090e 0x163c139418b8c6e))) (q (q (w 0x34dc08283d7079a 0x8c44e6834708ea 0x220f1c6650a72 0x40c1e6426789ce) (w 0x1bc20941038282 0x8b4041406380c6 0x8fa037c53905a6 0x3043928c390576)) (q (w 0x2e3c14940c18d62 0x30429340eb81d6 0x30608986d3189a 0x29da116c8170be5) (w 0x194160423f8702 0xe0437d4007800e 0x1c4413e880e84e7 0x189a13ec60701d2))))) (q (q (q (q (w 0x158c00442bb868e 0xf5e07380228583 0x44c15d8231065d 0x72c20642bb868e) (w 0x13ec0748cce881b 0xe041bf84328827 0x104403b8a8a8867 0x11961c08b2688c7)) (q (w 0x124443581ab1115 0x11ae208846e88cf 0x8c41008c710799 0x14ac10a44758a72) (w 0x125626f8008890f 0xbfe0e682ff0809 0x10165ab8e0d0ed1 0x38223ac3ed08e9))) (q (q (w 0xa1c49282bb0326 0x2f1c21689950d72 0x14ac0f68adc8577 0x1ae45248995144a) (w 0x24942d782870f72 0xaec66f8b550d46 0xdfc06c83cd0046 0x394444e84fb036e)) (q (w 0x143428582bb819a 0x1c9c4d984fb1946 0x3145f0449790fa 0x125c67f8ca3178e) (w 0x1c9c4d98e51113a 0x3161f684fb10fa 0x312009c4fb0025 0xa1a062cd030aa2)))) (q (q (q (w 0x9ee1bf85af04f6 0x130a062c72f0189 0x18ec1da86c501a6 0x34e35b838105d2) (w 0xd1c123839d10c1 0xa1e4cf80d3124a 0xe7627d86f110f9 0x153c42b8a831259)) (q (w 0xfb427d8c051782 0x156c2a8839c892f 0x14fa062c0c51362 0x31606284e58252) (w 0xf5414182f90665 0x127c49642f987da 0x2f4c5dd43118622 0x38c43c433383ea))) (q (q (w 0x14de07188768a37 0x217a29dc5a3186d 0x17a4729853b01c6 0x146c19985370e52) (w 0x327451a8419019a 0xfb40058381147a 0x34e0d880d28a37 0x15442ad851b0739)) (q (w 0xc444ca451b818a 0x87454a45378c06 0x313449282e90a7f 0x26cc728889d0a76) (w 0x26540db84fb0e4e 0x21f41bf84190666 0x4c4cf89b11a06 0x1434651850b019a))))))) (q (q (q (q (q (q (w 0x146c062855109f6 0x163639789a08b0f 0x168e2c3800b0a36 0x2c7a159c2b30479) (w 0x186429d815f82be 0x1cbc4cb8a3d193a 0x33419945b787da 0x21bc64e8a350832)) (q (w 0x154459a85b70e5e 0x168c2c3851b018a 0x146e60883f0818b 0x14ec30c872f02bd) (w 0x2c4c283331306 0x33427284190866 0xfb451e8c9d146a 0xef428d415f8e6e))) (q (q (w 0x154459a815e8867 0x1a8422f415f818a 0x2cdc13385011732 0x165c317810d0b82) (w 0xd1c30b4267839e 0x14061a38113102e 0x262a2c3c1d70c51 0x3140af85a38e66)) (q (w 0x1c7425987cc8b6f 0x1db44ef8189006e 0x33c06881630f6e 0x6a41de8a15116a) (w 0x262c2bb8597113a 0x1adc1bf89a5018a 0x21f42db89b10aba 0x216201bc15f166a)))) (q (q (q (w 0x6940d985c109e6 0xdc65589250b9e 0x3144c589a50aa2 0x2cd443e85b71362) (w 0x1cac4d9403782be 0x57c4c5803702c7 0xf9c05a4037818a 0x1040e940b5890a)) (q (w 0x1ac1ac4041845e 0x14a42a5892c80d7 0x386c4d840c59996 0xe720c4c03702bf) (w 0x15444c581890ab6 0x74e39d893c8313 0x11e20c4c189006e 0x62439c89330ab6))) (q (q (w 0x20ec435439d806e 0x1ce401b8551073a 0xde0c487370312 0x6262b885650011) (w 0xe761bc83890f1d 0x24ac2a785710011 0x2d5224bc3ed092e 0x13ec23b8a390812)) (q (w 0xe0435b8d1488ef 0x153e26585ba8967 0x300c61684090045 0x165e27d86db022a) (w 0x102442b8e0b0045 0x2c6466580c504ca 0x13ec60184770db6 0x102663a8008818b))))) (q (q (q (q (w 0xe4a141c3ed0505 0xfb423e439387da 0x11f61f6854288ef 0x184a2a1c3ed0c19) (w 0xfb415e45b787da 0xf561f683d4857b 0x7422e6c3ed1445 0xfb46fe41d187da)) (q (w 0x17761f68dfa8ba3 0x383a2f4c3ed1049 0xfb41b645ed87da 0x17be1f68b9686db) (w 0x1e2a2f8c3ed120d 0xfb456545f387da 0x182e1f68a3c8bfb 0x2c8216bc3ed05ad))) (q (q (w 0xfb40df460d87da 0x14261f68508837f 0xcc220fc3ed083d 0xfb4518433187da) (w 0x109e1f684268c23 0x7f21aec3ed06b9 0xfb401f41fd87da 0x78e1f681e2807f)) (q (w 0x7ca100c3ed0401 0xfb42c741f387da 0x9261f682488b1f 0x4a1f6c5ef0045) (w 0xf32009cc1b1946 0xf4c1aa861381b2 0x7841ac4617821a 0x1b4c27d82d108f6)))) (q (q (q (w 0x8360d5820c83c3 0x8a314c0e719dd 0x13ec3118cfb0656 0x16842d4462b80ee) (w 0x277435480c08b43 0x1e3a060c5a507be 0x116c2dd43df8f86 0x874668869507c2)) (q (w 0x1eac3f885850c02 0x185a1f0c3c5184e 0x217462f45a993de 0x333c286813917c2) (w 0x33dc4ca80cd0c52 0x4340e285a9002e 0x1d5c4ef89c7113a 0xe2c4698831104e))) (q (q (w 0x13ec70d89b10d6e 0x24944c5893d10fa 0x188c0f04617933e 0x185c4d98727127a) (w 0x3340f481248c47 0x784269803d001a 0x267c36280370c52 0xe2c23d84fb0da6)) (q (w 0x22740d587271362 0x3643e898b1962 0x10dc56380f31925 0x344ca841d1be6) (w 0x26c41c58623043a 0x24f44b7887d0e4e 0x1b4c492899f0d8a 0x2272006c6171366)))))) (q (q (q (q (q (w 0x209c4ef89c70b52 0x26cc70d89b111a6 0x262c49e887d0e5a 0x13ec6ee8012824b) (w 0xc4431483ec8027 0x134a0d5c4fb1206 0x1df419641e1819a 0x21f40d5899503ea)) (q (w 0x386c4d882e91316 0x24f4492800d024a 0x49634e8246801b 0x7a61738a330d25) (w 0xd5409e82651245 0x7a418580cd03aa 0x20c4413875713be 0xd144c589b311a6))) (q (q (w 0x1b6c27d8ccb0d3a 0xe2c65585770226 0x7d439a89b10e5a 0x21f40d589950d72) (w 0x341a2812508ea 0x3649e873b127a 0x15dc0f6888d15b9 0x29240db827b0606)) (q (w 0x4961bf85af0f72 0xba406780d10001 0x265429581248003 0x27145248001008a) (w 0x1edc3dc82230442 0x39441db85af152a 0x269428a87271366 0x1b14174837f12b2)))) (q (q (q (w 0x1942022c87d036e 0x1ee406886eb051a 0x29fc07c80f50442 0x292c30a89b70c76) (w 0x26cc658889d076a 0x269401b86b70b9e 0x1b14174837f12b2 0x14fc4d94125836e)) (q (w 0x4944d88727008a 0x21f40db82e906fe 0x1e52092c00d008b 0x88c3d687570002) (w 0x2e4c54981a91062 0xba41bf83b70b9e 0x26c40b186b70d8a 0x269401b85150e66))) (q (q (w 0x262c006887d12b2 0x2652000c99f024a 0xaec44e853b0666 0x142c72880cd0832) (w 0x1c9c1e889b30a1a 0x13ec43e800d06fe 0x70c4f641258006 0x31d41d5885917ea)) (q (w 0x211c44e8b3b09a2 0x6dc4b78e510d7a 0x11c464800d10fa 0x4944d885771926) (w 0x1b6c08984fb1996 0x449282471956 0x2dc12441d5933e 0x2de089834701c2))))) (q (q (q (q (w 0x16ec6fb84c9028d 0x1fc43dc83b902d2 0x2bfc0b380c70eaa 0x784070c1b706fe) (w 0x23fc44e8489016e 0x7544d98cb108f6 0x11c2bb81251362 0x32ac6498ccb007a)) (q (w 0x269401b84fb048e 0xfac4b7887d12b2 0x44c36d899f001a 0xf64c58001124a) (w 0x29a44d940478e66 0xdc5858595113a 0x11c4d886b70226 0xd1c2c388590366))) (q (q (w 0x44c43e800d06fe 0x11e01e8001124a 0x6ac17e8c750025 0x2a5444e8217021a) (w 0xba436b89b3030e 0x6dc01e837f0e4e 0x496006887d1316 0x1a3c66a80f314a9)) (q (w 0xed431d8a7f019a 0xdfc65884fb113a 0x173c4d986b705d2 0x262c0db89a51362) (w 0x496006812510fa 0x24940b3c34708e9 0x75601e8539024a 0x26cc65889b71139)))) (q (q (q (w 0x370c52487b90b5e 0xdfc0928605132a 0x75401e898b10fa 0x12e40094125801a) (w 0x32ac0d58c9318ea 0xdfc4d98187113a 0x1b5c4c5887d001a 0x4944928113007a)) (q (w 0x117442740138e4e 0x31d42dd89950a6e 0x1fec3f882bf0356 0x20b4417889d0eae) (w 0xdc5c981871062 0x21f40db837f12de 0x44c0ea803d0dae 0x262c0068125124a))) (q (q (w 0x78600989b10d6e 0x2fac6e3895d0a91 0x33406780d107e2 0x1d7407087b90f06) (w 0x15dc47f89950912 0x32c465581ab113a 0x25bc4d28959006e 0x1b5c43e81b706fe)) (q (w 0x249408981d5007a 0x3400989b1024a 0x4e0f089b31316 0x283c4d884bb1139) (w 0x21f44d284fb0e66 0x59c49286d7001a 0x4c023872b1366 0xef435b85ea807b)))))))) (q (q (q (q (q (q (q (w 0x22744d989b10352 0xdc58585950e66 0x34009887d06fe 0x4023c9250226) (w 0x38639980128003 0x3401e80bd008d 0x3844d880010bc2 0x18ac000c01302c6)) (q (w 0x1002006c93d13de 0x26c41c586b7002e 0x443e89251b4a 0x4e4d9800d133e) (w 0x1a74719833b12b5 0x4c1a286db0226 0x1cb4006893d0002 0xb6c343400d927a))) (q (q (w 0x8a417c86730ca6 0x104403b83470402 0x4e36d844f021a 0x1d743f387b90481) (w 0x2f244ca85311362 0x269401b85150056 0x22740db800108ae 0xf643e837f030e)) (q (w 0xd0c6c5806d0d75 0xf400940478c36 0x1b6c63a8baf125a 0x4342278045124a) (w 0x44d98187113a 0x4e43e837f133e 0x954271842512b5 0x1b4c2d2852d0836)))) (q (q (q (w 0x24b201ec0770822 0x168442880a7016e 0x11449281130402 0x115c2088077007a) (w 0x4c1f5899f0002 0x1f8201ec98b001a 0x1ee429888b5075e 0x26c40fa85f5129e)) (q (w 0x14540158727132a 0x422b89a5006e 0x227443e81b706fe 0xf402289250182) (w 0x262c4cf800d0026 0x2ebc2f88a40801b 0x1b5c0868c75141a 0xcac4ad401383be))) (q (q (w 0x340ef812709f6 0x1ab4657400d8002 0x44c3bd8e45007b 0x79a022c4410dae) (w 0x2fb405186ad175e 0xb5400640a38a8a 0x3541e640018002 0xe32006c13f0276)) (q (w 0x340838359079a 0x371c47f8caa814f 0x26c40698287124a 0x40ae8d0301c6) (w 0x2de0d886d3133e 0x27bc00081cd014d 0x7441a840a7927a 0x10d403c84851c7e))))) (q (q (q (q (w 0x24b45e38b9b0896 0x20ec09c85650ae2 0x2ad444e810d06aa 0x340c07184fb1362) (w 0x1874492821d039a 0x249405382e9133e 0xcb449e80010c3a 0x52c1ca40c1927a)) (q (w 0x1f941e6805f178e 0x20ec28081390ae2 0x394c44e81bb021a 0x468180e31362) (w 0x1b6c3e3405f87d6 0x227449281bb021a 0x13ec4d88e530a1e 0x267c0008d0301c6))) (q (q (w 0x17e06089b300be 0x17c65880b71139 0x106448a40b78182 0x21642898995059a) (w 0x23fc0e585710cb2 0x24940898cab0f8e 0x22741c080d30362 0x38c27d8cb11362)) (q (w 0x304000815d0e4e 0x2dc300805f0da6 0x17e4c5896f133e 0x405bcd031361) (w 0x34e07180008183 0x26540fa85ff09b9 0x2943578bc70abe 0x256c028814b1762)))) (q (q (q (w 0x34c54485670272 0x2274086844f137e 0x262c4d980c1156a 0x249410e82e9039a) (w 0x29c000893d0c3a 0x424b899f00be 0x29145f040a580be 0x1c7c4df80d50c22)) (q (w 0x30600081bb021a 0x34e26b843b0b59 0x35607c80f50e89 0x30444e8e53016d) (w 0x104403b80010886 0x3864c589b307d6 0x3544e4828d1c8d 0x2afc00d82210f72))) (q (q (w 0x130c32a87891a66 0x1c9c4d883810d6e 0x22740d880e1076a 0x249417486c50182) (w 0xdc20880770886 0x262c00089a512b2 0x2c34308401b87d6 0x13c40e58c0708da)) (q (w 0x265442c861b00e6 0x201c3db803512da 0x271452487f90f0e 0x91453687a50f52) (w 0x418e82e9043a 0x165c00040c187d6 0x6c4d980c1124a 0x267c4c5805f014a)))))) (q (q (q (q (q (w 0x297462b840481ab 0x1ef432e89df0fe2 0xb343d7848d0f6e 0xef42c281b10d7a) (w 0x44c06a80c481c3 0x44d980c1124a 0x267c02f801b1316 0x87466c401b814a)) (q (w 0x125c00d40a58d8a 0x200dc00100be 0x1c4040835908a2 0xdc25981ad10b2) (w 0x26c40538501124a 0x17e00081cf0e66 0x6c040c56b1075 0x17c4d9401b8002))) (q (q (w 0x29e2c289d080bf 0x2f7a060cd030001 0x31d427d883b1996 0x43400d80010dae) (w 0x332c1328528818b 0x1eb419180f30a1a 0x271c1e286c1107e 0x13ec39682e91366)) (q (w 0x26c430e892501c6 0x1b5c000893d0182 0x31444e898b0036 0x356669825a8183) (w 0x6ac4d88e531366 0x30468180e309f6 0x44c580c5113a 0x111c6bd40c18036)))) (q (q (q (w 0x6c00082670c5e 0x2274395805e818b 0x8ea02fc0c1018a 0x11245eb8e130572) (w 0xac433384470b26 0x30402f883b1af6 0x391202fc01b0002 0x20fc6d687ad1a52)) (q (w 0x1b5c55a89c7042e 0x2dc1e286c10882 0x26cc022892505d2 0x6c009889d0002) (w 0x28a000c98b00be 0x256a009c60f0882 0x450e8863010a 0x77c220860f0026))) (q (q (w 0x29a000c01b00be 0x5dc23b401b878a 0x9cc4188b92808b 0x17e1db86c10702) (w 0x292042c37f0b5d 0x1bac01d40a38362 0x90c13540a59006 0xb5449940a784c6)) (q (w 0x119433e8306816f 0xba4397893f0d6e 0x189a060c00b126e 0x3161a588330326) (w 0x33407180c11222 0x145c6108437199e 0x1b3427d8d491926 0x24dc49784e50c02))))) (q (q (q (q (w 0x30608687390016 0xba410e8ab508f1 0x18f207ac00b126e 0x332c0018a3904ca) (w 0x2c27d82471956 0x3e64a881130d9a 0x30444580f51222 0x16d439c894109ca)) (q (w 0x21fc0db827a8183 0x1d8a083c9b5124e 0x6dc0b684eb00f6 0x19f203dc8691096) (w 0x1e544d189730c02 0x1d54538807b09d2 0x1adc1058aff0f72 0x1cbc062886f020e))) (q (q (w 0x3c66780cd01c6 0x145c6658577086e 0x13ec6a48c9305a2 0x139406086cd0016) (w 0x2682007c4f9021a 0x2f648f807b817a 0x227c4b881b107c1 0x394c49340c58a1e)) (q (w 0x2f605e80c51112 0x26d449480a31141 0x1cbc07c80bd1346 0x139406085b50016) (w 0x1cdc012400f801e 0x3e394800f017b 0x1b3400781dd056d 0x20242bd8a0a8183)))) (q (q (q (w 0xec3c880af0162 0xa3c1bc82cf049e 0x7d42ff80170c7e 0x242448047126a) (w 0xff4445844f09f2 0xba407a821d0eee 0x2c49b80c1080e 0x250437386b71272)) (q (w 0x244400784830e72 0x2be00780c90e72 0x11bc306842b1a4d 0x21fc03984f10c72) (w 0x25b4042899710b6 0x1e1c40387b7006a 0x1ea44e28a490ff2 0x26d410e8aa90f4a))) (q (q (w 0x29411f40b19342 0x266432281f50eba 0x13e400480471c46 0x268c05188a1089e) (w 0x2c435b838100be 0x1894397800b05d2 0x28e06080af001e 0x247434481f51bfd)) (q (w 0x2453880471096 0x113c27c87bf0eae 0xe0438388891062 0x249c3738e530d6e) (w 0x32405780a31252 0x3c397800b0182 0x28e39c80b6808f 0x11c03b87370095))))))) (q (q (q (q (q (q (w 0x1adc02f404b801e 0x17c16a898e80bf 0x11c051872f101a 0x246a025c04b001e) (w 0x11c064804b05aa 0xdc0008729001e 0x3e6be81328003 0x224141403780ba)) (q (w 0x129434386670cd2 0x5f40bf8baf029a 0xac22b8dbb11ea 0x1bf414e831a808f) (w 0x12e44d890511ea 0x35b2027c43f009d 0x7141e9814101ce 0x85c6bf852080bb))) (q (q (w 0x277c19486910e3a 0x25f2044c9c50fae 0x28e00085b51c42 0x17b2052c02b1c41) (w 0x1154214885d0bfa 0x11bc49281f30082 0x131c1e2802b0b5a 0x16d443e820d1676)) (q (w 0x160420880770e02 0x44be8a3b1366 0x1040e689e48083 0x28c03b805d113a) (w 0x57c49e89ef0e5a 0x2be2f2887c8083 0x73458689490bc9 0x38c18240b190fa)))) (q (q (q (w 0x1df443e83ff0732 0xba40e2872d1366 0xcb205bc345124a 0x36b405b889d138e) (w 0x27144ef8325042e 0x370c32b8797133e 0xd144928c2905d2 0x25f4015899503ea)) (q (w 0x256a05bc0a30002 0x47c0368d6d1702 0x14f2060c1c500ba 0x312413f814709ee) (w 0xf1c1e08a5913be 0x2cec2458827105e 0x16042ad820d11a6 0x2c437385c50556))) (q (q (w 0x25642ff8657124a 0x22740158995134a 0x25f44d98a3b0182 0x2243cb40c58002) (w 0x2261748dc3078a 0x17a44a4806d17b9 0x30fc2558bf9050a 0x209c1e383c113be)) (q (w 0x8344698b3b098e 0x25f4060889d0b02 0x2494058899f0002 0x3144cf8dbb0112) (w 0x265422b89b31476 0x30444e85810056 0x44be80a3016e 0x24f40af80410e5a))))) (q (q (q (q (w 0x256c19089248083 0x4f444e80d901fa 0x44be805d1c66 0x27bc051807701e6) (w 0x11a02ec041127a 0x265400b899f07fe 0x21f401580e3037e 0xd1449285510ab6)) (q (w 0x11e35b8701038a 0xc5c5508ae90269 0x209c3d6875713be 0x1b9c02387071062) (w 0x44be89a50afe 0xcb435b8345124a 0x249407e889d01ee 0x28c000897d068a))) (q (q (w 0x174020893d02be 0x2262ad80ae808f 0x132c267853d0979 0x16ec0c18519018a) (w 0x30442c81af113a 0x1fc44ac8a4f0bca 0x28ec61f8c91105e 0x1c1c41389df055e)) (q (w 0x1adc37380f30112 0x44be89b30afe 0x174020893d0736 0x24f439680a3008e) (w 0x12c43d383f88083 0x3640738368808f 0x2a6a02eca890342 0xbfc04183ab042e)))) (q (q (q (w 0x27bc17180770822 0xe2c43e80a306e2 0x25f42bf893d0082 0xba40af86e70002) (w 0xec60e8ac68113 0x20fc10b8d548077 0xec4cf86611b5a 0x672057c4a705d2)) (q (w 0x4e46d9814b07f6 0x23d449680af01e6 0x38c1cc80c1132a 0x28ec4d981cd0056) (w 0xdc449e800112fa 0x15fc1c5887d0146 0x11c3c988150dce 0x44be89b30112))) (q (q (w 0x57c1bc89a50712 0x374c4e340898082 0x25f4044889d078a 0x2264d9815f0002) (w 0xd145468db30535 0x7340518089124a 0x1040af838b10fa 0x10649e872d127a)) (q (w 0x277c3a588870e39 0x7e406780390dde 0x193428d87b703f6 0x214712827b1b7a) (w 0xedc17481b706fe 0x10fc6ea40398d72 0x21620884630172 0xdcc01d8caf133d)))))) (q (q (q (q (q (w 0x2141cc80b906fa 0x1ab45d7818701fa 0x149444e895b0d4a 0x38c1528d01147e) (w 0x265401c887d0ba2 0x25644d880a30056 0x15fc0208a3b134a 0x226000897d1366)) (q (w 0x1b9c6cc85b90a35 0x224057c6b70702 0x15fc0208a3b076e 0x226000897d1366) (w 0x8c419a83dd03d5 0x2c61a386d90a72 0x25c05bc0d907ad 0x152c1ab808c8183))) (q (q (w 0x25c0d0819917b6 0x70c06c80e712b6 0x1960328dca811b 0x38c04bcdb30271) (w 0x3160dd810b022a 0x24b2073c67b1ba9 0x26c41e88bc314c2 0xeac0c9818d1676)) (q (w 0x8bc027832f14be 0x4f409f80d912b6 0x28ec1a380770c42 0x44be80a30afe) (w 0x104728889d0216 0x13e04489251366 0x2994195803d1bb9 0xf636c82390046)))) (q (q (q (w 0x934249821f05d9 0x1ae42ff8bbb1ac6 0x16ea07ac7f903ea 0x92c2a8816b015a) (w 0x32c10b850d0286 0x1b6401e833909fe 0x3344d880f5133e 0x146c51488d30756)) (q (w 0x29244e487850fe2 0x1ef417386990ece 0x29c450487b90f76 0x115c2bf8a3b059a) (w 0x2274085837f036e 0x22449289b31ca2 0x265402781f50082 0x28c000897d0056))) (q (q (w 0x28541d5808c807b 0x21640398a89019a 0x394444e810b007a 0x16d40ae81b706fe) (w 0x24944d9857f0082 0xac4ca86b90112 0xf6051800112fa 0x26e421f8baf01cd)) (q (w 0x14944eb80b912b6 0x15cc6808a3f054a 0x227472981871362 0x21f4062839901c6) (w 0x22449280a3007a 0x7a01ec0411366 0x1bac53f401f89be 0x13e3d887691a9a))))) (q (q (q (q (w 0xc1c0b580cf0291 0xd3441887570ed6 0x3534321807d0eca 0xdfc35c82e9009e) (w 0xc02027c3b30ab6 0x13c03ec28d0596 0x35b2027c55b05d2 0x1740c78e030052)) (q (w 0x21640e182e509e2 0xbbc1d5804f00bb 0x15e42be851d0c9a 0x30a44be89a512b2) (w 0x265402089250002 0x26c403b81810056 0x104423185a70e4e 0x267a044c03d0146))) (q (q (w 0x271409b8791188a 0x7ec06686eb0e96 0x3fc3db821703f2 0x130c0638a7f01ee) (w 0x2564326886d0caa 0x30a44be85b5134a 0x1ae449282e90002 0x21f41bf802b132a)) (q (w 0x104439389b10082 0x3602046c03d0146 0x7ec4138437133a 0x2ebc54c87070b5a) (w 0x256429a86e909ee 0xba40008c2912fa 0xac4ca86b9124a 0x156c020837f0146)))) (q (q (q (w 0xa240678510815b 0x1eb43ab820b133e 0x1be43fa87ef17de 0x129c265892d0b76) (w 0x25643c780ad009e 0x44be803d134a 0xdfc015899505d2 0x26c42ad80a308c6)) (q (w 0x24941d683b30756 0x2494174807d0082 0x1744d8855b0082 0x1c9c044808d0756) (w 0x1dc23184110b4e 0x21f40c080a3007a 0x31fc05b8140809f 0x216403981c300bb))) (q (q (w 0x13c1228a09059a 0xba402083eb10fa 0x28c0158995124a 0x10a4122846a809f) (w 0x2ebc6b6806d161a 0x38c0dd8adb0e3e 0xf402083eb009e 0x1c9c4d8404f8146)) (q (w 0xf4027889d02f6 0x104492800112fa 0x35b421484d8809f 0xe6456d871f125a) (w 0x216443e889d01c6 0x6940dc81b70362 0xf402083eb009e 0xb2405b404f8146))))))))) (q (q (q (q (q (q (q (q (w 0x104412f8949027a 0x403b81e3068e 0x28c01e804f0daa 0x4e406080ba80db) (w 0x148203ec10b0386 0x5a438581830952 0x1d5434786971062 0x28a457f8a790eae)) (q (w 0x17d43ec87b90d72 0x380a044c37f03ea 0x10a4034885d1a22 0x5aa034c4f114ca) (w 0x1c2c03f88310ed6 0xb8203fc185012a 0x13fc17d807f1292 0xcc07d80690046))) (q (q (w 0x33406780d10e8a 0x16ec3e984710112 0x22742c08c69075e 0xb0c03984f100fa) (w 0x2fcc43683f710b2 0x17d43dc876f0fde 0x6dc1bf855b129e 0x16d44d2895910fa)) (q (w 0x1ae422b800112fa 0x265403681f50082 0x1c9c4d880a30056 0x8a03fc03d009e) (w 0x10f4222892d14de 0x2246f285448113 0x17fc532899f1292 0x26543ae85530aa2)))) (q (q (q (w 0x26c41c0806d0056 0x10401e804f0e4e 0x28c03f839901c6 0x2f444a481388113) (w 0xb0c0e5807309e2 0x1ee453883f710b2 0x31444e81b10112 0x26c403f838101c6)) (q (w 0x10401e806d0e4e 0x262a01ec04f0146 0x24f4020c03d0e76 0x1b63368db6809f) (w 0x1c46a880c10fc9 0x170203fc1c705ca 0x1fc0cb809d197e 0x13cc17280711aa2))) (q (q (w 0x26cc2e781b310b2 0x71c39989b10e56 0x13c1f58925134a 0x227203fc03d1316) (w 0x44be807f0346 0x170203fc925009e 0xa46be89051b2e 0x4742b581cf01b6)) (q (w 0x89c1e6408981c6 0x262c0448d6d08a2 0x2d040b1408d807a 0x22746ce87ad107e) (w 0x21f439989b1011a 0x262c000897d00fe 0x1fe0278925007a 0xa6a046c14f0579))))) (q (q (q (q (w 0xd1c0e38d730c26 0xf41af898a812b 0x9744be40a380fe 0x20a056c96f0002) (w 0x2e741618261090e 0x44be89b31696 0x227449e807f068e 0x89437581448177)) (q (w 0x29642f185e7055a 0x7b42e2830b0f2e 0x17ec2958261132a 0x7ac14282db05ce) (w 0x2ec36a8249066a 0x8bc21c832f0756 0x2dc4cf85830066 0x188409e80b1019a))) (q (q (w 0xc74000897d134a 0xdfc0d28095113a 0xd1c14d81cf10fa 0x24f401e898b00fe) (w 0x242019c6b70146 0x20fc2ae82cb0ee6 0x2d042c58b7d173a 0xcc0798163077a)) (q (w 0xdfc05689b10d6e 0x75c0e7885910fa 0x26944ac829b034a 0x24f41a3800112fa) (w 0x25444e896f0146 0xce01e898b00fe 0x1dcc049878d0ed1 0x15542ae82c70596)))) (q (q (q (w 0x1b9c5ce883f106e 0x6b41de8b4116fa 0x1432048c3810d6e 0x26cc124827502ae) (w 0x50c0e7887d0122 0x2d8c065813b1362 0x13fc08282fb10b2 0xcc1e6807101b2)) (q (w 0x26944ac8095113a 0xf44c5800112fa 0x28c49e807f068e 0xcbc5a582148067) (w 0xac05b822f082e 0x33e409e873b13e2 0x1dc5ac807f068e 0xcc208803d1316))) (q (q (w 0x1c601e898b0e56 0x2d6403884291291 0x1fc01980770822 0x66a019c03d1316) (w 0x2162038c1710142 0x71c0eb889d108a 0xf44c5800112fa 0x274c6e4407f8066)) (q (w 0x26c406680b70d6e 0x1fc399813f0276 0x10449e824506fe 0x262c492803310fa) (w 0x1cec122407f807a 0x1fc0e780e30276 0x1fe01e898b0066 0x26c452489c902c9)))))) (q (q (q (q (q (w 0x24f42e987330f4a 0x262c4d2887d0082 0xcc2048c2e9007a 0x3cc048873b048a) (w 0x262c492803300fe 0xf44c58163007a 0x35f4046892c80ff 0x1c603884cc811b)) (q (w 0x216440d825d1361 0x71c0eb893d113a 0xcc000897d03b2 0x69a049c03d1316) (w 0x2e4c0f785550aba 0x27242a9878505b2 0x1edc3dc87bb13be 0xb340d98bf30412))) (q (q (w 0xe2c3738041127a 0x256439989b10d6e 0x28ec01e898b134a 0x267c300800112fa) (w 0xcc02c887d1366 0x366a04ac85912de 0x83c2ef899506b6 0x21c25082170d06)) (q (w 0x1d8c60a807d053e 0x25f406c80b700ca 0xcc300807f0002 0x13cc00780db12de) (w 0xb5a043c03d1316 0xd2427f80cb02a6 0x128431680651882 0x144c46a81391b8e)))) (q (q (q (w 0x86c007844d010e 0x25427980330002 0x24c39989b10716 0x262c4b789b3133e) (w 0x6d2043c87d007a 0x196c5d040938352 0x114c1d589df098a 0x166466b809d104e)) (q (w 0x154465f8b930fc6 0x24c44e810b010e 0x1ccc4d886b70716 0x26cc000897d1476) (w 0x1cec49e84f310fa 0xf44c5807f012a 0x103c1dd8268810f 0x7b4107849d050a))) (q (q (w 0x15542ae8867191a 0xd3c5c989950aa2 0x19044ef8a491392 0x2fcc10487b70f72) (w 0x10449e82cd0366 0x28ec019895910b2 0x26c4373838b0d6e 0x44be896f04ba)) (q (w 0x46c11c40419366 0x371c0288c08812b 0xeac04a80b70272 0xd3c3c188370e36) (w 0x15dc4ca81f50c06 0x28ec00785c1093e 0x58408586e70db2 0x13cc1c58093113a))))) (q (q (q (q (w 0x26cc03f873b127a 0x25bc019825d1362 0x1040eb800112fa 0xf44c5887d010e) (w 0x140c1758bf880a3 0x277c5d082850286 0xeac1ea819b0f7e 0x335c04e8831104e)) (q (w 0x32fc5c984a70b32 0x227408580510aa2 0x75c39d893d0126 0x1adc1c586e70082) (w 0x21c2f0825d1362 0x44be89b31476 0x1fc4b7803d1316 0xd6c3c1404190fa))) (q (q (w 0x1cac020405195ce 0x232020c03d1316 0x42c2168d7d1966 0x206c028889d132a) (w 0x47407189b10702 0x44be87330ad6 0xb344b78059039e 0x10439d893d0066)) (q (w 0x14603f803d1316 0xcc4cf86011366 0x1424286405992de 0x11fc0028427044e) (w 0x38c08e81cf02ba 0x4540328450800b 0x14942d940878216 0x1c0c0718005010e)))) (q (q (q (w 0x13cc000804100fe 0x2164002c03d1316 0x6442e6408780b2 0x22740858d7d013a) (w 0x15442b68d7b16fa 0x21642798087011b 0xe0435b897d00b2 0x40e787331362)) (q (w 0x262c020873b127a 0x1664d9807f007a 0x170402584db0261 0x1cec08e80e30112) (w 0x262c02081cf0e66 0x216440d889d007a 0x439989b112fa 0x262c019873b127a))) (q (q (w 0x36c2025c9b3007a 0x1644b78051093e 0x206c44e8d7d0b22 0x439989b112fa) (w 0x262c019873b127a 0x14642c89b3007a 0x104028856b0095 0x14025c03d1316)) (q (w 0x26cc02584f3011a 0x26c41c086b712fa 0x24f400081cf0e66 0xf44c580410e76) (w 0xf44c5872b00fe 0x10c531822c800b 0x42c1a283cf18ce 0x10e39f89948083))))))) (q (q (q (q (q (q (w 0x12e06f8d6d00e1 0x269402781b30b9d 0x1ccc4d8887d10b2 0x1464d9803d1316) (w 0x24f42a889f717e5 0x166276873b0b82 0x29240158043121d 0xb340d983f70f72)) (q (w 0x35f42cc8041127a 0x1b9c028892500b2 0x1ccc4d886b70716 0x262c0028033038e) (w 0x21f442c89b3007a 0x10e01e85a28083 0x10c4d8881b009d 0x26cc0198041113a))) (q (q (w 0x10642c800112fa 0xfbc6d983ab0e81 0x20c408587bf0272 0x17c5c9804b124a) (w 0x15446bd82cd0702 0xcc39d8a5b127a 0x1adc0e7815d09da 0xf44c587331362)) (q (w 0x35f2021c181000a 0x21644d980430732 0x1401e898b0082 0x227440d81d28083) (w 0x216439989b10082 0x26cc01e898b0066 0x172020c00112fa 0x1cc019873b048a)))) (q (q (q (w 0x262c02081d7000a 0x3f40484043807a 0x26cc4928043113a 0x32fa021c00112fa) (w 0x24c44e810b06da 0x26c41c5873b127a 0x25f443e89b30e66 0x1403980430002)) (q (w 0x12e01e898b0082 0x3c545868300f9 0x24f4049889d0096 0x21f41c580430e76) (w 0x1403984ef12fa 0x262c02087331362 0x3e4d98001007a 0x10e63f84cd0281))) (q (q (w 0x4e46bd80370999 0x10c122810b06da 0x1cc27780330e76 0x262c02081d7000a) (w 0x26f201bc00f007a 0xf144ec87ad107e 0xf44c587331362 0x25f44d98037113a)) (q (w 0x22cc26640438002 0x2f444a48139019a 0xfbc5f282c3058a 0x20dc3df87571392) (w 0xe045a083bd107e 0x10c492873b127a 0x1b9c0078037113a 0x75c39989b10d6e))))) (q (q (q (q (w 0x26cc02084ef00e6 0x44be89a512b2 0xf44c580050066 0x1601e898b0e56) (w 0x158401580391321 0x367c205899b1346 0x24e2007c0050016 0xac4cb40338e72)) (q (w 0x6ec081800c806f 0xf639c888a801b 0x1064b9802b1331 0x32021c72f0009) (w 0x394c2c6400d81c6 0x12e002800b1132 0x25c2027c2770045 0x12028c72f006e))) (q (q (w 0x174443c405d8906 0x268c4d0800f0096 0xc74002800b12d6 0x2672007c001004e) (w 0xe74167803b00ae 0x19bc145824f06f2 0x11c00b81f50bfe 0x150410e863f051e)) (q (w 0x101c0198561061e 0x420186b7004e 0x268a00bc0050e72 0xee002800b00f6) (w 0x12b43ff87830031 0x17fc6e1802d0aa6 0x143c4d6804103ea 0x5c1c0803b043a)))) (q (q (q (w 0x663808001004e 0x1ce40a880c91221 0x25ac064891e805b 0x18944b4403b8016) (w 0x10613684610c32 0x132c18584f71b45 0x21343ab8819099e 0x209c1df83c3108e)) (q (w 0x6940e180cd1062 0x4fc09e88d31676 0x346d4886b08ca 0x7743618033080e) (w 0x24fc37386b70afe 0x1ce42a085c50e5e 0x54403b825f0ac2 0xb417481290016))) (q (q (w 0x9c39b80250a5e 0x163a019c0050002 0x5d40b7808306de 0x2794194850d042e) (w 0x20fc43587ad01c6 0x3f41e289c71676 0x1a9c019803d07ca 0xadc17486a10d4a)) (q (w 0x54403b802d08c2 0x774297857f127e 0x1cdc09480250e5e 0x401385610d86) (w 0xce002830f0e72 0x14bc016801700b9 0xcc0008027000a 0x9439b8004802f)))))) (q (q (q (q (q (w 0x5e0028729002e 0x216c61980ab0035 0x227c5d385510746 0x3428681a50396) (w 0x1a9443f89e501c6 0x26a4371803900ee 0x1cbc203805112e2 0x15fc297812903ba)) (q (w 0x1afc0028737004a 0xedc18e8001004e 0x5c1db80af002e 0x1439b80250afe) (w 0x3600080270d7e 0x13432d85bd0429 0x131c4ef85ad1592 0x6dc4698847104e))) (q (q (w 0xcac4448dcd10d2 0x1a942e580771ca6 0x1b8c0208917124e 0x1242bf800d08c2) (w 0x9439781dd0a5e 0x1400581290e6e 0x3600b8001004e 0x2eec6b1801d06c5)) (q (w 0x2e4c53c882d0ff6 0xec4476838f0f8a 0xaac41b8ac91922 0x10c4b8401d8aa6) (w 0xcc39780368067 0x1fe43c38807006a 0x309c3d287a91492 0x14bc0068005001e)))) (q (q (q (w 0xedc00080270afe 0x25c2007c049002e 0x11840ac40338e5e 0x14bc00780330c4a) (w 0x3e0028001004e 0x17142ff86350039 0xe0401d804103ea 0x3c35b86e70032)) (q (w 0x14bc024857f0d7e 0x40138407000a 0x1405e8017001a 0x8aa000c0050e52) (w 0x15bc160400589ce 0x2e422f8008801b 0x15ac48784d513ae 0x113c204400f8382))) (q (q (w 0x33cc4454017821a 0x8a00cc9c71126 0x26c1d2401d80b6 0x45c21880448067) (w 0xac074820713fa 0xd6000842309f6 0x240c22387fd0045 0x44c06140378dae)) (q (w 0xb0c5d58ce28073 0x12bc42c84df0d0e 0xdd414980e103da 0x16146de83710706) (w 0x25bc300821d134a 0x40201dc001036e 0xb0c59883e300aa 0xa4c3a684af0d0e))))) (q (q (q (q (w 0x180410e83711bbe 0x1eda01ec001076e 0x2a542d7869b1056 0x207c14182a3007a) (w 0x10dc1f3895b017e 0xec44e8be1086a 0x13ec28a8407036e 0x25bc300821d134a)) (q (w 0x1a9c1d0893d133e 0xd644928ccb0a0e 0x1c9c397887d1366 0xac07680e90c96) (w 0xd42a88d030826 0x108c303800d006e 0x15a44c5800109f6 0x332c36d80010e5e))) (q (q (w 0x108c006872f06b2 0x41a984fb0c0e 0xee397896e806b 0x35b201ec02b0a5e) (w 0xf401340418dea 0x943988234807b 0xd4013802b007a 0xa4a01ac00106a6)) (q (w 0x3bc19e83db0d62 0x6541f9403d8002 0x14bc01240438002 0xfc3cd83a8808b) (w 0x7fc17a80010a56 0x3a44fe83d9052a 0x410380350e02 0x219201fc00101da)))) (q (q (q (w 0x1cf2023c387036e 0xd438087150b6a 0x17bc01b8de88093 0xe4427d89030046) (w 0x2272025c0010846 0x6cc0d488590066 0x12141c38865034a 0x1e8c293887d1c7e)) (q (w 0x80c1ac899f09c2 0x108c2a8804b1316 0x1c5418e86070826 0x9c00080350056) (w 0xce49e8049007e 0x387a024c001011d 0x1a945ae404b8056 0x35f46d78520809b))) (q (q (w 0xcfc2e084f50aee 0x14600081cf0ad6 0x219404e81b310b1 0x1704229855117ae) (w 0x22740e38d7d0fc6 0x14443e83870126 0x87422c87430cb6 0x1b04373899f0872)) (q (w 0x136c4b783b70a2a 0x14600087a30012 0x24ec19f804d083d 0x13600085c70ad6) (w 0x94c52b81ed15f9 0x1561c381b3059a 0x26c1d2867f0081 0x15442c809d003e)))))))) (q (q (q (w 0x71c6be85c10aa2 0x21f41c38093113a 0x199c4108605009a 0x1c5418e80510b8e) (w 0xac4b783b7006a 0x23543d1800909b6 0x4025802501d2 0x4e437a807880a3)) (q (w 0x350452b80f30c82 0x3a405481b3059a 0x401a83870056 0x19fc02082b480ab) (w 0x15442c809d003e 0x35f43f185c10aa2 0xe1c049889d038e 0x199c410804d10fa))) (q (w 0x17ec300899f0b8e 0xc7401a84db00a2 0x23543d180090e2a 0x25bc025802501d2) (w 0xcc49e80010056 0x7e00080ed007e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(2,15101280465),(3,5172554243986944121212337986248756),(4,14631420108),(5,2040039),(6,16980353230),(7,1013420427748548756),(8,100609676443681),(9,1148554259925229769),(10,110514207752337),(11,1108003719524982943),(12,945850874629641275556747812919),(13,314466089824173472353328816150),(14,80274080735364),(15,136354810814519),(16,14429528197),(17,9798992004),(18,1835104),(19,1753174),(21,1876169),(22,136894030020662),(26,1876092),(27,1040449725517127812),(28,9372053993162567483444),(29,16980181064),(30,16979886237),(33,136905708314664),(34,15033098313),(35,2576175535807002426703930133389341),(36,716158662482231443),(37,136354810568791),(39,1026930676136460420),(44,2765598695638180157707891566503594397855358993),(49,8523301065852458090536),(50,136349240926345),(51,8560118002702353473576),(52,623989487541841850627370565765),(53,1117010915222429736),(54,9408884439712907468966),(55,1040432680737505320),(58,17047003262),(59,13490004008),(64,15101255837),(66,950373884074450984),(68,1117016413317603461),(73,38388006850631809420746781),(75,9150490372056036835474),(76,4422080338314117699579800034803847),(82,136354811609175),(83,574473698252265859756737200168),(89,1013411081765322804),(90,569512871704780454913102643334),(91,1220742),(92,14161658060),(94,2039904),(105,118211393167400),(106,631419243914310372026976805012),(107,10000425012),(110,103365100068916),(114,10000310324),(116,1220660),(117,66497856856305024539598900),(118,1581108),(119,10537312308),(120,120958628175924),(129,6789122482486803333160),(139,900801299199983656),(142,15101100189),(144,968374534258720808),(148,16712015912),(149,8707908152267560583343),(151,83022322901044),(168,136902620020800),(170,828750302299594792),(171,995397782834741403),(177,16644841598),(185,8560118007649551155240),(196,14832746653),(197,1148544913002537000),(202,136901613223976),(207,16711622708),(218,38388006850631809420754975),(222,950360136756658228),(228,828760196360183869),(238,16711622696),(242,990882637664010292),(254,1148536114761793588),(255,828760198978109492),(258,90718635196456),(259,125905154768936),(264,1026915284114505769),(265,846777896961998900),(276,100617059360808),(281,1148544912062472232),(283,846777893941313576),(285,819750800901324841),(286,1035927981531652137),(299,91820295004200),(300,833265998501306502),(301,8412661166796424061076),(306,9371954918371362455710),(310,100062269603894),(311,1769972931565568044),(316,1026936177184243764),(318,1139545960084865076),(320,1121496924475785351),(321,12483674284),(328,14429757573),(329,846774597487591476),(339,136905708314676),(340,716154814057291909),(345,1035927981732978729),(360,9076834030390317596806),(361,11879702568),(362,15101255881),(363,12483698833),(366,136904835899432),(367,17047486590),(370,11879456808),(375,37783285587324972227100694),(376,6287839163020111044943508718927876),(377,12282388532),(378,12550823988),(379,12013690932),(388,110513200742452),(390,14362091593),(393,1112492474402897972),(394,12416639028),(396,8560194574893215694888),(399,1396149973036613654),(403,1108012515416318085),(405,14094508165),(407,855785096552431766),(408,15101001885),(411,257513593465923039463133675537),(415,14765670452),(416,547207885371119329798991085599),(419,12416639016),(425,16912449588),(428,136353871487108),(430,631412290081838163164841181236),(432,140200014766132),(434,8560329705974398599375),(435,101166076813364),(445,14020088509750529450013),(456,14430011444),(457,139100905914420),(459,828760199582089268),(460,13758963869),(463,623979815286658157105034461236),(467,828760198709551156),(484,824250550828695592),(485,7674732831760427630725),(495,1553800149451784236),(500,905324690909732916),(506,11806488200064071442464),(515,67),(518,923334691171475592),(520,15638011944),(521,14430085172),(522,136904567087156),(529,125908510875700),(535,7896012694752540540980),(536,1112490274037334068),(537,314473646569839811512787795999),(548,122060220784775),(552,123705595445384),(560,16712007863),(561,13758963752),(563,864778000343506977),(564,68627683121558699099494753616242483238),(569,139100570230836),(573,1148544363515273416),(574,828760199649271860),(576,1724914395572043824),(584,711654509541597217),(586,119860794851473),(588,1121518367436030152),(589,86321730297989),(593,1008893187613794337),(602,1013430872370716805),(607,125357748543540),(617,9298167939327006572692),(626,16711868456),(642,9076816019291618295955),(653,314473646569839811512922243104),(657,314474553190408538990240464925),(658,14698127508),(659,122060220711062),(668,15638257704),(673,9408636702147627589684),(675,623993719446414914264226988207),(678,100614239846440),(679,106389051217826614836723729),(683,12617965620),(691,968384431541878919),(692,139103322169396),(705,136354877857879),(708,17047691390),(717,139101375758388),(718,7268863942936511954996),(719,118207835955252),(725,8265145769249180598430),(726,114362699792424),(727,96718751479049958212427805),(728,554655172828305338993407590440),(731,990907380098187316),(737,68916188137911692236587060),(740,15436906723),(746,84672462872628),(747,38387453524891682856165414),(749,118210989957172),(750,990902429678821524),(761,135252212441140),(763,13208364209366676987945),(771,14765711412),(772,80273543823400),(773,136904097628375),(783,136904768258100),(790,9150634525732254580777),(792,12282159236),(793,10671546500),(803,17114595424),(804,37480722203628425615786028),(817,1648386740299874350),(827,475426708082676179631124676660),(828,1112492474402766900),(832,7707835639821290030580068273520692),(836,968384431474770065),(841,1720444882952634419),(853,77078282130749906077515828),(857,9408956496205822722100),(868,571997215223580456966013124756),(888,14765670557),(912,103366442500148),(931,15237542063728671211558),(933,1823994134176776196),(935,8377402724799867251619418779992086),(936,70427677525886399354667060),(937,103366442246196),(948,262470492037476332793191841836),(959,74356022284786945529905204),(977,15101288500),(982,3547447),(985,950360687451996212),(986,12282265652),(991,3547457),(992,101164264759348),(996,3318105),(999,842263300809064500),(1000,373893557574219460328368259104),(1005,314474552489409746191140593681),(1009,1013423726283423879),(1016,3514721),(1020,3416421),(1022,135254360244371),(1026,3449191),(1027,3481959),(1031,7932946729590055813172),(1033,123708817088564),(1035,101165808402565),(1041,6789122476434186813456),(1044,120960373202996),(1053,14765711517),(1070,1135030266232430748),(1074,2576175535806817837663254319800352),(1085,1035945575865442455),(1115,945824647734861876),(1120,11437373174605322534943),(1150,115758484614792717451845673),(1151,1148554259388358860),(1153,127008023134343),(1158,905324690909945991),(1173,140202162643145),(1191,37782658519626953905217568),(1199,1144014365272825887),(1206,96718751479049957876768785),(1213,127008492937366),(1237,7416370328338242347144),(1245,14093884498194169839678),(1249,1148536116574019782),(1250,3383607),(1252,3416445),(1257,1116968033194614833),(1261,1148539965200285846),(1264,3137917),(1266,101165808459912),(1276,314474552489432272435614580767),(1278,12415565864),(1279,1013397337400311944),(1280,64987179143083960426365063),(1289,14093884496543291547703),(1301,16644218932),(1317,292173496529775496914805170198),(1318,1135012671898640540),(1323,37782916774043986040168465),(1326,14093884494344469831742),(1330,14765596805),(1333,1135037413527888044),(1334,11437553318590417354790),(1343,37783433390982034291671069),(1348,905310946343420049),(1352,304568915374238164934017155094),(1359,515044718053547153251739172996),(1372,1108007568822427798),(1383,1396163716931960851),(1389,140202430685341),(1393,11437553330685045162015),(1412,14905446623357811671084),(1414,905324690909929605),(1421,936835043887792261),(1423,136904768676024),(1432,19647332212727234408218646),(1440,14093884498192089227295),(1470,314474553190408551085539557407),(1472,101165808402579),(1473,107598678076773038438522948),(1475,963870386419851397),(1481,14020097521899197399100),(1485,14093983877),(1490,9298194926832661831741),(1495,136354073288905),(1507,1117015317564457119),(1522,940931148534693700615275003949),(1524,108312969494662),(1526,1148544912062988454),(1527,1148555359436914878),(1529,11806479192864413949969),(1538,1148554258851373191),(1545,1026936177184374916),(1554,108202698242201285109932073),(1556,136353804632183),(1560,1044949476249747589),(1562,255035295425001063863829135382),(1566,12987449133546267705376),(1573,7674638256168252850309),(1575,127008492937414),(1591,118209849327763),(1601,101165808386183),(1613,136903627710648),(1623,1108012517094449353),(1624,17114521759),(1629,88512699531280),(1631,136354543149262),(1636,107598678045244540498288645),(1637,1108003719927685270),(1641,1148544913002610895),(1642,292173496603584993957834391574),(1645,14093884498192558989367),(1657,115457101809195093984813111),(1660,108314244595845),(1664,16980263069),(1674,314474553190408538990576066592),(1696,314474552304843223513463783446),(1702,14905446628856175190060),(1717,107598678058758090038738980),(1718,136350113390724),(1721,1013411083510341780),(1726,1117016417612955807),(1740,2576175539736011340463570250334263),(1747,62569327548896197049720968),(1750,127007486189734),(1757,15638257736),(1768,1029997548557217048855180664870),(1770,1044949476249747591),(1776,1026935627428962436),(1782,1802387),(1803,15237582609869884022815),(1806,900825485100638272),(1808,136354475868247),(1818,135254830145734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732016 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16c1ae840d0929 0x1c31980490046 0x2b6c0dd80e90a86 0xd644ed40078002) (w 0x13ec209842311fe 0x11a2019c001004e 0x1cac052403f938a 0x7e00f89b30066)) (q (w 0xc7c19182191611 0x10600083668067 0x436d80e90071 0xe4025897c8073) (w 0x7c49280e90d66 0x35cc012404b8002 0xd40da889d0096 0x26cc2ab8371062a))) (q (q (w 0x25f4076893d0022 0x249407486b30072 0x10ca008c001003e 0xa9c008401f8b0a) (w 0x4401386cd0002 0x293433f80a68097 0x1a8c21885d901de 0x65416e80430626)) (q (w 0x2c01a8701040e 0x10e1f580010022 0x2b8c0cf8cbb1045 0x136000821d0a5e) (w 0x3bc026852f12d5 0x1eb43ed800b02ba 0x1360008cf3107e 0x21c4023c55b008d)))) (q (q (q (w 0x2e942d740518a5e 0x1efc026805110f2 0x2c3808cf3107e 0x42b58828809b) (w 0x12c02680bc80a3 0x4401580350086 0x1ca403a861e806b 0xd400080110c32)) (q (w 0x10e4e2874e806b 0x172c13687370089 0xd601a804b0022 0x12c015852f02a1) (w 0x42015c011006a 0x4420a802b017a 0x6e419b40118002 0x1edc34c87468057))) (q (q (w 0x6dc1c38a7f07e2 0x11600081fe806b 0xa4a025c0010425 0x407740558002) (w 0x16e00080d680af 0xbda02ec00101c9 0x4179405f8002 0x1d600082f480e3)) (q (w 0x28aa03cc001067d 0x41b0407b8002 0x1fe000839080fb 0xe7a041c001072d) (w 0x41c940878002 0x23e00083a6811b 0x1aaa048c001085d 0x425f40958002))))) (q (q (q (q (w 0x286000847c8137 0x166a051c00107d1 0x42ce40a58002 0x2a6000859e814f) (w 0x1752055c0010b85 0x42ed40ad8002 0x2c60008606815f 0x187a05dc0010b6d)) (q (w 0x407640bd8002 0x3060008676817f 0x1c82061c0010cf1 0x413c40c58002) (w 0x3260008750818f 0x1d4a065c001116d 0x43bf40cd8002 0x34600085f2819f))) (q (q (w 0x1eca06bc00106a5 0x43e040d98002 0x37e00087b481b7 0x6f2070c001101d) (w 0x406e40e38002 0x396000812e81bb 0x204a073c00103c9 0x423940ed8002)) (q (w 0x3d6000856881df 0xc5207bc0010f45 0x40cf40f98002 0x3a600080e881f7) (w 0x1f3a078c00101e1 0x44fe40ff8002 0x41600082048203 0xc22083c00103f9)))) (q (q (q (w 0x42ab41158002 0x47e00082368237 0x5ca059c0010165 0x434041258002) (w 0x45e0008116824f 0x1532090c0010241 0x4075412f8002 0x4c6000827c81d7)) (q (w 0x72000c0010825 0x7602b81390936 0xfe10e86c5007d 0x28c3198b810045) (w 0x1d41414133921a 0x2cc035813a826b 0x1ae0808057039e 0x8f415982710131))) (q (q (w 0x159c0308a0103b6 0xdac10880dc80c3 0x2c4054815704ea 0x130403040a98022) (w 0x2a401181110892 0x407480af09ae 0x1a9c388805480c3 0x1fc017800305a2)) (q (w 0x158c00680611826 0x4407484fb0162 0x131c00d89248007 0xb0c61a89248037) (w 0xa8433582828153 0x2a4388870f0d0e 0x6c388805500ea 0x18b42a8871512be)))))) (q (q (q (q (q (w 0x3cc44e80110bc2 0x304c01780290006 0x4042b1800d00c2 0x119c07480b100fe) (w 0x6e00885e109f6 0x34c6098711023d 0x2c400680e909f6 0x1c4407040618022)) (q (w 0x2c403080030222 0xcdc42c400381d2 0x17e42fd82170076 0x2bc333810106ca) (w 0x332c09684c10796 0x13ec01b807f0dae 0x342238c4f096e 0x3354492403b8162))) (q (q (w 0x1541b8801f0d32 0x2fa4074803b0d5e 0x3cc03f87fd1206 0x111c27d86d71996) (w 0x1c544af80b1001a 0x18636089248077 0xfd44d283df0a61 0xe141bb883f0f7e)) (q (w 0x257c2c2801f1376 0x1b9c03087150362 0x171422d8c248153 0x24944ca880513f2) (w 0x2a44dd86011072 0x22740d8895f0b0a 0x24f400880610e2a 0x350449240a9933e)))) (q (q (q (w 0x5e41b8893d0946 0x12dc07f8b1b02b6 0xa4079812d0982 0x332c3fe8e3517d2) (w 0x1b5c4818037088e 0x14940c480d70152 0x1fc07484fb0ae6 0x2ce05885510202)) (q (w 0xea00dc01b1279 0x119c4cf889d00c2 0x21f200dc01b127a 0x2274373801f070e) (w 0x35c49e801f80c2 0x6e05984670036 0x47c01dc1750281 0x13ec0698c1301b6))) (q (q (w 0x44058818901d2 0x7e233801e80c3 0xdc07080db0075 0x62403080a91206) (w 0x2c42a880e909f6 0xdc00f893c806f 0x1b5c098401f81ae 0x13ec00f8d010006)) (q (w 0x32bc00440038036 0x9400180268037 0x5c35380aa8007 0x40868cf91826) (w 0x4427d80e900fe 0x1a241548c12802f 0xfc3db896d10b2 0x149c4cf84370bfe))))) (q (q (q (q (w 0x5c5e3810112f6 0x13ec0748001021a 0x444928995076e 0x4142148030803f) (w 0x6ec0e186330116 0x118c099813d024a 0xc607480770822 0xc49e801f004d)) (q (w 0x4140224003804a 0xe4001401f80ba 0x33a001c97d0e2a 0x7c011805b0232) (w 0x1b6c03883470242 0xee08085b0806f 0x8a01fc10100c1 0xa02dc0cd023e))) (q (q (w 0x9c2728003817e 0x182c42e849880c3 0x13ec02b8c128117 0x3ec64d40a98022) (w 0x5d406440b38006 0x2f407d80c98282 0x2cc05482910042 0xc27d80570de2)) (q (w 0x35c0238916819b 0x25ac438872f0072 0x1ce406680b3125e 0x184001800b0e2a) (w 0x18607d8002808f 0x8403080c9163d 0x13ec02b86f10152 0x8602384570006)))) (q (q (q (w 0x5c058885d04c9 0xc38a808b01f6 0x115c00180210e5e 0x175a001c025008e) (w 0xc0134021843a 0x11e00889948007 0x13f40918baf0109 0x388401d80791bda)) (q (w 0x8a030c0e90a2a 0x1e46f680b9087e 0x2162318a650b5a 0x76c02d82e50131) (w 0x4940a084d70e22 0x1dc231800d0ac6 0xc7471080610822 0xc08080ef01d2))) (q (q (w 0x16c0188e2080b7 0x16e06b80030202 0x1c5402d87010e79 0xa0c03a80c480b7) (w 0x14e40378125011a 0x49409a80a080c3 0xc62037c53900de 0xb4c60981010822)) (q (w 0x3a4071812f0452 0x2b41e440758022 0x284060836b065e 0x20c31880750506) (w 0x404074812f0236 0x16c492807580e2 0x22e39780d680b7 0x135c095408d80b6))))))) (q (q (q (q (q (q (w 0x304c169818914d6 0x15c05086f10106 0x21ea04cc011003e 0x1e405585ad10ba) (w 0x30f2050c01101d2 0x31c01880a10922 0x145466d883d0fe2 0x7c00580030afe)) (q (w 0x1c0435380990196 0x4a40ee86e30d4a 0x278400c400b8022 0x1ad40748031024e) (w 0x1a9c005893502a2 0x145429786e30d4a 0x4a437381dd0006 0x2e046805b0022))) (q (q (w 0x32c0e48b7d1111 0x1a9435386b50062 0x1b8c1368917005a 0x4a40ee852f08c2) (w 0x2c046805b0006 0x147c47e86928017 0x8741db831f14da 0x123c0db85ba8033)) (q (w 0xf4324887d0ab2 0x35ac5c181ed03e2 0x216434580150832 0x25b45098a5d086e) (w 0x1fc43db883f184a 0x1eac4e287ad100e 0x19743fc80190f52 0x17142ff80211ba2)))) (q (q (q (w 0x26542bf86bf043a 0x84200ac011076e 0x1c4411d805504e2 0x10f426b80199baa) (w 0x1434195800d1b5a 0x7e00886a50d4e 0x1ab427e84210035 0x6200dc0790a26)) (q (w 0x32bc26b86af1862 0x6c0068dad087a 0x267c6dd8011003e 0x1ec2978e21002a) (w 0x292006c31d0006 0x84406f802f01f2 0x1c407c80df0106 0x24f403d800d124a))) (q (q (w 0x44005840701ae 0x8746d6899e801b 0x4e4079831f042e 0x20fc0e580730f5a) (w 0x1f6c66d83b710b2 0x5d407840158afe 0x20c1088019961a 0x1c407c811b01be)) (q (w 0xe640048015124a 0x56008807b0a4a 0x2274492810b0229 0x156c1c38b7d1b32) (w 0x265435a801510fa 0x24f400880031c42 0x842006c00d0016 0x22c00640158106))))) (q (q (q (q (w 0x3ec06186e2803f 0xa5c19582108043 0x1b8c05e80210d4a 0x189400880e901f6) (w 0xb6006800b0043 0x34407383411121 0x1b3c06f82810392 0x1ad4026891700e2)) (q (w 0x14bc4b480fb01d2 0x2c001802d0022 0x387200fc01f001a 0x2c001801f0042) (w 0xe01280bf001a 0x3dc364400b81ea 0x4427d82d501d2 0x7e081813a801b))) (q (q (w 0xa007c057001d 0xb600889950e6e 0xc609f88170c11 0x4040e3810d18de) (w 0x1361ac813c807b 0x2c2005c00b01ad 0xe1c0d48d150aa2 0xf4035889d10fa)) (q (w 0xb435a87370006 0xdc492403d8006 0xc01e873707d6 0x6a443240378016) (w 0x21f42a8899f070e 0xc04080b1001a 0x304a006c0030e6e 0x13ec16a81391736)))) (q (q (q (w 0x71c086801100f6 0xc39b800d113a 0x2492005c0370016 0x2c39b87150072) (w 0x24f2005c0270006 0xc00580bf0e6e 0x71c074801e8017 0x35c1c38092801b)) (q (w 0x3443e889d0e66 0x24f408080030662 0x21f2006c00b017e 0xdc41c3804b00ae) (w 0x4ec072804e803f 0x71c0a08c830266 0x27fa01bc01101d2 0x3e401b403981d2))) (q (q (w 0x15414c8210806f 0x4402b817f01d6 0x12e3998002807b 0x1a6c3e48cc90a65) (w 0x2f9446082f10066 0x1edc41387f70f5a 0x2d0470b80fd107e 0x2c35f80030b6a)) (q (w 0xedc01686b50dce 0x21640398da68067 0xe1c29180590586 0x35f4004887d0aa2) (w 0x24f4076800f0bba 0x3dc07486e7017e 0x1202007c003038e 0xf44e989bb06e2)))))) (q (q (q (q (q (w 0x170435884510aee 0x1446b68de10046 0x24f4044856b023a 0xc04d81c7017e) (w 0x12d46b6403d8022 0x2e4c03285510072 0x20dc0d989c910b2 0x1b9c00189bb0a36)) (q (w 0x2fc49e838701d2 0x216404e8c4a8073 0x1f8c16182cd009e 0x17042a88cbf0a46) (w 0x21f400280390aee 0x71c007809b007a 0x3a407b8033113a 0x1ad44d286bf0006))) (q (q (w 0x2c006804b01ae 0x2fc49e83b7005a 0x21f2002c9250022 0xcc400f889d0126) (w 0x2fc49e8003006e 0x35c00280f900e2 0x112002c00b0096 0x12005c011002a)) (q (w 0x24f2001c0030e6e 0x1740aa4005817e 0x36637803106b2 0x3e080807713c9) (w 0x5600187271365 0x27c54f401f81ae 0x41406c832a805b 0x40403b813d1ada)))) (q (q (q (w 0x2bc026403180f6 0x25f4080807701d2 0x2c423d85748067 0x16d40198001007e) (w 0x26cc00f87010bc2 0x2c2019c00312fa 0xcc4c5800d0b7e 0x20ea019c10112fa)) (q (w 0x17c28240378312 0x2dc011850d09a6 0xe634c8a7e8047 0x11bc0ba843f014d) (w 0x2426b80850b5a 0xe6400780770a4a 0x3e20880570202 0x21f41c380391495))) (q (q (w 0x227407e83b5001e 0x1ad42da8e210062 0xcc2c18047003e 0x92007c9250bc2) (w 0xc007801f82c6 0xe1c5488a7e801f 0x3c1f580748067 0x36b40c480ba801f)) (q (w 0x13fc020825717da 0xc037823300c6 0xf601f897c8073 0x76c4818be900cd) (w 0x13ec03f81171826 0x404006807b002e 0x26cc0c5872b0a72 0xfac01e80030022))))) (q (q (q (q (w 0x364be800f133e 0x2fba00bc92b006d 0x21742d58091010e 0x6c01d809500c2) (w 0xc401c80770466 0x3a408089b30da2 0x267c1f58e210006 0x342da8515001e)) (q (w 0x1624006c003003e 0x3600687290006 0x1ca44a0400f800a 0x36001800d001e) (w 0x360068739001d 0x35a007c00305bd 0x25ba00dc00f0e4e 0x7e4be8017802e))) (q (q (w 0x2b3c0fb80530e95 0x1e043d6824d04a2 0x198c2fb80431016 0x253c6a6826f1022) (w 0x22740dd85dd0aa2 0x2cc417783b3076a 0x269410e85ff00ae 0xc6001800d059a)) (q (w 0x22740dd8049012d 0xde02b80f301fa 0xb2018c1b90061 0x84407f828305ae) (w 0x1c4d58139170e 0xc442c81cb00e6 0x2ebc00484a7006e 0x144b785250732)))) (q (q (q (w 0x5c6148057080e 0x440068047003e 0x8ec12c8546800f 0x10f43578dd50016) (w 0x241938caf00da 0x1b44332860f175e 0x25bc4cf85250732 0x4402b8701000e)) (q (w 0x17240114007801a 0x13ec3698c05015e 0x1c044b7897d0026 0x1a2004c011001e) (w 0x4e54486330212 0x341d982190069 0x1da42be854e802f 0x190c1bd87070dd2))) (q (q (w 0x1ef452b89c90fe2 0x1ad45f982cd0f72 0x156c0db894f070e 0x3f4019401f801a) (w 0x8e0db86c7076a 0x216401180131139 0x25bc43e8017003e 0x101c07489a5000a)) (q (w 0x9402386b50e02 0x1c00486c70a2a 0x2494012800f0036 0x1a2003c00f0e52) (w 0x29940ba81db014a 0x43c08989650146 0x37c067800b005e 0x3a407c807d0236)))))))) (q (q (q (q (w 0x3436a8071017e 0x6403481da8013 0x43c4b78727011e 0x1f408d80cf0016) (w 0x1c405f80e901f2 0x1c00485150daa 0x3c394800d001e 0x25cc01089b2800f)) (q (w 0x1a004c00d0006 0xaa003c0090e56 0x267c30183b5043a 0x2654492889d10b2) (w 0x4400686470e52 0x9c27d80d48013 0x115c39480091c42 0x2d2004c01100ae))) (q (q (w 0xa408889c319a6 0x74609825b1736 0x9c27d807f0136 0x115c39481cb1c42) (w 0x26008800900ae 0x5427d847b09a5 0x9422b852f004e 0x1a6434787d08017)) (q (w 0x1ad41c38a7f1572 0x406b84d311fe 0x14bc013801509f6 0x119c1da800b0da2) (w 0x2654492889d10fa 0xfac0748729004a 0x92000c0110012 0x1c0008cb1061a)))) (q (q (w 0x41c1864001801e 0x37c08d8297004a 0x600780070002 0x400787290009) (w 0x439b89b28003 0x872b0006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h28 h44 h60 h76 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2732016 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1646,Z2657⟩,⟨⟨Z284,Z3960,Z284,Z284⟩,(R u85 Z1073 85),(R u101 Z1896 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R Z534 u12 12),Z4041,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1288,(R u121 Z2102 121),Z3158⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,Z1513,Z2389,Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,(R u106 Z1749 106),Z2688⟩,⟨⟨Z344,Z3980,Z344,Z344⟩,Z1128,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R Z1363 u28 28),Z2196,(R u128 Z3246 128)⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,Z1544,Z2425,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,Z986,Z1799,Z2753⟩,⟨⟨(R u1 Z408 1),Z4001,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,(R u101 Z1999 101),(R u57 Z3012 57)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4078,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1424,(R u101 Z2307 101),Z3318⟩,⟨Z807,Z1569,(R Z2483 u108 108),Z3620⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3941,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1036,Z1847,(R Z2829 u56 56)⟩,⟨⟨(R u76 Z497 76),Z4022,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u120 Z1224 120),Z2048,(R u128 Z3096 128)⟩,⟨⟨Z675,Z4101,Z675,Z675⟩,Z1442,Z2359,Z3427⟩,⟨(R u21 (R u1 Z847 1) 21),Z1599,Z2594,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,(R u37 (R u1 Z1666 1) 37),Z2676⟩,⟨⟨Z293,Z3965,Z293,Z293⟩,(R u21 Z1078 21),Z1905,(R u57 Z2914 57)⟩,⟨⟨(R u76 Z543 76),Z4045,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1312 u28 28),(R u106 Z2161 106),(R Z3182 u64 64)⟩,⟨⟨Z748,Z4136,Z748,Z748⟩,Z1518,Z2399,Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,(R u106 Z1753 106),(R u120 Z2692 120)⟩,⟨⟨Z353,Z3985,Z353,Z353⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z594 76),Z4064,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1367,(R Z2219 u108 108),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z780,Z4158,Z780,Z780⟩,Z1550,Z2429,Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1002,Z1809,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z446 65),Z4008,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1193,Z2016,(R u121 Z3026 121)⟩,⟨⟨(R Z644 u5 5),Z4084,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1429,(R u101 Z2316 101),Z3323⟩,⟨Z812,Z1580,Z2537,Z3661⟩⟩,⟨⟨⟨Z180,Z3945,Z180,Z180⟩,Z1040,(R Z1866 u108 108),(R u120 Z2839 120)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4027,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u57 Z1239 57),Z2052,(R u57 Z3111 57)⟩,⟨⟨Z694,Z4106,Z694,Z694⟩,(R u85 Z1475 85),(R u106 Z2367 106),Z3456⟩,⟨(R u85 (R u65 Z873 65) 85),Z1604,Z2630,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120)⟩,⟨⟨Z308,Z3969,Z308,Z308⟩,(R u85 Z1103 85),(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z547 76),Z4050,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1319,(R (R u106 Z2168 106) u122 122),(R u128 Z3200 128)⟩,⟨⟨Z756,Z4141,Z756,Z756⟩,Z1532,Z2412,Z3524⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,Z971,Z1757,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z372,Z3991,Z372,Z372⟩,(R u21 Z1145 21),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z603 76),Z4069,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1389,(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),(R u128 Z3302 128)⟩,⟨⟨Z787,(R Z4165 u60 60),Z787,Z787⟩,Z1557,Z2433,Z3591⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R Z1014 u28 28),Z1814,(R u120 Z2794 120)⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,Z1213,Z2029,(R u121 Z3036 121)⟩,⟨⟨Z651,Z4089,Z651,Z651⟩,Z1433,Z2329,Z3328⟩,⟨Z817,Z1586,Z2563,Z3670⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3949,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1060 85),(R u37 Z1875 37),Z2852⟩,⟨⟨(R u106 Z505 106),Z4032,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1251 57),(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨⟨Z704,Z4112,Z704,Z704⟩,Z1500,(R u106 Z2373 106),Z3465⟩,⟨Z896,(R (R Z1629 u28 28) u64 64),Z2642,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,Z941,Z1712,(R u120 Z2684 120)⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,(R Z1339 u122 122),(R u44 Z2174 44),(R Z3233 u64 64)⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1538,Z2417,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,Z982,Z1773,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z3997,Z403,Z403⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u57 Z2955 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4073,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1393,(R u37 Z2291 37),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z797,Z1561,(R u44 Z2448 44),Z3615⟩⟩,⟨⟨⟨Z160,(R Z3915 u60 60),Z160,Z160⟩,Z1020,Z1822,Z2804⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4018,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1219,Z2044,(R u121 Z3040 121)⟩,⟨⟨(R Z669 u69 69),(R Z4097 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u76 Z1437 76),Z2344,Z3341⟩,⟨(R u76 Z822 76),Z1595,(R Z2589 u122 122),Z3718⟩⟩,⟨⟨⟨Z190,Z3954,Z190,Z190⟩,(R u85 Z1065 85),(R u101 Z1890 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,(R u121 Z1274 121),(R u57 Z2083 57),(R u121 Z3143 121)⟩,⟨⟨Z718,Z4126,Z718,Z718⟩,Z1507,Z2383,Z3495⟩,⟨Z901,Z1637,Z2646,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u128 Z1648 128),Z2663⟩,⟨⟨Z287,Z3962,Z287,Z287⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u76 Z539 76),Z4042,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1309 u28 28),(R u121 Z2106 121),(R Z3179 u64 64)⟩,⟨⟨Z736,Z4133,Z736,Z736⟩,Z1514,Z2390,Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,Z1750,Z2689⟩,⟨⟨(R Z348 u69 69),Z3982,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1129,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨Z564,Z4060,Z564,Z564⟩,(R Z1364 u28 28),Z2211,(R u128 Z3247 128)⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,Z1545,Z2426,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,Z988,Z1800,Z2770⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R u101 Z2000 101),(R u57 Z3013 57)⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,Z1425,(R u101 Z2310 101),Z3319⟩,⟨(R u76 Z808 76),Z1571,Z2488,Z3635⟩⟩,⟨⟨⟨Z177,Z3942,Z177,Z177⟩,Z1037,Z1848,(R Z2830 u56 56)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4024,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u120 Z1226 120),(R u120 Z2049 120),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z678,Z4102,Z678,Z678⟩,(R u21 Z1449 21),(R u106 Z2361 106),Z3428⟩,⟨(R u21 (R u1 Z849 1) 21),Z1601,Z2615,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,(R u37 (R u1 Z1672 1) 37),Z2677⟩,⟨⟨(R Z297 u69 69),Z3966,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u57 Z2915 57)⟩,⟨⟨(R u76 Z544 76),(R Z4047 u60 60),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1313,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3184 u64 64)⟩,⟨⟨Z749,(R Z4138 u60 60),Z749,Z749⟩,Z1519,Z2401,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,Z1754,Z2693⟩,⟨⟨Z363,Z3986,Z363,Z363⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z596 76),Z4065,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1375,(R Z2220 u108 108),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z781,Z4159,Z781,Z781⟩,Z1553,Z2430,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1010 u28 28),Z1811,(R u120 Z2790 120)⟩,⟨⟨Z455,(R Z4011 u60 60),Z455,Z455⟩,Z1196,Z2020,(R u121 Z3027 121)⟩,⟨⟨Z645,Z4085,Z645,Z645⟩,(R u76 Z1430 76),(R u101 Z2317 101),Z3325⟩,⟨(R u76 Z814 76),Z1582,Z2541,Z3663⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3946,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1041,(R Z1868 u108 108),(R u120 Z2842 120)⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,(R u57 Z1242 57),(R u120 Z2053 120),(R u57 Z3112 57)⟩,⟨⟨Z695,Z4107,Z695,Z695⟩,(R u85 Z1481 85),(R u106 Z2368 106),Z3458⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,Z2636,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,(R u101 (R u65 Z1698 65) 101),Z2681⟩,⟨⟨Z309,Z3971,Z309,Z309⟩,(R u85 Z1104 85),(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨(R u76 Z548 76),Z4051,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1336 u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z760,Z4143,Z760,Z760⟩,Z1533,Z2413,Z3525⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,Z972,(R u106 Z1758 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z3992,Z400,Z400⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z605 76),Z4070,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1390,(R (R u44 (R (R Z2249 u12 12) u42 42) 44) u60 60),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z791,(R Z4166 u60 60),Z791,Z791⟩,Z1558,Z2434,Z3596⟩⟩,⟨⟨⟨Z147,Z3908,Z147,Z147⟩,(R Z1015 u28 28),Z1815,(R u120 Z2795 120)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4015,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u120 Z1215 120),(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨⟨Z656,Z4090,Z656,Z656⟩,(R u76 Z1434 76),Z2332,Z3331⟩,⟨Z818,Z1587,Z2565,Z3689⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3951,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1061 85),(R u37 Z1879 37),Z2858⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R u121 Z1265 121),(R u120 Z2057 120),(R u121 Z3132 121)⟩,⟨⟨Z707,Z4113,Z707,Z707⟩,Z1501,(R u106 Z2374 106),Z3467⟩,⟨Z897,(R Z1630 u64 64),Z2643,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,Z1724,(R u120 Z2685 120)⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,(R Z1340 u122 122),(R u44 Z2175 44),(R Z3234 u64 64)⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1539,Z2420,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,Z983,Z1796,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z3998,Z404,Z404⟩,(R u85 Z1168 85),(R u101 Z1996 101),Z2999⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4074,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,Z1421,(R u37 Z2296 37),(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u76 Z804 76),Z1562,(R Z2459 u64 64),Z3616⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3916,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1023,(R u44 Z1823 44),Z2806⟩,⟨⟨(R u106 Z492 106),Z4019,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1220,(R u120 Z2045 120),(R u121 Z3041 121)⟩,⟨⟨(R Z670 u69 69),(R Z4098 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1438,Z2345,Z3380⟩,⟨Z827,Z1596,(R Z2591 u122 122),Z3719⟩⟩,⟨⟨⟨Z247,Z3956,Z247,Z247⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z530,Z4037,Z530,Z530⟩,(R u121 Z1277 121),(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121)⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,Z1510,Z2385,Z3500⟩,⟨Z903,(R u128 Z1639 128),Z2647,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1653,(R u120 Z2674 120)⟩,⟨⟨Z288,Z3963,Z288,Z288⟩,Z1076,(R u101 Z1901 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u76 Z541 76),Z4043,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1310 u28 28),(R u121 Z2109 121),(R Z3180 u64 64)⟩,⟨⟨Z746,Z4134,Z746,Z746⟩,Z1515,Z2392,Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z957,Z1751,(R u120 Z2690 120)⟩,⟨⟨(R Z349 u69 69),Z3983,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z592 76),(R Z4062 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1365 u28 28),(R Z2217 u108 108),Z3263⟩,⟨⟨Z777,(R Z4156 u60 60),Z777,Z777⟩,Z1546,Z2427,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,Z1801,Z2771⟩,⟨⟨(R u65 Z437 65),Z4003,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1187,Z2009,(R u57 Z3014 57)⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,(R u76 Z1426 76),(R u101 Z2311 101),Z3321⟩,⟨(R u76 Z809 76),Z1572,(R u57 Z2490 57),Z3639⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3943,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1038,Z1860,(R u120 Z2837 120)⟩,⟨⟨(R u76 Z499 76),Z4025,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u120 Z1227 120),Z2050,Z3105⟩,⟨⟨Z684,Z4104,Z684,Z684⟩,(R u21 Z1467 21),(R u106 Z2362 106),Z3447⟩,⟨(R u85 (R u65 Z862 65) 85),Z1602,Z2616,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120)⟩,⟨⟨(R Z298 u69 69),Z3967,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z545 76),Z4048,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1314 u28 28),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u128 Z3187 128)⟩,⟨⟨Z753,Z4139,Z753,Z753⟩,Z1527,Z2402,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u106 Z1755 106),Z2697⟩,⟨⟨Z366,Z3987,Z366,Z366⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z597 76),Z4066,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1378,(R Z2221 u108 108),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,Z1554,Z2431,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1011 u28 28),Z1812,(R u120 Z2791 120)⟩,⟨⟨Z459,(R Z4012 u60 60),Z459,Z459⟩,Z1199,Z2022,(R u121 Z3028 121)⟩,⟨⟨Z647,Z4086,Z647,Z647⟩,Z1431,(R u101 Z2320 101),Z3326⟩,⟨(R u76 Z815 76),Z1584,Z2554,Z3665⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3947,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1044 21),(R Z1869 u108 108),Z2849⟩,⟨⟨(R u106 Z503 106),Z4029,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1245 57),(R u120 Z2054 120),(R u57 Z3117 57)⟩,⟨⟨Z697,Z4109,Z697,Z697⟩,(R u85 Z1487 85),Z2370,Z3460⟩,⟨Z883,(R Z1627 u28 28),Z2639,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z934,(R u101 (R u65 Z1703 65) 101),Z2682⟩,⟨⟨Z318,Z3972,Z318,Z318⟩,(R u85 Z1105 85),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,(R Z1337 u122 122),Z2170,Z3211⟩,⟨⟨Z765,(R Z4145 u60 60),Z765,Z765⟩,Z1536,Z2414,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,Z979,Z1761,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z3993,Z401,Z401⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z608 76),Z4071,(R u76 Z608 76),(R u76 Z608 76)⟩,Z1391,Z2276,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,Z1559,Z2435,Z3613⟩⟩,⟨⟨⟨Z151,Z3909,Z151,Z151⟩,Z1017,Z1817,Z2797⟩,⟨⟨(R u76 Z486 76),Z4016,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u120 Z1217 120),Z2042,(R u121 Z3038 121)⟩,⟨⟨Z657,Z4092,Z657,Z657⟩,Z1435,Z2339,Z3337⟩,⟨(R u76 Z820 76),Z1591,Z2583,Z3696⟩⟩,⟨⟨⟨Z186,Z3952,Z186,Z186⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z524,Z4034,Z524,Z524⟩,(R u121 Z1268 121),Z2064,(R u121 Z3137 121)⟩,⟨⟨Z713,Z4124,Z713,Z713⟩,Z1503,Z2379,Z3488⟩,⟨Z898,(R (R Z1631 u28 28) u64 64),Z2644,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,Z1728,(R u120 Z2686 120)⟩,⟨⟨Z335,(R Z3978 u60 60),Z335,Z335⟩,(R u85 Z1110 85),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,Z1341,(R u44 Z2177 44),(R Z3235 u64 64)⟩,⟨⟨Z773,Z4149,Z773,Z773⟩,Z1540,Z2421,Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,Z984,Z1797,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z3999,Z405,Z405⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u57 Z3010 57)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4076 u60 60),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1422,Z2299,(R u128 Z3313 128)⟩,⟨Z805,Z1563,(R u128 Z2464 128),Z3618⟩⟩,⟨⟨⟨Z174,Z3917,Z174,Z174⟩,Z1027,(R u44 Z1829 44),Z2823⟩,⟨⟨(R u106 Z495 106),Z4020,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1221 120),Z2046,(R u128 Z3083 128)⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,(R u76 Z1439 76),Z2349,Z3412⟩,⟨(R u21 (R u1 Z836 1) 21),Z1597,(R Z2592 u122 122),Z3721⟩⟩,⟨⟨⟨Z262,(R Z3958 u60 60),Z262,Z262⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z531,Z4038,Z531,Z531⟩,(R u121 Z1280 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z3150 121)⟩,⟨⟨Z720,(R Z4130 u60 60),Z720,Z720⟩,Z1511,Z2387,Z3501⟩,⟨Z906,(R u128 Z1642 128),Z2650,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z1659,Z2675⟩,⟨⟨Z289,Z3964,Z289,Z289⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z542 76),Z4044,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1311 u28 28),(R u106 Z2152 106),(R Z3181 u64 64)⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,Z1516,Z2394,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,Z959,(R u106 Z1752 106),(R u120 Z2691 120)⟩,⟨⟨(R Z352 u69 69),Z3984,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),Z1958,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z593 76),Z4063,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1366 u28 28),(R Z2218 u108 108),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z779,(R Z4157 u60 60),Z779,Z779⟩,Z1548,Z2428,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,Z1808,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,Z2011,(R u57 Z3015 57)⟩,⟨⟨Z622,Z4083,Z622,Z622⟩,(R u76 Z1428 76),(R u101 Z2313 101),Z3322⟩,⟨(R u76 Z810 76),Z1573,(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨Z179,Z3944,Z179,Z179⟩,Z1039,(R Z1865 u108 108),(R u120 Z2838 120)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4026,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1235,(R u120 Z2051 120),(R u57 Z3106 57)⟩,⟨⟨Z690,Z4105,Z690,Z690⟩,Z1470,(R u106 Z2366 106),Z3452⟩,⟨(R u85 (R u65 Z868 65) 85),Z1603,Z2618,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R u37 (R u1 Z1678 1) 37),(R u120 Z2679 120)⟩,⟨⟨Z300,Z3968,Z300,Z300⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z546 76),Z4049,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1317,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u128 Z3198 128)⟩,⟨⟨Z755,Z4140,Z755,Z755⟩,Z1529,Z2409,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u106 Z1756 106),Z2700⟩,⟨⟨Z370,Z3988,Z370,Z370⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z599 76),Z4067,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1388,(R u44 Z2228 44),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z786,Z4161,Z786,Z786⟩,Z1556,Z2432,Z3589⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,(R Z1013 u28 28),Z1813,(R u120 Z2792 120)⟩,⟨⟨Z465,Z4013,Z465,Z465⟩,(R Z1206 u56 56),Z2026,(R u121 Z3029 121)⟩,⟨⟨Z648,Z4088,Z648,Z648⟩,(R u76 Z1432 76),Z2325,Z3327⟩,⟨(R u76 Z816 76),Z1585,Z2562,Z3668⟩⟩,⟨⟨⟨Z183,Z3948,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),(R Z1870 u108 108),Z2851⟩,⟨⟨(R u106 Z504 106),(R Z4031 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1248 57),Z2055,(R u57 Z3118 57)⟩,⟨⟨Z701,(R Z4111 u60 60),Z701,Z701⟩,Z1496,(R u106 Z2372 106),Z3462⟩,⟨Z894,(R (R Z1628 u28 28) u64 64),Z2641,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R u101 (R u65 Z1704 65) 101),Z2683⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,(R Z1338 u122 122),(R u44 Z2171 44),(R Z3232 u64 64)⟩,⟨⟨Z768,Z4146,Z768,Z768⟩,Z1537,Z2415,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,Z980,Z1765,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,Z3994,Z402,Z402⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z612 76),Z4072,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1392,(R u37 Z2278 37),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z793,Z1560,Z2439,Z3614⟩⟩,⟨⟨⟨Z153,Z3910,Z153,Z153⟩,Z1018,Z1818,Z2798⟩,⟨⟨(R u76 Z488 76),Z4017,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R u121 Z3039 121)⟩,⟨⟨(R Z668 u69 69),Z4094,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u76 Z1436 76),Z2343,Z3339⟩,⟨(R u76 Z821 76),Z1592,(R Z2588 u122 122),Z3716⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3953,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z528,Z4035,Z528,Z528⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨⟨Z717,Z4125,Z717,Z717⟩,Z1504,Z2382,Z3491⟩,⟨Z899,(R (R Z1632 u28 28) u64 64),Z2645,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,(R Z1734 u42 42),Z2687⟩,⟨⟨Z336,Z3979,Z336,Z336⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u57 Z2929 57)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,(R Z1362 u28 28),(R u44 Z2179 44),(R Z3236 u64 64)⟩,⟨⟨Z774,(R Z4151 u60 60),Z774,Z774⟩,Z1543,Z2424,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,Z1798,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u57 Z3011 57)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4077,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R u76 Z1423 76),(R u101 Z2304 101),Z3317⟩,⟨Z806,Z1566,(R u128 Z2477 128),Z3619⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3940,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1031,Z1845,Z2824⟩,⟨⟨(R u76 Z496 76),Z4021,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R u128 Z3085 128)⟩,⟨⟨Z672,Z4100,Z672,Z672⟩,(R u76 Z1440 76),(R u106 Z2356 106),Z3424⟩,⟨(R u21 (R u1 Z842 1) 21),Z1598,(R Z2593 u122 122),Z3724⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3959,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1069 85),(R u101 Z1895 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z532,Z4040,Z532,Z532⟩,Z1282,(R u121 (R u106 Z2100 106) 121),Z3155⟩,⟨⟨Z723,Z4131,Z723,Z723⟩,Z1512,Z2388,Z3505⟩,⟨Z920,(R u128 Z1645 128),Z2651,Z3783⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
