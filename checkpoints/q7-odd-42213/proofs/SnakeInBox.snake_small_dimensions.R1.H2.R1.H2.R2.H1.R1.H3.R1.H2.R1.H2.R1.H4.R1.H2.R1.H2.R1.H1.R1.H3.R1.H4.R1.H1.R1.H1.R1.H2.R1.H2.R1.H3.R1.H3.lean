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
private def s2298061 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11879702673) (lf 140202699612319) (lf 141838207991812)) (node (lf 927828394321764486) (lf 35738356146207) (lf 1007715) (lf 927828394321764486)) (node (lf 120407194837147) (lf 5436416069) (lf 3440927) (lf 120407194837147)) (node (lf 368677) (lf 14027432081) (lf 3482023) (lf 368677))) (node (node (lf 4764917767) (lf 1387141673934684180) (lf 9445746397716005126304) (lf 4764917767)) (node (lf 1243008891726479364) (lf 140200686117039) (lf 8658051181) (lf 1243008891726479364)) (node (lf 121506572230805) (lf 5436448837) (lf 3522869) (lf 121506572230805)) (node (lf 1035927981531652230) (lf 122609976533143) (lf 3441023) (lf 1035927981531652230))) (node (node (lf 110510650499207) (lf 105565532897448) (lf 7047274537) (lf 110510650499207)) (node (lf 10671546515) (lf 141300197728441) (lf 1153061708313116862) (lf 10671546515)) (node (lf 8191210140627843072142) (lf 5436465223) (lf 3293509) (lf 8191210140627843072142)) (node (lf 3288703013) (lf 6241869853) (lf 1638472) (lf 3288703013))) (node (node (lf 9887797121270329483268) (lf 4362575917) (lf 17114718439) (lf 9887797121270329483268)) (node (lf 7896026205551422750854) (lf 1630279) (lf 3293443) (lf 7896026205551422750854)) (node (lf 12953329823) (lf 53331750412361) (lf 3408225) (lf 12953329823)) (node (lf 4228243495) (lf 69825498701855) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 9798992004) (lf 12953460909) (lf 140202699514015) (lf 9798992004)) (node (lf 7674638247921714299016) (lf 69823216705591) (lf 679987) (lf 7674638247921714299016)) (node (lf 102815008776339) (lf 936859236700815496) (lf 3408169) (lf 102815008776339)) (node (lf 1368103) (lf 15101206673) (lf 3449251) (lf 1368103))) (node (node (lf 13355786375) (lf 11437512780695877238806) (lf 1603340847951921220) (lf 13355786375)) (node (lf 10537312389) (lf 105015642808479) (lf 1711438235333001276) (lf 10537312389)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 3473719) (lf 8117414157133615890572)) (node (lf 10920940888539839889416) (lf 14430027926) (lf 1179664) (lf 10920940888539839889416))) (node (node (lf 9731907717) (lf 12819341499) (lf 15638257833) (lf 9731907717)) (node (lf 12282224791) (lf 9445602264933595480224) (lf 8658083905) (lf 12282224791)) (node (lf 53328528793629) (lf 7449862223) (lf 3293515) (lf 53328528793629)) (node (lf 7315365933) (lf 123709890977949) (lf 2080894) (lf 7315365933))) (node (node (lf 112711552868493) (lf 4094009373) (lf 17114718383) (lf 112711552868493)) (node (lf 87970997764232) (lf 127008023060679) (lf 3514795) (lf 87970997764232)) (node (lf 12953329821) (lf 53331750363153) (lf 3375461) (lf 12953329821)) (node (lf 12819226791) (lf 69825364353055) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 12953460881) (lf 9371950412022486253726) (lf 4630683653)) (node (lf 1543675923) (lf 69823216607263) (lf 8523800631) (lf 1543675923)) (node (lf 981886983818403986) (lf 745549) (lf 3244331) (lf 981886983818403986)) (node (lf 56628540203047) (lf 14832672917) (lf 3391869) (lf 56628540203047))) (node (node (lf 11208417415) (lf 104465954168998) (lf 108203214782563847118798918) (lf 11208417415)) (node (lf 1237015) (lf 1581121) (lf 115457138711704186634616894) (lf 1237015)) (node (lf 86441664369572614550798358) (lf 14832771277) (lf 3522875) (lf 86441664369572614550798358)) (node (lf 8560118009301034123400) (lf 1794139) (lf 105563719991326) (lf 8560118009301034123400))) (node (node (lf 11342585993) (lf 1548349) (lf 892973) (lf 11342585993)) (node (lf 14429905047) (lf 5167980613) (lf 17249067201) (lf 14429905047)) (node (lf 35736342732817) (lf 14966972615) (lf 3342675) (lf 35736342732817)) (node (lf 12684992677) (lf 123709890863261) (lf 12684992677) (lf 12684992677))) (node (node (lf 17043571204103) (lf 103916332482716) (lf 1153052362330144976) (lf 17043571204103)) (node (lf 101165808386184) (lf 127008023044231) (lf 3178773) (lf 101165808386184)) (node (lf 12953329809) (lf 114912858284177) (lf 3539301) (lf 12953329809)) (node (lf 35737416622121) (lf 123710025162959) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 1105927) (lf 3959873587) (lf 123710025212113) (lf 1105927)) (node (lf 84672462880915) (lf 106115691372719) (lf 1040507) (lf 84672462880915)) (node (lf 51129505521685) (lf 1794253) (lf 3391797) (lf 51129505521685)) (node (lf 100616656707719) (lf 6376054807) (lf 3539325) (lf 100616656707719))) (node (node (lf 1122313) (lf 106115288719529) (lf 130857454854342) (lf 1122313)) (node (lf 47830836371463) (lf 96718788228421268288176160) (lf 140203773386943) (lf 47830836371463)) (node (lf 122606218043535) (lf 15906611405) (lf 3440961) (lf 122606218043535)) (node (lf 1532077) (lf 14832853147) (lf 1376296) (lf 1532077))) (node (node (lf 1155085) (lf 4362575917) (lf 69826438291535) (lf 1155085)) (node (lf 100615985488007) (lf 112713432342661) (lf 3187075) (lf 100615985488007)) (node (lf 10805829789) (lf 14966972559) (lf 3342681) (lf 10805829789)) (node (lf 15906218125) (lf 53332690034775) (lf 15906218125) (lf 15906218125))) (node (node (lf 87420906365063) (lf 69823350956091) (lf 1153052362061512880) (lf 87420906365063)) (node (lf 50029859676187) (lf 1035945575865442438) (lf 3490077) (lf 50029859676187)) (node (lf 8265006124671624773776) (lf 123709085556937) (lf 3539303) (lf 8265006124671624773776)) (node (lf 35737416572945) (lf 123710025097375) (lf 35737416572945) (lf 35737416572945))))) (node (node (node (node (lf 1106053) (lf 97318390276241) (lf 140202699579599) (lf 1106053)) (node (lf 927837190414786694) (lf 69823350956079) (lf 1007699) (lf 927837190414786694)) (node (lf 102814874558611) (lf 114912455598217) (lf 3490079) (lf 102814874558611)) (node (lf 303109) (lf 15101206729) (lf 3359091) (lf 303109))) (node (node (lf 9597689991) (lf 169328817504276) (lf 1153045214564843680) (lf 9597689991)) (node (lf 10537312403) (lf 140200686117023) (lf 7315628093) (lf 10537312403)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 3359031) (lf 6936696433977169445004)) (node (lf 1384489) (lf 14899929286) (lf 3539327) (lf 1384489))) (node (node (lf 11342520455) (lf 4228358203) (lf 57731273269289) (lf 11342520455)) (node (lf 12282159251) (lf 7121298999747529801888) (lf 140203706269886) (lf 12282159251)) (node (lf 1318945) (lf 7449747535) (lf 3342661) (lf 1318945)) (node (lf 4094042157) (lf 6510321693) (lf 1753174) (lf 4094042157))) (node (node (lf 86321394720901) (lf 4362575901) (lf 16040911055) (lf 86321394720901)) (node (lf 12416458903) (lf 56630687899719) (lf 3326211) (lf 12416458903)) (node (lf 15100813471) (lf 53331750412305) (lf 3490145) (lf 15100813471)) (node (lf 7449468967) (lf 52232909938719) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 11879686289) (lf 9371954918371161194702) (lf 1409359877)) (node (lf 7674638256168252850316) (lf 69823216705567) (lf 13651140118577370775602) (lf 7674638256168252850316)) (node (lf 837756402579759250) (lf 1044945627757707400) (lf 3457321) (lf 837756402579759250)) (node (lf 30239724216359) (lf 6107619411) (lf 3187075) (lf 30239724216359))) (node (node (lf 10134610055) (lf 93696104730988573316399126) (lf 1603340847951921188) (lf 10134610055)) (node (lf 1286293) (lf 140200551833775) (lf 1711438234393477180) (lf 1286293)) (node (lf 1302559) (lf 7315628109) (lf 3506487) (lf 1302559)) (node (lf 10920940892388331913224) (lf 122060220711062) (lf 86871887822876) (lf 10920940892388331913224))) (node (node (lf 110510650499205) (lf 12685107355) (lf 15638012073) (lf 110510650499205)) (node (lf 14429708439) (lf 9445602264933327044768) (lf 70927023611969) (lf 14429708439)) (node (lf 35736342749201) (lf 7449731087) (lf 3391821) (lf 35736342749201)) (node (lf 12685025453) (lf 14832853149) (lf 12685025453) (lf 12685025453))) (node (node (lf 95118293049477) (lf 106115557187741) (lf 140203773452495) (lf 95118293049477)) (node (lf 101165808402580) (lf 118210990497927) (lf 3547567) (lf 101165808402580)) (node (lf 15100813469) (lf 12396576851988690042896) (lf 3391845) (lf 15100813469)) (node (lf 11745419407) (lf 123710025195735) (lf 11745419407) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 450611) (lf 1843297) (lf 10000343173)) (node (lf 10134659219) (lf 106115691405495) (lf 7986798679) (lf 10134659219)) (node (lf 981886983952621714) (lf 745551) (lf 3309867) (lf 981886983952621714)) (node (lf 56628540137479) (lf 14765555860) (lf 3416479) (lf 56628540137479))) (node (node (lf 13355901063) (lf 104465954168982) (lf 108203214782563847118798886) (lf 13355901063)) (node (lf 30238650327059) (lf 11806208975238779502624) (lf 115457138711704186097745982) (lf 30238650327059)) (node (lf 86441664369572614550798350) (lf 15906513101) (lf 3350935) (lf 86441664369572614550798350)) (node (lf 8560118009301034107016) (lf 6376104027) (lf 123155906297886) (lf 8560118009301034107016))) (node (node (lf 13490069641) (lf 4362575931) (lf 15906480301) (lf 13490069641)) (node (lf 100615985488019) (lf 4899512325) (lf 141304358772929) (lf 100615985488019)) (node (lf 53328528777233) (lf 16040714439) (lf 3359063) (lf 53328528777233)) (node (lf 15906218149) (lf 14832738461) (lf 15906218149) (lf 15906218149))) (node (node (lf 25840603766799) (lf 1564735) (lf 1153052362330144944) (lf 25840603766799)) (node (lf 1269787) (lf 1035945575865450695) (lf 3277079) (lf 1269787)) (node (lf 15100813457) (lf 15101206735) (lf 3359079) (lf 15100813457)) (node (lf 35737416622097) (lf 140202833862871) (lf 35737416622097) (lf 35737416622097)))) (node (node (node (lf 4764803079) (lf 169328817618980) (lf 1153045214564942032) (lf 4764803079)) (node (lf 1220629) (lf 106115691372703) (lf 1007707) (lf 1220629)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 3424565) (lf 85837127663781805736280084)) (node (lf 127005875314855) (lf 5839052823) (lf 3359103) (lf 127005875314855))) (node (node (lf 40134925950983) (lf 12953526455) (lf 130857454854310) (lf 40134925950983)) (node (lf 47832447049751) (lf 11806492703664705503264) (lf 140754603065566) (lf 47832447049751)) (node (lf 7010483411371519295630) (lf 14832738445) (lf 3522881) (lf 7010483411371519295630)) (node (lf 1532079) (lf 14967070875) (lf 1490998) (lf 1532079))) (node (node (lf 15944059559941) (lf 4362575901) (lf 69826438291503) (lf 15944059559941)) (node (lf 118208171532423) (lf 13490495621) (lf 3227907) (lf 118208171532423)) (node (lf 88521357631633) (lf 16040714383) (lf 3490139) (lf 88521357631633)) (node (lf 3288719399) (lf 53332690001999) (lf 3288719399) (lf 3288719399))) (node (node (lf 96217938927759) (lf 35738356211759) (lf 1007735) (lf 96217938927759)) (node (lf 10404369013426501148690) (lf 1646665) (lf 3522845) (lf 10404369013426501148690)) (node (lf 1351717) (lf 14027432137) (lf 3211631) (lf 1351717)) (node (lf 11879702697) (lf 140202833862815) (lf 11879702697) (lf 11879702697))))) (node (node (node (node (lf 1204357) (lf 11879686313) (lf 122609976598687) (lf 1204357)) (node (lf 927837191354310790) (lf 69823350956063) (lf 1007667) (lf 927837191354310790)) (node (lf 120407060603027) (lf 128106595131529) (lf 3522847) (lf 120407060603027)) (node (lf 95119098552453) (lf 123709085524113) (lf 3539315) (lf 95119098552453))) (node (node (lf 10134560903) (lf 11437512784544503578662) (lf 1153045214430625952) (lf 10134560903)) (node (lf 1220755) (lf 105015911309471) (lf 1711438235333132380) (lf 1220755)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 3408183) (lf 8117288054694580748428)) (node (lf 26940786663461) (lf 122060220711062) (lf 85771570872336) (lf 26940786663461))) (node (node (lf 13490004103) (lf 8254906427) (lf 7047028777) (lf 13490004103)) (node (lf 14429642899) (lf 9445602264933595545776) (lf 2105473) (lf 14429642899)) (node (lf 18144022470673) (lf 6375989319) (lf 3195211) (lf 18144022470673)) (node (lf 7315267629) (lf 6241755165) (lf 1835104) (lf 7315267629))) (node (node (lf 95118293082253) (lf 499757) (lf 16040911023) (lf 95118293082253)) (node (lf 12416458901) (lf 118211393167559) (lf 3350935) (lf 12416458901)) (node (lf 123705863954577) (lf 44535388905489) (lf 3514795) (lf 123705863954577)) (node (lf 7449600047) (lf 52232641437727) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 12953460905) (lf 8265145767599913156766) (lf 4630585349)) (node (lf 7674638256168252850312) (lf 69823216672815) (lf 8523800679) (lf 7674638256168252850312)) (node (lf 981871590655615122) (lf 1044949476249747592) (lf 3522857) (lf 981871590655615122)) (node (lf 30239321546759) (lf 6107586579) (lf 3219847) (lf 30239321546759))) (node (node (lf 11208351879) (lf 105015642742935) (lf 1603338648525766692) (lf 11208351879)) (node (lf 1220741) (lf 7084410014100092207262) (lf 115457138711704186634747998) (lf 1220741)) (node (lf 34636696870935) (lf 100344827939109294114897932) (lf 3522871) (lf 34636696870935)) (node (lf 6789194545579406164104) (lf 6510272585) (lf 123155772080156) (lf 6789194545579406164104))) (node (node (lf 11342520453) (lf 12819325083) (lf 128108541313192) (lf 11342520453)) (node (lf 12282159239) (lf 9445602263833815416992) (lf 8657838145) (lf 12282159239)) (node (lf 53328528793617) (lf 14027448519) (lf 3178833) (lf 53328528793617)) (node (lf 11879686285) (lf 15101305037) (lf 11879686285) (lf 11879686285))) (node (node (lf 112711552966797) (lf 106115557073053) (lf 1144045712428351662) (lf 112711552966797)) (node (lf 101165137297544) (lf 127007083520135) (lf 3383707) (lf 101165137297544)) (node (lf 123705863938193) (lf 123709085573321) (lf 3424613) (lf 123705863938193)) (node (lf 16040452239) (lf 140202833862875) (lf 16040452239) (lf 16040452239)))) (node (node (node (lf 13221568645) (lf 483379) (lf 6510321697) (lf 13221568645)) (node (lf 10403094675) (lf 106115691405471) (lf 7986798647) (lf 10403094675)) (node (lf 1286173) (lf 181425459019852) (lf 3326251) (lf 1286173)) (node (lf 100617059377319) (lf 1761367) (lf 3441021) (lf 100617059377319))) (node (node (lf 13356032135) (lf 101167352037526) (lf 108203214755541699262988326) (lf 13356032135)) (node (lf 47832446984211) (lf 11806492703664705601584) (lf 115457138711701987074490430) (lf 47832446984211)) (node (lf 86441664369572614550765582) (lf 15906480325) (lf 3375425) (lf 86441664369572614550765582)) (node (lf 163831125229612) (lf 104576584825608357357961242) (lf 1294366) (lf 163831125229612))) (node (node (lf 13490266249) (lf 4362575931) (lf 15906472108) (lf 13490266249)) (node (lf 118208171532435) (lf 1459208065542299652) (lf 17248821441) (lf 118208171532435)) (node (lf 53330676293661) (lf 13893165199) (lf 3408215) (lf 53330676293661)) (node (lf 12684992653) (lf 1008927827197264028) (lf 12684992653) (lf 12684992653))) (node (node (lf 43432789811215) (lf 35738356244535) (lf 1071986469257216176) (lf 43432789811215)) (node (lf 17044376608787) (lf 1035941177416278150) (lf 3293467) (lf 17044376608787)) (node (lf 15101075617) (lf 123709085573265) (lf 3408231) (lf 15101075617)) (node (lf 35737416605737) (lf 123710025162911) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 1543626759) (lf 169328817618964) (lf 1013431976714698912) (lf 1543626759)) (node (lf 1946329107) (lf 140200686117047) (lf 1007675) (lf 1946329107)) (node (lf 85837127663781805736280076) (lf 14631420108) (lf 3473717) (lf 85837127663781805736280076)) (node (lf 127005875298439) (lf 47834326425623) (lf 3383707) (lf 127005875298439))) (node (node (lf 40134926016521) (lf 12416639145) (lf 1071984270166769830) (lf 40134926016521)) (node (lf 47832446984199) (lf 11806492703664571285536) (lf 140754603065534) (lf 47832446984199)) (node (lf 8191075032088930599054) (lf 15906480269) (lf 3547567) (lf 8191075032088930599054)) (node (lf 12483674284) (lf 122060556427418) (lf 123158187999296) (lf 12483674284))) (node (node (lf 24740957921293) (lf 532541) (lf 1648378493358686254) (lf 24740957921293)) (node (lf 118209782210711) (lf 13758931077) (lf 3252619) (lf 118209782210711)) (node (lf 106113677910173) (lf 8781650092566125265038) (lf 3318163) (lf 106113677910173)) (node (lf 4228259887) (lf 69825498701911) (lf 4228259887) (lf 4228259887))) (node (node (lf 113810124972175) (lf 35738356211743) (lf 974931) (lf 113810124972175)) (node (lf 87421711769747) (lf 4899528773) (lf 3359007) (lf 87421711769747)) (node (lf 2751766533) (lf 114912724066449) (lf 3285391) (lf 2751766533)) (node (lf 106114751783057) (lf 140202699612375) (lf 106114751783057) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 106114751766673) (lf 140202699579551) (lf 1204359)) (node (lf 7674566190327676371080) (lf 34638576148511) (lf 811059) (lf 7674566190327676371080)) (node (lf 120409073885339) (lf 1044949476249747652) (lf 3375401) (lf 120409073885339)) (node (lf 11544076420) (lf 14027399313) (lf 3252619) (lf 11544076420))) (node (node (lf 11208302727) (lf 11437512784544503578646) (lf 843875) (lf 11208302727)) (node (lf 10537312403) (lf 140200551866551) (lf 1711438235333132348) (lf 10537312403)) (node (lf 8117414157133615939732) (lf 5436448781) (lf 3424567) (lf 8117414157133615939732)) (node (lf 10920940892388331929636) (lf 14899929238) (lf 86871082516496) (lf 10920940892388331929636))) (node (node (lf 110512261111943) (lf 94905178124558541550665754) (lf 15638257865) (lf 110512261111943)) (node (lf 10671546503) (lf 9445602264933595545760) (lf 8658083937) (lf 10671546503)) (node (lf 35736342749213) (lf 7449731143) (lf 3244363) (lf 35736342749213)) (node (lf 7315234853) (lf 15101305051) (lf 1884262) (lf 7315234853))) (node (node (lf 112710479126669) (lf 499741) (lf 17114718415) (lf 112710479126669)) (node (lf 12416360585) (lf 127007486189767) (lf 3416479) (lf 12416360585)) (node (lf 10805813393) (lf 53331750395921) (lf 3539297) (lf 10805813393)) (node (lf 12819243183) (lf 69825364418591) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 9371954918371161129118) (lf 2483200005)) (node (lf 7674638256168252833928) (lf 69823216672799) (lf 8523800663) (lf 7674638256168252833928)) (node (lf 981886983952629915) (lf 1044949476249731208) (lf 3162411) (lf 981886983952629915)) (node (lf 56628540153895) (lf 1522266157846519826) (lf 3375485) (lf 56628540153895))) (node (node (lf 13355835527) (lf 855785096552431766) (lf 1892455) (lf 13355835527)) (node (lf 10537312389) (lf 9371806279240076607646) (lf 115457138711704186634747966) (lf 10537312389)) (node (lf 86441664234464075638292494) (lf 14027432133) (lf 3391803) (lf 86441664234464075638292494)) (node (lf 8560081976655523119240) (lf 23086153800) (lf 1277980) (lf 8560081976655523119240))) (node (node (lf 13490004101) (lf 104466222637210) (lf 893005) (lf 13490004101)) (node (lf 14429642887) (lf 1613893) (lf 17249067233) (lf 14429642887)) (node (lf 53330676293663) (lf 14966989007) (lf 3342673) (lf 53330676293663)) (node (lf 15906250925) (lf 15101304989) (lf 15906250925) (lf 15906250925))) (node (node (lf 918828892453707908) (lf 105565801365676) (lf 17248886961) (lf 918828892453707908)) (node (lf 101165808402568) (lf 127008023109831) (lf 3326221) (lf 101165808402568)) (node (lf 123708011454621) (lf 14027448521) (lf 3457381) (lf 123708011454621)) (node (lf 1450033) (lf 123710025195679) (lf 1450033) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 417811) (lf 106390194929471084095471648) (lf 13221601413)) (node (lf 10403111059) (lf 140200686117051) (lf 7986667575) (lf 10403111059)) (node (lf 51129237069845) (lf 1695949) (lf 3375413) (lf 51129237069845)) (node (lf 127005338443943) (lf 5839151127) (lf 3506557) (lf 127005338443943))) (node (node (lf 7305658333200028598407) (lf 104465886920854) (lf 131407143297191) (lf 7305658333200028598407)) (node (lf 30238650327047) (lf 11806492703664705601568) (lf 141304358756543) (lf 30238650327047)) (node (lf 88521357582479) (lf 13758931085) (lf 3408193) (lf 88521357582479)) (node (lf 1433773) (lf 14967087323) (lf 123156577386536) (lf 1433773))) (node (node (lf 7379454313395251101828) (lf 499771) (lf 1957999) (lf 7379454313395251101828)) (node (lf 118209782145171) (lf 13758963909) (lf 3162371) (lf 118209782145171)) (node (lf 53330676293649) (lf 16040845519) (lf 3178841) (lf 53330676293649)) (node (lf 15906349229) (lf 1826911) (lf 15906349229) (lf 15906349229))) (node (node (lf 43432789794823) (lf 35738356244511) (lf 1153052362329948336) (lf 43432789794823)) (node (lf 32437673631771) (lf 1035945575462789254) (lf 3440925) (lf 32437673631771)) (node (lf 123708011454609) (lf 14027448465) (lf 3457383) (lf 123708011454609)) (node (lf 35737416605713) (lf 140202833862863) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 2617434119) (lf 169328146415636) (lf 1153045214564941984) (lf 2617434119)) (node (lf 1946329093) (lf 106115691307167) (lf 8255135803) (lf 1946329093)) (node (lf 85837127663781805736230924) (lf 1679437) (lf 3506485) (lf 85837127663781805736230924)) (node (lf 1035923583082487942) (lf 103367511432038389123694614) (lf 3408255) (lf 1035923583082487942))) (node (node (lf 9731907719) (lf 12953526441) (lf 7047274569) (lf 9731907719)) (node (lf 10256777031044682629126) (lf 106115557171377) (lf 140754602934462) (lf 10256777031044682629126)) (node (lf 8191210140627843104918) (lf 1695823) (lf 3227973) (lf 8191210140627843104918)) (node (lf 1417261) (lf 1810525) (lf 1572928) (lf 1417261))) (node (node (lf 42333143965709) (lf 35738221912093) (lf 1648386740299874350) (lf 42333143965709)) (node (lf 118209782145159) (lf 112163609419908) (lf 3260675) (lf 118209782145159)) (node (lf 10805829777) (lf 1712209) (lf 3375457) (lf 10805829777)) (node (lf 7449485359) (lf 53332690001951) (lf 7449485359) (lf 7449485359))) (node (node (lf 113810124955783) (lf 69823350956087) (lf 974899) (lf 113810124955783)) (node (lf 102815008792731) (lf 40136939708425) (lf 3408159) (lf 102815008792731)) (node (lf 335909) (lf 15101206733) (lf 3342703) (lf 335909)) (node (lf 12953460911) (lf 122610245099679) (lf 12953460911) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172e0a3827d056d 0xa3c2e6c4990961 0xa840de45cf8922 0x120c2584297852e) (w 0x164c2b5447d88fa 0x174620183a28ad7 0x148a2a9c59d0aa5 0x131c2e745d38b3a)) (q (w 0x164c2c845d587c2 0x16e22ecc5610baf 0xfc02185a903f2 0x2ec10982268bb7) (w 0x177e06583a68bbb 0x163c2f0c59d0b35 0xf9c25484b10bc7 0x6f22f2c499091e))) (q (q (w 0x3ba14ac295053e 0x109c218429f82c2 0x146c2c484f68bcf 0x17ae2c985368bd3) (w 0x16e22f6c58d0a89 0x17c62df85ef847e 0x3bc0ba81610b65 0xa8c09d423f847e)) (q (w 0x166c2ce855e8be7 0x13b42c1848a8abf 0x17d6269841e8b07 0x16f228dc5890a35) (w 0x16c211fc5b7047e 0x3bc11f817502c6 0x47c2f48220847f 0x158e2b285628b63)))) (q (q (q (w 0xea22dbc5eb0a31 0xfd41d345bd85d2 0x17ce0b085f28bd3 0xeae20382eb0755) (w 0x14d22fbc27f0961 0x174c29a45f98b3a 0x14e428d82228bf7 0xb5c1c945398566)) (q (w 0x148e29182248bfb 0x13e22ffc3830849 0x15742a444e989d2 0x13e60da83150a26) (w 0x8ca300c2eb0011 0xa8c165460384e6 0x139428a460582c2 0x121c2164515836a))) (q (q (w 0x181e24785c8890f 0x173a2efc4070bbd 0xc322afc4170abe 0x1462304c30b065e) (w 0x8f42dd460b8b26 0xf4c05383928c1b 0xa9c0de460f85ae 0x166e2fc859a8c23)) (q (w 0x5642d945f98576 0x5ac07445b382d6 0x18561fa83a48c27 0x15a42b9c59d0ae5) (w 0x25409d4617886a 0x144e28981b4812b 0xfee0b183fb0845 0xef230cc33508e1))))) (q (q (q (q (w 0xf0c08f461b820a 0x187e2fd82b68c3b 0x1652310c51b0b29 0x188425446238b12) (w 0x12a2312c2230c43 0xf4c2fe46278786 0x18ae02980e88c53 0x163a316c05301dd)) (q (w 0x124425482250ba6 0x892317c49904fe 0x187c112463184fe 0x1642319c49104fe) (w 0x14222f5c2b70bd6 0x3c231ac5190b26 0x13ac2cc46378152 0xdec18746398952))) (q (q (w 0x188410d463b85ae 0x15ea310c2670786 0x17b622e83150bda 0x149e2d085890a4d) (w 0x136a2d0c4b1044a 0x18f600085110b0e 0x18fe27385910951 0x892320c2130435)) (q (w 0x139427146438426 0x13960bf81a689c7 0x12441f0828f0b41 0xb1a322c499098e) (w 0x17ac25446478526 0x192e2db82b68c93 0x73c238464d843a 0x125c2ee464f88f2)))) (q (q (q (w 0x11c432784548bbb 0x137426d800088e3 0x1376276852289b7 0x11cc23c833308a9) (w 0x148e07f813e89db 0x14b2286c4eb0a19 0x13ac290452d89d6 0x148631e81b489d7)) (q (w 0xc52288c5110369 0x4041de45478a8e 0x1244318463d8802 0x194624284b08c63) (w 0x135e26c84d70001 0xaf209fc0fd027d 0x160428544d98a6e 0x194e10982288a17))) (q (q (w 0x192231cc6390a75 0x6a232ac49904fe 0x190a32bc17f088a 0x194045461f8c3e) (w 0x196e24284a88cb3 0x14642c8865d843a 0x82c04544e789ce 0x164607e80988a33)) (q (w 0x147c32e465f814e 0x124043465d8b2e 0x198e08081268cc3 0x86a332c27d0c85) (w 0x18c330464b8c96 0x199e125826e8cc3 0xaf2334c1eb0105 0xb3c1c9466b83f2)))))) (q (q (q (q (q (w 0x19be1a6841c8cdb 0x19c61f382850961 0xcce23c833308e5 0x2320f5c1eb0109) (w 0x3e427c467380f6 0x188c2b6467581ee 0xe8a33bc4a70c47 0xfac1d1467987e2)) (q (w 0x19f606b80088cf7 0x9ae135826d0379 0x8d233fc2090379 0x13e2340c033006a) (w 0xc3a22cc45908b6 0xf9c2e7445b8706 0xb3414c826a8b9f 0x9ac32346838596))) (q (q (w 0x1a0c10481ff037a 0x1a0e1bc84248c8f 0xa522b6c5890ad9 0xa5616382cd0412) (w 0x108a2bbc5810aed 0xfc4211458986e6 0xf2420f468586e6 0x13c31b468787d6)) (q (w 0x1a2e03986748d13 0x3d403880730a41 0x514098813501ee 0x15be2c0856e80e3) (w 0x4e077801301d5 0xb3414982990cfd 0xa4c0de4581858e 0x19fe07f81268527)))) (q (q (q (w 0x2346c4610975 0x17433a44e389c6 0x9a40a2811b023e 0x4c403a80730cea) (w 0x51427b8501026a 0x47e0ce823480e7 0x1792134c07b0281 0x184227bc4c9050a)) (q (w 0x109c21942ab8556 0x18461f983a68a03 0x16002800301c1 0xae4070c53d0a75) (w 0x109c21a42b98b46 0x12a229dc49305c6 0xc32347c4990992 0x9c2348c383088e))) (q (q (w 0x19c2349c1b70376 0x123c14284990572 0x141629e85048573 0x1a4234ac499095d) (w 0x1264338469185da 0x19c414285f88ce3 0x7ae01681ea8bf3 0xeaa016c02d0cd1)) (q (w 0x59c33043ab81b6 0x14ee21f853a8cc3 0x19c22fbc4910bed 0x12442d04669891e) (w 0x195626486548b43 0x18ba2fcc48f0bf1 0x1384000462f8992 0x626f800089c3))))) (q (q (q (q (w 0x91a0dac50f0369 0x14c412344df8a5e 0x143e2a28314848f 0xcb218ac5490629) (w 0x15441c7432d8a96 0xed62ad83b4871f 0x13f2245c5850915 0x164c26f44fd8b3a)) (q (w 0xcb62c9832c89bf 0xed2281c5650a05 0x14f427d43b58aca 0x91e29e824689f7) (w 0x143a0dac58b0369 0x161c29f450f8b1a 0x62be80008a5f 0x150227ac55d09e9))) (q (q (w 0x157427045318aba 0xc562ae831489c3 0x19a2277c53309dd 0x13242fc45338992) (w 0x17742fd82b28a7b 0x121c10d42b384fa 0x114348448782fe 0x85c10a85208a7f)) (q (w 0x5f6111821d02fa 0x1506305856b090d 0x151606680c30011 0x152613e80bb044d) (w 0xcb22a5c2ab0465 0xf14168805f06ca 0xdcc20d42d1889e 0x1a2c09a432d87ee)))) (q (q (q (w 0x4d609a80750262 0xb2a159c25b0565 0x81c14943658542 0x7f616682c703fa) (w 0x1402103c5d50b91 0x35404c42c7831e 0x156e1fe831c8aa3 0x17422aec18f0869)) (q (w 0xffc18e456585ca 0x12c047457d880a 0xa8c164458580c6 0xcdc00b82de8593) (w 0x162e24e84a88b0f 0xc722c6c2db061d 0x36c004459387a6 0x37c33e40db81aa))) (q (q (w 0x7740ef84ae8b3b 0xb2626882c88bf3 0x150e16a84e30a85 0x70c25546698022) (w 0x162e12a858a8ce3 0x1402010c0210869 0x820edc1df03b6 0xc441b54021803e)) (q (w 0x118426041df8626 0x111c17484388623 0x9dc15b431388c2 0x3c0d4450184aa) (w 0x19c60e286708cfb 0x8da261c4610985 0x13bc2a7468b81ba 0x186193806106d6))))))) (q (q (q (q (q (q (w 0xc9e26882a3097d 0x10ea1b5c57f08b9 0x153e22384ef88c2 0x1a460f881f50a25) (w 0xea234bc59d074d 0x1a6617580df81be 0xc741bd82d70611 0xe8c1d483fd004a)) (q (w 0xada34dc2eb0aca 0x6240d4469d81c2 0x11ec259469f846e 0x15f41d244b3896a) (w 0x125416344b581b6 0x134414b84be8afb 0x82414b84bc8d43 0x178425846a389a2))) (q (q (w 0x129431184288d4b 0x10d2190c44f0642 0x109c22082c7068e 0xcca163c18f092a) (w 0x1184351844708c2 0x4dc044434789a2 0xdec18e4137811e 0x17ac347442986de)) (q (w 0x15e62968578894b 0x13341e182630c91 0x137626e85068bd7 0x82610481ff0379) (w 0x1572311c2e50639 0x174c113455d892a 0xb6418746498a6a 0xb9420283a28d4f)))) (q (q (q (w 0xc3400a8306880b 0x1aa60128308860f 0x12f2355c4990959 0x1ec04546ad88d2) (w 0x644112407b8402 0x8a2357c49504f6 0xd0421846b18326 0x15ec22f46b38686)) (q (w 0x15ee197831c88bf 0x10e235ac3fd0745 0x129a35bc461088e 0x133c20f46b984ba) (w 0x1af606880ea8d77 0xbd2351c4610d45 0x32c2f446bf8052 0x17662ec84168bd3))) (q (q (w 0x167a360c0d1074d 0x99c2e684990c7e 0x3441d4463f8786 0x1b161a882f48d87) (w 0x3ba363c3a9074e 0xfc0af86c9818e 0x181626886048d97 0xb12366c48f0b99)) (q (w 0x19c415e46cf83fe 0xe0c211467184c2 0x129626484a48da3 0x1b4e05782db0725) (w 0x902337c3f10cdd 0x1b5607480eb00aa 0x130236bc16101d5 0x15c2260c4670812))))) (q (q (q (q (w 0xd441d446d989d6 0x57c3154351874e 0x174617785d08c57 0x17da324c649056d) (w 0xe9a2fbc4990992 0xea236dc3a30066 0xdfc21246dd8062 0x1b861ee85f68dbf)) (q (w 0x106a371c2130439 0x79c23b46e587e6 0x1ba60ba84228dcf 0x11e2375c0b1044d) (w 0x68c226436f86de 0x11e60aa82b6889b 0x3b2376c273046d 0xa436146ef815a))) (q (q (w 0x1bc618c840e8d87 0xada082c1050131 0x12c18446f384ba 0x44612681108097) (w 0x8bc01580c90101 0x4f2015c02d0476 0x99c313402d8222 0x71c25540818932)) (q (w 0x175c30582650436 0x6dc0dd826e8223 0x71e0a382b68377 0x9be1c481730119) (w 0x8a2313c6c301dd 0x5d416546f58a5a 0x134423084ec8def 0xdbe233836e8df3)))) (q (q (q (w 0x1092336c09b0cd9 0x3142de46fb869e 0x5cc1c484228dfb 0x4a42c383928dff) (w 0xcb6267832c8b0f 0xaca2a4c4970a91 0x5542f542b3828e 0xc8619183208bd7)) (q (w 0x18fa15cc4c90571 0x11042be4323898e 0x20626380808afb 0x18fe213817f0859) (w 0x90c04880210a41 0x69c10f821b03ba 0x143427586430452 0x63c24a82130a5a))) (q (q (w 0x69c0e1821a8487 0x84c28684eb0486 0x13740d341c3831e 0x125422081db03ca) (w 0x13820edc57d031e 0x8a400880210122 0x15ac2e9821f085a 0x84c28485070c16)) (q (w 0x11040bf8495084e 0x2c10f4021831e 0x24610984eb0386 0x3417f832905a9) (w 0x2442b8842d0856 0x144c29880210352 0x12540c78441086a 0x5fc10981db084e)))))) (q (q (q (q (q (w 0x127c1c6848a8043 0x151c29782d48387 0x70c2a141db8652 0xca40e2802103b6) (w 0x15c4216842b05fe 0x6c0d382c70122 0x63c22084350352 0x87a00dc427092a)) (q (w 0x1b6421640918306 0xb8c21841a7843e 0x5bc21241c3884e 0x76e26a8383079e) (w 0x90e06780c50011 0x125c29d85790451 0xb560ba80f0858f 0xb8e2dd84970b85))) (q (q (w 0x54e2d381530b55 0x54c0a4814d0b49 0x54e37d841e829b 0x89c112801f017d) (w 0xbfe174867a817f 0x1032025c2db0095 0x11fc3284329876e 0x28c0548008871b)) (q (w 0xa141f085cc881b 0x7409944318996 0xedc207401d8262 0xede06882348263) (w 0x170c2e385bb0336 0x16e40bf864a881f 0x10d4306840e886b 0x10c4247848d0922)))) (q (q (q (w 0xf842658285071a 0x11b423a440f829e 0x10d634e85a28863 0x53c2658285081e) (w 0x87e0bf821e881f 0x4a223fc1750849 0x172a245c1d903ae 0x127e13e82270bf6)) (q (w 0x137616d80ad0725 0x3aa297c17f0355 0x24c0784531814a 0x2b4078409381de) (w 0x15f60c786428a87 0x86c14481c90041 0x182c24682130afa 0x10ac28385730ba6))) (q (q (w 0x109c0bf85090ad6 0x2b416a41c98882 0x16960bb84248513 0x1af21b5c51506d5) (w 0x29407645a78476 0x34407745cd818a 0x94c12c85148c1b 0x9662db82b484a7)) (q (w 0x3a2328c0cb0749 0x1b7233dc3a90d7e 0x2ac075469d806a 0x1afe01f80ee8d7b) (w 0x1a4236cc17f0435 0x34c32f469189c2 0x14440c684da81a7 0x1b7610a84de8cbf))))) (q (q (q (q (w 0x11da37dc0150725 0x2f426d47018712 0xad40d286428e07 0x7840f28432834b) (w 0x2fc00084f283c3 0x2fe0b486bc8003 0x10ce0bf825b0445 0x13ce11d829d0465)) (q (w 0xda33ec00b0cf9 0x5ac2ff403780f2 0x1c1e11d80ea8e0b 0x1c2613b82810a21) (w 0x89611282450b05 0x12f2122c1630b55 0x86411245ab88c2 0x1c2e13d8512844b))) (q (q (w 0x10aa1fdc4cf07f5 0xb40a0470d884e 0x86a016c0c700fe 0x10b210dc4a9090a) (w 0x9142d6442d884e 0xa940de42458b66 0xd4c25d42a58552 0xd421b82f88553)) (q (w 0xa4e14c8292886f 0x117214cc1870359 0x1354323445d83ca 0xa9429181bc8b5b) (w 0x16ce2fc82b48a47 0x3aa0b7c16f0b59 0xc222d6c0c902c6 0x222fcc37905b2)))) (q (q (q (w 0x10ea060c0c1018e 0xf2418e40c788ca 0xfb41e8831c8793 0xfe418e470f87ee) (w 0x1006200831c8e23 0x171a389c553073d 0xf441e447158d1a 0x1c5e1fb831c8793)) (q (w 0x1024200471987da 0x102614185b28803 0xc2c187834d05f1 0x16ce22b843c869b) (w 0xc2238dc6810011 0xdcc18e430986aa 0x1a3c2f186e086ab 0x1b861bf831c8bc7))) (q (q (w 0x152238ec5750a75 0x40409245498426 0x5a413582cc8e3f 0x16ce17085b28e43) (w 0x6a385c2750e15 0x15c42b4850d0ae6 0x84c213817f0856 0x8962e982248ad3)) (q (w 0x2221ec4630879 0xb9c21e4723808a 0x1c9622385c0887b 0xc72339c2010ce5) (w 0x49c094810100da 0x406027872280db 0x1c32083c1070779 0x166c1c6470d8882)))))))) (q (q (q (q (q (q (q (w 0xe40c486568b37 0x1c9e2e985dc8e47 0x8722cdc59b0c99 0x1ca6109827f04b2) (w 0x10f201fc03f0011 0x110431f443d888e 0x70e24981c28c7f 0xb22bec4950af9)) (q (w 0x11042b4402d800e 0x6e0bf801a8ad3 0x70a09ac1450269 0xc6c01641c3887e) (w 0x15cc285801a805b 0x1cb629385dc8e57 0x148a388c3ef0e21 0xc72134c2a504d2))) (q (q (w 0xada1b6c37906da 0xdd420e45238b36 0xfe403e81408b37 0xd3e1a7808c8e5f) (w 0x220f3c1e70379 0x5404340a7814e 0x28200ac2df002e 0x190a050c4d709e2)) (q (w 0x21a146c28d0316 0x19b411144d780f2 0xa4c11944f18a82 0x6ac31a82228c87) (w 0x3bc07580390136 0x5f600c817c8357 0x1b6212cc2590db1 0x27c04846358426)))) (q (q (q (w 0x88c10b86688123 0x87c04f801a842f 0x14a4305850b0aee 0x16fa111c2130a4a) (w 0xaba334c5c90996 0x87a0dbc1b70372 0x15c428684eb0cfa 0x11040bf85690e1a)) (q (w 0xe4a157c18f0426 0xd5c23b450d866a 0x19b61f6868c8ad3 0xaca260c2a30981) (w 0x7c415d467d83f2 0x8040de42838506 0xaee029830e8403 0x5fc36c82170a81))) (q (q (w 0x97c0fa82bc842f 0x117622e84ac84bf 0x3b2256c0ab0725 0x2d4381470d8a8a) (w 0x143c0f1845e8e07 0x10720e1c1c30a76 0x36411b41e382e6 0x71e12d81c681b3)) (q (w 0x144427087030d61 0x36222fc2750e16 0xeb42e040d9833a 0x16dc36c419d8b8a) (w 0xeb60aa825b057a 0x1bb226cc54109b1 0x3442de450f8312 0xa7426885aa8a77))))) (q (q (q (q (w 0x1ac602786ee8b6f 0x82206ec0dd074d 0x197a127c2c5049e 0xf04050418b8316) (w 0x166a2a3c4db0a8e 0x34411b459b87f2 0x93410581bc8cbf 0x1cbc03e813d04de)) (q (w 0x9360b983730ce6 0x8da17ac6db05e9 0xb941d14237806a 0xdfc23f42e587e2) (w 0x18f61e5863c88ff 0x11ae23582ef0871 0x5ba339c58b0a21 0x35c04c416f8476))) (q (q (w 0x1a9635285348ddb 0x103a398c25b081d 0xcbc218473384ba 0x1b141d44431862e) (w 0x13e2362c0d10d82 0xf343414345868a 0x145c395851c8d07 0xf3c1c9472b8426)) (q (w 0x1cde1e3841e8e6b 0x32c30a473987d6 0x84c12e86488c2b 0xfe40b1802c8e77) (w 0x1cf61f886da805b 0x17d239fc3eb0db5 0x52c29e45f582ea 0x13541c485a48a7b)))) (q (q (q (w 0x10602084d68b4b 0x135e29b85d70955 0x1b6210dc5d70435 0x196e30585d70cb6) (w 0x86a335c1570cd5 0x52c15e421b8c16 0x63c329474183f2 0xffe1ff83a68ca7)) (q (w 0xc723a1c25d0c95 0x19e23a2c3d30796 0xf3436f42ef85de 0x44e1dc81128cf3) (w 0x49609286670251 0xaf2333c4d50849 0x189a3a3c26302a2 0xfac1d346278476))) (q (q (w 0x18fc0c786168e93 0x1caa30bc441084e 0x84c36c861705a6 0x2ac39a42d3892a) (w 0x1cd61e7841c8c2f 0x151c2fb8349095d 0x3c04e801f0bc2 0x193432483c50a6a)) (q (w 0x18cc32a82b70e86 0x9fc24884990426 0x10ca00fc2630992 0xc6c1ea46338136) (w 0x2a407443d5862e 0x7b60f680848cab 0x12922c4c3f70b11 0x7e429e44a5850a)))))) (q (q (q (q (q (w 0xdc418486608a7b 0x101c1934309809e 0x5a41b28720864f 0x9b423284ec86cb) (w 0xbd435a437184d6 0x7b61ad81ec89db 0xe4c197830305bd 0xd6e1f0855e8607)) (q (w 0x1bc21d2c6230749 0x1174258455f862e 0xbc617883a888bb 0x1c02330c0d70469) (w 0x1bea378c21109aa 0x84404746fb815a 0x2ac309470182e2 0x1c8626a86788c27))) (q (q (w 0xc4238fc3cb0e3d 0x5b420e431189a2 0x1d2e065829e82db 0x79e12481cb03cd) (w 0x6d2020c37d0081 0x220dac28104ee 0x1d1a13bc0a5015a 0xc9427c437d83f2)) (q (w 0xaf415b84ab03ba 0x102a0eec6710b16 0x129a192c3170632 0x71613082b5038a) (w 0x79636681e50d55 0x102e1e383cd0639 0x372253c4d10981 0x59439740dd87ea)))) (q (q (q (w 0x162e06686268983 0x9a200dc2130035 0xcd4218426982b6 0xd6e263835a8863) (w 0x19ea126c3f90499 0x182c10b462786a2 0x117e249845e842f 0x19c626a81750da1)) (q (w 0x91620982450839 0x12fa336c4cf0cd9 0x1864238467b8556 0x106033804088e3) (w 0x1cac006800b034d 0x63c0e486410352 0x2e0bf84270426 0x361ba83f10839))) (q (q (w 0xe8a0d3c3ef0e6d 0x84c32641a985ea 0xbd6222852e8393 0x6921bac04f0ca9) (w 0x117a0d2c52d01c2 0x111c17c43ef8d5e 0x114426b82bc85f3 0xfea130c1f504c2)) (q (w 0x2ac078445f8706 0x76419e845489af 0xcf61ee81e483b3 0x1922297c1710c59) (w 0xe4a10cc2550432 0x82c100425585ba 0x82e07980988403 0x146230cc27f08f1))))) (q (q (q (q (w 0xcbc1c9451980ca 0x5b61e7816c8c5b 0x17d232ac4990c41 0x1cf418e45f587da) (w 0x2dc050472b8e7e 0x1924050c00f0166 0x3ac02882408e5f 0xf2c331473781d2)) (q (w 0x13ac0d286408cc7 0x156e201855a834b 0xbc239ec3cd04a9 0x11436442f1819e) (w 0xafe15f83708d93 0xdc61fe861b0c01 0x17f230dc3fd074d 0xbe42fc43cd879a))) (q (q (w 0xc5c001804f08b6 0x9411742d985b2 0x2943834027804e 0x9ac33f445b8186) (w 0x5760ae81ff0412 0x13c60bf860b09e1 0x17e627883bf0cb5 0x48a2fec2fd073d)) (q (w 0x132420441138226 0x10260eb84548247 0x95222ac4810951 0x1b8a12ac31d0e8a) (w 0x9d410c448184ba 0x17b40f882588433 0x12bc1d9832b0692 0x168c34786b90bee)))) (q (q (q (w 0x126426481a50b32 0x9fc12e82130922 0xc1e1b6830684b3 0x23404381cd00dd) (w 0x21e13e873a80df 0x6a61d182a90351 0x46410e41cd87e6 0x98c109801f0d1e)) (q (w 0x35606a83a68233 0x98e13f84c90e75 0x1b5a154c2db0699 0x2ac314432b8196) (w 0xd363a284dc8693 0x12f21b6c147003d 0x13b21d1c4690dce 0x19321d9c31b07fa))) (q (q (w 0x96c2f58155090a 0x1216056873c88d3 0x1d1a043c0bb010d 0xee408744ed8a6e) (w 0xf0c2ec80808773 0x1b4c05345d9898e 0xbac35483a88cff 0x1374052800885d7)) (q (w 0xde416b83cd05d6 0xb5c395800885af 0x25c1de42eb89ba 0xbac18e83eb074e) (w 0x102a04bc2d705ca 0x12ea04bc09705ca 0x44c09442d787fa 0x8a2089c1b904da))))))) (q (q (q (q (q (q (w 0x3a20c6c18d016e 0x1922022c045019e 0x1b3a136c21304b6 0x17ec33242e589a2) (w 0x97430f42eb8b96 0x18fc008801a86f3 0x139a008c213043e 0x11a200dc2670786)) (q (w 0xcc11b421f899a 0x8de26886ac8067 0x9b2234c1650839 0x10d22fdc27d0176) (w 0xc7221ac533050a 0x51c2fd461f87d6 0x198c18e45fb892e 0x85610a82468c93))) (q (q (w 0x17e207ec0fd0aa1 0x132c30c4247888a 0xfa403a81328997 0x6ce0d985b880eb) (w 0x4321f4c20d0b71 0xea2086c40707fa 0x33c2e085518c02 0x1e400446198012)) (q (w 0x1aa60b886be8ccb 0x1b221bbc3770639 0x10c2dc46ad82c2 0x17661f085d88087) (w 0x170a23fc3d108fd 0x1ae61eb83dd0d82 0x12ae13383c30955 0x33c1d4871b0b75)))) (q (q (q (w 0xe3a35fc5cd0012 0x12842c184e301f2 0x10ac08d84170166 0x15bc274856300e6) (w 0x147c28d805b04e6 0x16c412785170a3a 0x6b40bd81d10442 0xc7c268820d0532)) (q (w 0x16e42e4855b021a 0x109c21f82d306b6 0x99c1e1849506d2 0x18642da85a90b8a) (w 0xf5c17085af0b8e 0xe5436d869d0752 0x1afc109874b0b9a 0x1aa405f82f10032))) (q (q (w 0x26c07781750286 0x18b2039c0cf01da 0x33e22984770662 0xaf413c81f50a29) (w 0x3e61418253056e 0x5d42fa81a7036d 0x133c372410d878e 0x83622585b883eb)) (q (w 0x102127c4910519 0x2bc12a404182b6 0x56e0b2859a815f 0x8da0b2c2a105c9) (w 0x123c0f242378542 0x94e247833c83cb 0x10d212ac4c70ca9 0x110400542798992))))) (q (q (q (q (w 0x48e24c81228017 0xafa043c497010d 0x80c2dc42838582 0x81610285b88407) (w 0x16e20c2c1850b71 0x8e42dc428d8892 0x83e10785b88473 0x16e20fdc1fb0b71)) (q (w 0x1542dc405180a2 0x13602685b880ab 0x16e2023c0470b71 0x6542dc423d847a) (w 0x65e0cb85b8832b 0x16e20cdc19b0b71 0x6b42dc41998332 0x6c60d885b8835b))) (q (q (w 0x67a0d7c1af0b71 0x68c02b419f8346 0x68e0d1824080af 0xc2a120c3e90361) (w 0xd9214cc20d00aa 0xec34842a18bde 0x7bc17a83e88077 0x90611c8240857f)) (q (w 0x22160c23d076d 0x7ec0de42e58332 0xec27241fb840a 0x170201dc4450cae) (w 0xc2e18d8317074a 0x34407686990819 0xaa218dc23d00aa 0x83418642a98006)))) (q (q (q (w 0xfc430f430d80aa 0x9fc2488226867b 0x23c011808a86b7 0xa2602682888047) (w 0x24c07780cd0011 0x24c01380088127 0x24c0218008804f 0x4c2c580a6819b)) (q (w 0x34411d81690b4e 0xda602686ee814f 0x1ca1c7c0850115 0x14407743a58086) (w 0x1ad41e58370876f 0x191a1b8c565069a 0x1ac08943cb8476 0x40e081809880d7))) (q (q (w 0xa3408181fb08e9 0x40e23082f10012 0x1572089c27d0391 0x174c2b982290736) (w 0x18d428b818f0926 0x72622084270426 0x15721cdc19f0461 0x13ac2b9859908aa)) (q (w 0xe0404444358a2e 0x1a60bc820300d2 0x22602185ef047d 0x8ec00186c300e5) (w 0xc2f783a480e7 0x24e2a180928407 0x9601280290751 0x198411981e9033d)))))) (q (q (q (q (q (w 0x15c07640d781ae 0x2422d80c302e2 0xa340d8419f8476 0x30c27941e98336) (w 0xe960cc8234847f 0x179c35581e10689 0x12342138459095e 0x60421541e18932)) (q (w 0x994228867708a2 0x10ae2758634868b 0x11c10681990481 0x112606884f2808f) (w 0x31a0b2c69302c9 0xb32063c28d032e 0x1bda0cbc5ef02ea 0x162418e444b8bde))) (q (q (w 0x19e41248271021a 0x5d41b281970896 0x1082086c3e90bde 0xc721b2c3c707da) (w 0xf1c18e44218cf2 0xdce33c841f06e6 0xe6a1e3c1750dd2 0xb2c01383e90006)) (q (w 0x332001c45b0476 0x5d422d823b0512 0x1a1439c8420819b 0x1a1c23f831c8737) (w 0x108a210c1750d0a 0x1a0c1c183650e2e 0x10c026800886cb 0x73c0e981b28087)))) (q (q (q (w 0x8d40c282e4839f 0xb9611e860c83a7 0x74e2a581d30365 0xc7222ac1690c6d) (w 0x116620280cb0c36 0x15411f80d103a5 0x7ec0f441d38472 0x8c406182a70086)) (q (w 0x7a60cd823d046a 0x7ee26783f30d19 0x134416b846b0639 0x1184146833308c2) (w 0x9a118c3e909a2 0x9740d240138026 0xea42e68600804f 0x8f406880550d62))) (q (q (w 0x18043078622834b 0x8d62b2834d06e2 0x161c19a83a304d5 0x134405581690726) (w 0x8e61e980ab0c5a 0x8fe10680550c75 0xcd408183a10871 0x2bc0558393065e)) (q (w 0x100c1fe831d07a6 0xc3a081c461051a 0x66c16042a7841a 0x5a42f782c28337) (w 0x125439787428587 0x974109811304fa 0x1b1434080de8667 0x171c19985bb047a))))) (q (q (q (q (w 0x90c08380ae81bf 0x7a406383a7055a 0x177c08184c30ba2 0xccc18d85ba818f) (w 0x53c06385c701be 0x133415885df0b6a 0x18a418e40c78b5e 0x1a6c2b283710cfe)) (q (w 0xefc06385c88207 0x56431340c78786 0x16d4083c0ab0196 0x3f400442ad8e66) (w 0xd441ff80af01fb 0xbc605580cb05e2 0xab639985b5055a 0x2ac0ac831b0da9))) (q (q (w 0x16d415686d301b6 0xac41df80c70e66 0x16ea063c3c30b5e 0x18a42ce809b0226) (w 0x8d41b8831d0752 0x103c0a785c90aca 0x8ce1528232846b 0x34432f872301d1)) (q (w 0xadc139827d0b76 0xcd612e84cd029e 0x41e2da82f1020d 0x19ac2d48167066a) (w 0x11142a085370a12 0x17040558393059e 0x15421d0c25d099a 0x171c00585bb01a6)))) (q (q (q (w 0x36c08185bd0b92 0xe8436982350b6a 0x36e12e84cd0b5e 0x8d6266814f0665) (w 0x31c1df83c301b5 0x36e2158570818f 0x1b82199c6a5056d 0x32c20e866f0e92)) (q (w 0xe860b583f50c2a 0xcf40338023071d 0x16a41c4800d03c6 0x14dc15a874103de) (w 0x97426285c1048e 0xac404b85870376 0x133c2e482850156 0xe842da816b0736))) (q (q (w 0x12440a58332801b 0x8f402885bb0b52 0x2bc12186bd0c26 0x5ac1eb83f107d6) (w 0x98a033c2850932 0x2c42d484910296 0x1b041d383890b76 0x17240068067083a)) (q (w 0xe6c26284cf04ba 0x361d085b502d6 0x19e1df80c70b8a 0x151a057c173076d) (w 0x4cc00e84b30696 0x45c29a84fd0bc2 0x148c0e3809d013e 0xfd42da8147050a))))))))) (q (q (q (q (q (q (q (q (w 0x96c06385c507ae 0x19c2d784c9078a 0x10741c485a8803b 0x16ec00f814302a2) (w 0x17141df801d0d82 0x7603385af018e 0xdfc18e866d0765 0x17240fa832d0706)) (q (w 0xefc06385c5003a 0x6640148240803b 0x19e1ac834e8053 0xc72063c04d0485) (w 0x45e1a883a70776 0x17c407880c701d5 0x128c06d40c7803a 0x16f206dc2af0c7e))) (q (q (w 0x81a099c4dd0486 0x9ac27882370b3e 0x17042c3844504a2 0x171c17885b50266) (w 0x16ec16780c701b6 0x2ac0b480a70726 0xefc2e283c30b5e 0xe6a063c01d0b7e)) (q (w 0x16fc06dc17509aa 0x108200ec0c7003a 0xdc42c940c789aa 0x1a5a081c1030aca) (w 0x4ce18b855f069a 0x1a64202834d0011 0x1bb400441e381a6 0x45c098834d0cfe)))) (q (q (q (w 0x1a6409983a706a2 0x22c0f686f0822f 0xa4c0ea81d70046 0x5dc0fe82cb0536) (w 0x10a045c4d50712 0xa7c1958133814a 0x5242ec41778196 0xf8432885b483ab)) (q (w 0x100c18541ed87ae 0x5de2f8817683eb 0x17842ea85b50016 0x16bc13380810b1e) (w 0x171c2dd85c50b7e 0x179c17e842c83fb 0x145c28e85730ade 0x11dc22b8641087e))) (q (q (w 0xe4c0bd83310672 0x10c05682dd035a 0x6a406282430ab6 0x80c0b286c70342) (w 0x12542e085f107d2 0x16fc26885bb0b8e 0x16bc0fe85c904ce 0x194c05883a88353)) (q (w 0x6a4169822305c2 0x12542e085af04ce 0x16d20d4c5bb0b8e 0x163c2f085d502ee) (w 0x16bc11885c90102 0x62a0bbc5c50b7e 0x143202dc05d00b6 0x23c23b80e70672))))) (q (q (q (q (w 0x195a02ec1710702 0xa5a02dc03d00b6 0xb2c166847703ae 0x16a40b8838100ba) (w 0x16407a80f700b6 0x1474285861d0236 0x99c31a851f09d2 0x5fc12a85c909a2)) (q (w 0xa5a02cc1490426 0x16404d85ab019e 0x174416b85b5063a 0x134423086a30bbe) (w 0x740bf82550b92 0x5dc10985c50b5e 0x16fc2e085bb0352 0x16e03986c480b3))) (q (q (w 0x1bea02ec6030719 0x67c19580ed0262 0x178402e82210136 0x2042cc858f09d6) (w 0x8ec2e285c9098e 0xf5c068835100e6 0x5fc22482670d82 0x16402d819b0b5e)) (q (w 0x1662df80db0b7e 0x84c04e809f0001 0x127408885208003 0x2cc0c88537013e) (w 0x172c08985eb016e 0x16d413e849f05d6 0x133400f85c90bbe 0x1254109825b003a)))) (q (q (q (w 0x16402dc5af02aa 0x13ac000848080bb 0x51c2cc81930a5a 0x9fc00f868f0c5e) (w 0x624a821304b6 0x42e484cf0399 0x1642d7801d072a 0x62e3805d0b8a)) (q (w 0x16d419182730d15 0x1642d78731091a 0x1b1436083d70d3a 0x1762e380010b76) (w 0x8f417280690a95 0xd8433a406981a2 0xa0408d841704be 0x87c27485630a6e))) (q (q (w 0x55412d865d0036 0x12e4327401b899a 0x11341c082ab096e 0x26c31381790066) (w 0x16d418f80690036 0x1742e485df0ab6 0xea4012802f07ae 0x16bc00e86c50d82)) (q (w 0x34402c82b10b82 0x962e280010b76 0x18442da84a50b91 0x544068801d01ba) (w 0x96c11e80af0b52 0x16ec06885af00b2 0x10ea017c0250002 0x17ac23d82eb0312)))))) (q (q (q (q (q (w 0x96c2ef85b504fa 0x7c2e48461099a 0x1642d785c502aa 0x66c2dd4033804a) (w 0x96012828d0066 0x177c2da84cd0b95 0x182c29b84cb0b92 0x17142d7825b0c6a)) (q (w 0x121a019c059004a 0x1ae420b84450602 0x165c275856d0ac6 0x7434785990b2a) (w 0x16bc0aa825b0b82 0x133401985bb004a 0xea02ec5c500b2 0x27c15b85010a1e))) (q (q (w 0x6c29b8509013a 0xf5c2ad831f0cb6 0x742ef86c10b6a 0x16bc0aa825b0b82) (w 0xcc2dd80d1004a 0x17242e28059099a 0xdb42da401b80ba 0x16ec02c85af0bd2)) (q (w 0xbc0fd85c90336 0x51c25240258036 0x37430885b50b92 0x6c2d7825b003a) (w 0xbe2dd80d100b2 0x96401740018002 0x42178059004a 0x940fd85c8804b)))) (q (q (q (w 0xc8a000c01b0002 0x16bc2dd801b851e 0x17241f085c7091a 0x402a874b0b6a) (w 0x682012c001034a 0x940e981650d36 0x8341f480550362 0x962df80010be2)) (q (w 0x22017c1fd0b91 0x34403986b101ae 0x16fc000802f0476 0x82017c5c5004a) (w 0x63410b82870aea 0x99c22784510afa 0x16d415782230882 0x417d85af0bbe))) (q (q (w 0x11242dd84950426 0x17142df8025005e 0x81423a40258b8e 0x654119846d08a6) (w 0x32c106823d0582 0x14dc07c402f880a 0xe541d7865b0ab2 0x55400082fb003a)) (q (w 0xc7401785af04b6 0x16c2dd83ff0852 0x103c2da80cb080a 0x171c00085c90cd2) (w 0xbe2d7825b0562 0x3541bd86a70011 0x83420383ab08b2 0x1a418e403380aa))))) (q (q (q (q (w 0xb040fa861b03d6 0xcc02d85bb01a2 0x171c00082fb00aa 0x1714012802f0562) (w 0x71c0da85568067 0x86c1308537075e 0x741ca817f099a 0x55412d800105f6)) (q (w 0xcc2ef85b50b5e 0x962e28025005e 0x6a017c0cb0b79 0x16d42d785bb0922) (w 0xba42e481ed005e 0x14ec00080250b8a 0xba435b8001004a 0x404b8001004a))) (q (q (w 0x3ac05180428003 0x10c22a401b81de 0x6e00d80c50486 0x53c000811501bd) (w 0x40b4801a804b 0xce26882a08037 0x6e2df85f10035 0x16ec0c78645020d)) (q (w 0x6c10985c7014e 0x16fc00080a70b76 0x90c03586a08077 0x8e4313855b018a) (w 0x172419381690156 0xee00085bf0076 0x1662e482ad0001 0x1334012405b8076)))) (q (q (q (w 0xec02d85df0b6a 0x7e416784d8804b 0x59c1e985a90726 0x34436086270ab6) (w 0x97411a814f0b76 0x2ac2ef85b5099a 0x16c01d8001022a 0x17042e380250886)) (q (w 0x2ac00040258b8a 0xec02280fc8077 0x19142da80cb06ea 0x84c0b485c50b92) (w 0x16fc05385bb031e 0x171c012801b0002 0xee01280010206 0x28c30086090969))) (q (q (w 0x56406586d506ea 0x2cc26d40458002 0x1ccc2da405b816e 0x175c088867280bb) (w 0x3c0c8853700b6 0xde439d86f30c9a 0x9f4266825d0e86 0x125402285b5029e)) (q (w 0x15418d85bb0426 0x1714000801d041a 0x15dc008400f8562 0x14a4305856b0a16) (w 0x84c0c786310a4a 0x16ec0f180008023 0xec00785c90022 0x34408b85c7004a))))))) (q (q (q (q (q (q (w 0x42e480110b76 0xec2e38025001e 0x3e00080250206 0x32008c001018e) (w 0x3c00885bf079e 0x16400d400f8002 0x11ec050873a8023 0x192c29b85d70952)) (q (w 0x53c13e864d056e 0x177c2da84cd04ba 0x408a801d0022 0x16ec2e2801b0426) (w 0x2008c00f0336 0xc7200dc00f05e2 0x13442e8823905ae 0x4c41d3401d88c2))) (q (q (w 0x944058858706a2 0x167c2968247044e 0xa3c26384910b46 0x7410985c90baa) (w 0x5a405385bb0156 0x170400780010b7e 0x6c2da80110b8a 0x16a40b38334803b)) (q (w 0x17e429b85090cd6 0x2ac266825d088a 0x4400d85b5003a 0x462e080010b8a) (w 0x16fc00682ef0791 0x3c0008011018e 0x14b437583a88003 0x124417485d50b46)))) (q (q (q (w 0x14ec2dd8213051e 0x3c01785b50b92 0x22006c5c50002 0x3417f853f060e) (w 0x1bf417484470626 0x1a3a000c00f0002 0x124412e80270b32 0x11a2006c4c904fe)) (q (w 0x46020800f8e22 0x118c232806d0379 0x10a407f81d908ea 0x1c9433181270252) (w 0x2b4060401b85f6 0x760b0829f01e2 0x12cc0c485b3073d 0x154c2f0822b08fa))) (q (q (w 0x6742e140258ba6 0xca013c0010826 0x9dc386402f87d2 0xc3c2dd802905b6) (w 0xc8c1af828f061a 0x83402a85af03aa 0x170c30385c907be 0x5a426b40298002)) (q (w 0x15400e85b50052 0x73c2394029804e 0x13441f484610df2 0xa641c883bc8067) (w 0xc401a810b01da 0xa7425c81a1000e 0x73c0e88473058a 0xcc15481870372))))) (q (q (q (q (w 0x6c4000823f063a 0xfa41b780550366 0xbc0b284d1041a 0x9c02a801d0052) (w 0x16ba003c5bf0be2 0x10041884029817e 0x2fa018c2a3068e 0x16bc0b486890a8a)) (q (w 0x13742a284f28067 0x12f425f84670652 0x192201ac29d0002 0x16bc14183490156) (w 0x58401885c904aa 0x1c9411d85bb0426 0x13bc2e4403b85f6 0x10f401d85b50baa))) (q (q (w 0x178439282290312 0x72428b85c70ba6 0x16ec17182130c6a 0x170c0bf82fb0476) (w 0x2201dc0270002 0x1ab402780c10a62 0xed2020c161003a 0x1acc0f086750716)) (q (w 0xa4414585730bc2 0xc8c190858f0b2e 0xf7c1e181d50102 0xcc24c8427068a) (w 0x16d422081c90b76 0x172426386070082 0x145a022c0010b86 0x84c31a828f004a)))) (q (q (q (w 0x1514027858c804b 0xd0c1b581bf0c86 0xa4414585e10d56 0x204191835f0b1e) (w 0x1042da83df03aa 0xcc00085c3098e 0x171c39280250b76 0x172430384c7008a)) (q (w 0x1042da83df05f6 0x42e180270076 0x72401a85ba804b 0x10400085c30b8e) (w 0x9cc393403389a2 0x75c31a82c50a2e 0x16dc37c84730b76 0xcc39284610d46))) (q (q (w 0x1042da802509a2 0x1c01382fb0076 0x16fc20980010b86 0x2402385ba800f) (w 0x3b42da80a50176 0x42e1801d0d62 0x17c401380550162 0x6a00ec0070b7e)) (q (w 0x2c18285c70506 0x12b4055815d01d2 0x16ec1df83c30b5e 0x1662005c1610476) (w 0x126400584a90856 0x2e11d85bb098e 0x16bc1a4863d0639 0x110421a401b8786)))))) (q (q (q (q (q (w 0x89401040258c6a 0x145c2ba8451073a 0x196c1578427004a 0x171c171818f0c6a) (w 0x1724253801b0062 0x2ec2da80b10016 0x42e1823b0b76 0x160c1ce855c8037)) (q (w 0x110428b84a10ae6 0x84c31a82af084e 0x172401885c70036 0x2ec2da80270016) (w 0x170c11d85bb05c6 0x1c05885bf0002 0xf0c014400b803a 0xd9c1da85ec8037))) (q (q (w 0x4b41cb804506c6 0x16a40a685b5082e 0x158c29780bf0082 0x181c35586cd0b2e) (w 0x12a42c785e103ca 0x131c24c80b10036 0x42e185c907ba 0x2c00e80070b7e)) (q (w 0x1b24041401b804e 0x8240ff824b0be6 0x181425382950422 0x16ea00ec4d102c2) (w 0x742da80bb09e6 0x2c400580270036 0x16fc00085c3000e 0x94c293824e800f)))) (q (q (q (w 0x29405686648017 0x7631581410037 0x6c413981890b41 0xfa402a820d0586) (w 0x16bc01382510be2 0xf742df800704ce 0x126400085c3098e 0x15e432940258426)) (q (w 0x62437a40218042 0x171c22e843d0b46 0xa619f82130042 0x2c407485910201) (w 0xd24331831d0052 0x181c2e481690156 0x9442df80010b86 0xf7413385af004e))) (q (q (w 0x2c28a857f0932 0x170c2e484c7004a 0x1c12b82650002 0xa3c39685d48017) (w 0x42e1800b0b6a 0x404049400b8b92 0x16ec012c23b08b6 0x16bc0b480270016)) (q (w 0x2e2df800704ce 0xb24253874502b9 0xdbc3a2848a8053 0x118435186f908e6) (w 0x2ec01085c70e4a 0x170c05580290b6a 0xb8c2dd802f05f6 0x40b484d10796))))) (q (q (q (q (w 0x95c13285af0016 0x1c128802704ce 0x105419940078b7e 0x9fc12e84990bc6) (w 0x1c15886690c0e 0x42e185c907ba 0xeec1bb806e8017 0x1e40a0813b064a)) (q (w 0x57c05280ad0012 0xa6024803e8043 0x34c055810101d1 0xc8a017c1590192) (w 0x240cc822f04e6 0x1541b480ed014a 0x9c1ee8607047a 0x16d406480010b86))) (q (q (w 0x16ec2e480070e62 0x175c04040318016 0xac4334866b0a6e 0xc400385c904b6) (w 0x148c13980208063 0x16a4029862b0136 0x1cc42da80c90062 0x104c08a815504b6)) (q (w 0xf7400382b10cd2 0x170c00585bb0b92 0x172010c0270002 0x9c01085af005e) (w 0x1c2e4800b0b76 0x1c2c24e85ea8017 0x3ea010c31509f2 0x13ec10e811d013a)))) (q (q (q (w 0x13d4255859909d6 0x84385844f00be 0x9ec1e1825b0426 0x4440fb84ec8043) (w 0xf0c10980210063 0xaec00b80c08043 0x83c1c3801d026e 0x8400ec5a902be)) (q (w 0xe64136821904e6 0x170c26683d907b6 0x1c2dd800105c6 0x8fc20080550256) (w 0xce0058027041a 0x153c28986af0b8d 0x60c24e84e10ba6 0x2f429a81890302))) (q (q (w 0xde43a185eb016a 0x170c266826d08f2 0x16ec109800105c6 0x9c00385af04b6) (w 0x1c0c38940358016 0xc340c1858f05c2 0xe2c21486210952 0x170c26683b10936)) (q (w 0x16ec109800105c6 0xf0c003825b004e 0x24404e83ee8077 0x14b427584e70b8e) (w 0x105c2b385610986 0x144401d802106c6 0x42e184cd0016 0x9cc1e1825b0426)))))))) (q (q (q (q (q (q (q (w 0x1c2dd827504f6 0x16ec10984cd0062 0x9cc00e83c3000e 0x8342008033006a) (w 0x9c0058055047e 0x3c200ec5af0256 0x57c010c6cb04ee 0xeb40fc85a900a6)) (q (w 0xac42d7801d0346 0x16ec1098007099a 0x68c153401d804e 0x304027868905b6) (w 0x56431e86d50852 0x1c158801d0156 0x16d200ec0270016 0x170c266801d010e))) (q (q (w 0x7600385bb0002 0xc7406082db0611 0x2ac1a4863d0daa 0x53c2d485af0b6a) (w 0x740a1815702aa 0x9c00580070562 0x3b41d28276803b 0x83415485450063)) (q (w 0x402a81e9047a 0xce013800b003a 0x57c074801b0119 0xd041cf40358192) (w 0x166408d81dd025a 0x13ac274847b0906 0x14dc219865d0c4a 0x96c0bf821b0aaa)))) (q (q (q (w 0xf5417c82ba8077 0xe1c26e82db0096 0x166427d811c807f 0x4bc03b81dd00c2) (w 0x1042a2820a8083 0x6405c803f0012 0x26c04e809f09b6 0x105c2a681df0076)) (q (w 0x16d41ef8709036a 0x7bc0298387006a 0xdf423c82bd0b52 0x86c29b84ff0ac2) (w 0x55412d83c304c2 0x170c26684130b5e 0x5fc00382fb0002 0x6600e80270066))) (q (q (w 0xbb418e81050011 0x171c2a286b705ce 0x17e41df844109ba 0x97401984cd0cb6) (w 0x2ac003800b003a 0x2601380190692 0xe1c2c2854501d1 0x16a40f7816700a6)) (q (w 0x2429b866b057a 0x2ac01785b5029e 0x1334019801904ba 0x1e00e8027000e) (w 0x304044827701d5 0x171414481750256 0xd92004c5bf0be2 0xc0c333400b89a6))))) (q (q (q (q (w 0xa2405582d50033 0x16fc0ba85f1079e 0x240db401d8b8a 0x65c225824904e2) (w 0x1c2e284d507d2 0x171426a810d0b7e 0x1c00e85bf000e 0x10940a9857a8013)) (q (w 0xcbc38c401d834e 0x1cda013c41f084a 0x83c028826f0036 0x69c1aa401b82c6) (w 0x58c26783fb0cf2 0x1f4205841c805f 0x144137801b0272 0x5442d48389041e))) (q (q (w 0x58c01785c9003e 0x171400482b10b76 0x127426f401b800e 0xf9416884f90cea) (w 0x16a403881f307c6 0x1c2e280e902e6 0x140c05d827d0426 0x120404f809b0a56)) (q (w 0x149430586410382 0x24159825b0a92 0xce00085c30b76 0x170416881c30e29) (w 0xf5c1f183e50b92 0x9f402885a900e2 0x14a42bb84c50176 0x27c264852b0a06)))) (q (q (q (w 0x182c32081c10902 0x96c2fd85490a4a 0x2400d85b50566 0xee00085c30b76) (w 0xa340c482c70b8d 0x84c07181b3035a 0x182c320817b0176 0x42e185490a4a)) (q (w 0x108a01fc5bb0012 0xfc33c871906e6 0x13242e4803b0066 0x17ec15984c503de) (w 0x170c12d801b0b6a 0x17042dd80090002 0x1072019c0070b8a 0x5c388871f06aa))) (q (q (w 0x185c1e7816b090a 0x164402140178156 0x171400b80c10c26 0x9a00bc0ab000e) (w 0x168c29985c9099e 0x5c2da85490a5a 0x16bc0b583cf0c2e 0x171400085c30066)) (q (w 0xce00485bb000e 0x5e00d80170b5d 0x11c40d78353086d 0x190426281ef02f6) (w 0x182c12d85fb0566 0x172200dc5490a4a 0x5ac39a87190a66 0xc3411f801b0b5e)))))) (q (q (q (q (q (w 0x83402a8383061e 0x168c00385c50066 0x5c2da85490a5a 0x42e185bb0012) (w 0x16b409980928013 0x171200bc23d02c6 0x6e0048007019a 0xc6004823d0061)) (q (w 0xf140fb85050269 0xf9c27b82b90b46 0x12fa019c2850a66 0x8140c281ad045a) (w 0x172426787190cf6 0x2c42a284850066 0x16a42d7825b0062 0x24c0a1817302d6))) (q (q (w 0x16fc11e80010b86 0x2400b85b50036 0x13e2018c0070b8a 0x7dc28280750dba) (w 0x167c1e083c503e6 0x13dc24c82b90b46 0x9740a582850a66 0xfb4181841a8067)) (q (w 0x152c0dc810f0772 0x16bc01985c9099e 0x26407580f302d6 0x14405280c30b52) (w 0x16d40188043009a 0x171400085c3002e 0x16fc004823d000e 0x1fc09e40098036)))) (q (q (q (w 0x9c30b40178242 0x182c31a401b879e 0x16d414785dd0a4a 0x1c841e382670e22) (w 0x42e1817509aa 0x16bc00385c50012 0x16d433e85a8804f 0x42e1816302e6)) (q (w 0xc600480070b8a 0x9dc26485db0e51 0xc407780eb0136 0x9c2df81a304b6) (w 0xce2dd80090b5e 0x1bec07580190345 0x5ac30983cf0156 0x1c2e280090066))) (q (q (w 0x182c2eb81188033 0x9c2df835b0a4a 0xb7a019c2130b5e 0x1354390801d000a) (w 0x1630b83cf02d6 0xd6c26482470a49 0xcc00285bf04ba 0x170400480190162)) (q (w 0x17142dd82130002 0x1c641e34005800e 0x6626781750e42 0x7e438c86ff0b51) (w 0x170c01882b30cf2 0x16d426780090002 0x171400c85bf005e 0x5ac00d401d800e))))) (q (q (q (q (w 0x1724267801d0b5e 0x16ec00385c5000a 0x5e00b840c800b 0x19432c80230109) (w 0x4a409281bb0396 0x16d429e85a88037 0x5d40b181730b7e 0x171400480010b86)) (q (w 0xefc278401d800e 0x9cc36685e50b3e 0x1c4434985b50006 0xf1c390858107ae) (w 0x110c002823b09aa 0x42e1800904ce 0x17042d785c7003a 0x8e2e480070b8a))) (q (q (w 0x16fc1be85f90a6d 0x171c22182670046 0x8e2e080090b5e 0x79c0eb844d08e5) (w 0x54c23680030526 0x160400480070b8a 0x172400e80050476 0xe0018004805f)) (q (w 0xf1c20584190ad1 0xc14981e703ae 0x8ec2c08693005e 0x8c26284c90b7e) (w 0x1400385c50b52 0x22a001c5c9003a 0x1c72011c23b0422 0xa401b818909e2)))) (q (q (q (w 0x42e180a504ee 0xbe2e080090886 0x10c404c81090401 0xcdc226802900f6) (w 0xbcc017839301d2 0x24000815b001e 0x7413380030712 0x1c2e285c90b8e)) (q (w 0x51c13c401d8b5e 0xd7422b8694805f 0x163c17b82730bc2 0xb41fc84c100fa) (w 0x741df840b0d1e 0x99c01785b50192 0x172400085c30c0e 0x8c2df83890b5e))) (q (q (w 0x1c2e280050006 0xc01185bf0992 0x172400280070b8a 0x151408f80568007) (w 0x5d411d80930df6 0x1c2e280050012 0x1b6424485fc803b 0x2c430585410aa6)) (q (w 0xafc0d585090a0e 0x5fc222847703de 0xf5c20c83570812 0x170c1e387210816) (w 0x16042e080090002 0x5d4002823b09aa 0x181c00e80070b8a 0xf400085c304ce))))))) (q (q (q (q (q (w 0x762e080090b52 0x13241be82470a6d 0x242d4801d0b7e 0x762e485c104ce) (w 0x9dc07480390d3d 0x167c258827301b2 0x5fc22282470a12 0x1264303841d07ae)) (q (w 0x99c01785b50192 0x8c2df84c90712 0x170400485c9000a 0x740b980010b86) (w 0x1c2e285af0006 0x48c10a836a805b 0x178434a81bf01e6 0x9cc152813d01c2))) (q (q (w 0x130403e85990b1e 0x102c347833f07f2 0x16d4064802d077e 0x8c2df84c9005e) (w 0x99c24c801d02e6 0x17243038003085e 0x1c2e280010b86 0x1712001c5af000a)) (q (w 0x142200cc0070032 0x96c00ec2f509e2 0x7e42e0803d0b5e 0xc00c85bf0012) (w 0x242e084430033 0xc623384ba805b 0xc267840b07ee 0x1c2e285c7005a)))) (q (q (q (w 0x19e438c86fe805b 0xde2d48173099e 0xc00385c5005a 0x242228018805b) (w 0xfdc34640198b82 0x1c2e2802d099e 0x102c00c402d8006 0xdc00385c5005a)) (q (w 0xe00385c50006 0xf41e7825d0039 0x16fc00481f90b82 0x1c2e2800302de) (w 0xd6400a4019800a 0x185c0b6816b062e 0x34c0148612802b 0x18c16f401d8192))) (q (q (w 0x74208801b0632 0x5b430b80ab002a 0xc0b5800502de 0x1c2e283890002) (w 0x1f428c8268802b 0x13dc2da80c90e22 0x6e1df83d10792 0x242e084450031)) (q (w 0x6c00a80198b52 0x170c2e480190712 0x16fc000816b04ba 0x1c2e2800302de) (w 0x1b7c38c4005800a 0x5ac00284cf0d76 0xf3c00385c50006 0xe00385c50006))))) (q (q (q (q (w 0x1c1c01580950025 0x16064823b0536 0x4e05480c1002d 0x16fa00ac151003d) (w 0x16bc2d48015004e 0x18e41be40158b92 0x10742df84c5077e 0x5e1c186710846)) (q (w 0x14dc30586330799 0x7e40a884c9057a 0x1c441fc80050b7e 0x126400a85bb002e) (w 0xc004816304ce 0x16a42e480070b8a 0x9c2dd40058b5e 0x14f42df8175004a))) (q (q (w 0xc00480050b6a 0x170c2e480070b8a 0x4fa002c5a90002 0x3a415a810104e6) (w 0x16ec2cc80c901c2 0x974006868f0026 0xefc1e484c503f2 0x19c412284230b7e)) (q (w 0x5ac08a83830012 0x4ac00180070b8a 0x341a48710801b 0x171400285a90b92) (w 0x16fa006c003000e 0x342da853d03b6 0x171400485a9000a 0x170c2e48003000e)))) (q (q (q (w 0xcec38840058002 0xe1433885a50e02 0x68c010400d80a6 0xc0298009001a) (w 0x1c2e2800502e6 0x16d405d80328027 0x170c2e485bb0026 0x93420540138002)) (q (w 0x16fc01785b50192 0x16bc2e482670046 0x14c00980010b86 0x1c2e280050006) (w 0x18ec2378034802b 0x16d400a8425001e 0x4c01185bf005e 0xe142e185af04ce))) (w 0x140b9800300a6 0x172400080070b8a 0x1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,215),(1,200),(2,2080912),(3,97),(4,40),(5,1148541613528064160),(6,1013420430030266513),(7,2080924),(8,557139516273250773919201370247),(24,140754602934479),(27,17114603536),(51,8228180198765087563912),(112,3547457),(183,123708011634845),(190,93092269001467617394106388),(209,105565532897321),(226,114859759356124772585422893),(294,8301967165713405845640),(345,3210026233041032306717),(364,1013427577661497477),(434,1153061707440529568),(484,123709890871453),(486,123708817088660),(517,15101305038),(518,10537312390),(559,140202833682591),(629,3547445),(662,3547447),(665,1720444882482896927),(668,19647332235245232410853396),(674,12282159236),(706,62871559003799854209179781),(743,14093889002891228143647),(747,3416445),(750,1396163717401862175),(763,1720444882952658999),(767,1153045214430568608),(769,101167351906367),(869,101165741252743),(872,1153045214564786336),(898,1153045214430568605),(903,1148541615004688541),(908,140202833862860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2298061,get4 s2298061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2298061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x4e365840d01e1 0x3a41e480110819 0x4c0d180c9049a 0x14c1c28009001a) (w 0x171400281730006 0xf22006c00f000e 0x1b442ff821100ce 0x173c2fb84c50b7e)) (q (w 0xa3c2ee852d0b46 0x140b9800300a6 0xf9c00780070b8a 0x170c2e4800d0b6a) (w 0x5f420640118002 0x16142a280e90136 0xad40e281ef03e2 0x167c07084eb0bae))) (q (q (w 0x132429982850b46 0x16ec0b785bf04ba 0x3c00685b50022 0xe1402981730932) (w 0x42e185c9000a 0x1c2e280030012 0x16fc0ba800a800b 0x42e185bb0566)) (q (w 0x1400180070b8a 0x106c018840a8017 0xc0028383099e 0x14e2006c0070b8a) (w 0xf3404d80e50c06 0x151412d814502fe 0x4006871905b2 0x5d42df81f90016)))) (q (q (w 0x1422f85b50012 0x16bc00385c50006 0xc00284cf06ca 0x1401b80070b8a) (w 0x1b42000c0070b8a 0x40b587050e1e 0x17140018005099e 0xe)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h60 h76 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2298061 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z1218 120),Z2424,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z348 u69 69),Z1561,(R u57 Z2923 57),(R Z348 u69 69)⟩,⟨Z648,(R u44 Z1829 44),Z3463,Z648⟩,⟨(R u50 (R u26 Z901 26) 50),(R u120 Z2053 120),Z3830,(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u26 Z1313 26) u58 58),Z2485,(R u1 Z103 1)⟩,⟨(R (R Z481 u12 12) u42 42),Z1588,(R u62 Z3160 62),(R (R Z481 u12 12) u42 42)⟩,⟨Z704,(R u37 Z1906 37),Z3570,Z704⟩,⟨(R Z988 u81 81),Z2214,Z3883,(R Z988 u81 81)⟩⟩,⟨⟨Z174,(R (R Z1442 u90 90) u124 124),(R u50 Z2651 50),Z174⟩,⟨(R u76 Z539 76),Z1645,(R Z3261 u125 125),(R u76 Z539 76)⟩,⟨Z775,(R u37 Z1959 37),Z3639,Z775⟩,⟨(R u21 Z1077 21),(R u62 Z2339 62),(R (R Z4111 u60 60) u124 124),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u62 Z1515 62),(R u120 Z2837 120),(R Z270 u5 5)⟩,⟨Z564,Z1765,Z3325,Z564⟩,⟨(R u76 Z809 76),Z2016,Z3759,(R u76 Z809 76)⟩,⟨(R u21 Z1140 21),Z2392,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u120 Z1223 120),Z2428,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z402,Z1566,(R u57 Z2928 57),Z402⟩,⟨Z656,(R Z1866 u108 108),Z3509,Z656⟩,⟨Z936,(R u120 Z2057 120),Z3861,Z936⟩⟩,⟨⟨(R u65 Z118 65),(R Z1365 u28 28),(R (R u50 Z2562 50) u58 58),(R u65 Z118 65)⟩,⟨(R u76 Z496 76),Z1596,(R u62 (R Z3181 u58 58) 62),(R u76 Z496 76)⟩,⟨Z723,(R u37 Z1911 37),Z3577,Z723⟩,⟨(R Z1013 u28 28),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3915 u60 60) u124 124),(R Z1013 u28 28)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1475 85),(R u120 Z2680 120),(R u76 Z178 76)⟩,⟨(R u76 Z544 76),Z1656,(R u62 Z3268 62),(R u76 Z544 76)⟩,⟨Z781,(R u37 Z1972 37),Z3668,Z781⟩,⟨(R u21 Z1085 21),Z2359,(R (R Z4166 u60 60) u124 124),(R u21 Z1085 21)⟩⟩,⟨⟨Z289,(R u62 Z1520 62),(R u120 Z2841 120),Z289⟩,⟨(R (R u76 Z613 76) u108 108),Z1799,Z3337,(R (R u76 Z613 76) u108 108)⟩,⟨(R u76 Z815 76),Z2029,Z3775,(R u76 Z815 76)⟩,⟨(R u85 Z1166 85),Z2402,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1228 120),Z2434,(R u1 Z44 1)⟩,⟨(R u1 Z408 1),Z1573,(R u57 Z3012 57),(R u1 Z408 1)⟩,⟨(R Z669 u69 69),(R u37 Z1875 37),Z3521,(R Z669 u69 69)⟩,⟨Z954,(R u106 Z2161 106),Z3874,Z954⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u89 89) u123 123),Z2615,(R u65 Z128 65)⟩,⟨Z512,Z1606,Z3234,Z512⟩,⟨Z747,(R u101 Z1933 101),Z3596,Z747⟩,⟨Z1040,Z2276,Z3966,Z1040⟩⟩,⟨⟨(R u76 Z184 76),Z1500,(R u62 (R u50 Z2771 50) 62),(R u76 Z184 76)⟩,⟨(R u76 Z548 76),(R u50 Z1724 50),(R u120 Z3299 120),(R u76 Z548 76)⟩,⟨Z791,(R u101 Z1995 101),Z3706,Z791⟩,⟨(R u85 Z1107 85),Z2370,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z305,(R (R Z1551 u90 90) u126 126),(R u120 Z2906 120),Z305⟩,⟨(R (R u76 Z617 76) u108 108),Z1811,Z3412,(R (R u76 Z617 76) u108 108)⟩,⟨(R u76 Z820 76),Z2044,Z3783,(R u76 Z820 76)⟩,⟨Z1187,Z2413,Z1187,Z1187⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1248 57),Z2463,Z88⟩,⟨(R (R Z455 u89 89) u105 105),Z1584,(R u62 (R u57 Z3106 57) 62),(R (R Z455 u89 89) u105 105)⟩,⟨Z684,(R u101 Z1891 101),Z3564,Z684⟩,⟨Z970,(R u44 Z2177 44),Z3879,Z970⟩⟩,⟨⟨Z141,Z1425,(R (R Z2641 u113 113) u123 123),Z141⟩,⟨Z530,Z1630,Z3257,Z530⟩,⟨Z768,(R u101 Z1939 101),Z3616,Z768⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),(R (R Z4031 u60 60) u124 124),(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R u26 Z1511 26),Z2823,Z247⟩,⟨Z555,Z1751,Z3318,Z555⟩,⟨(R u76 Z804 76),(R u101 Z1999 101),Z3732,(R u76 Z804 76)⟩,⟨(R u85 Z1112 85),Z2383,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z331,Z1557,(R u120 Z2910 120),Z331⟩,⟨Z622,(R Z1817 u97 97),Z3456,Z622⟩,⟨Z827,Z2048,Z3792,Z827⟩,⟨Z1199,Z2417,Z1199,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1220,Z2425,(R u65 Z19 65)⟩,⟨(R Z349 u69 69),Z1562,(R u57 Z2924 57),(R Z349 u69 69)⟩,⟨Z650,Z1857,Z3465,Z650⟩,⟨(R u50 (R u26 Z903 26) 50),(R u120 Z2054 120),Z3833,(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2486 u108 108),(R u65 Z115 65)⟩,⟨(R u76 Z486 76),Z1589,(R u62 Z3178 62),(R u76 Z486 76)⟩,⟨Z718,(R u37 Z1907 37),Z3572,Z718⟩,⟨Z989,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3886,Z989⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1449 21),Z2657,(R u76 Z175 76)⟩,⟨(R u76 Z541 76),Z1653,(R (R Z3263 u123 123) u125 125),(R u76 Z541 76)⟩,⟨Z777,(R u37 Z1961 37),Z3641,Z777⟩,⟨(R u21 Z1078 21),(R u62 Z2345 62),(R (R Z4130 u60 60) u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨Z284,(R u62 Z1516 62),(R u120 Z2838 120),Z284⟩,⟨(R u76 Z597 76),Z1773,Z3327,(R u76 Z597 76)⟩,⟨(R u76 Z810 76),Z2020,Z3762,(R u76 Z810 76)⟩,⟨(R u21 Z1142 21),Z2395,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1224 120),Z2429,(R u1 Z37 1)⟩,⟨Z403,Z1569,(R (R u57 Z2929 57) u58 58),Z403⟩,⟨(R Z665 u69 69),(R Z1868 u108 108),Z3512,(R Z665 u69 69)⟩,⟨Z941,(R u57 Z2076 57),Z3866,Z941⟩⟩,⟨⟨(R u65 Z125 65),Z1367,(R (R u50 Z2563 50) u58 58),(R u65 Z125 65)⟩,⟨(R u106 (R u76 Z498 76) 106),Z1597,(R u62 (R Z3184 u58 58) 62),(R u106 (R u76 Z498 76) 106)⟩,⟨Z724,(R u37 Z1913 37),Z3578,Z724⟩,⟨(R Z1015 u28 28),(R (R Z2221 u108 108) u123 123),Z3940,(R Z1015 u28 28)⟩⟩,⟨⟨Z180,(R u85 Z1481 85),(R u120 Z2692 120),Z180⟩,⟨(R u76 Z545 76),Z1657,Z3274,(R u76 Z545 76)⟩,⟨Z785,(R u37 Z1974 37),Z3672,Z785⟩,⟨(R u85 Z1104 85),(R u106 Z2362 106),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z290,Z1529,Z2849,Z290⟩,⟨(R (R u76 Z614 76) u108 108),Z1800,Z3339,(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z816 76),(R Z2034 u56 56),Z3776,(R u76 Z816 76)⟩,⟨(R u85 Z1167 85),Z2409,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 (R u26 Z1239 26) 57),Z2435,(R u65 Z63 65)⟩,⟨(R u65 Z434 65),Z1580,(R u57 Z3013 57),(R u65 Z434 65)⟩,⟨(R Z670 u69 69),(R u37 Z1879 37),Z3524,(R Z670 u69 69)⟩,⟨Z956,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3875,Z956⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u89 89) u123 123),Z2616,(R u65 Z129 65)⟩,⟨Z524,(R Z1627 u28 28),Z3235,Z524⟩,⟨Z748,(R u101 Z1934 101),Z3613,Z748⟩,⟨Z1041,(R u37 Z2278 37),Z3972,Z1041⟩⟩,⟨⟨(R u76 Z185 76),(R u26 Z1501 26),(R u120 Z2795 120),(R u76 Z185 76)⟩,⟨Z550,(R u50 Z1728 50),Z3300,Z550⟩,⟨Z792,(R u101 Z1996 101),Z3716,Z792⟩,⟨(R u85 Z1109 85),(R u106 Z2373 106),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z308,Z1553,(R u120 Z2907 120),Z308⟩,⟨Z618,(R Z1812 u97 97),Z3427,Z618⟩,⟨(R u76 Z821 76),(R u120 Z2045 120),Z3784,(R u76 Z821 76)⟩,⟨Z1190,Z2414,Z1190,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R u26 Z1310 26) u28 28) u58 58),(R Z2482 u108 108),(R u1 Z92 1)⟩,⟨Z459,Z1585,(R u62 (R u57 Z3111 57) 62),Z459⟩,⟨Z694,(R u101 Z1895 101),Z3566,Z694⟩,⟨Z971,(R u44 Z2179 44),Z3880,Z971⟩⟩,⟨⟨Z151,(R u76 Z1426 76),(R (R Z2642 u113 113) u123 123),Z151⟩,⟨Z531,(R Z1631 u28 28),(R (R Z3258 u123 123) u125 125),Z531⟩,⟨Z771,(R u101 Z1940 101),Z3619,Z771⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),(R (R Z4062 u60 60) u124 124),(R u85 Z1066 85)⟩⟩,⟨⟨Z258,(R u26 Z1512 26),Z2824,Z258⟩,⟨Z556,(R u106 Z1753 106),Z3321,Z556⟩,⟨Z805,(R u101 Z2000 101),Z3739,Z805⟩,⟨(R u21 Z1130 21),Z2387,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z334,Z1558,(R u57 Z2919 57),Z334⟩,⟨(R Z644 u5 5),Z1818,Z3458,(R Z644 u5 5)⟩,⟨Z883,(R u120 Z2049 120),Z3820,Z883⟩,⟨(R u120 Z1215 120),Z2418,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1221 120),Z2426,(R u65 Z21 65)⟩,⟨(R Z352 u69 69),Z1563,(R u57 Z2925 57),(R Z352 u69 69)⟩,⟨Z651,Z1860,Z3467,Z651⟩,⟨Z921,Z2055,Z3841,Z921⟩⟩,⟨⟨(R u65 Z116 65),(R Z1363 u28 28),(R Z2487 u108 108),(R u65 Z116 65)⟩,⟨(R u106 (R u76 Z489 76) 106),Z1591,(R u62 (R Z3179 u58 58) 62),(R u106 (R u76 Z489 76) 106)⟩,⟨Z719,(R u37 Z1908 37),Z3574,Z719⟩,⟨Z990,(R (R Z2218 u105 105) u108 108),Z3896,Z990⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1462 21),(R u50 Z2663 50),(R u76 Z176 76)⟩,⟨(R u76 Z542 76),Z1654,Z3264,(R u76 Z542 76)⟩,⟨Z779,(R u37 Z1969 37),Z3663,Z779⟩,⟨(R u21 Z1080 21),(R u62 Z2349 62),(R (R Z4138 u60 60) u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨Z287,(R u62 (R u26 Z1518 26) 62),(R u120 Z2839 120),Z287⟩,⟨(R u76 Z603 76),Z1796,Z3328,(R u76 Z603 76)⟩,⟨Z812,Z2024,Z3763,Z812⟩,⟨(R u21 Z1144 21),Z2400,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1226 120),Z2430,(R u1 Z39 1)⟩,⟨Z404,Z1571,(R u57 Z3010 57),Z404⟩,⟨(R Z666 u69 69),(R Z1869 u108 108),Z3515,(R Z666 u69 69)⟩,⟨Z944,(R u57 Z2083 57),Z3868,Z944⟩⟩,⟨⟨(R u65 Z126 65),Z1384,(R (R u50 Z2565 50) u58 58),(R u65 Z126 65)⟩,⟨(R u106 (R u76 Z500 76) 106),Z1600,Z3232,(R u106 (R u76 Z500 76) 106)⟩,⟨Z736,Z1931,Z3579,Z736⟩,⟨Z1036,(R u44 Z2228 44),Z3952,Z1036⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1487 85),(R (R Z2697 u114 114) u124 124),(R u76 Z181 76)⟩,⟨(R u76 Z546 76),Z1658,(R u62 Z3280 62),(R u76 Z546 76)⟩,⟨Z786,(R u101 Z1985 101),Z3689,Z786⟩,⟨(R u85 Z1105 85),(R u106 Z2366 106),(R u85 Z1105 85),(R u85 Z1105 85)⟩⟩,⟨⟨Z293,Z1540,(R Z2858 u117 117),Z293⟩,⟨(R (R u76 Z615 76) u108 108),Z1801,Z3341,(R (R u76 Z615 76) u108 108)⟩,⟨Z818,Z2042,Z3778,Z818⟩,⟨(R u85 Z1171 85),Z2411,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 (R u26 Z1242 26) 57),(R u44 Z2448 44),(R u65 Z65 65)⟩,⟨(R u65 Z437 65),Z1582,(R u57 Z3014 57),(R u65 Z437 65)⟩,⟨Z671,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3525,Z671⟩,⟨Z967,Z2170,Z3876,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1391 u89 89) u123 123),Z2618,(R u65 Z130 65)⟩,⟨Z528,(R Z1628 u28 28),Z3236,Z528⟩,⟨Z749,(R u101 Z1937 101),Z3614,Z749⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2299,(R (R Z3978 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u76 Z187 76),(R u62 Z1504 62),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u76 Z187 76)⟩,⟨Z551,(R (R Z1734 u33 33) u42 42),(R u120 Z3310 120),Z551⟩,⟨Z793,(R u101 Z1997 101),Z3718,Z793⟩,⟨(R u85 Z1110 85),(R Z2379 u126 126),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z309,Z1554,(R u120 Z2908 120),Z309⟩,⟨Z619,(R Z1814 u97 97),Z3447,Z619⟩,⟨(R u76 Z822 76),Z2046,Z3786,(R u76 Z822 76)⟩,⟨Z1193,Z2415,Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2483 u108 108),(R u1 Z99 1)⟩,⟨(R u26 Z465 26),Z1586,(R u62 (R u57 Z3112 57) 62),(R u26 Z465 26)⟩,⟨Z695,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3568,Z695⟩,⟨Z982,Z2185,Z3881,Z982⟩⟩,⟨⟨Z160,(R u76 Z1428 76),(R Z2643 u113 113),Z160⟩,⟨Z532,(R Z1632 u28 28),(R (R Z3259 u123 123) u125 125),Z532⟩,⟨Z772,(R u101 Z1941 101),Z3620,Z772⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2325 u105 105) u125 125),Z4070,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z261,(R u62 (R u26 Z1513 26) 62),(R (R Z2829 u53 53) u56 56),Z261⟩,⟨Z557,(R u106 Z1756 106),Z3322,Z557⟩,⟨Z806,Z2009,Z3756,Z806⟩,⟨(R u21 Z1131 21),Z2388,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z335,Z1559,(R u57 Z2921 57),Z335⟩,⟨Z645,(R u44 Z1820 44),Z3460,Z645⟩,⟨(R u26 Z897 26),Z2050,Z3823,(R u26 Z897 26)⟩,⟨Z1216,Z2420,Z1216,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1222,Z2427,(R u65 Z25 65)⟩,⟨Z401,Z1565,(R u57 Z2927 57),Z401⟩,⟨Z654,(R Z1865 u108 108),Z3508,Z654⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u120 Z2056 120),Z3854,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1364 u28 28),(R u57 (R u50 Z2490 50) 57),(R u65 Z117 65)⟩,⟨(R u106 Z492 106),Z1592,(R u62 (R Z3180 u58 58) 62),(R u106 Z492 106)⟩,⟨Z720,(R u37 Z1909 37),Z3575,Z720⟩,⟨(R Z1011 u28 28),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3897,(R Z1011 u28 28)⟩⟩,⟨⟨Z177,Z1470,(R u120 Z2679 120),Z177⟩,⟨(R u76 Z543 76),Z1655,(R u62 Z3267 62),(R u76 Z543 76)⟩,⟨Z780,(R u37 Z1970 37),Z3665,Z780⟩,⟨(R u21 Z1083 21),(R u106 Z2356 106),(R (R Z4151 u60 60) u124 124),(R u21 Z1083 21)⟩⟩,⟨⟨Z288,(R u62 (R u26 Z1519 26) 62),(R u120 Z2840 120),Z288⟩,⟨(R u76 Z605 76),Z1797,Z3331,(R u76 Z605 76)⟩,⟨(R u76 Z814 76),Z2026,Z3764,(R u76 Z814 76)⟩,⟨(R u85 Z1157 85),Z2401,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),Z2432,(R u1 Z43 1)⟩,⟨Z405,Z1572,(R u57 Z3011 57),Z405⟩,⟨(R Z668 u69 69),(R Z1870 u108 108),Z3517,(R Z668 u69 69)⟩,⟨Z945,(R (R Z2086 u33 33) u42 42),Z3873,Z945⟩⟩,⟨⟨(R u65 Z127 65),(R Z1388 u89 89),Z2594,(R u65 Z127 65)⟩,⟨(R u106 Z503 106),Z1605,Z3233,(R u106 Z503 106)⟩,⟨Z746,(R u101 Z1932 101),Z3591,Z746⟩,⟨Z1038,(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),(R (R Z3958 u60 60) u124 124),Z1038⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z1496 u89 89) u125 125),(R u62 (R u50 Z2770 50) 62),(R u76 Z182 76)⟩,⟨(R u76 Z547 76),Z1712,(R u120 Z3298 120),(R u76 Z547 76)⟩,⟨Z787,(R u101 Z1986 101),Z3696,Z787⟩,⟨(R u85 Z1106 85),(R u106 Z2368 106),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1548 u90 90) u126 126),(R u120 Z2903 120),(R Z298 u69 69)⟩,⟨(R (R u76 Z616 76) u108 108),Z1808,Z3380,(R (R u76 Z616 76) u108 108)⟩,⟨Z819,(R u120 Z2043 120),Z3780,Z819⟩,⟨Z1182,Z2412,Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 (R u26 Z1245 26) 57),Z2459,(R u65 Z68 65)⟩,⟨(R u65 Z443 65),Z1583,(R u57 Z3015 57),(R u65 Z443 65)⟩,⟨Z678,(R u101 Z1889 101),Z3563,Z678⟩,⟨Z969,(R u44 Z2174 44),Z3878,Z969⟩⟩,⟨⟨Z139,(R (R Z1393 u89 89) u123 123),Z2639,Z139⟩,⟨Z529,(R Z1629 u28 28),Z3247,Z529⟩,⟨Z755,(R u101 Z1938 101),Z3615,Z755⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),Z4025,(R u85 Z1060 85)⟩⟩,⟨⟨Z190,(R u62 (R u26 Z1507 26) 62),Z2806,Z190⟩,⟨Z554,(R u106 Z1749 106),Z3317,Z554⟩,⟨Z797,(R u101 Z1998 101),Z3725,Z797⟩,⟨(R u85 Z1111 85),Z2382,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z318,Z1556,(R u120 Z2909 120),Z318⟩,⟨Z621,(R Z1815 u97 97),Z3454,Z621⟩,⟨Z823,(R u120 Z2047 120),Z3789,Z823⟩,⟨Z1196,Z2416,Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2484 u108 108),(R u1 Z102 1)⟩,⟨(R u26 Z476 26),Z1587,(R u57 Z3124 57),(R u26 Z476 26)⟩,⟨Z697,Z1905,Z3569,Z697⟩,⟨(R Z985 u81 81),Z2196,Z3882,(R Z985 u81 81)⟩⟩,⟨⟨(R u76 Z172 76),(R u76 Z1437 76),(R u50 Z2650 50),(R u76 Z172 76)⟩,⟨(R Z534 u12 12),Z1643,(R (R Z3260 u123 123) u125 125),(R Z534 u12 12)⟩,⟨Z773,Z1958,Z3635,Z773⟩,⟨Z1076,Z2329,(R (R Z4076 u60 60) u124 124),Z1076⟩⟩,⟨⟨Z262,Z1514,(R (R Z2830 u53 53) u56 56),Z262⟩,⟨Z558,(R (R Z1761 u97 97) u114 114),Z3323,Z558⟩,⟨(R u76 Z808 76),Z2011,Z3758,(R u76 Z808 76)⟩,⟨(R u21 Z1133 21),Z2389,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z344,Z1560,(R u57 Z2922 57),Z344⟩,⟨Z647,Z1822,Z3462,Z647⟩,⟨(R u50 (R u26 Z898 26) 50),(R u120 Z2051 120),Z3825,(R u50 (R u26 Z898 26) 50)⟩,⟨(R u120 Z1217 120),Z2421,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
