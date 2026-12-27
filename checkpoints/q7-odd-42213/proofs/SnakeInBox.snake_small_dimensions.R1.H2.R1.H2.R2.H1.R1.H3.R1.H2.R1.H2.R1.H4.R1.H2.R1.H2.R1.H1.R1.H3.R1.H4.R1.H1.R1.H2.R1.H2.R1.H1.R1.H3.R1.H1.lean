import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2677525 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 123705863938201) (lf 6241755205) (lf 8658067553)) (node (lf 24740957921293) (lf 11879686309) (lf 120960574849172) (lf 3350935)) (node (lf 86321931657349) (lf 12148048020) (lf 778331) (lf 3449251)) (node (lf 85835946946058649289785356) (lf 35738356260897) (lf 128108407095464) (lf 85835946946058649289785356))) (node (node (lf 13221666949) (lf 55528894341157) (lf 7449731143) (lf 3350935)) (node (lf 113810124972175) (lf 7449468943) (lf 6241869851) (lf 3260747)) (node (lf 1677910023) (lf 12685107355) (lf 12987084341976316379168) (lf 86871082516496)) (node (lf 34636696838159) (lf 55530236715013) (lf 16040706222) (lf 34636696838159))) (node (node (lf 7305658333200028598407) (lf 11745435815) (lf 44535388905489) (lf 3522841)) (node (lf 7674638256168252850316) (lf 35737416605713) (lf 68725987057741) (lf 3539287)) (node (lf 119307280507029) (lf 139101174472891) (lf 9445746397716005191840) (lf 1474612)) (node (lf 1318945) (lf 647239) (lf 1007715) (lf 1318945))) (node (node (lf 84122371432581) (lf 792726454291169416) (lf 14027399313) (lf 3211569)) (node (lf 29139004497941) (lf 12953460881) (lf 123709890928845) (lf 3457381)) (node (lf 32437673615379) (lf 1564735) (lf 7449944103) (lf 32437673615379)) (node (lf 35736342700049) (lf 12101532530700077006856) (lf 14020102025499227422780) (lf 35736342700049)))) (node (node (node (lf 9798992004) (lf 123705863905425) (lf 100344827939109294114897932) (lf 17249050849)) (node (lf 95118293082253) (lf 11611185293) (lf 188022797254678) (lf 3506497)) (node (lf 117108257235077) (lf 12752044182) (lf 778271) (lf 3391869)) (node (lf 121508719730843) (lf 106115691323553) (lf 1639370194458083372) (lf 121508719730843))) (node (node (lf 1543626759) (lf 99517145063557) (lf 16040730831) (lf 3547567)) (node (lf 927837190414786694) (lf 16040468655) (lf 14832853147) (lf 3211601)) (node (lf 87421443301523) (lf 35738222026805) (lf 123710025179345) (lf 86871887822876)) (node (lf 86441664369572614550765582) (lf 117111747322053) (lf 17248919761) (lf 86441664369572614550765582))) (node (node (lf 13745036271621) (lf 95668787273862) (lf 123709085573321) (lf 3440925)) (node (lf 1812111379) (lf 106114751783081) (lf 51132995575837) (lf 3277149)) (node (lf 119307817394325) (lf 106115557138605) (lf 827491) (lf 123159530176596)) (node (lf 53328528793629) (lf 13423403142) (lf 811059) (lf 53328528793629))) (node (node (lf 110511187370117) (lf 1044931881915941000) (lf 679955) (lf 3375413)) (node (lf 46732801155093) (lf 1482805) (lf 139103053717709) (lf 3424615)) (node (lf 120407194837147) (lf 4228341791) (lf 1612349146718289990) (lf 120407194837147)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 139104127525053) (lf 88521357631641)))) (node (node (node (lf 2483200005) (lf 8264866511433774596240) (lf 14832738501) (lf 141304157438144)) (node (lf 17043571204103) (lf 8707709976289488437388) (lf 123709622493385) (lf 3375433)) (node (lf 117110136348821) (lf 4362412057) (lf 123160269373646) (lf 3539325)) (node (lf 8117288054694580748428) (lf 1153027620231151776) (lf 16980484301) (lf 8117288054694580748428))) (node (node (lf 9597689991) (lf 125906229502117) (lf 16040845519) (lf 3440913)) (node (lf 82208726765350394861289480) (lf 12819226767) (lf 68725987057755) (lf 3473749)) (node (lf 10268893319) (lf 68723839311925) (lf 141302345474265) (lf 1277980)) (node (lf 122608365609119) (lf 125908377247941) (lf 17248886961) (lf 122608365609119))) (node (node (lf 40134926016521) (lf 3288670247) (lf 123709085573265) (lf 3522847)) (node (lf 84672462880915) (lf 11879702673) (lf 105181121531399715726917660) (lf 3440993)) (node (lf 972865490711134356) (lf 139101174472877) (lf 13134568226422340206628) (lf 1867876)) (node (lf 53328528793617) (lf 44535120453641) (lf 8389615707) (lf 53328528793617))) (node (node (lf 110512261177481) (lf 1532077) (lf 1531274456545771540) (lf 3522869)) (node (lf 46732801122309) (lf 4094074901) (lf 1826911) (lf 3309933)) (node (lf 837756402579759250) (lf 106115691405471) (lf 1908841) (lf 837756402579759250)) (node (lf 88521357598865) (lf 181425459019852) (lf 139104060407996) (lf 88521357598865)))) (node (node (node (lf 11074084997) (lf 55528357437477) (lf 1695823) (lf 3227907)) (node (lf 87420906365063) (lf 3288719375) (lf 123159866671304) (lf 3490121)) (node (lf 7822230220957683957892) (lf 4094124083) (lf 12986944728738600452128) (lf 3441023)) (node (lf 1302559) (lf 46734412161093) (lf 1957999) (lf 1302559))) (node (node (lf 10134610055) (lf 1026919682362613892) (lf 1712209) (lf 3178773)) (node (lf 114910844690577) (lf 1450033) (lf 68725718605853) (lf 3408215)) (node (lf 1253401) (lf 68723570810909) (lf 123709622460577) (lf 138549069316126)) (node (lf 8191210140627843104918) (lf 5302198343) (lf 1071986469257216176) (lf 8191210140627843104918))) (node (node (lf 110510650499207) (lf 89464347790445215167578120) (lf 15101206733) (lf 3195179)) (node (lf 29139004465171) (lf 12953460909) (lf 123709890977949) (lf 3539297)) (node (lf 1269787) (lf 139100905971869) (lf 129757943210180) (lf 1269787)) (node (lf 53328528777241) (lf 12101424440460528091144) (lf 2072701) (lf 53328528777241))) (node (node (lf 7379454313395251101828) (lf 3288703013) (lf 121510330671253) (lf 3391803)) (node (lf 117108257235091) (lf 103915996881045) (lf 794719) (lf 3391859)) (node (lf 1286173) (lf 12819325087) (lf 15638241481) (lf 1286173)) (node (lf 123705863954577) (lf 14631420108) (lf 1720445434587758654) (lf 123705863954577))))) (node (node (node (node (lf 1106053) (lf 106113677893777) (lf 7315497029) (lf 8658067521)) (node (lf 42333143965709) (lf 12685025453) (lf 990910679573102740) (lf 3375425)) (node (lf 99516339658901) (lf 1564839) (lf 6376087583) (lf 3187075)) (node (lf 85837127663781805736280084) (lf 96718788228421268288176160) (lf 1941613) (lf 85837127663781805736280084))) (node (node (lf 13221798021) (lf 55528894275589) (lf 7449731087) (lf 3416479)) (node (lf 113811198713999) (lf 11879702695) (lf 6376087579) (lf 3293515)) (node (lf 2080563219) (lf 12819325083) (lf 123710025212121) (lf 123154966773776)) (node (lf 86441664234464075638292494) (lf 55531042086981) (lf 16040960233) (lf 86441664234464075638292494))) (node (node (lf 1122313) (lf 96218610196615) (lf 53331750395921) (lf 3293467)) (node (lf 7674638256168252850312) (lf 35737416572945) (lf 53332555702301) (lf 3359067)) (node (lf 88520954929289) (lf 103916399665309) (lf 9445746397716005126304) (lf 116561118134336)) (node (lf 18144022470681) (lf 581639) (lf 1007699) (lf 18144022470681))) (node (node (lf 92918464454789) (lf 1044931881915957412) (lf 15101206673) (lf 3244337)) (node (lf 46731190542357) (lf 3959857203) (lf 139103322218709) (lf 3506533)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 7047012391) (lf 10404369013426366930962)) (node (lf 53328528744465) (lf 119310502109321) (lf 14020088513050138345532) (lf 53328528744465)))) (node (node (node (lf 1089541) (lf 123708011454617) (lf 14027432133) (lf 17249050817)) (node (lf 112710479126669) (lf 15906218149) (lf 188021991850006) (lf 3522881)) (node (lf 117110136316053) (lf 4362510377) (lf 6375989279) (lf 3416479)) (node (lf 103914654638229) (lf 106115557105825) (lf 1639378441399271468) (lf 103914654638229))) (node (node (lf 2617368583) (lf 125906229469349) (lf 14027448463) (lf 3383707)) (node (lf 927837191354310790) (lf 12819226791) (lf 122060556427418) (lf 3375445)) (node (lf 10268893331) (lf 68723570860085) (lf 141302345490649) (lf 98966515908636)) (node (lf 88521357615247) (lf 125908377215173) (lf 17248919729) (lf 88521357615247))) (node (node (lf 40133852209157) (lf 1384489) (lf 14027448521) (lf 3522845)) (node (lf 82814444134824463330082835) (lf 11879702697) (lf 68725718556701) (lf 3318163)) (node (lf 119307280490633) (lf 106115557138589) (lf 1876069) (lf 1736788)) (node (lf 35736342749209) (lf 13826056326) (lf 679987) (lf 35736342749209))) (node (node (lf 110512261111941) (lf 483373) (lf 1744981) (lf 3391797)) (node (lf 29139004465157) (lf 3557187621) (lf 121510330736797) (lf 3457383)) (node (lf 102814874558611) (lf 4228243487) (lf 1612349146718289958) (lf 102814874558611)) (node (lf 88521357631633) (lf 8560262138234951729288) (lf 140754468831452) (lf 88521357631633)))) (node (node (node (lf 4630814725) (lf 8265006124671624773784) (lf 15906480325) (lf 3162371)) (node (lf 25840603766799) (lf 1433647) (lf 123709622493337) (lf 3408201)) (node (lf 117110136283269) (lf 171528109326376) (lf 122610177917086) (lf 3359103)) (node (lf 8117414157133615939732) (lf 1153027620231053472) (lf 16980484269) (lf 8117414157133615939732))) (node (node (lf 10134560903) (lf 125906229436549) (lf 14966972559) (lf 3457297)) (node (lf 82209907356971112272592904) (lf 16040583343) (lf 53332555816989) (lf 3490133)) (node (lf 10671546515) (lf 68723839311917) (lf 123709890961569) (lf 98966650126366)) (node (lf 87421577519247) (lf 1026932878649892996) (lf 17248690353) (lf 87421577519247))) (node (node (lf 40134926082057) (lf 3288670245) (lf 14027448465) (lf 3227943)) (node (lf 1220629) (lf 106114751766697) (lf 105181121517887267174711324) (lf 3473761)) (node (lf 972861642219094152) (lf 139101174472861) (lf 13134550210374361710628) (lf 2064508)) (node (lf 53330676293663) (lf 44535120437257) (lf 8389615675) (lf 53330676293663))) (node (node (lf 110512261243017) (lf 1532079) (lf 1531270608053633044) (lf 3211577)) (node (lf 83417800140907063963435012) (lf 3557072917) (lf 6510338139) (lf 3285391)) (node (lf 981871590655615122) (lf 12953575599) (lf 7047258185) (lf 981871590655615122)) (node (lf 106113677910169) (lf 1695949) (lf 1153060608667254972) (lf 106113677910169)))) (node (node (node (lf 13221568645) (lf 29139809902597) (lf 5436465223) (lf 3252619)) (node (lf 96216999387271) (lf 7449485359) (lf 123159866671256) (lf 3162443)) (node (lf 1237015) (lf 4228341811) (lf 12987084341976450695200) (lf 3506559)) (node (lf 34636831121431) (lf 55530505183301) (lf 909391) (lf 34636831121431))) (node (node (lf 11208351879) (lf 1026919682631049348) (lf 53331750412361) (lf 3211543)) (node (lf 6493974569610265067656) (lf 35737416622121) (lf 53332555767885) (lf 3424599)) (node (lf 18143619768341) (lf 68723570745373) (lf 141302345441441) (lf 1376296)) (node (lf 8191210140627843104910) (lf 598087) (lf 1153052362329948336) (lf 8191210140627843104910))) (node (node (lf 92919001325703) (lf 97318121824393) (lf 123709085556881) (lf 3244331)) (node (lf 46731190509587) (lf 11879686289) (lf 139103053766869) (lf 3375461)) (node (lf 17044376608787) (lf 139100905906333) (lf 129757943210148) (lf 17044376608787)) (node (lf 35736342732817) (lf 99135754491495030974873608) (lf 70926889492573) (lf 35736342732817))) (node (node (lf 1155085) (lf 4094042157) (lf 120960776315076) (lf 3440955)) (node (lf 99516339626131) (lf 103366241058964) (lf 6510338079) (lf 3424627)) (node (lf 51129237069845) (lf 12819226783) (lf 15638241449) (lf 51129237069845)) (node (lf 123708011454623) (lf 6241787981) (lf 1720445433782452286) (lf 123708011454623))))) (node (node (node (node (lf 1204357) (lf 123708011454621) (lf 7315628109) (lf 8657838145)) (node (lf 86321394720901) (lf 15906250925) (lf 6375923735) (lf 3408193)) (node (lf 117108525703317) (lf 1564823) (lf 778319) (lf 3219847)) (node (lf 85837127663781805736230924) (lf 106115691421873) (lf 68726792429645) (lf 85837127663781805736230924))) (node (node (lf 1105927) (lf 99517413531813) (lf 14027448519) (lf 3449251)) (node (lf 113810124955783) (lf 12819243183) (lf 104576584825608357357961242) (lf 3342667)) (node (lf 2080563207) (lf 104466222637210) (lf 141302345490653) (lf 1179664)) (node (lf 86441664369572614550798358) (lf 55531042021381) (lf 15906709713) (lf 86441664369572614550798358))) (node (node (lf 13745036271623) (lf 11342766215) (lf 53331750363153) (lf 3326235)) (node (lf 7674638256168252833928) (lf 11215841098488869093392) (lf 68725987057693) (lf 3391835)) (node (lf 119307817394327) (lf 139100906021045) (lf 9445746397715736690848) (lf 1572928)) (node (lf 18144022470673) (lf 113812943986823) (lf 1007667) (lf 18144022470673))) (node (node (lf 110510650499205) (lf 1044928033423917192) (lf 696403) (lf 3227955)) (node (lf 29138736029701) (lf 3557187603) (lf 139103322218701) (lf 3359079)) (node (lf 87421711769747) (lf 4362592303) (lf 7449894983) (lf 87421711769747)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 141304224653501) (lf 53330676293657)))) (node (node (node (lf 2483101701) (lf 123708011454609) (lf 14832771277) (lf 141304224555201)) (node (lf 918828892453707908) (lf 12684992653) (lf 188022797156374) (lf 3547567)) (node (lf 99516339626117) (lf 4362510361) (lf 123710025195679) (lf 3441021)) (node (lf 121508719730829) (lf 869299194305052832) (lf 16980484325) (lf 121508719730829))) (node (node (lf 2617434119) (lf 125905424130181) (lf 14966972615) (lf 3293455)) (node (lf 1187857) (lf 11745419407) (lf 1810525) (lf 3391829)) (node (lf 87421443301511) (lf 35738221977645) (lf 123710025179297) (lf 116558702215196)) (node (lf 105014166282395) (lf 117111478853765) (lf 15906513073) (lf 105014166282395))) (node (node (lf 22541666230281) (lf 2751782949) (lf 114912858284177) (lf 3359007)) (node (lf 10134659219) (lf 106114751783057) (lf 68725718491165) (lf 3375457)) (node (lf 720660063086346376) (lf 139101174472885) (lf 59930430971973) (lf 1835104)) (node (lf 53328528793625) (lf 1646665) (lf 1666398938913718322) (lf 53328528793625))) (node (node (lf 92919001391241) (lf 163831125229612) (lf 1531274456545771588) (lf 3424565)) (node (lf 46731190509573) (lf 33538661834773) (lf 139103053717661) (lf 3506535)) (node (lf 102815008776339) (lf 11732417495893935505438) (lf 1612345847780524070) (lf 102815008776339)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 140754468831420) (lf 106113677910173)))) (node (node (node (lf 9463472261) (lf 8265006124671624773776) (lf 13758931085) (lf 3187075)) (node (lf 43432789811215) (lf 3288719399) (lf 119311307448473) (lf 3424585)) (node (lf 6641530511650192507012) (lf 171527303921688) (lf 1843297) (lf 3383707)) (node (lf 8117414155484147122316) (lf 1153027620096835744) (lf 139104127590573) (lf 8117414155484147122316))) (node (node (lf 11208302727) (lf 810742502202318980) (lf 16040714383) (lf 3522833)) (node (lf 82209907429036952849072136) (lf 16040452239) (lf 68725718605909) (lf 3539285)) (node (lf 10671546503) (lf 68723839311901) (lf 123709890896033) (lf 123155906297886)) (node (lf 7010483411371519295630) (lf 1026937276964839556) (lf 1153052362330144976) (lf 7010483411371519295630))) (node (node (lf 84122371432583) (lf 3288670217) (lf 123709085556937) (lf 3309863)) (node (lf 15944596496403) (lf 11879686313) (lf 123709890978005) (lf 3490145)) (node (lf 972865490711134344) (lf 103915996946589) (lf 128108474179749) (lf 972865490711134344)) (node (lf 18143888220177) (lf 57729796874249) (lf 1007707) (lf 18143888220177))) (node (node (lf 6198790635083801870468) (lf 12483674284) (lf 12544200348022960848916) (lf 3227961)) (node (lf 86321931657363) (lf 33538661720085) (lf 6510338139) (lf 3482023)) (node (lf 981886983952629915) (lf 12953575583) (lf 7047258153) (lf 981886983952629915)) (node (lf 123705863954585) (lf 1794253) (lf 8657952863) (lf 123705863954585)))) (node (node (node (lf 13221601413) (lf 55528894308389) (lf 7449747535) (lf 3293443)) (node (lf 113809185431687) (lf 7449468967) (lf 123159866572952) (lf 3195211)) (node (lf 1677910035) (lf 94905178124558541550665754) (lf 106390194929471084095471648) (lf 3539327)) (node (lf 17044242358287) (lf 55531042054213) (lf 909359) (lf 17044242358287))) (node (node (lf 13355901063) (lf 1368103) (lf 44535523123217) (lf 3375385)) (node (lf 7674566190327676371080) (lf 35737416622097) (lf 68725987057749) (lf 3473751)) (node (lf 10330320810210796666888) (lf 106115557187765) (lf 141302345375905) (lf 116560312827956)) (node (lf 8191210140627843072142) (lf 4899528711) (lf 1153052362061512880) (lf 8191210140627843072142))) (node (node (lf 110511187370119) (lf 97318121808009) (lf 15101206729) (lf 3309867)) (node (lf 46732801122323) (lf 12953460905) (lf 121510733455517) (lf 3391845)) (node (lf 32437673631771) (lf 7084401006900703232156) (lf 1062977070777794724) (lf 32437673631771)) (node (lf 53328528777233) (lf 12101532526851584983048) (lf 14020102025499227553884) (lf 53328528777233))) (node (node (lf 15944059559941) (lf 7315267629) (lf 120960776315028) (lf 3211583)) (node (lf 117108525670547) (lf 12617949348) (lf 6510338127) (lf 3506547)) (node (lf 51131384569883) (lf 864796144299262110) (lf 128108474212521) (lf 51131384569883)) (node (lf 88521223381137) (lf 7315529805) (lf 1720442135247568958) (lf 88521223381137))))) (node (node (node (node (lf 1204359) (lf 106113677861009) (lf 6241755149) (lf 70926889394241)) (node (lf 95117487743109) (lf 12684992677) (lf 188022797254726) (lf 3473729)) (node (lf 99516071190661) (lf 1368215) (lf 6375989279) (lf 3375485)) (node (lf 103914386186381) (lf 106115691421857) (lf 68726792429613) (lf 103914386186381))) (node (node (lf 1006706695) (lf 125905692598437) (lf 14966989007) (lf 3514795)) (node (lf 113811198828687) (lf 11879702671) (lf 14967087323) (lf 3391821)) (node (lf 10256524826167014998022) (lf 1548349) (lf 123710025212065) (lf 1245208)) (node (lf 86441664369572614550798350) (lf 11953940561512800755716) (lf 15906709681) (lf 86441664369572614550798350))) (node (node (lf 40133852209159) (lf 11745419399) (lf 12396576851988690042896) (lf 3375389)) (node (lf 1543675923) (lf 11215908654132681342992) (lf 68725718556749) (lf 3178845)) (node (lf 88520954912905) (lf 139100906021021) (lf 9445746396616225063072) (lf 1638472)) (node (lf 35736342749213) (lf 13826064583) (lf 811091) (lf 35736342749213))) (node (node (lf 92919001325701) (lf 1044931881915957384) (lf 745555) (lf 3309875)) (node (lf 46730922074117) (lf 1378133375302656018) (lf 139103322218653) (lf 3408231)) (node (lf 102815008792731) (lf 4362592287) (lf 7449665575) (lf 102815008792731)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 141304224522429) (lf 53330676293649)))) (node (node (node (lf 4630585349) (lf 7084274890716363292816) (lf 14027432077) (lf 17248821441)) (node (lf 1171471) (lf 15906349229) (lf 1540282755110715414) (lf 3178821)) (node (lf 117108525670533) (lf 3557105689) (lf 123710025097375) (lf 3506557)) (node (lf 6936696433977169445004) (lf 1153027620231151792) (lf 15906676909) (lf 6936696433977169445004))) (node (node (lf 4764917767) (lf 99517413499013) (lf 16040714439) (lf 3408145)) (node (lf 44533509398541) (lf 16040452263) (lf 53332555817045) (lf 3424597)) (node (lf 10671562903) (lf 35738221977629) (lf 123709890961617) (lf 123155772080156)) (node (lf 88521357582479) (lf 125907571875973) (lf 17248886993) (lf 88521357582479))) (node (node (lf 40133852274697) (lf 22542605918217) (lf 15101206735) (lf 3440927)) (node (lf 10403094675) (lf 12953460911) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 7969714099905612644488) (lf 106115557073053) (lf 13134568226422340206660) (lf 138553498501216)) (node (lf 35736342749201) (lf 44535120453701) (lf 1024123) (lf 35736342749201))) (node (node (lf 110511187435657) (lf 1433773) (lf 12544200348022960848916) (lf 3506485)) (node (lf 46732801187861) (lf 29140480991253) (lf 9298167940976811278492) (lf 3195245)) (node (lf 120407194820755) (lf 12953575611) (lf 1612349146718060582) (lf 120407194820755)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 140754468700348) (lf 123705863954589)))) (node (node (node (lf 10000343173) (lf 1351717) (lf 15906611405) (lf 3195139)) (node (lf 9961593105863934074886) (lf 4228259887) (lf 123709622395033) (lf 3457353)) (node (lf 7822122132367603810436) (lf 4228358203) (lf 12987084341976450695248) (lf 3408255)) (node (lf 8117414157133615890572) (lf 1613893) (lf 1135037413527748780) (lf 8117414157133615890572))) (node (node (lf 13355786375) (lf 1026915284316102788) (lf 8781650092566125265038) (lf 3522835)) (node (lf 82209907429036952849055752) (lf 8781505959783715618958) (lf 51133398294557) (lf 3359063)) (node (lf 711652314142883974) (lf 68723570810925) (lf 141302345474209) (lf 1294366)) (node (lf 8191075032088930599054) (lf 1630279) (lf 1153052362330144944) (lf 8191075032088930599054))) (node (node (lf 92918464454791) (lf 7046832169) (lf 14027432137) (lf 3375401)) (node (lf 46730922074131) (lf 106114751766673) (lf 139103322218715) (lf 3514795)) (node (lf 972865490711117960) (lf 139100905971885) (lf 130307497435301) (lf 972865490711117960)) (node (lf 35736342732825) (lf 12101532530700077023300) (lf 1007675) (lf 35736342732825))) (node (node (lf 7379382255801213173892) (lf 1417261) (lf 1531274456545656852) (lf 3309881)) (node (lf 99516071190675) (lf 11363464594523139899412) (lf 6510338127) (lf 3359091)) (node (lf 981886983818403986) (lf 106115691307167) (lf 7047028777) (lf 981886983818403986)) (node (lf 106113677910161) (lf 1794255) (lf 1720445434587889758) (lf 106113677910161)))) (node (node (node (lf 11074183301) (lf 55528088969221) (lf 5436465167) (lf 3326211)) (node (lf 96217938927759) (lf 7449600047) (lf 1794139) (lf 3244363)) (node (lf 2080579607) (lf 12819341499) (lf 12987084341976450596896) (lf 85771570872336)) (node (lf 34636696870927) (lf 46734143692805) (lf 16040714415) (lf 34636696870927))) (node (node (lf 13356032135) (lf 1324083581899038726) (lf 53331750395977) (lf 3408153)) (node (lf 7674638247921714299016) (lf 35737416605737) (lf 53332555767837) (lf 3490135)) (node (lf 88520954929301) (lf 106115557187741) (lf 9445746397716005191888) (lf 123157382692916)) (node (lf 8191210140077751713934) (lf 4899528711) (lf 1153051262549885104) (lf 8191210140077751713934))) (node (node (lf 110512261111943) (lf 128104447385737) (lf 123709085524113) (lf 3178801)) (node (lf 15944596496389) (lf 11879653521) (lf 139103053766813) (lf 3424613)) (node (lf 50029859676187) (lf 9298023808194401632412) (lf 127558718357668) (lf 50029859676187)) (node (lf 53330676293661) (lf 12101532530700077023240) (lf 14020102025499227553852) (lf 53330676293661))) (node (node (lf 24740152582149) (lf 3020201997) (lf 118761551593620) (lf 3309887)) (node (lf 117110136283283) (lf 12617949332) (lf 6510338079) (lf 3252619)) (node (lf 33537319477269) (lf 1581121) (lf 15638012073) (lf 33537319477269)) (node (lf 106113677893785) (lf 5436448781) (lf 2105473) (lf 106113677893785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223aac3bb090d 0xbea3abc05500c2 0x1d66086822f06aa 0x1d6e086822905f5) (w 0x12223aec5cf0bf1 0x170c2fc475f88ca 0x17403480088ec3 0x1d9638586dc8ec7)) (q (w 0xbfa3b3c4fb0919 0x1c5435b47698696 0x12343b6c6910ed7 0x1dbe1dd857707ba) (w 0x1b3c3b8c70b0e11 0x1dd628d85dd0ee7 0x6523bbc5850982 0x2fa0cac4150822))) (q (q (w 0x1de61fc808d013a 0x11f42c680210765 0x18f23bdc5eb08f6 0xb0c39d477d8ed6) (w 0x1dfe02a805b0e4a 0x143c3c0c50d07f1 0x1e162e584888f07 0x223c3c46508e1)) (q (w 0x1c4a3c4c0f7020e 0x1e36383878b8e2a 0x173c28485e10bf2 0x1d9e08f87668f1f) (w 0x1d4c3a2860d0bd5 0x7d40aa47918e9a 0xdc41bb82748f27 0xdde0f9815486e3)))) (q (q (q (w 0x1d2a3cac5490ad1 0x1c9c3cbc747092a 0x1d3424b87468f33 0x11f23cec7270f37) (w 0x1c54355479f8216 0x121c23787a18d6e 0x1cdc0fd874488df 0x119423747a38e9a)) (q (w 0x1e96385868488df 0x1c4c3d3c7150d99 0x11ca3d5c51f0f53 0x1ebe24387ad8f42) (w 0x1bde31586f70b99 0x1ec637586f50d79 0x1b3c3d9c70b0d59 0x1ede2c685588f6b))) (q (q (w 0x121c3d3c7a70d6d 0x1b5636b86d48f73 0x19243ddc7010d5d 0x146223ac18508ea) (w 0xea423d47bd8f6a 0x49e31d81268f7f 0x146231dc1e90369 0x1cb2251c4a30942)) (q (w 0x9d2396c72b0216 0xb741ca47c185a6 0x1f160f481b68f87 0x1d2a3e3c45d0a8d) (w 0x17ca3e4c7410216 0x1b2c35147cb8b1a 0x9b41f887cd8cba 0x1f4607f82fe8f9f))))) (q (q (q (q (w 0x17ba3e9c0ff0011 0xfc13247d5869a 0x1f6612283088faf 0x91402047db86ea) (w 0x1f7e1ac85ee8fbb 0x1cb408181050e79 0xfac20583ec8e5b 0x1cf614082748817)) (q (w 0x17ca335c70b0cd5 0x1b5c33747e18b22 0x1bd435847e38d66 0x154c23987e58dc2) (w 0x1fa61ac82fe8fcf 0x1aca3f5c2410611 0x11241fc47ed8dae 0x8040f487348fdf))) (q (q (w 0x138426a83f88fe3 0x1fd638a86e48fe7 0x17542fc47f78db6 0x1fee2c685b68ff3) (w 0x1f7a32ec65d04d9 0x10441fc47fd89ce 0x15142a3842d094e 0xb4c1128268894f)) (q (w 0x200616e83928fff 0x200e2c982d50b7d 0x22402c7610911 0x99a403c1310256) (w 0xe52404c57f05ba 0x1f4a405c1ff06a6 0x13142f047d38226 0x203e0378154901b)))) (q (q (q (w 0x16e2408c4ad0bc1 0x1e342ef48138b06 0xaac151838c8f1b 0x205e0698152902b) (w 0x157a40cc10102ad 0x115c1f7481b8756 0x1c0435d481d8752 0x1a52410c719103f)) (q (w 0xf7c36888238e02 0x9b2413c51f104b 0x1862414c36906d6 0x432d882b8dfe) (w 0xd141ab8274905b 0x4415869e905f 0x1c242f0482b87e2 0x1dcc2f048318c46))) (q (q (w 0x20d611783009067 0x1a4a41bc4f9090d 0x9d241cc6ad0e16 0x17e21a3c34706b6) (w 0x13fc28f835b8f52 0x188430f483b86ce 0x18863b587068c3f 0xbfa41ec6d70d7d)) (q (w 0x3ec3f4483f81f6 0x210e08687e89083 0x146c2f083810eb9 0x189436687070e32) (w 0x121c35b86bb0c56 0xe0625e85cf08ca 0x18ae25f80ef08e1 0x146a422c36f0721)))))) (q (q (q (q (q (w 0x1ed428d47b98f72 0x2126419851a908f 0x212e2de82850b69 0x165a426c7a70a35) (w 0x1a62425c5b51096 0x18a4320484f8dae 0xe4c1a783708c83 0x11b2428c1ed072a)) (q (w 0x38c3954853873a 0x21563dd870c8e57 0x1acc2f085c308e1 0x19bc31286270e1a) (w 0x186400046278cda 0x1abc23846198c36 0x1e8441b461b8c4a 0xe3a312c46508e2))) (q (q (w 0x6e2336c2ab0546 0x18a433846b382ce 0x19c6416826c8c53 0x9b2416c23105f9) (w 0x215423848578cb6 0x1a7e34f83f090b3 0xbea42dc33d04e9 0x9d242ec553042e)) (q (w 0x178242fc3550686 0x1ab4384846d0b86 0x171c42e46238c46 0x21762c6855a8e13) (w 0xbfa430c01f05fd 0x1bd434b4863850e 0x1cae074872a8d2f 0x17e2432c085032d)))) (q (q (q (w 0x1ecc31f48678b8a 0x1854309800090d3 0x18561ba838c8c27 0x146a435c4bf0a35) (w 0x13e41c0486d83b2 0x21a643484708703 0x210642088430011 0x20da421c4f90f71)) (q (w 0x1e94356486f88ca 0x21c63d3851e8f4b 0xb6c0604873891a 0x21de0b280d090eb) (w 0x12fc312487981fa 0x21f603080bc90f7 0x195a43dc0ef10f5 0x1b4061487f8e2a))) (q (q (w 0xce40e488489103 0x221640f84869107 0x2a243ec08510f9 0x1cc0ab4887855a) (w 0x222e1a4885a9113 0x2202446c28706bd 0x1c5436d488185be 0x14241b385f8911f)) (q (w 0x224e42a85e09123 0xce407784cb0f0e 0xbfc41a885a912b 0x15a42e085fc906b) (w 0xeec284848c90b7 0xe44166888a912f 0xa142f648998726 0x1df63be813c9137))))) (q (q (q (q (w 0xb3c1c9489d912e 0x18f4069813c913f 0x1adc1cb871508fe 0x70c28488970ede) (w 0x6ea450c053023e 0x148c1fc8177014e 0x11fc24084e109aa 0xbfc01182730696)) (q (w 0x7ec3e98301106a 0xb841c941bb8012 0x17840ea85ff0e4a 0x1c0431f870d027a) (w 0x11c435686af0e16 0xd343a985cf0996 0xbf241ac0e3064e 0x27c061486190c2))) (q (q (w 0x1d1c392845f059a 0x20d40218053009a 0x21841a5888b0e62 0x240dd874b08ca) (w 0xc2408d8133026a 0x122241ac37503f6 0x1ab438585090d72 0x1cc426580e308e2)) (q (w 0x47c1a6834b0ea6 0x183c1c848a388ca 0x229e08b8205114b 0xc2417f8861019a) (w 0x1e442ed875c9153 0x15d42a88471095a 0x8c406987510a92 0xbf417f82170516)))) (q (q (q (w 0x22ae26584708f23 0xe54102873101c6 0x22b63ae85ff05b2 0x1aac36d87190f21) (w 0x1adc35d87150e02 0xdcc13a85090912 0x228c454836106de 0x4e428a846b08ca)) (q (w 0x1d1441a8737023e 0x1c9422f80be8f23 0x14c026808f0e8e 0x193c09e81a90086) (w 0x1aec38a87010c7a 0x11742dd48a98d6e 0x17f42ff8599115f 0xf9a458c5c30ec2))) (q (q (w 0x1341cb872508be 0x1b6c09e85530086 0x22c438987150c7a 0x225c24487470922) (w 0x1524284811f1152 0x183c457445f8aea 0x57c3e748b18b32 0x117c3a848b382ba)) (q (w 0xa2c14082310512 0xd841b7837304ea 0x70c06982fd042e 0x1d0417f81110e62) (w 0x183c1c7445f861e 0x138426a87ee916b 0x12441d5847b07ce 0x1d1c029889c8fdf))))))) (q (q (q (q (q (q (w 0x22d414082370fde 0x70c22f83090066 0x4443e981130e62 0x92c17e82ff01a6) (w 0x1d0441a8737023e 0xaa421b48b7861e 0x14cc1fc8393054e 0x138426a85310a46)) (q (w 0xf7c06984390902 0x1c5431e8691027a 0x22843b786b7072e 0x14c2bb83bb112e) (w 0xa9e28481c3023e 0xeac01987d308fd 0xf9a154c4910fde 0x1f3441444e188ba))) (q (q (w 0x148e041808107e2 0x148c0c0819f0161 0x1c2c380862f0c92 0x9342a986dd0dbe) (w 0x15a42b585fd0782 0x152428486e50e26 0x56c30c40b18aea 0x176c41481830cb6)) (q (w 0x1c0438c85f70bfa 0x86410f856b0dd2 0x1b6c2a9854f049a 0x127c05887150c8e) (w 0x167c39283f9009a 0xb3c2dd88b1017e 0xea42cb808d0c1e 0xcc01c84e1072e)))) (q (q (q (w 0x34c3e98113004a 0x1cc40e1830f0e82 0x11742a484910b9e 0x1d4c28487510aea) (w 0x11fc1d682368163 0x124415480b10602 0xdcc18482a70e8e 0xd2c44583490e62)) (q (w 0x1d2c45b8327069a 0x92c41a87370f22 0x2c618787410e8a 0x1d7a0c0c7010e31) (w 0x9c41be419f9152 0xc09b421984de 0x20e41f0421f800a 0xdd422f873686fb))) (q (q (w 0xc3c3a082ab1116 0x1834456875288bf 0x1c041ca86ab0e32 0x1adc35d81c10e2a) (w 0x1d2c232875f033e 0xa2414080d308be 0x47c28482fd05fe 0xdbc445873704ea)) (q (w 0x1d041b082ab06ea 0x173c2f0419f861e 0x11f2291c5ff08bf 0x1d1a2edc52b0a4a) (w 0x11fc39b8491054e 0xc0400280230376 0x1f4c17f834b0e62 0x1d1c248847c8377))))) (q (q (q (q (w 0x1cdc0ba82a709aa 0x6f2317c73104e6 0x18bc0fd83930bb6 0xd2c0dd800901a2) (w 0x1f4c15182ad05fe 0x11ea0ddc24b0492 0x14943c182370762 0xe340de82810a56)) (q (w 0x1ada292c1fb0722 0x15dc44b825910fe 0x8dc3f7874700a6 0x1cdc08f88b50502) (w 0x222c17e82170a4a 0xc01a803b048e 0x149611e824b0376 0x91c44588a705fd))) (q (q (w 0x11c22edc0070006 0x132c317c75f0f42 0x1d4c398811f0a12 0x34c30682050f46) (w 0x145417f866d102a 0x1d7a324c4650e8a 0xe4c3d1811f0a12 0x1c0435c870d0a46)) (q (w 0x11c435686af0e16 0x1d4c39880e30996 0x1924193834d0696 0x11942ed82490546) (w 0x67c18385250e96 0x92c28a87450e82 0x2c6058830f0272 0x67e19f834f04e9)))) (q (q (q (w 0xe5219fc2d904e9 0x21a409e434f85b2 0x176e42c85e08a4b 0x8dc17e465b8996) (w 0x8141ca466d84e2 0x1b7e18787408dbb 0xbf4066801f0011 0x9342a846e585fe)) (q (w 0x16743e7424d8ada 0x160c45747cd8b36 0x148e2e785230bc6 0x12443f7c3ab08fd) (w 0x171c2b648158fa6 0x20e622e83ee9053 0x132c23888550a45 0xd2c3a987310a47))) (q (q (w 0xabc3248327069a 0x119401f82490546 0x17f242cc24b0f22 0x1d4c38085cf0e32) (w 0x183c2b485ed0dd2 0x1d4445885490aea 0xbf4118828b0502 0xdcc28482751116)) (q (w 0xc2439b836106de 0x1f4c3a54869906a 0x1d2a324c2ff0c92 0x21fe06987d310b2) (w 0x205423f8023046d 0x216240ac3010922 0x21fc40a874b01c6 0x9bc324834b0e62)))))) (q (q (q (q (q (w 0x92c434803f0492 0x70c4544649876e 0x44414482810e62 0x222c17f82fd01a6) (w 0x47c284889704ea 0x1d2c1b0836f06e6 0x20d43c883090e6e 0x19243a383c9007e)) (q (w 0xd2440a874a8c93 0x1b943c883c910fe 0x92c3248307007a 0x2c618787410162) (w 0x1d12324c76d07b9 0x1e8424540b18162 0x216623283bb0f0e 0x41c0ab80190601))) (q (q (w 0xe541b9819e90d3 0x67c422487f8726 0x21fc16c82cf04ea 0x229e167888a908b) (w 0x151a1a7c349069d 0x178a22ac4e508aa 0x1f942a745e390aa 0x6060c086e88fcb)) (q (w 0x1bd437548ad8bfa 0x22be22785448dd7 0x15142dd84310b41 0x22e60348818916f) (w 0x19c245dc0931165 0x5740ad80910126 0x24e0e281a50352 0x5420aec6f50dc1)))) (q (q (q (w 0x120a370c155002e 0xc7c44648bd895a 0x1d5a446c30105fe 0x8240aa815101ee) (w 0xdc41518392917f 0xdc2460c3491116 0x230e1c8839505ae 0xb34462c09f056d)) (q (w 0xd2444588c106e2 0x12b42f748c19186 0xdbc1b9833e918f 0x67a19fc391072a) (w 0x232e43f88c9859e 0x17bc27184e7022d 0x233600180070c1a 0xf9a467c36f04e9))) (q (q (w 0x183c1ca48d1872e 0x5c00c82fa91a7 0x2c6058872691ab 0x222a452c20b1149) (w 0x82c30783930546 0xa0446948a5914a 0x235e2c685ec91a7 0xbf2452c3031149)) (q (w 0x234e13a888b11a6 0x236624984650e95 0x234e1b9836f11a5 0x223c35b48db8416) (w 0xeec1ce848b0aa6 0x8cc3a8888f8a92 0x1e743a580090aee 0x5040958301042e))))) (q (q (q (q (w 0x236c184811b0262 0x229446c84930a2a 0x1cf6152873c914b 0x34c08188ab0e61) (w 0x236e085847e91b3 0x2376231845d00f1 0x22ca30fc61f0001 0x7140c181850102)) (q (w 0x237e43488068103 0x234c18448e182a2 0x1e244038155006a 0x82c470820b020e) (w 0x9d2452c139114a 0xe4c19e834906e6 0x1d5c0ab48d3872a 0x22fc098812b0f12))) (q (q (w 0x238e04f81bc91c3 0x2242472c0990185 0xe0c34187150e26 0x1c4e2e7860306ce) (w 0x704473c7370e8a 0x804398833503ea 0x1e3a474c8a50e8a 0x8da475c60306ce)) (q (w 0x132c2f048ed8032 0xcd4389873691df 0x9cc1af48f18e8a 0x23d60af882a91e7) (w 0x224a47bc2330601 0x1e1c449c5cf0c06 0x1f2439888f98996 0x237c0a880d30206)))) (q (q (q (w 0x237e3a282e9064e 0x201c3c488d502ad 0xcd447c48fb8262 0x34c08187c90e62) (w 0x23a446f88fb02a2 0x237e452874505d2 0xe8c048815b11e9 0x193c2a981a9034a)) (q (w 0x106438a87010db6 0xf2c35b86bb0a92 0x11741f383b7091e 0x5ec0d2448f88ca) (w 0x1aac327847308da 0x1adc35d87150e02 0x1aee232839d0912 0x1174247857107dd))) (q (q (w 0x11f2247c6bb0e8e 0x142424748e989c6 0x1d443a5848f86ce 0x23dc10b802311d2) (w 0x4c440383010016 0x70408d813f0286 0x80439881f50e6e 0x10da47ac2090e4a)) (q (w 0x167c00480370062 0x149c0ba83f901a2 0x17ac27284d70a6a 0xc0400c82370b1a) (w 0x9d410081f502a6 0x1b6c376824c8a4f 0x1adc35f87150dae 0x160c24385490aea)))))))) (q (q (q (q (q (q (q (w 0x1194284845d0b76 0x113c2de424d876e 0x1d4412683c70b02 0x14d42dd424d8496) (w 0x104126858d0bd6 0xc2415282b30562 0x51c3c487c9048e 0xd1413a88f50a4e)) (q (w 0x1d14174824b06ae 0x1cdc46f8753114a 0x164c2f6424d83ea 0x14d646b82368a4f) (w 0x92c35fc2fd0a4e 0x1d4c12682ff020e 0x12b4040424d91be 0x10e4220843d0a8e))) (q (q (w 0x1c54323869107be 0x1cdc28484870d6e 0xd1413a829306f6 0x119435f832706ae) (w 0x1d1c18483bb0aee 0x1c943988763006a 0x3dc3c487c90086 0x55445f80d30206)) (q (w 0x934434880702a2 0xba412588df0ea6 0x1c9410488e0849b 0x22943a2824d0586) (w 0x10f62a4856a849b 0x11f2323c8630601 0x1c9236dc8690a6e 0x85c0118731091e)))) (q (q (q (w 0x70410082090286 0x2c08d88690602 0x1e2440388f70ea2 0x1d1409787370262) (w 0x1b6e3c486da891f 0x201c36d848f0e95 0x18243a9448f8262 0x70417f832711ce)) (q (w 0x1d4a36dc15103ea 0x76c0fa860911e2 0xb0c36d81030e62 0x1d1424788bf0e4a) (w 0x23643d2838290c7 0xd843048753066a 0x218c0aa80350612 0x1f2423287890bfe))) (q (q (w 0x40c39881db05d2 0x22fc39282c30db6 0x1d1a247c745091e 0x229424746db91a2) (w 0x132c475424d849a 0x14dc0ab448f866a 0x1a2e346868a8a6f 0xdec18482ad0379)) (q (w 0xc22431c1f50f4b 0x18242f748698546 0x23464528744917f 0x237e1dd85490ad9) (w 0x1cc43a881c70d75 0x210447b850906ce 0x4c40a088070e6e 0x5320a0c11b025e))))) (q (q (q (q (w 0x160400c85bd0a72 0x16ea29cc497046e 0x14e42c685eb0a5e 0x14e615782a30a5f) (w 0xc2415282b30a5d 0xbfc41786090a72 0x50412586470602 0x1e74249874b0ea6)) (q (w 0x16ea297c1390a2a 0x109421685430bd2 0xa941598041078e 0x20bc12383090562) (w 0x1e2430486bf0c12 0x14bc0a481070296 0x125c12587530282 0x1d2c09c85150f3a))) (q (q (w 0x208424441418926 0x173c30185091122 0x46c09787370297 0x1d2c0a084650a5f) (w 0x14e6126849311a2 0x82447382c30e49 0xb0e19381c103ea 0xdec39b81cf11cd)) (q (w 0xc24392831f04ea 0xc9c3bf803500aa 0xab415883088d77 0xd7c16881870182) (w 0x118c068832104ea 0x6435d80790012 0x176412582c3029a 0x125c17f83010c8e)))) (q (q (q (w 0x180c2f041878282 0x1c0438682ad8b9e 0x1cc435783350996 0x14e40c3810311b2) (w 0x23443a584650282 0x506452824d0926 0x8da0c3c2b91169 0x936180847f0756)) (q (w 0x10f42a487f70aa5 0x13842cc8751072e 0xf401982b70552 0x1d1c12687d30072) (w 0x87c451874b1142 0xdcc18388350e6e 0xd241a587311116 0x95c129824b0e4e))) (q (q (w 0x2c415c82510e8a 0xf41e440398282 0x1d2c2488747054e 0xc1c41a87371146) (w 0x222c1b9834b0e62 0x1d140a087270072 0x22c4456843c8073 0xe41828186849b)) (q (w 0xe63a281410162 0xa9e07184650a45 0xa9c3a587d31029 0x183c3d188d2854f) (w 0x38c2658859023e 0x1d1c1e481bb0e96 0xc2412382af054e 0x222c3a9873106e6)))))) (q (q (q (q (q (w 0xc9c1a6834b0692 0x6ee393824b0a2a 0x9343a388a9112d 0x1cc43a981c30b9e) (w 0x1d2c3e98111119a 0x1e4408f85090ea2 0x34c144828b0462 0x9d418182ff05fa)) (q (w 0xdd41b783730e6e 0xae40dd818706c2 0x95c01c87450e4e 0xe60a080b104a2) (w 0x2c60fd83710725 0x1c9a0c3c7010dd1 0x50401c81bb8622 0x9d41b9889e8073))) (q (q (w 0x220a0c3510682 0xd0413a424d806a 0x1b84126425786a2 0x3bc455424d82aa) (w 0x11943af87a1054f 0x46c10588cb0e62 0xaa609787370a12 0x16ec1b7828f04e9)) (q (w 0x21a41c942c38726 0x86c17b430386e6 0x1b5c327866f0126 0xc1e34a86990e02) (w 0x10e41cb83bb07b5 0xf6e3a3854708f6 0x113c2a284310585 0x67418e87cc8587)))) (q (q (q (w 0x94c05b80b50106 0x1c6433785fd05ee 0x1c0436b86310cf6 0xf6c34a8699060e) (w 0x127c1d9855b0ae2 0x11ec289843908b2 0xb0c3f985410a8e 0x95c3a985cf064e)) (q (w 0x1cc439b81c50a12 0x1d041858745033e 0x119431740b58072 0x94e1678256833b) (w 0x1d0418587450ea6 0xe441c982a90072 0xc1418587450416 0x11fa154c0390e82))) (q (q (w 0xc1e08481570036 0xc1c3a5860f0551 0xc2c3a2820b100e 0x22da154c0390e82) (w 0xe1413a828f11ba 0x1c124830906de 0x11ac181819f0232 0x94404180b68233)) (q (w 0x1bb42fe856d0f9a 0x1c0436b86310e32 0xf6c24f86950d32 0x1fcc1fc85c905c6) (w 0xb0c05a843908b2 0x95c3a985cf116e 0x14243a383bb0aee 0x67c3988737038a))))) (q (q (q (q (w 0xe43a0830b0e8a 0x9d413b8287051e 0xd841ba836f070a 0x1d5c3b183090e4a) (w 0x4643a580f9049a 0x1b841258303067e 0x554021815101a6 0xc2c3a2820b0552)) (q (w 0x1d1430780390e82 0x2d601c87410616 0x95c39882a70ea5 0x1c5435582cf033e) (w 0x122c1c883930d6e 0x11941dd811b060a 0x9361ba83088233 0x14242b78737047a))) (q (q (w 0x1ae437384870bea 0xa9c44a86ad0e16 0x95c39887530b9e 0xcfc23283bb033e) (w 0x4662bb81190606 0x94638c85091109 0x1e6c3a5860f0231 0x82c28a80b50926)) (q (w 0xe43a0830b0e8a 0x4663468650816b 0x1c9a143c78d0eb9 0xb0e3a082a9861e) (w 0x224201cc039016a 0x138c3cf40b58b9e 0x229c19f43058926 0xd3417f430791a6)))) (q (q (q (w 0xee01d8886870b 0x1f6a1edc1030ed1 0x7f443e449f826a 0x148e2b988de89c3) (w 0x226a29cc11f112d 0x7dc461456f86ae 0x18be302883a8beb 0x2302318c4c51105)) (q (w 0x1874000465183ee 0x630b80008c3b 0x9b2065c6370195 0x1994173426d8cb2) (w 0xb9e33382e68c2f 0xfc218ec6790639 0x1a741f846378d36 0x199635083f08cb3))) (q (q (w 0xfc2333c6a307e1 0x1a9c20443f18d4a 0x19e636184a48813 0x1732252c6c50949) (w 0x1bec2e6467b8df2 0x173637e85cc8d2b 0x19e2326c7150c99 0x1c2c18e46798e2a)) (q (w 0x10263858408863b 0x19ea252c70b0949 0x1bd4319467b8e16 0x1a5638086948c67) (w 0x18d2325c68d0c95 0x1a3406546358d1a 0x18de38186368197 0x2346c7050ddd))))))) (q (q (q (q (q (q (w 0x1c1413640018e0a 0x1966382865884db 0x19d2329c6ff0ca5 0x1bfc30b46758dfe) (w 0x199637986648c2f 0x190a316c6cb0c59 0x1b2c30e46438d96 0x199e36586668c3b)) (q (w 0x2d2322c6810c89 0x18141c040b58c06 0x1a061fa877a8703 0x1de2317c1d30c5d) (w 0x15cc44746998006 0x15e41d583ee8d37 0x191c476469d88ba 0x1d942a846a18602))) (q (q (w 0x11741d783ee8d47 0x8ac18046a58af2 0x3e408480088d4f 0x11742bf83ec8d5b) (w 0x9f420187ce8d5f 0x1862201c5510aa6 0x12242468469077a 0x20c22084088d6f)) (q (w 0x10262c284cd0736 0x6a2220c2290601 0x6a404a81a51176 0xb3416b88ce8d77) (w 0xe4a35fc3950722 0x95c16686c386e6 0xac405d46c58d7e 0x7c17e46cb854a)))) (q (q (q (w 0xa9413a866d8cda 0xe141ca83910ade 0x11b406987088daf 0x11de3d9876508ee) (w 0xbfa36bc34d0dad 0xb3413a466d8cda 0xd841c646e185ae 0x1bbe27a87f88dd3)) (q (w 0x13d437787a90a35 0x13d428d46f3895e 0x11c237cc4af0deb 0x1b343d9878b0ec2) (w 0x1bd237dc51b0d9e 0x105404646f58966 0x1bf61e283e6882b 0x187237fc4e90f7d))) (q (q (w 0x19406240d581aa 0x1644724701810a 0xfe422680c48e07 0x17e2032c08500ca) (w 0x1e2c31e444d86d2 0x1c7408c81a48e0b 0x1c0438180088e13 0x1c0e1bd88c48e03)) (q (w 0xc6e18d861710ad 0x15b2157c2af105d 0xa5421e4617805e 0xb430b42958536) (w 0x1c2e1a682fc8c2f 0xa5e14b82990351 0x185a14cc4050a9d 0x160c2f547158a92))))) (q (q (q (q (w 0x161c13d85de8ef3 0x1dee011800884f7 0x8da1f0c44507c1 0x114c060477f8b26) (w 0x1bc42c4478d8142 0x160c2df45898cce 0xaec15f865c8de3 0xafe1b9838e8577)) (q (w 0x2fa3c8c375071d 0x7ac38047a18156 0x1efe41285208e03 0x1f3c1b185d70bf1) (w 0x6060c085fa86c7 0xbfa3edc3a107b9 0x1fde1a587f38222 0x1fe6225845707f1))) (q (q (w 0x11f423f84110765 0x208600280ff102b 0x1536236854d0bb9 0x209613a882f0a4d) (w 0x180441ac5cf1091 0x13d4333483b89fe 0x1bdc35544f589fa 0x2264159888a8def)) (q (w 0x17d60fb85f50ca2 0x1bea328c4bd0a35 0xb3c13a4841897a 0xed41f5486985b2) (w 0x6c1f2440b8816 0x3fc23f487d87da 0x22163da84709107 0xc9c42448878a36)))) (q (q (q (w 0x146c3d485f6911f 0x225e2e785f68f53 0x2266168809f0181 0x44444dc85f05fd) (w 0x21843bf82fc913f 0x13c1f0477f8bda 0xe6c2c2854e87c3 0x1b8c3f6846c9143)) (q (w 0x107420d85688dc7 0x229610b83009147 0x229e06180150181 0x11fa454c1030fd1) (w 0x147a456c3ab092a 0x232458c1e3088a 0x5606080c3002a 0x1d52435c1df10d5))) (q (q (w 0x46c18448b58b86 0x11242a248b7847a 0xac405448bb8a1e 0xfdc28681b9036e) (w 0x230621683ca8153 0x230e034810702ad 0x1634462c6090bd5 0x23362c685ea9197)) (q (w 0x14720a0c141067d 0x170c24447738ee6 0x146c3d3848891a3 0x236606982f691a7) (w 0x18c627f85cf0c61 0x17ca46ec2470611 0x170c42448df8b26 0x1b3c3d982a70672)))))) (q (q (q (q (q (w 0x502470c4bd0a36 0x4b40aa41418c16 0x239e08582fe91cb 0x23b642485c311a5) (w 0xe9a119c2330abd 0x18aa1d3c6130d1e 0x16542f8468f8f66 0x20a6414875491e3)) (q (w 0x1d9423982f30aa5 0x122247ac6b90f66 0x1840a648f98ed6 0x170c47c48fb8202) (w 0x18be28f862f0d9a 0x160c47cc4390b75 0x23fe1dd848c91fb 0x187a1adc35b0a35))) (q (q (w 0x1adc480c11d0242 0x15a2481c69f07e2 0x1f9a482c48d0f62 0x15242b98907873a) (w 0x242e1d5847a9213 0x14240ce490d8922 0x2446265890f823e 0x17ca489c69107bd)) (q (w 0x11742df491589c6 0x1f963f28472922f 0x23da362c20d0d89 0x119c4694919821a) (w 0x247625884f31237 0x247e23d802108f9 0x21aa40cc0671031 0x1e7a435c4f90c0a)))) (q (q (q (w 0xeb424149218926 0x118c2a14923821e 0x1a435249258c12 0x7fc0f981728d4b) (w 0x249e16e880a82e7 0x24a60f8806d0299 0x24ae23e841108fd 0xe32496c3610725)) (q (w 0x10a42db492f86e2 0x92c2c049318b7e 0x24d607c87ee9267 0x24de098805d02a9) (w 0x19ea2c7c58f0ab9 0x138c23d493985de 0x24f608583009277 0x6e00d802102a5))) (q (q (w 0xe12396c72d05fd 0x1cc0aa493f8216 0x8040a64941892e 0x21f420983b49287) (w 0x8ac17e441387ca 0x25161e0886e90fb 0xf2a3e0c2c90f81 0xf941f7842f006e)) (q (w 0x8423c83b4928f 0xeec12783dc88f3 0x173c3ba424f8a46 0x8fa4a4c601097a) (w 0xa762b4856d053a 0x252e25e85cf0f51 0x25360f381d30e41 0x187a4a7c3470be1))))) (q (q (q (q (w 0x3424a8c0dd01e2 0x23c413a495381fe 0x23c61bd8379105e 0x9d20bbc32302ed) (w 0x5c1304323863e 0x5dc0db4955803e 0x173c19c880c82ef 0x11140e8851e836f)) (q (w 0x5440378498901b 0x119434d4957829a 0x148c3d8848c8d37 0xcd442449598776) (w 0x41c47b495b898a 0x257e141826092bb 0x11024b0c4ff0a35 0x5c1324963820e))) (q (q (w 0x7cc1c849658452 0x25a6067832492cf 0x17da0c0c1810ad5 0x1e1a2b5c5cf09f2) (w 0x7cc4974787897a 0x25ae19e887c925f 0x1f1a4b6c3ab0901 0x125c44447c7892e)) (q (w 0x53403984989113 0x5b4068496f82a2 0x53e039814e92e3 0x134a4b9c4270a8d) (w 0x12442a344d387f6 0x136c23d497588ba 0x25e624a86fe92ef 0x16dc2df84290b41)))) (q (q (q (w 0x205e02188168853 0x25ee2c884590b7d 0x24d2208c41108f1 0x124434e4479892a) (w 0x1a9624b86a48d3b 0x23a2340c4db0d01 0x180431849358922 0x15ae300856a8c63)) (q (w 0x18ba362c60d0d89 0x18040db462f89f2 0x18be302862e836f 0x102e1f580210815) (w 0x25f639d805f0011 0x1c2a420c6011081 0x12ec1f8497f844a 0x37c06a4981895e))) (q (q (w 0x37e27687de81ab 0x11b23efc93908e5 0xdf6232839d06fa 0x24e62c982db0b7d) (w 0x1a5c0ae824f0aa5 0x214c35586b10fea 0x122a127c54908ca 0x260e1dd8469023a)) (q (w 0x172c2f088551155 0x15541d949858b8a 0x15a2495c92b0046 0x26262a489878776) (w 0x262e2c983570be5 0x263622e84910a7d 0x9924c7c11d0911 0x122a4c8c05b048a))))))))) (q (q (q (q (q (q (q (q (w 0x18e4079448b8776 0x82c0ab40f38c26 0xecc24046138926 0x1e9e3d3848c8c73) (w 0xc224c9c24304c1 0x7743944995828a 0x74438f47218e42 0x150238fc7210392)) (q (w 0xa34191472192e6 0x1f140c881930562 0x140c24441918372 0x11441fc4323823e) (w 0xfec28d445188b6 0x10e42df445b8a3e 0xb043aa84468f8b 0x107432c87cf0d52))) (q (q (w 0x111e14d851f08b6 0x16c354c24504cd 0x265e10c823a92e7 0x1b5434284470705) (w 0x19a4337866b0ed6 0x1bbc2fd876103a6 0x181427f85f90bae 0x101428e444786ce)) (q (w 0x1f3c1cd843f0a9e 0x1d442cd859d0442 0x1b542bf857b0e8e 0xe0c34286890eca) (w 0x20321cdc5710c0a 0x1d52202c4ff0c0a 0x101436686698ed6 0xb142bf84058e8e)))) (q (q (q (w 0xa6c13686610ec2 0x13fc2fc85d70bf6 0xe6c13c83670c0a 0x175c2e086ef0bf6) (w 0xc2c39d844705ee 0x74c27f88670bf2 0x1c921cdc3670c0a 0x9a40368073080a)) (q (w 0x18141b387610572 0x1f3a202c72709fe 0x147405b840704fe 0x10c0398747088a) (w 0x3d40808008816f 0x54c0aa821504ff 0x147608d8488880f 0x1862203c515080e))) (q (q (w 0x1a7c01781230026 0x116c41b848908e6 0x2dc3aa84070f32 0x13fc0cc859b0b3a) (w 0x2b410b87271322 0x1b416f82688027 0x18cc36a80130e4a 0x1a1c344876b0f66)) (q (w 0x10141c186830d0a 0xbdc10b87270736 0xc34185873b088e 0x219c3b081d306fe) (w 0x17e42eb86ef0bf6 0x4e1b3860509fe 0x1cc392880d0e8d 0xa430f40b780da))))) (q (q (q (q (w 0x5ec06c81a5034e 0xa40d340d981d6 0x3744a88163034a 0x191436380d909a6) (w 0x116c20e83f10c6e 0x1934014c51b0a3e 0x36634486d50d06 0x18740b18091034d)) (q (w 0xb0439240918c86 0x53430c81fd10ae 0x1cc4244811b024a 0xb04048865c81d7) (w 0x1b436c87250232 0x37407880eb016e 0x24606981d301de 0x1cc05bc7550e8d))) (q (q (w 0x1d543cc40eb8e4e 0x244075851d02a6 0x1c9c06c83830536 0x17ec3b081d3103e) (w 0x34c2eb86ef0eba 0x13fc2fc830d0026 0xa2048c60506ce 0x74c048864f0da2)) (q (w 0x175c377875d0bf6 0xd9c30284ff0bf2 0xc2c39d40138026 0x8fa009c0130053) (w 0x185c048c61d0caa 0xac04840d9818e 0x6940d480c90123 0xbda064c56101b2)))) (q (q (q (w 0x25441f840d985c6 0x11944a283c308e6 0x1e641cb86f310de 0xf341e583ed07d2) (w 0x1d4c4a7873081d7 0xed425e84bf0aae 0xfa424a87990046 0x1cc1e684ad07da)) (q (w 0x23640a941638e4e 0x20dc3cb811b0b96 0x58c1db886f091a 0x85c12080eb07e6) (w 0xf34039826904ce 0x2fa075c72712e6 0x253c2dc808d086a 0x177a0b1c3f30b1a))) (q (q (w 0x1d4c30885cf0de2 0x58e0b1823a82f7 0x15242a983cf0ad9 0x61c38b87650ae6) (w 0x16842dc429b8e32 0x89c116858d02c6 0x9040bd829b0ea2 0x9a41338217047a)) (q (w 0x1d1c406872500da 0x116c256843901d6 0xba41bf851b0a3e 0x1ecc31484ff0a2a) (w 0x1c6440f87170ee2 0xe0c15c871b0daa 0x1a2c18687270052 0x74c1b380130e3a)))))) (q (q (q (q (q (w 0x36413640eb8c0a 0xb142b486610192 0x154c13e83a1079e 0x152414d82950aa2) (w 0x18a408c84ff088a 0x61c38b87650e3a 0x15ec3a885710e32 0x3242bf87468193)) (q (w 0x174c0b0831c8193 0x153c346826d0b16 0xf3c33086630c32 0xa542b682c5077e) (w 0x1b41308549047a 0x1d1c222843f0e4a 0xbac13c82230afe 0x15ec3a880c9042e))) (q (q (w 0x1c640c387170eca 0x3ac28f85710572 0xc3418580290e4e 0x1c6c34586d50706) (w 0x18141b380130e3a 0x16e2009c1d309fe 0x552064c28b0502 0x1c9c39281fd00da)) (q (w 0x13e437d40d98e62 0x13cc257888681d7 0x2402d815482c3 0x241a0b1c819100e) (w 0x67c36e417b8a92 0xa562c685be84f3 0xa6e133801904c5 0x133a161c2c30e75)))) (q (q (q (w 0x2ea162c6370d8e 0xbae03086e1010e 0xd72000c001024d 0x3ca093c26f04e6) (w 0xe64415439b818e 0x42424a8482877f 0x3340ab43cf875a 0x424309440582aa)) (q (w 0x10760848156880f 0x1cea223c1010299 0x3e40a844af8072 0x134e0978792899f) (w 0xc2228ec073092e 0xa7c3e74557825e 0x132c4c286f68ac3 0x20a22c5c3351156))) (q (q (w 0x96c12445a18776 0x1fd42d0425b806a 0x1dac24545a18ed6 0x18ce25887cc8c27) (w 0x61c3aa85c7130d 0x13e42b58719103e 0x190e08281508b8f 0x22f2322c85510a5)) (q (w 0x99a326c0d3072e 0x166c2fb464f8086 0x4cc43c45f789fa 0x198e282869e8cc3) (w 0x177a337c4690c31 0x21b22e9c5d30656 0xb8c18e4685898a 0xc761ba839285c7))))) (q (q (q (q (w 0x16ea343c0730d5d 0x19c223468988c6 0x1a360848152888f 0x1abe11e821704c1) (w 0x190a363c57b0475 0x18243fe464383fe 0xe8c14c846c8da3 0x199436484d08533)) (q (w 0x19962c385de89a3 0xe14385801f022d 0xb9e30e82e68d93 0x24041d383b907e1) (w 0x20aa08ec121023a 0x1f52090c39f0772 0x182c2f746dd8c16 0x132441546ef86a6))) (q (q (w 0x1132378c0ed096e 0x17541f8444d8bae 0x1bde2fd85f90842 0x502414c3750721) (w 0xc5c2fc48558416 0x12d434f45d78bae 0x15e42ae4857898e 0xef4090455d8b1a)) (q (w 0x7d439441218732 0xef6097814c8733 0xc1a394c0c70001 0x4d418448678c1e) (w 0xe6e092839a90db 0x7ec43cc2dd0639 0x32e0ad80ca917b 0x2c246cc2c9033d)))) (q (q (q (w 0xd3e30782dd069e 0x20e2483c20b10cd 0x222a4a2c0730afe 0x89c2c7494f8482) (w 0xd043e0458f8af6 0x261e0f98140930b 0xd0412b87c10d85 0x15242a846c38f86)) (q (w 0x2940bb81bc9333 0x125c0a74177825a 0x1a1e24b8686829f 0x154a4a2c4971289) (w 0xe64397499b8a92 0x15fc48b43998fe2 0xb7c2bf82668e5f 0x1cc24b81528fe3))) (q (q (w 0x267e1db8686933b 0x9d23ecc1310fb1 0x9d24d0c2cb05aa 0xa724d1c37b06f2) (w 0xd4c3e149a58a92 0x261418e49a7840a 0x26a60788728930b 0x6424d5c22505f9)) (q (w 0x1744252419182ca 0x1e4e24b8792894b 0x16f24d6c3971289 0x32a4d7c45d0afe) (w 0x95c1c740cb85ca 0xe3c15f88ce85cb 0x25fc1a682dd1363 0x1f0c18182569367))))))) (q (q (q (q (q (q (w 0x267e4cf84868607 0x116c480841b07e1 0x4ec073851f0df2 0x182c1c740e789f2) (w 0x106e2c185508277 0xb742bf8947135d 0x2406122886c8df3 0x18340fd89850f85)) (q (w 0x90444582fe936b 0x26e61928274936f 0x20bc4ddc9a30fd5 0x193a4dfc357137b) (w 0x193e09e82410596 0x5324d3c60d134d 0x6424e0c05b025a 0xb4c1b841918252))) (q (q (w 0x2c2169c967072a 0xb4c1a883410f82 0xdcc46740b18c1a 0x9843638266919f) (w 0x259e24b89368d8f 0x221cfc39f077d 0xefe0998135826a 0x110417f8647137a)) (q (w 0x27163d2889a9387 0x26ae4d1885f1355 0x20bc17f49c78f4a 0x272e4d185569393) (w 0x9824e6c37b0fd5 0x1e4a4e7c82f054a 0x152414c479380e6 0x53214cc7650f66)))) (q (q (q (w 0x274606980ef0732 0x274e304844f0a85 0x9d24eac60f1089 0x2002359c9a30d66) (w 0x215a400c3750c1e 0x11b406e80f10c32 0x192424349d788e6 0x8ec13146498776)) (q (w 0x7fc0a049d98536 0x1cf61bc873c93b7 0x27763ec899112e6 0x53a09dc2dd0275) (w 0x8144ea414f8402 0x1f0c46c887e93bf 0x178a46cc1ff0f87 0x178e15384cb0672))) (q (q (w 0x4bc3d2889b0e81 0x1d423d2c7370402 0xcd435382ad0c8a 0x1e7439887410996) (w 0x7d40a8489b8272 0x226c39b89e1825e 0x27123d2c74d0f4a 0x148a4e2c441077e)) (q (w 0x1d024f1c48b0f62 0x13c44f2c1ef138a 0x38c39349e781a6 0x1cdc4f389e98e62) (w 0x13c427c85090f4a 0x13e43a6846501a6 0x1ccc3f487388f4b 0x1ce64e1874e8e67))))) (q (q (q (q (w 0x1cce39989e50e7e 0x27a41df8863105d 0x8a406982ff0ea6 0x1d0439b80d30602) (w 0x1cfc39c87348e9f 0x14243d287330e9e 0x1cce27880d309f2 0x266a39cc39707d1)) (q (w 0x1c5c1d280110eca 0x52c448811f0736 0x5e4353875108ca 0x34c3f487530b9e) (w 0x191c4dd885e8737 0x1cdc22083bf05fe 0xe6e069839b0e7f 0x1d4a3a7c963100d))) (q (q (w 0x14ec299854f0ef2 0x5340a987651136 0x192424380430d72 0x26743a383bb073a) (w 0x11943a785490a2a 0x1bda299c6a70ea2 0x1e2c394861f06ce 0x1b343dc802f0532)) (q (w 0x21ac25f88d30d9e 0x14cc4b7874d0382 0x38c07680db0e9e 0x1d441cd873113d2) (w 0x1a9c399846508d6 0x39c24340e381a6 0x119441e86d50ebe 0x38e071874081cf)))) (q (q (q (w 0xdd44f489b70aad 0x1e8c3a28737138a 0x13c427c850901a6 0x234c0e487368737) (w 0xbfa299c11b025e 0x14cc4b781c1111e 0x27a426589070e9a 0x1d4c2e787690e62)) (q (w 0x11942358745070a 0x38c3a0839b01a6 0x10c1ce864881c7 0x1cfc0a687470a12) (w 0x1d4423282011112 0xd9c39b439b8d4e 0x12f40e081e901d6 0x1d3c1cd874d12de))) (q (q (w 0xe6e3f4875308d6 0x1cfc299c11f0295 0x1fa43a9839b0e4e 0x24021cdc0e308ca) (w 0x1cdc0f783bf138e 0x134229dc4f10a12 0x17ec21184a10802 0x1c6c0d481a508e6)) (q (w 0xd9c0e581190f66 0x1b0435c883d0296 0xefc0ce875f0e6e 0x26aa200c4650236) (w 0x1b443a944a186f6 0x128439b853309a3 0x145429d84010612 0x5e6122817908ca)))))) (q (q (q (q (q (w 0x4f423983d30db5 0x18bc32087b30872 0x1d7c39b86c10d72 0x46c1df8033007a) (w 0xf4e0f284f908ca 0x1d4410b87651331 0x21f417e85830d72 0x47c1ac85f10ebe)) (q (w 0x3ac39b8753095a 0xc241b084a11082 0x126c27c81e507a6 0x2412281790e9a) (w 0x40c07d810d0e4e 0x5e6071846b0736 0x26743a388a502f5 0x11943a786a70ea2))) (q (q (w 0x21ac25f88848737 0x173c2c543d388ca 0xbfc32389bc8803 0xefc2a484010ea6) (w 0x100622086a70ea2 0x17ec21185c10805 0xe0c0d48891089a 0x1a2c08c87650e36)) (q (w 0x20f419382170526 0x20bc25b86c10d72 0x6743af82ff0602 0xd9c247811f0ea6) (w 0x75c20087370a12 0x1a9c3a8839b0e4e 0x1cc41e9874d08ca 0x8944af82fc8737)))) (q (q (q (w 0x100e17c89ce8803 0x5ec3f389ad0e8d 0xbf43a882170a92 0x123c3a9840310fa) (w 0x91420089a30e6e 0x3dc004805b0fb2 0xf4c3a68465020e 0x173c19a865a8943)) (q (w 0xe8c04184748a77 0x26844aa44758992 0x218441783450482 0x119429d8753077e) (w 0x268c3f589b88a9f 0xbf408b8225019e 0x11ac2a789bf10c2 0x1cc429d87530942))) (q (q (w 0x9c415453b88ca 0x17ec007815b0846 0x4f40d281a908e6 0x190408c87b30e36) (w 0x12dc36086b9107a 0x47c0ce875f0992 0x14ec39b850906ce 0xe6c250872703ae)) (q (w 0x38c23281790e62 0xc0988116801f 0x20bc4464027819a 0x20243a3417985fe) (w 0x1ae43d98473073a 0x91401985090ebe 0x1cdc3b480fb0012 0x1d6c232811b077e))))) (q (q (q (q (w 0xe6e1a5887d0ea2 0xc2417e8225119d 0xbfc07d8009048a 0x1d141a5875b0736) (w 0x117a1cdc00f01c6 0x1c3c17f8423864e 0x1d4c26588ab0fda 0x1e8c1a7445f870a)) (q (w 0x132c0ce84f90e9a 0x87c36481990ea6 0x3340138009020e 0x1cc422f846b0236) (w 0x1faa013c4650e8a 0xd3e1a4888b119e 0x91419280cf0011 0x233c3f5830904ea))) (q (q (w 0xd3c43082fd044a 0x1d14398845f004e 0x38c007839b08ca 0x9e25e819c801f) (w 0x1d02071c2510169 0x334184400f801e 0x98c13282a512fa 0x1a9c125857d12ca)) (q (w 0x21f441782410456 0x3363a987510e8e 0x22128c0710fe1 0x234a1a7c129025a) (w 0x99a1cdc4fb03a6 0xd3a22fc2cb0486 0x1c9c3ce81f51186 0x1f82250c7470a2a)))) (q (q (q (w 0x143404f83f9105e 0x182423188810a1e 0x12843c9453b924a 0x1abc4f144a18e8e) (w 0x153e16584650d36 0x3dc18082170d35 0x153c033805b0012 0x274a2a7c747105e)) (q (w 0x264c00445578a1e 0x53407b810705f2 0x2a60b780a88b17 0xc041fc825f12f5) (w 0x16c00480f70152 0x20bc165858b00ce 0x17bc3a9860903ea 0x7d43a986090aae))) (q (q (w 0x97e09c84a08153 0x7d43a9853b0151 0x12862cf85ba8153 0x14ee41785e90596) (w 0x99a14cc2990d9d 0x1cc2bf89af055e 0x1824417854f0596 0x5340338008855f)) (q (w 0x15ec2ad454f9382 0x15fc3eb45578b1a 0x144a2c5c0730d0e 0xed421685c187ea) (w 0x2514343845d0a7e 0x13941da465b8c12 0x178232dc9450cb6 0x1b8c2a946458c8a)))))))) (q (q (q (q (q (q (q (w 0x21ac3da88528d5f 0xe8c35746c9897e 0x13ec0e688d28db7 0x1bde30187448dc7) (w 0x132c39882010f86 0x1c6c42d47298bfe 0x121c35e883d0dd6 0x1cce1e085050b36)) (q (w 0x1d1c378839f0fc9 0xabc4a28123024a 0x16443a883b50a92 0x17bc46288cb0b06) (w 0x12dc39980a90e6e 0x22a44b18731100e 0x11ac25687290ea6 0x1d12054c5ff08ca))) (q (q (w 0x1aba157c603120e 0x1d4410b8549073a 0x11ba1cfc6a70602 0x21f42848751073a) (w 0x10044e584030e6e 0x243ec824500b6 0xeec1cf80d301ee 0x196a1cfc96308ca)) (q (w 0x1d1c12f879d0a96 0x1d4c4b1839f019a 0x1c9c3a680a9055e 0x3dc4e440a988d6) (w 0x258c40380090fd6 0xd843ec82af0ea6 0x3c393874d0152 0x3de10287c28153)))) (q (q (q (w 0x17fc26587310dee 0x27a448787a284bf 0x180c3a280f7060e 0x97c3a681390bfe) (w 0x184c31e40f78e9a 0x97e1308043027a 0x8ac157c17b0ea1 0x2684120825f042e)) (q (w 0x97e2328345105e 0x46c08f89bf0e6d 0x18fa12fc25f073f 0x160c09e85490d46) (w 0x99c48b82170086 0x3343a3857f04c6 0x2684120839f04be 0x75c2f78345105e))) (q (q (w 0x17fc3fe873113d2 0x1f543a287530272 0x106a066c7530bfe 0x1ac42f6815d0a92) (w 0xbf43a8821708e2 0x14ea0aec9e910fa 0xfe40ae825f889e 0x12b427384d709ca)) (q (w 0x1d3407b8753019a 0x2a409c85ff08ca 0x26cc3a240a9801e 0x17fc30087530c0a) (w 0x129a007c00f0152 0x2514343820b08ba 0x33611585568153 0x1d0207bc3bb0e8d))))) (q (q (q (q (w 0x1ecc3ef400f801e 0x1194245869b0d72 0x154a0aec549073a 0x1d9433d847305de) (w 0x25440bd42ef8f66 0x9840bdc3f1042e 0x185c02188a3047a 0x1b9c1ee83d70a46)) (q (w 0x12d40ae82ef0d26 0xeec3228549098e 0x15fc2d88747073a 0x10062ff800f08ca) (w 0x228c11e817b04c9 0xf5c29186170086 0xbbc34986e707ba 0x11942a4815d0776))) (q (q (w 0x1c9a0aec39d001e 0x12d40ae417b861a 0x11943a38645098e 0xcc42e784010bfe) (w 0x5ec007415d801e 0x55c010834e8803 0x1cc0fa89450f26 0x52c39b84010f36)) (q (w 0x861e6851508ca 0x2d439b879302f5 0x3c23282ef0e2e 0xbbe08d85490b9e) (w 0xbbc1cb894502f5 0x1cc2010c00f0042 0x250439b8201091e 0x843a842ef8f26)))) (q (q (q (w 0x863a9875102ba 0xfac1f784250795 0x14141e0890482bb 0x6460c8854e8803) (w 0x1f644c882271345 0x64407a81010012 0x207c3aa4403825e 0x1d1c28480b50e32)) (q (w 0x14c429584028837 0x3d44f044038402 0x106c39b840302c6 0x119444a87310402) (w 0x100e2bd85cf0bfe 0x100c17786a5100d 0x106e186800e8807 0x84007840302f5))) (q (q (w 0xebc0ae40218ea6 0x1cc2be88070262 0x3bc0a787308807 0x8f4291414f81a6) (w 0x841bf8610884b 0xab4310875e8043 0x186a237c4bd09f2 0xab4017870d1352)) (q (w 0xcc423283810026 0xab6198846f097a 0xf4a237c8f50ea9 0xedc31244c781de) (w 0x1eb43aa440b8816 0xf5a282c465073a 0x183c3a2452b8eda 0x1ba2298c0210e9a)))))) (q (q (q (q (q (w 0x14ee2f0875d064e 0x1ae441e87710e36 0x234c3af82dd0382 0x17fc23285cf09f2) (w 0x46c3a984bd0e8a 0x14ea2a7c5310042 0x1aac3f6878b0e1e 0x11ac4b780d308e2)) (q (w 0x1cc229dc5cf08ca 0x14ec0e081ff11c2 0x14542ff84f905ba 0x153c3938753097a) (w 0x843a2800f0a62 0xc9c0e0838c8a77 0xb742f0865106c2 0x17fc2e784f90eba))) (q (q (w 0x1b3c355878b0e8a 0x11c43f6870f0f66 0x11943a984bd01d2 0x14c4010800f0a76) (w 0x12fc0ec88468043 0x85c15745318c56 0x268413382610af6 0x243ec824506f2)) (q (w 0x111c0a689d101ea 0xabe39b874d0402 0x16c00480f510ed 0x8042238747055e) (w 0x225439887370e9a 0x1d34232852f05de 0xabe3a986030b9e 0x121c1dc812113ad)))) (q (q (q (w 0x1c6425a87b3103e 0x23ac09181250e2e 0xabc0a580b50a12 0x119429782ef0e8e) (w 0x1d3400787530662 0x1d1415687450e4e 0xfe2090c00f0ea6 0x1c8428682ad88b2)) (q (w 0x482157c5470a82 0x1aaa090c7450836 0x1cc4153c2a70cd2 0x1cdc284846513aa) (w 0x1c9c10582ef90f2 0x106e46c873086f3 0x1c9c30085cf112a 0x18ac22287bc890f))) (q (q (w 0x7fc10387310e4a 0x121c3a644b58382 0x1e74054437986f2 0x2a63a387270e9a) (w 0x106a18ec1f30639 0x1c9c18e87370c62 0xc7616e83790152 0x3a1bcc2b10725)) (q (w 0x4843a98021063a 0x1cc410282ee863b 0x47c284819d0996 0xbbe07488bd0e6e) (w 0x177428b859911f9 0x18042e784f90ad6 0xdf408e83de8837 0x20c03e84a3027a))))) (q (q (q (q (w 0x60c027844507c2 0x1cc43928339030a 0x21e40e081ed03ee 0x1a5c35a864b0c82) (w 0x11c43d986cf0d62 0x1d3425e846501d2 0x146203ec00f05de 0x7343b3852507a2)) (q (w 0x1f439b811f09f6 0x1aac3d9876b0d9e 0xbbc3a684bd08e2 0x1f600780e908ca) (w 0x178c398820510f1 0x20e23285830b9e 0x20f438d892d0bf9 0x1cdc08f85090ebe))) (q (q (w 0x178c39882050106 0x160c16e84650b9e 0xb744d789170b32 0x1c3c20d40838afe) (w 0x1e2c3d986cf0fda 0x119407484710d56 0x1d4c041874d097a 0x8403e874705ba)) (q (w 0x3c18e81210ea6 0xf0c1e0882a8043 0x84304874c80fb 0x141440b86488107) (w 0x4bc27c839d08ca 0x11ac28a84990e8e 0x11942a4846e823b 0x13ec3a3839d001e)))) (q (q (q (w 0x1c9c041811d0e6e 0x1ae434787308107 0x46c1a7875f1032 0x182c3a2411d88ca) (w 0x79c22288708243 0x1d1426380d90eaa 0x17fc232812f0c16 0x1c9c304874d09f2)) (q (w 0x1ee425685f081b3 0x4c193858d0776 0x13e42ff874703a6 0x484177c74d08ca) (w 0x182424c80d90e6e 0xf7206cc46b0e8e 0x1824010400d801a 0x8406c8750863b))) (q (q (w 0x22041c083001e 0x25bc22380f513ba 0xd8a06cc12f03d2 0x6a42fd841f0542) (w 0x1b0441e81190e36 0x18bc1cd875f07f6 0x74c37984f908ca 0x265c4c842a186ce)) (q (w 0xd8e07a80090fb2 0xdf606c896f088e 0xfa40b581950769 0x9a400485b31342) (w 0x5ae2bf80731322 0x6043e684bb0db5 0x8ec10c8309047a 0x6562a4854b042e))))))) (q (q (q (q (q (w 0x6043dc84bb0f99 0x9940b5823d076e 0x1cc232846b032a 0x1bcc2bf84f90a96) (w 0x146a0b5c5490bfe 0x187c4c083f10532 0x1ccc0a4816b0016 0x74c37984f908ca)) (q (w 0x494194832706ce 0xa8408d837d0246 0x36439b8013065a 0x131c398857f0bfe) (w 0x152c18e837f0e9a 0x5ae235800f05d2 0x5ac0a9810106c5 0x4c19682a10236))) (q (q (w 0xba423580d90e6e 0x1cc42a580730bfe 0x15fc007874d098e 0x84090831d06fe) (w 0x60624b840282d7 0x14241db83970f5d 0x14f439b83ed07de 0x6040a789410f26)) (q (w 0x15f40398465092e 0x11b43fc87388303 0x1b3c3d984ad09be 0x12b428d8843076e) (w 0x74c00983270be2 0x119423580d90e6e 0x163427c857d00e6 0x6563a684c70e62)))) (q (q (q (w 0x1d440c085ff0e8a 0x84007816b0c16 0x30a041c7270106 0x13e43a6416b8142) (w 0x20a0c0c7450c1a 0x84090800f061a 0xa66179869a8107 0x142439b812f0321)) (q (w 0x64610084e709e2 0x8042a082990f39 0x3c077873109ce 0x13c439380830042) (w 0x184c35542f38e9a 0x11943a3839d08e6 0xd8e2848736863b 0xbda18ec31d0a3a))) (q (q (w 0x1c9a1cdc7e70b92 0xbce179874d063a 0x34c07781910e61 0x1c9c010800f0323) (w 0x13941fc431d8e9a 0x2c41b143b589ae 0x2c639387450416 0x88c23987e30735)) (q (w 0x48c1f8861f074a 0x11d42818507024a 0x1cc43928737065e 0x704100820903ea) (w 0xc7c2f643b788ca 0x98413289a10b4e 0x1cc4197839b042e 0x10e4021854309ce))))) (q (q (q (w 0x10941eb83dd0612 0x1ac431487f50d2e 0xe7423986b50d56 0x13c423289410e8e) (w 0x2c40c884850236 0xfe21cdc7270e9a 0x11542a088bb09ae 0xe6a1e8c7470f3a)) (q (w 0x2c41798191076e 0x20c010800f0e9a 0x1922058c4f90e4e 0xa643a341918086) (w 0x1cc410080d31112 0x1c9c3a6800f01de 0xe744a287468533 0x1ae43d98473072e))) (q (q (w 0x1152179c4650ebe 0xe6e3a687470f3a 0x2c43a6829905e5 0x249c39842998e4e) (w 0x11940c8814c85e7 0x1cc410080d30162 0x53c3a3839d01de 0x1c9c3a682990236)) (w 0x14f801e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1106912743459221716996),(6,99135754459968184181366789),(7,92915712565300),(9,436884902009806879),(10,515044718053547161499015979150),(13,972885831676248197),(16,138549807349845),(19,4612122919273993781268),(20,11274821685),(28,1843241),(29,113260906021007),(50,539803519761609985081052635269),(62,405365752670076932),(64,47189460025189667374672626098035130385),(65,141298586419285),(72,1697280620208058392580),(73,5801001898111737049873366395265028),(84,9445602253382548520984),(88,6235467926806788218904),(90,210015110045727),(91,188029910892626),(100,1071984268623061157),(101,1072080858955935917306779172883),(102,139103590326441),(106,1823973793681547270),(108,70125962633849554418770073),(111,1153060607123431581),(113,562995038096203807),(115,129662016957052695238352917),(117,38689205310396332366888980),(121,15717068780756244143063044),(123,1638471),(140,3547423),(142,35892584009604618718739590621929578549),(144,17249050688),(147,864795044384989340),(154,87421309042820),(157,1139516821349040297),(160,16980123808),(165,562995037760380950),(167,51080953256401758845075477),(174,8560262138234817020038),(176,38689205305892734081695764),(177,7969754636151019479186),(181,62871780364728738858016904),(185,8043649699386536173714),(187,4503234736435614099234905578946695),(188,7084410011350776119444),(189,10201079861),(192,141304223490112),(195,3449191),(202,42041480593155093071084598504012128309),(206,423388948212138004),(207,106115557081245),(219,1711436584387518493),(221,10201079849),(268,105565935476894),(271,86871620378757),(281,1044961020786155653),(294,106114013454486),(295,31435797966661147733557289),(296,110512261349521),(297,139101174472881),(299,139101174472878),(301,97318457368713),(303,633901772974235568542737408169),(310,216057927548972),(316,9445746381770133455005),(317,114852675792889671651303469),(319,86321931657350),(323,38690238463185095454343228),(330,9445872504003733618864),(331,86441664311034065799340054),(333,1044931881915957381),(334,108209708009452894366793734),(336,38689205278860138651050006),(339,37782400233694072307884061),(340,10200981545),(342,123709689569486),(343,9445746396616224669855),(349,1819489987478298665),(351,1153027620096835759),(353,12080971928),(354,29017651170518961356374044),(361,77378373745318368485040281),(369,126035017979635242799374362),(370,9445872482560639369390),(371,2140056527769685770244),(373,477901076598062975933941399685),(375,5213205735017625916422743749206047),(377,9445872482559229894684),(385,9445872482559229952150),(386,1139534415078531225),(387,140750441848992),(397,2324523968508660645906),(398,51080953233883210952409109),(401,1540281105842954265),(415,140750441906336),(419,139100905914525),(423,87421443301508),(429,38690127670122965797158944),(433,1294431),(440,106115691282591),(443,7969862721992052097160),(444,9445602257236141539471),(446,315819924044295460026101500963684724449430),(448,563003285440086081),(450,139101174407316),(460,725163659088871452),(461,77380587431163455198527512),(463,9334903781143750058007),(467,30225949719762040749342724),(474,139103322218702),(478,720663361822556296),(479,10671546500),(487,990909029500002437),(488,5192923324204974459304571400945688),(489,436895897461432340),(493,106115020071065),(504,224306412503116),(512,495453140192714774),(514,972865490711109768),(515,8301994206003068993669),(516,126035128835749417312296977),(517,315819923882036185915827384919025682915348),(520,125359158239381),(521,586853704731496090487578239174),(522,887303695062114436),(526,7969952794534355206277),(529,1711471770840571996),(532,1153051262549622958),(542,1612349146718314534),(544,99517144924293),(547,6235720159176139391109),(550,1720445432708423711),(552,123709689569425),(557,12987084341976450572320),(559,1044931332159897735),(571,1032498818955718821412696924228),(572,1031441426146336915),(581,188021991874582),(583,562996687027822621),(591,106114214781063),(592,9445795929614452129967),(594,126035128804232467466305562),(595,77379554463061318557016224),(599,1843368),(602,32070891245096255293596883471200493621),(611,436895897461628957),(615,7969952794534355320979),(616,123707206115452),(617,1013428674085724296),(624,7674552683927042113669),(634,222657614962764),(642,454915245115777044),(654,1013420428419653785),(657,196819359965222),(659,140754468438189),(661,12654934852911363571780),(663,689133764504862785),(664,316941969976553742040918368281),(665,562995037760380953),(666,77380587354608863435595908),(667,77681785940487368946647176),(668,188021387550745),(678,63145226135999179021273772442155393106),(686,1139536613296603300),(688,33551012259561783922475052),(693,210015110414433),(695,1153060604975915181),(708,4021840617514677665836),(709,8301940149614139351175),(711,125907236135081),(720,1860043827017490470),(736,122609372602526),(739,563010433540956233),(742,1927607717301207090),(745,14020102025498287628341),(747,1720445432708440123),(749,316950433490340239421481648148),(753,37783433354946641343717405),(762,1153027619626934417),(763,1720445434587783247),(778,869298093987987615),(780,218254266122244),(782,222652312633348),(783,224851335888900),(785,126035239624308497769332796),(787,93394242494713510052200468),(788,3547445),(789,12544222866021097578525),(790,3318031),(791,3579028674006118293526),(792,563003283292282909),(793,37783027477041821476405292),(794,3547409),(795,213861052039244),(796,68916889244805179399897220),(797,57429843203460139597349006),(800,3547417),(801,7969952812676565639318),(802,2596457951153199314260952569421884),(803,12148121748),(805,3547421),(806,972894623742074901),(807,693316546154472154164875149332),(808,106390195055573523063545888),(809,3252519),(812,216060075294796),(814,222105241501740),(816,117108659953811),(817,217709678379084),(818,114852675792889671651393581),(819,222657145061452),(821,3416373),(822,1026924081684324520),(823,218258628198404),(824,2140029502323630850052),(826,3252537),(828,124826092304153396034289690),(829,1878068121400131634),(832,9445872496856035664072),(834,106390195055573523063087129),(835,1013420430365892761),(836,9445804952208077619345),(837,3547457),(838,7969952790685863182469),(842,1896082519909613618),(843,3481929),(844,4422080338314117699579800034803847),(846,1031448024021803144),(847,217709342736460),(848,1026920232118288521),(852,1044931881915711623),(854,117108257235078),(857,67101803230256677629698198),(859,14648255077279890325508),(861,47521807583999111658370392702410997777),(863,1153027620096704657),(865,1153060605781156000),(866,139103321989265),(867,54408155911284314405404804),(868,30528955996470739517055005),(869,7047444454062500708488),(872,139103321890973),(874,3514721),(875,77380587534764394274947232),(878,139102986444981),(879,12079931417),(880,106115355779217),(881,38689205310394681019015190),(882,103366240952454),(885,3481959),(887,139102986444957),(890,12987084341976248877085),(892,633893310161398322718521696425),(893,316941969976585268888181407764),(894,65289669037080275546341511),(895,1139529467276402889),(896,62871559003799304453374097),(897,8781442908838572581009),(898,3137817),(900,115758115495227372037423126),(901,139101174407332),(905,4611978785391737307167),(906,1612345847981465607),(911,711654512695975969),(912,9445746396616225054880),(917,810733700538114069),(918,6936791007365622562844),(919,9445795938959898312873),(926,105015240073375),(938,188022797254729),(939,84122438606985),(940,99517413433477),(941,846776247090651269),(942,1720445434789085246),(943,188022797279254),(944,1720445432708620350),(945,110511187443849),(946,3416421),(947,1540284403572531225),(949,3383639),(951,3468316686016340738056),(952,3416445),(953,115154907121677145612091424),(954,316950433490412303613394911264),(955,316950433490380778416003194912),(957,108312969494662),(958,12654610563498200170504),(959,9445872501801958678696),(960,1013432525530955935),(961,123710025072799),(962,188022797000726),(963,1531292599292960788),(964,99516071190662),(965,3383679),(966,7637744768021773295756),(967,4722929483404762644511),(968,1153027620096835743),(970,1612349146718314566),(971,119307279958088),(972,119302649348120),(974,119303454654488),(975,990910679572979865),(976,4219251282054889266484086431613062),(977,88517129011230),(979,194070111109142),(980,38690127728671410354880544),(981,14130782474546442797088),(984,2941271),(985,3416405),(987,139103792046276),(988,38689205319407381254815776),(989,3449173),(991,2596405950115430860254854288506888),(992,106115355779241),(994,1153051262549622865),(995,9445746396615218036889),(996,84122639433780),(997,1153060608197492924),(998,499949041762123820),(999,3320765255823988736044),(1000,117110606307475),(1001,117110136283270),(1004,104464947290247),(1005,99135754586070623149162501),(1006,7305671843998910709895),(1008,1153060607593390268),(1011,257522057164249056065618214932),(1012,139100368904340),(1013,104465350074518),(1014,3514709),(1015,1031443076219478164),(1017,117110606307485),(1018,3383655),(1019,117110941851805),(1020,14631444681),(1021,9445872507302470000816),(1023,8560158544446727987336),(1024,1013416030373150879),(1025,9445872504002324045993),(1026,14094852773761711063062),(1027,10268893316),(1028,905329639316308104),(1029,9445872482559699689625),(1030,106390194929471082820001809),(1031,7969898751338826875025),(1032,14020520861914041892924),(1033,1071984268623085677),(1034,8412688192242478907524),(1037,1044961021927170212),(1038,8560262144832491298952),(1039,3449175),(1040,8412688192242479177875),(1041,3449161),(1042,1153060605311492270),(1043,2596405950115504647231149126713352),(1044,1153027620096704671),(1045,3320765255821304053764),(1046,125906699329709),(1047,139100905971886),(1048,15385161086953734242364),(1049,13023977845518911635516),(1050,38690238350587408054452256),(1051,188022998581318),(1052,8560302678878136598664),(1053,4612122918172804513823),(1054,3514711),(1055,103366241001619),(1057,4722803382616538529824),(1058,140750441676957),(1060,316950433490362762368091914272),(1061,77380550686333686760734924),(1062,12655042948649678766112),(1063,3514697),(1064,1153027619291390109),(1066,139103321989273),(1067,1783494178157273166),(1068,414377899861393428),(1070,139103792046244),(1071,103915996954781),(1072,12617949317),(1074,66497856775238581375606917),(1075,123708011618464),(1076,12953534641),(1077,1585320400853147677),(1078,104464746012807),(1079,188022998605894),(1081,38689205319400783379431446),(1082,7674624745369370738828),(1083,716158662482231443),(1085,436895897797173277),(1086,125906699329705),(1087,1153027619291398301),(1089,972894630655205523),(1091,316941969976585268889523585044),(1092,8301940149613870915732),(1093,106115557138606),(1094,9298023809293577584788),(1096,1720445434587521055),(1097,1535796198584623164),(1098,4722929499898980507677),(1099,1720445434789216350),(1100,7674633752569565028492),(1102,22064076939213033670082568),(1103,117110136488093),(1104,107599010100150317097787465),(1107,7674638256168252850309),(1108,139100368904345),(1109,12544348966810663755796),(1110,1031441426146336916),(1111,9445746397715736682656),(1112,106390194929471082819952657),(1113,23576857594774246954082331),(1114,188024743510089),(1115,12751003671),(1116,7969898751339095335045),(1117,77379554463060768935116959),(1119,139103322210492),(1120,14966907014),(1122,139104060448988),(1123,140754468438109),(1124,106115557105821),(1125,139103590686940),(1126,140754468774108),(1127,12953575596),(1128,188024743510038),(1129,38689205319407381254504470),(1130,103366240837765),(1131,140754468774076),(1132,1153027618821611673),(1133,972894630655205529),(1134,104465349918855),(1135,1153060607593250989),(1137,67102393539577835217404049),(1138,7969714103204348756103),(1139,117110606307481),(1140,1139534415280119956),(1141,563000535318757407),(1142,316950432568012046782072881174),(1143,114852675792889670577651741),(1144,9335083946570799292575),(1145,9298023808193663434908),(1147,125906229297285),(1148,1153052362329686097),(1149,5903665252851260727429),(1151,188022797180950),(1152,104464947339399),(1153,846779399948726307641601761284),(1154,4058752124459726454806),(1156,3726625153942531899412),(1157,1031445275444158665),(1158,1031448024491663561),(1160,4612068841440090988564),(1161,15200585535083281694728),(1162,9445872506202488479932),(1163,9445795942809799827632),(1164,125906229371013),(1165,38689205319407381858484246),(1166,4722929486155487641622),(1167,120960776315013),(1168,1013430876733087897),(1169,8117540287063193264261),(1172,6235715653377287422097),(1173,70427898945368676967424148),(1175,7121289985950399848601),(1176,1153051262549876912),(1177,128108407095337),(1178,1139534415078695060),(1179,972888031169290375),(1180,9445872504002324045969),(1181,1139534415280120004),(1182,117110136406169),(1183,1139527816666587289),(1184,8301940149613870915734),(1185,8301741982433502462088),(1187,8818588621107931717828),(1188,4612172460519766794272),(1189,38690238409135852612132896),(1190,711647912471830561),(1191,869298644079419559),(1193,959366236768223379),(1195,67707668038566549719777425),(1196,454915244310183958),(1197,316950433490362762366279745565),(1198,125906229338245),(1200,12987084341976315985951),(1203,1013420427815624839),(1204,855787295843983507),(1205,1031430430090764457),(1206,1031445275242733716),(1207,67707668079102794858152084),(1208,842260551560233107),(1209,1044931881915850887),(1210,9445746396616023679136),(1211,1139531116745236676),(1212,1139527817472057497),(1213,9445872504003465158832),(1214,905303798645293096),(1215,1139516820744937641),(1217,188021387501587),(1218,77380587377136207488352415),(1219,139101174227097),(1220,1612349146718314569),(1221,1153060607593193645),(1222,9445746397716005167305),(1223,1540282755110346771),(1224,1044928033289609351),(1226,977385583885426841),(1228,1603340847951945764),(1231,103371459517200407838048338),(1232,12483698857),(1233,12819202207),(1234,108209708009454543634235398),(1235,1139534413736255645),(1236,25691629156803867679301638),(1238,1013420428419604549),(1239,9445804946159153053865),(1240,1153027620096835756),(1242,1139534413736255647),(1247,9334903781143751155862),(1253,94569141362841),(1254,96218610131094),(1256,378854991757508693059210297365),(1257,9335065933273747808416),(1260,70126110063690805182537894),(1261,139101174210713),(1263,15101075613),(1264,1013428674085724308),(1268,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677525,get4 s2677525 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677525 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc355876b133d 0x1d1c0c8c9ad08ca 0x22ec3c042998a0a 0x2c414c8726876f) (w 0xa820a7c14f0e9a 0x1cdc150c013065a 0x11ac4b7812f07af 0xf8600786050a2a)) (q (w 0x1cc430281e907ad 0x15fc1be43d7898e 0x58c403849906fb 0xf5c1f080f50202) (w 0xba423584c70e62 0xdfc28a854b001e 0x1ecc31582f282c7 0x1d14232875f0d72))) (q (q (w 0x20c010800f02c6 0x58e0a780b10e4e 0x7a439b82f10025 0xbc64b784c70e62) (w 0x145423582f381a6 0xdf21f0c00f0236 0x12641bf854b05d2 0x3d4004805b02aa)) (q (w 0x131c398844712de 0xdf62358515001e 0xd9c19388c70df5 0x7040f487370026) (w 0x181439883e106fa 0x20c010800f098e 0x166421e437d8236 0x20242bf85bd047a)))) (q (q (q (w 0x1464039843905ba 0x12d43fa86cf0e8e 0x18ac25f86ab0f66 0x236418187310382) (w 0x2614169430388ca 0xc0c3a242d383e6 0x53c0b1811b06fa 0x20c010800f0162)) (q (w 0x4bc1b140b18e4e 0x11c425688cc829f 0x122c0b1c6b90f66 0xc0e4a0874708ca) (w 0xc0c1b1c1f506c5 0x2c43a887270106 0x1c9c18e814f0042 0x232c3a8414f8e9a))) (q (q (w 0x268c21a81bc8607 0x163422788030b6a 0x139418ec3f90af6 0x142439b830309ae) (w 0x46c1b184f10ea2 0x1c9c0fa83d086c7 0xd8c0a7437d8e9a 0x8405887270106)) (q (w 0x1a1c05b414f8e9a 0x16d4355842f0ed6 0xfe4077844f08e2 0x139c26b84e50e62) (w 0x15ec2c688cb095a 0x2de3a6872708ca 0x1e741be839b076d 0x1d3439381f50e8e))))) (q (q (q (q (w 0x3c0a780b686c7 0x8405887510106 0x3620a7c4f9016f 0x46c179437d8af6) (w 0x1f2c25688d301d6 0x74c0098367064e 0x1814398837d0e6e 0x3c232846b098e)) (q (w 0x2c43a880830042 0x1c9c0a780b70a2a 0x15ec16e829481d7 0x13ec36785190872) (w 0x18ac25f87370f66 0x1b0c39881c103e6 0x3ac3a2846511b2 0x1c9c0588751016e))) (q (q (w 0x2c60418021001e 0x1cba05bc00f061a 0x15442c185f30716 0x197411082f70b92) (w 0x68c1b4836b02fa 0x1d1c1f880950352 0x124027861f0c3a 0x32c3b2813d008a)) (q (w 0x1ae432081190c52 0x1d7c26484b70d82 0x3c0748465033a 0x1b1439289a70e62) (w 0x47c04186c30382 0x26d439b85090162 0x3ae01080b70e8a 0x114024804f074d)))) (q (q (q (w 0x32c3d9813d08e6 0x132436086b90c82 0x3a4232819d0ebe 0x2c400780eb023e) (w 0x1b1439289a70e62 0x142404186c30382 0x2dc3a289b50e6e 0x12b40ce40458042)) (q (w 0x1cdc08f8509008a 0x2c40748021136a 0x1d3405b8745001e 0x104c2cf83ca808b) (w 0xe3c2de858d04ae 0x1d1c16e857f0b7e 0x1b3c28c8439088a 0x1cc431584bf0f66))) (q (q (w 0xdd40fb81ed0e4a 0x704232846b093e 0x26c2065c4f90d86 0x17cc075c2dd0b26) (w 0xd4c0a7c19d095a 0x12fc0ce417d89f2 0x1cdc08f817d0e62 0x126c07484f90196)) (q (w 0x32e23581390a2a 0x2c405b8745008a 0x86010800f0106 0x19e2022c7ed0c55) (w 0x48c03e85d502be 0xe4c1a086e08107 0x2c61ba81f70d7e 0x17b41c7859306e1)))))) (q (q (q (q (q (w 0x68e0f9882882fb 0x7fc110c4bf0e61 0x2a42574295896a 0x102a179c74d0c1a) (w 0xe140698149028e 0xda602e80088293 0x1cda119c3af0465 0xe941d181a30106)) (q (w 0x12fc3f386ab033a 0x1cc4077862b10f6 0x87417984f913b6 0x8439d872708ca) (w 0x5243a640838a92 0x1b5c2f7820b095a 0x1c9c23580830e82 0x1d1c46b87510042))) (q (q (w 0x15e404187508293 0x1d02041c7470292 0x5242bc80830efe 0x1d42041c0210e8e) (w 0x68e2ba814991ae 0x1b3c28c80eb0f89 0x13ec232862b0f66 0xe540e082d30e6e)) (q (w 0xb744058731097e 0x1d043ff88ce85a7 0x2a416e838f05a6 0x1cec393874700e6) (w 0x182c04185710346 0x1cdc22180808107 0x81c0f985190e4a 0x192c36781410382)))) (q (q (q (w 0x21ec35a87b30782 0xbcc27c84bf0c56 0xa4c077872708ca 0xd4c3988257064e) (w 0x206041834d0e82 0x82c3a684f90529 0x20419f808388ca 0x12b412740a98e4e)) (q (w 0x5242bb839d0bde 0x15cc06687508293 0x1d040a4873b001e 0x1d32007c0810152) (w 0x92c1dd887b095e 0xacc3fd40a98e82 0x15c42b983930ea2 0x2a439d80210f82))) (q (q (w 0x95c39887410106 0x3c1a08353069a 0x3e30587270102 0x1e8c08f8509029d) (w 0x3c07480cb0d86 0x20e06983848103 0x1cda054c3750e6d 0x15bc0ce8791023e)) (q (w 0x1c2c2f78237095a 0x53e36f800e8293 0x13e443088d70291 0x3c25780830e9a) (w 0x233a041c14f0496 0xb741c7814992fe 0x1cec04087410347 0x53a040c60b0106))))) (q (q (q (q (w 0x1d7a041c081069a 0x46c28480430efa 0x1fac0e087a304ce 0x32c36188cf0482) (w 0x1cec01087c10ae2 0x95c1a083510106 0x1d0400783530e56 0x1d32041c081069a)) (q (w 0x17fc30681810a62 0xd3439887410106 0x3c232808106a6 0x1de0198076801f) (w 0x1d42040c24113b1 0x3c3a240838ae6 0x32e2ba8998801f 0x1d020a7c59f0b69))) (q (q (w 0x14fa0c0c00f0052 0x17ba127c4490a1e 0xc7c1ae4295868e 0x406080886485a7) (w 0x96a00ec01d0829 0x18244bd425b8546 0xbce23383228547 0x18ba191c0e91351)) (q (w 0x1c0bb433f83a6 0x3ae30580ea82ef 0x5821aec6011295 0x182412f416188ce) (w 0x7160e286ba84bf 0x26221bec3590fe5 0x81c175439b8ae6 0x5de1fb817685d7)))) (q (q (q (w 0x16821d1c11f0dc5 0xc3400743a7847a 0x1cc21d7c7410e4e 0x11ac3a680d9098e) (w 0x3c05b85710e82 0xc721dbc3af0302 0x182426b84e50f06 0x1d1c2b987511196)) (q (w 0x4bc1db81f50a3a 0x3c0c080b7075e 0x20dc1d2807c863b 0x1c643d9881f08e6) (w 0x48c3e685fb0e2e 0xcb40b083670542 0x221c25d80130652 0x1814284846503a6))) (q (q (w 0x1cdc00787410e9a 0x6041d78299063a 0x58618e87370a12 0x12b43e5819505dd) (w 0x181400986fb064e 0xd9c284874d03a6 0x5843a88181075e 0x1d04007831d0e6e)) (q (w 0x1d1c0b18754832b 0x142423286090322 0x5843a88181075e 0x5860ca831d0e6e) (w 0x1cc20b1c1bb001d 0x3c0b088a907a6 0x99c2d58294832b 0x24122845f0be2))))))) (q (q (q (q (q (q (w 0xd643ad883f12fa 0xf4c4438731095a 0x58430284f908ca 0x3c39d80b70ae2) (w 0xd6411088428533 0x14143a8887d01ee 0x181427c84650e8e 0x3c0ca872703ca)) (q (w 0x79439d829902c2 0x1d340ca872702c6 0x58e25780f7801e 0x21844128969022d) (w 0x46c1cf87eb05fe 0x193c41741958e4e 0x12b436088bf0c82 0x584232819d0912))) (q (q (w 0x268c39b419d8afe 0x200c0ce811f032a 0x17640b1857f09a2 0x1174304816108d6) (w 0x1cc20cac72701ee 0x67639381d70da2 0xb2c110c29b077d 0xa6641789bf0482)) (q (w 0x1fac06783251049 0xbfc43086e5022e 0x200c4d189010532 0x1cdc36881630afe) (w 0x11ac0ce81950a12 0x11743048161001e 0x64425740cf81ee 0x4e41b187370a12)))) (q (q (q (w 0xf343048515019e 0x15cc05b40cf81ee 0x1d1c07b84af001e 0x97c1da40b7819e) (w 0x1d440b1887d1196 0x2de07b8161016e 0x33e4d188e30d65 0x3de0ab841107cd)) (q (w 0x45e00781bb0e75 0xd9c22682bb0705 0x1e2c01780010c3a 0x1b3442188d30d16) (w 0x77c25f83270db2 0xbfc07680db10d6 0x34c23288a90e62 0x3c30284f9016e))) (q (q (w 0x1cec08b81810272 0x22ba000c4af0e9a 0xabc27283b50f06 0x36439b40db83ea) (w 0x11ac08d82f081b3 0x1d34074872701a6 0x3b415080d881db 0x15c4007846b0c0a)) (q (w 0x1cc43a680010042 0x1d04074872701de 0x1fa44f440d9816e 0x99a08bc0b701a6) (w 0xd1441789a10482 0x45c0b0c07305fe 0x842b880b701a6 0x36606c87470002))))) (q (q (q (q (w 0xf5c39b811d12dd 0x3b430284f90542 0xf3424c874d01a6 0x3c074872708d6) (w 0x3b606c8001016e 0x1d443f486c90e61 0x2dc0698465019a 0x3643a68001001e)) (q (w 0xc0a007c0ed0e82 0x22243a384e70ae6 0x3bc39880210402 0x1c9c0698001001e) (w 0x3e3a080b701d2 0x3c05b80d30fd1 0x15cc0b0874681b3 0x1d4401080d30ae2))) (q (q (w 0x3644f48001019a 0x17ba000c00f016e 0x18b432a400f905e 0x3362108560816f) (w 0x366042810f032d 0x5a40d984510179 0x143c05081bc81db 0x136c27483f88143)) (q (w 0x45e1528274821f 0x1d0408ec30d0e89 0x2140f780ec82c3 0x224428488d081db) (w 0x5ae038816a82c7 0xfe20c0c3f30b81 0x49435b41918762 0x26405e41958c32)))) (q (q (q (w 0x1c8434082ac833b 0x124c27187c70a8e 0xecc49d41b38c12 0xe5415582568377) (w 0x3ac2f641ef8726 0x99c120825701d7 0x1cec2bf82dd00e6 0x11f212fc7450e4e)) (q (w 0x2372150c00901f2 0x17bc152c257070e 0x5041e788070542 0x17a41c584a08557) (w 0x164c46742ad84ae 0xc22157c38f0b7e 0x5cc003812b0492 0xb3c4348389064a))) (q (q (w 0x149c46741738282 0x18143a242bb871e 0xbc625583f885df 0x12b42f488f90a31) (w 0xc0c1dd87a68607 0x43c12f859f0e8e 0x10c44e425f89f2 0x38412886c70e8e)) (q (w 0xba43938211043e 0xc7608d87310e6e 0x97c13080230905 0x4e40a1813f100e) (w 0x9043f5811b063a 0xdfc28a824b0d86 0x21a41a888cf04ae 0xd4c39881c90682)))))) (q (q (q (q (q (w 0xba4161425f8e6e 0xadc1d38746863b 0x10ac22586cd0ae2 0x167c15683030b6e) (w 0x21a412b810f0bd2 0x22dc24642ad8682 0x1a5c34886bd0b42 0x15dc028844507be)) (q (w 0xab415587470776 0xc740a082070e4a 0x233c0e4825f0e76 0x13e41a983510e62) (w 0x136c2f7425f8e6e 0x3ac18e82bb02e6 0x168c2f5417384be 0x6bc1df82b70536))) (q (q (w 0x9043f581c1055a 0x21a412b83750d86 0x6be4c3831d0682 0x261c0d780eb0585) (w 0x13e417485ff02e6 0x6be22985ba82e7 0x26520b9c17305dd 0x95c3618241119e)) (q (w 0x237a12fc0eb06a2 0xc2425688cf070e 0x1684369823d0a32 0x1441ef86910d2e) (w 0x81c0a28725088a 0xeec2bb81410382 0x1cec16180010f2e 0x97c14dc4f905d2)))) (q (q (q (w 0x904128821084bf 0x14541a982570d86 0xa6c12f849d01d6 0x88412642518a2a) (w 0x21a418e82410afe 0xc72110c34104ae 0x97c24e822101d6 0x5cc28a85ff04a2)) (q (w 0x5ce08e879881d7 0x5f2075c0eb05dd 0x14d20bec34d05ba 0x13c3a342218ade) (w 0x1642c0424d8e4a 0x114c04e82af017e 0x262c1188289021e 0x24170838f119e))) (q (q (w 0xc1c07f81130422 0xd3406f83850e16 0x1a6204ec515127e 0x68c04e4231806e) (w 0x3ac3a082ef069a 0x2184110409d8bfe 0xd340be870b0f22 0x3ac3a0809d05de)) (q (w 0x82c0d9409d8bfe 0x95c43484a081d7 0x2743a6417d8682 0x6fa0d1c4af013b) (w 0x2fa0d9c0a70a1e 0x83c16880590136 0x11ec00e86ff0f06 0x25d44c6845d09c6))))) (q (q (q (q (w 0x17ba02cc4e30922 0x1dc363409b84ae 0x9043f5857f043e 0x26d436288cf0102) (w 0x1de04d826f05ba 0x2742ff80eb09c6 0xd3415f40818346 0x138c04d82dd0102)) (q (w 0x2060d1809d0bfe 0x18e205fc4590a7d 0x160b8800501fe 0x11f407c858b0011) (w 0x3ae24883cf0476 0xf220b8c5911189 0x83a0dfc4370462 0xb2c16f85ef068e))) (q (q (w 0x10c421689af0d0e 0x12444ba898d049e 0x138c48f81ba843f 0x2fc1fc41bb8926) (w 0x124c06d86810a26 0x58439340bf89c6 0x35409e40db817e 0x8fc3928655009e)) (q (w 0x6a4047802b002a 0x256436086410232 0x1cc40eb824b0a72 0x2412027c11f06ce) (w 0x14a4027408f8776 0x144c1fa86810a5a 0x1d1c3a287510e6e 0xa4c06f80bf0e4e)))) (q (q (q (w 0x36c4c5800f0596 0x17fc04e84e30102 0x241206ac4f10346 0x16642a483bb073e) (w 0xa8c48a85bb0ae2 0x3543c1859108b2 0x1c9c3a3875109e2 0x36c00782cb017e)) (q (w 0x17fc04e84e30102 0x1425540d58346 0x1524047400587f2 0xa8c2dd85710b32) (w 0x47c002859108b2 0x1d1c3a887370a12 0x3c165827301be 0x90415b400589c6))) (q (q (w 0xa62047c1ab035a 0xb2c04785430b4a 0x168c14c4161801e 0x12ac46285ef02c2) (w 0x5c41fc416189c6 0x36c06a800502c2 0x138c2ff80bf0e4e 0x1604081a3013a)) (q (w 0x1c16f80710f41 0x3ac0938115041e 0x2205fc18b08ba 0x3c49080ff00b2) (w 0x11f40c5808d017e 0x200c46285910f06 0x22fc2bf898d123e 0x14248845d12ea)))))))) (q (q (q (q (q (q (q (w 0x27404084e30bfe 0x6ec0bd40058346 0x143a083f30e8a 0xa7202cc09d0102) (w 0x6a40158097016e 0x83c08c86eb015a 0x13c4ac86c10d7a 0x1cdc1b3811f0a72)) (q (w 0xfcc12584f10a1e 0x1cc40eb844f0832 0x15242b887270e8a 0x28c0df402b8776) (w 0x6ca027c3f707e6 0x10dc1e4803d1346 0x13c10780a7011e 0x167c2de802b13a6))) (q (q (w 0xc1400782930596 0x1d1c02c80df1316 0x68c3a884e30bfe 0x274002844f0102) (w 0x17fc0408005043e 0x233404e84e30346 0x162ff809d09c6 0x14015c0010e95)) (q (w 0x13e1038140800b 0x16621f84c30a41 0x56060828d0029 0x11ea040c2d104e9) (w 0x1202047c3ab092a 0x48c0ca40978216 0x1540a6409d8d6e 0x29e3b087548147)))) (q (q (q (w 0x54a05bc36b0bf5 0x15f41f740bf900e 0x3561d5849500e6 0x29e3b5878b014d) (w 0x4ea06dc4ed0ddd 0x2012075c34d0292 0x1562093c76b0f16 0x272c10a413b8322)) (q (w 0x224428488b48293 0xf920b0c78b0ed6 0x1f6a01bc3ef006e 0x11a44c741718096) (w 0x64627188ca82f7 0x23da0cac0690d19 0xce442441a38226 0x6ce0ec84c50357))) (q (q (w 0x237a0ddc1e70a3d 0x3ac03b41bf86a2 0x64425784e30c1a 0x1de42a80010e96) (w 0x3ae00286010ea5 0x64623082db0189 0xd7a0b6c16d06bd 0x1cb20c4c1890642)) (q (w 0x83e1748327066a 0x4a10fc32f0025 0x111441342218662 0x119c28087548463) (w 0x7ee0fd8800847f 0x93e376884f02e1 0xe2405c81050291 0x25cc49b8153044e))))) (q (q (q (q (w 0xfc01e87d91322 0xeac06a83eb02ba 0xe3201fc0730afa 0x1f4c24040b985c2) (w 0x7d40bb40d5895a 0x42423f41498a1e 0x946081894282ef 0xbdc2e285cb0bb5)) (q (w 0xa2c214425f8c4e 0x11fa14cc26f0502 0x10ac05d429b9256 0x67a05dc203018a) (w 0x1fe41f742a3859a 0x13dc21d88728557 0x137405d83f8855b 0xa2400e42af89d6))) (q (q (w 0xb0e3368868856f 0x11f20bbc3ad02ed 0xfdc277430381fe 0x13e441a430587e6) (w 0xad405543078c02 0x4560018114856b 0xc9625e8465110d 0xc1a194c8330a2d)) (q (w 0x2324414432d864e 0x1afa1a0c85103da 0x235a151c87f0546 0xad21a3c2cf04ae) (w 0x182c1a342b5886a 0x7dc04f8014868f 0x3f42404015859a 0x11941d141f78756)))) (q (q (q (w 0x183c3444351897a 0x19bc34f435985c2 0xd7e27c859b0eaa 0xd8e10382e10189) (w 0x175c3e7833306d9 0x173c2fc8897053e 0x4521c2c6670cfe 0x67c1c64007800e)) (q (w 0x131430081aa822b 0xa0c08b41ab8b9e 0x77c4ad4117863e 0x119c38a835e8507) (w 0x154c3aa848d0742 0x1d9440f81871142 0x152427c87170e32 0xc7e2b985c70776))) (q (q (w 0x119c1af83a10019 0xe6c24688a1005a 0xc7c2b985230eaa 0x1c5c3b284f90776) (w 0x1c640c38823103e 0x21bc3cc400d8a92 0xc7e40f8567005b 0x44063831905cd)) (q (w 0x11c434a85e105ea 0x11943af84bd0786 0x13e42e787990ad2 0x207c38b87710f66) (w 0x180438c831f030e 0xb62b1802c8023 0x31c18c82ed05cd 0x11c434a85e1074a)))))) (q (q (q (q (q (w 0x1d7c25e83c30aa6 0x1e642b4801108ca 0x18042e7831f005a 0x1dc43b287b309f2) (w 0x1c640c3881f0e2e 0x5fc07940118a92 0x178406382ed074a 0xf0c238869508da)) (q (w 0x1194328875f097a 0x1dc43d987990ada 0x1c640c3881f0e2e 0xb62a4871b0daa) (w 0x1e6423284bd0a99 0x18042e78011005a 0x1c5c3b887b309f2 0x222c416400d801a))) (q (q (w 0x73c39a4011919e 0x1dc4408402d8e46 0x5fe24a819481e7 0x6561f983f50a21) (w 0x225a051c12d0145 0xbaa096c75d053e 0x7f4080427184e2 0x2860fc80a08203)) (q (w 0x235a008c3730021 0x182c04d41f98c16 0xb9e2cd84008137 0x5f2067c1eb019d) (w 0x182c466417d8c16 0xab61dc82ac83d7 0xfa141c6070505 0x224c455403f892a)))) (q (q (q (w 0xb7c0b542eb8996 0xbb613788f282d7 0x20e217ac10705f5 0x13642554319894e) (w 0x1354486431f82d2 0x25ac3e0826286bf 0x135449043738456 0xe260f880a2870f)) (q (w 0x3da1c5c4f90a35 0x4140ab40f78af2 0xe7e103880e8737 0x212a040c2db0101) (w 0x13fc1ad42db885e 0x1ee21d0c36703a6 0x21d21d1c4f308ce 0x10ec28f43a58112))) (q (q (w 0x145c1fe85dc874f 0x47c24643af8982 0x30c207808c876b 0x23613782cd0d96) (w 0xb741a683470585 0xb360be85ec8587 0x1be21a3c88b0e81 0xd343a043b788ba)) (q (w 0xf26006875c8787 0xd421e7c05d11c9 0x180414343d18c02 0x13e419242878b9e) (w 0xbc33843d38c02 0xd6c19b832b053e 0xd7446980dd01e2 0xf4c42185cf060e))))) (q (q (q (q (w 0x12f4232860109f2 0x234c2e1835a81bb 0x143418f40f189f2 0xf5e1e283e4863f) (w 0x6d21b9c94f06e5 0x165a0dcc1b90866 0xcc18443e1882e 0x7ec2574033806a)) (q (w 0xf9e3fb874083f7 0x1f3a1b9c37310f9 0x8bc17a436b86d6 0xbd62608632845f) (w 0x9b6136867d06d9 0x52a1b6c0e90f0d 0x2134246414b88ca 0xd3441d875287d3))) (q (q (w 0x7740d5434d864e 0xfce41886b887e3 0xc8a18cc45d0631 0x1e1c3a9402f805e) (w 0xa3c2cb43238002 0x12c42e8832887eb 0xfee000874887ef 0xff627984b31235)) (q (w 0x248a200c3ad02b9 0x204453440389da 0xd2e1a587408817 0x1d02207c8e70e81) (w 0x21843a040d581aa 0xe4c12983908827 0xe462cc881284a7 0xe8a088c1110e81)))) (q (q (q (w 0x40c3a043a38962 0x6fe30581be8207 0x1d021aac3550e81 0xbf43a04225844a) (w 0xc06180874085fb 0x1d0220ac7590e81 0xcf43a042ff85fe 0xd261a48740867b)) (q (w 0x1d02085c10b0e81 0x4343a042fb85f6 0x3ee07d8740821b 0x1d0207fc0ff0e81) (w 0x44c3a04107820e 0x8a611487408227 0x1d021a1c3430e81 0x8ac3a04345868a))) (q (q (w 0x8d617482348457 0x8ea11cc2e90471 0xbe43a0423b85d2 0xd5e1ab874085f3) (w 0x1d0220bc79f0e81 0x23543a0441b90be 0x108646d8740883f 0x1d02212c6470e81)) (q (w 0x20bc3a04429911a 0x10c647b8740885b 0x1d02219c4770e81 0x20843a044378d42) (w 0x110e44f8740887b 0x1d02223c5f50e81 0x1e243a044499232 0x11564788740889f))))))) (q (q (q (q (q (q (w 0x1d0222cc9530e81 0x25743a040df81be 0x11a6454874088bf 0x1d021edc3db0e81) (w 0x20fc3a0417982f2 0x11be43e874088db 0x1d02238c8670e81 0x8cc3a0437d86fa)) (q (w 0xb4e17482d28467 0x1d02007c00f0e81 0x9443a0420f841e 0xc0e181874084a3) (w 0x1d0204bc0970e81 0x1f443a044739106 0x46008874088eb 0x1d02003c2e9000d))) (q (q (w 0xe1c3a041a38346 0xe1e220874085d3 0x1d02220c93d0e81 0x8bc3a0437386e6) (w 0xb0e1618740845f 0x1d0223bc6dd0e81 0x3dc1f6434d869a 0x82c22e860f0f8e)) (q (w 0x5d6254817481ef 0x6da00ac015068d 0x11fe30084c50ee6 0x1cda241c5c30505) (w 0x1dac08d83bf02c6 0x43a941638f16 0x121e19c88ee890b 0x27a41b6834b05fd)))) (q (q (q (w 0x122e06984850e4e 0xbfc39881c90699 0x184392434d87b6 0x55c2ff8807101a) (w 0x1cc40ff884502a2 0x34c245834d01de 0x1dac3d986cd0f0e 0x12f424c87550d72)) (q (w 0xf34235851509f6 0x1d32077c48508ca 0xa9a1a6c0ef13be 0x12141a6873108ca) (w 0xdcc04142a78a12 0xa9c25780210ae2 0xe32010c0ef0e9a 0x82c2384083919e))) (q (q (w 0x724300896081df 0xd3613f814c854f 0xaaa129c60b04a5 0x41445642ab8af2) (w 0xda61b483ee86e7 0x12540bb84790011 0x1cdc27d847e87b7 0x1cc43a6872503ba)) (q (w 0xddc014874487df 0xf401f875307de 0x1741fc83eb09b6 0x10e41b9842107b6) (w 0x118422e808f081a 0x5dc2bc83690896 0xa61d58479092a 0xf6277858d0275))))) (q (q (q (q (w 0x1cc40ec8339060d 0xa439387530e9a 0x112c01e84db08ba 0xeac1f2840d08ba) (w 0xeda01ec4ad0af2 0x5c03a403f8c1e 0xfc2a2820d0fde 0x117401483ab1182)) (q (w 0x1fba01fc60f0d3a 0x97411a4017802e 0xc1401f811c80eb 0x1c9c01e803f8796) (w 0x1d42dc408f8052 0x7c217815d0192 0x1fbc2c6810f0ff2 0x15e41d5808f12ee))) (q (q (w 0x157401f4075807a 0xa41d5872700ea 0x1c3f7403d807a 0xeac23d8029007a) (w 0xfe422583d6800f 0x1fbc07e8008807b 0x242c27584dd007a 0xfe1d58579000e)) (q (w 0x137401f80170555 0x1e1d580071216 0x5e00381110fdd 0xeac00384730011) (w 0xf422b8036807f 0x1c11983ab007e 0x1e4439b403d8af2 0x4f4188811f0e8a)))) (q (q (q (w 0x3ac29086d90c82 0x1cec0ec8727009a 0x1cc4393874d0e4a 0x8ac17c85ad0b52) (w 0x10e4230881b0ab2 0x11ec06984ad006e 0xf41af80090fde 0x1c23980170466)) (q (w 0x1e2bc80290756 0x173c3d483910ee9 0xde07f8300802f 0xf61d585790abd) (w 0x11ac1e683110f31 0x1c01e822b0e76 0x173c27c8774807f 0x1cc426281d901d6))) (q (q (w 0x160c01f874507ce 0x1e642bc83ab0ab2 0x12443a6846b079a 0x53c216403f800e) (w 0x1edc3a9404d8bce 0xfe2bc83ab007e 0x47203ac1f90239 0x43c225807502fa)) (q (w 0x11ac1e687990b1a 0xc1a03ac03f000e 0x19411a408f83b2 0x1c9439b816b05c2) (w 0x1fe40e081e3039a 0xb7418e406587f2 0x6cc3988065002e 0x1fe427c80eb0b9e)))))) (q (q (q (q (q (w 0x78c060872480cb 0xa2400b84350382 0xfe403282810192 0x1cc426e84eb0ff2) (w 0x3ac2e784f90366 0x1e642bc8029095a 0x12443a6846b079a 0x1c03a8753007e)) (q (w 0xf343cc811d007a 0x5e01f800708d6 0x1c23583cd02e5 0x1314183403d807e) (w 0x7040c5873100cb 0x233c1c78393064e 0x1d4c248874d12da 0x163c003801703d6))) (q (q (w 0x1d601e82dd0756 0x92c004897d0d51 0x13e40d9873103ee 0xb7403a85ff0b9e) (w 0x11ac1e68799045a 0x1d4c01f84910e9a 0x15e400b803d03d6 0xfc014831d000e)) (q (w 0x6ea003c5791036 0x13fc2264017888a 0xfe2478484807b 0x1f82020c0a50081) (w 0x23fc3a3407589ca 0x2421384e0814b 0x6f40b481650a22 0x104c00440c9836a)))) (q (q (q (w 0x24044e6841b08da 0xefc086838681fb 0x19544d240fd81fa 0x4ee237873a823b) (w 0x52e249814b0e95 0x7a40dc803b0c75 0x142c04a81a68077 0x53e38485f8812b)) (q (w 0x1cea0aec2690e75 0x8ac39d416985ba 0x183c167839482d7 0x5f61a4822e82e7) (w 0x102c0ca834f0379 0x27c19e834b002a 0xcb200ac1f3068e 0xd2c39881dd098a))) (q (q (w 0xca20c5c3c30ea6 0x62c39280150872 0x1cc41b885cf098a 0xf0c1a583490ea6) (w 0x3ac27c8515064e 0x255c23a8008802b 0x1f22051c34f0146 0x1ecc05180d30646)) (q (w 0x5f41b085f90e2e 0x1d4c497838d0b9e 0x7cc28a860b05c2 0x5422380eb09f2) (w 0x24e08c80928147 0x5f62e7860106b5 0x1cc200ac0150e99 0x173c3a9418b898a))))) (q (q (q (q (w 0x1cda0cac2ff0786 0x1c3c36a8015054e 0xc9c39881950bc2 0xd2c1e187530316) (w 0x3bc3a680eb05fe 0x62e0f983ce802b 0x72439280a30e6d 0x1f243a983d303ba)) (q (w 0x34c3a6802b0e62 0x3bc00a810b0206 0x16e02d873a802b 0x9c4062842b0155) (w 0x184103826f05ae 0x2ae132873a8147 0x1cda077c10f0bdd 0x1c920cac731038e))) (q (q (w 0x15602a873103b6 0x12ba0d3c33505d5 0x76c39280990fba 0x259c1e380550e62) (w 0x65409781c10292 0x1c9449484ae80ab 0x154227873103b6 0x268a02ac195025e)) (q (w 0xc020a4c033084a 0x52400480198032 0x40c097825110ee 0x73c39b419580aa) (w 0x12bc0ca806d0e4a 0x46c0a587368373 0x6540dc814d02ae 0x15423481030ea6)))) (q (q (q (w 0x74c3a640558382 0x4bc39b80550297 0xb64a6802c832b 0x70408380190299) (w 0x21dc0044019832a 0x1d320dcc149020f 0x40c39841bb80aa 0x77c39841bd83be)) (q (w 0x27c06441c78376 0x1cdc392814906f6 0x5340f380550886 0x6540dd81bd0382) (w 0x6e401640c9838e 0x5340e380c912ae 0x1540e081bb037a 0x1540a58019032a))) (q (q (w 0x107c076818e8033 0x794393402d810a 0x2f202ac0190e9a 0x4342188085086e) (w 0xc7c1df845101fa 0xb205ec37b013e 0x2f420d83bf021a 0x1cdc0e58726805b)) (q (w 0x640e08055005a 0x2f600c8726805b 0x32605e81e10e49 0x22c0ce402d805a) (w 0x268c06780330f06 0x33e2318099074a 0xc7c44c808b07f1 0xc2405080fd0492))))))))) (q (q (q (q (q (q (q (q (w 0x22045c0cf08c6 0x268c20d841508da 0x1cdc067808b06f6 0xb406480bd0396) (w 0x1c9a016c1c100aa 0x64016873103ae 0xb630480748033 0x121202ac57f0e75)) (q (w 0x7f447d40758702 0x28609988768117 0x121205ec36d0909 0x12540bb40c987a6) (w 0x3b644a8484819f 0xa8a07ec6510909 0xc9424241338406 0x52e1a884848293))) (q (q (w 0x83a051c0030145 0x18141d041778662 0x65604282ae831f 0x39a046c2b10119) (w 0x37424240e789f2 0x67630582cc81bb 0x112026c5e90099 0x1804243870f08ca)) (q (w 0x1cea022c4850b9e 0x89439d41b985aa 0x6f6164873a8377 0x1cea0e3c57b0e75) (w 0xb2c39d41cb85be 0x1b6036873a83af 0x1cea038c0710e75 0x19c39d407380e6)))) (q (q (q (w 0x18e031873a80cf 0x1cea02bc0570e75 0x8a439d405f80be 0x776120873a83b7) (w 0x1cea0f0c2430e75 0x1ac39d41eb844e 0x7de122873a80d7 0x1cea0fcc2630e75)) (q (w 0x99c39d420f84c2 0x89e1258248844b 0x8e2114c24b046d 0x92c03c422b8496) (w 0x8b61e188d680f3 0xe4a117c1690449 0x1cc112423382d2 0x8de03980aa846b))) (q (q (w 0x16e211cc1f70011 0x166c3ca4241838e 0xc24a84008487 0x1d1c1dd83b4848b) (w 0x31401880c08493 0x92e03384068063 0x10140aa81310011 0x94609584ce8263)) (q (w 0x976098805b0011 0x1102130c1f70449 0x1b410a426383b6 0x1a3210ac15302a2) (w 0x1074098426580ce 0x9a60b5830084cf 0x83a043c0870145 0x5a440540a38536))))) (q (q (q (q (w 0x1540fb822e84df 0x6ec0ae427180be 0xd60f0803504ea 0x7e2140c0770e85) (w 0x92c12e4035806a 0x92e249820b04a2 0x9762ca81eb0ab5 0xa6e02d80670011)) (q (w 0xa16142828b02b9 0x83a145c1bb05f9 0xa2a02bc1f700ae 0x22e4098428b86ae) (w 0x4c624b820100e6 0x125c105831901ed 0x174a07bc05500e6 0x2072135c26b0b12))) (q (q (w 0x9ba151c05500e6 0x71c11d426f8c16 0xaae0ee8256854f 0xe3201dc1670075) (w 0x2dc3e7416783fe 0xa7c13640b78f9a 0xa7e10c82d284db 0x23320dec1bd057d)) (q (w 0x1eac2fb42af8242 0x93411842b18876 0x8ba118c7470e4a 0x67c06281dd0b5e) (w 0x4cc06c808500c6 0x43a031c1690406 0xabc0e3858d1262 0x3661bf812102d2)))) (q (q (q (w 0xaae18482ab071d 0x24e40ee88cf05c9 0x1542308071045e 0x13741fc407182d2) (w 0xad41ac42af89d6 0xa3414780310182 0x1afc1c98375119e 0x3063078463041a)) (q (w 0x1ac0ae877b1071 0xa6a106c0550012 0x7c046428d81f2 0xe540a6820f04ae) (w 0x81c03681ef04a6 0x3d414d401f82d2 0x22046c15502a2 0x1d2a045c3890116))) (q (q (w 0x75409e41ef8042 0x1c920eac725049a 0x1d1c43984450162 0x13e403b874d000a) (w 0x36c3a6873103b2 0x1d14393812100ee 0x67c0ee87028163 0xb840f682a9071a)) (q (w 0x1d74392859906c2 0x1b3438d88b1112e 0x6cc3b5883d0e62 0x1c9c3a284f9014a) (w 0xeec05887530b9e 0x7ec3a640b18e8e 0x2c63a280b101b7 0x1d1405880eb01b5)))))) (q (q (q (q (q (w 0x3a425e88588163 0x8ca0cfc4850e4e 0x1d343d1860f061e 0x2c43a58375033e) (w 0x1c9c3a381990e8a 0x5a409082aa8163 0x4560f681148333 0x1cc419c84c5011d)) (q (w 0x7740cc8753022a 0xdd408d81690612 0xaa43a287270162 0x8ba047c74501b6) (w 0xefc058c1dd00d6 0x1d141ba819904ae 0x1943a9419f80aa 0xdd41c78327033e))) (q (q (w 0x196398874502d2 0x182c3a984f90355 0x1d1439881d900ca 0x22032c727011e) (w 0x19433081150162 0x9c40b4805506ea 0x1cc2032c08f0e8a 0x108a047c74b008a)) (q (w 0x7b41a0838d0bfe 0x2f43f6870f011e 0x1943a58485097a 0x1d141ba872702d2) (w 0x1963a280db0552 0x1d4433383d50239 0x164156887307fa 0x23e1dd800501b2)))) (q (q (q (w 0x56c1ff843b1055 0x60c0c2851902be 0x23c3a98339098a 0x38409e80470096) (w 0x1c9c0e6811f0e8a 0x11e032873709f6 0xd4c27681bd0529 0x19341ec404b8242)) (q (w 0x934222813d0a32 0x1d42047c7470e4a 0x177c2c185870482 0x166417a8439066e) (w 0x225c43985cf007a 0x1d4c09985ff0716 0x5a402387310096 0x1c9c0e6811f0e8a))) (q (q (w 0xeec032873709f6 0x1d2c04782a90e96 0x1bac366871b017a 0x192c3d987710d2e) (w 0x1af43b5883d0c82 0xeec12486c10d72 0x13ec39381cd023e 0x12743a380650e6e)) (q (w 0x1c410840478a2a 0xac090804b0282 0x2da025c7450ea6 0xf0417b803d066e) (w 0x13ec22d807d0446 0x3ac22d807d01ca 0x1d9c3c282f302f6 0x19ac3b5878b0db2))))) (q (q (q (q (w 0x47c31f863d0c82 0x1cdc27d8727039a 0x19428a80470096 0x6ac39840718ea2) (w 0x1cdc27d8727039a 0x11c03285150096 0x80c1448190811f 0x1240ae87250476)) (q (w 0x2c072813d0086 0x23c075877700fa 0xbcc0bd84890b86 0x1c9c0e6811f0ece) (w 0x5a402a873709f6 0x19428a804b0e8a 0x11c00380710ea2 0x1f3419b86648093))) (q (q (w 0x116c2e7856b007a 0x1b3438d80eb123a 0x1ae43b5883d0ee2 0x47c00387510092) (w 0x1cdc27d8727039a 0x19428a80470096 0x1d2c0748026807b 0x145408f804b007a)) (q (w 0x19439b84fb0e4e 0x14e2013c2a9008e 0x3840ea863d0ed6 0x47c4ef80c10e62) (w 0x1d3439380650e6e 0x1d140b48747004e 0x11942f1403d8552 0x4f438285fc808f)))) (q (q (q (w 0xa141c7804306c2 0x251c1d4859707ea 0x11c3a580070922 0x1d4c08f85cf0a12) (w 0x166448b858300ee 0xf422e80550b7a 0x70c07081690c1e 0x1d343a289df0e62)) (q (w 0x1c9c0328737004e 0x9e393830d0552 0xf623081cb0e01 0x532020c3c50081) (w 0x1b40808047900e 0x55c084834e8093 0x30a025c1f306ee 0x10e4036820706f2))) (q (q (w 0x203428f809b0e4a 0x49c07886cd095a 0x72427c8169000a 0x261c39b826f0e62) (w 0x28c11240658e8e 0x7740a28143027e 0x94c1c782570332 0x5a4090806506c2)) (q (w 0xa6411d40658e8a 0x1cc02a815d048a 0x9c0b4812100ca 0x196015874501b2) (w 0x1114038c3bb10e5 0x50402781c10e4a 0x13e400280270e8e 0x104422586fc80fb))))))) (q (q (q (q (q (q (w 0x2415285ef01de 0x33c403815301f2 0xac0a08495000e 0x89c184408f804e) (w 0x11f40ba827306de 0x51c0a1800901a2 0x1254047806900ba 0x5040ff89870056)) (q (w 0x19403e805d804e 0x1f63a287530242 0x6dc383876b0149 0x4141de408f89f2) (w 0x7cc04787310147 0x4a443b40b1804e 0x1cc408280b10536 0x232058c027011e))) (q (q (w 0x1cc40588499025e 0x145401381f3011e 0x1c940318806811b 0x2943b586cd101a) (w 0x53439b84fb0e8e 0x18e07581ff020a 0x1c940b3818d0175 0xc1c3c781d106c2)) (q (w 0x3ac03184ad055e 0x1c2031c73702d2 0x1c627d844503a2 0x1c94036806303dd) (w 0x23c39880eb00e2 0x9c3a3808d0e6e 0x1d2c3cb804a80c7 0x2c61f9875e811b)))) (q (q (q (w 0x173c04680b7897a 0x1cc205ec4f901d6 0x12541cd40d98c62 0x36c05b874a81b7) (w 0x3ac2e780d903fe 0x1cc05e873709f6 0x1d140138063079a 0x173c058406380fa)) (q (w 0x1cc2058c4bd09f2 0x2de3a587970c86 0x9c05884f907e2 0x1cc4051874a817b) (w 0x7cc013808f0162 0x14aa051c0eb004e 0xeec2bb80a5072e 0x6541b184390902))) (q (q (w 0xb840a68807010a 0x1d2c39281ff020a 0x23c05880710e62 0x1cdc27d8747004e) (w 0x244a038c0eb0146 0x11141dd85770b42 0xc24045823d0e4a 0x4bc042c3750cc2)) (q (w 0x2c4398874b020a 0x1c40218027011e 0x1202045c74709f2 0x1dbc35c839701e6) (w 0x1d2c0828747014a 0x23c05885cf0e62 0x1cdc27d8043004e 0x1c607580710116))))) (q (q (q (q (w 0x1a4392834f0179 0x9c058808d00de 0x190a045c071079a 0x1cc40ff88b9100e) (w 0x2c4318874b0f2e 0x22c39b83cd004e 0x22038c0eb00e2 0x62c034834f099e)) (q (w 0x18a025c1f30096 0x18e3a2807d00e2 0x532034c6ad0299 0xd8405340718536) (w 0x1c9440681990d9a 0x261c1378737003e 0x1d4c00284f90242 0x9c031811b0e8a))) (q (q (w 0x21dc14d401f8e8e 0x1d2c3988105029a 0x9c0f984bd098a 0x1a6036806880fb) (w 0x1141f8874b0e4a 0x5a408a873109f2 0xdd418481f703ba 0x18c08d874503e6)) (q (w 0x2ca045c01f004e 0x4b40d087cf00fe 0x1e2c053826b013a 0x15cc31a87710ed6) (w 0x1b3c36684c10d3e 0xc1c15888270db2 0x11140e8880d07ee 0x534021806d0e4a)))) (q (q (q (w 0x18c439881ff020a 0x13ec08d80eb0b9e 0xeec01380210e96 0x1d1c00f808b0e6e) (w 0x2200fc0630e8a 0x5fc0a980f904e2 0x1d4c242802b0f2e 0x9c03983cd0236)) (q (w 0x34c075825e80ff 0x7cc046807d029a 0x7fc1a6407d804e 0x1f439b827101b2) (w 0x5a402a815d042e 0x7c1e6807300fe 0x18c08d8745004e 0xeec2bb8826803f))) (q (q (w 0x22e028844500fb 0x50402781c10e4a 0x3ac27c87450ea6 0x5340218084809f) (w 0xb1a042c1ff020a 0x195c2ef825904fa 0x1e42d080ad0e0e 0x10c1848033047a)) (q (w 0x342c440798aee 0x233c3ae828704ee 0x2c10d807906c2 0x1a7c31b86190cbe) (w 0x15dc2e3859b0b3a 0x48c09285cf09f2 0x190c0a680850e6e 0x1d2c39881ff020a)))))) (q (q (q (q (q (w 0x12c426084bd098a 0x13c07584f90272 0x46c00f87470e8a 0x1682006c02700c6) (w 0xd84184823d0aee 0x1784383878b0eba 0x3ac02785cf001a 0x1d1c08d802709f2)) (q (w 0x2da006c063003e 0xa8203cc4bd098a 0x26c4678309048e 0x160c0ce408d837e) (w 0xe2c36787650196 0x234256810f0896 0x12c3a8871f043a 0x1c0bf839f0c86))) (q (q (w 0x1d4c242802b0f2e 0x3ac1e6811b004e 0x12c38f8306811b 0x1e424a839f0c86) (w 0x12e013811b079a 0xc8c437819b005d 0x1d74025874b01ba 0x1c343b5878b0f76)) (q (w 0x173c03c85e10e0e 0x9c27c80eb011a 0x7c031811b0e8a 0xaea006c00d079a) (w 0x1d140b487530242 0x1b40438046803f 0x1d2c40681050e4a 0x1cdc38d80210daa)))) (q (q (q (w 0xd841ba88cf0eba 0xce439881ff02ce 0x1d140138169003e 0x13e43a3800d064e) (w 0x13c3a3401f81d6 0x1d1c0978084805f 0xb840448082808f 0xab41b5814e8097)) (q (w 0x6843ae404f89f2 0x13c31a878b0166 0x74440686d90d9a 0x12c3928051088a) (w 0x56403d80470e6e 0x1d2c0828193032e 0x12b425e84b10982 0x173c07584f90e8e))) (q (q (w 0x96c1bb404f83fe 0x11c184838d0932 0x7fc28a8375025e 0x11140e8807c808f) (w 0x12c392805180a2 0x843a58105032e 0x13e43a380470e6e 0xce439881ff01d6)) (q (w 0x34193801f005e 0x21a2023c0270e8a 0xc241c682e10076 0xee0ff8375025e) (w 0x1622028c4f900a1 0xa44115854b047e 0x1b541d785dd0b06 0x1c6438d8771103e))))) (q (q (q (q (w 0x233c030875d0e2e 0x12c1c680bb06c2 0x1064028872505c2 0x1cdc010874b055e) (w 0x7fc02780470076 0xce419583370e62 0x3ac00f802f0b9e 0xc9c3a2802709f2)) (q (w 0x19200fc747001a 0x1d4c00f874500fe 0x1d4c090801f00ba 0x1d8c133402f8e8a) (w 0x312023c49504a2 0x1bc23082e10096 0x1d2c06e81d10e4a 0xc9c01d8737008e))) (q (q (w 0xce439881ff003e 0x9c3a2800d005e 0x53404c86ac801b 0x10e40f8806d0186) (w 0x5c28f82b90e4a 0x29c34186cd0706 0x1d1c27c837f05de 0x1dec07c8970803f)) (q (w 0x97442e855904ea 0x148c2b887510b1a 0x7dc11e87f50b42 0xbe097830903ba) (w 0x5c39281f100d1 0xc240fb802f0d9a 0x1d4c097801f06c2 0x1140d587370e96)))) (q (q (q (w 0xbbc0ef832f043e 0x1d1c27c800d06fe 0x1984038401f804e 0xbe082812f03d2) (w 0x5c39281fd0091 0x1d4c19386cd09da 0x1cdc110801302c2 0x1d43a58105005e)) (q (w 0x341bf82ef0776 0x1cc4013874709f2 0x4e006830b003e 0xbc200bc1e70115) (w 0xc240d881ad12f2 0x1d4c0fb8041021e 0x1cc407c83f10012 0xbc0bf826702a6))) (q (q (w 0x79c06e874b0f2e 0x1cc1e684f9001a 0x7e013812f0026 0x11439880f50079) (w 0x7c40a681550f2e 0xf34097801f0e4a 0x7e013801300e6 0x1e5c0828403017d)) (q (w 0x3743a987310e96 0x1cdc0e98221043e 0x340138073003e 0x341858013079a) (w 0x131424187b8801b 0x57c252401383be 0xa34133401f8a06 0xbe24981f513c2)))))))) (q (q (q (q (q (q (w 0x1d2c11980210151 0x9c105824b0c1e 0xeca010c00d0e9a 0x24ec14f81c7005a) (w 0x1ab40fb8309044a 0x804017826502a6 0x1b02016c49304ce 0x201c052800b0126)) (q (w 0xae4160802d0236 0x142405386830706 0xbc39b800506ce 0xcbc10487250382) (w 0x124c13382010e62 0x1d14013800d0e9a 0x892005c7470042 0x1c4c15c820f054e))) (q (q (w 0xc2439b87450432 0x9940a986ad03ee 0x1cc419781c1005e 0x1d3424982670402) (w 0x843a28027001a 0xb0408c81c4805b 0x23ac389871d099a 0x46c1b380b50a12)) (q (w 0xcbc0058753005a 0x82410087250e62 0x843a282670382 0xbc39b84930e8e) (w 0x2e013800d0e9a 0x46404a82e30f9d 0x12e426682bd0582 0x173c389871d0e2e)))) (q (q (q (w 0x73c1b380b511d6 0x56410087310662 0x23a406881510ea6 0x1b407c812b0e4a) (w 0xbc39b800b0536 0x9c006874d0926 0x2e3a380210e8a 0x85c0f589090ea1)) (q (w 0xc244d181b9041e 0x1cc40a6827f03ee 0x3b439b839913a2 0x3430185cf01c6) (w 0x121423280210e8a 0x9c1dd800b0e96 0x1d14013852f0e8e 0x1d2c24284650042))) (q (q (w 0x342016c7470016 0x1cdc398816504fe 0x180c2e780e301da 0x121423280210e8a) (w 0xeec02d800b0e96 0x9c016829b0256 0x183c07b400b8e8e 0xc2410c823a8043)) (q (w 0x1c35681f7046e 0x4c4398803f0e96 0x843a284d30e6e 0x125c41c801b02a6) (w 0x343a6802700e6 0x1d2a00dc00b00aa 0x6c40383ad007e 0x1cc439b80210e8a))))) (q (q (q (q (w 0x15409884d31072 0x9c005849700e6 0x1d3401c800d0e9a 0x138c015400b801a) (w 0x6e035897c801b 0x86260843f0f7d 0xfea013c4fd0561 0x199a016c0010502)) (q (w 0x16437a84f5074e 0x1cf4112402f83be 0x217201dc3090156 0xf6005816b038e) (w 0x1a441c1825507b9 0xeec1b381610d06 0x5bc1fc40418aee 0x7c43c68009036a))) (q (q (w 0x1cdc22a8389013e 0xe5c1d882b70082 0x1d1c01e80050902 0x10b4193801908d2) (w 0xa422f88070882 0x103c1a280810216 0x167c0d740418016 0x204020810f0bce)) (q (w 0x10b41a280170e4a 0xa42c68747081e 0x2c27c803d000a 0xa401c874c8053) (w 0x543a98745007a 0xd400440298016 0x10b41a280ff03ae 0x4ec13481c70346)))) (q (q (q (w 0x8b201ac00b02d6 0xd418887450242 0x2c3a980290e4e 0x119c25c801e8053) (w 0xd60058036803f 0x7e405581170065 0x240e3803783ee 0xd409d81a3007b)) (q (w 0x155404b404182d6 0x34421c81890b7a 0xb44021875700fa 0x1cc40fe8443029a) (w 0x5c00985990e4a 0x1d3430884f90b8e 0x6430183bb0072 0x9a421287450aee))) (q (q (w 0x110422f840f100e 0x1764393810b002a 0x2c00387470052 0x5e00580408027) (w 0x5ac09d80350079 0x2c00981a30622 0x21243c58384806b 0x1a141f486cd023e)) (q (w 0x13e401383a30042 0x7641dd85cf0c02 0x15dc01c874d098a 0xf9c398801700a6) (w 0x1d1c00980350e8a 0x1e0058029000e 0x4e005834305f9 0x15941b2831b0b99)))))) (q (q (q (q (q (w 0xd7406b80e70666 0x324183807502fa 0x181c0f285cf09f2 0xd5200bc00b08ca) (w 0x2c18040218016 0xa600582fe804f 0xbea01ac00b0691 0x2c088403d8016)) (q (w 0x11600580fe8083 0xc52023c00b0225 0x2c18940498016 0x13e00583c28097) (w 0x1f22028c00b082d 0x2c17e40538016 0x176005841a80b3 0x1092030c00b068d))) (q (q (w 0x2c21440638016 0x1a6005842c80cb 0x10f2035c00b0865 0x2c18d406d8016) (w 0x1c6005844280df 0x112203ac00b0825 0x2c22c40798016 0x1f600580de80f7)) (q (w 0x11a203fc00b08bd 0x2c0bc40818016 0x3e005800e8107 0x25a042c00b0605) (w 0x2c06a40878016 0x23600584748113 0x1102008c00b0021 0x2c161408f8016)))) (q (q (q (w 0x25600584768127 0xdf204bc00b07cd 0x2c17440998016 0x27600580fa8137) (w 0x42a04fc00b0205 0x2c1a540a38016 0x2ae005810c8153 0x5aa026c00b0099)) (q (w 0x2c00a40ad8016 0x2c600581da802b 0x6ea00cc00b0031 0x2c09d40b38016) (w 0x2ee0058268816f 0xa2a05ec00b081d 0x2c13140bf8016 0x27c1a781068017))) (q (q (w 0x2ae05580088187 0x1c062c02b0ea5 0x346003874a8197 0x2ec03c809d0011) (w 0x3560d3873080f3 0x11940e3803700f2 0x2ec06980b7015a 0x7e201bc0d10196)) (q (w 0x1d140b4806103ba 0xdc05b80ad038e 0x1b5407e874a806f 0x6400380b50e36) (w 0x32c3a6860709f6 0xa2030c0370072 0x12f442480d3064e 0x12142e784f90192))))) (q (q (q (w 0x34c04f80d480f3 0x89c06182ec813f 0x5344d180330612 0x7d404f802900c6) (w 0x1e43a68737100e 0x641bf80370c06 0x1194000848500c2 0x6068872700fe)) (q (w 0x2019c9e901a9 0x1d12000c0370622 0x4030c727002a 0x3141e8874c80ff) (w 0x1fc003874b0e6e 0x1d1201bc0370072 0x2a405c40018002 0x7640f187310e4a))) (q (q (w 0x1d3407580790382 0x4401b807f03f6 0x6003874b0002 0x22003c4530099) (w 0x8a2008c08d00ea 0x11c004403780ea 0x2c40134045808a 0x42026c047004f)) (w 0x460ee81f700d2 0x1d605f89a30612 0x4e00080370025 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229),(2,2072705),(3,9335097457920511025297),(5,117108257103912),(6,16980386013),(7,140754468700334),(8,139102516469800),(9,846779545826861097),(10,1581209),(11,4612122918174482505753),(12,532513),(13,110510717607976),(14,108313439338637),(15,1878069770197393437),(16,12684992669),(19,9933201448),(20,1540244),(21,2072788),(22,139102448779328),(23,122416726320323178980188189),(24,7674638256168252833927),(25,5756068766865922080833),(26,12953559213),(28,1843241),(29,8560036935160617304104),(30,12617810068),(31,46733606510621),(32,14295474325),(34,14295408774),(35,14295408773),(36,20938293272),(37,20938489896),(38,14295277608),(39,16980123837),(40,120960776315033),(41,10268876884),(42,15638011944),(43,792723704102576168),(44,1540260),(45,84121834545192),(46,12685000861),(47,110510113611816),(48,524312),(49,1417364),(50,1135012672032702612),(51,84121834528808),(52,16980091054),(53,126037453139026699012972612),(54,1026939476592099475),(55,283754817158217746),(56,14295613597),(57,110511187370024),(58,1139527814384631848),(59,16980385985),(61,117108324352147),(62,140754468642973),(64,16979828889),(65,864796143493808276),(66,120960776315027),(67,120960574849177),(68,117111142793309),(69,38689205319396933142577169),(70,14295728275),(71,14295531673),(72,1697280620208058392580),(73,16980123825),(74,16980345025),(75,14295769245),(76,16980287645),(77,123709756711065),(78,10537312403),(79,5645374791624782659649),(80,87421711712403),(81,14295441557),(82,188029910892566),(83,1860057021157023806),(84,12953559197),(85,86321663197318),(88,11074052136),(89,11611185192),(90,210015110045727),(94,14295728281),(95,16979959848),(96,123708011577489),(98,1736828),(100,53332018462740),(102,33551012250551835888664620),(103,117111478493317),(113,562995038096203807),(117,1056865),(120,4722803382615196041238),(126,12987084341976450637856),(135,139103053717710),(140,3547423),(147,1860057021156933654),(152,1013420427614298152),(154,87421309042820),(160,16980123808),(164,4722803383716251172884),(165,576514084321878041),(167,316949525762822723192563646486),(177,1860069668091330625),(180,12953460776),(182,623979815212817127169307402387),(184,99135754586070623149301765),(185,1013416031648342176),(187,689119468102099005),(190,4612122919274463871008),(192,14966956190),(195,3449191),(199,549492487027695647),(220,11879686184),(229,11879456808),(235,11879702568),(238,11745419304),(240,96218475716648),(251,11208286248),(253,15101075615),(262,68010047252083025527226408),(263,792724804889280552),(266,4543794599349214674518097890803752),(274,1044931881714384936),(276,1026915284114505769),(280,4056838486151111861644931981639705),(282,8560194570494497988648),(284,91819019894824),(289,1612345847981924422),(292,1540341030031974425),(295,108504929688083999253274629),(304,1044931879701110824),(310,4095465449378181120030),(312,110513871708200),(316,9445746381770133455005),(317,114852675792889671651303469),(321,4612235510914549817373),(331,86441664311034065799340054),(334,108209708009452894366793734),(337,7969952819276588195880),(354,29017651170518961356374044),(365,633901471001066607665733009607),(371,57181181960214),(387,563003285909766176),(415,436893148682379286),(430,4612181467719021535264),(474,1540282754305089561),(479,10671546500),(484,537304667288223642762185523224),(496,1135037413527888044),(500,38689205319407380449198102),(510,4722803382063426936854),(516,126035128835749417312296977),(578,1015893),(617,1013428674085724296),(665,562995037760380953),(667,77681785940487368946647176),(778,869298093987987615),(780,218254266122244),(785,126035239624308497769332796),(802,2596457951153199314260952569421884),(805,3547421),(809,3252519),(812,216060075294796),(816,117108659953811),(817,217709678379084),(826,3252537),(829,1878068121400131634),(837,3547457),(885,3481959),(905,4611978785391737307167),(942,1720445434789085246),(945,110511187443849),(955,316950433490380778416003194912),(965,3383679),(968,1153027620096835743),(971,119307279958088),(980,38690127728671410354880544),(984,2941271),(1020,14631444681),(1027,10268893316),(1034,8412688192242478907524),(1039,3449175),(1041,3449161),(1067,1783494178157273166),(1076,12953534641),(1078,104464746012807),(1113,23576857594774246954082331),(1129,38689205319407381254504470),(1141,563000535318757407),(1142,316950432568012046782072881174),(1153,846779399948726307641601761284),(1160,4612068841440090988564),(1177,128108407095337),(1178,1139534415078695060),(1188,4612172460519766794272),(1196,454915244310183958),(1217,188021387501587),(1222,9445746397716005167305),(1233,12819202207),(1234,108209708009454543634235398),(1268,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677525 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xf201bc32700d5 0x23400480470162 0x11e04e80aa807b 0x188a035c3350c89) (w 0x12540284037806e 0xfb416d83f880a3 0x15403982a30ff2 0xbc33b40798002)) (q (w 0x1e5c05380490d9a 0x1d439b821506ce 0x2040058731100e 0x1d14393874b00a6) (w 0x3ac27c8753090a 0x20602a823480ff 0x2041b083c91029 0x13e40ee81d70612))) (q (q (w 0x20600080a30016 0xc84184807b0471 0x20413a80710106 0x2c05e8063100e) (w 0x1bc33d400b8146 0x31c367859d0b0e 0xd744a4817d11a6 0x119425e80c901fa)) (q (w 0x13e42a4800b0e96 0x1d4439385cf01d6 0x1fc00087450032 0x7741bd83088017) (w 0x1fe0fb886c80df 0x17c402f85ab0449 0x154034800f007a 0x17c2f2803c80d3)))) (q (q (q (w 0xacc11285b90b7a 0x20602a806903ae 0x7411881cb0061 0x11ec1dd85730012) (w 0x20424e874700da 0x2643a881390612 0x405f802b009a 0xcfc0788439095a)) (q (w 0x1cdc1098361023e 0x3ac27c80750612 0x2643a281e50272 0x120200ec02b0022) (w 0x6c022808507c6 0x1a40eb822500be 0x9414e403180aa 0x1af409b86550dd6))) (q (q (w 0x1b41dd8573005e 0xc424e8747014a 0xefc366851b095a 0x152400e811b02c6) (w 0x1d4409c80eb09f2 0x1cc4026874503ca 0x401580110132 0x222008c00b0ea6)) (q (w 0x89402f847d07c6 0x12b40eb81dd00aa 0x7424e847c803b 0xa41938307095a) (w 0x5a00ec04100e2 0x1cc400e874b097a 0x173c3a281e50506 0x13e400581390022))))) (q (q (q (q (w 0x21c003810e8017 0x2f404589330e4a 0x8c06780010e8e 0x6404780630452) (w 0x1d4c3a2872700a6 0x1214075800b09f2 0xc443a240078002 0x1d2c00580070023)) (q (w 0x8c0444007890a 0x5dc11483070006 0x14c00c808f00c6 0x1d14000846b0e4e) (w 0x2c00880070016 0x2843b184988007 0x7a40978151029a 0x63c14187370e62))) (q (q (w 0x1c9c23284bd013e 0xc442e784f90e96 0x2c00380030e8a 0xd8408f80f08007) (w 0x704256838f0e6e 0x50404a80930f22 0x1c9c3a9804f0c16 0x1e0758003002a)) (q (w 0xfa418b833b0199 0x23b43bb817d0f52 0x13e40ec84c507fa 0x54393400b8b9e) (w 0xc5c19d826c8023 0xc1c3d4817d023e 0x1cc40ec84c50016 0x173c0088751012e)))) (q (q (q (w 0xc1bf84f9000e 0x522003c00101d6 0x2e39889e903b2 0x5a443482d90025) (w 0x2c05481ed0c2a 0x443a5814b0e6e 0x5427c80eb000e 0x1ba001c74d0006)) (q (w 0x1340388661026a 0x2e0008750800f 0x814054817304f1 0x24d2008c1690c1e) (w 0x15cc3a34013808a 0x1cdc01f87310262 0x543a2800b0006 0x132c03540178e4e))) (q (q (w 0x4c0f08030803b 0x1d2009c609001e 0x1043984023877e 0xae19383350052) (w 0xbe0fb805f0075 0x24031816d00f5 0xc6026803d008a 0xa603f80470051)) (q (w 0x1740378027077d 0x9e03f8029008e 0x268c059802100b1 0x6044c64021804e) (w 0x1542df83e10b2e 0x9e000800308ba 0x9c401380350079 0x5a400181fb0c1e)))))) (q (q (q (q (q (w 0x2d40028752804f 0xd9c284878b024e 0xa612789a4800b 0x1c9c3a9800d00a1) (w 0x1c9c04d8078806b 0x14201dc0390922 0x124405180730a6e 0xd42ec803b0e4e)) (q (w 0x7439840358072 0x28c2498814803b 0xe402680350e4e 0x3400940018002) (w 0xefc01780308027 0x982017c04d000e 0xae4042820d0036 0x1cdc4758713095a))) (q (q (w 0x4c3a9802b005e 0xdfc01c80550922 0x242009c0030032 0x4640d281a902b6) (w 0x9244ac81710d82 0x47c3a385730776 0x47c1b380050d22 0x1cc439b82930a12)) (q (w 0x3403e8023001e 0x13400c800b0c12 0xc00080130072 0xee445982c4801b) (w 0x177c14b83b50b0a 0x1c1c13d8119103e 0x53c38e871908ce 0x14cc00288eb0e26)))) (q (q (q (w 0x142408f8367016a 0x2c2e780030a2a 0x90c48140058c06 0x1a4440f818702e2) (w 0x15cc3ae80a70e32 0x1862007c3bb0016 0x6e2b986530052 0x12e42668663001d)) (q (w 0x61405783de801f 0x1a2c32588230706 0x8e2f087110e1a 0x6c4d287b11305) (w 0x1c94011800f0ca6 0x34c10780570086 0x15cc1dd80b30372 0x1fc1b089a300ca))) (q (q (w 0x1cc4018802503ee 0x1439b8007077e 0x1d4c2e786030056 0x40098747001a) (w 0xe4005846b009a 0x600c837f0006 0x134c3a5803f0e6d 0x4c424b80730e62)) (q (w 0x1c9c00080030072 0xee442b8036800b 0x5c05a80e30e2e 0x180c00180390e6e) (w 0x1e232800b073a 0x16c00480a10039 0x4bc0fa814d00ce 0x19d4232809f000e))))) (q (q (q (w 0x180c3a380490e96 0x1c9c00280c50b9e 0x400180390016 0x14cc0108736800b) (w 0x1d2c24284650066 0xe400080050272 0x1dc3a940018006 0x403040058e8a)) (q (w 0x7c2048658800f 0x15cc12482e70d72 0x142408f87250a92 0x1cc439b80c10e8e) (w 0x7ec0b480270ce6 0x1c3a2804b0022 0xe400580050bb2 0x2442002c0010006))) (q (w 0x1843a5873713d2 0x5400881fb0e62 0x1401687450ea6 0x400180390a2a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h81 h91 h120 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2677525 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z816,(R u37 Z1910 37),(R u63 Z3267 63)⟩,⟨Z261,(R u85 Z1103 85),(R (R Z2168 u105 105) u122 122),Z3613⟩,⟨Z496,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u63 (R u43 Z2394 43) 63),Z3861⟩,⟨Z692,Z1609,(R (R Z2697 u115 115) u124 124),Z692⟩⟩,⟨⟨(R u65 Z70 65),Z901,(R u37 Z1970 37),Z3328⟩,⟨Z335,(R u21 Z1145 21),(R u37 Z2285 37),Z3666⟩,⟨(R u43 Z521 43),(R u85 Z1481 85),(R Z2461 u44 44),Z3897⟩,⟨Z741,Z1728,(R (R (R Z2858 u115 115) u117 117) u127 127),Z741⟩⟩,⟨⟨Z139,(R u91 Z967 91),Z2024,Z3439⟩,⟨Z403,Z1196,Z2343,Z3724⟩,⟨Z595,Z1530,Z2484,(R (R Z4047 u60 60) u124 124)⟩,⟨Z777,(R u51 (R u43 Z1782 43) 51),(R u57 Z2923 57),Z777⟩⟩,⟨⟨Z178,(R Z1036 u92 92),(R u120 Z2056 120),Z3546⟩,⟨Z471,(R u120 Z1228 120),Z2366,Z3780⟩,⟨Z630,Z1553,(R u51 Z2601 51),Z630⟩,⟨Z794,(R Z1844 u44 44),(R Z3181 u58 58),Z794⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z821,Z1931,(R u120 Z3304 120)⟩,⟨Z287,(R u85 Z1108 85),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3618⟩,⟨Z500,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u63 (R u43 Z2401 43) 63),Z3874⟩,⟨Z707,Z1640,(R (R Z2776 u53 53) u56 56),Z707⟩⟩,⟨⟨(R u1 Z99 1),Z923,(R u101 Z1987 101),Z3339⟩,⟨(R Z349 u69 69),(R u85 Z1159 85),(R u101 Z2311 101),Z3690⟩,⟨Z539,Z1501,Z2466,Z3940⟩,⟨Z749,Z1749,(R u120 Z2899 120),Z749⟩⟩,⟨⟨Z152,(R (R Z985 u81 81) u115 115),Z2042,Z3454⟩,⟨(R u1 Z411 1),Z1213,Z2347,Z3746⟩,⟨Z604,Z1537,(R u57 (R u51 Z2490 51) 57),Z4115⟩,⟨Z781,(R (R (R Z1815 u97 97) u107 107) u115 115),(R u57 Z2927 57),Z781⟩⟩,⟨⟨Z182,(R Z1041 u92 92),(R u57 (R u43 Z2080 43) 57),Z3563⟩,⟨Z475,Z1288,Z2372,Z3787⟩,⟨Z648,(R u63 Z1569 63),(R (R u51 Z2615 51) u59 59),Z648⟩,⟨Z804,Z1867,Z3204,Z804⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z825,(R u101 Z1936 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z305,Z1128,Z2260,Z3652⟩,⟨Z504,(R u28 Z1411 28),(R (R Z2429 u107 107) u127 127),Z3879⟩,⟨Z719,(R Z1655 u92 92),(R u120 Z2793 120),Z719⟩⟩,⟨⟨(R u65 Z115 65),Z927,(R u101 Z1998 101),Z3394⟩,⟨Z374,(R u85 Z1169 85),Z2332,Z3712⟩,⟨(R u91 Z546 91),Z1513,Z2473,(R (R Z3958 u60 60) u124 124)⟩,⟨Z760,Z1755,(R u120 Z2903 120),Z760⟩⟩,⟨⟨Z160,(R u28 Z994 28),Z2046,Z3467⟩,⟨(R (R Z455 u89 89) u105 105),(R u120 Z1218 120),Z2353,Z3760⟩,⟨(R Z614 u92 92),Z1541,(R Z2563 u58 58),(R (R Z4145 u60 60) u124 124)⟩,⟨Z786,Z1825,(R u57 Z3111 57),Z786⟩⟩,⟨⟨Z186,(R u85 Z1062 85),(R (R Z2140 u44 44) u58 58),Z3570⟩,⟨Z479,(R u28 Z1300 28),Z2382,Z3816⟩,⟨(R Z665 u69 69),Z1582,Z2647,(R Z665 u69 69)⟩,⟨Z808,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3209 u122 122) u125 125),Z808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z896,Z1958,Z3321⟩,⟨Z331,(R u21 Z1132 21),(R (R Z2270 u107 107) u124 124),Z3658⟩,⟨Z510,(R u21 Z1452 21),(R Z2457 u44 44),Z3883⟩,⟨Z724,Z1723,Z2806,Z724⟩⟩,⟨⟨(R u65 Z125 65),(R Z933 u81 81),Z2011,Z3412⟩,⟨Z399,Z1182,Z2339,Z3718⟩,⟨Z565,Z1519,Z2479,Z3979⟩,⟨Z773,(R u43 Z1770 43),(R u120 Z2908 120),Z773⟩⟩,⟨⟨Z174,Z1012,(R u120 Z2051 120),Z3519⟩,⟨Z465,(R u120 Z1223 120),Z2359,Z3764⟩,⟨Z618,Z1545,(R (R Z2588 u113 113) u122 122),Z618⟩,⟨Z790,(R Z1840 u44 44),Z3158,Z790⟩⟩,⟨⟨Z190,(R u21 Z1077 21),Z2161,Z3591⟩,⟨Z489,Z1331,(R u63 (R u43 Z2388 43) 63),Z3835⟩,⟨Z671,(R u91 Z1591 91),(R u120 Z2685 120),Z671⟩,⟨Z812,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 (R Z3234 u59 59) 63),Z812⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z817,(R u37 Z1911 37),(R u63 Z3268 63)⟩,⟨Z262,(R u85 Z1104 85),(R Z2169 u122 122),Z3614⟩,⟨Z497,(R u123 (R u91 Z1385 91) 123),(R u43 Z2395 43),Z3866⟩,⟨Z694,Z1630,Z2753,Z694⟩⟩,⟨⟨(R u65 Z71 65),Z903,(R u37 Z1974 37),Z3331⟩,⟨Z336,(R u85 Z1156 85),(R u37 Z2291 37),Z3668⟩,⟨(R u43 Z525 43),(R u85 Z1487 85),Z2462,Z3909⟩,⟨Z746,Z1729,(R u120 Z2886 120),Z746⟩⟩,⟨⟨Z141,Z968,Z2026,Z3447⟩,⟨Z404,Z1199,Z2344,Z3733⟩,⟨Z596,Z1532,Z2485,Z4068⟩,⟨Z778,(R u51 (R u43 Z1785 43) 51),(R u57 Z2924 57),Z778⟩⟩,⟨⟨Z179,(R Z1037 u92 92),(R u120 Z2057 120),Z3547⟩,⟨Z472,(R u57 Z1242 57),Z2367,Z3782⟩,⟨(R Z643 u5 5),(R u63 Z1557 63),(R u51 Z2604 51),(R Z643 u5 5)⟩,⟨Z795,Z1859,(R Z3183 u58 58),Z795⟩⟩⟩,⟨⟨⟨Z35,Z822,(R u101 Z1932 101),(R u120 Z3305 120)⟩,⟨Z288,(R u85 Z1109 85),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3619⟩,⟨Z501,(R u28 Z1405 28),(R u63 Z2402 63),Z3875⟩,⟨Z709,Z1646,(R (R Z2777 u53 53) u56 56),Z709⟩⟩,⟨⟨(R u1 Z100 1),Z924,(R u101 Z1988 101),Z3341⟩,⟨(R Z352 u69 69),(R u85 Z1166 85),(R (R Z2325 u105 105) u125 125),Z3707⟩,⟨(R u91 Z541 91),Z1507,Z2467,Z3944⟩,⟨Z752,Z1752,(R u120 Z2900 120),Z752⟩⟩,⟨⟨Z156,Z989,(R u120 Z2043 120),Z3458⟩,⟨Z429,(R u120 Z1215 120),Z2348,Z3756⟩,⟨Z606,Z1538,Z2541,(R (R Z4121 u60 60) u124 124)⟩,⟨Z783,(R (R (R Z1817 u97 97) u107 107) u115 115),(R u57 Z2928 57),Z783⟩⟩,⟨⟨Z183,(R u21 Z1046 21),Z2117,Z3564⟩,⟨Z476,(R u28 Z1290 28),Z2373,Z3789⟩,⟨Z650,(R u63 Z1573 63),(R (R u51 Z2616 51) u59 59),Z650⟩,⟨Z805,Z1868,(R (R Z3205 u122 122) u125 125),Z805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z826,(R u101 Z1937 101),Z3317⟩,⟨Z308,Z1129,Z2262,Z3653⟩,⟨Z505,(R (R u28 (R Z1416 u27 27) 28) u60 60),(R (R Z2434 u107 107) u127 127),Z3880⟩,⟨Z720,(R Z1657 u92 92),(R u120 Z2794 120),Z720⟩⟩,⟨⟨(R u65 Z116 65),Z929,(R u101 Z1999 101),Z3395⟩,⟨Z375,(R u85 Z1170 85),Z2333,Z3713⟩,⟨(R u91 Z550 91),Z1515,Z2474,Z3964⟩,⟨Z761,(R Z1761 u97 97),(R u120 Z2905 120),Z761⟩⟩,⟨⟨Z161,(R u28 Z1000 28),(R u120 Z2047 120),Z3501⟩,⟨Z459,Z1219,Z2354,Z3761⟩,⟨(R Z615 u92 92),Z1542,(R Z2565 u58 58),(R (R Z4165 u60 60) u124 124)⟩,⟨Z787,Z1831,(R u57 Z3112 57),Z787⟩⟩,⟨⟨Z187,(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3582⟩,⟨Z480,(R u28 Z1302 28),(R u43 Z2383 43),Z3823⟩,⟨(R Z666 u69 69),(R u91 Z1584 91),(R u51 Z2650 51),(R Z666 u69 69)⟩,⟨Z809,(R u101 Z1889 101),(R Z3210 u122 122),Z809⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z897,(R u37 Z1959 37),Z3322⟩,⟨Z332,(R u21 Z1133 21),(R (R Z2272 u107 107) u124 124),Z3661⟩,⟨Z512,(R u21 Z1458 21),(R Z2458 u44 44),Z3885⟩,⟨Z730,Z1724,(R u63 (R u51 Z2823 51) 63),Z730⟩⟩,⟨⟨(R u65 Z126 65),(R Z934 u81 81),Z2016,Z3424⟩,⟨Z400,Z1187,Z2340,Z3719⟩,⟨Z566,Z1520,Z2480,(R (R Z4031 u60 60) u124 124)⟩,⟨Z774,(R u51 (R u43 Z1773 43) 51),(R u120 Z2909 120),Z774⟩⟩,⟨⟨Z175,Z1021,Z2052,Z3521⟩,⟨Z466,(R u120 Z1224 120),Z2361,Z3775⟩,⟨Z619,Z1546,(R (R Z2589 u113 113) u122 122),Z619⟩,⟨Z791,Z1841,Z3172,Z791⟩⟩,⟨⟨Z247,(R u21 Z1078 21),(R (R Z2164 u105 105) u122 122),Z3593⟩,⟨Z491,(R (R Z1335 u89 89) u92 92),(R u43 Z2389 43),Z3837⟩,⟨Z678,(R u91 Z1596 91),(R u120 Z2686 120),Z678⟩,⟨Z813,(R u37 Z1907 37),(R u63 (R Z3236 u59 59) 63),Z813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z819,(R u37 Z1913 37),(R u63 Z3274 63)⟩,⟨Z284,(R u85 Z1106 85),(R u43 Z2188 43),Z3615⟩,⟨Z498,(R u123 (R u91 Z1386 91) 123),(R u63 (R u43 Z2399 43) 63),Z3868⟩,⟨Z697,Z1634,Z2770,Z697⟩⟩,⟨⟨Z88,Z920,(R u101 Z1985 101),Z3333⟩,⟨Z344,(R u85 Z1157 85),Z2299,Z3670⟩,⟨(R u43 Z530 43),(R (R Z1496 u89 89) u125 125),Z2464,(R (R Z3915 u60 60) u124 124)⟩,⟨Z747,Z1732,(R u120 Z2897 120),Z747⟩⟩,⟨⟨Z146,(R u91 Z970 91),Z2029,Z3449⟩,⟨Z405,(R Z1205 u56 56),Z2345,Z3735⟩,⟨Z598,Z1533,Z2486,(R (R Z4076 u60 60) u124 124)⟩,⟨Z779,Z1798,(R u57 Z2925 57),Z779⟩⟩,⟨⟨Z180,(R Z1039 u92 92),(R u57 (R u43 Z2067 43) 57),Z3557⟩,⟨Z473,(R u57 Z1245 57),Z2369,Z3784⟩,⟨Z645,(R u63 Z1562 63),(R u51 Z2606 51),Z645⟩,⟨Z796,Z1865,Z3199,Z796⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z823,(R u101 Z1933 101),Z3306⟩,⟨(R Z298 u69 69),(R u85 Z1110 85),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3620⟩,⟨Z502,(R u28 Z1406 28),Z2412,Z3876⟩,⟨Z717,(R Z1653 u92 92),(R u120 Z2790 120),Z717⟩⟩,⟨⟨(R u1 Z102 1),Z925,(R u101 Z1995 101),Z3388⟩,⟨Z353,(R u85 Z1167 85),Z2329,Z3708⟩,⟨Z543,Z1511,Z2468,Z3950⟩,⟨Z753,Z1753,(R u120 Z2901 120),Z753⟩⟩,⟨⟨Z158,(R u28 Z991 28),Z2044,Z3460⟩,⟨(R u65 Z434 65),Z1216,Z2349,Z3758⟩,⟨(R Z612 u92 92),Z1539,Z2553,(R (R Z4138 u60 60) u124 124)⟩,⟨Z784,Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z784⟩⟩,⟨⟨Z184,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2138 u44 44) u58 58),Z3566⟩,⟨Z477,Z1294,Z2374,Z3791⟩,⟨Z656,(R Z1574 u27 27),(R (R u51 Z2618 51) u59 59),Z656⟩,⟨Z806,Z1869,(R (R Z3206 u122 122) u125 125),Z806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z827,(R u101 Z1938 101),Z3318⟩,⟨Z309,(R u21 Z1130 21),Z2264,Z3654⟩,⟨Z506,(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2435,Z3881⟩,⟨Z722,(R Z1658 u92 92),Z2797,Z722⟩⟩,⟨⟨(R u65 Z117 65),(R Z930 u81 81),(R u101 Z2000 101),Z3399⟩,⟨Z378,(R u85 Z1171 85),Z2335,Z3715⟩,⟨(R u91 Z555 91),Z1516,Z2476,Z3972⟩,⟨Z771,(R Z1763 u97 97),(R u120 Z2906 120),Z771⟩⟩,⟨⟨Z172,(R u28 Z1006 28),Z2048,Z3505⟩,⟨Z460,(R u120 Z1221 120),Z2356,Z3762⟩,⟨(R Z616 u92 92),Z1543,Z2583,(R Z616 u92 92)⟩,⟨Z788,Z1837,(R u63 (R u57 Z3117 57) 63),Z788⟩⟩,⟨⟨Z188,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2142 u58 58),Z3583⟩,⟨Z486,Z1305,(R u63 Z2385 63),Z3830⟩,⟨(R Z668 u69 69),(R u91 Z1585 91),(R u51 Z2651 51),(R Z668 u69 69)⟩,⟨Z810,(R u101 Z1891 101),(R u63 Z3219 63),Z810⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z898,(R u37 Z1961 37),Z3325⟩,⟨Z333,(R u21 Z1142 21),(R (R Z2274 u107 107) u124 124),Z3663⟩,⟨(R u43 Z516 43),Z1470,Z2459,Z3886⟩,⟨Z735,Z1726,(R u63 (R u51 Z2824 51) 63),Z735⟩⟩,⟨⟨(R u65 Z129 65),Z936,Z2018,Z3432⟩,⟨Z401,Z1190,Z2341,Z3721⟩,⟨(R Z587 u44 44),Z1527,Z2481,Z4039⟩,⟨Z775,(R u43 Z1774 43),(R u120 Z2910 120),Z775⟩⟩,⟨⟨Z176,Z1027,(R u120 Z2054 120),Z3524⟩,⟨Z469,(R u120 Z1226 120),Z2362,Z3776⟩,⟨Z621,Z1547,(R Z2590 u113 113),Z621⟩,⟨Z792,(R Z1842 u44 44),(R Z3179 u58 58),Z792⟩⟩,⟨⟨Z258,(R u21 Z1080 21),(R (R Z2166 u105 105) u122 122),Z3608⟩,⟨Z492,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u63 Z2390 63),Z3840⟩,⟨Z681,(R Z1603 u127 127),Z2689,Z681⟩,⟨Z814,(R u37 Z1908 37),(R u63 (R Z3237 u59 59) 63),Z814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z820,(R u37 Z1914 37),Z3280⟩,⟨Z285,(R u85 Z1107 85),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3617⟩,⟨Z499,(R u123 (R u91 Z1387 91) 123),(R u43 Z2400 43),Z3873⟩,⟨Z705,Z1635,Z2771,Z705⟩⟩,⟨⟨(R u1 Z89 1),Z922,(R u101 Z1986 101),Z3337⟩,⟨Z346,(R u85 Z1158 85),(R u101 Z2304 101),Z3672⟩,⟨(R Z533 u27 27),Z1500,Z2465,(R (R Z3937 u60 60) u124 124)⟩,⟨Z748,(R Z1735 u33 33),(R u120 Z2898 120),Z748⟩⟩,⟨⟨Z150,(R u91 Z979 91),(R Z2034 u56 56),Z3451⟩,⟨(R u1 Z408 1),(R Z1206 u56 56),Z2346,Z3742⟩,⟨Z602,Z1536,Z2487,(R (R Z4111 u60 60) u124 124)⟩,⟨Z780,(R (R (R Z1812 u97 97) u107 107) u115 115),(R u57 Z2926 57),Z780⟩⟩,⟨⟨Z181,(R Z1040 u92 92),(R u57 (R u43 Z2076 43) 57),Z3560⟩,⟨Z474,(R (R Z1256 u17 17) u27 27),Z2371,Z3786⟩,⟨Z647,(R u63 Z1563 63),(R u51 Z2613 51),Z647⟩,⟨Z797,Z1866,Z3200,Z797⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z824,(R u101 Z1935 101),(R u120 Z3310 120)⟩,⟨Z300,(R u85 Z1111 85),(R (R u43 Z2196 43) u59 59),Z3632⟩,⟨Z503,(R u28 Z1408 28),Z2417,Z3878⟩,⟨Z718,(R Z1654 u92 92),(R u120 Z2792 120),Z718⟩⟩,⟨⟨(R u1 Z103 1),Z926,(R u101 Z1996 101),Z3393⟩,⟨Z369,(R u85 Z1168 85),Z2330,Z3710⟩,⟨(R u91 Z544 91),Z1512,Z2472,Z3952⟩,⟨Z755,Z1754,(R u120 Z2902 120),Z755⟩⟩,⟨⟨Z159,Z992,(R u120 Z2045 120),Z3463⟩,⟨(R u65 Z437 65),(R u120 Z1217 120),Z2351,Z3759⟩,⟨Z613,Z1540,(R Z2562 u58 58),Z4139⟩,⟨Z785,Z1819,(R u63 (R u57 Z3106 57) 63),Z785⟩⟩,⟨⟨Z185,(R u85 Z1060 85),(R Z2139 u44 44),Z3569⟩,⟨Z478,Z1296,Z2379,Z3811⟩,⟨Z657,(R u91 Z1580 91),(R (R u51 Z2619 51) u59 59),Z657⟩,⟨Z807,Z1870,(R (R Z3207 u122 122) u125 125),Z807⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z883,(R u101 Z1939 101),Z3319⟩,⟨(R Z323 u5 5),(R u21 Z1131 21),Z2267,Z3656⟩,⟨Z507,(R u21 Z1449 21),(R Z2456 u44 44),Z3882⟩,⟨Z723,Z1712,(R Z2804 u117 117),Z723⟩⟩,⟨⟨(R u65 Z118 65),(R Z932 u81 81),Z2009,Z3410⟩,⟨Z379,Z1180,Z2336,Z3716⟩,⟨(R Z560 u107 107),Z1518,Z2477,(R (R Z3978 u60 60) u124 124)⟩,⟨Z772,Z1765,(R u120 Z2907 120),Z772⟩⟩,⟨⟨Z173,(R u28 Z1007 28),(R u120 Z2049 120),Z3508⟩,⟨Z463,Z1222,Z2358,Z3763⟩,⟨(R Z617 u92 92),Z1544,Z2586,(R Z617 u92 92)⟩,⟨Z789,(R Z1839 u44 44),(R u63 (R u57 Z3118 57) 63),Z789⟩⟩,⟨⟨Z189,Z1076,(R (R Z2143 u44 44) u58 58),Z3586⟩,⟨Z488,(R Z1313 u58 58),(R u43 Z2387 43),Z3833⟩,⟨(R Z669 u69 69),Z1587,(R u51 Z2657 51),(R Z669 u69 69)⟩,⟨Z811,(R u101 Z1895 101),(R u63 (R Z3232 u59 59) 63),Z811⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z899,(R u37 Z1962 37),Z3327⟩,⟨Z334,(R u21 Z1144 21),Z2276,Z3665⟩,⟨(R u43 Z519 43),(R u85 Z1475 85),(R Z2460 u44 44),Z3896⟩,⟨Z738,Z1727,(R u120 Z2842 120),Z738⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z957 u17 17) u27 27),Z2022,Z3433⟩,⟨Z402,Z1193,Z2342,Z3722⟩,⟨Z592,Z1529,Z2482,Z4041⟩,⟨Z776,(R u51 Z1775 51),(R u120 Z2911 120),Z776⟩⟩,⟨⟨Z177,Z1031,Z2055,Z3545⟩,⟨Z470,(R u120 Z1227 120),Z2365,Z3778⟩,⟨Z622,Z1550,(R (R Z2591 u113 113) u122 122),Z622⟩,⟨Z793,(R Z1843 u44 44),(R Z3180 u58 58),Z793⟩⟩,⟨⟨Z259,(R u21 Z1082 21),(R (R Z2167 u105 105) u122 122),Z3611⟩,⟨Z495,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u63 Z2392 63),Z3854⟩,⟨Z683,Z1606,(R u120 Z2692 120),Z683⟩,⟨Z815,(R u37 Z1909 37),Z3264,Z815⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
