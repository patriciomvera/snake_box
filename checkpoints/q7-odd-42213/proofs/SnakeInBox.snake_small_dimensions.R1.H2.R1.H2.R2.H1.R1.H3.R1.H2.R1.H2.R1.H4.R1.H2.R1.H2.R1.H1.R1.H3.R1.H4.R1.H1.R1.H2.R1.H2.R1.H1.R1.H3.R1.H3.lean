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
private def s2704203 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 123709890896033) (lf 983107)) (node (lf 96217938927759) (lf 139101174472891) (lf 827477) (lf 96217938927759)) (node (lf 972865490711134356) (lf 7969930299079227113608) (lf 3318163) (lf 972865490711134356)) (node (lf 88521223381137) (lf 990910679573102740) (lf 105563719991326) (lf 88521223381137))) (node (node (lf 13221798021) (lf 35737416572945) (lf 1612349146718330918) (lf 15033172054)) (node (lf 84672462880915) (lf 1564735) (lf 1720444884026638398) (lf 84672462880915)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3391869) (lf 85837127663781805736280084)) (node (lf 99517145063557) (lf 68725987057749) (lf 1925155) (lf 99517145063557))) (node (node (lf 22541666230281) (lf 1482805) (lf 909419) (lf 15301853284)) (node (lf 99516071190661) (lf 141300197728417) (lf 3293443) (lf 99516071190661)) (node (lf 8191210140627843104918) (lf 14966972615) (lf 125353990062096) (lf 8191210140627843104918)) (node (lf 1384489) (lf 121510330736797) (lf 11275321384) (lf 1384489))) (node (node (lf 110512261243017) (lf 4362412057) (lf 17248919729) (lf 110512261243017)) (node (lf 10268893319) (lf 125908377182341) (lf 3309881) (lf 10268893319)) (node (lf 35736342732817) (lf 14027432137) (lf 10201530392) (lf 35736342732817)) (node (lf 1044931881915941000) (lf 122610177917086) (lf 109964048269376) (lf 1044931881915941000)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 9445746397716005191840) (lf 116561655005256)) (node (lf 113811198828687) (lf 106115557138605) (lf 2072701) (lf 113811198828687)) (node (lf 17044376608787) (lf 8560262142083443753096) (lf 3490145) (lf 17044376608787)) (node (lf 106113677861009) (lf 1540282755446259734) (lf 10603905054) (lf 106113677861009))) (node (node (lf 9597689991) (lf 106114751783057) (lf 57731273498697) (lf 16912449622)) (node (lf 15944596496389) (lf 106115691405471) (lf 70927023808609) (lf 15944596496389)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 3441023) (lf 6936696433977169445004)) (node (lf 125906229502117) (lf 68725718556701) (lf 105564391079976) (lf 125906229502117))) (node (node (lf 84122371432583) (lf 12617949332) (lf 16980484325) (lf 983147)) (node (lf 117108525670533) (lf 1153027620231053472) (lf 3293455) (lf 117108525670533)) (node (lf 1318945) (lf 8781650092566125265038) (lf 92369177608216) (lf 1318945)) (node (lf 7046832169) (lf 1826911) (lf 109963242962996) (lf 7046832169))) (node (node (lf 24740957921293) (lf 1405189057927249944) (lf 1153052362330144944) (lf 24740957921293)) (node (lf 1253401) (lf 47834058006599) (lf 3375433) (lf 1253401)) (node (lf 53328528744465) (lf 15101206729) (lf 92369446043676) (lf 53328528744465)) (node (lf 1532079) (lf 12987084341976450695200) (lf 125357211287616) (lf 1532079)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 1876069) (lf 138551887888456)) (node (lf 114910844690577) (lf 139101174472877) (lf 139104127525053) (lf 114910844690577)) (node (lf 102815008792731) (lf 1794253) (lf 3457383) (lf 102815008792731)) (node (lf 7084274890716363292816) (lf 123709622395033) (lf 138549069316126) (lf 7084274890716363292816))) (node (node (lf 11208351879) (lf 97318390276241) (lf 57731273269289) (lf 15033368672)) (node (lf 99516071190675) (lf 12819325087) (lf 70926620958785) (lf 99516071190675)) (node (lf 86441664369572614550765582) (lf 13758931085) (lf 86871082516496) (lf 86441664369572614550765582)) (node (lf 1026919682631049348) (lf 139103053766869) (lf 116559507521576) (lf 1026919682631049348))) (node (node (lf 110512261111943) (lf 1368215) (lf 9298226494919463764140) (lf 1032312)) (node (lf 7822122132367603810436) (lf 1613893) (lf 3375389) (lf 7822122132367603810436)) (node (lf 53328528793629) (lf 53331750395977) (lf 13087473688) (lf 53328528793629)) (node (lf 128104447402149) (lf 69825498701911) (lf 125356405981236) (lf 128104447402149))) (node (node (lf 918828892453707908) (lf 104466222637210) (lf 1153051262549885104) (lf 918828892453707908)) (node (lf 88520954929289) (lf 109964519030918) (lf 3342667) (lf 88520954929289)) (node (lf 88521357631633) (lf 8265082710607389065360) (lf 109961632350236) (lf 88521357631633)) (node (lf 11879686309) (lf 141302345490653) (lf 138551351017536) (lf 11879686309)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 129757943210148) (lf 15772319828)) (node (lf 7674638256168252850316) (lf 139100905971869) (lf 139104060407996) (lf 7674638256168252850316)) (node (lf 981871590655615122) (lf 1925327) (lf 3309941) (lf 981871590655615122)) (node (lf 319523) (lf 14832853147) (lf 12885426211) (lf 319523))) (node (node (lf 7305658333200028598407) (lf 11879686289) (lf 15638241449) (lf 15301697636)) (node (lf 117110136283283) (lf 96718788228421268288176160) (lf 17248821441) (lf 117110136283283)) (node (lf 122608365609119) (lf 14027448519) (lf 13087408144) (lf 122608365609119)) (node (lf 96218610196615) (lf 123709890928797) (lf 11275124776) (lf 96218610196615))) (node (node (lf 110512261111941) (lf 8120705077) (lf 131407344681134) (lf 110512261111941)) (node (lf 87421443301523) (lf 125908377215173) (lf 3309863) (lf 87421443301523)) (node (lf 53328528793617) (lf 14027448521) (lf 123155503644696) (lf 53328528793617)) (node (lf 792726454291169416) (lf 69825364418591) (lf 138550545711156) (lf 792726454291169416))) (node (node (lf 9961593105863934074886) (lf 68723839311901) (lf 991285) (lf 9961593105863934074886)) (node (lf 119307817394325) (lf 12101532526851584983048) (lf 3424599) (lf 119307817394325)) (node (lf 123705863954585) (lf 120960776315076) (lf 10469965852) (lf 123705863954585)) (node (lf 11611185293) (lf 123710025179297) (lf 1597526) (lf 11611185293))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 141302345474209) (lf 1597560)) (node (lf 113810124972175) (lf 103916399665309) (lf 827445) (lf 113810124972175)) (node (lf 972861642219094152) (lf 8560226109437932765320) (lf 3375457) (lf 972861642219094152)) (node (lf 106113677893785) (lf 188022797295686) (lf 13087522846) (lf 106113677893785))) (node (node (lf 1105927) (lf 106114751783081) (lf 1612345848116068390) (lf 15301640278)) (node (lf 1220629) (lf 69823350956063) (lf 2105473) (lf 1220629)) (node (lf 85837127663781805736230924) (lf 5436448781) (lf 3416479) (lf 85837127663781805736230924)) (node (lf 125906229469349) (lf 53332555767837) (lf 983075) (lf 125906229469349))) (node (node (lf 40133852274697) (lf 103915996881045) (lf 1941739) (lf 876646)) (node (lf 117108257235077) (lf 869299194305052832) (lf 3326211) (lf 117108257235077)) (node (lf 8191210140627843104910) (lf 16040714439) (lf 9664659472) (lf 8191210140627843104910)) (node (lf 3288670247) (lf 139103053717661) (lf 105565196386356) (lf 3288670247))) (node (node (lf 6198790635083801870468) (lf 8120705065) (lf 15906513073) (lf 6198790635083801870468)) (node (lf 10671546515) (lf 8412634141899923931268) (lf 3375425) (lf 10671546515)) (node (lf 53328528777233) (lf 15101206733) (lf 138548666662936) (lf 53328528777233)) (node (lf 10994736881380318609442) (lf 1843297) (lf 116561118134336) (lf 10994736881380318609442)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 9445746397716005126304) (lf 125357748158536)) (node (lf 927837190414786694) (lf 106115557138589) (lf 14020102025498287898684) (lf 927837190414786694)) (node (lf 32437673631771) (lf 12175328519692063703106) (lf 3514795) (lf 32437673631771)) (node (lf 123705863905425) (lf 123709622493385) (lf 123155906297886) (lf 123705863905425))) (node (node (lf 10134560903) (lf 12953460911) (lf 57731273498665) (lf 1032278)) (node (lf 29139004497941) (lf 12953575599) (lf 70927023808577) (lf 29139004497941)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 3506559) (lf 8117414157133615890572)) (node (lf 125906229436549) (lf 123709890978005) (lf 11274838056) (lf 125906229436549))) (node (node (lf 110510650499207) (lf 12148048020) (lf 16980484301) (lf 1925240)) (node (lf 117110136348821) (lf 1153027620096835744) (lf 3211543) (lf 117110136348821)) (node (lf 18144022470681) (lf 1712209) (lf 98966247473176) (lf 18144022470681)) (node (lf 89464347790445215167578120) (lf 53332690034775) (lf 116560312827956) (lf 89464347790445215167578120))) (node (node (lf 86321394720901) (lf 12819341499) (lf 1071986469257216176) (lf 86321394720901)) (node (lf 10330320810210796666888) (lf 56630687899719) (lf 3424585) (lf 10330320810210796666888)) (node (lf 53330676293657) (lf 123709085524113) (lf 98966515908636) (lf 53330676293657)) (node (lf 1925295) (lf 12987084341976450596896) (lf 12885737536) (lf 1925295)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 128108474179749) (lf 14227783764)) (node (lf 6493974569610265067656) (lf 139101174472861) (lf 140754468831452) (lf 6493974569610265067656)) (node (lf 120407194837147) (lf 1925325) (lf 3506535) (lf 120407194837147)) (node (lf 8264866511433774596240) (lf 123159866671304) (lf 10604232734) (lf 8264866511433774596240))) (node (node (lf 11208417415) (lf 11879686313) (lf 66527500738633) (lf 138553498501216)) (node (lf 117108257235091) (lf 12819226783) (lf 17249050849) (lf 117108257235091)) (node (lf 88521357615247) (lf 15906611405) (lf 92368640737296) (lf 88521357615247)) (node (lf 1368103) (lf 121510733455517) (lf 11274993704) (lf 1368103))) (node (node (lf 84122371432581) (lf 12752044182) (lf 1957999) (lf 16912466044)) (node (lf 1237015) (lf 55531042054213) (lf 3522845) (lf 1237015)) (node (lf 35736342749209) (lf 44535388905489) (lf 109961363914776) (lf 35736342749209)) (node (lf 97318121808009) (lf 53332690001951) (lf 12080431156) (lf 97318121808009))) (node (node (lf 1171471) (lf 1548349) (lf 1024121) (lf 1171471)) (node (lf 119307817394327) (lf 113263053914246) (lf 3375445) (lf 119307817394327)) (node (lf 123705863954589) (lf 1744981) (lf 116558702215196) (lf 123705863954589)) (node (lf 12685025453) (lf 123710025212065) (lf 12885934144) (lf 12685025453)))) (node (node (node (lf 13221601413) (lf 35737416622121) (lf 1062977070777794724) (lf 14228062292)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 1153060608667254972) (lf 7674638256168252850312)) (node (lf 981886983952629915) (lf 1794243) (lf 3252619) (lf 981886983952629915)) (node (lf 1351717) (lf 122060556427418) (lf 1597475) (lf 1351717))) (node (node (lf 1122313) (lf 12953460905) (lf 128108474212521) (lf 15772450916)) (node (lf 86321931657349) (lf 106115691421857) (lf 141304157438144) (lf 86321931657349)) (node (lf 87421577519247) (lf 14966989007) (lf 109960827043856) (lf 87421577519247)) (node (lf 11342766215) (lf 139103322218701) (lf 15771959336) (lf 11342766215))) (node (node (lf 92919001391241) (lf 3557105689) (lf 16040960233) (lf 92919001391241)) (node (lf 10268893331) (lf 117111478853765) (lf 3375401) (lf 10268893331)) (node (lf 53330676293663) (lf 15101206735) (lf 125354526933016) (lf 53330676293663)) (node (lf 1044931881915957412) (lf 123710025195679) (lf 12080627764) (lf 1044931881915957412))) (node (node (lf 87420906365063) (lf 68723570810909) (lf 1024101) (lf 87420906365063)) (node (lf 119307280490633) (lf 12101532530700077023240) (lf 3473751) (lf 119307280490633)) (node (lf 106113677910161) (lf 120960776315028) (lf 138548935098396) (lf 106113677910161)) (node (lf 15906218149) (lf 123709890961617) (lf 15033983072) (lf 15906218149))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 123709622460577) (lf 16912449603)) (node (lf 113811198713999) (lf 139100906021045) (lf 696373) (lf 113811198713999)) (node (lf 972865490711134344) (lf 8560262138234951729288) (lf 3408225) (lf 972865490711134344)) (node (lf 123705863938201) (lf 188022797295638) (lf 109961766567966) (lf 123705863938201))) (node (node (lf 2617368583) (lf 97318524493969) (lf 1908841) (lf 1925206)) (node (lf 15944596496403) (lf 69823216705567) (lf 70927023841377) (lf 15944596496403)) (node (lf 121508719730843) (lf 14027432133) (lf 3359103) (lf 121508719730843)) (node (lf 125905424130181) (lf 53332555702301) (lf 16912449571) (lf 125905424130181))) (node (node (lf 40134926016521) (lf 103366241058964) (lf 1958123) (lf 983142)) (node (lf 117110136316053) (lf 1153027620231151792) (lf 3350935) (lf 117110136316053)) (node (lf 8191210140627843072142) (lf 16040845519) (lf 138548129792016) (lf 8191210140627843072142)) (node (lf 2751782921) (lf 8265136760400524181660) (lf 12080144436) (lf 2751782921))) (node (node (lf 7379382255801213173892) (lf 8120705049) (lf 17248886993) (lf 7379382255801213173892)) (node (lf 10671546503) (lf 8412670172895966150788) (lf 3522881) (lf 10671546503)) (node (lf 53330676293661) (lf 123709085556881) (lf 10201579544) (lf 53330676293661)) (node (lf 1433773) (lf 12987084341976450695248) (lf 12885606464) (lf 1433773)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 9445746397715736690848) (lf 13422608456)) (node (lf 927837191354310790) (lf 139101174472885) (lf 141304224653501) (lf 927837191354310790)) (node (lf 50029859676187) (lf 1695949) (lf 3539297) (lf 50029859676187)) (node (lf 123708011454617) (lf 123709622493337) (lf 125354929586206) (lf 123708011454617))) (node (node (lf 11208302727) (lf 11879702673) (lf 66527500755017) (lf 125359358771296)) (node (lf 46731190542357) (lf 12953575583) (lf 70927023611969) (lf 46731190542357)) (node (lf 1302559) (lf 14832738501) (lf 3539327) (lf 1302559)) (node (lf 810742502202318980) (lf 139103322218715) (lf 13087604776) (lf 810742502202318980))) (node (node (lf 92919001325703) (lf 1564839) (lf 16980484269) (lf 16913358972)) (node (lf 117110136283269) (lf 1614019) (lf 3375385) (lf 117110136283269)) (node (lf 18144022470673) (lf 53331750412361) (lf 105563317338136) (lf 18144022470673)) (node (lf 97318121824421) (lf 69825498701915) (lf 12080300084) (lf 97318121824421))) (node (node (lf 95118293082253) (lf 12685107355) (lf 1153052362329948336) (lf 95118293082253)) (node (lf 88520954929301) (lf 113812943986823) (lf 3195211) (lf 88520954929301)) (node (lf 53330676293649) (lf 14027399313) (lf 105563585773596) (lf 53330676293649)) (node (lf 1925307) (lf 12987084341976316379168) (lf 15772155968) (lf 1925307)))) (node (node (node (lf 10000343173) (lf 16040452239) (lf 130307497435301) (lf 123159530176596)) (node (lf 7674566190327676371080) (lf 103915996946589) (lf 140754468831420) (lf 7674566190327676371080)) (node (lf 120407194820755) (lf 1695939) (lf 3211631) (lf 120407194820755)) (node (lf 8265006124671624773784) (lf 123159866572952) (lf 11274616867) (lf 8265006124671624773784))) (node (node (lf 13355901063) (lf 106114751766673) (lf 66527500509225) (lf 15033417824)) (node (lf 99516339626131) (lf 864796144299262110) (lf 17249050817) (lf 99516339626131)) (node (lf 105014166282395) (lf 14832738445) (lf 98965710602256) (lf 105014166282395)) (node (lf 10846892702916925472774) (lf 123709890928845) (lf 123156577386536) (lf 10846892702916925472774))) (node (node (lf 92919001325701) (lf 4362510377) (lf 13503584176538449985582) (lf 92919001325701)) (node (lf 47830836387863) (lf 55530236715013) (lf 3440927) (lf 47830836387863)) (node (lf 53328528793625) (lf 53331750363153) (lf 116558433779736) (lf 53328528793625)) (node (lf 128104984289445) (lf 69825498701903) (lf 15772057652) (lf 128104984289445))) (node (node (lf 17043571204103) (lf 35738221977629) (lf 991333) (lf 17043571204103)) (node (lf 119307280507017) (lf 1646665) (lf 3391829) (lf 119307280507017)) (node (lf 88521357598865) (lf 1531274456545656852) (lf 123155772080156) (lf 88521357598865)) (node (lf 15906250925) (lf 123710025179345) (lf 14227767363) (lf 15906250925)))) (node (node (node (lf 11074183301) (lf 35737416605737) (lf 127558718357668) (lf 138552693194836)) (node (lf 7674638256168252833928) (lf 7084401006900703232156) (lf 1720445434923434078) (lf 7674638256168252833928)) (node (lf 981886983818403986) (lf 1925339) (lf 3449251) (lf 981886983818403986)) (node (lf 99517413531813) (lf 1810525) (lf 14227767331) (lf 99517413531813))) (node (node (lf 40133852209159) (lf 11879653521) (lf 15638012073) (lf 15301804132)) (node (lf 99516339658901) (lf 106115691323553) (lf 3195139) (lf 99516339658901)) (node (lf 7010483411371519295630) (lf 16040730831) (lf 116557896908816) (lf 7010483411371519295630)) (node (lf 11745419399) (lf 139103322218653) (lf 11275272232) (lf 11745419399))) (node (node (lf 110511187435657) (lf 8120606761) (lf 15906709713) (lf 110511187435657)) (node (lf 87421443301511) (lf 125907571875973) (lf 3244331) (lf 87421443301511)) (node (lf 35736342732825) (lf 123709085573265) (lf 10201382936) (lf 35736342732825)) (node (lf 1044928033423917192) (lf 123710025097375) (lf 12885450816) (lf 1044928033423917192))) (node (node (lf 96216999387271) (lf 106115557187765) (lf 1024085) (lf 96216999387271)) (node (lf 119307817394313) (lf 119310502109321) (lf 3490135) (lf 119307817394313)) (node (lf 123705863954577) (lf 118761551593620) (lf 92369580261406) (lf 123705863954577)) (node (lf 12684992653) (lf 141302345474265) (lf 15301640259) (lf 12684992653))))) (node (node (node (node (lf 1597573) (lf 11879702671) (lf 9445746397716005191888) (lf 16913031292)) (node (lf 113810124955783) (lf 139100906021021) (lf 13724936103171109584948) (lf 113810124955783)) (node (lf 972865490711117960) (lf 8560262142083443769480) (lf 3440993) (lf 972865490711117960)) (node (lf 123708011454621) (lf 188022327394326) (lf 116558836432926) (lf 123708011454621))) (node (node (lf 4764917767) (lf 11879702697) (lf 66527500755045) (lf 983126)) (node (lf 46731190509587) (lf 12953575611) (lf 70927023841345) (lf 46731190509587)) (node (lf 103914654638229) (lf 14832771277) (lf 3383707) (lf 103914654638229)) (node (lf 99517413499013) (lf 68725987057693) (lf 98967321215016) (lf 99517413499013))) (node (node (lf 40134926082057) (lf 12617949348) (lf 1941613) (lf 16912449638)) (node (lf 99516339626117) (lf 1153027620231151776) (lf 3547567) (lf 99516339626117)) (node (lf 8191210140077751713934) (lf 16040714383) (lf 10200834072) (lf 8191210140077751713934)) (node (lf 3288670217) (lf 9298167940976811278492) (lf 13087703092) (lf 3288670217))) (node (node (lf 7379454313395251101828) (lf 8120508441) (lf 1153052362330144976) (lf 7379454313395251101828)) (node (lf 711652314142883974) (lf 1630279) (lf 3547567) (lf 711652314142883974)) (node (lf 35736342700049) (lf 14027432081) (lf 86871887822876) (lf 35736342700049)) (node (lf 1532077) (lf 12986944728738600452128) (lf 123158187999296) (lf 1532077)))) (node (node (node (lf 106662426886276) (lf 16040452263) (lf 9445746396616225063072) (lf 13422755912)) (node (lf 1187857) (lf 106115557073053) (lf 141304224522429) (lf 1187857)) (node (lf 87421711769747) (lf 1679555) (lf 3424615) (lf 87421711769747)) (node (lf 123708011454609) (lf 119311307448473) (lf 10604183582) (lf 123708011454609))) (node (node (lf 13355786375) (lf 106114751766697) (lf 66527500754985) (lf 15772418144)) (node (lf 46731190509573) (lf 106115691307167) (lf 70926889394241) (lf 46731190509573)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 85771570872336) (lf 86441664369572614550798358)) (node (lf 1026915284316102788) (lf 123709890977949) (lf 109962437656616) (lf 1026915284316102788))) (node (node (lf 110511187370119) (lf 1564823) (lf 139104127590573) (lf 16912449656)) (node (lf 6641530511650192507012) (lf 1630403) (lf 3522841) (lf 6641530511650192507012)) (node (lf 35736342749213) (lf 44535523123217) (lf 10201096216) (lf 35736342749213)) (node (lf 92919941079177) (lf 53332690001999) (lf 123157382692916) (lf 92919941079177))) (node (node (lf 112710479126669) (lf 12819325083) (lf 1153052362061512880) (lf 112710479126669)) (node (lf 119307280507029) (lf 113263121064130) (lf 3293515) (lf 119307280507029)) (node (lf 88521357631641) (lf 15101206673) (lf 13087506460) (lf 88521357631641)) (node (lf 128655344124076) (lf 123710025212121) (lf 12885884992) (lf 128655344124076)))) (node (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 129757943210180) (lf 125358553464916)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 140754468700348) (lf 7674638247921714299016)) (node (lf 837756402579759250) (lf 1794255) (lf 3482023) (lf 837756402579759250)) (node (lf 8265006124671624773776) (lf 14967087323) (lf 12080021539) (lf 8265006124671624773776))) (node (node (lf 13356032135) (lf 12953460909) (lf 15638241481) (lf 15301656676)) (node (lf 117108525670547) (lf 1581121) (lf 141304224555201) (lf 117108525670547)) (node (lf 88521357582479) (lf 1695823) (lf 105562780467216) (lf 88521357582479)) (node (lf 11745435815) (lf 139103322218709) (lf 125355600674856) (lf 11745435815))) (node (node (lf 110511187370117) (lf 4362510361) (lf 16040714415) (lf 110511187370117)) (node (lf 10256524826167014998022) (lf 117111747322053) (lf 3522847) (lf 10256524826167014998022)) (node (lf 35736342749201) (lf 123709085573321) (lf 10201251864) (lf 35736342749201)) (node (lf 128104447385737) (lf 69825498701855) (lf 12080578612) (lf 128104447385737))) (node (node (lf 25840603766799) (lf 68723839311925) (lf 991317) (lf 25840603766799)) (node (lf 88520954912905) (lf 57729796874249) (lf 3359063) (lf 88520954912905)) (node (lf 106113677910169) (lf 121510330671253) (lf 125354795368476) (lf 106113677910169)) (node (lf 12684992677) (lf 141302345490649) (lf 14228676692) (lf 12684992677)))) (node (node (node (lf 13221666949) (lf 35737416605713) (lf 1612349146718330950) (lf 14228111444)) (node (lf 10134659219) (lf 9298023808194401632412) (lf 1720445434923302974) (lf 10134659219)) (node (lf 1286173) (lf 1053962173398220994) (lf 3219847) (lf 1286173)) (node (lf 125905692598437) (lf 53332555816989) (lf 15301640227) (lf 125905692598437))) (node (node (lf 40133852209157) (lf 12953460881) (lf 128108407095464) (lf 138553766936676)) (node (lf 117108525703317) (lf 106115557105825) (lf 3227907) (lf 117108525703317)) (node (lf 8191075032088930599054) (lf 14027448463) (lf 123154966773776) (lf 8191075032088930599054)) (node (lf 95668787273862) (lf 139103053717709) (lf 138549740404776) (lf 95668787273862))) (node (node (lf 110512261177481) (lf 8120606745) (lf 17248919761) (lf 110512261177481)) (node (lf 10671562903) (lf 125908377247941) (lf 3309867) (lf 10671562903)) (node (lf 53328528777241) (lf 14027448465) (lf 15771828248) (lf 53328528777241)) (node (lf 1044931881915957384) (lf 123160269373646) (lf 13087801408) (lf 1044931881915957384))) (node (node (lf 113809185431687) (lf 106115557187741) (lf 1024053) (lf 113809185431687)) (node (lf 720660063086346376) (lf 8560262142083443769540) (lf 3539287) (lf 720660063086346376)) (node (lf 123708011454623) (lf 120960574849172) (lf 98966650126366) (lf 123708011454623)) (node (lf 1433647) (lf 123709890961569) (lf 1925315) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a32ac2eb0705 0x91232bc04900a6 0x196606381a7052a 0x196e0278057001d) (w 0x13da32ec28b0491 0x1986274865f8a4e 0xbac21882f90712 0x148629185208cc7)) (q (w 0xc7c038807f012d 0x112400f82e28ccb 0x199e249837906f6 0xc7a334c65f0999) (w 0x3a335c3dd07b6 0x1492336c0b10182 0xb6c1be466f8a4e 0x5e40824671819a))) (q (q (w 0xaa415781ee8ce7 0x183c1c7861a8553 0x183a33ac561055f 0x19de2b086310722) (w 0x13ca33cc0c506f5 0xe0c1ba84f70a4e 0x19ee293850289e7 0x12ac24f467d8a4a)) (q (w 0x144428b84fa8cff 0x13d629184f48d03 0x178a291c449082d 0x13da341c5e1071e) (w 0x1a161c1867b8cf6 0xde2284c50b0a11 0x18ec0f7468785ae 0x35a344c19d0346)))) (q (q (q (w 0x3142b940d78996 0x8bc0f744cb8ad6 0x15ae11d82ca845f 0x169a345c369081d) (w 0x1722346c5b1018a 0x186a304c609018a 0x187a347c5d7018a 0x13ba348c5db018a)) (q (w 0x78c18584df0a02 0x1a5605c82488d27 0xb1234bc0b9001d 0xa3424b46998476) (w 0x1a7601b81dc8d37 0xe234fc1bb04a5 0xa6424b46a18376 0x2f405f85ca8d47))) (q (q (w 0x180c00744cb8996 0x1a9e225849a8d4b 0x94a354c2990491 0x6342e146ab836e) (w 0xd5c18f46ad8b9e 0x137e26f81e28d5f 0xc7a358c3bd0d45 0x103c1a08397065a)) (q (w 0x8cc2384397881a 0x2f408346b3889a 0x160c00746b58306 0x38406d800e8b07) (w 0x10f411d81de8d6f 0x60c14982ca8d73 0x1a5e06686968d77 0xc2235ec2d90839))))) (q (q (q (q (w 0x3a35fc2d706c2 0x147427c46c1813e 0xe0c362c5290d87 0x141c28e84ea8d8f) (w 0x141e1f584eb85f6 0x426e851b097d 0xa1414b81ee897f 0x69e0d3824a89bb)) (q (w 0x7ba28dc3d10705 0x127a143c2870536 0xa8c1eb83eb0cfa 0x130e26284c28537) (w 0x922262c50b09f9 0x1a141f440b5816a 0x11bc0fa846689fb 0x19f633d83e88a17))) (q (q (w 0x142e233850b08a1 0xb12263c4c7099d 0x1142267c20b0406 0xca6234846f0652) (w 0x78a088c1110281 0x6a41234141897e 0x114613e81ee83c7 0xa0e14a828303dd)) (q (w 0x92214ac4490831 0x7dc12444bf803a 0x4ae035812a8d0b 0xfa2364c3a307d1) (w 0x19f428d46cb82be 0xb8420e467d87a2 0x1b3e13085ee8d9b 0x1b461c4867b07d5)))) (q (q (q (w 0x1702369c2390131 0x28236ac5b307a2 0x1b6605b86d7821e 0x136a36dc0530129) (w 0x16c04d44db8a4e 0x1b6e03586da8dbb 0x1142045c20d0115 0x7dc14f46df8512)) (q (w 0x1b7611e86dc8dc3 0x1b8e1ec82a3093d 0x69e12481a708a1 0x114617583d90711) (w 0xb2416382290dbd 0x7d60fa84948dcb 0x19a6228866901d5 0x3aa373c22b0591))) (q (q (w 0x149c1be84cd0146 0x114433184f705a2 0x11c06a814b07b2 0x47404481428dd3) (w 0xed41d583ef063e 0x7a4145837d06fe 0x92c0d382490042 0x50e007817f0d2e)) (q (w 0xa340d3c47d0c9d 0x12fe25f82468dd7 0x12fa376c0810135 0x3c0a1861b0dd6) (w 0xab412980e301ca 0xb1a377c6030c96 0x3440c386f18972 0x92425f809f0de7)))))) (q (q (q (q (q (w 0x120431e46f584a6 0x7bc12381a90def 0x1bac37a82a70556 0x17bc32580e906e6) (w 0x150c1b580968deb 0x11c02080730c1e 0x135407581310076 0x13e4293851d099a)) (q (w 0xda4236436b89ee 0x13e61b5838489ab 0x135237cc3d901aa 0x1a4a26ac4530972) (w 0x1be2349c10b021a 0x7bc32881f103f2 0x192c15082a70556 0x15e40a580a3048e))) (q (q (w 0x96c2eb82490196 0x12e416246f984ce 0xed41d586ae8df7 0xe2c16c83790602) (w 0x183c02386688d5f 0x1bec0f881af0d5e 0x1be4129802b0ca2 0x1a5c06685790296)) (q (w 0x91c12480a30196 0x1914301864b0382 0x175c377858f01aa 0xd2237ec26704b6) (w 0xc7c16482070412 0xeac1fe83ef07fe 0x28c1a5837f076a 0x133427480eb05f6)))) (q (q (q (w 0x198c27b82d10a4e 0x10c417584510dd2 0xf640a580d5008e 0xac34b837c840f) (w 0x8261c586af05b2 0x193c1dac47b0c79 0x81c307820904ce 0x15e415582530ca2)) (q (w 0x1bf4146828b0dbe 0x1bbc2c786f50c36 0x19142f786030c96 0x189c133825b0bae) (w 0x79c15a43ef84ce 0xc07343fd83ca 0x99c31343ff800a 0xab437c858e8cc7))) (q (q (w 0x96c2eb820b0dbe 0x69a37cc2670c96 0x52416586fd896e 0x28c37c861b09f2) (w 0x91c12481f903e2 0x19440f780d507b2 0xab415386df0b1e 0x175c32582a10416)) (q (w 0xdea27cc26704b6 0x183a37cc3f707e2 0xdf42c7838b040e 0x192c00280210286) (w 0x92414585790496 0xdea0a1c6030d2e 0x81c1d5860f0716 0x180c325858f0236))))) (q (q (q (q (w 0x51237fc57903d2 0x1bfc0bf82c90df2 0xa2c0a186a50142 0x1a5c101820d0492) (w 0x191430181c1037e 0x6bc16f83788287 0x7c41fb83f10cd6 0x5fc16382c3028a)) (q (w 0x72c26d84f68587 0x183c023843108a2 0x1bec0f881af0d5e 0x66c161858f01aa) (w 0xc40de86df048e 0x7040a18003005a 0x1914301864b0366 0x1b7c37982488337))) (q (q (w 0x72e0048003037a 0x1bac2f786fd099d 0x186c0e582c3837e 0x13e412886510336) (w 0x70432585ef0bae 0xfbc133825b01d2 0x193436f419b8cc6 0xa3c0f741cb851a)) (q (w 0x8dc0f7427f84fe 0x79c0d78246851f 0xfbe133865083cf 0x91c04f801d0d49) (w 0x12e426743f18492 0x133e16c837c87ef 0xc2226dc6970716 0xdc16144f986d2)))) (q (q (q (w 0x1282161c1c10dea 0x1286287851d0a52 0x18f426a842b083e 0x91c0d481fb03e2) (w 0xaac1ec81ef0dbe 0x94c2c782a1054e 0x186a287c64b0dde 0xb3c34b82c38586)) (q (w 0xdf401081ae8a3b 0x136e125838b09b6 0x6fc0f2851d0586 0xb9c0e0850f006e) (w 0xdaa161c645059e 0x7e40f885790296 0x92412380a30196 0xf6422881ef0dbe))) (q (q (w 0xa8415382ab01aa 0x1bd4129858f0c36 0x183c17880370dde 0x191432582cf0586) (w 0x136c30d42c38c4e 0x1bd4178851d0512 0xb0c128803507e2 0xfbc16782670382)) (q (w 0x99c12d85d70336 0xb0e33082f88337 0x66e133819b0bdd 0x30408380170495) (w 0xb2c155827e87df 0x8ac36f43f18592 0x144628b85108a1f 0x50228bc35b0819))))))) (q (q (q (q (q (q (w 0x42c084807500ee 0x1d60a6812f0262 0x92c124826b0dc1 0x404058865680ef) (w 0x85a085c18b020a 0xaac14741418102 0xa3e16382cb054e 0xa3428ec4730ac5)) (q (w 0x19862b0825d0a96 0x125c0c383b701a1 0x11cc2b184b7058e 0x94c25f8249013e) (w 0x9742a582ab07ee 0xedc1de80d0830f 0xc00484b7092e 0xfde15381ee877b))) (q (q (w 0x9241dec3bd0a39 0xb2a331c25d0a96 0x1b04124466b8972 0x156a357c253097e) (w 0x91c0d486c188ea 0x198c35782a703de 0x9742a5855f0aa2 0x5c1224663830e)) (q (w 0xef40df46af802a 0x19840c386630492 0x15342b0825d0a96 0x1bc20c3c19b0382) (w 0x11cc325419b831a 0x198636f81cb077b 0x63425c82c90406 0x11dc30e419b8336)))) (q (q (q (w 0x19ae0f8866a8cc7 0x1932370c4490929 0x7c40f78443092a 0x1bc60e582470596) (w 0x91a0cdc24d0335 0x19ae0f786df0cd6 0x1bc2379c4730c51 0xaac153818d0972)) (q (w 0x192c33546f188e6 0x1bc4335c2ab054e 0x11cc31f46f9831a 0x1adc23986068dfb) (w 0x94c23a86fd0356 0x1bf40d3861a8dfb 0x3bc124824b051a 0x66c1c686f904a6))) (q (q (w 0x1bf6062837c8df3 0xb3437e84770bed 0xfbc37882530d6e 0x130c00046f1831a) (w 0x48c03486928987 0x1ada034c14d0242 0x1a4e080814d87de 0x414016866b04a5)) (q (w 0x634060866d0d6e 0x180c0c686930c06 0x66c378466b8df2 0x41a0cdc6f90cd6) (w 0x38406d866d0cae 0xaac36f46578216 0x1932335c2cb0592 0x2040a2469388e6))))) (q (q (q (q (w 0x149437186268de3 0xa8c15c84e30a4e 0x14962c785ef094e 0x9e40bc81490ca2) (w 0x66c2f781850af2 0x1be600b81ae84f3 0x53237fc1ab0495 0x11f4347414d8c06)) (q (w 0x9e4120814d0202 0x9e61db837a829b 0x9e431e84810c35 0x180c07686b70dfe) (w 0xbc01483488e03 0xc7c0508457001e 0xeb420083f30236 0xfce22484930776))) (q (q (w 0x40c1258017035e 0x1c0e0f7818502f2 0x1124249840108d9 0x94c10282130dee) (w 0x1c0c336868f037a 0xa5c14281ef0e02 0x180c32582410382 0x1252200c14d0c9e)) (q (w 0x1b840d74701889a 0x1c1e12387010e0b 0x100412480c10382 0x1a2200c14d0c9e) (w 0xd4c1a7840f073a 0x134427482fb0696 0xf641c184f70a4e 0x7bc0ff82b30b1e)))) (q (q (q (w 0x19241398297050a 0x1c1c2d186010c96 0x191431382eb0862 0xb430782530ca2) (w 0xec2a185790cb6 0x28c05e80b10cda 0x1adc08081050216 0x534327840107de)) (q (w 0x195a034c6030382 0x1a411085430316 0x1a60cd85ef0c06 0x1bfc0a6c4750bd1) (w 0x177c070866d0d6e 0xd3e03482630336 0x94c1358703053d 0xfcc0f74353805a))) (q (q (w 0x5e42f685df050a 0x40c00b81af030a 0x92412581f70382 0xa7c13680a087e7) (w 0x92c0fb818507e6 0xd4c00743f38492 0x9240fb801707e6 0x17b40e081030496)) (q (w 0x178a0fbc1850bbe 0xfce062835388ee 0x66c131834f03ee 0x1a1412541f780d2) (w 0x7dc1f981008803 0x66c0348263069e 0xfbc201837a80d3 0x11cc25985f083ef)))))) (q (q (q (q (q (w 0x1bfc37b434f8bde 0x38433683ef8d6e 0x19b40fb43f38c06 0x7dc1f9861a83ef) (w 0x7de30180e10d6e 0x9cc29284b30c9d 0x4040bc81490492 0x12cc0d343f38ca2)) (q (w 0x8841f982410d1e 0x180c0fb810b0a86 0x66c1a78263069e 0x100c083406980d2) (w 0x7de27384e48217 0xd4a110c20304a5 0x66c03485ef071a 0xfce2598496869f))) (q (q (w 0xfba201c2eb0845 0x3fa077c60301de 0x10fc00b846f080a 0x11b21f7c391035e) (w 0x11241fdc49307f6 0x83c10183ef87de 0x81410983ee880b 0x1374259840504a6)) (q (w 0x704200824b0492 0x186c327864b01de 0x124423643ef871a 0xbbc19c83410816) (w 0x84410282130072 0x12cc26e81bd04a6 0x3ec33684b30e0e 0x3bc1f780f90182)))) (q (q (q (w 0x192c1c881c10c9e 0x3be1c6861b0c06 0xf6437186c50709 0x11f407740f9894e) (w 0xe341a782630c36 0x7ec24a406980d2 0xb1415382ab03de 0x86425b828d048e)) (q (w 0x86437d40ef8abe 0x1534077851c81f7 0x3be034818704ce 0xb640d7434f8bde) (w 0xed21f7c24b06fa 0xfbc34b80350412 0x1bac30d86e90c1e 0x1bbc2c783ff0c8a))) (q (q (w 0x180c327857904a2 0xa24145828d0c96 0xd3c31381c10ac2 0xbc2104c06901de) (w 0xe2c3078207006a 0x163c32286eb0c36 0x15e430182510dde 0x192c36f82ab0516)) (q (w 0x1a42b082090c4e 0x1082103c34f01de 0x3ea104c4d50942 0x1a40c38207049e) (w 0x81e0778651069e 0x11f430d869709b5 0x11f430d424f8c06 0x189c12782f10286))))) (q (q (q (q (w 0x193c1558253037a 0x70414682890dbe 0x50e301864b0ac2 0x824307836b08a1) (w 0x186c06585790296 0x7ec37a80d507b2 0x191431380a303f2 0x7bc1268249048e)) (q (w 0xab415382ab0b1e 0x8640a180fb0542 0xd3c328864b0ac2 0x61c0e181c9040e) (w 0x1582077c0ef00d2 0x3bc13180fb84c2 0xaac373406980d2 0x3be148828103de))) (q (q (w 0xf8c35685c3096e 0x1a412e85d504c6 0x52e23985d88287 0x50e034825d0286) (w 0x61e148828103dd 0xf8c356828f0b85 0x1a412e85d504c6 0x98c2e184b90286)) (q (w 0xb220a1c06904ba 0x19120e1c2ab0442 0x11fc32741c985d6 0x17bc3258187040f) (w 0x82603485d704aa 0x175a0e4c1c90705 0x1a40a18221890a 0x93e00c837c849b)))) (q (q (q (w 0x186a1a7c0c3020e 0x180c35b834f049a 0x175c12a85ef031a 0xa3a126c14300d2) (w 0x9340e182090c96 0x175c12a85ef031a 0x17bc25c814300d2 0x50c03485d704aa)) (q (w 0x82615682528387 0xe34126c4850c35 0x50c03485d70386 0x70e27384d68287) (w 0xd3e2a582670bad 0x96e12e825b0ac1 0x1a40a1834f869e 0xe341db867880d3))) (q (q (w 0x19ac287828e8287 0x1016146824886d7 0x1162045c0310115 0xb3c1794421888a) (w 0xbbe16782ee85e7 0xb8a172c2cd05c9 0xb3c17842e3859a 0x116605e865c85e3)) (q (w 0x11520ccc1990369 0x60436d41b58882 0x100e214840288ab 0x7d2228c0d508a1) (w 0xb341cb41f5852e 0x128618d8666872f 0x199214dc4ad0535 0x130400044d18016)))))))) (q (q (q (q (q (q (q (w 0x625e80008983 0xc2a25ec4ed0615 0x13c418544d589de 0x121e28c84868617) (w 0x2269c4e709a5 0x147c25e40018a3e 0x132628084c8897b 0x1352260c5010981)) (q (w 0x17fc00744d58a02 0xc5618a800e89af 0x3a166c2cd001d 0xb3c00744db8b36) (w 0xc3e187800e859f 0x3a18dc31b001d 0x17dc00744e58b5a 0x13b62ef800e89cf))) (q (q (w 0x3a277c607001d 0x154400744f18bf2 0x14062fd800e89ef 0x3a287c5c7001d) (w 0x15bc00745198a72 0x36006831e801f 0xc7a003c007063d 0xc44250400b8016)) (q (w 0xa6e0ad829a863f 0xc22250c00309a1 0x13461b4843705b2 0x147e12584010df1) (w 0x1c005800d0d49 0x36c16645258c96 0x36c352452781c2 0x68c125453981c2)))) (q (q (q (w 0xda421e83068aa3 0x172417585d28adf 0x16b60d0824a8b37 0x171e23984750c7d) (w 0x177e23a84790ba1 0x17de07080db09c9 0xb1c114823507ed 0xaac16443f78596)) (q (w 0xfdc0c382290bf3 0x814108809287ef 0x79c00e82468127 0x8a40f741e78492) (w 0x192c2a18235846a 0xe7c1e683e88bf7 0xcc619880708bff 0xdea301c2ed0601))) (q (q (w 0x1a1a303c3c30196 0x2942604657877e 0x2c00684ec814b 0xa9424f465b800e) (w 0x5061598140854b 0x17ca32ec28d048d 0xb32332c653096a 0x11340d746678042)) (q (w 0x19b606684ee8cd7 0xf1a32dc5ed0cb5 0x262342c37d065a 0x1a5e041868786be) (w 0x86e10d821d09bd 0x34003800b09e1 0xaac162421d8c4a 0x189615682c489bf))))) (q (q (q (q (w 0xfba046c08d012d 0x1ab633880b90802 0xbe2275c4eb07d9 0x32c12442d585aa) (w 0x1492362c28b0d6f 0xb8a36dc35906c2 0x1b9e1bd837d065a 0x1352374c0050172)) (q (w 0xfa21e6c3d5079a 0x8ac0f743d5874e 0x8fc1654237846e 0x1bbe05c837c8dd7) (w 0x1bd611680810131 0x1be606582830491 0x125425f866b048d 0x1bee28a81b48cd7))) (q (q (w 0x1c0e04d80130131 0x1c2383c0bd0d51 0x4e04c809b0026 0x1b22384c6e10cd5) (w 0xd0417946c982ca 0x15c06081068e17 0x1c3e23985bc8e1b 0x124a388c4770b61)) (q (w 0x1c5622487138966 0x16c62d884770b79 0x112424947178286 0x3be077828e8e33) (w 0x9642d4818d096e 0x16ec38b85a70b7a 0x1c3e38785be851f 0x11cc2df428f851e)))) (q (q (q (w 0x1c6e33d83848e2f 0xbac27e471d87d2 0x6f60de82528e3f 0x3ba390c4790b79) (w 0x14c08340ef896a 0x17de37f85f68e47 0x36406e805309c9 0x1c960ba8101020e)) (q (w 0x5d4393c0dd0209 0x2c427247298092 0x14cc39487250182 0x13960a881630afa) (w 0x16cc36a871f0b71 0x16a42d785bd0962 0xa3401083ef09ca 0x92c200839d0ad2))) (q (q (w 0x1bf433c86070492 0x16c4062828f0b6a 0x9221f7c7210b4e 0xac08344e5818a) (w 0xfbc38745338202 0x15a60d5841c87df 0x1c422bec401035d 0x16c61f785bd071e)) (q (w 0x1012227c44f0931 0x16f423c85a70d1a 0xe4c23985bf06e6 0xa3c1f785b10b7a) (w 0xa3c1b983928c0f 0x94a1f7c5b107de 0x16dc0d982a10bee 0x14ac23a84230cfe)))))) (q (q (q (q (q (w 0x195427d84c50a22 0x16e42e0842d05d6 0x9642d3868d0daa 0xa3c2da83ef0b7a) (w 0x181c2d485b10b5e 0x9942de428f8b66 0x11b21f7c28f0a92 0xbac1c445af8696)) (q (w 0x97c38485a68b63 0x16a425a828f0a92 0x16ce2de871707de 0x169c2d9828d0e2d) (w 0xa3c2a485bd04be 0x107a147c3ef0b52 0xde21f7c3890d02 0x169e1c5854985b2))) (q (q (w 0xfda2d4c3b70935 0x7c1bd43f7831e 0x12b436445b386f2 0x8540a245b987a2) (w 0x17de1c68678842b 0x32606482db0701 0x4660c181770231 0x402303c0610205)) (q (w 0x16c07f468d831a 0x1a141bd46c982ea 0x1b5602681de8d0b 0x11c22fac4770be9) (w 0xcf423447098476 0x11a2388c4710e1f 0x70421f471788ae 0x1c9605885508e43)))) (q (q (q (w 0x412394c0b3099d 0x1712395c0e1009e 0xedc1bc472d88f2 0x1cc6062824a8e5f) (w 0x6600c801f0205 0x1cc2399c4730c01 0x17f42d587358346 0x96423a82630b8a)) (q (w 0x171606284048b57 0x18142d585dd0e5a 0x18042fa86010e66 0x177603081048b57) (w 0x139a2fac18501fd 0x18640058007001a 0x2c406084e68bfb 0x1cb60d182468c0b))) (q (q (w 0xbca117c223045d 0xbfc1848343005e 0x7c1bb82e48e67 0x108c1008198803f) (w 0x56c2984377883e 0xa1c24c473782da 0x1cee05c80a08e73 0xac426e844f03dd)) (q (w 0x9bc08e444f8566 0x1cf625883e884df 0x41a09fc26f027d 0xfaa137c061071e) (w 0xe4a0acc35502b2 0x17607f810100ba 0xbac20186810711 0x1a0606086fe8727))))) (q (q (q (q (w 0x16b239fc1f303b1 0x11cc2d14741819a 0x1d1613285988e87 0x167a3a3c2630b31) (w 0x168c21c859f88ea 0x1d2e23b85a28e93 0x1d2c2ce85c50e8d 0x16543a185a50b46)) (q (w 0x165413385470e92 0x16b23a1c5a30e92 0x15442cf47478182 0x31423b859c8e93) (w 0x168c3a485a30b3b 0x68400a81dc8e97 0x99411d85988e9b 0x1d3426d802b03be))) (q (q (w 0x151c3a1809f04a2 0x167a128c5a30e96 0x1aaa26dc5a30346 0x136c12386df0556) (w 0x168c3a282510b42 0x168c3a4874b0a8e 0x101423985a484a3 0xe3c33844db8b46)) (q (w 0x151c2ce84da8b3f 0x1654131859904ce 0x1272128c5a304a2 0x9f4396449d87a2) (w 0x38402680fe89b7 0x165616c837e8a8f 0x1bb22ccc3910d15 0xcec2074225844a)))) (q (q (q (w 0xda41c5840e8b3b 0x16961d883788b43 0x168a338c38f0cad 0x946128859708f2) (w 0x11a4238833d0841 0x112c1b184708b2f 0x153e2d5854e8b47 0x181200fc32d003d)) (q (w 0xe3c394432d818a 0x13461c584d08b57 0x9e218fc3b1063d 0x129424e46058716) (w 0xfde25b83f6893b 0x1a92345c263051d 0x1972376c5bd00a2 0x2a40524729833a))) (q (q (w 0xf0c35140a584a2 0x113411c84708153 0x107e175841e8d47 0x1d0e13385c50ab5) (w 0x126e22682970935 0x1d161b4838b080d 0x1d2602681bb03b9 0x4721c3c2eb070d)) (q (w 0x4760a2814702de 0x1cc2391c0c10e45 0x41a2bec0c50afa 0xdfa3a5c38d031a) (w 0xc6c166874f878e 0xb8c1bf4751861e 0xf5c1e9862a8ea7 0x16241e885928eab))))))) (q (q (q (q (q (q (w 0x36c3a845938eaa 0x1d04145828d01c2 0xb8c3a74755818a 0x314189831d0e9f) (w 0x1d5e145828d071e 0xa343a881b904a5 0x1d043ab86df0516 0x1d5407f82bb0e6a)) (q (w 0xe643a94759818a 0x1d6e39d811b0622 0x31407f81770eb2 0xa2c13e838f0e82) (w 0x1d423acc7350eaa 0xf7c10a475d818a 0xccc193821588d6 0xc9410a4333861a))) (q (q (w 0xc34199837f065e 0x1d6c08a82a90e9e 0x75c026875d0e76 0x1b7c117875901fa) (w 0x1d5439a87310eae 0xa24146827d0516 0x3f61c78741018a 0x92210ac67b0711)) (q (w 0x94a07ec0c501fa 0xaac0db80f381e6 0x1340708102864b 0x1d72197c0fd018a) (w 0xa2c14687410daa 0xafc0e981068667 0xccc03086e88cf7 0x3f433d81a303be)))) (q (q (q (w 0x83c1944333818a 0xb04342831d03de 0x6740d1828d04fa 0x41c35a81d1039a) (w 0x3f40628731039e 0x1ba20e6c0c50492 0x75c19787510d72 0x1394146828b0666)) (q (w 0x3f439881a3039a 0x102207ec0c50e82 0xd7400341cd8b3a 0xc841f441cf86ca) (w 0x94403a41d787d6 0x6128800080eb 0x1302107c2510985 0x94410d42c184a2))) (q (q (w 0x1340dd81de8437 0x12b41eb849e84a3 0x95414743218546 0xb0426c81988653) (w 0xd542a2432f804a 0x121433a43338c22 0x127e17a82f3060e 0x105432787390af1)) (q (w 0x8417283a10746 0xc1c181838f0cea 0x18417a839d0c96 0x146c31343a18ac2) (w 0x127c18683a105ce 0x1840f081df036e 0x25a1d0c56104a2 0x1ce42358071068e))))) (q (q (q (q (w 0xd1e0d8830d0892 0x11241a3842108d5 0x120c31e819f034a 0x7840ef81b7040e) (w 0x183c0ac854300b6 0xfac1ce834b0742 0x1b0c1eb824107d2 0x86429585090a52)) (q (w 0x158432583290572 0x14b40fb825704b2 0x12b40ad82a30642 0xc86241863c834b) (w 0x96419481a50872 0x7ec0f8846a834b 0x1c00585008653 0xc2a1a3c62f001a))) (q (q (w 0x5941ea420f841e 0x77c00b81da8617 0xd3e1a7828e8743 0xa72000c00101ad) (w 0xe0206bc1e503d2 0xf5616d80c3071e 0x12521ebc0cd06fd 0x11dc30c44158886)) (q (w 0x27c0834483818a 0x38426b449f820a 0xb6420b44c181b6 0x19340e584948987) (w 0x7ac12e85d508e6 0x1252284c64b0886 0x11e432685d5051a 0x16ea296c44308e6)))) (q (q (q (w 0x12d434945098a12 0x92a284c64b0a12 0x167c2be459d8906 0x16ee061874a8b3f) (w 0x142233dc0c3020d 0x72c20a45098476 0x3fa20ac64d03d6 0x30426b46858176)) (q (w 0xc408e46b58162 0xa3a018c0090066 0x2cc080403380d2 0x12dc1e28498823b) (w 0xc74189864d082a 0x1a2c32543138886 0x18ec3448418878b 0x105622181ed03d6))) (q (q (w 0x1052344c0df0ce5 0x105612c85d508ea 0x94a35cc5090bda 0x1ae432546d581be) (w 0x14241e285ec8d73 0x131428d43c58d72 0x10e431d45138a26 0x17542ce855e8c77)) (q (w 0x1a2c12c826503aa 0x14242f6864b078a 0xf1632f865483ab 0x19521c3c65f070d) (w 0xf4424e85290d86 0xf961e883e4893b 0x14262f6852d0c95 0x12d41dec3bd0c99)))))) (q (q (q (q (q (w 0x1b62284c5090bda 0x994284452981c6 0x1b2a284c55f0c96 0xab4164452d874e) (w 0x1ad436481be8abf 0x94c0a280310116 0xc7418c81ed03d6 0x192a045c50901be)) (q (w 0xfea241c5090906 0x75422184450966 0x1ad20eac64b0d26 0x14240808105009a) (w 0x46c05084d687f7 0x5e40c2804d00aa 0xc740f683fb0206 0x1d0430c43fb8a12))) (q (q (w 0x142432584770982 0x75424183fa8887 0x17520eac0330886 0x75432583fb88f2) (w 0x1842b741d58c5e 0x171422c8312888b 0xc4e2848489051a 0x17b40df81d10829)) (q (w 0x22c35a81770496 0x94c018864b03d6 0xf8c1ef850901be 0x7b418e831903aa) (w 0x1052018c64b07f6 0x17b434584750c76 0xc63258031055a 0x282045c3130779)))) (q (q (q (w 0x1ad426b86a90236 0x94c32681bb0e8e 0xad4345844308e6 0x7b40f5808b0bda) (w 0xc43258509063a 0x1a12018c64b07f6 0x30c081408b80aa 0x75621c81b083a3)) (q (w 0x15b20f5c267051d 0x1b820f6c5f10e0e 0x7b42a642b5851a 0xc4e25a869a83db) (w 0xc6614984b5092d 0x634077c03101dd 0x7b60f685c2863b 0xef622484370835))) (q (q (w 0xfee32984050bb5 0x105625984b50bcd 0x110e06d80e109dd 0x12820f7c03103dd) (w 0xc41cb44838062 0xaa601882a8872f 0xa0a143c031050d 0xc413f42838062)) (q (w 0x1286018850a84ff 0xdaa1f8c03107e1 0xc40c3436b8062 0x130601884dc830f) (w 0x1a26bc0310dc9 0xc411a40078062 0x2e018800a846b 0x1be2006c0310019))))) (q (q (q (q (w 0xc411b44dd8062 0xfde01883f6846f 0x8ba227c031089d 0xc40e7422f8062) (w 0x73e25c836a8063 0x94a284c0070a1d 0x97c2a6450b81ca 0x15922b6c5c30a1f)) (q (w 0x88c13f456f84be 0x18421e84f884ff 0x3400585088b3b 0x175606981008a13) (w 0x8ba2f6c43903b5 0x5dc07746198502 0x61c11785f88c5f 0x5122fcc56b0502))) (q (q (w 0x4fe06e8087027e 0x152a31dc2590bb5 0x1112325c26504b2 0x112420d44458722) (w 0x9942b2441b8872 0x16761c8859c8c9b 0x1a1611e843d03bd 0x1a7a349c25f0ab1)) (q (w 0x8cc0f7469f81c2 0xac40f74233844e 0x18642af42b18566 0x18661c886728abf) (w 0x19ce1b4843d08dd 0x7ba354c1870589 0xb1426f86b5854e 0x1ca4146823b0d73)))) (q (q (q (w 0x1b2e25a82c48d87 0x8ec21e87330ce5 0x142e0dd850a8db3 0x12dc0bf855f0ad5) (w 0x157e330824882ff 0xa5c26082b10d55 0x1ad615586b48dbf 0x1b960dc804d03b1)) (q (w 0x7560ec81d503bd 0x92237cc3910e55 0xac436a47338982 0x1cd615986aa8dab) (w 0x1ce6260820503b1 0x102a30cc0610c31 0x7ba39dc4b306b6 0xe0a088c2b10222))) (q (q (w 0x1532161c2eb0586 0x6c40ed438384b2 0x8ec36547418742 0x15ac13f83f08d97) (w 0x37c0bc810084ff 0x39407186a487e3 0x15e4056856081c7 0x3963a38538815b)) (q (w 0x15ae0ce873f048d 0x34239cc2430e71 0x1cfe04f800301c2 0x1d2e12484c100ed) (w 0x27c06884390e99 0x3460db855101ca 0xbac1ec86c70dc5 0x34436f86450b1e))))))))) (q (q (q (q (q (q (q (q (w 0x17bc39684c10532 0x94a068c1a30cba 0x77410286ed013e 0x70421d874d03b6) (w 0x27e0db81a30aa2 0x27c30780d10ca1 0x193c31e872d0982 0x120423e847706e6)) (q (w 0x1cb404f84c081a3 0x27e327863d0c1e 0x34623b80d10bad 0x1a92072c05f0d09) (w 0x149206cc0d901ba 0x3621aec35d06ca 0x158433b81790e1a 0x183c30c860f07c6))) (q (q (w 0x18661ee852486cb 0x11b21b2c0e906c9 0x1244113868588ae 0x13435246ed8982) (w 0x1d3e01686a48e9b 0x106622484390831 0x184222843d0d39 0xd0418883e08d3b)) (q (w 0x11141b4840705ca 0xb923a8c4b30b3a 0xb962ce87510776 0x78410184c10e59) (w 0x17ba101c1a303ba 0x614328827f094e 0x9fe25183a90af2 0x9fc32787150ded)))) (q (q (q (w 0x194213fc477073a 0x17ba1d4c477094e 0x66e23b83a90336 0x13ca1d4c5510ded) (w 0x1cb41ec863d05a6 0x15ac36a87390b1e 0x1a9434f81bb009a 0xbac1d480a30162)) (q (w 0xb4e23b87470c8a 0xd9433b841105c9 0x1944169809f0c1e 0x9fc0cd864f0e8e) (w 0x11dc1b985610c62 0xe1c266419b81a2 0x76401d80eb0c8a 0x35436f858e84ff))) (q (q (w 0x68c31e42d381a6 0xa14119827f0902 0x11dc16984c1036e 0x9fc240809e84ff) (w 0x15e4056815d092e 0x193c07484a30d62 0x128c34d85ef08ee 0x1bda04fc4770c9e)) (q (w 0xd6c37640ad8e5a 0xeb41dd8525015a 0x18c423e864f013e 0x3440cd84a308ee) (w 0x2b62528650813f 0x11dc0cdc4ad0ca1 0x9fc36185ee84ff 0x128c23b80ad0c9e))))) (q (q (q (q (w 0x106204fc0d1013e 0x27c2eb40ad8346 0x346242809f88ee 0xbca13fc2570ac1) (w 0xb9618283090672 0x7341ed83630a49 0x7221b2c40f0812 0x84416441c98cbe)) (q (w 0xea625a85ee870f 0x1b540cf823103b1 0xeec292423180b6 0xf4432843ad875a) (w 0x8ec22686b88813 0xb2414082348833 0x8d6156817b0dd6 0x1254162844d0551))) (q (q (w 0xb7616e8568899b 0x1bda279c25d051d 0x15a623b84b50dc2 0x11dc2b4828d0441) (w 0x15ae06885bc8ad3 0xb1433bc7290d69 0xac03246b18476 0x170613385c080cb)) (q (w 0x17aa35cc1b70e81 0x11dc2f746eb884e 0x1bac2f445698ad2 0x119e22b84668dd7) (w 0x1bb62eb82550b79 0xf7420346f78ad2 0xa1c24b435786ae 0xa76135829c8e53)))) (q (q (q (w 0x1a9205dc0bb0255 0x6c198412b8092 0xcc625985a28037 0x2185c4af0615) (w 0x2409f40018a9e 0x106625a8418827f 0x107a14cc2990d6d 0xc5c09f44af8852)) (q (w 0x168e1ed8618827f 0x148a30cc0fb0ad1 0x191432a860f086e 0x13d432f837505a2) (w 0x120428285030c7a 0x1c1c2bc83a30b72 0x15a432883d10442 0x88430c856a8443))) (q (q (w 0xe8407142218c62 0x1b7c0db822706eb 0x34401944818982 0x1bc408842218442) (w 0x7c18041118562 0x3ec2de4301820e 0x86c15c44f58ad2 0x416082a3054a)) (q (w 0x1c740fb866f004e 0x9cc28685030cfa 0x29c2dc81650746 0x1c1c2bc8249015e) (w 0x180432482210146 0x3a42b484ad07a2 0x16f432884f50dee 0x145a000c0330c62)))))) (q (q (q (q (q (w 0xd941dd83ad0b46 0x344000402782f2 0x8cc0db81de8003 0x29e12482850982) (w 0x2be2e884270ba5 0x11dc00040d184b2 0x156c213855c8003 0x86e260849683ef)) (q (w 0x1832110c26503ed 0x18da152c433084e 0xa96152860b085a 0x1362160c3d10ac9) (w 0xc404a43658992 0x512018c1130276 0x149209dc3dd0106 0x7ba1d1c3b1077e))) (q (q (w 0x95c2f74205840a 0xc2213c5d7075b 0x8da018c06b02e6 0x3416641738502) (w 0xb8617082df0016 0xe121d6c25f0759 0x97c30d44338cbe 0x2cc0618500895b)) (q (w 0x13d603d80948993 0x1cba28bc0550e99 0x2c003800d059a 0x103c0e6831f06c6) (w 0x12cc1c683b70b32 0xb36171872e839b 0xb24165820b030d 0x103e20c84948417)))) (q (q (q (w 0x77c0db8419830e 0x16f421e823b00c2 0xdea24ac5ef0ac2 0x6f22b4c6a50166) (w 0x125c0dec1870576 0x3bc1ea85390ad2 0x124415f86848ad3 0x113435a42bf830e)) (q (w 0x94a226c2c508e2 0x46400480db037e 0x8ac11b82bd04e2 0x1c0435a411981de) (w 0x66c2f74271858a 0x11c61cd85248337 0xe7424885af07cd 0x15ac17582148ad7))) (q (q (w 0xe8c24a84570c1e 0x19a210ac64507a2 0x3940ea860f0076 0x15840c983ff0156) (w 0x34c2bc858f0482 0x7640108380892b 0x3c40768539042a 0x1aac069849501d2)) (q (w 0xf8c0e085f9036e 0x1ad40c38645056e 0x54414082370522 0x8562c782930af2) (w 0x183a24ac241069d 0x15ac1ac8503078a 0x61c1d18457057e 0x13a22b5c281046e))))) (q (q (q (q (w 0x1141aa82fb078a 0x183c17584310b5f 0x6242a1856b0ad2 0x8542de849501de) (w 0xf44149857902a2 0x125a10ac58f0c8a 0x125413881190762 0x4663288215081e)) (q (w 0x85c1d0845b0925 0x5242b5813701c6 0xab42fc81b70d56 0x12541408237030e) (w 0x103c1a741378c5e 0x191408c862f026e 0x19441e882410946 0x764333837c826f))) (q (q (w 0x1aac06d80f101da 0x17e435a81b70d3e 0xa440c3825f0aca 0x128c279840f0476) (w 0xd7c23640ed8952 0x3b60768136842b 0x66c25884a90be5 0x3ca076c0ed026f)) (q (w 0x61c2fc81b70d6a 0x15bc079c40f0522 0x12a407684a309e6 0x6242d785428337) (w 0xabc175843101de 0x9042de834f0002 0xc942fc427187a2 0x3ce07982708523)))) (q (q (q (w 0x17e40db80e50325 0x103c1f18293030e 0xf8c13880f3072a 0x18bc072c6510c8a) (w 0x10f41ba820881e7 0x61c11b8495036e 0x103c24a42098502 0x39407983950412)) (q (w 0x3b41f184a30336 0x3b61d6867481cb 0x1702072c0e5026d 0x159411f82c50cee) (w 0xa341b585c50326 0xf8c25185db0152 0x66e09b84a901ca 0x826146823b0999))) (q (q (w 0x3340fac1f50e09 0x8241fd865d0c4a 0x128c24485db051a 0x4dc0cd84a901ca) (w 0x150c021860e8337 0x25c025843e84e3 0xe8c1af807f089a 0x1ad424d81a903f2)) (q (w 0x64c352823f058a 0x19741b580b9019a 0x171414680a9080a 0xbc241407f87c6) (w 0xa34358807e8353 0x3940cd85d7026e 0x12fc0fa407f8946 0xa34104865d0c4a))))))) (q (q (q (q (q (q (w 0x66c2eb807f026e 0x16d203fc4a301ca 0x3962e7863104ba 0x3920cdc18d0399) (w 0x1a120fac03300fe 0x8261408187046e 0xa3432e84bf035d 0x99c2e28558847f)) (q (w 0x7d431a84ab0bce 0xcc03f85b50c62 0x2241ee814683eb 0x12c03e8096828f) (w 0x195c2d18191045a 0xda41db83790036 0xedc1c585a10e8a 0x1f6148837a8097))) (q (q (w 0x1b9204bc187092d 0x1f426480c30362 0x1a4c04b81e50476 0x1f634d86310b9e) (w 0x1a6410b833f057d 0x8ec2fc81b70d6a 0xec41a3845703ca 0x1fc12ec419077e)) (q (w 0x7d4251807d0946 0x12ac31a428180fe 0x18c414082918bce 0xefc1a3428180fe) (w 0x61a15fc7190762 0x1b84148823b0e2e 0xa042248439057e 0x7d403f84a30c62)))) (q (q (q (w 0xffc03281d480ff 0x1ae40db86ab087a 0x8ec0bf83f70d6a 0x5fe04b806583ca) (w 0x128c0cd81d5876e 0x137a140c1f500fe 0x25c11d8281051a 0x7d403f84a3076e)) (q (w 0xa461b184068503 0x2e43a9432587c2 0x193208bc117000a 0xcfe1db85f30bee) (w 0x5e418f83250cb5 0x143c1db838d039a 0x1a7416741cd8b86 0xf540d8837b0166))) (q (q (w 0x15b4192c38b088a 0x7341b4843d0d66 0x112c38941cd876e 0xdae31d85f2868f) (w 0x6a61a481a905e1 0x64219fc33f06d5 0x89c11e8497050e 0xd141a08673088a)) (q (w 0xe2c2d0874506ae 0xedc2d982cc850f 0xc342b682cd871a 0xcfc255814c8683) (w 0xf841488524867f 0xedc1c68027063e 0x9c2138560804f 0x10c05280ea8523))))) (q (q (q (q (w 0x4c0cc854309b2 0x70c0988073004a 0x11441c984ff098e 0x57430081c10c8a) (w 0x10e06a82a30af2 0x10a039c2eb07dd 0xc4418f83f907ea 0x17bc31e858f07c2)) (q (w 0x9c2b086510c1e 0x86c11381ff0152 0xa0419f82910936 0x7d4251807f076e) (w 0xb4c1f740a58792 0x1094229864505d6 0xd8c19885a908da 0xf2405285a30896))) (q (q (w 0x89c01385610c1e 0xa0419f82910436 0x7d4251807f076e 0x149408b839a814b) (w 0x114c0398644822f 0xd8c198846d084a 0xf6406a81170896 0x7a4054860f0b1e)) (q (w 0x1ce1db821b044e 0x4cc09a81b7042d 0x102c22e8480822f 0x4ce10d8227022e) (w 0x125c099845b0901 0x4ce1db839b0e26 0x1cc09983470a49 0x9c2b08291014a)))) (q (q (q (w 0xcfc1db84a30ca2 0x9e14081f500fe 0x2411e805f0119 0xc9406b80cf0322) (w 0x1a92039c12706d2 0x86c2fb80b90096 0xdec093807100e6 0x1acc389844b0b46)) (q (w 0xfcc21e87450b66 0x9c1c583690b42 0xa0419f83b70946 0x9fa013c1f500fe) (w 0x175c18685ef059a 0x1fc140833f004e 0x1e41b283768097 0x14440478131004a))) (q (q (w 0x13fc27d81910386 0x35422880430726 0xf241ee858f0546 0xd6c19b830d0382) (w 0x15842f7857902ba 0x9632282eb084a 0xc5c18680850351 0xd415881468087)) (q (w 0x22408b834905e2 0x9439d80430322 0x89c22b846f0ca2 0x126c0a1821b03fe) (w 0x128c307804b0152 0x7d419f863d076e 0x1fc013835b0502 0x128c1408027050e)))))) (q (q (q (q (q (w 0x1c6403f83b703ea 0x96251807f076e 0x401284a90c3d 0x9400086150c36) (w 0x172a021c033004f 0xc742aa825f0d86 0x128c30f84ab0bc6 0x186c0218001004a)) (q (w 0x960138001004a 0x4a013c18901dd 0xfb2021c1e5045a 0x16da025c351074a) (w 0x17a2039c5d10e86 0x13cc23a80730d16 0x1e634585e680e7 0x4a03fc2b50be5))) (q (q (w 0x1422009c09903fa 0x13aa042c28d0412 0x10bc2e4859b008a 0x174c1ac81490a6a) (w 0xd3c28480ef004e 0x94042828d0696 0x1b8414784f30892 0x1c641df83b1073a)) (q (w 0x178434184ce810b 0x20c11686868113 0x58c0a885370b02 0x22417584fd0292) (w 0x100426080710bd6 0x1a0406283d10dc2 0x15340f6865b00fe 0xec41df80850b86)))) (q (q (q (w 0x99c38c839d0786 0x424484f3051e 0x1fe3458073004a 0x1fc03982b501c9) (w 0x21611681ee80e7 0x1ce03f807300f1 0x1e616c838f06f1 0x3fa03fc0c506fd)) (q (w 0xf441e2408d8092 0x12d42f5408f8cca 0x15f401083d6814b 0x144c21140d78e62) (w 0xb4427482f9038a 0x17ac1bf82eb011e 0x199400080d70112 0x15340628249091e))) (q (q (w 0x170c244828f04ce 0x1a2c1f18073096a 0x10bc052408989e6 0x1a2c1f180730112) (w 0x5242fc4089851e 0x29606280a6811f 0x1cac24f80c309d9 0x1784341806104de)) (q (w 0x15c405f86c8814f 0xe3c2ee40d78a76 0x40a06bc0df01ae 0x1b22072c3810a4e) (w 0x14bc2b3811781be 0x4ce25a8708824f 0x1b7411280830841 0x20e235817500b6))))) (q (q (q (q (w 0x3a047c4b5011d 0x8c406180b30376 0x51e2b3852f024e 0xe3c030843b0611) (w 0x3f42f4419185b2 0x2241f185df08ea 0x11d432a86368333 0x1b8c0da41a98cbe)) (q (w 0x1314288852b083e 0x145431b865509f6 0x1ccc31c81ff097a 0x153c2ef8475018a) (w 0xd340eb819901d2 0x15da0dac02507d6 0xe7c2ef84750532 0x6d601283e9036a))) (q (q (w 0x3142a081170b19 0xd540da85df08ea 0x6d6044802507d6 0x6a60da81a90a05) (w 0xa642bf81170a69 0x9642658127022f 0x6640ad816502da 0x6a604480010352)) (q (w 0xec41df84790a11 0x4cc234833d0e32 0x112421c84b50476 0x6d423c85c2836b) (w 0x7160d48089015a 0x176c15186c70cfd 0x96417a80ad0b36 0x75e0d48089038a)))) (q (q (q (w 0xd5429a823d0105 0xf1428183eb0696 0x1124056857f0ba6 0x71412c80250872) (w 0x20e0d4808903ae 0x51a0f6c3c30631 0x5b412c84cb022e 0x20c0eb81c502ca)) (q (w 0x20e04480010352 0x45e2e480fd0bc1 0x80c19c86710a11 0xb6421d85a5060a) (w 0x1840cc81478322 0x2241f18117071e 0x181a08bc4790106 0x182c06280d3071e))) (q (q (w 0x197c23a85df070a 0x1841ea80e48353 0x177c30580c5071e 0x716041808908ea) (w 0xe7439e81a90a05 0x45c0418089038a 0x172430485508353 0xe3c0308146838b)) (q (w 0x45c12c81a9038a 0x45e04180890002 0x1cac00781510b05 0x127c06180bf01be) (w 0xe3c030826f020a 0x35c2c241478292 0x5240ad816502da 0x35c04780a681af)))))))) (q (q (q (q (q (q (q (w 0x20c08b8149028e 0x190a041c0890002 0x1bea047c441095e 0x12bc20184bd0402) (w 0x11d4320408f811e 0x1542053c08307a2 0x29c23c85db0d22 0x20c1e880890002)) (q (w 0xa3439686c08107 0x20c044854d0a96 0x154a053c25908f2 0xb4416c803b0586) (w 0x68c21c841b0406 0x29c2a584750ab6 0x20c2ae80830112 0x97c041c0830582))) (q (q (w 0x2240da85de814f 0x20c13280a70b86 0xa3433b86ca814f 0x17a40d185ec81af) (w 0x130411981b708ea 0x53208bc0d7050a 0x29c06b81170e5a 0x20e04182650112)) (q (w 0xce417986710015 0x1840c885a5060a 0xdc2053c2d9071e 0x11a419e8719077e) (w 0x8ec25a8133004e 0x10b42f041178892 0x29c08b81478bd6 0x109404483e30332)))) (q (q (q (w 0x97c05741998106 0x22437581f701ae 0x105a057c1990106 0xc7c19e81a985c2) (w 0x8ec25a813308d2 0x10941ca81470892 0x66405784490986 0x20c212808907c6)) (q (w 0x29404180d1015f 0xa94212808900c2 0x2bc04182210106 0x174c21685c8814b) (w 0x346057808304b2 0x109406880a70c95 0x22405280af0106 0x8cc0db81da815f))) (q (q (w 0x68c39682850982 0x109404480a5015e 0x1b540cb40838106 0x105401980728113) (w 0x1b8a039c68b0106 0xbc17f40a58cde 0x97403e402f8612 0x1cc04185e7082a)) (q (w 0x10541a081cc80fb 0x2be0cd81430106 0xda40a186b30649 0x10541db80af087a) (w 0x35c0ea40af8106 0x2bc2a68083082a 0x192057c07d00e6 0x2bc04b80e901ae))))) (q (q (q (q (w 0x105403e83b700e6 0x18b2032c14d0106 0x177a03ec08308ea 0x1f436083b70bee) (w 0xd641b0800680fb 0x34601f82d4815f 0x196032826500f9 0x29a03ec3b70e29)) (q (w 0x10e408b40a78876 0x20c2f38559014e 0x19403e806500e6 0x2b42e740a784b2) (w 0x20c0398065014e 0xafa053c06500fa 0x105411d81330e1e 0x20c2f384390892))) (q (q (w 0x194053807d04ca 0x18bc08c406580e6 0x175c2f7806501e6 0x1bb403283a90c62) (w 0x1ce019834f00ca 0x199c1eb839d0e3d 0x15f400280030e62 0x17bc0b2865107a2)) (q (w 0x18c42b085790b8a 0x19403980a9004a 0x1a8c11f86ce800b 0x141c1a583550a86) (w 0x10ac023815f0812 0x18f42de843f0af2 0xbac03280250c62 0x1600280730152)))) (q (q (q (w 0x924010848f06fd 0x3ec062857d0e62 0x141d480730b7a 0x183c032864500ca) (w 0x742002c03300ca 0x33437f404780ae 0x20e0b683ea80e7 0x1792053c2650bc5)) (q (w 0x1732056c5e300ca 0x189a079c5cb0002 0x175a07dc55704be 0x5fa08bc5cb00ca) (w 0xcc1db84b701ae 0x35c019407d80fa 0x46425681168233 0x184a08bc07d0aaa))) (q (q (w 0x173203ec11700fa 0x1f400080d701f6 0x17f203ec31d0066 0x193a07dc21d0002) (w 0x1b3208bc025094a 0x9b414f41198356 0x692092c1250267 0x19c07f414384ea)) (q (w 0x53613b81a4828f 0x18520bfc3550a0d 0x2220ccc00100ca 0x67c15e8091017e) (w 0x1d24128872b0206 0xb9401b80350d3e 0x10ec16c8191060a 0x194079403580c2)))))) (q (q (q (q (q (w 0xee41c040378b9a 0x5e409f4089871a 0x40d3409187ba 0x4fe061837c81e7) (w 0x188a0c8c4770c25 0x644062855108ea 0x9942ab82590b9a 0x2f42fa41918d16)) (q (w 0x7c40fd85968337 0x2bc184419f83ca 0xf3c1a686d0815f 0x1942398652834f) (w 0x6d6328861f0c56 0x8da0e2c1f90035 0xb6c09f41cd83ce 0x22605f8088827f))) (q (q (w 0xf1a0eac0b906f5 0x33a0ebc30d062e 0xdc0a540cf8006 0x61c37040378bae) (w 0x4a0a5c4b50456 0x4e114817b0102 0x33a0bdc0c3049d 0x36c27340098012)) (q (w 0x7cc10240cf81c2 0x19840f141e784d6 0x1a2c2a641e38d6a 0x55c2c541f18ac2) (w 0x431341f38a7e 0xe3c02341f58c36 0xc3418883de808f 0x23606e808c83ef)))) (q (q (q (w 0x2ea06ec47701e5 0x5f409d40bb8302 0x4ee15581e281e7 0x25a0bec4b50dc1) (w 0x5c40884097896a 0x5c625a82088223 0x69a0f1c4b50e31 0xe3c01a41a785d2)) (q (w 0x97c23f8562806b 0x184421a85be83f3 0x7f6000861683f7 0x198a100c3530bdd) (w 0xe5c27c4203871a 0x44c1d7839a840b 0x85e1d585a68413 0x68c26d822f03b5))) (q (q (w 0x171c0d185d8843b 0x10e410e422188f2 0x87623c85c70bb2 0x110a112c4770c9d) (w 0x1004099422f8b5a 0x13ba099c0a10d2a 0x4cc2d680770d3e 0x1de112861d045e)) (q (w 0x3f4099c2030d19 0x1874327822f00ee 0xb41294077844a 0x13bc2d580668407) (w 0x92403982bb0406 0x40c112861d0a3e 0x194a033c1010312 0x191c17585070952))))) (q (q (q (q (w 0x164402283d30407 0x6240bb85450666 0x4cc31985bf0292 0x19c1c781fb0c22) (w 0x8be03b82250c3a 0x58c32983d10405 0x7ec30885450666 0xcd404c42038076)) (q (w 0xb441a5807f0086 0xf1427482f905f6 0x191c12982eb041a 0x1844329813b07a2) (w 0x8a428f803b03f6 0x14c27786950396 0x8bc07f82030092 0x89430e8067071e))) (q (q (w 0x15ec03b81330c66 0x1cc2e340438c9e 0x10c22182250c3a 0x1dc34540438c9e) (w 0xeac2fb40678be2 0x1cc4110868a80ef 0x4ce22c864f0be2 0x18a4099804300cd)) (q (w 0x232021c0c50c9e 0x89430e406782ea 0xc02021c0430267 0x167401941cb886e) (w 0x8e404241fb85ae 0x80e1a184a0810b 0xfaa036c06d0da5 0x3541c4420d869a)))) (q (q (q (w 0x26c19580708443 0x24e0f282290126 0x8ec146814b0399 0x73612f85568297) (w 0x18a20f2c661006d 0x8a62f2862100fa 0xda117c3690db1 0x1a543364231851a)) (q (w 0x872119c6610abe 0x6ec119421d80ca 0x876032821d036e 0x158c2df82670c9d) (w 0x1940fe42338086 0x5ee07a817a83fb 0x1c7211bc04f0e4d 0xf6c104423987a2))) (q (q (w 0x8fe17682fe8413 0x94a127c4770ae5 0xda015c02d0056 0x87411942518d8a) (w 0x11cc10ec6290266 0x10c2b14233806e 0x976239863284b3 0x35c146817d0cd5)) (q (w 0x35e01b8233096a 0x188a0ccc1990c41 0x4310423383fa 0x8161b4820484d7) (w 0x1c72135c26b0c29 0xb92137c3cb073e 0xf0c064427785b6 0x9fe04287028193))))))) (q (q (q (q (q (q (w 0xda140c28b006d 0x12fc01b428789ca 0xb240b982c68517 0x32e065803682e7) (w 0xda146c3cf0419 0x67401b40bd817a 0x91e1238036833b 0xda125c24b006d)) (q (w 0x92401b42918cb2 0x9f613e80368493 0xda144c289006d 0x91401b40c5818a) (w 0x31e0638036848b 0xda058c0b1006d 0x30401b40b98172 0x33606680368183))) (q (q (w 0xda0d0c1a1006d 0x68c01b4285850a 0x6ae0d580368347 0x6c20d6c2410359) (w 0x90c01b41b18482 0xa5e14b80368487 0xda152c679006d 0x1abc01b42838506)) (q (w 0xad637e80368557 0xda15dc401006d 0x1bfc01b42bd8982 0xb0626b8036857f) (w 0xda161c51f006d 0x197401b42c7880a 0xb3637480368593 0xda169c6ad006d)))) (q (q (q (w 0x1c3401b42d589ba 0xb86196803685af 0xda174c44f006d 0x3f401b42f18e4a) (w 0xbee391803681fb 0xda054c0a9006d 0x1c1c01b43018d02 0xc363a58036860b)) (q (w 0xda05ac0b5006d 0x73c01b43118e5a 0xa6614c8036839f 0xa7216ec2dd006d) (w 0x1ccc01b429d8482 0xc662cf8036862f 0xda10dc21b006d 0x66c01b41198232))) (q (q (w 0x7560ea80368337 0xda03fc07f006d 0x1a5401b431d8dde 0x4ee09d8036863f) (w 0xda004c2410011 0x1dc01b407380e6 0x10e021803680ef 0xda120c5ad006d)) (q (w 0x96401b43258e62 0x87610e803684b3 0xda0a5c14b006d 0x72c18340378626) (w 0x6341b484b90b32 0x188403e86f28397 0x42c343138c4e 0xe6408d432b80ca))))) (q (q (q (q (w 0x4e00981e48237 0x8ac0bb8697028d 0x7bc038829f0a4a 0x284136810f022a) (w 0x140a038c6a501b2 0xf441f281478392 0x19d43138651094a 0x7262bc83a708fa)) (q (w 0xc5c11381410b1d 0x140d984530dc6 0x104420184af011e 0x13541aa84870a86) (w 0xa341f5804b073e 0xc2c021802509fa 0xdcc300864902ca 0x13ec28882eb05ea))) (q (q (w 0x1314295865f0a06 0x18f41808538800b 0x193c35a847b04a6 0x108c0d982c70576) (w 0x17bc07e85bd0862 0x14441758631000a 0x1b8c2c7400589f6 0x178a047c66f01c6)) (q (w 0x4112414184c6 0x89612785788367 0x189a0e7c18d039d 0x12d40b9422b81ba) (w 0x2be21b80ae82e7 0x1792127c1910c4d 0x93e313824f01ae 0xc2417f804f059d)))) (q (q (q (w 0x4fc2d586a484db 0xec4103428d871e 0xc9c15a828d0016 0x10dc136835900f2) (w 0xb642d5838f027e 0x9b41b4803480f3 0xe3c21b85ab027e 0xad403c84f305b2)) (q (w 0x6a201ac2d9071e 0x81a03cc3c70892 0xd6403c83b108f2 0xb6417f832706d2) (w 0x75c17941a9886e 0x9b61f181a900ca 0x73613680350399 0x7360e680350d25))) (q (q (w 0x18a117c4b9045d 0x10340c784cf002a 0xd416c870b045e 0x18e25c84d106d2) (w 0xe0a00ac015099d 0xd40e6825f00c6 0x74c0d6418f8352 0x75c03183ac835b)) (q (w 0x15840d4806385e6 0x11aa0e6c18f006a 0xd0c1728329035a 0x11241d186db003a) (w 0xb640e685a5099e 0x6b60c781a9086e 0x15840d683bd00c5 0x63c0d4803505b2)))))) (q (q (q (q (w 0x18c00484ce80c7 0x2616c8379006a 0x18e0058359047d 0x2dc27b825f0d49) (w 0xecc0318035099e 0x10dc00485490782 0x5405740b785b2 0x242a483b3016e)) (q (w 0x32c267400985b2 0xda403c40158012 0xc3c18a82ff06f2 0x2418e8437059e) (w 0xba03cc01505b2 0xb6403c806306c2 0x18e21b800905ba 0x6d203cc1eb0a39))) (q (q (w 0x18942c740af822e 0x3ac13080d50bde 0x2bc1f6850d098e 0x189c0af85610082) (w 0x158431885430b7a 0x117c03c80418af2 0x105c0d1824308c6 0xbc1a5836d0d7a)) (q (w 0x133c1bc80a3073a 0x18c10b85a50636 0x2418e801505ba 0x10dc01a82d906e6) (w 0x560f581f08013 0x105c224803503f1 0x52017c43705b2 0xbc06b80350346)))) (q (q (w 0x5621b82d9083a 0x1072017c0b90495 0x102031c2d9086e 0x32c1218579074e) (w 0x10631883730146 0x148424582730491 0xe7405783ed0a0a 0x118c22f80410b2a)) (q (w 0x150c0b48417088e 0x19d401a834b06da 0xe2c318837305ea 0x10dc00480150c4e) (w 0x10603181a305b2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,3824882729942561992545905892559845400181637149),(3,119860593524869),(4,125908578640073),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,515044718680813020649050218548),(10,125908377215097),(12,972885831676248197),(13,108313439338637),(15,125359158239381),(18,16979599447),(19,139101174177937),(21,12751806599),(23,117108995416116),(24,557121078272726585324201902213),(25,1843368),(26,125908377215129),(27,139102986444852),(32,8449568167392059564084),(33,138548733771828),(35,959377231817392261),(37,106390194929461736971173917),(46,67707668038566549719777425),(49,125908377215140),(50,139102516093015),(51,716156463324733575),(52,1843241),(54,7674624745370176069774),(56,2810171598660799697559827869687036956231368824),(57,125908376657972),(58,389300641935207681905832873525591345864708),(59,1013430326977044532),(62,16980385985),(63,990909029164458036),(65,106390194929471083290042385),(66,12483698833),(68,1013427027301343385),(69,6235720159176139391109),(70,5903674260050381250695),(71,1022584114269931525356688957505),(72,8301967165713808564359),(73,3914977999496187675971710406951044),(75,139102986444974),(79,92914571714612),(82,15237587135461220425759),(83,954868682239672345),(84,1153060607123234868),(86,1139516266961862720),(88,84122639949876),(90,103364630306868),(92,117107988783156),(93,8117414155484079988869),(94,86321931657268),(96,84122639835188),(98,117108257234996),(99,86321663090740),(100,9335025395928023670917),(102,117107988668468),(103,954847243776589908),(104,99135754586070623149301765),(107,12953002036),(108,716156463525953656),(110,712789),(113,87421308928120),(114,66498890031595290337804420),(118,8006751685094735937589),(119,16980123808),(121,8301967182756440096913),(124,4686035992508765560854),(125,1139530566720929996),(126,8265100717856723771444),(133,77681785940487368946647176),(136,8191129075284660371601),(139,581034178973016151),(140,1044961021926613044),(141,995397782834741403),(142,7969952794534355320979),(146,9298154414233064145051),(147,51082871952001188873076752),(149,5645361291824506896504),(153,16913170556),(155,12885958753),(157,125907034955828),(159,972894630990520453),(160,954868682239672361),(161,4685909879623765975069),(163,1589836645468397641),(165,139101174374452),(166,4686035998006323879967),(172,106390194929471082820001809),(184,9335115465172194959549),(185,139101174481056),(189,959350843404001413),(190,139103590424764),(191,2596405950115504615704299917418504),(195,139101174472878),(200,8120877121),(204,139103254290528),(205,8301741982433502363700),(206,95119098552372),(207,140753059029157),(208,92919806599220),(209,125905424130100),(210,4685909879624235917343),(211,38689205287875036433350678),(213,125905155432500),(216,1026915284114505781),(217,8322211925),(218,1032276),(222,9334921799939770204295),(225,3547423),(226,108312969576589),(228,65589981661260560737107992),(229,68010047252095123309404296),(231,123708011388980),(232,7969952790685863182469),(234,990910679572701236),(241,139103590645953),(242,106115557081140),(243,12819341489),(246,139102516682909),(247,12483674284),(249,8264852992934283845665),(250,16980279416),(251,15034212557),(253,1013427027905683609),(254,1139536058171293783),(256,14228652096),(257,633901471001066607665733009607),(258,633895426113660070443569381512),(259,16912416821),(260,123709756268701),(261,9445872482559699771552),(262,106390194929471083222999072),(263,262470492037476332790507159556),(266,9445804952206869659793),(269,1153060607593136180),(270,1135013217291935796),(272,12617996332615759814681),(274,14228357148),(276,68176164077632),(277,983125),(280,139101174472756),(281,139103522725988),(282,1153060605781074065),(283,7969898751339229552775),(284,38690312137562603045257238),(288,92918665748532),(290,103365100077108),(291,12617809972),(292,12617678900),(293,11007066164),(294,14228062261),(295,704564),(296,117110941655092),(300,138546787024920),(301,10200981545),(302,138553498476640),(309,139103255036000),(311,38689205305893830237855766),(312,900799098364567561),(315,70125667490465565335666821),(316,1139534415280119956),(318,106115557187636),(319,7674683292164526555269),(320,106115556941876),(321,103915527053364),(322,139100906020916),(323,117110606078004),(324,106115557072948),(325,12617556020),(327,1376296),(328,95118292983860),(330,139103792046244),(331,139100905906228),(332,139102516387892),(333,572010484359241759),(334,7084410015748688412725),(338,990910679572750388),(340,106115691282591),(341,103363288014900),(343,977365239832674376),(344,12819202207),(349,11611045940),(350,139100905914420),(351,125904014581812),(352,9445602264931716177972),(353,1026913083950440500),(356,139101174267956),(358,8412688192242478899252),(361,7969952817075350298676),(362,117109666586676),(363,7969898751338826735668),(368,689132665597231156),(369,1026932878649892996),(372,9335083946570799112244),(375,13826064583),(376,1031417233669251124),(381,7969714099905276977204),(384,125904350126132),(386,139098758258740),(390,7084410007501277397044),(391,112709740839044),(392,125906699231284),(393,12952797270),(394,113809252466820),(396,8412674674844379586612),(397,120406322233476),(399,117110606028852),(400,15301804085),(402,117108995465268),(405,1139497575264215070),(407,19948973304261589441044484),(430,1013429776952729720),(443,108209708009455643145863174),(451,9445602257236141539471),(457,31133566520765789206003734),(465,1139532216055480440),(468,141304223694912),(470,12885336089),(474,15301845112),(482,1860043277261791305),(486,122408425186410819356295234),(504,1013428674085724308),(510,105565935476894),(516,65977208004695),(537,227055460081686),(554,7674552683927042113669),(563,9445795942808659026095),(568,8191345273908451557496),(590,38388006954235494054682697),(591,972865490711109768),(611,3547417),(613,689132662241525788),(617,3547421),(618,14942340130748496445506),(623,1153027620096835759),(627,954843394345042004),(631,1134987379439861884),(632,80273342496854),(634,62870046294216368882516103),(636,8560302678878136598664),(638,38689205319407381590360096),(640,1008886589873487968),(643,2596405950115504647231149126713352),(645,104464947339399),(648,3481959),(651,761192459464155256),(652,657604719426961424),(653,1540300898059345990),(654,138548666638360),(656,3416445),(657,139103792046276),(658,119860593524856),(659,108312164229252),(660,117108659953811),(662,106390195055573523063087129),(665,972865490711117959),(668,84122774044792),(675,761196308224704647),(679,548888),(705,711649014467035166),(713,10603995231),(721,1013432525396369528),(728,12618036868861838041110),(733,8301994206003068993669),(746,972865490711117847),(765,869296994543140880),(767,106390195064580722116526109),(769,65289669037080275546341511),(770,1139534415078695060),(786,1153027620096835743),(791,139101174227097),(815,3383639),(824,1139527817472057497),(826,977347095474798616),(829,7969952794534355206277),(830,38690312137562603045568544),(836,1013428674085724296),(837,11275280449),(839,689132664657707060),(843,7637744768021773295756),(848,7305671843998910709895),(849,9445872504002324045969),(850,80273342496888),(851,1153060607593390268),(852,9445872482560639369390),(858,12953575596),(861,9445872482559699689625),(863,8560262144832491298952),(868,6235715653377287422097),(872,316941969976562748141802356758),(875,716158662482231443),(877,119860794826872),(880,140754468774076),(883,8412688192242478907524),(890,7674633752569565028492),(892,1013420427815624839),(904,1153051262549876912),(908,140754468774108),(909,194070111248406),(910,38689205319407381590048790),(912,128108407095337),(916,1153060607593136285),(919,1139534415280120004),(922,96218610131094),(923,711647912471830561),(927,954848893044170887),(935,752181411314696312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2704203,get4 s2704203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2704203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xdcc17a82610ce9 0x5403181a30b7a 0xc7c3a740798012 0xb9c13982530606) (w 0x1c7433e848b01a6 0xf4429685050a42 0x19441d3815f022e 0x17bc128813b0af2)) (q (w 0xb6420b844700f2 0xdcc17a8675086e 0x18c0d5838b0c62 0x10400480150c4e) (w 0x123c23382bc8083 0x104291864e80c7 0x10600a843705b2 0xeb203cc17d0759))) (q (q (w 0xe8c1ac807902e2 0xdcc17a86750892 0x1e60208009002a 0x1e4327847f0081) (w 0xbd40764079802a 0x104004801506e6 0x1e40f182068013 0x260048041002a)) (q (w 0xe200ac3550105 0xeec3534039810e 0x183c2d886268083 0x1a9419d845480f3) (w 0x514089810f07be 0xa2c3524083827a 0x142c39a8283016a 0x38c0638240810f)))) (q (q (q (w 0x13641bb4087810e 0x1554032851c8147 0xa3a057c55708ee 0x3e431340b78622) (w 0x3b606b86268197 0xa3a07cc1e1051d 0x68c147410f8476 0x4ee058824a8227)) (q (w 0x68c21c851703c1 0xbec2a1416985e2 0x7dc06c814482e3 0x9f4140801304fe) (w 0x4e0bb81e50102 0xd9c232811900e1 0x1a3c01a808d0026 0xb040b4847d0c36))) (q (q (w 0x5dc1f185430bf6 0x8c4327827d0552 0x7242ea871c8027 0xf44074860f06aa) (w 0x15e40b183a7022e 0x8dc16b86a480e3 0x3f4038838f05a6 0x5dc1f1861b0d1e)) (q (w 0x8c4327828101da 0x8c4327865108fa 0x1c400983b480e3 0x4e11882890c9e) (w 0x18c2038c1c300e9 0x11f402140138026 0x186c124823100eb 0x3662398042811b))))) (q (q (q (q (w 0x23408cc2490462 0x183c01a8318811b 0x3f608c808d01fa 0x4c2c980050a35) (w 0xa042bc8373036a 0x924046864505d6 0x18c407680fd0232 0x1a3a002c1cf0232)) (q (w 0x31406b81f500ea 0x1341474005800a 0x1360ee828e8027 0x14c2046c3a3092d) (w 0x163a076c161029e 0x1a9207ec58708ee 0x224067411982e2 0x36c070800f0a4e))) (q (q (w 0x3c0a785828113 0x161a067c0c10162 0x53c07e414588ee 0x14c207ec38d044a) (w 0x159c2c1816100a6 0x3c029852e82c7 0x36c0b1814f02ae 0x5240808533020e)) (q (w 0x1240768224801f 0x314067873f020a 0x3e0a480fd001e 0x33e2a184770a79) (w 0xc34062822502c2 0xadc024802b0566 0x1a840194049801e 0x8940b080cf00f6)))) (q (q (q (w 0xbbc02480ff018a 0x37c0a480910df2 0x11dc3524049801e 0x24606080b105c2) (w 0x58406786c90065 0x2441f8838d044a 0x3e00780df0092 0x22c23b854709cd)) (q (w 0xfc41c681490066 0x3c06f80bd0dae 0xac15d82b08093 0x5e00b824a8117) (w 0x1b5c024808b0d4a 0x3c05e80df0336 0x161c04f85888093 0x12402d80cf02ae))) (q (q (w 0x3c05e8101071a 0x462019c0330292 0x2460a4858f02ae 0x512044c4770111) (w 0x14c0bd80cf02ae 0x36c07a80910112 0x3c08f803301c2 0xc1406c40338092)) (q (w 0x1942048c00f0113 0x34c048858f0196 0x10c024803301fe 0x5240078305017a) (w 0x3c0ad8630801f 0x7ca019c0df0b1e 0x66406c40498e6e 0x246007803302b6)))))) (q (q (q (q (q (w 0x2442c4832b01b1 0x3fa019c0df0066 0xcc0a480c1002e 0x22c36b8500802f) (w 0x18c2048c0bd01fe 0x14fc364809f8d16 0x5c048857502c2 0x24600781490066)) (q (w 0x31430a826b00e9 0x1d6007858b0122 0x2f42bc84770995 0x1a2c2bc409182ca) (w 0x2440b68165024e 0x22604480b180ea 0x22c15980810105 0xb54044858f0a86))) (q (q (w 0x52407f816d001e 0x2c401980750122 0x22c36b85188107 0x2c4041805d0092) (w 0x1d40b6809101fe 0x5c019800f0292 0x3fc02d809e802f 0x56c0248575017a)) (q (w 0xcc00b812d029e 0x4a2007c149001e 0x5e03582ab0062 0x3c018c265015d) (w 0x18c40b585608067 0x252024c00f0066 0x31c15f806b0586 0x824071835d010e)))) (q (q (q (w 0x5a02ec2b30102 0x17414180e3018e 0x163c0a98560802f 0xcc0a48049002e) (w 0x3c2b04017801e 0x59c2a1405d8066 0xcc00b806b80ba 0x1ae019806a802f)) (q (w 0xac2d1806f09e9 0x1ec03682b10222 0x1bc292406d86de 0x21c0df82090dea) (w 0x1b41b7825301e6 0xa4405a86a480df 0x1bc15982b10506 0x1740a9858f00da))) (q (q (w 0xcc024801700d6 0x5742b040178292 0x3c00b80330af2 0x5e2598040801f) (w 0x1494277806509e1 0xce187831b062a 0x3ea020c43d051d 0xc3c277831b0066)) (q (w 0x12a408b4033862a 0x17623f81b28093 0x24a035c38f027d 0x1244031406d8422) (w 0x1be0ce828e80c7 0xa3a03ac223051d 0x8f414740838872 0x226113828e810f))))) (q (q (q (q (w 0xa3a02dc05b051d 0x184147405f80be 0x15602a828e80c3 0xa3a028c051051d) (w 0x6dc147408b8342 0x24e0dc828e8123 0xa3a02cc059051d 0x76c14740958376)) (q (w 0x2c60ec828e813f 0x6fa05ac1df051d 0x7040d740bd8382 0x31e11886e08183) (w 0xca065c10f0169 0x17c2019c6a508e6 0x33e12f8265043a 0x9da06cc0610099))) (q (q (w 0xc1a001c003071e 0x882076c0610082 0x3ce307862705d6 0xa604e80290131) (w 0xca04cc0550b75 0x27624f810501c2 0x155206dc0db0239 0xca070c56300ca)) (q (w 0x179207ac09d0026 0x22c19240fb8626 0x40402d819681fb 0x1540e841018206) (w 0x27633d809c820b 0x41e318819904b9 0x1aea088c1130495 0x2540654117821e)))) (q (q (q (w 0x3e208cc0510082 0x24c01681ef00de 0x47603e85e2805b 0xca016c02d013d) (w 0x1e006800b000e 0x63406d809901e9 0x154019400b871a 0x1bc123400d8026)) (q (w 0x8140e54013852e 0x1040308391031a 0x1be1d8800680ab 0x1afa04cc0c30065) (w 0x45a061c04100c2 0x2440c340db896a 0x45e1fe829c81eb 0x1c6203ac07509bd))) (q (q (w 0x9c40bf411f8752 0xe8a093c60f0a86 0x47c04184490e22 0x47e15b83a9021e) (w 0x3d612980f50589 0x1a8c04886b50d51 0x1041b6805f0196 0x2cc006405f821e)) (q (w 0x61c00e806c8197 0x5cc16580ff0162 0x43c0c4805b0416 0xd5411a8542803b) (w 0x189c012860f0da2 0x57c204807d0c62 0x1f40f686310af2 0x17bc2b086270752))))))) (q (q (q (q (q (q (w 0x189c32282eb040e 0x3d2036c24d0c1e 0x34c103810f0752 0x96c2f7806d055a) (w 0x2c6004832080db 0x28a036c24d00da 0x1b4413784d505ee 0x1804012804b034e)) (q (w 0x83a051c2eb0c92 0x4340848323069a 0xe9c090812307ce 0xfc051864f04f6) (w 0x180405580eb007a 0x15840aa80d50c92 0x189c036858f07a6 0xf0c03a8728807b))) (q (q (w 0x81c01fc3a90526 0x186c2f7803d0af2 0x1444281805d04b6 0x13ec32f84c709a6) (w 0x158432280f309fe 0x189c036858f07a6 0x17c0c9403d8c1e 0x7d41d4803f01de)) (q (w 0xf8c23f85ef0c9e 0xf612d803d00da 0x18c42f7807d040d 0xf62b08257007a) (w 0x3fa01cc2ed0071 0xfe02d80bb0a72 0x16c0c483870135 0xfac04b85430696)))) (q (q (q (w 0x8e4281839d02b2 0x102408780250866 0x163c06d857902a2 0x17bc1d4860f0c5e) (w 0xc0cf81b080bf 0x17c030804101f2 0xf408783a90c4e 0x19440fa85ef023e)) (q (w 0x150c38d81588007 0x183c31780270b1e 0x189c1e88025007a 0x7c1ac860280bf) (w 0xcc0de8497011a 0x1ac29c81030166 0x7d4077838f0012 0x2f4129401f807a))) (q (q (w 0xdec08d81e9054e 0x3dc07886a50142 0xe3c00f8057009e 0x3bc0c1862f03ea) (w 0xc328805f007a 0x11fc2f7864f0752 0x7e00680fe8007 0x742a1814702b1)) (q (w 0xea431780db0b1e 0x17bc32780250812 0x183c01e800301a6 0x1a9200ec47f0c4e) (w 0x11c08180b30232 0x193c0d981f5055e 0x18417a80d30c4e 0x17bc00e847f007a))))) (q (q (q (q (w 0x10c428340038006 0xd54322801d85d6 0x9c0a48543008a 0xf442f7864f01de) (w 0xf423f86510092 0xe00186270c1e 0x11fc32780b103e9 0x2cc04c40038006)) (q (w 0x26c07f807b004f 0x150c1a5817500b6 0xae400a83eb0432 0x4dc1e284e30a06) (w 0x183c32883d1056e 0x16c01380fe809f 0x140c00a854302ea 0xa841298095078a))) (q (q (w 0x186c06f8645009e 0x9d40a180dd0b1e 0xc15b813702ca 0x189c307865107a2) (w 0x14a400f404f807a 0x7e05f80df02de 0x542a18181007d 0x193c13985030786)) (q (w 0x163c0a681a5014a 0x37430d80bf003e 0xf4400182b7026e 0xf4313860f0ca2) (w 0x7200ac04f0af2 0x5200fc04506aa 0x4aa00ac00304aa 0x5b400f403f80a6)))) (q (q (q (w 0x4d43388470808b 0xe41d182530272 0x11fc352864f012a 0x11c04e81030166) (w 0xbd4242861b055e 0xf406f801500c2 0x2fc06480e48073 0x15e430d82af0786)) (q (w 0x5340a184850c9e 0xf403080390b1e 0x5417a86510006 0x13f2001c00304aa) (w 0x27200ac165074e 0xe340bc83f10196 0x2c115861a8073 0x2e0018631007a))) (q (q (w 0x45c041801705c5 0x25412980b50e5e 0xe40828103004e 0x5e1c6809d030a) (w 0x1e4008807109fd 0x87c00b80d30a72 0xf1427182b90432 0x194415183d90c8a)) (q (w 0x189c3248601004a 0x150c0a480390b1e 0x6142bc82750316 0xc318838d013a) (w 0x183c00585ef007a 0x9e4103400b840e 0xe34005800d0166 0x2e01e80030c62)))))) (q (q (q (q (q (w 0x189c005805d0c35 0x3625c80548017 0x36412983fd0361 0x186c0048027012a) (w 0x34344862701ba 0xe4427c80190206 0xc318803d00c2 0x186a006c00b0082)) (q (w 0x14e416d801181ba 0x18402084f9001a 0xf4313800b0722 0x18c403480030c62) (w 0xedc0fa40038006 0x16402880328017 0x408e826a801b 0x5e08e861c8003))) (q (q (w 0x17fc1e6820d09a9 0xa00cc1650096 0xefc037400388f2 0x11dc0328016804f) (w 0x38201cc1990452 0x20c14a403d8366 0x93a023c0030226 0x12e001804300ca)) (q (w 0x13a415c81c705f1 0xbac15180a509c6 0x454292404f8862 0x5d434b86a5027a) (w 0x163c17480670102 0xb4416f81c5009e 0x183c023802506fe 0x9cc322800f060a)))) (q (q (q (w 0xc0429c8325057a 0xa1404280c5006a 0x852027c003050e 0x13c013848f08ae) (w 0xa140228543010a 0x183c1438645057a 0x11c01280350892 0x189c328800307a2)) (q (w 0x940348106804b 0x10c02585ef008e 0x158a012c003000a 0xb2201ac025019e) (w 0x64413380ad0226 0xdcc01a80650aae 0x1a9201ac003004a 0xa1405c8089005a))) (q (q (w 0x4440418073057a 0xb60018113016e 0x9842f783a9018d 0x193c0128561005a) (w 0x93a012c003006a 0xc017402d8006 0xd62398024805f 0x27c02681e70055)) (q (w 0xcc015c083012a 0x44c01780b700e6 0x11bc209807e8087 0x74050834b024a) (w 0x3fc116803b007e 0x150c2bc818105aa 0x1274022801508a6 0x1a408384bb07a2))))) (q (q (q (q (w 0x3c253862705d6 0x44415d85ef0ca2 0xc9418082870a72 0x12242b080c5000a) (w 0x1914004860f004a 0x1a9200ac003006a 0xc021401d8056 0x2dc017801c8077)) (q (w 0x5403982610226 0x19f200ec003006a 0xe9c0af82eb094a 0xec03486310ca2) (w 0x742f782510af2 0x183c32280150c4e 0xc01280350012 0x56001824a8013))) (q (q (w 0x2e200ec0030489 0xc06640258006 0xd60018268805f 0xa9201dc0030461) (w 0xc347403f8006 0x11600181e48087 0xaf2023c0030575 0xc166404b8006)) (q (w 0x13e001828a809b 0xc02029c0030151 0xc18240558006 0x166001821a80af) (w 0x1fa02dc00303a9 0xc18f405d8006 0x19e001832480bf 0x872036c00304b1)))) (q (q (q (w 0xc06b406f8006 0x1ce001814a80e3 0xa6201bc003006d 0xc03b40758006) (w 0x1ee00182e080ef 0x18a03fc0030189 0xc08940638006 0x1600180048103)) (q (w 0x3a042c0030115 0xc09d400f8006 0x23600180b68117 0xa1a04bc0030221) (w 0xc00940998006 0xe00180fc8027 0x242aa802b00f5 0x1ee04b808d0102))) (q (q (w 0x20402a808b0065 0x22e057856080ab 0x2042b0802b00a9 0xae03d8477011a) (w 0xac00482650c35 0x8ac132802a80ab 0x24404f402b80aa 0x20c022c10f008a)) (q (w 0x23404080090bc6 0x1142f280dd0056 0xac040808d0106 0x2430d82630057) (w 0x15623b8560808b 0x11601680dd0089 0x242f180050aa9 0x14100407b808a)))))))) (q (q (q (q (q (w 0x1ec022800900aa 0xae133802a808b 0x11202ac0450c4e 0x37402a402b8056) (w 0x26004802b0c36 0xca015c35f00c5 0xca022c05f009e 0x52012c025005e)) (q (w 0x11200ac02f010a 0x11604880950096 0x13e00982b104a6 0xcc01780850039) (w 0xe3c01f401d80be 0x1e1018006805f 0x18406186db060e 0x7f201fc0090082))) (q (q (w 0x156036800908ea 0xd4281801909c1 0x40432282af078a 0xc2bc8539009e) (w 0x158430d804300ae 0x6cc02a86490bde 0xb402483d100da 0x241da40038a9e)) (q (w 0xe001803588e6 0x6cc0538065019d 0x14423080b480ab 0x12c02c801d0932) (w 0x123400e404b8082 0x2d4235846f00a2 0x10402580890426 0x49c0438028803b)))) (q (q (q (w 0xbac21480330036 0xe54307804d06f2 0x18f40748253003a 0x4c0fa801500ea) (w 0x8e41a5839d0012 0x163c0ca80d50536 0x3a402483d1009e 0x11403a85ef02d6)) (q (w 0xdfa009c02d03ea 0x34012805b05fa 0x12c04480b500a2 0x8c1bb400d8082) (w 0x13ec07384d90a22 0x13417584290032 0x341ca860f00f2 0x38c28183e9073a))) (q (q (w 0xf4400980d3011e 0x192430080e90092 0x542f7816b0c7a 0x7d402280750af2) (w 0x193c3228009005a 0xe016800300aa 0x2400183b508e6 0x17401580268007)) (q (w 0x26400f87210a86 0x191400480650c1e 0x11c060802100d6 0x1584021800f00ce) (w 0xf4403680650bde 0xb40d980490006 0x1942f840138012 0x4c13080198bde))))) (q (q (q (q (w 0x186a009c003005a 0xc0d980130282 0x98c1da4013805a 0x11d42f7401b8012) (w 0x4c001801b0bd2 0xf42b040038012 0x6e037864e8027 0xe742c780d50471)) (q (w 0xdc03986250292 0xec03284b501de 0xc00280130036 0xa002c02d0092) (w 0x2400283b500e2 0x140388010800b 0x18fa001c003005a 0x16004863d0466))) (q (q (w 0x12001c003020d 0x16004863d08e6 0x3ea008c0250c09 0xc1f186270322) (w 0xe400d8018803b 0x5e23b83e3002e 0x16400880930019 0x38c027400d8966)) (q (w 0x6e1ec84328023 0x1b401780650015 0x1dc01f40138026 0x3b200fc38b0ac2) (w 0xc403b81fb000e 0x1a40208369003e 0xba003c0090716 0xe2c03f80610216)))) (q (q (q (w 0x4c24480070116 0xe34373400780d2 0x54003808b00fe 0x32003c00900d2) (w 0x11ec32740098016 0x1a40028009001b 0xc00e800704ca 0x4c4084832e8013)) (q (w 0x34427f81c3025e 0x10a417580f30726 0x191406a860f0c02 0x354151801b09d2) (w 0x15e42c781ff07b2 0x2c029801100b2 0x5400780050966 0x1c004826500d2))) (q (q (w 0x994006801d0006 0xc00e8005000e 0x6cc23a861a800f 0x1c01a801d000a) (w 0x6403e864e800f 0x74003847b002e 0x12004c0050006 0x11ec099400b88ea)) (w 0x141f180090002 0x60038003003a 0x800b0ca1 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h81 h91 h120 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2704203 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),Z2476,(R Z4097 u124 124)⟩,⟨Z334,Z1530,(R u58 (R u57 Z2954 57) 58),Z334⟩,⟨(R Z614 u92 92),Z1866,Z3756,(R Z614 u92 92)⟩,⟨Z814,(R Z2169 u122 122),Z3966,Z814⟩⟩,⟨⟨(R u65 Z71 65),Z1199,(R (R Z2616 u49 49) u59 59),(R Z4124 u107 107)⟩,⟨(R (R Z455 u89 89) u105 105),Z1553,(R (R Z3237 u59 59) u61 61),(R (R Z455 u89 89) u105 105)⟩,⟨Z694,(R u37 Z1907 37),Z3874,Z694⟩,⟨Z923,Z2341,Z4006,Z923⟩⟩,⟨⟨Z158,Z1288,(R u37 (R u21 Z2716 21) 37),(R Z4147 u127 127)⟩,⟨Z499,Z1648,Z3325,Z499⟩,⟨Z773,(R u101 Z1995 101),Z3910,Z773⟩,⟨Z989,Z2373,(R Z4033 u127 127),Z989⟩⟩,⟨⟨Z187,(R u28 Z1411 28),(R u120 Z2900 120),Z187⟩,⟨(R u91 Z546 91),Z1758,Z3586,(R u91 Z546 91)⟩,⟨Z791,(R u120 Z2049 120),(R Z3937 u124 124),Z791⟩,⟨(R Z1041 u92 92),(R (R Z2434 u107 107) u127 127),Z4067,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2484,Z4103⟩,⟨Z346,Z1537,Z3158,Z346⟩,⟨Z619,Z1870,Z3762,Z619⟩,⟨Z820,(R (R Z2195 u44 44) u59 59),(R Z3971 u107 107),Z820⟩⟩,⟨⟨(R u65 Z115 65),Z1216,Z2650,(R Z4131 u107 107)⟩,⟨Z470,Z1582,Z3270,Z470⟩,⟨Z718,(R u101 Z1934 101),Z3883,Z718⟩,⟨Z927,Z2348,Z4019,Z927⟩⟩,⟨⟨Z172,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u120 Z2790 120),(R Z4156 u124 124)⟩,⟨Z503,(R Z1657 u92 92),Z3388,Z503⟩,⟨Z777,Z2009,Z3922,Z777⟩,⟨(R u28 Z1007 28),Z2382,Z4038,(R u28 Z1007 28)⟩⟩,⟨⟨Z261,(R u28 (R Z1418 u27 27) 28),(R u120 Z2907 120),Z261⟩,⟨Z565,Z1770,Z3652,Z565⟩,⟨Z795,(R u120 Z2054 120),Z3943,Z795⟩,⟨(R u85 Z1066 85),(R Z2458 u44 44),Z4071,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2541,Z4112⟩,⟨Z399,Z1541,Z3204,Z399⟩,⟨Z647,(R u101 Z1891 101),Z3789,Z647⟩,⟨Z824,Z2267,Z3979,Z824⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2657,(R Z4138 u124 124)⟩,⟨Z488,(R u91 Z1591 91),Z3283,Z488⟩,⟨Z749,(R u101 Z1938 101),Z3897,Z749⟩,⟨(R Z934 u81 81),Z2361,Z4023,(R Z934 u81 81)⟩⟩,⟨⟨Z177,(R u123 (R u91 Z1387 91) 123),Z2804,(R (R Z4166 u124 124) u127 127)⟩,⟨Z507,Z1712,Z3451,Z507⟩,⟨Z781,Z2022,Z3927,Z781⟩,⟨Z1019,Z2388,Z4042,Z1019⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1496 u89 89) u125 125),(R u120 Z2911 120),(R Z298 u69 69)⟩,⟨Z596,(R (R Z1815 u107 107) u115 115),Z3670,Z596⟩,⟨Z805,Z2059,Z3949,Z805⟩,⟨(R u85 Z1103 85),Z2464,Z4077,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,(R (R Z2589 u113 113) u122 122),Z4119⟩,⟨Z403,Z1545,(R (R Z3209 u122 122) u125 125),Z403⟩,⟨(R Z666 u69 69),(R u101 Z1896 101),Z3848,(R Z666 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2311 101),Z3987,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z139,(R u120 Z1224 120),(R u120 Z2686 120),Z4142⟩,⟨Z495,Z1630,(R u120 Z3310 120),Z495⟩,⟨Z760,(R u101 Z1985 101),Z3905,Z760⟩,⟨Z968,Z2368,(R Z4027 u115 115),Z968⟩⟩,⟨⟨Z183,(R u28 Z1407 28),(R (R Z2858 u115 115) u127 127),Z183⟩,⟨Z539,Z1752,Z3505,Z539⟩,⟨Z786,(R u120 Z2043 120),Z3931,Z786⟩,⟨(R Z1036 u92 92),Z2401,Z4048,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z323 u5 5),Z1516,(R u58 (R u57 Z2950 57) 58),(R Z323 u5 5)⟩,⟨Z604,(R Z1842 u44 44),Z3719,Z604⟩,⟨Z810,(R (R Z2164 u105 105) u122 122),(R Z3958 u124 124),Z810⟩,⟨(R u85 Z1108 85),Z2468,(R Z4084 u107 107),(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2477,(R Z4098 u124 124)⟩,⟨Z335,Z1532,(R u58 (R u57 Z2955 57) 58),Z335⟩,⟨(R Z615 u92 92),Z1867,Z3758,(R Z615 u92 92)⟩,⟨Z815,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3968,Z815⟩⟩,⟨⟨Z88,Z1213,(R (R Z2618 u49 49) u59 59),(R Z4125 u107 107)⟩,⟨Z459,Z1563,Z3264,Z459⟩,⟨Z697,(R u37 Z1909 37),Z3875,Z697⟩,⟨Z924,Z2342,(R Z4011 u124 124),Z924⟩⟩,⟨⟨Z159,Z1331,(R u101 (R u85 Z2736 85) 101),(R Z4148 u115 115)⟩,⟨Z500,(R Z1653 u92 92),Z3327,Z500⟩,⟨Z774,(R u101 Z1996 101),(R Z3915 u124 124),Z774⟩,⟨(R u28 Z994 28),Z2374,Z4035,(R u28 Z994 28)⟩⟩,⟨⟨Z188,(R u28 Z1412 28),(R u120 Z2901 120),Z188⟩,⟨(R u91 Z550 91),Z1761,Z3614,(R u91 Z550 91)⟩,⟨Z792,(R u120 Z2051 120),Z3938,Z792⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2435,Z4068,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1166 85),Z2485,Z4106⟩,⟨(R Z349 u69 69),Z1538,(R Z3182 u61 61),(R Z349 u69 69)⟩,⟨Z621,(R u37 (R Z1888 u5 5) 37),Z3763,Z621⟩,⟨Z821,Z2260,Z3972,Z821⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1217 120),Z2651,(R (R Z4132 u107 107) u127 127)⟩,⟨Z471,(R u91 Z1584 91),Z3271,Z471⟩,⟨Z723,(R u101 Z1935 101),Z3885,Z723⟩,⟨Z929,Z2356,Z4020,Z929⟩⟩,⟨⟨Z174,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u120 Z2793 120),(R Z4157 u124 124)⟩,⟨Z504,(R Z1658 u92 92),Z3424,Z504⟩,⟨Z778,Z2011,Z3923,Z778⟩,⟨Z1012,Z2383,Z4039,Z1012⟩⟩,⟨⟨Z284,(R u85 Z1475 85),(R u120 Z2908 120),Z284⟩,⟨(R Z587 u44 44),Z1773,Z3654,(R Z587 u44 44)⟩,⟨Z796,Z2055,Z3944,Z796⟩,⟨(R u85 Z1068 85),(R Z2460 u44 44),(R Z4072 u115 115),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),Z2583,(R Z4114 u107 107)⟩,⟨Z400,Z1542,(R (R Z3205 u122 122) u125 125),Z400⟩,⟨Z648,(R u101 Z1892 101),Z3791,Z648⟩,⟨Z825,(R (R Z2270 u107 107) u124 124),(R Z3980 u127 127),Z825⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1221 120),Z2661,Z4139⟩,⟨Z489,(R u91 Z1596 91),(R u120 Z3304 120),Z489⟩,⟨Z752,(R u101 Z1939 101),Z3900,Z752⟩,⟨Z936,Z2362,(R Z4024 u107 107),Z936⟩⟩,⟨⟨Z178,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2806,(R Z4167 u127 127)⟩,⟨Z512,Z1726,Z3458,Z512⟩,⟨Z783,Z2024,Z3928,Z783⟩,⟨Z1027,Z2389,(R Z4043 u115 115),Z1027⟩⟩,⟨⟨Z300,Z1500,(R u58 (R u57 Z2947 57) 58),Z300⟩,⟨Z598,(R (R Z1817 u107 107) u115 115),Z3707,Z598⟩,⟨Z807,Z2117,Z3950,Z807⟩,⟨(R u85 Z1104 85),Z2465,(R Z4078 u127 127),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1187,(R Z2590 u113 113),(R Z4121 u124 124)⟩,⟨Z404,Z1546,(R Z3210 u122 122),Z404⟩,⟨(R Z668 u69 69),(R u101 Z1898 101),Z3854,(R Z668 u69 69)⟩,⟨Z883,(R (R Z2325 u105 105) u125 125),Z3990,Z883⟩⟩,⟨⟨Z141,(R u120 Z1226 120),Z2689,Z4143⟩,⟨Z496,Z1635,(R (R Z3313 u124 124) u127 127),Z496⟩,⟨Z761,(R u101 Z1986 101),Z3906,Z761⟩,⟨(R u91 Z970 91),Z2369,Z4029,(R u91 Z970 91)⟩⟩,⟨⟨Z184,(R u28 Z1408 28),(R u120 Z2886 120),Z184⟩,⟨(R u91 Z541 91),Z1753,Z3508,(R u91 Z541 91)⟩,⟨Z787,(R u120 Z2045 120),Z3932,Z787⟩,⟨(R Z1037 u92 92),Z2412,(R Z4049 u127 127),(R Z1037 u92 92)⟩⟩,⟨⟨Z331,Z1519,(R u58 (R u57 Z2951 57) 58),Z331⟩,⟨Z606,(R Z1843 u44 44),Z3721,Z606⟩,⟨Z811,(R (R Z2166 u105 105) u122 122),Z3959,Z811⟩,⟨(R u85 Z1109 85),Z2472,Z4086,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),Z2479,Z4099⟩,⟨Z336,Z1533,(R u58 (R u57 Z2956 57) 58),Z336⟩,⟨(R Z616 u92 92),Z1868,Z3759,(R Z616 u92 92)⟩,⟨Z816,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3969,Z816⟩⟩,⟨⟨(R u1 Z100 1),Z1214,Z2647,(R Z4128 u107 107)⟩,⟨Z460,Z1569,Z3267,Z460⟩,⟨Z707,(R u101 Z1932 101),Z3880,Z707⟩,⟨Z925,Z2344,Z4013,Z925⟩⟩,⟨⟨Z160,(R (R Z1335 u89 89) u92 92),(R u101 (R u85 Z2742 85) 101),(R (R Z4151 u115 115) u124 124)⟩,⟨Z501,(R Z1654 u92 92),Z3328,Z501⟩,⟨Z775,(R u101 Z1998 101),Z3916,Z775⟩,⟨(R u28 Z997 28),Z2377,Z4036,(R u28 Z997 28)⟩⟩,⟨⟨Z189,(R u28 Z1413 28),(R u120 Z2902 120),Z189⟩,⟨(R u91 Z555 91),Z1763,Z3619,(R u91 Z555 91)⟩,⟨Z793,Z2052,(R Z3939 u127 127),Z793⟩,⟨(R u85 Z1060 85),(R Z2456 u44 44),(R Z4069 u107 107),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),Z2486,(R Z4107 u115 115)⟩,⟨(R Z352 u69 69),Z1539,Z3199,(R Z352 u69 69)⟩,⟨Z622,(R u101 Z1889 101),Z3764,Z622⟩,⟨Z822,Z2262,Z3973,Z822⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1218 120),Z2655,Z4133⟩,⟨Z472,(R u91 Z1585 91),Z3274,Z472⟩,⟨Z724,(R u101 Z1936 101),Z3886,Z724⟩,⟨(R Z930 u81 81),Z2358,Z4021,(R Z930 u81 81)⟩⟩,⟨⟨Z175,(R u123 (R u91 Z1385 91) 123),(R u120 Z2794 120),Z4159⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z3432,Z505⟩,⟨Z779,Z2016,Z3925,Z779⟩,⟨Z1016,Z2385,(R Z4040 u107 107),Z1016⟩⟩,⟨⟨Z287,(R u85 Z1481 85),(R u120 Z2909 120),Z287⟩,⟨Z592,Z1798,Z3663,Z592⟩,⟨Z797,(R u120 Z2056 120),Z3946,Z797⟩,⟨(R u85 Z1073 85),(R Z2461 u44 44),Z4074,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1171 85),Z2586,Z4115⟩,⟨Z401,Z1543,(R (R Z3206 u122 122) u125 125),Z401⟩,⟨Z657,(R u101 Z1894 101),Z3820,Z657⟩,⟨Z826,(R (R Z2274 u107 107) u124 124),Z3981,Z826⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2667,(R Z4140 u127 127)⟩,⟨Z491,(R Z1603 u127 127),(R u120 Z3305 120),Z491⟩,⟨Z753,(R u101 Z1940 101),Z3901,Z753⟩,⟨(R Z957 u27 27),Z2366,Z4025,(R Z957 u27 27)⟩⟩,⟨⟨Z181,(R u28 Z1405 28),(R Z2830 u56 56),Z181⟩,⟨Z519,Z1728,Z3463,Z519⟩,⟨Z784,Z2029,Z3929,Z784⟩,⟨Z1028,Z2390,Z4045,Z1028⟩⟩,⟨⟨Z305,Z1512,(R u58 (R u57 Z2948 57) 58),Z305⟩,⟨Z600,Z1818,Z3708,Z600⟩,⟨Z808,(R (R Z2139 u41 41) u44 44),Z3952,Z808⟩,⟨(R u85 Z1106 85),Z2466,Z4081,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1193,(R (R Z2591 u113 113) u122 122),Z4122⟩,⟨Z405,Z1547,(R (R Z3232 u59 59) u61 61),Z405⟩,⟨(R Z669 u69 69),(R u101 Z1901 101),Z3861,(R Z669 u69 69)⟩,⟨Z920,Z2329,Z3995,Z920⟩⟩,⟨⟨Z150,(R u120 Z1227 120),(R u120 Z2692 120),(R Z4145 u124 124)⟩,⟨Z497,Z1640,Z3319,Z497⟩,⟨Z771,(R u101 Z1987 101),Z3907,Z771⟩,⟨(R u91 Z979 91),Z2371,(R Z4031 u124 124),(R u91 Z979 91)⟩⟩,⟨⟨Z185,(R u28 Z1409 28),(R u120 Z2897 120),Z185⟩,⟨Z543,Z1754,Z3521,Z543⟩,⟨Z789,Z2046,(R Z3933 u115 115),Z789⟩,⟨(R Z1039 u92 92),Z2417,Z4065,(R Z1039 u92 92)⟩⟩,⟨⟨Z332,Z1527,(R u58 (R u57 Z2952 57) 58),Z332⟩,⟨Z609,Z1859,Z3722,Z609⟩,⟨Z812,(R (R Z2167 u105 105) u122 122),Z3963,Z812⟩,⟨(R u85 Z1110 85),Z2473,Z4087,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),Z2482,Z4100⟩,⟨Z344,Z1536,(R u58 Z2972 58),Z344⟩,⟨(R Z617 u92 92),Z1869,Z3760,(R Z617 u92 92)⟩,⟨Z819,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3970,Z819⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1215 120),Z2649,(R (R Z4130 u107 107) u124 124)⟩,⟨Z466,(R u91 Z1580 91),Z3268,Z466⟩,⟨Z709,(R u101 Z1933 101),Z3881,Z709⟩,⟨Z926,Z2345,Z4017,Z926⟩⟩,⟨⟨Z161,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2753,(R Z4152 u115 115)⟩,⟨Z502,(R Z1655 u92 92),Z3339,Z502⟩,⟨Z776,(R u101 Z2000 101),Z3920,Z776⟩,⟨(R u28 Z1006 28),Z2379,Z4037,(R u28 Z1006 28)⟩⟩,⟨⟨Z190,(R u28 Z1414 28),(R u120 Z2906 120),Z190⟩,⟨(R Z560 u107 107),Z1765,Z3620,(R Z560 u107 107)⟩,⟨Z794,(R u120 Z2053 120),Z3940,Z794⟩,⟨(R u85 Z1062 85),(R Z2457 u44 44),Z4070,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1168 85),Z2487,(R Z4111 u124 124)⟩,⟨Z353,Z1540,Z3200,Z353⟩,⟨Z645,(R u101 Z1890 101),Z3787,Z645⟩,⟨Z823,Z2264,(R Z3978 u124 124),Z823⟩⟩,⟨⟨(R u65 Z118 65),Z1219,Z2656,Z4136⟩,⟨Z477,Z1587,Z3280,Z477⟩,⟨Z747,(R u101 Z1937 101),Z3896,Z747⟩,⟨(R Z932 u81 81),Z2359,Z4022,(R Z932 u81 81)⟩⟩,⟨⟨Z176,(R u123 (R u91 Z1386 91) 123),Z2797,(R Z4165 u124 124)⟩,⟨Z506,(R u101 (R u65 Z1698 65) 101),Z3439,Z506⟩,⟨Z780,Z2018,Z3926,Z780⟩,⟨Z1018,Z2387,Z4041,Z1018⟩⟩,⟨⟨Z288,(R u85 Z1487 85),(R u120 Z2910 120),Z288⟩,⟨Z595,(R (R Z1812 u107 107) u115 115),Z3668,Z595⟩,⟨Z804,(R u120 Z2057 120),Z3948,Z804⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2462,(R Z4076 u124 124),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1180,(R (R Z2588 u113 113) u122 122),Z4116⟩,⟨Z402,Z1544,(R (R Z3207 u122 122) u125 125),Z402⟩,⟨(R Z665 u69 69),(R u101 Z1895 101),Z3830,(R Z665 u69 69)⟩,⟨Z827,(R u101 Z2304 101),Z3983,Z827⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1223 120),(R u120 Z2685 120),(R Z4141 u115 115)⟩,⟨Z492,Z1606,Z3306,Z492⟩,⟨Z755,Z1958,Z3903,Z755⟩,⟨(R u91 Z967 91),Z2367,Z4026,(R u91 Z967 91)⟩⟩,⟨⟨Z182,(R u28 Z1406 28),(R u120 Z2842 120),Z182⟩,⟨(R Z533 u27 27),Z1749,Z3467,(R Z533 u27 27)⟩,⟨Z785,Z2042,(R Z3930 u107 107),Z785⟩,⟨Z1031,Z2392,(R Z4047 u124 124),Z1031⟩⟩,⟨⟨Z308,Z1513,(R u58 (R u57 Z2949 57) 58),Z308⟩,⟨Z602,Z1837,Z3716,Z602⟩,⟨Z809,Z2161,Z3953,Z809⟩,⟨(R u85 Z1107 85),Z2467,Z4082,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1196,(R (R Z2615 u49 49) u59 59),(R Z4123 u127 127)⟩,⟨(R u65 Z434 65),Z1550,(R (R Z3234 u59 59) u61 61),(R u65 Z434 65)⟩,⟨Z671,(R u101 (R Z1904 u69 69) 101),Z3868,Z671⟩,⟨Z922,Z2333,Z4001,Z922⟩⟩,⟨⟨Z156,(R u120 Z1228 120),(R (R Z2697 u115 115) u124 124),Z4146⟩,⟨Z498,Z1646,Z3321,Z498⟩,⟨Z772,(R u101 Z1988 101),Z3909,Z772⟩,⟨(R (R Z985 u81 81) u115 115),Z2372,Z4032,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨Z186,(R u28 Z1410 28),(R u120 Z2899 120),Z186⟩,⟨(R u91 Z544 91),Z1755,Z3524,(R u91 Z544 91)⟩,⟨Z790,(R u120 Z2047 120),Z3935,Z790⟩,⟨(R Z1040 u92 92),(R (R Z2429 u107 107) u127 127),Z4066,(R Z1040 u92 92)⟩⟩,⟨⟨Z333,Z1529,(R u58 (R u57 Z2953 57) 58),Z333⟩,⟨(R Z612 u92 92),Z1865,Z3724,(R Z612 u92 92)⟩,⟨Z813,(R (R Z2168 u105 105) u122 122),Z3964,Z813⟩,⟨Z1129,Z2474,Z4094,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
