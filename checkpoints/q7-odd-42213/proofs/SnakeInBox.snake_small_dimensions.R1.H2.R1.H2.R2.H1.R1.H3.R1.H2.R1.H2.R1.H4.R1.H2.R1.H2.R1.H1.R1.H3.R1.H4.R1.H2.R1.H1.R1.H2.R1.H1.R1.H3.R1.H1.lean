import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2678450 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11879702671) (lf 14967070931) (lf 3522871)) (node (lf 96216999387271) (lf 68723570810909) (lf 6913040483) (lf 3506553)) (node (lf 88520954929301) (lf 56630687883271) (lf 138554371571884) (lf 123157382692916)) (node (lf 106113677861009) (lf 53331750412305) (lf 1007707) (lf 106113677861009))) (node (node (lf 11074183301) (lf 1466419) (lf 68725987057693) (lf 3293515)) (node (lf 14161240211) (lf 139100905971869) (lf 9003056068993060733092) (lf 86871082516496)) (node (lf 981886983818403986) (lf 57729796874311) (lf 13651140117477859147826) (lf 123158724870216)) (node (lf 810742502202318980) (lf 14430150867) (lf 9445872510601273245884) (lf 810742502202318980))) (node (node (lf 1122313) (lf 1098981675319574676) (lf 9298154428528259072156) (lf 3490139)) (node (lf 117108257235091) (lf 141300197744801) (lf 9076870068535266164902) (lf 1245208)) (node (lf 86441664369572614550798358) (lf 14631420108) (lf 8121131109) (lf 126458870415456)) (node (lf 97318121808009) (lf 1098999269653250196) (lf 3252619) (lf 97318121808009))) (node (node (lf 110511187435657) (lf 532505) (lf 123710025195679) (lf 3424615)) (node (lf 5838675991) (lf 55531042086981) (lf 128108608430249) (lf 109961766567966)) (node (lf 53330676293661) (lf 5436465223) (lf 16443416757) (lf 53330676293661)) (node (lf 7315267629) (lf 48934106603545) (lf 3408159) (lf 7315267629)))) (node (node (node (lf 9798992004) (lf 16040452263) (lf 9224371956933029675162) (lf 3178813)) (node (lf 927837190414786694) (lf 106115557187741) (lf 59930162520101) (lf 3391869)) (node (lf 84122707067016) (lf 127007486189767) (lf 1648378493358686254) (lf 136351522422836)) (node (lf 55528357437477) (lf 123709085573265) (lf 2072701) (lf 55528357437477))) (node (node (lf 1105927) (lf 417811) (lf 123709890978005) (lf 3424597)) (node (lf 29139004465171) (lf 516155) (lf 61029942616135) (lf 1179664)) (node (lf 33537051025429) (lf 128107132035271) (lf 2007251) (lf 136352864600136)) (node (lf 6912548903) (lf 14430134419) (lf 210014103650366) (lf 6912548903))) (node (node (lf 40133852274697) (lf 417831) (lf 6510338139) (lf 3440993)) (node (lf 86321931657349) (lf 141300197630113) (lf 57731273498697) (lf 105563585773596)) (node (lf 7010483411371519295630) (lf 7315628109) (lf 8389566517) (lf 126459138850916)) (node (lf 792726454291169416) (lf 12617969311018801217558) (lf 3416479) (lf 792726454291169416))) (node (node (lf 24740957921293) (lf 991257) (lf 1008928926708908190) (lf 3211631)) (node (lf 5838659591) (lf 117111478853765) (lf 136904835670185) (lf 125354929586206)) (node (lf 88521357631633) (lf 7449731143) (lf 2039929) (lf 88521357631633)) (node (lf 15906250925) (lf 66526426882121) (lf 3309861) (lf 15906250925)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 53332555816989) (lf 3227975)) (node (lf 7674638256168252850312) (lf 106115557138605) (lf 107598678076771388835266596) (lf 3539325)) (node (lf 17044376608787) (lf 127007083520135) (lf 958547) (lf 117660629778496)) (node (lf 99517413531813) (lf 941365585509941392) (lf 114852565098911132447113276) (lf 99517413531813))) (node (node (lf 11208302727) (lf 33538661834773) (lf 139103322218709) (lf 3408215)) (node (lf 46730922074117) (lf 106115691307167) (lf 13208364209916567371814) (lf 98966247473176)) (node (lf 85837127663781805736280076) (lf 8560226109437932765320) (lf 2023635) (lf 1736788)) (node (lf 127005338443943) (lf 102762974726248130400632852) (lf 141304224555201) (lf 127005338443943))) (node (node (lf 110511187370119) (lf 319511) (lf 6510338079) (lf 3342691)) (node (lf 117108257235077) (lf 1153027620231053472) (lf 66527500738633) (lf 123155772080156)) (node (lf 18144022470681) (lf 14027432077) (lf 16712114405) (lf 138553901154406)) (node (lf 1044931881915941000) (lf 1108007568553951430) (lf 3522835) (lf 1044931881915941000))) (node (node (lf 112710479126669) (lf 4228358203) (lf 12986944728738600517664) (lf 3359091)) (node (lf 118208171548823) (lf 954875284611965060) (lf 68726792429645) (lf 138549069316126)) (node (lf 106113677910169) (lf 16040730831) (lf 140754200477940) (lf 106113677910169)) (node (lf 12684992653) (lf 53332287332377) (lf 3309867) (lf 12684992653)))) (node (node (node (lf 13221568645) (lf 106114751766697) (lf 53332555767885) (lf 3490121)) (node (lf 82814444134824463330082835) (lf 139101174472877) (lf 128108474179749) (lf 3441023)) (node (lf 102815008792731) (lf 963883583378350214) (lf 1007667) (lf 1572928)) (node (lf 99517413499013) (lf 6107603027) (lf 9445872513900345131196) (lf 99517413499013))) (node (node (lf 11208417415) (lf 93091568025196665124454420) (lf 139103053717709) (lf 3539287)) (node (lf 46732801122309) (lf 1581121) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 6936696433977169445004) (lf 181425459019852) (lf 1859795) (lf 1753174)) (node (lf 1384489) (lf 1098999269653364932) (lf 1157563659344150720) (lf 1384489))) (node (node (lf 92919001325701) (lf 434217) (lf 6376054863) (lf 3457381)) (node (lf 117110136283269) (lf 55530505183301) (lf 128108608659657) (lf 136349911810076)) (node (lf 53328528793625) (lf 15906611405) (lf 16980549845) (lf 53328528793625)) (node (lf 1532077) (lf 1108007568553853078) (lf 3375389) (lf 1532077))) (node (node (lf 17043571204103) (lf 9224227824150620029082) (lf 141302345375905) (lf 3375481)) (node (lf 963857191810515078) (lf 47834058006599) (lf 139104127590605) (lf 136350717116456)) (node (lf 106113677893785) (lf 13893165199) (lf 2056315) (lf 106113677893785)) (node (lf 1433647) (lf 1794139) (lf 3522869) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 16040468655) (lf 16846151899) (lf 3227961)) (node (lf 96217938927759) (lf 68723570745373) (lf 194620404039779) (lf 3187075)) (node (lf 88520954929289) (lf 12027664488512367419398) (lf 1957999) (lf 125356405981236)) (node (lf 123708011454617) (lf 53331750395921) (lf 1007675) (lf 123708011454617))) (node (node (lf 13221666949) (lf 434227) (lf 68725718556749) (lf 3342667)) (node (lf 7748434236364146507923) (lf 1564735) (lf 9003074083391570215076) (lf 109960827043856)) (node (lf 981886983952621714) (lf 99135754527527676485877828) (lf 2023669) (lf 125357748158536)) (node (lf 1026915284316102788) (lf 14698586323) (lf 210014909087838) (lf 1026915284316102788))) (node (node (lf 40133315338247) (lf 1098977826827436180) (lf 9298167940976408625308) (lf 3318163)) (node (lf 99516339626131) (lf 106115557105825) (lf 9076870067985174806694) (lf 136349643374616)) (node (lf 86441664369572614550798350) (lf 1679437) (lf 8121131093) (lf 1835104)) (node (lf 128104984289445) (lf 1761367) (lf 3293443) (lf 128104984289445))) (node (node (lf 110512261177481) (lf 991297) (lf 123710025162959) (lf 3457383)) (node (lf 5838659603) (lf 117111747322053) (lf 136904835899593) (lf 116558836432926)) (node (lf 53328528744465) (lf 6376005711) (lf 16712130791) (lf 53328528744465)) (node (lf 7315234853) (lf 53332287348809) (lf 3440927) (lf 7315234853)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 1810525) (lf 3350935)) (node (lf 114910844690577) (lf 139101174472891) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 87971199107208) (lf 113812943986823) (lf 16040902862) (lf 138550545711156)) (node (lf 55528894341157) (lf 123709085556937) (lf 68727732019293) (lf 55528894341157))) (node (node (lf 4764917767) (lf 12550840499) (lf 139103322218715) (lf 3473749)) (node (lf 46731190509587) (lf 516143) (lf 61029808365639) (lf 136349106503696)) (node (lf 51129237069845) (lf 128106595147913) (lf 2007219) (lf 138551887888456)) (node (lf 6912598055) (lf 1744981) (lf 1720442135247568958) (lf 6912598055))) (node (node (lf 84122371432583) (lf 417815) (lf 6510338135) (lf 3490145)) (node (lf 99516339658901) (lf 869299194305052832) (lf 57731273498665) (lf 109961632350236)) (node (lf 8191075032088930599054) (lf 14027432133) (lf 7852564565) (lf 1867876)) (node (lf 1044931881915957412) (lf 12617996333166656798742) (lf 3547567) (lf 1044931881915957412))) (node (node (lf 42333143965709) (lf 8120606761) (lf 1004422578034032798) (lf 3309935)) (node (lf 87421443301523) (lf 125907571875973) (lf 1117020816129425608) (lf 126454441230366)) (node (lf 106113677910173) (lf 7449862223) (lf 1693419988130267224) (lf 106113677910173)) (node (lf 12684992677) (lf 48934106505241) (lf 3326245) (lf 12684992677)))) (node (node (node (lf 4630683653) (lf 106114751783081) (lf 68725718605909) (lf 3408201)) (node (lf 7674638256168252833928) (lf 106115557138589) (lf 107598678076773038304034852) (lf 3359103)) (node (lf 32437673631771) (lf 127008023109831) (lf 958515) (lf 123158187999296)) (node (lf 125905692598437) (lf 1008921229322190992) (lf 141304224522429) (lf 125905692598437))) (node (node (lf 13355786375) (lf 29140480991253) (lf 123709890928797) (lf 3424599)) (node (lf 46732801155093) (lf 105565935583390) (lf 13208337187768711561254) (lf 105563317338136)) (node (lf 85837127663780156267462668) (lf 1044945627757707400) (lf 2023603) (lf 136353669906516)) (node (lf 127004935774343) (lf 102762974708232082422267924) (lf 141303956119745) (lf 127004935774343))) (node (node (lf 110512261111943) (lf 4228276247) (lf 6376087639) (lf 3375461)) (node (lf 117110136316053) (lf 1153027620096835744) (lf 66527500738601) (lf 125354795368476)) (node (lf 18144022470673) (lf 14832738501) (lf 16712114389) (lf 2031736)) (node (lf 385069) (lf 999917328870719638) (lf 3178773) (lf 385069))) (node (node (lf 918820095555379332) (lf 94905178124558541550665754) (lf 12986944728738600452128) (lf 3391859)) (node (lf 118207768879239) (lf 1026932878649892996) (lf 68726792429613) (lf 98967321215016)) (node (lf 123705863954585) (lf 14027448463) (lf 136905708437736) (lf 123705863954585)) (node (lf 15906349229) (lf 66526426865737) (lf 3326251) (lf 15906349229)))) (node (node (node (lf 10000375941) (lf 106114751766673) (lf 68725987057749) (lf 3162443)) (node (lf 10134659219) (lf 139101174472861) (lf 9003074085041039229124) (lf 3506559)) (node (lf 837756402579759250) (lf 1035941177416278150) (lf 811091) (lf 136352327729216)) (node (lf 125906229502117) (lf 5704933395) (lf 9445872513900345000124) (lf 125906229502117))) (node (node (lf 13355901063) (lf 103915996995749) (lf 139103053717661) (lf 3359067)) (node (lf 83417800140907063963435012) (lf 4362575905) (lf 9076870068535266394278) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 1695949) (lf 1859763) (lf 136353804124246)) (node (lf 22542605918217) (lf 990909030104334484) (lf 3162371) (lf 22542605918217))) (node (node (lf 110511187370117) (lf 434201) (lf 6376054815) (lf 3506533)) (node (lf 6641530511650192507012) (lf 55531042054213) (lf 128108608659625) (lf 138548935098396)) (node (lf 53328528793617) (lf 14832738445) (lf 16980549813) (lf 53328528793617)) (node (lf 1532079) (lf 53332287348821) (lf 3391773) (lf 1532079))) (node (node (lf 25840603766799) (lf 1548349) (lf 1153045214564942032) (lf 3408249)) (node (lf 1253401) (lf 56630687899719) (lf 139104127590573) (lf 138549740404776)) (node (lf 123705863938201) (lf 16040845519) (lf 1024123) (lf 123705863938201)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 3424567) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 14967070875) (lf 3359035)) (node (lf 96217938911367) (lf 95507501207548606221221916) (lf 15504023779) (lf 3219847)) (node (lf 720660063086346376) (lf 12027736546106405347334) (lf 7449927759) (lf 126455917625396)) (node (lf 123708011454609) (lf 53331750363153) (lf 16980599003) (lf 123708011454609))) (node (node (lf 13221798021) (lf 3557187603) (lf 51132995575837) (lf 3375445)) (node (lf 1220629) (lf 532543) (lf 9003074085041038983332) (lf 123154966773776)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 2056437) (lf 126457259802696)) (node (lf 1026919682631049348) (lf 14295916691) (lf 210014909087806) (lf 1026919682631049348))) (node (node (lf 40133852209159) (lf 9002857884217955877012) (lf 1826911) (lf 3375457)) (node (lf 117108525670547) (lf 141300197728433) (lf 1908841) (lf 86871887822876)) (node (lf 86441664369572614550765582) (lf 7315529805) (lf 8389566565) (lf 136354475212896)) (node (lf 128104447385737) (lf 12617996333166656897094) (lf 3326211) (lf 128104447385737))) (node (node (lf 110512261243017) (lf 335897) (lf 122610245099679) (lf 3506535)) (node (lf 2080563207) (lf 125907840344261) (lf 136904835899561) (lf 117658348077086)) (node (lf 53330676293649) (lf 7449747535) (lf 16712130775) (lf 53330676293649)) (node (lf 7315365933) (lf 66526963769431) (lf 3473695) (lf 7315365933)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 53332555817045) (lf 3522881)) (node (lf 6493974569610265067656) (lf 103916399665309) (lf 107598678076773038304280612) (lf 3441021)) (node (lf 87971199090824) (lf 127008023060679) (lf 16040706222) (lf 109964048269376)) (node (lf 55528894275589) (lf 123709085556881) (lf 14020088513050675347548) (lf 55528894275589))) (node (node (lf 9597689991) (lf 12148170899) (lf 139103053766869) (lf 3490133)) (node (lf 46732801122323) (lf 516127) (lf 61029808365607) (lf 85772107743256)) (node (lf 33537319477269) (lf 1044949476249747652) (lf 2056439) (lf 123159530176596)) (node (lf 6912532487) (lf 102762974726248130400632900) (lf 141304224751841) (lf 6912532487))) (node (node (lf 92918464454791) (lf 516135) (lf 53332690001951) (lf 3514795)) (node (lf 117108525703317) (lf 1153027620231151792) (lf 66527500755017) (lf 116558702215196)) (node (lf 8191210140627843072142) (lf 14832771277) (lf 7852433461) (lf 138553766936676)) (node (lf 1044928033423917192) (lf 12617996332616565440534) (lf 3383707) (lf 1044928033423917192))) (node (node (lf 9887797121270329483268) (lf 11511308769137906745368) (lf 1843297) (lf 3342703)) (node (lf 118207768879251) (lf 125908377247941) (lf 1049465172316979368) (lf 1294366)) (node (lf 123705863954589) (lf 14027448519) (lf 1153058410315284712) (lf 123705863954589)) (node (lf 11611185293) (lf 53332287332425) (lf 3162411) (lf 11611185293)))) (node (node (node (lf 10000343173) (lf 97318524493969) (lf 51133398294557) (lf 3424585)) (node (lf 1543675923) (lf 139101174472885) (lf 130307766132933) (lf 3383707)) (node (lf 50029859676187) (lf 118211393151111) (lf 1007715) (lf 125357211287616)) (node (lf 99517145063557) (lf 1728595) (lf 139104127525053) (lf 99517145063557))) (node (node (lf 10134610055) (lf 4094074901) (lf 139103322218701) (lf 3473751)) (node (lf 46731190509573) (lf 105565935485086) (lf 128108608413863) (lf 109961363914776)) (node (lf 85837127663781805736230924) (lf 1044949476249747592) (lf 2056403) (lf 138552693194836)) (node (lf 95668787273862) (lf 102762974726246480931749908) (lf 141304157634784) (lf 95668787273862))) (node (node (lf 84122371432581) (lf 1396149972701069334) (lf 52232909938719) (lf 3391845)) (node (lf 99516339626117) (lf 1613893) (lf 66527500509225) (lf 126454307012636)) (node (lf 35736342749213) (lf 15906480325) (lf 16712114357) (lf 2064508)) (node (lf 163831125229612) (lf 1108007568553951382) (lf 3227925) (lf 163831125229612))) (node (node (lf 918828891648401540) (lf 12685107355) (lf 12986944727638820388896) (lf 3424627)) (node (lf 118208171532435) (lf 1026937276964839556) (lf 1639370194458083372) (lf 123156577386536)) (node (lf 106113677910161) (lf 14966972615) (lf 140754200477928) (lf 106113677910161)) (node (lf 15906218125) (lf 66526963769417) (lf 3375413) (lf 15906218125)))) (node (node (node (lf 11074117765) (lf 106114751733905) (lf 53332555767837) (lf 3195211)) (node (lf 10403094675) (lf 103915996946589) (lf 9003074085041039229092) (lf 3539327)) (node (lf 981871590655615122) (lf 1035945575865442438) (lf 811059) (lf 138551351017536)) (node (lf 125905692565637) (lf 6107619411) (lf 9445872513899808129212) (lf 125905692565637))) (node (node (lf 13356032135) (lf 846776247694688404) (lf 9298167940976811344028) (lf 3391835)) (node (lf 86321931657363) (lf 11806208975238779502624) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 8117414157133615890572) (lf 1794253) (lf 1728691) (lf 138552827412566)) (node (lf 92919941079177) (lf 1098999269653364884) (lf 3187075) (lf 92919941079177))) (node (node (lf 110512261111941) (lf 991285) (lf 6375989279) (lf 3359079)) (node (lf 1237015) (lf 46734143692805) (lf 136904835915977) (lf 98966650126366)) (node (lf 53328528777241) (lf 15906480269) (lf 16443547861) (lf 53328528777241)) (node (lf 12483674284) (lf 48934106603593) (lf 3440925) (lf 12483674284))) (node (node (lf 43432789811215) (lf 68723570860061) (lf 1153045214564941984) (lf 3424633)) (node (lf 2214797333) (lf 47833655336967) (lf 138554371768492) (lf 105565196386356)) (node (lf 106113677893777) (lf 1712209) (lf 8389615707) (lf 106113677893777)) (node (lf 11879702695) (lf 14967087323) (lf 3473719) (lf 11879702695))))) (node (node (node (node (lf 1204359) (lf 11745419407) (lf 14698569883) (lf 3440955)) (node (lf 113810124955783) (lf 106115557187765) (lf 1876069) (lf 3375485)) (node (lf 87971199107220) (lf 118211393167559) (lf 7449927727) (lf 1474612)) (node (lf 1351717) (lf 123709085573321) (lf 16980598971) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 483379) (lf 68725718556701) (lf 3391829)) (node (lf 46730922074131) (lf 4362592287) (lf 1892455) (lf 125353990062096)) (node (lf 33537319477275) (lf 99135754527527676485861384) (lf 2007267) (lf 1638472)) (node (lf 1368103) (lf 14698602707) (lf 210014908956734) (lf 1368103))) (node (node (lf 40133852209157) (lf 1098981675319459988) (lf 53332690034775) (lf 3408225)) (node (lf 117110136283283) (lf 141300197728417) (lf 66527500755045) (lf 98966515908636)) (node (lf 105014166282391) (lf 7315497029) (lf 8389566549) (lf 138553498501216)) (node (lf 128104984289417) (lf 12617996333166656897046) (lf 3350935) (lf 128104984289417))) (node (node (lf 7379454313395251101828) (lf 991273) (lf 122609976598687) (lf 3178861)) (node (lf 5838725143) (lf 125908377215173) (lf 128108474212521) (lf 123155906297886)) (node (lf 88521357631641) (lf 6375989319) (lf 16577781975) (lf 88521357631641)) (node (lf 11879686309) (lf 53332287348761) (lf 3522847) (lf 11879686309)))) (node (node (node (lf 4630618117) (lf 8781505959783715618958) (lf 68725987057755) (lf 3547567)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 107598678058756990325784612) (lf 3506557)) (node (lf 1269787) (lf 118210990497927) (lf 1007733) (lf 116561118134336)) (node (lf 10773132750418941878276) (lf 1008921229322191048) (lf 14020088513050675216444) (lf 10773132750418941878276))) (node (node (lf 10134560903) (lf 1482805) (lf 123709890928845) (lf 3359063)) (node (lf 46731190542357) (lf 106115691405471) (lf 13208364209916567371846) (lf 86871619387416)) (node (lf 85837127663781805736280084) (lf 936859236700815496) (lf 2023651) (lf 125358553464916)) (node (lf 96218610196615) (lf 102762089264516544363790356) (lf 141304224751809) (lf 96218610196615))) (node (node (lf 92919001325703) (lf 516119) (lf 6510338127) (lf 3228003)) (node (lf 99516071190661) (lf 1153027620231151776) (lf 66527500754985) (lf 117658213859356)) (node (lf 1318945) (lf 15906513101) (lf 16980582645) (lf 1884262)) (node (lf 1044931881915957384) (lf 122609976533143) (lf 3178765) (lf 1044931881915957384))) (node (node (lf 95118293082253) (lf 1531963) (lf 12986944728738600517712) (lf 3482023)) (node (lf 87421443301511) (lf 125908377182341) (lf 1941613) (lf 136350046027806)) (node (lf 88521357598865) (lf 14966989007) (lf 1153058410315284712) (lf 88521357598865)) (node (lf 15906218149) (lf 66526963769429) (lf 3244331) (lf 15906218149)))) (node (node (node (lf 11074084997) (lf 106114751783057) (lf 68725718605853) (lf 3457353)) (node (lf 1812111379) (lf 106115557073053) (lf 130307766132901) (lf 3408255)) (node (lf 87421711769747) (lf 127008023044231) (lf 1007699) (lf 126456722931776)) (node (lf 125906229469349) (lf 5839167571) (lf 9445872513900345131228) (lf 125906229469349))) (node (node (lf 13355835527) (lf 33538661720085) (lf 139103322218653) (lf 3490135)) (node (lf 46732801187861) (lf 105015844126878) (lf 131407143297191) (lf 116558433779736)) (node (lf 88521223397525) (lf 1044949476249731208) (lf 2056371) (lf 125358687682646)) (node (lf 126455515504774) (lf 102762974726248130400518164) (lf 141304157438144) (lf 126455515504774))) (node (node (lf 92918464454789) (lf 532533) (lf 6376087583) (lf 3424613)) (node (lf 117110136348821) (lf 46734412161093) (lf 136904835916005) (lf 1277980)) (node (lf 53328528793629) (lf 13758931085) (lf 16980549861) (lf 138555109113976)) (node (lf 1433773) (lf 1108003719927611542) (lf 3375385) (lf 1433773))) (node (node (lf 918828892453707908) (lf 12819325083) (lf 141302345474209) (lf 3252619)) (node (lf 118208171532423) (lf 1630279) (lf 1639378441399271468) (lf 1376296)) (node (lf 123708011454623) (lf 16040714439) (lf 140754200461544) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 53332287234073) (lf 3473717) (lf 8707709976289488437388)))) (node (node (node (lf 13221601413) (lf 797232803100295312) (lf 68725987057741) (lf 3244363)) (node (lf 12013723795) (lf 139100905971885) (lf 8707908163813707907236) (lf 85771570872336)) (node (lf 981886983952629915) (lf 1646665) (lf 679987) (lf 116561655005256)) (node (lf 125906229436549) (lf 5839151123) (lf 9335178535360133824700) (lf 125906229436549))) (node (node (lf 7305658333200028598407) (lf 1098981675319574692) (lf 9298167940976811278492) (lf 3440987)) (node (lf 99516071190675) (lf 106115691323553) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 34636831121435) (lf 1794255) (lf 8389599349) (lf 125359358771296)) (node (lf 128104447402149) (lf 1098995421161226388) (lf 3227907) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 532521) (lf 123710025195735) (lf 3408231)) (node (lf 47830836387863) (lf 55530236715013) (lf 136904835915945) (lf 105563719991326)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 16443547829) (lf 53328528777233)) (node (lf 3288703013) (lf 66526426882133) (lf 3522845) (lf 3288703013))) (node (node (lf 87420906365063) (lf 68723839311901) (lf 1153045214430625952) (lf 3449251)) (node (lf 84628054144109948558278664) (lf 56630687948871) (lf 130307430383788) (lf 109963242962996)) (node (lf 123708011454621) (lf 53331750412361) (lf 8389615675) (lf 123708011454621)) (node (lf 12819243183) (lf 14832853147) (lf 3506487) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d661fa83ef0e3d 0x1d6e17d83e30789 0x8f611e852b048d 0x169a3aec0d5032a) (w 0x1d86156875f8af6 0x169a3b1c397078d 0x138419847658a2e 0x14402d80088663)) (q (w 0x1da634586548ecf 0x16762d085250b39 0x18ba2d0c2930481 0x11443b0476b8d2a) (w 0x1dbe34586888edb 0x11c42c687718c8e 0x1dd6278841f0ee7 0x127e24f85270949))) (q (q (w 0xeee1e085290775 0xf061cb83dd0761 0x129605f80cf0011 0x1a1c3bbc6950d25) (w 0x116c2c785a70ef3 0x3bc004477b8af6 0x39c1e4477d81d6 0xf623bfc39707ba)) (q (w 0x9021e9c3d30a62 0xba41df43d98a46 0x14542d5478181b2 0x16bc2d687128f07) (w 0x1d1c2d9871c8f0b 0x1e262bb87878f0a 0x7723c5c1730215 0x42a158c2af0562)))) (q (q (q (w 0x1a2c2ed478d82e2 0x1a4c34a86788bb7 0x1e4606983bc8f1f 0x16b4274854f0aed) (w 0x1c04379870b0f27 0x18923cac7090dfe 0x12ba3cbc62f0d2a 0x148c2ba47838f06)) (q (w 0x5c437345758aee 0x1e6608585778306 0x1a4c3cdc6950c89 0x1e7e3cb83b28f3b) (w 0x19c62e686710a41 0x154c3d0c5630ae5 0x1e663cc87128f47 0x1e640c181730dbd))) (q (q (w 0x19bc31a47998216 0x13a42ba47a58cc6 0x1ea628d848e8f4f 0x191c3d5c68b0c4d) (w 0x1ebe273849a8f5b 0xf143cdc79b0c5d 0x192e326864a8f63 0x15c23d9c57b0b45)) (q (w 0x19fc31447b58a9e 0x172432384748c53 0xb8c1dc47b78c4e 0x93e12785a685c7) (w 0x169a3c8c5610f21 0x5e436247b9854a 0x1ef610c81dc8f77 0x1cca3dfc35d0b3d))))) (q (q (q (q (w 0x1cca384c70901a6 0x1cc23e0c54f0ab2 0x18823e1c70701a6 0x75419c85f10c86) (w 0x1f1e2b285708f8b 0x15ca3e4c22d0481 0xc3c00447cb89d2 0x1f3e14a859a8f9b)) (q (w 0x14441db47d18ab6 0x171c2f943af875e 0xe841de45f383aa 0x1f562c381dc8fa7) (w 0x1f5e239879d0ec1 0x1f66199834b0669 0x18aa3edc1e703b9 0xecc3eec6590cde))) (q (q (w 0x101423447df891e 0x1f8e15082408fc3 0x1f9611c851f0769 0x18b23dbc7b7076d) (w 0x60c37e462d8c9a 0x5e438947e78e02 0x59c37347e982f6 0x19fc33e47eb82f6)) (q (w 0x1fbe3d5867a8fdb 0x169a32ec6950cb9 0x17c40ea47f18b02 0x13840d981ce8be3) (w 0x14ae29585968fe7 0x7423fac7ef0ad5 0xf1a3fbc2190322 0x3b400447f98eca)))) (q (q (q (w 0x84c0e747fb81e6 0x8ac07c81dd0072 0x43204fc7f7013e 0xb4a3fec1790196) (w 0x1a323ffc1790536 0x154c2b948018cfe 0x2016210858e9007 0x163a3d0c4b50f41)) (q (w 0x18408548078af6 0x2026186873880c3 0x163c405c41b0e61 0x32405e8008901b) (w 0x158c25a8802901f 0x1cc41f687269023 0x1cc2404c8091022 0x324086481187b6))) (q (q (w 0x202640888089027 0x15ca408c3550a01 0x172c31c48158a9e 0x128240bc601079a) (w 0x172c348481985ce 0x200c404481b8b1e 0xf12404c4b50ac6 0x19fc319481d8896)) (q (w 0x1852410c699103f 0x17ea30ac6490cfe 0x19dc2df48238cfe 0x209e00085ef104b) (w 0x126c25081ef0a01 0xa3c14f81dc9053 0x4412861e851f 0x1a242c748258672)))))) (q (q (q (q (q (w 0x1dc42c7482b8b92 0x2072417c475105b 0x173631285cd0c5e 0x20c6313868b0c25) (w 0x1e8227cc4f90935 0x1e742d348338a9e 0x17162e385c4906b 0x74425081e91021)) (q (w 0x122a2e3c197093a 0x189c32a83ad0a36 0x193431b46558b92 0x1f222ffc5ff106f) (w 0x20e600487c98186 0x163241dc5790b4d 0x158c2b7483d8af6 0x21062aa856e907f))) (q (q (w 0x1c323d8c7b108e1 0xf12421c71505b6 0x20b42384845872e 0x21263cd8470908f) (w 0xac230cc64d0c31 0x5ac16982d1052e 0x213616d83ac9097 0x1a32427c0af0d8d)) (q (w 0x16341d788518c52 0x127425084ef05aa 0x16fc00048538a8e 0x17341d845bf8b82) (w 0x15442b745c1872e 0x112c22886e48b9b 0x1bfc16d87028dcb 0xd1e1a3858c90ab)))) (q (q (q (w 0x2242bc5cb0c01 0x6c40ee4859845a 0x172e2e585f890b7 0x15ca2fcc21d0125) (w 0x209c0ea485d8aa2 0x217e12d8706904f 0x15542b948618d82 0x218425a856310c7)) (q (w 0x185630a847490c3 0xce22f7c5ef03a9 0xa1c0ee461f8c3e 0x219e13286f690cb) (w 0x21a624781870479 0x21ae14e828d03b9 0x1a241d685170b1d 0x9022e4c5c90c4e))) (q (q (w 0x98438c41eb83d6 0x98412d86fc8c4f 0x185e337861690db 0xeca059c0b3109d) (w 0x13ec24e48319062 0x16f42dd8000909f 0x16f641987548b77 0x2072419c76b0be9)) (q (w 0x1074238486f872e 0x21ce0ae847090e3 0x18323d8c44b0f61 0x1bc047481b9036) (w 0x21de17783ba90eb 0x2dc2a6841d0b81 0x21ee0b7810a90f3 0x21f64078167020d))))) (q (q (q (q (w 0x8d434a86871019 0x15ec43785c10c5e 0x106c2a9854905ee 0x1cc42de88090e72) (w 0x154c398486f8aa6 0x22402f81b490ff 0x169c1518149040e 0x1a2404e868b0d2e)) (q (w 0xa0400a880d0012 0x5c43c686d7020e 0xf443e85530a92 0x203442883b68113) (w 0x210c3648281016e 0x106c2a985510a92 0xf443e808904ae 0x3c41ea84450af6))) (q (q (w 0x1a7a044c87f0a52 0x42c083805f101e 0x1bdc0a7815b01ba 0x203423882550502) (w 0x183c34386450c02 0x1a4c34e82590d2a 0x69c228876d055a 0x88c2a98549007a)) (q (w 0x2242bd841b0dda 0x21bc186831310fe 0x16f443088090ac6 0x12343ee83b08113) (w 0x22604487a0836b 0xf22103c0650219 0x1c1a1dbc2550bfe 0x12d42b185bd90c6)))) (q (q (q (w 0xa4443240898112 0x17fe1d083be896b 0x169a300c6950ca5 0x163a344c45b054e) (w 0x109c1e0869390a2 0x1e862a48281016e 0x202615680e7076d 0x354406c1e70345)) (q (w 0xa4c120823f05a6 0x5dc15b486182fe 0x75c0ec82d3059a 0x90401081a303ce) (w 0xbec22d83ca90cb 0x85c25a486f87d6 0xf0243ec2d1059e 0x125c11f487f884e))) (q (q (w 0x15c429685330b32 0x8fa24bc5550aea 0x7a42cc853703ce 0x21940cd82b09103) (w 0xec2441c23f059e 0x15ec349c4270d26 0x109c1d848858a8e 0x44c08a87c4910f)) (q (w 0x222e33f86989113 0x16cc446c5530ae1 0x22462d987c6911f 0x200432b48938aaa) (w 0xe9c22f83d0912b 0x1d8c3cb83b0912f 0xa2414b81dc9133 0xa5e2a583b28513))))))) (q (q (q (q (q (q (w 0x8fa44dc7151086 0x22760ec822b0346 0x1432432c865047d 0x141c3e2489f86ee) (w 0x13742b948a18a0a 0x2296018810a9147 0xf741e087970791 0x90a1e0c39705f6)) (q (w 0x229e067810d002e 0x1df2454c45b0ec1 0xf32455c173114e 0x17f431a82550a3e) (w 0x16ac28c82548a3f 0x19fc33786990bfa 0x12ca28cc6610cc6 0x18dc28e864d0cca))) (q (q (w 0x17f62d985748b57 0x2dc14084270fc9 0xf242d583b68c6f 0xac41488882876f) (w 0x116c28f45ab82ee 0x48228fc2ad01ce 0x8040a6814908c2 0x12c2100c2d1017e)) (q (w 0x4541fd44618a32 0xed442885908a33 0x151417084f10ccb 0x195e33f86568fcb) (w 0x6242c888950919 0x1b20c4c54509e6 0x4bc1da800f02a6 0x173c2ec86250266)))) (q (q (q (w 0x17b431d86830d2a 0x22840ea81150a32 0x17ec33f8606801f 0x89c089825504e6) (w 0x116c2308189001e 0x37445586ed055a 0xe5c213810b0fca 0x29405f87c30ece)) (q (w 0x12d40d181f90486 0x15ec36b827b0522 0x12042a2886110ca 0x1c9c271874b0eaa) (w 0x6a426285b30372 0x148c2998183114e 0xa5424b8864801f 0x148c2d981b9001e))) (q (q (w 0x1ce417d87070a66 0x1b042fe82590aca 0x13bc2cc400f84ca 0x18ec34a85d880db) (w 0xe7408a8519025e 0x118644586608267 0x95228cc66f0cc5 0x12cc28e851b102e)) (q (w 0x147c156866f0cc6 0x131439c80e708b6 0x12d228ec1a90aca 0x41c14982870402) (w 0x1bb445588830b56 0x16cc0dc851d0306 0x96438385230a66 0x99436085fd001e))))) (q (q (q (q (w 0x6a4259400f8e32 0x62614181888403 0x2a41e688330471 0x1c1a054c39f044a) (w 0x16cc2b8855504b2 0x16ae02d88128a3b 0x209a2e7c07b1111 0x44c088807900f6)) (q (w 0x1e60a98141028a 0x1d3c38c800f0a39 0x14762b1851c801f 0x176639e845b0de1) (w 0x41a2fdc66f0cb1 0x2172303c10b002a 0x8f226bc56309ae 0x147438c463b8196))) (q (q (w 0x7f4168400f801e 0xa4425a82b10a3b 0xb4c10d82b08cb3 0x20c1074663859e) (w 0x12d432c82b1042e 0x90232cc6630522 0x102c052859b0a6e 0x124a337c3ad0766)) (q (w 0x9040c3853700da 0x15542b8406d848e 0x163c400867c8927 0x19f629f857b0ad6) (w 0x19f23f2c76b0cf1 0x15aa400c3df084e 0x1f941e3478f8f1e 0xf7c1cb87e58ad6)))) (q (q (q (w 0x20864108762902f 0x8f23c7c78f0ebd 0xec2413c015002e 0x22923f7c56b0fde) (w 0xbec39348338072 0x180431748618e72 0xbec16d83c9091e 0x7fc3ed46018902)) (q (w 0x116c41088a88fb7 0x8ac3ed482181ce 0x91e1698241048e 0x205a432c0d3077d) (w 0x209c42c48838a86 0x2296428858c9117 0x22a615c800f0ea5 0x22a240bc45b102d))) (q (q (w 0x14ec11f48a984ce 0x22b624e88ab8a4e 0x22be293853b0485 0x22c62b083a110c9) (w 0x22222e2c5c50001 0x54c097813500d2 0x22ce1ee8820826b 0x1ec44482830269)) (q (w 0x178c0a2814100fa 0x1d2a03dc1530bba 0x12640d1413589a6 0x177607386ec89a7) (w 0x1dea459c8b30ddd 0x4ac0a048b5854e 0x18942f183b3075a 0x18bc31986950cfe)))))) (q (q (q (q (q (w 0xe5c1ee82db078e 0x97c38d412b8a96 0x120425845e39152 0xf7c3fa88868963) (w 0x90a317c543072e 0x99c2f141eb83d6 0x1400180f88bc7 0x178c12f800e8c67)) (q (w 0x178e4188324801f 0x9fc21385471169 0x97c133871a8feb 0x221e17d87169063) (w 0x43240dc81b0579 0x183c30648a988ee 0xbec24084b28c1b 0xefc17381a2916f))) (q (q (w 0xac416848b98486 0x146428f48bb82ee 0x198633f86608a3f 0x77245ec4310779) (w 0x1e3a45fc2990516 0xe5c44c478f8a7e 0x230600c83be9133 0x14c429180d1021a)) (q (w 0x231617d83c49187 0x1a222f3c60f0bcd 0x135439346898af6 0x232607386f0918f) (w 0x91e14a8247059d 0x1d32465c0e70dd5 0x3e2466c72b05b6 0x7b40d148cf845a)))) (q (q (q (w 0x159440141ed803a 0x168606585a091a3 0x1fca1ecc53307b1 0x157440c47f380a6) (w 0x213e2ab884e9033 0x2192451c5631145 0x132445b48658ac2 0x37e06f886e916f)) (q (w 0x1e2214fc29f1101 0xf6c2e047898aaa 0x18de2a486368b83 0x205a331c1750cc5) (w 0x15143ba48178a86 0x4ce22a81328eeb 0x171a32cc1750cb1 0x156c33745c78aaa))) (q (q (w 0x1b62ad806c8cdf 0x262000c5c30001 0x17b40ea40998ba2 0x9ce302827283ab) (w 0xce22e1c61b0671 0x188419c45d18c3a 0xce631183388bdb 0xfea302c63d07f5)) (q (w 0x18fc1fd461b8c82 0x1876327848287f7 0x1482241c6510905 0x19d429046218ce6) (w 0x9ce34a82728a43 0x1882302c68b0c09 0x19fc29046218d16 0x186e326861a8a43))))) (q (q (q (q (w 0x2622efc60f0bbd 0x1a0c0ea40998c1e 0x170e34185c283ab 0x17522e8c6850ba1) (w 0x19dc30145d58cee 0x183e33b86108c07 0x2308c6770c39 0x190c2f640018c86)) (q (w 0x17ae30585ea8bdb 0x21e214fc55b053d 0x13942e3460b87b6 0x180626486008b8f) (w 0x90c0f580170345 0x13fc0f9859a8c3b 0x65c11682428c47 0x30406880088c7b))) (q (q (w 0xf7c1f4871e8c7f 0x150c2a0872e8c83 0x19360ca82428c87 0x193e37484d10dc1) (w 0x194639784d10e3d 0x2082339c3df0ec5 0x131c3a7467587be 0x188e31185968cef)) (q (w 0x19fe29f85410e99 0x1e44341c3a50011 0xee41aa86228d0b 0x5042e781448d17) (w 0x2320a2c14500fa 0x8fa105c1ff0416 0x227411585cf8042 0x8f40f6813c8d2b)))) (q (q (q (w 0x185630a83268e5f 0xeb4052851b10d1 0x13fa434c54b075e 0x1da4434486f83de) (w 0xd6443748698f56 0x14cc2cc859b047e 0x7a43ea43598a5a 0x22320f4c59d0b36)) (q (w 0x1a5412047d58aca 0x85c0ee46958456 0x11243f8421b8436 0x21be0d484b08fe3) (w 0x8b41d480f50145 0x11c207ac0c3022e 0x11243f881178f3a 0x10341d64879881a))) (q (q (w 0x104422484709103 0x22761ab80768893 0xb8a469c30b065d 0x3641de42e38872) (w 0xa16304828491ab 0x15fe13e857f0b1d 0x13da304c5610f01 0x1b6a27bc5c30cce)) (q (w 0x122a2e1c2950526 0xd2424547818902 0x235e27785968693 0xc9a46cc0250011) (w 0x11442384327870a 0xefc1a9843e91b7 0x19b6336850891bb 0x8b406381eb1171)))))))) (q (q (q (q (q (q (q (w 0xc9245cc6090ac2 0xaac2f848df85be 0xefc1a982f28be3 0x1406388e1877a) (w 0x45e08b875e91c7 0x1144472c57b108d 0x22061cc888091cf 0x12d2474c6710c49)) (q (w 0x198c32c887d041a 0x5f4169465982ea 0x21a413d85c882fb 0x196632c86a68cc7) (w 0x22353c3070681 0xbd419948eb818e 0x1f641c948ed8fb2 0x6419647d9866a))) (q (q (w 0xbd41964335866a 0x23be3d683b0865b 0x173c12048f188e2 0x23ce1d480088b9f) (w 0x23d6238879d0b45 0x1432041c083011d 0x124193408f86e2 0xb64278848a8093)) (q (w 0x151433142d98a8a 0x198e0f1818e864f 0x23de32487ed0ad5 0xcf421e48f988e2) (w 0x192c340443d8886 0x148c06587e28887 0xfbc43847e38a66 0x23ee065824090e3)))) (q (q (q (w 0xad23dac5ad0f69 0xefa159c2b303b6 0xe5c3f742b58aa6 0x14400447ef87be) (w 0x23f6083810b017e 0x23fe02d80cf0219 0x116c44c48fd91fa 0x91e2ad82469203)) (q (w 0x1df447e49038b62 0x125431148fd91fe 0x145428d8664892b 0x196c31683b48ccb) (w 0x19942c8848b0a2e 0xfcc2b545918a8a 0x2416019831a8ccb 0xf2c28d82510965))) (q (q (w 0x146e3b5865d078a 0xf1a3b8c77108e5 0x13fa3cdc4710f36 0x20ac34b490786aa) (w 0x1084140875f0af6 0x242602a810c9057 0x242e2a785af0ae1 0x1dac3bb824f078d)) (q (w 0x163c11a83b0849f 0x15ec12786870c4a 0xf6c1cb854d0836 0x2436271885c846b) (w 0xf5c1ea83750635 0x42a487c5650752 0x12c0b7891181de 0x2456073879a9227))))) (q (q (q (q (w 0x42a438c8f710e1 0x19ca47bc04b01e6 0x94269467381ce 0x41c017810c89a7) (w 0x434163823c922f 0x1e6a48cc019004a 0x68a48dc8470a2e 0x247e121891d83d6)) (q (w 0x12ea490c5610481 0x93a491c4b90112 0x2132127c6450a1e 0xe841eb450f8a96) (w 0x23ae06c88ea909b 0x13da492c83508e1 0x1e9425741e383c6 0x7ac26949278796))) (q (q (w 0x134e16d87de83d7 0x24a60ba821b0595 0x124a495c5651215 0xb9c1dc492d8aca) (w 0x1676218859c925f 0xeba230c4610b49 0x1e6a498c3ed05b6 0x103c2238933873a)) (q (w 0x24de07083c8926b 0xb4c16782770fb5 0xee401183bc9273 0x50249ec5531277) (w 0x114434e85e7055a 0x16440941418eda 0x90411688d89027 0x10741d748d9847a)))) (q (q (q (w 0x584238493f815e 0x25061ed844b083a 0x1e6a3e7c5af0f9d 0x250e073844d02ae) (w 0x18f24a2c1970479 0xa4c09049478abe 0x5c4083427584ea 0x5e40b8811c9293)) (q (w 0x25362b383d69297 0x4220d0c1ef0341 0x24e411e41ef80ca 0x253e17383be9273) (w 0x22f2196c3350659 0xdd41eb43358ab2 0x60c08348bd87aa 0x254e2b283d492a3))) (q (q (w 0x24fa4aac54f0f8d 0xd4c1df493f87e2 0x23741de4957877a 0x25662aa85ce91bb) (w 0x1ee24adc5550481 0x13142ba495d8af6 0xf4401d83d492bf 0xc5618a83d292c3)) (q (w 0x25824b1c5650ae5 0x15ca4b2c5650742 0xe41eb49678a4e 0x25ae225895c92d3) (w 0x253a4b6c04f039d 0x1564171494f8aba 0x25be15882ca85c7 0x11c24b8c04f0f19)))))) (q (q (q (q (q (w 0x14d44b0497382b2 0xb9c1dd49758a5a 0x28a4bcc0d312ef 0x3b405f822d0752) (w 0x25ee1d283bc8147 0x25f60e5820505a1 0x253a18ac0f30629 0x1214250497f874a)) (q (w 0xee429a85969303 0x260e2ac834b069e 0x1402235c17308d5 0xe9c4b0498583e6) (w 0x262626f8572930f 0xcba30ec0650c39 0x3cc1e9805106de 0x113622684709317))) (q (q (w 0xff44c6c31b07a1 0x263e4ab843f067e 0x4ee0bc80cb0275 0xf524c8c0d30fa5) (w 0x2fc31e4993874e 0x68424d463d8abe 0x68629485390942 0x42a24dc0c112fd)) (q (w 0x5ec083497f80a2 0x19962a18664932b 0x235e245840b11ad 0xee2119c2330c41) (w 0x90a4cbc4310ab2 0x4224ccc0d30ac2 0x11a24cdc0190046 0x194085499d867a)))) (q (q (q (w 0x187630e8108933f 0xf4c1ea831711e5 0x80c28648f38ace 0x65c115823e9343) (w 0x1ef610987bc9347 0xc9240ac5631029 0x6ee45b82fb0376 0x17124d2c2a10d91)) (q (w 0x172205cc0ad0172 0x9dc09049a78836 0xe1c1c5834084ef 0xe2e266874e870f) (w 0x20120a5c2770295 0x180213bc57b0502 0x1e941e54601872e 0x2262402c2fb116e))) (q (q (w 0x36432649a98816 0x14f4121464d8ac2 0x10d427f85989357 0x26be2728574935b) (w 0xb3a4d8c19b109d 0xe844a749b382e2 0x65c27388ac936b 0x26262b18988915b)) (q (w 0xbc24dbc0cf0479 0x29442949b986aa 0x188431889369377 0x200c2998998937b) (w 0xc9c33d8664937f 0x11d2193c2db09a2 0x34c1034665870a 0x22e24e1c1831383))))) (q (q (q (q (w 0x5c44b748b9874a 0x157c14389a2938b 0x12ec1bb8318938f 0xdde02781048633) (w 0x11ba226c1590899 0x10dc2cd49c98896 0x27362d685749397 0x4324e7c36f08fd)) (q (w 0x154c3e949d180b2 0x254e1d089528fa7 0x248a4c8c5611321 0x157449749238ac6) (w 0x260e1a68982925f 0x23523e7c5550f9d 0xa4c09d48d58ac2 0x205626e88148277))) (q (q (w 0x238a4d1c55f1345 0xfdc02448e38ac2 0x243e003890e8093 0x9da456c55f1159) (w 0xf7430042778a92 0xd6629183588c03 0x19522e4c5470b91 0x8c48c46558a96)) (q (w 0x8d622582349233 0x23e24bec21312f9 0xfcc19348f98a7e 0x12f429784c0864f) (w 0x12f6265886e87e7 0x1802260c3a511c5 0x150c3f744cb8a96 0x1fbe2a4882a8c03)))) (q (q (q (w 0x20ae199802311d9 0x103620684190671 0x1842437c2330765 0x7ec13885ef1142) (w 0x16343af85a303ca 0x1dbc31086050d36 0x25c3b18631106e 0xe5c2a3822901c6)) (q (w 0x7ec13885ee812f 0x16343af85a303ca 0x18c441b876f0d36 0x16ec17e80e90792) (w 0x17c2114c5d30baa 0x16343af81e504e2 0x18c441b876f0d36 0x16340f285ee8bab))) (q (q (w 0x9c415586710d0e 0x4a430d45f184a6 0x188411883390176 0x17c42d386970d36) (w 0xf1417c82fb0906 0x16fc00085c50baa 0x4a611480e901c2 0xaac0ea866709e9)) (q (w 0x16343af81e504e2 0x18c441b876f0d36 0x151c04b81290ec6 0xb7416d83dd072e) (w 0x120c338409785ae 0xbec07182530b8a 0xf141e3875f05fa 0xec2094c76b0eee))))))) (q (q (q (q (q (q (w 0x1a1c312858f012e 0x151c16d82dd0252 0x19b204bc39707ba 0xaac0f281298be6) (w 0x163c17c82fb04e2 0xf143af85a30b1a 0x18b43b587770d1e 0x151c04b83ad0c4a)) (q (w 0x15ba04bc39707ba 0x10dc36442298a5a 0x17ec0dd848e8463 0x1894315865d0c2e) (w 0x12041ee83970a1e 0x7ac4cc43c78a96 0x15c4298853310ca 0x126417941eb81a6))) (q (q (w 0x12664ab8483804a 0x13d6069856110ca 0x12ba2eac04f0011 0x1f82257c48105f6) (w 0xdd61eb83d506ea 0x110e2b5844308e9 0xeb22f8c2fb0791 0x1dbc3d58423068e)) (q (w 0x16ec2e980ba868f 0x16ee06789088177 0x174e07680bf020d 0x34c2b0891d1331) (w 0x186e0c1810c8c23 0x72425a81b1131d 0x4240b882c30c66 0xc2b0810d1276)))) (q (q (q (w 0xa4c14a853300b2 0x18240698195047a 0x110a326c64d0a7a 0x1c9a333c421070a) (w 0x1ba2268c74b09a2 0x14442a08737122a 0x11c432487ed0ad6 0x116c15687f88cdb)) (q (w 0xab43c7473781ce 0x6bc0e447e188b6 0x238e07580088ff3 0x22343d3853109e9) (w 0xb0c16381cf0392 0xbcc3e5875289eb 0x14cc29e8957077e 0x34c2b089450482))) (q (q (w 0x43427a87529213 0x242406981bf038a 0x25b400444f58c9a 0x70408649158c9a) (w 0x194260491d8586 0x24740cb81cf122a 0xc743ec491581a6 0x3b40d888dd067e)) (q (w 0x240ee83a50982 0x4240c080390fb3 0x13d448a81bd021a 0xa440698561032e) (w 0x24241498287052a 0x1fe40ee44f58c9a 0x8b4004804f0f7a 0xa1c27a82430ff3))))) (q (q (q (q (w 0x34c2b089090522 0xa1c3fc44f58c9a 0x158411e82430522 0x1f623fcc64d01a6) (w 0x19342b08295050e 0x1ff40df8191032e 0x42401c810d0302 0x6fe06987f9037a)) (q (w 0x90446c88b1119d 0x4240b88039037e 0x34c2b081bd021a 0xf9439c41bd8ff2) (w 0x53c0dfc6e50cda 0x1d0c04f84c502e2 0x5c40cb87910816 0x13c08480f3122e))) (q (q (w 0x904116853d0012 0x158406987f90c9a 0x140c107409f89ea 0x19b61f287e48a07) (w 0x19b436784210e79 0x102c3c883950dca 0x1d0c079867f037e 0x65c27a82950526)) (q (w 0x4340b8814f098a 0x24540e2810901ba 0x34c3fc81bd013e 0x102c07681be8cdb) (w 0x5c433686850012 0x7140868109029e 0x6f404f8915098a 0x1d0c27a87f9032e)))) (q (q (q (w 0x1b1204fc0d30c9a 0x1a7a0dec6a102be 0x6f60de815702b6 0x11f20dfc3850e4d) (w 0x3a405d44f5939e 0x1302326c0e101c6 0xf4a336c0c7128e 0xf4a01cc039007a)) (q (w 0xd02017c02f0066 0x7421c4c38d0712 0x42a1c6c4e900ca 0x1204269467f809e) (w 0xac1b0882489a7 0x11bc00982e1012a 0xec41d683c50ec6 0x1a6c3d5881f0c96))) (q (q (w 0x152c1cb86970d32 0xbe419140958896 0x222c11f436186fe 0x73c00b81ca8d0b) (w 0x1cf61f483c48d9f 0x482295c5370a55 0x1d8a050c0a1080e 0xbe439e412187c2)) (q (w 0xb5c412440788b2 0x236429e88648e7b 0x158406989170482 0x187c30783048fb3) (w 0x15ec2258096860b 0x42c04d810c812f 0x1fe620583c08fcb 0x2632445c5651219)))))) (q (q (q (q (q (w 0x24262b289650742 0x184248ac4e30ae9 0x270c04f491d8c12 0x263e07083ca931b) (w 0x1bda4ccc0c90209 0x13743d149c3801e 0x1054212861e8f47 0x24ea05dc5bf0176)) (q (w 0x273e21885590742 0xeba4e9c03b0639 0x440c74237846e 0x63e0fd87c48023) (w 0x27562918533047d 0x6da4b4c03d12d1 0xf6c23849d7807a 0x33408349d98836))) (q (q (w 0x2146428850e93b7 0x263a4eec0370635 0x198c245498f8896 0x14142d14663891e) (w 0x108443949df889e 0xd1e1cb834690e7 0x41a4f0c0590c35 0x37408349e38196)) (q (w 0x266602c899893cb 0x1ea24edc17913b5 0x5c416547a985b6 0x27a60b880f893cf) (w 0xd2617083490759 0x16924d2c2951349 0x4640a445a5854a 0x32c149872e8233)))) (q (q (q (w 0xb7417c88248e5f 0xa542d882d293d7 0x1cbe0bc872e93db 0x2d420a84251049) (w 0x27c616b833893df 0xce24f9c18313d9 0x16a42d383690b02 0x160c13885a693eb)) (q (w 0x1c8421b86ca8b07 0x8c61188712886f 0x27aa4f8c9f10759 0x1b1216bc2d705fa) (w 0x38c1e449eb82e6 0x27be05589ee93ef 0x41a4fcc5770209 0x60c36849fb91c6))) (q (q (w 0x157c2d049fd82f2 0x7560ea82848b43 0x143a04cc1110131 0xd8c19141118f56) (w 0x1e5c2f8428586ce 0x65c4be84b486c7 0x1e5e3de82d086cf 0x26b23ddc1710f75)) (q (w 0x1ef40f489c70b0e 0xa544f68213053e 0x52c0a6429f8ab6 0x2602043c0ef010e) (w 0x5ec103414b89b6 0xbf617e83c8829b 0x1ac21e4c481091d 0x2ce05986ad016e))))) (q (q (q (q (w 0x167c037807109fd 0x3a417e4071827a 0x1fac4f586d085fb 0x1bec103872a8b3f) (w 0x157c0cb814a8df7 0x210e16a88430297 0x26063dd81670dbd 0x1c24d6c99f0e19)) (q (w 0x90411e8537032e 0x41a038c55b0542 0x2943258471029e 0x150c2b586010d02) (w 0x27ae44180dd07be 0x2606364898113c5 0xfe0d78085007d 0x221a042c0dd1105))) (q (q (w 0xeb41e288439086 0x19ec33c87ab0ed6 0xc7c1ef8543072e 0x30c06a8008910f) (w 0x181206ac6ad0187 0x136c250457d8afa 0x65c17d88af0ea2 0xb54466872b0abe)) (q (w 0x278e1c9832e8c0b 0x1bda04cc2250131 0x14dc3df422584ce 0x904038819100ea) (w 0x1d742ad823d027a 0x4f613486c080e3 0xa7a3aec09b0011 0x39c40b429f8b62)))) (q (q (q (w 0x19c425583048f7f 0xda4071825305ae 0xecc1e285a30056 0x104c3d5876b0eee) (w 0x220c33d86790846 0x15ec3c7856b0c02 0xae1ef8543072e 0x6d620584ef0369)) (q (w 0x94e083877d0dcd 0x27140e0877d13f1 0x1bb411e81950322 0xa4c40086d685af) (w 0x112c22d82d704f6 0x94c14f875485af 0x116c2bb823d032a 0x27c2129c2d70896))) (q (q (w 0xbf4182c9ef0b8a 0x19ec33c87ab0ed6 0x1bec05a80ab0ad6 0xb5c12982950b86) (w 0xf7c2a18397014a 0x15dc22c845304ce 0x1e62211c44b08b6 0x168e02784ab81de)) (q (w 0x2fc06780090d8a 0x112c31782d70196 0x171216bc42308b6 0xbf416e860513ee) (w 0x1eac3b583390766 0x180433d8679084a 0x170c37d82070ad6 0x150c1cb8253052a))))))))) (q (q (q (q (q (q (q (q (w 0x1164229826707be 0x108c225845b0aee 0x1ef40e8425385ae 0x108e0cb89c709ce) (w 0x1b9c212c5a30011 0x33c05f844b08b6 0x10942ec45a384a6 0x116c2bb83c3053e)) (q (w 0x33c05f82d70896 0x4f411285a304a6 0x13c077810484a7 0x10964e8800885af) (w 0x8f4120819510b1 0x2d405583048b47 0x226c31e8424860b 0x1eac3b582fd060a))) (q (q (w 0x150c1cb867b0cf2 0xbf6103870d07be 0x94e38382530e31 0xb4c182c2190561) (w 0x1ef445d44259366 0x180614c828b0b87 0x19ca302c5b1084a 0x107433c87bb0ed6)) (q (w 0xf7c2a189eb0ad6 0x18bc3df85768c5f 0x19ce07388828c5f 0x18be129862f0279) (w 0x220a37dc67f0011 0x94c31787bb93ca 0x3740854801827a 0x205e004804f1106)))) (q (q (q (w 0x1ef40d7804f0391 0x2fc06788169137 0x4f4112862f1002 0x39c4c0462f84a6) (w 0x27ac441841d01ba 0x19cc36f48018e26 0x27aa400c80102e6 0x200409e4817883a)) (q (w 0x1422400c62f04a6 0x17b417d81fb0cd6 0x104c1e284070f66 0x221c1a3876b0eee) (w 0x1e3c2b5867b0cf2 0xf7c2a183970af6 0x4f412982070e1a 0xd1e3178801044a))) (q (q (w 0x168c02780850209 0x101c17e40858ab6 0x1b7c3b5841505ae 0x15ac3398679110e) (w 0x26941ef8543072e 0x1c341a3871d010a 0x94c3178801040e 0x210a042c225027a)) (q (w 0x26b41d983c5063e 0x19e406e87ab0ed6 0xe5c2b588830cf6 0x21405283df0a86) (w 0x4f4112862f1002 0x205c363408584a6 0xbf637e87e702f2 0x21409e82530f76))))) (q (q (q (q (w 0x32405e86fa868f 0x205c44186c701ba 0x89409e82fd0e02 0x3260428253068e) (w 0x32430287bf0db9 0xd1c052802b0e16 0x94c04286fd05fa 0x1cf2015c225027a)) (q (w 0x2c42e2408585ba 0x16400440a7814e 0x326032878a8163 0x1da43d584810691) (w 0xae131802a84a7 0xb7636781a50395 0x532015c25d0055 0x84c144414d8196))) (q (q (w 0xbf60e2810c8513 0xd1e2f887a5116d 0xc6626f8319097d 0x7560fd81e503a9) (w 0x1ecc2c7858d04e2 0x101e2bd841b0ebe 0xe5c4a0841d11dd 0x15ec13f86928b47)) (q (w 0x18be04283b28bdb 0x18ba335c5ad1395 0x137c41f462f8f56 0x1a4e0c9884e8ce7) (w 0x9fc2138851100d 0x1b3e01587528d8f 0x163c4ae812d080d 0x18c441b876f0d36)))) (q (q (q (w 0x106c44c87630f36 0x4b62bd83970896 0x1e6a0b2c1650cc9 0xd244fa44078896) (w 0x14542e287ab0ed2 0x1ec42d380b50c8e 0x250443c844b012a 0x10741cb82a50b46)) (q (w 0x143a04ac0e902c2 0x24021a4c39706c6 0xa8431d43638816 0x171642781dc8b4f) (w 0x20aa31dc183053d 0x1712332c4e10622 0x7f414789a31156 0x139c2e2c1cd03a2))) (q (q (w 0x163a36ec19700ca 0x245c42c46fb90a2 0x5ec06588130486 0x8b405846fd8aaa) (w 0x90c08689170163 0x1cf6077878a8e17 0x33c004875f809e 0x1b142cf870b017e)) (q (w 0x16cc38c470b88da 0x1bec13d89d50ae2 0x208438586c7084e 0x1c9c2aa83970af6) (w 0x1cdc39e86f08e17 0x1894027876b0eee 0x2fc06783b30012 0x1d5239ec397014a)))))) (q (q (q (q (q (w 0x1d3a37ec6fd0e16 0x3ac370470b8996 0x374410870b0012 0x132c3a847638ac6) (w 0x15cc2b187630e56 0x43448b80dd038a 0x15540bd80cb020e 0x26ca3b1c195030e)) (q (w 0x1bb413d85b30562 0x1b1c21386fb0e32 0x208439386d70af6 0xb5c4fd46c7872e) (w 0x1e1c41f46fb82e6 0x4ac3a8815509be 0x23242ec82ad0996 0x1b6c39e86fb0de2))) (q (q (w 0x1d8c363872b119a 0x1bf40c38191032a 0x1b3c2aa83c308da 0x106c04b412b890e) (w 0x4122ecc743012f 0x2c612182d70162 0x4ae09585d90e4d 0x23ea363c0590ba9)) (q (w 0x1bc643581dd0456 0x1ba2095c12b0ea9 0x2237dc00901d6 0x204c41086fb0c7a) (w 0x32c0bd8995122e 0x2402c85c68dfb 0x65c31e82d7115e 0x32c39f87eb0dce)))) (q (q (q (w 0x65c0b380b08e7b 0x4b439186e101ba 0x1554410873d012e 0x204424e40b18196) (w 0x1b3c37e80b082cf 0x7cc40840b18256 0x251445784a1093a 0x7ce0cb84e50aaa)) (q (w 0x1d2a37ec0970e7d 0x12ac37441f383e6 0x2402788210bda 0x1272255c3970da6) (w 0x14bc250873d9372 0x11b425584e510c6 0x1c8a3b1c5550756 0xb141b347a58dfa))) (q (q (w 0x1c4c0e888ab0aee 0x109c2f6804f10a6 0xd9e2bd86d10012 0x13c01f84b50e19) (w 0x37417b88ab0bda 0x214c36580090dc2 0x106c04b812d0b82 0xe5c2bd882106ce)) (q (w 0x33c3b187a509ca 0x15540f980a5017e 0xfe367812b0162 0x1ba416b86fb020d) (w 0x29405f84aa83e7 0x2084374817303e6 0x65c0ca87a508da 0xfe09580b1007e))))) (q (q (q (q (w 0x1394431852f0b8d 0x2c63a6863d0d8e 0xfe367812b007e 0xfc2a3854b0161) (w 0xbd419b403f8d9e 0x5343fe85b68163 0x275c415412b80ca 0xe340e6824303fa)) (q (w 0x158c299806509d2 0x2c20f9c5550f96 0x2c6476833b06da 0x12041b3c8210dd5) (w 0x11e419b82d50fbe 0x151c2b1839702e6 0x1c521c6c2c90b6e 0x151c1c686d30bda))) (q (q (w 0xcda1c6c2c9072e 0x1d1c3ef847905aa 0x1d442a585a30902 0xe3436d871d0e9a) (w 0x187408582c9014a 0xc7401e803b039e 0x61c0ca88ed0162 0x15d42e3812b03e6)) (q (w 0x19429785330ac6 0xeac01f84e90f96 0x1b3c2aa83970786 0x122c1b081e2807f) (w 0x94c30b8881091e 0x18c431a87ab0ed2 0xb6c3a784810eb6 0x1c9c225854b072e)))) (q (q (q (w 0x162426f81e38e86 0x155412185330f6a 0x734027831884a7 0x1ed412981e30362) (w 0x22bc121828f0a66 0x16242aa83c3047a 0x11fc235847a84a7 0x165c19d833d069e)) (q (w 0x1d7c375433d8c46 0x1043c543618012 0x17c419280dd0dda 0xe361cb82db05f6) (w 0xe34004875f0dc1 0x1ddc30b873706c2 0xec4312862b0ed6 0x14b42b1833d0816))) (q (q (w 0xe5c1e185ad0f6a 0x137c431438d8a96 0x78a235c58903c6 0xe342c4846b0ac6) (w 0x94c05280bf019e 0x25b20f1c74b0aaa 0x14ec25d83190406 0xa8437888fb0362)) (q (w 0x1b43ee866e84a7 0x3405d406d8a96 0x2114192850f050a 0x196c3b586190c5a) (w 0x123c07180e90ca6 0x120417d84d30996 0x3616d854b072e 0x2ee0c380fb0e9e))))))) (q (q (q (q (q (q (w 0x1b3c01f81e30e4e 0x6442aa825281c7 0x1ed43a140e989be 0x25043d6850e84a7) (w 0xe5c36b8719083a 0x15bc2d78253050b 0xf0c074855509be 0x1e6c055809484a7)) (q (w 0x10740b085a30896 0x94c36587210e1a 0x137c2b785af01d2 0xe5c1e187b501c6) (w 0x1b3c01f81e30aaa 0x158c05d40958a96 0x78c04a87270d9e 0x2563a586cf007e))) (q (q (w 0x1b1c05dc1970b89 0x1b3c04a84e50c7a 0x107436b4095807e 0x1d0c1cb87b101c7) (w 0x42c065814f0b5a 0xbdc18e803b0c3a 0x7cc0ca88ed0162 0x205429980bb0aea)) (q (w 0x25427487cb00ca 0x15541e183ab007e 0xf74393403f8d9e 0x1c5c3fa8360812b) (w 0x1b5a0f1c7510daa 0x18b41da8755084e 0x78c240848f0cb6 0xcdc16a854b072e)))) (q (q (q (w 0x42c3d384e908f2 0xa9440d41e380ca 0x1c4c2bd842704fe 0x152c0f187470da2) (w 0x78e032810b029e 0x1c5406487f50dd1 0x78c3a6873f0da6 0x42c10880a50592)) (q (w 0xf401d81cf0c3a 0x23b4058831d000e 0x4ac0f98187032a 0x14bc29985630b8e) (w 0x13a43e580650f4e 0x15541e183ab012a 0x16b43a1409587b6 0x4ae39387a70193))) (q (q (w 0xfc1ed83dd012a 0x98435f403f8d9e 0x15ec4de40958e2e 0x78e24087550d82) (w 0x90c110809510c2 0x24dc36042118786 0xbec1d986250ed6 0x94e2a5839705b6)) (q (w 0x94c35a82610e19 0x16cc10880a5012a 0x2562a58555072e 0x1b8218cc3670ea1) (w 0x78c17d872b1042 0xa443de88bb0632 0x90c110822b0422 0x8462a58397047a))))) (q (q (q (q (w 0x2943a782530e4d 0x1b3c2aa80950422 0x1b0204ac74b007e 0xc6638c821184c2) (w 0x137c41f85b3007e 0x25636780950aaa 0xc963a180970ea9 0x1cac39080e10259)) (q (w 0xc962a583250d6a 0xc9439186fd0e99 0x25601f8095064b 0x1c2a006c00d0d7d) (w 0xc62006c00d01c2 0x3426f883f0b66 0x61c01f86cf0aaa 0xc943a58727012a))) (q (q (w 0x5dc14f400d807e 0x1cdc37582610e2e 0x1b415086d4812b 0x252036c0a5015e) (w 0xecc31287770ed6 0x152c1cb86bf00da 0x15542d6867305b6 0x25601f86c080db)) (q (w 0x294277852b0485 0x1eac3b483b30916 0xd2431881870816 0x25407089370996) (w 0x16b4036848105f6 0xfc3678555072e 0x1d0a036c2db0a96 0x12bc0538365081a)))) (q (q (q (w 0x185c28c83b30646 0x18c431a81ad0f56 0x38449b8349068e 0x26243a782fb0d82) (w 0x15541cb82db00da 0x152c006803f0d9e 0x26e2006c74b0e4e 0x8e250849d0046)) (q (w 0x1b629785330486 0x1394053c1970ae6 0x1b3c2aa83ab001a 0xc040d683b6801b) (w 0x1e9c2d98626853f 0x3401f86c10603 0xbd419843198d9e 0x80c4d0808f0676))) (q (q (w 0x6cc3f9831107e6 0x151c096408f80a6 0xc6407087430eaa 0x2940da412d812a) (w 0x12042cc87cf030e 0x1d0429689d507b2 0x152c339856f052a 0x155439f87850e26)) (q (w 0x80e2d78718836b 0x2bc4d283d91082 0x1f3a188c4e9014a 0x8a62aa85af0452) (w 0x1962047c08f0011 0x58c38a86e90b5e 0xec43cd844d0a96 0x191431887ab072e)))))) (q (q (q (q (q (w 0x1c62090c1210ed6 0x384090840b0452 0x6d4274844b0622 0xc6404a812d04c2) (w 0x1b3c00684e9072e 0x12741728984812b 0x6d627488628243 0x112c4a0824f0b45)) (q (w 0x29406a86b30d76 0x243428947052a 0x1c4a06ac197072e 0x8b411f829504c2) (w 0x1b22127c1970012 0x107411489a51072 0x1a7a114c5550816 0x5740b189a51072))) (q (q (w 0x98411480e1080e 0x18c3c980d5049e 0x4b405d805300ba 0xe5c00684e9012a) (w 0x3601f86cf0aaa 0xfc00683e10d81 0x235c1d6400d8e0e 0x1a6c3c1403f8a96)) (q (w 0xf1431a88370a32 0x18e17f84590a0a 0x8a04ac6331335 0xd02011c9451156) (w 0xac2096c42b086a 0x18042cc82cf09f6 0x1eac437422982ee 0xe5c2f884cb0c62)))) (q (q (q (w 0x120416d83dd0a9a 0xc4612b800c849f 0xc7218cc25b0d81 0xc8e199833706da) (w 0xbfe22c82ff124d 0x197a0b6c16d020d 0x14bc25043258c42 0x13a439243318a46)) (q (w 0x1184258434789be 0x6de0fe81b686c3 0x204a0fec1d1039a 0x1b221b3c6d10b3e) (w 0xe363d08009017a 0x1b641d9c2811109 0x1640868813014a 0x60c00683970efa))) (q (q (w 0xac3a288210dde 0x2f44b88008876b 0x1e8436c899902da 0x1bbc1da899f0e52) (w 0x1c6c0c1857b1042 0x2f6015800d0e8a 0x1b240b6c0a50765 0x2402c8813021a)) (q (w 0x1b7c0b980ef01d6 0xece1cb85b31042 0x242bd87a106cd 0x208437380ef01d6) (w 0x3418880bd0766 0x81c0b68366876b 0x3ac00483b50e42 0x2084373857701de))))) (q (q (q (q (w 0x341cb83b30e26 0x41a0b6c311017a 0x16402789ad071a 0x208436f879902e6) (w 0x203a1b3c5b30af6 0x1b443c68949009e 0x2084373857b0f42 0x2f40b683670e26)) (q (w 0x1e321c6c00d0622 0x1b9c1c6872100ca 0x5b41b387131042 0x2f6188800d017a) (w 0x340b6c25b0d85 0x1aca1b3c0bd0056 0x8bc1b385b310da 0xd9e05e8311001a))) (q (q (w 0x1aea1c6c4e510b9 0x2f4006836704b6 0x2f43c38756817b 0x3205ec3110056) (w 0x8d405e4367846a 0x1d0a05ec755001a 0x1b3c38c82358b66 0x2f618880bd07b6)) (q (w 0x93c1a4858b0915 0x1da42a6848105b6 0xece1cb85f10c62 0xed6403877912d5) (w 0x17321dbc3110e31 0x137c2fe43f389ca 0x15d2203c74f0bb2 0x178a1a3c407068e)))) (q (q (q (w 0x254408580a50082 0xe5c0f140418306 0xe5c020822305f6 0x37417d82db0a9a) (w 0x78e3a183470766 0x2f41a3c7a70e4d 0x340f183b38d9e 0x25c36783b7017a)) (q (w 0x2f636780bd068e 0x1d2a0f1c7a70e45 0x17f43a1440789ca 0xedc05e8407086b) (w 0x26bc0f140bd8d9e 0x1d541b380bc83c7 0x2f41ee83b2817b 0xd9e1588796817b))) (q (q (w 0x5c421282990516 0xa6c10981e88767 0x160404242138ffe 0x101e12b8718876f) (w 0x3405e86cf0b5e 0x121c296833c817b 0x78c2b88721086e 0xfa21bc54f0f4e)) (q (w 0x18c42bc87ab0ed2 0xb6c1cb85f1049e 0x1ed439f403f8902 0xedc1d6424f87e6) (w 0x2e4256840d0c42 0xab40d6878300c6 0x112c111854d1012 0x18d428c86310f56)))))))) (q (q (q (q (q (q (q (w 0xe5c40e88370d36 0x1c62056c0ad05f6 0x84c38c40b98766 0x39c05688990816) (w 0x112c2a680b90dda 0x1b5c2a780bd001a 0x1d3c17d800d0c16 0x1b042a780bd0ce6)) (q (w 0x2e615882ce815b 0x2b605e80ad068d 0x102c37080e71201 0x10dc19e83b3016e) (w 0x14b435a87210e1a 0x78c2b887a7090e 0x78e2a6854f0786 0x18c420a80990c5d))) (q (q (w 0xf0414f80630c72 0x18e07382ad0efe 0xfcc29682290d5e 0x1ab405982530d7a) (w 0x342a6822f072e 0x2f433986bf05f6 0x161c3de40998a9e 0xa6c0bf866b05a6)) (q (w 0x1aec04c80b38a9e 0x2f405681e30d66 0x1043734099801a 0xfc16d80dd01ce) (w 0xbec2a6854f072e 0x39c3fc833c807f 0x1b4c374852d016e 0xf0c01f873f049e)))) (q (q (q (w 0xfe1d9854d0a9e 0xecc05b80630dcd 0xfc27285fd0da2 0x342a680bd072e) (w 0x78c04c871905f6 0xfe00680bd015a 0xcf2020c0b30e85 0x1ed4296857509ca)) (q (w 0x49402087130462 0x2b42a783c3007e 0x26a201fc099017a 0x1b5419e845b016e) (w 0x139429688cb0dd6 0x60c3da86050166 0xfc38b87410aea 0x19cc006854d0786))) (q (q (w 0x264056854f017a 0x10618282ce807f 0xb4a031c16b1096 0xfa020c1770082) (w 0x1bda01fc00d04b6 0x2b601f809984b2 0x1c1a059c1ff03d1 0x125c1ac40bd852a)) (q (w 0x4961ac870681cf 0x49448a84970dfd 0x49605680bd1216 0x1c120f1c3d90e0d) (w 0x1c0c42a86f3078e 0x1c1a109c31f06b2 0x166c2058213092e 0x242c2b1852d0a9e))))) (q (q (q (q (w 0x2b401f8125017a 0x15b201fc2030e32 0x5dc05c40ad89c6 0xfc2d7895e8173) (w 0x96437c403f8e32 0x5de01f86ce824b 0x80e0bc80cb048d 0x250a082c0510209)) (q (w 0xfc3a94213883a 0x23e05f808e807f 0x1bda114c25d007d 0x4d437b423184d6) (w 0x93e3de81ce826b 0x29415885dd1131 0x12144d88247059e 0x5c42ee879a848f))) (q (q (w 0x112c1cb8247029e 0x4d42a184c5083a 0x7a2123c2030dae 0x1bb405285dd06c6) (w 0x2e448182cf03fe 0x155c3a1818313e6 0x150c12384851362 0x1b043838135098a)) (q (w 0x2f4114803f02ee 0x216c0e540b98452 0x271c0cb86930f7a 0x84c36b4135890a) (w 0x80c3a183970dda 0x1c1c360863b0766 0x2e63a780b90452 0x1c120f4c25d0e0d)))) (q (q (q (w 0x89401f41ff84ba 0x173c04782408407 0x93a047c4d1098a 0x23c115821390b6) (w 0x4d426880650fee 0xeac36081e90ab6 0x5dc2628203007e 0x1d2421181fe811f)) (q (w 0x1afc392867700ca 0x1b04032872683ff 0xa2c42d81cf0453 0x7fc0478299058a) (w 0xfc0bb84c50406 0x4d40f4408f8172 0x13541c584d10dee 0x131401f808f063e))) (q (q (w 0x194109408f82ee 0x1d2c36e81e88173 0x131c36086f70e4e 0x23c01f802b099e) (w 0x5de266802a826b 0x23e0478135007e 0xfe0478269007d 0x13e2011c1970045)) (q (w 0x14c332408f85ca 0xfe01f8718826b 0x80e37b81ff84be 0x84e2cb834f0c45) (w 0x1ed2123c01f1139 0x14fc41e424f8aca 0x2b62a880ac84a7 0x263a0f5c55303d5)))))) (q (q (q (q (q (w 0xf741a4426b87ce 0x2e627080b8853f 0x168a172c547134d 0x1c043430587b6) (w 0x21e0b88424800f 0x8a036c52300d9 0xa8403840238abe 0x6ee26481ba80e3)) (q (w 0x1f220a2c1530289 0xef21a3c55b0542 0x156c21d82410a7a 0x15d21a4c2a101ae) (w 0x14c41dc8355092a 0x223429684310b2e 0x12ba1aac5ad0a9e 0xcfc00343638992))) (q (q (w 0xa5e16d8296800f 0xa163a582850e85 0xfa1dbc4c50621 0x95c01f43c184c2) (w 0xc1436b43c78e0e 0x1d2c3e5854b0fc6 0x3521ecc54f0d82 0x2ec36e805300ba)) (q (w 0x11b41db854f07b2 0x15d2029c727007e 0xf1c1e080530192 0x14e101803f076e) (w 0x1b5a02ec54f014d 0x13dc24881870b4e 0x1744334850903a6 0xc8428a846f0832)))) (q (q (q (w 0x1fc43dc85a905f2 0x16242258305103a 0x17ec3bb854b05b6 0x13243d586470c56) (w 0x18943b5803f054a 0x1b043a18397052e 0xfc188803f04c2 0xeac18f805d0e96)) (q (w 0xf1c4e6803f076e 0xfc1018053076e 0x1614215833c80a7 0x1bd412c8700814f) (w 0x14c1ed89c30193 0x15c414a835881ab 0x1e243c2871309c6 0x162437a872104be))) (q (q (w 0x74e1ed83dd0a9e 0x35602980d51386 0xf7435a87930d75 0x1e1214bc3db07c2) (w 0x4ac06a42f984ae 0x1d4c02983dd07b6 0x35612f86f680a7 0x80c1ed81d30191)) (q (w 0xf6c1ee87208193 0x1d141ed81fe83a7 0x3264e180c90df2 0xfc12b82610d61) (w 0x15d20ffc0c9052e 0xbe421b4203876e 0xf6c1ee8795016e 0x16241e181ff078e))))) (q (q (q (q (w 0x7fe06481b900a6 0x23b214bc211007d 0x7cc0ca80b113a6 0x205403286dd0212) (w 0xeac1e183b70e4e 0x7fc02980a50192 0x32029c297007e 0x1f8c07440b18992)) (q (w 0xae4142874f0b4e 0xeac1e1831f00ba 0x7fc14b8053007e 0x2c43a540e98192) (w 0xc7c02e822f01d2 0x3240ff80530756 0x14e01f80c9076e 0x14c2d68203007d))) (q (q (w 0xf7409540538192 0x1d4c064805307b6 0x17646386f680a7 0x14c1ef8263007d) (w 0x2c625483c4807f 0xeea064c6770e95 0xda40c740e98042 0xb3c05982d28257)) (q (w 0x10b421c83408167 0x7ce2d78672831f 0x114c1ce858107f5 0x80e1a582f283ff) (w 0x265a142c0810119 0x14cc48e429785e6 0x7ac2ba42f98a62 0x10b41d183b883d7)))) (q (q (q (w 0x64411f43058ab2 0x75c0ec82b68623 0xcf61f487208643 0x17ba1a5c5350771) (w 0x97438041138226 0x156449d829686b3 0x260c1a042978862 0x15640c1847f014e)) (q (w 0x12c14240a78862 0x60c27a42858012 0xede1ce882486d3 0x8fa1c5c38b0e4d) (w 0xa543e881970a6e 0x26e04d80da8783 0x29e2188369014d 0x84c4c18535052d))) (q (q (w 0xcf206dc4310ab2 0x99c37a421387ca 0xcf61318712852f 0xb3423882a31069) (w 0x15641a5859a8547 0xf163b288c48697 0xb9c03284e7066d 0xf6604f8706878f)) (q (w 0x11b412e82630e32 0x1ddc1e243df844a 0x14e404743c58ed6 0x9a41ef86c087d3) (w 0x2ee27380ba87bf 0xb8a1f9c4e71031 0xccc1b6834107d2 0x156403283c7060a))))))) (q (q (q (q (q (q (w 0xf7c14b42e385ce 0x16c405342979386 0x1c4c04f8358814f 0xa5c1ef86bb07be) (w 0xf0c0538718860b 0x98c13486c1060a 0xc1602388de814f 0x1aec380809f0679)) (q (w 0x27e1ef829704ba 0xd66383863b0e31 0x98c14b825d013e 0xfa62d883c087bf) (w 0x1ac41f482630d65 0x97404f843107be 0x9a405382970ab2 0x67c17784a2813f))) (q (q (w 0x1d141f18728814f 0x41c02a88e2852f 0x5bc489863f021a 0xf7e29483d080ab) (w 0x211a1f4c4dd0971 0x6ac1b043fb8502 0x22cc3ab43618556 0x81428e440d80a6)) (q (w 0x148c2978828840b 0x10664b0831a882b 0x14e39d80530f81 0x130a212c2db0f01) (w 0xdb41a0442b8a72 0x10de12e8752885b 0xd621efc52307bd 0x270c4aa82b9086e)))) (q (q (q (w 0x100423443598b62 0x87a200c3d307ae 0x170a0edc1d903b6 0x270c0208291050e) (w 0x14cc29e83d08083 0x1ef44e384ea843f 0x17ba21dc1c9039a 0xbca181c3030c1e)) (q (w 0xdb418d444d92ae 0x1166149895a88a7 0x270c230c5b30f4d 0xeee21983ba88d7) (w 0x1432245c9af1385 0x82625f84b90412 0x123e16787db05a5 0xee62a984330771))) (q (q (w 0xefa22fc45f12c1 0x34c490449181a2 0x1374184832c892b 0x255c24182b48613) (w 0xeb2196c555047a 0x152c3d587690f52 0x154c22688648907 0x125e24c83be889b)) (q (w 0x682074c02501d1 0xdcc046449985ce 0x12644a743738126 0x212c14480628933) (w 0xa26274880280c7 0x159c25c837b07a1 0x48e1ff812286f7 0xf460af853f0ccd))))) (q (q (q (q (w 0x12a60e6896903f9 0xeda174c2e90921 0x3341dd4491873e 0xe9406383bc8777) (w 0xd543aa40c78ac2 0x42c02789c28957 0xef400c8682895b 0x10cc1dd8917021a)) (q (w 0xd7424f401982f6 0x10fa123c077048e 0x23921aec33b067e 0xdbc1c943bb8896) (w 0xcec1b88308893f 0x62184c3e90412 0x344e14019819a 0xfa606688ec86e3))) (q (q (w 0x2262257c03b0011 0x12c6225854707b6 0x11ba07ec0fd0f35 0x12e62a3841b105a) (w 0x12ee2b189671245 0xf4216ec1d705b9 0x1142df43d187ea 0xbac1914045808e)) (q (w 0x1a0432589c8808f 0x1f5a175c3e50ad6 0x3c44c943f588a2 0x3c43c644bf8aca) (w 0x89e11382728987 0x11ba139c33b1339 0x1eca1bfc44f06fe 0x1dbc3bb858d03aa)))) (q (q (q (w 0x19f433d867904e2 0x7562bd856b0f1e 0x25320f8c1f100ed 0x344460444f862e) (w 0x132e0bc810c898f 0x13364b2875d12a5 0x17e2267c45112e5 0x13343e94185830a)) (q (w 0x21a266c3a1127a 0x15241fd44d38b6a 0x14321fdc57b0842 0xd5c178420d841a) (w 0x1384476401f803e 0x2622178c065061a 0xcac482430d8aaa 0x462195c8bd07ae))) (q (q (w 0x4660b4821b055e 0x128a022c39f0089 0xfc35c401f803e 0x1743a941698d6e) (w 0x1ccc01f873a80bb 0xe64209857c855f 0x14e2a7805286af 0xa5a0f9c54f03e5)) (q (w 0x159443142138426 0xe7e23284be852f 0xc42047c557011d 0x5c416b43118522) (w 0x29e2af80a685af 0xf02209c3a708bd 0x152c21243c18ab6 0xc4e189837a884b)))))) (q (q (q (q (q (w 0x113217fc50505fd 0xb6c241437b81a6 0xc262b18308889b 0x7a222fc2630e31) (w 0x1f9409a800911fe 0x60c03282070192 0xe2a09ac4d11386 0x1ef425a81cb0362)) (q (w 0x7a40cb89c70046 0x6c609a89c3098a 0x6c4032842303d1 0x270c09e845f026a) (w 0x1eca09ac02b0756 0x65c39e40b18162 0x52e242855f0296 0x6d20d8c4210ef5))) (q (q (w 0x95c32641b58aca 0x191c3d583ad0026 0xe5c4ec88f10f36 0x1232009c41b07b6) (w 0x33c4e841df83be 0x7ec1b2812883d3 0x1e3c3d9846f1142 0x7ee0af86a28253)) (q (w 0x25ea1b2c0f30011 0x51c15940c5818a 0xe5c3cf85f0828f 0xeb620c83de8567) (w 0x241efc02103f9 0xe8c214892e8833 0x271c3de81ca8853 0x16dc3d34483832e)))) (q (q (q (w 0x131c29e88a6890b 0x12fe48b8008891b 0x135c1bd853d0c21 0x5c4d5437b8f46) (w 0x13762b080d3098e 0x212270c5291355 0xebc1d883990736 0xe66079897e810b)) (q (w 0x7521d7c5b71259 0x7fc238867d024e 0x1a0432587ed081e 0x182093c44b07ca) (w 0x1f9425740618302 0xeb20eac10b0b56 0x840d241ff8a52 0x2240e781cd03ce))) (q (q (w 0x1632010c4e91056 0x79e20f846f068a 0x27721a2c77d1291 0x2bc360437986f2) (w 0xdbc00340af8dae 0x2440468351071e 0x256a003c07f0096 0x1da1b7c22d017e)) (q (w 0x85c105809106a2 0xab4492407783ae 0x12d4383409182ae 0x82e4e3870683af) (w 0x21210bc41d0e69 0x40c246408586fe 0x1e9c04c41038ac2 0xb2404481ce86a3))))) (q (q (q (q (w 0x84293810d0612 0x8627487a31146 0x1144044c2ad0fdd 0x5c40bc86ed0dae) (w 0x16bc3aa85b30e86 0x7f2184c72706a2 0x1db40c386ed01de 0x1a1c2e587770472)) (q (w 0x88c14082770d22 0x7541f441fd8a92 0x2940fe86d70b56 0x8a40108207133e) (w 0x121c12c86f709d2 0x16cc3a1822f01f6 0xc241a885af0eaa 0x106c25840218e4e))) (q (q (w 0x29406680dd0e62 0x24420eac207133e 0x75404c41fd80a2 0xeb64cf809883ab) (w 0x3ac004805b008d 0xab437681fd075a 0x112c0ea86d70fde 0x135c271888b0e72)) (q (w 0x1d5418480210e96 0xd442d985af0e86 0x7f447140218e4e 0x6c411a8914808f) (w 0x8b41038739123e 0x16e2aa80bf01da 0x6c40eac46b0e85 0x16c00483990e72)))) (q (q (q (w 0x16e156870711fe 0xb3c34a87db13a9 0x16cc48a857105a6 0x12c40d8c74308c2) (w 0xe6448b8739014a 0xdbc3988009084e 0x8d647f85550fb2 0x26d448b849b01f1)) (q (w 0x151439887c30e96 0x1c1c47f80470a8e 0xa4c02d86d68613 0x245a02dc70704f6) (w 0x8d400486d70196 0x23fc184805b06de 0x39a02dc0dd0e0e 0x39e48582950b5e))) (q (q (w 0x42c02dc05b0dd9 0x39c3aa805103fa 0x8d639380210e0e 0x2fc083804700b5) (w 0x1d5447f82350012 0x1c9c010870701ce 0x9540d4826c80b7 0x187c2c786030a26)) (q (w 0x5040a281150506 0xe0c15684510af6 0x215c21083f50702 0x1a5c3b7869d0bce) (w 0xc0c10041418eda 0x1204283857f0312 0x13143a584bd0a8a 0x6d414b888b0dee)))))))))) (q (q (w 0x5042ee80e50e72 0x1a641c0876f0cc2 0x10843b683f50d2e 0x1d0c35486ed0dae) (w 0x60c0c0817102f2 0x1d542bd805b029e 0x1554451874f01ce 0x15a415c80210e0e)) (w 0x10c72701f6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(3,4543754980432328064379527609065607),(6,761165517469425716),(7,1843241),(8,10773132750418941878293),(9,2535588431865492516617699077652508),(12,1099002018432000153),(15,604186074244249553108496318605),(16,136902150922312),(17,70126147101307335890870441),(21,66527433515093),(23,122060220211335),(28,122060220457095),(31,16979255381),(32,1153045212618465439),(34,14647106653327596920841),(35,7416311780993062330500),(36,99135754568056224505602065),(41,139104664338552),(42,117108659921041),(46,136352864993385),(48,905329638242435217),(49,1153027618821628061),(54,74659729681894429093699748),(56,76472675473262179528188052),(59,3914977999496187675971710406951044),(60,5801001898111737049873366395265028),(61,571695147521385064611347100862937682837521),(65,62870636662092569238446220),(66,58492928121032948935642804315765243910),(67,9445602263832808644761),(68,4612122919271846371357),(71,9335097462319832735945),(72,36875816589985437895090205),(74,963878632757076101),(75,563003285574426697),(76,1376309),(77,6641530511650326749316),(79,139102516093015),(80,116010960257179),(81,968373436022988947),(83,8707894651364685815941),(84,19275712700806748665472476677243322387),(86,1153058410315161801),(87,85772108210197),(88,7748727257364615445190966279594066),(89,77380587606836832525320352),(92,69822882543159460287029401),(93,9335083936124767641736),(94,139101174472756),(97,99516339626118),(98,1098999269652930707),(99,120960574726291),(100,126459139006569),(106,1376321),(109,77380587534781988608811208),(111,12618036865012607475737),(113,85768417288277),(115,139104932602037),(116,120960574595205),(122,968373436358566035),(126,1967626492090138552566257545297941),(129,7859128211055597133957),(130,7416311777694326096007),(136,126034243351507530727178313),(137,14610028496152160346139),(139,37782510954696409776373792),(140,58337201659966613343051918),(144,5111771404985539376767139130613924),(145,995397782834733202),(146,136350717116469),(147,62642404902181169162585418422836265012),(148,34897276692591538705302151812328672093124090609708),(149,33551012250551835888664620),(150,139103322218702),(153,2474681780119004701627357191184404),(154,123703179010133),(157,8117436686676624883865),(158,1245305),(163,105565935378583),(165,574474002144062851231320973444),(166,8301940156211544694937),(178,106389051208817216156344337),(179,623995532835148849702751273124),(180,1139528367697231896),(182,136349643374645),(187,544992185599828041),(190,9445602263833278390417),(194,68009752068145200797679752),(199,139103053717710),(208,70126147096801536703266948),(216,616567891455576285004984221792),(218,1121514518205604009),(219,126455716831366),(221,59489605696771159777096836939048624165),(222,711654512695975969),(223,109957673000977),(233,1008916273667170389),(234,136902688120928),(235,106115557081140),(237,102816216842384),(239,881448370804924729788666880045),(241,135802303709236),(243,7708187196958725059795520710180941),(244,815244452025278597),(245,9445854479156642119833),(246,125355601207437),(247,905316444102901908),(248,918838238302544004),(249,1139547610426122409),(253,7379346201161308053533),(254,905311496703254663),(255,74357977846845786440712392),(257,1026935627428962436),(258,1153027619224346784),(259,905316444572688532),(260,9076843046387410649286),(261,1031430430090666036),(262,16040706239),(264,1245249),(265,1117015866312695895),(267,9298113844446847803421),(269,106115355779217),(271,122060220711091),(274,1376377),(275,15237560078127516311578),(276,92917927051288),(280,11275280437),(281,1032478869281591418403330236437),(283,841827035254919523731119710245),(286,103366241058964),(291,70126146921143557438939268),(295,139104932864215),(297,1711436585998581852),(309,1540284404713701401),(313,123160269267102),(314,8043649714781443809426),(315,1711436584387518493),(322,435807790236709231395010084996),(324,1121531561441304745),(327,139100905971886),(331,136904768676021),(335,31133566511758590756855830),(337,42539210835689464714122129626433781792),(343,1139547059529613432),(344,106115691282591),(345,2353014556271264705351282738774036),(346,1121513419298078868),(363,7121204408210355814535),(364,107599010100150317097787465),(366,70126110063690805383864486),(369,76473118411316922678583449),(370,126035128817741066922393660),(372,9002970490153102155909),(373,36574286156395326886043728),(376,571997214854618546194724626564),(380,74659582035878196790231193),(382,8596943937406124630164),(383,31435871780660690543042582),(384,1121520015763644441),(386,812120101569158100485778120709),(390,136904701288617),(392,9002880402216092803241),(393,8560329705974398599375),(394,999917328669024391),(396,1245237),(400,12819210398),(401,70126184003803232857030790),(402,13245311747856249012274),(403,54708505568571483967103049),(405,74357535124984168784773257),(406,616564567352370770334988017812),(408,1112516666678870180),(410,1139534415078768788),(412,224306412503116),(414,123158188204128),(418,869282149525782660),(419,139100368904339),(420,139102516584605),(421,9445872497405590012092),(426,139104932864213),(427,15385147559110341468186),(428,1139534415212847257),(430,1135030266232430748),(432,4501501007125659033647),(433,13208364209366677250121),(434,968358042658816132),(435,77378373736312819101728927),(436,9445746396615620960409),(439,1121499673456222355),(440,1013367096602173492),(441,7637744768020833730696),(442,74357203016034095333597334),(443,6235720156976914792583),(444,126457260597391),(445,75264155626138957646078084),(447,12986944727638820380745),(451,123709689569481),(452,123709689569425),(453,126457259958377),(454,136905708314793),(460,968384431541919879),(463,1121516718168203417),(471,9298280532616561557685),(473,9445872482559229943961),(474,37783211944482009554362428),(475,26297199087456973920190468),(476,9187491975735597891741),(477,309520072249196622820569219104),(480,77380587539282838114705577),(482,124825391327876395779563582),(483,8449568166842304110745),(484,107598678058758090038738980),(488,37783396443450691880722449),(489,122060220711062),(492,8265100717856723771444),(495,70126183801112658296488069),(505,8449626716386238996644),(506,4612122918174146691103),(509,37782510954694208404062237),(512,74357203016031898994720918),(515,1572917),(518,9150296695277598974025),(521,1108009218089869447),(522,9298271529816292950212),(524,70126183801112658967593094),(529,8449514115399096279176),(530,107598382910852910686052425),(532,1031448024424554697),(533,9076870067984168173734),(534,119860794851527),(538,136904768495712),(539,2031669),(541,5030607094577097779253734966329480),(542,1135030266232471708),(545,299616552193190517850537328672),(548,12986944727089064181789),(550,1032473428561973812063675949092),(551,1040449725516660871),(553,1035942826683719814),(556,9187347842953188188308),(559,1572985),(560,1121520015763841193),(565,136904298799297),(577,8560320680630919962790),(578,9298280532615622033577),(581,140754200338657),(583,9445602263833949544608),(584,3210107310480587538436),(585,140754200477877),(586,959370086871089305),(587,73753072138612911082086548),(588,574473397090807682966138028164),(589,1031441426146336915),(591,1008928926104912016),(594,99516071190662),(596,609136625512415407028844134536),(597,136904298897532),(598,1013397887357468807),(600,37782510945686461540909076),(604,309521885637935051963451965500),(605,1121527164670107745),(607,720660062952112260),(608,1026937826452086931),(609,968380033428299912),(611,9002970490149880799365),(613,869281050014154888),(614,1121518367771648213),(615,12986944727638819987481),(616,125357748330601),(617,623996741465658408673387733145),(619,16711999717),(622,959366236701008005),(624,116010624778388),(634,1153045214430617760),(641,7010555477762455486575),(652,3481959),(653,124825428261900238447108166),(655,1616840099679748127),(656,15532708012996233412658),(698,17181909224),(699,869283249036984350),(702,126035128804232467466305562),(705,210013029638203),(712,63140865368410444705342629295335899156),(718,9445872506202488479932),(720,8449478080004806123673),(722,210014909087809),(733,815239503753126021),(734,136905708339252),(735,218254266122244),(736,35062427851553545898213396),(737,77379554359466430687420575),(740,126035128795223068785541180),(741,3547445),(745,968373436425642131),(746,761192459464155268),(749,3416349),(750,10603913239),(751,3547421),(755,3547423),(757,3350821),(760,103366958002694580072947734),(761,224854020571180),(765,3481957),(766,136904768757953),(767,1098996520874180756),(771,87971199107205),(772,959382182841196677),(774,3547457),(778,2109610786955935926285395390889992),(779,3481929),(781,1013416029299310728),(783,217709342736460),(784,15385134060406556999730),(787,1572889),(788,3449173),(790,3514709),(795,841892318614237775160523653149),(797,9335065917328211648665),(798,1031423831812808851),(799,117108257235078),(800,954873080286224471),(801,125358553636981),(805,3514721),(807,8412616104406569263134),(808,8412670170691841892436),(810,1032474637598514425730978979908),(811,3449189),(814,3383655),(817,59156568563266547544185103954687098884),(822,959376683940782227),(824,15237560107816880586802),(826,563016479713959967),(830,4612231011163079114812),(831,761196308224721031),(836,1720443782971269151),(837,5192923331761572835450359744471250),(851,981902929958609095),(867,92919001399433),(871,136346421878869),(882,117658348167263),(900,9150274193224595308596),(919,68916889154720540321357977),(940,954873080286290009),(943,1013402835562471559),(944,210015110283295),(947,110511187443849),(948,3416421),(949,3383639),(950,210015110307871),(951,3416445),(952,14056855885013754445856),(953,2535603292888878138225496202870816),(954,309521885785522518650746675232),(955,3383679),(960,107598678076773038438522948),(965,1013397337601654920),(967,4612231011163213332542),(968,990909030104211609),(969,1139547610023534761),(973,240188780772721991280060792854),(974,3137889),(977,136904701550793),(979,140754200109225),(981,3416405),(983,73753182891143743537709225),(987,2352999702199755993894608833871892),(990,106115355779241),(993,84122639433780),(994,3320765255823988736044),(995,140754200461527),(996,1098981675319402643),(997,1121531563521679529),(998,968384434159108228),(999,9335178538107838931125),(1000,9445872513898734166197),(1002,140754200223957),(1005,105015844151461),(1008,4612231011162810671135),(1010,87971199082632),(1012,725165861937872960),(1014,3449209),(1018,4612077878328575647773),(1019,8560158544446727987336),(1021,118207768879236),(1022,869294244422164616),(1025,136905708339413),(1026,255046176938117856474140295190),(1027,1711436585662906428),(1029,116556621946973),(1030,1026918033095172228),(1033,761196308493181061),(1039,3449175),(1040,562998337772101663),(1041,3449143),(1043,103366240837765),(1047,2535603292888472287334577115463712),(1048,16644571177),(1049,91819959591047),(1051,3514711),(1053,210023566000190),(1056,1153058410315186357),(1059,2535603292888472296343975930331168),(1060,12654903335411828588576),(1062,1108003720128938134),(1065,332154142371945100605128185934290384232468),(1069,1040433780048076967),(1071,1474585),(1072,117661166788679),(1073,136905708339381),(1074,959382182505652377),(1075,1376281),(1076,8458230324885248585012813404741700),(1080,2454458795566616731238801386766365),(1081,106390084249006641569308697),(1082,62870636653085369849487502),(1083,1031445275242299525),(1085,716156463458951304),(1086,9445602264933125587089),(1087,841837009925958029095454613524),(1092,23576857594774246954082331),(1093,136904567349449),(1094,140754200477909),(1095,1121531562246709441),(1096,1121530462735098049),(1097,1121520016703365301),(1098,3121509),(1099,1108009218089869510),(1100,287230502265566441726428758036),(1101,58337533773424132162265223),(1103,16040648878),(1104,4095641104608263618604),(1106,12581242475301330321500),(1107,9002826357370088792197),(1108,9482639885309171630216),(1109,124807187701924),(1110,8707894637619112747177),(1111,124806717800596),(1112,968391031027835033),(1114,37783211921961261162004511),(1115,13208332683068834390054),(1116,959377233696587923),(1117,9445746381770133438623),(1118,1108003719927685270),(1119,139101174472878),(1121,1112506216687542405),(1127,7896021713497137275014),(1128,136904768676053),(1129,7674777890300112208007),(1130,990909030104211589),(1132,9002898420463094104198),(1133,12986944727638819995679),(1134,623995532539951397781544075412),(1136,73752887671172173986431108),(1137,716156463525970052),(1139,309520072249196622818757050399),(1140,12581228961202705154098),(1141,117110136283270),(1142,70126110207819738898301060),(1144,2352999702804366491168061698342932),(1145,1040453574142902404),(1146,36876296218843253006073888),(1147,968361891083722887),(1148,309521583664748079435978833952),(1150,905323041642504345),(1151,905323041642455173),(1153,9335065917328211574932),(1155,130307430326444),(1156,75264118773201901591314632),(1157,139104933036225),(1158,136905708314825),(1159,9187514494832574906515),(1161,87421443252359),(1163,87971199090823),(1164,9482513769128321556613),(1165,20771540433842114880613154476613959702),(1170,36875816589985437895344160),(1171,2231322579063310946033274303594518),(1172,7121298999747663880337),(1173,139104932782273),(1174,140754200223925),(1175,1031445275242807497),(1176,102762421346446116274118676),(1177,240188780772735502629034262550),(1178,37782510941183411803652118),(1180,77378373745324965554774164),(1181,1098999269653364869),(1183,12544222866020157857817),(1188,869282149525799060),(1189,8043649699386536173714),(1191,1031441426750709908),(1196,1121499673456427141),(1197,1121499673456427156),(1198,210015110283329),(1200,1108007568553951367),(1201,136905574121687),(1204,1108003719927357575),(1207,7121289985950399856799),(1210,138003609215111),(1211,1031445275242733716),(1212,8449599694788474871961),(1214,77379812613877415105822880),(1217,1153060607123661005),(1218,138554371571901),(1219,1108007568822427783),(1220,136905574113449),(1221,64987400661665223802036359),(1222,7859218305040390627481),(1224,990910129817165977),(1225,1108007568822427798),(1231,905316444572688534),(1232,16040706225),(1233,1031427681311695017),(1237,1098994319703179412),(1239,140754200338601),(1243,846776246755074181),(1245,332154142371945100606013643177120267698261),(1247,9187523500931043066009),(1248,7859218298442515480729),(1249,1843368),(1250,7121289985950399848601),(1255,1139534415213011077),(1256,761196308224704645),(1258,135802303979684),(1261,959372834039341206),(1263,1720442134777831503),(1264,8301904120816382148741),(1265,554659404806737431020709216392),(1266,87971199090711),(1267,7121298999746992791705),(1268,64684652517758775514513542),(1277,5903674260050381160580),(1278,869283249036984348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678450,get4 s2678450 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678450 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0407080af0961 0x16e01f87550836 0x106c22580fd1131 0xe5c1f080e10a8e) (w 0x3f60da886681cb 0x6c407281418e72 0x51607387550aaa 0x11ac3a1805b0281)) (q (w 0x1b0438381450526 0x22b43ba874a80b7 0x9ec14184ef0f8a 0xaa428288470ee6) (w 0x249447a85110556 0x57421089350f36 0x112c1f380e10af6 0x1b5c06b8458828b))) (q (q (w 0x1bdc1448533028a 0x1d3c07e873904ca 0x39e07387550f46 0x1b0402d873103aa) (w 0x16e01087070e4e 0xc6207ec41b0761 0x249202dc05b0042 0x516225879b0a2e)) (q (w 0x1cc401f80e50ea9 0x219c230874301ce 0x50401086c10e4e 0x39601086c10e4e) (w 0x39e01086c110be 0x50604f803f0e61 0x6260bf843308f9 0x220d4c0e7086d)))) (q (q (q (w 0x6c647f85d30732 0x1f0c4c688b9097d 0x6c439c81350e62 0x4f4383818311fe) (w 0x39c3a987270352 0x1d5433a86ec83ab 0x2e414384d30282 0x8a421187f70192)) (q (w 0x1c9c07d82670dee 0x5040ea81a90e0e 0x1d4c39c802b098a 0x39c3a9813d01ce) (w 0x8d609e87528403 0x2634112426d81ce 0x1d4c100873104da 0x6a4383872701ce))) (q (q (w 0x4f40b881b08403 0x1c1c07387530e4e 0x17fa136c2010352 0x4f2144c56111b2) (w 0x1d4c39382010362 0xaa60d4870701ce 0xaae05f80ed03dd 0x654476830f0012)) (q (w 0x8a44c6842303a2 0x39c3a982690d82 0x6a438382010e4e 0x11141f788708453) (w 0xc0e18780f307a6 0x9ec14a88e70ea9 0x33c0ca823d052b 0x107415583030012))))) (q (q (q (q (w 0x263436b873107de 0x53c3a1875302f2 0x150438386ed027a 0x1314273874b0ea6) (w 0x6a407387270452 0xaa4136820103aa 0x40420289928453 0x1b0409b809d023a)) (q (w 0x8fc292826904f2 0x276115823d13aa 0x1cc400480c90605 0x263415582f10dae) (w 0x15040a7874302f2 0x65409e87530e96 0xb0c3de89a3013a 0x1d4c3938229057e))) (q (q (w 0x7540d4870701ce 0x894154826d0402 0xd5a04ec0e70ea6 0x11c40f38129027e) (w 0x15ec228878f0b06 0x1a0432586790eee 0x19ec3b7825303ca 0x106c1f785430ad6)) (q (w 0x192c0f38128823b 0x1a04093876f0eee 0xa0c13e867b0cf2 0x14fc1f2867d0ad6) (w 0x26da093c4210af6 0x108436641298332 0x16bc42041378836 0x66642483ca827f)))) (q (q (q (w 0x1c1a0d4c15f07f5 0xf6c07e41d59082 0xfc3aa8547072e 0x79648c870681fb) (w 0x137c2b188030e61 0x80604b873883cf 0x79c0f9875501ce 0x7ce26f843483cf)) (q (w 0x101c38341e783ce 0x79e0f38229861a 0x112c1da82bb0025 0xb72009c41b0a8e) (w 0x82444f89a1096e 0x135c14b85630976 0x262429385290626 0x8a20f3c1e709be))) (q (q (w 0x1c1a0f3c1e703e6 0x270c3a141f38132 0x124c383420983ce 0x1cc444787428453) (w 0x9b6485875484a7 0x36e21880db08fd 0x23ca154c8f70011 0xa2438342bb86ca)) (q (w 0xaec07688f28513 0x2401681488577 0x181c26185d304ea 0x10aa13ac17101e2) (w 0x246445842bf8062 0x4da161c7d506f6 0x12fa16ec40b0e5e 0x32c14985d3104e)))))) (q (q (q (q (q (w 0x113a181c1790ffa 0x42c0048317057e 0x9d44f342bf8ba6 0xafc233820d1342) (w 0x5c41cf86070576 0x1144048420d8ac6 0x1bb4078820c8123 0x1cc436b83ed0122)) (q (w 0xb0c16e830301ce 0x8242bd80990e0e 0x24ac3aa84d703ce 0x1c642b1826c841b) (w 0x834100820884db 0x27a4084420181ce 0x130400184dd021a 0x7cc26b837b01a6))) (q (q (w 0x39c18f82010e62 0x79c38c820d04da 0x256c38341f38d82 0x244c2dd89fa8403) (w 0xebc383416f82de 0x21a413d82e48413 0x3540f9420d8836 0x3a44d540d583ce)) (q (w 0x352074c8d501b2 0x79e383830d10ce 0x7ce387803f0e21 0x24ca0dfc1bf0d51) (w 0x79a136c4470822 0x5f206ac0d504b6 0x534393417d843a 0x11dc4e0414d8e0e)))) (q (q (q (w 0x14c412b87070f22 0x79e3d384e91006 0x18dc29481870951 0x172c31487cb0e0e) (w 0x1a443468565036a 0x1fd416a88070e72 0x1bb419b827f084e 0x5ec0b984790dae)) (q (w 0x1e9c03284e901aa 0x1d540f387310a8e 0xe6420c41b58f26 0x1f9410384e901aa) (w 0x95c0a642bb80ca 0x1e4c3aa87f50dae 0xaec39c81e70e62 0x11a0a6c727036a))) (q (q (w 0x534376875f07be 0x1940da8207133e 0x1b0439384e901aa 0xc0439384610e32) (w 0x1ddc058414d8e4e 0x53424240b18ed6 0x153c4b181f2836b 0x6d607384e9036a)) (q (w 0x218c19180030931 0x35415a85310ece 0x79e24d82e709c6 0x7ce01f887f0ea9) (w 0x1c1a15ac565112d 0xa4411f42938526 0x7ac38342bb8336 0xafe078894883d7))))) (q (q (q (q (w 0xfbc20d811d0cf9 0xb0e183898a823b 0x21d4046803308a5 0x1c1a046c37900de) (w 0x32c38340d781ae 0x8b611687068197 0x1c1a14ec29d0e0d 0x8fc38341918322)) (q (w 0x90e1218706847f 0x1c1a120c2410e0d 0xa443834287850e 0x34e06987068523) (w 0x1c1a122c2450e0d 0x2fc383423d847a 0x33e0678706817f 0x1c1a06cc0d90e0d))) (q (q (w 0x156c38342d58aaa 0xb962b0870685bb 0x1c1a180c55f0e0d 0x8ec3834195832a) (w 0x8ae11587068477 0x1c1a146c28d0e0d 0x66c3834197832e 0x67e0cf87068337)) (q (w 0x1c1a0d2c22f0349 0x1e4438342a18542 0xc263fb8706860f 0x1c1a186c8270e0d) (w 0x22c4383431390ca 0xa3e1478706862f 0x1c1a191c8a70e0d 0x22ac383435190fa)))) (q (q (q (w 0xde6457870686af 0x1c1a07ac0f50e0d 0x1304383437b919e 0xe0e45c87068703) (w 0x1c1a1ccc6090e0d 0x25e4383439f91fe 0xebe4ac8706875b 0x1c1a1d8c8d90e0d)) (q (w 0x1f4438343b59272 0xf7e3e787068797 0x1c1a051c0a30e0d 0x129438343e1925a) (w 0x4ee09d870687cb 0x1c1a0d0c22f0341 0x18f438343e79322 0xfee4df870687d3))) (q (q (w 0x1c1a203c5d30e0d 0xc9c383440f8b76 0x10463368706864f 0x1c1a20cc8eb0e0d) (w 0x2754383441f931a 0x10d639787068857 0x1c1a21bc5a10e0d 0x240c38344238846)) (q (w 0x1c60388706888f 0x1c1a227c63b0e0d 0x1f24383406d80da 0x116647e870688a7) (w 0x1c1a1a4c3490e0d 0xd1c38340238046 0x118624a8706868f 0x1c1a1e0c3c10e0d))))))) (q (q (q (q (q (q (w 0xbe438343118622 0x2ee05d870685f3 0x1c1a053c0a70e0d 0x10ec38340418082) (w 0x26e117809a8877 0x1c1a117c2970e0d 0xcb438340c7818e 0xcb64498706852f)) (q (w 0x1c1a0a5c14b0e0d 0x7a438340c38186 0x119e241870683d3 0x1c1a235c4e10e0d) (w 0x1374383446f936e 0x6c60d8870688ef 0x1c1a094c1290e0d 0xdbc38341038206))) (q (q (w 0xaae155870686df 0x1c1a072c0e50e0d 0x9d43834295852a 0xc0e181870684eb) (w 0x1c1a0b7c16f0e0d 0x3a4383420d841a 0x4fe09f870681d3 0x61215dc2bb0e0d)) (q (w 0x1034394418580be 0x81c4e1440d8e76 0xffe1ff811e88f3 0x9da23ec3790941) (w 0x164213bc4210ee2 0x120e2a28781112a 0x272242c0d110ed 0x9a43a94487863e)))) (q (q (q (w 0x124e04e8718891b 0x11620efc1e103bd 0xfc3aa41e182e2 0x148c2998242892b) (w 0x12860ab88da8933 0xcec19f844109e9 0x8a624c82288883 0x15d41148531092d)) (q (w 0x238224bc0d3111a 0x55c13b43a5874a 0x12962ca850082af 0x253a254c0cb0219) (w 0x7d401344af819a 0x262013c19d0946 0x1294122419d878e 0x9c0ce819f014e))) (q (q (w 0xc2c31f800912ee 0x14e429e855d0676 0xb9c24d8767065e 0xec0698108804f) (w 0x13641d08027063a 0x1d9c173832f066e 0x9e1e380990936 0x684053c4e30249)) (q (w 0x10fa092c2e701a2 0x4944bb419d869a 0xe8c0138387033a 0x64c1a78500824b) (w 0xb9c2ae83f30f5e 0x1c6a0c9c0270a72 0x3340f382570996 0xe8424d8767024a))))) (q (q (q (q (w 0x10b2092c2310326 0x139c3d78333069e 0xe8c29c82e70aba 0x64e013849b0ece) (w 0x14e4199808f0859 0x138c1188752811f 0x1d9c1738125011e 0x64c24d83a3004e)) (q (w 0x10dc175833c811f 0x27c3aa819d0a7e 0x1d4c39c840b06fa 0xd041b68333098a) (w 0xeb4069834d03ce 0x9c1c38193011e 0x14f41d183a10ece 0xd02013c49b05ce))) (q (q (w 0x10a4217838711a6 0x24028892f05ce 0x157401382e90936 0x63c1fe819c811f) (w 0xc3c16183d3065e 0x73a092c05101e6 0xf41c9810b0116 0xccc1ae834d0076)) (q (w 0xf627382e3078e 0x23c02883130462 0x1574174849b0012 0xb9c01384af125e) (w 0x23c028803c8117 0x1574174849b0012 0xb9c01384af125e 0x1bbc3728156807b)))) (q (q (q (w 0x2b43a286d90eae 0x243403089130b72 0xec0c78393082a 0x494189832906da) (w 0xba424d8009011e 0x22c17384af0aba 0x9c497834d06fa 0xec05383328077)) (q (w 0x2404580510626 0x9c2ae82e90936 0xcda01dc03d05ce 0x22c01e803b014e) (w 0xc4c24d800900a2 0x9c2ae82e905ce 0xee1d18340804f 0x159415a84130635))) (q (q (w 0xca41af86a6807b 0x22e3fa849480c3 0xf606a833f0079 0x1132009c0130929) (w 0x1ce2047c7ab046e 0xc84166403f807e 0xdb404d83d2814f 0xe840c4847b077a)) (q (w 0x27c35c8463139e 0xda412d83550d86 0x26e2d884310ab2 0x5a4056c24f0d85) (w 0x1cc2092c25d0136 0x4940abc359007e 0x1ce204dc25b0136 0x96c0b4409f813e)))))) (q (q (q (q (q (w 0x9741aa816c824b 0x97412d80ac82d3 0x2ca056c169024a 0xd640c185b100a6) (w 0x26c056812d04ba 0x4960ab80ac8167 0x86c19a80c10509 0x260c1c881f10076)) (q (w 0x49406d847f090a 0x2cc145829b117e 0x26c0568183025a 0x270a01dc4870b62) (w 0x194204dc03b089e 0x135437b84c50046 0x241c1a540ad8e3e 0x167416e83c10622))) (q (q (w 0x10c41e58537017a 0x270c39885b10076 0xb7405e82408167 0x8f206dc22d0183) (w 0x8c2684125832a 0xcb411a4023898a 0x2ca01dc09b0076 0x2201dc03b007e)) (q (w 0x90411e822d032a 0x1d3a01fc2dd07ca 0x25c24a409b81aa 0x2ce2648424812f) (w 0x136c105885b08cd 0x55e26d8309025b 0x5a609b82170db5 0x5b639a87610dc5)))) (q (q (q (w 0x1f622e807d0285 0x243fd830f1099 0x9c17c83830732 0x1d120a1c3a1083e) (w 0x186c24c888d04ce 0x2384263802503ca 0xc5c1d080d305ca 0x28a012c7390286)) (q (w 0x24149828707fe 0xc5c1f382e50762 0x10fa0a1c0d3057e 0x21341fe81e3017a) (w 0x276c0c18033005e 0x34c07989170212 0x6261f3831706a6 0x186c01283d90ded))) (q (q (w 0x6240a184c705de 0xb9406983170742 0x74437b40258e72 0x1d0c4f089c28327) (w 0x101c004419d819e 0x8f20e7c1830343 0x6740d041d18526 0x89c3e241a18e72)) (q (w 0x1f4098806b00d2 0x1a4434385e70bbe 0xfe42bd82ad0b1e 0xa1c0eb811f03f2) (w 0x1a60a7810f04f6 0x1a40f183a906e9 0x27f40c086a5084e 0xae43f481710aee))))) (q (q (q (q (w 0x1d5439685430342 0x8b43fd80a30182 0x6740e78009017e 0x101a012c739004a) (w 0x1d141f0836f058e 0x6740e78009004a 0xbd416140258e72 0xbd416189e280d3)) (q (w 0x14418780030176 0x1ae0cb86f680a3 0x3cc3a181830959 0x902012c739004a) (w 0x74203ec5290a7a 0x8b412140a38196 0xa4409440bb817e 0x43e08e86e08183))) (q (q (w 0x47e36b80910dd9 0x4a636b84a10dd9 0x11ba05fc0bf01b5 0x20403b40db833e) (w 0xc0258007056e 0x8c2b5404b8302 0x6fc23a86490fda 0xfbc39840238eb2)) (q (w 0x32422288f900ef 0x1f3421182f107a6 0x1342040c46d07b2 0xa44221838b025a) (w 0x8e3ac81bf0046 0x53c06781010101 0xa8a040c0650556 0x1a82098c29508a2)))) (q (q (q (w 0x193c37086c507a2 0x4c629f857b0262 0x1c7a0cec1fb0d95 0xed409d410f821e) (w 0x5a4065829302f2 0x686205846d0b6a 0xdda038c0cb00e1 0x2f4092800901e6)) (q (w 0x38c39841cf817e 0x7240d984ea81c7 0x13c4e281910612 0x102c03880e28367) (w 0x15a423683d90342 0x11b41ec80e28343 0xd940f740e382f2 0x9cc1e941d1824a))) (q (q (w 0x40400487cd00a2 0x38c0d04051819e 0x7440c0805081c7 0xf640d880650986) (w 0x1cc2028c0bf017a 0x11b41ec80230a86 0x38c0a781810203 0x4020d0c46d00a2)) (q (w 0x4a2080c0cb037a 0x13442b586810c96 0xb2c025820b0c86 0x1d6405e8101043a) (w 0x24065846d07b2 0x1a025c0bf019e 0x7c0fb4007843a 0x6cc0c884fb06ae)))))))) (q (q (q (q (q (q (q (w 0x7e05e82dd138a 0x192c0ce80850e61 0x15ac33d86810f56 0x82c32184d10046) (w 0x12c003801f0f7a 0x33c06580090052 0x1d640d081cf014a 0x11b41ec80bf00a2)) (q (w 0x1ba2003c0e30ad2 0x43c3988327023a 0xa1c105808709a2 0x15a42da80e30f7a) (w 0x11b41ec80070eaa 0x5e40c08130803f 0x9ec04382d3029e 0xf643ac84d10cfa))) (q (q (w 0x604011404b88da 0x11b41ec82d3029e 0xe2c3ac867c8047 0x8c13d8291025a) (w 0x38c1ec801f0096 0x14fc2b4846d0b6a 0x19f200fc0070eaa 0xa1c05c80c900ee)) (q (w 0x2040e8827b0522 0xaac0d880650846 0x38c0038755003e 0x11b439c822507b2) (w 0x181c2ea4007804a 0x3c42618407003f 0x191c25086ed02e2 0xc0c262820d0dae)))) (q (q (q (w 0x1d2c11783ed05b6 0x1ce43a980e50e62 0x9423683d9000e 0x12e2b2838c8047) (w 0x5c4043820503ad 0x55c21d80910dde 0x1b1c36c83ed0af6 0x12c39987290b6a)) (q (w 0x8c1f481970146 0x121c23683d90b12 0x8e39c8025000e 0x8c3aa892b0ea5) (w 0x1c2011c739000e 0x1ccc20e86d902f2 0x102c23683d91256 0x144181816880a3))) (q (q (w 0xf6400387390046 0x1d4a011c02508da 0x8ac3ed4007800e 0x28c21b82d3059e) (w 0x6240a1405182f2 0xb6c1c287b680e3 0xaa203bc54b07da 0x2060c08407081e)) (q (w 0x23c41f6876d0dc1 0x19143bb816d0a8e 0x6fc0b481bd08e6 0x27140ed80a0810b) (w 0x21415882750292 0xe541d384450576 0xb4195802f0a7a 0x3cc48b810b014a))))) (q (q (q (q (w 0x6c420384ed0012 0xb603883030eaa 0x7da017c22b04f1 0x1cc01781dd0336) (w 0x9cc2028403041e 0x13bc01b84690a16 0x25a41eb88bd07aa 0x1ce28b83950b1a)) (q (w 0x804084853d0655 0x21e117856501aa 0x191c288876f00e5 0x5a42368473010a) (w 0xaec0ee4073837e 0x14f40178037041e 0x25d41e9850b1296 0xc544c389610072))) (q (q (w 0x15944458073088a 0x24ac3aa80d505aa 0x53c03880810606 0x29416082c902e2) (w 0xdbc00480f3010e 0x1a2017c3e1058e 0x1f341e9840104e6 0x24079802f09da)) (q (w 0xb40b882c706de 0x24ac2b2846d00e2 0xf8406a82d5045e 0x127c197402d8102) (w 0x182017c3cf04e6 0x46c017821f0812 0x8ac27684fd03da 0xc3404385370a7a)))) (q (q (q (w 0x8bc1d780db08de 0x304002808101aa 0xc5c21e80cf057e 0xf84181892b03ca) (w 0x9cc18d821e800b 0x8ec25185010676 0x6c419184ed0a76 0x79415f8005058e)) (q (w 0xb400180cf0182 0x24ac1f0822f05aa 0x1ce4011800701aa 0xf5a001c02508da) (w 0x3cc084803300fa 0x5c42da8350800b 0x27943cd4007817a 0x11b410983bb0a22))) (q (q (w 0x57c210827b0896 0xe7c00440238db2 0x8c1c181fd004b 0x11b4399870907b2) (w 0x1d5c149800302e2 0xf6c1dd4023817a 0xc0af80230a8e 0xa4c36c842104f6)) (q (w 0x1aaa011c0bd0eae 0xa441588023000e 0x3bc082400788da 0xd14186810c8047) (w 0x48c21a402d82e2 0x504001402f8272 0xcc48587528067 0x47a019c1e30eaa)))))) (q (q (q (q (q (w 0x1b5c2bd83e30842 0x1bda01bc743013a 0xdc0014039871a 0x5f403a40338066) (w 0x4e400e81ed06b6 0x123c1da81d90276 0x760bc823d00a2 0xdbc0bc8125097d)) (q (w 0x8f40f6802e80a3 0x36c25f402f82f2 0xdbc1158051005e 0x740bc85b50402) (w 0xfc37b402f8066 0xd241578267122e 0x5e400e802f0b5e 0x7600183c30066))) (q (q (w 0x4d405687e10dc5 0xce2068732805f 0xbe00183c3005e 0x20340d183210595) (w 0x5c1bd82410602 0xf0c48b810d020e 0x740c1823d0006 0xbc3208032807f)) (q (w 0xc1e1820108c2 0xbe0c184470eaa 0x81c017822d097d 0x740c1803f024a) (w 0x8c012401d805a 0x43400b80088047 0x60c23c4017922e 0xf0c09a840c804b)))) (q (q (q (w 0x104423b85d4805b 0xb4398402f8c36 0x1cc409a87528067 0x9400185b3005e) (w 0x170c016402f9386 0xb600182870522 0x60c2fe82fd0451 0x3e42088730807f)) (q (w 0xa441e181c11176 0x1864be81d680a3 0xf0c07c84110065 0x71c16882b10006) (w 0x434083805100c2 0x60c1488003122e 0x270c017803f005a 0x1d12012c01d004a))) (q (q (w 0x13542494007800e 0x1d0a016c2b90056 0x1bda017c05b012e 0xbc003802d06ce) (w 0x7414382910006 0x1a016c171004a 0xc7c0f5805d024e 0x27436b87310896)) (q (w 0xac416887bd0e86 0xc15c8171005a 0x1d5414382910526 0xdc012801d017a) (w 0x2f43aa82930006 0xda003c025003a 0xc05e87550526 0x19a016c025003a))))) (q (q (q (q (w 0x5bc48b810d08ee 0xb400e82c703c2 0x12e4398402f800e 0x41c0758023037e) (w 0x15ec163827b02de 0x1d5400380030896 0x74016802f017a 0xf6c0f0871e8047)) (q (w 0xc017802307c6 0x7a44714023805a 0x7400382c71292 0x1e011802d05ae) (w 0x1d0a00ec39f008d 0x1f0a003c025000e 0x8e0038003026a 0x17f426283710e61))) (q (q (w 0x1d4c00380d30006 0x1f0c00340238046 0x151c09b85c0804b 0x2943a1802d892a) (w 0x9400380d30196 0xc01082fb0046 0x2c40158728805f 0x1254016844b05f6)) (q (w 0xb607e8625072e 0xc394838b0055 0xbc0128487094e 0x32c052802c8057) (w 0x940e9800701a6 0xbc0118003090e 0xb40bb8744805b 0x8c012802f0056)))) (q (q (q (w 0x52c26840238006 0xc7c26a86f70716 0x131400380d3019e 0x13c37b4025813a) (w 0x1b3c01287528057 0x26c00387c30006 0x25c01040038046 0x8e41086ec800f)) (q (w 0x2dc0f9848111d1 0xe5c2a686d70e96 0xc111802300c6 0x17f427285b30af6) (w 0x1c3a180d50e9e 0x5340da87208047 0x1c1d582b90046 0x74a003c0030132))) (q (q (w 0xf7404c814d036a 0xeac00182b9000e 0x8e04c8002800f 0xafa012c2590005) (w 0x1db449886ed014a 0x172434686970c52 0x15ec001854d0b1e 0xb620d83ed05b6)) (q (w 0x3c4261890f0ba9 0x1db437681791026 0xa0404786d70d2e 0x106c3a784c9005a) (w 0x1ce406a800307da 0x8416d831f000e 0x7a016c0250dee 0x5c407884c3121e))))))) (q (q (q (q (q (q (w 0x3b4487401f81aa 0x3cc33f402f81aa 0xde1c481848067 0x6b42df8113025d) (w 0x9541cd85db0356 0x1e441185210bc2 0xdc354807b02a6 0x120c222834309e6)) (q (w 0xa0421381ff0682 0x1b5c22080a50036 0x181c40989d101ba 0x132401980090016) (w 0x60c2d9803d0902 0x3543a1874f1122 0x15942c4854d0756 0x88c16d802f0af6))) (q (q (w 0xb437682ad0006 0xc7c01286f7003e 0x2e00387390042 0x2c3a5804b0045) (w 0x1d52003c0070e72 0x125439c800b9256 0xcac2614007800e 0x6e2b280d501e2)) (q (w 0x165a00fc7a70045 0x25417940258d16 0x13fc10c80a6805b 0x69444d402f8b2a) (w 0x166414c828b117e 0xefc068863f005e 0x26bc0128439005a 0x15a402980030766)))) (q (q (q (w 0x14c429685af0016 0x7c01187551216 0x1c39887550b5e 0x7e00387308017) (w 0x6e1d0801b11a1 0x60436b81bf04ed 0x8e001814f02f2 0x1bb422880890005)) (q (w 0x102c1fa40258016 0x1aa40df80c502b6 0x264409805f0012 0x1b5c066810d122e) (w 0x1bb42288023004a 0xc7c00f85530006 0x262011c00b0042 0x3ac077800913a2))) (q (q (w 0x7c00189db019a 0x7a012c02302e2 0x6a436b401b8036 0xc02a80250d52) (w 0xf8c225801f0016 0x84011801b0e72 0x16cc24588e08037 0x8418f85530a62)) (q (w 0x1c12981831186 0x1e00f801b0e86 0x6c011c00f0e85 0xb628f88b6804b) (w 0x17d416f83b70ce1 0x120411c83c90152 0x228420b8132805f 0x1ef4354826f02a6))))) (q (q (q (q (w 0x61c0c581c9043a 0xb641b18505005e 0x15ec2a485fb0a32 0x1314010831f10c2) (w 0x6436b82810446 0xa405280030016 0x177402781831066 0x18fc3af86ed08b6)) (q (w 0x154c4488739000e 0x13943a58481003e 0x1d0c2fe80250dee 0x1aa2010c09b0036) (w 0x62c0e48079043a 0x17dc11c8187031a 0x116c15680210bca 0x13c37685dd0e96))) (q (q (w 0x9437b875f09ca 0x1c052863f1066 0x88c00c86d70502 0x22440c185fd0e72) (w 0x2c2a4801b0e86 0x1e00f85530006 0x73437b400b8ea6 0xc12e800a8037)) (q (w 0x7e06a89088017 0x11f2010c2e501d1 0x141c1b040258602 0xbe1ee82b28053) (w 0x8ca016c2fb0059 0x120414f80b30b16 0x185c0dd86f7001a 0xf2401786350a32)))) (q (q (q (w 0xf742f886310ed2 0x12542a384c9072e 0x64437b400d85b6 0xce10e86f6805f) (w 0x1bda01bc4e50ded 0x85437b403d89d2 0x11e0e186f6807f 0x1bda025c0650ded)) (q (w 0x15c37b404f80b2 0x13602686f680a3 0x1bda029c1950ded 0x71437b4055835e) (w 0x1660e586f680af 0x3202dc1b909d9 0xfc041405d81c2 0x17e0158008807f))) (q (q (w 0x1860aa8889025d 0xc5a031c03d0b79 0x1ac1fd406585de 0x1a62db857480cf) (w 0xe04116806b0485 0xdc033407185ca 0x64c0db801a80cf 0x15c05d80088037)) (q (w 0x200a02bc02b009e 0xbc0c94073807a 0x16402a803103ba 0x1560bd84a88063) (w 0x743c540598096 0xd3c1c7401d82e6 0x1bc049837303ee 0x1d6115823e80df)))))) (q (q (q (q (q (w 0x34c2c980050511 0x144004407987ce 0xdc2b7404d809a 0x202c3aa40518aa2) (w 0x13e02787fa80f7 0x95c38d800b0631 0x13e027810680fb 0xc6403e80070e31)) (q (w 0x1e741bf407d84ae 0x3cc45e408193be 0x4542be40838012 0x1fc08c408588aa) (w 0x21e01e806880ff 0x1b02044c03b0e31 0x23e38c8007800e 0x80a049c0370ae9))) (q (q (w 0x223429883b91276 0x154c0bf85b308fe 0x9942d980930866 0x140a049c719011e) (w 0xbec4028927034e 0xe9400440958902 0x1f612e807c8133 0x1ac03884990105)) (q (w 0x1941d0802701a6 0xc418402780fa 0x9e1f3818f004e 0x1f41f0856500f1) (w 0x1d5403e802700cb 0x9c04f8754804f 0x1d4c03e8066804f 0x23c38d406784be)))) (q (q (q (w 0x3ec001802700ce 0x9a4013c6c100fa 0x10ac09f40678ea6 0xdc313807d017a) (w 0x9c033875500d6 0x994013406780fa 0x98c3a9402780ce 0xc038c71900cf)) (q (w 0x212001c6c100fa 0xa03cc39d082e 0xbb44c24003891a 0x10ac2978331093a) (w 0xc0403580370072 0x1f400180270b12 0xb141438030804f 0xe612f80268063))) (q (q (w 0x1f406b8293052d 0xe404780028107 0xc603e80308073 0x9e01c8265004d) (w 0xa940098161022d 0x125420d83db0896 0x8f41ab89ba8027 0x1ce201cc07d0602)) (q (w 0x1cc41178085892a 0x26e03e8027006e 0xc04d825f011d 0x138c0738068813b) (w 0x1624001846d063e 0x82439c4069813a 0x1cc439382b9012e 0x2742c48069011e))))) (q (q (q (q (w 0x1f4001846d004e 0x1f4146807480d3 0xc7c130849280eb 0x16bc1328050813b) (w 0x15943aa82610e32 0x9c39884950e72 0x9414e8166813f 0x294057823d06f2)) (q (w 0x1f401387310602 0x2861308068804b 0xdf40df8247007d 0x20bc00d80150dda) (w 0xc4163837911ce 0x9ec149829103ae 0x942bd803910a6 0x1ac01b806d03aa))) (q (q (w 0xfc407d80d50602 0x106c2a38589013a 0x9c3988069013e 0x1f400180a10e32) (w 0xf5a00ac06904ca 0x14f407b82b1011a 0x8fc06189290436 0x1f4149823d00ea)) (q (w 0xb2c07b807e8037 0x66c0cf82b10012 0x1f4149830108a6 0x25c39c85650036) (w 0x56435486d70dda 0x540a7816302ba 0x27439380a10e32 0x9c18080690e62)))) (q (q (q (w 0x5603e800301aa 0x90200dc07d0485 0x1f411e402580fa 0xe603e80d68063) (w 0xb5201fc07d01b1 0x1f4172406980fa 0x1fe03e830080eb 0xc1a046c07d0541)) (q (w 0x1f43e1409d80fa 0x28603e85bc813f 0x3d2051c07d051d 0x1f41ef40a780fa) (w 0x2b603e83e08153 0x78a057c07d07cd 0x1f420340b180fa 0x2de03e842a8167))) (q (q (w 0x1162036c07d00d9 0x1f41a340b980fa 0x10603e80408177 0x8ba05ec07d0691) (w 0x1f423040bf80fa 0x31603e80c68183 0x198a063c07d0659 0x1f420c40c980fa)) (q (w 0x33e03e846a819b 0x832068c07d0205 0x1f406540d780fa 0x34e03e80d28197) (w 0xa4a010c07d0041 0x1f406140d980fa 0x1ae03e806a8187 0x14a002c07d0009))))))))) (q (q (q (q (q (q (w 0x1f4017405380fa 0x36e03e8496805f 0x16202bc07d00ad 0x1f402a405980fa) (w 0x18e03e806280ab 0x4200ec07d0039 0x98c044401180fa 0x5404d87430ea6)) (q (w 0x8e00a80230eaa 0x1b405b81210661 0x1fc01b80a10a5e 0x1624033806b004e) (w 0x1b0400587190046 0x8e00a8743001e 0x8a00ac0150e85 0x31c246406784c2))) (q (q (w 0x5401180670e32 0x1ac01b806c80cf 0x16cc18f826500a2 0x4d43a987190926) (w 0x1ce413080270e62 0x56011801500ce 0x6a011c0d90049 0x6e03a803f00a6)) (q (w 0x442012c5e90191 0x249423886470a2e 0x1224012402787da 0x1da422686550002) (w 0x191c05a80ab0086 0xe140b280770c2a 0xfb40b0841d0a96 0x5ac4b7400185b6)))) (q (q (q (w 0x2c360402581b2 0x240298030806f 0xe401140318186 0x9f42f9402380ea) (w 0x229449f40398506 0x10842a282e109e2 0x1a3c01c858e807f 0x2b439c40398672)) (q (w 0x1b02021c0030b6e 0xc39c826100ca 0x18a028c0430e32 0x32c00240538aca) (w 0x543a540058aca 0xc4002821080cb 0x10c39c808d0176 0x21ea002c7190006))) (q (q (w 0xa9c013403181e2 0x1aa401886ed08a2 0x584000841d00ae 0x1cc436b80bf0992) (w 0x14c03486c10e4e 0xc39c805100ca 0xc06a874f000a 0x63a1871904c2)) (q (w 0x16266835d003d 0x213417b824d0965 0x1914066865d01ee 0x1194439811711ba) (w 0x2443768005088a 0x20c36b842102ba 0x14c03483a111a2 0x1b041fb87550af6))))) (q (q (q (q (w 0x39c26487430016 0x15943a7874b0902 0x1ba002c01501aa 0x29c012804d005e) (w 0x7e0ba803301b2 0xfc224862d0071 0x7c36b815d127e 0x133c35486ed0052)) (q (w 0x35c30986470092 0x1cc403d82db0102 0xfdc2a284c9000a 0x1d0c3a5874f0af6) (w 0x35407387550d82 0x400a80530016 0xc2b2890b0006 0x1c62000c7390002))) (q (q (w 0x99401b800104be 0x164c04e40018002 0xf42ba85310162 0x1b0404f872700e6) (w 0x51c04a400587c6 0x28c08480dd006a 0xac39384c5008e 0x1cc40180c1002e)) (q (w 0x14c429e80cf0012 0x1d2c04e80c50042 0x2600a80d50e9e 0xf14084804b0e4d) (w 0x11c40a2864501ba 0xa940b080090816 0x1c64360809f0dae 0x1d5405e80050e9e)))) (q (q (q (w 0x1c404280d50896 0x1cc431380010786 0x1600083c3010a 0x1b0404385b701b5) (w 0x142c4807100d2 0x4c39840058c4e 0x97c00080050e32 0xa0c09540058e32)) (q (w 0x45c47a819904e2 0x1084136891b0eea 0x15142bd844b02ba 0x1424680368013) (w 0x1a6c41d80a88027 0x9340cc88370816 0x2184402815d04d6 0x1d5405e874f0dae))) (q (q (w 0x35422583c300ca 0x38407383e3063e 0x404b8731000e 0x5e002801301ce) (w 0x188416c83050921 0x18d411087690c2e 0xbfc0d680230c62 0x132440286d704d6)) (q (w 0x242a288610902 0x112c1e1874b0e9e 0x15ec07083e3063e 0x1c07380d5002a) (w 0x39c04b80170e62 0x1d0c00080050026 0x32c02780548003 0x181c02f400582f6)))))) (q (q (q (q (w 0x5cc07880b30216 0x160078004800f 0x18419c85eb0021 0x12041e482d903be) (w 0x117a004c27f0a8a 0x2ba005c13d0016 0x22008c0d31152 0x25742d2836b08ae)) (q (w 0x177c3bb8657057a 0x1a44343868d0c1a 0x1cc421382db100e 0xa9c13f80290022) (w 0x15c37686d702aa 0x1c643e38007000a 0x15940348573018e 0x93c3aa85450af6))) (q (q (w 0x1ce402987270992 0x1d3c0328001001e 0x844005875301aa 0x2c3a980c70e32) (w 0x262002c0010e72 0x245c05c810701a2 0x1d40698173021a 0xc9445b4007802a)) (q (w 0x120400682510496 0x21841e64009872e 0x14c41ca85dd00c6 0x3c205881f013a) (w 0x116c34488b50d32 0x151436b86ed04fe 0x1942558019000e 0x1d3c03480050786)))) (q (q (q (w 0x844000800301aa 0xb64022861e800f 0x194c03c862101fe 0x146c31882490bae) (w 0x116c06f802d02a2 0x238405280410dda 0x151436b801b05fe 0x38429885330af6)) (q (w 0x22343aa809300b6 0xc7c1f584c905f6 0x23c2d9803b0bfa 0x400387190926) (w 0x1d3c2408069000a 0x54032800301aa 0x7404586ec800f 0x1402c804b0dae))) (q (q (w 0x400780070e62 0x400487268003 0x152c00180d50e9e 0x1cc424a857b00ca) (w 0x61088005000e 0x4249805d011d 0x3543a780070e62 0x3280050006)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h56 h63 h64 h91 h108 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2678450 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1158 85),(R u101 Z2313 101),Z3579⟩,⟨Z332,Z1519,(R u57 Z2490 57),Z3863⟩,⟨Z592,Z1785,(R (R Z2803 u117 117) u120 120),Z4041⟩,⟨Z820,Z2020,(R u63 (R u57 Z3117 57) 63),Z820⟩⟩,⟨⟨(R u65 Z69 65),Z1235,Z2345,Z3668⟩,⟨(R u65 Z450 65),Z1545,Z2591,Z3897⟩,⟨(R Z669 u69 69),Z1824,(R (R u57 Z2929 57) u59 59),Z4105⟩,⟨(R Z930 u81 81),(R u121 Z2093 121),Z3210,(R Z930 u81 81)⟩⟩,⟨⟨Z141,(R Z1337 u92 92),Z2380,Z3739⟩,⟨Z489,Z1642,Z2645,(R (R Z3936 u56 56) u120 120)⟩,⟨Z747,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2948 57),Z4134⟩,⟨Z1027,(R Z2169 u108 108),Z3322,Z1027⟩⟩,⟨⟨Z185,(R u28 (R u27 Z1400 27) 28),Z2412,Z3787⟩,⟨(R u27 Z522 27),Z1729,Z2683,Z3969⟩,⟨Z793,(R u37 Z1959 37),(R u121 Z2982 121),Z793⟩,⟨(R u21 Z1080 21),Z2227,Z3462,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1168 85),Z2325,Z3598⟩,⟨(R Z349 u69 69),Z1529,Z2548,Z3874⟩,⟨(R (R Z615 u92 92) u108 108),Z1797,(R (R Z2829 u53 53) u56 56),Z4047⟩,⟨Z896,Z2046,Z3158,Z896⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1251 27) 57),Z2356,Z3710⟩,⟨Z465,(R u63 (R u27 Z1566 27) 63),Z2600,(R (R Z3914 u56 56) u120 120)⟩,⟨Z677,Z1850,(R u121 Z2933 121),Z4111⟩,⟨(R u27 Z945 27),(R u121 Z2106 121),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u27 Z945 27)⟩⟩,⟨⟨Z159,(R u28 (R u27 Z1343 27) 28),(R u63 Z2385 63),Z3760⟩,⟨Z496,Z1652,Z2650,Z3946⟩,⟨Z771,(R u37 Z1913 37),(R u57 Z2953 57),Z4141⟩,⟨(R Z1036 u92 92),(R Z2194 u59 59),Z3331,(R Z1036 u92 92)⟩⟩,⟨⟨Z261,(R u28 (R u27 Z1404 27) 28),(R Z2432 u127 127),Z3820⟩,⟨(R u27 Z532 27),Z1753,Z2693,Z3973⟩,⟨Z805,(R u37 Z1970 37),Z3052,Z805⟩,⟨(R u85 Z1106 85),Z2231,Z3495,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2333,Z3645⟩,⟨Z404,Z1537,Z2566,Z3879⟩,⟨Z619,Z1801,(R u57 Z2917 57),Z4069⟩,⟨Z920,(R Z2060 u120 120),Z3183,Z920⟩⟩,⟨⟨(R u65 Z117 65),Z1294,Z2367,Z3718⟩,⟨Z474,Z1587,(R Z2616 u59 59),Z3923⟩,⟨Z695,Z1867,(R u121 Z2937 121),(R (R Z4120 u56 56) u120 120)⟩,⟨Z969,Z2140,Z3306,Z969⟩⟩,⟨⟨Z176,(R u28 (R u27 Z1349 27) 28),(R u63 Z2392 63),Z3774⟩,⟨Z500,(R Z1657 u92 92),Z2661,Z3952⟩,⟨Z778,(R u101 Z1935 101),(R u121 Z2974 121),Z4152⟩,⟨(R Z1041 u92 92),(R Z2217 u108 108),Z3410,(R Z1041 u92 92)⟩⟩,⟨⟨Z288,(R u21 Z1449 21),(R Z2458 u64 64),Z3833⟩,⟨Z545,(R Z1760 u97 97),Z2770,Z3979⟩,⟨Z809,(R u101 Z1987 101),(R (R Z3101 u92 92) u108 108),Z809⟩,⟨(R u85 Z1110 85),Z2236,Z3524,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1219,Z2340,Z3658⟩,⟨Z429,Z1541,Z2583,Z3883⟩,⟨Z647,(R Z1813 u97 97),(R u57 Z2925 57),(R (R Z4075 u56 56) u120 120)⟩,⟨Z926,(R u57 Z2070 57),Z3206,Z926⟩⟩,⟨⟨(R u65 Z128 65),Z1313,Z2372,Z3724⟩,⟨Z479,Z1606,Z2641,Z3930⟩,⟨Z718,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),(R (R Z4129 u56 56) u120 120)⟩,⟨Z989,(R Z2164 u108 108),(R Z3316 u120 120),Z989⟩⟩,⟨⟨Z181,(R u28 (R u27 Z1396 27) 28),(R u63 Z2399 63),Z3780⟩,⟨Z505,Z1724,Z2676,Z3958⟩,⟨Z784,(R u101 Z1939 101),(R u121 Z2978 121),Z784⟩,⟨(R u85 Z1062 85),(R Z2221 u108 108),Z3451,(R u85 Z1062 85)⟩⟩,⟨⟨Z305,Z1496,Z2481,Z3858⟩,⟨(R Z564 u91 91),Z1770,Z2796,Z4031⟩,⟨Z815,(R u101 Z1997 101),Z3105,Z815⟩,⟨Z1129,Z2276,Z3570,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),(R u101 Z2316 101),Z3583⟩,⟨Z334,Z1520,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3866⟩,⟨Z596,(R Z1787 u33 33),Z2806,Z4042⟩,⟨Z822,Z2026,(R u63 (R u57 Z3118 57) 63),Z822⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1239 27) 57),Z2346,Z3670⟩,⟨Z455,Z1553,Z2592,Z3906⟩,⟨(R Z670 u69 69),Z1839,(R u121 Z2930 121),Z4106⟩,⟨(R Z932 u81 81),(R u121 Z2096 121),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z932 u81 81)⟩⟩,⟨⟨Z148,(R Z1338 u92 92),Z2381,Z3756⟩,⟨Z491,Z1646,Z2646,Z3937⟩,⟨Z748,Z1905,(R u57 Z2949 57),(R (R Z4137 u56 56) u120 120)⟩,⟨Z1028,Z2170,Z3325,Z1028⟩⟩,⟨⟨Z186,(R u28 (R u27 Z1401 27) 28),Z2413,Z3789⟩,⟨(R u27 Z528 27),Z1749,Z2687,Z3970⟩,⟨Z795,(R u37 Z1960 37),(R u121 Z3027 121),Z795⟩,⟨(R u21 Z1083 21),Z2228,Z3463,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2329,Z3613⟩,⟨Z399,Z1530,Z2562,Z3875⟩,⟨(R (R Z616 u92 92) u108 108),Z1798,(R (R (R Z2853 u117 117) u120 120) u127 127),Z4048⟩,⟨Z901,Z2048,Z3166,Z901⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2358,Z3712⟩,⟨Z466,(R u63 (R u27 Z1571 27) 63),Z2606,Z3915⟩,⟨Z678,Z1854,(R u121 Z2934 121),Z4112⟩,⟨(R u27 Z954 27),Z2117,(R u63 (R Z3237 u59 59) 63),(R u27 Z954 27)⟩⟩,⟨⟨Z172,(R u28 (R u27 Z1344 27) 28),(R u63 Z2388 63),Z3762⟩,⟨Z497,(R Z1653 u92 92),Z2651,Z3949⟩,⟨Z772,(R u101 Z1932 101),(R u57 Z2954 57),(R (R Z4144 u56 56) u120 120)⟩,⟨(R Z1037 u92 92),(R Z2195 u59 59),Z3339,(R Z1037 u92 92)⟩⟩,⟨⟨Z262,(R u28 Z1409 28),(R Z2434 u127 127),Z3824⟩,⟨Z539,Z1754,(R Z2694 u120 120),Z3974⟩,⟨Z806,(R u37 Z1972 37),(R (R Z3073 u59 59) u64 64),Z806⟩,⟨(R u85 Z1107 85),Z2232,Z3496,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1213,Z2335,Z3653⟩,⟨Z405,Z1538,Z2567,Z3880⟩,⟨Z621,Z1808,(R u57 Z2918 57),Z4070⟩,⟨Z922,(R Z2061 u120 120),Z3200,Z922⟩⟩,⟨⟨(R u65 Z118 65),Z1296,Z2368,Z3719⟩,⟨Z475,(R (R Z1602 u91 91) u127 127),(R Z2618 u59 59),Z3925⟩,⟨Z696,(R Z1868 u108 108),(R u121 Z2938 121),Z4121⟩,⟨Z972,Z2141,Z3309,Z972⟩⟩,⟨⟨Z177,(R u27 Z1353 27),(R u63 Z2394 63),Z3775⟩,⟨Z501,(R Z1658 u92 92),Z2662,Z3953⟩,⟨Z779,(R u101 Z1936 101),(R u121 Z2975 121),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u21 Z1044 21),(R Z2218 u108 108),Z3412,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z295 u69 69),Z1470,(R Z2459 u64 64),Z3835⟩,⟨Z547,(R Z1761 u97 97),Z2771,Z4017⟩,⟨Z810,(R u101 Z1988 101),(R (R Z3102 u92 92) u108 108),Z810⟩,⟨(R u85 Z1111 85),Z2237,Z3525,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1222,Z2341,Z3661⟩,⟨(R u65 Z434 65),Z1542,Z2588,Z3885⟩,⟨(R Z665 u69 69),(R Z1814 u97 97),(R u57 Z2926 57),Z4076⟩,⟨Z927,(R u57 Z2074 57),Z3207,Z927⟩⟩,⟨⟨(R u65 Z129 65),Z1319,Z2374,Z3733⟩,⟨Z480,(R u28 Z1618 28),Z2642,Z3931⟩,⟨Z720,(R u101 Z1889 101),(R u121 Z2943 121),Z4130⟩,⟨Z992,(R Z2165 u108 108),Z3317,Z992⟩⟩,⟨⟨Z182,(R u28 (R u27 Z1397 27) 28),(R u63 Z2401 63),Z3782⟩,⟨Z506,Z1726,Z2677,Z3959⟩,⟨Z786,(R u101 Z1940 101),(R u121 Z2979 121),Z786⟩,⟨(R u85 Z1066 85),Z2224,Z3452,(R u85 Z1066 85)⟩⟩,⟨⟨Z308,Z1500,(R Z2482 u108 108),Z3859⟩,⟨Z565,Z1773,Z2797,Z4032⟩,⟨Z816,(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63),Z816⟩,⟨(R u21 Z1144 21),Z2299,Z3575,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R u101 Z2317 101),Z3589⟩,⟨Z343,Z1521,(R u121 Z2516 121),Z3868⟩,⟨(R Z612 u92 92),(R Z1788 u33 33),(R u63 Z2823 63),Z4043⟩,⟨Z823,Z2029,(R u121 Z3137 121),Z823⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2347,Z3707⟩,⟨Z459,(R u63 (R u27 Z1560 27) 63),Z2593,Z3909⟩,⟨Z671,Z1842,(R u121 Z2931 121),Z4107⟩,⟨(R Z934 u81 81),(R u121 Z2100 121),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z934 u81 81)⟩⟩,⟨⟨Z150,Z1339,Z2382,Z3758⟩,⟨Z492,Z1647,Z2647,Z3940⟩,⟨Z749,(R u37 Z1908 37),(R u57 Z2951 57),Z4138⟩,⟨Z1031,(R Z2191 u59 59),Z3327,Z1031⟩⟩,⟨⟨Z187,(R u28 (R u27 Z1402 27) 28),Z2421,Z3791⟩,⟨(R u27 Z529 27),Z1750,Z2688,Z3971⟩,⟨Z797,(R u37 Z1961 37),(R u121 Z3028 121),Z797⟩,⟨(R u21 Z1085 21),Z2229,Z3464,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),Z2330,Z3619⟩,⟨Z400,Z1532,Z2563,Z3876⟩,⟨(R (R Z617 u92 92) u108 108),Z1799,(R (R (R Z2856 u117 117) u120 120) u127 127),Z4067⟩,⟨Z903,Z2052,(R Z3179 u64 64),Z903⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1271 121),Z2361,Z3713⟩,⟨Z469,(R u63 (R u27 Z1572 27) 63),Z2607,Z3918⟩,⟨Z683,(R Z1865 u108 108),(R u121 Z2935 121),Z4115⟩,⟨(R u27 Z956 27),Z2138,Z3302,(R u27 Z956 27)⟩⟩,⟨⟨Z173,(R u28 (R u27 Z1346 27) 28),Z2389,Z3763⟩,⟨Z498,(R Z1654 u92 92),Z2655,Z3950⟩,⟨Z775,(R u101 Z1933 101),(R u57 Z2956 57),Z4146⟩,⟨(R Z1039 u92 92),(R Z2196 u59 59),Z3341,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R u28 Z1420 28),Z2435,Z3825⟩,⟨Z542,Z1755,(R Z2696 u120 120),(R (R Z3977 u56 56) u120 120)⟩,⟨Z807,(R u101 Z1985 101),(R Z3099 u108 108),Z807⟩,⟨(R u85 Z1108 85),Z2234,Z3517,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1214,Z2336,Z3654⟩,⟨(R u1 Z408 1),Z1539,Z2579,Z3881⟩,⟨Z622,Z1809,(R u57 Z2923 57),Z4071⟩,⟨Z923,Z2064,Z3204,Z923⟩⟩,⟨⟨(R u65 Z125 65),(R u28 Z1300 28),Z2369,Z3721⟩,⟨Z477,(R (R Z1604 u91 91) u127 127),Z2630,Z3928⟩,⟨Z697,(R Z1869 u108 108),(R u121 Z2940 121),Z4122⟩,⟨(R (R Z983 u81 81) u91 91),Z2142,(R (R Z3311 u120 120) u127 127),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z178,(R (R u27 Z1367 27) u59 59),Z2395,Z3776⟩,⟨Z502,Z1712,Z2667,Z3954⟩,⟨Z780,(R u101 Z1937 101),(R u121 Z2976 121),(R (R Z4163 u56 56) u120 120)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2219 u108 108),Z3415,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1481 85),(R Z2461 u64 64),Z3837⟩,⟨Z551,(R Z1763 u97 97),(R (R Z2776 u53 53) u56 56),Z4025⟩,⟨Z811,(R u101 Z1995 101),(R (R Z3103 u92 92) u108 108),Z811⟩,⟨(R u85 Z1112 85),Z2240,Z3563,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1225,Z2342,Z3663⟩,⟨(R u65 Z437 65),Z1543,Z2589,Z3886⟩,⟨(R Z666 u69 69),(R Z1817 u97 97),(R u57 Z2927 57),Z4077⟩,⟨Z928,(R u57 Z2076 57),Z3208,Z928⟩⟩,⟨⟨(R u65 Z130 65),(R Z1335 u92 92),Z2378,Z3735⟩,⟨Z486,(R Z1630 u64 64),Z2643,Z3932⟩,⟨Z723,(R u101 Z1891 101),(R u121 Z2944 121),Z4131⟩,⟨Z1018,(R Z2166 u108 108),Z3318,Z1018⟩⟩,⟨⟨Z183,(R u28 (R u27 Z1398 27) 28),(R u63 Z2402 63),Z3784⟩,⟨Z512,Z1727,Z2681,Z3964⟩,⟨Z790,(R u101 Z1941 101),(R u121 Z2980 121),Z790⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2225,Z3454,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z309,Z1510,(R Z2484 u108 108),Z3860⟩,⟨(R u28 Z577 28),Z1774,(R (R Z2801 u117 117) u120 120),Z4035⟩,⟨Z817,Z2011,(R u57 Z3111 57),Z817⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3577,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R u101 Z2320 101),Z3593⟩,⟨Z344,Z1527,Z2541,Z3873⟩,⟨(R (R Z614 u92 92) u108 108),Z1796,(R u63 Z2824 63),(R (R Z4046 u56 56) u120 120)⟩,⟨Z883,Z2042,(R u121 Z3138 121),Z883⟩⟩,⟨⟨Z87,(R u57 (R u27 Z1248 27) 57),Z2348,Z3708⟩,⟨Z463,(R u63 Z1563 63),Z2594,Z3910⟩,⟨Z674,Z1844,(R u121 Z2932 121),(R (R Z4110 u56 56) u120 120)⟩,⟨Z936,(R u121 Z2102 121),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z936⟩⟩,⟨⟨Z156,(R Z1340 u92 92),Z2383,Z3759⟩,⟨Z495,Z1648,Z2649,Z3944⟩,⟨Z756,(R u37 Z1911 37),(R u57 Z2952 57),Z4139⟩,⟨Z1034,(R Z2193 u59 59),Z3328,Z1034⟩⟩,⟨⟨Z190,(R u28 (R u27 Z1403 27) 28),Z2426,Z3810⟩,⟨(R u27 Z531 27),Z1752,Z2689,Z3972⟩,⟨Z804,(R u37 Z1969 37),(R u121 Z3039 121),Z804⟩,⟨(R u85 Z1103 85),Z2230,Z3467,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1180,Z2332,Z3620⟩,⟨Z403,Z1533,Z2565,Z3878⟩,⟨Z618,Z1800,(R u57 Z2915 57),Z4068⟩,⟨(R Z904 u17 17),(R Z2058 u120 120),(R Z3181 u64 64),(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2366,Z3716⟩,⟨Z472,Z1582,(R Z2615 u59 59),Z3919⟩,⟨Z694,(R Z1866 u108 108),(R u121 Z2936 121),Z4116⟩,⟨Z968,Z2139,Z3303,Z968⟩⟩,⟨⟨Z175,(R u28 (R u27 Z1347 27) 28),(R u63 Z2390 63),Z3769⟩,⟨Z499,(R Z1655 u92 92),Z2656,Z3951⟩,⟨Z777,(R u101 Z1934 101),(R u121 Z2973 121),(R (R Z4150 u56 56) u120 120)⟩,⟨(R Z1040 u92 92),Z2214,Z3372,(R Z1040 u92 92)⟩⟩,⟨⟨Z287,Z1447,(R Z2456 u64 64),Z3830⟩,⟨Z543,Z1758,Z2753,Z3978⟩,⟨Z808,(R u101 Z1986 101),(R Z3100 u92 92),Z808⟩,⟨(R u85 Z1109 85),Z2235,Z3521,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1216,Z2339,Z3656⟩,⟨(R u1 Z411 1),Z1540,Z2580,Z3882⟩,⟨Z645,Z1811,(R u57 Z2924 57),Z4072⟩,⟨Z924,(R u57 Z2067 57),Z3205,Z924⟩⟩,⟨⟨(R u65 Z127 65),Z1305,Z2371,Z3722⟩,⟨Z478,(R (R Z1605 u91 91) u127 127),Z2639,Z3929⟩,⟨Z698,(R Z1870 u108 108),(R u121 Z2941 121),Z4125⟩,⟨(R (R Z988 u81 81) u91 91),Z2143,(R (R Z3314 u120 120) u127 127),(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z179,(R u28 (R u27 Z1395 27) 28),(R u63 Z2398 63),Z3778⟩,⟨Z504,Z1723,Z2675,(R (R Z3957 u56 56) u120 120)⟩,⟨Z781,(R u101 Z1938 101),(R u121 Z2977 121),Z4165⟩,⟨(R u85 Z1060 85),(R Z2220 u108 108),Z3432,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1487 85),Z2477,Z3854⟩,⟨Z556,Z1765,(R (R Z2777 u53 53) u56 56),(R (R Z4030 u56 56) u120 120)⟩,⟨Z813,(R u101 Z1996 101),(R (R Z3104 u92 92) u108 108),Z813⟩,⟨Z1128,Z2241,Z3568,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1231 u120 120),Z2343,Z3665⟩,⟨(R u65 Z446 65),Z1544,Z2590,Z3896⟩,⟨(R Z668 u69 69),Z1818,(R u57 Z2928 57),Z4103⟩,⟨Z929,(R u57 Z2080 57),Z3209,Z929⟩⟩,⟨⟨Z139,(R Z1336 u92 92),Z2379,Z3737⟩,⟨Z488,Z1640,Z2644,Z3933⟩,⟨Z727,(R u101 Z1895 101),(R u57 Z2947 57),Z4133⟩,⟨Z1019,(R Z2167 u108 108),Z3321,Z1019⟩⟩,⟨⟨Z184,(R u28 (R u27 Z1399 27) 28),Z2409,Z3786⟩,⟨Z519,Z1728,Z2682,Z3966⟩,⟨Z792,Z1957,(R u121 Z2981 121),Z792⟩,⟨(R u21 Z1077 21),Z2226,Z3458,(R u21 Z1077 21)⟩⟩,⟨⟨Z331,Z1516,(R Z2487 u108 108),Z3861⟩,⟨Z587,Z1782,(R (R Z2802 u117 117) u120 120),Z4038⟩,⟨Z819,Z2016,(R u57 Z3112 57),Z819⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3578,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
