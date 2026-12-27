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
private def s2677564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 1351843) (lf 114912455614661) (lf 15638012073)) (node (node (lf 7379454313395251101828) (lf 15302156388) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 14027448465) (lf 1007675)) (node (node (lf 99516071190661) (lf 1925315) (lf 99516071190661) (lf 99516071190661)) (lf 991297) (lf 68725987057755) (lf 3522869)) (node (lf 103914654638235) (lf 141300197728433) (lf 123709890896033) (lf 3457383))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 1794255) (lf 15906676941)) (node (node (lf 43432789811215) (lf 116559507521576) (lf 43432789811215) (lf 43432789811215)) (lf 11745419407) (lf 12544200349672429731908) (lf 17249050849)) (node (node (lf 2080563207) (lf 125358553464916) (lf 2080563207) (lf 2080563207)) (lf 12819341499) (lf 123709890977949) (lf 3408201)) (node (lf 105014032031895) (lf 55530505183301) (lf 13134568224772871192612) (lf 3375481))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (lf 2751766537) (lf 14832738501) (lf 15906513073)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 122060220711062) (lf 3449251)) (node (node (lf 84122774184073) (lf 15772418144) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021045) (lf 1826911) (lf 3490133)) (node (lf 53328528777241) (lf 8412670170696942895236) (lf 130857454854342) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 16040714439) (lf 2040037)) (node (node (lf 46731190542357) (lf 136352327729216) (lf 46731190542357) (lf 46731190542357)) (lf 33538661720085) (lf 53332287332377) (lf 3408159)) (node (node (lf 102815008776339) (lf 138555109113976) (lf 102815008776339) (lf 102815008776339)) (lf 516155) (lf 123710025162911) (lf 3440993)) (node (lf 123708011454623) (lf 127007083520135) (lf 66527500509225) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 1044949476249747652) (lf 893035)) (node (node (lf 42333143965709) (lf 1925155) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 15101206733) (lf 1711436586065690684)) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (lf 4362510377) (lf 53332555767885) (lf 3506487)) (node (lf 8117414157133615939732) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3342701))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 6912598055) (lf 1679437) (lf 7449927759)) (node (node (lf 96217938911367) (lf 126455112319016) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 12544200349672429617172) (lf 17249018049)) (node (node (lf 118207768879251) (lf 136353669906516) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860085) (lf 123709890928845) (lf 3162443)) (node (lf 8191210140627843104918) (lf 55531042086981) (lf 61029942616163) (lf 3473785))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (lf 128104447385737) (lf 14832738445) (lf 1071986469257216176)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 53332287348821) (lf 3440913)) (node (node (lf 87971199107220) (lf 15301697636) (lf 87971199107220) (lf 87971199107220)) (lf 106115557073053) (lf 53332690001951) (lf 3424599)) (node (lf 53328528744465) (lf 56630151028807) (lf 1071984270166769830) (lf 3539327))) (node (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 1532067) (lf 16040714383) (lf 2072789)) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 66526963769417) (lf 3178789)) (node (lf 981886983952629915) (lf 4228243487) (lf 1008928926708973774) (lf 3539297)) (node (lf 106113677893777) (lf 7896134315035445444742) (lf 16712016103) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 15771828248) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 1044949476249747592) (lf 1941739)) (node (node (lf 95118293049477) (lf 16644333688) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 15101206673) (lf 210014909087838)) (node (node (lf 1677910035) (lf 125357748158536) (lf 1677910035) (lf 1677910035)) (lf 8120606761) (lf 53332555702301) (lf 3350935)) (node (lf 34636831121435) (lf 565315) (lf 106993846205060452603936802) (lf 3309935))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 6241755205) (lf 16040911055)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 11879702697) (lf 1761367) (lf 3162371)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 139103322218653) (lf 3293515)) (node (lf 18144022470681) (lf 117111747322053) (lf 61029808365607) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044928033423917192) (lf 7449747535) (lf 1007715)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 483379) (lf 53332287348809) (lf 3326229)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 52232909938719) (lf 3359067)) (node (lf 88521357631641) (lf 56630687883271) (lf 57731273498697) (lf 9663963152))) (node (node (node (lf 110510650499205) (lf 13423108168) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 53331750395977) (lf 1745077)) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (lf 4228177943) (lf 1794139) (lf 3326245)) (node (lf 18143888236565) (lf 105565935485086) (lf 53332690051153) (lf 3375461)) (node (lf 123708011454617) (lf 57729796874311) (lf 136904835915945) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 1679555) (lf 68726792429613)) (node (node (lf 918828892453732493) (lf 105564391079976) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468943) (lf 5704933395) (lf 1720442135247568958)) (node (node (lf 47830433718279) (lf 136352864600136) (lf 47830433718279) (lf 47830433718279)) (lf 8120508441) (lf 68725718556701) (lf 3227973)) (node (lf 86441664369572614550798358) (lf 1614019) (lf 59930430971973) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 10603487262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751782949) (lf 14027432133) (lf 16040927409)) (node (node (lf 114908697059465) (lf 109963242962996) (lf 114908697059465) (lf 114908697059465)) (lf 106114751766697) (lf 12617996333166656798742) (lf 3293443)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 106115557187765) (lf 9298167940976811344028) (lf 3375445)) (node (lf 53328528793625) (lf 117111478853765) (lf 13208364209366475784230) (lf 3506557))) (node (node (node (lf 40133852209159) (lf 138549069316126) (lf 40133852209159) (lf 40133852209159)) (lf 483375) (lf 14027448519) (lf 811059)) (node (node (lf 15944596496403) (lf 125357211287616) (lf 15944596496403) (lf 15944596496403)) (lf 29140480991253) (lf 48934106505241) (lf 3440925)) (node (node (lf 87421711769747) (lf 16643981419) (lf 87421711769747) (lf 87421711769747)) (lf 4362592287) (lf 6375989279) (lf 3277149)) (node (lf 88521357598865) (lf 118211393167559) (lf 57731273269289) (lf 105562780467216))) (node (node (node (lf 92919001391241) (lf 14362632278) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 123709085573321) (lf 1024123)) (node (node (lf 117108525670547) (lf 15435874371) (lf 117108525670547) (lf 117108525670547)) (lf 434201) (lf 14967070875) (lf 3326251)) (node (lf 85837127663781805736280084) (lf 4362575905) (lf 12986944728738600452128) (lf 3506533)) (node (lf 303139) (lf 99135754491495030974873608) (lf 15638241449) (lf 92369177608216))))) (node (node (node (node (node (lf 155655) (lf 109961363914776) (lf 155655) (lf 155655)) (lf 1368227) (lf 110514274869385) (lf 136904835670185)) (node (node (lf 1155085) (lf 15435874339) (lf 1155085) (lf 1155085)) (lf 11611185293) (lf 123709085556937) (lf 2072701)) (node (node (lf 117108257235077) (lf 16643981379) (lf 117108257235077) (lf 117108257235077)) (lf 335897) (lf 53332555816989) (lf 3408183)) (node (lf 121508719730829) (lf 141300197728417) (lf 1153045214564942032) (lf 3506535))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1925327) (lf 15906676909)) (node (node (lf 87420906365063) (lf 117659019165736) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 12544200349672429731860) (lf 17249050817)) (node (node (lf 5838725143) (lf 126458065109076) (lf 5838725143) (lf 5838725143)) (lf 12685107355) (lf 139103053766869) (lf 3424585)) (node (lf 122606218076303) (lf 55531042054213) (lf 13134568226422339960868) (lf 3408249))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 15906480325) (lf 15638077617)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 14899929238) (lf 3514795)) (node (node (lf 88520954929289) (lf 136354475212896) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138605) (lf 6510338139) (lf 3539285)) (node (lf 53328528777233) (lf 8412670172895966150788) (lf 130857454854310) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 1433763) (lf 13893165199) (lf 2040021)) (node (node (lf 46730922074117) (lf 138551351017536) (lf 46730922074117) (lf 46730922074117)) (lf 11363464594523139899412) (lf 66526426865737) (lf 3440927)) (node (lf 120407194820755) (lf 4228341791) (lf 123710025097375) (lf 3473761)) (node (lf 88521223381137) (lf 127008023109831) (lf 13282196222757367775272) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 936859236700815496) (lf 909419)) (node (node (lf 86321394720901) (lf 1335403) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 14027432081) (lf 1711436586065559612)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362510361) (lf 68725987057749) (lf 3522871)) (node (lf 8117414157133615939724) (lf 1153027620231053472) (lf 1153045214564843680) (lf 3211631))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 6912532487) (lf 5436448837) (lf 7449927727)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 121510330671253) (lf 141303956119745)) (node (node (lf 87421443301511) (lf 138552693194836) (lf 87421443301511) (lf 87421443301511)) (lf 68723570860061) (lf 123709890928797) (lf 3195211)) (node (lf 8191210140627843072142) (lf 55531042021381) (lf 61029942616135) (lf 3506553))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 128104984289417) (lf 15906480269) (lf 1153052362329948336)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 48934106603593) (lf 3522833)) (node (node (lf 84122707067016) (lf 15772450916) (lf 84122707067016) (lf 84122707067016)) (lf 139101174472877) (lf 6510338127) (lf 3473751)) (node (lf 53330676293657) (lf 56630687899719) (lf 130857387475110) (lf 83572547584016))) (node (node (node (lf 110512261111943) (lf 1335363) (lf 110512261111943) (lf 110512261111943)) (lf 1925307) (lf 1712209) (lf 2072757)) (node (node (lf 46732801122309) (lf 14228676692) (lf 46732801122309) (lf 46732801122309)) (lf 516147) (lf 53332287234073) (lf 3195173)) (node (lf 981886983818403986) (lf 106115691405471) (lf 1008928926708908190) (lf 3228003)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 15638257865) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 1044949476249731208) (lf 1958123)) (node (node (lf 112710479093893) (lf 16912449571) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 8265082710607389065360) (lf 210014909087806)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 8120606745) (lf 68725987057693) (lf 3522881)) (node (lf 34636696870935) (lf 581699) (lf 1876069) (lf 3342703))) (node (node (node (lf 11074183301) (lf 15771861020) (lf 11074183301) (lf 11074183301)) (lf 783718705347707014) (lf 7315497029) (lf 16040911023)) (node (node (lf 82209907429036952849072140) (lf 105565196386356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783057) (lf 12617996333166656897094) (lf 3187075)) (node (node (lf 118208171532423) (lf 14362173526) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810909) (lf 139103053717709) (lf 3342667)) (node (lf 18144022470673) (lf 125907840344261) (lf 13208364209916567371846) (lf 3391869))) (node (node (node (lf 1122313) (lf 10604077086) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 6375989319) (lf 1007699)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 66526963769431) (lf 3408153)) (node (node (lf 17044376608787) (lf 15772467302) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971869) (lf 6376087583) (lf 3391835)) (node (lf 88521357631633) (lf 98530627489893313900199942) (lf 57731273498665) (lf 10939924496))) (node (node (node (lf 92919001325701) (lf 14227767331) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 53331750395921) (lf 2039929)) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (lf 1396149972701069334) (lf 104576584825608357357961242) (lf 3162411)) (node (lf 33537319477275) (lf 105015844126878) (lf 12986944728738600517712) (lf 3391845)) (node (lf 123708011454609) (lf 57729796874309) (lf 128108608430249) (lf 86871619387416)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499013) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 6107619411) (lf 17249050873)) (node (node (lf 5838675991) (lf 138551887888456) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 86441664369572614550765582) (lf 1630403) (lf 13134568226422340206660) (lf 3424627))) (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 14832771277) (lf 17248936145)) (node (node (lf 114909770817673) (lf 116560312827956) (lf 114909770817673) (lf 114909770817673)) (lf 97318390276241) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 106115557187741) (lf 9298167940976811278492) (lf 3391829)) (node (lf 53328528793617) (lf 125908377247941) (lf 131407277777063) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 11274616867) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609442) (lf 14966989007) (lf 679987)) (node (node (lf 46730922074131) (lf 126456722931776) (lf 46730922074131) (lf 46730922074131)) (lf 4094074917) (lf 66526426882073) (lf 3490077)) (node (node (lf 102815008792731) (lf 16644923512) (lf 102815008792731) (lf 102815008792731)) (lf 532543) (lf 123710025195735) (lf 3318163)) (node (lf 106113677910169) (lf 127007486189767) (lf 66527500738633) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 15033172003) (lf 110511187435657) (lf 110511187435657)) (lf 11879686309) (lf 14027448521) (lf 8389615707)) (node (node (lf 86321931657349) (lf 15436636262) (lf 86321931657349) (lf 86321931657349)) (lf 991285) (lf 122060556427418) (lf 3375413)) (node (lf 85837127663781805736280076) (lf 11806208975238779502624) (lf 12986944728738332016672) (lf 3359079)) (node (lf 319523) (lf 99135754527523827993837576) (lf 136904835899593) (lf 98966247473176))))) (node (node (node (node (node (lf 286727) (lf 116558433779736) (lf 286727) (lf 286727)) (lf 1351717) (lf 128106595147913) (lf 9150634525732254580904)) (node (node (lf 15944059559941) (lf 15436374118) (lf 15944059559941) (lf 15944059559941)) (lf 15906218149) (lf 14027432137) (lf 68727732019293)) (node (node (lf 117110136316053) (lf 16644595832) (lf 117110136316053) (lf 117110136316053)) (lf 991273) (lf 68725718605909) (lf 3424567)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 1013431976714698912) (lf 3228009))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 6912548903) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 123156577386536) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 12544182333624451366932) (lf 141304224555201)) (node (node (lf 5838659591) (lf 14227955796) (lf 5838659591) (lf 5838659591)) (lf 12819325083) (lf 121510733455517) (lf 3457353)) (node (lf 7010483411371519295630) (lf 46734143692805) (lf 1062977070777794724) (lf 3424633))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 13758931085) (lf 1153052362330144976)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 14430027926) (lf 3547567)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138589) (lf 53332690001999) (lf 3359063)) (node (lf 53330676293661) (lf 1630279) (lf 1071984270166769830) (lf 3473791))) (node (node (node (lf 110510650499207) (lf 12886237248) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 16040845519) (lf 2039989)) (node (node (lf 46732801155093) (lf 13422362691) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 48933972287513) (lf 3522847)) (node (lf 837756402579759250) (lf 516143) (lf 122610245099679) (lf 3490145)) (node (lf 106113677893785) (lf 118211393151111) (lf 15638257893) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 8560226109437932765320) (lf 876643)) (node (node (lf 95117487743109) (lf 1925283) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 15101206729) (lf 14020088513050138345532)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120705077) (lf 53332555767837) (lf 3391803)) (node (lf 8117414157133615890572) (lf 1153027620096835744) (lf 1153045214430625952) (lf 3244399))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 6241787981) (lf 7449731119)) (node (node (lf 927837190414786694) (lf 15771959336) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 14832803989) (lf 17248821441)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311925) (lf 139103322218701) (lf 3244363)) (node (lf 8191210140077751713934) (lf 97926681079912863791333380) (lf 61029942616103) (lf 3187075))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 5436465223) (lf 1153052362061512880)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 434227) (lf 66526426882133) (lf 3178773)) (node (node (lf 87971199107208) (lf 136354743648356) (lf 87971199107208) (lf 87971199107208)) (lf 139101174472861) (lf 6510338079) (lf 3490135)) (node (lf 53330676293649) (lf 47833655336967) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430754) (lf 53331750412361) (lf 1876181)) (node (node (lf 83417800140907063963435012) (lf 14362001475) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 516119) (lf 66526963769369) (lf 3227941)) (node (lf 981886983952621714) (lf 106115691307167) (lf 1004422578034032798) (lf 3309923)) (node (lf 106113677861009) (lf 8486466157489704943750) (lf 15638257833) (lf 136349106503696)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 5839167571) (lf 210014908956734)) (node (node (lf 2080579607) (lf 13422649416) (lf 2080579607) (lf 2080579607)) (lf 8120705065) (lf 68725718556749) (lf 3547567)) (node (lf 52228882915351) (lf 680003) (lf 59930162520133) (lf 3482023))) (node (node (node (lf 13221666949) (lf 136349911810076) (lf 13221666949) (lf 13221666949)) (lf 1035923583015338118) (lf 5167947789) (lf 1076488969238724782)) (node (node (lf 82209907429036952849072136) (lf 12080144436) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12953460911) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 711652314142883974) (lf 15772336214) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570745373) (lf 121510330736797) (lf 3178833)) (node (lf 35736342749213) (lf 112713432342661) (lf 13208364209916567371814) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 15771877406) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915941000) (lf 7449731143) (lf 1007667)) (node (node (lf 84672462880915) (lf 117660629778496) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 53332287348761) (lf 3522841)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 9298010295745849426076) (lf 6376054863) (lf 3440987)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 66527500755017) (lf 92368640737296))) (node (node (node (lf 110511187370117) (lf 14228414548) (lf 110511187370117) (lf 110511187370117)) (lf 4094009381) (lf 53331750363153) (lf 206716307046488)) (node (node (lf 117108257235091) (lf 15301640259) (lf 117108257235091) (lf 117108257235091)) (lf 532533) (lf 14967087323) (lf 3244331)) (node (lf 33537051025429) (lf 1581121) (lf 106389051217826615441096736) (lf 3424613)) (node (lf 8265006124671624773776) (lf 99135754527527676485877828) (lf 16712016101) (lf 10200834072)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 8412526040113757855906) (lf 1925325) (lf 13429788191944845393964)) (node (node (lf 17043571204103) (lf 13087604776) (lf 17043571204103) (lf 17043571204103)) (lf 12819243183) (lf 5839151123) (lf 141304224751841)) (node (node (lf 2080563219) (lf 117661971955796) (lf 2080563219) (lf 2080563219)) (lf 4228358203) (lf 123709890978005) (lf 3227975)) (node (lf 88521357615255) (lf 1613893) (lf 13134568226422340206628) (lf 3506547))) (node (node (node (lf 4764803079) (lf 92369580261406) (lf 4764803079) (lf 4764803079)) (lf 3288670247) (lf 15906513101) (lf 16040730801)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 122609976533143) (lf 3350935)) (node (node (lf 2214797333) (lf 126458870415456) (lf 2214797333) (lf 2214797333)) (lf 139101174472891) (lf 9298154428528259072156) (lf 3424597)) (node (lf 53330676293663) (lf 7822338331541218279556) (lf 128108608413863) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 11275624488) (lf 40134926016521) (lf 40134926016521)) (lf 1433773) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 46731190509587) (lf 12885778496) (lf 46731190509587) (lf 46731190509587)) (lf 4094074901) (lf 53332287332425) (lf 3522845)) (node (node (lf 120407194837147) (lf 16912449643) (lf 120407194837147) (lf 120407194837147)) (lf 4362592303) (lf 123710025195679) (lf 3375457)) (node (lf 123705863954585) (lf 127008023060679) (lf 66527500738601) (lf 13087408144))) (node (node (node (lf 110512261177481) (lf 15033720928) (lf 110512261177481) (lf 110512261177481)) (lf 12685025453) (lf 114912858284177) (lf 8389615675)) (node (node (lf 99516339658901) (lf 1925187) (lf 99516339658901) (lf 99516339658901)) (lf 532521) (lf 1810525) (lf 3424565)) (node (lf 85837127663781805736230924) (lf 141300197744829) (lf 12986944727638820388896) (lf 3408231)) (node (lf 417827) (lf 99135754527527676485877768) (lf 16712016073) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 114912455598217) (lf 1925227)) (node (node (lf 24740957921293) (lf 876579) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 114912724066449) (lf 1711436586065690716)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 991257) (lf 51133398294557) (lf 3473719)) (node (lf 8117288054694580748428) (lf 1153027620231151792) (lf 1153045214564941984) (lf 3178861))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (lf 3154436103) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 113810124972175) (lf 125355600674856) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 12544200348022960848916) (lf 17249018081)) (node (node (lf 87421443301523) (lf 15772319828) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 139103053766813) (lf 3490121)) (node (lf 8191075032088930599054) (lf 55530236715013) (lf 1892455) (lf 3449251))) (node (node (node (lf 13355786375) (lf 109961766567966) (lf 13355786375) (lf 13355786375)) (lf 97318121808009) (lf 15906611405) (lf 1153052362330144944)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460905) (lf 122060220711062) (lf 3383707)) (node (node (lf 720660063086346376) (lf 126459138850916) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472885) (lf 6510338135) (lf 3408215)) (node (lf 35736342700049) (lf 47834058006599) (lf 127558852591782) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 548899) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 14966972559) (lf 2072805)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 12685058197) (lf 66526426865689) (lf 3326241)) (node (lf 981871590655615122) (lf 516127) (lf 122609976598687) (lf 3514795)) (node (lf 123705863938201) (lf 127008023044231) (lf 128108608659657) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 1044945627757707400) (lf 1007723)) (node (node (lf 112710479126669) (lf 16643981347) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 14027399313) (lf 1153060608667254972)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 3557105689) (lf 68725987057741) (lf 3178813)) (node (lf 1302559) (lf 1597507) (lf 6913040483) (lf 3285391))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 7315529805) (lf 13503516619794991923246)) (node (node (lf 927837191354310790) (lf 136350717116456) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783081) (lf 120960574849172) (lf 1157563659344150720)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311901) (lf 123709890863261) (lf 3260747)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 61029808365639) (lf 3219847))) (node (node (node (lf 13356032135) (lf 125354929586206) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 6376005711) (lf 1153051262549885104)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 48934106603545) (lf 3227925)) (node (node (lf 87971199090824) (lf 138553766936676) (lf 87971199090824) (lf 87971199090824)) (lf 103915996946589) (lf 6376087639) (lf 3539287)) (node (lf 87045020344130017658339344) (lf 56629748359175) (lf 66527500755045) (lf 86871082516496))) (node (node (node (lf 92918464454789) (lf 13422362659) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 53331750412305) (lf 1876149)) (node (node (lf 83418980732527781374738436) (lf 14362894422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228276247) (lf 66526426767385) (lf 3309861)) (node (lf 1286173) (lf 105565935583390) (lf 1843297) (lf 3342691)) (node (lf 123705863905425) (lf 1646665) (lf 136904835915977) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 1695949) (lf 68726792429645)) (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 6107603027) (lf 210014103650366)) (node (node (lf 1677910023) (lf 15772221512) (lf 1677910023) (lf 1677910023)) (lf 8120705049) (lf 51132995575837) (lf 3178821)) (node (lf 52231030431771) (lf 811075) (lf 59930162520101) (lf 3359091))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 7315628109) (lf 16040960209)) (node (node (lf 97316511015049) (lf 13087703092) (lf 97316511015049) (lf 97316511015049)) (lf 11879702673) (lf 12617969311018801217558) (lf 3252619)) (node (node (lf 963857191810515078) (lf 136353804124246) (lf 963857191810515078) (lf 963857191810515078)) (lf 95507501207548606221221916) (lf 9298167940976811344076) (lf 3211601)) (node (lf 53328528793629) (lf 125908377215173) (lf 13208337187768711561254) (lf 3441021))) (node (node (node (lf 40133315338247) (lf 136350046027806) (lf 40133315338247) (lf 40133315338247)) (lf 385069) (lf 7449862223) (lf 811091)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 66526426882121) (lf 3375389)) (node (node (lf 50029859676187) (lf 138553901154406) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 6376054815) (lf 3490139)) (node (lf 123705863954589) (lf 98531217821735768159698950) (lf 66527500754985) (lf 98965710602256))) (node (node (node (lf 110512261111941) (lf 14362001443) (lf 110512261111941) (lf 110512261111941)) (lf 7315234853) (lf 12396576851988690042896) (lf 17181909224)) (node (node (lf 99516339626131) (lf 15302418532) (lf 99516339626131) (lf 99516339626131)) (lf 434217) (lf 14832853147) (lf 3309867)) (node (lf 33537319477269) (lf 35738356260897) (lf 12986944728738600517664) (lf 3457381)) (node (lf 1335331) (lf 99135164195684672269221896) (lf 15638241481) (lf 10939990040)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 1695939) (lf 16980484325)) (node (node (lf 25840603766799) (lf 109962437656616) (lf 25840603766799) (lf 25840603766799)) (lf 12819226791) (lf 1744981) (lf 141304224751809)) (node (node (lf 5838659603) (lf 123159530176596) (lf 5838659603) (lf 5838659603)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3375433)) (node (lf 122606352326811) (lf 46734412161093) (lf 13134550210374361710628) (lf 3252619))) (node (node (node (lf 4764917767) (lf 98966650126366) (lf 4764917767) (lf 4764917767)) (lf 3288670245) (lf 14027432077) (lf 17248919785)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 14899929286) (lf 3416479)) (node (node (lf 84628054144109948558278664) (lf 15033262176) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 103916399665309) (lf 9298167940976408625308) (lf 3473749)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 12080021539) (lf 40134926082057) (lf 40134926082057)) (lf 1417379) (lf 14966972615) (lf 2072825)) (node (node (lf 46732801122323) (lf 15772155968) (lf 46732801122323) (lf 46732801122323)) (lf 3557072917) (lf 66526963769429) (lf 3359007)) (node (node (lf 102814874558611) (lf 16913358972) (lf 102814874558611) (lf 102814874558611)) (lf 4362592287) (lf 123710025162959) (lf 3408225)) (node (lf 106113677910161) (lf 118210990497927) (lf 57731139051561) (lf 109960827043856))) (node (node (node (lf 110512261243017) (lf 15301640227) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 15101206735) (lf 1007707)) (node (node (lf 117108525703317) (lf 1597547) (lf 117108525703317) (lf 117108525703317)) (lf 532505) (lf 53332555817045) (lf 3506485)) (node (lf 88521223397525) (lf 106115557105825) (lf 141302345474257) (lf 3424615)) (node (lf 811043) (lf 99135754527527676485861384) (lf 16712016041) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258e27484df1215 0x25961e584d10965 0x259e46a84d311ad 0x25a648e84d3123d) (w 0x25a426f84cd1259 0x86c1a782e892d3 0x854174496b820e 0x19e434a496d820e)) (q (w 0x12d24b8c36712df 0xa0c0c24973892a 0x194c25049758502 0x194c34a49778d0e) (w 0x1a403a801a92f3 0x25f63da877292f7 0x25c24bfc7bf0e89 0x1ed43d949818a9a))) (q (q (w 0x1a1c4c2c75f1307 0x185c28789878aee 0x262e15480ac9313 0x5960bf80d102c9) (w 0x5fe2b1855d084d 0x128a4c6c65b0969 0x6a4c7c4950996 0x1ef24c8c0f30202)) (q (w 0x26563d889938f7e 0x19e42ab868b0d2a 0x49c095801a932f 0x266e09184b69333) (w 0x13024cec4950996 0x23024cfc55f07b2 0x25824d0c8cb0c3e 0x269633289a38cd6)))) (q (q (q (w 0x1a7634f869d11ad 0x1a744a286ab11c5 0x1a7e0ee814c8d3b 0xdae1b5836d04d9) (w 0x16ca4d3c1db0299 0x1efc3d049a98b1e 0x1efc39c49ab8f7a 0x23824d7c745135b)) (q (w 0x26c64a1885703c2 0x26ce37e87a70db1 0x21324dac7af0e55 0x5344dbc1f103b6) (w 0x26ee3df875c9373 0x26bc25249bd8f7a 0x125426684b3137f 0x1b1c3cb865c9383))) (q (q (w 0x270e3d386fc8f2f 0x21024dcc9b911ad 0x5344dc81f103ba 0x27161ef80509373) (w 0x271e3c087950e95 0x167a4e4c6030ced 0x1ed439d49cb8cae 0x1d124e7c75f139b)) (q (w 0x26cc17149bb9376 0x26ec25949b382fa 0x274e3b3876493a3 0x1a424eac3dd0989) (w 0x1e9c39e49d78cf2 0x276e2b084c293b3 0x15f24eec6530d21 0x277e39d86bf0ebe))))) (q (q (q (q (w 0x1a524f0c9cf0ae9 0x19e434949e385da 0x85c4a5826c93cb 0x13024f3c2010422) (w 0xd6c34a49e987be 0x27b60f2881693d7 0x20a24f7c5fd0ced 0x20fa4f8c81f020a)) (q (w 0x15e24f9c1d101fa 0xae413649f58a8e 0x27e61d884ae93ef 0x69a4fdc2c70719) (w 0x12342c649fd83a2 0x2284082889693ff 0x242c08288b89403 0x199432f88ca9407))) (q (q (w 0x23240828928940b 0x1b6e36186da940f 0x197c504c6691251 0x283616386469417) (w 0x19ac507c6691175 0x1bdc3ad87309423 0x2322509c25b082a 0x22e250ac66b0cbe)) (q (w 0x286648c8a178cca 0x6a50dc2c7070d 0x8441744a1d87be 0x2886068810c943f) (w 0x1be612d86bd0df1 0x167a511c04f04a1 0x151c2bd4a258cb2 0x28a64de8970944f)))) (q (q (q (w 0x3fc45d4a2b8af2 0x10424f8c9f101fa 0x9b2516c40f0872 0x241400d4a2f84f6) (w 0x1e5439f4a319122 0xf7c2624a338eee 0x28de27c856a946b 0x28e6171865b094d)) (q (w 0x1d024efc9df0951 0x142c40a4a3b8ece 0x22fc0f888b2947b 0x28761cd8a1c947f) (w 0x290649681f111a9 0x2132521c2c704a9 0x942522c1e703a2 0x1e92523c2010406))) (q (q (w 0x27343d14a498f4e 0x293613f826c9497 0x1dea527c5610981 0x19fc34a4a518f7e) (w 0x295632a869494a7 0x96a52bc61f0c8d 0x13f42c646f78dee 0x17cc118825294b3)) (q (w 0x1186230863494b7 0x191252ec6ad0c99 0x11042134a5f8886 0x162c2c6845f09ea) (w 0x298e525867494c3 0x299615c821104a9 0x12d2533c2c70715 0x4a400d4a6992f2)))))) (q (q (q (q (q (w 0x3f40a74a6b825e 0x211400d4a6d83ca 0x4bc09488459076 0x26644254a6f825a) (w 0x29be537887911de 0x1804538c2c704a5 0x7941a6838c94e7 0x29de3d387b694eb)) (q (w 0x1a2a53cc5130d15 0xbdc4514a7b8cf2 0xbd435488d494fb 0x199445e867714ff) (w 0x1a22540c5bd07ba 0x13f43454a838cf2 0x22e426e88ba950b 0x1b1c3de8980950f))) (q (q (w 0x2a2e35488d29513 0xe12546c68b0a16 0x6a547c29f0536 0x2282548c0fb01e2) (w 0x2342549c89f09ba 0x2a5626e82f50d52 0x2a54545c2f51515 0x2a043318665150e)) (q (w 0x22ea540c5bd0cee 0x2a5626486651516 0x19da54bc0fb029d 0x198c2de8a81152a) (w 0x2a562a384b29503 0x18bc20a89b50f15 0x2a663d38748936b 0x1e9c3914a9b8f86)))) (q (q (q (w 0xff454fc761153b 0x1e9c3824aa18af6 0x2a8e3cf86b48e0b 0x9b2552c0070dea) (w 0x1cb21a0c34106a2 0xd4620a80071546 0x2a8e35f87b30d15 0x15f44c2c9850d15)) (q (w 0x1b1c3a28a94954f 0x1ed43904aa98e72 0x1bc12a4aab8e76 0x2abe4de8694955b) (w 0x1ff235dc6bd0d75 0x19943fd86a905ea 0x2ac632b859a8d7b 0x1afc39d87730942))) (q (q (w 0x2ace10182328ee7 0x15343e389d30ae5 0x1d9c3a64ab59302 0x25ba55cc709156f) (w 0x1f0c2bb868b06ee 0x1b1c360875d0f62 0x125425987450e92 0x1a1a1bbc50b0cf2)) (q (w 0x3a42514abb8cf2 0x165432e4abd8a1a 0x1a1c25184a105ae 0x202c28586790d16) (w 0x1ce432f8661102a 0x1e643a286c70f62 0x2a0425987470d7e 0x201424a83c50a8e))))) (q (q (q (q (w 0x19943fd45958cc6 0x177c2cf45958b2a 0x18545064abf8412 0xb7c1d185a1141b) (w 0x128432b8abf0ff2 0x1b0439e87750952 0x1af42df85bd0f6e 0x200c1d182f50ffa)) (q (w 0x142c2ca880707ba 0x19943fd86611016 0x198c402865f102a 0xb1c11942df9502) (w 0x1a1c30a86470536 0x16f402782df0406 0x1ff433c86bd0b7e 0x19943fd850b05ea))) (q (q (w 0x198c402865f102a 0x16563d8868a85bf 0x23422d0c9d10aed 0x12ca35ec8d90746) (w 0x26142bb49d1892a 0x193413f8644957f 0x1c9a13fc6450c4a 0x1b1436a4ac18ece)) (q (w 0xe2c1a4836a8dab 0xe22561c1d5071a 0xae4136836b0676 0x22ea562c1d51586) (w 0xb7c332866305f2 0x22f41ee8a18958f 0x128c25484950746 0x384562881e9593)))) (q (q (q (w 0x1cf44c0883f1592 0x1edc36386c10f7a 0x22cc50686870f62 0x231c46082ff0cf2) (w 0x19cc332866105f2 0x2a042df85bd0406 0x1282506c22f0a16 0x38440f4ac58746)) (q (w 0x2b36235857c9597 0x128a567c9d90f6d 0x1d04568c68b0ca6 0x1bfc36086c30f6e) (w 0x1ad400346c38dfa 0x128a35bc6b70d6b 0xb7a37ec4951552 0x7242be4741861e))) (q (q (w 0x1914165846b0faa 0xcb430a88990c8e 0x1d7c3db868b0d0e 0x1cec39e86bf0d82) (w 0x39428583a30952 0x1cf433088a68e7b 0x1d0445183dd113e 0xf1407286790dfa)) (q (w 0x142c54085bf0b7a 0x1cf616f8ac7141a 0x177c5648aab07f5 0x225c460805f0746) (w 0x1d061e286730cca 0x191c326843d0c49 0x2a0433087409593 0xb7c5638a0d0a16))))))) (q (q (q (q (q (q (w 0x4f456647418e7a 0x1d8434386150c8a 0x1c8c35f86c10f66 0x19e41d183fb0e42) (w 0x225c460805f0bbe 0xf143a086650cc2 0x142c54085bf0b7a 0x1cf416f8ac7141a)) (q (w 0x1d7409e85768b7f 0x1bf454a87450d8e 0xf7445e84950a8e 0xf1433986651432) (w 0x212a360c50b1502 0x1b02363c5470a9a 0xb7c563873d0b7e 0x22e41d188c08b7f))) (q (q (w 0x1cf637c87928d83 0x12a23a0c4330d0d 0x1b143854a0d81ae 0x2b4e117826c958f) (w 0x22ca56ac2ff05bd 0x1aa444c4ad78d52 0x62e0ad818a95b3 0x2442362c6c50e01)) (q (w 0x96a380c3ab074a 0xbe456b4aa5954a 0x199456a85bf05be 0x2a7e54f857c8b7f) (w 0x128a37ac6f504b5 0x105256ac687159e 0xce41364adb8e5a 0x167c10282e895bb)))) (q (q (q (w 0xd3c19f826c95bf 0xd3e329868a867f 0x1afc39d87b30942 0x2b8628689de8f67) (w 0x2b8e17f82f91165 0x2b2a392c7950e49 0x22c0c64acb81ca 0x1afc39d84a895cb)) (q (w 0x1b4e4e686d28d7f 0x1a573c5090941 0x2812358c6b30d62 0xb7e16f85bf05f2) (w 0x2a522dfc50d0945 0x14342bb46b3892a 0x2bae0e0857695d3 0x128a1bbc54706ed))) (q (q (w 0x151c2d04aed8da6 0x246048818c95df 0x2bc625c89bb0af5 0x1bf2579c5471145) (w 0x1b405f4af58a1a 0x2bd60748af4817f 0x62257bc0790189 0xbd44714af982ba)) (q (w 0x16f62de867695f7 0x238a57dc6a915f5 0x197c57d4afd8d52 0x52257fc5bd140a) (w 0x7440a44b0181ae 0x1ec45464b039522 0x1bf43a282dd0f7e 0xf1417a86790d66))))) (q (q (q (q (w 0x2a0453f850b0cc6 0x29fe3318a8b15fe 0x12a2545c6631515 0xccc0748a8d159e) (w 0x198c33086bd1042 0x2c0c35482f50a16 0x19e4101839b009e 0x1f32582ca8b025a)) (q (w 0x5340a480791522 0x2b640d781bb021e 0x2a342bb82f30666 0x1c543d8875d0e16) (w 0x1ef43e482f70f7e 0x88c2a6898106ce 0x198c027839b0406 0x1aa4420470b859a))) (q (q (w 0xbd433c850b0e16 0x29fc1ee8a8b160a 0x1c2e57f82df1502 0x1cf253fc2f511a9) (w 0xa5c32e862f03fe 0x9e419482d708a2 0x15cc348896f0c12 0x1f0c3ce86870d16)) (q (w 0x1e9c3b387b10eba 0x1d143a4874d0f7e 0x19e424a86b30dfa 0xbd4469473d8a16) (w 0x1cf62a3873c8e8b 0x2fa3a4c4710ae5 0xa8405640bf8116 0x2a2e03f814e8543)))) (q (q (q (w 0x12da546c3331041 0x2afa548c2f31572 0x150440f832f038a 0x2ae609684c31606) (w 0x1f1c39d89790941 0x1d943af87670f6a 0x15341af81bd0aee 0x19843608ab9107e)) (q (w 0x142c027839b0406 0x199456b86650cf2 0x2ae633188ba8ecb 0x2a041ee86650eca) (w 0xb7e3858aff05be 0x2bfc54083c506ed 0xb7c45e86631176 0xb7e3858ad70e16))) (q (q (w 0x2bda385c34315b9 0x199416f47658592 0x74454542df8b7a 0x155c1af86948b7b) (w 0x2b5e567868a9503 0xccc0748519131e 0x2b7613d821e95b3 0x1e0c2cf82390b6d)) (q (w 0x163c39387670ef2 0x176436088c107f6 0xacc38542399172 0x263a57bc38b0712) (w 0x2b5c2514aff8a32 0x19e4581c51915af 0x2c1e28c84a2960b 0x2c260aa81571425)))))) (q (q (q (q (q (w 0x4fa585c48d0815 0x1e9c3e146d38da6 0x2aae55583fe961b 0x12fa587ca770ee9) (w 0x156c25f4b118abe 0x192c2dd864e9627 0x25cc4d784a28b77 0x2c5e2ab8972962b)) (q (w 0x2c661a3895f0e15 0xcee19d834904d9 0xe32576caed027d 0x18ac5094b1b83d6) (w 0x146453d4b1d8c52 0x2c8632b85b6963f 0x12da591c0450299 0xf2c265898f135e))) (q (q (w 0xbdc4594b25892a 0x155c4b84b278cca 0xbcc32d84ba9653 0xbca595c7070e96) (w 0x1f0c38386990caa 0x1dfc3c087a70f2a 0x2cb635386768e0f 0xdac597c2b50715)) (q (w 0x1d9c3c185b69663 0x19da32cc74d0cb2 0x146451c474d8d56 0x1fea51cc0e90666) (w 0x2a42599c66505ee 0x2caa32cc4b70cb2 0x2a461b381230aae 0x2cae29684830b19)))) (q (q (q (w 0x13ca383c7070b69 0x2b3c3464b3582ae 0x1dd259cc4a7166f 0x2c3c2ce47758f4e) (w 0x81e30c82070d1a 0x166a59dc5fd122d 0x1efc36b4a339466 0x55c59a81790ea2)) (q (w 0x2c343bf46d78936 0x26b64d687bc8ea3 0x22dc463817f107d 0xe34160836a82ff) (w 0x1e543c04b0d8712 0x2cf628c8b248f03 0x162a59fc47f0b15 0x11ac45e8b418ac2))) (q (q (w 0x90411c83f90996 0x1efc38f87710b3e 0xfbc36085b70ef6 0x12fa11cc8c10b1e) (w 0xf141e588bd0ac2 0x2d0c11282389687 0x8e635586650cc2 0x11ac2c5854112e1)) (q (w 0x1f0c2cf824107f2 0x1efc3d3871f0ee2 0x1b040f8877b0efe 0x1dee460858f07de) (w 0x1dec5a1c2250b6d 0x81a3bdc8c10b1e 0x1ed43704207866a 0x55c59a81990ea6))))) (q (q (q (q (w 0x6cc1038b1d092e 0xb2c13687d70636 0x192c40f82b50582 0x189c27e852f088e) (w 0x10a424487070b1a 0x894213867906ce 0x15042ad855f021e 0xf2c45e84bf098a)) (q (w 0x8e441f877b078a 0x217c45a88c50b1e 0x230443088b7118e 0x199433081f1140a) (w 0x157c2c542398d56 0x14842c346e188fe 0xbdc11c47078ab6 0x119431a42398b9a))) (q (q (w 0x22ea3bdc58b0c96 0x198c3a6823905ee 0xc0c5938b330cca 0x17f417b8a188473) (w 0x1d454b4b338ce6 0x2d1604f8b08966b 0x2c9c3a682391665 0x199417b88c28473)) (q (w 0x17a433b42398472 0x24e42ab8858964f 0x168c587868c9667 0x1dde3ca8776968f) (w 0x1e560a680290291 0xba25a4c6a7164d 0x2d2411c4b4b81fa 0x2d3614d838a8473)))) (q (q (q (w 0x2d3e1a1870b06d6 0xe241c682bf06d5 0xacc05282aa96a3 0xd0c3858b4f06d6) (w 0x29dc3d242ab96a2 0x1e9633c86750d16 0x12e453bc97f0f41 0x2d3e26b83cb0cea)) (q (w 0x13345a9c5190f49 0x26ae4d5867496ab 0x125433a8a770969 0x2a6c4b94a77899a) (w 0x2d664d5896e96af 0x2d6e014802b05d1 0x8e418183051025 0x292e52584a296bb))) (q (q (w 0x26b42514b5f8cea 0x215c28c84951652 0x25845038835126e 0x12c59149ad81ae) (w 0x2d86182895a9647 0x244a5b1c3051461 0x8ca5b2c5e10bae 0x24a2119c29f0096)) (q (w 0xa745174b67860a 0x155c5ab8b28945f 0x2c1c41a4b578246 0x171a5b4c0d701fa) (w 0x1eac33a4b6b808e 0x26b25b6c7270ece 0x26b650389370996 0x2c2a5b7c7c10d25)))))))) (q (q (q (q (q (q (q (w 0x1efc39c84a7073a 0x125459489190f7a 0x146442b8937135a 0x281c0a0899914d6) (w 0x1a0c16a80d70202 0x1a1a3dec835120a 0x155c53b4999959e 0x13453687bc935b)) (q (w 0x53c482814d1322 0x1d1c58b47bd83e2 0xba239dc73b0f6a 0x8e43de4a6b95ba) (w 0x37435a47bd86ea 0x2c2439681790f3e 0x185c050809d082a 0x1b6434680b50c32))) (q (q (w 0x1c8c3d387b70d92 0x122429e83f909e2 0x12f42c5858708d6 0x127c0d98683078a) (w 0x18142e583a30a32 0x8cc1538ac90cf2 0x256434182b50716 0x20d44a6888f1206)) (q (w 0x19c44948919051e 0x14c0f8812d10ae 0x1c2c1a18345064e 0x2745988136813b) (w 0x1d43f689190bbe 0x8dc005801d00da 0xd0c4a6804303e2 0x111c312409d8e16)))) (q (q (q (w 0x20205ac64b0b1a 0xa9c05a8491091a 0x27435ac2b50716 0x7c411b83430e16) (w 0x29aa04ec0430d06 0x8dc04e838d16b6 0x163204ec14103e2 0x112c04d443d887a)) (q (w 0x1aee35d80068d93 0x5e40be80871611 0x132c5ab47238366 0x2d84337809c8e5b) (w 0x1ef41ba82390d5a 0x29ae2ad84c0813b 0x24dc4c784cb1555 0x11fc244842714d6))) (q (q (w 0x192a4c7c90508d6 0x2b7615a838b054e 0x1c2c58684c50ad9 0x14f420b844715ba) (w 0x263c2c5858d09ea 0x25342ef894d0746 0x246441a85190d06 0x2c2419a8722931f)) (q (w 0x66c0cc80a1013e 0x27e0d986d90dc6 0x263a36cc5e50b8d 0x26444bd80470cde) (w 0x3f40798105140e 0xb5404e814901ae 0x24143568b6103e2 0x1ef402983750472))))) (q (q (q (q (w 0x1b8e02e83fe813b 0x1c8e24a873b160d 0x269204ec3050139 0xbca04ec09d060a) (w 0x1d9c3848779144a 0xe8c1e283f90e4e 0x181423589190b96 0x1ad456480b500ea)) (q (w 0x2534494870b054e 0x1994337867112b6 0xd5c1c68343068e 0x7c41c58233021e) (w 0x2d60f8814f0086 0x2d21fcc3cb0cb1 0x91411f8243046e 0xb9c04e82ad047a))) (q (q (w 0x27415681f1071a 0x2d41738148816b 0x27415681f1071a 0x2d63968856813b) (w 0x31204ec6ad0139 0xc1404e423d8146 0x8fe1af8996813b 0x27604e82fd11c1)) (q (w 0x2c1a121c58f0b69 0x91624a84cd14c6 0x4da04ec3050139 0x12ea173c00b0012) (w 0x2722e5c7c7156e 0x146411f409d8cca 0xc14470423f865e 0x1c54389465985fa)))) (q (q (q (w 0x1c26017818c8d6b 0xf2c389c58f0b6d 0x1cee54d84b48e4f 0x1ef624685eb0821) (w 0xe2a369c6d30951 0x2a42482c1e106d6 0x2745ae497b8f02 0x263e2658972813b)) (q (w 0x2723bfc7a70efd 0x1254583409d85fa 0x19944484991899a 0x27604e8305144b) (w 0x2a461a5833d04d9 0xd5258bc0e9160d 0x2c52598c25d04ca 0xf2c2594b15892a))) (q (q (w 0x1b9638a86e496bb 0x2d8617b83051191 0x2745b082fd0471 0x1fec18c88c8813b) (w 0xc4418788128473 0xf843de42398472 0x2a0633c8a808f7b 0xe325b8c12310b1)) (q (w 0x253a5b9c3430582 0x87a5bac91b0746 0x262a5bbc02f0506 0x124150498b88d2) (w 0x8ce10182328543 0x18d25bbc20116ed 0xe6c1f646358c26 0xfae1cd83ea87db)))))) (q (q (q (q (q (w 0xf0a1f4c39b07d1 0xe641de43c38732 0xefe1cc83be877b 0x8d21e0c3990781) (w 0x184431242358406 0x87e100821e8c4b 0x872110c2010441 0x184c230421d8402)) (q (w 0x28be1008a2e88c3 0x18725bcc6a713dd 0x182430d461d8c12 0xebe1c883ae8c37) (w 0xf4a1d6c3910759 0xe4c1eb43d38726 0xf561c983d487af 0x18ba107c1f9041d))) (q (q (w 0x18342c8462f8c16 0x296e0358a5a8b23 0x2fa359c4c90d65 0x174439340bf83c6) (w 0x29861cc8a608e4f 0xdda37ec4c90df9 0x77c5a843778992 0x1cf6264873c96a3)) (q (w 0x2c722a8c5510dad 0x77c15546d78c16 0x1e35c80068557 0xc7a12dc6f304b5) (w 0x1ca420a431f8e1a 0x1bce39584148d73 0x1052386c72f0829 0x1ccc20a47298e62)))) (q (q (q (w 0x1cae3a984f2882b 0x13ca397c75709e5 0x1dac2c844f38eaa 0x1cce3b785908e63) (w 0x19722c8c76d0b21 0x1e6c32e47538f32 0x19763ce865c8eab 0xc7a36fc7bf0dbd)) (q (w 0x1ed4395431f8f6a 0x1d4e3da87528e57 0x1cba3aac7a70ea9 0x1c5436e472f8ece) (w 0x1b2e38a86ca8dbb 0x1ae212dc7ad04b5 0x1ebc37546b98f5a 0x1bce3d786f28dd7))) (q (q (w 0x1bb2367c79f0d9d 0x1e7c38c46ed8f3e 0x1c663cf871c8e2b 0x1cc238ec79f0f09) (w 0x1e3c38647318f3e 0x1e3ad80068e1b 0x1bc2394c75b0e51 0x1c4436846f18e22)) (q (w 0x1b9e38886e68da3 0x6a388c9010035 0xe6400d441f883e 0x1d5e434801a8733) (w 0x6a3adc8ff0035 0xe6c00d438f871e 0x106620c801a8737 0x6a212c4250035))))) (q (q (q (q (w 0x23dc00d4767913a 0x1db6473801a8ed7 0x6a3b7c8eb0035 0x242400d4785919e) (w 0x1e66477801a8f1f 0x6a3cdc8fb0035 0x23cc00d479d9002 0x1e9e45b801a8f3f)) (q (w 0x6a3d6c7dd0035 0x64213401b904a 0x1ebe43684268033 0x109a007c00f084d) (w 0x22343d74015802a 0x1c464468710884f 0x1d6a3abc1f70ead 0x21ac1c7475b9116))) (q (q (w 0x1cce0ff8732871f 0x1cc22c8c1ff0b21 0x21743b3473183fe 0x1dae440876a8ecf) (w 0x1dba3b6c8710ed9 0x21943c2476f90ea 0x1e3e44a878e8f0b 0x1e6a3ccc8790f31)) (q (w 0x1fdc3ce479b910a 0x1e7e43e879e8f3b 0x1eb23d3c8610f4d 0x206c00d47ad8fa6) (w 0x1ebe2648af48037 0x1ef23dac5d5169d 0x6451847bd80d2 0x1efe4ad800f002a)))) (q (q (q (w 0x296c128827b0441 0x1d9a3e9c2310be6 0x10423eec0f50206 0x242a400c48d0c02) (w 0x1ada412c4cd09ae 0x12d425c849d079a 0x213c2ed884690d3 0x24842ed890a90db)) (q (w 0x22762668972911b 0x207a45bc4cd16ad 0x2302467c32d065e 0x246a473c8b90bb6) (w 0x66a475c94f0bb6 0x66c0508199168a 0x66e27089288143 0x23be14e82a50179))) (q (q (w 0x23ce1748b770319 0xd4624c849706a1 0x277a47bc0e10951 0xffa47dc50d01c2) (w 0x195c56f48ff953e 0x240625484a101ae 0x9b2484c9cd12fa 0x1ada54fc2bf0566)) (q (w 0xd5c1c241118222 0x294e2a18a5295bf 0x35257ac2250485 0x3dc0ac8b1d8262) (w 0x2d3e4de8576968b 0x15da5bbc4ff0941 0x2df627f8b7b8a86 0x27344c989790945))))))) (q (q (q (q (q (q (w 0x2dfe2bb875f0eba 0x87a281c50316f5 0x111404d427b84f6 0xd9c2a6869696f7) (w 0x159c2b287be9703 0x22c03880c69707 0x196032823c970b 0x7e40ff859d10fd)) (q (w 0x44608b8110970f 0x66208bc13313d1 0x1c3c19b49e98dca 0x1c3e3078686866f) (w 0x1a2a51ac1331469 0x2e26195867d8cfa 0x2e2e09881331461 0xa4614882930d25))) (q (q (w 0x2e361ca83910941 0x182435c87870c39 0x11dc35c8734971f 0x2e461ee84be8e6b) (w 0x1dca387c6090e1d 0x1ea25c9c6170752 0xea41a847a98eee 0x2e565c684a30952)) (q (w 0x2e5e1a38345106d 0x146a5ccc58f0b35 0x1adc3ac80db01b2 0x233206ccadb0e1a) (w 0x182c348451b8d46 0x1a0434a470d8c1e 0x10de21b859a8eb3 0x17025cdc6711255)))) (q (q (q (w 0x123c2064b9d87ba 0x17e02f83fc973f 0xe625d0c46d07f9 0x15342bb4ba3806e) (w 0x2e6e3358b9a974b 0x2c625d3cac10f55 0x2e8a58cc347112a 0xc9c3d24ba38402)) (q (w 0x10ac21787729753 0x2eb63c6862e9757 0x2ebe304860d0b35 0x18ba5d8c0190735) (w 0x2c3c2cd47938f26 0x2ece30b842b0d0e 0x10425dac3650ded 0x2ee62f58bb787ba))) (q (q (w 0x25ba5ddc5990d0d 0x153442c4b4f969e 0x2efe33c8abe977b 0x150c3944bc18a9a) (w 0x150c56d4bc38a96 0x125c5bb4bc58a96 0x2bdc153870a96ef 0xaae0ef8b510556)) (q (w 0x15f25a8c50b0aed 0x9b25e3c50908e6 0x1f825e4c2c1056a 0xd1440d4bcb88ea) (w 0x242419387b29037 0x2f3e1a282e8979b 0x249c42482ab0fc1 0xf7c5d84bd190ea))))) (q (q (q (q (w 0xed42094bb187b2 0x12fa243c48717a7 0x103a5eac3d90ace 0x121a5ebca2d0786) (w 0x273c254407180e2 0x10440168408890f 0x15dc4e784a297b3 0x2f76021840a97b7)) (q (w 0x2f7e2bb89bd0d21 0x15ea4dec9bd12dd 0x2f8623683f508a6 0x166a583c0e1160d) (w 0x23a25f1c3a10c2e 0x28ec2504be5971a 0x2ecc2cd86530ef2 0x25da215c42b0c2e))) (q (q (w 0x260c4e686170752 0x31401380c28ef3 0x2f9e11182529767 0x12a25f4c277041d) (w 0x19d25f5c3ab01c6 0x15dc5f6c7611492 0x117c25e83e897df 0x34c0b64bf1809a)) (q (w 0x14fc20d853897e7 0x14fe4e987aa8a73 0xbec44b4bf58aee 0xd9c0918a6897ef) (w 0x2fee354867697f3 0x9c04d4bfd8bfa 0x2ba2013c0c3018a 0x11e42c54ae989be)))) (q (q (q (w 0x2b2600c56317ff 0x300e0d481a7054a 0xdb61b682f51131 0x225a602c7530f81) (w 0x9941b84c0785ea 0x12545af436f86de 0x19ac5fb4371899a 0x1d9a5afcb79115e)) (q (w 0x5240a680f300d2 0x1d4080814e9813 0x2c52604cc091817 0x4bc45184cd0aae) (w 0x3cc40e87670a32 0x43c06b8a0101fa 0x303644b8c0b1812 0x19c445188b71141))) (q (q (w 0x53c03487670252 0x225c6058c09181a 0x22bc5af88b105f6 0x1d9a5afc83d16f2) (w 0x302c60481270256 0x22bc5af82fb112e 0x2de44574b5f96f2 0x2d7c0f888990602)) (q (w 0x30262ea867496bf 0x53408680110101 0x229a606c7950292 0x197c4574c0f8bea) (w 0x3046335889705f6 0x2264603c665180d 0xc044574c1383e2 0x7c444c8c13182b)))))) (q (q (q (q (q (w 0x305e33288969827 0x301e1808c07115d 0x2ce632886571671 0x22ba60cc4e30ce9) (w 0x306e44c84e30e9a 0x27344c8812f1145 0x4043d1881d0ece 0xbec44b867514da)) (q (w 0x30444588c071132 0x35c5af889f09c6 0x2646609814d019e 0x91440e80fd17ed) (w 0xd145aa881c97ef 0xad44824c1d864e 0x304c0a74c1f8e16 0xd431b85a49843))) (q (q (w 0x2fc41cd858b0066 0x33c2e385c3009a 0x21741c582330c6f 0x301c44c86ad16be) (w 0x12c5594bf19826 0x21745f882b50c6e 0x175445486ad1826 0x1d3445785db114e)) (q (w 0x227c60388990b9a 0x307c586463796be 0x2d5c44b883d16e6 0x1ab442e88ad05f6) (w 0x18dc0a64ab39146 0x22ba31bcc131842 0x2cf44514bf185f6 0xdcc19d812d103a)))) (q (q (q (w 0x43c190885d115a 0x4bc39688a2967b 0x2cc441e80fb0ece 0x2d7c44f8b3d06da) (w 0xe341c58c111162 0x35c60388990d5a 0x304c0a7814d019e 0x22844548665112e)) (q (w 0x28021b6c6631692 0x304c17d814f1322 0xdb44574b3d8c6e 0x8ac552436d967a) (w 0xbcc24c820d0452 0x270c38287551472 0x10a404f870593b2 0x3c1b382cd103a))) (q (q (w 0x20f444b801d01f6 0x4b42af86650ece 0x13d459288a3025e 0x163c1d1854109fa) (w 0x22a4453858b0b1a 0x1d345a485f50c86 0x1ab4455889b10b6 0xc6c16587d50cf2)) (q (w 0x226442e88ad1792 0x1d5608780cf01ae 0x227c3aa8991115d 0x301c60888b116be) (w 0x5340a7836d0c6e 0x83436b47559826 0x1dd42d982e317c6 0x26462c7877f1386))))) (q (q (q (q (w 0x1edc04f86170d19 0xf2c27e85511322 0x190c45488a70b1a 0x22bc3a68b490bea) (w 0xbec16683670aae 0x20f445183330366 0x3fc095812f103a 0x1d544508a010fba)) (q (w 0x53c0a680d7021e 0x227c455889b10b6 0x18dc3568c1316be 0x1f5460888b10cf2) (w 0xdb45e4831b0596 0x301c44c885d115a 0x30445fb88b086db 0x1546609814901ae))) (q (q (w 0x165c2358a590d19 0x1c943dc82e307fe 0x1cfc51d86c50f2e 0xe8c25287430e72) (w 0xe2419382cd181e 0x1aac24a84cb0cf2 0xd24582881c8c6f 0x2c3424a84cb064e)) (q (w 0x2174456863706d6 0x305c355889f00a6 0x35c2a888af0e9a 0x30444588b5f0292) (w 0xdb460388991826 0x1d4c2c78c0e8aa3 0x18de1e584b70e8e 0xb3431b8b491151)))) (q (q (q (w 0x22643a68665112e 0x30444588679180e 0x12545af889f0996 0x2a1231bc551021e) (w 0x2d6c4c18587064e 0x29dc44b87a30a82 0x18dc45782fb0cea 0x304445886791826)) (q (w 0x43c5af889f0996 0x154402181270ece 0x30745ad463786da 0x1aac45782fb112e) (w 0x10c09387670c6e 0x226460888b10aa2 0x20f22a8c36d180e 0x2d7c44f85510e5a))) (q (q (w 0xfaa2a8cc111162 0x130c262855f008e 0x27c18d87048c6f 0x2b743bd80e91792) (w 0x13f42978447103a 0x22b421484890b1a 0x2174455889b10b6 0x22a42c782cd0cf2)) (q (w 0x2c4c007431b86ce 0xc6c41e464387d6 0x1f54370812d0c86 0x4a43b3801d00da) (w 0x22b431b810f0086 0xc6e44f88a70746 0xc6a321c12d13b5 0x30444588b5f1692))))))))) (q (q (q (q (q (q (q (q (w 0x225c330836d1826 0x301c44c86ab0cca 0xfaa18dc5511146 0x130c02684591692) (w 0xc6a346c4bf0b16 0x2d7c355868d0a82 0x228c60388991826 0xad419d431b8aa2)) (q (w 0xc9c3d28519103a 0x217445683890716 0x1ab42718b5906ae 0xd9c321883c8d1b) (w 0x1e1c2a986b88e0b 0xe8c586861b107a 0xffc1938279073e 0x13f423587a50d0e))) (q (q (w 0x22b435685870b16 0x19e442e88ab1136 0x1eac56087a31306 0x115c2a084e30cea) (w 0x264c34687050d26 0x22bc27186750f42 0x227c2a888a30636 0x301c44c8c1316be)) (q (w 0x22c433c836d00a6 0x19041c5431b9822 0x1e5401582330b4a 0x11c1fb8081073a) (w 0x14c2e085c3078a 0xc9c551423388d6 0x18f4349838d0f82 0x169222bc6790c4e)))) (q (q (q (w 0xac01686870c2a 0x11c39080811306 0x124422b85c10466 0x161c2c5870509fa) (w 0x8ce3568679113e 0x122400a800f0101 0x1145b544578922 0x3c31085a48aa3)) (q (w 0x193a320c02b005a 0x1d9c16580190c42 0x115c2a886410102 0x22b437082330ab6) (w 0x22a44538ab30d5a 0x306c45785d50bb6 0x227c18d85cd0e9a 0x301c44c8c1316be))) (q (q (w 0x8ce60888b106da 0x228417d8671112d 0xb8a18dc8af0466 0xc6a1b6c2050d8a) (w 0x8ce11988a10cc6 0xc6e2bb89bb0969 0x190633c8aa30f81 0x144c199868d92de)) (q (w 0x1cb63318bf08e0b 0x2c5c1998653157d 0x142c2bb875f139a 0x1dee036814e8eab) (w 0x22c23eec0f10ecd 0x278c25a49918cbe 0x128a4e1c97f1326 0x1ec439c868b05ba))))) (q (q (q (q (w 0x125428586791386 0x2bcc4c889db8992 0x8cc45282fb115e 0x2646451872d1142) (w 0x1f724f1c9811161 0x1e540a484c5008e 0x1f760f2812d134e 0x2a4c3ea84750ae5)) (q (w 0xe342fe82cb113e 0x260c4e9868b064e 0x15344c087c10f8e 0x79433c87dd107a) (w 0x228432f88b10a16 0x8a417947dd8cee 0x2f840ca81971426 0x1c9456382cd0eaa))) (q (q (w 0x5544e6875f0e7e 0x1d0c36e817902ae 0x3a40db850b0952 0xb8c5f1820d0666) (w 0x1d0c39f86c50eee 0x22a41d1858f0952 0x17f42f4889f1526 0xb34455889b10b6)) (q (w 0x228407485cd0a16 0x65633088a70666 0x30340d280b70715 0x1e540a4810d01a2) (w 0x1c141ab81db134e 0x131426184050a82 0x65441e812d134e 0xb5433b87dd103a)))) (q (q (q (w 0x2644354865f1162 0xbd417d8899115e 0x2de11988a50e5a 0x34c4ba866f043d) (w 0x10c5ad82e90ece 0x79453683450292 0x199460a419581fa 0x2dc44b81951132)) (q (w 0x130c22f83ea832b 0x1b43b34197898a 0x5240a781270256 0x4ac0a6420d83b2) (w 0x1cb603081d9080b 0x2fe23eec0b7182d 0x15dc3ae897f1326 0x3cc3b349758a92))) (q (q (w 0x836396820d0202 0x30524c8c5f50ced 0x2fb457447dd8fba 0x20f410687d49403) (w 0x532106c1b70386 0x48c44e4a39825e 0x227c2ea88a894b3 0x5240ed883c950b)) (q (w 0x1e52549c0f30a9a 0x2a4c41e876703b6 0x29ec4584a938a9a 0x52a552c327068e) (w 0x20f2559c10116b6 0x5240ed866b13c6 0x2a94559876701e6 0x1d7c3ae89831326)))))) (q (q (q (q (q (w 0x8342868a9315d2 0x229c36c88a893c7 0x292433a85db0baa 0x227c23a857d0ec2) (w 0x1a402280470faa 0x1f5626f814b00c2 0x269c454c0470989 0x12544518367107a)) (q (w 0x2dfc3af89cd0946 0x1f5406b84df15d2 0x1f56286820d13c6 0x130441e8047134d) (w 0x1f542a0854d15e6 0x125418d47d593c6 0x22c24f1c8a315e6 0x1d744c989810cd6))) (q (q (w 0x4b441e854d15d2 0x137c3ea810f13c6 0x1f7444c88a10a1a 0x225c0ca881d041a) (w 0x65611988a5016e 0x225c0ca8665115d 0x10c0a74195816e 0x194c18d420d8292)) (q (w 0x19c40ca4233957e 0xeb205bc0b7112e 0x25921d6c6b10e2e 0x48c4c747179642) (w 0x170416f85c28fab 0x25944d78ac485bf 0x3ec03681448fbb 0x20f62708b50903b)))) (q (q (q (w 0x12e244cc3a311ed 0x2abc2bb48a58796 0x1fe418388ae91ef 0x1fe417c8c17016e) (w 0x2a7c1c247f9816e 0x1234327498f83be 0x1d463a8869293c7 0x129244cc4e51131)) (q (w 0xe8c2544a939562 0x12342c54aa589ba 0x2ac608d84b6955f 0x12441fb805b0fb5) (w 0x2ace1c8839308d6 0xe341c48325145d 0x2b763558586945f 0xd9c0cc4af383e2))) (q (q (w 0x26042a687c90dca 0x2c8633288b48333 0x1cc54b4b3d85ee 0x6dc09a882316a3) (w 0x2d7e0d7838f031e 0x4b441181c10ffd 0x34c5af884302ba 0x2dae17c8b2096bf)) (q (w 0x664421812d0ffe 0x2cf444d815116be 0x2d7e27c84c3021e 0x2bcc56e819d0269) (w 0x34c4838b5f11e2 0x13dc27c84c30cbe 0x2d7e32f890695bb 0x2c825bfc2ff1199))))) (q (q (q (q (w 0x2b745f0c8cd05ea 0x2fc62858b8c95bb 0x226a5fbc66311d1 0x14342544bf99392) (w 0x2d0c44d4c0781c2 0x17342f485ff11f2 0x30363c083970726 0xe541c98aa917e1)) (q (w 0x303e17a88cc9553 0x23b42648aa916bd 0x2aa656e866311d2 0x233456ec2f51169) (w 0x199427c84f715e6 0x2dac3ff8aa911e2 0x2a042ab85ca9553 0x172e1ca83930246))) (q (q (w 0xe541c984cf1561 0x2dae28c8b8c95e7 0x22d2609c101071d 0x305e3358c1585f6) (w 0x2e444764c1b920e 0x173c35988e511f2 0x25fc3d186750bb6 0x137c5f88739139a)) (q (w 0x19c433788e911ea 0x30761c982fb116a 0x307e2a481b70635 0x19c44744c218246) (w 0x13e460e8c1a9847 0x13dc27c8586983b 0x307447886ad03e2 0x160a60ecaa91206)))) (q (q (q (w 0xc1c4814c25891a 0x30743ff8aa9184f 0x30a618387fe983b 0x187c47a85db0b35) (w 0x30ae1cb83910c2a 0x2392616c5db11c9 0xe4c4cd4c2f891a 0xcbc53d499b872a)) (q (w 0x30ce18088cc9863 0x2aa65548903183a 0xba260ec3db0b81 0x27a43a74c35842e) (w 0xcb43cb859493d3 0x16561cb8395059a 0x30de0f381dd02cd 0xe541c989e90975))) (q (q (w 0x2e9e5d383fa93d3 0x13344cd89af1719 0x64007838e9873 0x210a61ec47f1877) (w 0x5aa61fc8ed1872 0x167a620c323068a 0xc1444d47a98f52 0x31160ed81489887)) (q (w 0x311e0f281db02cd 0x311a624c2c714e9 0x312e0a5814f01a6 0x312a626c07f0295) (w 0x14345f24c4b80fe 0x794478882309be 0x2d0a627c8e903e2 0x23925a1c3970726))))))) (q (q (q (q (q (q (w 0x122461e4c519896 0x304e0688c12987b 0x3142517ca2f05d1 0x1fc6164c5189c6) (w 0x2dac0ed814514c6 0x3104411816901a6 0x23d46288323068a 0x1ea433a4c2d8cde)) (q (w 0x81462588e50bb6 0xe5c1c88c2d05d2 0x23d433888e918a2 0x241a3d4cc130cde) (w 0xbec45a87a90cd6 0x30cc5548305016e 0x1ea661588e4816f 0x30a2559cab3185d))) (q (q (w 0x6740a740b7816e 0x25fc3594c138296 0x197c4814c2b8e72 0xf642624c2d816e) (w 0x31060f88148985f 0xe241c6829d1499 0x12da526c8fd10d6 0x512625c3950726)) (q (w 0x301a628c1d900f2 0x19e42ca4c0789c2 0x2dc33189028b2b 0x31562ec8b4298a7) (w 0x315e3cb82cd1641 0xe5426e8bf10e72 0x239262cc679072e 0x1f6a617cc59185e)))) (q (q (q (w 0x116c0cc80bf0376 0x210c0b3813508ce 0x5441ec8bd5097e 0x43c61689071552) (w 0x315a05fc0d3071e 0x119e1cb83950cf2 0x30bc05f8c5911c9 0x241c62988e911e2)) (q (w 0x23b405b8903185a 0x1ce42338906817f 0x241c4788bf108cf 0x6f42bb4bd591d2) (w 0x119c58084a6985f 0x142c1c88395033e 0x130c476812d120e 0x1ce2233c8ed025a))) (q (q (w 0x2c0642189071512 0x1c43ed81bb0331 0x199410e4071821e 0xe403885fb0c06) (w 0x3c03a8093076a 0x2fcc1c7816704c2 0x210c0a888fd01a6 0x24e59e889a80e3)) (q (w 0x35c038814b00fe 0x23942338b01094e 0x2f5427084dd0ffe 0x2aa41c88395017e) (w 0x23c428580b71206 0x30b44838c5311d2 0x13246158bf080e3 0x23c462988e900e2))))) (q (q (q (q (w 0x1c661689070726 0x27aa05fc8fd1879 0x19e460281998cf2 0xb341cb83950a82) (w 0xed604e889a843b 0x240c35386770bfe 0x19da038c071016e 0xb3432e40b78b9a)) (q (w 0x119e33c8397072a 0x129e25f804d0985 0x226a2fdcc0d0e7d 0x2e3232ec3030bfe) (w 0x17ee28584dd0bf6 0x1a422b86a70b19 0x54297814d00ce 0x30dc2b0855f02ce))) (q (q (w 0x13e4097801111fa 0x17ec2fe88e488af 0x129c474845711e2 0x19743ff8663120e) (w 0xf94260445780e2 0x59c00a83e58266 0x17ee00885310a5a 0x119a22bc65f08ad)) (q (w 0x1aac607465d9476 0x197425284e111e2 0x19761c8839501ca 0x876253821d1641) (w 0x4bc62388a90299 0x197445a49eb8022 0x19dc331866511d2 0x87446689eb0ffe)))) (q (q (q (w 0x1c45af84a709f2 0x12c262421d88ae 0x27a41ac88cc88af 0xd6609181af03d6) (w 0x13244e889af17e1 0x198c32f88e9120e 0x2f8232ec5470726 0x197632e88f10d56)) (q (w 0x198c330855117ad 0xf8600485ef07c2 0x150442181d70b0d 0x27444ce882309fa) (w 0x28ec55b8b6b0942 0x1cf4265846711e2 0x197c45a88e9120e 0xf8447286650cc6))) (q (q (w 0xe441ca83930cba 0x169c10e88ed00e2 0x119e353899087c3 0x13e422d84890029) (w 0x1a7a2a8c5870b1a 0x210c087889b00ce 0x26746258c550ffe 0x1ce44bf8a5115e6)) (q (w 0xe4c24f84cb17ca 0x4ac0d545ef91e2 0x2dfa32ec011186e 0x158c59f899183c2) (w 0x2ac192865d0ffe 0x540b3816b0ac6 0x17bc47485290a56 0x4447e84fd09ee)))))) (q (q (q (q (q (w 0x15422f7c8f10d4e 0x15424c8c8fd1322 0x23f44c887ff03ba 0x13e422d856c9323) (w 0x23324cec5870b1a 0x274642181f10b96 0x150427c835902cd 0x160a0a8c84302a2)) (q (w 0x1d2c39281511566 0x27443ff84d91562 0x241c2f78991133a 0xe541c986a70cbe) (w 0x23b447c88f10022 0x1a9c4e483b482a3 0xf84478815111ca 0x2ac20a8c071043a))) (q (q (w 0xd661ca839309aa 0xed61ca83931529 0x136610e88ed02a2 0x41446683091169) (w 0x1324474814b134e 0x1ffc034812b09b2 0x2d0c3c18ab706b2 0x19dc2e686031136)) (q (w 0x23e410e88ed00e2 0x2d0a1acc15107c2 0x12ec3a58781016e 0x48c1c983950a92) (w 0x23b41ac884317f2 0x5441f088f9043a 0x1e0c55b8a94816f 0x13441ca839318aa)))) (q (q (q (w 0xed626883b486b3 0x189c3ed82c90c99 0xfd42d9846b08ea 0x12ee1cb83910726) (w 0x19343138be70b71 0x11d43ed82c900c6 0x30341cb839308d6 0x18e1da874b0f02)) (q (w 0x1f6c46681cd144d 0x136626882c9058e 0xc9417a83871199 0x84c13688b50646) (w 0x94c12a822d042e 0x174447a88fd10d6 0x18c1fb805309b2 0x1e04606875d0976))) (q (q (w 0xed43a5897f0e4a 0x239426883591136 0x1c41c88393016e 0xf8447c821d11da) (w 0x151c0cc406382a2 0x2a6c35488cd016f 0xe4c34d8907152a 0x41456e4359872a)) (q (w 0x23342e588431826 0x1a434d86a9120e 0x13443ff88e911ca 0x18c1ac84d50992) (w 0x1c410e88ed02a2 0x18c614890280c7 0x876180890282a3 0x130427c8c470299))))) (q (q (q (q (w 0xd6647283df00d2 0x29941dac36b0709 0x210c2e6832703b6 0xb1c4c086750d16) (w 0x264c3d187b900ce 0x1ce44e68a3b1136 0x23a45f8850b060a 0x19e417d88b50ce2)) (q (w 0x874466851b120e 0xf8648188fd10d6 0x23a425dc6711829 0x240c1f084df09b3) (w 0xf86031807102a2 0x85c47c85cf11e9 0xb1c12982550462 0x173444d88b500ce))) (q (q (w 0x146e33a830505f6 0xd3403487a90d1d 0x35c4838823028e 0x313c5f884fd0a1a) (w 0x27344be8b8d094a 0x12ec474851b0f46 0x172e0978391072a 0x442e584e906b1)) (q (w 0x240c0388c33025e 0x269a1acc3e100c6 0x65446683e180ce 0x127c09583050602) (w 0x30e42858c1a832b 0x240c47681951086 0x240c038835909b2 0x18c4818c2900c6)))) (q (q (q (w 0x876031821c832b 0xe5407089bf15e5 0x1a942c343598722 0x2ac32e44d983e2) (w 0x14b40b58015064a 0x266c42184d909ee 0x270439c854112fe 0xe5447e8393094a)) (q (w 0xd643ff80110722 0x28ba055c823099a 0x35c07488b5068e 0x23f435281f10156) (w 0x208c26683590ffe 0x19a447888e91866 0x654031890300e2 0x293419283888157))) (q (q (w 0x2334352834d0d1e 0x2ac0f38531043a 0x30ca055c19511e2 0x2ac614416b8d4a) (w 0x59a055c0631206 0x15420b3c4f90ac2 0x10f434743598d42 0x14c4191816b087b)) (q (w 0x59c61b816d002a 0x23f427c85610abe 0x17ec1ac41678022 0x5ae00888fd186e) (w 0x5ac27b84d91865 0x2ac476815102ce 0x23c4031890300e2 0xb343a940ab832a)))))))) (q (q (q (q (q (q (q (w 0x59e0338c4282a3 0x7c426b8a3911d9 0x312c476416b82ce 0x30520b6c10f025e) (w 0x12944748359820a 0x5b406b8747139a 0x59c0b5814d029e 0x59e0f88391072a)) (q (w 0x1a40f88359029d 0x30520b5c16711ca 0x59c472806914da 0x4bc0958c3e82db) (w 0x5b44118519029a 0x2394034816b11d2 0x233461481f102ce 0x23c40558907043a))) (q (q (w 0x18c4818071032a 0x1c61a389fa80c7 0xc1417d8c11116a 0x30ca055c6a503e2) (w 0x2fa0b3cc2903e2 0x22dc47440bf802a 0x157447688430ce2 0x122423f80bf0ab6)) (q (w 0x2fe47e858d0b0e 0x3520b5c6ad1865 0x241a0b6c12901e6 0x1ffc05581f1017e) (w 0x5ac1808307119a 0x119400a8c3a8157 0x23f4327864d088e 0x17e462140bf89ea)))) (q (q (q (w 0x93c14f838a82d7 0x27ec38581958562 0x1ab4182889b042e 0x5ac0b388fd10d6) (w 0x2fe05f858a82d7 0x1e920b5c16b1865 0xa9c4838ac90b9a 0xe2c19383470e16)) (q (w 0x21ac16389fb16e6 0x23343568c4311fa 0x13f40b3816b0602 0x138c611416b8156) (w 0xb1c05f421d91ca 0x12343008c330d5a 0x5ac6218167043a 0x156c27d40ab8156))) (q (q (w 0x117405c8c02817f 0x1060d381470082 0x17220b3c07f0821 0x2ac60a416b87ba) (w 0x8762ff86768157 0x2ac48183598d4e 0x2332055c09d1136 0x27ba232c6a90b2a)) (q (w 0x17fc04945318d36 0x11942858bf68127 0x2ac4788665116a 0x24c33b869b120e) (w 0x122c04780c68127 0x11960498c26811f 0x240a2a8c3eb097d 0x240a25dc0930976))))) (q (q (q (q (w 0x1d922cac093182e 0x8bc1b585c9815e 0x146c5398385091e 0xb2c03c88e511f2) (w 0x25c2ed85cf0842 0x112414188f50a6e 0x3f40c282e9186a 0x14e40f2834512da)) (q (w 0x226c46688b50b2a 0x19d4182830105f6 0x137c25089cd0f46 0x21ac27e84bb11d2) (w 0x18c1c8839511fa 0x24c48180ab11e2 0x62225dc4650ffe 0x23b22cac1e501fa))) (q (q (w 0x23922e5c8e91872 0x30d447a85db1516 0x11943ff80931206 0x27343d1851a8bdf) (w 0x23a41c784df0942 0xe5408280f30202 0x240c05588f10722 0x146e23287ff0126)) (q (w 0xe3c0b686710b95 0x239447c82c714b6 0x76c2ed85cf1086 0x30d42f7821511ea) (w 0x208c289851b05d2 0x2ac47880630b2a 0x241c25d80931206 0x29ca031c4650ffe)))) (q (q (q (w 0x239447c807f045e 0x19bc47a85db0b9e 0x23f443580630e16 0x11943ff80931206) (w 0x310c04989031866 0x1282031c0931206 0xe5426f850b14c6 0x240c05588f10722)) (q (w 0x241c0318c230126 0x305c0498903182a 0x104a031c0931206 0x1a40a64093891a) (w 0xe3e0f381488157 0x104a16cc2d90ea5 0xd40a5446580fe 0x106c2b544bb805a))) (q (q (w 0x15ae03f814c8a37 0x10245ec84430785 0x3cc080876e8b2b 0x17be15789f68b97) (w 0x17ee11782b104a5 0x197601a84ab0785 0x1c9c1e5823b07f5 0xd841b28a128477)) (q (w 0x142c33c89868f53 0x1ffe1a988208fb7 0x208e12a829b04a1 0x210e285867917bd) (w 0x1a3e1a686a30d1d 0x1e72435c50b0f65 0x204400780150032 0x2fe28f80be9137)))))) (q (q (q (q (q (w 0x932466c32104d9 0x29e2014c0330052 0x1a2a472c6790666 0x6ec2bd48e98662) (w 0x264c54048ed88ea 0x1c9c4e384b891e3 0xcbc55f48f58796 0x19c443948f98a26)) (q (w 0x26461d1859e920f 0x1d5a4cdc1ff03f2 0x19224cec0f30202 0x277425a49c1891a) (w 0x2776182885a93a3 0x1fd24f4c307111d 0x76c1c449eb860e 0x27de26f890693df))) (q (q (w 0x10cc1fa4a278cea 0x28be08082e88867 0xe2a526c305111d 0x12543a94a6383e2) (w 0x53a53cc1ff03fa 0x151c3484a81820a 0xc044474a9b8cf2 0x1cc3ab4aa98cca)) (q (w 0x7c40a4814f0252 0xdfc117824c9563 0x8540a782e90e16 0x7dc094875700e6) (w 0x267455488631112 0x176c43f437f87ce 0x11d45508ab38cde 0x6bc0f680530fa2)))) (q (q (q (w 0x130c0a4814b0a82 0x218c4ce8ab110f6 0x1f46332888f1552 0x176c5e687a31831) (w 0xdfc3e84add8746 0x223c558887b13ee 0xf1455488630cca 0xf9c4ce83dd10de)) (q (w 0x1f463328a4c86ff 0x1994447837f13b9 0x266c337887e86ff 0x19c43d1897d10e6) (w 0x4140978ab093bb 0x13a443984c510f6 0x223c4ee86751832 0x216c55488630cca))) (q (q (w 0x223c559837f0fa2 0x28a457447d18cca 0x6bc0f8881910f6 0x19c46058a6d10e6) (w 0x150441c875700ea 0x12fc096812f0252 0xdfc3e8886f13aa 0x19ac4498665111e)) (q (w 0x223a1bfcaa910c6 0x15f23abc6651566 0xdfc4f547d188ea 0x2a2a1bfc665111e) (w 0x21cc3fa81f1020a 0x134c26684db10f6 0x2aa44318665111e 0x1d5c4cd89069033))))) (q (q (q (q (w 0x1e8c4be866f10fe 0x21dc26b87570cea 0x1d5e332888f06fe 0x20e41dac1db0769) (w 0x19c43858873116e 0x22240fb82c70bf6 0xdfc43b866b1126 0xc1c3fa807f14ca)) (q (w 0x218c3ab886f0be6 0x223c182885b1552 0x19944f441f78cca 0x21fc2e78a2686ff) (w 0x223c0fb88830cde 0x135c43747578cca 0x19d4182885b1032 0x220c337887f0b9e))) (q (q (w 0x2066332888f03ee 0x5340a7812f1339 0x218c3ab887b03e2 0x21dc1bf87f51552) (w 0x267455848399032 0x206443b883900ce 0xc1442d875710f6 0xdfc3fa8665111e)) (q (w 0x1d4a1bfcaa910c6 0x1c6c379867b092e 0x19c443983a307a6 0x219c00281fd0962) (w 0x167c5c38617110e 0x224c0fc87a312fa 0x16dc2da84550cd6 0x7fc1bf87a114a2)))) (q (q (q (w 0x220c337887f0b9e 0x7ec332888f03ee 0x19ac33c8892800b 0x7dc53c890683ef) (w 0xdfc3d1800510ee 0x1417d885e800b 0x1417a885e83ef 0x7ee10c85a483f3)) (q (w 0x15ca0fbc1f7111d 0xbdc42f41fd8a8e 0x1632002c85b000a 0x1aa410e41ff88b6) (w 0x140fc886306ff 0x7e6039814e800b 0x10f21e9c12913a9 0x12442c5443d8a5a))) (q (q (w 0x140fb41ef83de 0x7de1cb8590800b 0x1cca2c8c3970e61 0x110432e4397872e) (w 0x172e08285ca8cbb 0x90a389c5cf0e25 0x17b42fd47318b9e 0x1cce28a87788bf7)) (q (w 0x1f4a0cbc011032d 0x151c4ed47578012 0x1f4e0e088fa8ef3 0x2b72215c5150855) (w 0x174c57a47f589c6 0x1d5e03587569033 0x2eaa41cc5151725 0x13843e9485b885a))))))) (q (q (q (q (q (q (w 0x103c01a8bd68fa7 0x13fc284841490bf 0x163c104859e89ff 0x218e5b28a848413) (w 0xc7437a86d70b21 0x25bc3488279052e 0x1cac3e3870f0d0e 0x1d1c55b89830ea6)) (q (w 0xb4c08f80cd12e6 0x336002849500c6 0x9e414b831d0de9 0x1c3c343896f0d22) (w 0x1d1c55b89830f8e 0x1ac41e68125096e 0x1403186cd0d9e 0x9e418e8bb48b23))) (q (q (w 0x1f1c387868712de 0x143a38ab71306 0x1a1c13c86f48d9f 0x1e5c3e087b10e1a) (w 0xbbc18e83650ea6 0x5d43974867800a 0x1c3c16b841501da 0x1f043e389830ea6)) (q (w 0xf2c1cb88670d2a 0x1aec36784b3078e 0x49408d86b7000e 0x5d6002859100c6) (w 0xd9412d87870c35 0x1a1c4b78279063a 0x2adc4c187c70e1e 0x3340ba89730e8e)))) (q (q (q (w 0xe941d184cb092a 0x1e5a066c005073e 0x47c17786bb072e 0x12d44b783cd0796) (w 0x18c4bf89930966 0x3342514175800a 0x5d43d887390d16 0x125426583a3074a)) (q (w 0x9e437c8792819b 0xf1c1e5831d06ca 0x1a4438686870d16 0x264c3dc84b312de) (w 0x128439c8a3b12fe 0x1424a84cb019a 0x5d655584a0819b 0x167a16bc0050759))) (q (q (w 0x294439287770476 0x125456287390e7e 0x235a1cbc58f0996 0xf2c2d943ad813a) (w 0x138c5258c188b23 0x117c51b45b38cae 0x15f2367c4c50986 0x43229fc6750a7e)) (q (w 0x12da386c0110012 0x1414250470f8796 0x1435d82d7082a 0x14543a084a085af) (w 0x3b2397c983139a 0x1ac600286b10d9a 0x5223a0c1010ef5 0x53a3bdc12901e6))))) (q (q (q (q (w 0x11d429f486783e2 0xd9c534486f8a26 0x2d62439c1230aae 0x1e7a43bc55706ce) (w 0x21fe095887b824e 0x220e3e781c3102d 0x220c0db81bb0f99 0x3c00c87ac8f9b)) (q (w 0x161a441c7eb002a 0x26ec4b941ff83fe 0x221e28584c90ae6 0x46c08f81250d61) (w 0x122429785889113 0xa9414388cc8b13 0x6a44fe81870312 0x12c02784c0830f))) (q (q (w 0x10c02384c0911f 0x224e1ee8b128087 0x233604e856b0ff1 0x23ee2bd842d0aed) (w 0x27a483c0051611 0x1436b409f800a 0xd4600283508daf 0x1ada35dc0050d75)) (q (w 0x1400346b7800a 0x1bde00286f6800f 0x1be2050c0050141 0x1437a46f9800a) (w 0x96e002825a8deb 0x2e52434c00510d1 0x14509499b800a 0x36600280d8933b)))) (q (q (q (w 0x1ea2088c0050221 0x3ec5184005800a 0x1c37b47a981e2 0x246c23a87ee9377) (w 0x277631a864893b7 0x5324f4c0790299 0x1aec20a49eb80ce 0x27f619d8b1a93ef)) (q (w 0xae129802b049d 0x24a2509c4d70965 0x1632513c4ef09ca 0x80c5694a2983e2) (w 0x2712525c5c5146f 0x10e097888f0086 0x27162aa83c71425 0x284e11883e70b8d))) (q (q (w 0x18ba526c0cb0d61 0x138c48e42938526 0x27da534c825121a 0xd40a74a79873e) (w 0x12ba01ac3bd005a 0x256a542c3b90206 0x11c1f44aa985f6 0x2b6c38c83d487d3)) (q (w 0x3f4122883287ab 0x4b41b94aab81ae 0x173c4f388ac9563 0x279e13582670bae) (w 0x2aae0828aab124d 0x332559c3051159 0x231a066c6790a8e 0x33c0a74ad385f6)))))) (q (q (q (q (w 0xbdc4564add829a 0x25bc2a986d695e7 0x143429f4af58d26 0x2c260e4853e9603) (w 0x2b740a6812f0e21 0x154625385509627 0x256c5798665118d 0x197c4af4ab39566)) (q (w 0x2c6e081886695e7 0x256a590c2c71565 0x2e7448b4b3d860e 0x2d0e335895e967f) (w 0x5125afc49d0ea5 0x47c25a4b6581f6 0x3cc080871096d7 0x2e1e04e87f896ff))) (q (q (w 0x2c625c6c1db10a9 0x52a58fc327163e 0x237a5c9c12901ea 0x256c5908b958602) (w 0x199417a88c69757 0x2eac5908bb591be 0x2eae180895a9643 0x51c07d80f10735)) (q (w 0x19bc4a54bcd83c6 0x2f86011820e97ab 0x9d613a82790b39 0x10425f2c12d0289) (w 0xbf446f4be780f6 0x8261d1820897e3 0x2bca38bc3cb0e2d 0xbf44564bf38a16)))) (q (q (q (w 0x2fe609684c097ef 0x1c5a22bc04f08ad 0x15da38bc97f14a2 0xe5a602c50b0992) (w 0x1a6c33b43978bb2 0x2ed65fd8bb4981b 0x2c4a607c5010dad 0x1dec3a0871100c2)) (q (w 0xd14419474183da 0x259432b85909627 0x2a6c3e18a990efe 0xc0c40845918a8e) (w 0x30462f48bb492cb 0x2fcc1048b0f0d15 0x198c3328927118e 0x2cec60889530b9a))) (q (w 0xc9c2fa894b115a 0x192c24981ed071a 0x107421186110c26 0x19e43548b210bfa) (w 0x2ed42ff8b871282 0x17fc456896515e6 0x209976a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32039854985043497655459884),(3,1823994134176776196),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,515044718053547161499015979150),(20,792726454291046533),(21,1044931881915957381),(26,7822338331541218001049),(32,549708549720457967030062203028),(33,8191322753158112985223),(47,812120101089506725772310945817),(49,67),(50,62871559003799854343397511),(56,9445872482560035332256),(71,7563957791726800871560),(72,66497856833787026402869381),(73,1044958822098567304),(78,1843241),(79,38365811920806453636391324482660539411576364630033),(80,3189150858733424164177580376726053472253952017),(85,905311496300576903),(90,74959230550250231008239689),(91,1720443783642538049),(95,1139534415481462938),(102,4612122918174616887369),(108,168797668150216573936684183442075429158916),(136,1787965337627713540),(139,999917328266420359),(168,1878068121400131637),(178,837758051981418645),(179,8560226109437932544153),(181,8781695141207319584934),(182,968373436022988947),(186,2109598406346506581414622848909320),(191,8302039248048467902494),(195,318541185977412686956187226029941211709588),(197,66497856896837421320347788),(202,77379812613877415105822880),(203,1035946125218201747),(204,210015110283329),(205,9150539889658148102169),(247,1153045214564393105),(251,222108194734179),(252,761196308224704645),(253,8707908163811694420101),(254,12986944727638820446288),(255,1153045214430617760),(259,2535603289261842429467073706270749),(260,16712032449),(262,87971199090823),(263,10773132750418941878276),(270,17181909161),(271,1026915284316102788),(272,1026919682631049348),(281,2535541389237231524984684995149846),(282,126455515504774),(284,136351522684969),(285,487338849888236706186831970438570788069413),(286,62870636594538024132477063),(287,4612077878328575647773),(289,13208364209916567396390),(290,37783396443445195127889940),(301,1751958533056086060),(314,13134550210374361653293),(317,1026918033095172228),(319,633901471222454571343560704204),(328,210014908588079),(329,1648378493358686257),(336,113260906021007),(341,77379886400857008009109649),(363,254429624190180850772069485349912856758289860076290052),(364,126035018141776923609833493),(367,1121527164670107745),(371,117658348609669),(397,240188780772721991280060792854),(399,126035017979635242799349786),(411,117268165960611931365933084),(413,8633945525139679756445),(415,8633927506343123763357),(416,9335106447525834768546),(423,1711436584052219964),(424,262468981064678267941168398340),(428,16711950505),(437,8633945526239057166495),(438,15975623494759893843988),(439,12886466718),(440,4464580490782332067860),(443,4612122915425703477313),(447,16711688361),(455,1013396238090027156),(459,255046176864326375480163336233),(460,887298196832829572),(461,896305396087570564),(470,105559559241769),(471,11953940565911115702276),(474,579414275993122874328551252121),(478,954875284611965060),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(489,1040449724912705683),(490,2150187984958800258232302042628102),(491,12027736550504854511622),(496,7121204408210355830919),(498,999917328669073543),(500,963883583378350217),(501,1035941177416278150),(502,1035945575865442438),(508,2109625641027444646753116438708246),(514,720663361822457991),(522,15053020595190753755202),(524,923326993851793540),(527,932334193106534532),(530,986377388634980484),(531,119860593524899),(533,309516445619338753120351690829),(537,812121612837113087063264665670),(539,107598235323386772811522116),(542,9445872500153832145056),(555,14429773959),(560,131407076188334),(562,8560226109437798326425),(563,16711983329),(579,13023815695588877959188),(595,14899929223),(605,108312164221061),(620,9335065933273747693721),(633,126941712488478997090025498),(639,123314344747336099095494722),(641,12986944727089064181789),(653,1008928925903593630),(664,16980582601),(668,1135030266232471708),(671,36573843403009611417649184),(680,1035949974515990728),(693,905316444572688534),(708,9445746397714998100125),(712,37782990615084370416558153),(714,71637415128354257066598598),(720,240188780772721991280061104160),(729,36573843412016810471006228),(733,9445795942258902958247),(734,7416352313389977116820),(735,102762273731957281458987028),(740,4219251281450241898250381701554310),(741,815235655193903188),(759,8633945523490613698722),(765,127005338443912),(781,1639370194458083372),(782,1639378441399271468),(786,1135037413527748780),(791,1648378493358686254),(794,131407076245678),(795,8486515702033475092617),(800,210564866080828),(801,123709487833241),(812,16644571177),(814,125359158239381),(830,1711436584052031547),(838,563001636642340924),(839,1139540462862344349),(846,1157562001754161216),(847,1013397337601654920),(856,163423802254450952530827460612),(857,1540284404713824326),(858,3547457),(859,1787965337157812228),(860,14352044320389790793794),(861,1842008532686258180),(862,8412616123095850721344),(863,15384998937023700566036),(864,8412616116498780954676),(865,93394131665628081068408852),(866,3547445),(867,117658348167263),(868,1067447680156934276),(869,3547409),(871,1008924524635447446),(872,3350805),(873,1866199586675050474065357273464840),(874,3547417),(875,33551491928950896100589612),(876,127008962560166),(877,3514653),(878,3547421),(879,3383583),(880,1153045214095073440),(881,812120101089506725772176728081),(882,3547423),(883,3350817),(885,3219749),(886,3252517),(888,3350821),(889,14499618272979467206722),(890,1783483730447679532),(891,1819512527466643500),(892,1842030525603495980),(894,3579082729299831734292),(896,1026930671908069381),(898,4612122919272450531357),(899,9445746396066401747101),(900,66497856797758229383905413),(901,8633945525140149616802),(902,954862087519248519),(903,103366958002694580072947734),(904,129202415255684),(905,13208413748962578186278),(906,3252549),(907,1022569908321500267456127115302),(908,3252551),(910,3252585),(913,309511609399492882404789633044),(914,3481929),(915,13208332683068834390054),(916,14942340130748496445506),(917,126035018123768025208995866),(918,87421443252359),(919,126035128930331057606770765),(920,13208413752811003355174),(921,15385147562958430838861),(922,262470492148165809933201719312),(925,14130629347210840129558),(926,37782695435645196773670965),(928,8670938094678393954449),(930,116561118134325),(932,106389051217826615441072201),(934,136904768757953),(936,197370525368382),(937,1878068121400131634),(938,309514329740854972839673200669),(939,8523422693281852891271),(940,210013029646395),(941,80273342496875),(946,7674606730971398152334),(947,756685010740740136),(949,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(953,1032474637598514425730978979908),(954,3449189),(955,3481957),(956,563003285574426677),(957,968373436425642131),(959,3449191),(960,3481959),(962,864771401797632064),(967,1134987379439861884),(969,1837529677708247086),(970,87971199107205),(971,1860053722890649650),(972,963850593599782998),(973,1035908187637710950),(974,684627416702812184),(975,1008886589873487968),(978,4612231011163079114812),(979,810728206269186100),(980,9150292209824074612856),(982,657604719426961424),(983,3579060210201176481821),(985,126035128795223068785541180),(986,4464575988282216226838),(990,1040455222470844551),(991,1117012568181407864),(998,711654512695975969),(1000,106389051208817216156074001),(1001,3579051200253008257049),(1002,12617996332616766791711),(1005,37782916796577929780437024),(1006,17115859209289541455071325853751853129),(1018,54708505568571483967103049),(1020,1376296),(1023,9334917296341484306460),(1024,1013420430365892744),(1036,1612349146651205673),(1037,869298644079370268),(1038,5903665252851260727429),(1041,1044931332160127112),(1042,954873080286224471),(1052,126035128849273411341033549),(1054,106390084249006641368006681),(1057,37782990583554224618643488),(1058,711649014467035166),(1069,126034354072504369630814285),(1071,70126110207819738898407560),(1073,1035937876733272169),(1075,1013416029299310728),(1076,8052963392049588138169152433209348),(1077,126035128817741066922393660),(1078,8412616104406569263134),(1079,2535600813381616239707491724926993),(1081,1720563080050171935),(1083,4612231011162810671135),(1085,67705712652168438530211936),(1087,8264857501485405077600),(1089,981897982155816976),(1091,37782510954693660796125206),(1092,26296571781038489540403204),(1094,8412670170691841892436),(1095,122060220457095),(1097,1040455223679312073),(1100,102762421323924269040902169),(1101,981897982155882520),(1102,12618117933655130808342),(1106,103366958029716727928528918),(1108,118207567437959),(1115,563016479713959967),(1126,1013420427815624854),(1127,810733703222796349),(1138,1711436584387518493),(1139,8412616116501197168692),(1140,14020088513049064284205),(1141,9298185943824139755625),(1142,106389051217824415410806801),(1143,7047444454062500708488),(1144,1860055371419754527),(1145,564567155771003225575670390932),(1146,255046176938117856474140295190),(1147,36875816589985437895344160),(1148,309521885637935051962109394973),(1149,12986944728738331992096),(1151,2109610786955935926285395390889992),(1152,59157542297214160414181783057531052100),(1154,633896030576466281221019943071),(1155,2150128559605231334346751075393563),(1156,8458230324885248585012813404741700),(1201,954873080286290009),(1203,8265105220903373578304),(1204,1008923978503233625),(1205,99517413433477),(1206,846776247090651269),(1207,210015110283326),(1208,210015110283295),(1209,12617996333166656921622),(1210,3579082729849721454623),(1211,940937193163728710173769506884),(1212,210013029818430),(1213,1616840099679748127),(1214,3416421),(1215,3383639),(1216,210015110307871),(1217,3416445),(1218,1589839396126556220),(1219,309521886043776935682948923424),(1220,309521885785522518650746675232),(1221,131401304367238),(1222,12617996333166656643094),(1223,579414276066963901515499298961),(1224,107598235323386772274618404),(1225,3383679),(1226,3137917),(1227,4612100397426023039007),(1228,1535796200598241372),(1229,56494340006368608151984496294695583748),(1230,262470492037476332793191841836),(1231,1013428127551529110),(1232,1067452076055625780),(1233,136351589564536),(1234,12147720312),(1235,869282149525799048),(1236,13208364209916567396422),(1237,210564597743704),(1238,4464580488033418338326),(1239,2810197),(1240,9150310206077084893214),(1241,1866130252360779871084523250941964),(1242,274854729019115366590001463342),(1243,869283249036984350),(1244,5645379301272462032926),(1245,262463237744553761983627837444),(1246,194072191680574),(1247,12654862798066708676628),(1248,8781713156156255969456),(1249,15237560095721581633618),(1250,12618117929806504517705),(1251,2941271),(1252,140754200109225),(1253,13134550210373355077668),(1254,3416405),(1255,2892117),(1256,115465033841591145481297942),(1257,3514721),(1258,127008023060630),(1259,210015110414430),(1260,3449173),(1261,9298059812248247607377),(1262,71335183682455599869984942),(1263,240188176162224716727684694036),(1264,103064505213886385210654752),(1265,9445795942809799827632),(1266,210015110414398),(1267,8670784956893873643623),(1268,761196308224721041),(1269,761196308224721031),(1270,7121168378863580069916),(1271,9445602264933595340953),(1272,689132662241525788),(1273,5940558740998611959838),(1274,12986944727638753280032),(1275,262470492037476332790507159556),(1276,990909029768831124),(1277,1153027620096778400),(1278,633896030576466281221154160797),(1279,1153045214430568608),(1280,299612925157463743932972400669),(1281,7379386762146062336052),(1282,16711122996),(1283,9150274193224595308596),(1284,139104864895060),(1285,16979525716),(1286,12544457057050414456900),(1287,139100301197364),(1288,16979230772),(1289,1044962121572753543),(1290,16979525684),(1291,136902620020788),(1292,109959216431156),(1293,1153027620231151785),(1294,7933005284632488460420),(1295,846776247359185044),(1296,7822230220958086635652),(1297,8560185559446818193543),(1298,12148039800),(1299,1117009261793714201),(1300,9445746396615688069273),(1301,37782510954696409239257119),(1302,1044947826982305928),(1303,846776246755074181),(1304,1116972980930379896),(1305,12581165904211053658180),(1306,118210990170247),(1307,8634116660276118233255),(1308,968361891083649159),(1309,3514709),(1310,9297843613625530097688),(1311,6641553030194527731764),(1312,7895931627206777421888),(1313,1044941227764777096),(1314,725165861937872926),(1315,127554691555464),(1316,3449209),(1317,589330189420618157237992784041),(1318,163423802254450953630540414980),(1319,1013428126947205270),(1320,3383655),(1321,210013231210558),(1322,210013029646387),(1323,9445872507302470000816),(1324,12618117933655130808351),(1325,1040442026653720711),(1326,8781695137908314874032),(1327,9445804950007913750725),(1328,77379886544987041975279776),(1329,9445746381771072995481),(1330,8560158544446727987336),(1331,1153027620230996128),(1332,963886881912594521),(1333,1013430327111630998),(1334,869294244422164616),(1335,689133764974657566),(1336,1044941227764793480),(1337,905329639316308104),(1338,9445872482559699689625),(1339,4464580491881843695638),(1340,17614096571487847391846150224063021060),(1341,208915598639164),(1342,117659019165749),(1343,117660629778485),(1344,959366237170901128),(1345,208915598770236),(1346,990909029500002437),(1347,7822320306140880773172),(1348,227057540538399),(1349,905316444572688532),(1350,7084252354570109820981),(1351,869298093920936096),(1352,9335106449725394895010),(1353,7221379650771543236786418746949652),(1354,12618009843965539008582),(1355,720662262310830213),(1356,3449175),(1357,1720443784515035223),(1358,3449161),(1359,8633945523490613641361),(1360,2109610787560398836092710112460808),(1361,1878069772278267964),(1362,102762421346446116274118676),(1363,309521885637926044763861516320),(1364,16644923445),(1365,581886528002841082799942598743),(1366,8560081976655388745861),(1367,1153045214564786336),(1368,7932960241490194538647),(1369,1925288),(1370,4612122918174683955231),(1371,3514711),(1372,136901277941812),(1373,208915598770268),(1374,102762273731957281459183645),(1375,309521885637935054162676383776),(1376,3514697),(1377,77379886400854259230040221),(1378,102762421323925919114084425),(1379,3547447),(1380,633901471222454571343560442028),(1381,810733700538114069),(1382,12987449133546133454880),(1383,3121493),(1384,940937193163656650380506791956),(1385,15772057721),(1386,309521886043754414385807376404),(1387,309521885453440587979123294228),(1388,37783433260371048564957213),(1389,14610298737421724516418),(1390,87971199082632),(1391,869298093987987519),(1392,240186967125702113058630115348),(1393,12886376473),(1394,66497856775238581375606917),(1395,102762273731957281459380292),(1396,106389936675054051691593757),(1397,106389051217826615440678937),(1398,1866199586675566982899421140910088),(1399,29319845722928921512034336),(1400,240188780625143531241661005846),(1402,63473172402018691619650015179443634207),(1403,633896029395861152452834492561),(1404,66499000599473590939918484),(1405,1157563659410440245),(1406,1157563659410440256),(1407,102763306745121808962527252),(1408,299612925157436720685605191709),(1409,309521885305853122939820679188),(1410,37782178872765186920652820),(1411,102763306749625409193877529),(1412,299612925157454736733382058001),(1413,1013420430366113928),(1414,77379886400860856299815071),(1416,123709488226502),(1417,1058452027989205020),(1418,28413151358217949831938068),(1419,102763306749625409194074141),(1420,869298644079460476),(1421,8301994206003068993669),(1422,968361341395042451),(1423,114855074157882070536986653),(1424,1925297),(1425,91819959591047),(1426,31133234447846165530722324),(1427,17181909223),(1428,210015110225951),(1429,9445872500153832251552),(1430,16712007905),(1431,1153027620231045280),(1432,1135011022027219100),(1433,1135024764445753439),(1434,905311496569036933),(1435,12581242475300793319484),(1436,309517654471344368206515503124),(1438,16644923417),(1439,8781708652557031366728),(1440,9445746393866908729503),(1441,15772065916),(1442,968373436358566035),(1443,2535603290470878943056945564057636),(1444,16711999713),(1445,846776246755106969),(1446,9445602264932722991264),(1447,37782510954696409776373792),(1448,761196308493181061),(1449,37783396443445744883957789),(1450,37783396443445195128143901),(1451,562998337772101663),(1452,4612231011163213332542),(1453,103366240837765),(1454,103366958029716727928602697),(1455,15385134050510213890067),(1456,16644472873),(1457,1116972980930379817),(1458,5903665252851260653701),(1459,136353669611561),(1460,56497220306621171344277607955120693330),(1461,12617996333166656897043),(1462,180877783793752),(1463,228706606759998),(1464,1134993975838171159),(1465,1153027619627049120),(1466,9298185943824139460677),(1467,12544222869320035377220),(1468,16711950537),(1469,887303695062114436),(1470,12986944727089064615968),(1471,1058445428503257222),(1472,210014103674911),(1473,9150589481488032718968),(1474,62871559003799854209179781),(1475,1843368),(1476,1711436584052023325),(1477,9150553421901131186296),(1478,1058452026109927454),(1479,37480722203628425615786028),(1480,127008492937417),(1481,968391028141875336),(1482,15772156025),(1483,869298644079050780),(1484,13134568226422474448964),(1485,12147720276),(1486,1071984270166909129),(1487,8560194582591139094664),(1488,812120101421584151194838286344),(1489,108312969494662),(1490,12986944727638819995679),(1491,113945095817803035383988232),(1492,6973432276343065378904),(1493,16644923457),(1494,1783486482179801134),(1495,1603340298196131908),(1496,579421832775745762476176982148),(1497,7674638256168252850309),(1498,16712032488),(1499,8560329699926614810760),(1500,1040449725382860936),(1501,114852565098905084663398469),(1502,1134993975838253151),(1503,37782510954696409776357408),(1504,37782510945687009619083295),(1505,14942340134597927993410),(1506,14610298741271156064322),(1507,106389051190801168647585809),(1508,1053948428160475298),(1509,7822068058931142991945),(1510,492749102924242514252317917318),(1511,869294244891959444),(1512,77379074744117759553290256),(1513,8560226111637156855941),(1514,15772065892),(1515,70126110207819738898301060),(1516,1044949476249747589),(1517,240188780772721990180549165076),(1518,7674750867053080666247),(1519,36876296218843253006073888),(1520,10773132750418941878293),(1521,107599010100150317097787465),(1522,7932820615056929751176),(1523,8560226109437932413073),(1524,10773389459995748507652),(1525,102762421323925919113617413),(1526,194071923327064),(1527,36573843403010711197777952),(1528,15772155945),(1530,13909281932424078098464),(1531,15771959361),(1532,999917328065093785),(1533,16712007873),(1534,16711753921),(1535,9445746397715132653728),(1536,9445746389468392456351),(1537,549707643026093256057979797638),(1538,106390084249006641502658592),(1539,12544222866020157857817),(1540,1693419987257720905),(1541,905323041642455173),(1542,16980582632),(1543,2535576054278599099717986134999084),(1548,1693419987324805193),(1550,1071984270166843593),(1551,240188176162233725023968010262),(1552,29319845722928921511714845),(1554,1153045214564942025),(1559,106389051217826615440973855),(1560,1711436584052072477),(1562,1031427680908943508),(1568,1013416029299327124),(1570,869282149525799060),(1572,9445872482559229927577),(1574,905316444102901908),(1576,6235715653377287422097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677564,get4 s2677564 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677564 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25965da85ff1159 0x8264b2820917e1 0x2b124b2c0ff0291 0x2bce3438acf959e) (w 0x1292587c0610299 0x82459e4b3b8746 0x2ed62a68854967b 0x20425f8c5f9170d)) (q (w 0x142c3fa4811967a 0x167c5f4859a967b 0x152c314869097d3 0x14ac2b0858497e7) (w 0x1e1e12d87869823 0xeae10583ab0b3d 0x44e08981190d75 0xfd208cc51315d5))) (q (q (w 0x125439743a18742 0x824555895a8e5f 0x31044084aab9022 0xb42574aeb9556) (w 0x5340338b7e9827 0x256a60ac8110292 0x219a5cac209172a 0x4ac3888c1780e6)) (q (w 0x2ca442a8aeb024e 0x135c33a87a11326 0x7c45558a8b122e 0x2d0c104895b1022) (w 0x2dfc0fc87109557 0x24d460a877b025e 0x20445ca81f11556 0x8244ad8ad3170e)))) (q (q (q (w 0x11ac0ba4aab9282 0x256c2ed8bd482eb 0x184c4e04aeb8412 0x17344a08b210c22) (w 0x2aac57589171556 0x27061048aa89283 0x25064a08aa9918e 0x257a555c0fd0291)) (q (w 0x19c44934c1b8d46 0x8244ad82ed14ee 0x522611c9410a8e 0x2d645a14c27821e) (w 0x134c4e088c71846 0x25042a3820912b6 0x27060398b64918f 0xa5614a82970b69))) (q (q (w 0xef25a1c1030295 0x2c4c1c2402d805a 0x250459081af0386 0x192c2858c1a9627) (w 0x15ec2358671124e 0x18443098b130aee 0x1faa325c9411642 0x1eac4e9864b0e82)) (q (w 0x19c449384df0cea 0x24d44a0820912b6 0x192e4088b95118e 0x6bc0f28ae91065) (w 0x2504408820912b6 0x2ac43388927182a 0x137c33a87ab13a6 0x192c5598671124e))))) (q (q (q (q (w 0x8244ad826b04ce 0x231c49a89411022 0x8244ad8ad3172a 0x192e1048baa84d7) (w 0x272a3a0c1e512c9 0x2ed44a047eb8746 0x130c49a483384d6 0x9ae1358541118e)) (q (w 0x24d4135812d1065 0x245a135c811118e 0x204457580fd189a 0x115416b483384d6) (w 0x2a6c0658025007e 0x264c25084a3152a 0x1d744e6872f12fe 0x151c2b988870ebe))) (q (q (w 0x1a8c4af86790a16 0x1784324864708d6 0x184430386130bba 0x9ac2e68b2111fa) (w 0x8244ad894109be 0x22dc5c642d7892a 0x1a8c5bf895f0292 0x173c4a9864714b6)) (q (w 0x184c5758bd5122e 0x8244ad8b210c22 0xb5c456826b0b9a 0x192c46f8811126a) (w 0x124c32446079552 0x254a463c07900fe 0x184c2eb85e1167e 0x9ac2e6820912b6)))) (q (q (q (w 0x22b44198aa891fb 0x1c3411a483391fa 0x94c12a895313ce 0x184c03f8b9d189a) (w 0x8244ad8b2104ce 0x23f4456826b0b9a 0x2bac56949539022 0x181c4198953122e)) (q (w 0x8244ad849f04d6 0x2fdc16b88de8c0f 0x221c4af42d7915a 0x215423586a30a92) (w 0x1c4409386490c8e 0x25043088613042a 0x94c0258255021e 0xb5c408864b11be))) (q (q (w 0x181c13585cd1642 0x231c104895b15a6 0x108c20e861305ae 0x15bc4088b210c22) (w 0xb5e13585cd1282 0x2e744a585db122d 0xac12a82350432 0x4a4456871100e6)) (q (w 0xb5c49a88fd025e 0x2c8413386130c0e 0x1734408820912b6 0x19c4569426784d6) (w 0x8244ad8267124e 0x99e01f8a4c8413 0x1282135c1250d75 0x275a16bc3a9086e)))))) (q (q (q (q (q (w 0x10762aa84b308aa 0x1fe2211c3470ffd 0xd6c34944378632 0x19e439784148c0f) (w 0x1022308c54f0aaa 0x23ca309c5eb091a 0x27da325c0fd068a 0x192a388c3a5078e)) (q (w 0x145c4fb464b83ca 0x1052283c0e70a0e 0x2aec4ae4517873e 0xd843ac47ff8c12) (w 0x1a0418e86948eb3 0xf2c39481f69023 0x145c25041f7878e 0x12cc01282668a2f))) (q (q (w 0x1e844e6897f0942 0x125433a8a770f46 0x1c42133c063099a 0x205a388c39f079a) (w 0x1a8445f483383ba 0x141e06e850690ab 0x2982136c20904d9 0x8241b548878412)) (q (w 0x22b61048ac286d7 0xcfa463c2091591 0x824385433f8412 0xcee104833a8e17) (w 0x2c3213fc20904fd 0x82448248df8412 0x23f61048a9091e7 0x2bda1a0c2090681)))) (q (q (q (w 0x82400749058412 0x245e1048a9e801f 0x6200ac2090029 0x82415540198412) (w 0x249e1048bc88557 0x263a49ac2091761 0x8242f749418412 0x61e10481868bdf)) (q (w 0x27f21dac2090769 0x824525494b8412 0x8261048a3692a7 0x1fca4adc1270f1d) (w 0x25764db880903c2 0x257e0f281f11059 0x1e9a4b2c50b06e1 0x96c19b498f801e))) (q (q (w 0x272e0798784866f 0x3c00c80150f35 0xd140f589fa8f37 0x27f64e68ac493cf) (w 0x1ab41638b7311e5 0x26be4d7870e946f 0x292e03f86010125 0x644c7c015131d)) (q (w 0x2206337888094c3 0x17e410986230b49 0x85c0ca870a9523 0xe740298174953f) (w 0x5d654882550c9e 0x2aa61de807304a9 0x2ac61b585ef0709 0x27b2559c5ef0715))))) (q (q (q (q (w 0x84c12a49ed83b6 0x79c5454ac3876a 0x2b4e03f88009593 0x2a2a1e6c3cd096d) (w 0x163c2cf4aeb83ba 0x1fc407487fa95ef 0x4941e64acb9596 0x2914419882c824b)) (q (w 0x20ce03c814e879b 0x246a522c60113c5 0x1af2586c8b11516 0x34c0c44b138cde) (w 0x2cfe05280bc9643 0x2dfe07880fb0f3d 0x2e364f681d11081 0x30125cac56b11a1))) (q (q (w 0x5225d5c4cd17da 0x35c4e98577035e 0x133433a83710f56 0x2ed6300840e9763) (w 0x2ec653b810f1761 0x2f264108b8d1555 0x1425eac1d11555 0x1282028c22d0152)) (q (w 0x12543d189cd1626 0x61a054c3ef099a 0x19ec3954bf782b2 0x1e433787e68e57) (w 0x19c0ac87a68fcf 0x21840a2818700e6 0x211c562884e830f 0x306e3378b74982b)))) (q (q (q (w 0x308e24686010c99 0x1052614c3050ff1 0x2df447d8113089a 0x151c09d80e30af6) (w 0x5dc3d241138726 0x13342858bab04ce 0x19ac40a413b8a8e 0x44c3fd813b04cf)) (q (w 0x1eac4e9854714ee 0x19d43d0897f152a 0x1fea089c4cd092a 0x44c4b2830704ce) (w 0x1fcc4ae8a368227 0xc1c09dc8090fee 0x99e2ab81131852 0x99c226c3070ff9))) (q (q (w 0x23ee0ad8ab084cf 0xc1c3fd49658312 0x25a133c267152b 0x6141c28449058a) (w 0x25e47d836b12ca 0x4ea038c6a500e1 0x1e844bf830714b2 0x26b209dc4cd0cea)) (q (w 0x44c09d48fb8246 0xf52089cc2904ce 0xbbc38887970b5e 0xe4401f8455023e) (w 0x264c25284b30d22 0x145428289cd12fe 0xdc453b87a30f42 0x125433c8b590cea))))))) (q (q (q (q (q (q (w 0x44c226411f899a 0x21fc4264113952a 0x26dc51b413b8292 0xbbe35689e684cf) (w 0x99c60a8519102e 0x30d410a813b1516 0x27344db849505d2 0x99e26686750f46)) (q (w 0x2d5440b8a371059 0x26dc1338327068a 0x206a133c5470aae 0x80413182e9163e) (w 0x19d43d1898304ce 0x28dc5994267899a 0x80410a813b00e2 0x155c4db84b105d2))) (q (q (w 0x145a09dc2670a8e 0x25fc09285070d76 0x19d43d187a1139a 0x2e5c58680e701ba) (w 0x35c133813b068e 0x18c18284cd092a 0x155c4db85550a9e 0x4ac4dc43718a8e)) (q (w 0x6c40b844d80ce 0x99c07e80f30202 0xdc42ab8547048a 0x273460d84a484cf) (w 0xd1c54586750f46 0x26dc26684950276 0x99c1b885470aae 0x2134226879e8277)))) (q (q (q (w 0x40407985470aae 0x11343c743718276 0x26dc25880711666 0x3cc13385470aae) (w 0x30a41b8813b0202 0x8242e1413b8226 0x1a4c2f6815b0c4e 0x208400288db0312)) (q (w 0x13f428c86190b1e 0x1af456285a30b3e 0x30d4102821111b2 0x234433c806305d2) (w 0x19c095814482b7 0xdc60938bf684cf 0x99c1b881f90f09 0x2d543d2882109fa))) (q (q (w 0x1254545815b064e 0x21942aa854f0a82 0x273446b884103ba 0x19e43d1872f12fa) (w 0x133433a87a11326 0x20820adc5470aae 0x56c06b80fd048a 0xdc633588e282b7)) (q (w 0x44c614813b02b6 0x207c04889648277 0x7dc56284fd0a32 0x7435d82d30ea6) (w 0x43c09384b70f4e 0x2734133886100c6 0x24624a84cd024a 0x39c27e8187103d))))) (q (q (q (q (w 0x1adc1d284a50942 0x51403987a70192 0x133424a81250122 0x2464e6826700c6) (w 0xd2415786ad11e5 0xc9c5aa881f0676 0x1cbc4bf8adb0122 0x19d43d187a10c22)) (q (w 0x150403184cd0cf2 0x22cc43085550a9e 0x2a2c45c8557107e 0x44c51f8c29117e) (w 0xdaa048c13b0a8e 0x4964f7838d0572 0xcf40adc5ef11e5 0x61e35281250696))) (q (q (w 0x3ec078844d0f4d 0x24406b8245103e 0x22cc41f81871196 0x4ec43088bf147e) (w 0x44c61485470aae 0x27b44bf8a588123 0x2ec433a850d0f42 0x23ec4db413b899a)) (q (w 0x48c53b413b8276 0x24409d811283ef 0x4044f5801a8277 0x43c555814901e6) (w 0x9165d88a770a1a 0x4ec226cc2714ed 0x532283c1130122 0x1e7c0338a77021e)))) (q (q (q (w 0x27ac3c74245848a 0x9140388a77021e 0x35c0798101023e 0x44c614813b0a0e) (w 0x48c5e4413b8122 0x2ec453b850d021e 0x7dc420424591ae 0x2ec20fbc24503ba)) (q (w 0x7dc08942458a1a 0x18ba0fbc13b0122 0x1ca41e582970f22 0x141425989c513ae) (w 0x2a4397897f1326 0x2d6433a87a30f42 0x18c26684950cf2 0x44c0488a8b11a2))) (q (q (w 0xdc409d81f71852 0xfbc58940a98276 0x43c4e68b95094a 0x125433a8a770f46) (w 0x7dc05480d7099a 0x2440898c290276 0x794122881e8153 0x113409dc8b3147e)) (q (w 0x7de05481130122 0x93412985f90441 0x26842fc864686e3 0x27ac3d3444d9182) (w 0x207c08780fb01e2 0x4ec45f824514ee 0x2440fb8c290226 0x23ec41f42458152)))))) (q (q (q (q (q (w 0x47c4658245030e 0x22cc09d81f701ae 0x44c04880a910c2 0xe9453c40919852) (w 0x44e03f869e8153 0x298208fc3170ff5 0x24209dc55d0ac6 0xb1c45640918602)) (q (w 0xc4c3ce41f78d5a 0xe9656988d0848b 0x202a283ca4b11a1 0x10b41fa45158cce) (w 0x24617d8090885b 0x237428bc1e1146d 0x214c2a3835b127e 0x264c43986910d26))) (q (q (w 0x222c33a87a112fe 0x22ac266860b0c1e 0x24446283050122 0x158e07e8ac88aab) (w 0x125430781510f45 0x133433a85550c1a 0xccc59b40918122 0x1c9a2aacb170a32)) (q (w 0x204a2d7c70f138e 0xcda306c83501c2 0x183e14b833784f2 0x275c3458687063a) (w 0x184633c850b12de 0x1a7e33c832f1605 0x88c11785af12a9 0x1cc19f82b1049a)))) (q (q (q (w 0x4ac518821512da 0x16be0878891024e 0x16bc35dc2ff1025 0x14645678a7a8b5f) (w 0x16bc41a4711865e 0x215c24a89190e22 0x1aea2d7c09116ae 0x1cbe2d780910ac6)) (q (w 0x1a7c06b8aeb0c19 0x12542d7872f106a 0x16be0488b5710ae 0x1cbe093812b1461) (w 0x1a2c0cc81770c21 0x1d1c55b89830f8e 0x142c58a89730636 0x184633c84950a8e))) (q (q (w 0xd144b68a1f012d 0x23844d88a36812f 0x43c30889430b5e 0x2445ab88571122) (w 0x1e4631985c28b5f 0x28c440dc15901a9 0x3f4133814500e6 0x21fe29087be90e7)) (q (w 0x215c0eb88730d75 0x204a35dc09116ae 0x250c308811b17aa 0x2445ab88570d76) (w 0x313448c46bb8b5e 0x1a7c38880d70c1a 0x24424a86bb106a 0xbbc4a146bb8b5e))))) (q (q (q (q (w 0x3f4409811b0c22 0x215c44881d5012e 0x24435d88e116ae 0x21ce44885168e23) (w 0x25bc58f82c715bd 0xf144c987b900a2 0x1bf451887391476 0x35c079810116d2)) (q (w 0x204c0ed807f0292 0x1844066811b1232 0x146443989430a8e 0x1aec4708711106a) (w 0x12545ab88570b5e 0x7343e840518122 0x48c2a489728b5f 0x1c4630088228d77))) (q (q (w 0x204c0ee8c0b0e5d 0x4e448c81131232 0x208e0338a308fa3 0x21ce24a89af1589) (w 0x14604880511345 0x2d2a47dc2ff11c1 0x19bc4a6435386a6 0x146048805112cb)) (q (w 0x1fc56986011445 0x1f4411f885692db 0x132c48c8563106a 0x133c40984c91286) (w 0x2b744b681369347 0x268c47081f10ad6 0x24643e8807f0962 0x204c26489430996)))) (q (q (q (w 0x8fc41a49a3899e 0x2c8c53949ad8ac6 0x23840f88add1462 0x1fc4d18215135a) (w 0x132c48c87d110ae 0x133c40984c91286 0xba438883409347 0x28c24d6c07f1122)) (q (w 0x26b4079810112da 0x132c26489431232 0x268c4b084cf1026 0x7c4038496d8122) (w 0x117c20d856c935b 0x2b4c24685830786 0xf0a22fc6a11496 0x117e525845f0a5a))) (q (q (w 0x25b410a85930962 0x268c4b08919093e 0x132c26489430fa2 0x259404884cf1026) (w 0x1a2a028c09100a2 0x142c0664965959e 0x1cc033878e819b 0x3f419f82e892db)) (q (w 0x1463328050867f 0x2b124d1c5ff1819 0x49c3d349af939e 0x27161ac88be9363) (w 0x22e406680911192 0xa041c649c780a2 0x624e7c1e111e6 0x2b8a4f3c5210a5e)))))))) (q (q (q (q (q (q (q (w 0x271c46549eb8d56 0x3ec40f49c780a2 0x4ac06b87a70d3e 0x7740898a8b15ba) (w 0x1d344598b57107e 0x44e03f8603092a 0x27cc45988cf157d 0x5344d3814b035e)) (q (w 0x19e45ab810f107e 0x1a7e28585470c22 0x22fa4f7ca330941 0x232403f81130d3e) (w 0x271c02888cb0122 0x23244f589c88227 0x44c3fd89c70122 0x184445f469f80a2))) (q (q (w 0x44c3fd811b0d3e 0x23244d180511196 0x22ca089c09100a2 0x1e9a308c81f069a) (w 0x271234fcb3515ba 0x14446481130992 0x123444340518122 0x44e5258ad303e2)) (q (w 0x117e22f82e70975 0x169225dc52f10fd 0x27ba1d9c6210766 0x279c4c7452f8746) (w 0x8243c8487f8a42 0x14b4530498f84da 0xbd402849c58a3e 0x256e095895a938f)))) (q (q (q (w 0x103c209845907d9 0x272624187be87db 0x30ba4f3c1d70291 0x1d4412149eb8a92) (w 0x1f7624a87dc8487 0x8d24f7c1d11381 0x954128829b8536 0x20b41e68b5093e7)) (q (w 0x1e140788820879b 0x6840c44a1f95b2 0x6861998b048313 0x53c5a880d7106a) (w 0x14424a872f00e6 0x250c5ab885703e2 0xf845184a238122 0x20d44e089e701e2))) (q (q (w 0x288c2b5891915b2 0x7c433c8b5710ae 0x244028894311c2 0x68606b81a093cf) (w 0x1cc5a8814f1042 0x77409581270f0a 0x12543558b571082 0x19e456c83cc9447)) (q (w 0x213409581270f3e 0x271c4f38a2316ae 0x6841e64a3380a2 0x1e7c519890f1516) (w 0x21344db812b024e 0x125451188d716ae 0x6864e389e700a2 0x19c5ca8a1f0291))))) (q (q (q (q (w 0x21044dc81dd00e6 0xf36355867916ae 0x269c622806716fd 0x213433c8ad9105a) (w 0x6841e688d716ae 0x287e02889c713ce 0x287c487807f134d 0xf3446b8b57109a)) (q (w 0x271c02889e70342 0xf3617c88128343 0x279e0d0809100a2 0x287e3fe82d515c5) (w 0x279c3558ae30ff9 0x6844e3805105aa 0x1aac17c88088d57 0x25820d0c1a100a2))) (q (q (w 0x271c04881a10d3a 0x1a761938ade8343 0x1f1c355c68b12de 0x6bc3a38ab71306) (w 0x151c18d8973058e 0x142c47084950cf2 0x2444e3810f12c2 0x1ee435549e78342)) (q (w 0x128c39c8a3b1326 0x19e424a814901ae 0x7943aa88348d57 0x151c16386ab035e) (w 0x14440989610a16 0x2444e388e10342 0x6bc1c246ab93ce 0x20f41ab8755864e)))) (q (q (q (w 0x151c4b782c70d16 0x1ce44c988e10cf2 0x28ec3dc89cd0ebe 0x258428580e50946) (w 0x271c02886ab092a 0x186a355c1a10122 0x1de4028461b8f0e 0x1aa40d089c711c6)) (q (w 0x1ab447041a18d56 0x271c0d084c91286 0xd6446b46ab8122 0x68426486ab0d52) (w 0x221c52541a1938e 0x2382355c48d15a6 0x2da4f3c091138e 0x5d2511ca7b132a))) (q (q (w 0xb8c2cb894d0bf2 0x1d0c39c87970d8a 0x2c5c28c8555059a 0x273c41a828901d2) (w 0xc9c44881f711e6 0xfa20bac2c7071a 0x17ec4a9864d08fe 0x1a642d889550bda)) (q (w 0x2b1c3a987c705e6 0x25cc3a78747156e 0xb34091825d054e 0x5d442b855706e6) (w 0x24424a84b10cf2 0xd5c1c6832107de 0x204c0f882c70716 0x11d44f041758122)))))) (q (q (q (q (q (w 0x7b441a87ed157a 0x250a0fbc1af03ca 0x5d60488175019a 0x246440981131285) (w 0x2440ba87790b63 0x2444b081a100a2 0x12242c6417593ce 0x14417c8174939f)) (q (w 0x278617a88e082eb 0x132426581a10b61 0x2440ba84cf13ce 0x279e15388c682eb) (w 0x872519c5190fe1 0xe320bac1750342 0x93a0d0c1e50676 0x278251bc2010406))) (q (q (w 0x1a8c4704a598d4a 0x14404882f514ef 0x155c42b4a7982ea 0x224447081f1030e) (w 0x147c3df4aab9026 0x246459585871802 0x250c4e38aaa9563 0x2b262a3809102ea)) (q (w 0x2b3e4a18b2b1231 0x3a456ccc491069 0x12941d185b095bf 0x25cc3a389cd15be) (w 0x14424a89c711c2 0x2b244098a7902ea 0x15743df44a58122 0x48c42b455d9802)))) (q (q (q (w 0x23840f8818715bf 0x5d44a184a5138e 0x61e04888131122 0x1d1c4e68abd15b1) (w 0x2384252c49512e6 0x29e40ba8051138e 0x61c56480911026 0x2ace1b58ab2830f)) (q (w 0x76c092834b067a 0x238409188571593 0x22440ba8187138e 0x61e048881314f2) (w 0x250c40981dd1561 0x271c567855c938f 0x250c40981dd1232 0x271e333894c8abb))) (q (q (w 0x5d60488175030e 0x61e42b81230949 0x5d602882f902e9 0x1296093812b0f09) (w 0x151c091873b1701 0x29e617b87f88e77 0x1b8a4d7c9af0ae5 0x1a44e54ab188ea)) (q (w 0x302c252814d0292 0x272e18787f8894b 0x1712054c3910151 0x8dc4e543918c62) (w 0x5d417b88ae8b8b 0x2b3e32f80911397 0x79456cc50d1069 0x19ac46441f783ee))))) (q (q (q (q (w 0x24432f8acf15c7 0x2bae03a8b64959f 0x3082581c0690289 0x2b240c34b058a1a) (w 0x204c17b88af030f 0x1a8c2a3865f1122 0x2c4e5c38942961b 0x2b7409b86670ead)) (q (w 0x1574589807f0ad6 0x2c344a186a503e2 0xb544aa88130962 0x253209bc65f1232) (w 0x157645786670bbe 0x61e4488547030e 0x3a40ca836d0e9d 0x20d419388fd12e6))) (q (q (w 0x215c53a838d0246 0x15745648aab058e 0x7c444885cd059a 0x61c4a1865f1026) (w 0x4dc351865f1026 0x1fc5324137959e 0x197c09b8ae2830f 0x1fe21b6c2fb026f)) (q (w 0x17bc129455d8622 0x1fc5234aab948e 0x177444b4a4790e2 0x199c3358b0d9182) (w 0x2c7e1b68137159e 0x2cce49386330c8d 0x20fc40f8b05147d 0x1fec5648a75071a)))) (q (q (q (w 0xdb433582c7092a 0x17341638a37163e 0x1fda59bcb1f159e 0x1fc5554b4b948e) (w 0xd1c10487fb1172 0x2c7c59b834b067a 0x2c7e1b68acf0b9a 0xdb458f866b1185)) (q (w 0x229e33388a686db 0xbec333866b1181 0x4dc567836d0bb6 0xdb61048aaa826f) (w 0x252209bc6a3026d 0x2c7e2ee8acf8cce 0xe340f8873b127d 0x2b24429860b058e))) (q (q (w 0x125458f88ab1116 0x197c4ac8091101e 0xdb239dc6a3026e 0x1a8c599436d80fe) (w 0x22ac2ee89490c3e 0xd2c19e88fd06da 0x203c44589150e76 0x256404885cd12a2)) (q (w 0x2b3a39dc65f026e 0x2564048873b0bb6 0x272a09bc65f026e 0x1254610473b92b2) (w 0x1cee39d8ae29117 0x222a455c5d3138d 0xb1c53a88350a1a 0x204c56488570b62))))))) (q (q (q (q (q (q (w 0x1cec45588af1122 0x16c6351865f026e 0x24ea39dc667109d 0x1cec333882f160a) (w 0xb1c53a838d03e2 0x229c5a58ac9092a 0x1a8c04885cd0a2a 0x16c404885d70b9e)) (q (w 0xa8c3234515826e 0x291c42e473b9556 0x229e17d85b09117 0x1fc47e85ef0e75) (w 0x1fec43088971342 0xcf434188a71172 0x175c2e68515068e 0x4dc2d880910b9e))) (q (q (w 0x151c0fb45158d46 0x7de24a81f11286 0x7dc17b89fb115d 0x285432f88130a2a) (w 0xf2c3d78b128b63 0x295a11bc8c9046e 0x17441c5894d054e 0x22bc0ba85ef0b9a)) (q (w 0x20d446481f7046e 0xcf41a6834711fa 0x256428a81370b62 0x1a8c32f88911026) (w 0x8de2ea809083ef 0x4de09b851503ee 0x1db20fbca1505f2 0xcf600c800f002a)))) (q (q (q (w 0x7da1a6c2c7146d 0x22ca09bc137060e 0x4dc47081f785f6 0xf6c1c841378cbe) (w 0x4de33581368723 0x165432743db85fa 0x16c63188c1c8a2b 0x15ea1edc3db0ff1)) (q (w 0x3ec57245ef88de 0x1ebe0188b7a8e77 0xeca453c16f1719 0x17ac1c843b38bee) (w 0x75e0eb8c108723 0xd422d8c5eb0b61 0x18c3584351872a 0x22ae0318a4c8d63))) (q (q (w 0xdb2439c4cb10e5 0xe4c1ea436d8be6 0x4960ed812487ab 0x8ea3eec4c90fb9) (w 0x6cc050423b8ba2 0xe5e1d183968143 0x4da04bc1d5012d 0x268c1ed48af85ea)) (q (w 0x132c298890e87b7 0x268c1ed8b870992 0xf6c45788c887b7 0x5740d445318cd6) (w 0x14c42648b12915f 0x1974205495187b6 0x1aac4a1465d829e 0x1324409891912a2))))) (q (q (q (q (w 0xf6c29884cb099e 0x26840f889e09343 0x133c40984c91286 0x29641ed88c90a62) (w 0x232429884c91286 0x117c52549a187b6 0x250c3e8849f0962 0x133c40986670992)) (q (w 0x254429884cb1232 0x243a1edc9a107b6 0xfe222fc4c90996 0x1fea1fcc2250bb2) (w 0x10e41de453185fe 0xc0409b44018802 0x230a09bc3db099a 0x12ca3e8c8c10b9e))) (q (q (w 0x173c40649518b56 0x173c48949a19016 0x17544a349a38bb6 0x254a4d1c9a31222) (w 0x99431985fb07d2 0x47e186811e87d3 0x6324d8c12b1361 0x882084c08b0212)) (q (w 0xae127802b050a 0x13ca142c29d04d9 0xa762a7849b0cfe 0x2012279c439077d) (w 0x11545d649cb8cd2 0x21a625c89d110d2 0x274425a829712f1 0xc1c464486990d2)))) (q (q (q (w 0x25fc4c98868948f 0x148c2998a6090d3 0x153c24d84b48a47 0x127624e8b6a8a67) (w 0x1e4a411c0731045 0xbd446b47938df2 0xe3414f88fc9497 0x2d2c42e4a4d8716)) (q (w 0x296603f8a7294af 0xaa555c22d06e1 0x17b410486470c3e 0x191e11287168057) (w 0x24621d0c4710741 0xdca567c7ed00b6 0xfe2571c25d04c2 0x135c4874ae58246))) (q (q (w 0x1c9e1128726960b 0x177c10583a70b3d 0x59e2f981668417 0x1c9a085c0cf0215) (w 0x23f21d3c22512f6 0x134c582497b856a 0x11c4288857c960b 0x30c143802688e3)) (q (w 0xa1e15b826c804f 0x1f2a15bc67316c1 0x12ca288c7f10386 0x18421c9c393072a) (w 0x1840a243958846 0xe4c24e826a8847 0xe4e313864884d7 0x127634882970c5d)))))) (q (q (q (q (q (w 0x12cc25a803f07a9 0x80c52c887087ab 0xfd401083ae896b 0x173c46c402187fa) (w 0x176c46843af91b6 0xbec473461191b2 0x2c7e2ed882e9627 0x2cce46185d51171)) (q (w 0xf4637b83d1000d 0x121623d8485001d 0x1e7a59bc3010ff9 0x1a6c53b4b5180ce) (w 0x250c268891894ef 0xc0c53c87fa96ab 0x13dc29b4b658ff2 0x2d0e03a8b4296d3))) (q (q (w 0x2eba5b5c601170d 0x18c42e04b7b8746 0x18c61998abe8b83 0x130c262856707d5) (w 0xd94114824296ff 0x1f562ab87d48487 0x23cc5c0c339124d 0x2582479cb7311be)) (q (w 0x2d3205ac3db016a 0x147c61243db853e 0x2fc0ce84c2969b 0x161c5048137126e) (w 0x234a504c65f0a3e 0x4dc3348805062e 0x235418b8806971b 0x2e3427d819d0986)))) (q (q (q (w 0x161c0f081dd1412 0xc4c45e4a098a3e 0x2e5617d8a94971b 0xc0446886bd07e9) (w 0x2c4c33a87ab1582 0x2eb617d88b89757 0x19ac5d684e31755 0x136423584bf078a)) (q (w 0x2d3428f85830cce 0x2eac18088d49757 0x2eae09b851f09b2 0x2eb627384e31005) (w 0x130c25380d30269 0x282440380bf817e 0x2fa5d7cbab026e 0x2ebc5c680bf9412))) (q (q (w 0x28265d581370cd6 0x4dc05f865f126d 0xd645c340bf9412 0x28525d5c937171b) (w 0x2eac2a88b4913c2 0x282405f84d9169a 0x2fe28f8421026e 0x1364334830111a5)) (q (w 0x22ea26cc0bf0a3e 0x19a440283130cd6 0x2fc50580bf09b2 0x1b0454988c0817f) (w 0x22ec09b88bc89b3 0x154632f88128a3f 0x2462504c3d9097d 0x285624f84e7144e))))) (q (q (q (q (w 0x2822549c3a31731 0x157c5ff4a098abe 0xe6449a8612969b 0x5400c800f0f36) (w 0xfac53580188f37 0xac386810d0282 0x974038866906e2 0xa9c53a83db04ca)) (q (w 0x2e1c35282af0716 0x1224514402b83e2 0xae352802b0a5a 0x4a451882fb0f4d) (w 0x197c0158149041a 0xae0f88b8700e2 0xf6c015802903f1 0x2e1c0f886a5055e))) (q (q (w 0xae2ad80be8053 0x23f443082fb1121 0x1c4352865f087a 0x23f44fd407183e2) (w 0xac0148071084e 0xa65c381f10d4a 0x1a9401481f10dc1 0x24d45698b868053)) (q (w 0xac595800f084e 0x1a940f88029169a 0x1c6183879c8053 0x231445e805113e1) (w 0x66e276819a817f 0x22e21b8c1f30189 0xdaa21ec7d700f6 0xe6c25f452d8696)))) (q (q (q (w 0x142c338876e8d4b 0x2cae04888d494d7 0x126e24d854f16b9 0x153e20b843913b9) (w 0x171a4eec07316a1 0x171e43c83dd0406 0x28da28fc6690a3d 0xbd43d34b518bfe)) (q (w 0x4c44887850cca 0x1e125ccc017001a 0x4c0068baf8602 0x10c42164bb1802e) (w 0x10c60488874885b 0x1ed2445c5d71115 0x2ec45cc42f185e2 0x16fe26f85be9733))) (q (q (w 0x222e2e685d51115 0x128a229c4531339 0x118c0d34bc98932 0x2d42231c4c11806) (w 0x29e44488b51858e 0x28c25eacb9905f6 0x175c52b4bf785f6 0x295e04885cd0baa)) (q (w 0x1e921f5c45907d5 0x1db419384fd09c6 0x1ab455783890b0e 0x25c443e854103e2) (w 0x4b41b9888b1302 0x1e64537826304d2 0x2e64338887514ae 0x5c009800d0fee))))))))) (q (q (q (q (q (q (q (q (w 0xc1425a885c84d3 0x21d43e18a491832 0x21763fb8b990ce2 0x1fdc5cc81f11199) (w 0x1d9e1828766919b 0x260441d81db0ad6 0x217413488cd10fa 0x5c009800d1732)) (q (w 0x20ee43087f71116 0x23364308b3d1101 0x21f40f886370299 0x9a441d876d119a) (w 0x1e6444585a710ba 0x2184338887514ae 0x4c00687f71732 0x9a65ea8895002e))) (q (q (w 0x289231bc66b10c1 0x2f54430863704d2 0x20ee4d589d684d3 0x28c2243c4870ae5) (w 0xc1c134485d860e 0x222e189863690fb 0x22142e385f30ecd 0x10c42e3476790fa)) (q (w 0x2182218c5e70cda 0x7845a045e79102 0x22064458a3090fb 0x1fdc5cc80fd179d) (w 0x1474213488b8402 0x4b452748cd8a52 0x36c07180069357 0x289617c879c81b7)))) (q (q (q (w 0x28c2188c3111461 0x157c2534245848a 0x129e2ad84a6949f 0x1a1c32986510a5d) (w 0x295e28c87f48a5f 0xfec42d83cf06a1 0x2b5a537c3a307fe 0x1b0c17186550cb6)) (q (w 0x25f43f584a08cab 0xf8c2e046c3939a 0x31c22e80bc87c7 0x159426140bd83d2) (w 0x15142368af088bb 0x170629489ce8a8b 0x15f42bb844f08ed 0xa0e14187ae889f))) (q (q (w 0x21ba23bc03303f1 0x156c26147af8386 0x184e1ee86128fd7 0x21be128845713e5) (w 0x2e1a4e3c65f138d 0x2d060a68ad780ce 0x193a5e7cbc30ded 0x13125eac6210bf2)) (q (w 0x151c5df4bff8252 0x24d41ec800e977f 0x116c21d8a60926b 0x974110445b89ea) (w 0x300e28e8a609803 0x190646786410331 0x2062154c2a9015d 0xc841b947518ea2))))) (q (q (q (q (w 0x4bc09487a6981b 0x305617e88b29823 0x53260dc2a704d9 0xbfc4594c1d825a) (w 0x4cc09886a4984f 0x273c53041318986 0xae01586e1138a 0x4ce23f848914c1)) (q (w 0x1b842c4887f0b0d 0x16342ad81328b13 0x17fc5c346a58b0e 0xa2460d474d8e9a) (w 0x21fe190864f0c9a 0x1a9437085c11805 0xd5c3d98b6e8b83 0x19e41c6838b064e))) (q (q (w 0x273e1628aac8dc3 0x1b82556c37f1191 0xd9c41f8a8703b6 0x17a431c88c30ea2) (w 0x22ec33b850b0d82 0x2d9433088c10cc6 0x19e444b83ef0c4e 0x18e6502874d117e)) (q (w 0xeac1208bf314dd 0x1b0c3a98ac10f8a 0x1e0c3c082eb12fa 0x176440c87510efa) (w 0x11c5bf42eb8b1e 0x11e09689a7098a 0x2b141d5824114dd 0x27344be86c3153a)))) (q (q (q (w 0x20fc4c087c10f86 0x23141758629008e 0x22fc2858a870cf2 0x225c2ec8a050e9a) (w 0xfbc33188bb0d82 0x2d9446188c10b1e 0x17a416f40478cc2 0x1d3445f80470483)) (q (w 0x1f144b740478c72 0x1c9c47a878105da 0x89433b85f51182 0x281444b82411186) (w 0x22fc26885470c72 0x1aa402388bd0e9a 0x2c52023c8c9155a 0x22e2120c5470992))) (q (q (w 0x11e464804717fa 0x1254120813d0635 0x2f6a120c50b027b 0x15ca175c50b092a) (w 0x1aa459343ab930a 0x18e627487ae8bd3 0x2a52370c0bf0289 0x30423a6cbb900fe)) (q (w 0x116c54a8751950a 0x2c345c889d50e9a 0x1d3633688e70fa2 0x5223a9cba91195) (w 0x18e43eb47c5947e 0x261618088b29033 0x2cca154c4690551 0x19b41df4469891a)))))) (q (q (q (q (q (w 0x101e2578439080e 0x69c0b181590a75 0x23c43ae41599362 0x5643d3416393d6) (w 0x2e403680bb00c2 0x130a05dc43b08b6 0x58a0acc06d1822 0x22cc0ac88bd09a2)) (q (w 0x22e422d84fd008e 0x225c41f82b7117e 0x2ee46580790176 0x1fec0accbf9107d) (w 0x12fa0b1c1c90376 0x72622c851f08b6 0x2b2415bcb61112d 0x69c05c814c91e3))) (q (q (w 0x70c41f87d7025a 0x11ac29f81af036e 0x13dc28f845b09fa 0x10ec5308527103e) (w 0x22fc29188bb09be 0x1f4205cc1c9138a 0x12fc60883dd0432 0xb1c03f82550986)) (q (w 0x17343398b61112e 0x2e422d89850a3e 0x148e33388e68393 0x2e654a80b90392) (w 0x25cc012803f1155 0x25fc25184a10966 0x15cc3af875d139a 0x3520e4c4950a8e)))) (q (q (q (w 0x225c4f787a701e2 0x22e424985e10146 0x4b422d84f7034e 0x5bc09c81c9117a) (w 0x11ac55a883f03a2 0x22fc26f84fd1196 0x22ec21d85370842 0x12ce05c8539152a)) (q (w 0x12cc08b848f08c5 0x22f441f812d03a2 0x13f423581c9156a 0x22fc26f88cb08b6) (w 0x2a5409c816f09ee 0x2e429c843b0a6e 0x2a441aa41179176 0xe3401a838b0642))) (q (q (w 0xd64598897058e 0x6fc02d811b15d9 0x207c01a87fb1596 0x239c2f081330a42) (w 0x2e421d84fd1172 0x12443eb85810afe 0x22f424a84cd022e 0x45c24683011176)) (q (w 0x11e44498a6088c7 0x1fec18080348967 0x239c2f08589060e 0x11a423184b31172) (w 0x116c08b857f0b02 0x4ca08bc0b90876 0x11a608b84638a3a 0x12ce473866d022d))))) (q (q (q (q (w 0x76c5788549107d 0xf14626814f021e 0x1f5c0e18bb5095a 0x1fc45f8525103e) (w 0x149e55a883e895b 0x12ac5d18c4d024e 0xb1c03f8255095a 0xc0418388b30ff6)) (q (w 0x1d5c45f84d309fa 0x11a4259848f0cda 0x173408b874d117a 0x11a623580b91196) (w 0x45c234866d1619 0x11a433687d088d3 0x11ec5304117822e 0x10ec259811708d3))) (q (q (w 0x1eac4e981fc822f 0xd43fd447b8cea 0xfd402d805d0d82 0xf143d58ac107fa) (w 0x1e9425f8675119e 0x22ec04884e3117a 0x22e43eb851d0a42 0x160424684910266)) (q (w 0x116c27e846b0afe 0x45c05c88cb0876 0x12ae096852680bb 0x1b0444b85e503f5) (w 0x17c0988615073a 0x2b0441f8abb07ea 0x1e8c3d581b91306 0x12ac3fd86750a7e)))) (q (q (q (w 0x218426184bf078a 0x45c45f88bb1172 0x11ac27e845b1196 0x14fa02fc05d0172) (w 0x123c1ee87d702c6 0x116c27e846b00be 0x17e02e88bf022e 0x7043fd84ab0985)) (q (w 0x4c627e8525103e 0x4c45308459097d 0x116c27e846b0a7e 0x17445f81170876) (w 0x17e02f80b91196 0x11ac02f847b1179 0x17445f811709fa 0x22f45c888b880bf))) (q (q (w 0x22fc02f84d309d2 0x11a202ec45b00ba 0x1534515405f8876 0x130c096883f0263) (w 0x70c22d84fd08d6 0x207c465848f0fae 0x22ec05c805f0a4a 0x137c3fd88bd1172)) (q (w 0x17e27684d309d2 0x135c0fdc4bf1179 0x298422c84791172 0x22fc21d845b0a3a) (w 0x2abc45c446980be 0x160423488bb09c6 0x116c02f88bf0afe 0x11a60dd853e80bf))))))) (q (q (q (q (q (q (w 0x123c24687d7117e 0x130c096883f08d6 0x17c08b845b09fa 0x1f5c58488be88f3) (w 0x11e43fd848f091a 0x17c08b84fd08d6 0x13405181a688f3 0x20fc09684c107d6)) (q (w 0x1fec0d7805d08b6 0x29842a684f708f2 0x274c2b9843b0902 0x45c29f86750f56) (w 0xc1c02f84fd08d6 0x6ec22c8158809b 0x1fec02687d70926 0x11ac2b7853f060e))) (q (q (w 0x45c21d845b09fa 0x102026c47900be 0x26ac09683eb0e1a 0x1b8c01a88c08083) (w 0xcd436b839f1072 0x19e43d283670d26 0x22d4020883f0602 0x11e445c843b08d6)) (q (w 0x1eac56087a11326 0x13dc27884910fae 0x2e242e088bb0266 0x160422d8589103e) (w 0x260c02688bf0afe 0x17c08b86750f46 0x2e4465805d1186 0xf24054403589fa)))) (q (q (q (w 0x12a41fe8499079e 0x1fec565805b0946 0x1f5c27888bb006a 0x124409985c10b12) (w 0x13445f857f0b02 0x1e8c3d589cd1582 0x13f423588c50cea 0x174461811708b6)) (q (w 0xd623c88b900be 0x274c0fe8463117d 0x24445d86750f56 0x45c02f8035117a) (w 0x232201ac4fd08d6 0x10645f8035171a 0x15341af89bd0af1 0x16e0238c26809b))) (q (q (w 0x2dc502405d806a 0x2de3ae805f9326 0x130c096804d107d 0x2dc2bc404d940a) (w 0x1fec02688bd0a8e 0x2e609684c2809b 0x22f208bc4c9117a 0x22ec08b80b90392)) (q (w 0x6f440f883f0a4a 0x1743fd804d038a 0x10422d84fd08d6 0xd402388b31192) (w 0x11c05b88b2809b 0x27d401a88c90082 0x22cc27e846b039a 0x17601a8041008e))))) (q (q (q (q (w 0x78c23e80bb029d 0x3fc530805d0fae 0x13429b87fb0a76 0x1a0c21d80410ade) (w 0x7ec01a88c9140a 0x134530845908b6 0x2dc2be405d8876 0x72c25f88bd09aa)) (q (w 0x134530845900ba 0x10ec22d84fd08d6 0x11c45988c90082 0x2e441f4041806a) (w 0x1360e581bd0ff6 0x56202ec3011191 0x232a05bc5410a9a 0x18b43c340b98cd2))) (q (q (w 0x119205dcb8f0c3a 0x11ac15b81178c02 0x30441ef8bcc82b3 0x10f439d848f0816) (w 0x6ec40f83950fae 0x13f428681af037a 0x1fec0ac85730af6 0x232c28f8861060e)) (q (w 0x232433a87ab13a6 0x22ca0acc971140a 0x225c6118301058e 0x56445f885516c2) (w 0x1a5c31386c10746 0x281446488cb06ce 0x5661ce859312e2 0x22ea0d3c9710171)))) (q (q (q (w 0x2ea0acc1a702b2 0x5642cd859f04ee 0x1a5c3ac88c5116a 0xd9c34a867f0ca2) (w 0x232433a87a312fa 0x284205dc971140a 0x232c4bc80bb05ae 0x27341b386950ca2)) (q (w 0x232433a87a312fa 0x207a05dc971140a 0x143427d883f02ba 0x15ec2be85410a9a) (w 0x159441f415989be 0x58e0dd816302bb 0xc045d18a431165 0xf7403f83d3081e))) (q (q (w 0x1a0c50288c90a3e 0x17345868757152a 0x199c3418a051192 0x1a0c50288c90cea) (w 0x58c4e98158834f 0x137c0d387d70f56 0x11ac020848f090a 0x1fc2088bd7117e)) (q (w 0x1d3445d85cd15a6 0x1f4428f83dd161a 0x2a543418a051192 0x199c3418a051192) (w 0x15942b38a6082b3 0x1a0c502805c82c7 0x77c052802680bb 0x4b44d340278566)))))) (q (q (q (q (q (w 0x7260148a94834f 0x291a0fdcba3081d 0xe563fd8683140a 0x281446481c90a3d) (w 0x264c05d41c98d06 0x1e9a1e4c6750f42 0x105c28d43eb81ea 0x12344e2858287fb)) (q (w 0x283a205c8bf10aa 0x1a0c50288c909be 0x1a8c47883948877 0x2814430805d1166) (w 0x10ec1e4405d8d06 0x20fc33388c102b2 0x2814464854100ba 0x7244c244598d06))) (q (q (w 0x28144648459117e 0x15341e444598d06 0x20fc33388c102b2 0x1164205843b00ba) (w 0x2814464851f07b2 0x2b4c08f405d8d06 0x1740e488b3170e 0x1a0c50288c9117e)) (q (w 0x23020e4c43b023f 0x19d43d089930176 0x232433381590392 0xe5205dc683140a) (w 0x2ec41f851f025a 0x2ee02e851f098a 0x47c05d80b71529 0x2814464851f00ba)))) (q (q (q (w 0xe7c573405d8d06 0x2ee2f283e2816f 0x1a04459835d0df1 0x207c34b86910d1e) (w 0xfd427e850d08aa 0x152c23687890ae6 0x231445a8b8f0c3a 0x232402e88b909d2)) (q (w 0x47e30a8683140a 0x1c3778305041d 0xffc1fa8023007a 0x142442d84990952) (w 0x166c13b811f05ae 0x264c4be88b51322 0x1eac4e98ac10f42 0x19d43d189cd16ee))) (q (q (w 0x17445c84e90bb6 0x5663418a051192 0xfd42b8849d0d29 0x1e2c076800307ae) (w 0x2b6c37986cd0e32 0x11541fa40038d72 0x3b62a5846d0d22 0x400f83d707f5)) (q (w 0x3b456d80030e32 0x2dc5628b3b0a1a 0x56432886570b1e 0x231445a86c116ee) (w 0x1e8c4e6851f0962 0x1eac56087a11326 0x13a446085db0cea 0x2814464805d1172))))) (q (q (q (q (w 0x8e410740018d06 0x194407684ff0de2 0x13642cd85a301c6 0x25f446288b5023e) (w 0x274c56087a11326 0x1e8c4e68b770f56 0x13bc46085db0cea 0x281446488b90ff6)) (q (w 0x142402e86c10d06 0xffc2b886908007 0x3643c580590c5e 0x38c32880ed0de6) (w 0x22d426c8a930b36 0x1e844c9897d118a 0x27345bb87ab1582 0x23042ed86750f46))) (q (q (w 0x281446488b909de 0x142402e86c10d06 0xffc01e83d6803f 0x11b42b9403d87ea) (w 0x183c4eb40598a96 0xc744c189930d0e 0x2d643d287a30f42 0x2aaa05bc6790cea)) (q (w 0x24163833b0692 0x28fc59140d980ce 0xb1c0d040e386ea 0x794591411f90c2) (w 0x15045fa4159903e 0x22f43a680430cea 0x22f20e4c04712ea 0x72411cc4d308ae)))) (q (q (q (w 0x11c02e88cb0a26 0x20fc0a5810d0092 0x38c59181af03b6 0x44004804b00ce) (w 0x232a0e4c15902de 0x2ccc27487af0d46 0x7b43eb81c91172 0x11c11881591646)) (q (w 0x2ccc5f6415981c6 0x150444741c980ba 0x17445c81c911da 0x2ccc31c41c9808e) (w 0x1d345f742d79172 0x3134021810d0a82 0x724465851305ae 0x4459181ed0fae))) (q (q (w 0x12c02482310012 0x38c0db816f008e 0xbcc1ab8a1a8087 0x1da455f8ac7064e) (w 0x307c2bb865b0ca6 0x152409188cb0a26 0x6dc02188bd0a3e 0x10e0ac80e30446)) (q (w 0x10a024c04b07c1 0x11c024883f0472 0x47c40f404381c6 0x10e11681590086) (w 0x5340a78c11017d 0x2fe2e68a708093 0x2440f81e50092 0x2fa024c04300ce)))))))) (q (q (q (q (q (q (w 0x232a071c04300ce 0x47e274851f0f5e 0x147c46588771179 0x72653988b882b3) (w 0x161a11cc0670086 0x21da16bc58b0082 0x26c441f823909ae 0x22f428f88cb029a)) (q (w 0x2402380e31472 0x47c0e440e380ce 0x2fe05f80470962 0x22e42748bed11d9) (w 0x52c086874d14e6 0x153405f88bd025e 0x19c0048011008e 0x28fc024816f0086))) (q (q (w 0x20fc0f687d706ea 0x1312008c0e303b6 0x13e449a404387ce 0x1d445ff84c301aa) (w 0x12625783b110c2 0x1fec05fc30700b5 0x38c09784c481c7 0x45a086c8b907be)) (q (w 0x1e9c54283b9006a 0x19cc5b088971726 0x47e03f82b6806b 0x1f1201ac673006a) (w 0x7263d380f50602 0x130c6088073170d 0x30440a08c128473 0xd760818c128693)))) (q (q (q (w 0x298429483490392 0x15bc11c855f0ab6 0x198c15b41c995ae 0x1e8211ccc1100e6) (w 0x2e43a686751512 0xd260b184c2856f 0x5840d189270185 0x130c3d380f501aa)) (q (w 0x1f5c0ed806100da 0x207c46786391166 0x1e941a485350892 0x13f43a6886109d2) (w 0x232c11c883f0082 0x47c45c40418cd2 0xd2061c6730082 0xadc27488b9021a))) (q (q (w 0x3d402480c38186 0x22e408680750f4e 0x5240f689848093 0x1c943b188ed0fae) (w 0x130c1e2854107f6 0x30c257839d098a 0x1d3402987a701ea 0x2a82061c04909d2)) (q (w 0x131426183c50a82 0x1b43eb84750376 0x12427488a90186 0x22fa036c74d00a6) (w 0x2e9a036c06d0392 0xe742628675078a 0x22a43d340c3895e 0x1041ae80c301ea))))) (q (q (q (q (w 0x72445f804909d2 0x106029874d00da 0x104024c6631191 0x11d409840418472) (w 0x40c0f2814e80db 0x304402483011166 0x206451f40c38082 0x207c0a788b303da)) (q (w 0x1d3418081030186 0x30e0208c110092 0x4360f682cb018d 0x22e205cc0c30171) (w 0x4bc02480b9006a 0x40c00887a6806b 0x2e4c0a588971166 0xd40208b610602))) (q (q (w 0x2c7201ac0490ce6 0x198c523404182c2 0x62a024c0350ff6 0x2e615989170676) (w 0x30e33c85130c61 0xc601884450779 0x22e441380fd1005 0xf4c1ee81fa823f)) (q (w 0xc8413e82848317 0x7260e288f88347 0x201a0fdc6671129 0x24da11cc805026e) (w 0x1caa13ec929026e 0xcda142c4970a0a 0x106c2b442b7863a 0x4ac2114337882e)))) (q (q (q (w 0x2aec21784328693 0x2b043d18983085a 0x275a1aec6750f56 0x2d521cac96f052e) (w 0x76c13343bd960a 0x44e356811284cf 0x21fa1e4c2031499 0x182415b41a38346)) (q (w 0xf4e3058792856f 0x1e6a1ebc6ad11e5 0x110c2a743e1884e 0xbae26482ea87c7) (w 0x1b0a1f3c3c70a89 0x7a405c43f58746 0x7a612e83e88173 0xfa642885cf109d))) (q (q (w 0x102e4ab85cf129d 0x189c55d899513ad 0x155c5228c230c2a 0x1fc43f988030a32) (w 0x1ab416385170bb6 0x1fdc048880b05de 0x1ff43378137102a 0x2e541838301170e)) (q (w 0x7de18081f68847 0x12dc08781231371 0x1464250873912fe 0xf1420185631042) (w 0x141c1d288d1073a 0x7dc33788d90bb6 0x4dc048856f11c6 0xc045c384cd092a)))))) (q (q (q (q (q (w 0x44c5c341f78846 0x7a43858b12874b 0xe2c1c681a308fe 0xe944d186ad058e) (w 0x2e1c2e6834d03e2 0x84c5548a908807 0x7a417d8b32885b 0x11fc244842d04da)) (q (w 0xe2c1c681a30642 0xd340f886ad058e 0x19bc2018b870b9a 0x108c0fb81130806) (w 0x24424f84b1170e 0x1ab40f88aae8347 0x7dc27a89fe83ef 0x25444eb440383e2))) (q (q (w 0x9fe52f827e8847 0x2282219c513132d 0x222221dc9230bae 0x2734250802505ea) (w 0x30145ed831b0ebe 0x111628584c9092a 0x2352224c2710b39 0x115e47088d30346)) (q (w 0xf4a0fcc10103f1 0x15cc36b829708a2 0x1f7a228cb5913ae 0x4bc3cf44598386) (w 0x1ec540445b8252 0x119618e83d288c7 0x1c3a23cc1d1115d 0x22c223dc495137e)))) (q (q (q (w 0x2dd41ff435986b2 0xd6604e835888fb 0x238a23fc8870125 0x53c0f884818602) (w 0x68c4b044938202 0xc1c4b0449d86b2 0x12b617d88ca8957 0xc044b044b38cde)) (q (w 0x244259840a896f 0x143460f44b392c2 0x49441b885916e2 0x1fc2fd8b190342) (w 0x22c433782c711d6 0x12cc17d83051196 0x2442648495112a 0x25144b084ab102a))) (q (q (w 0x68625b88e3093a 0x2584259c3051161 0x246c141840c89b3 0x11ac1f8810d04aa) (w 0x1d7c3f781fd00f2 0x16fc5ed89cd0386 0x43c5b88c4501ae 0x12543598973078a)) (q (w 0x151c04885cd0992 0x1abc26c82c712c2 0x143425588150342 0x43624e8945106e) (w 0x1fbc4ad8215139d 0x6dc0e1814910b2 0x2ba446580d7035e 0x27343ae8abd0b7e))))) (q (q (q (q (w 0x20dc086874712fe 0x2442e684c9092a 0x13644a289610a8e 0x205424e81a10d5e) (w 0x25c256410d8956 0x296447544ef912a 0xd141798c350446 0xbec1b388cb14aa)) (q (w 0x52408784ef10b2 0x79426c85470122 0x20540d086af021a 0x1f1c3a78ac70956) (w 0x12744a28961156e 0x13bc07e84ac89df 0x434255881512c2 0x2dc4561840a895b))) (q (q (w 0x1e3c129823101b2 0x52407880fd12da 0x12b44b9810f1382 0x1364163810d03ca) (w 0x22542a381a10d5e 0x173424e89450992 0x12ac40a89610122 0x43610c825481b3)) (q (w 0x237a0d0ca791195 0x26940d042198d52 0x20520d0c0d90ce6 0x2bec06c440b861e) (w 0x281406c81a1043a 0xf745f340d981b2 0x4bc094878e8343 0x12ae33788ea893b)))) (q (q (q (w 0x2e72256c1d90691 0x2f6412a84d98c7a 0x27ca277c60113e6 0x85430084ef07ba) (w 0x24e4626812f093a 0x1fc338892b01b2 0x11ac1ce848689df 0x104420784df0a1a)) (q (w 0x1fc4008601128a 0x20dc06b866512c2 0xf7c260854101fa 0x40424e80f30f1e) (w 0x19c449580d91272 0x13e40b4448789de 0x604261819f09df 0x52c4b680d50646))) (q (q (w 0x19c449580d91272 0x28045cb418185d2 0x124c4a28481177a 0x604096849d0286) (w 0x12ac06c8939035e 0x24ac243891b09c6 0x25b20c0c2e90ce2 0x24e40c0814f0ef6)) (q (w 0x606338892b01b2 0x1e44ed866f08f9 0x246c27184ab00a6 0x67e338892b090e) (w 0x7944ed8b01106d 0x6bc48d84e303da 0x24ac24384ab0902 0x47d8ce2)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76472970616624171801018392),(1,5132014184789056880421025991786540),(2,32039854985043497655459884),(3,1823994134176776196),(7,119860593524869),(8,7121253953303814922292),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,42041460201778655780393284003793584153),(16,54504919585414888494128214616442478662),(19,515044718680813029445344657553),(20,1139534415212847257),(21,77380587521265689953566772),(22,954875284611965065),(24,116561655931021),(26,968391029953863732),(30,54504960150234700260387877024921362500),(32,968376734893375635),(33,127008022642823),(35,106114952658996),(36,118211795648564),(38,67103315899264877906526241),(40,6235476935654773530676),(44,12986944727638820380745),(45,98964099989529),(46,139101711269940),(47,15238132054523457839156),(49,67),(50,62871559003799854343397511),(54,37782510945678761402818577),(56,684627416702812281),(71,7563957791726800871560),(72,66527433515093),(73,1044958822098567304),(75,58337349278957948676317332),(78,1843241),(79,38365811920806453636391324482660539411576364630033),(80,389300641935232441916208542080267184160785),(84,262470492295739760873408970758),(85,905311496300576903),(90,9150296695277598974025),(91,20771641868176076234456146977363492892),(92,544751954487240799467821211788),(93,127008962699471),(94,62569032400989367489888392),(95,12080021529),(97,37782510954694208404062237),(102,563003285574426697),(108,138546787311701),(109,14942245541958624911366),(113,12080840756),(118,7748692594136784169319252900782148),(132,66498779238544706290983045),(133,6641530511650326749316),(134,8560320671284265549957),(136,1787965337627713540),(137,1013420430030348441),(139,936859236566376601),(140,106390084249006641569308697),(143,7379368705414207340568),(146,77378373745318368619258009),(152,4612122918174146691103),(153,1013429776953016372),(155,16979255381),(157,8302039248048468779060),(158,240188780772721991280262062102),(168,1878068121400131637),(172,64684172722241931707842591),(173,633893309312749000191349375135),(174,8228234263402434166814),(177,8228216242956611608628),(178,837758051981418645),(179,8523332621290513440921),(181,8781695141207319584934),(182,968373436022988947),(186,74959636293042663672438869),(191,8302039248048467902494),(192,623976489928907391894603923577),(195,70125113998060368868745369),(196,544751350430150354575589302420),(197,574474001627504458328219648134),(202,77379812613877415105822880),(203,1035946125218201747),(204,210015110283329),(205,1117009262330716185),(207,6653254326487676756898199421001825),(208,70126220901798828529885329),(209,123703179010133),(211,968380033428299912),(228,37783433305411993647718429),(235,8302003224201131188381),(244,70126220897294129323958441),(247,1153045214564393105),(251,1013431975439507609),(252,815244452025278597),(253,15369265276),(254,12986944727638820446288),(255,1153045214430617760),(259,2535603289261842429467073706270749),(260,1040433780048076967),(261,13134536697924534214661),(262,87971199090823),(263,10773132750418941878276),(268,9187347846800405168287),(270,17181909161),(271,1026915284316102788),(272,1026919682631049348),(281,2535541389237231524984684995149846),(282,126455515504774),(283,544992185599828041),(284,1139528367697231896),(285,59489605696771159777096836939048624165),(286,62870636594538024132477063),(287,4612077878328575647773),(288,309514329740854973941332254742),(289,4501501007125659033647),(290,9150269687976640413749),(301,1751958533056086060),(307,7121204408210355814535),(308,10939588632),(309,123625283051928999770120196),(310,102266259734690),(314,13134550210374361653293),(317,1026918033095172228),(318,1139547059529613432),(319,77380550686333686760734917),(321,108312969576589),(322,15385147559110341468186),(323,837766849014022289),(328,210014908588079),(329,1648378493358686257),(330,13208337187768711503919),(333,126455716831366),(334,1891562427138105370),(336,113260906021007),(340,131402243891334),(341,9445602259984048185489),(347,32945590051500394952376348),(363,9445746397713320378420),(364,126035018141776923609833493),(367,1121527164670107745),(371,117658348609669),(373,37782510954693660795731988),(375,1013416031178530973),(376,36573806496007915330592807),(392,9150242659781671559209),(397,240188780772721991280060792854),(399,126035017979635242799349786),(411,123160269340877),(413,869298643609600157),(414,981897982156275784),(415,6678505071188846551193),(416,1139514621721690274),(420,5903674260050381250695),(422,127556302217379),(423,1711436584052219964),(424,32039670540121858879045636),(425,1139510222534189209),(428,138555177050236),(430,37783396443445744347193414),(437,869299742987010207),(438,69822882543159460287029401),(439,12886466718),(440,68009752068149049088393352),(443,4612122915425703477313),(447,16711688361),(455,1013396238090027156),(456,127007486189734),(457,1062977069368344687),(458,210015110283311),(459,31133566511758590756855849),(460,887298196832829572),(461,896305396087570564),(464,812120101569198641129231818822),(466,123708548587673),(467,31133566489232895031713823),(469,309521885637935054162676547644),(470,105559559241769),(471,8486529200182671515712),(473,125907840344228),(474,58337607564905675761115289),(478,1117015866312695895),(479,1026932878649892996),(480,1026937276696404100),(481,1026937276964839556),(484,9445872482559699771552),(486,136349643374645),(488,17614360247762339142214889415664353284),(489,4095636594410358423596),(490,465523892287826507657146433288890399424584),(491,8301904127414055993503),(493,1153027619224346784),(496,68010121102126211715899494),(497,8560325190828690899118),(498,999917328669073543),(499,29319698144468333557448726),(500,8486529181490973843486),(501,64381941411478204589310004),(502,70126184003803232857030790),(506,1032473428561973812063675949092),(508,255042247670922662602304987158),(510,123160269267102),(512,954878033323925636),(513,9445746396065462493337),(514,720663361822457991),(515,8117526774061730963588),(517,1134990677303009321),(522,15053020595190753755202),(524,923326993851793540),(526,115465033909141841289822287),(527,932334193106534532),(529,7748727257364615445190966279594066),(530,986377388634980484),(531,119860593524899),(533,309516445619338753120351690829),(534,4706086068665775854495779962298521),(536,8523427196880339017832),(537,37782510923154717831061533),(539,11275280409),(541,8486457129394494054484),(542,6641516992599805034512),(546,2535541389237047044021604480974876),(548,107598382910851810972803117),(550,633897237842002364171157274676),(551,7140240105511633487697038190837776),(552,285878490665709885073835227646596481786872550811713580),(553,2150170653798176453410861072367660),(555,9150598488138068787264),(556,7379346201161308053533),(557,8265109703064537825376),(558,120410952949910),(559,1008916273667170389),(560,131407076188334),(561,7859218298441911443601),(562,33551454981412405991817260),(563,16711983329),(564,299612925157454736733382107153),(568,106389051190796770332639261),(571,761199057473577093),(572,67103463518287554891948182),(573,255042247670936173401589596180),(574,623976489928893881094111174753),(575,633895426113624041646550417544),(576,138551351017593),(578,119860794826885),(579,9298064336191860449404),(589,12618036867212637823049),(590,9298127371192272715900),(594,60755606800598924652650560),(595,123709756727431),(597,9298059832589212917865),(598,716156463324733575),(601,138549740404857),(602,869287647755051080),(603,138555109113921),(605,9150598491985956544632),(620,8560329699926681919665),(631,1004404982089482395),(633,1026935627428962436),(641,12986944727089064181789),(648,5756068777312087449624),(650,633895426224322524335742435504),(655,139102583685172),(657,9334953320186674749492),(662,9334921801041160978591),(663,7707625167042290613445145379119177),(664,98966247579700),(665,1540281106246066198),(668,1135030266232471708),(671,36573843403009611417649184),(680,139098422444056),(682,309521886043736398337828888605),(686,11275280437),(693,905316444572688534),(712,37782990615084370416558153),(714,71637415128354257066598598),(720,240188780772721991280061104160),(727,106389051208817216156344337),(728,15503843529),(729,36573843412016810471006228),(733,9445795942258902958247),(734,7416352313389977116820),(738,3557105689),(739,1044962120633180246),(740,4219251281450241898250381701554310),(741,815235655193903188),(755,10939564084),(756,16711999681),(759,106389051217824415813468177),(771,210014909087809),(774,9150287705672744869909),(776,8412616123098266935360),(777,1040455223410761924),(781,32947139744644019507281964),(786,1135037413527748780),(791,1648378493358686254),(794,131407076245678),(795,16979877940),(796,37783396443450691880722449),(800,6641530496803094102081),(801,123709487833241),(803,1022569908321500267456127115305),(805,68916889154720540321357977),(810,309512818362206001125912772628),(812,16644571177),(814,564567458740417980666567925896),(830,1711436584052031547),(838,563001636642340924),(839,1139540462862344349),(846,869291495843684413),(847,497706303358270781672630829108),(850,77379554481079564081823796),(853,9445746386167710089369),(856,15717068780756244143063044),(857,1540284404713824326),(858,3547457),(859,1787965337157812228),(861,12618009843965539033119),(862,8412616123095850721344),(863,15384998937023700566036),(864,8412616116498780954676),(866,3547445),(867,117658348167263),(868,1067447680156934276),(869,3547409),(871,1008924524635447446),(872,3350805),(873,1866199586675050474065357273464840),(874,3547417),(875,33551491928950896100589612),(876,127008962560166),(877,3514653),(878,3547421),(879,3383583),(880,35560500139447252857475568723621740572),(882,3547423),(883,3350817),(885,3219749),(886,3252517),(888,3350821),(889,14499618272979467206722),(890,1783483730447679532),(891,1819512527466643500),(894,3579082729299831734292),(896,1026930671908069381),(898,4612122919272450531357),(899,9445746396066401747101),(900,66497856797758229383905413),(901,869298644079460514),(902,954862087519248519),(903,103366958002694580072947734),(904,905319743711641736),(905,13208413748962578186278),(906,3252549),(907,1022569908321500267456127115302),(910,3252585),(913,309511609399492882404789633044),(914,3481929),(915,13208332683068834390057),(916,14942340130748496445506),(918,87421443252359),(919,9150301217023463555192),(920,13208413752811003355174),(921,15385147562958430838861),(922,262470492148165809933201719312),(926,37782695435645196773670965),(928,959372834039341206),(930,116561118134325),(932,106389051217826615441072201),(937,623978908186181309048793268276),(938,869299193498804257),(940,25636356155),(941,80273342496875),(946,7674606730971398152334),(947,60754536731802367077326934),(949,1026900988382969956),(950,900800198816596040),(951,954843394345042004),(953,1032474637598514425730978979908),(954,3449189),(955,3481957),(956,563003285574426677),(957,968373436425642131),(959,3449191),(960,3481959),(962,864771401797632064),(967,1134987379439861884),(968,127558852403366),(970,87971199107205),(971,1860053722890649650),(972,963850593599782998),(974,684627416702812184),(975,1008886589873487968),(978,4612231011163079114812),(979,810728206269186100),(980,9150292209824074612856),(982,657604719426961424),(985,126035128795223068785541180),(986,4464575988282216226838),(990,1040455222470844551),(991,1117012568181407864),(998,711654512695975969),(1001,3579051200253008257049),(1002,1540278907021369375),(1005,37782916796577929780437024),(1006,255046177048825345263880806473),(1011,6678482547141717557264),(1013,123709756727446),(1018,54708505568571483967103049),(1020,1376296),(1023,208924121587804),(1032,210013029638203),(1037,716158662482231443),(1038,5903665252851260727429),(1041,9150346253019401756792),(1042,954873080286224471),(1049,761196308224704657),(1052,126035128849273411341033549),(1053,4612231014462419353688),(1054,106390084249006641368006681),(1057,37782990583554224618643488),(1058,711649014467035166),(1070,1116972980930379801),(1071,70126110207819738898407560),(1073,1035937876733272169),(1075,1013416029299310728),(1076,8376887734489157882420356874158084),(1077,126035128817741066922393660),(1078,8412616104406569263134),(1079,8560325196324369891464),(1081,31133566511758590756855830),(1083,4612231011162810671135),(1085,67705712652168438530211936),(1086,9445746393866908999839),(1088,76473708409852867841654809),(1089,981897982155816976),(1091,9445746390018014355616),(1093,99516742344728),(1094,8412670170691841892436),(1097,1040455223679312073),(1100,102762421323924269040902169),(1101,981897982155882520),(1102,12618117933655130808342),(1106,103366958029716727928528918),(1107,725165861937610782),(1110,9445602257235269116061),(1115,563016479713959967),(1123,77380550686333686760472748),(1126,1013431426489106595),(1135,9445602263832338890911),(1138,1711436584387518493),(1139,8412616116501197168692),(1140,14020088513049064284205),(1142,106389051217824415410806801),(1143,7047444454062500708488),(1146,255046176938117856474140295190),(1147,36875816589985437895344160),(1149,136352327729177),(1150,1139516821281816738),(1151,2109610786955935926285395390889992),(1152,59157542297214160414181783057531052100),(1154,77378373754332164943773841),(1155,2150128559605231334346751075393563),(1156,8458230324885248585012813404741700),(1171,106115355779234),(1178,8043748802220925706402),(1184,58337681405932862709162129),(1189,77379554359460933263442077),(1193,71939646596761015184359593),(1198,869283245211238424),(1199,869283249036984348),(1201,954873080286290009),(1202,2535603288354815978322932972199996),(1203,8265105220903373578304),(1204,1008923978503233625),(1205,99517413433477),(1206,9297920205609078169724),(1207,210015110283326),(1208,210015110283295),(1209,12617996333166656921622),(1211,940937193163728710173769506884),(1213,1139516821281841314),(1214,3416421),(1215,3383639),(1216,210015110307871),(1217,3416445),(1218,105565196853300),(1219,309521886043776935682948923424),(1220,309521885785522518650746675232),(1221,131401304367238),(1222,12617996333166656643094),(1223,8560329683981280026786),(1225,3383679),(1226,3137917),(1227,4612100397426023039007),(1228,1535796200598241372),(1229,56494340006368608151984496294695583748),(1230,262470492037476332793191841836),(1231,1013428127551529110),(1232,8486529178192438960152),(1233,1035953272043544681),(1234,12147720312),(1235,869282149525799048),(1236,13208364209916567396422),(1238,9335065917328211648665),(1239,2048763558749591434808852929445961),(1240,6641544022998964535348),(1241,1866130252360779871084523250941964),(1242,274854729019115366590001463342),(1243,869283249036984350),(1244,5645379301272462032926),(1245,262463237744553761983627837444),(1249,15237560095721581633618),(1251,16979525732),(1252,74961702832839809687953528),(1253,139098422149144),(1254,3416405),(1256,115465033841591145481297942),(1257,3514721),(1259,210015110414430),(1260,3449173),(1261,9298059812248247607377),(1262,8264902537481343279200),(1263,240188176162224716727684694036),(1264,136352327729205),(1265,9445795942809799827632),(1266,210015110414398),(1267,633901471001066598317803561132),(1268,761196308224721041),(1270,869283249036443676),(1271,6235715655576512020613),(1272,689132662241525788),(1275,262470492037476332790507159556),(1276,990909029768831124),(1277,1153027620096778400),(1278,126034243351507530727178313),(1279,1153045214430568608),(1280,299612925157463743932972400669),(1281,7379386762146062336052),(1282,16711122996),(1283,9150274193224595308596),(1284,123709488226505),(1285,16979525716),(1286,12544457057050414456900),(1289,1044962121572753543),(1290,1117002664724045849),(1291,136902620020788),(1292,109959216431156),(1293,1153027620231151785),(1294,7933005284632488460420),(1295,105563317338165),(1296,7822230220958086635652),(1297,4612122918174616723516),(1298,684627416702812213),(1299,1117009261793714201),(1300,9445746396615688069273),(1302,1044947826982305928),(1303,846776246755074181),(1304,1116972980930379896),(1305,5756068766866458976280),(1306,118210990170247),(1307,127555161366691),(1309,3514709),(1310,9297843613625530097688),(1311,6641553030194527731764),(1312,7895931627206777421888),(1313,1044941227764777096),(1314,9445795938959898312873),(1316,3449209),(1317,123158187999285),(1319,123709488226439),(1320,3383655),(1321,210013231210558),(1323,54708505568571483497242653),(1324,905329639316308121),(1325,1040442026653720711),(1326,8781695137908314874032),(1328,981897982156111924),(1329,9445746381771072995481),(1330,8560158544446727987336),(1331,1153027620230996128),(1332,963886881912594521),(1333,54709280390386419569008733),(1334,869294244422164616),(1337,905329639316308104),(1338,9445872482559699689625),(1339,141304223694912),(1340,1376309),(1341,208915598639164),(1342,117659019165749),(1343,117660629778485),(1345,208915598770236),(1346,990909029500002437),(1347,7822320306140880773172),(1349,905316444572688532),(1350,7084252354570109820981),(1351,869298093920936096),(1352,125907236135081),(1353,107598382910852910686052425),(1355,720662262310830213),(1356,3449175),(1357,1720443784515035223),(1358,3449161),(1359,5192871331931180512407868379775136),(1361,1878069772278267964),(1362,102762421346446116274118676),(1363,309521885637926044763861516320),(1368,812120101421584147895967621137),(1369,633883637647874614081497596063),(1370,4612122918174683955231),(1371,3514711),(1372,136901277941812),(1373,208915598770268),(1374,102762273731957281459183645),(1376,3514697),(1378,102762421323925919114084425),(1379,3547447),(1380,77380587377125211902304409),(1382,12987449133546133454880),(1383,9150485859658302169097),(1384,940937193163656650380506791956),(1386,309521886043754414385807376404),(1388,9150287688079015387221),(1389,14610298737421724516418),(1390,87971199082632),(1391,1116979577060253719),(1392,240186967125702113058630115348),(1393,12819210398),(1394,255042247670922662602304987167),(1397,7416311779893550694533),(1399,29319845722928921512034336),(1400,240188780625143531241661005846),(1401,2535603290470768222057908778188873),(1402,63473172402018691619650015179443634207),(1403,13134550211474074664996),(1404,66499000599473590939918484),(1406,1157563659410440256),(1407,102763306745121808962527252),(1409,7416311777694326096007),(1411,102763306749625409193877529),(1413,1013420430366113928),(1415,720660063086321799),(1416,123709488226502),(1419,102763306749625409194074141),(1421,8301994206003068993669),(1423,8412417925680925843484),(1424,66497856775238581576958099),(1426,31133234447846165530722324),(1428,210015110225951),(1429,7896071221203576725568),(1430,16712007905),(1431,1153027620231045280),(1432,1135011022027219100),(1433,8486403092796035375156),(1434,905311496569036933),(1435,105563317805080),(1436,309517654471344368206515503124),(1438,54708505568571484302647369),(1439,53199193144132843315757192),(1440,1013397887357468807),(1441,959377231817392261),(1442,968373436358566035),(1443,2535603290470878943056945564057636),(1444,16711999713),(1445,1044928033221836824),(1446,9445746393866841956512),(1447,37782510954696409776373792),(1448,136902151053475),(1449,37783396443445744883957789),(1451,562998337772101663),(1452,4612231011163213332542),(1453,103366240837765),(1454,103366958029716727928602697),(1455,15385134050510213890067),(1456,16644472873),(1457,1116972980930379817),(1459,136353669611561),(1460,9298167940976408625307),(1461,15638208713),(1462,180877783793752),(1465,1153027619627049120),(1468,16711950537),(1469,13134563722822712729673),(1470,12986944727089064615968),(1471,8486470657788112715910),(1472,869298644079485090),(1473,9150589481488032718968),(1474,62871559003799854209179781),(1475,1843368),(1476,1711436584052023325),(1477,9150553421901131186296),(1478,2040033),(1481,968391028141875336),(1482,12080840825),(1484,1573027),(1485,12147720276),(1486,1071984270166909129),(1487,8560194582591139094664),(1488,812120101421584151194838286344),(1489,108312969494662),(1490,12986944727638819995679),(1492,6973432276343065378904),(1493,123709420404822),(1494,900803496478711893),(1495,864771401797632121),(1496,12886237305),(1497,7674638256168252850309),(1498,905332389907341448),(1499,8560329699926614810760),(1500,1040449725382860936),(1501,114852565098905084663398469),(1503,37782510945687011431252000),(1504,37782510945687009619083295),(1505,14942340134597927993410),(1506,14610298741271156064322),(1507,106389051190801168647585809),(1508,12544200349672429223955),(1509,7822068058931142991945),(1511,262472608284849956900372332588),(1512,77379074744117759553290256),(1513,8560226111637156855941),(1514,9445764404416926318761),(1515,70126110207819738898301060),(1516,1044949476249747589),(1517,240188780772721990180549165076),(1518,7674750867053080666247),(1519,36876296218843253006073888),(1520,10773132750418941878293),(1521,107599010100150317097787465),(1522,7932820615056929751176),(1524,7221260807318735326679160785797124),(1525,102762421323925919113617413),(1527,36573843403010711197777952),(1528,15638241505),(1529,1720442134777831503),(1531,1116972980930379829),(1533,16712007873),(1534,16711753921),(1536,1026919682832375940),(1538,106390084249006641502658592),(1539,12544222866020157857817),(1540,1693419987257720905),(1541,905323041642455173),(1542,105016045453470),(1543,2535576054278599099717986134999084),(1544,7932910683750807928884),(1546,105565196288041),(1547,8301904120816382148741),(1548,1693419987324805193),(1550,968361891486441608),(1552,29319845722928921511714845),(1554,1153045214564942025),(1556,1376377),(1560,1711436584052072477),(1562,1031427680908943508),(1568,1013416029299327124),(1570,869282149525799060),(1574,905316444102901908),(1576,6235715653377287422097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677564 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f40a28b6d033d 0x121c48d84e30956 0x24ac06c8939093a 0x67e0c082150ce2) (w 0x67c4a28c410901 0x24e40c08215093a 0x606338892b01b2 0x6040cfc66512c1)) (q (w 0x246c271853e8303 0x276c0f6848088fb 0x19944b084ab08fa 0x24ac2868487035e) (w 0x60407e88370ce2 0x238c33284b688fb 0x11f623e894503e2 0x120624b84990151))) (q (q (w 0x12744b6847d0299 0x24e40c0810101e6 0x606338892b01b2 0x11f625484810945) (w 0x2aa0c0c1810965 0x6040cf40ab825e 0x67e2fb865c8303 0x53a240c0491175)) (q (w 0x112c312448781fe 0x9d454144938516 0x9d64c1897d0c32 0x15dc3d28173016d) (w 0x274c5248501053a 0xa762a384d30f56 0x22f224ec5470729 0x134c3fd88bb006a)))) (q (q (q (w 0x1a7a255c4ed09be 0x1fec40f843d0156 0x6bc45c81b9036e 0x19cc0238c14887b) (w 0x120225bcb610967 0xf1c5d044818a16 0x16e339805a89db 0x2f4a143c2c3050d)) (q (w 0x304429842c380ee 0x13d633980471166 0x13843fd80f11899 0x20fc32081bd11ee) (w 0x13d4261845d0a82 0x1241ad88bb0a16 0x22fc43089350cf2 0x11c4598a05171a))) (q (q (w 0x13de1ef87a70ce6 0x20f227cc1d10ad5 0x274c27c87fb0396 0xff434a86410f8e) (w 0x22ec261850b0a82 0x19e4024835b09ea 0x22cc5028b8d117e 0x13de27b8673008e)) (q (w 0x13dc27cc4f50989 0x4c40b1883e89ef 0x123c3eb81cd097e 0x22cc5ec8a2d08d6) (w 0x22ec2858673008e 0x2e3445f8a050092 0x1fec07d8c4c89ff 0x12f432088f709c2))))) (q (q (q (q (w 0x22cc1ad86790a82 0x22ec2858673008e 0x2e3445f8a050092 0x4c4235811689c3) (w 0x4b4437883f006e 0x281402488bb0a16 0x130c1ee8b8d117e 0x180c03b84ff09c2)) (q (w 0x8a42dc411789ee 0x22cc08b85308453 0xb0a08bc673008e 0x572161c00f090a) (w 0xb0c08b804d037a 0x11c45984ff07b2 0x180c5c688bf0ce6 0x23da026c4f700ee))) (q (q (w 0x14c208bc1bd0a9a 0x11c45984c3025a 0x20fc47b85410ce6 0x2a1c45d850b022e) (w 0x19e41ad804d0092 0x22cc5c688bf140a 0x27ba0aec673008e 0x7143fd881f025a)) (q (w 0x45c41f815d0396 0xd6c45d8a870a16 0x2e3445f86790092 0x19cc02388b3140a) (w 0xd43fd415d809a 0xd645c8a8709d6 0x2e3445f84811409 0x45e1af81168587)))) (q (q (q (w 0xf660ae84f50985 0x7343fd89e90fad 0xd6c47b81af0396 0x22cc50284bd0cf2) (w 0xd41618673008e 0x15045c688bf009a 0xd60ae84f907b2 0xd601a84b3112d)) (q (w 0x207c41f885f0b79 0xddc0e48117078a 0x11c45986790a8e 0x142c02d87fb0ce6) (w 0x22f445d84c9140a 0x180c5c688bf006a 0x1984460404d8b26 0x12dc44b404d809a))) (q (q (w 0x1fc331804c82bb 0x1fec45c84b3112e 0x17c39c404d80b6 0x2ae42858495158a) (w 0x19cc02388b3140a 0xd445e804d09a2 0x19844608b8d117e 0x2aec15b868a806b)) (q (w 0x138c60440478cf2 0x16e236857a809b 0x12a4460839d1521 0xd446484ab154a) (w 0x15cc217868680bf 0x2d0c1f541c98a1e 0x123c03242c3989a 0x1dc08640658596)))))) (q (q (q (q (q (w 0x1f5c2a688ec821b 0x12ac0ed81ed107e 0x26c21ecc0351192 0xbca1f5c1db08ee) (w 0x1f0c5638a99131a 0x26041b3842f8f92 0x88c08783eb107e 0x1fc52c82c304aa)) (q (w 0x22cc1638b9514b6 0x17446584ab0602 0x22f42a380351192 0x57430088bf0092) (w 0xee41db8c008587 0x296412a83ed046a 0x1fc30082c70022 0x22cc0ae82c3172a))) (q (q (w 0xd446480490602 0xb1c08689b08587 0x35c2cc8c451182 0x1ce455d84a30942) (w 0x125428584ab0f62 0x22dc41f80910b9a 0x22ec18387fb1166 0x232c180815d0586)) (q (w 0xd446488bf00ba 0x12ac24a85471386 0x22ec33c80351192 0x17446588bf0586) (w 0x5ce0b98284821b 0x153447b81bb0879 0x22cc0d3883f06ce 0x12ac5ca830100fe)))) (q (q (q (w 0xfbc01a88c902ba 0xb0c45d850b0cf2 0x22f402e88cb117e 0x11e41aa405d821a) (w 0x6a4530842d0646 0x275c5e185410852 0x22d446283d30dee 0xb1c1c2805d117e)) (q (w 0x76c53386a31196 0xc04459815d172a 0x1922086c0351192 0x275c24586270c42) (w 0x6a4056854102c6 0x263c1328323034a 0x274c02c810d04de 0x1a2c3d887b91326))) (q (q (w 0x1a8c19388cb0cf2 0xb1c53380bb070a 0x17344738b330baa 0x22e445f84ab10c2) (w 0x574008804900ba 0x4b41b2836106ae 0x22cc1b3883f03b6 0xd44648b950602)) (q (w 0xe143518752821b 0x22fc25582c714ce 0x58e0ae80351192 0xd9c41f81db021a) (w 0xc044598b9506ae 0x1132086c0351192 0xe342c988fd054e 0x218446586a30002))))) (q (q (q (q (w 0x22cc1638307117e 0x57401a88c90602 0xe7454886c08587 0x14c3eb847507fe) (w 0x17c06b814518a2 0x260441f812d06d6 0x274c1ec81630586 0x1eac4e689931582)) (q (w 0x218433a87a30f42 0x22e445f815d0956 0x2e5402488bb00ba 0xd446483011166) (w 0xa341be8bd480bf 0x2a4421680310872 0x58e16386230426 0x11d43eb81af0ec9))) (q (q (w 0x2ad4057846b11ee 0x263c41f82650a9a 0x12ac430816306d6 0x22e445f80351192) (w 0x19e40ae801100ba 0xfcc3aa886a8023 0x153455a87c111ee 0x2882057c6791302)) (q (w 0x314419d82550066 0x170c150822f00f2 0x150431381ab0352 0x1ec44c9896f0d26) (w 0x76c1c283270d16 0x44057883f025a 0x22fc25588610cf2 0x2e5402488bb1172)))) (q (q (q (w 0x22cc16385cd021a 0x2ccc05d815d0602 0x232402e805f11ce 0x148c4654011806a) (w 0xd4464805f0022 0x1a3c4c2401180ba 0x142c286881f1196 0x22fc00884fd1176)) (q (w 0x17e01a88c90092 0x4e400f82570005 0x232c30a861f0002 0x4445d805f0a16) (w 0x1c5a000c049117e 0x144c370400385e2 0x14c2bd81fd035e 0x5740718ac109da))) (q (q (w 0x26d41e384b9021e 0x724180829d0006 0x1eac4e987a31306 0xd944c98a9b0cf2) (w 0x22e446288b516b2 0x19d43d0897f00ba 0x22f42a3851f1196 0x232445f84ab0002)) (q (w 0xc4da846d006a 0x264c4e981c91536 0x1eac14e83651306 0x19d45ac87a30f42) (w 0x22e425588b5118a 0x232c18086790a8e 0x22f401a88c90a3e 0xe45f805d0002))))))) (q (q (q (q (q (q (w 0x22ec001866d11cd 0x22f428f88cb019a 0x22fc02e88b90002 0x1b22000c0351192) (w 0x1a8401540038516 0x2322008c0010a3e 0x8d200fc035130a 0x5640bf402b808a)) (q (w 0x401a88c90ab6 0x17340f48b328093 0x135c09d804906e6 0x7fc45e84890266) (w 0x1a2c27e86a50b1a 0xc9c34a87c11306 0xe341ab83211172 0x2e1c1638a670226))) (q (q (w 0xb5c46585410cf2 0x2fc3fd8a3f0022 0x232400f83750d5a 0x6000856f006a) (w 0x24d2008c3dd02cd 0x10fc04d401f884e 0x97415988ef018a 0xe245c0838a806b)) (q (w 0x1b1c5a740498d52 0x6bc1ab84df00bb 0x6041ba8a410a26 0x24740f2882b0cd6) (w 0x1b4486405f8ce2 0x144c02f893717fa 0x2904425882b0fc6 0x4940d781e503da)))) (q (q (q (w 0xdd443c8a1b13f6 0x2f0202fc66b0302 0x212c338851312d2 0x6bc0ed81f11482) (w 0xd14415832706ea 0x60402f821d126e 0x2a7c463409b8cd6 0x2472057c343058e)) (q (w 0x17e44978a570ce2 0xa9c52c890d015e 0x24dc04d838b07b6 0xd14385882b043a) (w 0x19ac0c0887900be 0x173c498405f858e 0xc9c19c87a506da 0x6dc1b388f68137))) (q (q (w 0x212c2858679015f 0x17243f140bf8d8e 0x2ad40dd85b108d6 0x24c4025835700ba) (w 0x173c0a48385151e 0x20ac05b80fd03ca 0xed442586c7017e 0x29cc3008a650136)) (q (w 0x21e459e890d00fe 0xb1c1ba82d51266 0x142c354893712d2 0x19ac0c08671123a) (w 0x12e02f86ad125a 0x12e025866f125d 0x202ec70b0001 0x293c00a405f868e))))) (q (q (q (q (w 0xd8418f409b894e 0x24aa05bc68105a2 0x2e459f40bf8a1a 0x149457c40b98676) (w 0x151c20e83d481c7 0x2af43298aa6821b 0x15f43af89cd0666 0x1f1c4c041258a16)) (q (w 0x1de406c4133956e 0xbdc44f413b826e 0x19dc2ff86731432 0xd9c38241598d52) (w 0x58e034840482bb 0x24aa0accbfd02b1 0x128a0bfc93901b2 0xa7c11a41a98a16))) (q (q (w 0x84e2a382ea83d3 0xca414b803f1375 0x37c07588f70662 0x19e45df88430636) (w 0x12542a3821315de 0x14a44fc40df8a16 0x3cc0948c4c81d7 0xa2e26f8a0084af)) (q (w 0x189214fc2cf16bd 0x139c48e42a1888e 0x68c41442b389b6 0x17ac2e342c39056) (w 0xb5e1658370859f 0x72422881910509 0x15345ac88110aee 0x274c3d089930cf2)))) (q (q (q (w 0x260c55d82790f56 0x142c26f86750f46 0xbae0c088148323 0x264c4e981c908a1) (w 0x1e843d5829d1306 0x19d419a832b0f46 0x144c33c84d30f4a 0x86e10d8a2e853b)) (q (w 0xbc65ac869d0f49 0xc7e28585131051 0x303a0c3c601030d 0x4dc49643238a1e) (w 0xd1c5e082ea8663 0x13744d74347864e 0xdc60e180c286db 0xdce3e18a990971))) (q (q (w 0x11fa1becaa30e8d 0x151c1b643b7891a 0x1194345436d892a 0x1ee44b78a9b072a) (w 0x186439c8a3b1326 0x12542368af3158a 0x142c33c854706da 0x13240d4436d89ba)) (q (w 0xf1e09b80d9092a 0x1e420c2cb690309 0x19ec1d543d5845e 0x199400043d98a02) (w 0x234a1f5c2f507b7 0xfb633183eb0bd2 0x2d241ffc3eb11ad 0x220ec5e9080b)))))) (q (q (q (q (q (w 0x2342216c66514fe 0x1cf41e2816705ea 0x5fc216863b019a 0xb7c33b80010cbe) (w 0x127c2f885a70cca 0x59e20e85e907da 0x151c51183790889 0x5bc1bcc50b00c6)) (q (w 0x205440385e90ffa 0xfb424f81670472 0xcbc511416f883a 0x2054285816f0fe2) (w 0x59c3fe8239100e 0xfb424f85e9083a 0xfac2f487fc82cf 0x5244e68a0c82df))) (q (q (w 0xdbc349812d0f82 0xb74254423986ae 0x1a4c3e089cd0f66 0xe8c26e86790a16) (w 0x3444c581a485bb 0x1e540a480790f0a 0x4b43138239029a 0x130c2a08843035e)) (q (w 0xb741b38841025a 0x142c31384dd0746 0x4446840d18cf2 0x18ec46c88e301a2) (w 0x197c33083ed0bd2 0x284c33b86650002 0x17c40b3816f05be 0x462f4840507d6)))) (q (q (q (w 0x29e2068c331123d 0x19c400040118022 0x2ac41fa872082cf 0x4600883da82df) (w 0x2ba0d2c9010001 0x19e408b40af8a9a 0x2424193886a822f 0x71457042398a16)) (q (w 0x14640708ad485bb 0x234c09b88d481c3 0x4417c83da85bf 0xcc60ac88d08023) (w 0xdbe4bf89930845 0x1254264850b0941 0x4dc57f80d887db 0xa1e1438bb2880b))) (q (q (w 0x1a621a2c3450001 0x4b4622441d8dae 0x142c0c887a48847 0xa144ce419189be) (w 0x5ae2f5816a850b 0x10b61c5897b0711 0x207ec0fd0001 0x2443418b9b05f6)) (q (w 0xacc0898804887b 0x2089c96914d2 0x1eec56842b38cd6 0x1b740be443f8e86) (w 0x221fc519087e 0x25ac00042118422 0xce619c8000888b 0x21a1c3430001))))) (q (q (q (q (w 0xba40004105820a 0x41e083800085d3 0x207bc0f70001 0x40400040f381e6) (w 0x111e33780008203 0xd5210ac2150001 0x85c000435585aa 0x88616a8220842f)) (q (w 0x2172c2e50001 0x29b4000444d934a 0x1196532800088a3 0x2236cb730001) (w 0xd04000447796b6 0x11e648280008683 0x223fc2d51661 0x24240004481968a))) (q (q (w 0x122e5e88000890b 0x2155c2ab0001 0x30d400044a19816 0x5b60b68000894f) (w 0x2255c5cb0001 0x1fd400044b38ef6 0x136e16a870c896f 0x2270cb3d0001)) (q (w 0xbbc00044eb8c96 0x13b63f3800085df 0x204bc0970001 0xcfc00044f5935a) (w 0xd4e1a98000867f 0x2252c4a50001 0x29ac00043d787ae 0x42e16a810a89ef)))) (q (q (q (w 0x216ac88b0001 0x7e4000446388c6 0x6060c0800083f3 0x227cca570001) (w 0x12400042eb85d6 0x12e02580008093 0x210dc21b0001 0x61c000425784ae)) (q (w 0xd1e1a38000830f 0x248a000c2390001 0x246211cc9290022 0x2e1a27fc937016a) (w 0x67c20845059516 0x7c424686ad13fe 0xbec0258806833f 0x14265c38507860e))) (q (q (w 0x24c2283c5071145 0x163228bc239026e 0x2d3425d87071392 0x9e013805c8977) (w 0x59a28dc1f10941 0x198c4aa851f85f6 0x28241f088930a43 0xec4309852087c3)) (q (w 0x2f7426243e187c2 0x9a41cd452187be 0x148e09c8a8501ea 0x2a1407a82690831) (w 0x147c1e645278272 0x148429381670cc6 0xf8407584830762 0x67427d800e81d7)))))))) (q (q (q (q (q (q (q (w 0x3ac50484c30216 0x42c24685848217 0x67618088d88217 0x1312241c307166d) (w 0x26c09a87eb003e 0x4d6075801f9412 0x33c4cf87eb0031 0x42c0b340cf81d6)) (q (w 0x33e06781350ac2 0xe6426281411615 0x2a14075809b0a46 0xf8409c826901ea) (w 0x7c24681d68217 0x3ac08580cf01f2 0xee43318bf6803f 0x7c04d8167095e))) (q (q (w 0x34c27d401f81d6 0x7c00c855b0986 0x2bd200fc0eb1412 0x2c4400c409b8cf2) (w 0x5c294851d126a 0xb1c52240cf803e 0x2dac20440d38d5a 0x2334007839b0732)) (q (w 0x33c2468a09002a 0x7e00f851d0a52 0x33e24686ad10f9 0x1122075cb8d1251) (w 0x4dc06c40f984e6 0x42e18388e081b3 0x36209ac2c31069 0x12c4514141916e)))) (q (q (q (w 0x75e27588348097 0x7fa139c1b71749 0x7fe20b84210a7a 0x53c09781011461) (w 0xb0e2598823029a 0x1a40a3c12f028d 0xf86351842c8773 0x1a8c216852d11bd)) (q (w 0x23541f589368813 0xf8e1f183c287d7 0x2bda210c2050ca9 0x1aa41f5442d8eee) (w 0x87649b821d126e 0x24da1f5c9cd1549 0x87453e444987b6 0x3f40a7421d8892))) (q (q (w 0x874182804a8893 0xf5a257c8d50097 0x124c06341e183c2 0xe00180c087af) (w 0x264c4bf854713a1 0xa762a3829c8183 0x51a249c3c5098d 0x8fc06c406180c2)) (q (w 0xc42208184828f 0xde406c41858a72 0x2eac09b8508847f 0x1dfc4d44379826e) (w 0x13ee571838689d7 0x142648c88a5126d 0x3aa28ec2fb0aa1 0xbec28e802906f2))))) (q (q (q (q (w 0x2522075c2f90cd2 0x2e1a1bcc91516f6 0x223227ac0eb09ea 0xc1c494451d888e) (w 0x141e28389368a3f 0x14865d68a151025 0xaca291c21505d1 0xc0449b40eb81d6)) (q (w 0x23ec409452791aa 0xbd432f88e08a5b 0xacc17d82b301d6 0x1744216873e8a63) (w 0x362216caa50746 0x13a45ac4537819a 0x176c40144e98a9a 0x174454945399016))) (q (q (w 0xc7c05f88368a77 0x4960e18124817f 0x25da0c2c1850319 0x250a29ec9cd1306) (w 0x243a2a2c3db1852 0x6042a284f90e22 0xf6c02f805d1286 0x247c006803705d2)) (q (w 0x24ec080814f12be 0x156411589f6806f 0x25c4389815302ae 0x29444c9893d02f6) (w 0x1eec3d883dd0dba 0xf1427c868b121e 0x10a41fe8943097e 0x2641ed85190cf2)))) (q (q (q (w 0x17c1a180830302 0x18c1748039064e 0x108c426893f003a 0x257c0f681af08a2) (w 0x250a01cc101029e 0x8542a2408387b6 0xdc48f893b0072 0xe612a87f8806f)) (q (w 0x1e9201bc447006d 0x146404184e30bc2 0xd144878181105a 0x1d43fc832700be) (w 0x2c01b89dd08ee 0xde0b3804b123e 0x2e1a03ac9270715 0xde0808037182e))) (q (q (w 0x20427e8ba913f5 0x2d642a081ef0b0e 0x1daa040c6ad03e2 0x6a04cc5db088e) (w 0x27ec177832716a6 0x2e1c04c84e30d5a 0x28c43b780290302 0x54e0f884b307b6)) (q (w 0x54c3b686ab170d 0x54e0f884b30d5a 0x1e7a0bdc34505d1 0x12c01b81530966) (w 0x76c36741ef82ce 0x1e7c22d816d03de 0x12c0b3803702a6 0x111c3008bd6806f)))))) (q (q (q (q (q (w 0x13448780691852 0x15044b887c31492 0x24f44db80090982 0x247c1ed89430086) (w 0x264c04d4153825e 0x1e841b3832b066a 0x1342ea87a506ba 0xf141ef890f09c6)) (q (w 0x1464021893d02a6 0x257c4db812f00c6 0x10e48f83db1286 0x10c026c2b30301) (w 0x10e0b3804b006e 0x51404dc0671851 0x13e449d41539286 0x243c15984470302))) (q (q (w 0x54c07e882d1286 0x4bc48f83db0156 0x7be16387f882a7 0x59c01b804302a5) (w 0xad41c640438096 0x7c45a041538d5a 0x12c01b812f0086 0x10e4c08848806f)) (q (w 0x1f3a15ac2691109 0x3f40bd42ef9302 0x86e1a1821a82f7 0x14fa1aec35709d1) (w 0xff60d781ed1796 0x211a22dc1db17c9 0x143413944bf8322 0x137c417884f0a8b)))) (q (q (q (w 0x211c13988268a9f 0x85450e8bd684e7 0x180425a8a43088e 0x95e1f7825700fe) (w 0x264285847508d1 0x1db43b787ad108a 0xc7c3d2446992c6 0x290c0bd83270b9a)) (q (w 0x258c08082150a46 0xcd436b44b582ce 0x125c1cf85b51712 0x12a42d9882f128e) (w 0x260c4e684b70946 0x19d43d08a510f46 0x18ac5e782f0873f 0x2e2419a87310c2e))) (q (q (w 0x248449183fd1576 0x2944031839f1052 0x1e8c4c187ff0f42 0xbc6341831f0cea) (w 0x2fcc01d870106a1 0x128c25486791072 0x280c48889130eda 0xba406b80f305e2)) (q (w 0x264c3ff87a5064e 0x1e8c3d089cd1306 0x17b42fc82230cea 0x258c1638a43049a) (w 0x12c12b84b50d06 0xdc6148167063e 0x10c25b854e85e3 0x1e9419383b504e6))))) (q (q (q (q (w 0x1e843d5899313a6 0x10e18f89630cea 0xbc41008211042e 0x12c0b38257058e) (w 0x209a139c0371852 0xed443680af163e 0x268c10486790672 0x119412a8253042e)) (q (w 0xc7c13985cd146e 0x12c12b8963058e 0x82601b8c2902ce 0x1db43b584b70edd) (w 0x514094812f09ee 0x3f41a281e5094e 0x59c12b84b50412 0x1340258c29006e))) (q (q (w 0x11a4367816c8413 0x76c0a182b30302 0x19c2b7816704ae 0x268a0a1c07900e6) (w 0x9241928043131e 0xb1c17483850422 0x5b400b816704ae 0x21b2139c0f3088e)) (q (w 0x9cc1a18043068e 0x95c4b182c70272 0x111c00b814302ce 0x211404c819085e3) (w 0x632192c76f0eda 0x192415086250896 0xa9c4d1853f08d6 0x844124826d131e)))) (q (q (q (w 0xd140bd815f070a 0x3cc0b6844705e2 0xb1c0318325002e 0x19c0b3825712c6) (w 0x30a4104814300e6 0x6360c080370096 0x4e416a80fd012d 0x17341ea89a2812f)) (q (w 0x9cc1a1805d0086 0x59c12b82c7088e 0xb5604b81810286 0x1db43d680990c71) (w 0x5c16a42f18036 0x95c0c6809705e2 0x19c025803702ce 0x30a4104807900e6))) (q (q (w 0x70c276418d8302 0x116441342d5905e 0x10c44682d5096e 0x5c22382730686) (w 0x95c163809705e2 0x1e4039806702ce 0x12fc48540438286 0xbbc0dd884e84e7)) (q (w 0x13a442442d587ea 0x1e844c9827305aa 0xd5c4d186750f46 0x8141088249131e) (w 0xd140bd815f070a 0x1f3400b816d088e 0x6040c68043064a 0x95c4b182c700c6))))))) (q (q (q (q (q (q (w 0x1e4039806702ce 0xdc61482090286 0xe12021c2b30096 0x1474485884906ba) (w 0x142c1a281e5012e 0x10c1598181017e 0x59c02582c704ae 0x209a021c0371852)) (q (w 0x3120a1c90b0a1a 0x192403c80610552 0x11ac23a85cd0fda 0x14f455a80010c2a) (w 0x26041d1850b0f82 0xacc42b894d0302 0xd140f28097094e 0x24a426e82c701fa))) (q (q (w 0x59c12b83db1232 0x143426e80ae80c3 0x215c0ed82c2812f 0x59c4948679012e) (w 0x24640308835089a 0x10c025825707b6 0x28c2030c03702ce 0x253204bc0ab0966)) (q (w 0x215a0afc043088e 0x264c0c6c4231302 0x20d4289868b0f62 0x19e40808327068a) (w 0x43e089808413 0x95e2ef84dd0746 0x11cc1b383350141 0x274c2bc87ed0d16)))) (q (q (q (w 0x20d408786e51306 0x1f043e381af03da 0x1284228814b0f92 0x153412b8919031a) (w 0x24a422d850b10ae 0x19e4104816708ee 0x256401b804b00c6 0x1fe422681010086)) (q (w 0x2874262418d8086 0x4bc44882099232 0x11d44ef42739462 0x9cc161c4dd0746) (w 0x35c079850d0386 0xdc0bd82e9106a 0x10c02581671252 0x4bc161820882f7))) (q (q (w 0x20d4518850d0386 0xdc06b80fd01e6 0x12c0b389291122 0x57c021818d0fda) (w 0x4bc518420980c2 0x8240a542d58252 0x10c0c6804b05aa 0x75a104c15f00c2)) (q (w 0x5ba0ebc4fd0a1a 0x5be2ef84dd0746 0xbbe21184ef0985 0x5b417781db02c9) (w 0x25c03481e51462 0x984104816f1232 0x1fe40bd8205043e 0x59c49481d705aa))))) (q (q (q (q (w 0x57c2c9804b031a 0x10c3f6803700c2 0x13741d18ab080d3 0x76c04b89190bbe) (w 0x264c54e898110ae 0x19e434587b10f6e 0x1a4193805f0302 0x24a40eb87f90fda)) (q (w 0x164c025818d02ce 0xdc021806102be 0x26742a0875880d3 0x3b41038be30356) (w 0x125c3ba836b014a 0x215c39087c10cae 0x95c43589650f6e 0x20d414786790d16))) (q (q (w 0xd141a1805d0302 0x2564031832700be 0x13742ef81ed1122 0xb2c1da40ed8746) (w 0x27643ba81a482cb 0x3cc0518a3082db 0xfec029845b018a 0xb5401e849308d6)) (q (w 0x7b404b891909ba 0x12c0b38929006e 0x73c566403d8086 0x1b5c3028b890c92) (w 0x1b9c38d803d0b4e 0x185430b84150de6 0x1a4c2a086270a5e 0x18c0c0867912de)))) (q (q (q (w 0x2c44ac83750272 0x1edc3af80590e42 0x294c15f826f02da 0x594130894106ae) (w 0x12143e0818f1122 0x1fe42ef82d501da 0x13741d1859303ae 0x1a40f680971232)) (q (w 0x6340b38929006e 0x10c025806102be 0x95c026403d8566 0x25c48c803d10ae) (w 0x59c494806903da 0xdc025815f031a 0xf6c03087f90086 0xf60f68b0e806f))) (q (q (w 0x25ca021c3ed01b1 0xa5c142404b821e 0x9e41b1819308aa 0x2efc4c488570ebe) (w 0x23dc5ef831b0b42 0x6bc0ed8c050fb6 0x1254285890312b2 0x1862a386790992)) (q (w 0x115414b83d107a5 0x16845df8279063a 0x142c3ed88f717be 0x151c33c84c9092a) (w 0xcdc39781aa80d3 0xdc2588027050e 0x1740528339068a 0x24a2013c1db1122)))))) (q (q (q (q (q (w 0x13245df409782ce 0xdc0e180970147 0xd1441a8513064e 0xeaa052c05f12c2) (w 0x9c235848f077a 0x19e428980a50fda 0xd0c4b0883506d6 0x2244193805f068a)) (q (w 0x9e01b85470ade 0x2960ed872f0291 0x242076c12b1605 0x57e3b5876f0bba) (w 0x1fe410d83050149 0xba410083b50422 0xed2052c2e904f6 0xba41008211058e))) (q (q (w 0x59422380a482cb 0x29423b814e814b 0x39c03440a583b6 0x247c2a4884880d3) (w 0x5b643b884882cb 0x24a20b7c1a30a3a 0x12c40b7817b89fe 0x20940bd416f806e)) (q (w 0x12c41ed816702de 0x5be1598181006e 0xba410082190149 0x64e1828918831b) (w 0x69604888b710d9 0x694424888d10ed 0x59c223817b034b 0x60401b84b1077a)))) (q (q (q (w 0x5ee1ed818d0566 0x215c41a8513015d 0x1844a6418d8cf2 0x694030c9431252) (w 0xacc0b38181088e 0xdc1de817b03b6 0x1b1c05f88f682f7 0xf6c0bd41a58cf2)) (q (w 0x22dc0b3891e82f7 0x6ae01b884d1286 0x26041b38123085d 0x12c0a441cf9092) (w 0x2d3c3e181af1532 0x12e28586790d2a 0x2114064806913d9 0x215c0ba83e914b6))) (q (q (w 0x6bc109806310a6 0x16ac1e94069806e 0x2fbc13c831d08aa 0x2bbc034836900c2) (w 0x6bc3ed88430146 0x142c0258357070a 0x59c11181cf092a 0x129c2918a59058e)) (q (w 0x6ac01b84b10d8e 0x12e0bd8bfd014a 0x1154048836f07a5 0x9e414b875d063a) (w 0x30140518aef031a 0x7945a787db1086 0x1862858495035e 0xfc37a80e70d6d))))) (q (q (q (q (w 0x9e414b831d056e 0x2bbc18d80cb0c12 0x84c3ed88430146 0x1a62858495169e) (w 0x111c13d82e715d5 0xdc25882cb0f9a 0x5dc01f86b08147 0x25cc35980cb004a)) (q (w 0x2a641e383ed0d16 0x1f043e189cd1306 0x28c1c283570d2a 0xdd4285806100d2) (w 0x2ff401b813900c6 0x59c5b340258cf2 0xba402587f9004a 0x2ff405281ab0d8e))) (q (q (w 0x9601b84b102f6 0xdc26984c9012d 0x59c4b4403f97fa 0x12c4012803f1286) (w 0x1340bd8bfd006e 0x111c28d827a804b 0x7841c689fb02de 0x80401281f10d5a)) (q (w 0x7fc2b6402585d2 0x12e0f88504807f 0x13625881a309fd 0xd0c026889102b5) (w 0x18601b81a30672 0x91c02e89e70715 0x17c10082170492 0x65402e40698686)))) (q (q (q (w 0x135c0404097869a 0xdc0b3890b1252 0x7c40fc805f0302 0x1734125838b06ae) (w 0x8340a78069012e 0x1ab41ed806103e2 0x12e012804b170e 0x21d2030c0990ed9)) (q (w 0x6cc3f2406982ce 0x2063e6884d105a 0x12c428586c70d19 0x247c33181aa812f) (w 0xef4331890a8147 0x1ee268814f00f6 0x692052cb590319 0x326414848b036e))) (q (q (w 0x322065c1ed1065 0x17840c640c98962 0x198c2318193014a 0x1ec06587f90192) (w 0x11e405183570d8e 0xdc25880690556 0x9402f8181068a 0x1ee0f680b10096)) (q (w 0x56449e845f07f1 0x22dc4a1801117fa 0x1fe404b884d0246 0xb2c1c583570196) (w 0x9402f8181064e 0x1ec24a81ed0096 0x57c4484097806e 0x32c2c980110ff2))))))))) (q (q (q (q (q (q (q (q (w 0x3413485e7110a 0x25c1558349002e 0x4e40f6807b093e 0x9c4a1407b806e) (w 0x179c1b58074804f 0x12203ac0910bba 0x25e00882b506d6 0x17343fc834d1565)) (q (w 0x25c013809100ea 0xce41a180370272 0x1d60ed804b004a 0x1a402e836b165d) (w 0x941a181db00ea 0x2efc0b3831e80eb 0x17c0c08345064e 0x6040d5803709a6))) (q (q (w 0x1ec03a808100be 0x1ee01283450096 0x25e41a83670865 0xdc03d88571286) (w 0x17c0c08345064e 0xf6c03a804b004a 0x60435481aa80eb 0x12c03a802500be)) (q (w 0x1aa404b885680f7 0x6041a28327006e 0x1ec03a802500be 0x8cc06587cc812f) (w 0x59c0a4831f021e 0x25c26983050ff2 0xdc258807b0d8e 0x17c0c08345064e)))) (q (q (q (w 0x1ee01280750706 0xf142d589531245 0x30444e84b90c4e 0x1a2c2e687b112fe) (w 0x311418f810f0f4a 0xd0c1a2832702ce 0x151c33c807b0672 0x134c012805f0302)) (q (w 0x95202fcc29006e 0x1aa40134097842a 0x9403a804b00be 0x2564028402780f6) (w 0x1aa403a405f8122 0x30a44ee80968147 0x2e2e683810016 0x30a4133887b1889))) (q (q (w 0x59c48f80910016 0x1ec01380a31286 0x9401b804b00ea 0x7dc201803e8017) (w 0x155c3da8a03004b 0x1ab40f088490246 0x4e413480fd0962 0xdc0d184f503e2)) (q (w 0x213a013c00b020a 0xfe1cb8b250246 0xfc28c8ae5102d 0x248201fc4950996) (w 0x1fe401f8849074e 0x1241bf846706ae 0xd640ac83cb03c2 0x3f406b80370cbe))))) (q (q (q (q (w 0x4e4134800b020a 0x94026403f83e2 0x9f450386ad03c2 0x3f401b84b1007e) (w 0x4e4134800b020a 0x84a012c02703e2 0x1943f680278386 0x1aec01fc85703b6)) (q (w 0x13241e3873912fe 0x35c4a188351462 0x2c07980fd0202 0x36401283ef02b2) (w 0x175c048404b806e 0x1d63fc80370096 0x1ee159829d0301 0x27c448f89250876))) (q (q (w 0xdd40ac8075140e 0x2c082803700c6 0x1d61f780250b4e 0x2fc2e781b717dd) (w 0x2484089884902ca 0x281c4f8891f0566 0x41407e80370962 0xed40ac8447004a)) (q (w 0x1fc3008a4305ca 0xb1c09c82690016 0x25e03a83ef030e 0x12c02f88b707d1) (w 0xb941da809701b2 0x61c16386011486 0x169c005803702b2 0x1d4223807f07de)))) (q (q (q (w 0x1ea025c13904d2 0x18c1ba8a070baa 0x12c501892513e2 0x940058105123e) (w 0xd5c5a7405f806e 0x122c0ed81c30092 0x2fc33c80af1092 0x151c35482b30302)) (q (w 0x27c409c826901fa 0x247c0258a0309a2 0x41402f8037004a 0xc7c37e405f8016) (w 0x11b41b5407581b2 0x155c42689b70092 0x101439c897f16ba 0x3f406b8075105a))) (q (q (w 0x4e4134800b020a 0x12c02f845f092a 0xdc0ac83cb004a 0x24448c40498d52) (w 0x1d42a383cb06de 0xf1c39c849501b2 0x19c10b8a4280f7 0x2442e689a310c6)) (q (w 0x40401b89190eda 0x12c2d3800b01e6 0x1ea04bc04900be 0x2c08280fd01ae) (w 0xdc025805f08be 0x250a025c049004a 0x12404b804b046e 0x9601b802500be)))))) (q (q (q (q (q (w 0x94c10b8231128d 0x19c01282c71486 0x176c2f080990ff2 0x173400580f30202) (w 0x19401387e88093 0xc7c610885103b6 0x35c49e88311226 0x94005810501fa)) (q (w 0x68c266849501b2 0x8c452c4027806e 0x124013804b9852 0x17e03387f8804f) (w 0x76c095809b0299 0x243c0a18c21108e 0x3f409c8027023e 0x133424a800b020a))) (q (q (w 0x9e01b81a30092 0x1fc12a82e50769 0x1fe41a682c7030e 0xc7c6108845060a) (w 0x9c3cf801b00c2 0x3f408081a3099a 0x125400580f3020a 0x9e2e6803701b2)) (q (w 0x125406b8c21007d 0x146407981011462 0x2c07e8027106a 0xfe01b84c901b2) (w 0x28c401f87bd1285 0x255400580f30202 0x13201fc025004e 0xfc448803703c2)))) (q (q (q (w 0xfc42b94061804e 0x250c26580750a8e 0x10144e6875f00c2 0x20d428c803f1232) (w 0x41407e80d7004e 0x9e01b80d90016 0x7245c483350c35 0x12741b68ad50d16)) (q (w 0x125401286790a8e 0x264c265851912b2 0x1ee44e6875f0e72 0x35c48c84051476) (w 0x9c048883501b2 0xfe01b800b01fa 0x224425881e109fd 0x9c048803f1286))) (q (q (w 0x1943f6403f806e 0x84c0c681af0386 0x35c3de89430992 0x255407e883501b2) (w 0x3cc0808a31004a 0x9c048803f0016 0x7840b64027806e 0x6042588a6900d2)) (q (w 0x8e401b8049087a 0x2c08280271406 0x2ca4424403f804a 0x1f843d0872d1326) (w 0xfc48f86390cea 0x29a4024843d0302 0x8e44f884b11406 0x4142558025006e))))) (q (q (q (q (w 0x248c02580270016 0x41401384ab0472 0x2ff4013c0250016 0x1f540f08850807f) (w 0x1ce44bf8139056a 0x35c01f8913080a 0x4441881051246 0x9400580fd004e)) (q (w 0x3344894049806e 0x145c0c08923007e 0x2c33984b1020a 0x94024893d006e) (w 0x29e4005c0270022 0x4a40cb402586fe 0xdcc59440278022 0xbec00540378246))) (q (q (w 0x2584289806c807f 0x9cc42b87ed1286 0x94334803f106a 0xf43a081a71726) (w 0x4bc0a681f1035e 0x12612887f8807b 0x2ed2025ca730ff1 0x5aa030c3990736)) (q (w 0xb0414640658c66 0x144c0e08aa680cf 0x7140de881680d3 0x1f2c0e587e480db) (w 0x71c0e6880880eb 0x18603f806080f7 0x25e3fc865f16c5 0x26633086630781)))) (q (q (q (w 0x110c069831710c9 0xb3c15a801f0786 0x26e5c383990962 0x197c2fe863504fd) (w 0x105c04d88910d4e 0x12c416782630786 0x26e246801f0732 0x10dc18b834d0f09)) (q (w 0x19842fb8a310147 0xe6416782b50136 0x28c1cc409b8962 0x1002052c6611462) (w 0x7c436c88870cda 0x1fdc5cc82b50d5a 0x2fc41cc8203014a 0x1ab45148070814b))) (q (q (w 0x2645188bb10a52 0x13cc1e083bf0732 0x1912038c09b014a 0x1a9c31a8b870bfe) (w 0x2661cc82630022 0x257404dc6ad0b19 0x21dc183856f1732 0x26451885db09ae)) (q (w 0x110c21c8441082e 0xec43b685310f1e 0x1dac1cc80710f32 0xc6415a40998776) (w 0x17e42f28a310ff2 0x2e1a052c3990bea 0x2960528399069a 0xefc31280d3170d))))))) (q (q (q (q (q (q (w 0xe6412f80eb014a 0x2661cc8b990132 0x1dbc0d18b8d1121 0xe6403887990132) (w 0x219418583da80e3 0xe640088159056a 0xe6204cc3c107de 0x26451883c10ece)) (q (w 0x1fe40518b4a814b 0xe64048815f0b9a 0x28c41e083ef0ede 0x224204cc0a50132) (w 0x2641cc83070cc6 0x2e642f6834c814b 0x945fb40af856a 0x2943fb8b9902ce))) (q (q (w 0x1fe204cc0990732 0x28c05740a58622 0x19b404c40a38ff2 0x2fe33080988163) (w 0x1d7c3dc81c90219 0x273451d897f1326 0x12542a384f10e72 0xecc16784270086)) (q (w 0x178444288710722 0x137c33c82030bae 0x1dbc05f8a310146 0xe641ce875b0162) (w 0x199c3c780710f3e 0x28e5d180990b9a 0x2c61cc81fb0131 0x79421880310309)))) (q (q (q (w 0x1e1400d87f7056a 0xcb419980d701ca 0x273443584a9064e 0x142c33a84470f46) (w 0x1dbc26f80b10d06 0x28c038879f073a 0xe6404c80bf1462 0x2202018c0990cda)) (q (w 0x2bc052407196a2 0x26609c800b004a 0x1fe2051c5c50c6d 0x2643ce80a300e2) (w 0x1e3a038c78f1732 0x197c12240998cd2 0x1c403080968147 0x18043fc40618f1e))) (q (q (w 0x184051878e812f 0x109420c841f067a 0x199c3b5406180e2 0x151400d40a38bb6) (w 0x2b24163884514ea 0x274c18687850d46 0x1dbc2718c190f56 0x1e3c03080a30132)) (q (w 0x106421283131136 0x6e2ae8071083e 0x1e7c075830d0f09 0x1efa00dc78f0036) (w 0x1e3c212801b0cbe 0x6e038841f0832 0x159c1f2406187b6 0x1d603d807480e3))))) (q (q (q (q (w 0x207203dc37701b1 0x124416b409983c6 0x2965ab80d88147 0x1292057c4d107cd) (w 0x18ac12140b18016 0x326265847a817f 0x26d2065c5d90c8d 0xa9401a40cd8c16)) (q (w 0x34e06f80d8806b 0xb6205cc1df0171 0x163c439853b0d0a 0x1c9411d87f900a2) (w 0x164c1bc874b0f02 0x25f457b80c907de 0x1254265870f0e8e 0x1461d180d90ba2))) (q (q (w 0x1fe2064c5ff0ff1 0xaec3fc40df8572 0x41615e87f881cb 0x1fe2086c2110ff1) (w 0xb143fc4113855e 0x50e2fc87f8823f 0x1fe20adc5ed0ff1 0xb243fc415f8be6)) (q (w 0x5ae15887f882cb 0x1fe203cc0790ff1 0x1fc3fc407d80fa 0x1ce03987f880ff) (w 0x1fe2037c06f0ff1 0x8543fc406b80d6 0x5be11687f882db 0x1fe20bac22f0ff1)))) (q (q (q (w 0x1dc3fc41778462 0x5ee12787f880ef 0x1fe20c0c24d0ff1 0x2c5d7418584a6) (w 0x184518801b030f 0x1e74030885c8037 0x1f45cf401b8036 0x11fc6064061812e)) (q (w 0x61e17d81868327 0x65603f8097081d 0xfd443582e11549 0x65e1d1850b139a) (w 0x10820d2c0c91659 0x7640a7803901ae 0x16bc441816500f2 0xcb453d87b913a6))) (q (q (w 0x21141ed84dd0a16 0x6543b684dd022e 0x107c1cd80250f0a 0x198c3b7850b0192) (w 0xad421280310832 0x6943cf81390022 0x6e00d81871462 0x6c01282fd0f09)) (q (w 0x289400dc1871462 0x45e06486768063 0xc1c518803107b5 0x2eda0c3c01b0f3a) (w 0x1bc0634195891a 0x1a046c08d01ca 0x238a06dc0db1792 0x236a072c1590cbe)))))) (q (q (q (q (q (w 0x6ae008880d004a 0x6ce03f80970821 0x7bc35681430c9d 0x2c6a0e3c4890c42) (w 0x272c40a41c980e6 0x73e02f81868397 0x61a01ec05f0079 0x49c0c341d781ea)) (q (w 0x5e2095c12b03ef 0x250a0fcc1b5120e 0x235c27384e502b2 0x7ec331891e83f7) (w 0x7ec183894283f7 0x7fe02f89b883f7 0x250a01ec0090079 0x7ec4048025007e))) (q (q (w 0x7ee180803f91ae 0xfa100c69b022d 0x5b4174403f85ea 0x7ec04142038202) (w 0x941ff403f807e 0xe414d80488107 0x416082803883f7 0xc0417d800b11ad)) (q (w 0x612103c0831286 0xbfc404420982b6 0xa542294211840e 0x1b5c34989a913ae) (w 0x29d2109c6790b1e 0x43401c421583de 0x1160b7804504da 0xe341c381db15c5)))) (q (q (q (w 0x5d43c842178696 0x640c3421982b6 0x234a007c00f002a 0x7c41c6401581d6) (w 0x116022817a8033 0x7bc1c6821900b9 0x17c03980308437 0x87e59588d28063)) (q (w 0x3a116c073030d 0x79454b40a7814e 0x4160868104845f 0x61a118c1e70891) (w 0x3600b800d0026 0x27344c1834f0351 0x1fc11840138a16 0x12402781fa802f))) (q (q (w 0x47c03e80388093 0x7c41db819e809f 0x238a08fc09700fe 0x65e46888d9032e) (w 0xc20cfc2071011 0x612119c14f024e 0x5ae0ad816b02ea 0x8de16984990f2d)) (q (w 0x19f211dc00b1015 0x8ec46c42438652 0x68624781a08477 0x2a3200dc1030035) (w 0x6dc4204245865a 0x852036c06d1042 0x29c06242158d46 0x1e40b281d3011e))))) (q (q (q (q (w 0x340ed8408814f 0x74e0f28384818b 0x1fb2123c1d11839 0x29e2358475014e) (w 0x2662568099030d 0x9261dc8aeb030d 0x2cd40558add030d 0x171440440ab80fe)) (q (w 0x2fec18780c88497 0xbd433188d3100a 0x235c28588e2849b 0x45e3548116849f) (w 0x45c205850b0495 0xbd432f824d049e 0x93612788d28497 0xf32127ca3d1009))) (q (q (w 0x1bc05c424b8496 0x340ea81090116 0x22e519880480df 0x2e61258b8d0799) (w 0x282a084c07305a9 0x258417b821515b2 0x250c17a88e10172 0x5240948030842b)) (q (w 0xbdc125c0b9029e 0x24a441a80ff03ca 0x250c10a850b0a26 0x85617a88e10172) (w 0xf601e81c903ad 0x1ea416a805f0299 0x24a428c883501f6 0x25840f8824b007a)))) (q (q (q (w 0x238405c82150052 0xf610a809d05ea 0xbd433182010499 0xbdc05c803d004a) (w 0x3a01ec03d171a 0x9b202fc5350a4a 0x341b540b9801a 0x75e00688ac81f7)) (q (w 0xcea02ec00d00b9 0x3447e4215801a 0x94600683408497 0x252a129c00d08f1) (w 0x3419f4255801a 0x97e00683e084af 0x28720f0c00d03c1 0x3410d4263801a))) (q (q (w 0x3600680448437 0xb62d2802d0071 0x1dc01c8ba30125 0x12ea022c097030e) (w 0x3d4018409383d6 0x99e09689a70846 0x264c4c0885705ee 0x282c4b088e50f62)) (q (w 0x238441a83cd1252 0x194c20e42699286 0x55c0aa8435010e 0x5e40be84a9157a) (w 0x1d7436e89cd1326 0x11d42ba87690ebe 0x15340db84dd01d2 0x92c019803482af)))))))) (q (q (q (q (q (q (w 0x97c1c681450302 0x7bc0f680790792 0xb6c21689c68067 0xd641a80e91286) (w 0x604125802f11dd 0xf2412f838d05aa 0x7bc0f680790066 0x1fb401a8156805f)) (q (w 0x31442b8367005e 0x2384481803d14ee 0xce1e68943106a 0xfcc03c81250fd9) (w 0xf3c0a185b70072 0x11f432b894d0456 0x1642548abd154a 0x1d7c3be820513b2))) (q (q (w 0x239400986550f6e 0x7bc01989610666 0x23841e68959007a 0x250c26e883501d2) (w 0x255448c826905ee 0x25341f5875e8067 0x3a426e86670aea 0x2042a684751416)) (q (w 0x31401788570fda 0x250c41a803d14ee 0x6b201ac8e1079a 0x2e40b080fb1706) (w 0xc43118621015a 0x169401d817500f2 0x2a40bd80390176 0x126424b894d073a)))) (q (q (q (w 0x2a942548059040a 0x3a426e86550352 0x215c09682671252 0x264c4ec89d31302) (w 0x23943d887b70f72 0x56c01a89610666 0xf344ac803d03de 0xbdc4a188e1106a)) (q (w 0x62019c9190066 0x7bc1c586430326 0x27435681f10052 0xbd447083cd0066) (w 0x1bdc14782348053 0x5540a5800709b6 0x5e40878121023a 0x21436f86db0142))) (q (q (w 0x1bec37f80870112 0xce16682e31366 0xe1c110800903d1 0x1fb401983270cce) (w 0xbc10b849f01d2 0x1c144b086a31416 0x2564481803d06ce 0x7bc01c8205030a)) (q (w 0x153441a81b7012e 0xa403f81a710ae 0x250c17b88e1079a 0x5dc0c5402f85ea) (w 0x7bc03f8039030a 0xbc47082f70bd6 0xbe17a83cd0052 0xa401783a50799))))) (q (q (q (q (w 0x3ec1c4402993c2 0x5240788030805f 0xc41174033829a 0x794019812905aa) (w 0xbdc47083cd0052 0x37c017402985ea 0x1ce2017c1d703aa 0x18c06d86b7046e)) (q (w 0xa408b8a1e806b 0x5ec01580388077 0xbd417b803a8057 0x1665bc88d68077) (w 0x91c5bf84db0295 0x1f044c08841025a 0x174446984dd032e 0xc446c866311c6))) (q (q (w 0x234401386610402 0xbdc012801111b6 0x694525402785ea 0xeb2040c027004a) (w 0x2040138309004a 0x210451a81fa804f 0x264c1718981040a 0x23943dd87b10d8a)) (q (w 0xb34410824501d2 0x267436b82288103 0xf1412188e9092e 0x6cc4c181510efe) (w 0x11bc23987c10f86 0x4c44c087d908d6 0x2ac0d788a703c6 0x237403f80630102)))) (q (q (q (w 0x23642c788db0cf2 0x4407288db11a6 0x198c33083ef004a 0xbdc17a80270bfa) (w 0xbd401280588103 0xa401d80270102 0x6fc09f4027807a 0x1cba014c7ed159e)) (q (w 0x76c4d3814f0206 0x258406c8a0a8077 0x63201ec027126e 0x85202cc1db03ca) (w 0xbe0eb802f0226 0x332037c06f0e5d 0x14cc1ca84550e92 0x3044e985090972))) (q (q (w 0x1ec43dc897f1326 0x2464481851311ca 0x24dc2a3856f077a 0x16a414f4081804e) (w 0x1c5417180ef0042 0x2b6c30c82770da2 0x275c5f98005082a 0x1c943e3868912de)) (q (w 0x1d2c55b86c51306 0xf2c284874f0e8e 0xf3409c89591206 0x151c2b783bd1232) (w 0xb3433c8027126e 0xe410a87088043 0x844aa815b02d6 0x143c03787ed08ea)))))) (q (q (q (w 0x127c48c84fd0a02 0x3fc0a2872f003a 0x76c0f78081106a 0x14244344021879a) (w 0x8434587b112fe 0x240c0a2872f003a 0x76c2b783bd1232 0x19e401389370a8e)) (q (w 0xf34040883501fe 0xc4093881a803b 0x20441a80ff003a 0x14dc494401d879a) (w 0x9c49b801d0043 0x2c84518401d9232 0x614173821502ee 0x14244aa815b02d6))) (q (q (w 0x15bc1de81ef0266 0x3fc0a288570a92 0x2f2037c93703ca 0xd5c3f681d30306) (w 0x17c5df89970376 0xef40f7806f09fa 0x17e42b856f126e 0x264c06083950199)) (w 0x2bc43ae850f0796 0x23b41ec8aa7015e 0x19e42a484750376 0xdf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8458074321168365901035524510482484),(1,586846449257846766231025156228),(2,32039854985043497655459884),(3,1823994134176776196),(5,12953264180),(6,70124560519167615516966952),(7,14631420108),(8,2040039),(9,126035128817741066922328084),(10,1139534415010627648),(11,8301940143016330559528),(12,9445746381770938777753),(13,959350843269857414),(14,337593342600364334873114866915063256907798),(15,123709488275657),(16,9150539889658148085833),(18,16711688345),(19,14429388853),(20,46528010385273302637171533040167600148),(21,8560325174884228694056),(22,4787223139858848147768164557815848),(23,1153027618150522920),(24,689131016530862120),(25,5903665252851259973672),(26,67300219705311007441724158036307656708),(27,4612109405176711397407),(28,1044931881580167208),(29,74961259998364558626455672),(30,136347764326453),(31,15033172057),(32,968376734893375635),(33,1531277205459083332),(34,8301940153461221933096),(35,940872212183241140661859500060),(36,8560325187527941095464),(37,905329639114735656),(38,9150598480437862654037),(39,8560194579840212541480),(40,3800484190580992712726),(44,614076596096885733412639088728),(45,106389051217824415813804064),(46,106115557081140),(47,1520395729808831704074162853771970090849192857451335319574),(48,905332389907144744),(49,67),(50,1040449724912885926),(51,8707732500884695056524),(52,309521885637908025965963091993),(53,110510113611816),(54,864778000343506977),(55,20771155045774608470478560091481227281),(56,118211392823431),(57,84121834528808),(58,1008889889078911009),(59,110510113595432),(60,84122371432488),(61,436896998315573313),(62,110510650499112),(63,110511187370024),(64,614078710388755851521244241942),(65,136904231297120),(69,7822122132365992763416),(70,7674624745369370665000),(71,7563957791726800871560),(72,66527433515093),(73,633900261816934025360238157944),(75,15638011944),(76,48060594296453870786855057),(77,1013430876397641888),(78,1843241),(79,38365811920806453636391324482660539411576364630033),(81,1013416028762390664),(82,48384350789663),(83,41210489828338376600585412824657371176),(85,7933005263191676231720),(88,7416311780993061617716),(90,9150296695277598974025),(91,229252201406490),(92,12483674284),(95,549496336056885295),(97,37782510954694208404062237),(98,139101174227097),(100,16712015912),(101,124825391341390493196558377),(102,33551455035463848864268334),(103,1013428127148810399),(104,1139533865390080096),(105,262472608026645089910237077536),(108,8322211925),(112,309521886043736398337828691993),(113,66196547783641049131622548),(117,16980385985),(118,7416311780993062305927),(121,84122639949876),(123,86321663205428),(124,13134550210374361554989),(125,106115691282591),(126,86321931657268),(128,84122639835188),(130,1044930230432989224),(131,86321663090740),(132,74961333605192469249458216),(133,136352327270425),(134,95118829191208),(136,1787965337627713540),(139,16711688232),(140,106390084249006641569308697),(143,9445746386169320644648),(149,87421443301508),(154,9150598488138068492316),(155,16979255381),(157,53332153114677),(158,240188780772721991280262062102),(160,66526292647967),(161,15638241320),(163,391859901187743773),(169,1013416031648342176),(172,16711688264),(173,15638257704),(174,4612122919271846371357),(175,128108608430120),(177,905311496703254663),(178,11879456808),(179,1744948),(181,127005338173480),(182,90718635196456),(183,96218475716648),(185,1032479775164267866584403681309),(186,127005338427432),(187,127004801294376),(189,1044931881714614312),(191,138552828133500),(194,1044931881714384936),(195,9798992004),(196,544751350430150354575589302420),(198,74959230689864570450485336),(200,37783396443450692686331935),(202,8560329705424642711688),(204,210015110283329),(205,1117009262330716185),(206,125357211459684),(207,15033171992),(208,8560329699926144655505),(209,123703179010133),(210,16711950376),(213,136896043286552),(217,936859236700463144),(227,1031448023484866600),(228,8301994206003068969000),(229,83571205898264),(231,689131016531509288),(240,123708011438132),(247,12953460776),(251,716156463525970052),(252,25942836127355921462632722268036149248402267545620),(253,8560325168284608544808),(254,12986944727638820446288),(255,46246947231520409346441246),(257,846760851511083048),(259,15033639008),(260,1040428282087014440),(261,13134536697924534214661),(262,87971199090823),(263,10773132750418941878276),(264,15033172033),(265,4259929638040117430992961071562445587168575532),(268,15503581224),(269,9445773403366822936616),(270,14362280022),(271,7896161332229927927872),(278,689131016531525672),(280,1013396238089912372),(281,48362899538334372673789992),(284,116556286443604),(285,1026875694917255192),(286,62870636594538024132477063),(287,436896998315532316),(288,309514329740854973941332254742),(292,532374971318814406173913153682),(294,9298167936027263213632),(295,9298113859840010592280),(296,139100905914420),(297,9445602264931716177972),(298,9445746381770133455005),(299,783716505653289012),(301,1751958533056086060),(305,968384434159108228),(309,123625283051928999770120196),(314,15385147564608570802221),(321,108312969576589),(325,36573843403010710727557149),(328,210014908588079),(329,1648378493358686257),(334,20771641868176076345114081326856044573),(336,1135037413527888044),(340,131402243891334),(345,2072628),(353,250093207781356225952315768849),(362,9150553418602596302968),(366,240186967125702113060844707860),(367,1139528367697559616),(370,103914923008052),(372,103365100077108),(373,138546787024920),(397,240188780772721991280060792854),(401,309518561313305554164122075180),(408,136902620020800),(417,106115557072948),(418,106115556941876),(424,32039670540121858879045636),(425,1139500876215558196),(426,9298010295745312423989),(440,37782510954694208404037649),(446,1544803399852851260),(455,1013396238090027156),(457,1062977069368344687),(464,812120101569198641129231818822),(471,8486529200182671515712),(478,1117015866312695895),(481,1026937276964839556),(486,136349643374645),(491,623993417067295968429570400392),(493,2039860),(497,574473699875714457777005248644),(506,1032473428561973812063675949092),(515,8117526774061730963588),(522,15053020595190753755202),(533,309516445619338753120351690829),(543,309511609325593316669022961676),(546,95118292983860),(547,1876020),(551,7140240105511633487697038190837776),(555,9150598488138068787264),(558,120410952949910),(560,131407076188334),(568,106389051190796770332639261),(576,968361341596360756),(577,12886147193),(578,8458230301613315836432163663282228),(579,959354692097482888),(589,12618036867212637823049),(592,905311496300437556),(599,963854438668697652),(601,968361891083739188),(620,8560329699926681919665),(624,37783396429939893804277812),(629,15532653963203970900038),(636,37783396429933295929032733),(637,9445602263833278521502),(641,12986944727089064181789),(643,1117010368284770344),(644,6937198167393267421107041015103510),(648,5756068777312087449624),(650,633895426224322524335742435504),(655,136353669611545),(656,1117002668951937109),(659,136353804714070),(662,136352327991416),(667,53332153114697),(668,8412616101108034379800),(671,36573843403009611417649184),(682,309521886043736398337828888605),(712,37782990615084370416558153),(714,71637415128354257066598598),(727,106389051208817216156344337),(733,9445795942258902958247),(759,106389051217824415813468177),(771,210014909087809),(774,9150287705672744869909),(776,8412616123098266935360),(786,1135037413527748780),(791,1648378493358686254),(812,16644571177),(858,3547457),(859,1787965337157812228),(862,8412616123095850721344),(863,15384998937023700566036),(866,3547445),(869,3547409),(873,1866199586675050474065357273464840),(874,3547417),(878,3547421),(885,3219749),(886,3252517),(888,3350821),(889,14499618272979467206722),(890,1783483730447679532),(891,1819512527466643500),(910,3252585),(913,309511609399492882404789633044),(915,13208332683068834390057),(916,14942340130748496445506),(918,87421443252359),(919,9150301217023463555192),(921,15385147562958430838861),(922,262470492148165809933201719312),(930,116561118134325),(953,1032474637598514425730978979908),(954,3449189),(970,87971199107205),(971,1860053722890649650),(978,4612231011163079114812),(1001,3579051200253008257049),(1005,37782916796577929780437024),(1006,255046177048825345263880806473),(1037,716158662482231443),(1053,4612231014462419353688),(1057,37782990583554224618643488),(1071,70126110207819738898407560),(1075,1013416029299310728),(1100,102762421323924269040902169),(1107,725165861937610782),(1123,77380550686333686760472748),(1142,106389051217824415410806801),(1146,255046176938117856474140295190),(1147,36875816589985437895344160),(1149,136352327729177),(1151,2109610786955935926285395390889992),(1202,2535603288354815978322932972199996),(1203,8265105220903373578304),(1207,210015110283326),(1209,12617996333166656921622),(1214,3416421),(1217,3416445),(1219,309521886043776935682948923424),(1225,3383679),(1226,3137917),(1228,1535796200598241372),(1229,56494340006368608151984496294695583748),(1230,262470492037476332793191841836),(1232,8486529178192438960152),(1254,3416405),(1257,3514721),(1260,3449173),(1265,9445795942809799827632),(1266,210015110414398),(1278,126034243351507530727178313),(1285,16979525716),(1291,136902620020788),(1299,1117009261793714201),(1309,3514709),(1320,3383655),(1326,8781695137908314874032),(1329,9445746381771072995481),(1341,208915598639164),(1356,3449175),(1358,3449161),(1362,102762421346446116274118676),(1370,4612122918174683955231),(1371,3514711),(1373,208915598770268),(1378,102762421323925919114084425),(1379,3547447),(1383,9150485859658302169097),(1391,1116979577060253719),(1393,12819210398),(1403,13134550211474074664996),(1406,1157563659410440256),(1411,102763306749625409193877529),(1419,102763306749625409194074141),(1435,105563317805080),(1436,309517654471344368206515503124),(1443,2535603290470878943056945564057636),(1447,37782510954696409776373792),(1452,4612231011163213332542),(1468,16711950537),(1470,12986944727089064615968),(1474,62871559003799854209179781),(1476,1711436584052023325),(1477,9150553421901131186296),(1478,2040033),(1486,1071984270166909129),(1500,1040449725382860936),(1501,114852565098905084663398469),(1504,37782510945687009619083295),(1505,14942340134597927993410),(1506,14610298741271156064322),(1507,106389051190801168647585809),(1517,240188780772721990180549165076),(1520,10773132750418941878293),(1521,107599010100150317097787465),(1524,7221260807318735326679160785797124),(1525,102762421323925919113617413),(1539,12544222866020157857817),(1548,1693419987324805193),(1554,1153045214564942025),(1560,1711436584052072477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677564 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1fb403c805f0041 0x215c040883500de 0x240c48c83bd003a 0x15bc1e68027126e) (w 0x8601d8928803b 0x1324285837d12e5 0x151c33c80210077 0x15240ae88348043)) (q (w 0x24a202fc027126e 0x17c0f284870076 0x8442b85490cf2 0x24dc1e6801d00fe) (w 0xbdc01e88e1004e 0x25840628ade803b 0x24dc1e6801d11c2 0x206c0184021804e))) (q (q (w 0x24a441a80ff028a 0xf340ed850b0a26 0x264c176896e8063 0x151c33c868b0f62) (w 0x840188027126e 0x2b7c470801d021e 0xbdc00e8027126e 0x13f40c48030803b)) (q (w 0x3fc07180a703fa 0x274c4948333106a 0xe141ab896f0f8e 0xf342b783bd00b2) (w 0x7419388e103de 0x14dc50589610a8e 0x8601389371232 0x88c4aa80790411)))) (q (q (q (w 0x23b417985090fda 0x274c01088570246 0x1f0c3e38ac71532 0xe141ab896f0f92) (w 0x7bc505896100b2 0x23841e682cd0a6e 0xef448c801d064e 0x9c49b85470ade)) (q (w 0x4ec494402185ee 0x794010807f090e 0x238400e8333106a 0xf40138937079a) (w 0x6a00ec2f505ee 0x1cb40a7801b81ea 0x7fc00d81488043 0x7240f8818f0e5e))) (q (q (w 0x26a00dc8e11286 0x72407f8867080e 0x250c47081f10a56 0x71c0a1802c8063) (w 0x1e5c1718597129a 0x2c5c3a187390d8a 0x125407484cb0aaa 0x2b8c33c801b1252)) (q (w 0x25841668027126e 0x20d4193811f1232 0xc841aa82810512 0x7bc00c80eb14c6) (w 0x744a183cd0d5a 0x134494401991c2 0x47c00c8031005e 0x9c49b88e10d5a))))) (q (q (q (q (w 0xbd400e8943079a 0x6e039872e8033 0x744a1809d0031 0x7610888d68033) (w 0x2372010c0790041 0x1f62016c80f004a 0x9446940218042 0x8cc0194031900a)) (q (w 0x1ac0c3403383a2 0x943f9403b80ee 0x1a6c57e40259082 0x13626a803e807b) (w 0x5609b801501a1 0x82019c0ff0065 0x20840618371035e 0x1aa401e87fd0066))) (q (q (w 0xbe410e85470032 0x3240188677004e 0xf2010c2f90032 0xf2c2a38677006e) (w 0x8740d58021004a 0x64064802705f2 0x62010c2f705ea 0x640ac87450cc6)) (q (w 0x6940cf40218042 0x27400c82f9004b 0x8617c8021033e 0x872019cb8d0031) (w 0xde01080270a6e 0x27417c8019004a 0x9617c8037033e 0x1844ec839d0085)))) (q (q (q (w 0x29ec1e280750f6e 0x67c285807b01a6 0xcb4401880f00c6 0x6401281590ffa) (w 0xbe410e802101b2 0x944018b79004e 0x1ff418482f90032 0xbe400c802502b2)) (q (w 0x9409d8206804b 0xcc0108027043a 0x134404e819e8043 0x8743fe8159022e) (w 0xbe400c8021004e 0x13243318030804b 0x87401081a50106 0x6417c8025004e))) (q (q (w 0x6617d82f505ee 0x140c5e1805b0e51 0x141c46a402188e2 0x9e0f78a5c804b) (w 0x652018c0d90395 0x2342019c15b00fe 0xde18088d30a6e 0xf6a01ec01902cd)) (q (w 0x6422340438032 0x16e59b881280b3 0x17e0c3807303f5 0x1be00c84af100d) (w 0xd6c11f81c5169d 0x36428584c90a8e 0x61a03bc92900eb 0xc0449440418082)))))) (q (q (q (q (q (w 0x20600c844480f7 0xba2041c0190685 0x64079409b8032 0x29e00c81008143) (w 0xaca054c019041d 0x6417240ad8032 0x17600c805c815f 0x94a05dc01904a1)) (q (w 0x6424040bd8032 0x30e00c84848183 0x12ca062c0190941 0x6427040d18032) (w 0x36e00c825681a7 0x2c206fc01906a5 0x645f440b18032 0x39600c8a1681c7))) (q (q (w 0x13e2023c019008d 0x6417540e98032 0x3c600c829c81df 0x2079c01901ed) (w 0x6407e40018032 0x3de00c834481eb 0x78207ec019020d 0x6400540ff8032)) (q (w 0x40600c816c8017 0x80a081c0190219 0x6400b41078032 0x43600c8230802f) (w 0x86a082c0190209 0x64006410f8032 0x44e00c8be0801b 0x52200cc0190475)))) (q (q (q (w 0x31409581870142 0x3f40c340c582c6 0xac151817a81fb 0x67a08ec1ef004e) (w 0x39448c411f860e 0x486021892881cb 0x522091c04312a9 0x3d40f3810d0212)) (q (w 0xfe26f803e8213 0x496469800b1009 0x49e1808c311069 0x234a095c5eb0341) (w 0x42a098c03d00f6 0xf4494413385fe 0x4ee01e88d2826f 0x4b406080f50491))) (q (q (w 0x29c131885e8287 0x25c03f814b0142 0x1bbc071414980b2 0x5462a585ee81c7) (w 0x17c01c84d91771 0x4bc09482d50202 0x17e03f8149012e 0x27f20a1c1d10285)) (q (w 0x23dc2bb875f0ca6 0x30404c415589ba 0x73442b87ed025a 0x17e02f89188133) (w 0x2b407741579026 0x2620aec50b02b7 0x250a04cc0f5037a 0x1cc0e7415d82ba))))) (q (q (q (q (w 0x4b406081d1028a 0x5740aa854d10ae 0x127c07a81570132 0x250c1ad894d0262) (w 0x16432c83011026 0x204c24f805e8133 0x17e09883010cb2 0x1dcc003859701c5)) (q (w 0x37402b897d07ea 0xb0c47f875f01ce 0x71428684750b5e 0x8f2003c3a309ba) (w 0x29c16e818708d6 0x7640a280d70142 0x2ca03cc16500f2 0x22431782930532))) (q (q (w 0x15c35b83510f1a 0x181c26383c507ee 0x264c54e8ac50ca6 0x3742e886cb139a) (w 0x1d7c3ae876101ce 0x16bc16180070ed2 0x256403c87ed08ea 0xe8c26e81c50a1a)) (q (w 0x215c02c812d129a 0x5542a0854d0a96 0x20d428681c500be 0x18c40986590132) (w 0x250c098894d06b6 0x1e17f80590602 0xc9c077824d1781 0x61c080810701be)))) (q (q (q (w 0x21040d7812f0252 0x1fc0a180ab0296 0x15e3fe80f511ae 0x234402fc0d302b5) (w 0x236446b849f00ae 0x238432c8059007e 0x1b202bc0070262 0x53a036c1af0162)) (q (w 0xf7409681f510be 0x17341d781490256 0x98a03cc05900fe 0x52c26080a1014e) (w 0x15042a68841025a 0x1fc03680790516 0x1b641088d7093e 0x96c0108171016d))) (q (q (w 0x2a414786e90dde 0x8c13b83270176 0x1dcc06189d3154a 0x1eac07789cd07ea) (w 0x1af460c80d30f46 0x2364036861111a2 0x14343fe803f11ba 0x196402c88d71042)) (q (w 0x1c470806300ae 0x149c003810b0262 0x75407d8384800f 0x5bc025402181ee) (w 0xf4402402380d6 0x40c01540578016 0x1c18380568057 0x1b6080818680af))))))) (q (q (q (q (q (q (w 0xf0a03cc3071011 0x2e1403e8061011e 0x11ac0f783dd0f96 0x2ad44d081af0376) (w 0x3bc1278191169e 0x127c00587f1015a 0x1641b3854d00c6 0x6dc5a7815a8113)) (q (w 0xd9c2a680890a1a 0x14e40c8815a8113 0x164031800b0112 0x25c08280208113) (w 0xee060803b03de 0x23e5be854302e5 0x14235839313c9 0x1f2c28881510a7e))) (q (q (w 0x84c40683dd00c2 0x7bc04b8615011e 0x264c4e98687073a 0x260c399800114a2) (w 0x1e843d583350656 0x18c33a87a50f46 0x19e440783750032 0x602c800b0fe2)) (q (w 0x12e03581770095 0x40410c80410171 0x192020c09b0206 0x166435f406182ea) (w 0x1962bb89870ebe 0x27344c18bbb0951 0xcd4043843e811f 0x1f2c5e38005010f)))) (q (q (q (w 0x18c1ab838503be 0x189c4f2800b101e 0x1942a1854b173a 0x2c4d085cd0fe2) (w 0x35c04787c10ebe 0x1641ba80190cf2 0x1f408280fa80cb 0x1940d78511070a)) (q (w 0x12c030805d0082 0x42e689a103de 0x2c077824f0076 0x2b402c803f093e) (w 0x15c01f80890fe6 0x200a000c0070016 0xdd400c800100be 0x16400380570016))) (q (q (w 0x3cc07e4001860e 0xe608080388077 0x1c005800100f1 0xc1c0374001860a) (w 0x600383750002 0x2c409803d0335 0xfe00080071286 0xd9c5a7850b026d)) (q (w 0x2c40981b90a9a 0x3c04a80668083 0x2e2c038845d0c7e 0x40c0408187001a) (w 0x8401780c104c2 0x250c07b804110ae 0x4fa006c1ef12c2 0xd408887ed00aa))))) (q (q (q (q (w 0x1bdc37a8beb091e 0xd9436a89cd0c92 0x1864313865706c2 0x2d3c3b4875f0c2a) (w 0x4643ed884317b6 0x253433c89591206 0x3e02c85130382 0x12c01183e30819)) (q (w 0x7bc004806b07be 0x382004c059012e 0x8e30b842b0cae 0x18ac3138b9d12a9) (w 0x240c002899d13ca 0x1672017c09712b2 0x2143ba86150152 0x10fc3db86490b1e))) (q (q (w 0xcac5c48627019a 0x1401789e504b2 0x2f1439a86ed010e 0x2564481846b0046) (w 0x144c0e0894d0cf2 0x3c2a5854307de 0x20d4494860d012e 0x164005881303de)) (q (w 0xcd4195802e8047 0x8c3e980690752 0x152c2a1894d0cf2 0x24a43068097001e) (w 0x2c40981ef106a 0x89c179402380b2 0x44432d899d000a 0x266c5c48bc5066a)))) (q (q (q (w 0x1ccc0098beb160e 0x1f0456389cd1306 0x152c2a185130f92 0x185c4cc8c068027) (w 0x44201ac5130752 0x16b421f82f3010a 0xbc4f282d10656 0x1d7c2278087000a)) (q (w 0x8c04785e30e06 0x4c1f785130382 0x1bcc39b8bc50e3a 0x150c4a68679006a) (w 0x183404b800f0a96 0x204c0f788351252 0x16448189590016 0x2345c584c2800b))) (q (q (w 0x1504193838501f6 0x1d7c3dc81190d16 0x273451d846b03be 0xb0c44c87d30fda) (w 0x183400289190746 0x704289803d1252 0x7bc0068835031a 0x253433c800b1026)) (q (w 0xc0c02c894312c2 0x44098937007e 0x605680070016 0x193c08082a90005) (w 0x123c027864d0012 0xe0f7809700fa 0x2592000c0430001 0x6744a64005865e)))))) (q (q (q (q (q (w 0xc0416f400780b2 0xf400084b11252 0x3600080ef01b2 0x260c13a8323008d) (w 0x20ec05f87a306c2 0xebc33a8b5901e2 0x12c446e88e112ce 0x169c03180010a8e)) (q (w 0x3e02c86790b1e 0x3c1808075026d 0x4cc0008007001a 0x51408081f6800f) (w 0x3d445380db01da 0xbb418d400f80fe 0x134c2a38013969e 0x6141eb85ba8047))) (q (q (w 0x70c3ec8165091e 0x3c4108023035e 0x12540a0816b1082 0x234c126815f00fe) (w 0x4180803711b6 0x8e2007c0590d06 0xf400788e100ea 0x16c34186af0002)) (q (w 0x10c0998007001a 0x3140d78012800f 0x93409e400d9082 0x13408d82ff11a6) (w 0x3e34180010a8e 0x4e000831500ed 0x236447085dd043d 0x12c401e801300b2)))) (q (q (q (w 0x1a009c0070002 0x9ac20a400785fa 0x2adc1d0820b0936 0x1e0c38f877111ea) (w 0x151c39380cb044a 0xf2c26885d30b1e 0xd63318012805f 0x151c3fe80a50019)) (q (w 0x3c46984c9092a 0x236c47187dd0662 0x236432f88d3049a 0x4c0088035000e) (w 0x1e02c80010a8e 0x2c06c851f0061 0x3601e8001000e 0xec01081030135))) (q (q (w 0xa0c209400f81ee 0x1f4247804f018e 0x1fcc0d7800f0a22 0x7bc02580a50046) (w 0x17342ee89a10a72 0x93c26984950122 0xdd44098019100a 0x3e02c86830016)) (q (w 0x46c18382411251 0x34007804d0a8e 0x360038001007a 0x324463825d0055) (w 0x189c314802f03de 0x4405680ef0b22 0x6ac2e8802d00c6 0x16435483750032))))) (q (q (q (q (w 0xc0c08b400f82b2 0x1c0068001001e 0x72006c11f000f 0x4449e805102b2) (w 0x67c08d800d1286 0x1c01e891f1276 0x1b2000c0590002 0x5241ef80490252)) (q (w 0x12340d9809700fe 0x8341164007803e 0x79c07a810d01a2 0x3e5c6894c801b) (w 0xc1c02c83010031 0x3e02c8001001e 0x3440a68795039d 0x1a009c1dd025a))) (q (q (w 0x3d41c740078066 0x123404b80268033 0x8604184fa803b 0x8e005804311c1) (w 0x7ac07b815304a9 0x27a013c1ef0d5a 0xf742a0895509d6 0x16546128429078a)) (q (w 0x189c3f682a10c4a 0x74001802113c6 0x18c34181ef012e 0x20d428c848d12b2) (w 0x7c49486ad0126 0x4067885706ce 0x177c48c400380b2 0xae35680270126)))) (q (q (q (w 0x32016c1091025 0x2cdc016400d813a 0xbfc006c00d013a 0x42c000809d004e) (w 0x404e8027001a 0x10543788112805f 0x2bdc5f180f903f2 0x44a018c32f0b1e)) (q (w 0x2d1c59c86eb04e2 0xa4c30b8be30f16 0x15642a98031019a 0xdec0cc86070522) (w 0x1ad436e89930eea 0x49c3dd87b10f6e 0x39409b85190746 0x1c0da835f065e))) (q (q (w 0x204c4ac8857106a 0xbc000809d0602 0x3bc33c8063001e 0x3a409d4031815a) (w 0x2c003882111a2 0x265455d4007813a 0x193c31386150d26 0x200c246801d012e)) (q (w 0xf4402808b01d2 0x1fc435681ef06ce 0x19e40038b370fe6 0x2e000809d02b6) (w 0x2c00ec0231025 0x2e007802f0062 0xe3405182a500b9 0x4fc0f980bd00a6)))))))) (q (q (q (q (q (w 0x22643a186d50052 0x146400189190a42 0x258401e81210c1a 0x238407586ad03de) (w 0x404e82ff022a 0xbc41a81b10272 0x3c005830710ae 0x27400984828007)) (q (w 0x3fc296800101fe 0x404e80030026 0x24dc18080248007 0x404e80030017) (w 0xe000809d034a 0x3604e80270019 0x2b4180800701dd 0xf7428a40078002))) (q (q (w 0x7c24686ad03de 0x2744018b371342 0x3400380590b9a 0x3c18385db0002) (w 0xb5426140078006 0x340398038801b 0xdec0cc82ad0a82 0x1eec3d886b51326)) (q (w 0xd7c09b8519024e 0x3bc1978857036a 0x2b400e88350026 0x404e802d1026) (w 0xac47d400d8b9a 0x2bc06a40138002 0x9941538169070e 0xf7423084bd023a)))) (q (q (q (w 0x18942ca8c250836 0x2402289e30542 0x84463801f091a 0x404e81ef0d5a) (w 0xe8c369400980b2 0x24a4513860d0a32 0x2b3c01e88350272 0x1744091810f03e6)) (q (w 0x1ab44b080091232 0xbfc08a88e101d6 0x6c42e68001013a 0x26009883510ae) (w 0x3400480ff11f5 0xc000800f000e 0x2432003c001171a 0x445bc89310ba2))) (q (q (w 0x3c00180070016 0x62001c001013a 0x2462003c10d0036 0x12004c813018a) (w 0x36403d40058a32 0x215c0ee80088017 0x4d41808929028e 0x12c41f7803d002e)) (q (w 0xbfc02d8001013a 0x1409a400986ea 0x125405a84cb000e 0xc0433c892901ca) (w 0x16c004803d0016 0xc258800f05fe 0x6941ba8001013a 0x492002c001013a))))) (q (q (w 0x400e81a3007a 0x133c3068722800f 0x46c183892910ae 0x5fc01380ff026a) (w 0x4e401e801508ae 0xc258856f000e 0x6940028001013a 0x1013a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h63 h64 h91 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z862 65) 85),Z1845,(R u120 Z2692 120)⟩,⟨⟨Z190,Z4002,Z190,Z190⟩,(R u85 Z1107 85),(R u120 Z2047 120),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,(R u28 (R u27 Z1401 27) 28),Z2332,Z3570⟩,⟨Z700,Z1647,Z2476,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z309,Z4023,Z309,Z309⟩,(R u85 Z1167 85),(R Z2138 u58 58),(R u120 Z3304 120)⟩,⟨⟨(R u27 Z529 27),Z4116,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u85 Z1475 85),Z2359,Z3653⟩,⟨Z762,Z1724,(R Z2566 u58 58),Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3966,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 Z1003 28),(R u101 Z1936 101),(R u120 Z2901 120)⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,(R u120 Z1223 120),(R (R Z2218 u105 105) u108 108),Z3333⟩,⟨⟨Z593,Z4136,Z593,Z593⟩,Z1533,Z2382,Z3713⟩,⟨Z790,Z1762,(R (R Z2641 u113 113) u123 123),Z3882⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z472,Z4076,Z472,Z472⟩,Z1305,Z2236,Z3462⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,(R u63 (R u27 Z1566 27) 63),Z2415,Z3760⟩,⟨Z813,Z1801,Z2667,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,Z898,(R Z1865 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z262,Z4006,Z262,Z262⟩,(R u85 Z1111 85),(R u120 Z2051 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,(R u28 Z1405 28),Z2340,Z3578⟩,⟨Z720,(R Z1655 u92 92),Z2485,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z954 27),Z1905,(R u63 Z2823 63)⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,(R u85 Z1171 85),(R Z2143 u58 58),(R u120 Z3308 120)⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,Z1507,Z2366,Z3661⟩,⟨Z773,Z1729,Z2595,Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3970,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1031,(R u101 Z1940 101),(R u120 Z2908 120)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,(R u120 Z1227 120),Z2224,Z3394⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4142,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1540,Z2389,Z3719⟩,⟨Z795,Z1771,(R Z2645 u123 123),Z3886⟩⟩,⟨⟨⟨Z176,Z3990,Z176,Z176⟩,(R u85 Z1069 85),(R u101 Z2000 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z478,Z4081,Z478,Z478⟩,(R (R Z1335 u89 89) u92 92),Z2240,Z3488⟩,⟨(R Z668 u69 69),(R u63 Z1573 63),(R Z2429 u127 127),Z3764⟩,⟨Z817,Z1813,(R u120 Z2678 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R Z1869 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,Z4012,Z290,Z290⟩,(R u21 Z1131 21),(R u120 Z2057 120),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z515 27),Z4106,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u28 Z1409 28),Z2344,Z3613⟩,⟨Z727,(R u37 (R u1 Z1666 1) 37),Z2511,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u37 Z1910 37),(R u120 Z2838 120)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R u120 Z1215 120),Z2170,Z3317⟩,⟨⟨Z551,Z4126,Z551,Z551⟩,Z1518,Z2371,Z3668⟩,⟨Z778,Z1749,Z2607,Z3873⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,(R Z1039 u92 92),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z4067,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2228,Z3420⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1544,Z2395,Z3733⟩,⟨Z804,Z1785,Z2650,Z3898⟩⟩,⟨⟨⟨Z180,Z3994,Z180,Z180⟩,(R u21 Z1077 21),Z2022,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z486,Z4085,Z486,Z486⟩,(R u27 Z1358 27),Z2276,Z3496⟩,⟨Z672,(R (R Z1604 u91 91) u127 127),Z2437,Z3775⟩,⟨Z822,Z1824,Z2682,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R u101 Z1890 101),Z2771⟩,⟨⟨(R Z297 u69 69),Z4019,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1145 21),(R u57 Z2074 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z521,Z4111,Z521,Z521⟩,(R u28 Z1414 28),Z2348,Z3635⟩,⟨Z747,(R u101 (R u65 Z1692 65) 101),Z2553,Z3835⟩⟩,⟨⟨⟨Z87,Z3961,Z87,Z87⟩,(R u28 Z991 28),(R u101 Z1932 101),(R u120 Z2892 120)⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,Z1219,(R Z2195 u59 59),Z3325⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,Z1527,Z2378,Z3707⟩,⟨Z784,Z1753,(R Z2620 u59 59),Z3878⟩⟩,⟨⟨⟨Z150,Z3979,Z150,Z150⟩,(R u21 Z1050 21),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,Z1296,Z2232,Z3454⟩,⟨⟨Z645,Z4156,Z645,Z645⟩,(R u27 Z1559 27),(R u63 Z2402 63),Z3746⟩,⟨Z808,Z1796,Z2657,Z3903⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,(R u21 Z1085 21),Z2042,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z492,Z4089,Z492,Z492⟩,(R u28 (R u27 Z1397 27) 28),(R u101 Z2317 101),Z3525⟩,⟨Z694,(R u28 Z1618 28),(R Z2459 u64 64),Z3782⟩,⟨(R u21 (R u1 Z836 1) 21),Z1841,(R u120 Z2686 120),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z868 65) 85),Z1848,Z2693⟩,⟨⟨Z247,Z4003,Z247,Z247⟩,(R u85 Z1108 85),Z2048,Z3158⟩,⟨⟨Z500,Z4097,Z500,Z500⟩,(R u28 (R u27 Z1402 27) 28),Z2333,Z3574⟩,⟨Z717,Z1648,(R Z2482 u108 108),Z3791⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨⟨Z331,Z4024,Z331,Z331⟩,(R u85 Z1168 85),(R Z2140 u58 58),(R u120 Z3305 120)⟩,⟨⟨(R u27 Z531 27),Z4117,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u85 Z1481 85),Z2361,Z3654⟩,⟨Z765,Z1726,(R Z2567 u58 58),Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 Z1006 28),(R u101 Z1937 101),(R u120 Z2904 120)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R u120 Z1224 120),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3337⟩,⟨⟨Z596,Z4138,Z596,Z596⟩,Z1537,(R u63 Z2385 63),Z3715⟩,⟨Z792,Z1763,(R (R Z2642 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨Z173,Z3987,Z173,Z173⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z474,Z4077,Z474,Z474⟩,(R Z1313 u58 58),Z2237,Z3463⟩,⟨Z657,(R u63 Z1569 63),Z2417,Z3761⟩,⟨Z814,Z1808,(R Z2672 u56 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,(R Z1866 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z284,Z4007,Z284,Z284⟩,(R u85 Z1112 85),(R u120 Z2053 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z506,Z4103,Z506,Z506⟩,(R u28 Z1406 28),Z2341,Z3579⟩,⟨Z721,(R Z1657 u92 92),(R Z2486 u108 108),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z956 27),(R u37 Z1906 37),(R u63 Z2824 63)⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,Z1180,Z2161,Z3309⟩,⟨⟨Z543,Z4122,Z543,Z543⟩,Z1510,Z2368,Z3663⟩,⟨Z775,Z1732,Z2600,Z3863⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3971,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1034,(R u101 Z1941 101),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1228 120),Z2225,Z3399⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4143,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1541,(R u63 Z2390 63),Z3721⟩,⟨Z796,Z1773,(R (R Z2646 u113 113) u123 123),Z3895⟩⟩,⟨⟨⟨Z177,Z3991,Z177,Z177⟩,(R u85 Z1073 85),Z2011,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z479,Z4082,Z479,Z479⟩,(R u28 (R u27 Z1342 27) 28),Z2241,Z3489⟩,⟨(R Z669 u69 69),Z1582,(R Z2432 u127 127),Z3769⟩,⟨Z819,Z1814,(R u120 Z2679 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R Z1870 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z4013,Z291,Z291⟩,(R u21 Z1133 21),Z2059,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,(R u28 Z1410 28),Z2345,Z3619⟩,⟨Z736,(R u37 (R u1 Z1672 1) 37),Z2541,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z983 u91 91),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨Z377,Z4035,Z377,Z377⟩,Z1216,(R Z2191 u59 59),Z3318⟩,⟨⟨Z556,Z4127,Z556,Z556⟩,Z1519,Z2372,Z3670⟩,⟨Z779,Z1750,(R Z2615 u59 59),Z3874⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,(R Z1040 u92 92),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2229,Z3433⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,Z1545,(R u63 Z2398 63),Z3735⟩,⟨Z805,Z1787,Z2651,Z3899⟩⟩,⟨⟨⟨Z181,Z3995,Z181,Z181⟩,(R u21 Z1080 21),Z2026,Z3052⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,(R (R u27 Z1367 27) u59 59),Z2299,Z3517⟩,⟨Z674,(R (R Z1605 u91 91) u127 127),(R Z2456 u64 64),Z3776⟩,⟨Z823,Z1830,Z2683,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨(R Z298 u69 69),Z4020,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R u120 Z3301 120)⟩,⟨⟨(R u27 Z522 27),Z4112,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1447,Z2354,Z3644⟩,⟨Z749,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58),Z3837⟩⟩,⟨⟨⟨Z88,Z3962,Z88,Z88⟩,Z992,(R u101 Z1933 101),(R u120 Z2893 120)⟩,⟨⟨Z397,Z4039,Z397,Z397⟩,Z1220,(R Z2196 u59 59),Z3327⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,Z1529,Z2379,Z3708⟩,⟨Z786,Z1755,Z2627,Z3879⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨Z463,Z4072,Z463,Z463⟩,(R u28 Z1299 28),Z2233,Z3456⟩,⟨⟨Z647,Z4157,Z647,Z647⟩,(R u63 (R u27 Z1560 27) 63),Z2409,Z3756⟩,⟨Z809,Z1797,Z2661,Z3904⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R u57 Z3111 57)⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,(R u28 (R u27 Z1398 27) 28),(R (R Z2325 u105 105) u125 125),Z3563⟩,⟨Z695,(R Z1630 u64 64),(R Z2460 u64 64),Z3784⟩,⟨(R u21 (R u1 Z842 1) 21),Z1842,Z2687,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3929,(R u1 Z10 1),(R u1 Z10 1)⟩,Z883,Z1854,Z2697⟩,⟨⟨Z258,Z4004,Z258,Z258⟩,(R u85 Z1109 85),(R u120 Z2049 120),Z3166⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,(R u28 (R u27 Z1403 27) 28),Z2335,Z3575⟩,⟨Z718,(R Z1653 u92 92),(R Z2483 u108 108),Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z945 27),(R u101 Z1898 101),Z2804⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,(R u85 Z1169 85),(R Z2141 u58 58),Z3306⟩,⟨⟨(R u27 Z532 27),Z4118,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1487 85),Z2362,Z3656⟩,⟨Z771,Z1727,(R Z2590 u113 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1007 28),(R u101 Z1938 101),(R u120 Z2906 120)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,Z1225,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3339⟩,⟨⟨(R Z612 u92 92),Z4139,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1538,Z2387,Z3716⟩,⟨Z793,Z1765,(R Z2643 u113 113),Z3884⟩⟩,⟨⟨⟨Z174,Z3988,Z174,Z174⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z475,Z4079,Z475,Z475⟩,Z1331,Z2238,Z3467⟩,⟨(R Z665 u69 69),(R u63 (R u27 Z1571 27) 63),Z2421,Z3762⟩,⟨Z815,Z1809,(R u120 Z2674 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,Z1867,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,Z1128,(R u120 Z2054 120),(R Z3183 u58 58)⟩,⟨⟨Z510,Z4104,Z510,Z510⟩,(R u28 Z1407 28),Z2342,Z3591⟩,⟨Z723,(R Z1658 u92 92),(R Z2487 u108 108),Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u37 Z1907 37),(R u63 Z2826 63)⟩,⟨⟨(R Z349 u69 69),Z4029,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R u122 Z2162 122),(R u120 Z3310 120)⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,Z1513,Z2369,Z3665⟩,⟨Z776,Z1735,Z2601,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3972,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u37 Z1959 37),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2226,Z3412⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4145,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1542,(R u63 Z2392 63),Z3722⟩,⟨Z797,Z1774,Z2647,Z3896⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R u85 (R Z1075 u69 69) 85),Z2016,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z480,Z4083,Z480,Z480⟩,(R u28 (R u27 Z1347 27) 28),Z2242,Z3491⟩,⟨(R Z670 u69 69),Z1587,(R Z2434 u127 127),Z3773⟩,⟨Z820,Z1817,(R u120 Z2680 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z293,Z4014,Z293,Z293⟩,(R u21 Z1140 21),(R u57 Z2067 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z518 27),Z4108,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 Z1412 28),Z2346,Z3620⟩,⟨Z737,(R u37 (R u1 Z1677 1) 37),Z2547,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3958,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z988 u91 91),(R u37 Z1912 37),(R Z2858 u127 127)⟩,⟨⟨Z378,Z4036,Z378,Z378⟩,(R u120 Z1217 120),(R Z2193 u59 59),Z3321⟩,⟨⟨(R Z559 u91 91),Z4128,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1520,Z2373,Z3689⟩,⟨Z780,Z1751,(R Z2616 u59 59),Z3875⟩⟩,⟨⟨⟨Z146,Z3976,Z146,Z146⟩,(R Z1041 u92 92),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4069,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1288,Z2230,Z3439⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1551,(R u63 Z2399 63),Z3737⟩,⟨Z806,Z1788,Z2655,Z3900⟩⟩,⟨⟨⟨Z182,Z3996,Z182,Z182⟩,(R u21 Z1081 21),Z2029,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z489,Z4087,Z489,Z489⟩,(R u28 (R u27 Z1395 27) 28),(R u101 Z2304 101),Z3521⟩,⟨Z677,Z1606,Z2457,Z3778⟩,⟨Z827,Z1839,(R u120 Z2684 120),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z931,(R u101 Z1892 101),(R Z2777 u56 56)⟩,⟨⟨Z305,Z4021,Z305,Z305⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3302⟩,⟨⟨(R u27 Z524 27),Z4114,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u21 Z1449 21),Z2356,Z3645⟩,⟨Z751,Z1712,(R Z2563 u58 58),Z3840⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3963,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z994 28),(R u101 Z1934 101),(R u120 Z2895 120)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,(R u120 Z1221 120),Z2214,Z3328⟩,⟨⟨(R u28 Z577 28),Z4134,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1530,Z2380,Z3710⟩,⟨Z787,Z1760,Z2630,Z3880⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z466,Z4073,Z466,Z466⟩,(R u28 Z1300 28),Z2234,Z3458⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,(R u63 Z1562 63),Z2412,Z3758⟩,⟨Z810,Z1799,Z2662,Z3905⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,(R u85 Z1104 85),Z2044,(R u57 Z3112 57)⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,(R u28 (R u27 Z1399 27) 28),Z2329,Z3566⟩,⟨Z697,Z1636,(R Z2461 u64 64),Z3786⟩,⟨(R u21 (R u1 Z847 1) 21),Z1843,(R u120 Z2690 120),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,Z1857,Z2700⟩,⟨⟨Z261,Z4005,Z261,Z261⟩,(R u85 Z1110 85),Z2050,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z502,Z4099,Z502,Z502⟩,(R u28 (R u27 Z1404 27) 28),Z2336,Z3577⟩,⟨Z719,(R Z1654 u92 92),(R Z2484 u108 108),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3949,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z953 27),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z335,Z4026,Z335,Z335⟩,(R u85 Z1170 85),(R Z2142 u58 58),(R u120 Z3307 120)⟩,⟨⟨Z539,Z4119,Z539,Z539⟩,Z1500,Z2365,Z3658⟩,⟨Z772,Z1728,Z2594,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3969,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u101 Z1939 101),(R u120 Z2907 120)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u120 Z1226 120),(R (R Z2222 u105 105) u123 123),Z3341⟩,⟨⟨(R Z613 u108 108),Z4141,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1539,(R u63 Z2388 63),Z3718⟩,⟨Z794,Z1770,(R (R Z2644 u113 113) u123 123),Z3885⟩⟩,⟨⟨⟨Z175,Z3989,Z175,Z175⟩,(R u85 Z1068 85),(R u101 Z1999 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,(R u122 Z1333 122),Z2239,Z3475⟩,⟨(R Z666 u69 69),(R u63 (R u27 Z1572 27) 63),Z2426,Z3763⟩,⟨Z816,Z1811,Z2676,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R Z1868 u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z288,Z4011,Z288,Z288⟩,Z1129,(R u120 Z2056 120),(R Z3208 u125 125)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,(R u28 Z1408 28),Z2343,Z3598⟩,⟨Z724,Z1659,(R u57 Z2490 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u37 Z1908 37),(R Z2829 u56 56)⟩,⟨⟨(R Z352 u69 69),Z4031,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1213,(R (R Z2165 u105 105) u108 108),(R Z3313 u127 127)⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1516,Z2370,Z3666⟩,⟨Z777,Z1737,Z2606,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3973,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R u37 Z1960 37),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),Z2227,Z3415⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4146,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1543,(R u63 Z2394 63),Z3724⟩,⟨Z798,Z1775,Z2649,Z3897⟩⟩,⟨⟨⟨Z179,Z3993,Z179,Z179⟩,Z1076,Z2020,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,(R u27 Z1353 27),Z2243,Z3495⟩,⟨Z671,(R (R Z1602 u91 91) u127 127),Z2435,Z3774⟩,⟨Z821,Z1818,Z2681,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u101 Z1889 101),Z2770⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z520 27),Z4109,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u28 Z1413 28),Z2347,Z3632⟩,⟨Z740,(R u37 (R u1 Z1678 1) 37),Z2548,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨Z385,Z4037,Z385,Z385⟩,(R u120 Z1218 120),(R Z2194 u59 59),Z3322⟩,⟨⟨(R Z564 u91 91),Z4130,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1521,Z2376,Z3690⟩,⟨Z781,Z1752,(R Z2618 u59 59),Z3876⟩⟩,⟨⟨⟨Z148,Z3978,Z148,Z148⟩,(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,Z1294,Z2231,Z3451⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,Z1553,(R u63 Z2401 63),Z3739⟩,⟨Z807,Z1791,Z2656,Z3901⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,(R u21 Z1083 21),(R Z2034 u56 56),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,(R u28 (R u27 Z1396 27) 28),(R u101 Z2311 101),Z3524⟩,⟨Z683,Z1609,(R Z2458 u64 64),Z3780⟩,⟨Z830,Z1840,(R u120 Z2685 120),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨Z308,Z4022,Z308,Z308⟩,(R u85 Z1166 85),Z2117,Z3303⟩,⟨⟨(R u27 Z528 27),Z4115,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1470,Z2358,Z3652⟩,⟨Z754,Z1723,(R Z2565 u58 58),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3964,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1000 28),(R u101 Z1935 101),(R u120 Z2896 120)⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,Z1222,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3331⟩,⟨⟨Z587,Z4135,Z587,Z587⟩,Z1532,Z2381,Z3712⟩,⟨Z788,Z1761,Z2639,Z3881⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,(R u85 Z1061 85),(R u101 Z1995 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z469,Z4074,Z469,Z469⟩,(R u28 Z1302 28),Z2235,Z3460⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,(R u63 Z1563 63),Z2413,Z3759⟩,⟨Z811,Z1800,Z2663,Z3906⟩⟩,⟨⟨⟨Z187,Z4001,Z187,Z187⟩,(R u85 Z1106 85),(R u120 Z2045 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z498,Z4093,Z498,Z498⟩,(R u28 (R u27 Z1400 27) 28),Z2330,Z3569⟩,⟨Z698,Z1646,Z2475,Z3787⟩,⟨(R u21 (R u1 Z849 1) 21),Z1844,(R u120 Z2691 120),Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
