import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2676425 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11745419407) (lf 123709890978005) (lf 3539285)) (node (lf 792713258540826760) (lf 66524816023607) (lf 9076870068535266394278) (lf 10469269532)) (node (lf 84122707067016) (lf 106115691421873) (lf 2023635) (lf 126455112319016)) (node (lf 8412490009117514285188) (lf 14966972559) (lf 8120967233) (lf 125358687682646))) (node (node (lf 4630814725) (lf 12953460905) (lf 9298154428528259072156) (lf 3408231)) (node (lf 46732801155093) (lf 12819341499) (lf 136904835915945) (lf 98966650126366)) (node (lf 981886983818403986) (lf 55531042086981) (lf 2023543) (lf 138550545711156)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3440925) (lf 15772467302))) (node (node (lf 11208351879) (lf 93091568025198314593337380) (lf 123710025212113) (lf 3539325)) (node (lf 7822122132367603810436) (lf 139101174472891) (lf 16980484325) (lf 12214255651)) (node (lf 999886538786652302) (lf 4765294601) (lf 2039929) (lf 117660629778496)) (node (lf 1044931881915957412) (lf 1108007568553853078) (lf 3391797) (lf 1044931881915957412))) (node (node (lf 24740957921293) (lf 93696104730989123407757334) (lf 130307766132901) (lf 10200834072)) (node (lf 118207768879251) (lf 4228341815) (lf 130857723298000) (lf 15436374118)) (node (lf 1466531) (lf 14832771277) (lf 114852565098911132447113276) (lf 15436636262)) (node (lf 7315365933) (lf 991329) (lf 3440961) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 16040452239) (lf 121510733455517) (lf 3539287)) (node (lf 1543675923) (lf 35737953542185) (lf 1908841) (lf 100066027552796)) (node (lf 10268885128) (lf 12953551024) (lf 2056371) (lf 138549740404776)) (node (lf 56628003282983) (lf 123709085573265) (lf 3252619) (lf 136353804124246))) (node (node (lf 13221568645) (lf 3691421747) (lf 6376054815) (lf 3539303)) (node (lf 117108257235091) (lf 12550824091) (lf 16712016041) (lf 116558836432926)) (node (lf 85837127663781805736280084) (lf 1026932878448541828) (lf 974951) (lf 116560447045686)) (node (lf 57728186064937) (lf 120960574963908) (lf 3490079) (lf 16644923512))) (node (node (lf 13356032135) (lf 93091568025198314593222676) (lf 15101313232) (lf 3539327)) (node (lf 30238247673875) (lf 106115557138589) (lf 16980484269) (lf 1597475)) (node (lf 35736342749213) (lf 1695949) (lf 2040054) (lf 15772155968)) (node (lf 10994736881380318609442) (lf 8120885333) (lf 3522869) (lf 10994736881380318609442))) (node (node (lf 918828892453707908) (lf 855784546461073558) (lf 1044961022799544484) (lf 100065759117336)) (node (lf 100615582834823) (lf 4228243487) (lf 130857454665904) (lf 16644333688)) (node (lf 55528357437477) (lf 15906480325) (lf 139104999932092) (lf 16644595832)) (node (lf 12684992677) (lf 1794139) (lf 3375433) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 11215908654132681342992) (lf 139103322218701) (lf 3514795)) (node (lf 10403111059) (lf 66524279119897) (lf 66527500754985) (lf 117658213859356)) (node (lf 32437673631771) (lf 680003) (lf 8121131109) (lf 13087703092)) (node (lf 127005338443943) (lf 1728595) (lf 3449251) (lf 15033262176))) (node (node (lf 13221798021) (lf 3691405331) (lf 123710025162959) (lf 3252619)) (node (lf 117108525703317) (lf 35738221977629) (lf 876643) (lf 126454441230366)) (node (lf 121508719730837) (lf 6912925767) (lf 7986798647) (lf 126456051843126)) (node (lf 89464347826477860678582280) (lf 120960574849172) (lf 3424553) (lf 89464347826477860678582280))) (node (node (lf 22541666230281) (lf 99517749035156) (lf 1876069) (lf 100065222246416)) (node (lf 47832447000599) (lf 139101174472861) (lf 7449927759) (lf 14228414548)) (node (lf 35736342732817) (lf 1695939) (lf 1024123) (lf 14228676692)) (node (lf 1433763) (lf 991319) (lf 3506487) (lf 1433763))) (node (node (lf 96217938927759) (lf 1107989974220062870) (lf 108203214782563847118798918) (lf 116558433779736)) (node (lf 118208171532423) (lf 106115691372703) (lf 1007715) (lf 100066832859176)) (node (lf 55528894341157) (lf 1695823) (lf 14093861976347205419070) (lf 123159530176596)) (node (lf 1433647) (lf 14967070931) (lf 3539273) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 12953460911) (lf 139103053717661) (lf 3457381)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 8121032745) (lf 15771861020)) (node (lf 120409073868947) (lf 1728707) (lf 8389566517) (lf 125356405981236)) (node (lf 6715398561535624495238) (lf 14698586323) (lf 3178765) (lf 126459138850916))) (node (node (lf 9597689991) (lf 12550856883) (lf 122609976598687) (lf 3375485)) (node (lf 99516339626117) (lf 68723570810909) (lf 2056427) (lf 11274616867)) (node (lf 17044242358287) (lf 127008023044231) (lf 16712130743) (lf 138550679928886)) (node (lf 128104984289445) (lf 1108007568553951430) (lf 3244331) (lf 128104984289445))) (node (node (lf 92919001325703) (lf 93694038668630720082395158) (lf 107598678058756990325784612) (lf 125353990062096)) (node (lf 47832447049751) (lf 9298010295745849426076) (lf 16040714415) (lf 15033720928)) (node (lf 417827) (lf 1925339) (lf 1135045110511911098) (lf 15033983072)) (node (lf 1925307) (lf 6510256153) (lf 3440955) (lf 1925307))) (node (node (lf 927837190414786694) (lf 31339772813337) (lf 131407277777095) (lf 126454038577176)) (node (lf 7896026205551422750854) (lf 860289795624386718) (lf 679987) (lf 116559507521576)) (node (lf 99517413499013) (lf 14966972615) (lf 991329) (lf 15772319828)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3391829) (lf 7449600047))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 139103322218715) (lf 3359063)) (node (lf 936845489248256140) (lf 31339772715033) (lf 8781695141208057757862) (lf 10940022812)) (node (lf 84122707067016) (lf 12953567420) (lf 2023603) (lf 11275165736)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 1729450434685042752) (lf 126458199326806))) (node (node (lf 9463472261) (lf 12953460881) (lf 1826911) (lf 3424615)) (node (lf 29139004465157) (lf 12685107355) (lf 16712016101) (lf 100066161770526)) (node (lf 981886983952621714) (lf 125908377247941) (lf 991351) (lf 105565330604086)) (node (lf 31339370061863) (lf 1744981) (lf 3490077) (lf 136354877866086))) (node (node (lf 13355835527) (lf 93091568025198314593337364) (lf 123709958095056) (lf 3359103)) (node (lf 7822230220957885309074) (lf 103916399665309) (lf 15906676941) (lf 12215148598)) (node (lf 999903581552427150) (lf 565257) (lf 8121032761) (lf 123158187999296)) (node (lf 1044928033423917192) (lf 9076798001593970114710) (lf 3424565) (lf 1044928033423917192))) (node (node (lf 42333143965709) (lf 93696104730988573316399126) (lf 128108474179749) (lf 10939990040)) (node (lf 87421443301511) (lf 4228341791) (lf 130857723297968) (lf 1925155)) (node (lf 1859747) (lf 15906513101) (lf 139104127525053) (lf 1925187)) (node (lf 11879686309) (lf 794649) (lf 3473729) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 1450033) (lf 123709890928845) (lf 3359067)) (node (lf 10134659219) (lf 66524816023605) (lf 7047274597) (lf 10469531676)) (node (lf 10268868744) (lf 1597507) (lf 1859763) (lf 100067638165556)) (node (lf 30239321546759) (lf 15101206733) (lf 3293443) (lf 138552827412566))) (node (node (lf 13221601413) (lf 3959857203) (lf 6375989279) (lf 3482023)) (node (lf 117110136283283) (lf 16845856923) (lf 1117020816129425576) (lf 117658348077086)) (node (lf 85837127663781805736280076) (lf 1026937276495052932) (lf 974935) (lf 117659958689846)) (node (lf 89464347826477860678582308) (lf 120960574963860) (lf 3522847) (lf 16913358972))) (node (node (lf 1122313) (lf 103915996995733) (lf 15101296848) (lf 3211649)) (node (lf 30238650343447) (lf 139101174472885) (lf 139104127590573) (lf 1335363)) (node (lf 53328528793629) (lf 1679555) (lf 16712122600) (lf 136352327729216)) (node (lf 1433773) (lf 5839167513) (lf 3359031) (lf 1433773))) (node (node (lf 17043571204103) (lf 1107989974220161190) (lf 1062975421309026468) (lf 105563317338136)) (node (lf 118207768879239) (lf 106115691405495) (lf 129757943038128) (lf 16912449571)) (node (lf 29139809902597) (lf 13758931085) (lf 139104060407996) (lf 16912449603)) (node (lf 15906218149) (lf 104576584825608357357961242) (lf 3424585) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 123709890863261) (lf 3375461)) (node (lf 14161207443) (lf 35737953443865) (lf 7047274537) (lf 123155772080156)) (node (lf 50029859676187) (lf 811075) (lf 8121131061) (lf 116560312827956)) (node (lf 100616656707719) (lf 6107603027) (lf 3514795) (lf 15772418144))) (node (node (lf 1105927) (lf 12282405043) (lf 123710025162911) (lf 3449251)) (node (lf 99516071190661) (lf 68723839311925) (lf 1941739) (lf 15771877406)) (node (lf 990895282651873428) (lf 6912794631) (lf 7986667575) (lf 12214689846)) (node (lf 89464347826477860678565896) (lf 1761367) (lf 3457321) (lf 89464347826477860678565896))) (node (node (lf 2751602697) (lf 846776247694688404) (lf 107598678076773038304280644) (lf 9664225296)) (node (lf 30238650327059) (lf 139100905971885) (lf 7449927727) (lf 14362001443)) (node (lf 1335331) (lf 1794255) (lf 1007675) (lf 14362001475)) (node (lf 1532079) (lf 712729) (lf 3522871) (lf 1532079))) (node (node (lf 113811198713999) (lf 9076653868811560468630) (lf 108203214782563847118798886) (lf 117657945423896)) (node (lf 118209782210711) (lf 106115691307167) (lf 1007699) (lf 105564391079976)) (node (lf 55528894275589) (lf 14027448519) (lf 1024121) (lf 125358553464916)) (node (lf 3288719399) (lf 14967070875) (lf 3244363) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 106114751766697) (lf 139103053652125) (lf 3506533)) (node (lf 1220629) (lf 1531963) (lf 15638257893) (lf 136349911810076)) (node (lf 837756402579759250) (lf 1613893) (lf 7852564565) (lf 126455917625396)) (node (lf 8486322024707362447522) (lf 14295916691) (lf 3440913) (lf 15772450916))) (node (node (lf 10134560903) (lf 12282388627) (lf 1008928926708908190) (lf 3391869)) (node (lf 117108525670533) (lf 68723570745373) (lf 1941613) (lf 11275624488)) (node (lf 86441664369572614550798358) (lf 963883583311200390) (lf 16577781975) (lf 12885450816)) (node (lf 128104447385737) (lf 999917328870719638) (lf 3309867) (lf 128104447385737))) (node (node (lf 84122371432581) (lf 93696104730989123407855654) (lf 107598678076773038304034852) (lf 15771762704)) (node (lf 47832446984199) (lf 1564735) (lf 1076488969238724782) (lf 15301640227)) (node (lf 811043) (lf 1053962173398220994) (lf 2072701) (lf 15301640259)) (node (lf 1053944579064430754) (lf 991317) (lf 3506491) (lf 1053944579064430754))) (node (node (lf 927837191354310790) (lf 66524279136309) (lf 131407277777063) (lf 15771828248)) (node (lf 1253401) (lf 1581121) (lf 111830139851395718072385586) (lf 117659019165736)) (node (lf 125906229502117) (lf 16040714439) (lf 991297) (lf 136353669906516)) (node (lf 11879702695) (lf 1810525) (lf 3424597) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 12819226767) (lf 123709890977949) (lf 3473751)) (node (lf 936845489248256136) (lf 66524279136297) (lf 9076843046387410583718) (lf 92369446043676)) (node (lf 10268885140) (lf 106115624304816) (lf 2056419) (lf 15771959336)) (node (lf 1368103) (lf 1712209) (lf 3195139) (lf 14362173526))) (node (node (lf 10000343173) (lf 7084346957107568115856) (lf 52232909938719) (lf 3457383)) (node (lf 46732801187861) (lf 12819325083) (lf 15638241449) (lf 105563719991326)) (node (lf 1286173) (lf 125908377182341) (lf 8121147479) (lf 12214362166)) (node (lf 31339370061861) (lf 102762974726246480931749908) (lf 3359007) (lf 138553901154406))) (node (node (lf 11208417415) (lf 93091568007182266614972436) (lf 15101313244) (lf 3383707)) (node (lf 7822230220957683957892) (lf 139100906021045) (lf 15906676909) (lf 12885426211)) (node (lf 18144022470681) (lf 12101532530699875680264) (lf 16712122600) (lf 125357211287616)) (node (lf 1044931881915957384) (lf 6510272597) (lf 3473717) (lf 1044931881915957384))) (node (node (lf 9887797121270329483268) (lf 105015642742935) (lf 1062977070778040516) (lf 92369177608216)) (node (lf 100615985504407) (lf 4228309039) (lf 1071986469257216176) (lf 1925283)) (node (lf 1351717) (lf 14027432077) (lf 139105000063196) (lf 1925315)) (node (lf 12685025453) (lf 8120967193) (lf 3522881) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 26941055115281) (lf 139103322218709) (lf 3440987)) (node (lf 10403094675) (lf 31339638497305) (lf 57731273498665) (lf 13087506460)) (node (lf 1269787) (lf 565315) (lf 1728691) (lf 105565196386356)) (node (lf 56628540153895) (lf 123709085556881) (lf 3326211) (lf 125359358771296))) (node (node (lf 11074183301) (lf 3557187603) (lf 123710025195735) (lf 3359091)) (node (lf 86321931657349) (lf 1548349) (lf 893035) (lf 123155906297886)) (node (lf 85837127663780156267462668) (lf 1630279) (lf 974903) (lf 123157516910646)) (node (lf 89464347790445215167578120) (lf 117112082825364) (lf 3375401) (lf 138555109113976))) (node (node (lf 2751537159) (lf 103366241173668) (lf 6913040483) (lf 3342721)) (node (lf 47830836387863) (lf 106115557073053) (lf 9298226494919463764140) (lf 1597603)) (node (lf 35736342749209) (lf 1794253) (lf 2040040) (lf 138551351017536)) (node (lf 1532077) (lf 794711) (lf 3408183) (lf 1532077))) (node (node (lf 25840603766799) (lf 1107989974220161174) (lf 1062977070777794724) (lf 10201096216)) (node (lf 118209782161559) (lf 106115691405471) (lf 958515) (lf 16912769148)) (node (lf 55528894308389) (lf 15906611405) (lf 1007679) (lf 16913031292)) (node (lf 12684992653) (lf 14967087323) (lf 3457353) (lf 12684992653)))) (node (node (node (lf 873787397950718084) (lf 11879702697) (lf 139103322218653) (lf 3391845)) (node (lf 12013756563) (lf 66524816023593) (lf 8121032805) (lf 125354795368476)) (node (lf 87421711769747) (lf 1614019) (lf 8389566565) (lf 117659824472116)) (node (lf 127005875314855) (lf 6107619411) (lf 3547567) (lf 136354475212896))) (node (node (lf 2617434119) (lf 12550840499) (lf 123710025097375) (lf 3187075)) (node (lf 117108257235077) (lf 33538661785629) (lf 1958123) (lf 136350046027806)) (node (lf 990895282651824268) (lf 127008023109831) (lf 16712130791) (lf 15772074038)) (node (lf 128104984289447) (lf 103367511432038389123694614) (lf 3522857) (lf 128104984289447))) (node (node (lf 2751668233) (lf 103366241058964) (lf 107598678076773038304280612) (lf 116557896908816)) (node (lf 47832446984211) (lf 139100905971869) (lf 16040911055) (lf 14362632278)) (node (lf 303139) (lf 1925327) (lf 16980599003) (lf 14362894422)) (node (lf 1925295) (lf 8120885273) (lf 3359035) (lf 1925295))) (node (node (lf 96217938911367) (lf 35737953558581) (lf 108203214755541699262988326) (lf 123155503644696)) (node (lf 118209782145159) (lf 105015911309471) (lf 811091) (lf 11274838056)) (node (lf 99517145063557) (lf 14966989007) (lf 1024097) (lf 126458065109076)) (node (lf 4228259887) (lf 14698569883) (lf 3293515) (lf 4228259887)))) (node (node (node (lf 4630618117) (lf 106114751766673) (lf 8265136760400524181660) (lf 3539301)) (node (lf 46731190509587) (lf 4228358203) (lf 16712016103) (lf 10603487262)) (node (lf 981871590655615122) (lf 6778626117) (lf 7852564533) (lf 15772057652)) (node (lf 8486285992611741450374) (lf 14698602707) (lf 3490073) (lf 136354743648356))) (node (node (lf 11208302727) (lf 1482805) (lf 1004422578034032798) (lf 3416479)) (node (lf 117110136283269) (lf 106115557187765) (lf 68726792429645) (lf 12080021539)) (node (lf 86441664369572614550765582) (lf 1035941177349128326) (lf 16577781943) (lf 13087801408)) (node (lf 128104984289417) (lf 1108007568553951382) (lf 3178801) (lf 128104984289417))) (node (node (lf 92919001325701) (lf 93696104730989123407855638) (lf 130307497681061) (lf 136349106503696)) (node (lf 87421443301523) (lf 35738356211743) (lf 15906709713) (lf 15302156388)) (node (lf 1351843) (lf 1679437) (lf 8389615725) (lf 15302418532)) (node (lf 1417261) (lf 696345) (lf 3375425) (lf 1417261))) (node (node (lf 82209907429036952849072136) (lf 35737953558569) (lf 128108608413863) (lf 136349643374616)) (node (lf 84626873552489231146975240) (lf 4362592317) (lf 2056439) (lf 123156577386536)) (node (lf 125906229436549) (lf 13893165199) (lf 794689) (lf 138552693194836)) (node (lf 12819243183) (lf 53332555767837) (lf 3473749) (lf 12819243183))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 139103053766869) (lf 3490135)) (node (lf 936845489248239752) (lf 66524279136281) (lf 9076870067985174806694) (lf 98966515908636)) (node (lf 84122707067016) (lf 12953567408) (lf 2056403) (lf 136350717116456)) (node (lf 30239724216359) (lf 15101206735) (lf 3227907) (lf 15772336214))) (node (node (lf 11074084997) (lf 1466419) (lf 6376087583) (lf 3506535)) (node (lf 99516071190675) (lf 16845889723) (lf 136904835899561) (lf 10603749406)) (node (lf 33537051025429) (lf 954875284410613892) (lf 8121147447) (lf 13087719478)) (node (lf 31339370061833) (lf 121510330671253) (lf 3440927) (lf 16643981419))) (node (node (lf 13355901063) (lf 93091568025196665124454420) (lf 123709958095056) (lf 3441023)) (node (lf 1237015) (lf 106115557138605) (lf 16980484301) (lf 12886237248)) (node (lf 18144022470673) (lf 12175328519692063703106) (lf 16712122600) (lf 126456722931776)) (node (lf 1044931881915941000) (lf 712789) (lf 3506485) (lf 1044931881915941000))) (node (node (lf 112711552868493) (lf 135802505322647) (lf 1062977070778040484) (lf 98966247473176)) (node (lf 118208171548823) (lf 4228309023) (lf 130857723101360) (lf 16643981347)) (node (lf 29140078370853) (lf 14832738501) (lf 139105000063164) (lf 16643981379)) (node (lf 15906250925) (lf 991257) (lf 3547567) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 35737416572945) (lf 123709890928797) (lf 3318163)) (node (lf 14161191059) (lf 66524279119913) (lf 8121032807) (lf 116558702215196)) (node (lf 17044376608787) (lf 581699) (lf 1126035161941164210) (lf 12080144436)) (node (lf 96218610196615) (lf 15101206673) (lf 3350935) (lf 126458870415456))) (node (node (lf 13221666949) (lf 3959873587) (lf 123710025195679) (lf 3391859)) (node (lf 99516339658901) (lf 68723570860085) (lf 909419) (lf 125354929586206)) (node (lf 85837127663781805736230924) (lf 6912860231) (lf 7986798679) (lf 125356540198966)) (node (lf 89464347826474012186542088) (lf 990909030104334484) (lf 3408169) (lf 89464347826474012186542088))) (node (node (lf 2751537157) (lf 103366241173652) (lf 15504023779) (lf 92368640737296)) (node (lf 30238247673863) (lf 139101174472877) (lf 1957999) (lf 14227767331)) (node (lf 35736342749201) (lf 1925325) (lf 2056315) (lf 14227767363)) (node (lf 1925293) (lf 6510272537) (lf 3473719) (lf 1925293))) (node (node (lf 43432789811215) (lf 1107986125593821334) (lf 1892455) (lf 13087473688)) (node (lf 118209782145171) (lf 106115691372719) (lf 974899) (lf 98967321215016)) (node (lf 55528088969221) (lf 15906480269) (lf 909375) (lf 117661971955796)) (node (lf 15906349229) (lf 14832853147) (lf 3490121) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 139103053717709) (lf 3424613)) (node (lf 14161240211) (lf 66524816023577) (lf 7047258153) (lf 10469859356)) (node (lf 120409073901723) (lf 1630403) (lf 8389566549) (lf 123157382692916)) (node (lf 127005875364007) (lf 14430150867) (lf 3383707) (lf 138553498501216))) (node (node (lf 4764917767) (lf 12148170899) (lf 122610245099679) (lf 3219847)) (node (lf 117110136316053) (lf 68723570810925) (lf 1925347) (lf 138549069316126)) (node (lf 1302559) (lf 118211393151111) (lf 16712130775) (lf 136351656640566)) (node (lf 97318121808009) (lf 122609976533143) (lf 3162411) (lf 97318121808009))) (node (node (lf 84122371432583) (lf 1499191) (lf 107598382910851810972958756) (lf 117657408552976)) (node (lf 30238650327047) (lf 9298023808194401632412) (lf 16040911023) (lf 15033172003)) (node (lf 319523) (lf 1794243) (lf 16980598971) (lf 15033172035)) (node (lf 1532067) (lf 794709) (lf 3391803) (lf 1532067))) (node (node (lf 113810124955783) (lf 31339772813353) (lf 108203214782563847118569510) (lf 125354526933016)) (node (lf 7895918115861830975622) (lf 864796144299262110) (lf 811059) (lf 13087604776)) (node (lf 125906229469349) (lf 16040730831) (lf 1024065) (lf 14227955796)) (node (lf 7449485359) (lf 16846119067) (lf 3375445) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 12953460909) (lf 9298167940976811278492) (lf 3359079)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 15638257833) (lf 92369580261406)) (node (lf 981886983952629915) (lf 6778691653) (lf 7852433461) (lf 136351522422836)) (node (lf 8486322024707295297670) (lf 14430134419) (lf 3375389) (lf 138553766936676))) (node (node (lf 13355786375) (lf 93089501971846011145191444) (lf 1843297) (lf 3441021)) (node (lf 6641530511650192507012) (lf 106115557187741) (lf 68726792429613) (lf 12080930868)) (node (lf 122608365592727) (lf 581701) (lf 16577650871) (lf 116561118134336)) (node (lf 792726454291169416) (lf 1108003719927611542) (lf 3375413) (lf 792726454291169416))) (node (node (lf 756683911430455428) (lf 93696104703966975552176150) (lf 130307766132933) (lf 86871619387416)) (node (lf 100615582834835) (lf 4362592311) (lf 15638077617) (lf 15435874339)) (node (lf 1368227) (lf 14027432133) (lf 8389500989) (lf 15435874371)) (node (lf 4094042157) (lf 8120868889) (lf 3408193) (lf 4094042157))) (node (node (lf 82209907429036952849055752) (lf 35737953558553) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 84122774184073) (lf 96716463925156082222497824) (lf 2023651) (lf 125355600674856)) (node (lf 6641602578041397330052) (lf 16040845519) (lf 8389599329) (lf 123159664394326)) (node (lf 12819226791) (lf 68725718556701) (lf 3490133) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebe14a82810de1 0x1ec602b805b0029 0x9a6134850304e1 0x1852138c23304d9) (w 0x28412147b38c7a 0x93a050c2290a3e 0x191430147b58592 0x1ede32285ca8c07)) (q (w 0x1e231dc63d0c75 0x142c24047b98412 0xbc19447bb8a06 0xea41d584c10f7b) (w 0x1efe1cc85550aca 0x1f0621a842f06b5 0x1f0e2b285070755 0x1f1606c822904b9))) (q (q (w 0x1f1e05380b30029 0x52321c6450c85 0xf023e4c0dd01c6 0x90a1ddc3bb0a02) (w 0x13f42b247cb813e 0x76a3e7c5490f9b 0x11c23e8c2ed05e6 0x2dc1d547d3889a)) (q (w 0x170c31985a08fab 0x165c31684fa8faf 0x170e31985c28fb3 0x96c3edc7b70b7d) (w 0x164432385708fbb 0x18f42fc45918c46 0x1f7e13d82448bf3 0xef22fdc6330bf5)))) (q (q (q (w 0x2dc34747e18866 0x86c0ed46878d0e 0x1a3e11083088437 0x1f7a3f1c5cb04b5) (w 0x13b411f47df8452 0x2dc377423f8492 0x2dc39442498df2 0x2dc3bd44ed8e16)) (q (w 0x13042b547e58e3e 0x164e2c985a28fcf 0x168e3be80b70e41 0x1fa62dd860f0be9) (w 0x15223f5c1c9068e 0x64c13747ed8a6e 0x1fbe29c85488327 0x15a23f8c5750f59))) (q (q (w 0x1f743ef47f38596 0x14dc2a547dd84f6 0x1fde1cb83aa8feb 0x1f7611485270fb9) (w 0x15a23fcc4f708b1 0x2c438947fb85aa 0xeaa343c687015e 0x78c0ed47fd8832)) (q (w 0x200631e85c08fff 0x200e37487690029 0x106e20d84c70ad5 0x20162ff86110b8d) (w 0x201e12384f90749 0x15aa2ffc6110bfd 0x10041ad48098976 0x79c0ed480b8816))))) (q (q (q (q (w 0xbb617982ed101b 0x187a407c4330775 0x204e30988118c8a 0x2056280850d04dd) (w 0x110a40bc55507f1 0x16ec0e448198822 0x1fee20a87fa9037 0x207607580e10029)) (q (w 0x1aa240fc0af0215 0x20863a886d10f92 0x584361853f04dd 0x37c00a482382be) (w 0xb44184482581d2 0x20a6319863e904f 0x16ba415c2df04b5 0x6ac2e0c5c10c7a))) (q (q (w 0x16c431985e0905b 0xed42ca86088bc3 0xba40e4482f8ba6 0x18c42c342e385c6) (w 0x76a418c0010b72 0x18cc2d8483385a6 0x20ce1628832906b 0x11f441bc5350a8d)) (q (w 0x20e6114824088fb 0x96a41dc23304a1 0x163c2c6483d8452 0xbd40f481da8b1b) (w 0x8cc1388251049e 0x163e308860685eb 0x1162303c23903b5 0xc0a41fc16d092e)))) (q (q (q (w 0x79c270484185d6 0x14cc3e2484389d2 0x138442184cc8f8b 0x211630885ee9087) (w 0xc2418382cd0fa1 0x17ee2fd863e908f 0x1624424c5870001 0x165e2cb87e28b13)) (q (w 0x138c27483630999 0x65c303826c8fc7 0x8cc126460782be 0x16d62ca85b49097) (w 0x522e9c5950ba5 0x6440ed484d846e 0x16562ca85c88323 0x7222e4c8310391))) (q (q (w 0xaf40ed48318b72 0x21463d985ae909f 0x17b2429c1e9049d 0x32c13045ed8c56) (w 0x215e17388558a5a 0x1d322d9c62b0b65 0xa4c37848598afa 0xa0c379485b8e46)) (q (w 0x96213fc85b04fe 0x1a8a12cc26109de 0xa400a40cd819a 0x5b424b81ae84c3) (w 0x216e10e808289df 0x172c42ec6450b59 0x218604d810490bf 0x1e2431c3970779)))))) (q (q (q (q (q (w 0xb1c42740798402 0x1f6e3ed8242909f 0x1ea432c3970759 0xb400a42018402) (w 0x219e425824f0116 0x2e4434c1e30301 0xb24127824d0612 0x21b60f1830890d7)) (q (w 0x21be127802d0302 0x22c0bd886b0181 0x76c127884b005a 0x213a438c233109e) (w 0x21ce1838303042e 0x140c2b384610499 0x11862a6854909fa 0x93243ac4a30a8d))) (q (q (w 0x79c2b3850903c6 0xc0c18487d103cf 0x1fb41e9872a90ef 0x21bc0bd87d090f3) (w 0xc1a43dc24d0606 0x213c179887d8432 0x1fbc43c42f390f6 0x87c184487b8506)) (q (w 0x44408987ea90ff 0xd1c3f482e29103 0x212a3f4c06300c2 0x213c0ed817982f2) (w 0x3bc17582ef1006 0x14fc137826b01ea 0x1cdc11983d30f12 0x1ea4374874b0e3e)))) (q (q (q (w 0xa0c14c828d10f6 0x220e1e9878890f7 0x221629a849d0a8d 0x185a443c7ed0e55) (w 0x1fb43a048299052 0x222e3f687149113 0xc1c18181fb109d 0x76c436884a911b)) (q (w 0xbac447c84f10db 0x10b41dc489183fe 0xf743bd4893873a 0x139c23d84ea912b) (w 0x1ea40af889088f7 0x224614c828d0e3e 0x3de07b808b049d 0x1d2c3d4815f1119))) (q (q (w 0xa343a5871f1122 0xc1a446c87b0532 0x225e0fd889183fe 0x226616587ab109d) (w 0xafe15f82cd03b5 0x2232166c21f03b5 0x225c0cd488d8fde 0x66e0d0827f02be)) (q (w 0x73411a81810499 0x1cdc442819a9137 0x21ec44682830532 0x21be437824c8337) (w 0x21ee023804904dd 0x1fae26884d30fd5 0x602446c4f508e9 0x1fbc13f489d8062))))) (q (q (q (q (w 0x228627a83b4913f 0x674451c03d0211 0x2296137826d03fe 0x7a4453c4a30301) (w 0x22a6128824f004e 0x2cc085802704a1 0xed23e4c7c91157 0x173c302826309f2)) (q (w 0x11d4312862b115b 0x128c3a28331089a 0xb9c457c4290912 0x1cf406387c90d4a) (w 0x36445748b18d8e 0xf1c39f48af85ce 0x22c408280b71167 0x1c8c0c682770e1a))) (q (q (w 0x148429b85390e82 0x19ac3a385490a06 0x21f245ac54d0336 0xffc40348b78fa2) (w 0xafa403c0a50572 0x22e6183830905de 0x8640ed82bf1081 0x19da420c8b9043e)) (q (w 0x86442748b98946 0x11d422688b89177 0x21fe163887e9173 0x22b245cc4891171) (w 0x22b617380d90852 0x18ac45682f30cbd 0x198c0d088b90c4a 0xcc4334818d0cf6)))) (q (q (q (w 0x19cc33482770cce 0x140c29085370a72 0xfaa45cc54d0a92 0x17ec2b043eb8226) (w 0xc8425e85fb874a 0x18cc30b43218a2a 0x15844148454917b 0x22fe28a84bf02d2)) (q (w 0xe9400e814700c9 0x167c2fb812d0252 0x182c31a86450b32 0x72408983eb0b6e) (w 0x574437401d8fd6 0x1961658461049a 0x51c273838f0cad 0x167c2b081290976))) (q (q (w 0xa7c2ea86450c72 0x1faa096c22f0222 0x15841d284bd0726 0x14542a886390bee) (w 0x115442881ac8b33 0x1fac025816f097a 0x34c1c981090002 0x63413184fb018e)) (q (w 0x14542a882e7089a 0x1fac213801c8bab 0x18b42ea84f90642 0x14542cc86450b96) (w 0x7242dc86310b0e 0x11342a883ff117e 0x12f41c98346803b 0x18e42fb8561074a))))))) (q (q (q (q (q (q (w 0x74239861f0c8a 0x7242dd860f0bea 0xffc18f88bf025a 0x26c05b82070ede) (w 0x154428a8251060e 0x1e2c0c081f10432 0x213c348844d05ce 0xccc15682cb058e)) (q (w 0x21ac3c086ab065e 0x68425182f310de 0x63418785210912 0x1e1436987870daa) (w 0xc8628188ab0a6e 0x1c52197c46304a1 0x9dc29b83310642 0xc860cd88b90a9a))) (q (q (w 0x159a199c2cb10dd 0xcc439544278976 0xc8629c85370642 0x147439c83330e15) (w 0xcce22886c30a2a 0x944276c3c709d9 0x22ac43782c70302 0x114436181a10e16)) (q (w 0x8ac1f587ea8b0f 0x158412384bd09f2 0x18fc30685c508e2 0x18f4319862b0c42) (w 0x113430a86170c32 0x19142cf45998aa2 0x44c1f581290c16 0xb8c2b84113872a)))) (q (q (q (w 0x183c31985bb0c8e 0xd1c23885f50c46 0xa6c0a381130fd6 0x87c11182d90ca2) (w 0xe1c224837f09ce 0x102c200835b06e2 0x12ec25e831b0752 0x22fc2cc845508b2)) (q (w 0x1c9436087350e4e 0x5b411e844d0e66 0x49415685510ab6 0xe2c3de41258852) (w 0x140422583a90756 0xeb4014832885c7 0x1a222cfc5010216 0x1a8c1fd8131024a))) (q (q (w 0xd6c1c384490f82 0x102c39a87270802 0x164423841258136 0x44c22a84bd0fd6) (w 0x22fc14d81470b32 0x88c15c82f90ca2 0xc2434482db03fa 0x26c092840f0606)) (q (w 0x108c3e086a30b3e 0x10041ad83870892 0x1ca417183fb0816 0x14042448551078e) (w 0x1c9436087350e4e 0xccc22684510e66 0x1cac2c3816d0342 0x140c29085390a6e))))) (q (q (q (q (w 0x1ca420682e28263 0x1c9c29b872b078e 0x1ce4199c4510a72 0x66c45c854d0262) (w 0x4c629c88b50642 0x4c4228c4a30e5d 0x1a82098c5390a9a 0x140c0324587915a)) (q (w 0xc2410f87d080cb 0x21f40ed45918606 0x164416782c10fa2 0x189431588ad0d42) (w 0x128c38c844d08ea 0x19435f871d1116 0x1892032c5210912 0x22b423a85998c56))) (q (q (w 0x1e7c35b859f889a 0x1bb43d584a305e6 0x1224032878b0e42 0x19629b85210a06) (w 0x11d422683c70ee5 0x1224456862b0c4a 0xd1a2dcc18d0a42 0x15c425e83930856)) (q (w 0x191c2fa8561074a 0x18cc30786390bee 0x187c31185bb0c8a 0x22fc23a81c9003a) (w 0xc7c2268033025a 0x1e043e3851707fe 0x1e143aa876f0d22 0x15442dc86d30ea6)))) (q (q (q (w 0x63429b85210912 0x2dc04d82ad10d6 0x21bc163818104a2 0x140c45584a30342) (w 0xc1c10382db03e2 0x1e1c427401d8432 0x94405b85b9003a 0x128c43782c70302)) (q (w 0x140c45585370342 0x1aac1e386a8803b 0x16ee1e387788857 0x10ac17985d58f0e) (w 0xb1c0c08251016e 0x68400e84a310de 0x7628188ab0a6e 0x2dc179c3c70da1))) (q (q (w 0x740ae86d504a2 0x112200ec5370a06 0xd6c3e0842b870e 0x17d6171840b0802) (w 0x1a842fa83c70e25 0x11d4312862b115a 0x222c2518719089a 0x19400e87110e3a)) (q (w 0xc84098818d04ee 0x153424481a10a42 0x7645a819b1172 0x22fa032c4330891) (w 0x3b441141318576 0x17de21884488643 0x10142224617870e 0xbac1354405885a)))))) (q (q (q (q (q (w 0x86410f819d03b6 0x1cce42e861e8c5b 0x1124273837f09b5 0x1cbc13b87188f7b) (w 0x1ac03685c88e5f 0x4ec09e8111021e 0x742a4410f828e 0x102c2318328803b)) (q (w 0x2dc3ea8251075a 0x1cc413b871b1156 0x152428085030a72 0x1e0a3e0c54d0ec2) (w 0x1dd42a48537078e 0x7433c87c18f82 0x20a42b0401d8336 0x1714403445b88b6))) (q (q (w 0x20141d245fd8bfa 0xf4012805e900b 0x201e084810504de 0x41230cc62b0c31) (w 0x72411c109004a 0x29c3d8401d910a 0xb3242ec109020a 0xc0c18482eb05de)) (q (w 0x21ae2b9867e859b 0x19f414786670596 0x19a4177830290df 0x105406048b5850a) (w 0xc0058569081a 0x22e617581da8183 0x93c060c0c110d5 0xa14334823309fa)))) (q (q (q (w 0x21c2435c28f0cce 0x15cc33f856b081a 0x199c0d0884b03d6 0x76c1428669051e) (w 0xbac33188b50cf6 0x8cc435826b04de 0xa3c33382850cd2 0x8cc433826890d7)) (q (w 0x15cc2b3867e90cf 0x21c627e884b03d6 0x5207bc3b301ed 0x3dc33980ef02f2) (w 0xbac0ed887104de 0x198c435886705e2 0x19a4119867b0cde 0x22d41478667050a))) (q (q (w 0x23c43d801481ef 0x21b2047c3bd0782 0x19a417586630cf6 0x22d41478667050a) (w 0x9520bcc67d10de 0x9c21e0c025004e 0x67400a853d0116 0x9c427e80c090cf)) (q (w 0x93c0168867008a 0x22d407b81791096 0x199c334823310de 0x19ac33e828f050a) (w 0x66c0d086630cde 0x15cc3d440c1803a 0xc1c0fd884f1132 0x9841d640f78606))))) (q (q (q (q (w 0x6620bcc50d046e 0x93c0808233007a 0x40445187c68203 0x1ea442787690342) (w 0x1140cc410183fe 0x159a0cdc1ff04ca 0xa9c44d82618982 0x1ce42c882f904cb)) (q (w 0x66442780030ae6 0x219e0d081ff0e6a 0x12e425985670f55 0x212c18481e303b6) (w 0x21b62b9886b9132 0x404142886705d6 0x68407b81ff0336 0x4062b9878a81ef))) (q (q (w 0x21b2433c5730ef9 0x223a436c2eb05de 0x21be17782eb0f52 0x1ce2438c49b0f39) (w 0xa1439a488f8ae6 0x7f43ff48b58f52 0x95411a83090fff 0xa9c13048bf849e)) (q (w 0xc240f18254854f 0x1d40a148c1858e 0x223e165888e80eb 0x21aa461c4690f39) (w 0x21ae17782eb0ab6 0x1db2462c0b70759 0x20942b983030596 0x8cc455886d04d2)))) (q (q (q (w 0x79c13281da90db 0x22fc18480b303fa 0x1ce4132c2cb0606 0xa1413287ac918f) (w 0x7445a81a1118e 0xf04426426585f6 0x207c01d884d849e 0x93240fc2c9015e)) (q (w 0xf1c3c448c78a16 0x1f9440ec81d1193 0x8f4084810b0166 0x21a412a48cb8ed2) (w 0xbec00e88ca90d3 0x18c404e88489197 0xd1c44085f30252 0x12fc25e806f00d6))) (q (q (w 0x166c2d0856100fa 0xfa42f586330c7e 0xe141c58421068a 0xcb41db8449088a) (w 0xe8c0a385150ab6 0x942035c31f07fe 0x14ec243409d8a16 0x1f8c2a884ab00d6)) (q (w 0x864183819b040e 0x1b9c3b387a70ab6 0x1ae0f8869b0f3a 0x1dea1a3c3971189) (w 0x39c35a834700d6 0xb1c16482ad0096 0x22dc07c406b909e 0x197424b809d00d6)))))))) (q (q (q (q (q (q (q (w 0x5c013805b0052 0xec07f81a1000a 0x1ae42782c70f3a 0x139c225836d0999) (w 0x18c61c7805e8be7 0x86418382070be6 0xb1c427806b1093 0x1ae01d855b0342)) (q (w 0x1ac18483c110d1 0x1082035c0ff0342 0x1374224844b07da 0xd8c22548698986) (w 0x11a40bc8868916f 0xa4455809d08d6 0xdbc0344179804e 0x17c1c7808309ce))) (q (q (w 0x8641838205040e 0x11ae2c6800086df 0x4a409780611101 0x5e41b74061828e) (w 0x207c42688c1109e 0x68407f803b00d6 0x743b4855b116a 0xeea035c8cb05f6)) (q (w 0xd6c464858d885a 0x207e3b483870716 0x864183820709cd 0x87c44d81da909b) (w 0xdb4426884f0612 0x112422583ed0842 0x156c0d0881f903e 0xe2c261884c90d3)))) (q (q (q (w 0x1634218835a9183 0x230446488cd8776 0x182460c769109e 0x1bc03688810576) (w 0x16842d3813d0276 0x14ec242406d828e 0xfaa037c44f0936 0x18415d87eb0726)) (q (w 0x191c2b884d109a6 0x15441ff85a10c1a 0x124c41a81ac827b 0x1bc3d1818d027a) (w 0xeec466842306ba 0x1b9c3b387690f4e 0x9340b288c90a5a 0x1ad40ed829b046a))) (q (q (w 0x164416d81fd043e 0x21a446083030612 0x197434d803d007e 0x2bc05b87e50f8e) (w 0x414411885d0136 0x1da445a823d00d6 0x12c17d801d0e6e 0x1ae13285731196)) (q (w 0x41409ec8ab1049 0x21bc13442658466 0x1f1c4128109007a 0x1da413287690166) (w 0x99603582fb003a 0xbec00e80f710d9 0x15cc13240f780d6 0xb2c435830284cb))))) (q (q (q (q (w 0x99407b87ad0577 0x1ae17d801d00d6 0x76c07bc7ef0f51 0xc1c15e82c705de) (w 0x213a132c20b0612 0xd76184830705de 0x1eaa1c9c26500d5 0xd74165860d8ae6)) (q (w 0xe4c035820b0612 0x19142f483448727 0x98c24385cb065a 0x12ac1c2877b063e) (w 0xd1c28182270f3a 0x14b43f185f3013a 0x9c01488ab02f2 0x1ea43b48737040e))) (q (q (w 0x3843f682f91006 0x66c06382db01ce 0xdba0bcc10b0076 0x213c3e880f9000a) (w 0x66e01d82c70592 0xbe42a485030f91 0x66c0ea87650f52 0xb24165830702f2)) (q (w 0x42c18482c7057a 0x68c0d481a70342 0x5e6035820b0726 0x66e3b4881d0ef5) (w 0x1fac31e862108e5 0x116c22c84bd0c2a 0xc7c226820d025a 0x1e143c0865707fe)))) (q (q (q (w 0x1aac34886d30ea6 0x145c2a8820b0e56 0xb6c18482ad078e 0x128c290820b060e) (w 0x69e19885b8825b 0x836394876f1042 0xe3c1ad83e90259 0x17cc007838b070e)) (q (w 0x213c3e8820701f2 0xb1c16482cb060e 0x1534251820b0612 0x1d943e482f886df) (w 0xdbc106445b83aa 0x14d43e0854d0946 0x66c3f6854908b6 0x2cc05380b70496))) (q (q (w 0x6a40d281790136 0xc2415e83930346 0x5e6035820b060e 0x200c01f88c1103d) (w 0xb2416587a90ef6 0x2dc05388230212 0x69c354419b820a 0x128c09687290ede)) (q (w 0xe2c1c3835b07d2 0x21242f9800f00ae 0x68442787d1040e 0xb1c16482cb060e) (w 0x128c3f680b70136 0x82c18485490a9a 0x1fb444287c10baa 0x6a40d281a10336)))))) (q (q (q (q (q (w 0x208c08483930346 0xc240bc8105016e 0x16e2096c06b0416 0x6041988251016e) (w 0x1e9428181a10946 0x140c29a86b71156 0x1fb42a487d10f16 0x1ce43d687ab0a9a)) (q (w 0xc1c16582c7025a 0xe4c035820b0612 0x82c4478308825b 0x1ac1c9812d050a) (w 0x4b615082f680d7 0x9420bcc5770e95 0x7fc137419b82fa 0x23220d3c23304e2))) (q (q (w 0x21743f288070a7e 0x6844558825020a 0x1cdc1198769047a 0x7fe035874b04fa) (w 0x11ca106c5730e99 0x1cf409e424b889a 0xa5414287230466 0x4b209ec06b03fe)) (q (w 0x942096c271034e 0xf243a0436f90a6 0x1cfc403853f0727 0x4f442e8105016e) (w 0xa1439e87230466 0x1ac0d081ff052a 0x1c8c0d188b0827b 0x7fe00e87410e8e)))) (q (q (q (w 0x116e002800301f1 0x13b4128836f114d 0x1c9c39587c908b6 0x8f40d081ff04fa) (w 0x140c3f6854d00d6 0x152429c85350a42 0x17d445941ff827a 0x68c45786a50946)) (q (w 0x743a087470e46 0x1fb4035873d0e92 0x14e429a85210a9a 0x41a035c13d0a92) (w 0x9f439584ed1152 0x140c29c81ff00d6 0x4f42a687ed0a92 0x1c8a035c23d0342))) (q (q (w 0x1cda09ec74b050a 0x4f609e829504fa 0x9a20ffc5e70bc9 0x113423a44ab83f6) (w 0xbd409644ed8662 0x16e6119824f034e 0xd72276c52f09d9 0x19ac334820b0cf6)) (q (w 0x1ac0608299050a 0x172c3f7874a8b97 0x179610583068bab 0x172c03582650181) (w 0x9fc33542658baa 0x19f4141873684ff 0x17ce3e883068bab 0x128c33b83310b3d))))) (q (q (q (q (w 0x14d433c854d0a66 0xb1c2f9865f0a92 0x1fb4339867b0416 0x167e10586690612) (w 0x17542cf828310f1 0x68c2e5826504fe 0x1ac0d080c10352 0x996022826a8183)) (q (w 0x9f413fc7ef0cd1 0x30414a82930cfa 0x18cc311406b80d6 0xa4e12b83208183) (w 0xb2c190c5730dd9 0x1ba22cfc15d1096 0x1b522cfc59f0fde 0x9443f680b705e6))) (q (q (w 0x167c36182850dd2 0x1ac363815d02c2 0x167e3f786c285e7 0xa6414185cb8dd2) (w 0xbce03582f30cc6 0xbcc14a827d0b95 0x10341d5406b80d6 0x76c177887c85e7)) (q (w 0x1c342eac2cf0582 0x1ac147871d052a 0x188e2b987208c2b 0x1856147806b0c2a) (w 0x76a3e0c03d0029 0x523e3c2cf0582 0x143411d83bf007e 0xb3438647c98a7e)))) (q (q (q (w 0x1ac147871d052a 0x208c3e042958c2a 0xe3442d46158212 0xd6c100805f00ce) (w 0xf4216843103b6 0x23c17882eb05de 0x208c3e4826d04de 0x14fc07681050212)) (q (w 0x72c0e982d8811f 0xbac0f781da8403 0x13823e0c30709ce 0x6b425d816d10e2) (w 0x146431c85ad0ac2 0x1f26227847e8c73 0xe541f5481d9086 0xba4440812b0fd2))) (q (q (w 0x158425f84bd021e 0x16c4319863f0b42 0x5b42d2860b035a 0x126c31c879d0c8a) (w 0x9ac0c2881d0912 0xc0416c82390c5a 0xdfc3e0820b03ca 0x6841c3844906f2)) (q (w 0x1b9c3b387a90f4e 0xae428c82890e96 0xdc434d81470e3e 0x8043d685510852) (w 0x1d2c3d482cd00d6 0xd6c035871f0512 0x1034207840b0802 0xa432e83b107f6))))))) (q (q (q (q (q (q (w 0x2d4085804b00b6 0x1ad400b83c70ef6 0x31c07280e9104a 0x4ae14a87690f52) (w 0x6b617784ab060d 0x7bc23d838f100d 0x2294175830103b6 0x31411d826d04de)) (q (w 0x1ea40d682bf0746 0x91a174c823020a 0x169c2e3810f02d6 0x17ac2f786330c22) (w 0xcc424d87a2872b 0xc6c194834508ce 0x112c1d483850716 0xdfc3e043eb8ed2))) (q (q (w 0x1faa23dc3870892 0x1f40318139053e 0x15c412381a500fe 0x166c2ec86470b8e) (w 0x17bc1ca86330c22 0x126c1f587a30bd6 0xfa419484670912 0xea421e83850716)) (q (w 0x11ec40584450896 0x1b9c3b387690f4e 0x1464156852b0766 0x10a43e387ad0aa2) (w 0xafc34d86b5028e 0x1c7c144874b0f52 0x7a40f7807d80d6 0x89c28581db03ba)))) (q (q (q (w 0xb6c17882eb0602 0x9a413788150cba 0x1dec05486150f62 0x208c04d804b05d2) (w 0x1da40d081050212 0x1d2c3d4812b035a 0xa54035871f0512 0xa243a587a9059a)) (q (w 0x4ae14a806b0e3e 0x42c09cc0290759 0xba628080b5034b 0xba41cac3c70ef5) (w 0xa540958769104a 0x7bc31887bc8957 0x9a4175830103b6 0xafc062800b033a))) (q (q (w 0x142e1d181ad0f52 0x1fa2d0c7a90599 0x11d43f581a300c6 0x166c32386270ae2) (w 0x17ac2f786330c22 0x13dc11583eb07d2 0xe141c5880b06b6 0x1e9c3de847b00fa)) (q (w 0x154437387670ed2 0xcc424987c70f5a 0x1ad40a384290f46 0x1d2c3d482bf0d36) (w 0x7bc035871f0512 0xc040ed81dd03d2 0x197416d82f105d6 0x2a430a87b104d2))))) (q (q (q (q (w 0x6b42d0850b0ef6 0x13fc3b487a90342 0x4ac29e85210a02 0x12c082809b1046) (w 0xa243a584ab0212 0x1f614a806b0e3e 0x1d2c03e808f0f11 0x1ea43b4871f0512)) (q (w 0x1fbc14a806b0342 0x1fe2f385aa80fb 0x23e38f82850e15 0x4ae14782770e6d) (w 0x17d42c3408f811e 0x1c4c312862b0a92 0x1cbc1e3833109da 0x1c4444284a30e36))) (q (q (w 0x14cc047854d0e3a 0x68c0d4806b0e16 0x23c385827d003a 0x23c445806b00fa) (w 0xeb20d6c06b00fa 0xb8c18d8739024a 0x152441f85010666 0x187c39486450c26)) (q (w 0x14bc19884ed078e 0x2214398844d0e4e 0x1534251872f0a3a 0x23c14482770e46) (w 0x68c0d4888700d6 0x1c8c00e820b0612 0x1ac047828904ee 0x1c7a00ec1ad00fa)))) (q (q (q (w 0x19f203ec6670532 0x1f603e828f051a 0x199c14187ef0e15 0x23e035801d00fa) (w 0x1ac03e827704fd 0x7600e808f051a 0x1afc14782770b95 0x94200ec06b003a)) (q (w 0x143426484c1113a 0x10343ea83b10f86 0x22ec166406b816e 0x12cc2b3407d86ba) (w 0xc0c12788bf0a12 0x8dc07c408f8596 0xe0c3dc41258466 0x10602080788347))) (q (q (w 0x136a03cc4b90ab1 0xc5c19e41a9896a 0x77618b833a835b 0xc9a144c3190741) (w 0xc54194428f862a 0xa6618a832a852b 0x67a0ccc15f0331 0x57c0ce419f82be)) (q (w 0xb8e25984cc833b 0x5fa0c0c15d0301 0x5740c1417f82ba 0x9c629c82708307) (w 0x1ed2193c15d0ffd 0x9e40504329815e 0xcae28987de8143 0x1f72199c48b09d9)))))) (q (q (q (q (q (w 0x14b4415433b8a26 0xd7628e883e867b 0x79a1d0c5170bf9 0x14b445641e785a6) (w 0x11ee29e860687d7 0x1efa255c1d71135 0x109408944cd86ae 0x109625787ea8227)) (q (w 0x217ac1a705e9 0x161400044db8b16 0x7262db81c88003 0xa7a276c5d7053d) (w 0x18bc27d429f8bb6 0x13b631e84ec89f7 0x167227dc63d09f5 0x18442d4450b8c22))) (q (q (w 0x72631a81c88ab3 0x136a000c6370001 0x1d9400a44db8c1e 0xd461a880148b0b) (w 0x5218cc3190029 0x1b2400a4315862a 0xc2e18580148b0f 0x5218bc3170029)) (q (w 0xd5c00a434b8696 0x162e37b801486af 0x522cdc75d0029 0x1cf400a459d8ea2) (w 0x16963b680148b43 0x522d3c7550029 0x1d8400a45a98e4e 0x16c633780148b57)))) (q (q (q (w 0x522dbc7590029 0x1a3400a45cb8e22 0x4e009835a802b 0xd6a2ebc6cd06b5) (w 0x3c1ad40098012 0xd6e37285d6801f 0x161a2c2c6e50b09 0x1b2c185458782a6)) (q (w 0x162e35d858a8617 0x16722cdc6dd0b35 0x1b1c2d0459d8da2 0x169637685a48b43) (w 0x16a22d3c6d50b4d 0x1b842d545a98d86 0x16c633185b08b57 0x172a2dbc6d90b6d))) (q (q (w 0x1a0c00a45cb8d7e 0x11ee23d8268802b 0x9021a6c34d0999 0x1722266c16d0ff2) (w 0x90c0b5822d0456 0x9c0c0422b847e 0x1332116c25106de 0x133628e88010f66)) (q (w 0x2400780131005 0x37c40145d78f52 0x131416b45d981d2 0x9541288467046a) (w 0xb5e2528177013a 0x176e173827b0f89 0x179e0bb823704a1 0x17ae05480b50b15))))) (q (q (q (q (w 0xc522f7c3870885 0xec43ea85f58736 0x8a43ed87c48bfb 0x3a406f858a8c0f) (w 0x85c10e88b88c17 0x1dea307c3090606 0x81404043d987b2 0xb4126408183fa)) (q (w 0x12ae25582350c23 0xc0c0f381fd03b6 0x1856165808f0612 0x12ae11a84ab049d) (w 0x87610e821703b5 0xefa064c0c90b11 0x634125461f8a0e 0x55c0aa81aa8c4b))) (q (q (w 0x18b62ab85688c57 0x11d21b5c36b00d1 0x2f41d5462f831a 0x3c00985a08c63) (w 0x62c12f46338012 0x56c22a86da8c6b 0x33c064463782aa 0x33e21c83ba8193)) (q (w 0x16f231cc337001d 0x11520e4c2110392 0x13dc23a42118962 0x16f60fa825a8963) (w 0x18f60ab8155035d 0x92a01bc03708e9 0xda0f9c1f703e6 0x11342294035806a)))) (q (q (q (w 0x7de02a81ae806f 0x1592125c2cb1095 0x12b410846458976 0x12b601883148423) (w 0x602323c19704e5 0x1bb444c46678992 0x574256466f8596 0x18ce3a48632895b)) (q (w 0x107a341c0cb04bd 0x169a346c3ad06ce 0x1e1c0098009001e 0x15e42be874a8d87) (w 0x189629886248d93 0x6ba366c7330361 0x11340c6845910a2 0x1c460c681ae8def))) (q (q (w 0xeac1d683670529 0x1600280ab0e4f 0x159a397c5570acd 0x1cf60ed88330992) (w 0xeb41b380090529 0x174c31447518756 0x16b23acc25b0eab 0x178417f45978b2e)) (q (w 0x63436684748bc3 0x1b36246844d0a62 0x87e10f821903b5 0x1d760b0815d0499) (w 0x196a3b0c2230611 0x14c431747658446 0x1db605583ac8ed3 0x962308c611049d))))))))) (q (q (q (q (q (q (q (q (w 0xab421347b1818e 0x1ed61cf8318884f 0x9323dcc0cb0d55 0x140c2b386110cce) (w 0x12f4229466789fa 0xa5218ec515063a 0xdec0d647bd86d2 0xedc0ee447988f2)) (q (w 0x48a1dbc04706f2 0x8c03447bf8122 0x1bc23e0c083010a 0x80417c47db8fde) (w 0x79c15381da8fbb 0x1c14165830903fa 0x15cc38447df8d76 0x1fae2bd87068fd3))) (q (q (w 0x155c0d382f704d9 0x1faa3fcc23309fa 0xa2428747eb8a72 0x29c255840308ba) (w 0xbdc42585670ad2 0x69c136812d0b72 0x1fe411986bb0e0a 0x4dc17d83a30fd6)) (q (w 0x924082412d8766 0x29c01e858a8513 0x9bc2dc88ab0212 0x8cc35d87050a7e) (w 0x8cc3f5826e88bb 0x29c059858b1146 0x1fe43f582f48ff3 0x1aec382812d0d3e)))) (q (q (q (w 0xa2417d845d0df6 0x1c1403e412d847a 0x4b437942898d76 0x22ac305412d8512) (w 0xec2096c233025a 0x13042b24289881a 0x314005805e85eb 0x117641181050212)) (q (w 0x1bcc2eac5d50599 0x1bbc3f787070516 0x4b635d8705025a 0xb2c30a87df0605) (w 0x1bea3efc6bb0e0a 0x1c1c3f5c7ed078e 0x1bc43ef86ef04f6 0x13743e747df825a))) (q (q (w 0x1bbc13d87070a9a 0x1be4206844b00d6 0x4b437886bb0fbe 0x1f7e1e386f88f9f) (w 0x1bbc3f6806b0df6 0x1bcc3d782750e0e 0x4b437886bb0f9e 0x4b42bb8708825b)) (q (w 0x1f3e2b987068f5f 0x9243fcc22d0215 0x13d42fd47ff8dde 0x17fc1d244f189e2) (w 0x114c279861b0bf7 0x13c628a84f10ac2 0x1c1a279c0ed0209 0x17fe244854d0a86))))) (q (q (q (q (w 0x1f7230dc12d0fd1 0x2dc2f580b101c6 0x14dc37d87df0542 0x152408581090a72) (w 0xc1c184861b0e0e 0x186e3d786f3025a 0x1f3a3eec7ed0df5 0x1f7e09687090fd6)) (q (w 0x91c18e81710849 0x3042e188bd08e2 0x1582060c44d0a32 0x30431f806d097a) (w 0x112c19883fb0226 0x128c26f87010dfe 0x10a4383854d110a 0x9ec296822905ce))) (q (q (w 0x1a7c37d82b9028e 0x38c07586850de2 0x17ac05885190c16 0x1f7c37c8249016a) (w 0x42c084809b018e 0x17fc38186f50d72 0x193c09687090aa2 0x186c10f829b0446)) (q (w 0x1ebc37986bb0e0a 0x11c6281854882e3 0xefc218803f0359 0x39c3f045c3877a) (w 0x3c004805e8bff 0x1c22305c38f0716 0x231230dc12d0f9e 0x1bbc12487ff065e)))) (q (q (q (w 0x128c14a42498df2 0x1f3e1d5840b065f 0xe9c225835f065d 0x152417485010f9e) (w 0x304088813a865f 0xae4320863f00fe 0x87c14d80c080ff 0x12ec25e84e700da)) (q (w 0x51c089807f0ac2 0x10d434f82e701b2 0x1bfc224842306fe 0xae432784a3070e) (w 0x17ac007868500ae 0x1004205840f0136 0xcbc1d483ad07f6 0xcc412485190452))) (q (q (w 0x1bec37887010aa2 0x140c29085390a6a 0x15243f684890a02 0x1f7c37c861b0a9a) (w 0x1c243d786f302e2 0x1bd435c8705025a 0x1bf2036c6bb0e06 0x1fb437d806d079a)) (q (w 0x1c1a03fc27b0e0e 0x16c08540c18af2 0x4b62bc86fc8227 0x1fbc383417180da) (w 0x20541df417182e2 0xbb42b3424981da 0xa6e42382d10606 0x1fe0b8807f0de1)))))) (q (q (q (q (q (w 0x5c6036857d0df9 0xbb602b80e30211 0x1c2416584a30ccd 0x3042a685490aea) (w 0x1fc37781710de6 0x602036c06d0dfa 0x42a03fc03108c6 0x602060c1050076)) (q (w 0x119a0b8c25106de 0x1fa20bdc4c502f6 0x11f4240432f8596 0x113c23343a788fe) (w 0x14e4132827088c7 0x1f3443a42658466 0x14242b242718982 0x1fe1b7807e88fb))) (q (q (w 0x1bec03683d30cc9 0xcbe19787070fda 0x6022f5c2eb064d 0x9340f1861b8946) (w 0x15242a685030c22 0x212a0f1c32f0612 0x78c38345eb8bd6 0xc242f586f1050e)) (q (w 0x1b433287050606 0x10342b541e3865e 0x1c1c13c87da865f 0x19940f186ef0522) (w 0x227c38341e380da 0x19940f186f3052e 0x56412d406d80da 0xbc1d541e382ae)))) (q (q (q (w 0x15d43ab42918752 0x17ae2be873a852f 0x95412782370959 0x1906046830a8c7f) (w 0xfbc1fa83ab0522 0x193e222875687eb 0x1d4c1fa874f078a 0xf161f783f30fda)) (q (w 0x193a1fac0b50c81 0x1d9c1f783f30af2 0x15cc3b543c5878a 0x90c04f868a8c83) (w 0x1dac2b482ad05a2 0x1bce2bc87568c9f 0x1444229c49508a5 0xc3425d84c10eb6))) (q (q (w 0x15ec39d47018626 0x1ebe2bd87668e07 0xc2a3e7c17704a9 0xe1c3edc0130012) (w 0x1fa63b183610fbf 0xa8c3ffc2a50605 0xf6c3a748078242 0x205605282429017)) (q (w 0x48240ec0910209 0x231240fc2a30592 0x2096127863f0a1a 0xf443a983970349) (w 0x202c1fa881d0616 0x20ae29d83be903b 0x1bca41ac40d0c81 0xc3c317483f881a))))) (q (q (q (q (w 0xb442b4462f8626 0x1f7e1c587de9087 0x1d4a424c3c90e9d 0x1fec379484b87a2) (w 0x142411a82370242 0x94e16583c504a6 0xf7c3ab82890e9d 0x93a284c4ad07ca)) (q (w 0x94c1658509012a 0x94e320881d0cda 0x2e409082a90c21 0x94c046830b103e) (w 0xf7c3a740b9878a 0x15a205dc0bb04a7 0xaac2b9876b107e 0x2ec09080c30546))) (q (q (w 0x234185808d0cda 0x2ee05c881d078a 0x1c02061c2d10c81 0x15ac2a787d90c26) (w 0x15cc3b584190ad2 0x149c18983110186 0x18742ca864e8187 0x1f0c1d587010a0e)) (q (w 0x144c1148287081a 0x114a154c6f30ab6 0x17143ec86190aba 0x1dac15c82430b7e) (w 0x30c345809f0552 0x149c189830d0622 0x8a440e866d050e 0x2e438785130e4a)))) (q (q (q (w 0x19b412980bb0eb6 0xcbc12940b9903a 0x17cc08f40bb8982 0xa8c16882cf043e) (w 0x1b2c2b9876b0176 0x1d5c40e866d0ec6 0x1c0c1e280b90af2 0x2ee2be87568173)) (q (w 0x2b409a80230205 0x10d41b180088047 0x22061c4450896 0x111422584350716) (w 0xa8c0918121082a 0x30c09141358ec6 0x10542b585690aae 0x1122061c1350ec6))) (q (q (w 0x104400484350fd2 0x48408e82ab0ad2 0x17ac3ab81350186 0x30e18583c50ec6) (w 0xa6c09ac4fd0a91 0x1b2c18182a50246 0x30c1e282d10ec6 0x1122129c0b90ece)) (q (w 0x165430e42878712 0xaa628083ac8537 0xf140618253100d 0xef41bc83be8187) (w 0xaae127870e84a7 0xc0c18481fd1019 0xef2189c7630d96 0x1ffc18944538a6e))))))) (q (q (q (q (q (q (w 0x159a284c5670627 0xaaa2a7c56906da 0x10d414342ab84ea 0x5240a886a70ca6) (w 0x90c3eb81288abb 0x8a4158851f014a 0x1d3c2ae824f0e1e 0x1d5c20a840d0d16)) (q (w 0xaac08683fb0afa 0x4c2b4808d012a 0x1d8c284873b0a9e 0xbcc1e5874e8253) (w 0x142620b87f68557 0x412094c1350251 0x90a09ac091011a 0xc4428f80a5100a))) (q (q (w 0x1f8405d430d861a 0x171a2a7c537023e 0x534050813b0ab2 0x1a9c38782dd0196) (w 0x1d3c2a7811505aa 0x108c1bc80130a12 0x4343b183bd077e 0xab40488097011a)) (q (w 0x2ea050c5370546 0x1d4c1e5874f05e6 0x28604b808d0142 0x2ee1e782ab0ead) (w 0x4a065c3fd0619 0x1d3c22985090872 0x14dc3f087570196 0x8a413c80bb0ea6)))) (q (q (q (w 0xb2c345811f0e1e 0x19b4050873b05a2 0x4a415682a3026a 0x30c04680970122) (w 0x1d9c1e287250ec6 0xd9c1d6408d8172 0x1a341d540978756 0x2ee14b876a8143)) (q (w 0x2ea061c05d0215 0x124c317408d811a 0x1d8c3ef40bb8a62 0x43616d83068197) (w 0x102c1d682e90529 0x112c1e3874f07ea 0x1d4c28080cb0946 0xf142a687ed0a92))) (q (q (w 0x23604680b90ece 0x19b43f683d30ea5 0x23605c8767011a 0xef205cc4890a99) (w 0x1bd2023c3b9008e 0xcdc1dd41158952 0x11a09ac0f10253 0x17420a6c537072e)) (q (w 0x130423342978ab2 0xb76251854c8557 0xcde26084c70529 0xfcc1ba838b001d) (w 0x1d3a1e2c4450896 0x10d421543cb878e 0x103c007811d079f 0xfbc1e3874f0816))))) (q (q (q (q (w 0xfd63ab800b0ec6 0x1d5c1fa87630789 0xf1604687ed0ea6 0xfd63f683cd0ea5) (w 0x1640e243c5878a 0x1f4403a81da87fb 0x48203ac7630d96 0x1ff2229c55707ee)) (q (w 0x90a284c3970162 0x141c2b4454f8572 0xf142bc87668abb 0x18be1e287ae8bd7) (w 0xa8c09083f30889 0x17ac3ab840d0ad2 0x2124046800b08a6 0x15aa327c3c50ece))) (q (q (w 0x18bc39d82d10626 0x17ac3ab864f082a 0xf0c1b186388627 0x48c21980f1088e) (w 0x13f4283855707ee 0xb442b585690016 0x472091c763082a 0x15a21f9c3f30866)) (q (w 0x114c09083f78546 0x1d416785688c5f 0x46a03ac0f1022e 0x18bc03a811b87ee) (w 0x1d600583f308a6 0x3c415280770285 0x104408e8121001e 0x48c1f9807507de)))) (q (q (q (w 0x1d4c381800b0ec6 0x2341e287670626 0x97203ac5eb0eae 0x15aa046c13b052e) (w 0x8a412140f1916e 0x1d9c03a8640823b 0xb2c3474075878a 0x32e00780ca8247)) (q (w 0x1d4c09dc3970fa9 0xa5e1ed83d10e9e 0x29c11b839f0131 0xf9c336431381c2) (w 0x3c3ed4297852e 0x85444881c0878b 0xfde260872e87e7 0x32e1c387630195))) (q (q (w 0x3641da445386c2 0x185c21a87530d4e 0x17ae2118311061e 0x11221e2c7630789) (w 0x17ae22983c50bd6 0x212a317c4011015 0x18be31783c50c2e 0xa5c31784110c81)) (q (w 0x4a60758128852f 0x26c081462f8862 0x193e21688168c73 0xf12099c4150265) (w 0xc32329c42d0862 0x104c3b5868b0572 0xf12186c3fb0822 0xc3432084030bee)))))) (q (q (q (q (q (w 0x20d43a783c90ea6 0x114a186c27b0452 0xc341ed874f0802 0x384148830a861b) (w 0x1d4c1cb83bb01d6 0xdcc1f383d10cda 0x1c3c186844306ea 0x36441785da8617)) (q (w 0x10d421886a70ea6 0xc44187830b0846 0x112a185c70f0a4e 0x10b41e283a906be) (w 0xc341e88753072e 0x1c9414b830b0e1e 0xea4283856488a7 0x205a2edc35f06c6))) (q (q (w 0x19042ed83c50732 0x1d418584530886 0x1c9414b870f061a 0xf1c3a942979016) (w 0x112c205874f0fda 0x45608a854c8617 0xc3624e80bb0ebd 0xc2e14b830b0ecd)) (q (w 0x110e14b85490ecd 0x1124225842f0bd5 0x1fb43a983eb0d4e 0x63431385990b1e) (w 0x153425486f50176 0xc3c442875f0a62 0xc2c14b87670e4a 0x1d4c20083ca8177)))) (q (q (q (w 0x13f4280853707f2 0x110c14b876700ea 0x151203ac0bb0196 0x6343af8535061a) (w 0x18142e9859904b2 0x36417383b50c12 0xf14299842f0d4e 0x108c32983750ea6)) (q (w 0xc44187801d00ea 0x2ec14b87670e4a 0x32e254854c80eb 0xa5c3b380750229) (w 0x1d5a03ac0bb0716 0x151a05dc07507ea 0xb543f341158952 0x1d9c03a86f2852f))) (q (q (w 0xddc27140758176 0x6b41dc40bb89d6 0xc361ce83bc8617 0x1d8c36585d50c81) (w 0x9ca187c70300ea 0x14e443a42738a7e 0xdde1fd86448623 0x1d21e2c3ed0875)) (q (w 0x143413643cb8fde 0xf2c187876687eb 0xf2e20683a8861f 0x9420cac19504dd) (w 0xfc12443f9816e 0x218a124c53f007a 0x83c17f44438a7e 0x5dc053825088a7))))) (q (q (q (q (w 0x1e2c1e3877c8a8b 0x24009859c8b1f 0x16722f5c779001e 0x1ed22fbc0a70166) (w 0x14ec1dd83bd0672 0x86e109821a8c83 0x1204241853b03b9 0x5fe018817e8c8b)) (q (w 0x194e233846503d2 0x2400780130b61 0xe74327466d8cf6 0xa94090464f8806) (w 0xb401281be8243 0x4860908140854b 0x50628080a90759 0x1b02345c0ed0775))) (q (q (w 0x5dc36d468d8a5a 0x1b2e1e986d28d4f 0x1b5a379c0b30335 0xcc423a46f58aea) (w 0x1c060ad81570a5e 0x1b9a07ac0f50325 0x1c0e3f781938ae6 0x56c0aa831f08b1)) (q (w 0x1c962bc86e68e1f 0x1cbe37181530ba9 0x1b9a381c7030dd6 0x1b143f7873b8af6) (w 0x15e436b47038e06 0x1d6e2b986ea8e9f 0x1d7e05380b30b0d 0x1d8e2bd872f0d89)))) (q (q (q (w 0x12aa124c2490211 0x4240ed8059054e 0x1d7c0f381fd01d6 0xb2c04783090606) (w 0x1b9a0f3c6e302a6 0x1fb437342a78a9a 0x79e0f386c50af6 0x118a3b5c40d0275)) (q (w 0x1b6c36f81770982 0x12562448495091e 0x1ebe0ac81570679 0x1c3a3dac4890e01) (w 0x1ac36d86cf0a36 0x12240a984a90946 0x1b7c3da86210f66 0x1b4c2a4854d0a6a))) (q (q (w 0x10342b247b583ce 0x1f6e28682508faf 0x1b3a3efc0c70211 0x1b4c0a9806b0792) (w 0x1f863da86e703ce 0x1f7c02c875f0209 0x115c353475f818e 0x143418d84bb07f2)) (q (w 0x103417982890f86 0x1ecc1e486cf016e 0x5640ab825f0b9a 0x1b04299815b02aa) (w 0x1d7c3da86e70e06 0x79e0f386d30fc2 0x79c14081230d89 0x1b9c38186c10fc2)))))))) (q (q (q (q (q (q (q (w 0x125437341e78f6a 0x1ae2140c1e70f6a 0x1b9c0f382810932 0x4c2c341e78f6a) (w 0x115e0048281801e 0x12560f383e70cc1 0x1b2a353c0d104bd 0x198424a86e70fda)) (q (w 0x1c0436f41e783ce 0x12242e78599093a 0xb2c18144958a9a 0x78c16d87af0d8a) (w 0x1c0c3608533092a 0x1b8c0a98876892b 0xb9c34e46cb8596 0x125413e86c50d96))) (q (q (w 0x32c35c87030d82 0x1c0444286de8ebf 0x98c2e785990f6b 0x1b2c34e80d90ebe) (w 0x14cc24a827d0d8a 0x1c0c360815902ae 0x153424480cb0d72 0x12563f686d284c7)) (q (w 0x79c3a7426384c6 0x1a320f3c2630dce 0xda414742638e06 0x18ac16d85e48d1b) (w 0x742e985b503c6 0x12a438086b90c52 0x221436f854d0912 0x1b4c13187030d82)))) (q (q (q (w 0x15dc36242638fda 0x98e0f386eb04c6 0xfe22f2c4a90d71 0x1b5a365c54b0a06) (w 0x1fb43698263079a 0x1b9c0f3875a84c7 0xdcc32241e784c6 0xae434042638906)) (q (w 0x56404d80b1048e 0x79c35e851902aa 0x12242a182a6848f 0x120e25186da854f) (w 0xc6c153854d08b2 0x14640ad8155075a 0x91c3d981e70d7a 0xe4436781931002))) (q (q (w 0x79c35e851909f6 0x772153c15902b6 0x1bd22a1c48106f6 0xae434083ab081e) (w 0x55412382a70482 0x13ec1c888010d9e 0x56c0f386bd0a32 0x128c31b424782b2)) (q (w 0x9042a384890abe 0x14643d9880102aa 0x14e40ac81e70d7a 0x45608a86b8854f) (w 0x79c35e82a7051a 0x91c33081930a72 0x5540ab81f6851b 0x1c0436f8535022a))))) (q (q (q (q (w 0x16642d983d50dce 0x9e4068825f0b9e 0x5640ab81e70d7a 0x45405c8192822b) (w 0x91c330828d0d82 0x97c36041158aa2 0x45431087b483ef 0x1a9a08ac5730dce)) (q (w 0x1af40ac815704f2 0x2e408a424783ce 0x1c3a05cc5730dce 0x1b6c36f83331026) (w 0x12240ab84a3093a 0x79c35e85190a9a 0x1baa05cc1930172 0x1b0208ac0b90ec6))) (q (q (w 0xa2c362827b0e5e 0x2022145c1e70d7a 0x10542b4428d855a 0x90405282ad0d02) (w 0x147c0aa8159048a 0x1a02153c1e70d7a 0x27c156856b0832 0x115412282410976)) (q (w 0x1af413b85e489f7 0xaa42a4455f83ce 0x116404d831b0553 0x18842ca87b3048a) (w 0x1b7c28e83330c52 0x55c25384a10db6 0x1af40ad815502b2 0x1b042af848903ce)))) (q (q (q (w 0xf1c367854d0fde 0x31c02586388bcb 0x165412f863d048a 0x5640ab85d30b6a) (w 0x12240f386bd02aa 0x15343f786c10abe 0x152231bc5e50d72 0xc1c36246398a02)) (q (w 0x18ac16d820b0f5e 0x17143db85b303c6 0xeb404d82450b7e 0x187422c831b0c72) (w 0x56c0aa81590c6e 0x1ae41e386cf0abe 0x12243f786c10bca 0x79c35e851d0a9a))) (q (q (w 0x20043d984fa83c7 0x78c33082470b9a 0x56c0aa81590a3a 0x1b3c2af81e70d7a) (w 0x1bac3f786c1078e 0x120c2a684890172 0x10bc22b41e38a9a 0x112c22285db086a)) (q (w 0x1a743a786e3081a 0x5640ab825f01b2 0x2e437583c70d9e 0xbca123c1e30dce) (w 0x1d3c22bc40d0aba 0xcac120809b055a 0x56412385cd1002 0x1bac1e386cf02aa)))))) (q (q (q (q (q (w 0x78c37385130172 0x112a123c1e70d7a 0x3c195c44506ea 0x15542c383cb06d2) (w 0x15a405a80a90a0e 0x1b8c1568457065e 0x4543734457881a 0xa2c12386c103c6)) (q (w 0x2e437581e30dce 0x45624a80b98a56 0x8c14041e38e76 0x1b4c3718415085a) (w 0x45439240238172 0x31c07681f6848f 0x1b4c0ac81570a46 0x7de08a86e70172))) (q (q (w 0x105421880f10045 0x13f42838681077a 0x115c36782a7014a 0xab412280b90da6) (w 0x1b9c28981550482 0x5640f386bd022a 0x45414586e68047 0x45424c86e68503)) (q (w 0x2004011874e8517 0x16ba241c5cd0047 0x40c025863d0046 0x17fa011c1150dce) (w 0x1b5c3ec869d0722 0x16fc2bc856d05ce 0x8c04d82450676 0x5540ac81570516)))) (q (q (q (w 0x79c35e851302b6 0x1cbc36085270502 0x1b4c29d81150dce 0xde400940238172) (w 0x101c2c38641077e 0x1741cb83ab012e 0x29408386cf00b2 0x1a04086833b0136)) (q (w 0x8c35c8221104e 0x1b8c0a981570a76 0x1b4c0f386bd02aa 0x1b0408a86e70172) (w 0x43419d40238e5e 0x5540ab822110c2 0x45437381e70d7a 0x11ca083c72f0d82))) (q (q (w 0x16fc086c8110ade 0x5640ab82450676 0x1af4289815b02aa 0x454373852703ce) (w 0x18f408685ac82a7 0x56c0ab81030096 0x45437384910a4e 0x1b9c24881530136)) (q (w 0x120c41e4103822a 0x1b7c08386b90206 0x1cbc36085270046 0x1af408a86e702ae) (w 0x1b12011c28103ce 0x4ca011c02303c6 0x155c2aa86810f7e 0x115c36782a7014a))))) (q (q (q (q (w 0x26c15682470dae 0x173440082450482 0xa0401180e703ee 0x2e4369815502b2) (w 0x1af408a86e70a26 0xc4147402383ce 0x131c1c584ea8173 0x4541f386e68207)) (q (w 0x3c2011c0230cc2 0xe3c22440f18822 0x4361c5844a820f 0x8c37541338822) (w 0x8c08a81928047 0x82c15683088047 0x54e05b85f6822b 0x176a0aac535074d))) (q (q (w 0x14fc07a415786c2 0x566203834c81eb 0x182a0adc0b70bf9 0x123437b4193870e) (w 0x79e11b854483c7 0x120fbc48d0c49 0x105414b40058736 0x22401a85c8848f)) (q (w 0x91412081f5053a 0x165441e825f0356 0x14c411485d30b6a 0x9020fac023031a) (w 0x16540fa81ab03be 0x77e0c682290b6a 0x7cc0fc85970355 0x7dc0c68531091a)))) (q (q (q (w 0xd404484da83e7 0x91422c825f003e 0x16b440087b30f6e 0x1d4114851d0b5e) (w 0x5b4298844d04ae 0x7e011818d091a 0x16540ef80190489 0x6612b80750452)) (q (w 0x6430e834108b1 0x206c00f81af0033 0x63424684750a3a 0x8a40f9844d0a62) (w 0x8c0fb84af02da 0x12bc28e8018803f 0x123423a81af03ee 0x662268531031a))) (q (q (w 0x1fe201ac1730489 0xf1c3a040898a06 0x15aa0b9c73f0fda 0x1fc1fc41df86d2) (w 0x15242808503118a 0xf4c335407f816e 0x12a40b9888900fe 0xd9c05c41738a9a)) (q (w 0x1304138846508ce 0x91414d845883e7 0x16418c41f58a3a 0x5742868027045a) (w 0x1324169856a83f3 0x2c00180c484e3 0xccc3aa825e8503 0x8c412f428b8a66))))))) (q (q (q (q (w 0x2cc089429781aa 0x38405381048227 0xa7605b80c28537 0xd5c18a841f075d) (w 0x2dc0fc82a78696 0x149c39541f982ba 0x14cc3c442d38a4a 0x6fa169c2d30e6e)) (q (w 0x79c002418f831e 0x79e05b80c10b6e 0x79a19dc5730f2d 0x143439341e7853a) (w 0xd0605b87cf049e 0x2dc0ddc1bb0215 0x7141fe81f8869b 0x5dc16482cb053a))) (q (q (w 0xe460db810a83f3 0xe440bb800503f1 0x80c3f141f9816e 0x7e42a687a903b6) (w 0x5740bb834d0722 0xaf416582c7016e 0x76a0fcc29d0682 0xd6402c821b031e)) (q (w 0x143411b80a1054e 0xb240fc825102c2 0xd0416382cb057a 0x79a0c7c29d016e) (w 0x120c7c18f0af2 0xeea002c0ab0bce 0x962055c03b007e 0x43a0f3c2e701b2)))) (q (q (w 0x8c440410f8046 0x186011806083f3 0x8aa101c0230849 0x8c000421b8046) (w 0x8ae011846a8003 0x136a14ec0230b11 0x8c40d42a78046 0xd3601188308683)) (q (w 0x3220e4c0230391 0x5b437d40238046 0x3c2db40c98f02 0xe463c980130012) (w 0x77a1d3c2bf0611 0x5b412241df86ce 0x6cf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,117110136447123),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(12,7261835529744121306507266079662116),(14,15099961385),(15,7261357684282907819923501408944169),(17,14647012062339038109700),(26,762606126775057607192802918405),(27,107598678076773038438522948),(32,113260906021007),(35,1108007568553951367),(48,3166850113202627131669033295454382120826470417),(50,123709488234655),(53,76472860084824702306238617),(54,11274756136),(55,1040457422433992870),(58,1491011),(60,138555311210682),(62,1053948427959181474),(63,9187528004530670469273),(64,860283745827127432),(68,9113718492644636827796),(70,19608019637851744244579809760379093014),(71,1139516820744847508),(75,117112082899092),(78,124806717800596),(80,76170591758968490734878868),(85,122060220211335),(92,116561924366501),(93,129757943029936),(96,10268868743),(97,92919001415813),(100,8412679160296561352741),(101,2039977),(102,6715326459403781218327),(103,968387732626989206),(120,139103322087612),(122,968374537145360519),(123,15772082296),(128,138552827387990),(129,1139538264174731440),(131,15101313169),(134,15101296845),(135,389300641935207681905832873525591345864708),(137,99516071157893),(138,12952510513),(141,76473782453540939986329746),(142,93091568025198314727579668),(144,549711270947250233615007760526),(145,139101174407337),(146,7896021713497137275014),(148,999917328669024391),(149,1116992766971650089),(150,123156577591336),(152,2535603289261842429467073706270749),(153,16980385997),(154,999917328669073543),(156,959382179284066437),(157,990910129817165977),(158,1116998272918429737),(160,1112506219103461523),(166,1121518367436087431),(169,815235655193903188),(170,1121527164670107874),(171,139102516814029),(172,16980336853),(173,66498779207020608142491780),(184,8412530547011919970436),(185,136902084042816),(188,136352327770232),(189,1044961022799421613),(191,887308094182588581),(192,1026915284316102788),(193,1026919682631049348),(199,8265100717857529208985),(200,70730683680981960566825122),(201,8634089656273023074441),(202,9076838516396282683542),(204,819750800968704134),(205,1031423832416747653),(206,1035923583082487942),(207,1035927981531652230),(209,131401304367238),(210,959382179619700869),(211,1107986125795221654),(212,131407076245678),(214,126457663250566),(221,1049431632984088724),(228,32038895664264827462058000),(238,117661570228358),(239,139101979844796),(241,2353014560199572512209739983388680),(243,11437373169657520111647),(249,9335174025162966974676),(250,2109620692288900960889202582781972),(251,13208364209366676987945),(252,2150128559605231334346751075393563),(255,3547457),(256,1135011022027219100),(257,33551491928950896100589612),(262,138551350992960),(264,13134604256868827963428),(269,3434472669205577010997255577311419464090288134),(270,8633945523490613641361),(271,1053948428160475298),(277,1842008532686258180),(278,8412530547011919970441),(287,11363464596172608667668),(291,1139536614907093149),(292,968374535467483271),(293,1139516820879220900),(297,1108003719927685270),(300,11437260579666835849238),(304,139105000005820),(305,71939646596776409890603142),(306,1121500773102297223),(308,104465886920854),(312,139102986346669),(313,7932955736241568268438),(319,136899398647832),(320,954862087519248519),(323,123709957988497),(324,1139534415078654100),(325,255046176679719306660401168406),(326,139102985756733),(327,116561924366468),(328,120960574963845),(329,118209782243481),(330,125358017388676),(331,93696104843579114092019731),(332,125358554259588),(333,118209647943827),(334,1787965337157812228),(335,129359563983575473029791770),(338,792726454291046533),(339,1823994134176776196),(340,136903493451924),(341,1139538264443338916),(349,1139516820879220898),(351,8633945525139679756445),(358,1053948428294742178),(361,136353804632183),(363,76170776109298042581254292),(366,2040037),(369,1135037413527748780),(372,135803981471877),(374,87421443252359),(377,1139534415078768788),(378,139105000005852),(389,74357424408490929508958342),(390,1108007568822427798),(391,67),(392,16711983287),(393,968373436022988947),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(398,13134644787616005505101),(400,16912769145),(403,1053947328648847525),(404,869294245831483545),(405,15101296847),(407,1139540463198052540),(409,1612345298226176038),(411,139104127328388),(413,138553498476640),(414,11437274090465718059046),(416,1819512527466643500),(419,968391031027835033),(421,923326993851793540),(422,1783483730447679532),(424,932334193106534532),(427,986377388634980484),(429,119860593524899),(430,13134536697924198768681),(435,762606126775057607192803090452),(437,887303695062114436),(439,99517749108884),(443,139104999022685),(456,1008926177124515936),(457,963875881494421568),(458,136353669906519),(464,128150748948012475185659933),(467,8633945517992854175901),(475,14966907031),(477,122060220711062),(480,103366240837765),(482,1008928926910234782),(485,1139534415078768836),(487,15101190303),(492,1117009263874285593),(501,15643230826159879274527),(505,1044941228167471268),(506,1108001519562055830),(507,139103590383803),(508,959366238378950809),(514,123709756727453),(525,139101979771037),(531,139104999022653),(533,15101313231),(545,999917329071923350),(552,1121524412534521910),(553,792301272474878625566232412177),(557,963870386419851397),(558,64079710024132391272104080),(560,1139547610291863733),(561,1062977070912282788),(568,2039987),(572,131407277514886),(573,8634116662475879710870),(574,139104060407987),(597,1026924081684324520),(598,108312969494662),(600,108203214755541697383784486),(614,1032473428561865710277509947433),(630,126035017979635242799349786),(631,89464237146016167200342024),(632,63140865368410444705342629295335899156),(633,118209782161556),(644,1139528917520195737),(645,3514649),(673,609136625549358436973200851078),(679,762608847411554062319732629524),(684,3514655),(706,129202415255684),(709,756685010740740136),(710,1013430327111630998),(711,138552828133500),(712,1053948428294570143),(713,3514653),(714,3547445),(716,3481959),(717,1026900988382969956),(718,954843394345042004),(719,16711442486),(720,864771401797632064),(721,9297848145814540156980),(722,1134987379439861884),(723,963850593599782998),(724,819735405523927094),(725,1035908187637710950),(728,684627416702812184),(729,3481897),(730,3547433),(731,1008886589873487968),(732,609137228573228533610041229460),(733,15772319831),(734,767558489734897463724165423142),(736,2531625),(737,74357424422001728390611081),(741,810728206269186100),(745,3547447),(746,1139539361538695330),(747,1117012568181407864),(748,9150409303414520447096),(752,89765140462371964467937312),(757,981901280825409620),(758,3481929),(759,123709958095055),(761,8633945517992719958175),(762,7859263343234412232836),(764,3416405),(765,129661574212671980068962324),(769,3383639),(771,2352974934330993490893130210467860),(774,16913358969),(775,8633945524590527922321),(776,103366241173637),(778,76473192193778621430956194),(779,15101255887),(780,3481957),(781,9187527981989809660036),(783,1130538760830238870),(785,138550545686580),(790,139102986404027),(791,1013428127551135879),(792,990909030104211589),(793,981897982156210240),(794,767558489734897463723628347399),(797,3416445),(799,887312492832915590),(800,8523395679379461947524),(801,3383679),(803,74357461157846294518423702),(807,1139534415481462938),(809,71335183677961894706446504),(819,9335165015761937146024),(822,981897982155882520),(823,869298644079460476),(833,767558489734897463723427094553),(835,689132662241525788),(837,999917328065290393),(838,130306356584580),(839,12953551017),(865,981902380337037398),(868,16644571233),(869,9187523500931043066009),(870,255046176052530008154142220296),(889,1031423832416788613),(904,732891939128536614101445804040),(915,1026937827122905220),(921,2941225),(926,76473782516606729610182818),(936,70730573144655249125523604),(938,2941239),(940,108505446021268330798006310),(942,12617949347),(944,12953550993),(946,129205569724432),(948,108202698242201285109932073),(949,9335065929424987136153),(950,959382182505652371),(984,11437661403332273954854),(985,3416421),(987,3383607),(988,7895918079571503816727),(989,1071984270166614182),(990,130307430326404),(992,62871669684270893469147278),(993,1139540462862508180),(994,93694961032856553415680031),(995,9335106449725394895010),(996,9076870068535266418886),(997,762606125262424593148619759641),(998,139104798736604),(1000,8633945526239057166495),(1001,108203214782563847118823494),(1002,990909030104211609),(1003,1139548160517742805),(1005,116010624778388),(1006,136900472651816),(1010,9150274193224595308596),(1011,139103590645948),(1013,136900472643624),(1014,2040023),(1015,2039991),(1016,138555109081185),(1017,1139548159443738805),(1018,16712007895),(1020,8412530547011920011412),(1024,3416373),(1025,1116972980930379896),(1031,1013428126947205270),(1032,3383655),(1033,2941285),(1034,762606126184779812882075762717),(1036,1139534415682732237),(1040,7822108621017824526366),(1041,10268885125),(1042,7859159751646285824134),(1043,139101174366365),(1044,3121509),(1045,1040449725517054102),(1046,93393356740225405496377380),(1049,9335106447525834768546),(1051,16712007911),(1052,93091568025198314727579684),(1053,100617461989524),(1054,93696104730989123407880230),(1056,1053948427959025821),(1057,1139548159443738781),(1058,3514697),(1059,8633945517992048844957),(1062,129756332302511),(1063,8633945525140149616802),(1066,93694038668630719277031449),(1067,11437233557518174904345),(1068,138551351017569),(1071,2548009),(1074,118211795779732),(1075,138552693170260),(1081,8633945525689905332369),(1082,16712122597),(1085,1107994922022486151),(1087,12953493677),(1089,136353804124185),(1090,2040039),(1093,136901277958196),(1094,108203214755541698256355366),(1097,1108009218089869510),(1098,136353669906457),(1099,12953444519),(1104,103367511454560235886788630),(1105,91819489804423),(1109,99517748945029),(1114,1117021912418426921),(1121,74961961123278488995823716),(1122,959382182505652377),(1123,124807187701924),(1124,136353804124245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676425,get4 s2676425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebe0e280270381 0x6421fec3e71129 0x3b4221419182be 0x19040d683ba883f) (w 0xf441ed876e884b 0x65629e81948887 0x12cc25c85670c19 0x221422cc7a908af)) (q (w 0x12e42b3446b8602 0x2e423344738966 0x12dc259834f08ca 0x120e0b681b28173) (w 0x125605b80c11049 0x12661e080b30215 0x186a22bc30108ad 0x1524281824d0372))) (q (q (w 0xc0424c81cf0a9a 0x12661ed87a88373 0xc0424a87790372 0x424045810a8373) (w 0x13ee42f81b089b7 0x1c1413b818d107a 0x1224105804b037a 0x13ec12e45238a62)) (q (w 0x14c41148277031a 0x161407182f889f7 0x95c291810909b6 0x1e8416d81d903aa) (w 0x15340dc871d08d6 0x1cd20ecc4570f52 0x1ea40ec85258fde 0x152422c41d988ae)))) (q (q (q (w 0x764411830104ce 0x147c2a787aa84cf 0x2d434c877908e6 0x148c085809b015a) (w 0x9dc12e85cd1002 0x208c06385310452 0x1e6c017846c88b3 0x12c0b2816d0216)) (q (w 0x1ea424884fb0356 0x173c2d984590a9a 0x1c1413b818d04ba 0x1cd411485310442) (w 0x76441180c704ce 0xc0416d84b30416 0x6e438e846b0f42 0x63441682448373))) (q (q (w 0x20f20ecc22904ee 0x63442a4245831a 0x146028876484cf 0xf4c180c7ed0d85) (w 0xd641aa834f08b3 0xd541ac81b90cda 0x6e622b87a9069e 0x2dc14d80c10959)) (q (w 0xf9c1e8867b0d86 0xd3c1ac83550172 0x12cc25b846708ca 0x73c232846702fe) (w 0xb743d484b70966 0xd3c1f083908173 0x5fe3d4835906aa 0x1de4225840d0c19))))) (q (q (q (q (w 0x2e426f817f07b6 0x1cd205cc2dd0f52 0x5fe0c2818d04d6 0x136c08480eb0b09) (w 0x5341cb830a88af 0x2e43cd414d8a6e 0xc2e0ce826a8173 0x11ae08580b508ad)) (q (w 0x22d40c682e704b1 0x39c07686b30e6a 0x6340d8446d818e 0x8cc0bf4285850a) (w 0xa1439a417f8a7e 0x6c40b6871d02fe 0x1c120bfc48d0366 0x5b40ec405180a2))) (q (q (w 0x26c05987350e3a 0x424085845701da 0x82c02580510cf6 0x2e42888705091a) (w 0x1c740b6823e80a3 0x414156866f0136 0x740ea846d0606 0xf7c3eb877883b3)) (q (w 0x15cc3d581d90cda 0x16bc2d688010f6e 0x1e4c00e805102fe 0x12cc25c820b0af2) (w 0xd6436187050372 0x2e42a0834f06aa 0xb840f0801e80a3 0x14a411482450482)))) (q (q (q (w 0x16b440887b71002 0x5b42d787b308aa 0xc0200fc48d089a 0x5fe1a7835506b2) (w 0xc2a028c0510f52 0x76629c82650466 0x1594132c5750f55 0xf341c84285883a)) (q (w 0xd641aa834f003a 0xa141c843018e0a 0xd641aa834f0972 0x137c22542858966) (w 0xa1418182cb0842 0xd641a7807f0652 0x6e42a485030a9a 0x1eac3378472850b))) (q (q (w 0x154366430b83aa 0xd3c142866d0662 0x144180835906aa 0x6e423781d90e6a) (w 0x2e4105870503aa 0x1e4c035867a8373 0x15e41ea87790f56 0x14437283c90ae6)) (q (w 0x42a035c1b90f52 0xf4402841b9816a 0x7c0d5405181ee 0x1cd40c6827701ef) (w 0x1c7428e816d00a2 0x2e4246820b00d6 0x1ea2028c2210e0a 0xd541a783e708b2)))))) (q (q (q (q (q (w 0x12743d0406b86b2 0x12dc25a815500a2 0x1ea205cc0510f42 0x1ac33641d98af2) (w 0x1ae1a7835506b2 0xa1625984b90ac9 0x772180c01d00d9 0x108422241dd86aa)) (q (w 0x66426f8262869f 0xc5c3c9805d0892 0xedc07680e107c2 0x152408581050f52) (w 0x12dc0ea86e5096a 0x1e840ee853b00d6 0x2a418b426380a2 0x1b94131846b004a))) (q (q (w 0x1ea20eec1dd00d6 0x1de41ed8263910a 0x77602887a103ba 0x1e1c131c3d104c5) (w 0x1443d081dd0672 0x14413187a083bb 0x3b4022819884c7 0x121c23f83bf036a)) (q (w 0x98c3c3853b072e 0x1ac25b81d5096a 0x1460ee80510f42 0x1262022c0451145) (w 0x14602887790172 0x1ae028857b0e91 0x55205cc38f09c1 0x2e20aac4b7096a)))) (q (q (q (w 0x73c11284b3096a 0x1e4a05cc05103aa 0x5543d480b90b02 0x1ea205cc0510e92) (w 0x2e424e81558af6 0x1d2205cc0510e92 0x6d63c980510afa 0x1ac3d484a1106d)) (q (w 0xe5c1e540b98172 0x10341cb8290839f 0x1ac2a687a883ab 0x5b428e80f680d7) (w 0x96a07bc48d031a 0x1ec408441dd8962 0x154314867b0ba6 0xb7c36683330096))) (q (q (w 0xc043f78735031a 0x1e6c38287490416 0x1ac02883310946 0x5fc0da80b90f42) (w 0x1d240aa806b0952 0x12d4271405180a2 0x12a4035c0510966 0x1e4c20685ba8173)) (q (w 0x12e42598565079a 0x9942a485370f0e 0x19ec462877882ab 0x1c741e983c70636) (w 0x16d442284ef068a 0x11d402986290c4e 0xe141c7818d0cb6 0x12a427383310e0a))))) (q (q (q (q (w 0x122402884b3096a 0x5543c9844d00d6 0x14dc3d087350f0e 0x140429085350a72) (w 0x128c3cd417f8a92 0x14920bfc06b02fe 0x1c14185871d04ee 0x6d60bf806b0952)) (q (w 0x12a418085750f25 0x5fe0da806b02fe 0x149205cc0b90e09 0x196c029820f0d9a) (w 0x5543c98301071e 0x5fc3a487870662 0x12743d080b90342 0x139c03584a30f36))) (q (q (w 0x1fb402884b3096a 0x1ae058810480a3 0x2e60b6851d0481 0x7620aac0430359) (w 0x8c1a6417f80a2 0xd340c5829c8047 0x6d620682848317 0x12620ecc0290761)) (q (w 0x18340da877900a2 0x14602887a90f26 0x1420dac38f09cd 0xb2c184405182fe) (w 0xbbc0af81da82ff 0x144136826f05d6 0x5840af826a844b 0x59c15a823e84c7)))) (q (q (q (w 0x9b60c6847684cb 0x6ba142c49b08c9 0xa5c11580210036 0x8622782848037) (w 0x1f420edc05103b5 0x14423d422b80a2 0xad60288846850b 0xafa185c051109d)) (q (w 0x1442c842bf80a2 0x1f6028807c86ab 0xb32193c051064d 0x1442f942cd80a2) (w 0xede02887c686b3 0x16e21eac0511065 0x14443943df80a2 0x260288008883b))) (q (q (w 0x183a22bc0510c29 0x14410e445980a2 0x3e028800e843b 0x1cf2009c0510025) (w 0x1443a8446b80a2 0x64e028819288db 0x175210fc051043d 0x144420447380a2)) (q (w 0xe9e02883a688eb 0x1692028c0510321 0x242e5419181ba 0x115e3ae845688ef) (w 0x3c2d5447b8596 0x11da243c0090026 0x94223bc013001e 0x162a248c16102ba))))))) (q (q (q (q (q (q (w 0x115224cc0090026 0x4840a144a1889a 0x126203bc0e300ee 0xbac0ed4121801e) (w 0x57412586ec85d7 0xbae17782ea8497 0x60a177c5790e2d 0x6fe0df81c5094a)) (q (w 0x716217843508ed 0x1afa24cc5790ce9 0x1212256c15d1076 0x15dc3d644858a86) (w 0xdbc11283de8963 0x38c401436f8466 0xe3c22544b381ba 0x12de21a85d6896b))) (q (q (w 0x16a225cc4d909cd 0x1642d244df81ba 0xbc34644fb80ba 0x140c128846908ce) (w 0x104423b402f89fe 0x132c11544698806 0x642265c5670606 0x38c26f419181c6)) (q (w 0xc5e43d831689bf 0x1e520cfc1fb033d 0x15d43a145118aea 0x57c0e045218aee) (w 0x129c2a6452382ba 0x100c20885d68a4b 0x150e40880188a4f 0x151624e84a30f31)))) (q (q (q (w 0x187430985b50a85 0x1156226816d08aa 0x199a0b9c1730e19 0x99410d45438596) (w 0x48c23084568437 0xedc18242658596 0x16cc2cc8018860b 0x18222bc16d0b9e)) (q (w 0x1ad2031c12f00c6 0x884291412f85e2 0x148e1fb821e88c3 0x76a08ec27b0239) (w 0x1234250454f8992 0x157626c84e08943 0x13f427f865304c1 0x21d42afc4a30982))) (q (q (w 0x118e24d84628acf 0x6c2120c1670481 0xac1b5404d809a 0xdae11986f28057) (w 0xa5a072c0e509bd 0x144c08e42978a66 0xd628e8034823b 0x912133c28304cd)) (q (w 0x9dc07b42458a62 0x9b6298826c81ef 0x1da00fc277003d 0x128c0f940778016) (w 0x115e13b845683e7 0x11521efc49107bd 0x5b400c4455891a 0x117c14882948033))))) (q (q (q (q (w 0x14041d483690a9a 0x152427e840d0aca 0x91613b824486d3 0x1da00fc51d003d) (w 0x147422a407786a6 0x6613b801888ab 0x7ce43a84ff03e5 0x15a42b585570a9d)) (q (w 0x20442d9801888bf 0x13fe17387c489bf 0x12da2a7c5dd05fd 0x2242a444b7885e) (w 0x11141c584b68113 0x16640ee45578896 0x77630486050ba6 0x76a147c35f051d))) (q (q (w 0xec22b4c3d50c5a 0x57c137402d805a 0x874041456d82c2 0x100c20885ea8b0b) (w 0xebc0f581828b0f 0x105c2eb41838382 0x7f40ed41c1880e 0x7f61af829483d7)) (q (w 0x1eea1b3c51d06cd 0xc521d7c47d09ba 0xc8c1ad800f0026 0x87c1ac447d864a) (w 0x332160c2cf0582 0x61c41e40cd81a2 0x2d42db42e585ca 0x36c31a45898152)))) (q (q (q (w 0xc6418a83ca81b7 0x3c004801306b6 0x112c19581590716 0xbac1424591881a) (w 0xf2e14a83ca850b 0x26c0d985c1047d 0x165e08481050096 0x15322dcc2290171)) (q (w 0xe641d4407f80fe 0x17142d9801a8b77 0x4051803503ea 0x113422b80db052e) (w 0x634114816d091a 0xdd4273400184ee 0xea414887bc8037 0x138c2608182806b))) (q (q (w 0xbe2028c49f00a2 0x1b206dc1cb039a 0xd42b2418384ee 0xa5e3db84fe806b) (w 0x8a422a84270171 0x91417e80b8884f 0xbf611485d30b2a 0x13fe199873309dd)) (q (w 0xd52093c12706cd 0xf443ca42c18582 0x17261bf84e68b83 0x17561e685910b81) (w 0x117a2edc18d0665 0xedc347445f876e 0x101c20b83908bcb 0x103414883ca8bcf)))))) (q (q (q (q (q (w 0x22e04580be8797 0x152427e85010069 0xbf431485da806b 0x221438b878f05fb) (w 0x1bf413e85d500fe 0xf4c33a427d879a 0xd601a85d48be7 0x1e3a2fbc7ef0e59)) (q (w 0x221437e87170002 0x192c3ab80cb00fe 0x1e342f985330c9a 0x4239872c8003) (w 0x15042ad87430b06 0x61e686d90baa 0x17cc2ea80cb04f9 0x175400085f7079a))) (q (q (w 0xf3420c86930f1a 0x1fc2f94001806a 0xf342ea80010ace 0x1c8a000c5d50196) (w 0x16641f540358fde 0x10660c685db04fb 0x2299c35b0631 0x109a000c5d506d2)) (q (w 0x176c0c186290b2a 0x150c39487750e26 0x1dcc27e85390a6a 0x41e386f90ef6) (w 0xf1c1e68770884f 0x110c3bd45438002 0x159e1e380010766 0x15222c1c8850ee9)))) (q (q (q (w 0x160a213c541084e 0x1cfc18086f905fa 0x114a17ec001078e 0x199c32a82ad02a2) (w 0x1524354868705da 0x7fc1f5808902a6 0xf4c31485990ce2 0xc0419885db031a)) (q (w 0xbf438982df0df2 0x43b984270e7e 0x9c42b44089878e 0x159c044858282a3) (w 0x2262a18001078e 0x404487ef0e51 0x159c0658567078e 0x41d984428113))) (q (q (w 0x9c40f9877a84e3 0x600083c70112 0x1f02044c219076d 0x1afa138c08303da) (w 0xd7c23242ed8eba 0xfd41de42fd86c6 0xd8e26a87c886bf 0x5b43e988130421)) (q (w 0x846257851d091a 0x6620c5c1870315 0x126240847f0092 0xd640ccc2bd043d) (w 0x11121dec87f06aa 0x43b743f58806 0x5840b1850e884f 0x46e2aa811a88a7))))) (q (q (q (q (w 0x1196175864703b5 0x119426482cf0ad5 0x46404a83c3035a 0xd4c08d800b0122) (w 0x100c327839d0a7e 0x8741824091885a 0xebc139407180e2 0x6b403880410346)) (q (w 0x3cc0a183c30086 0x14fc1a9811705e2 0x210c0484041873a 0x111c32785550082) (w 0x1554229842d0806 0x1c52020c39d0a7e 0x1b542394043878e 0x106000804100e3))) (q (q (w 0x2462ad824b0575 0xe5c0ea80bf05e5 0x77c195835a812b 0x73c04a840d05a2) (w 0x25600886d50da2 0x11ca08bc4310bdd 0x1040008091012a 0x2461d183fc8083)) (q (w 0x139a04ac31f006d 0xf1c038411986f6 0x24402040718082 0x1fb433e80710fda) (w 0xf6c020407180e2 0xa4c36a404180e2 0x1b0c1e385ea80e3 0x11cc00080708237)))) (q (q (q (w 0x17c08540418082 0x185c0044071818a 0x117407580e100e2 0x1c620184150822) (w 0x68e1b9800f0359 0x17aa0efc3db0a4d 0x10b4195844b0716 0xe2c2eb424b888a)) (q (w 0xcac22587ed07b6 0x92c139c445085a 0xe240ef407180e2 0x112421881de8577) (w 0xaec03841df8fda 0x77c13983a30fda 0xa1c03841df84e6 0x77c20685870862))) (q (q (w 0x1c42c8824a80e3 0xbb4291407183be 0x8f40bf847b0596 0x1634009407180e2) (w 0xa0406280ff035a 0x48c2c881bf00a2 0x209c44b81d30396 0x1c41098307040e)) (q (w 0x200408e40518266 0x9742ce85cd014a 0x14b413d82f30452 0x200c18c80150b96) (w 0x30406380e10b52 0x1fb40208051020a 0xab441381d10246 0x84c18382db0612)))))))) (q (q (q (q (q (q (q (w 0xa94061401580e2 0x1c41098897002a 0x14621683f4802b 0x54099835b0bc9) (w 0x5630b807100a2 0x1594038c4fd0c3d 0x3fe00087f0818b 0x90208ec3e507b1)) (q (w 0x15ec2d041bf856e 0x14c2f081b28397 0x438a41d3841e 0x84e2bb86ec83bf) (w 0x914120c7550bb5 0x92c06586ba8497 0x39417b424b85be 0x16a429c82630ada))) (q (q (w 0x74400680070022 0xf1c0a940e583ae 0x574006816104a2 0x3920a9c7ed0daa) (w 0x1fb436a85a10496 0x1c00681530b96 0x127424240e58022 0x57c07286e10a6a)) (q (w 0x3437487ed02c6 0x119c260821281cb 0x57407286dd0946 0x3437485a102c6) (w 0x3963318011000e 0x72a0afc4c108c5 0x58e008800d000e 0xfe20e8c0010641)))) (q (q (q (w 0x3920b0c15d02c2 0x25c14a40e582c6 0x92e3f685a68427 0x169c00a83e10db1) (w 0x3400380110002 0x98e19080e50cc6 0x42a139c3730359 0x12c1a181f50136)) (q (w 0x113400f84ef02da 0x162c0c1859b031a 0x153424484a90946 0x8a400680070022) (w 0x7d613186e90cc6 0x1b542cf81d11005 0x440fa85a90526 0x746331800d000e))) (q (q (w 0x7d635f82cb05d9 0x7d419081530dd1 0x198c07281d10d7e 0x7462bc880282a7) (w 0x1e2131c0010495 0x14dc0a6845306a6 0x17120a6c39703ae 0xec2140c5bf09be)) (q (w 0x10b403c4287881e 0xe5c22981d7029a 0xd8422240798a6e 0x75e2008444829b) (w 0x39c4074293885a 0xc0c1938308854b 0x1de21a8076856f 0xaee3a580010961))))) (q (q (q (q (w 0x169a167c0010f59 0x169a176c0a70166 0x169a17bc0df01d2 0x231202bc05b00ae) (w 0xcd41b1405b8426 0xb6018802c8427 0xeea018c4370619 0x1c42182c37b06fe)) (q (w 0x102c086431980aa 0xc9e1cd876c8643 0xeaa186c42d0619 0xa0405c43438812) (w 0x2c4143435b8452 0xdee2198424850f 0x7742cc888d0769 0x1c240c6849307d6))) (q (q (w 0x364214852b0602 0xb743cf439d8662 0x14d43d2818d09fe 0x13ec18087090a92) (w 0x41402580a90b46 0xebe1d183690212 0x32c1cec2e70739 0xebc3d280e30d6e)) (q (w 0x1fb42a4878b0a6a 0xda405a80a90b4a 0xeac01485f481c7 0x103c14380c10216) (w 0x129c1ce86b68763 0x30418a872701ba 0x38c1d783ad0f4a 0x1ce417485010a6a)))) (q (q (q (w 0x1fbc2a685490f16 0x3761b486ed0fda 0x11141c3840108ed 0x38e19081c50892) (w 0x38c38987ed0085 0x38e00087208087 0xbe20e2c20900f5 0x9040f342098542)) (q (w 0x1fbc385801d031a 0x221438d87ed0e2a 0x32c37782dd0e32 0x2fa021c0430d42) (w 0x38c44540bf8006 0x11a4086847681c7 0x6a20f3c0510c2e 0x215a0d4c4e10432))) (q (q (w 0x15d4071424190be 0x62a021c0430e2e 0x6a427540e3845e 0x9b6196826c8353) (w 0x3ce17880f306bd 0xad41aa8219057d 0x8641db8522856b 0x84e29d8212857f)) (q (w 0xd5623e84c30041 0xee20e2c3830389 0x84a1afc53b072e 0xce441542138936) (w 0x8ec077826e8673 0x88c0da40ef8a7e 0x4e605a8138836b 0x1c7a0ecc0b503b1)))))) (q (q (q (q (q (w 0x2fa137c04305de 0x7940f5400b8016 0xff433840bf8542 0x19cc04f869083cb) (w 0x7ae2b98802813f 0xbbe33883c70ce5 0xd421c1c8c90ef5 0x4821cec0a9016a)) (q (w 0xefa1d7c4010816 0x3d429f8195035a 0x100420585d681eb 0x6b620685e6832b) (w 0x115217bc0ed05ed 0x126c1b143b784ee 0xb9613b82e486c7 0x6fa04ac51b0129))) (q (q (w 0x3a412441bf8a32 0xdbe248836e8493 0x16a0eec53103b9 0x9dc1ad405b816e) (w 0xc6624983188773 0x122031c14700c5 0x126272848103f6 0x1cfa0a3c3490841)) (q (w 0x6aa0fdc74b0726 0x2cc06141ab8b7a 0x146415c87ca8727 0x38407585b6877f) (w 0x5b414088388787 0x5dc147804887b3 0x118c227853b02fa 0x1fd2010c49b0042)))) (q (q (q (w 0xb2418140498946 0x10cc0a6806482fb 0x42401f837a829b 0xa3e07382a51046) (w 0xdee3be83c90f15 0x11220ebc42f03ad 0x19fa1f2c44506c2 0x1e2c2c783d301ba)) (q (w 0x125c24140dd8fda 0xfd61e9867e87d7 0x112c1f681470879 0x13d42fd41478892) (w 0x1414d837a8813 0x15e43cb437b89f6 0x10be2bc87ac8817 0x1b2c280817500b5))) (q (q (w 0x63c25482d70a96 0x16e1e3877d01ba 0x16c3d6837b0215 0xb5e03f87ac80b7) (w 0x11f41c480730105 0x85c015840b0802 0x169402f815b064e 0x4dc092822d1156)) (q (w 0x16c08283b30dda 0x1254163866f0182 0xae08583c70efa 0x1ce09c850d1155) (w 0x42c01586b70322 0xb5c08283c70efa 0xae02d83c70efa 0x56e1e3807f0ef9))))) (q (q (q (q (w 0x16c0ad857b0f59 0x3ac07085a480b7 0xe6420087d482b7 0xac02d874c8323) (w 0x2dc37683b10057 0x16e3cb813b0f16 0x1cc0ad802b0f15 0x103c05b81050216)) (q (w 0x10ba015c79700b6 0x216202dc02b00fe 0xac21f805b031e 0x2cc05383168057) (w 0x1fb43d6405b8466 0xac1ed877c82b7 0x1df41e3878b02b6 0x15dc3a0402b8056))) (q (q (w 0x8b6218868a842f 0x188c13781e703bd 0x552021c0430e3e 0xd94034415586fa) (w 0x2fc1028081010a 0x15c3b0830b058e 0x2bc05986d5014e 0xc1a02bc6d5083a)) (q (w 0x87a034c3030332 0x5fc09182bf0956 0x21636a80818596 0xac06585730f11) (w 0x16d40d54123810a 0x1b0a0bfc1870ba6 0x61e225832b0716 0x4060c3840d0201)))) (q (q (q (w 0x4042b981590f15 0x4061f084430efe 0x10a0c3c30b0085 0x10443614085810a) (w 0xb2c02141998806 0x77e2fc83a48357 0x5ea0f3c3dd0edd 0x13b20bdc44f0936)) (q (w 0x9be2a9822f05c2 0x38a165c0eb0671 0xa041b340e38462 0x22143c142318452) (w 0x1f603e80428503 0xee01e803b04d1 0x19fa01ec46b0085 0x15e419d42698056))) (q (q (w 0xc2e000810085af 0x1e02193c0010efd 0x3743cb43398002 0xcee1e3877e81bb) (w 0x1fe21b2c4150ad5 0xcfc1da437b815e 0xed62bb80dc86fb 0x10241ae43e18002)) (q (w 0xe8411f86190b8e 0xffc0b682b9014a 0xb8e0f782e2814b 0x96219dc33b0ee1) (w 0x95c03a825d01c6 0x33e07380ce81c7 0x1ee21a1c3990685 0x2429940d181a2))))))) (q (q (q (q (q (q (w 0x1d0c1f0877e86bb 0x2f401687da8743 0xf8c3bf402d8c62 0xd76007835c817b) (w 0x16ea1f0c5770f15 0xb2402144098802 0x1c2400087dc8593 0x482205c6fd0aea)) (q (w 0x1a7c0eb8321079e 0xae404d8606879f 0x1fc17480430e4e 0x103c34283d30cca) (w 0x1524280806d0656 0x1bc43f686fb05ce 0x1bfc28a83cf0fde 0x102c1b4870905ba))) (q (q (w 0x7f60fe83a880db 0x1b41d7844b0522 0x102c16e85490a02 0x1b43f586f880db) (w 0xebe23e83a880db 0x41203fc07f0085 0x184402143cf81ce 0xc1c04483028817)) (q (w 0x185c09981208113 0xe2c40c412180a2 0x15cc09087088267 0x437d806d0e0e) (w 0x1b438385730e12 0x1b43834121825a 0x2bc021406d8242 0x48611b8042815f)))) (q (q (q (w 0x10a096c3290085 0x9440214237849a 0x93e1278042849b 0x10a128c2bd0085) (w 0x2dc02142bd858e 0x95612a8042816f 0x10a053c0a70085 0x5d402140b38166)) (q (w 0x8ce119804282eb 0x10a163c23d05b1 0xb0c0214235846a 0xb1616280428587) (w 0x10a0bbc1770085 0x21fc02142d585aa 0xc0e1e0804285b3 0x10a194c3470085))) (q (q (w 0xf7c021434787aa 0x69e0d380428783 0x10a0cdc19b0085 0x231c02143d5883a) (w 0x27604e804287bf 0x10a100c23d0401 0x23c02144158956 0x4960928042811f)) (q (w 0x10a20ec6670085 0x1fcc021442f8c7e 0xc4e1898042888f 0x10a229c76b0085) (w 0x4ec02143f987f2 0x91e12380428277 0x10a0c7c18f0085 0x44c021429b8536))))) (q (q (q (q (w 0x1600280428227 0x10a1b5c36b0085 0xbc021436f86de 0x9961328042805f) (w 0x10a22ac23d0abd 0xef4021415182a2 0x5860b08042877b 0x10a045c23d0115)) (q (w 0x8f4005417182e2 0x6460c880428017 0x10a0bec17d0085 0xe4c02140218042) (w 0xae0158042847b 0x10a02dc05b0085 0x9a4021407380e6 0x206040804284d3))) (q (q (w 0x10a034c0690085 0x15c02142ed85da 0x48e091804280af 0x10a0bdc17b0085) (w 0xb4021437b86f6 0x10e0808788805b 0x20521c9c5830ef5 0xb94011445d8452)) (q (w 0x20f4170822904be 0x8e0b5816704f2 0x59e0d082dd0191 0x5ae3c0845510e9) (w 0x27c1df83670f16 0x1a0c35582b50d22 0x1b5418c85ad0f6e 0x9e4114853101f6)))) (q (q (q (w 0x22143c1818d0342 0x8c18c409f82ce 0x16fc2e287b70b66 0x1d4c3c2818d013e) (w 0x9e444287830a62 0x9e606586fa82cf 0x1fbc3c4416782ce 0x1d640fb42b58202)) (q (w 0x47a1dfc531031a 0xe5c1d7411f87de 0x62c02682a6875f 0xfb41b085d6809b) (w 0xdc41484f08317 0x6ac12740378a2a 0x75419b81ce854f 0x140c1264337865e))) (q (q (w 0xe34033858486c3 0x3d42eb81cd00be 0x170c0cb822500f6 0xe7c077823b04a6) (w 0x924411830d1006 0x1e5433e80ed0212 0x1ba41d183d707fa 0x1cdc3c481370a7e)) (q (w 0x10841954067878e 0x112a03dc34906a6 0x1522077c6170a4e 0x132c3c540f586c2) (w 0x200412182ad0572 0x13f40c6825f0b9a 0x1b5429285490df6 0x8a444287830a62)))))) (q (q (q (q (q (w 0x1e041188278832f 0x1cac4428783032e 0x60a0cbc51f056a 0x1a443b781970196) (w 0x26c05680b505da 0x1cac08580c708b6 0xc3a082b51046 0x65e059810a815b)) (q (w 0x9d40e6c7ef0e55 0x1e2a056c0ad032e 0xac4159869106ca 0x8c40e64197855a) (w 0x26c17682dd0f02 0x2b406586fb0216 0x2b600188850f06 0x32428e831f03c5))) (q (q (w 0x1cac15480f50ede 0x12c44287830fde 0x1bec0148027004a 0xb743c0805d0602) (w 0x65c1ad4025815a 0x1bec0e683b70976 0x32c3c088850f06 0xddc04a40ad8f12)) (q (w 0x1e2c2fc87b3074a 0xefc2bb862109f2 0x146c24682df03ee 0x52417f4095863e) (w 0x139c35581ff0416 0xe941c380770c02 0x1a442b283fb0332 0x13742b1844a8193)))) (q (q (q (w 0x82c0a4854e832f 0xcf427386ab0f6e 0x66427c838700ee 0xab40cb85650192) (w 0x146c0c682df083a 0x254267831f0d22 0xf843c086fb09fa 0x26c176854d0a92)) (q (w 0x1dbc238837b02e2 0x22143c180cb00fe 0x1e2405681cd004a 0x2540658300812b) (w 0x13e40ef40958f12 0x2b60fb83bf0c42 0x18c1178593053d 0x2b4268820303f2))) (q (q (w 0x1b0c0f884bd07d2 0xab40c380370262 0xc7c1ff838b0cae 0x51c04d8057046e) (w 0x60416d876f00f6 0xc0403f81710d56 0xef416c80690df6 0x154409686910246)) (q (w 0x15243c585030a2a 0x1d4c36a878504ca 0x1e0c3c0844d004a 0x122415a872b110a) (w 0x45407b40258a9a 0x147437d830107b2 0x22143c180250196 0x1d0415a872b0f02))))) (q (q (q (q (w 0x1e2416e8789012a 0x942be877e804b 0x15e0658788806f 0x214122845702d5) (w 0x15c37d88850f06 0x8d415b40578f12 0x1cac16d805680c7 0x15d43c584730112)) (q (w 0x1d04012877f0daa 0x15e0808037806e 0x1e22034c121049d 0xae439c407b8002) (w 0x401b40858d12 0x1e5204ac30b0113 0x1caa056c2d70fe2 0x1e22064c0cd01a2))) (q (q (w 0xe641ae40cd81fe 0xc9c16b40d18736 0x4562ae834681ff 0xf1c01283c70201) (w 0x4b6206832a8247 0x51e09683db0ce1 0x51c0b5c0150615 0x5c63f6867c828f)) (q (w 0x65e0a3812d05de 0x51c0cb80150111 0x51c0008166828f 0x22520cbc12d0706) (w 0x51c09681970fda 0x65e3f6879c825b 0x4b60a383e70259 0x1e2401281670ce5)))) (q (q (q (w 0x10b42eb41478002 0x6661fe867c82cf 0x3120efc147002a 0x131c08184e708f2) (w 0x175c005808b02ae 0x14417982d10432 0x7541cb833708be 0x4b4374852703be)) (q (w 0x51c3f68147002a 0x15041ed81e48017 0x2c0b5800b0117 0xda43c4400b8b22) (w 0xc7c3ce40c58002 0x23c05b84268207 0x2c00a812303ea 0x109c3f681e50247))) (q (q (w 0x131c3f383ca825b 0x111c28381ab065e 0x2e096800b081a 0xf6c096c0910cf9) (w 0x51e091800b0fda 0x95c03a804d0681 0x48c1ee82ee809b 0x2e0a3800b0746)) (q (w 0x79a0a3c30b0705 0x31606282ef07a6 0x9606280010049 0x31639483c90e55) (w 0x19cc05e85410049 0x10c012c541006e 0x55e0d28726817b 0x5ae02b8397016e))))))))) (q (q (q (q (q (q (q (q (w 0xb24128811f0625 0x4ec0b0842f062a 0x4ee05b83cf0652 0x5aa0d2c0b70181) (w 0xca40d2813b064a 0x1fb43ca413b80ae 0x1fb41ed879482d7 0x71c03641a58ee2)) (q (w 0x4ec0d28056838f 0x4c40cd879c834b 0x974071822709ee 0x230a00bc7a7002e) (w 0x40a098c489092e 0xcb413983450936 0x64c103889309c6 0x87c4268307070a))) (q (q (w 0x18ec2f685610976 0x4c400b85cd0b9e 0x154417383ff0a5a 0x15cc35a869b0e6e) (w 0x12c03683010fda 0xb24156809d0052 0xd84181818704a2 0x5e28b8007004e)) (q (w 0x5c014c5730ef5 0x42c01583cf018e 0x30c04784f3020a 0x1c05981a50fda) (w 0xaa00bc13b00ae 0x27600a808f8ae6 0x30e14d87ed1006 0x29c09082a7011d)))) (q (q (q (w 0x15c00b80c30b6e 0x15c00b80c302d6 0x30e0d5808e802f 0x2132081c17700d9) (w 0x61c0c9844b06da 0x5ae10c83088263 0x125c0d4806f0f39 0xcfc1d241778912)) (q (w 0x96c27b84f90ed2 0x16b42fc87b71022 0x5940c681b30b5e 0x26c03782370f46) (w 0x2bc34d83ff0a2e 0xdb411a8177082a 0xc2422581db0416 0xb9c0c9816b05b2))) (q (q (w 0x1dec39b86b50a5a 0xfc02580450fda 0x3c098830100da 0x2ac219842d0862) (w 0x3ac084824900b2 0x3400a802b0182 0x4ec00b81a5013a 0x54c370401780ae)) (q (w 0x29c090824c807f 0x12e0fa8080808b 0x5c037c5750056 0x2063aa8768802f) (w 0x69a034c0a700d1 0x3ac401409d81da 0x18c12740ab81c2 0x9c30d406384aa))))) (q (q (q (q (w 0xaf42a6810b01ea 0xe24138402780c6 0x6041d6809708fa 0x25e089819107f2) (w 0x2be0d580290055 0x2bc070c3c91191 0x8741ea8205012e 0x4940088093030e)) (q (w 0xb2400b83b301f2 0x9c0318251057a 0xc1a049c1050182 0x24c0838223027e) (w 0xecc0704093820a 0x9c0578062812f 0x1cc060805e815f 0x38405740738216))) (q (q (w 0x1cc00b83b3004e 0x25c01440278126 0x24e04b801680e7 0x2be2a681bb01e9) (w 0xd6407c80050051 0xaf41d9815d036e 0x11841f981868053 0x3e4002807281c3)) (q (w 0x6ac01580170766 0x8ac0b08820800b 0x6f41838005026e 0x41411e802901c2) (w 0xaf400b80c10216 0x2bc04981ab0056 0x18a002c063004e 0x6ac01585110186)))) (q (q (q (w 0x1fa013c00500c6 0xf1c3b84029831e 0x5c01380290aea 0x1403181ab0056) (w 0x14256807c800b 0x3ec0a9807c800b 0x1ca4091808e804f 0x2dc00b83c9004e)) (q (w 0x10643b94027800a 0x1b41e387290d52 0xcc41de80cb05ba 0x1405b80170fde) (w 0x1f92014c0fb02a6 0x1400b8029012e 0x1bc3b84027804e 0xf1c00280b7004e))) (q (q (w 0xf1c00b4027802e 0x16602c806c8053 0xe4c00b8001011d 0x9c00280b70052) (w 0x5e209810c800b 0xf1c013c7ed006d 0xf3406e40298a82 0x18e2a087ed006e)) (q (w 0x1be2a087ed0111 0x724026406380c6 0x14c15785b502fe 0xee431480d5009e) (w 0x8a42ed828b09fe 0x5b40c6848b0a62 0x9a026c3b7097e 0x60c02640278a82)))))) (q (q (q (q (q (w 0xbec065806d009b 0xe4c3bb8063000a 0x9c3f787290a82 0xb743b940278052) (w 0x18a013c029004e 0xa5c35840298aea 0x16ac1b380770b7e 0x10240a0809b090e)) (q (w 0xba414a8727050e 0x32c03682770642 0x14042a087ed006e 0x15342a284a30a92) (w 0x9c3f787310452 0x1e3a027c005110a 0x18c442804f0aea 0x2c41748726809f))) (q (q (w 0x153425185490a02 0xee434a4073804e 0xee42cd407d8d12 0xee432c407f8b52) (w 0x1dc00740898ca2 0x1e3203bc32103ae 0x181a047c72d0772 0x24e22886af05ce)) (q (w 0x12ec03081b50111 0xccc250831d0312 0x171c40886190b26 0x1a8c11f85bf0b8a) (w 0x11341ec816d0422 0xe1c224837f0126 0xfec03b800f06e2 0x5041d4809b00fe)))) (q (q (q (w 0xba414a87270812 0x1f404783210602 0x140318519061e 0x1cc3f780290a52) (w 0x152428080cb00da 0xcc42a684a30912 0x150401387ed006e 0x1a5c0264027809e)) (q (w 0x9c15c80850d2a 0x153403680370946 0x1fbc06580730fda 0x156c2a0800505f6) (w 0xec2013c04f00c6 0x9f419940298162 0x13e26284e6809b 0x1b2030c0eb0211))) (q (q (w 0x101c00740638386 0x10dc1c84073882e 0x15e42db40778872 0x12403c829880fb) (w 0xf4c2d34079910a 0x10400585a880ff 0x156c03c81ea810b 0x15ec4014079862a)) (q (w 0x1bb404286c70fda 0xfa03cc31500f2 0x1e418a888500fe 0x169c00085a503d6) (w 0x1e603e803f80f2 0x1e403fc7ed0dd1 0x169203cc5a7062a 0x9c40180010afe))))) (q (q (q (q (w 0x16dc18a866301ca 0x1e201fc079007e 0x16da01fc03f07a6 0x3940e7807987c6) (w 0x42d34089807e 0x58c03f40898112 0x2242ce83c70b4e 0x21403c407f8b4a)) (q (w 0x198c01381d080f3 0x169404285b700f2 0x21403e407980fe 0x98c2eb407d8b4a) (w 0xd2c1ab835100fa 0x200a03ec5a500f2 0x42d2407f8b02 0x16dc3f6807e8113))) (q (q (w 0xfc03e85a1039e 0xfe04485a70b4a 0x15e42db80850395 0x1fb42eb407d8b4a) (w 0xd5c01f811b00fa 0xfe03c83510696 0x1e203ec0010049 0x10e409a40798022)) (q (w 0x2161ba818a80ff 0xb9203bc43300ed 0xd241aa40898a5a 0x24e13b85b8811f) (w 0x117204bc2830631 0xcc402640af8a3e 0x29628c80a4809b 0xfa060c5630229)))) (q (q (q (w 0x12a403640c38ae6 0x356110806c8197 0x1b2070c4a700d9 0x127c03640e5894a) (w 0x3e610a806c81eb 0x1b202ec05d00d9 0x6840ce406d82ea 0x44e0d08180820f)) (q (w 0x82202fc1a100bd 0x32c2a641158402 0x16842bb803e8197 0xfe0618803004e) (w 0x46e01f83d30b61 0x352090c0d5060d 0x92a091c20b07d6 0x30c08dc8030236))) (q (q (w 0x19e401387468187 0xbec3644125910a 0x4d621881668263 0xe604380390105) (w 0x6e2043c0a90209 0x3a4061413b80ba 0x21a074c4db0212 0xec061408781be)) (q (w 0x164061403b81d2 0x164030413f81d2 0x506020866880c3 0x9aa0a9c0a90185) (w 0xc7c0524107820e 0x5761928864814b 0x1e543f683d30efd 0x105c16b416187ce))))))) (q (q (q (q (q (q (w 0x10e403b847d0752 0xe5c0138795086e 0x1de0b086750e86 0xeaa084c0590211) (w 0x16241e78163878a 0xe5c20f82530492 0x14fc07683db0ee2 0x58433a80270f2a)) (q (w 0x58c21241678e86 0x16241cb86d90786 0x7640d682d682c7 0x1e541ed877102c6) (w 0x1d0c0b08675004e 0x1dc41cb813882c7 0x19d4013879507b6 0x47a09cc74302c2))) (q (q (w 0x1c9c04c82610546 0x13f428183ab0142 0xf0c2db806b04a6 0xe5c0b183530272) (w 0xf6c3b88589079e 0x58433a80270f2a 0x1624085406b8e86 0x9c3ca83db0ee2)) (q (w 0x1ac3a181610cea 0x78402981c880d7 0x3dc1db801f035e 0x7e0c6816d07b2) (w 0x1dc1dd81550285 0xb6c170801f0f1a 0x144c3c88089048a 0x140b3872d04f6)))) (q (q (q (w 0xb2c3c7848f01d6 0xf6c3b8839700d6 0x1d0c35680270f2a 0x11a00fc1610cea) (w 0x1dc03984c10f9a 0x166400c878d05ae 0x42400f85cf0b66 0x59c39686ad00fe)) (q (w 0xb2c3c780eb000a 0xf6c3b8839700d6 0x58433a80270f2a 0x1cc3e6401f8e86) (w 0x11e1cb80470252 0x11c21d837f0035 0x56400dc4c1057e 0x166400c878d05ae))) (q (q (w 0x18412285cf0b66 0x1e3c00f813705ce 0x1dc41cb806b0596 0x59c39686d907b6) (w 0x19d40138795000a 0x91200cc74302c2 0x6407f401f8102 0x58433a80270f2a)) (q (w 0x11e2bd80198e86 0x1e5a035c1b901d1 0x1484023879500de 0x95200cc01905f6) (w 0x19d2023c0b300da 0xe8200cc01902c2 0x18a036c3b3004e 0x1702031c1c7033e))))) (q (q (q (q (w 0xdcc08c406d80da 0x1c006807880df 0x1de2bc801880e7 0x2400780130185) (w 0x3e20884030013 0x14430b810d0c65 0x15ec0008101002a 0xaaa009c08b00ee)) (q (w 0x39408180c107be 0x3a039c55b00e6 0x408080130c2e 0xc841e5401380ee) (w 0x10341cb811708fa 0x4040098051039e 0xf6c43380770002 0x1e619080088027))) (q (q (w 0x2203fc431085a 0xc8422283870802 0x185c00440818892 0x4c04080768113) (w 0xf4403f81008117 0x4e045801300ee 0xc1748239020d 0xc1c01d80d5043e)) (q (w 0x4ec09f4003810e 0xa4c03c403b810e 0x10d400440778c2e 0x5c004407983ae) (w 0xf0200bc617080a 0x1dfa03fc0df014e 0x34061406d80da 0x19fa003c011000e)))) (q (q (q (w 0x3e40e3400d8282 0x1b603686748023 0x19a2043c235046d 0x6fa045c723000a) (w 0x1433b40998452 0x2d401f40a18e8a 0x29e00382c0807f 0x141426c82fd0011)) (q (w 0x46a059c4eb09c6 0x3061cb80a90596 0x23e109808f0bad 0x3ba06fc4970f3a) (w 0x14408b85d70716 0x14408b800881d3 0x130405940eb8266 0x8c04b40b385ea))) (q (q (w 0x16fc2e287b70b66 0xf62011c18d0a52 0x3de28e83b7051a 0x19f407fc3e30f29) (w 0x155405941018fda 0x117c06a82f501ca 0x10439b40b3800e 0x10c41d740418016)) (q (w 0x1c23a4107885a 0x43603b83fc8217 0x54a080c1010cfa 0xe5c1d5829100c2) (w 0x2ec0e041178ef6 0x35405980e50982 0x1fc400384728167 0x14fc21980f28177)))))) (q (q (q (q (q (w 0x46600381da81e7 0xd1a08dc0070599 0x1c22c411f800e 0xf6003803c8253) (w 0xbaa09bc007074d 0x1c1424139800e 0x5060038150827f 0xe720a1c007057d)) (q (w 0x1c05f4151800e 0x54e0038316817f 0x16a0aac007051d 0x1c1de405b800e) (w 0xa6003802882c3 0x6a001c0070005 0x7140da4007800e 0x7b40f780390106))) (q (q (w 0x4a418382f10272 0x41c075401b871e 0xa440604039881a 0x2d40ae408388da) (w 0x30613682a4816b 0x2cc0e0815102ad 0xe5c3a58061022e 0x1e72030c1010ef6)) (q (w 0x105c07b83a90646 0xeec04284e68167 0x2ac03787c3060a 0x2d40a184c102a2) (w 0x91422b879d000e 0x175c05386b505ce 0x564030812b0166 0xe5c3d187370e96)))) (q (q (q (w 0x1e543f881010ef6 0x1c1eb8794800f 0x13a4042835e800f 0x45c0e084d5066a) (w 0xf5c07a80d50ef6 0x1fc43a581010f2a 0x70404140618f2a 0x49c266406f872e)) (q (w 0x23412e85cd1002 0x1ad418d814b05ce 0x33c06388650846 0xcd4129815106be) (w 0x37c3ce852d00de 0xe5c0ac808f0596 0x8a434d81010ef6 0x4ac3f883d70a76))) (q (q (w 0x1e5439b800700c2 0x1e3a587950176 0xc1c0aa81150611 0x18630b801501aa) (w 0xb9c2b780c10d69 0x16fc3db8811048a 0x18400e8493015e 0x1dec34d82b90e6e)) (q (w 0x543d687a300ee 0x1be3a58101000e 0x3cc041c0670d69 0xc41a7408584ae) (w 0x5421980e7029a 0x15c421183e48063 0x120418684cf0012 0x96c12e8185018e))))) (q (q (q (q (w 0x14b401886b505ce 0x190c227849b0aa2 0x2942df879d0f6e 0x14ec030801d015e) (w 0x21439b806f0452 0x185c03b82b90ef6 0x1d2c00380150f5a 0x15f4003c69b0202)) (q (w 0x3a430b8526802b 0x543ca80070962 0x56041877a800f 0xc606b80d30539) (w 0x40428483d70ef5 0x5c3ca87f1000e 0x68a003c7ed000e 0x5e1528065029a))) (q (q (w 0x1e22030c0070199 0x1be0038065859e 0x6a03dc00700f5 0xe040ca401b8446) (w 0x19f400388828107 0x1be2bb806e810b 0x42408280a9007d 0x1e5201fc13b0966)) (q (w 0xfc1ca40298052 0xb1c003878901b6 0xc2402083070542 0x1843ca808501aa) (w 0xa41ca403f8e96 0x2140038789007e 0x12c2014c06f00c2 0x19c097403f8b22)))) (q (q (q (w 0x21401d877b0242 0x1eb40bc802904ae 0x20c3e0402980f6 0x88c1c784b5009e) (w 0x15c43ce865d099e 0x19240498099021e 0x174c05188010ab2 0x1f1430385cd0ba2)) (q (w 0x12dc35a80d905ce 0x14642a882b90846 0x10419087ad0102 0x1c3c487a70ece) (w 0x1843ca8029003a 0xfc3a5403b8d36 0xee03087950076 0xc8419583430bad))) (q (q (w 0xb4c01d80b1081e 0x1843ca8737000e 0x1c3c48395010a 0x86c26985708077) (w 0x17c42f485950c86 0xcc1d4831b068a 0xeac16d805f0136 0x1dec035800303b2)) (q (w 0xe14211806707e2 0x112c22286b5087a 0x1e9c3b385570656 0x95c0308795003a) (w 0x1c3c483310a56 0xa432e80530926 0xce3d1803b010a 0x1c3c480030729)))))))) (q (q (q (q (q (q (q (w 0x1722001c0850076 0x1dec04081950882 0x2fc35a81ef00ce 0xcc00182f10272) (w 0x15dc3a5811b0402 0x1eb428c82b90aa2 0x1e5400387890002 0x1a6c01d825700c2)) (q (w 0xc00d82ba8007 0x1843ca80070f12 0x118c0fe40038076 0x176409f81e903de) (w 0xcac22581d901a2 0x5408d806b0642 0x21401d82570aae 0xdf200ac0610f2a))) (q (q (w 0x133430180b909f2 0x16bc2d680c71002 0x139c10581230b2e 0x1e74171816d092e) (w 0x11041bf837906c6 0x20419081950846 0xa400e80070f12 0x21401d811b0a7a)) (q (w 0x541ca80610f2a 0x43d682b90a56 0x197402980070f12 0x43d681790052) (w 0x5e200ac0070f12 0x43d680150036 0x1e5400387890006 0xe34d803b00c2)))) (q (q (q (w 0x1d2a00ac40d0705 0xec001810b00de 0xc003807c8007 0x19fc013874c8037) (w 0x19c4013873e8053 0xde01b86728067 0x153201dc0250f15 0x8c04f403f81c2)) (q (w 0x1c3c287830e82 0x95c03a8003110a 0x1a94013865e8047 0x17e013827e809f) (w 0xea030c0cb0005 0x8c0e640678aee 0x19c0308003000e 0x8e1e980070006))) (q (q (w 0x19e17a85050555 0x2200dc01b0769 0xc840eb80790856 0x6e00d800280d7) (w 0xc2ba807d0051 0x15f4014c0070046 0x1d6035804e80df 0xb9c00f81dd1141)) (q (w 0x3640c6852f0852 0x7402f8075003f 0xcc4249806d0066 0x19ac06583cd078e) (w 0xc0928007006e 0x124c00f405f8046 0xd4035804f0662 0x9c09280370066))))) (q (q (q (q (w 0x1b400e800300be 0x18400380230052 0x1c0118037078e 0x19fa001c06f0036) (w 0xa003c00d0016 0x1fb436440038026 0x114c3ca8003000a 0xac00980030fda)) (q (w 0x254015400b8006 0x56a005c0030016 0xe43ca400d8026 0x12400680130d92) (w 0x19f402080fe8037 0x4c006801b0016 0x394033400d8fda 0x19200dc0030206))) (q (q (w 0xfd200fc00d0026 0x3400f803b0016 0xc16283f68017 0x7c006807c8047) (w 0x362bb800b8016 0x2a00fc0570ce5 0x4c33e400b8aea 0xa6009874a804f)) (q (w 0x14013400d801a 0x1e52006c003001a 0x4c3c4800b00ee 0x2e16e800d07a6) (w 0x36061805d00c5 0xc33980050e81 0x19f4002874a8057 0xd600181310026)))) (q (q (q (w 0xf7c02c8011023d 0x3940af82ab001a 0x360018103008a 0x46005811d0069) (w 0xd600581f30ef9 0xe600182c3010d 0xd41e387f50075 0x462ba80110946)) (q (w 0xb7401ac0130ef5 0xe1c039403b8016 0x3433a801b001e 0x932006c0030022) (w 0xc119401b8006 0x11600182348083 0xb62027c00305a9 0xc08f40598006))) (q (q (w 0xf6001803c80bb 0x91a02fc0030815 0xc0b940618006 0x196001836a80c7) (w 0xba033c00306dd 0xc0a0402f8006 0x1b6001817c80d7 0x16a010c0030041)) (q (w 0xc134405b8006 0x12e001804a80df 0x2da039c00302f5 0xc01640798006) (w 0x1ee00182c8805b 0x12040c00302c1 0xc03440058006 0x20e001809c80d3)))))) (q (q (q (q (q (w 0x1fa023c003008d 0xc050407f8006 0xe001808a810b 0x1e52006c00d00dd) (w 0xcec3f680878026 0x1bc008800b00c2 0x1fb41c780ee80c3 0x98419680708117)) (q (w 0x31c27b82ad0ed2 0x178c12c825b05fe 0x16b42d987b71022 0x197410780530362) (w 0x1ad424981490116 0x14400b80130d36 0x14c423782df010e 0x1fb409e8061031a))) (q (q (w 0x4401d83c700ae 0xa4006800500de 0xf1c00280570fda 0x124013400d8076) (w 0x2c00682ef0023 0x140098178801b 0x15dc00640178fda 0x14c16e81fa80a7)) (q (w 0x340058005002e 0x19f2008c011001b 0x4433983c905ba 0x462006c03b001a) (w 0x2c039802109ae 0x4400987a28023 0x130405e80230092 0xec2bb806f078e)))) (q (q (q (w 0x4c16e874b001a 0x22140134011800a 0x3600680110cf2 0x662008c03101c5) (w 0x3ec024800b0026 0x2c2214017801a 0xe0a013c0170043 0x15dc005858f00fa)) (q (w 0x1d02013c017004e 0xfc441403187a6 0x25c12086aa807f 0xbc1e981650102) (w 0x63444184a30a8e 0x2c018803f0506 0x3401380170042 0x9c1ee8392804f))) (q (q (w 0x3400b80210016 0x1240098736801b 0xb7439b4017801a 0x340058017018a) (w 0x5e06e87ac801b 0x1e22010c11104dd 0x1c401e40278502 0xbdc03f808302a6)) (q (w 0x14fc1d9804100ca 0xd2011c023001a 0x14fc43a402f8016 0x4b2018c00d005e) (w 0xbec00987ad0046 0xc602485770062 0xc400581470b1d 0xc600683110aee))))) (q (q (q (q (w 0xa201ac3c90cf9 0x19f2014c031000a 0x832014c0290932 0xc4002874b0046) (w 0x19f42b980068047 0xc401480230cd6 0x140fd4007803e 0xc400583b3006a)) (q (w 0xbc04880070076 0x21a003c00d0622 0x17c089400b8d92 0x3600380450072) (w 0x2e005804b0159 0x19a00fc57700dd 0x15f4031402381da 0x12c037400b8016))) (q (q (w 0x2e1f1800b0aea 0xa600383390f3d 0x65a005c00b0031 0x6600387810026) (w 0x1ac02d822d001d 0x14fc00580830046 0x641d980288047 0x1c2bb80848053)) (q (w 0x6600c802907a6 0x1a4004862f0185 0x2602880f1008e 0x106c014c0510111) (w 0x441a6402f809e 0x158c1c384b88023 0x3e4074805d001e 0x263f6800900ba)))) (q (q (q (w 0x42018c1330051 0x17742ef87b70042 0x74c17f816902de 0x3c403582ad03e2) (w 0xc42188135001e 0x197434d814f041e 0x1fb4045802f0f4e 0x3e16f852d0016)) (q (w 0x3a008c14d0051 0x8c35a8737092e 0x1bc00487ed0022 0x15dc18780190016) (w 0x3e009803702e2 0x4600287ed0e95 0x3c015801302e2 0x1ec0b58136801f))) (q (q (w 0x1fb4086402181aa 0x1e22011c00b001e 0x10fc00b8023004a 0x15dc012c0130016) (w 0xff403b800a8053 0x16400682f88057 0x1ec010806d02d6 0x3601180290e82)) (q (w 0x34010c081042d 0x4c3c487ef004a 0x26c00d400d8046 0x142c0d780fd02ca) (w 0x140c2e785d10b66 0x15240c6826700aa 0x3240a282e70196 0x1fbc39580270d56))))))) (q (q (q (w 0x1a4400780130f12 0x940108023001a 0x8c013848b0046 0x19f2006c0130032) (w 0x2c00e80130012 0x4433e4009803e 0x3401580090026 0x3400e80cb0086)) (q (w 0xb43de40098016 0x1e400a82890f86 0xecc005801f000e 0xe5433e80050e96) (w 0x5a002c0090026 0x15dc005843f0002 0x12000c0090026 0x22002c00907a6))) (q (q (w 0x32c002400787a6 0x640268074801b 0x4940c6800b0012 0xca005c00d000a) (w 0x4001800b078e 0x1fbc00380050012 0xa 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h36 h44 h63 h64 h80 h92 h120 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676425 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1167 85),Z2356,Z3715⟩,⟨(R Z400 u80 80),Z1401,Z2642,Z3941⟩,⟨(R (R Z612 u80 80) u92 92),Z1634,(R u121 Z2937 121),Z4027⟩,⟨Z932,(R u101 Z1999 101),(R u64 Z3283 64),Z4125⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1226 120),Z2380,Z3786⟩,⟨Z475,(R u85 Z1475 85),Z2682,Z3964⟩,⟨(R Z669 u69 69),Z1729,Z2999,Z4048⟩,⟨Z989,Z2112,Z3454,Z4149⟩⟩,⟨⟨(R u65 Z126 65),Z1310,Z2463,Z3879⟩,⟨Z507,Z1530,(R u120 Z2790 120),Z3985⟩,⟨(R Z772 u80 80),(R u36 Z1822 36),Z3052,Z4069⟩,⟨(R Z1037 u92 92),(R Z2221 u108 108),Z3564,(R Z1037 u92 92)⟩⟩,⟨⟨Z261,Z1366,Z2580,Z3920⟩,⟨Z542,(R u63 Z1566 63),(R (R u120 Z2906 120) u128 128),Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),Z3183,Z4090⟩,⟨(R u21 Z1085 21),(R u44 (R u36 Z2240 36) 44),Z3616,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1171 85),Z2362,Z3724⟩,⟨(R u1 Z408 1),Z1405,Z2647,Z3945⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u121 Z2941 121),Z4032⟩,⟨Z943,Z2046,Z3322,Z4130⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R u63 Z2401 63),Z3792⟩,⟨Z489,(R u85 Z1490 85),(R u120 Z2691 120),Z3970⟩,⟨Z694,(R Z1761 u100 100),(R u63 (R u57 Z3010 57) 63),Z4054⟩,⟨Z1007,(R (R Z2164 u108 108) u122 122),Z3465,Z4157⟩⟩,⟨⟨(R u65 Z130 65),Z1314,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3886⟩,⟨Z515,Z1538,(R u120 Z2794 120),Z3990⟩,⟨Z780,(R u101 Z1889 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4074⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2226 44),Z3570,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1388 u92 92),(R Z2591 u122 122),Z3924⟩,⟨Z546,(R u63 Z1573 63),(R (R u120 Z2910 120) u128 128),Z4012⟩,⟨Z896,(R u101 Z1937 101),(R (R Z3207 u122 122) u128 128),Z4098⟩,⟨(R u85 Z1107 85),Z2276,Z3652,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1206 u56 56),Z2369,Z3763⟩,⟨(R u65 Z443 65),Z1410,Z2656,Z3951⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),(R u57 Z2948 57),Z4037⟩,⟨Z969,Z2064,Z3333,Z4135⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2413,Z3854⟩,⟨Z498,Z1512,(R u37 (R u21 Z2719 21) 37),Z3974⟩,⟨Z716,(R u36 Z1773 36),(R u57 Z3014 57),Z4058⟩,⟨Z1014,(R (R Z2169 u108 108) u122 122),Z3510,Z1014⟩⟩,⟨⟨Z158,(R (R Z1338 u92 92) u122 122),Z2541,Z3902⟩,⟨Z522,Z1542,(R u63 Z2823 63),Z3996⟩,⟨Z791,(R u101 Z1894 101),(R u63 (R u57 Z3106 57) 63),Z4082⟩,⟨(R u85 Z1065 85),(R u44 (R u36 Z2231 36) 44),Z3578,(R u85 Z1065 85)⟩⟩,⟨⟨Z334,(R Z1392 u92 92),Z2615,Z3929⟩,⟨Z556,Z1585,(R u57 Z2923 57),Z4018⟩,⟨Z901,Z1958,(R u63 Z3237 63),Z4115⟩,⟨Z1129,(R u101 Z2313 101),Z3660,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1217 120),Z2374,Z3780⟩,⟨Z455,Z1414,(R u36 Z2667 36),Z3956⟩,⟨Z663,(R u101 (R u65 Z1703 65) 101),(R u57 Z2953 57),Z4042⟩,⟨Z983,(R u121 Z2096 121),Z3372,Z4141⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1274 121),Z2426,Z3873⟩,⟨Z502,Z1519,(R u101 (R u85 Z2746 85) 101),Z3981⟩,⟨Z735,Z1811,(R u121 Z3029 121),Z4063⟩,⟨Z1028,(R Z2217 u108 108),Z3521,Z1028⟩⟩,⟨⟨Z175,Z1362,Z2565,Z3910⟩,⟨Z531,Z1551,(R u120 Z2842 120),Z4000⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1901 101),(R Z3155 u127 127),Z4086⟩,⟨(R u85 Z1073 85),(R u44 Z2236 44),Z3593,(R u85 Z1073 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1397,Z2626,Z3933⟩,⟨Z564,(R Z1605 u127 127),(R u57 Z2928 57),Z4023⟩,⟨Z926,(R u101 Z1995 101),(R u64 (R u63 Z3270 63) 64),Z4119⟩,⟨(R u21 Z1144 21),Z2325,Z3708,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),Z2358,Z3716⟩,⟨(R Z403 u80 80),Z1402,Z2643,Z3942⟩,⟨(R (R Z613 u80 80) u108 108),(R (R (R Z1655 u80 80) u92 92) u128 128),(R u121 Z2938 121),Z4028⟩,⟨Z934,(R u101 Z2000 101),(R u64 (R Z3290 u56 56) 64),Z4126⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1228 120),Z2382,Z3787⟩,⟨Z476,(R u85 Z1481 85),(R u120 Z2684 120),Z3965⟩,⟨(R Z670 u69 69),Z1755,(R u63 (R u57 Z3000 57) 63),Z4050⟩,⟨Z994,Z2117,Z3456,Z4151⟩⟩,⟨⟨(R u65 Z127 65),Z1311,(R (R Z2482 u108 108) u128 128),Z3880⟩,⟨Z508,Z1532,(R u120 Z2791 120),Z3986⟩,⟨(R Z775 u80 80),(R u44 (R u36 Z1833 36) 44),(R u64 Z3070 64),Z4070⟩,⟨(R Z1039 u92 92),Z2222,Z3566,(R Z1039 u92 92)⟩⟩,⟨⟨Z262,Z1367,Z2583,Z3921⟩,⟨Z543,(R u63 Z1569 63),(R (R u120 Z2907 120) u128 128),Z4006⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),Z3204,Z4092⟩,⟨(R u85 Z1103 85),(R u44 (R u36 Z2241 36) 44),Z3617,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2366,Z3733⟩,⟨(R u65 Z434 65),Z1407,(R u36 Z2650 36),Z3947⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1659,(R u121 Z2943 121),Z4034⟩,⟨Z944,(R u120 Z2051 120),Z3325,Z4131⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R u63 Z2402 63),Z3830⟩,⟨Z495,(R u85 Z1493 85),(R Z2697 u100 100),Z3971⟩,⟨Z695,(R Z1762 u100 100),(R u63 (R u57 Z3011 57) 63),Z4055⟩,⟨Z1011,(R (R Z2166 u108 108) u122 122),Z3467,Z4159⟩⟩,⟨⟨Z141,Z1320,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3888⟩,⟨Z518,Z1539,Z2797,Z3991⟩,⟨Z781,(R u101 Z1890 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4076⟩,⟨(R u85 Z1060 85),(R u44 Z2227 44),Z3572,(R u85 Z1060 85)⟩⟩,⟨⟨Z305,(R Z1389 u92 92),(R Z2592 u122 122),Z3925⟩,⟨Z547,Z1580,(R (R u120 Z2911 120) u128 128),Z4013⟩,⟨Z897,(R u101 Z1938 101),(R (R Z3210 u122 122) u128 128),Z4099⟩,⟨(R u85 Z1109 85),Z2299,Z3654,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,Z2370,Z3775⟩,⟨(R u65 Z447 65),Z1411,(R u36 Z2657 36),Z3952⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),(R u57 Z2950 57),Z4039⟩,⟨Z970,(R u57 Z2070 57),Z3337,Z4136⟩⟩,⟨⟨Z88,(R u121 Z1265 121),Z2415,Z3861⟩,⟨Z499,Z1513,(R u101 (R u85 Z2736 85) 101),Z3976⟩,⟨(R Z720 u80 80),(R u36 Z1775 36),(R u57 Z3015 57),Z4059⟩,⟨Z1015,Z2170,Z3512,Z1015⟩⟩,⟨⟨(R u36 Z160 36),(R Z1339 u122 122),Z2562,Z3904⟩,⟨Z524,Z1544,(R u63 Z2824 63),Z3997⟩,⟨Z830,(R u101 Z1895 101),(R u63 (R u57 Z3118 57) 63),Z4083⟩,⟨(R u85 Z1066 85),(R u44 (R u36 Z2232 36) 44),Z3579,(R u85 Z1066 85)⟩⟩,⟨⟨Z336,Z1393,Z2616,Z3930⟩,⟨Z557,Z1587,(R u57 Z2924 57),Z4019⟩,⟨Z903,(R u101 Z1985 101),(R u64 (R u63 Z3265 63) 64),Z4116⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3665,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1219,Z2375,Z3782⟩,⟨Z459,Z1447,(R u120 Z2674 120),Z3958⟩,⟨(R Z665 u69 69),Z1712,(R u57 Z2954 57),Z4043⟩,⟨Z984,(R u121 Z2100 121),Z3394,Z4143⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1277 121),(R Z2432 u127 127),Z3874⟩,⟨Z503,Z1520,Z2753,Z3982⟩,⟨Z747,(R Z1813 u100 100),(R u121 Z3039 121),Z4065⟩,⟨Z1031,(R Z2218 u108 108),Z3524,Z1031⟩⟩,⟨⟨Z178,Z1363,Z2567,Z3913⟩,⟨Z532,Z1553,(R Z2858 u127 127),Z4001⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z3158,Z4087⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u44 (R u36 Z2237 36) 44),Z3595,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1398,Z2627,Z3935⟩,⟨Z565,Z1606,(R u57 Z2929 57),Z4024⟩,⟨Z927,(R u101 Z1996 101),(R u64 (R u63 Z3271 63) 64),Z4121⟩,⟨(R u85 Z1156 85),Z2329,Z3710,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1169 85),Z2359,Z3721⟩,⟨(R Z404 u80 80),Z1403,Z2644,Z3943⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z1656 u80 80) u128 128),(R u121 Z2939 121),Z4029⟩,⟨Z936,Z2011,Z3319,Z4127⟩⟩,⟨⟨(R u65 Z63 65),Z1229,Z2395,Z3789⟩,⟨Z478,(R u85 Z1487 85),(R u120 Z2686 120),Z3966⟩,⟨Z671,Z1758,(R u57 Z3002 57),Z4051⟩,⟨Z1000,Z2142,Z3460,Z4152⟩⟩,⟨⟨(R u65 Z128 65),Z1312,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3881⟩,⟨Z510,Z1533,(R u120 Z2792 120),Z3987⟩,⟨Z778,(R u36 Z1841 36),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4071⟩,⟨(R Z1040 u92 92),(R u44 Z2224 44),Z3568,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z270 u5 5),Z1384,(R Z2588 u122 122),Z3922⟩,⟨Z544,(R u63 Z1571 63),(R u120 Z2908 120),Z4008⟩,⟨Z883,(R u101 Z1935 101),(R (R Z3205 u122 122) u128 128),Z4094⟩,⟨(R u85 Z1104 85),(R u44 Z2242 44),Z3619,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1194,Z2367,Z3737⟩,⟨(R u65 Z437 65),Z1408,Z2651,Z3948⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z4035⟩,⟨Z945,Z2052,Z3327,Z4133⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2409,Z3833⟩,⟨Z496,Z1500,(R u37 (R u21 Z2710 21) 37),Z3972⟩,⟨Z696,Z1765,(R u63 (R u57 Z3012 57) 63),Z4056⟩,⟨Z1012,(R (R Z2167 u108 108) u122 122),Z3508,Z4165⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1336 u92 92) u122 122),(R u57 Z2490 57),Z3892⟩,⟨Z519,Z1540,Z2804,Z3992⟩,⟨Z783,(R u101 Z1891 101),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z4077⟩,⟨(R u85 Z1062 85),(R u44 (R u36 Z2228 36) 44),Z3574,(R u85 Z1062 85)⟩⟩,⟨⟨Z308,(R Z1390 u92 92),(R Z2593 u122 122),Z3926⟩,⟨Z548,Z1582,(R u57 Z2918 57),Z4014⟩,⟨Z898,(R u101 Z1939 101),(R u64 (R u63 Z3215 63) 64),Z4100⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3656,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1215 120),Z2371,Z3776⟩,⟨(R u65 Z449 65),Z1412,(R u36 Z2661 36),Z3953⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),(R u57 Z2951 57),Z4040⟩,⟨Z971,(R u57 Z2076 57),Z3339,Z4138⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1268 121),Z2417,Z3866⟩,⟨Z500,Z1517,(R u101 (R u85 Z2742 85) 101),Z3978⟩,⟨(R Z723 u80 80),Z1808,(R u121 Z3027 121),Z4060⟩,⟨Z1022,Z2196,Z3515,Z1022⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1340 u92 92) u122 122),Z2563,Z3907⟩,⟨Z528,Z1545,(R u120 Z2838 120),Z3998⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),(R u121 Z3137 121),Z4084⟩,⟨(R u85 Z1068 85),(R u44 Z2233 44),Z3589,(R u85 Z1068 85)⟩⟩,⟨⟨Z343,Z1395,Z2618,Z3931⟩,⟨Z558,Z1591,(R u57 Z2926 57),Z4020⟩,⟨Z923,(R u101 Z1986 101),(R u64 (R u63 Z3267 63) 64),Z4117⟩,⟨(R u21 Z1131 21),(R u101 Z2320 101),Z3668,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1222,Z2377,Z3783⟩,⟨Z466,(R u21 Z1449 21),(R u120 Z2678 120),Z3961⟩,⟨(R Z666 u69 69),(R u36 Z1724 36),(R u57 Z2955 57),Z4045⟩,⟨Z985,(R u121 Z2102 121),Z3437,Z4145⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R Z2434 u127 127),Z3875⟩,⟨Z505,Z1527,Z2770,Z3983⟩,⟨Z749,(R Z1814 u100 100),(R u121 Z3040 121),Z4066⟩,⟨Z1034,(R Z2219 u108 108),Z3545,Z1034⟩⟩,⟨⟨Z181,Z1364,Z2574,Z3915⟩,⟨Z539,Z1559,(R u120 Z2897 120),Z4002⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u64 Z3160 64),Z4088⟩,⟨Z1076,(R u44 (R u36 Z2238 36) 44),Z3614,Z1076⟩⟩,⟨⟨Z378,Z1399,Z2630,Z3937⟩,⟨Z586,(R u64 Z1610 64),(R u121 Z2935 121),Z4025⟩,⟨Z929,(R u101 Z1997 101),(R u64 (R u63 Z3274 63) 64),Z4122⟩,⟨(R u85 Z1157 85),Z2342,Z3712,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1170 85),Z2361,Z3722⟩,⟨(R Z405 u80 80),Z1404,Z2646,Z3944⟩,⟨(R (R Z615 u92 92) u108 108),(R (R (R Z1657 u80 80) u92 92) u128 128),(R u121 Z2940 121),Z4031⟩,⟨Z941,(R u120 Z2045 120),Z3321,Z4128⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R u63 Z2398 63),Z3791⟩,⟨Z488,(R u85 Z1488 85),Z2688,Z3967⟩,⟨Z677,(R Z1760 u100 100),(R u57 Z3003 57),Z4052⟩,⟨Z1006,Z2161,Z3463,Z4156⟩⟩,⟨⟨(R u65 Z129 65),Z1313,(R (R Z2485 u80 80) u128 128),Z3883⟩,⟨Z512,Z1537,(R u120 Z2793 120),Z3988⟩,⟨Z779,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4072⟩,⟨(R Z1041 u92 92),(R u44 (R u36 Z2225 36) 44),Z3569,(R Z1041 u92 92)⟩⟩,⟨⟨Z289,Z1386,(R Z2589 u122 122),Z3923⟩,⟨Z545,(R u63 Z1572 63),(R (R u120 Z2909 120) u128 128),Z4011⟩,⟨Z894,(R u101 Z1936 101),(R (R Z3206 u122 122) u128 128),Z4097⟩,⟨(R u85 Z1106 85),(R u44 (R u36 Z2243 36) 44),Z3620,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1199,Z2368,Z3756⟩,⟨(R u65 Z441 65),Z1409,(R u36 Z2655 36),Z3950⟩,⟨Z619,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z4036⟩,⟨Z968,(R u120 Z2057 120),Z3328,Z4134⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),Z2412,Z3835⟩,⟨Z497,Z1507,(R u37 (R u21 Z2716 21) 37),Z3973⟩,⟨Z697,(R u36 Z1771 36),(R u57 Z3013 57),Z4057⟩,⟨Z1013,(R Z2168 u122 122),Z3509,Z1013⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1337 u92 92) u122 122),(R u121 Z2516 121),Z3900⟩,⟨Z520,Z1541,Z2806,Z3995⟩,⟨Z785,(R u101 Z1892 101),Z3105,Z4081⟩,⟨(R u85 Z1064 85),(R u44 Z2230 44),Z3577,(R u85 Z1064 85)⟩⟩,⟨⟨Z309,(R Z1391 u92 92),Z2594,Z3927⟩,⟨Z554,Z1584,(R u57 Z2922 57),Z4017⟩,⟨Z899,(R u101 Z1941 101),(R u64 (R u63 Z3220 63) 64),Z4114⟩,⟨(R u85 Z1111 85),(R u101 Z2311 101),Z3658,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2372,Z3778⟩,⟨(R u65 Z450 65),Z1413,(R u36 Z2663 36),Z3955⟩,⟨Z660,(R u101 (R u65 Z1698 65) 101),(R u57 Z2952 57),Z4041⟩,⟨Z980,(R u121 Z2093 121),Z3341,Z4139⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1271 121),Z2421,Z3868⟩,⟨Z501,Z1518,(R u101 (R u85 Z2745 85) 101),Z3979⟩,⟨Z724,Z1809,(R u121 Z3028 121),Z4062⟩,⟨Z1027,Z2214,Z3517,Z1027⟩⟩,⟨⟨Z172,Z1341,Z2564,Z3908⟩,⟨Z529,Z1550,(R u120 Z2839 120),Z3999⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u121 Z3138 121),Z4085⟩,⟨(R u85 Z1069 85),(R u44 (R u36 Z2234 36) 44),Z3591,(R u85 Z1069 85)⟩⟩,⟨⟨Z344,Z1396,Z2619,Z3932⟩,⟨Z560,(R Z1603 u127 127),(R u57 Z2927 57),Z4021⟩,⟨Z924,(R u101 Z1987 101),(R u64 (R u63 Z3268 63) 64),Z4118⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),Z3707,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1223 120),Z2379,Z3784⟩,⟨Z471,Z1470,(R u120 Z2680 120),Z3963⟩,⟨(R Z668 u69 69),(R u36 Z1726 36),(R u57 Z2956 57),Z4047⟩,⟨Z988,(R u121 Z2106 121),Z3451,Z4146⟩⟩,⟨⟨(R u65 Z118 65),Z1309,Z2435,Z3876⟩,⟨Z506,Z1529,Z2771,Z3984⟩,⟨Z769,(R u44 (R u36 Z1820 36) 44),(R u121 Z3041 121),Z4068⟩,⟨(R Z1036 u92 92),(R Z2220 u108 108),Z3563,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z190 u100 100),Z1365,Z2579,Z3919⟩,⟨Z541,(R u63 Z1560 63),(R u120 Z2904 120),Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),(R u64 Z3173 64),Z4089⟩,⟨(R u21 Z1078 21),(R u44 Z2239 44),Z3615,(R u21 Z1078 21)⟩⟩,⟨⟨Z379,Z1400,Z2641,Z3938⟩,⟨Z593,Z1627,(R u121 Z2936 121),Z4026⟩,⟨Z930,(R u101 Z1998 101),(R u64 Z3276 64),Z4124⟩,⟨(R u85 Z1166 85),Z2348,Z3713,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
