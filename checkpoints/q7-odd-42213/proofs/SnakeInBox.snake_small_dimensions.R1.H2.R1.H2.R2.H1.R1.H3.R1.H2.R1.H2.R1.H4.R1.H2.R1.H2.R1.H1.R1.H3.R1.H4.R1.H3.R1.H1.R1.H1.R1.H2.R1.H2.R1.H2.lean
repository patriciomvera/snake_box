import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2506352 : Store4 := (node (node (node (node (node (lf 155655) (lf 1925307) (lf 1153045214564942032) (lf 3473789)) (node (lf 113810124955783) (lf 101167352037526) (lf 69826572574823) (lf 10603749406)) (node (lf 720660063086346376) (lf 56630151012359) (lf 14093884496544365527102) (lf 13087719478)) (node (lf 123705863938193) (lf 14899929238) (lf 3473719) (lf 15435915366))) (node (node (lf 9463472261) (lf 4228243495) (lf 108203214782563847118569510) (lf 123154966773776)) (node (lf 29138736029715) (lf 8389107757) (lf 62129856913457) (lf 12215148598)) (node (lf 102815008776339) (lf 1925327) (lf 3252619) (lf 15033172035)) (node (lf 95119098552453) (lf 14832853147) (lf 3293515) (lf 1015928))) (node (node (lf 11208351879) (lf 3288670225) (lf 66527500755017) (lf 10201137176)) (node (lf 30238247673863) (lf 8523341855) (lf 1007715) (lf 1015843)) (node (lf 34636696870935) (lf 7449862223) (lf 3490073) (lf 819272)) (node (lf 127005875364007) (lf 14832738461) (lf 3539301) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 3691405331) (lf 893035) (lf 10469531676)) (node (lf 100615985488019) (lf 1441185969645944864) (lf 8121147497) (lf 11275305000)) (node (lf 2214846481) (lf 62128917192721) (lf 3162411) (lf 139652339056726)) (node (lf 128104984289417) (lf 123710025162911) (lf 3539313) (lf 128104984289417)))) (node (node (node (lf 1204357) (lf 7315267629) (lf 1153045214430625952) (lf 3383707)) (node (lf 7674566190327676371080) (lf 12416630936) (lf 69826438291535) (lf 123155906297886)) (node (lf 828750302635262088) (lf 1035945575865442498) (lf 140754603065566) (lf 12214632502)) (node (lf 319523) (lf 8120885321) (lf 3277119) (lf 15436054630))) (node (node (lf 13221601413) (lf 91277957943850287122137102) (lf 131407143297191) (lf 9664659472)) (node (lf 29139004465157) (lf 68723570810909) (lf 13577312604388730732592) (lf 14362001443)) (node (lf 981886983952621714) (lf 6241787981) (lf 3350935) (lf 1925187)) (node (lf 1368103) (lf 68725987057755) (lf 3178845) (lf 1368103))) (node (node (lf 13356032135) (lf 132503030849681) (lf 62129454227529) (lf 126454038577176)) (node (lf 47832447049751) (lf 69823216607263) (lf 679987) (lf 100066832859176)) (node (lf 86441664369572614550765582) (lf 16040730831) (lf 3522847) (lf 16107044936)) (node (lf 8486285992611741450374) (lf 69825498701855) (lf 3457383) (lf 8486285992611741450374))) (node (node (lf 86321394720901) (lf 1387141674136010772) (lf 1958123) (lf 123155772080156)) (node (lf 118208171532423) (lf 680003) (lf 8389615675) (lf 1597492)) (node (lf 6509830173) (lf 123709085556881) (lf 3309867) (lf 15772418144)) (node (lf 8560118005452542083208) (lf 140202699612375) (lf 3375481) (lf 8560118005452542083208)))) (node (node (node (lf 1335431) (lf 12685025453) (lf 59930162274341) (lf 83572547584016)) (node (lf 7674638256168252833928) (lf 1548349) (lf 140203907735783) (lf 131951999451166)) (node (lf 50029859676187) (lf 4899528713) (lf 140203706269886) (lf 131953610063926)) (node (lf 1368227) (lf 6510157849) (lf 3473729) (lf 1925240))) (node (node (lf 1543626759) (lf 16040452239) (lf 130857387475110) (lf 86871619387416)) (node (lf 10537312403) (lf 4228341815) (lf 9445818464107210014896) (lf 1335396)) (node (lf 51131384602653) (lf 14027432133) (lf 3383707) (lf 983107)) (node (lf 56628540203047) (lf 12839366271999406604316) (lf 3318163) (lf 56628540203047))) (node (node (lf 40134925950983) (lf 132503030800529) (lf 57731139051561) (lf 10201530392)) (node (lf 100615582834835) (lf 105015642808479) (lf 8121147479) (lf 117659019165736)) (node (lf 122606218043535) (lf 13893165199) (lf 3162407) (lf 123159664394326)) (node (lf 10920940892388331929636) (lf 69825364418591) (lf 3309933) (lf 10920940892388331929636))) (node (node (lf 112710479093893) (lf 11437512784544503578646) (lf 68727060930605) (lf 131951865233436)) (node (lf 1253401) (lf 1613893) (lf 1711436586065690716) (lf 819252)) (node (lf 88521357631641) (lf 5839151123) (lf 3391797) (lf 139653010145376)) (node (lf 10994736881380318609442) (lf 140202699579551) (lf 3473785) (lf 10994736881380318609442)))) (node (node (node (lf 873787397950718084) (lf 15906218149) (lf 1892455) (lf 9664102416)) (node (lf 82814444134824463330082835) (lf 4094074925) (lf 9372022478413690945710) (lf 11275624488)) (node (lf 120407194837147) (lf 1679555) (lf 17248944352) (lf 589891)) (node (lf 55528894308389) (lf 6376104027) (lf 3162443) (lf 17047576702))) (node (node (lf 9597689991) (lf 7583703087) (lf 57731273498697) (lf 10200973336)) (node (lf 10537312389) (lf 4228309023) (lf 9445818463007429755056) (lf 16107044899)) (node (lf 8117414155484147122316) (lf 13758931085) (lf 3293461) (lf 17046683715)) (node (lf 88859811120685952352403462) (lf 14832853149) (lf 3375461) (lf 88859811120685952352403462))) (node (node (lf 84122371432583) (lf 3691421747) (lf 132506789404841) (lf 10940022812)) (node (lf 118208171548823) (lf 1144019321196232862) (lf 8523800631) (lf 11275165736)) (node (lf 1318945) (lf 1712209) (lf 3408169) (lf 15772336214)) (node (lf 101716705222823) (lf 140202833862875) (lf 3375473) (lf 101716705222823))) (node (node (lf 87420906365063) (lf 105015642742935) (lf 110016382146554406048989228) (lf 10940039198)) (node (lf 10330320810210796666888) (lf 1630279) (lf 2089087) (lf 983092)) (node (lf 123705863954585) (lf 1761367) (lf 3522869) (lf 16107044964)) (node (lf 1433763) (lf 53332690051105) (lf 3375485) (lf 1433763))))) (node (node (node (node (lf 286739) (lf 1053944579064430754) (lf 1013431976714698912) (lf 3506557)) (node (lf 927837190414786694) (lf 104465886920854) (lf 62129856897103) (lf 13087522846)) (node (lf 828750302635278484) (lf 127008023109831) (lf 14093884494345342271550) (lf 12214403126)) (node (lf 123705863905425) (lf 14430027926) (lf 3522871) (lf 15772467302))) (node (node (lf 10000343173) (lf 3154436111) (lf 131407277777095) (lf 9664495632)) (node (lf 29139004465171) (lf 8389107741) (lf 13577312605488510992464) (lf 1335363)) (node (lf 120407194820755) (lf 1794243) (lf 3260675) (lf 15033983072)) (node (lf 94569275629730) (lf 14967070875) (lf 3342667) (lf 17046683768))) (node (node (lf 13355835527) (lf 7583703081) (lf 66527500754985) (lf 117657945423896)) (node (lf 30238650327059) (lf 69823216705567) (lf 1007699) (lf 1335420)) (node (lf 86440483642843358226989070) (lf 7449731087) (lf 3293467) (lf 15435874376)) (node (lf 127005875298439) (lf 1826911) (lf 3359079) (lf 127005875298439))) (node (node (lf 92919001325701) (lf 1387141674136125476) (lf 909419) (lf 13087506460)) (node (lf 118208171532435) (lf 175926021586976) (lf 206716307161192) (lf 139649252048936)) (node (lf 6509830175) (lf 132506252353743) (lf 3195179) (lf 15033204832)) (node (lf 6789194545579406164104) (lf 140202833862863) (lf 3359091) (lf 6789194545579406164104)))) (node (node (node (lf 1335429) (lf 7315234853) (lf 6913040483) (lf 3408255)) (node (lf 7674638247921714299016) (lf 94905178124558541550665754) (lf 69826438291503) (lf 10604019742)) (node (lf 1269787) (lf 963883583311200390) (lf 140754603065534) (lf 126456051843126)) (node (lf 417827) (lf 5839069209) (lf 3375425) (lf 139653412798566))) (node (node (lf 11074183301) (lf 12819226791) (lf 130857454854342) (lf 9664692240)) (node (lf 10182728842672787832836) (lf 68723570745373) (lf 141303419314353) (lf 14362632278)) (node (lf 1286173) (lf 7315529805) (lf 3416479) (lf 1597547)) (node (lf 30239724216359) (lf 68725718605853) (lf 3277149) (lf 30239724216359))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 62129454227497) (lf 10201423896)) (node (lf 47832446984199) (lf 96114251522628260181950494) (lf 13651140118577370775602) (lf 11274838056)) (node (lf 122608365609119) (lf 14027448463) (lf 3178789) (lf 983112)) (node (lf 8486322024707295297670) (lf 69825364451415) (lf 3178861) (lf 8486322024707295297670))) (node (node (lf 95118293082253) (lf 1499191) (lf 1941613) (lf 10469802012)) (node (lf 118209782210711) (lf 811075) (lf 8523833435) (lf 589876)) (node (lf 2214797329) (lf 132505178579089) (lf 3326251) (lf 131956428636256)) (node (lf 8560118009301034123400) (lf 122610245099679) (lf 3408249) (lf 8560118009301034123400)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 13134568226422340206660) (lf 85771570872336)) (node (lf 1204243) (lf 4094124085) (lf 132507192058031) (lf 10604183582)) (node (lf 10404369013426366930962) (lf 5436416069) (lf 141304358904033) (lf 12214796342)) (node (lf 1351717) (lf 8120967193) (lf 3506497) (lf 1015915))) (node (node (lf 2617434119) (lf 1450033) (lf 1908841) (lf 10200834072)) (node (lf 86321931657349) (lf 4228341791) (lf 8892402629997261095088) (lf 15436374118)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 3358995) (lf 1597560)) (node (lf 56628540137479) (lf 105181121531399715726917660) (lf 3375457) (lf 56628540137479))) (node (node (lf 40133852209157) (lf 797232803100295312) (lf 66528037642313) (lf 10201563160)) (node (lf 118207768879251) (lf 140200551833775) (lf 8121147447) (lf 123156577386536)) (node (lf 8191075032088930599054) (lf 14966972559) (lf 3211559) (lf 14362116182)) (node (lf 10920940888539839889416) (lf 69825364353055) (lf 3211631) (lf 10920940888539839889416))) (node (node (lf 17043571204103) (lf 11437512780695877238806) (lf 68726792429645) (lf 10469965852)) (node (lf 18143619768341) (lf 55530505183301) (lf 1711436586065690684) (lf 876596)) (node (lf 88521357631633) (lf 12470404365078690807826) (lf 3424565) (lf 15435874404)) (node (lf 1433773) (lf 9371954918371161129118) (lf 3539321) (lf 1433773)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 108203214782563847118798918) (lf 100065222246416)) (node (lf 10134659219) (lf 4094074909) (lf 1974385) (lf 426019)) (node (lf 102814874558611) (lf 1794253) (lf 3162371) (lf 1597512)) (node (lf 55528894341157) (lf 6241869907) (lf 3195211) (lf 16107110512))) (node (node (lf 10134560903) (lf 3288703017) (lf 66528037642343) (lf 100065759117336)) (node (lf 1237015) (lf 8523341879) (lf 1007735) (lf 16107462768)) (node (lf 8117414157133615890572) (lf 1695823) (lf 3277079) (lf 17047249022)) (node (lf 127005338443943) (lf 15101305037) (lf 3391845) (lf 127005338443943))) (node (node (lf 92918464454791) (lf 3959857203) (lf 16108036326) (lf 92369446043676)) (node (lf 100615582834823) (lf 1441185969645944864) (lf 7986798679) (lf 15771959336)) (node (lf 18144022470673) (lf 53331750412361) (lf 3424553) (lf 131955757547606)) (node (lf 97318121824393) (lf 123710025195679) (lf 3408241) (lf 97318121824393))) (node (node (lf 113809185431687) (lf 855785096552431766) (lf 132507057627309) (lf 92369580261406)) (node (lf 88520954929301) (lf 56630151028807) (lf 14093884496544902529118) (lf 1015860)) (node (lf 123705863954577) (lf 122609976533143) (lf 3359031) (lf 983140)) (node (lf 1532079) (lf 6510338081) (lf 3391869) (lf 1532079))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 1153045214564941984) (lf 3539325)) (node (lf 927837191354310790) (lf 101717107875993) (lf 69826572574799) (lf 10603790366)) (node (lf 828746454143238280) (lf 118211393151111) (lf 141304358756543) (lf 117659958689846)) (node (lf 1008894837821505680) (lf 6510272585) (lf 3391803) (lf 131956831289446))) (node (node (lf 11074084997) (lf 7449468967) (lf 131407277777063) (lf 15771762704)) (node (lf 29139004497941) (lf 33538661785629) (lf 13577312605488510992432) (lf 589859)) (node (lf 981886983952629915) (lf 1053962173398220994) (lf 3293443) (lf 819267)) (node (lf 92370051022980) (lf 122060556427418) (lf 3277139) (lf 17046683772))) (node (node (lf 11208417415) (lf 7583703057) (lf 57731273269289) (lf 123155503644696)) (node (lf 47832446984211) (lf 69823216672815) (lf 1007667) (lf 17046683683)) (node (lf 86441664369572614550798358) (lf 14027448519) (lf 3490077) (lf 876616)) (node (lf 6715398561535624495238) (lf 69825498701911) (lf 3408231) (lf 6715398561535624495238))) (node (node (lf 92919001391241) (lf 1387141674136125460) (lf 1007723) (lf 10469572636)) (node (lf 118209782145171) (lf 175925887369248) (lf 8523849851) (lf 12214255668)) (node (lf 2214830105) (lf 123709085573265) (lf 3244331) (lf 126458870415456)) (node (lf 8560118009301034123428) (lf 123710025097375) (lf 3391859) (lf 8560118009301034123428)))) (node (node (node (lf 1597573) (lf 7315365933) (lf 59930162520101) (lf 3441023)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 110620845065368920025317422) (lf 10604077086)) (node (lf 17044376608787) (lf 1035941177349128326) (lf 140754602934462) (lf 12214689846)) (node (lf 811043) (lf 8120885273) (lf 3408193) (lf 16108052592))) (node (node (lf 13221798021) (lf 11745419407) (lf 130857454854310) (lf 139647641436176)) (node (lf 86321931657363) (lf 12685099180) (lf 132506789224625) (lf 15033172003)) (node (lf 51129237069845) (lf 6241755205) (lf 3514795) (lf 1925315)) (node (lf 30239321546759) (lf 68725987057693) (lf 3342685) (lf 30239321546759))) (node (node (lf 1122313) (lf 132503030833321) (lf 66527500738633) (lf 15771828248)) (node (lf 84023517438318590189256710) (lf 105015911309471) (lf 8523817079) (lf 13087604776)) (node (lf 105014032031895) (lf 14966972615) (lf 3227941) (lf 1015880)) (node (lf 1384489) (lf 69825364451359) (lf 3244397) (lf 1384489))) (node (node (lf 112710479126669) (lf 11437260579116744491030) (lf 68727060930661) (lf 10469859356)) (node (lf 118209782145159) (lf 1614019) (lf 8523833403) (lf 14362001460)) (node (lf 6509830169) (lf 132506252353681) (lf 3457327) (lf 15033368672)) (node (lf 385069) (lf 140202699612319) (lf 3424633) (lf 385069)))) (node (node (node (lf 1335443) (lf 12684992677) (lf 13134568226422340206628) (lf 86871082516496)) (node (lf 1543675923) (lf 8389107771) (lf 140203907735759) (lf 10604216350)) (node (lf 87421711769747) (lf 12175328519692063703106) (lf 17249059056) (lf 12214829110)) (node (lf 29140078370853) (lf 8120770585) (lf 3522881) (lf 1925244))) (node (node (lf 4764917767) (lf 3288719401) (lf 62129454243941) (lf 10939990040)) (node (lf 10537345173) (lf 8523341883) (lf 9445818464107209818288) (lf 1335403)) (node (lf 103914386186381) (lf 15906513101) (lf 3490067) (lf 1015875)) (node (lf 88858040197222780681601030) (lf 15101305051) (lf 3490145) (lf 88858040197222780681601030))) (node (node (lf 40134925950981) (lf 1080961229026328744) (lf 66528037642281) (lf 139648178307096)) (node (lf 87421443301511) (lf 140200551833759) (lf 8523800679) (lf 11275108392)) (node (lf 8191210140627843104918) (lf 16040714383) (lf 3227943) (lf 126458199326806)) (node (lf 10920940892388331929608) (lf 105784551419033653416149022) (lf 3285391) (lf 10920940892388331929608))) (node (node (lf 25840603766799) (lf 11437512784544503480342) (lf 68726792429613) (lf 10469998620)) (node (lf 2214797333) (lf 13758931077) (lf 1711436586065559612) (lf 1925172)) (node (lf 123705863954589) (lf 1810629) (lf 3473717) (lf 876644)) (node (lf 1532077) (lf 9371950412022486253726) (lf 3187075) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 108203214782563847118798886) (lf 9664266256)) (node (lf 84672462880915) (lf 8389107765) (lf 62129856946281) (lf 1335348)) (node (lf 120407060603027) (lf 1695939) (lf 3187075) (lf 14362001475)) (node (lf 55528894275589) (lf 6376087579) (lf 3244363) (lf 16107143280))) (node (node (lf 11208302727) (lf 3288702993) (lf 62129454243913) (lf 10201096216)) (node (lf 30238247673875) (lf 4228243487) (lf 974947) (lf 983075)) (node (lf 1302559) (lf 5436465223) (lf 3408153) (lf 14362001480)) (node (lf 100616656707719) (lf 15101304989) (lf 3424613) (lf 100616656707719))) (node (node (lf 92919001325703) (lf 3557187603) (lf 15638249640) (lf 10469408796)) (node (lf 118207768879239) (lf 175926021685296) (lf 7986798647) (lf 131952670539816)) (node (lf 2214846493) (lf 62128917192777) (lf 3457321) (lf 14362280022)) (node (lf 101716168335497) (lf 123710025162959) (lf 3457393) (lf 101716168335497))) (node (node (lf 96217938927759) (lf 104465954168998) (lf 130307833036972) (lf 10603626526)) (node (lf 84122774184073) (lf 56630687899719) (lf 14093884496544902529086) (lf 17046683700)) (node (lf 88521223381137) (lf 14899929286) (lf 3408183) (lf 1015908)) (node (lf 1925295) (lf 12986944728738600452128) (lf 3416479) (lf 1925295))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 1153045214564843680) (lf 3359103)) (node (lf 6493974569610265067656) (lf 12416630952) (lf 69826572574767) (lf 117658348077086)) (node (lf 828750302635278472) (lf 127008023044231) (lf 140203773386943) (lf 123157516910646)) (node (lf 303139) (lf 8120967255) (lf 3522875) (lf 15436021862))) (node (node (lf 13221568645) (lf 4228243471) (lf 128108608413863) (lf 131951059927056)) (node (lf 29138736029701) (lf 68723570810925) (lf 13577312605488242360368) (lf 1335368)) (node (lf 981886983818403986) (lf 1679437) (lf 3326211) (lf 1597540)) (node (lf 94569074278532) (lf 1810525) (lf 3178841) (lf 94569074278532))) (node (node (lf 13355901063) (lf 132503030849705) (lf 66528037642341) (lf 10201366552)) (node (lf 30238650327047) (lf 69823216672799) (lf 811059) (lf 17046986878)) (node (lf 86441664369572614550798350) (lf 14966989007) (lf 3359007) (lf 1925192)) (node (lf 8486322024707362447522) (lf 69825498701903) (lf 3424615) (lf 8486322024707362447522))) (node (node (lf 756683911430455428) (lf 1387137825643986964) (lf 1941739) (lf 117658213859356)) (node (lf 100615985488007) (lf 565315) (lf 8389615707) (lf 548916)) (node (lf 2214830097) (lf 132506252353741) (lf 3260715) (lf 15033262176)) (node (lf 8560081976655523119240) (lf 140202833862815) (lf 3252619) (lf 8560081976655523119240)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 59930430971941) (lf 3539327)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 110621361574202983892762670) (lf 15771877406)) (node (lf 32437673631771) (lf 1035945575395639430) (lf 1153061708313116862) (lf 15772074038)) (node (lf 1351843) (lf 8120967241) (lf 3440961) (lf 983147))) (node (node (lf 1105927) (lf 12819226767) (lf 127558852591782) (lf 85772107743256)) (node (lf 10268876947) (lf 1564735) (lf 9445818464107210014928) (lf 15033720928)) (node (lf 51129505521685) (lf 7315628109) (lf 3547567) (lf 16107724912)) (node (lf 56628540153895) (lf 68725718491165) (lf 3211615) (lf 56628540153895))) (node (node (lf 40133852209159) (lf 132503030833297) (lf 66527500738601) (lf 131951596797976)) (node (lf 87421443301523) (lf 140200551866551) (lf 8121147495) (lf 11274879016)) (node (lf 122608365592731) (lf 16040714439) (lf 3309861) (lf 17046683720)) (node (lf 26940786663461) (lf 69825364418639) (lf 3260781) (lf 26940786663461))) (node (node (lf 112711552868493) (lf 11437512784544503578662) (lf 68727060930637) (lf 15771861020)) (node (lf 6715326495144419672198) (lf 1630403) (lf 68727732019293) (lf 15033172020)) (node (lf 6509830161) (lf 1080978823360118928) (lf 3375413) (lf 15033401440)) (node (lf 368675) (lf 140202699579599) (lf 3449251) (lf 368675)))) (node (node (node (lf 1597587) (lf 11611185293) (lf 13134550210374361710628) (lf 92368640737296)) (node (lf 5570207763) (lf 68723570860085) (lf 8855513644349823500462) (lf 139648580960286)) (node (lf 102815008792731) (lf 1695949) (lf 17249059040) (lf 139650191573046)) (node (lf 29139809902597) (lf 1549291054145536024) (lf 3547567) (lf 17046683755))) (node (node (lf 4765048839) (lf 3288719377) (lf 66527500755045) (lf 92369177608216)) (node (lf 10268876933) (lf 4228309039) (lf 9445818464106941382832) (lf 1925283)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 3178773) (lf 1597564)) (node (lf 88859811084653856798556166) (lf 123709890977949) (lf 3514795) (lf 88859811084653856798556166))) (node (node (lf 40134926016521) (lf 1080961229026328720) (lf 66527500509225) (lf 86871887822876)) (node (lf 100615985504407) (lf 860289795624386718) (lf 8523800663) (lf 126455112319016)) (node (lf 8191210140627843072142) (lf 8781650092566125265038) (lf 3309863) (lf 14362173526)) (node (lf 10920940892388331913224) (lf 123710025195735) (lf 3342703) (lf 10920940892388331913224))) (node (node (lf 43432789811215) (lf 105015777091735) (lf 68726792233005) (lf 139648446742556)) (node (lf 2214797321) (lf 112163408068740) (lf 1711436585126035516) (lf 16107044916)) (node (lf 88521357598865) (lf 14765555860) (lf 3506485) (lf 1925220)) (node (lf 1925293) (lf 1843297) (lf 3219847) (lf 1925293)))) (node (node (node (lf 2483200005) (lf 7449485359) (lf 108203214755541699262988326) (lf 117657408552976)) (node (lf 1220629) (lf 4094009373) (lf 62129856946225) (lf 12214255651)) (node (lf 120409073885339) (lf 1794255) (lf 3227907) (lf 14362894422)) (node (lf 88255274378863047984037892) (lf 14967087323) (lf 3260747) (lf 139654083887216))) (node (node (lf 13355786375) (lf 7583703085) (lf 62129454243881) (lf 13087473688)) (node (lf 30238650343447) (lf 8523341871) (lf 974899) (lf 1335416)) (node (lf 52229017165851) (lf 7449747535) (lf 3424537) (lf 15033172040)) (node (lf 127005875314855) (lf 123709890863261) (lf 3457381) (lf 127005875314855))) (node (node (lf 84122371432581) (lf 3959873587) (lf 1925227) (lf 100066027552796)) (node (lf 118209782161559) (lf 175926021685280) (lf 7986667575) (lf 11275272232)) (node (lf 2214846489) (lf 62127843385361) (lf 3522857) (lf 14362312790)) (node (lf 128105521225897) (lf 140202833862871) (lf 3482023) (lf 128105521225897))) (node (node (lf 113810124972175) (lf 104465954168982) (lf 1957999) (lf 100066161770526)) (node (lf 101715631349911) (lf 56629748359175) (lf 14093884496544902398014) (lf 12214362166)) (node (lf 123705863938201) (lf 122060220711062) (lf 3424567) (lf 17046683748)) (node (lf 1532067) (lf 141302345474257) (lf 3441021) (lf 1532067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9e0ae82b905bd 0xb1c3d4c4e509fd 0x17f42dd47ab89b2 0x1eb61f7837c8b77) (w 0x1ebe20f84c704e5 0x1eaa2bdc6090af5 0x17f42fd47b18792 0x1ed624084fc8f67)) (q (w 0x4dc09d828d0251 0x13fc26282708f6f 0x18a412086de8f73 0x9c23ddc05900ba) (w 0x1efe06487bd84b2 0x181a3e0c0d90701 0x1f162fc87c38c12 0x135c1e884f509fe))) (q (q (w 0x35400c47c789ca 0x29413247c9819e 0x181c30485e88f97 0x1f3e2fe858c8f9b) (w 0x173a3e8c5f70b35 0x178c26545cf8baa 0x17bc2b945318a62 0x178e248850a8ae7)) (q (w 0x16d23e9c2d504f5 0x1f3c2b845b58b6e 0x1f5e1f083808fab 0x162a3ecc2bb09fd) (w 0x15ec2c547db8c12 0x89c111826e8fbb 0x89e29685448447 0xc542b485b10b41)))) (q (q (q (w 0xabc13f452d83e2 0x7c4294856a8a8b 0x15c42fe85ea8ad7 0x1f8626384168fbf) (w 0xb8a3f1c4d70f45 0xfc43e047e5855e 0x1f9e0b881008f83 0x15c23f4c0b50cb9)) (q (w 0x1ccc00c47eb8bfa 0xa1438647338d7e 0xa1438947ed8db2 0x1fc622386468fdf) (w 0xb3c10147f38c9e 0x181e3ed86068feb 0x5c434447db85c6 0x17bc2f647f782fe))) (q (q (w 0x138c3fdc58f0ff3 0x4023ffc2e30ffb 0xf841bf480182fe 0x170e30485c29007) (w 0x101a2b4c56903e1 0xe92402c17907ce 0x1a0c00c411d823a 0x37406986838cf2)) (q (w 0x1f24343480781b2 0x1f2640386ab0e3e 0x201e0c882810d41 0xb7a404c3030e79) (w 0x15cc2ff480b8fba 0x17fa406c2650ae7 0x15cc27a480f8bde 0x204e1d684f49023))))) (q (q (q (q (w 0x17e23e2c7c509e5 0x136427a826f0af6 0x9ba40ac4e50576 0x202c13748178576) (w 0x17ea405c4d90576 0x206616f87cf8f9e 0x206e2ad85ef0b1d 0xeb440ec81104c5)) (q (w 0x58c318481f8552 0xc543e885d29043 0xb8a412c48d1047 0x15fa413c1630582) (w 0x13fc137860d0bde 0x15942f3851e8aff 0x17bc2ad4829800a 0x14ac2fd84f48ab7))) (q (q (w 0x20b612c82629057 0x205a417c4c10829 0x131c137483189b2 0x20d612c826e9067) (w 0x14a4293483789b2 0x14a60cc81d08a4f 0x20da41cc4e509e1 0x11b438848378576)) (q (w 0x206427a483b8e12 0x20fe3ea82de907b 0x11ec192484184ca 0xbbc25b84b1068a) (w 0x12dc10984ae88f7 0x1efe26f87be8427 0x11f6257821308f9 0xb94421c7cf09e5)))) (q (q (q (w 0x11c42794845853a 0x212611982e4908f 0x12425c49f09e5 0x55228fc5210a3e) (w 0x11b43a44117822e 0x14bc2af45218e82 0x160e29785828abf 0x7c2297c52f0af1)) (q (w 0x15940f848299052 0x213626084128acb 0x13da2cec59d0629 0x177c2ee484f8f9e) (w 0x214608c83a48bbb 0x1a409d43ed87da 0x215626284fe90a7 0x146c0024817902e))) (q (q (w 0x1634172451b8a3a 0x15762ef855c8a3b 0x9b229fc5ef0a7d 0x9ca136c275097e) (w 0xaec41e427584b2 0xa74279485789ca 0x216e16a851090b3 0x21760cc845103a5)) (q (w 0x217e05d83c30701 0x124185c2ef0615 0x218e035808c90c3 0x994432c4c509e9) (w 0x14ac2b885fb10cf 0x15c6127808c8a57 0x2c42fdc1150139 0x21ae262826490d3)))))) (q (q (q (q (q (w 0x219e301857710cd 0x422436c05f0111 0xae441a486f82b2 0x20fe41f826290e3) (w 0x16ba439c2c109fd 0x21b22d7c3150fa2 0xa3415647d180d2 0x21b612282e0851b)) (q (w 0x13ca43ac24105c9 0xf84201480d901a 0x21e6178837690ef 0x21ee26083a70826) (w 0xb9243ec3450805 0x104a43fc2a302ca 0xf444394881897a 0x220e263841490e7))) (q (q (w 0x17bc2bc85bd04ce 0x15e630285ff0b2e 0xcd625b83350961 0x13ea116c22d0109) (w 0x44429644b18902 0x203c2de410f821e 0x12de1ee837c8223 0x12e2442c3d706f9)) (q (w 0x1432212c4b5084a 0x12414044b587ce 0x122c29644b9808e 0xf408348878912) (w 0x2226260841a807b 0x101a2dec5ef0b79 0x177c2e4488b8786 0x22361b184068b93)))) (q (q (q (w 0x223e1b183dd080d 0x22461eb83b70809 0x13ca03ac075021d 0x177c2df489388da) (w 0x41c01181028b7f 0x17b640785ec912b 0x203e22b84430e85 0x55a293c5270009)) (q (w 0xb043e3489780fa 0x1fd616987f48f8f 0xe0244cc58d05c1 0xabc13d489b87be) (w 0x1204252489d8352 0x228623f8510913f 0xb842cac5970b29 0xd7c25442e18c1e))) (q (q (w 0x9fe3fa827e9147 0x107a452c36d0121 0xbf626d82fd0816 0x1d2a453c4e509e9) (w 0x17bc2e3438b8716 0x139417088728b8f 0x1522170c4d70582 0x1f143d445498b2e)) (q (w 0x1f1627284fc8bdf 0x21ca3f1c4d10fc5 0xb043ed487389ca 0x11543a447db90e6) (w 0x104116445588ae 0x71e0c881c68083 0x125a116c4690931 0xbbc184449788d2))))) (q (q (q (q (w 0xc36177830c8613 0x71217bc2ed05ed 0x6440e541c58322 0x7260c881c88397) (w 0x692187c2ef061d 0x63c0d341a5831e 0x63e0c781a2834f 0x6d20d1c46108f1)) (q (w 0x6240dc41b58312 0x6de0c481b68373 0x123a1b9c2e906e5 0x118c246447988c6) (w 0x67e0c3819e891b 0xbf2247c17d0fa1 0x13543da42fd8872 0x126626684fe8873))) (q (q (w 0x21ca3e8c4d90fb1 0x7dc23d47d989ae 0x15fe26c857e88f7 0x221a3edc4d70fb5) (w 0x1494002487388c6 0x1629180048a4b 0x262291c5330131 0x15840f840998a6a)) (q (w 0x14d62b181f08a67 0x8a20f8c56703e1 0x161414542298ada 0xa2e2c3828a8ac3) (w 0xc522b1c5990629 0x167c18a45678b36 0x16162d083148adb 0xdca18ac5a30629)))) (q (q (q (w 0x179426543738b4a 0x151e30485468997 0x1582291c6090a45 0x17f426545618bfa) (w 0x8a62ef82288997 0x2622a0c5b70a81 0x165c14540998b6e 0x15462fa85508517)) (q (w 0x158a299c5f50a65 0x17dc29a45638bea 0x159e2fb85668a6b 0x15522a6c5e70a99) (w 0x175400245558bce 0x7c62ea81f0800b 0x14e22b6c5d50ad9 0x16c42a145398b62))) (q (q (w 0x14962d885248a87 0x622c2c5b10b09 0xc7400c45878e5a 0xbb61768018863b) (w 0x622cbc72b0031 0xc6400c42ef85de 0xc8e19180188633 0x622ccc6cd0031)) (q (w 0x1c6c00c459b8e4e 0x168639b80188b3f 0x622d1c73b0031 0x1c7c00c45a58e5e) (w 0x16de38080188b63 0x622eac63f0031 0x1ba400c45df8e46 0x6633180188bcb))))))) (q (q (q (q (q (q (w 0xc9200bc0170649 0x4c192400d801a 0xc9635b85868027 0x16622c3c6b50b2d) (w 0x1ac42cd45978d32 0x166e353859e8b33 0x168a2cfc6c30b41 0x1aec2d245a18d8e)) (q (w 0x169635585b08b47 0x17522d8c6a10b6d 0x1abc2ef45b78c6a 0x177e34e85e48bab) (w 0xb9200cc6590031 0x1f7416d45e58ffa 0x98a16dc2b90f7e 0x1ffa2f3c1990fc2))) (q (q (w 0xa7433a45f58582 0x113c3a045f78536 0x96c41445fd88ae 0x9940cb860984ba) (w 0x16ec2f3419784d2 0x5c399463f8fd6 0x19663c8800d0026 0x198e06d80d10e65)) (q (w 0x14bc2de888304c5 0x11b427986050bfe 0x9c234cc1990896 0x992350c2b90192) (w 0x1ade12c84e30fbe 0x179235dc7fb05bd 0x1aec27146cd8536 0x165a374c2c10d77)))) (q (q (q (w 0x228a380c0af016e 0x1c5a38dc24508da 0x1ffa38fc2c10572 0x1ff43d34723848a) (w 0x1c2422387108e4f 0x1d3c226877e8e57 0x1a2c22686848e5b 0x111c22987408e5f)) (q (w 0x1c2422687028e6f 0x1df4223879c8e77 0xa74151865c8f7f 0xf8c1b184008fbf) (w 0x1a1415c87028fc3 0x1bac22686f08ff7 0x1df4226874c8fff 0x97408685229053))) (q (q (w 0x13dc43d8892821b 0x11b42ed85bb0f66 0x1d40a445238e36 0x1d60a48077028a) (w 0x10b216dc29b05b5 0x16fc20a487b837e 0x1a6413184c10aea 0x131423681990896)) (q (w 0x112e14884158d32 0x1d2a34cc4ed0fa1 0x2f428f48838722 0x221e071809c817b) (w 0x9841384115822a 0x22a61f486589147 0x220a455c0eb0701 0x2ec1c048838726))))) (q (q (q (q (w 0x3400985a0915b 0xb0c27f48af8f32 0x2f606080bc9163 0x104a060c7c30f71) (w 0x13cc3c947b988da 0x224a459c46108ca 0xa417b48b589ca 0x13a427a48b78672)) (q (w 0x38c07487329173 0x87410f84fc9177 0x131e263841e917b 0x107a45fc2951171) (w 0x13ea01ac033006a 0xb7a460c46508c6 0x103429848c3856a 0x2134279440d89de))) (q (q (w 0xa5415982de89df 0x14442488518909b 0x3ac14148c58a1a 0xbe41e1837e918f) (w 0x232e15e82e29193 0x1422466c4ed09f9 0x17440d148cf892a 0x175c24648d18b0a)) (q (w 0x230e14a88c291a7 0x235611a823b0ad1 0x5c00680130b49 0x135424648d78eb2) (w 0xb2a46cc4ff0a02 0x206c0ea42cb8b12 0x165416f458985c6 0xa0c0d481d29037)))) (q (q (q (w 0xad427688d891b7 0x23662b3852d0ba6 0x140628184bb0a01 0x302281c2e30c0e) (w 0x1f0c27f40c18af6 0x446088841291bb 0x229a46fc2f906fd 0x124428448199032)) (q (w 0xeb4151883c91c3 0x210e42182de907b 0x22be3cc8017115d 0x205a471c4d909f9) (w 0xfc434248178f86 0x14fc07c48e58e9e 0x239e18383828a7f 0x23a62c5857b04e1))) (q (q (w 0xb92060c4d90181 0x213e1508471109e 0x13ea060c2bb0181 0x125423e48eb89ca) (w 0x92403e808c88fb 0x23b616b851080fb 0x104a465c2371195 0x9c2179c2f308e6)) (q (w 0xbda05fc0bf0572 0x6c41374413866e 0x9ca239c4dd056e 0xcf420d48ef8366) (w 0xcc432c433d867e 0xc040d9841e867f 0xd3c186430189ba 0x8bc04148f18846)))))) (q (q (q (q (q (w 0xc7c1ed815502a6 0x55623684ee8107 0xf74117c03f0619 0x1f5a479c3810706) (w 0xa740aa47d781b2 0x11b408884f682ab 0x37c1c04111853a 0x1394415860a91eb)) (q (w 0xeb415487a91057 0x23e602f810891ef 0x37c1c148fb8166 0xd861b084a891fb) (w 0xe0447fc34d0619 0xbec20d49018706 0x120428042fb8906 0x240e3d486e08907))) (q (q (w 0x2416081803b0211 0x1ee2258c4d50961 0x1fd428647b98816 0x24260768382920f) (w 0x242e38c838f0e61 0x13f2486c29d0829 0x182c2fc82dd1096 0xa7426585310b1a)) (q (w 0x139417582e904b2 0x22b438e484b8576 0x22b615c86a104e2 0x243e31e83950e31) (w 0x2446390838f0e31 0x1ce2489c44f082d 0x132c45684e507be 0x138c2f985eb0b06)))) (q (q (q (w 0x1c943408719089a 0x1b9c12c87d70e6a 0x132e26982eb05d2 0x1eda39ac3dd10f9) (w 0xe2438c407180e2 0x2444265871d10fb 0x66448944cb8dfe 0x138a173c2eb05ce)) (q (w 0x113438c46ff8bd6 0x132e265890e915b 0x1702487c365080d 0xd341c149118a5e) (w 0x244413149138702 0x245e1288090922b 0xb7a48cc3030f59 0x904171491b91d2))) (q (q (w 0x247e23f841a923b 0xe02490c4e50fa1 0xdfa491c37d008e 0x58c1714305860a) (w 0x1141c149258572 0x24a61ef8922924f 0x9c2495c1750809 0x992496c2590576)) (q (w 0xa6c132492f84b2 0x21f643e87309263 0x1002499c15f05bd 0x374182493587be) (w 0x24de15d82dc860b 0x143a49cc3d90749 0x12da1a4c3470692 0x136442543038606))))) (q (q (q (q (w 0x143e1508846896f 0x13da423c243094d 0xa74131484b853a 0x24f60e6845c9277) (w 0x1cc249fc16905bd 0xc341be44cb8996 0x250e15782829283 0x37c14081bf11e5)) (q (w 0x22b439249458996 0x37c44d48ad8e62 0x133438e8739128f 0x242c39084cb09a2) (w 0xa6c37449498e62 0x1c840ac817f0cc2 0x19864a487311216 0xa143308945020d))) (q (q (w 0x17ac2dd82e70d96 0x2524392873109c6 0x37c44d8739115a 0x242c39087d70d02) (w 0x21f438e42e78996 0x6fc14042e785ce 0xb9e17386e68cc3 0x1b32340c03f11f9)) (q (w 0xc6c1f946cb8482 0x1c9615185e48e3b 0x233a39cc3df0a11 0xa7416f487d87c6) (w 0xc5c1b1847c915b 0x10f417d447d8a26 0x5bc0b1861485f7 0x20860b68820919f)))) (q (q (q (w 0x3400980170b6d 0xa3c093490b8c9a 0x11042298784824f 0x251601181e28f0b) (w 0x54a304c60904c9 0xaa44094127824e 0xa9c27a481389ca 0x252e10584f69293)) (q (w 0x125e1188355092d 0x1fac153894b04c5 0x7ec156494b8f66 0x245420b41fb83e6) (w 0x24ea48ac451053a 0x1a920c3c1870316 0xe54352493b8712 0x57435d494d8c66))) (q (q (w 0x36c140494f8546 0x24ec35e4951837a 0x254e0ae82de9277 0x25561b68183011d) (w 0x1a924abc4530d49 0x255c35c4959889a 0x61e0c3869a8d73 0x21e24abc5f30a5e)) (q (w 0xd1c2044879813e 0x256e16082de868f 0x37c34f84d304e5 0x1aa40c581890176) (w 0x1af20c4c6bd1276 0xdb4203495d871e 0x2574352495f8306 0x173c4ac81a292bb)))))))) (q (q (q (q (q (q (q (w 0x14c4197839b06e6 0x139445384e309e6 0x634001818b099a 0xa7424d893b03de) (w 0x1fac2f5856f0d36 0x1af40c3852f0c0a 0x62431940038d82 0x1b1435283951136)) (q (w 0x15ec49d86a90006 0x1b0435e81870ade 0xdda001c95d0d5a 0x62609d8187916e) (w 0x1af400186b909c5 0x1a7c4a386c48007 0x24ec35484d3099a 0x255c001418b8d7a))) (q (q (w 0x257435686c10316 0x622001c6bd129a 0xb9c31e418b8522 0x7be28987e0831b) (w 0x1a82086c0a30219 0x57416d42e789be 0x173e224871a85b7 0x11f2319c1611195)) (q (w 0x134c35b447d8642 0x1a6e0b4883c8c7b 0x1c9a34fc4cd0dd1 0x13342fa46a189a6) (w 0x1a9611f884e8beb 0x105a354c3e30a11 0x1ade13386ad9222 0x87435cc8330839)))) (q (q (q (w 0xf7c4af46bd843e 0x37406985a08d83 0x1ba622786e28d8b 0x1c6e26684d30e2d) (w 0x1cdc3bc844d0e91 0x134426987048e4f 0x1c4c26f875c8fc3 0x20bc44947e18fc2)) (q (w 0xe1c1c7873c9067 0x213e1428660907b 0x129a1a3c3470809 0xb7245bc21b044a) (w 0x136412c88cb91d2 0xcc06648e98576 0xdfa066c27104de 0x138a137c03b007e))) (q (q (w 0x13343d587cd8f9a 0xf8407183809223 0xda41b2800c9277 0x43e001810e929b) (w 0x65a439c00310e5 0xc28d41978006 0x1600180048a37 0x147a293c0030a4d)) (q (w 0xc292451f8006 0x15a600185688a4b 0x15aa03ac00300e9 0xc2b2456b8006) (w 0x14ce00185328acb 0x7c229ac0030a69 0xc46c41f18006 0x14b6001852c91b3))))) (q (q (q (q (w 0x2f246ac00311a9 0xc30440bd8006 0x182616089328007 0x1e8242ac4bf10a9) (w 0x24ce1e482c10f52 0x255e05680b30e65 0x25662928557036d 0x24cc4aec38f0e99)) (q (w 0x24ce16083c90f52 0xc60a28031028d 0x1d2a0a2c39f07e5 0x14942b44385870a) (w 0x258e06f828092c3 0x1e1c3898651037e 0x66441f49658eba 0x1fbc4b249678dbe))) (q (q (w 0x25963bd896701e2 0x13644b288830ca1 0x24cc26b84d5099a 0x58c1e482c110aa) (w 0x8b611684b28793 0xf2426bc81b0c1d 0x153a1e4c1630582 0x6d240dc19f0a4a)) (q (w 0x129a0dac5650aaa 0x4c2ea455586ba 0x24ce3b48017001a 0x792133c19904cd) (w 0x1e2a0f2c1eb004a 0xec24b2c4cd099e 0x206a4b3c5630b52 0x206e1318265003e)))) (q (q (q (w 0x1e9a4b4c21f0919 0x25ae15c82710fba 0x10aa4b6c19903ad 0x25be234842d0092) (w 0x26e083809b0211 0x1ed24b8c1af1069 0xf3443947b589ca 0xc924b9c4fd0f52)) (q (w 0xc9604d810701ba 0x10824bac9231281 0x11c4296442191be 0x42405b832488e3) (w 0x237e0d781d4864b 0x1d1a4bbc0b70211 0x6a42164979872a 0xe3c3eb876892f7))) (q (q (w 0x11401e497d8e8e 0x1160ae85f4807b 0x1b041de87990cde 0x60c25584ad0812) (w 0x7f40fb825304aa 0xc92360c4330466 0x11640ef82570306 0x1f5c34786c103c2)) (q (w 0xe241c787590ed2 0x19340fe81f70e8e 0xe3c3b441df92f2 0xc841bc830a83c3) (w 0x34c057810484af 0x1e5422687248d83 0x1da40bf866f0eee 0xc943a38159071e)))))) (q (q (q (q (q (w 0x1c3c26982570eb2 0x8cc0ed81d9037e 0x25bc21689790c9a 0x95e23481df0856) (w 0x1e54192c7cd0f51 0x226c3cc84cd0582 0xf0c22b838f0ed2 0x37c47a87470d1e)) (q (w 0x1b6c0e2830b12fa 0x10b44b7842b04ae 0xc840fe846903be 0x1d1a0e2c9790c9a) (w 0x95e3ac81df8712 0x41a0e2c1c50f21 0x57c2fa432181be 0xf7c1f087990d1e))) (q (q (w 0x11a443d47258466 0x17a42c188168eef 0x94431248178be6 0x11cc296487b8f1a) (w 0x13ac195820d067a 0x129c46684c50982 0x10ec2408439113e 0x133c119872908be)) (q (w 0x170c2bd81c50f06 0x1e52106c2bb0f86 0xfc4288432b853a 0xf7c288433d8f32) (w 0xcf4347489f88d2 0x11a415782b90576 0x37c142827a867b 0xb74157833d0e1e)))) (q (q (q (w 0x11043a3496f8466 0x1a3c39288aa92ff 0x1c3c1c9815f0ed2 0xb744b7833d0c9a) (w 0x138c2f285f30b2a 0x133c119832b12fe 0x95c37a81c50f06 0x1c962348738867b)) (q (w 0x1e4239cc7d505b9 0xa74134433d867a 0x6bc263883092df 0x170c2f9858309aa) (w 0xb0424c44c78bd2 0x23d43eb83c30d1e 0x237c18884c69063 0x19343ac88310e1e))) (q (q (w 0x8cc3a383950712 0x1f0c2f9855f09ca 0x1da43ca84e30bd2 0x1e0c26a86db0886) (w 0xc463c8833d038a 0xc44263c38f0e8d 0x144c25743118f22 0x784233846906da)) (q (w 0x94c12a83110f32 0x1d1c0fe81f7067a 0x131c3c841e18f22 0x714255845a83ef) (w 0x1c9412b425383c2 0x1e440fb876904a6 0xf840fb876884a7 0x3dc17141f78702))))) (q (q (q (q (w 0x15ec2ae858b11be 0x3de0d7826d0b02 0xb8c106816b10f5 0x17c42ca85dd126e) (w 0x1b6c27185f30bd2 0x2ec06c864d01ee 0x784219823303ee 0xaec0e2878309aa)) (q (w 0x3de3c882530f32 0x1b6c1e181af102d 0x12ac2568251080e 0x5843b4878d0c4a) (w 0xb8c413820d02b2 0x17c42ca85dd126e 0x78411985f30bd2 0xaec0e2878309aa))) (q (q (w 0x138c3c882530f32 0x1e0c26a81e10866 0x1e441298799038a 0x7dc07b868e83ef) (w 0xf0c3d4879481ef 0x1e0c26a80eb0702 0x1f0c07b870f038a 0x7de12987990bd2)) (q (w 0x1934106c0df0505 0x7dc34782d902be 0x94c119820105c6 0x17cc2ca80f70e1e) (w 0x8bc08041f783fa 0x231c347422f8706 0x1e640fb82af0582 0x138c07b870f04a6)))) (q (q (q (w 0x1e0c26a81e10866 0x1e441298799038a 0x77e0ef879081ef 0x72a07bc0f70eb2) (w 0xf6083803d01be 0x1d1c1c489090eb1 0x7f40e481c70092 0x1bd20e5c0f7038a)) (q (w 0x5640bf866f0d9a 0xe3c3ac8769007a 0x8cc0fe84410712 0x19340e28783099e) (w 0x72c0ec81db12f2 0xb5a01ec74701ee 0x7f41ef889f11ea 0x242207bc7c10402))) (q (q (w 0x7160e481c70092 0x175a0e3c049124d 0x12418641c98ad6 0xf601e87908397) (w 0x13ca0ecc3e70a11 0x25440d41db89ca 0x9644b8826504e2 0x20dc28788930366)) (q (w 0x14bc2c184e5053a 0x1ed430587b30c1e 0x6a441b41e18576 0x11a43bb842d0e1e) (w 0x7f605a810283ef 0x782100c19904c5 0x10c18641e189aa 0xf1c24484fa84a7))))))) (q (q (q (q (q (q (w 0x95e1de887684ab 0x2352136c5330b95 0xe5432643118a4a 0x384434433d8f22) (w 0xcf619e874681c3 0x147a1e3c2b51199 0x13ca22dc565035a 0x12c2255c4e9052e)) (q (w 0x133419244ad89ca 0x12be12d8560864b 0x154a287c2390ad1 0xca4251455d8a6a) (w 0x17ac3d9846f09e2 0x6da194c5f10bba 0x222421c44f18aba 0x157601383768873))) (q (q (w 0xcf40ef88310eb1 0x138c27285e90f86 0x1e543c884cd0ed2 0xe6409789668ac3) (w 0x18f427e82df0682 0x158438782bb1242 0xa7427988a7065e 0x1ecc3e1879509ca)) (q (w 0x17cc2f585e90b2a 0x1334394845f09c6 0xcf222fc7910dea 0x1e640ef875901ee) (w 0x1d1a07bc76908be 0x117e07b879108ae 0x158607b897f0f21 0x1894195816112b5)))) (q (q (q (w 0x12cc4be836d0d1e 0x15ec229858b0f1a 0x77c3ac81f70e8e 0xcf401e846708d2) (w 0x1b6c2b087830ed2 0x1e4407b843308be 0x114c3c6403d8dea 0x1d6439285130e8e)) (q (w 0x3dc01e879903be 0x107201ec7910ed2 0x120425880f78982 0x7de065851e83bf) (w 0x20d2195c2b10ac9 0x4120e7c2dd039e 0x131c01e433d816e 0x1429d403d8f22))) (q (q (w 0x134c27140cd819a 0x119e0b7891c88bf 0xece2b685ab0765 0x9a2234c4e909e5) (w 0x1012263c2990336 0xa54234453b8a26 0x11a627688b0852b 0x14020ebc20903ad)) (q (w 0x1e402544ed890e 0xacc15e85648097 0x16ae0bc86568ac3 0xa960ca82a504d1) (w 0x149a298c25b0a61 0x31404c45d784ba 0x189606288a28133 0x1fd2101c03d0405))))) (q (q (q (q (w 0xf413f464d807a 0x3601e800c84ff 0x5a009c03d0025 0xf44834017807a) (w 0xf601e894c8cdf 0x211a347c2b70ad1 0x5c2cb46cd8902 0x49c0ab4597801a)) (q (w 0x98a040c0d50102 0x81c16e4127898a 0x15a236dc2631036 0x196a37ac2930532) (w 0x49c27a470f8546 0x60c1b68916824f 0x125e24b81568e4b 0x16ae3fb85ab0cd1))) (q (q (w 0x1ca60b881770c25 0x1ca432b817d0c29 0x1d6603281088e8f 0x1da605680b30ba9) (w 0xb3616882cd0405 0x14223bbc25905cd 0x144c4704509869e 0x1e3611987e48f07)) (q (w 0x1e4614c819b04c5 0x6da2cbc0130b2d 0x121c27e47958442 0x1e661058262890f) (w 0x1ed627e896905b9 0x45e16681170405 0x40a3f2c8bd05b9 0x1bda3fac0d702f2)))) (q (q (q (w 0x35439946f788da 0x124c21640cf819e 0x124e1db865881ab 0x1fde1b283690cb1) (w 0x1962413c36d0811 0x48c041483187ca 0x48e24088888107 0x1872423c5950bc1)) (q (w 0x11bc238486982d6 0x21de42382e288e3 0x1432249c3bf0925 0xf8c32c487b85ae) (w 0xafc3f2488987b2 0x227e25c82ee8fcb 0x1962136c26d0345 0xb4414148a386c6))) (q (q (w 0x22c61b3840885a3 0x24aa17ec5c505f9 0x46409b48bd87ce 0x23560d98960919b) (w 0x1a3a1b0c24506c1 0xa940cb468f8562 0x1e6a152c52f032f 0x1dfa46fc77b0892)) (q (w 0x111c3b146e98dd2 0x4c2cd49078ed6 0xe9248bc017001a 0x181c42a4927823e) (w 0x13ec15a88729257 0x6a442e44fb89fe 0x149437a4873809a 0x7060e082d08deb)))))) (q (q (q (q (q (w 0xb5406b849710b5 0x125e0ca826285a3 0x2102429c0b310a5 0xe8c094485b9256) (w 0x1fac42a82648253 0xb742c5858d0f86 0xaec39c82649257 0x164399493784b2)) (q (w 0x23ae26688ea929b 0x95a312c4df0c49 0x194392425782ea 0x24b626c892c8e4b) (w 0x2624b4c4dd12e1 0x135412a409984c2 0x20e007808284ab 0x20240bc4d9102d))) (q (q (w 0x11842384081801e 0x1af60d886bc88e3 0x1d20efc4d503bd 0x135427d407582b6) (w 0x2661b8809882b7 0x1af2040c31f0101 0xf6c418437189ba 0xb3444b811689f7)) (q (w 0x7260e48478822f 0x40223cc85b05bd 0x17f436746bd80be 0x20c422686d49063) (w 0x10dc3c546d58bfa 0x10dc3a148318efe 0x11043b9485b889a 0x24b23b9c85b0e82)))) (q (q (q (w 0x10ec3a1485b8176 0x67400148978e92 0x100a263c4c704d2 0xac1bb497186ca) (w 0x1a405c813a92f3 0xf9403f815692fb 0x82c10384a892ff 0x260e1c486409303)) (q (w 0xbda0f8c1f10595 0xb0423c42cb8662 0xe2e1c6838a930b 0x2fa4c3c11d002d) (w 0x9c04440bf84b2 0x2aa044c2f70052 0x146e0c6851b0a6e 0x14de14280d10cc1))) (q (q (w 0x1752330c0a30a49 0x9a24c4c0af016e 0x234a43cc63f10f2 0x1ce410048d38ad6) (w 0x262e12c82008e73 0x1cfa115c22b05ad 0xf64470498d8712 0x26461c4874e931f)) (q (w 0x225a4c1c38d1305 0x90416d47858f0a 0x26361c3898c912f 0x264e15f823505c5) (w 0x1a3a124c2490405 0x265617282df047e 0x8ee14f823b05c9 0x4c6098812f0c79))))) (q (q (q (q (w 0x7da14fc01f0a35 0xac429a40c5818a 0x265e226866a83ef 0x1c0a4ccc3890dd5) (w 0xe24367499b8712 0x267e0c18402933b 0xa0a4d0c3890e85 0xa6c4a940e781ce)) (q (w 0x149406288ee92a7 0x268e158868f0aca 0x26961e880c90181 0x10b24d3c3890e81) (w 0x1cfa430c42b10c2 0xb724d4c763089a 0x70c07349ab857e 0x1ac422686a681cf))) (q (q (w 0x26be04a851a935b 0x8021c2c3850ed9 0x5a414d82e50faa 0x147631f851c8fab) (w 0x98a4d8c1a91285 0x154c0ce85350526 0x32c3c881b712b2 0x14bc41a862504e2)) (q (w 0x210a065c2590b06 0xe543a249b3853a 0x1d141c78766936b 0x192c06f889b136f) (w 0x1d5c386878f136a 0x72c13d49b98f2e 0x16544a9866c9377 0x17b427149bd82fe)))) (q (q (q (w 0x192c4da878e8bdb 0x11842328858936b 0x161e3408586937f 0xe0415783c30a01) (w 0x161c08349c184f6 0x1d122c3c0df112a 0x18343fc84e308ae 0x13341c083c31182)) (q (w 0x1e3c06f87ed1183 0x37c46047ed8e1a 0x26f430748c18f1e 0x27042c3868d055e) (w 0x6fc29b87d704f6 0x13f229bc0df08c6 0x19b416089530c0e 0x11940bc817f0d1a))) (q (q (w 0x23cc083458788c6 0x133429b858701be 0x230436c89b70f1e 0x1c343f6878f0de6) (w 0x14de3ab89b9136a 0x161e0af82c11365 0x146a22dc1ab08b5 0x63428f859d0756)) (q (w 0x13f424f88588c0f 0x15bc29787c30c0a 0x139412c8265126e 0xf944b8466d89b2) (w 0x1b6612187d48d1b 0x29c22d80bd04e5 0x1a7a05ec2590142 0x59c365445b8536))))))))) (q (q (q (q (q (q (q (q (w 0x12602482828d97 0x243a386c4cd0ec1 0x1c07747d587ba 0x1fb61dc83ec81df) (w 0x125a347c68f1195 0x39404e4497854e 0x232e177837c9183 0x138a479c3c30649)) (q (w 0x1fe63fc85bd1102 0x13cc2dd84bb0dfd 0x1fe63fc85ff09de 0xf22440c8dd0b15) (w 0xa741e448dd8536 0x243e14e82dc8793 0x8b618b83310459 0xae42d087c10cf1))) (q (q (w 0xabc10685b10576 0x4400580150cf3 0x1f3427e49718322 0x1a723e6c4e5099a) (w 0x2ec2d8827104b2 0x541ef838111ea 0x16c24d9c0110016 0xf7c4d988f509a6)) (q (w 0x17cc2c1838f0d5e 0x54008800b0b36 0x1abc4a385b09367 0x26cc271838f09a6) (w 0x25c44d687cd0b42 0x166c0c8842d08fe 0x1b0c00a80110016 0xe2435546b38d66)))) (q (q (q (w 0x2c2cd86b30d57 0x1a72359c0150022 0x1aac2cd4971853a 0x26b600a80110016) (w 0xf344d9c32f12cd 0x229c27987a70f62 0x1ecc3e185b10f92 0x17a447a83810b2a)) (q (w 0xf0c1a085f30bd6 0x13943e6832509c6 0xde435a86a312e2 0x133400880150016) (w 0x23d447647b18d86 0x1f041c786af07be 0x7fc0fc87b10b42 0x19e400880150016))) (q (q (w 0x4400580150322 0xf562d783d48323 0x2c2cd81911359 0x1acc21980150022) (w 0x1b1c16087cc8323 0xdf41c183df0f92 0x10cc005838f0d5e 0x166c361837908fe)) (q (w 0x4447880150016 0x166c35586b30322 0x646008800b002a 0x16be1bb83a709ed) (w 0x2c00a83890b35 0xe0a33cc6bf0022 0x1aae06f88f511fe 0x104617884110b5d))))) (q (q (q (q (w 0xdcc00283010ad9 0x1a8c206839b012e 0x162e1840b0d6a 0x1f041ef851310f5) (w 0x142d188a70b42 0x67420887f902aa 0x16ec3d9882d05e6 0x17ac2f4809f0a5e)) (q (w 0x25c4271863d0be6 0x9641c786af0d86 0x7fc0fc86ab0b62 0x2c2d284cf0832) (w 0x10dc2058011002a 0x1a7435886a70322 0x18d4002c6bf0cf2 0x55624483d4812f))) (q (q (w 0x15520c8c3450619 0x1ecc42541f990ee 0xbce1de837683ff 0x2c180c3950b35) (w 0x1ccc04b8011002a 0x2e00880150016 0x1012008c3010e65 0xc061eb8015876a)) (q (w 0xb921b9c46d0ff1 0x200a1cdc24502d6 0x2c465440d81b2 0x138c2298916886f) (w 0x30626c80c10bd2 0x1f322aac3df1195 0x177a21dc43b0902 0x24843078583125a)))) (q (q (q (w 0xe0c05d80df0b62 0x1684341815f1216 0x10dc1e183df07c2 0xc7417783230b3e) (w 0xe0a21bc00b0632 0x242c3e4800b05de 0x10dc499816d02c6 0x2c18c831d0646)) (q (w 0x2c2aa416d86f2 0x2c17788fc886f 0x15541c985b68aab 0xc6418e84371266) (w 0x246a2aac00b0646 0x177c2b6c259053a 0x16c426983830176 0x2c0b682ef0aaa))) (q (q (w 0xc8c18e86590b3e 0x232a0b6c00b0632 0x155615c868307e2 0x37c2db8391122d) (w 0x10dc49982ef0706 0x2c1918319063a 0x10dc2aa85b0886f 0x3020b6c16d0016)) (q (w 0x2c18c831d0646 0x16c432c816d0b42 0xbbc1c180bb01be 0xc7418c80111216) (w 0x232c1e1800b0646 0xe2446b40c18016 0xc8c18c831d0182 0x3062cd87330016)))))) (q (q (q (q (q (w 0x2020b6c28512a1 0x248a040c3e502f2 0x5843ed431987ae 0x11c415584f2863b) (w 0xef445e42ab8ad6 0x1ecc09343238a26 0x1c5c12c86b6824f 0x1ecc4328200886f)) (q (w 0x5bc43a45558fd6 0x49e3f5812682df 0x16be120816105c9 0x25e2093c29d024d) (w 0xd2c0434679805a 0xfac1c0434b8122 0x1a7614e883e87d7 0x1a72351c243121d))) (q (q (w 0x1a9e38b871f04b2 0x2592358c9910ec1 0xe3c3a746b391ce 0xf041dc800c8d6b) (w 0x138c09385ea8d6f 0x1c6c1d386fd0f4a 0x195406f86c50cf2 0x1afe37481930726)) (q (w 0x19e41dd83b50019 0x1b1e1ca874e8d87 0x1b0c374c6c50caa 0x1ec635f87710606) (w 0x86425984150f3d 0xd141a7845d041e 0xdf437e818f0552 0x1e941de83dd0cee)))) (q (q (q (w 0x1dfc37486790d86 0x1dc222ec7b10dc6 0x71222ec45d0d7e 0x2434106879f084a) (w 0xccc0a582870a2e 0xe7c1a688af07e6 0x19e41c183810f4a 0x943718101020a)) (q (w 0x1952012c6fd0056 0x83c10c80250726 0xfdc0d2818f03e6 0x963d1845d0efe) (w 0x69436183dd0701 0x1e8c22e80250ee2 0xae1eb8380804b 0xb6435381bf0505))) (q (q (w 0x274092813b02b2 0x63e34b85a1061a 0x19540b6882d0e2d 0xaa42e0852f072a) (w 0x4e42058677082e 0x3c18381290f16 0x85c3a7872d031e 0xf840f981f5042a)) (q (w 0xe0437e81a7069a 0x1dfc0c983750706 0xac3d2802d05e2 0x3c35a8770801f) (w 0xa02007c02d0dd2 0x6a43638655050a 0x941c182f9083e 0x105c2dc85c312ca))))) (q (q (q (q (w 0xbc40c9878b0816 0x10da094c7a30efe 0x64c3c581290816 0x3c04f82f10efe) (w 0x4a637e87a3004a 0x1b1c2d080af0ca9 0x4a20b6c383060e 0x3c016816d1062)) (q (w 0xb437487a3004a 0x27c4b7400f8f46 0x17cc29781930dfa 0xb63d1872d09c6) (w 0xddc1d381270df9 0x64c27185eb005a 0x3e3d1800f0e5a 0x1e92016c3bb1161))) (q (q (w 0x1b14427400f801e 0xe541d386550cf2 0x98c297860509ea 0x1e940c986fd053a) (w 0x12fc25d871b12ca 0x1e8c012874f001e 0x2941548268801f 0x1e8c00786b0804b)) (q (w 0x49e157827c801f 0x4a609b828d0275 0x4de151816705c9 0xbca0b6c29d0f49) (w 0x294420418f816a 0x13f20d2c25902ca 0x1f0c30389210682 0x162c00f80a30066)))) (q (q (q (w 0x1a74420891b075e 0x964405885705be 0xaec0d284d909ca 0x58448e41a58546) (w 0x1f7c4158920834f 0xc6c1df8070838b 0x7ce118808480e3 0x209a107c2c11031)) (q (w 0x90418e42158306 0x37406985de842f 0x3a407188ca8433 0x171c35c40e38702) (w 0xc1c48440e98b06 0x183c074860c8463 0x17d2074c4d909fa 0xe3c375428d82c2))) (q (q (w 0x1bb2179c6ef05b3 0xe5437543759332 0xd540f9439f8c72 0x14c027851e83e7) (w 0x105e165837686ab 0x238a20fc7df0d41 0x91414644258576 0x170c3e18438886f)) (q (w 0x25f43ef44398902 0xbdc1bb445d8522 0x13342f688a68a3f 0xd601a88ee8b73) (w 0xa022e0c3170e39 0x107c32e45c781ca 0x17d637d83bd0bbf 0x19f437d818f0bbd))))))) (q (q (q (q (q (q (w 0xe0410c80d9004e 0x9e3ff88f50dca 0x3f610c80fd0ab9 0xc922aec0b70ab9) (w 0x19f437d860d8582 0x1ffc01383c307c2 0x19f42fa86e4804f 0x226c3e080df01fa)) (q (w 0x1bbc3ff80270dfa 0x1bc2013c6f905b2 0x117439284f30dee 0x42414383bd00d2) (w 0x2dc1c786ef0306 0x134c27185eb0f66 0x44a07ec6e50bbe 0x1cc0a48143073a))) (q (q (w 0xa842b485430a4a 0x18640b086330d76 0x9842ef812b01fa 0x152413884c504be) (w 0x1ff427185f30b06 0x6c37986e70572 0x2ec01386e509a6 0x36433e80df0432)) (q (w 0x1bac37d86f90ffe 0x1cc44d82f280e7 0xf0c49086fa81fb 0x138c2f487c30dca) (w 0x1ffc07e86fd099a 0x50e05a88008227 0x44e03981130701 0x1bf41e187ff0c19)))) (q (q (q (w 0x19743f487e68293 0xa8c1d685b88433 0x9c0a4867d0432 0x23d403986fb0ffe) (w 0x44e07e86fd0226 0x19743ef815d0d3d 0x1bbc3eb81430cfa 0x1cc01386fb0226)) (q (w 0x1be407e86fd0ffe 0x4844434027873e 0x3f61dc885080e7 0x77a089c3b91199) (w 0x100a0a4c483113a 0xaec23341df8302 0x16ec3d984ee8433 0x112425185db04bf))) (q (q (w 0x2cc038426188da 0x1c32038c17f0012 0xacc29942d98fc6 0x3042d142b3857a) (w 0x1d2c1c8876c8183 0xe5439e42f38ca2 0xe2c3ae83919306 0xe7e1c68652873b)) (q (w 0x195a224c3850eb9 0x584344445d82be 0xe243a644678c42 0xba417585308947) (w 0x12342e985670a6a 0x87c250832f0412 0x216445983410732 0x13f416e84e3114e))))) (q (q (q (q (w 0x16342f586050932 0x15bc3f5852f0f86 0xba614e84e5099a 0x127c1a083991049) (w 0xb7424c84fd043e 0x1f0c2f98595099a 0x216419788b30bd2 0x1ecc14e88a709ca)) (q (w 0xeec2cb421f8bd6 0xa743fc42eb876a 0x12661208136891b 0x13cc3da832f1045) (w 0xe6427284cd0b72 0x17cc2ca84e509ea 0x17a43e185eb0f66 0xc941a084cd09c6))) (q (q (w 0x1e54139449f8f9a 0x247c28844a184e2 0x82427944ef8982 0x1962150c2a105ba) (w 0xe12298c3b50776 0xf844554385931a 0xe76078839c8a67 0x25fa29ac17d10a5)) (q (w 0x12dc0f0454382f6 0x12de35982d883c3 0x45a2b3c46311a5 0xcdc116411782e6) (w 0x8b626a843882e7 0x8ba01ac4dd0069 0x137c065422f9226 0x10e626d89a28197)))) (q (q (q (w 0x136e3a684410f11 0x1e222d1c513131d 0x3406044438886 0xaac1d888388ba7) (w 0x16a418a84e508e2 0x144c40242ab8ac6 0xbbc47e85b088e3 0x139c1cc84f48ac7)) (q (w 0x16c615487ca8b53 0x177e06980dd0ba9 0x245a2fac2bb01d1 0x100a30cc3b50776) (w 0x5231cc36507ba 0xccc203401587b6 0x60c3ac4333880a 0x19e612c88408cbb))) (q (q (w 0xe0a33ec45112d9 0x170c3d746a7807e 0x1ac62f985e90b06 0x46608c83b70749) (w 0x73e2c18595039d 0x16221dbc4730871 0x34c44d44398482 0x4de12281368b13)) (q (w 0x9e37c802706e9 0x92217ac2f506ed 0xaec49f4249849e 0xdd60358570849f) (w 0x77a059c0b30d79 0x5843914571877a 0x94a359c4d30572 0xf8c446425386a2)))))) (q (q (q (q (q (w 0x1afe154892e8d73 0x7c06180c70a35 0xa1a362c91b0a37 0x1b1e080810300ca) (w 0x2ac31282b70655 0x67c2a7854d0a72 0x1fb401e40ab803e 0x121c468403d84ae)) (q (w 0x1ea427e83410a5a 0x14bc0e7882c8657 0x121e1f788a8839f 0xbd2091c1230961) (w 0x37447344b18776 0x2e405880c08a73 0x153e27285ee8163 0x8a208cc3db0231))) (q (q (w 0x88c24581b106e2 0x88446a4223858a 0x96426987bd04e6 0xb161f483808453) (w 0x39607680e50181 0x1d52076c5ed03b5 0x9a21b8c4d1099e 0x82e15381db0416)) (q (w 0x21621edc04702ad 0x13942c345ed898a 0x17be1b484088b0f 0xa7426484c31019) (w 0x13262f682648987 0x21e22f6c2c11255 0x1552372c1990fd6 0x1d7a373c6e5074e)))) (q (q (q (w 0x1ecc41946e9921a 0x229a375c46d0b76 0x57c4c245738ae6 0x1b6612c86d88ddb) (w 0xbd600686b705e9 0x32a35bc29d125d 0xfc407146ef8436 0x1bce06e80c08de3)) (q (w 0x72615d82b70391 0x1bde09b88470b9d 0x7b411a87390345 0xd042c288250ba2) (w 0x248427e8399065e 0x183c45388b309e6 0x136427281cf0c0a 0xa7412c826b0996))) (q (q (w 0x1bce37983808ba3 0x1bce37980d30701 0x11b412f84110dd5 0xaec2e8425f8f66) (w 0x174641788588823 0x1b82375c1630ad9 0x4c2e946f98e1e 0x6042f745d3802e)) (q (w 0x22443ea85d28bdf 0x77a2f7c1810bde 0x8940fc41df86d2 0xa4c42041f98436) (w 0x16fc30285d08527 0xa7413185750a5e 0x16fe15c856c8aeb 0x1746153879909e5))))) (q (q (q (q (w 0x125c49780bd0ac9 0x2f612c826b0996 0x14261be850912e9 0x694453812f04c9) (w 0x21122b2c2a304b2 0xaec2b646fb89ca 0x96415d88408dfb 0x10d621a87b88e1b)) (q (w 0xbaa387c38f0d9d 0x1c76203840907c6 0xbac2cb83d90809 0x165e016871d06c6) (w 0x240a38ec6d509c5 0x9c405d83810786 0x17a412c85830f86 0x1c7416380270be6))) (q (q (w 0x1c7626987d70cf6 0x19ec0bf841f0cb5 0x1b841be87d70e6a 0x1be4350472587ba) (w 0x1be42dc47598cb6 0x1d6433d87c10dc6 0x1b5439283a7077a 0x244437146f98dc2)) (q (w 0x19ec1be83c307be 0x1b8437c830d081a 0x23cc4ba47258daa 0x1be449486e3058e) (w 0x19ec36f86d50e4a 0x1c961f489748df3 0x1c9235ec1770d79 0x13144204725863e)))) (q (q (q (w 0x1e5614d869b02d2 0x2423ccc0b70961 0x3242df47af86d6 0x1ea41a083d48b7f) (w 0x9a227ec4e509fa 0xf042e947b1832a 0xb2415547b58772 0xf341e983d50586)) (q (w 0x193c3f983728557 0x97c2c642c98c8e 0x1f2623688428f73 0x1dea1d0c3a10249) (w 0x1ea430587b3116a 0x3de25d80f68f97 0x1b7c121887f0f41 0x1ecc26447d58f36))) (q (q (w 0xf7c1ce44c98fd6 0x3e408683548fb7 0x1d7444d80bb0e96 0x130c11f85610716) (w 0x163416f887f0a7a 0x11940b280a50992 0x13943d187310ade 0x181427b83ad0eda)) (q (w 0x131414d85b10a5e 0x1e6c28985e2821b 0x163416f82af021a 0x1db40b280a50992) (w 0x14bc30284f7075a 0x1e8c14d84c50b62 0x1f6c286410d89ca 0xbec3a5438b8a26)))))))) (q (q (q (q (q (q (q (w 0xe2c3cd823f0a5a 0xabc2e2810d0f0e 0x163416f887f043a 0x12ec0b280a50992) (w 0x13a427384c108ca 0x13943d18731075e 0x181427b83ad0eda 0x131414d85b10a5e)) (q (w 0xc3421481e4821b 0x24a41be88bb11e2 0xcec144839d1136 0x8fc0f8852d04d6) (w 0x1444289879b0faa 0x8cc15780f1096a 0x163416f887f043a 0x11940b280a50992))) (q (q (w 0x1cc41d784e909ce 0x1e8c086869307ce 0x13dc1d6876d09ca 0x13142d8852f0c0a) (w 0x3c41c8410d8536 0x1434289872683cb 0xe543a781e507be 0x43427183950e7e)) (q (w 0x59416f82af0bd6 0x12ec05284c90b1a 0x181427b83ad09ca 0xa6c26285b10a5e) (w 0x210c207869c821b 0xa7427282bb04b2 0x1a4c376865083cb 0x158c2db41f18f46)))) (q (q (q (w 0x17dc31e4289812e 0x138c29585ea85f7 0xe4627289728717 0x1f3419283ab02a9) (w 0xebc2dc41558b72 0x76a0aac2a302aa 0x65415381d10412 0x6b4063827283a3)) (q (w 0x6560ca81d6835b 0x75e12c829b1235 0x13d442c832f0345 0xccc46b41a3853a) (w 0x3a42e480f68413 0xaec41b84810b02 0x1e9c3ee887081d3 0x9ce0d785f481ef))) (q (q (w 0x27c05a86bf0ccd 0x130e1438108896b 0xa742fb83bd0edd 0xaa41d6852a898b) (w 0x5060a080f88a57 0x1b22024c0470091 0x1b8c44d80df0eb2 0x23d438e86c88ac3)) (q (w 0x15be370860d0786 0xf4c4b345618ac2 0x144c2cb4581879a 0x15840bf856f0dc6) (w 0x15843eb867a8ac3 0x1f5c37c86e08ac3 0x2dc2ae84c28adf 0x15bc18186f305d6))))) (q (q (q (q (w 0x1c7437144c384d6 0x130e2b084c307be 0x145417584170811 0x48c36b82310e02) (w 0x138c2f485c30f86 0x174c17c84cd0f32 0xf741eb83830dc6 0x23d406f83c307be)) (q (w 0x158436e84c30d92 0x1b244a386e28247 0x185c12286b3008a 0x48c0bf81830cb6) (w 0x1f5c33d85610dba 0x5ec20140458daa 0x1141ca86368247 0x267436840458d9e))) (q (q (w 0x1c3c3694045808a 0x75a022c6df008a 0x135a064c2b90192 0x6d20ebc7d90582) (w 0xafc2764037806e 0x221418c830c836b 0x9b41a083c685d7 0xf4c18a434191a2)) (q (w 0xcc3de43c7879a 0x240774033906a 0x3be1eb86588013 0x1ef42a982b703ed) (w 0x96400080950942 0x1fbc32e409589a6 0x90c12280450c52 0x137c0ae80c883ef)))) (q (q (q (w 0x18402d87328193 0x8cc1218087008a 0xc7c18d836e80b7 0xc7e226864080c3) (w 0x19020adc34102b5 0xe3c32243418882 0x96c14544a18c82 0x135e14e80268987)) (q (w 0x552276c4e509ea 0xfe44b3815d1306 0x135c35d80ed065e 0x1f3424484ed0732) (w 0xc9427185eb0f66 0xabc325818d0682 0x87c0134341899a 0x13b6266818d09c6))) (q (q (w 0x13b418fc31f0c8d 0x210a1a0c341055e 0x574276c6bb0976 0x25141bb42a38546) (w 0x64c44d827701ca 0x12fc26885750c86 0x18bc4108645077a 0x584308824b0546)) (q (w 0x18c4157829d09da 0xd0432a864d05aa 0x16b41d841938c6a 0x139c19682778ad6) (w 0x216442582950472 0x17ac2ca87b3121e 0x20840c984e30be6 0x11417881bf09da)))))) (q (q (q (q (q (w 0x9c14e84150592 0x18d432682050c96 0x191c23682a30936 0xd0432a82d50c62) (w 0x208413b4193855e 0x1aec11c84e7065a 0xa7448788591096 0x17cc2ca864b004e)) (q (w 0x191c23682950256 0x10d427185eb0f66 0x138c2f585bb0c8e 0x81416a82af099e) (w 0x18d41a086550c9a 0x18ba13bc1930c92 0x19242678277129e 0xb5431882af0326))) (q (q (w 0x64e3f883410caa 0xe404281f30d51 0x144c03588630122 0x8cc322861106da) (w 0xb740ac882102c2 0x138c2f985950d76 0x9de318894f0c5e 0xabc32484cf09ae)) (q (w 0xb5431a864d05a6 0x64c32783410caa 0x15c21c42a3863e 0xcb60d481bf008a) (w 0xec628983df11c1 0x190c320838f0c8a 0x9c14e827709a2 0x64c327831f0546)))) (q (q (q (w 0x195416a82d30c9a 0x9de15786350682 0x24c2151c2bb043d 0x1b9a169c259014a) (w 0x1dc0a342d588a2 0x265c332407787a6 0x34c06e87328683 0x17602e804481bb)) (q (w 0xf0c1e288f50eb9 0x10d61c78702878b 0x25620f4c1e90089 0x1bbc41a421b8436) (w 0x1e3419a44398b06 0x7c4d743358a16 0x10f4229878689af 0x13b63e184fc887b))) (q (q (w 0x13f60b2815d0c61 0x117627e845d0c5d 0x13f60b481630cad 0x1942233c8cf08cd) (w 0x19422a9c69302be 0x1cfa2b0c67302ca 0x108c288456f872a 0x2ce0be80b28b2f)) (q (w 0x24d204bc395012d 0x25c39945ad8a26 0x1ef204bc59b05da 0x2e417a42ed89a6) (w 0x77e1df81de85eb 0x9d20bdc17b0d19 0x134c019427589a6 0x9b6230826c8067))))) (q (q (q (q (w 0x3b22d8c4dd0d61 0x4ac20f40ed899a 0x72623181c8883f 0x132222dc15d08b5) (w 0xa7433644c9853a 0x13be25d84ee8b77 0x16fa2e2c4e50fc9 0x8840fc44df89be)) (q (w 0x88626a822283f3 0x9fa111c2590d1d 0x11213fc26b100e 0x934022424b8496) (w 0x6860d08044849b 0x11222cc4590089 0x91c022425184a2 0x1960328044848f))) (q (q (w 0x112031c0630089 0x6ec0224285850a 0x6fe0df80448377 0x1120eec1dd0089) (w 0x78c02241bd837a 0x7ae0f5804483c7 0x19a022c1e70089 0x7341434067839a)) (q (w 0x79e26a8390839b 0x76a143c4610655 0xbb2195c2a7032a 0xa7437343918572) (w 0x1a0a2dfc4e30bd6 0x167c2b1840d083e 0xe242d2456385de 0x642cc844d0ac6)))) (q (q (q (w 0x166c1c785d5031e 0xc42002c005012e 0x14399401980a2 0x2c177842a800b) (w 0x25e2d080c10922 0x4600280110b6d 0x25e0608459012d 0x1a412881811149)) (q (w 0xbbe21784da8183 0x70e0de81c30885 0x1d7c1408285073d 0xbbc22b8307008e) (w 0x11e0e1874d09b6 0xa140e1c3950ca5 0x37c0e143118502 0x171c00843118622))) (q (q (w 0xc2a1cfc28500c6 0x115c216834f0622 0xbbe3a684db05de 0xbba185c28512c5) (w 0x12ca023c1bf008e 0x9443d742ef86d6 0x93412382028623 0x217400c8528848f)) (q (w 0x1f74492401988a2 0x110e15c824312d2 0x7c63d0829d03e1 0x9c2077c3dd01dd) (w 0x4226dc2bb09b2 0x3600b8013001a 0x5e04880390119 0x26c08380db0021))))))) (q (q (q (q (q (q (w 0x24605680108073 0x26e1da83bb1215 0xb1c176885f1221 0x2321ddc7070ede) (w 0x14dc155408d810a 0x10ec2568329058e 0x1f0c2f587b30902 0x139426684e30bd2)) (q (w 0xe0c48989ba8557 0x10ee03281068653 0x41c08186810121 0x241c1b9409181be) (w 0x16fa1b9c7630ed6 0x1acc310444f889e 0x46e08d809c895b 0x8aa294c5b109c5))) (q (q (w 0xfa406f88c5124e 0x1f0439283b9058a 0x133c22085288457 0xbe405d87650e0e) (w 0x1eb4489891911ea 0x6a4115893307de 0x15b4013422b8e7e 0x133c28882af08ce)) (q (w 0x177c3b28707091e 0x23d41a283510176 0x1eb448984951232 0x1d443b787c107de) (w 0x134c22743b98c8a 0x10b43b1870708b2 0xb14248802701be 0x8ac1dc89330e4a)))) (q (q (q (w 0x8ae32287510ede 0x9c1dcc44f0edd 0x12f448a44678ec6 0x1cfc0cc8467097e) (w 0xbc43b180270ede 0x119e05a83c106ee 0x1c1c24ac1bf0615 0x14a626784d30eca)) (q (w 0x116408d82470965 0x13e42488539012e 0xa7415c86ba812f 0x8bc18581590e0e) (w 0x119c29480970396 0x104c1658383089a 0x9c1bb85df0ec6 0xc5c18d83c105ea))) (q (q (w 0x2d439f86af0456 0x1d443b787c10d12 0xa741b9411b8c8a 0x8ae013837705e2) (w 0xdce3b780b50782 0x2d448c87b50455 0x26343a8811b0ede 0x12b2115c56f0c8a)) (q (w 0xd442ef8707091e 0x1eb448988f5068a 0x8ac392893307de 0x1dac22987c10d12) (w 0x1d4439f811b06e6 0x46e2b78645131a 0x1a8a115c2b90cf1 0xd1615c88710fba))))) (q (q (q (q (w 0x16742c280c50445 0x13d427b84e708de 0x46c3b640c5853a 0x88e1c287508237) (w 0x1db426783b90ec5 0x188411982ee86a3 0x124424c82e508d6 0x12fc3b5858d0aea)) (q (w 0x113c48681990dce 0x37c16289330ec6 0xa6c3b7841f0e0e 0x1a24334815d1232) (w 0x115c1a887650f82 0x46c3b683850ea2 0x133c22742c58e7e 0xbbe3b787630eca))) (q (q (w 0x66422784bf0d39 0x109c1068763055e 0x107c38380df0706 0x19a43b782ef02ba) (w 0x1a2416284330236 0x26343a842c58f82 0xca2162c2c505df 0xb143b6432981be)) (q (w 0x21ac01342c5804e 0x1ecc12f8893013e 0x1a243e0822286a3 0x40c032818486e7) (w 0x18c19e4385820a 0x22e1b5808a867b 0xcf41c280af113d 0x1abc14280df0706)))) (q (q (q (w 0x1a842268762870b 0xe1438380270536 0x1cfc3b6898d0ea2 0x19a41b9813d058a) (w 0x97c2f5411b8236 0xb1631e84e3013e 0x191439f83950ed9 0x108208dc11b06e7)) (q (w 0x5244e083c30352 0x52624085c30f86 0x55e1bf825302ad 0x5f416081a70c41) (w 0x46c3b886690b56 0x1dc426683b886ff 0xcf444f43858236 0xe0c1c282850d82))) (q (q (w 0x1abc4c6875101be 0x1aea19ec0270ec6 0xee60ac85ab0536 0x8b2209c9310cd1) (w 0x8b63e184831192 0x9a210c92d004d 0x13c21c2c763070a 0x1aec0198299044a)) (q (w 0x9c40b85010d32 0xe0408083c302b2 0x17cc2c182bb099a 0x1082112c5e90f86) (w 0x26241c282250176 0x17cc2c187670832 0xcf438389a909c6 0x1c08d8771099a)))))) (q (q (q (q (q (w 0x27c3b48412844b 0x104e06186f48533 0x4040ac83b90d76 0xcc11080bb0532) (w 0x1d9c3908259125a 0x14bc2c185f10576 0x138c2f485c30be6 0x1dc4266833d0e0e)) (q (w 0x8943b280270236 0x8864d480070036 0x17cc2c183bb0d11 0x133419e89a909c6) (w 0x1dba112c11b0ee2 0xee4080809f0d6e 0x14bc15d8225027a 0x13344d484e30be6))) (q (q (w 0x8842ef811b0ee2 0xbbc013833d0e0e 0xe64bb80388443 0xc2c47e834d0395) (w 0x8843b6422591ea 0xec353422186e6 0xa660df839e8077 0x191411086ab070a)) (q (w 0x7f2177c73f072a 0xa6c05d866906fe 0x16542c181cf05da 0x13340e684e30be6) (w 0x1c1c15d83950c8a 0x115c08d877105de 0xc2e013873f0eda 0x1dbc1e1844d0649)))) (q (q (q (w 0x18c2ef83810ec6 0xbbc38382bb0616 0x1dc439f83950c8a 0xbbe3b682210236) (w 0x1742fe83250edd 0xaec3b6826f0786 0x88401f89090e0e 0x88608d877105de)) (q (w 0x1db4110856f0c89 0x1b6a111c2230443 0xb7431284730872 0xadc12c81cf0066) (w 0x14bc2c1859509a2 0x6fc22c81ea85df 0x9b6197826c83d7 0xafe15f848b0f89))) (q (q (w 0x3a621f81af01d1 0x35622c81bb01a9 0x6ee1ef89291281 0xc04185c02d0019) (w 0x18c0084301911e 0x15342e6433d80ba 0x26fc3c9434d833e 0xc86142832086e7)) (q (w 0x174a168c3e705a1 0x5c047806d00f6 0xda41b285d280f7 0x5d430a407b80f6) (w 0x5e4168437f8302 0xd361a681a285a3 0xbfc06381b30b61 0x133c269870a85ff))))) (q (q (q (q (w 0x10bc18381f2870b 0x7aa020c041085a 0x344167833d048e 0x6fc142828104fa) (w 0x12440df842c83d7 0x14944ca41f388b2 0x144c24881d8848f 0xbb420981ce83b3)) (q (w 0x6b443882b90356 0x6ae26982590b06 0x73432f88fb0c35 0xb3e3eb867e835b) (w 0xe2a183c0d90d79 0xf7c286438b899e 0xec440743b98a26 0x104e12c84968777))) (q (q (w 0x2072210c2971171 0xa7405e442f853a 0xadc158852f0b06 0x73e14e81ce817b) (w 0x1a44338829b0d41 0x2ec15782ec856f 0xca221cc50d0702 0xe4434a4329850a)) (q (w 0xd4438443918e2a 0xabc288443f8e22 0x2ec14e843f05da 0x10fe1be834f1136) (w 0x114e32987c10721 0x10fe44d80bb087e 0x15c405c825f0c45 0x94c1ed830c88cf)))) (q (q (q (w 0x160c28c843884a7 0x133c38184e30be6 0xe3c32087430d56 0x248c3c283f70726) (w 0x160c297843e87b7 0x10e627185f30bd6 0x28407a81b3048d 0xa7435b85b1014e)) (q (w 0x1d3438185950a5e 0x17cc3a487430e8a 0x2ec21c84e3072a 0xc343c282f90702) (w 0xe14265837d1246 0x1442050c3db0236 0x29e47a865304ee 0x1994449819f0049))) (q (q (w 0xacc23384ef0a96 0xabc29787b30b86 0x17ac2f4823f048a 0x138c2f286bb0be6) (w 0x1a14267829d02be 0xe543a487430e9a 0x3ac29b801b014e 0x46c050826b01ca)) (q (w 0xbe41c0837907b6 0xc341a781910f0a 0x96013837d1246 0x2861c783930c81) (w 0xa7426982c50e81 0xe3c3a4874d0e06 0x882053c7270442 0x123438440eb8726)))))))))) (q (q (q (q (w 0xada07ac7151076 0xdbc253824b0252 0x8cc07f840306b2 0x11fc211804503d2) (w 0x9d415781a90a22 0x17c42c185dd05da 0x3d426984e30be6 0xed41bb82f10052)) (q (w 0x1e6405b86c30ba6 0x1f042c486f3067a 0x2ec012830306fa 0x18ea07ac0a71136) (w 0x3fe07a8703072a 0x193c14e82c50c8d 0x3d407f84d30ca6 0x1bc43f682f48323))) (q (q (w 0x67e00583910cea 0xb2c1b7803d0011 0xef41bb84030662 0x9405383031136) (w 0xb14335400981ea 0x1a4201ec4d30ce2 0x241bf81750736 0x1adc14e809f007a)) (q (w 0x64416980bf033e 0x94181889b0176 0x14bc2c18595014e 0x3fc26984e30be6) (w 0x23d425040098e4e 0x212201ec0eb0012 0x132422e80450b1a 0xddc04f80b90046)))) (q (q (q (w 0xb2428882f10846 0x191c0c9829d08da 0x6fc327809b0ca6 0x165c022409b8d86) (w 0x21fc4a98233055e 0x8c26486650b1a 0xbc41bb809f0172 0x14843a0829d0ff2)) (q (w 0xe543a686190d0a 0x14cc07286c30136 0xf444d837d0606 0x2447a8025037e) (w 0x21a004c0270e4e 0x2ec37540238496 0x1a143fd874d004b 0xe141c783810e06))) (q (q (w 0x1160368310807b 0xf4043c7c10141 0x17dc350403d8236 0x26e38a86950cea) (w 0xe0405d897b04e9 0x134c27185f30b06 0x2422c8491086a 0xf6013803d0236)) (q (w 0x1c0c34287fb0049 0x25741c784e10702 0x26a4043811b007a 0x282012c027007a) (w 0x46c012803d91ea 0x4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(2,84122438516868),(4,9408920463562660323368),(5,163),(6,14631420108),(7,17047003262),(8,9798992004),(9,119860593524871),(10,1153045214363123871),(11,7674638256168252833927),(12,402911936754039420039921973648824408883204),(17,52291945309536319553208360),(18,9408848405968622395432),(19,52),(21,123709756727446),(22,1153054010859167904),(24,86441664369572614550798343),(25,11437526295343385714695),(26,886458763716739102561779728391),(27,262464748901864310168371920935),(28,828762947488784520),(29,14429528199),(30,999917327058149473),(32,8560329699926480240783),(34,72845344517513890466168872),(35,70126220757637455596560424),(36,109414159147143),(37,59847953106111429574983815),(45,396184943713932991429321039921),(46,84121834545192),(48,131956093886608),(49,84121834528808),(50,84122371432488),(51,648593671881523241),(56,8301958157964865118341),(57,968376734893375635),(58,389300641935232441916208542080267184160785),(59,708140088780875086135868735505),(61,4868335443787030466444542472159367),(62,72845455265533977341075596),(64,8301967165713808564359),(65,68010157747890537482051728),(68,7674764377299790995598),(69,72845344589564887233036424),(70,4219251282054889275498432847511686),(72,64986552030352146531819652),(74,51510039270701649893425175606079954963),(75,23295369906022628391937077839463862105642412048424),(76,15827698258648691277843),(77,55011954666222639379185717),(85,421967749281364223386256700565464404918293),(88,131951932645510),(89,707149264204210309),(94,8782592879058217310770088317886489),(96,72846082373759442292351016),(98,284361177856539911402049558135943037685206432252002308),(100,391843407708020765),(101,589386673847065438610858651662851745628200),(102,3456776133339973017135667135255494038388785156),(103,716156463525953656),(106,132506654728232),(110,968358042658701432),(112,100615985537171),(113,999917325649174660),(115,1040435979809448071),(116,4685981958108659228713),(117,123159731707929),(118,4686036011203349512252),(119,1013432526134935672),(123,35665525535647524913930269),(126,122060488827037),(134,4612240020558739382297),(135,2150128559605231334346751075393563),(136,309519165813126866775161995317),(137,8080394567646874599564),(138,968361341596369043),(139,549700692145365843257385468049),(140,123709756268701),(141,17114595424),(142,999920078253432979),(145,8302034753246813479057),(147,101167352037439),(148,8117342099539577962636),(152,36573843384974869593858077),(155,1441220607818833937),(160,693265463762203131503955836936),(161,1013396238090027144),(162,9371954918371362455710),(164,68625756456078315395662742737931534439),(170,1416267481396878667906751005728288923611021341),(171,69521425950588288814538902),(173,285857938265479719394820416768816821898496844333695020),(182,139646432944181),(183,1441205211099373585),(185,628946386297930151885222052014),(189,1013430876330254481),(195,14765162637),(196,990895282853224596),(197,990879889489035325),(198,548888),(199,123708212748441),(202,89464532510094128935411720),(203,51177427936563469212387985891740778502),(208,95118829854760),(209,940944446718709459339522252844),(210,38388006936194704312893469),(211,1441185968370737169),(213,8782582971909649793328207500664836),(214,450658536977965700225398177808),(218,1720444884227964975),(219,10847144907794660253702),(220,10847144912193109417990),(221,1148544363917926606),(222,100616522227752),(223,127005875298344),(224,1040432130981879958),(225,83571206201417),(226,5755956176875841880119),(227,14429773959),(228,33551454981412405790564396),(229,126457663250599),(230,12416630825),(231,130870832190760880131448873),(232,7708048548278898633409100779954214),(235,4686035992508430024735),(236,1148550411634614431),(237,1711437685778645052),(238,101716033871912),(239,1013431975707648145),(240,4686036006804967055413),(241,6789194543930004275240),(242,38388006931716393587351584),(243,63473212974265539158703144723340951583),(244,8560118003803140194344),(245,77077913371508268000813096),(247,1148550411231920335),(248,76772619401269365178802196),(249,1148550411634270248),(251,68007722723608169332260913),(252,34155991763769904955973664),(253,1548463),(254,828750302903738518),(255,1878069771338743861),(256,11363649245956354228265),(257,102266259734690),(260,633893310382804294746806419542),(261,114859316629765052390809620),(262,968378385771577497),(263,4686035995257209094175),(265,9445818464106941382829),(266,9445818456959310045329),(267,4686035992507154948113),(268,11806488217656794357777),(269,252559717098202302111119622148),(271,933445177628180501812059029557),(273,1835104),(274,1035946124077375528),(275,3514653),(276,3456780220052196516919280683034774613589639172),(277,2213857015963857444884),(278,1022603457747123634779745738814),(279,8486470635797477507220),(280,127008022913159),(285,1441176622521909277),(292,1085469776657268881),(294,132503030833192),(295,11806488217657130016797),(296,132503030603816),(297,69521425910060841983803551),(298,14093884496543895789647),(299,1013428127618293917),(303,126035977494082992298827836),(304,309519166034487785762796896316),(307,11363649242107862130708),(310,33853944789828779494457388),(311,122060220211335),(313,38387896273771601955577897),(315,7047480478460130828312),(319,1148519072331563158),(322,101717107744808),(323,34894767858756870447681648983888226573354873077804),(324,7932757550916841160728),(325,130870721258093759498174490),(326,4686017987454964064273),(329,2287662006658413101076),(330,208915598770235),(332,69823399006939383589814312),(335,1365185175439622160390),(336,14020966716627682312237),(337,933445177628180501812058972213),(338,71946615370702779726509971208621162502),(341,21104030033901641440003761163670667295),(345,1751958533391613983),(351,14093884498194169913391),(354,2535600817613446976242041622028341),(357,14027366532),(358,860288145685758111),(359,8302003207155009110046),(360,77077876473539612107858073),(362,126035128835747217416822825),(364,139652339015799),(365,3209981195945246973981),(368,38388006850629059836379167),(371,1396163716932059167),(372,93394205601241306692567093),(373,1035951624051941582),(374,11437526295343385714710),(375,8782582971910424606122748433309743),(377,15033630840),(378,119860593139845),(379,13691822212),(381,5755929143730588000276),(382,15348154995619142377510),(383,113945095885357028787609607),(384,1153054010859249824),(385,127008694264015),(386,999917328669024391),(387,7932816108158431928453),(388,126458200178887),(389,9445818456959176261792),(390,126457663250566),(391,126458200121478),(394,15053020595190753755202),(396,123709756727431),(398,4686035992507624710161),(399,83571004743704),(400,7932924198398114988072),(401,1148550411231420573),(402,4686036011203080994878),(404,8486470652292165214248),(405,7708048548278898633409100779954184),(406,571983612667773991404710395921),(409,1153045214564819104),(410,792359005804023688162142953504),(414,84122438541352),(415,981899631557910648),(416,85770027999260),(418,309520677302235588063108841503),(419,1153045214430617760),(420,1153061706366836926),(421,7637744768020833730696),(422,63140865403075183619903355176106631172),(424,126041880452186579355344956),(426,14647043593583743614985),(432,13577312604388730871825),(440,126458199482487),(441,25502244917),(442,72845455256526777952116878),(450,126456051998839),(453,309521583664775099932083658772),(456,93698466346613510282584086),(461,1441214007192264721),(462,1753113),(463,64986515060298955814387752),(464,995397782834741403),(472,1148550411634614487),(473,2515281263158786803703400460992540),(475,421967749342211455522458759613479662010372),(476,1148550411231879358),(477,77077913344504259670777897),(482,6752197451547725799519),(483,123315119551120690450546719),(484,572025878662783007),(490,2150173131189928875084353894891550),(501,120410952949910),(502,1148538865956675741),(518,1013428126947205273),(520,38388006963242140734758953),(521,11363757329598632009769),(522,4612194980714644938793),(523,120960306020484),(527,4612231011160595619869),(528,1711436584052023349),(530,1720444884832075831),(535,4612235508163019161636),(538,100063679094838),(539,4686017992406524485649),(541,6789122479188201316392),(542,126451421356105),(545,34155954870271862334890015),(548,15034138744),(549,6973432271944817221673),(551,4612231018860264202281),(553,6288178391538531353005872673652758),(554,131949516365865),(556,132506789404712),(557,4686017987455299608605),(559,206716307046455),(564,14093884494344268242975),(568,9408924968811085684889),(572,38386863039906499495460884),(573,633898146676441616215547707565),(574,1148550411701723343),(579,1148540514956050552),(582,37783396461468940560269365),(585,1013431426018943096),(586,1040449723704746024),(587,11363757328498919055401),(588,1441220602986995729),(591,21104030033901339282340340698035241020),(593,8322490455),(597,1711436585125765173),(599,126035017979635242799374362),(600,123708816654469),(602,762635747376518423623556849717),(603,1143996777784877175),(604,109413756493959),(609,130870721258093759498199066),(610,121502477819957),(611,6247244631740855176926266120110086),(612,1878069771338424340),(613,1491011),(619,1365185175439756402694),(621,1396185707164614678),(623,4612077861835095932959),(630,4605276767710550536411412497807127082120495134),(637,1013432525396369528),(638,86871888371745),(640,1720444884026638398),(641,4685968442362444513312),(644,1153061707776245975),(647,14905478176593219559468),(653,16624095218389588881104917),(654,257522056057331805708100116512),(655,120959970476164),(656,131949784834120),(657,366468034729768109081692176401),(658,1823994134176776196),(659,1842008532686258180),(661,15385147560757058314260),(662,262470492037476332793191841836),(663,3547445),(664,123709890871416),(665,123709488029855),(666,8117414155484079988869),(667,7181353014),(668,127008022667399),(669,9408924968812025708704),(671,15532302638996890222600),(672,3514649),(673,8301967182756440096913),(674,101167351906367),(675,3383583),(676,3547423),(679,38388006990267039651184700),(680,3186983),(681,86871620124705),(682,126035128835757662777286697),(685,3449129),(686,120956547833989),(687,3547433),(688,85772108496929),(690,940927521831035338323241902109),(691,33854018585804027250196524),(692,1819512527466643500),(693,1842030525603495980),(694,37783285573811974187515926),(696,1013431975908974737),(697,1391682112235208764),(698,37782916828106973113630756),(700,115154169283443240294711316),(701,3383607),(703,38387896201690914952200230),(704,2576128491969815615461235752165404),(705,3547447),(707,4686036004052832346137),(708,1148541614467260563),(714,3547457),(718,14610298737421724516418),(721,1148550411634614491),(724,1711436584253612092),(726,9408924968811891450064),(727,1441184868859109393),(730,3514721),(732,4686036011203080978492),(733,38388006967723750129573908),(734,3449189),(736,1144037465621373086),(737,3383655),(738,115464222261430140369600559),(743,13577366650332836864017),(744,114859316620756203868667949),(747,15089733919010300411908),(750,3481969),(754,4464643547772372779040),(755,881506399096678750456002289705),(758,38386863030895451614470164),(759,77380107905922524633079953),(763,10469482549),(765,716158662482231443),(766,8121032745),(771,20771337599837721755763337266649415684),(772,1441221703773708313),(793,175925014814737),(796,8302025743298712567953),(798,4464580473187998277652),(799,126034354072493372836585513),(806,1148522920622260386),(812,119860593524856),(816,122406174444905658178387972),(817,824242854582845560),(823,9445881505702342918306),(830,89464237222577361335427080),(845,563017030140674077),(846,4611965270744698748960),(847,4686017987455769378847),(848,4464580473187998097437),(849,11806479219254102499369),(850,563012082002665504),(853,1035946124077375622),(854,11400556267445663858724),(858,139646433435745),(859,1387177408398270484),(860,9445881516150522241184),(861,4464643547772507095072),(866,160623579920731052589087384856137325281301),(867,6715335502893363134609),(869,36574359943347429045411857),(870,111225861386504545709457449),(876,34155881083295567496683549),(882,126038633730647414276530217),(883,126035128849273409461723177),(884,7895715425836689956905),(886,38386863030895450473570324),(889,1080985970789261444),(891,4612194980715517157393),(893,4686036004052832485408),(894,38388006990237899841339414),(895,228706539716712),(902,4685743240939995136020),(909,139650191532151),(911,139650191056927),(913,36574359983907864647565329),(914,140203169374423),(915,16107118697),(916,725166961448943632),(917,1080963974248079414),(918,139646433435753),(919,86869539627038),(922,8302025743298712887456),(923,8121098345),(924,30527664611779644701933609),(925,100063679160374),(931,725163654659670032),(953,15436030057),(955,1396163716932083743),(961,1148550411634614494),(968,1387164214124494893),(970,4612122901679660310548),(972,123708816695429),(979,1441184869798633501),(980,14093884498194169839678),(981,14093884498192558907423),(984,11363464594522804396052),(985,3416445),(987,544759509646406076895413289100),(988,97021757823331892105879612),(989,689126068594868273),(991,131949717823593),(992,140202162249881),(993,3383679),(994,14093884498194169970750),(995,4686035995259021262879),(996,37783433377473434231472160),(997,314474553338099611561124937788),(999,3121473),(1000,1720444884831944759),(1001,9408668240539762811030),(1003,123709487833241),(1004,1720444885033213983),(1008,14362787959),(1009,17046626391),(1013,3416373),(1014,140202430685341),(1017,1080947481573662744),(1018,8301863596116719902868),(1019,1013429776952729720),(1020,37783396461468940560269372),(1021,100066161918015),(1026,9445881507353287975065),(1028,1040445326731427912),(1032,1391681012522254396),(1033,14020097521897922011165),(1034,38388006873147058443141158),(1037,51177306242105847302383458256748167174),(1039,37783433305389451108974621),(1044,8322490473),(1046,1387141674270367780),(1051,1396185707164639270),(1053,1080963974516547638),(1054,14362288225),(1055,2287666510258040504352),(1056,2287666510258040471572),(1057,4612235516959716245536),(1058,4612235516959112167456),(1061,1711436585126035509),(1062,1441220604194979871),(1066,1720444882952634419),(1067,4686035995257209282592),(1068,1711436586065690677),(1069,1396198906136027189),(1070,89464237222577360865640456),(1072,1071984270166900942),(1073,62870636653085369849487502),(1075,15790975927630359339028),(1076,79169669308441),(1078,11806425148020893155345),(1079,828746454008922145),(1080,11437512780696078565407),(1081,89466672481051857104838697),(1086,1153061708514468047),(1088,11843381719552337100862),(1089,794649),(1092,1148541615004549240),(1093,1153045213624926303),(1097,14020088513050473963580),(1098,828750302635278469),(1099,26296165957179614920155153),(1100,1873531533873512480),(1101,140202833797270),(1104,140202632265839),(1105,8892344073304957091960),(1107,1711437685778513980),(1110,1441220604396478496),(1112,9445818456959310471328),(1114,14020097521898996146236),(1115,13577312602188096593959),(1119,208915598639163),(1120,968374535534575763),(1121,1441221708136013856),(1122,1148544913606688958),(1123,968378385771577503),(1132,519972560421519405021911862392804667146284),(1133,732917933985560745725237952520),(1134,572010482547023901),(1135,131949449257033),(1136,1153061708514517214),(1138,1004420922859913246),(1140,4685743240939995267094),(1141,14093884498194371297374),(1146,122060220588185),(1147,314474553264218049226603929629),(1148,6789122479188067098757),(1152,126458266828934),(1154,828750302635262087),(1156,118210789040263),(1158,563012082606710825),(1159,1441220604396478512),(1161,14430101654),(1164,140203236450511),(1168,1720444885033271351),(1171,999920078253678749),(1172,140202833797255),(1174,1396185707164639254),(1175,1387141674270367764),(1176,1387137825643929620),(1179,4685743240939995267092),(1180,1148541614803345562),(1181,123709487833235),(1182,15638249513),(1185,100616455241791),(1187,1148541614467506329),(1188,14020088513049064284205),(1189,15385147558008279416877),(1190,5645361291824506896504),(1193,1441185969176043549),(1194,72846082459332233862955144),(1195,707149264137011320),(1197,1441221703773716511),(1198,8322490465),(1199,9445818456959444263057),(1200,262463237744553761983627837444),(1202,139653412757623),(1203,262472305979671133941301526556),(1205,35665525535645875176710166),(1210,126458737123534),(1213,130857454854183),(1216,13577312602188096577573),(1219,8191345273908451582099),(1221,11363649245956488470569),(1225,1441221702901375008),(1229,100063679012918),(1231,8302034753246813429905),(1232,126451958202455),(1234,1860056470931300383),(1235,8120991831),(1236,123153423343712),(1237,1441221703773847599),(1240,100615380787239),(1241,269902968640626434001976442908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506352,get4 s2506352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1422043c7b30699 0x94050c3b10a26 0x2f40e740098012 0x29e2278740804b) (w 0x241c7870309a6 0x9c08d803d12ba 0x226c05d8452807b 0x2e62f98583007a)) (q (w 0x2f6384829d05a9 0x2e638a80b908bd 0x342d1890d0e21 0x1e641c287090606) (w 0x16242f5801109c6 0xf4494863b017a 0x2f600484570172 0x1f0422782b90d15))) (q (q (w 0x191a05fc4d30012 0x134c00480bf089e 0x138c2f9858305da 0x2ec05c80bd09a6) (w 0x2422b803d1136 0x6aa05cc027072a 0x1f0434287450996 0x17f427185f30036)) (q (w 0x134c4948589000a 0x2401e80b90e06 0x1d1401240bd804e 0x241dd8454804b) (w 0x9401340bf807a 0x19043a684e30be6 0x2e438184d3017a 0x191a012c0bf0012)))) (q (q (q (w 0x23d41dc864f121a 0x23d413b803d0012 0x70c1ca8027004a 0x1d22012c02511ea) (w 0x1d343a084150f06 0x1d0c26780a68173 0x1d34004829d0172 0x26013803d004a)) (q (w 0x12012c72709c5 0xf7c0754005816e 0x6fc13d403d8012 0x29e14280df0652) (w 0x46a05cc4350e0d 0x2f600483df071e 0x1d3205fc29d0edd 0xbc424640e5817a))) (q (q (w 0x2d41bb87410a42 0xfa400683c1017a 0x2f4320800907de 0x1d0c1d6838a81d7) (w 0x2dc00885390cca 0x3d605e809f015e 0x1c0c4a982af014d 0x1d0412f841f0b1a)) (q (w 0xa7405e87490cca 0x3ac320829d01ea 0x239439380bd01ca 0x29e05e800909f2) (w 0x1aec15783290ff5 0x241f88743099e 0xdec21540eb817a 0xddc1988337012e))))) (q (q (q (q (w 0x341e082f5016a 0x124422c83ef07d2 0x134c35d40978016 0x3ac0f580b90ff6) (w 0x241f883df053a 0x7fa075c00b017a 0xeb434e858d081e 0x1fec1a08259115a)) (q (w 0x1d040f580970172 0x2f41f883df0ee6 0x1904005800901d6 0x29e05e80a70e9a) (w 0x12fc25e86ad0401 0xbc4075c199089e 0xf0405a83770e82 0x12ec40f40f5853a))) (q (q (w 0x1d040cc844f097e 0xfa400680f50cca 0x17f405e800907de 0x2f4053864101ca) (w 0x29c0b188e4814f 0x9c05e800909f2 0x241ef811b007a 0x1a5440986568013)) (q (w 0x118c2128536807b 0xd7436640a788ca 0x3964a18854817b 0xa4a07ac2850ca1) (w 0x6fc3e940ff84b6 0x2bc29c80108237 0x1374362869c8323 0xa7412c822b0572)))) (q (q (q (w 0x1aac25c89088327 0x1e1c0c9871301ea 0x249c17a419f8ca2 0x3541c082d701ba) (w 0x25c462891903d6 0x67c00586510f82 0x19443e0869302c6 0x220c33987a107ee)) (q (w 0x1e841d683a70f46 0x3640b8822e812f 0x220c06ac651016a 0x420b8c3c90d26) (w 0x244c1f582f5022a 0x194405a80d90a72 0x1a4c0b88883022b 0xeb433980970792))) (q (q (w 0x58c45640978f42 0x36438986930572 0x1940be81010642 0x16342ed83610c52) (w 0x1dec46f846d04be 0x1e6c14e8651016a 0x19cc04b874b1106 0x40204bc7a1075a)) (q (w 0x1c4c06f820d10e6 0x58c16f82af0572 0x45406a4171853a 0x5f40b880d58d26) (w 0x16342ac816f0c52 0xbc43bd84510c7e 0x220c32880b506ee 0x70e339829d0e96)))))) (q (q (q (q (q (w 0x7fe32380b50cd5 0x70a0c9c1630325 0x25e04b83a7075a 0x1e820e1c4510ef5) (w 0x6bc41b4097812e 0x88614e85ec841b 0xaec2bd885b0459 0x92e44082de848f)) (q (w 0x9d61b283690019 0xa4e26e81af0689 0x161c125832f0b01 0x1e3c34985530582) (w 0x139414e86510e62 0x13cc19783d4856f 0x15fc30284890732 0x6bc15d81cf04e6))) (q (q (w 0x4f4299871304b2 0x1e8414e84e5056e 0x1e3c1bc84d5088a 0x1db43a5812b0e62) (w 0xb543bd41af812e 0x1824139c58d039f 0x104438985330d26 0x1db43a586510936)) (q (w 0x1dea164c29d012e 0xb24169c79b121a 0x6ea0d7c1af0f42 0xb4c0f7851311c2) (w 0x6bc3d183df0f42 0x6be04b876d074e 0xd9c1b182eb0cb1 0x106426a82b704ae)))) (q (q (q (w 0x1e8404b876d0256 0x11fc2c085008377 0xcbc2c587c3085a 0x1a4c16085870c12) (w 0x1cc43c78533037e 0x25c3b6829d0ca2 0x38c07e82f48593 0x1c4c26c82b707c2)) (q (w 0x1e1c22c83030592 0x25c3b6812b0376 0x6be00587a1035e 0x91437d846d0ef5) (w 0x14542f7862902d6 0xe9c27c81af0f36 0x1e8404b876d0ca2 0x16e042805a82d7))) (q (q (w 0x474254806903f6 0xd64165818907da 0x15c40c086390fee 0x16342ed839b0c52) (w 0x1dec46f846d04be 0x284058879b06ee 0x5ac3d183df1252 0xe9c3a587a1053a)) (q (w 0x47632880970eda 0xd2c03d80690021 0x5c046407b8302 0x18e44cf80ef00da) (w 0x16bc119862906da 0x1d2c16a858d05ba 0x6240fd87a1053a 0x1e8c16080b50ef6))))) (q (q (q (q (w 0x1a4c0bf83010a26 0x584125406d8fae 0x194389862909b2 0x3740fe8143050a) (w 0xf0c1ee83d705ea 0xb043d084e502fe 0x13640b086fc811b 0xdb438980bb0c52)) (q (w 0x23420188f50702 0x144c14e87a300da 0x1a4c0bf83010f42 0x194022408d8fae) (w 0x1740ee839e808b 0x136408081030e26 0x58423c824b013e 0xb0406e80450c52))) (q (q (w 0x3bc3d1807109ca 0x1a4c0bf83c307be 0x23408e4045853a 0x1761d380970eda) (w 0x1741ef85150bdd 0x23604b876d074e 0x404218803f00cd 0x27c389874b065a)) (q (w 0x21141108921093a 0x1f0c3c387a109ca 0x140c2c5847f0902 0xb041e1817f034e) (w 0x1c406e83df0f46 0x1f5c349816101de 0x91404b876d023a 0x1743cd808d0c52)))) (q (q (q (w 0x3c407a8090807f 0x13ac3d583b28123 0x162c24287c30fa2 0x24438982e30a06) (w 0x18a40b08245007e 0xc9c03882c1011a 0xf0c1ef80ef0f46 0x5fc09587310f1e)) (q (w 0x1db408e87d70d26 0xfe02e879b012e 0x101402e84f90a29 0x1db408e817f007e) (w 0x23e2046c3a7012e 0x23d43798957039a 0x5fc20187f70632 0x8403087b682d7))) (q (q (w 0x1adc04f81090de6 0x1fac47a81cd0e26 0x5ac31485af0b1a 0x1e8c2c487a1053a) (w 0x1743eb8693011a 0x4740bf803f0806 0x861d380970eda 0x3d406f88950121)) (q (w 0x214011406181e2 0x14d403481fb055a 0x24e418c811f0de6 0x5fc20186390fee) (w 0x1dea011c589067a 0x2ec2b684bb1126 0x163404f87b30202 0x58412282e30456))))))) (q (q (q (q (q (q (w 0x1e8414e80230c52 0xae43d18589067a 0x840308713011a 0x1a4c02e879b007e) (w 0xe9c08e817f0fae 0x1a4a010c0970eda 0xf7c1f087a30dda 0x1944052829b0786)) (q (w 0x14cc38940238ce6 0x1e3c04b876d034a 0x14fa01fc0210ce6 0x18241c0858f0176) (w 0x158414d803f0d26 0x1db40118651014a 0x1760108673012e 0xf4c42085d70629))) (q (q (w 0x13c34981f10582 0x1e8c02e803f00a6 0xeac1d780a10e96 0xa6c398878f0f42) (w 0x19cc32880a50ac2 0x25c3b680210046 0x210412e83548047 0xf4c160874b0b3a)) (q (w 0x17401f81f10d26 0x1e3c3d083ab075e 0x2942b0829b0e62 0x13e401086730ca2) (w 0x740278002807f 0x8fc11c80f90a5e 0x211429e86050af2 0x11b408684c909e6)))) (q (q (q (w 0x1d2c05d877b11be 0xfc3d187a11136 0x158405280230f36 0x1e3c04b876d0ca2) (w 0x84339829b0e62 0x760c1843a8007 0xc428083430c0d 0x162c2a387c3028e)) (q (w 0x254c05180a9025a 0x1a4c0ae82c108f2 0x25c3b683c307c2 0xc078829b0f1e) (w 0x8433987a1075e 0x100c1b686288047 0x1c4c0d2815902ce 0x1e3c1d3802311ea))) (q (q (w 0x1e8404b876d0006 0x2262011c0210ce6 0x1dec46f825f03ee 0x1f2c26a87870322) (w 0x1e640ae82c1034a 0xf0c1f080ef0d26 0x1e6c3a5829b0f1e 0x1c4c0ac81a48063)) (q (w 0x145401888f5080a 0xe9c27c87a10046 0xc01086730f1e 0x1c92011c0970eda) (w 0x7bc1b3800d0b46 0x237c3dc403f8b5a 0x57415c88ad0ef6 0x3743498713016e))))) (q (q (q (q (w 0x226c3e088f50e96 0xf7c01f879b0f42 0xa6c00180230f46 0x25c3b680210ce6) (w 0xa9c3d84003874e 0x8e408892e8043 0x1dea029c29d10ad 0x2c101405d8896)) (q (w 0x246005864c811b 0x45a04bc00b0599 0x2c07140b78016 0x3be005866e81c7) (w 0x7aa07ac00b0491 0x13c0a0400b8016 0x14bc29984c70d26 0x181411c81330e26))) (q (q (w 0x150411380231086 0x219c086884b108a 0xa6c3bd87a108da 0xc3398561014a) (w 0x194417987310f1e 0x16a011c79b0e96 0x24e425481fb026a 0xd640c489870232)) (q (w 0x77c2b880b1001a 0x18e428a83df1252 0xe6c31481810bde 0x181430085950bba) (w 0x1dec46f846d1096 0x8c3d0829d077a 0x194417980030f36 0x14cc34940238e96)))) (q (q (q (w 0xc0d2820f0e26 0xa6c2b082f30f1e 0xf7c050404f8ce6 0xbcc027805b8f46) (w 0x14a027c0230f42 0x1c4c35b892d01e6 0x14bc30486930a66 0x229c30285950b06)) (q (w 0xc1de803f0f46 0x1e8414e865105e6 0xcf2011c023009e 0x5242ec403f815e) (w 0x91c2c5824e809f 0x8c14287130163 0xa6c05840f38536 0x16cc1e283fc8163))) (q (q (w 0x3cc05887130292 0x237426a869301b2 0xd740b480230006 0x2582058c43d0f0e) (w 0x7e406180a909d2 0x25ac115869b0366 0xa6c0b482b901ee 0x1a4a079c4dd04b2)) (q (w 0xc35280f30f82 0x5a401187310f1e 0x1e8421e87870ce6 0x3e60de828081e7) (w 0x1e8c07982250e25 0x1d2c33980230162 0x1c4a058c76d0f36 0x1f0447a86930886)))))) (q (q (q (q (q (w 0x2f41fe87a30786 0x16442c985dd0b6a 0x10f4058824305ca 0x5a401180030f0e) (w 0x1d2c1ae86730536 0x1e82058c76d0f36 0x2f60b4878f034a 0x237c2c6809f04bd)) (q (w 0x1a4c3d3822b0ef6 0x2f43d187c10f42 0x19cc14d81690046 0x2f63b6879b0e96) (w 0x3ce14281bf0501 0x2f4084c4950e25 0x1dea058c0b10046 0xf0c47a87130db2))) (q (q (w 0xb942c985b507fa 0x1d2c1ae80b10486 0x5a43cd80230006 0x2c63b686730536) (w 0x1e6c05ec1e10f41 0x2ec4b58692821b 0x8c08bc89b0f82 0x1e1c26e82590536)) (q (w 0x19cc058810d0f46 0x13c253410d8f0e 0x1e8a027c48109aa 0x10f43c3804f128e) (w 0x74314835f048a 0x1d2c011828501be 0x2c408687130f36 0x1e840ae8052809f)))) (q (q (q (w 0x43600187d70d26 0x1f2208cc7130046 0x12ec3bd815d0572 0x1e843e081170d26) (w 0x8c3cd81190f46 0x125438982590536 0x19cc0588023009e 0xae439c877a809f)) (q (w 0x1c4c12c87d70d26 0x13c121829b0046 0x13e3cd86730162 0x8c47a80310f41) (w 0xc444d87a28063 0x2c4339804f01be 0x1e9c34940318046 0x28c05480cc809f))) (q (q (w 0x252c4b040b184b2 0x6c42c680a909d2 0x8ac34d80c70186 0xae44b580f70f4e) (w 0x6943d187c10d26 0x8c398878f0006 0x5a426e82590536 0x1ada066c6730f42)) (q (w 0x6cc2c1852f0162 0x229c40a815d0c0a 0x96414d82bb034a 0xde43d0805b09ba) (w 0x3c4398878f0006 0x1db401886730046 0x231a02dc787019a 0x135434988f7055e))))) (q (q (q (q (w 0xf0c0e3867311ba 0x8c35588f50f42 0x3363c3805b0e26 0x614126806f0115) (w 0x37c142832104fe 0x8ec1ad810e80df 0x163415e813307fa 0x14ac3ca82270b6a)) (q (w 0x22e0b4829b10ce 0x24428285070425 0x614024893d06d6 0x1bc045809f045e) (w 0x1f042438693064e 0xf0c3d080cd0f46 0x23d41c1803b0086 0x1cc43c780030d56))) (q (q (w 0x37c3a580310ce6 0x1db4011805b0e26 0x1a4c10787a28087 0x37c00185331136) (w 0x18a40b387a10046 0x19cc14d8285003a 0x10c02d871301be 0x25ec07b401d8046)) (q (w 0x1a4c15c869b0976 0x124414d80230f82 0x1e3c3d081a50f46 0xc4339876d02d2) (w 0x8c22c81090086 0x13a021c0430062 0x163412787a30f82 0x8c3bd898b0fd6)))) (q (q (q (w 0x10c3b686730536 0x70c18985e6809f 0x16d41e283fd0ef6 0x17fc301852f0b7a) (w 0x1d2c00188a70c0a 0x10c33981690536 0x1db4011804f0e26 0x26c400c406f8f42)) (q (w 0x28c05482df109a 0x1554045858d0ab2 0xf0c243877b064e 0xc3e088f50d26) (w 0xa6c3a5878f0e62 0x37c021867302d2 0x1e84011804f0e26 0x6603787a30eda))) (q (q (w 0x1254389810d0ce5 0x741d887a30046 0x83a00ec0310032 0x1a4c3d187a102ba) (w 0xa6c00185331136 0x8c06f80190ce6 0x13e02d80438e26 0xc424d84110085)) (q (w 0x1e840278419003a 0x741d887a2803b 0x660188019009e 0x41c08180ad0679) (w 0xc63e08022803b 0x8c078819f0f41 0x10e0b180190256 0x3c43d083c901a9)))))))) (q (q (q (q (q (q (q (w 0x13e3d180190046 0x13c01880430d25 0x904178851c8087 0xf0431483770ef6) (w 0x23d4117848702fa 0x64c0b1871301be 0x1f043d08693053a 0x4ac01180f1016a)) (q (w 0x10c222804f0032 0x10e3b6874b0f0e 0x5fc03080bd0e25 0x1e6c00c80230086) (w 0x1f5c011405b8f0e 0x5840ef862880df 0x255c11583050026 0x5fc0308713013e))) (q (q (w 0x243a009c0190046 0x18a42c5807b0466 0x1c40b0857b0cb2 0x2ec06e856d04e2) (w 0x1a4c15c80130202 0xcf43d0829d00de 0x1e8c392858907be 0x1c4c26e825900b6)) (q (w 0x8c021817f00c2 0x10a009c7870032 0x15cc35b405b80de 0x40404f87a1053a) (w 0x8c00c817f0006 0x18a403280c101ba 0x1c4c001805302c2 0x8c0bf87a100c2)))) (q (q (q (w 0x2843d140538032 0x1a4c3d0804500a6 0x64021801300b6 0x1a8c3d040138046) (w 0x1a4c160822d0b16 0x3a438980df00b6 0x1e1c22280230f46 0x116009879b0e96)) (q (w 0x1a4c14989470e25 0x1e6c02287a100b6 0x4c01180430f0e 0x1141de806c808b) (w 0x8c00c80430026 0x10e02987a28027 0x13d425d851b0ad9 0xb7c41f858d0f66))) (q (q (w 0xa740b182b91082 0x13c01887a10d26 0x6409580f10006 0x1254389876d04b2) (w 0x452018c0130046 0x1740c4404581e2 0x640228022809f 0xb4c3d040538026)) (q (w 0x18a40be817080b7 0x1b9c2c6855902de 0x1e843bd829d08a2 0xc40298693016a) (w 0x1d2c00c80230eda 0xef405a804e8063 0xc4011801902fe 0x31c26b86b6809f))))) (q (q (q (q (w 0x12f430282710a5e 0xae427b85750afa 0x11b412f811104b2 0x1843bd88df0e26) (w 0x1e84349829d009e 0x63c05a804505e2 0x1d2c09580f10006 0xc43cd801902fe)) (q (w 0x10a001c0230026 0x1bc34980130762 0x124a021c0310006 0xc021806d0606) (w 0x4c00c80230062 0x1d8c299868a8007 0x1944001839c8027 0x8e27d81228033))) (q (q (w 0x139445389b309e5 0xfdc00184488063 0x1605780048087 0x17c4a6404580f2) (w 0x14e46f874a809f 0xa7417287cf0189 0x71413a888a80bb 0x16ec0b3812f0c52)) (q (w 0x1e3c00a87a1034a 0x32434981790f36 0xaec001875d0ce6 0x145400c80430eda) (w 0x172030c7130f46 0xabc42086a50152 0xcec1a48167048a 0x19641d387a10c52)))) (q (q (q (w 0xccc20288050fee 0x9643c78731002a 0xf9c0bc829b0f36 0xc3ae80c90d26) (w 0x17600c80430eda 0x12a429282950a1d 0x14bc2ed80990c0a 0x1adc264802f0aee)) (q (w 0x982036c09f000a 0x1b1c178814d1142 0xe94085806d06ee 0x5e4201835904ea) (w 0x15d40ce819b07ce 0x722036c25908da 0x129405182b1076e 0x177411986b705ba))) (q (q (w 0x23c2ca85830a5e 0xcec03f86050c02 0xe9c29883ff1096 0x66c0ce806500da) (w 0x11b437b85750c52 0x1e3c398877b11be 0x5e414d879b04b2 0x1d2c00c80c90d26)) (q (w 0x19cc02e87a10eba 0x18438980030fc2 0xcfa02ec0430eda 0x145400a8409068e) (w 0x1740c783bd02fe 0x18600c80430eda 0x160c30789210f41 0x184349877707a2)))))) (q (q (q (q (q (w 0xc389875d0f46 0x1dec46f852280c3 0x1e843fb829d0c52 0x1e6c3f683e70806) (w 0x1db41de874b02fe 0x1b600c80b50086 0x101420483311111 0x1dec46f835080df)) (q (w 0x15f43f587a1053a 0x18403686930eee 0xc3cd87130eba 0x1b1a02ec74b00ba) (w 0x9440328955008a 0x54451404582f2 0x5e42898471005a 0x1fc2988402802b))) (q (q (w 0x1944aa804502a2 0x59c314836d04a2 0x1e8400a87a3034a 0x174389878f02f2) (w 0x11600c80430eda 0x1d7402280c90d25 0x100a022c7130006 0xa427d81131146)) (q (w 0x63c1de817f0f32 0x17ec19e4061816a 0x1db403080cf0286 0x18600c80b50086) (w 0x1f643d1851300dd 0x1a4c3bb85830c1e 0xef40c787a100c2 0x1d74022867302fe)))) (q (q (q (w 0x10c3b680190006 0xe2022c05d0e26 0xa140bc87f5007e 0xabc0de827a80bb) (w 0x97c436800501f6 0x173c2f085db0b2a 0x18a43d080530ef6 0x1e6c14280390306)) (q (w 0x19cc0ae829b0e96 0x11400c805d0d26 0xbda029c0430eda 0xe8409283770636) (w 0xb843d1827f03ea 0x3440fb809d0f42 0x14c19e8063015e 0x1d74339829b02ba))) (q (q (w 0x1e6c142826b0006 0x1db4022805d0d26 0xcf2029c0190086 0x7401c806181a2) (w 0x10c3b6805302fe 0x7600c8045050a 0xa1406b811b05a1 0x41407c800480a7)) (q (w 0x1b600c8045050a 0xebc11e854900e9 0xf443e382e10c1e 0x1432038c2c10fb2) (w 0x9340d081e304f2 0x1e8c289888901de 0x2ec331879900e2 0x19cc14d87a100da))))) (q (q (q (q (w 0x5640c1817f0c52 0x1d743c787310072 0x1a4c00e82850006 0x10c3b6804500ba) (w 0x12bc296406d8032 0x8dc11e854900ee 0x183c30583ab075e 0x1f643e384e505c2)) (q (w 0x1c614e81610582 0xe841ec84170801 0x144c13f81f5024a 0x5fc33980710f46) (w 0x27408187a10216 0x19405780d10c52 0x1a4c036833d00c6 0x1d743c7873100ba))) (q (q (w 0xa14021876d0006 0x7600e8019008a 0x1161de806f031d 0x18a202dc05b0039) (w 0x5e40c18693112e 0x1db400c80030eba 0x24da031c01d0086 0x40c04f80050f76)) (q (w 0x73414d8063020e 0x64389801d0ce6 0x2d40e6810280db 0x1db400e806d02fe) (w 0x15f2036c0190086 0x1e8414e84db039e 0x1d2c00e806d0176 0x18a2036c71304b2)))) (q (q (q (w 0xb4120888912be 0xc3ae806305b6 0x543498513003a 0x5600c80430eda) (w 0x54339817f0089 0x6403687a30a26 0x16c38980430eda 0x218c00b8084802b)) (q (w 0x4a40fd821100d6 0x85c3d040178276 0x5e40c186930c52 0x7400c80030eba) (w 0x56a022c0430eda 0x229c0ca83ab075e 0x1ecc373855b057e 0x162c2c6858f0f86))) (q (q (w 0x9040b384990df6 0x1cc43d082a909ca 0x1f8c02d849b0f1e 0x1e1c22280030eba) (w 0x7402b86730f46 0xbf2031c6290e96 0x12c0d4877b0dca 0x1d740578005009e)) (q (w 0x1d2c00e84450006 0x48407a404b8032 0x13c03e8173013a 0xddc0808339127a) (w 0x5ec01183090096 0x18c1b6801d0006 0x11402d87a10552 0x10c3b687a30f0e))))))) (q (q (q (q (q (q (w 0x75a011c6730032 0x11fc3e2404582ba 0xc3c15787c306ae 0xf942a1807f0bf2) (w 0xe9c29888a70102 0x11434980d70046 0x1d743f187a10552 0xdb433987a30006)) (q (w 0x1db400a805b00c6 0x1262011c0190086 0xaa400e862904e6 0x236a025c74b0f42) (w 0x39c0028101009a 0x156430584ff055e 0x1dec0cc845105aa 0x13943f184030786))) (q (q (w 0xaa4022869301ae 0x1e8c00a805b06da 0x1d743a5801d0f42 0x8c02581830006) (w 0x64021876d0ce6 0x1714261856680c7 0x1f0c3e282050216 0xabc04b81530b2a)) (q (w 0x150c03f86050bf2 0x14c4453833b07ca 0x1a4c06b8063074e 0x13940258183008a) (w 0x8c20c87a10552 0xc3ae87a30fc6 0x54021876d0032 0x8e339805b0936)))) (q (q (q (w 0xb942c686e50ef5 0x9043a584450536 0x1163398167003a 0x1dec33e86e50ab1) (w 0x15c339829b0097 0x18e00e82410e96 0x16c289887d0a61 0x1db43c380450046)) (q (w 0x22244af40458086 0x18a40c18513005a 0x1db400c804500d7 0x11602d80230086) (w 0x1d2c00e81c300c5 0x144c1f188e080c7 0x10c3b6805b008a 0x14c403140458046))) (q (q (w 0x1ac021876d008a 0x10c3b680190046 0xa74025402380b6 0x1d2c02b83bd0f42) (w 0x1db4011801d0482 0xd4c04440458086 0x63c2b8817f062e 0x38402781428097)) (q (w 0x1a417b404f81ae 0x13c1fa80170636 0x15c40c780b50096 0x64011817f002a) (w 0x10c3b6836d0006 0xdd405b404b80b6 0x1a4c06b84fb00fe 0xe9c1df84930f8e))))) (q (q (q (q (w 0x1d2c0e18044809f 0x12c00ec629003a 0x1e8c00e836d009e 0x5fc3d0829d0eba) (w 0x1db402d80230006 0xe00c80150086 0x144c29d88b11111 0x8c0bf800300b6)) (q (w 0xef400c80430eda 0xe021876d0046 0x560c180650071 0x964132829f1059) (w 0xc1c782228033 0xb0c09f828a803b 0x17cc14b825b08d2 0xc26685e90f86))) (q (q (w 0xdc20e402389ca 0xe5400140378836 0x63415186528087 0x195426687f309c6) (w 0x194a022c0030012 0x14cc31882c1043e 0x63427180450c76 0x2432a84cd0fe6)) (q (w 0xe24321801d0006 0x17a2022c0430006 0x195426684e3048e 0x194a025c0030012) (w 0x18ec29986310556 0x19540c683f70096 0x11400186430012 0xc3f9801d0712)))) (q (q (q (w 0x1c5a00ec0430c9e 0x1d52022c7050012 0x1c52025c78b0012 0x243af4047808e) (w 0x11d40ed404f8f4a 0x26cc2104057854e 0x2434b405b8956 0x243b840638d0e)) (q (w 0xf4c02d40698ea2 0x16e14b84690b52 0x1ae3ab80090f2d 0x18ec31881bf118d) (w 0x87c15182af0582 0x138c324818d0ca6 0x190c0048655099a 0xc18f80030086))) (q (q (w 0x1b600183890086 0x135a037c0430ca5 0x159435b882d0066 0xa7400182bb125a) (w 0x14b41fc88c280e3 0x139412a83a911b2 0x116c02d81e680eb 0x63429986310582)) (q (w 0xcbc2f487c30c96 0x139442c829d0b72 0x17ac3d980090caa 0x191400184cf09c6) (w 0x1c431d807500b7 0xa742dc8859065e 0x1f0c03782bf09ca 0x16542c1852f0f66)))))) (q (q (q (q (q (w 0x138c2f985eb0bd2 0x192c0c6801d0936 0x195403684cf0882 0x10c00186430012) (w 0x194c02b864680eb 0x1d427185eb0f66 0x10c32180090caa 0xc03684cf0882)) (q (w 0x1b61c4800280af 0x15e001838900ad 0x16e42e282b504d9 0xa7424f8859089e) (w 0x7424d806f09ca 0x17cc2ca864b031a 0x17a43e185eb0f66 0x2432a84cd09c6))) (q (q (w 0xc02b84570086 0x1c402d863a803b 0x192c00e806f071e 0x1ecc2f9852f0b06) (w 0x195426684e30bd6 0x115c02186430012 0x23aa00ec00300ae 0xf1c30381b90912)) (q (w 0x231c23b85570c62 0x13cc13b85250a4e 0x18ec12e81a91292 0x1394153805100aa) (w 0xcac209849703a2 0x740f6806f0042 0x157c29787b30f86 0x138c2f985eb0bd2)))) (q (q (q (w 0x190c0048655099a 0x115c021864b031a 0xc1c4800300ae 0x1dfc0048752803b) (w 0x10e00e874c8043 0x1463ad80090f3d 0x1d3a02ac3930005 0x16e39e80578012)) (q (w 0x1be33b80090ccd 0x1d3c34281d90e91 0xe3400140758e86 0xf341e9803080ef) (w 0x1634230824b0f66 0x57c30485870582 0xc26680a5053a 0x2024006407989ca))) (q (q (w 0x38c1be80fd0962 0x1d0c342866507c2 0x1ee04f801d0e7a 0x1c6403d807900b5) (w 0x154021801d0006 0x25d203dc0a500ee 0xef4202851506c6 0x19941f0825702ea)) (q (w 0x13e403c873d0d0a 0x106405280550086 0x7403b871900f6 0x1dc001801d00b6) (w 0xc203cc0550446 0xf341e987b30e32 0x161c376858d08c2 0x21a2018c29d0c12))))) (q (q (q (q (w 0x1c0c28a870d06da 0xf8429983bd080a 0x1a14332825702ea 0x13e414e80310e7a) (w 0x82c20782868063 0x1f0c3f587b304d2 0x163419780ff079a 0x1bb422d820f0b16)) (q (w 0xa7430485870582 0x5942728003099a 0x1a14299870280f7 0x594386807b0e7a) (w 0x15400e87190062 0x10c03b8079053a 0x1dc02d80550446 0x1902018c003003a))) (q (q (w 0x132200ec031003a 0xa74236825f013e 0x10e1c380028063 0x15639e844d0ea5) (w 0x1dcc00e8003092a 0x1cdc00140778006 0xcc31981b680f3 0x15fc30785950b06)) (q (w 0xe0430e83c30f52 0x96419e806501a6 0xb1c00e800309a6 0x1962d3855109ca) (w 0x79203dc25112a9 0x7403d861d02c2 0x1ee3a080030e4e 0x10403d8065072d)))) (q (q (q (w 0x1cbc181843301e2 0x1cec004872d0fae 0x15400e882900ee 0x174440d40418006) (w 0x160c29787b30066 0xf0c3d4860f0c16 0xcf404980d30702 0x96400e80f1031a)) (q (w 0x196272800309a6 0x50c0ac81a50681 0x1ee00e80030202 0x23a42be8207010d) (w 0x7c03d80bb125a 0x96417486b704c6 0x1943ba84e50006 0x20a4020844d053a))) (q (q (w 0x1f5c002872f058e 0x1cb403b873b0a72 0xc02a801d0012 0xc3b980031352) (w 0x24ec19e81008083 0x15600e80d902f2 0x1a1a020c0790081 0x1d8406b849f0582)) (q (w 0x63400181f301e6 0x1d543ab801d01e2 0x2182032c29d0eb6 0xa8c3b0849108fa) (w 0x19438287e109c6 0x74078818d0006 0x1d7c3ad875508b2 0xb3a032c0410446))))))))) (q (q (q (q (q (q (q (w 0x634151821f0e3e 0x7424a800901e2 0x62c00c40778006 0x30c4a9817f077a) (w 0x1a5404d82bb018e 0x1f5c00287150722 0x165400e80f10a72 0x138c2f9852f0b06)) (q (w 0x1ee00180090e36 0x63422d80b11261 0x964297801d01e2 0x17cc2c182bb0066) (w 0x1ea03ec00309c6 0x125438d84e300ee 0x1de0018009003a 0x21c4019821b05b9))) (q (q (w 0x67402a86970e3e 0x1adc416809f012a 0x74078818d053a 0x9643c880090e36) (w 0x11402ac04f0006 0x14bc03b806b0042 0x138c2f985950b06 0x7424a871b0082)) (q (w 0x1de03280030012 0x1e2203fc0df0a89 0x634142807f043e 0x2594271801d01e2) (w 0x1e2203fc0030012 0x1fc385808180e2 0x17ac2c1852f0f66 0x7407884e30be6)))) (q (q (q (w 0x259402587810082 0x1dc03fc0030012 0x187a032c22300ca 0xa1400a8667026e) (w 0x138c17887e1031e 0xa742c685eb0ff2 0x74001846d0062 0x88c3a9875f00ef)) (q (w 0x1a2a042c0650082 0x87c45a82c10fae 0x3c40c68003053a 0x21e2f587b3003a) (w 0x1ec044c4950039 0x10403f84e3010e 0xc266808500ca 0x1654035805480cb))) (q (q (w 0x138c2f9852f0b06 0x12c044871b008a 0x19401080030012 0x88c00180850082) (w 0xcf443781d68083 0x36c068872f000a 0x1cec14280f300ba 0x11c00e8003053a)) (q (w 0x9f2023c4590006 0x266c00e8285037e 0x3c40c6821f055e 0x74111804709c6) (w 0x128c001804109a2 0x75a023c0030082 0xa74313869102c2 0x1e74142801500ba))))) (q (q (q (q (w 0x10411180470e22 0xbbc0654047803a 0x1d1420788590c0a 0x138c41683890e82) (w 0x1394151829d05d2 0x10426880f1031a 0x128c15d8003003a 0x11e02380410006)) (q (w 0x3c40c682a30049 0xc72012c01d0006 0x174311868b048a 0x1cac2238285002a) (w 0x156001801d0936 0x20ec160805d0d15 0x138c076821f08da 0x3c40c6829d00aa))) (q (q (w 0x74020822309a2 0x1a5202ac0030936 0x5402e862b086e 0x1543df8715050a) (w 0xc00e82230936 0x104268802480ab 0x5e420340258006 0x6d434a83590786)) (q (w 0x26942ee8837116e 0x17c42c180cb0f86 0x1e4c27185f30bd2 0xaec01287bf0efa) (w 0x3c40c6851500aa 0xc24d84f909a2 0x11c00e80410446 0xc005872c804b)))) (q (q (q (w 0x11e001873b003a 0x3c068833d03d1 0xa140df800b01e6 0xcd2005c459003a) (w 0x11f4006802d02b2 0x1c5c2d185130922 0x138c2f985950016 0x2e0018459008e)) (q (w 0x1aea006c7270005 0x189c0b0800d024e 0x6fc02980150d22 0x1e74388829d050a) (w 0xc00e800b0f3e 0xc0ec872c8017 0x11f40ac830a801f 0x1cb426f85a30a26))) (q (q (w 0xc00788290e5e 0xe2403a400f88b2 0x9642f9858305ce 0x1344005800f09c6) (w 0xc0208223004a 0x2c1c487488017 0x1bfa005c0030082 0x1c54384872b0062)) (q (w 0x3e24d800309a2 0x1a5434585cf0d09 0xc44d340258c2a 0xc26884e30bd6) (w 0x5840938722805b 0x1774012802d0c56 0x17400684e30be2 0x134414281bf002a)))))) (q (q (q (q (q (w 0x3624d8003003a 0x134414e82c5134d 0xbea012c0410006 0x74001809f016a) (w 0x1e401284a2805b 0x88c005800d001e 0xa005c0030082 0xfc083400d9336)) (q (w 0x2682007c01d0206 0x2e00180410016 0x412012c83d0005 0x2e414280df0532) (w 0x740128539000a 0x1064005800307ee 0x10641c3800a8063 0xe3c02d403f8006))) (q (q (w 0x1064005803f008f 0x135c132403f8006 0x14e00e80f104c6 0xc20c895d0015) (w 0x103c1fd854e80ab 0x138c1c7874103ca 0xa7410f82e904c6 0x74078818d00aa)) (q (w 0x134c12c84190016 0xc401f82bb0006 0xfe22382c48063 0x260440d80a30155) (w 0xd642898749007e 0x3c40c68403080a 0x1adc14e82590006 0x1a141f3801d02f2)))) (q (q (q (w 0x19842b4403f8eee 0xe9c1de88bf0cca 0x1d141778583007e 0x1ecc00e80f1031a) (w 0x7c2f885dd0bd6 0x138c2f9852f105a 0xc3a6829d0c7a 0x41db803280ab)) (q (w 0x74078818d00aa 0x7c2c1874504b2 0x138c2f9852f105a 0xc3a6829d0c7a) (w 0x130401a803e8003 0x44a585d1074e 0x1ecc2e185dd105a 0x17a42f885830a5e))) (q (q (w 0x96427185f30bd6 0xc3a6829d0e8a 0x88c1c4874f0ee6 0xc41b880250016) (w 0x1dc01040018006 0x1d84001832300a2 0xbfc0298270806b 0x160c12c841f0572)) (q (w 0x110427185f30a5e 0x82201fc29d0006 0x20c02885130d72 0x40430f833d026e) (w 0x5e4001826b0d8e 0x1563b083e7003a 0x252c103813105c9 0x2ec17682b10452))))) (q (q (q (q (w 0xd433380a300aa 0xfc4168687003e 0x1d7c25a829d0d6e 0x3c40c680250ea2) (w 0x17ac3ab8259003a 0x17cc29785830b2a 0x12c02d844109c6 0xc01883710002)) (q (w 0xe4030800e8003 0x20f4005400f803a 0x102c0d1400b8006 0x142c23f80370982) (w 0x7e15985130b96 0xabc122823d0e92 0x18cc42682df05ca 0x3c30e868502b2))) (q (q (w 0x1d3c142801500ba 0x170c1b9806d0e06 0x17ac2f485950f66 0xa7400184e30be6) (w 0x941118773003a 0xc01883710016 0x2e00184a30002 0x91411e801f00a1)) (q (w 0x213435d85e5055e 0x187c34381590c66 0x1d4400a805d001e 0x1d5c3b0829d004a) (w 0x740008705050a 0x17ac3d985f30b2a 0x110427185e90b86 0xdc4005804b00b6)))) (q (q (q (w 0x2c3af80030062 0xf2c09889668003 0x1aec230832f079e 0xc07685b9064a) (w 0xa7400e80f1031a 0xc01887730576 0xc41b88043001a 0xc25180030002)) (q (w 0x75c03686848017 0x3c14e815900ba 0x10c111801d050a 0x1d32005c00b0002) (w 0x13b2005c00b00da 0x17a4197839907f2 0x138c07685b9064a 0x634220803f0d76))) (q (q (w 0xc3ab801d01e2 0x3639e82bb053a 0x3c343815912b5 0x1654012875100ba) (w 0x1cf422084e30be6 0x343828285053a 0xc41b880010eaa 0x1d7c00e800b0006)) (q (w 0xa842b540018016 0xb0434f83c70046 0x139400e80f1031a 0x17cc2ca829d0006) (w 0x1ad2005c5eb0f66 0x3e001800d8012 0x24c01980b10031 0x4040ab833d055e))))))) (q (q (q (q (q (q (w 0x18c06c817907c2 0x1a402b804f007e 0x5b4497809f001e 0x3c40c6878b008a) (w 0x17cc297858306f2 0xc4004896509c6 0x3e000801d0006 0x19d4262817f0311)) (q (w 0x14c14880bf005a 0xaec03e892d0066 0x17cc297858304b2 0xc4004896509c6) (w 0x41bc801d0006 0x3c40388702802b 0x1ecc2f9852f0b06 0x29c1c7801d0bd6))) (q (q (w 0x259427185e90f86 0xde400780310012 0xa00cc0030002 0x1c5200cc01912ba) (w 0x5600c800f002a 0xcbc160800b0649 0x139442c829d09ea 0x2e2f587b30006)) (q (w 0xabc0a181550cbd 0x1cd4186825304de 0x103406c817907c2 0x13d41d3800b0cfe) (w 0x139403882bf053a 0x3c40c680a7002a 0x1ecc2f9852f0b06 0x138c2f487c30bd6)))) (q (q (q (w 0xc018800912ca 0xde4020800f003a 0x3e00080190446 0x3c00180310ee5) (w 0x5622d8002801f 0xc435584b90705 0x7400780df050a 0x6ac03140018002)) (q (w 0x65a007c797008a 0x63405389930536 0x1654000801d01e2 0x17a43e185f30a5e) (w 0x2ec49684348033 0x3c41068080803f 0x17cc2978583003a 0x1f0c05385eb0f66))) (q (q (w 0xde400084e30bd2 0x2438d84350006 0x27400840238006 0x6ac1f9801b0746) (w 0x86403e87470e52 0x165400480f1031a 0x29c00e80050be6 0x427185e90f86)) (q (w 0x40c21a800306f2 0x14e400283811226 0xc004871b003a 0x138c2f98583003e) (w 0x73400180090e36 0xde402380230002 0x147a00fc2230006 0xe3c3324023816a))))) (q (q (q (q (w 0x13f428f809f0032 0x742e081450046 0x1c001800906f2 0x52c0244007805e) (w 0x24041c188f5045e 0x24c40ff401981be 0x1c00c809f04ce 0x3c448081cb01ca)) (q (w 0x17a43e1852f0002 0xf0c06f89130706 0x1e2f9801d11ea 0xa4434f816f0c29) (w 0x165400e80b30272 0x426684e30be6 0x1a7c01e40198006 0x4040ac80190bee))) (q (q (w 0x147c1bb855d0052 0x17041f981450746 0x138c2f587b3003a 0xa2200cc003099a) (w 0x8e13580e105ea 0x1d1c014c8130c55 0xb609e801d02ee 0x8cc121847b0ef1)) (q (w 0x10a40e981d50332 0x53c14181a9084e 0x403988c1011a 0xc600e80df0382) (w 0xa2418380290c25 0xb4080804d0062 0x145c01185f702de 0x8c4002801907d6)))) (q (q (q (w 0x9ac00480f1000e 0x1ecc2f9855f0b2a 0x426684e30bd6 0x244c1c188f50006) (w 0x1e00f801d01be 0x6600082351355 0x1dc2003c0070445 0x1c0018009001a)) (q (w 0x17cc10e82a4800f 0xbc27186bb0bca 0x3c40c68005096e 0x37c00180090002) (w 0xde41358537003a 0xa32002c29b013e 0x24b40d6867f0482 0x3c0018001003a))) (q (q (w 0x3642c180110036 0x24142f980bb01a6 0x1c6c0e684e30206 0xde400080f1031a) (w 0x5fc09580030012 0x19a006c01d000e 0x61c2ae82cb002e 0xef40c7803b1226)) (q (w 0x740bf81010002 0x1c006801d01be 0x2d400e80070fae 0x2c33f400d803a) (w 0x74078809b00e2 0x17ac3d9852f0b06 0x642f487c3014e 0x138c2f985950bee)))))) (q (q (q (q (w 0x19d2007c003099a 0x17dc00c80150016 0x133427185f30b2a 0x1b94009400b8006) (w 0x2c34a85b9074e 0x1c1fb85f7001e 0x1f0c05385eb001a 0x426684e30bd2)) (q (w 0xa005c00306f2 0x82007c0010d96 0x163425f87eb0402 0xa6c0008499001e) (w 0x3e001837900de 0x1b9c0d4855910b9 0x49414780210506 0x16402f80111182))) (q (q (w 0x4080805b009a 0x37c015800306f2 0x18b4002801d0306 0x1a8438b815d001e) (w 0xde4031806f0536 0x2c02780030012 0x34003800306f2 0x1600e80070fae)) (q (w 0x1400085fd0005 0x1d7a003c025000b 0x20f41114009800a 0x2005c003000a) (w 0x1d4c14e800301d6 0x199c004818f05e2 0x2e002801d0016 0x12641d382150c3d)))) (q (q (w 0xb642c6842f0a26 0x113c37384bf0976 0x43ad87530332 0x2400582a90006) (w 0x7400280070446 0x1c3748752800f 0x128c002c0050002 0x113c4d340078006)) (w 0x4001800509a2 0x400185fd000e 0x4e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h64 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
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
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1073 85),(R Z2482 u108 108),Z3877⟩,⟨Z344,(R (R Z1391 u89 89) u123 123),Z2811,Z3967⟩,⟨(R Z613 u108 108),Z1784,(R Z3235 u64 64),Z4052⟩,⟨Z818,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3577,Z4148⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1140 21),Z2619,Z3909⟩,⟨Z462,(R u32 Z1515 32),Z2866,Z3986⟩,⟨Z656,(R u101 Z1896 101),Z3322,Z4085⟩,⟨Z921,(R u101 Z2311 101),Z3668,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),Z2655,(R Z3928 u100 100)⟩,⟨Z520,(R u32 Z1563 32),(R u57 Z2923 57),(R Z4013 u126 126)⟩,⟨Z736,(R u37 Z1972 37),Z3437,(R (R Z4106 u100 100) u114 114)⟩,⟨Z980,(R u106 Z2373 106),Z3783,Z980⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R u37 (R u21 Z2710 21) 37),Z3947⟩,⟨Z550,(R (R u32 Z1630 32) u64 64),(R u44 Z3060 44),(R Z4032 u126 126)⟩,⟨(R u32 Z785 32),Z2031,Z3517,Z4132⟩,⟨Z1034,Z2415,Z3832,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1080 21),(R Z2487 u108 108),Z3881⟩,⟨Z401,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2823,Z3972⟩,⟨(R Z617 u108 108),(R Z1812 u100 100),(R (R Z3258 u123 123) u125 125),(R Z4057 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u44 Z2231 44),Z3610,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z68 65),Z1154,Z2639,(R Z3915 u124 124)⟩,⟨Z476,Z1519,(R Z2885 u64 64),Z3997⟩,⟨(R Z670 u69 69),(R u37 Z1907 37),Z3328,Z4092⟩,⟨Z936,Z2332,Z3742,Z936⟩⟩,⟨⟨(R u65 Z130 65),Z1218,Z2659,Z3933⟩,⟨Z531,Z1573,(R u57 Z2928 57),Z4018⟩,⟨Z749,(R u101 Z1987 101),Z3467,(R Z4110 u100 100)⟩,⟨Z985,Z2392,Z3789,Z985⟩⟩,⟨⟨Z284,(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3952⟩,⟨Z556,(R u37 (R u1 Z1677 1) 37),(R u57 Z3112 57),(R Z4037 u90 90)⟩,⟨(R u32 Z793 32),Z2052,Z3524,Z4136⟩,⟨Z1039,Z2420,Z3858,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1104 85),Z2560,Z3895⟩,⟨Z405,Z1500,Z2837,Z3977⟩,⟨Z622,(R u44 Z1827 44),(R (R Z3263 u123 123) u125 125),Z4061⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z2241 44),Z3617,(R Z4157 u124 124)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1171 85),(R (R Z2646 u113 113) u123 123),Z3919⟩,⟨(R u106 Z492 106),(R u32 Z1554 32),Z2907,(R Z4002 u114 114)⟩,⟨Z687,(R u101 Z1932 101),Z3341,(R Z4097 u124 124)⟩,⟨Z954,(R Z2351 u42 42),Z3756,Z954⟩⟩,⟨⟨Z151,Z1227,Z2663,(R Z3937 u124 124)⟩,⟨Z541,Z1596,(R u57 Z3002 57),Z4024⟩,⟨Z768,(R u101 Z1997 101),Z3498,Z4124⟩,⟨(R Z1011 u28 28),Z2401,Z3816,(R Z1011 u28 28)⟩⟩,⟨⟨Z291,(R Z1364 u28 28),Z2768,Z3957⟩,⟨Z565,Z1712,(R (R Z3179 u58 58) u64 64),(R (R Z4042 u90 90) u114 114)⟩,⟨Z804,(R u57 Z2080 57),Z3564,Z4140⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2427,Z3862,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1109 85),Z2594,(R Z3901 u90 90)⟩,⟨Z429,(R u32 Z1511 32),Z2858,Z3982⟩,⟨Z648,(R u101 Z1890 101),(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z4079 u100 100)⟩,⟨Z898,(R u37 Z2278 37),Z3661,Z4161⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1191 32),Z2650,(R Z3923 u90 90)⟩,⟨(R u106 Z503 106),(R u32 Z1559 32),Z2911,Z4009⟩,⟨Z722,(R u101 Z1938 101),Z3418,Z4101⟩,⟨Z962,(R u106 Z2362 106),Z3775,Z962⟩⟩,⟨⟨Z172,(R u57 Z1239 57),Z2680,Z3942⟩,⟨Z545,(R Z1603 u96 96),(R u57 Z3012 57),Z4028⟩,⟨Z777,Z2011,Z3509,Z4128⟩,⟨Z1020,Z2411,Z3826,Z1020⟩⟩,⟨⟨Z331,Z1384,Z2776,Z3962⟩,⟨(R Z586 u28 28),Z1765,Z3211,(R (R Z4047 u90 90) u124 124)⟩,⟨Z810,Z2170,Z3570,(R Z4144 u114 114)⟩,⟨(R u85 Z1065 85),Z2439,Z3873,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 (R Z1075 u69 69) 85),(R Z2483 u108 108),Z3878⟩,⟨(R Z349 u69 69),(R (R Z1393 u89 89) u123 123),Z2812,Z3968⟩,⟨(R Z614 u108 108),Z1808,(R Z3236 u64 64),(R Z4053 u100 100)⟩,⟨Z821,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3579,Z4149⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1141 21),Z2626,(R Z3910 u114 114)⟩,⟨Z465,(R u32 Z1516 32),(R Z2880 u64 64),Z3991⟩,⟨Z657,(R u101 Z1898 101),Z3323,Z4086⟩,⟨(R (R Z931 u90 90) u114 114),(R u101 Z2317 101),Z3670,(R Z4166 u124 124)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1200 32),Z2656,Z3930⟩,⟨Z524,Z1569,(R u57 Z2924 57),(R Z4014 u126 126)⟩,⟨Z745,(R u37 Z1974 37),Z3447,(R Z4107 u100 100)⟩,⟨Z982,Z2382,Z3784,Z982⟩⟩,⟨⟨Z181,(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),Z3948⟩,⟨Z551,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4033⟩,⟨(R u32 Z787 32),Z2045,Z3519,(R Z4133 u114 114)⟩,⟨Z1036,Z2416,Z3833,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1083 21),(R u57 Z2490 57),Z3882⟩,⟨Z402,Z1470,Z2824,(R Z3973 u114 114)⟩,⟨Z618,(R Z1813 u100 100),(R (R Z3259 u123 123) u125 125),Z4058⟩,⟨(R u21 (R u1 Z847 1) 21),(R u44 Z2232 44),Z3614,Z4153⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),(R (R Z2641 u113 113) u123 123),(R Z3916 u126 126)⟩,⟨(R Z481 u42 42),Z1520,Z2903,Z3998⟩,⟨Z671,(R u37 Z1908 37),Z3331,Z4093⟩,⟨Z941,Z2339,Z3746,Z941⟩⟩,⟨⟨Z139,Z1220,Z2660,Z3934⟩,⟨Z532,Z1579,(R (R u57 Z2929 57) u58 58),Z4020⟩,⟨Z760,(R u101 Z1988 101),Z3488,(R (R Z4111 u100 100) u124 124)⟩,⟨Z988,Z2394,Z3810,Z988⟩⟩,⟨⟨Z287,Z1341,Z2753,(R Z3953 u114 114)⟩,⟨Z557,(R u37 (R u1 Z1678 1) 37),(R u57 Z3117 57),(R (R Z4038 u90 90) u100 100)⟩,⟨(R u32 Z794 32),Z2053,Z3525,Z4137⟩,⟨Z1040,Z2421,Z3859,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1106 85),(R Z2562 u58 58),Z3896⟩,⟨Z406,(R u32 Z1501 32),Z2839,(R Z3978 u124 124)⟩,⟨(R Z643 u5 5),(R u44 Z1829 44),Z3298,(R Z4062 u124 124)⟩,⟨Z883,(R u44 Z2242 44),Z3618,(R Z4158 u126 126)⟩⟩,⟨⟨(R u1 Z102 1),Z1182,Z2647,Z3920⟩,⟨Z496,(R u32 Z1556 32),Z2908,Z4004⟩,⟨Z694,(R u101 Z1933 101),Z3401,(R Z4098 u124 124)⟩,⟨Z956,Z2353,Z3758,Z956⟩⟩,⟨⟨Z156,(R Z1229 u96 96),Z2664,(R Z3938 u126 126)⟩,⟨Z542,Z1597,(R u57 Z3003 57),Z4025⟩,⟨Z772,(R u101 Z1999 101),Z3500,(R Z4125 u114 114)⟩,⟨(R Z1013 u28 28),Z2402,Z3820,(R Z1013 u28 28)⟩⟩,⟨⟨Z305,(R Z1365 u28 28),Z2770,(R Z3958 u124 124)⟩,⟨Z566,Z1724,(R (R Z3180 u58 58) u64 64),(R Z4044 u90 90)⟩,⟨Z805,(R Z2086 u42 42),Z3566,(R Z4141 u114 114)⟩,⟨(R u85 Z1060 85),Z2432,Z3864,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),Z2615,Z3902⟩,⟨(R u65 Z434 65),(R u32 Z1512 32),Z2859,(R Z3983 u90 90)⟩,⟨Z650,(R u101 Z1891 101),Z3317,(R Z4080 u100 100)⟩,⟨Z901,(R u37 Z2281 37),Z3663,(R Z4162 u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1193 32),Z2652,Z3924⟩,⟨Z512,(R u32 Z1560 32),(R u57 Z2919 57),Z4010⟩,⟨Z723,Z1958,Z3427,Z4102⟩,⟨Z969,(R u106 Z2366 106),Z3776,Z969⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R (R (R Z2694 u100 100) u114 114) u124 124),Z3943⟩,⟨Z546,(R u32 (R Z1627 u28 28) 32),(R u57 Z3013 57),Z4029⟩,⟨Z779,Z2016,Z3510,Z4129⟩,⟨Z1021,Z2412,Z3827,Z1021⟩⟩,⟨⟨Z333,(R Z1388 u89 89),Z2795,Z3963⟩,⟨Z592,Z1771,(R Z3232 u64 64),(R (R Z4048 u90 90) u126 126)⟩,⟨Z812,Z2214,Z3572,(R (R Z4145 u114 114) u124 124)⟩,⟨(R u85 Z1066 85),(R u44 Z2442 44),Z3874,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R Z2484 u108 108),Z3879⟩,⟨(R Z352 u69 69),Z1428,Z2814,(R Z3969 u100 100)⟩,⟨(R Z615 u108 108),Z1809,Z3247,Z4055⟩,⟨(R Z827 u96 96),(R u44 Z2228 44),Z3591,Z4150⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2627,Z3913⟩,⟨Z471,Z1517,(R Z2881 u64 64),(R Z3993 u100 100)⟩,⟨(R Z668 u69 69),(R u101 (R Z1904 u69 69) 101),Z3325,(R Z4087 u114 114)⟩,⟨(R (R Z933 u90 90) u114 114),(R (R Z2325 u105 105) u125 125),Z3703,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1202 32),Z2657,Z3931⟩,⟨Z528,Z1571,(R u57 Z2925 57),Z4015⟩,⟨Z747,(R u101 Z1985 101),Z3456,(R Z4108 u100 100)⟩,⟨Z983,Z2388,Z3786,Z983⟩⟩,⟨⟨Z184,(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),(R Z3949 u100 100)⟩,⟨Z554,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u57 Z3106 57),(R Z4034 u90 90)⟩,⟨(R u32 Z789 32),Z2046,Z3521,Z4134⟩,⟨Z1037,Z2417,Z3835,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1085 21),Z2548,Z3883⟩,⟨Z403,(R u85 Z1481 85),Z2829,Z3975⟩,⟨Z619,(R Z1814 u100 100),(R (R Z3260 u123 123) u125 125),Z4059⟩,⟨(R u21 (R u1 Z849 1) 21),(R u44 Z2233 44),Z3615,Z4155⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),(R (R Z2642 u113 113) u123 123),Z3917⟩,⟨Z486,(R (R (R Z1548 u90 90) u96 96) u126 126),Z2904,Z3999⟩,⟨Z678,(R u37 Z1910 37),Z3337,Z4094⟩,⟨Z944,Z2345,Z3749,Z944⟩⟩,⟨⟨Z141,Z1221,Z2661,Z3935⟩,⟨Z534,Z1591,(R u57 Z3000 57),Z4021⟩,⟨Z762,(R u101 Z1995 101),Z3491,(R (R Z4112 u100 100) u126 126)⟩,⟨Z989,Z2398,Z3813,Z989⟩⟩,⟨⟨Z288,(R Z1362 u28 28),Z2764,Z3955⟩,⟨Z558,(R u101 (R u65 Z1692 65) 101),(R u57 Z3118 57),(R Z4040 u90 90)⟩,⟨(R u32 Z796 32),Z2057,Z3540,(R Z4138 u124 124)⟩,⟨(R u21 Z1044 21),Z2424,Z3860,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1107 85),(R Z2563 u58 58),Z3897⟩,⟨(R u1 Z408 1),(R u32 Z1504 32),Z2840,(R Z3979 u126 126)⟩,⟨Z645,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z4063 u126 126)⟩,⟨Z894,(R u44 Z2243 44),Z3619,(R Z4159 u126 126)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1187 32),Z2648,Z3921⟩,⟨(R u106 Z498 106),(R u32 Z1557 32),Z2909,Z4007⟩,⟨Z705,(R u101 Z1934 101),Z3408,(R Z4099 u126 126)⟩,⟨Z957,(R u106 Z2356 106),Z3762,Z957⟩⟩,⟨⟨Z157,(R Z1230 u96 96),Z2665,Z3939⟩,⟨Z543,Z1598,(R u57 Z3010 57),(R Z4026 u114 114)⟩,⟨Z773,(R u101 Z2000 101),Z3501,Z4126⟩,⟨(R Z1014 u28 28),Z2404,Z3823,(R Z1014 u28 28)⟩⟩,⟨⟨Z308,(R Z1366 u28 28),Z2771,(R Z3959 u126 126)⟩,⟨(R u44 Z578 44),(R u106 Z1756 106),(R (R Z3181 u58 58) u64 64),(R Z4045 u90 90)⟩,⟨Z807,(R u122 (R u106 Z2160 106) 122),Z3568,(R Z4142 u114 114)⟩,⟨(R u85 Z1062 85),Z2434,Z3866,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),Z2616,(R Z3906 u100 100)⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1513 32),Z2860,(R Z3984 u90 90)⟩,⟨Z651,(R u101 Z1894 101),Z3318,Z4083⟩,⟨Z903,(R u37 Z2291 37),Z3665,(R Z4163 u126 126)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1196 32),Z2653,Z3926⟩,⟨Z515,(R u32 Z1561 32),(R u57 Z2920 57),(R Z4011 u124 124)⟩,⟨Z724,(R u37 Z1959 37),Z3433,(R Z4104 u100 100)⟩,⟨Z970,(R u106 Z2368 106),Z3778,Z970⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R (R (R Z2697 u100 100) u114 114) u124 124),(R Z3944 u90 90)⟩,⟨Z547,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z3014 57),Z4030⟩,⟨(R u32 Z780 32),Z2028,Z3512,(R Z4130 u124 124)⟩,⟨Z1023,Z2413,Z3829,Z1023⟩⟩,⟨⟨Z334,(R (R Z1389 u89 89) u123 123),(R (R Z2804 u114 114) u126 126),(R Z3964 u90 90)⟩,⟨Z593,Z1773,(R Z3233 u64 64),(R Z4049 u90 90)⟩,⟨Z814,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3574,(R (R Z4146 u114 114) u126 126)⟩,⟨(R u85 Z1068 85),(R Z2459 u64 64),Z3875,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R Z2486 u108 108),Z3880⟩,⟨Z400,(R (R (R Z1442 u90 90) u96 96) u124 124),Z2815,Z3971⟩,⟨(R Z616 u108 108),Z1811,Z3257,Z4056⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2229 44),Z3596,(R Z4151 u124 124)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1143 21),Z2630,Z3914⟩,⟨Z473,Z1518,(R Z2884 u64 64),(R Z3994 u100 100)⟩,⟨(R Z669 u69 69),Z1905,Z3327,(R Z4088 u114 114)⟩,⟨(R (R Z934 u90 90) u114 114),Z2329,Z3725,(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2658,(R Z3932 u114 114)⟩,⟨Z529,Z1572,(R u57 Z2927 57),Z4016⟩,⟨Z748,(R u101 Z1986 101),Z3460,(R Z4109 u100 100)⟩,⟨Z984,Z2390,Z3787,Z984⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1312 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z3951⟩,⟨Z555,(R u37 (R u1 Z1666 1) 37),(R u57 Z3111 57),(R Z4036 u90 90)⟩,⟨(R u32 Z791 32),Z2051,Z3522,Z4135⟩,⟨Z1038,Z2418,Z3854,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),Z2554,Z3886⟩,⟨Z404,(R u85 Z1487 85),Z2832,Z3976⟩,⟨Z621,(R Z1815 u100 100),(R Z3261 u125 125),Z4060⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 Z2240 44),Z3616,(R Z4156 u124 124)⟩⟩,⟨⟨Z88,(R u85 Z1169 85),(R (R Z2644 u113 113) u123 123),Z3918⟩,⟨(R u106 Z489 106),Z1553,Z2906,Z4000⟩,⟨Z684,(R u37 Z1913 37),Z3339,Z4096⟩,⟨Z945,Z2349,Z3752,Z945⟩⟩,⟨⟨Z150,Z1224,Z2662,Z3936⟩,⟨Z539,Z1592,(R u57 Z3001 57),(R Z4022 u100 100)⟩,⟨Z766,(R u101 Z1996 101),Z3495,(R Z4113 u100 100)⟩,⟨Z990,Z2399,Z3814,Z990⟩⟩,⟨⟨Z289,(R Z1363 u28 28),Z2767,Z3956⟩,⟨Z559,(R u101 (R u65 Z1698 65) 101),Z3166,(R Z4041 u90 90)⟩,⟨(R u32 Z797 32),(R Z2060 u100 100),Z3563,(R Z4139 u126 126)⟩,⟨(R u21 Z1045 21),Z2425,Z3861,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1108 85),(R Z2565 u58 58),Z3900⟩,⟨(R u1 Z415 1),Z1507,Z2855,Z3980⟩,⟨Z647,(R u101 Z1889 101),(R (R (R Z3313 u96 96) u124 124) u126 126),Z4064⟩,⟨Z897,(R u44 (R Z2245 u42 42) 44),Z3620,Z4160⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1190 32),Z2649,Z3922⟩,⟨(R u106 Z500 106),(R u32 Z1558 32),Z2910,Z4008⟩,⟨Z719,(R u101 Z1937 101),Z3412,(R Z4100 u126 126)⟩,⟨Z959,Z2359,Z3763,Z959⟩⟩,⟨⟨Z160,(R Z1232 u96 96),Z2667,Z3940⟩,⟨Z544,(R Z1600 u96 96),(R u57 Z3011 57),Z4027⟩,⟨Z775,Z2009,Z3505,Z4127⟩,⟨(R Z1015 u28 28),Z2409,Z3825,(R Z1015 u28 28)⟩⟩,⟨⟨Z309,Z1373,Z2773,Z3960⟩,⟨(R u44 Z583 44),(R (R Z1761 u100 100) u114 114),(R (R Z3184 u58 58) u64 64),(R Z4046 u90 90)⟩,⟨Z808,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3569,(R Z4143 u114 114)⟩,⟨(R u85 Z1064 85),Z2435,Z3868,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1133 21),Z2618,Z3908⟩,⟨Z459,(R u32 Z1514 32),Z2863,Z3985⟩,⟨Z654,(R u101 Z1895 101),Z3321,Z4084⟩,⟨Z906,(R u101 Z2304 101),Z3666,Z4164⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),Z2654,Z3927⟩,⟨Z518,(R u32 Z1562 32),(R u57 Z2922 57),(R Z4012 u124 124)⟩,⟨Z728,(R u37 Z1961 37),Z3434,(R Z4105 u100 100)⟩,⟨Z971,Z2370,Z3780,Z971⟩⟩,⟨⟨Z178,(R u57 Z1248 57),Z2700,Z3945⟩,⟨Z548,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 Z3015 57),(R Z4031 u124 124)⟩,⟨(R u32 Z783 32),Z2030,Z3515,(R Z4131 u126 126)⟩,⟨Z1033,Z2414,Z3830,Z1033⟩⟩,⟨⟨Z335,(R (R Z1390 u89 89) u123 123),Z2806,Z3965⟩,⟨Z597,Z1775,(R Z3234 u64 64),Z4051⟩,⟨Z816,(R (R Z2218 u105 105) u108 108),Z3575,(R Z4147 u114 114)⟩,⟨(R u85 Z1069 85),Z2475,Z3876,(R u85 Z1069 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
