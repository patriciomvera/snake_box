import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 1532077) (lf 131956831289446) (lf 1532077) (lf 1532077)) (lf 13893165199) (lf 9150666052579048063144)) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (lf 92484965266054652776169490) (lf 14967038151) (lf 141303419363565)) (node (node (lf 12282224787) (lf 12080021539) (lf 12282224787) (lf 12282224787)) (lf 139100905971869) (lf 139103322218653) (lf 8523849851)) (node (node (lf 319523) (lf 126456051843126) (lf 319523) (lf 319523)) (lf 15503777927) (lf 1859683) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (node (lf 12685025453) (lf 139654620758136) (lf 12685025453) (lf 12685025453)) (lf 16174948557) (lf 68726792429645)) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (lf 103366241173652) (lf 16711885015) (lf 1007733)) (node (node (lf 10404369013426366930962) (lf 15436374118) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866551) (lf 53332690001951) (lf 14020088513050675216444)) (node (node (lf 99517145063557) (lf 15436636262) (lf 99517145063557) (lf 99517145063557)) (lf 972891882010476680) (lf 1044961022799544484) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3359079) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 14698602707) (lf 62129856897103)) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (lf 8120623145) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 121508719763613) (lf 13087604776) (lf 121508719763613) (lf 121508719763613)) (lf 1597507) (lf 140202833862863) (lf 14093884496544902398014)) (node (node (lf 88858040197222780681601030) (lf 126458065109076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1053962173398220994) (lf 1071983720075411622) (lf 3326251))) (node (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (lf 3288670225) (lf 121510330785941) (lf 9372026984762366017742)) (node (node (lf 14295408773) (lf 100066161770526) (lf 14295408773) (lf 14295408773)) (lf 4094124061) (lf 68725987057741) (lf 8121147447)) (node (node (lf 2214846481) (lf 117659824472116) (lf 2214846481) (lf 2214846481)) (lf 15369674949) (lf 12986944728738600517664) (lf 141304358904033)) (node (node (lf 97318121824421) (lf 126458870415456) (lf 97318121824421) (lf 97318121824421)) (lf 15906480269) (lf 136905372803303) (lf 3473729)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1925295) (lf 16107044971) (lf 1925295) (lf 1925295)) (lf 1712209) (lf 876643)) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (lf 12550856883) (lf 66526426882133) (lf 141303419347177)) (node (node (lf 14429905031) (lf 548899) (lf 14429905031) (lf 14429905031)) (lf 1564735) (lf 9298167940976811344076) (lf 8523833403)) (node (node (lf 1368227) (lf 136351656640566) (lf 1368227) (lf 1368227)) (lf 14564253893) (lf 1876069) (lf 3514795))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 16175079633) (lf 132507057823949)) (node (node (lf 7674638256168252850312) (lf 126453501706256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 16711885013) (lf 974899)) (node (node (lf 837756402579759250) (lf 1925283) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551833759) (lf 52232909938719) (lf 141304224768189)) (node (node (lf 125906229502117) (lf 1925315) (lf 125906229502117) (lf 125906229502117)) (lf 1044953874766004360) (lf 61029942616135) (lf 3522847))) (node (node (node (lf 1368199) (lf 3309933) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 1744981) (lf 69826438291535)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (lf 991273) (lf 14832853147) (lf 8121131109)) (node (node (lf 8117414155484147122316) (lf 125355600674856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 811075) (lf 140202699612319) (lf 141304358985951)) (node (node (lf 100616656707719) (lf 138552693194836) (lf 100616656707719) (lf 100616656707719)) (lf 7315529805) (lf 57731273498665) (lf 3391797))) (node (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (lf 97318524493969) (lf 990910679573217428) (lf 9372022478413690945710)) (node (node (lf 117110136348821) (lf 117658348077086) (lf 117110136348821) (lf 117110136348821)) (lf 4094074925) (lf 68725718556701) (lf 7986798679)) (node (node (lf 53328528777233) (lf 12080472116) (lf 53328528777233) (lf 53328528777233)) (lf 125908377182341) (lf 123710025212065) (lf 141303956250849)) (node (node (lf 792726454291169416) (lf 136354475212896) (lf 792726454291169416) (lf 792726454291169416)) (lf 7449747535) (lf 136904835915945) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 16912449643) (lf 3288703013) (lf 3288703013)) (lf 62128917192721) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187621) (lf 14564384981) (lf 141303419314353)) (node (node (lf 1777813) (lf 14228414548) (lf 1777813) (lf 1777813)) (lf 4228309039) (lf 9298154428528259072156) (lf 16980598971)) (node (node (lf 55528357437477) (lf 14228676692) (lf 55528357437477) (lf 55528357437477)) (lf 14027382921) (lf 107598678076773038304280644) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 8855446076609906966672) (lf 132507057627309)) (node (node (lf 10109185075051814354963) (lf 138548129792016) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 12282388647) (lf 1843417) (lf 811091)) (node (node (lf 51131384569883) (lf 16644333688) (lf 51131384569883) (lf 51131384569883)) (lf 1144019320927797406) (lf 69825364418591) (lf 1153060609606910172)) (node (node (lf 8412490009117514285188) (lf 16644595832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679555) (lf 131407277777095) (lf 3211559))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (lf 8781505959783715618958) (lf 48933972254741) (lf 132507192058063)) (node (node (lf 14295408787) (lf 131951865233436) (lf 14295408787) (lf 14295408787)) (lf 12819341499) (lf 1810525) (lf 8389566549)) (node (node (lf 10551960982613844549646) (lf 131952670539816) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1859779) (lf 9371954918371161194654) (lf 1153061709118423230)) (node (node (lf 127005875298439) (lf 126458199326806) (lf 127005875298439) (lf 127005875298439)) (lf 7315496973) (lf 66528037642341) (lf 3359031))) (node (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833321) (lf 1761367) (lf 62129856716849)) (node (node (lf 1499283) (lf 10604077086) (lf 1499283) (lf 1499283)) (lf 8389107757) (lf 139103322218715) (lf 13872496543863466164312)) (node (node (lf 10805829777) (lf 138550545711156) (lf 10805829777) (lf 10805829777)) (lf 56630687883271) (lf 141302345474257) (lf 1157564758855909600)) (node (node (lf 1044931881915957384) (lf 15301697636) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5302181903) (lf 132506789388457) (lf 3260743)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (lf 14027448465) (lf 62129722662989)) (node (node (lf 113811198713999) (lf 92368640737296) (lf 113811198713999) (lf 113811198713999)) (lf 103915996995749) (lf 136904298930391) (lf 9445818464107209818288)) (node (node (lf 118757994430600) (lf 15033720928) (lf 118757994430600) (lf 118757994430600)) (lf 8523341871) (lf 69825498701915) (lf 9372081034554964132026)) (node (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15638143173) (lf 128108474179749) (lf 3227925))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 6107619411) (lf 9298240007368015970476)) (node (node (lf 1466515) (lf 92369446043676) (lf 1466515) (lf 1466515)) (lf 3691421737) (lf 6376104027) (lf 2056419)) (node (node (lf 103914654638235) (lf 17046986878) (lf 103914654638235) (lf 103914654638235)) (lf 516145) (lf 140202833862875) (lf 1153060608667254972)) (node (node (lf 56628540153895) (lf 17047249022) (lf 56628540153895) (lf 56628540153895)) (lf 1794255) (lf 1071984270166999238) (lf 3162411))) (node (node (node (lf 11342520455) (lf 3482023) (lf 11342520455) (lf 11342520455)) (lf 7583703087) (lf 102762974708232082422267924) (lf 132507191861423)) (node (node (lf 10537312389) (lf 10603487262) (lf 10537312389) (lf 10537312389)) (lf 12819325083) (lf 51133398294557) (lf 7852433461)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (lf 11953940561512599404548) (lf 1843297) (lf 141304359002353)) (node (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (lf 14832738501) (lf 132506789404901) (lf 3350935))) (node (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (lf 1080961229026328720) (lf 12618104422856315822162) (lf 13577312605488510795824)) (node (node (lf 1761439) (lf 138549069316126) (lf 1761439) (lf 1761439)) (lf 139100906021045) (lf 123709890928845) (lf 17181909208)) (node (node (lf 15100813457) (lf 116560447045686) (lf 15100813457) (lf 15100813457)) (lf 15503843527) (lf 9445746397716005191888) (lf 3195139)) (node (node (lf 876603) (lf 138553766936676) (lf 876603) (lf 876603)) (lf 14966989007) (lf 16712081641) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 1925293) (lf 136354877866086) (lf 1925293) (lf 1925293)) (lf 16040845519) (lf 1925227)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282405043) (lf 999917878962176198) (lf 132507192107217)) (node (node (lf 14429905043) (lf 12080930868) (lf 14429905043) (lf 14429905043)) (lf 139100905906333) (lf 139103053717709) (lf 8389615707)) (node (node (lf 417827) (lf 12214689846) (lf 417827) (lf 417827)) (lf 127008023109831) (lf 6913040483) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (node (lf 11879686285) (lf 139654889193596) (lf 11879686285) (lf 11879686285)) (lf 14027432081) (lf 68726792429613)) (node (node (lf 6493974569610265067656) (lf 117657408552976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 99517749035156) (lf 15101272277) (lf 958547)) (node (node (lf 102815008792731) (lf 876579) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866527) (lf 53332689936415) (lf 14020088513050138345532)) (node (node (lf 125906229469349) (lf 876611) (lf 125906229469349) (lf 125906229469349)) (lf 1044949476048404616) (lf 1062975421309026468) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3408231) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 14430134419) (lf 62129856897071)) (node (node (lf 46732801122323) (lf 116558702215196) (lf 46732801122323) (lf 46732801122323)) (lf 434217) (lf 14967087323) (lf 1728691)) (node (node (lf 121506572181645) (lf 116559507521576) (lf 121506572181645) (lf 121506572181645)) (lf 565315) (lf 123710025097375) (lf 14093884496544365527102)) (node (node (lf 100617059377319) (lf 15772319828) (lf 100617059377319) (lf 100617059377319)) (lf 1679437) (lf 1908841) (lf 3391789))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (lf 7583703081) (lf 121510599237829) (lf 9372026984762366017710)) (node (node (lf 14295670933) (lf 10603749406) (lf 14295670933) (lf 14295670933)) (lf 8389107771) (lf 68725987057693) (lf 8523800679)) (node (node (lf 53328528793617) (lf 123157382692916) (lf 53328528793617) (lf 53328528793617)) (lf 14295801989) (lf 12986944728738600452128) (lf 141304224751857)) (node (node (lf 92919941079177) (lf 15033262176) (lf 92919941079177) (lf 92919941079177)) (lf 1695823) (lf 16175145191) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 1532067) (lf 16108052592) (lf 1532067) (lf 1532067)) (lf 62128917192783) (lf 1007723)) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (lf 12282388627) (lf 66526963769431) (lf 141303419347121)) (node (node (lf 963870386419810438) (lf 1597475) (lf 963870386419810438) (lf 963870386419810438)) (lf 4228341815) (lf 8265136760400524181660) (lf 114248139091603012690067514)) (node (node (lf 1466531) (lf 138550679928886) (lf 1466531) (lf 1466531)) (lf 15637995717) (lf 59930162520133) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 15101206673) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 15771762704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405351) (lf 1777877) (lf 1007715)) (node (node (lf 981886983952621714) (lf 16107044899) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551768223) (lf 69825364451359) (lf 141304224653501)) (node (node (lf 125905692565637) (lf 16107044931) (lf 125905692565637) (lf 125905692565637)) (lf 876623) (lf 108203214782563847118798918) (lf 3178789))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (lf 12819226767) (lf 48933972369477) (lf 69826438291503)) (node (node (lf 10182836931262867980292) (lf 126454307012636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1405189058061565992) (lf 14967070931) (lf 8121131093)) (node (node (lf 8117414157133615890572) (lf 126455112319016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1614019) (lf 140202699579599) (lf 140203773386943)) (node (node (lf 127005875314855) (lf 139652204838996) (lf 127005875314855) (lf 127005875314855)) (lf 7315497029) (lf 66528037642343) (lf 3424565))) (node (node (node (lf 11342585993) (lf 3473785) (lf 11342585993) (lf 11342585993)) (lf 132503030849705) (lf 972894631594852500) (lf 1974385)) (node (node (lf 117110136283269) (lf 123155906297886) (lf 117110136283269) (lf 117110136283269)) (lf 4094074909) (lf 105181121531399715726917660) (lf 7986798647)) (node (node (lf 6509830173) (lf 15772057652) (lf 6509830173) (lf 6509830173)) (lf 8412670172895966150788) (lf 123710025113761) (lf 1157564759124410608)) (node (node (lf 1044931881915957412) (lf 138553498501216) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436465167) (lf 15638257833) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 4094042157) (lf 16913358972) (lf 4094042157) (lf 4094042157)) (lf 12396716465226540220432) (lf 2056427)) (node (node (lf 87420906365063) (lf 85771570872336) (lf 87420906365063) (lf 87420906365063)) (lf 29140480991253) (lf 136903762043093) (lf 9445818464107210014928)) (node (node (lf 1319049) (lf 14362001443) (lf 1319049) (lf 1319049)) (lf 4228309023) (lf 9298167940976408625308) (lf 17114816731)) (node (node (lf 55528894308389) (lf 14362001475) (lf 55528894308389) (lf 55528894308389)) (lf 14564335813) (lf 107598678076773038304280612) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 1728595) (lf 139104127590605)) (node (node (lf 1220755) (lf 86871887822876) (lf 1220755) (lf 1220755)) (lf 12819292327) (lf 16711950553) (lf 811059)) (node (node (lf 51131384602653) (lf 16912449571) (lf 51131384602653) (lf 51131384602653)) (lf 516157) (lf 69825364353055) (lf 1153060609606910140)) (node (node (lf 8412526040113556504708) (lf 16912449603) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1794253) (lf 131407277777063) (lf 3227943))) (node (node (node (lf 9731907719) (lf 3408241) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 102762974726248130400632900) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 136349911810076) (lf 99516339626131) (lf 99516339626131)) (lf 12685107379) (lf 53332555817045) (lf 8389566517)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 9371954918371161129118) (lf 1153061708313116862)) (node (node (lf 6715398561535624495238) (lf 14362173526) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14027432133) (lf 62129454227497) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 52232775721031) (lf 62129722499121)) (node (node (lf 1761427) (lf 15771877406) (lf 1761427) (lf 1761427)) (lf 8389107741) (lf 139103053766869) (lf 141303956185305)) (node (node (lf 15100813471) (lf 139650057355316) (lf 15100813471) (lf 15100813471)) (lf 12027664488512300269574) (lf 123709890896033) (lf 1157563659344281824)) (node (node (lf 1044931881915941000) (lf 15772450916) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7449862223) (lf 16712016101) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 7315234829) (lf 138554572243056) (lf 7315234829) (lf 7315234829)) (lf 132506252353743) (lf 62129722662957)) (node (node (lf 113811198828687) (lf 98965710602256) (lf 113811198828687) (lf 113811198828687)) (lf 99517816152213) (lf 15101272279) (lf 9445818464106941382832)) (node (node (lf 17044376608787) (lf 15301640227) (lf 17044376608787) (lf 17044376608787)) (lf 8523341855) (lf 53332690034719) (lf 2072701)) (node (node (lf 99517413531813) (lf 15301640259) (lf 99517413531813) (lf 99517413531813)) (lf 14564237449) (lf 130307497435301) (lf 3326235))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (lf 7449468943) (lf 14430150867) (lf 9298226494919463764140)) (node (node (lf 1728659) (lf 98966515908636) (lf 1728659) (lf 1728659)) (lf 8120623157) (lf 8255152219) (lf 2056403)) (node (node (lf 103914386186381) (lf 98967321215016) (lf 103914386186381) (lf 103914386186381)) (lf 499761) (lf 123710025195679) (lf 2089087)) (node (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (lf 1925327) (lf 1071984270166999206) (lf 3195179))) (node (node (node (lf 9731907717) (lf 3506545) (lf 9731907717) (lf 9731907717)) (lf 62125695688721) (lf 102762974726246480931749908) (lf 140203773452495)) (node (node (lf 12147990677) (lf 10940039198) (lf 12147990677) (lf 12147990677)) (lf 9224227824150620029082) (lf 53332555767885) (lf 8523817079)) (node (node (lf 18144022470673) (lf 12080144436) (lf 18144022470673) (lf 18144022470673)) (lf 14295867589) (lf 53332555735073) (lf 141304359002337)) (node (node (lf 26940786663461) (lf 138552827412566) (lf 26940786663461) (lf 26940786663461)) (lf 15906480325) (lf 136904835916005) (lf 3375425))) (node (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (lf 1466419) (lf 12618104419557713788998) (lf 13577312605488242360368)) (node (node (lf 1499271) (lf 139648580960286) (lf 1499271) (lf 1499271)) (lf 139100906021021) (lf 139103322218709) (lf 16712007896)) (node (node (lf 1008894837821505680) (lf 117659958689846) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13893165191) (lf 9445746397716005191840) (lf 3227907)) (node (node (lf 10994736881380318609442) (lf 139653278580836) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 16040730831) (lf 136905372803241) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 1433763) (lf 138553901154406) (lf 1433763) (lf 1433763)) (lf 16040714383) (lf 893035)) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550840499) (lf 1777753) (lf 132507192074449)) (node (node (lf 12282224775) (lf 12214255651) (lf 12282224775) (lf 12282224775)) (lf 851282596235411612) (lf 121510330736797) (lf 8389615675)) (node (node (lf 811043) (lf 15772074038) (lf 811043) (lf 811043)) (lf 8486466157489704943750) (lf 15504023779) (lf 3416479))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 132506252353741) (lf 110016824868412175078228012)) (node (node (lf 7674566190327676371080) (lf 123154966773776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 136904298930389) (lf 1007735)) (node (node (lf 120407194837147) (lf 1925155) (lf 120407194837147) (lf 120407194837147)) (lf 105015642808479) (lf 69825498701855) (lf 14020088509751603462204)) (node (node (lf 125905424130181) (lf 1925187) (lf 125905424130181) (lf 125905424130181)) (lf 1044953874094915720) (lf 1062977070777794724) (lf 3408159))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (lf 12819226791) (lf 14698569875) (lf 69826572574799)) (node (node (lf 46731190509573) (lf 117658213859356) (lf 46731190509573) (lf 46731190509573)) (lf 991285) (lf 14832853203) (lf 137454121795762)) (node (node (lf 6936696433977169445004) (lf 117659019165736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 581699) (lf 140202833862815) (lf 14093884494345342271550)) (node (node (lf 96218610196615) (lf 131955623329876) (lf 96218610196615) (lf 96218610196615)) (lf 5436448837) (lf 62129454243941) (lf 3277107))) (node (node (node (lf 11342520453) (lf 3408249) (lf 11342520453) (lf 11342520453)) (lf 62125695639569) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860085) (lf 68725718556749) (lf 8523800663)) (node (node (lf 6509830175) (lf 125356405981236) (lf 6509830175) (lf 6509830175)) (lf 15369543813) (lf 12986944728738332016672) (lf 141304224751841)) (node (node (lf 128104447402149) (lf 15772418144) (lf 128104447402149) (lf 128104447402149)) (lf 5436465223) (lf 132506789404841) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430754) (lf 16643981419) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 62127843434513) (lf 1941739)) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (lf 12550824083) (lf 66526963769429) (lf 132507057660081)) (node (node (lf 1319061) (lf 1335363) (lf 1319061) (lf 1319061)) (lf 4228341791) (lf 9298167940976811344028) (lf 17114833147)) (node (node (lf 1859747) (lf 139650191573046) (lf 1859747) (lf 1859747)) (lf 14564335815) (lf 59930430971973) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 16174948497) (lf 139104396091597)) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (lf 11437512784544503578662) (lf 16711885013) (lf 1007699)) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (lf 860289795624386718) (lf 69825364418639) (lf 141304224522429)) (node (node (lf 125906229436549) (lf 16107724912) (lf 125906229436549) (lf 125906229436549)) (lf 12175328519692063703106) (lf 108203214782563847118798886) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 51133264076869) (lf 110620845065368920025317422)) (node (node (lf 10537312403) (lf 10469859356) (lf 10537312403) (lf 10537312403)) (lf 4228358203) (lf 14698569883) (lf 8121131061)) (node (node (lf 1302559) (lf 11275165736) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 140202699514015) (lf 1153061709118554334)) (node (node (lf 127004935774343) (lf 123159664394326) (lf 127004935774343) (lf 127004935774343)) (lf 5167947789) (lf 62129454243881) (lf 3506485))) (node (node (node (lf 1384585) (lf 3506553) (lf 1384585) (lf 1384585)) (lf 132503030849681) (lf 990909030104334484) (lf 62129856946281)) (node (node (lf 7822230220957683957892) (lf 125354929586206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8389107765) (lf 105181121517887267174711324) (lf 7986667575)) (node (node (lf 6509830161) (lf 131953475846196) (lf 6509830161) (lf 6509830161)) (lf 1630279) (lf 141302345490593) (lf 1157564759124410592)) (node (node (lf 8560081976655523119240) (lf 139653010145376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6375989319) (lf 136905372803301) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 17046683755) (lf 4094009381) (lf 4094009381)) (lf 15101206735) (lf 1941613)) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (lf 3557072917) (lf 14564384981) (lf 9445818464107210014896)) (node (node (lf 1777825) (lf 14362632278) (lf 1777825) (lf 1777825)) (lf 8523341879) (lf 1826911) (lf 17114816699)) (node (node (lf 55528894341157) (lf 14362894422) (lf 55528894341157) (lf 55528894341157)) (lf 15638077637) (lf 107598678058756990325784612) (lf 3490067))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 5839167571) (lf 139104127590573)) (node (node (lf 10403094675) (lf 10469269532) (lf 10403094675) (lf 10403094675)) (lf 104465887019174) (lf 2040025) (lf 679987)) (node (node (lf 85837127663781805736280084) (lf 16912769148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228358193) (lf 105785658228184424664121374) (lf 1153060609606779068)) (node (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 128108608413863) (lf 3260711))) (node (node (node (lf 11342520455) (lf 3441009) (lf 11342520455) (lf 11342520455)) (lf 62125695688745) (lf 102762089264516544363790356) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 138548935098396) (lf 117108525670547) (lf 117108525670547)) (lf 12685107355) (lf 68725987057755) (lf 7852564565)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 55531042086981) (lf 9371954918370892693662) (lf 1148555359906676926)) (node (node (lf 8486285992611741450374) (lf 15772336214) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832771277) (lf 66527500738601) (lf 3326265))) (node (node (node (lf 42333143965709) (lf 3309947) (lf 42333143965709) (lf 42333143965709)) (lf 132503030800529) (lf 103367511432038939215151174) (lf 13577312605488510992464)) (node (node (lf 1302663) (lf 131951999451166) (lf 1302663) (lf 1302663)) (lf 68723570810909) (lf 121510733455517) (lf 140754200363224)) (node (node (lf 10805813393) (lf 12214362166) (lf 10805813393) (lf 10805813393)) (lf 12027736546106338197510) (lf 141302345474209) (lf 3162371)) (node (node (lf 876589) (lf 131956697071716) (lf 876589) (lf 876589)) (lf 7449731087) (lf 136904835899561) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3391835) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90673421238059478307602444) (lf 139654083887216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 123709085573265) (lf 68727060930637)) (node (node (lf 927837190414786694) (lf 100065222246416) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996881045) (lf 16711885015) (lf 9445818463007429755056)) (node (node (lf 32437673631771) (lf 15302156388) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705567) (lf 53332690001999) (lf 14020088513050675347548)) (node (node (lf 95119098552453) (lf 15302418532) (lf 95119098552453) (lf 95119098552453)) (lf 15638143185) (lf 1062977070778040516) (lf 3391773))) (node (node (node (lf 4765048839) (lf 3457381) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 14698586323) (lf 1957999)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (lf 450601) (lf 8255168603) (lf 2056371)) (node (node (lf 103914654638229) (lf 100066832859176) (lf 103914654638229) (lf 103914654638229)) (lf 499745) (lf 123710025162959) (lf 14093884496544902529118)) (node (node (lf 56628003266567) (lf 123159530176596) (lf 56628003266567) (lf 56628003266567)) (lf 1794243) (lf 1044962122311188646) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3359091) (lf 92918464454789) (lf 92918464454789)) (lf 3288702993) (lf 102762974726248130400518164) (lf 140203773452463)) (node (node (lf 14295474325) (lf 92369580261406) (lf 14295474325) (lf 14295474325)) (lf 1548349) (lf 68725987057749) (lf 8121147495)) (node (node (lf 2214846493) (lf 13087703092) (lf 2214846493) (lf 2214846493)) (lf 15369609413) (lf 12986944728738600517712) (lf 141304358969585)) (node (node (lf 2751782949) (lf 139652339056726) (lf 2751782949) (lf 2751782949)) (lf 15906611405) (lf 15638257893) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 12618104422856315822150) (lf 13577312604388730732592)) (node (node (lf 1761415) (lf 11274616867) (lf 1761415) (lf 1761415)) (lf 103915996946589) (lf 123709890928797) (lf 140754200363224)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (lf 15503909063) (lf 9445746397715736690848) (lf 3252619)) (node (node (lf 1433773) (lf 15435915366) (lf 1433773) (lf 1433773)) (lf 14966972615) (lf 16175145129) (lf 3342667))))) (node (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 1532079) (lf 139653412798566) (lf 1532079) (lf 1532079)) (lf 8781650092566125265038) (lf 909419)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 53332287348821) (lf 132507191877809)) (node (node (lf 14429905055) (lf 12215148598) (lf 14429905055) (lf 14429905055)) (lf 1135011022429847708) (lf 139103053717661) (lf 8523833435)) (node (node (lf 1351843) (lf 131953610063926) (lf 1351843) (lf 1351843)) (lf 14027382981) (lf 8634112179769926238370) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 123709085556881) (lf 139104396091621)) (node (node (lf 7674638247921714299016) (lf 125353990062096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241058964) (lf 15101272277) (lf 974931)) (node (node (lf 120407060603027) (lf 1335403) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 69825364451415) (lf 141304224768221)) (node (node (lf 99517413499013) (lf 1597547) (lf 99517413499013) (lf 99517413499013)) (lf 1044953874766020744) (lf 1892455) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 8043744303020015894674) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (lf 8120606761) (lf 16846135515) (lf 8389599349)) (node (node (lf 8117288054694580748428) (lf 123156577386536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 680003) (lf 140202699612375) (lf 141304358985967)) (node (node (lf 127005338443943) (lf 136353669906516) (lf 127005338443943) (lf 127005338443943)) (lf 6241787981) (lf 66527500755045) (lf 3309875))) (node (node (node (lf 11342585993) (lf 3424633) (lf 11342585993) (lf 11342585993)) (lf 7583703057) (lf 990910679573217476) (lf 9372026984762365821102)) (node (node (lf 117108525670533) (lf 116558836432926) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860061) (lf 51132995575837) (lf 8523800631)) (node (node (lf 2214830097) (lf 126455917625396) (lf 2214830097) (lf 2214830097)) (lf 117111747289221) (lf 12986944727638820388896) (lf 141304224686305)) (node (node (lf 128104984289445) (lf 131956428636256) (lf 128104984289445) (lf 128104984289445)) (lf 6376005711) (lf 16712016103) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 16644923512) (lf 1417261) (lf 1417261)) (lf 62128917192781) (lf 1958123)) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (lf 1482805) (lf 123709622509781) (lf 141303419314385)) (node (node (lf 1220745) (lf 1597603) (lf 1220745) (lf 1220745)) (lf 8523341883) (lf 9298167940976811278492) (lf 16980599003)) (node (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (lf 15638077639) (lf 59930162274341) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 132506252353681) (lf 139104396091565)) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (lf 12819292339) (lf 16711950553) (lf 1007667)) (node (node (lf 51129237069845) (lf 16643981347) (lf 51129237069845) (lf 51129237069845)) (lf 1144019321196298398) (lf 52232641437727) (lf 139104127525053)) (node (node (lf 6641602578041397330052) (lf 16643981379) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1695949) (lf 108203214755541699262988326) (lf 3260709))) (node (node (node (lf 1188959098322862084) (lf 3309935) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452239) (lf 51133264076821) (lf 140203907735783)) (node (node (lf 12147925139) (lf 15771861020) (lf 12147925139) (lf 12147925139)) (lf 94905178124558541550665754) (lf 9224371956933029675162) (lf 8389566565)) (node (node (lf 10551960982613844549658) (lf 15771959336) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 1728707) (lf 8265145767599913156766) (lf 1153061709118554302)) (node (node (lf 127005875364007) (lf 125358687682646) (lf 127005875364007) (lf 127005875364007)) (lf 7315628109) (lf 66527500754985) (lf 3522869))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 990910679573102740) (lf 62129856913457)) (node (node (lf 1302675) (lf 126454441230366) (lf 1302675) (lf 1302675)) (lf 4094009373) (lf 123709890978005) (lf 2039929)) (node (node (lf 10805829789) (lf 136351522422836) (lf 10805829789) (lf 10805829789)) (lf 56630687948871) (lf 123709890961617) (lf 1157564759124345056)) (node (node (lf 1044928033423917192) (lf 126459138850916) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7449731143) (lf 16175145189) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 17047576702) (lf 3020201997) (lf 3020201997)) (lf 16174948559) (lf 68727060930661)) (node (node (lf 96217938927759) (lf 10939924496) (lf 96217938927759) (lf 96217938927759)) (lf 93091568025196665124454420) (lf 15101272279) (lf 8892402629997261095088)) (node (node (lf 1777801) (lf 15033172003) (lf 1777801) (lf 1777801)) (lf 4228243487) (lf 53332690034775) (lf 16846119099)) (node (node (lf 88253503491431971867082756) (lf 15033172035) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14027366537) (lf 130307766132901) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 6107603027) (lf 8855504637150434525356)) (node (node (lf 1269907) (lf 10940022812) (lf 1269907) (lf 1269907)) (lf 450613) (lf 1794139) (lf 111830139851395718072385586)) (node (node (lf 85837127663781805736230924) (lf 17046683683) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228358177) (lf 123710025195735) (lf 1139548160517701820)) (node (node (lf 56628003282983) (lf 17046683715) (lf 56628003282983) (lf 56628003282983)) (lf 1695939) (lf 131407143297191) (lf 3522857))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 3288719377) (lf 102762974726248130400632852) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 139648446742556) (lf 117110136283283) (lf 117110136283283)) (lf 16845873339) (lf 68725718605909) (lf 7852564533)) (node (node (lf 8191210140627843104910) (lf 139649252048936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 55531042021381) (lf 9371950412022486253726) (lf 141304359002361)) (node (node (lf 8486322024707295297670) (lf 131955757547606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15906513101) (lf 66528037642281) (lf 3522875))) (node (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1080961229026328744) (lf 12617996333166656897094) (lf 13577312605488510992432)) (node (node (lf 1499295) (lf 136350046027806) (lf 1499295) (lf 1499295)) (lf 103916399665309) (lf 139103053766813) (lf 17181909224)) (node (node (lf 15100813469) (lf 13087719478) (lf 15100813469) (lf 15100813469)) (lf 14430101703) (lf 141302345375905) (lf 3187075)) (node (node (lf 876591) (lf 136354743648356) (lf 876591) (lf 876591)) (lf 14027448519) (lf 15638241449) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 15101206733) (lf 68727060930605)) (node (node (lf 927837191354310790) (lf 13087408144) (lf 927837191354310790) (lf 927837191354310790)) (lf 103366241173668) (lf 1777879) (lf 974965)) (node (node (lf 50029859676187) (lf 15435874339) (lf 50029859676187) (lf 50029859676187)) (lf 69823216672799) (lf 69825498701911) (lf 14020088513050675347516)) (node (node (lf 125905692598437) (lf 15435874371) (lf 125905692598437) (lf 125905692598437)) (lf 1044953874766020804) (lf 1062977070778040484) (lf 3440925))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 14295916691) (lf 69826572574823)) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (lf 991287) (lf 6376087579) (lf 1859795)) (node (node (lf 121506840682637) (lf 11274838056) (lf 121506840682637) (lf 121506840682637)) (lf 1441185969645944864) (lf 140202833862871) (lf 14093884496544902529086)) (node (node (lf 56628540137479) (lf 125358553464916) (lf 56628540137479) (lf 56628540137479)) (lf 1925339) (lf 1071984270166769830) (lf 3309867))) (node (node (node (lf 9731907717) (lf 3391859) (lf 9731907717) (lf 9731907717)) (lf 7583703085) (lf 121510330785989) (lf 140203773255855)) (node (node (lf 12147925125) (lf 98966650126366) (lf 12147925125) (lf 12147925125)) (lf 4094124085) (lf 53332555767837) (lf 8121147479)) (node (node (lf 53328528793629) (lf 116560312827956) (lf 53328528793629) (lf 53328528793629)) (lf 13758931077) (lf 106389051217826615441096736) (lf 141304358969569)) (node (node (lf 89464347790445215167578120) (lf 125359358771296) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14832738445) (lf 128108608659625) (lf 3440961))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 12618104422856248672326) (lf 132507192107241)) (node (node (lf 1761463) (lf 11275624488) (lf 1761463) (lf 1761463)) (lf 139100905971885) (lf 139103322218701) (lf 2056315)) (node (node (lf 303139) (lf 125356540198966) (lf 303139) (lf 303139)) (lf 14430036103) (lf 9445746396616225063072) (lf 3293443)) (node (node (lf 1417379) (lf 15772467302) (lf 1417379) (lf 1417379)) (lf 16040714439) (lf 16712016041) (lf 3178833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24f2385c60b0e15 0x25f2512c2c9057e 0x261a513c97b0916 0x26f2514c9810b96) (w 0x2732515c9bb0916 0x28ae515848d0912 0xbac39b850711a5 0x16c00e4a2d85ba)) (q (w 0x684153405180a2 0x1c043a04a2f81ca 0x28ce373831f1463 0x1d0251ac43508f1) (w 0xe8a51bc6a70d5a 0x18c00e4a398bd6 0x21ec41c4a3b80ae 0x11da51fc853147b))) (q (q (w 0x120a23bc47d0d4e 0x221c408447d8a96 0x1f4644387d09483 0x20ac521c87b10f1) (w 0x291e2b0871d148b 0x1cfa524c6c10b75 0x2540534a4b8c7e 0x1d3204ac3c1010e)) (q (w 0xb540954a4d8d76 0xf020a3c1470296 0x11a2527c5410a72 0x294e3988a518d76) (w 0x7252ac70d0e61 0x221252bc0cf01be 0x296e43b8a59910e 0x1b9429887210e82)))) (q (q (q (w 0x3d400e4a5d8e02 0xd8c2354a5f81de 0x1aec531c0eb14c3 0x299e521885294cb) (w 0x16aa3dac84d0f69 0x12a44af4a698b06 0x12ac4e34a6b92de 0x12c44f44a6d896a)) (q (w 0x21ec3ce4a6f896a 0x29c6255895e8f3b 0x29ce442888710c5 0x1bf253ac0e308d1) (w 0x221c4024a778bfe 0x21ec3ee4a799022 0x1e4c43987f494f7 0x1c3439a4793875a))) (q (q (w 0x29fe443882894fb 0x29e422c4a81910a 0x1b2c2448a8388ea 0x217435b4a85886a) (w 0x1d5c37e485d8f1a 0x1c3417f8734950f 0x12ac4de4a898eb6 0x216440b4a8b8962)) (q (w 0x1d7437c4a8d908e 0x2a4643d8806951f 0x17dc2ce4a939056 0x29fe53f8810952b) (w 0x72c2de4a9788ea 0x2a6e1be85bc9533 0x158c418c8331061 0x21a44044a9d911e))))) (q (q (q (q (w 0x4dc22d879f1013 0x2a7e356873c8f3f 0x1cca550c35b08cd 0x12ac4bc4aa38e1a) (w 0x2a9e18a8740954b 0x1f6a542c6df1509 0x1d6c53e4aa9910e 0x2ab62e389de9557)) (q (w 0x1bf2557c88710ed 0x38c4614ab18bf2 0x12d44b74ab39176 0x2ade1ad846e956b) (w 0x15fa55cc3e10e6d 0x19ec4a84abb8852 0x2af62e185f90bfe 0x2afe4a180e31275))) (q (q (w 0x25e2560c88710a1 0x1bea561c95901c6 0x38c4e34ac58bfe 0x189c39c4ac792de) (w 0x25cc07189ca9593 0x2b3643d88529597 0x2712567ca3f0cf9 0x1fea568c96d01c6)) (q (w 0x7ec1d687bf104e 0x2b5614382a095a7 0xdfc00e4ad781ae 0x2b6e0cd82a695b3) (w 0x115622a86a308b9 0x11760fd87830f81 0x1cd23e0c04d03dd 0x1b945104add8602)))) (q (q (q (w 0x36c06e895e95bf 0x141c2344ab39566 0x2b8e14182a095c3 0x2b961d283d3074d) (w 0x1f22573c21f0419 0x26c400e47c990f6 0x12d44ec4ae99262 0x21644054aeb893e)) (q (w 0x165422c8aed907a 0x141406a846e95df 0xc041504af186b6 0x2bd6190820c95e7) (w 0x2032554caa91109 0xd3456c4af79066 0x2be62b6873495b3 0x2bee0c3818903dd))) (q (q (w 0x219257ec86910cd 0x221c4204aff9522 0x1d02581c8371603 0x1c3c2674b058e0e) (w 0x2bec2fe892c960f 0x1efe3df81fa9613 0x1cfc560cac11109 0x17ac0e681f09617)) (q (w 0x2c3e1ed8692961b 0xff426183d90781 0x133a588c57d0afe 0x1bc2093c445024e) (w 0x9c40f94b1395fe 0x18bc138869c962b 0x3f4079801c962f 0x236c472801c9633)))))) (q (q (q (q (q (w 0x2c7627181369637 0x2c6658c80ff120d 0x72579c28315e5 0x11da58fc0fb01e2) (w 0x2c7c4c64b218916 0x21a443e4b239372 0x2c9e30b8724964b 0x1b12594c4e30e41)) (q (w 0x141455b4b2b898e 0x2cbe13088a2965b 0x1c7a598c6a50e41 0x1c9c3624b3394b6) (w 0x29ee53d88788e4f 0x28ec59ac0d90231 0x250a59bc0f1163e 0x121437d4b398586))) (q (q (w 0x2cf61b085a09677 0x220a38bc7170d89 0x1bea59fc7210f16 0x21a440a4b418952) (w 0x1d325a2c88b1687 0x21843bd4b478e1a 0x2d2e00487bd1693 0x16742d0822b0c71)) (q (w 0x89411581f2969b 0x1c643624b4f8c72 0xbe417f820c96a3 0x245a487f696a7) (w 0x29143904b49875a 0x69e0d382a296ab 0x164a5abc8610fed 0xa0c1514b598d56)))) (q (q (q (w 0x1b9428f847496b7 0x2d7e319859c96bb 0xa825b0c2dd067d 0xc0c1064b6385ba) (w 0x64c2ca42fb85f6 0x2d9e540874096cb 0x2da618d85250aca 0x16423c0c7830f01)) (q (w 0x201c41c84530d62 0xbcc19f47838f0a 0x2dae14486c49073 0x2b5240cc8331031) (w 0x3945794ad581a6 0x1c8419b8a3096db 0x20a443b888b0ac2 0x204440a878d0f0e))) (q (q (w 0x1c0421a86e508ea 0x1c7219bc4dd0da2 0x1c3c362478d8e02 0x137c063845696df) (w 0x29142b34b718db2 0x2a5e54b856096e7 0x261a5baca930ac1 0xf025bbc97f0c2e)) (q (w 0x1a6c34a83f70c62 0x2d542b04631869a 0x1a6c112869296ab 0x2dee53f856096f3) (w 0x2df63498b790c75 0x1c7a5bfc7150419 0x187c38f4b8194f6 0x2e1620885649707))))) (q (q (q (q (w 0x115a5c3c80910f9 0x21f440687210d5a 0x1f2c3e687870f12 0x1df43bd80088f0f) (w 0x1df636887868ef7 0xa7a19bc51f066d 0x1e2c3db47878506 0x1f2e3c587d28f6f)) (q (w 0x8323e9c2870039 0x1e2c3e74b89838e 0x1f3e5a581fa8f17 0x115a3dec7bd03f5) (w 0x2e2e38e8b4b970e 0xeb25c6c6ab0b21 0xbdc10647f78fee 0x29ec3924b8f85fa))) (q (q (w 0x114c35687209723 0x1e163c2880710f2 0x20bc403c85910ad 0x2e4e2b3867d10af) (w 0x16545cac18f054d 0x9bc10646b18d62 0x2e6601982a0972f 0x1bda5cdc2270541)) (q (w 0x18d42cf4b9d8ec6 0x2e863578740973f 0x1dd63bb87750011 0x2dfa3bbc4df0ac1) (w 0x15243aa4b7f8c26 0x2dec5ae4ba38e26 0x1c343a74b7b8a3e 0x2e9e21a8b5c974b)))) (q (q (q (w 0x725d4c4df1179 0xda42d04bab805a 0x2ebe24986fa975b 0x1f925d8c0370039) (w 0x1e244404b3f967e 0x2ece176871e8f13 0x1c825dac3290ea9 0x29fc2b24bb78d5e)) (q (w 0x147c4ab4bb988ee 0xa2c3624bbb928a 0xc8c3aa4bbd887e 0x185c1798724977f) (w 0x238415e88dc9783 0x263415e89569787 0x251415e897a978b 0x2f2625a86fa978f))) (q (q (w 0xb0c4a24bcb8b6a 0x2f3e25086fa979b 0x23725e8c05b0149 0xadc49e4bd382ca) (w 0x2f5e18d874097ab 0x11d25ecc6170e39 0x91c0514bdb9686 0x2f7e034811897bb)) (q (w 0x1d525f0c07917a1 0x81c38a81d30642 0x1c545df4be38312 0x276123809c977f) (w 0x2cda5f2c06d0231 0x99c19f4b37896a 0x2fa6409847a97cf 0xc1a5f5c2bd12b1))))))) (q (q (q (q (q (q (w 0x2b0433b4bed844e 0x1c045534bef8e7a 0x1bea5f8c6e50a3e 0x10ec2354bf38966) (w 0x2fde443883697eb 0x27a5ebc53117ad 0x2c2c33b4bf9848e 0x2fee24c86f89617)) (q (w 0x1ccc35e821f053d 0x26c0ab4bfd844a 0x2ffe31f873c8137 0x2b4a600c4e908ad) (w 0x2212601c11d023e 0x2b0433d4bf797ee 0x301e434888a980b 0x832252c4a50df1))) (q (q (w 0x2c9441d4c098cba 0x303629e84829817 0x2e661418b990f0d 0x303e22085370905) (w 0x304651a8a7908ad 0x16b438f8aaf1081 0x1bea420c5830c2e 0x304e2578aaf8be6)) (q (w 0x2d2e2748b4b0e41 0x11ea60ac6d10e02 0x1b3c4204c17951a 0xa140d8829e9083) (w 0xcc5744c198402 0xa0c15087870166 0x30761ff86669837 0x20ec2d781dd0b25)))) (q (q (q (w 0x21f443d88691086 0x307e2e4858310f2 0x3086324864b15a5 0x12bc611c5e70df5) (w 0x19dc4348854984b 0x210242ac5ad108a 0x2152420c7010c7e 0x309e2c1863f0c2e)) (q (w 0x37c08c802b0545 0x30ae2988a329853 0x30b60b98c2914bd 0x30be2c98a3f0ced) (w 0x15fa618c6ab0b55 0x20ea619c4ff083e 0x17e4505483b90d2 0x185c0ee8c2e986b))) (q (q (w 0x18fc2c18c270d9e 0x301e6038844984f 0x2712423c859108d 0x3ec0ea4c2f8bf2) (w 0x30de15a8189047a 0x309a61cc0631669 0x2346014c278dc6 0x22c04687ce9877)) (q (w 0x53c0a8811d0236 0x185c38f408d82b6 0x18f41b685c08f9f 0x20f642c883c987b) (w 0xa8c15082d117d9 0x2fb606d82a690b3 0x219a61fc1cf0569 0x219e3788721164a))))) (q (q (q (q (w 0x218a592c6c70e02 0x2ec5d84c419482 0x16ba5d8c46908de 0x29cc3784c4386da) (w 0x1bc4620847894e7 0x311624484351883 0xe82091c12305b5 0x2d1451a4c4786a6)) (q (w 0x1b6c5398a309893 0xa401582a69897 0x1bc457f8456989b 0xd441de8b5095ff) (w 0x1b2c4e44b51869e 0x2eac2354c4f8d8e 0x74a5d5c6c3050e 0x314612282b30092))) (q (q (w 0x2702629c6270e65 0x2b9a62ac9c50c7e 0x31246154ae7847e 0x234a62bc6ed0a62) (w 0x1b4405f80db1802 0x10e02185bc98b3 0x316e07f8995163d 0x11aa622c6df1889)) (q (w 0x31343e94c5d81c6 0x14c462247d38542 0x3186360829e98bf 0x1b041514c638b3e) (w 0x319e21d8c5c98cb 0x300a3c0c7810011 0x56c09a813700e6 0x295c028811898d3)))) (q (q (q (w 0x31ae07d80f100a3 0x14607e80f300a1 0x2762636c6e517ad 0x22146368c6f81fe) (w 0xc6c19f87db110e 0xc1a638c8f70e02 0xc6c52e4c73834e 0x2bd61938af494bb)) (q (w 0xc1a63ac4290d39 0x47c5a44c77840e 0x31e60c782a29693 0x16dc2d98ae5149d) (w 0xb5c0ea874f0ea2 0x26c450781d9040e 0x1c6c14182b518e6 0x1c6c1688c72949f))) (q (q (w 0x31ee0d682a298e7 0x31c46398a4f1441 0x306c14188d305e6 0x43408980fb163e) (w 0x5dc0b981591362 0x2c7a527c2bd1312 0xa0c4d88c1b9852 0x293e15e8989149e)) (q (w 0xd54045811b1691 0x1e9c2ca8151029e 0xf8c4438869106e 0xe1440888150b06) (w 0xdb42f1847f1406 0x283421483a10752 0x10d449789af1362 0xea2408c6d513b2)))))) (q (q (q (q (q (w 0x204621488110b86 0x87240ac4fb1761 0x1f0c046861b00e6 0x1f74443887b0f46) (w 0x204450c833f0fb6 0x283418d86e50a62 0x8764ec892f135e 0x1d3c3e1c2490569)) (q (w 0x271a408c70d064e 0xdc40a89f7043a 0xa8c00f8c7b031e 0x44c07d80ff163e) (w 0x56414189b1021a 0x5dc469817311ee 0x1d1240ac179115e 0x2aa631f833f1552))) (q (q (w 0x83440888151441 0x283c16e82ff05f2 0x287c15e89890506 0x4341504815949e) (w 0xaf44c48283102a 0x262414189b11836 0x5e46354815857a 0x262440a8261115e)) (q (w 0x16b240ac9b1057a 0xe041d34a4f8b06 0x2e6e5cd82a29693 0x205260dc8650de1) (w 0x2c08548158592 0x206423f4c6b801a 0x98c5544c71911e 0x14c418d8aa898fb)))) (q (q (q (w 0x205637c881498ff 0x30a415185751761 0x320631f86769763 0x872641c2dd1729) (w 0xb7446988af04c2 0x5e4089818f006e 0xa8c150815902ee 0x31ec4fb801f1852)) (q (w 0x295c58f84710506 0x3dc47b89b101f6 0x2ec652b8bb0843b 0x18f443c8acd0ced) (w 0xad42748be30e4a 0xb74639830711a6 0xa845cd81770ada 0x286430b86d51852))) (q (q (w 0x27dc3ad8a1f0ec2 0x1d52566c28318f6 0x174c5664c738c7a 0x28843b08a1904c6) (w 0x27dc5d889c7043a 0x3ec58f8a5718f6 0x31bc4d8828303b2 0x22b210ec8150592)) (q (w 0x752130c26304c2 0x81c16882b5184a 0x764456c177060e 0xa845cd80fb0eca) (w 0xb5c36249b18506 0x26a41a7835116a2 0xa844d88c29163e 0x26c63b2875f0506))))) (q (q (q (q (w 0xbcc27486d114b9 0x264447289b5159b 0x36c0718a571182 0x3ec07b87651362) (w 0x69c4568c2891cb 0x26e45918a571732 0xaa40ec80fb11ca 0x20543b2875f0506)) (q (w 0x185c5c041a7843a 0x273c0ac833f0d9e 0xc6c380826305ba 0x37c5cc8c7b1852) (w 0x23a44ed89dd13ae 0xa0c07b80ff18b6 0x8743b487650ebe 0x26220d3c1a7102a))) (q (q (w 0x227210ec2c9057a 0x5640b0811900d2 0x98c15082dd067e 0x2b3445e48ad8636) (w 0x1f6c45680db1586 0x2f0c6368885110e 0x25dc14781d9185a 0x262c3808769130e)) (q (w 0x1d7c15e898d0eca 0x22b60d38815043a 0x31ac0b98a3b0231 0x2396143847112ee) (w 0x221c45e87db1071 0x464442815902ee 0x2f0c01f831b18da 0x7644728a5f003a)))) (q (q (q (w 0x1d944c5870112ee 0x261c131875f131a 0x69c10e8769057a 0x20e64568287102a) (w 0x13a41798a5d1785 0x2b0c45e8a5f0da2 0x76441c80db01be 0x1d7c4c68977051e)) (q (w 0x8743b282bd1316 0xcfa41cc815034e 0xb74367871f14f6 0xa844bf8b7702b2) (w 0xcfa442cc7b1852 0x22f417984e9167e 0x22b6368815902ee 0x1c7c30a85a316ed))) (q (q (w 0xcfc3ee887b10f2 0xb444e82dd02c2 0x46402887d30056 0x221436086d1115a) (w 0x25dc58c80fd14ae 0x1f4e2ba811880a3 0x1444bc8bab14ea 0x2f0c18d88850d86)) (q (w 0x3f407c8b1914ae 0x25dc0ec883912f6 0x26343b2898b0e02 0xaf44c382630ebe) (w 0x20540d3821d0ed2 0x69e3f387e480a3 0x205644887e5867e 0xad241cc31b067d)))))))) (q (q (q (q (q (q (q (w 0x160c2d748798612 0x22b63978698910b 0x14c45eb8b4508f1 0x9da472c6e50e02) (w 0x1c0439049b1843e 0x1441648a6e9477 0x20445a940518ab2 0xd840d84a578506)) (q (w 0x1b1252fc2a308d6 0xc9c61f4a7b8dfe 0x2c7e02482b49633 0xc1a422c8691089) (w 0xa8c37c80db0eca 0xb2449884b3053e 0x7fc0c581870416 0x1b2c622405180a2))) (q (q (w 0x2cfe27d846890d3 0x30025a8c6c71895 0x16e25c0c6d9018e 0x10d46084bab8b0a) (w 0x2f0e016846a9763 0x2f6e445853117b5 0x144608c2c312dd 0x2e4419f4c2d8592)) (q (w 0x12cc37c4b918c2e 0x2f5a625cc2d188b 0x1b9418d8701102a 0x25cc13082f318b7) (w 0xb0c46f88bb12e2 0x312c3af87650ed2 0x5640b9817702f2 0x1c92130cc2d00a2)))) (q (q (q (w 0x1ea23c4c80d0f12 0x2ccc51847a98fce 0x2cce07b88de901b 0x22ec17984e914ba) (w 0x25cc368895d166e 0x1d7c130805112e2 0xb0c6168c4b0eca 0x259c613896484c3)) (q (w 0x170c0288c250be6 0x25cc4b68b4104c6 0x1d7c028897112be 0x30b462587690eca) (w 0x2582130c2c304c2 0x9840288b3781fe 0xae44c442618586 0x9845f542b9858e))) (q (q (w 0x1c0439f426180a2 0x9861618260984f 0x240a616c4af1561 0x14602882610586) (w 0x2f5a130c6df15bd 0xdb41d04adf8e02 0x312e089847b17af 0x32164c582f31179)) (q (w 0x1d4c3a8865716fd 0x281417988ca990f 0x322e18487509913 0xd641d68b570fd5) (w 0x2d5e30b861d0fd7 0x323639886b90b45 0x2dfc10683230ea1 0xa0c143810a991f))))) (q (q (q (q (w 0x324e2988a309923 0x8a601882290361 0x2725fcc04717f1 0x6246284047808e) (w 0x8a60c38228813b 0x19a238cc6130e31 0x183c33046698c1e 0xe161a683848cc3)) (q (w 0x198a332c60f0cc9 0xd442c346638c1e 0x111e1a784468b0f 0x74a1b5c34b06d5) (w 0x6240eb41d38312 0x7560c481d483af 0x18da333c60f0ccd 0x183431c46378c1a))) (q (q (w 0x18ee306863a8c73 0x6ba0d8c1870361 0x61c0d941af830e 0x314624a8c668367) (w 0x3072573c18715cd 0x1da46164c1d8c1e 0x18963028624985b 0xa020e0c1810381)) (q (w 0xd0c1ac42818306 0xdce1a2837286b3 0x65a1bac34506e9 0x181c326419782fe) (w 0x6660bf81988c9b 0x2c8a586c0591619 0x121c5d34b239272 0x2f860ba8be0974f)))) (q (q (q (w 0x1d02633c6e31495 0x1b9c5534c958db6 0x30063688c00954f 0x2ff256fc6e515bd) (w 0x1b6c5924bfd85fe 0x324e3728c92964b 0x18c2588c34b1621 0x18345a746318406)) (q (w 0x30661058c18969f 0x317a420c5c51081 0x121c19b4c5f8d96 0x2e2e3688b8a866f) (w 0x31fa5c8c6cf1721 0x1b8c63e4c7f8dd2 0x2aa63718aa898fb 0x30825abc60516ad))) (q (q (w 0x5c04a4c218c0e 0x1dfe3bf8008812b 0x2c2004c7790011 0x1ee40fd40b18f2a) (w 0x7ee3dd81fa8ef3 0xa023cac7c50501 0x1f5c16742818f8e 0x1ee63f983ac859f)) (q (w 0xeb23ddc7f50759 0x1fec1d647c58ff2 0xeb63fe83ac8f8f 0x13023ebc81d0981) (w 0x217c35b44c1903e 0x1c2e43a870a8d6f 0x1f5a3d1c8870f45 0x21ec35b47d790f6)))))) (q (q (q (q (q (w 0x2c641980b08d6f 0x1e82260c8330981 0x1f9c16747a18fce 0x1de64388778859f) (w 0x223dcc8710f71 0x21cc0fd400990e6 0x1eee43987ba83f7 0x1eb23ccc8610f31)) (q (w 0x21843d947ad90c2 0x1f9e43087ee8f67 0x1fc23d7c84d0f5d 0x21343e247ef909a) (w 0x1fc641388028f8b 0x1f1a3bfc8270efd 0x1f643cd47c7904e 0x1f563ec87d48f37))) (q (q (w 0x723ecc9a90039 0xd3c00e43b7876e 0xd2e1a5801c869f 0x723f9c90b0039) (w 0xd0400e47f5934e 0xd361a6801c8683 0x721a8c3510039 0xef400e43b18762)) (q (w 0x1fe64a0801c877b 0x723fdc99d0039 0x26d400e47fd9322 0x20764dc801c9007) (w 0x7240fc9ad0039 0x25dc00e4827932a 0x21364d0801c9067 0x7242fc9990039)))) (q (q (q (w 0x227c00e486192ba 0x76460801c90e3 0xf0200dc01b0781 0x441e04873921e) (w 0x5e00b83c08023 0x1f621e0c92910e5 0x6342c347d99252 0x1fce0be87f28b0f)) (q (w 0xd023fac9270fe9 0x6341a84341921a 0x1fe647f87f886a3 0x1ff23fdc91d0ff5) (w 0x24d440147fd9222 0x207649c881c9007 0x209a40fc92d103d 0x241c4194827922a))) (q (q (w 0x2136490884c9067 0x218242fc91910bd 0x225c43848619206 0x7645b801c90e3) (w 0x2da2420c6e31081 0xd0c5ab487382ca 0x256005809490eb 0x21ee00b8011069d)) (q (w 0x221e21f8a4d0caa 0x225e39286150b45 0x18b4443854110f5 0x294c21f843d0c1a) (w 0xd3a43dc4fb08d2 0x11a4237843f06c6 0xd841d4488789f6 0x6c244fc4290bde))))) (q (q (q (q (w 0x23061518b9b0056 0x4400b801b15d1 0xd941d4490b941e 0xd2a487c5ef0852) (w 0x2ba2493c0fb01e2 0x1f3a4a0c0fb01e2 0x18ac18347cf8d9e 0xa9c151859f050a)) (q (w 0x25762f881a318ca 0x25de31484250d25 0x264629c8541002d 0x18dc4cac22f0e69) (w 0x11bc1ed86bb1333 0x267627d8a5308d2 0x53c3e781310e39 0x224444487a91486))) (q (q (w 0x1c04298831f1856 0x87c0d949a18c2e 0x7342f58b0d03de 0x2e6c18382a0934f) (w 0xa8a4d4c6bd0e2a 0xe9a4d6c1a3050e 0x26fa4dac4290bfa 0x25624dcc6cb0d92)) (q (w 0xcb25abc2bf058a 0x1c345a38751049a 0x14bc29487c696d3 0x25b431f89669857) (w 0xc6c189898c992f 0x249c1a683a49933 0xa8a64dc0f101f6 0x327e1418c9d8342)))) (q (q (q (w 0x32864b685d112c9 0x328e4bf85d1130d 0x32964fc85d11435 0x329e36f84891469) (w 0x32a62e385d11401 0x32ae17682f31175 0x27e24ccc9990e61 0x15e2656c6c70d92)) (q (w 0xd2a657c5410836 0x11bc53a8cb1887e 0x1b2436689649967 0xd5c038879e996b) (w 0xc845734cb78daa 0x29240f881ef056a 0x32e60e5864f0bca 0x5424d0c6cf1341))) (q (q (w 0x544047814f1876 0x3ec07887f89877 0x3ec07888609977 0x193c0e585ba997b) (w 0x33062f88585197f 0xa7a661c83d0b25 0x30641428cc58066 0xa9c114814a9833)) (q (w 0x164c355871c998f 0x33263678a3d1486 0x1ac2665c18f0b29 0x1b5422a8453017e) (w 0x1d4222aca91147a 0x306415046b18e1a 0x14645824c19850a 0x102c20783ac999b))))))) (q (q (q (q (q (q (w 0x334635e8736999f 0x1582669c6190ce9 0xa14091451b8a36 0x1f1c42486248247) (w 0x212654085608c4b 0x14662698519199a 0x33562eb85d313ed 0x18da28dc4d30a35)) (q (w 0x28dc22b4cd787ba 0x20ac4148a9114b2 0x151c4854cd98ac2 0x3376388873499b7) (w 0x16ba66fc63f149d 0x14943a24ce18372 0xdec1d0431f863e 0x141c074846899c7))) (q (q (w 0x339e1ee873499cb 0x2a82674c37708f9 0x3ac2344aa18a06 0x4400b881c99d7) (w 0x17c0554ced942e 0x18fc2d54cef80f2 0x103c2b34cf18b06 0xc7618e874099e7)) (q (w 0x5fc0c285931235 0x33de30b859099eb 0xd0c1a4899b1366 0x33ee38087ce99f3) (w 0x332267ec9c9137e 0x11a267fc61709ba 0x1c143904d018922 0x2152173c2e71a07)))) (q (q (q (w 0x1aac3528643036e 0xd1c1a184529a0b 0x104c3dc87fe9a0f 0x34261be84828fff) (w 0x1ac2685c759168d 0x18242c94d0d8652 0x34463ac86b09a1f 0x624307824916a5)) (q (w 0x18841aa87829a27 0x340e1718d029a2b 0x345e1f683f30b55 0x164268cc64f0d35) (w 0x10ec6804d1b8b06 0x182c303873c9a03 0xf3e1e785909a3b 0xe8a68fc37d0b71))) (q (q (w 0x1b744424d21885a 0x348e30a8730910b 0x1c7a687c6051a1d 0x1c7a109c6230426) (w 0xdc1a54d25971a 0x188c5ac82129a4f 0x6c00b87fa8427 0x193c3b94d298022)) (q (w 0x293a695c7510eaa 0x193c2df4d2d8dba 0x349e0c38d269a5f 0x143a698c7090e7d) (w 0x2d1a699c46b07b2 0x211c4354d358caa 0xbfc3178aa29a6f 0x29f63ac8a7c9a73))))) (q (q (q (q (w 0x16ea69dc01b0699 0x34e269ec653039e 0x5c4134d3f8eb2 0x35064ea801b0022) (w 0x1d043a186e30c99 0xb3e13f82ce9a87 0xa1c06b8b9b14bd 0x2bd43a84a5f94c6)) (q (w 0x351638687591a72 0x212c18787091a85 0x1d0a6a1c7bb15a6 0x1cda3a1c7450d4a) (w 0x301c3a147458e22 0x352660585909a8f 0x3426248843b1a11 0x178c6a5c37d074d))) (q (q (w 0x105c210890a9a9b 0x354616b8c189a9f 0x1c726a9c7110e65 0x28c26aac4530b1a) (w 0x93464748499092 0x34e669c86b1168e 0x2db418081b10f0d 0x1e1c5cc81b09aaf)) (q (w 0x356e32985be9ab3 0x8345a9862f0e65 0x357e3808b549abb 0x35863a686b90b71) (w 0x33b650b801b19d9 0x358e21d849308d1 0x1e1a6b2c7571545 0x138c2b04d678456)))) (q (q (q (w 0x62c0c3829e9ad3 0x35b635e82a29ad7 0x1e126b7c4dd1315 0x726b8c45505ba) (w 0x34ea6b9c0e901d6 0x207a69dc37706fe 0x35d6505801b002e 0xd326bbcccf0acd)) (q (w 0x215c2b14d7981ae 0x298a6bec67d1af7 0xd7c1d44a638876 0x3606381871c9aff) (w 0xe92029c053074d 0x35ca6c1cae506d6 0x9240e94d7381ae 0xe9a6c2c5bd0b72))) (q (q (w 0x18442c34d8787f2 0xe9c016839e8b0f 0xd443a486c48c23 0x11aa3a4c1030906) (w 0x10446be4d8981ae 0x2a4e54984569b17 0x33141504d8d8ac2 0xe2c6c4834c998b)) (q (w 0x3626531843b06fe 0x35926c7c24d0cc9 0x108c1d04d9199ce 0x22f21afc05f06be) (w 0x364e26884df15ba 0x164c52781db0ced 0x2a0439e4d95900e 0xdac1d04a818ac2)))))) (q (q (q (q (q (w 0x134420485629b2f 0x1c0439e4d998742 0x367632a8b7c9b37 0x367e316850314a9) (w 0x368632b832b0e9d 0x30fa6d1ca571ab1 0x2e3c1504c3f864a 0x1dbc37c4da581d2)) (q (w 0x368c6b387329b4f 0x359e3ab870d14ae 0x120a6d1c3fb0ccd 0x362621d84911b12) (w 0x263a6d4c1970b29 0x9ac1064dab9a0e 0x36b634b8bbf04e2 0x36b268bcd170ac9))) (q (q (w 0xf41b94dad8c9e 0xfa41f285aa9b5f 0x17946d64d179a2e 0x35c63678d709b5b) (w 0x16e26d8c5470905 0x32fa6d9c64f0bc6 0x1ab44334cbf8bca 0x2bf437846a78d4e)) (q (w 0x15845aa882d0d4a 0x36d605d844690cf 0x14326dbc4a10df1 0x21b2286c5130766) (w 0x36c57945139062 0x36ee255846a9b73 0x1dda558c4a91561 0x36f60b58777891a)))) (q (q (q (w 0x24ea6dfc0db0541 0x18c08c80df056e 0x3d407b87f9127a 0x10542be4dc181de) (w 0x37022a1c5431b87 0x1c045f74dc18966 0x1be25f7c6e30c7e 0xcec33b4dc58eca)) (q (w 0x25246e3c6170f9e 0x201c5f985c30be6 0x319c444888d1486 0x255c380863f0636) (w 0x31143b2875f12aa 0x30b44a88c251296 0xcc2622cdc111ba 0x1be2197c32f040e))) (q (q (w 0x50c04343318ebe 0x2a4111802f07be 0xff41c2402f814a 0x185c3808b0a8287) (w 0x122421a8afe8447 0x2c2e61c8cba95ff 0x370603180df0231 0x24ec6e08cbb1449)) (q (w 0x31144a984b1058a 0x3726162893a988b 0x319c3b2870112a9 0x1f6c4a28a5917f6) (w 0x25526e5c33f18fe 0x255c6e582f31b8a 0x3094133894b0662 0xc4c4a98c2d12a2))))) (q (q (q (q (w 0x372a6e6c93d144a 0xcc44a589570636 0xbcc6168951184a 0x25446e2826712aa) (w 0x317c4a14dcb985a 0x15d43b0846f12ae 0x18ee38d863b0d32 0x25543b388ad0af1)) (q (w 0xebc1fe83ff0c76 0xe842e185e3070a 0x99c4a884290752 0x20e231dc94504a6) (w 0x295c40d8957034e 0x253c21487671896 0xdc31d86df05ba 0xa8465d8c7b0546))) (q (q (w 0x122408982831736 0x5e444c8dcb12a6 0x5cc46e81771172 0x221c4a1843502b2) (w 0x43447f80fb0962 0x2042456c0ff128a 0x174462f89570eb6 0x2d4c4a188ad12a2)) (q (w 0x254c47f894f110e 0x22e40bc88991b96 0x5640b988dd02ee 0x251415080fb0962) (w 0x32ec63d894901fe 0xe82456c10d0506 0x15dc2b68be30b6e 0x18422bbc20703aa)))) (q (q (q (w 0x1d442d985b70ad6 0xad40ea85770e9e 0x81c16b8c5b12ae 0x22b44aa8859060e) (w 0x251401b82dd0c76 0xa8c5cd82a118f6 0x32ec07f80fb0226 0x22646e58953021a)) (q (w 0x23740bb88b902f2 0xa0c258815902e6 0x16ce2b48af88aef 0x189c31dc7670e61) (w 0xb142bb893a915b 0x22646e68dcb12a6 0x5dc0bc88dd1172 0x12c4622815902e6))) (q (q (w 0x2be622386c48aef 0x1cc25f1c4b31b89 0xb144a94c458c4e 0x317e40386749897) (w 0x2bdc37888811661 0x32ea598ca9110ca 0x6c26e5c28318f6 0x230408c4dcd806e)) (q (w 0x10a55fc93b157e 0x18a434e40438082 0x374625983309b9f 0x24f26e9c02b1759) (w 0x3846eac2b71976 0x4640318cba9baf 0x375e6eb8bd51bb3 0x376e07e80f30ff1))))))))) (q (q (q (q (q (q (q (q (w 0x24f26eec0ff17a9 0x148446e82b701ee 0x15dc4a38ddd128a 0x29865308dd49bbf) (w 0x352630b8d490e49 0x11e26f0c6d705da 0x25526f1c56114fe 0x99c2838d7d0c2e)) (q (w 0x4420c889902f6 0x251c4a7840907aa 0x143a6f2c4d102b2 0x10443ab889902ea) (w 0x20a4678856312ae 0xebc40b8a41108e 0xe841b6838508fe 0x252c4a886e91bca))) (q (q (w 0x44c07b85e70bf2 0x134421e84710016 0x2d042e1836308de 0x251c0ac84330df2) (w 0x37942f989489bcb 0x375c2bb82b7127a 0x29845a08ddf1baa 0x29846ee894494c3)) (q (w 0x29840868dd694c3 0x37562f3894a94c3 0x14846ebc0ff1289 0x1bc428985649bbb) (w 0x29865308c4a9bbf 0x462625c6ad16a9 0x226406c8de580b6 0x23740af81631172)))) (q (q (q (w 0x379e0ac8cbb01ee 0x375a6f4c7630df1 0x22044188561090e 0x25244a886170e4a) (w 0xbb437d85f30bf2 0x29844a186d909ba 0x251c0b282c512a6 0x5d444c4dd78aee)) (q (w 0x159445c84111616 0x251421a848716e2 0x223c548883101fe 0xc6c31f87431112) (w 0x179c3ab894b12ae 0x37a437d86f912a2 0x29844a18dd712aa 0x251c0b282c512a6))) (q (q (w 0x15dc4a38ddd0aee 0x2c2e07b88dc94c3 0x104433e4a6194c2 0x377602b834e9baf) (w 0x378a530ca6117a9 0x10d436f8bd58a42 0x3dc6f3894511ba 0x1fe26f5c48d01fe)) (q (w 0x2af2626c03f189a 0x252c31f831f1582 0x99c20886e70bce 0x5bc0ba88dd1132) (w 0x25444ab8c4d0232 0x1bec37c8de90eae 0xc0449e82a1050e 0x24ec06d895515e6))))) (q (q (q (q (w 0x99c2088b92957b 0x2542626c6171583 0x170c26e8c4d0bf2 0x16c14387f89bdb) (w 0x5d408c803f1182 0x37b437d4def81b6 0x2e5467f4ded82da 0x19f45c8885305ba)) (q (w 0x254430b82670822 0x23742e185f90626 0x3fc07c86fb127a 0x13746f68487128a) (w 0x5b406d8943157a 0x13744aa4abd9276 0x254c5128af31bd6 0x25246f78899157a))) (q (q (w 0x36c4a18577128e 0x254a55eca611276 0x36c6e58a25155e 0x2af655e8a611276) (w 0x1fe25cac17517bd 0x46407780f500b6 0x18fc3a14bdf82e2 0x37be18d85251bdb)) (q (w 0x255c3ab8bc112a9 0x20a45218a591bde 0x1c141674bc19056 0x97c441845d1806) (w 0x185c5c8872504b2 0xb2c4aa831305e6 0x333c4ab87d50eae 0x146c2928523081e)))) (q (q (q (w 0x24fc47e85610ace 0x251c0b584df129a 0xb2e36a86ef0aee 0x1dc0cb87ad0f21) (w 0x11441aa8b1d042e 0x20ec2c98591004a 0x1c94441887d0f42 0x5ac26f82f30c2e)) (q (w 0x47c26040258daa 0x1fb43dd8707086e 0x33c4527803d06e6 0x223c205840f108a) (w 0x18fc6f785631116 0x1d5c4ab85250dc6 0x2f04165802512aa 0x17e44a589510b06))) (q (q (w 0x36dc37d85c30bce 0x137c4a6893f08e2 0x2abc4a486d502d6 0x251c5308abd1172) (w 0x2542012c9430aee 0x179c2fc894b1782 0x14842b086fb0df2 0x137c0128945090e)) (q (w 0x2abc4a486d502d6 0x15dc4a38abd1172 0x33c3fc40259286 0x237407a8bdf01be) (w 0x298449d8899004a 0x1b545578948804b 0x17e437d40779286 0x121c07c89448597)))))) (q (q (q (q (q (w 0x18fc4a542cf9286 0x25543ab85e712ae 0x1be42f98949189a 0x20bc40385c30cf6) (w 0x1bec20882670ace 0x137c1658951059e 0x15dc4a3816b1286 0xb3e0128abd1172)) (q (w 0x159c4a48bc11ba9 0x5ac37c8487155e 0x376a1b9c94309be 0x10441b989451b82) (w 0x5ec37d85f912a2 0x28403b82cf11ba 0x251c530893b004a 0x9655e88b90aee))) (q (q (w 0x251c45c84df1bd5 0x250c0128953144a 0x378a012cabd0aee 0x286219807789a2) (w 0x317423782cf8916 0x1b6c01b89451776 0xa8c4ab8cbb01fe 0x5ac51282831022)) (q (w 0x253c1808b531172 0x38c2bb894711fe 0x24ec01286f912a6 0x166c6e6437394c2) (w 0x1b0c3998c5d0456 0xdcc15082a70d7a 0x298449d802501c6 0x130620c80a686e7)))) (q (q (q (w 0x46407a804502f6 0x8a40d8821f00ae 0x28944a94791806e 0x1e443eac5991682) (w 0x349c2798503002e 0xa0c62e8a7519ca 0xa8415386c3050e 0x940718577129e)) (q (w 0x1f523c8ca611276 0xa8c01b81b11976 0xbfc53a846f0d86 0x38c1b987910e5a) (w 0xdce530893b004a 0x1e4601b85990361 0xf541d085e70709 0x504005850f075e))) (q (q (w 0x112455f88c10362 0x1e44237843b087a 0x38c36182a31736 0x31723eac5f31276) (w 0x94530893b06c2 0x2afe6058724957b 0x252c4a885831a91 0x1b3c2e185e70bf2)) (q (w 0x134455e89491297 0x1f5462e8a7506a6 0x298449d857705ba 0x254c5a0837312aa) (w 0x22623eac025144a 0x251405385211b16 0x3f4022861711ba 0x254419e833b01ea))))) (q (q (q (q (w 0x87c2fc83951296 0x13444a4822900ae 0x2af41a98d270f22 0x1b0c1438c5d14ea) (w 0x170c3ea82a1054e 0x251c51289531682 0x24ec01280e30aee 0x1f561b9895514c2)) (q (w 0x75405385e11361 0xad4005817b17f2 0x81c46081b101ee 0x21641d783d507be) (w 0x50428783071b96 0x1e4462e846f087a 0xa8c1508b411bb2 0xf7e07182831736))) (q (q (w 0x317423786df059d 0x237401b89450a42 0x3dc6f38cbb01fe 0xa0c15183df12a6) (w 0x38c2bb89470faa 0xdcc530893b004a 0xb3e01f8118804b 0x2d541b9c6ad1bc5)) (q (w 0x237407b8a2487bf 0x25142bb89470a42 0x9425a8953093e 0x378c07b8bd28fab) (w 0x12142bb8947144a 0x1b7c2558943086a 0x12d44a9849f128a 0x31942d04949804a)))) (q (q (q (w 0x1f563ea89489297 0x255445c8af31449 0x251c3ea84dd09be 0x254c25589430aee) (w 0xd623eac025096a 0x1c921acc7750fd2 0x2e6c0d847e996e6 0x2c2a4a8c2a31293)) (q (w 0x5ac2b089450a42 0x115c548882b144a 0x251c06d88b909be 0x12d44a986cb0aee) (w 0x250c24f8945086a 0x12143ea80bf0956 0x12d44a98dc9004a 0x10f42364025804a))) (q (q (w 0x1bc4289855c8fab 0x167a4d8c6df0a42 0x16ea512c62b0352 0x1592530c5b91796) (w 0x1bc255ec1650a42 0x16142cf4b0b90c6 0x2eee520847896e7 0x28c25e0c5ed0ded)) (q (w 0x9343e14bcb8dca 0x2f4e3748a348f87 0x2c7a5efc4a90df1 0x1ab45dd4b1f8506) (w 0x1b942b288731052 0x2ac63b18ab0989b 0x1582672c04903a9 0x16145304b6796ce))))))) (q (q (q (q (q (q (w 0x176c37b4d498bb6 0x2ffe3718bfe9b17 0x33de2c186cf19ed 0x6d423b8a8d0b5d) (w 0xd4c2334a8d856a 0x372e21d84669b93 0x1d746e6c5f90ded 0x1d443e18b7e9bab)) (q (w 0x119a6eccaf50ea6 0x1d4a6edc4a306c2 0x4c40a74de78486 0x160c2e285928263) (w 0x145c21c8de29bd7 0x10a42be4df189aa 0xd42344df3892e 0x18459a4df588ce))) (q (q (w 0x13743688d06966b 0xa841438d269bef 0x37ee2368df9854e 0x1be26fec5ff0ded) (w 0x18f46a44dff896a 0x31c62988c709a93 0x147c26f816b0ac1 0x195c3a94e01890e)) (q (w 0x14840af8de29c07 0x381e2538a749c0b 0x39e073836308dd 0x196c704c3790b71) (w 0x38360d182a69c17 0x25d2707c64f0e99 0xb144ad4e11857e 0x122455b898e9c27)))) (q (q (q (w 0x15043a94e15890a 0x441a04e178caa 0xd941d04e198036 0x387611581ae9c37) (w 0x33861a4834519c1 0x2e9a70fc36108d5 0x114c4c988051482 0xd1c1a284850942)) (q (w 0x179c4cf4e218686 0xd241a18b649c47 0x36863868da096cb 0x11aa712cbf70b21) (w 0x11a2713c46907b2 0xe0c23e4d339a66 0x38ae0b285609c53 0x2a9a716c5c30df5))) (q (q (w 0x20644478aa78e02 0x38c660385aa9c5f 0xd241a2863f18ce 0x38d6028893e9c67) (w 0x38de4cf86fb0bd2 0x38e64cd86cf19f1 0xd1431f8e3117fd 0x1cfa718c7010692)) (q (w 0x2c0c6704e3b862a 0x1d7c5fd4b0399f2 0x3386025848297f7 0x16aa71ec2bd127d) (w 0x26dc31f83151a8e 0xd143b187571356 0x7342de4e3f8692 0x12643b486f49c83))))) (q (q (q (q (w 0x3916313859e9c87 0x1bf2723c65d0659 0x363c3a84e498bda 0x38b47194d8f8e9a) (w 0x24fc3678b029c67 0x17e42ff899b1356 0x2c0e4d985c30be6 0x2b12725c5ff1681)) (q (w 0x2a144c74e4d896a 0x1b0c39682a0950b 0x38c727cc5d08de 0x12445504e518956) (w 0x3745704e538876 0x395e35d87349cab 0x39061c085851c81 0x2a1605f80e31509))) (q (q (w 0x263a72cce11135d 0xd842374e5b88b2 0x5c70c4e5d81c6 0x354e3138d529c33) (w 0x386272fc64f0d25 0x8fc34c4e19934a 0x398e031890e9cc3 0x387a732c2310c71)) (q (w 0x16142d04e67887e 0x14de29b8b069cd3 0x2c1e29c8713099d 0x2fca735c37d0b7d) (w 0x39be2bb8e6d8bfe 0x211c6784e7180a2 0x2e0e1788b829ce7 0x39d670886f9135d)))) (q (q (q (w 0x26cc3808e331355 0x26dc37383151c6e 0x39d43af87650ed2 0x1d7e70889af12ea) (w 0x37d423480d10681 0x388a719c4ef087a 0x38e44d94b039606 0x26bc259875e9c6f)) (q (w 0x1b5c5b2475f9c22 0x25d42ff8e3c96cb 0x98c33d4e118dee 0x38f617687249c73) (w 0x170c2f38e3f133d 0x147c3b784b50df6 0x19ac3af89970e76 0x1d7e4ba86ed1c22))) (q (q (w 0x25d43768b031791 0x38443af89b70eae 0x2c0e4408e3c8ebf 0x127415e8ac5127d) (w 0x1d7e4ba875f1326 0x26ac4bac5f91791 0x3746b1475f8ebe 0x1c341808c529ac7)) (q (w 0x38fe20b869a9c23 0x34e26d0c7591b41 0xd841cf4d398eb2 0x39d61bb84170bde) (w 0x396273bc379074d 0x1841a0475f8ebe 0x148454b4e5980aa 0x39ee0e681ee9cf3)))))) (q (q (q (q (q (w 0x114a72ec4ab1cb9 0x104455e4b139626 0x34060718d009cfb 0x1d7a6e5c3611b95) (w 0x38c72d4e7f81fe 0x3a0635f859c9cb7 0x3964741c0cf1359 0xb24162893f12b6)) (q (w 0x168470e859c9cb3 0xea2742c6bf1c3b 0x10541d44e878852 0x238a744c48b132e) (w 0x1d7c2908e8b81ee 0x68c54282a29d1b 0xa0c74682c9127e 0xd0c1a282c512b6))) (q (q (w 0x2a1673f89930ebe 0x11ac1a086bf1ba5 0x1d7c087803f01e2 0x2a165428996821f) (w 0x267c2e5890f1355 0x15dc0d281ef0396 0x290443186f100a2 0x3ec078847b0682)) (q (w 0x1b7c3af8347068a 0x15de5428e7f1326 0xd0c1a380bf1cb5 0x15de72c8576921f) (w 0x3a226e9c1cb03dd 0x15dc244898f021e 0x399a087ce7f1326 0x13e470a4e5981a2)))) (q (q (q (w 0x38cc1a08e1901c2 0x263c0878e5901f6 0x1d7c54285770912 0x3a02087ce7f1326) (w 0xa8462e846f0e5e 0x263c4ad828301c6 0x1b1c36586cd1366 0x26ba087c75f021e)) (q (w 0x17cc087c10f0df6 0x17dc164893e8aef 0x43e2bb89af021e 0x256c070828318f5) (w 0x1d7c36586cd131e 0x11ec5208b0a8aef 0x22fc5798e128d9b 0x36ac6fb84df1366))) (q (q (w 0x12c42558997131e 0x11ec4098a910222 0x121407f8993068e 0x3c41a08577068a) (w 0x26ba2bbc75f01f6 0x43c2bb8a85896a 0x15dc36f8a848aef 0x43c3af80ff1326)) (q (w 0x7bc0d18e12821f 0x189c3ac87308aef 0xcdc4d94a858e1a 0x1d5c37c4af3936e) (w 0x33e45768df69b57 0x2bb64cd86d51366 0x2d744cf8e73102d 0x1bec4db85e70dca))))) (q (q (q (q (w 0xd1c1a28aed1b56 0x38b4576c4871336 0x148423f4cf9896a 0xd1415a832911c6) (w 0x378270ac75f068e 0xa0c233895b09a2 0x16bc0da8e150d86 0x267c5208b010dd2)) (q (w 0x26cc71b85e7106e 0xd241a183451b56 0x38563af85c31336 0x24fc7288b6512b5) (w 0x210c56289b3147a 0x266c1a28cf11c62 0x147c37285c30df2 0x12b45a08e15136e))) (q (q (w 0x388c0878cf9131e 0x43c67c898f1682 0x33e6520847a96cb 0x1b2424585d10d99) (w 0xd145b289af0dbe 0x2d96087899b068e 0x68407d80f10681 0x1b40f782c512b6)) (q (w 0x170c2ea893f0396 0x11d452088630de2 0xd1c1a2899f1d1a 0x122c36486df0ebe) (w 0xd1c1a28cf89c2b 0x171c585848b0dbe 0x1b7c364848b1c2a 0x16442688d229617)))) (q (q (q (w 0x26cc38686d51a0e 0x1d745ef898f1bee 0x20dc40283490686 0x1bfc14986b69a47) (w 0x63c5ad873112b6 0x134405f89b30c2a 0x11646fb85910b2a 0x2f7c4c786d51a0e)) (q (w 0x1d7c1a48343068e 0x1adc13d8a8c8527 0x1b3c5e587010612 0x223c14987631366) (w 0x147c5ae88131032 0x201441b8d23136e 0x1d7c1a48347068a 0xd1c1a28cf90dd2))) (q (q (w 0x17e45a042938dd2 0x348e243898f151b 0x37a4579c75d15e5 0x24fc4c784b514ee) (w 0xa4c2e185c91682 0x1bf2149cd23068a 0x263c1a28de915e6 0x29de4cf85e11682)) (q (w 0x38844db875d0ded 0x29dc5ce89b309ba 0x17845a0898f0daa 0x2c2c4d78293133e) (w 0x43c4cd8b651356 0x2bce69b86f094ef 0x29de53b8e7f1325 0x20dc52c8adf1d15)))))))) (q (q (q (q (q (q (q (w 0x170c4db89ab1c6e 0x1be437d83310ed2 0x2f8c4d984b3021e 0x264c3af8a77132e) (w 0x13a422d4b659cfe 0x348e1a18347018e 0x10a469bc06d0751 0x17442ea89ab127e)) (q (w 0x29dc4cb810f1336 0x26ba6fbcb65135e 0x37da70acb65058a 0x31e42ca4df78b86) (w 0xd0c5488a3d121e 0x2d944d786c90692 0x256c141810f1336 0x264a1a4c75f1c2a))) (q (q (w 0x31e636f890f81fe 0x38663af8b65135e 0x26bc36483491835 0x3864087899b16ca) (w 0xd2607182a2821f 0x26bc487c489121d 0xd025b2c75f16ca 0x10fc1a481a101f6)) (q (w 0x12145b2898f18ba 0x1d7c70a895b0506 0x265c2588df696cb 0x38d2087c10f14ee) (w 0x29dc4cb810f16ca 0xd2401b8926821f 0x1d7c141810f121a 0x29dc487898e94ef)))) (q (q (q (w 0x249a487ce130ebe 0x121c4c78a7786c6 0x43c4868e7f1326 0x348a5b2c9970ebe) (w 0x22fc65584e90f12 0x4644ad861702ee 0xd9401a8b5b1336 0x3c44938d27005a)) (q (w 0x1b4461689ab01f6 0x1214087890d131e 0x26bc5b28be31366 0x38da3c4c75f121e) (w 0x238c1b48adf17ee 0x43c48680f7124e 0x39fc4c98be31366 0xcc44db8b410b86))) (q (q (w 0x12943b489ab090a 0x26bc5b2875f0f12 0xb244d74789921e 0x1d7c4868a7691c7) (w 0x33e441b490f821e 0x30b44d58c131c6e 0x1e241a3834517c6 0x26ce73f89930dd2)) (q (w 0x266c57682931355 0x264c25a890f131e 0xa4e4d989971cfe 0x267a4d5c4b5155d) (w 0x12d44d582931846 0x238c149c4b51c5a 0xa8a4cfc93f11c7 0xa2c70981a3019e))))) (q (q (q (q (w 0xa4c4d7875f0682 0x384a145c8e3127e 0x1d7c01a803716b6 0xd0614989af021e) (w 0xa2c0e480550aed 0x1d7c471893f0682 0x267c2fb8293135e 0x26bc63c875e8517)) (q (w 0x2c2c4c943418526 0x266c14989af1cfe 0x2d6c4ad428b8516 0x2a4445f8459018e) (w 0x11ec08c881302ee 0x264c693802d006a 0x3fc07d80f1124e 0xd0c1a3890d068a))) (q (q (w 0x1b2c3c4810f0ebe 0x243c4c78293135e 0xa2c4cb84b10682 0xa2e2a08d34821f) (w 0x7ba149c1a316b5 0xe821a0c5eb00ca 0x106c6ce405f80be 0x1ff21a3c761075e)) (q (w 0x270c00b80110036 0x48e19181228aef 0x9b41068b7f171e 0x37c3fe427384e6) (w 0x90c3334789819e 0x68c142829e917f 0x24361b78ba691c7 0x243e0e3826b03e1)))) (q (q (q (w 0x24fe01a846506d5 0x137c5b8815f16e9 0x13743808a46931f 0x8dc0e049938da2) (w 0x2a6211bc5ab0b5e 0x1c04540499b8b0a 0x59444a499f89ba 0xbec3a249b382da)) (q (w 0x3243c04745841a 0x13743c249b78186 0x13c4220853695db 0x105420f80168a6f) (w 0x2d9657a8ba49617 0x1cc411782d10419 0x446ba4c138e6a 0x122c2b04a0b9416))) (q (q (w 0xc401381e89837 0xcc01481e8804f 0x31e62208db09847 0x2ca638082f51651) (w 0x33e603684ab0231 0x7b2691c0df1735 0x7b602e819d04de 0x19924cdc5df1335)) (q (w 0x1fca127c24f080a 0x37044608057050e 0x1932202c4b50232 0xbcc5aa484b9096) (w 0x2cc3f94d3589c6 0x70c5a98b990542 0x24940be8b1f056a 0x308c64f4d758506)))))) (q (q (q (q (q (w 0xfc2ff81f09b3b 0x37de07887f29b63 0x247a6cecd9d1b62 0x36c616e8c7d0bce) (w 0x14946d885f31ab1 0x37a448b892b02ca 0x23f424286fb1b8a 0x384e06f8c7a9b63)) (q (w 0xa0c07d80f10fe6 0x29c0bd84049c2b 0x10245ad88c10062 0x244c3f98c4d01be) (w 0x149407f80fb01e2 0x22d40ae8be3122e 0x36746d88e151aae 0x8fc19388d9126e))) (q (q (w 0x7f419282450496 0x1fca192c3090506 0xa0c15080b301f6 0x24941928b531732) (w 0x1024053432582fa 0x5ec123823d0062 0x2d4c5ad88c1189a 0x37c5b68db11852)) (q (w 0x149425a8b991a46 0x244c3f9831b02ca 0x3dc07f80f111b2 0xad458f8765122e) (w 0x38546b389370506 0xc946ba892502fa 0x8840f4417d9bfe 0x101660b85ae864b)))) (q (q (q (w 0x1eec21c870310b9 0x103c208804f0f1e 0x1edc42981df0cfa 0x20fc41b8a3d0c82) (w 0x98c3748cf510aa 0x23f448f86cf0c2e 0x26ac72685e71236 0x1bec2e180ff1226)) (q (w 0x37fc3ae892b096a 0x1c00181830302 0x248c484818502fe 0x245a001c17d1266) (w 0x2362001c0031ba2 0x223456f800781ee 0x60431f85ad108e 0x23f2027c6e5030a))) (q (q (w 0x244a0bfc5e900a2 0x5fc48f804f01fe 0x1be42e187691256 0xc49b84b317e6) (w 0x1a027c17d1266 0x211c4468bff0a4a 0x6140c0863f0b5a 0x12b462e40078dc6)) (q (w 0x1c2fc892a82ff 0x5f449987010b86 0x24dc48f804f122e 0x369a003cbc90006) (w 0x2f242f08181896a 0x5f4001804f000e 0x11b42688b248007 0x1e07182a105ba))))) (q (q (q (q (w 0x298a027c0eb1939 0xb2447e417d8922 0x61606f8c9e8307 0x77e0c280fb1bed) (w 0xa60d0802903dd 0xc49781df0305 0x1d5428a8c408007 0x5e405441838dbe)) (q (w 0x2a7c23c41df885e 0x17a627d8d00885f 0x2e7a3c7c6c30545 0x124470f47b78352) (w 0x193c5d247f38876 0x236615f892e916b 0x24260d185f718c5 0x23f2489c5851a3d))) (q (q (w 0x241415e88fd9c9a 0xc48288d90006 0x23666a385ac8007 0x297a482c1c71ab5) (w 0xb144804917887e 0x195471f491b8006 0x7341c085bc923f 0xc16189009247)) (q (w 0x240648d892e8007 0xad22f0c5e11681 0x12bc37a491b8512 0x1bd62588aba895f) (w 0x18da492c4b11d0d 0x2f92495c3e10462 0x136c679492f8962 0x240400188fc9267)))) (q (q (q (w 0x23f61fc857e8007 0x15fa276c3c709d9 0x10ba480c4290946 0xad43608b21187a) (w 0x1a7249bc51f0916 0x2ffa52fc62d084a 0xf847324a63980e 0x24fe1ec893e953f)) (q (w 0x1e2245ac7591169 0x12446e5478981c6 0x2c862558e589577 0x32ba44fc4a3113d) (w 0x171c4424b6d8ec2 0x2f962e38d2c910b 0x384260bc4b11cc5 0x17944874c3d8eb2))) (q (q (w 0x318e2f38bc8921f 0x241264ec4911ce9 0x1b9c18f49058bca 0x221e2518886863f) (w 0x26a2657c5c519e1 0x6448b49a98e1a 0x33c63868d90922f 0x2ca21a3c3bb068d)) (q (w 0x1d8443d43bb8da6 0x269e00589a690f7 0x1e12594c0e31965 0x181431247858da2) (w 0x1e0e36a87828c4b 0x3412659c6d11a29 0x1b7c57f425584aa 0x2cc63638b3095ff))))))) (q (q (q (q (q (q (w 0x32da353c6a30d4d 0x1b3c6924cb7818a 0x84e108821299e7 0x219a217c6e5085d) (w 0x147c62648678d8e 0x24de36f8936989b 0x15462a883b90aa9 0x32ba2aac2c90049)) (q (w 0x1d5c6784caf8dc6 0x269e02c89a699e3 0x952659c4e51965 0x1b2c57f42558b9a) (w 0x84e367821295ff 0x33d61d280351b05 0x34164a9806b115d 0x34564a9805915d1))) (q (q (w 0x165246cc6e311b1 0x64e2c181930dae 0xd62495c92b0295 0x1d6c5a343598006) (w 0x1c3c27b8adc9a4b 0x351e2fd8b9c9a5b 0x30026abc42b0afd 0x1abc35a8721170e)) (q (w 0x8f45cb46b58da2 0x68c47181ef03e6 0x1b7c3748a02970f 0x34a64f98d28972f) (w 0x1ce26adc70d0d89 0x34a26bac62f05fe 0x321a6c8c4f109fe 0x2d1c32b822f1826)))) (q (q (q (w 0x1cc43168d290a72 0x27cc1458d911556 0x15e26c8c70d123a 0x23e26cec4290946) (w 0x7ba6d3c98b01ee 0x18da6d8c0550392 0x3cc40e4dcb87ae 0x144c2b34df781fa)) (q (w 0x209429a45138de2 0x18642c845358f76 0x35e60758d78904b 0x35e4236838908d1) (w 0x1dd43cb80ca8713 0x37c6f247758006 0x38c4a483488f2f 0x149429089dc9293))) (q (q (w 0x23a428f88fa9bcb 0x1d1c3624de59bca 0x1b7c370897a8e8f 0x385632e87549c23) (w 0x38444c486ed13b1 0x29fe53f84769c23 0x37aa5accb590f9d 0x122c6204abf957e)) (q (w 0x30263078c089883 0x1c8247ec8fd0af5 0xcac04d4e1985e2 0x38863b78bde8137) (w 0x2b4a602cc050e85 0x16542c983cb0c36 0xdf46074e238006 0x17e1b1805e981f))))) (q (q (q (q (w 0xc293852d15a5 0x38b63ad8d0c8a4f 0x38c64cc86350e61 0x38ce2b283c70ac1) (w 0x300a046c0030119 0xc6344c038006 0x30860018c2098d3 0x1e02004c0030011)) (q (w 0xc3bd47818006 0x1dfe001877e8ef7 0x30ea3dfc0030f7d 0xc22e4c3b8006) (w 0x1ef600187bc88bb 0x7ea3bcc0030ef1 0xc6a141fb8006 0x2b4e0018ad29a87))) (q (q (w 0x153a001c003136d 0x1aa45d049b78986 0x2e862fa86fa8d53 0x38d6256849513b1) (w 0x2b4c400825d0825 0x19c41f4825d8f76 0x43c30385651c66 0xdc0d947bb846a)) (q (w 0x7cc1d486270c5e 0x31ba400c5fd0d2e 0x3441a54e37890e 0x10f423484671bea) (w 0x7c46a781c909e6 0x1b458485fd1002 0x7240f848019432 0x12144004e3f80aa)))) (q (q (q (w 0x7c42ef89989003 0x19c0e584d10786 0x22bc501856315a6 0x37bc33886450ee2) (w 0x2004335825f04ce 0x287c4c48e37138e 0x18f40b285590e76 0x1bfc6668a310c0e)) (q (w 0x94c08787410e12 0x149418d8743046a 0x2cee2ff8b3a8787 0x1f7419f87bb0786) (w 0x5943e687c91062 0x1d043848ccd0e86 0x26ea3ddc31b0a4a 0x1d8c4e247cd8942))) (q (q (w 0x17fc0124e599392 0x398e72680249cb7 0x17ac5014e658586 0x2862739caa91ccf) (w 0x39ce7398e758bfa 0x280c03381cb03d1 0x39d41338def115e 0xa5c0c78e7304a6)) (q (w 0xa3c16180250f76 0xadc1628e651312 0x149435487410d42 0x7ca739c31b02ca) (w 0x2ba273ac25300da 0xe92066c0cd01b2 0x121c1b689c706c6 0x39fe64d847908fe)))))) (q (q (q (q (q (w 0x31bc73f848508f1 0x2904292806d15f6 0x39cc73a833f0fb6 0xa5c0c78e651312) (w 0xadc16180250f76 0x28dc0b2828f058a 0x14943a086a10d52 0x171c4c047bb8636)) (q (w 0xa543dd4e7392fe 0x4be097814e852b 0x13b40618121029d 0x1ee43cd8821025e) (w 0x159471983e9075a 0x1e8c30381218ac2 0x4be3f188310fb6 0xdb41b18d9908dd))) (q (q (w 0x2764243847f138e 0x4bc24280ff1282 0x2fc3f1883100da 0x72c2ef81f0825f) (w 0x22bc50189f700ce 0x19bc6f786451c46 0x1a84666860704ce 0x94c3a087090d56)) (q (w 0x149418d8743046a 0x200471b89c6846b 0x13b423c8c6e89db 0x4bc19f8253046a) (w 0xb1415b8a1f1312 0x5941478b431076 0x28c43a1863d146e 0x43c3dd8709199a)))) (q (q (q (w 0xc6c2928741052a 0xadc1e18120825f 0x1e9c416833f058a 0xa3c087812f0fbe) (w 0x28c43a1860702ca 0x14943a08709199a 0x92090c7bb0636 0x1774489412f8586)) (q (w 0x486090812e846b 0x97214acb3b025d 0x1f3212ec5651c66 0x4821e1c6ef1c6a) (w 0x3841a641219cca 0x72c2ef85ba89db 0x31bc4c4466f8b0a 0x1b9436d86e71c9a))) (q (q (w 0x7a2090c12f0242 0xd8c4a0479b836a 0x271c06e846f0f4f 0x28ec46984d109ba) (w 0x12144c486d30776 0x121c3d389c68777 0xddc1fb89d90752 0x349a3d3c06d090a)) (q (w 0x1e9c3dcc3a501e2 0xe123d3c06d090a 0x72c3d387b901fe 0x121403681f303e2) (w 0x1e9e12989891c7e 0xdc422c80030759 0x14645d38435121a 0xe8c53683530db2))))) (q (q (q (q (w 0x3fc4ec8385074e 0x280c3718a0d021e 0x287c3a288d28007 0x137426f819f0b36) (w 0x12ac536803706d6 0x134450783a70746 0x11dc4ec474580da 0xebc3a2836d06ee)) (q (w 0x2bec0e581c30006 0x38fc03681f303e2 0x15842b28e330812 0x222454885250f4e) (w 0x223c418888b1686 0x2624097833f04a6 0x69c1628e65056e 0x59418d81211122))) (q (q (w 0x28643398dea8007 0x28f42f585fd1406 0x17dc4fb86d71112 0x1b8c0da8cde8ce7) (w 0x17f450181e91432 0x1d162e185eb00da 0x17dc4fb8673031e 0x19ce129888b108a)) (q (w 0x89c5298c230365 0x18542268739138e 0x63c0f285930b2a 0x1dc436b87450b06) (w 0x17ac2fe89f71406 0xeec2688a1f0bee 0x19cc2b28563090a 0x4bc73280030b86)))) (q (q (q (w 0xcfc12982c5056e 0x28f452188451062 0x2224445888f034e 0x1cec14781211122) (w 0x59429285590636 0x18fc2e288d88007 0x1ecc0e041218b06 0x17fc5e743bb8f7a)) (q (w 0x126624c8dc48ce7 0x1b5e28b84d31b19 0x6c008801710bd 0x1084349474593ca) (w 0x1e041d647a78c5a 0x1ee60b58d688f67 0x1cc23ddc3d50741 0x17ac2dd47cd8d7a))) (q (q (w 0x8bc0a547df8d82 0x6245c447e38462 0x20860d585a49003 0x191439e83e70ce9) (w 0x21ac403886314b2 0x7f4103830491b3 0x147428b87f6921b 0x294e57a87549227)) (q (w 0x11ba59dc4dd1c55 0xd8c0708b898956 0x37e43618c5c974f 0x308e07182cf0542) (w 0x33363fb87e706e9 0x1f6266fc0b30231 0x292a6b4c0f101f6 0x18fc1114a4b8e02)))))))))) (q (q (q (w 0x366630f8ad28447 0xad2257c5f3095d 0x339415a4e3383aa 0x2c7c1418e3299cb) (w 0x38ce0708118963f 0x270a71bc0e3125d 0xdb423b4e3f89ba 0x39fe30b86769ceb)) (q (w 0xd32740c0510049 0xca44794e8981a2 0x184c28a85210eaa 0x2d41a64e8b8c1e) (w 0x155450740b5806a 0x3a3e14189489d1b 0x25aa748c2bf141d 0xa0c1a44e93858a))) (q (q (w 0x3a5e02583849d2b 0x164a74cc2830569 0x35a210ac2150432 0x17141114d69830a) (w 0x1840d081ee8447 0xa8c06d83069d37 0x1a41d34e9d853e 0x3a861788ad29d3f)) (w 0x261274fc49f1d3d 0x135c38e4ea3857a 0x41c4c24ea58e06 0x41e18d831511e6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,572010483016966175),(3,35394955179117357827672437754220576856),(4,1769950938648330244),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(18,1376296),(19,792726454290980997),(20,8560104494653659848837),(23,66800826099900788803485832),(33,1044962122310688903),(35,113260906021007),(39,959366238378991749),(40,1843241),(41,8560262142083242008711),(47,7969952820925654245509),(59,547205164254908450115043344416),(70,47522051017481406482645614444041871364),(74,38884340957047103400135936313234882695),(77,77077212287142677800280218),(78,12819169447),(80,547233272554991255436640575520),(88,15827675737901775355923),(90,7342691439533838475398),(102,1116979029250982008),(115,990910679572783237),(131,129207045709887),(135,67),(144,38387564200851427920691238),(145,77078245219249011094184093),(147,9224371956933029240979),(151,1376309),(152,708130115659372115452030607389),(161,1035950524204638342),(163,544759509646406076895413289100),(190,118211795656837),(191,1121513419298078901),(192,1144052860529279200),(193,42374213557361993507322083172036567122),(194,100617462030469),(201,107598235332395619655786537),(203,10773132750418941878276),(204,10773348923201055662084),(211,3547457),(215,810742502202318980),(216,1026915284316102788),(217,1026919682631049348),(224,10846928735012546469894),(233,819750800968704134),(234,1035923583082487942),(235,1035927981531652230),(239,8892344050210917433480),(246,8560068465856640852101),(253,1769972931565568044),(265,114861087508177387602190381),(266,107598678058756990325727277),(270,16644489257),(273,314474553264290111771061502000),(276,125355601207437),(282,130857387729111),(283,59488916131983744046680402108340305926),(295,131957436235919),(298,4538408008270983061545),(302,32154285007306824286073151482985696119679000887328),(304,139654620700759),(313,5172611206758950477435745191829649),(320,14905230450026009223186),(325,9445881522748665897167),(329,1031424932129874068),(330,16710836277),(348,136351656091689),(357,16712081624),(359,118757994430599),(371,14020088509750529450013),(381,9335106447525364908189),(398,115457101795695840444506143),(399,14093884489946423025695),(402,6973648475517619568776),(407,139650796011678),(408,140204444491992),(411,4686035998007800537158),(416,1040424433796546693),(419,77078319244940828349309135),(420,117110136520868),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,30225949706249592599789572),(431,972890232742617221),(437,1026937276964839556),(441,304568916554973918433905401888),(442,1468229558850871302),(450,1035945575865442438),(452,66498779337645340180627590),(470,15053020595190753755202),(472,923326993851793540),(475,932334193106534532),(477,262460819745340580137078677510),(478,986377388634980484),(480,119860593524899),(481,136903760986196),(487,881448370657337264750505599044),(495,20771581045703950444968155034079952928),(514,2393581855892524282402704458301478),(535,115465033918161135642280023),(547,981902380739747986),(554,8458230324885248585012813404741700),(558,1842030525603495980),(571,1540282755513507910),(574,9408812373322977894598),(588,139104932864215),(594,140754200305877),(599,140754200338657),(608,7637744759774295195784),(630,7859209280796557983878),(646,1135030266232471708),(649,2454463750953809599533818548191264),(652,314472436869243447634991497248),(653,106389051204313617334009887),(659,2576128491667288936085707345477676),(666,2555846082366163931527589801771038),(667,1139534415481462938),(673,9445746394416597434527),(680,1144037465621446814),(682,1376377),(699,981901280825409620),(707,15436906723),(729,9335178524913900683425),(752,136905372786901),(756,1139534415213011125),(776,1044953874766020741),(786,307042076661112988414421516332),(792,633898146676441616215547707565),(795,1080994217999302828),(796,1135039063399170220),(797,9335178533710866424028),(806,13503521126143398363182),(816,1144046262788341966),(817,1144046262788341934),(818,1080995317645164718),(819,1144046262788145326),(820,1144045712428351662),(823,1071983720276615337),(825,16711868585),(851,37783396443447944108728380),(852,1720444882952634419),(856,1153061709319749822),(858,309512818362206001125778497556),(859,126035018231867610875183154),(870,299617157098853705932455166022),(875,2352999701897524548000900513529876),(890,1153054010859290784),(901,14905536733288342437946),(907,1017933926403367090),(908,1144052860663316666),(915,9482765988852080984242),(929,1720444884026638398),(930,1008926177124515936),(931,9482775003198496850098),(932,42706621913894438075605797736637579396),(943,1491011),(954,19949194611137382822494212),(955,106389936675054051691593757),(956,1751958533056086060),(957,1787965337157812228),(958,93394131665628081068408852),(959,1823994134176776196),(960,1842008532686258180),(961,1032474637598514425730978979908),(962,126035128795223068785541180),(963,103366375415972),(964,99515802632276),(965,3547445),(966,14020097521899197530204),(967,116010624778388),(968,1049447026616762533),(969,9998612718994336612418),(970,14757656497436332810258),(971,972877036052947077),(972,3252501),(973,792726454156722215),(974,3416349),(975,19275672131039408277628379748389519372),(976,3547421),(977,3383583),(979,9445872508952140120269),(980,3547423),(982,3252517),(983,3285285),(985,262470492037476332790507159556),(986,3285287),(987,9335097462319832539309),(988,12987070831177568550941),(989,8154433770812364849288),(990,1783483730447679532),(991,1819512527466643500),(992,8560185559446818193543),(993,131403921899695),(994,14794766178158820032578),(995,14942340130748496445506),(996,3416373),(997,3547447),(998,1153060608667254963),(999,14020088513050473963580),(1000,3383607),(1001,9482639885313399488648),(1002,990912328840544404),(1003,126035018123768025208995866),(1004,129202415255684),(1007,1071983716921057446),(1009,8744747577974843482260),(1010,1950092727538810912),(1011,3252551),(1012,2535588435190149223542019976560672),(1013,262473514794756239832709087236),(1015,3285319),(1016,3318097),(1017,125908511531156),(1018,80273342496875),(1019,14610298737421724516418),(1020,756685010740740136),(1021,1026900988382969956),(1022,954843394345042004),(1023,277330608654923736974124138512),(1024,8634116660276118233255),(1025,1134987379439861884),(1027,3481969),(1028,3449173),(1030,2576175541550174941234547688718396),(1032,9445881522744773197999),(1034,1724912746170286112),(1036,3514711),(1038,1143994578694602878),(1039,1080944183911415920),(1040,8707908163811694452869),(1042,881448370989392170525762625604),(1043,963850593599782998),(1048,3514721),(1049,819735405523927094),(1052,11806488197315359408159),(1053,3449189),(1054,3481957),(1056,38388006967746293205008422),(1058,3449191),(1059,3481959),(1060,2576175540340474259280834415018016),(1061,14462751817976295047214),(1062,1035908187637710950),(1066,2393604140929220610521119093817382),(1067,3023201),(1068,9298019300196190748820),(1070,124826092412252981700476978),(1071,1008886589873487968),(1072,810728206269186100),(1075,2535600813381616266739538607964192),(1076,544992735825420373),(1080,657604719426961424),(1081,38387896309796549677416479),(1082,37783101318059662709923844),(1084,100617260679231),(1085,631425893485978637699567075476),(1090,13208413748962578186278),(1091,9335065928322052685958),(1099,7707882694237168135828367953592380),(1103,1085493419378909320),(1110,9335178533710396661980),(1114,1148557009375518910),(1119,1144046262788145329),(1120,8412530547011919970441),(1132,933445177517486532621052477519),(1137,1031427681311695017),(1138,4686035993059998187551),(1150,9445746396616225054880),(1152,9445818456959310536864),(1154,1085494517078286505),(1156,1062975418758766761),(1157,1117012568181407864),(1158,103915929854108),(1159,1085494515534733448),(1161,119687567288493311217205314),(1163,972894629648466067),(1165,104466155495590),(1167,9445881516150992003248),(1169,1044962122310951047),(1170,1085495068646211720),(1171,108314177585284),(1173,594282856124500891624589729940),(1175,123706400833684),(1177,106389641527145573804253216),(1179,63477573954799910680975157320468930647),(1183,125359158239381),(1184,136351723847800),(1188,8412674663849934520452),(1189,8560320682280187363476),(1192,8412530547011919970436),(1198,76171218997788997823201428),(1210,2040049),(1211,77380144857964065217847501),(1223,240188780625134525140777033757),(1224,9408893443614701092999),(1225,314474552895283167754157989920),(1226,9445872513899875238061),(1228,77380587633869427754893516),(1229,1040457421293019305),(1230,633901773527669425848832401556),(1231,2576175540340953888138649257287712),(1232,2576175538829464527169595507990557),(1235,1040456870329131143),(1236,1148555905836744852),(1237,2040037),(1238,1031423831812767891),(1240,2454458795566616722231602266636319),(1241,86871083065377),(1242,8892344072204706979976),(1243,8265145769249180598430),(1244,125358553636981),(1285,1080983771162443888),(1298,8892375604550803300525),(1299,8265105215405815439414),(1300,8855473083358559150134),(1301,1008923978503233625),(1302,626473226892776360600414953525),(1303,846776247090651269),(1304,14093884498194169839678),(1305,14093884498192558907423),(1306,12618104422856315822165),(1307,1720444882952806462),(1308,8523332619641111781512),(1309,14020097521899197399100),(1310,3416421),(1311,3023205),(1312,3383639),(1313,3416445),(1314,3121505),(1315,2535603292888878138225496202870816),(1316,1071984270166614182),(1317,115457101809206640602046526),(1318,1153061708313116883),(1319,108203214782563847118823462),(1320,1130524467246309524),(1321,631424986680973997978596769954),(1322,1153061709319864540),(1323,633902378470221580884208165026),(1324,3383679),(1325,3137917),(1326,38388006981251043833643039),(1327,77380587593332632860598448),(1328,1121527164670107874),(1329,13245334269153927553118),(1330,1130522268021465221),(1331,3121521),(1332,108203214782563847118823494),(1333,977380083239649332),(1334,14563606612),(1335,14563606624),(1336,119309091897396),(1337,14130750960895399886936),(1338,990910679573217461),(1339,117111210303650),(1340,2810197),(1341,124258908258427),(1342,1148557009375428796),(1343,1589822351414583366),(1344,2576168112700718175857000131002400),(1345,19608465930100859682899665421626540052),(1346,1148557009375502556),(1347,1148557009912398040),(1348,9408979012007419617453),(1349,14563410004),(1350,16712081621),(1351,140204444623064),(1352,3416405),(1353,106691983639995675218427924),(1354,1062975421309026473),(1355,2393564522011669832017055712854048),(1356,8560329705973257527465),(1357,1044962122311327910),(1358,14130642861308592652320),(1359,138554573168781),(1360,1139529467276443853),(1361,1153061709319864508),(1362,119309226115126),(1363,1720444885033271351),(1364,314470925933343354736590848032),(1365,1148557008301686972),(1366,8412724170455587283040),(1367,16711983320),(1368,139104932995285),(1369,81919253839900),(1370,119309092192308),(1371,990910679573176468),(1372,9335178522163913654413),(1373,125908847091925),(1374,12986944725439730024479),(1375,2535588436701712375976671587041316),(1376,279807093712985204193801535505),(1377,819737051435286580),(1378,16711876777),(1379,1116974629257904180),(1380,9445872508951536042172),(1381,1143996227424780340),(1382,4686035992510107738141),(1383,13171484234767120597040),(1384,1080945831702069300),(1385,262470492037476332793191841836),(1386,103366241001619),(1387,117110606307475),(1388,968383332164452484),(1389,846776247359185044),(1390,9445872513898734067869),(1391,1720444885033213983),(1392,9335025395928627650708),(1393,103366375415956),(1394,1044953874564694152),(1395,1053947328648847525),(1396,1116972980930379896),(1397,14563606614),(1398,1032479775975951629076266516540),(1399,19275915559573569796066474858350149652),(1400,972894631258988691),(1401,13245307245357341409368),(1402,9408893424920318804130),(1403,3514709),(1404,75566202636138020875944082),(1405,127554691555464),(1406,3449209),(1407,4464580490782332067860),(1408,3383655),(1409,15790975940827720417333),(1410,14093884494344268505150),(1411,9408852908469007302810),(1412,92919672406128),(1413,1053966022494265479),(1414,127005405552775),(1415,77380144857964063808397509),(1416,633896030576569881606447734944),(1417,2454463750953809577013621186773060),(1418,8892375573760652378248),(1419,77380587593332631719485609),(1420,1148544910854865071),(1421,711649014467035166),(1422,703187724824897537175839735820),(1423,8486358058453056209064),(1424,15369674899),(1425,139646836129846),(1426,38388007003775639376035900),(1427,114852565071887884945686588),(1428,66498890031610684440100996),(1429,1017935026519163058),(1430,972894631258988692),(1431,963849490866249769),(1432,103065538353158300222816316),(1433,100617393963038),(1434,972870438983278725),(1435,100617394241588),(1436,116559507521589),(1437,106390084249006641569767455),(1438,1044961022799683748),(1439,9335065929974743187604),(1440,16712007893),(1441,3449175),(1442,3137879),(1443,1153061709319880926),(1444,8560329700476370092167),(1445,2535603292888140214412753074626580),(1446,623994323983129723818510745796),(1447,76171182140357687318487176),(1448,38388007003775639510253630),(1449,9335106447525834768546),(1450,2535603292888472296343975930331168),(1451,12215287929),(1452,63145550647122476797166260155119534116),(1453,100617461989524),(1454,103367843486943064869191750),(1455,9335097462319832735940),(1456,1441255788768526368),(1457,99517748903997),(1458,633902378470239620021729198242),(1459,2576168112700238546999185020272672),(1460,77380661434346623051677854),(1461,1126024165750956215),(1462,9408924968811891458255),(1463,1139534965237235890),(1464,102762273731957281459183645),(1465,1062977070912282788),(1466,12581116359116990382112),(1467,8855464076159572877366),(1468,9445818464106941382829),(1469,314466089824209518745889587232),(1470,5192920853161189796119410466488524),(1471,1148555905367113890),(1472,102763306749625409194074141),(1473,14020088513050675388461),(1474,106389641527148872540094481),(1475,4746658320650659259604897197334664),(1476,120960574849172),(1477,309521886043754414385807376404),(1478,107598936367221066481573956),(1479,8633927506343123763357),(1480,309519165702405850142901403680),(1481,2292179711696774792755625400336416),(1482,118757793104017),(1483,136354877857879),(1484,103366375415941),(1485,99517749108884),(1486,139104932995304),(1487,9335097462319832473764),(1488,136904567357609),(1489,1148548761561579679),(1490,1153061709319880894),(1491,14765695109),(1492,6715317457704702353462),(1493,1071984270167023814),(1494,8560320698775009263749),(1495,136904768676053),(1496,292188911588520834529724375060),(1497,14020088513050675347509),(1498,9408965508355497320607),(1499,14020088509750529458227),(1500,29319919509905216216023072),(1501,15237542081323072151634),(1502,1126024165952250003),(1503,1148548761762881695),(1504,140754200436965),(1505,7969952822021810364549),(1506,139650191917182),(1507,117659959361622),(1508,2040040),(1509,14093884498192559169598),(1510,117659019165749),(1511,16712007895),(1512,7674566190327676371077),(1513,12618036868861905264725),(1514,292183169117072673797705039903),(1515,972891881875767367),(1516,114852565098911132782731356),(1517,948300457841202021045948170271),(1518,53199193175658590463164552),(1519,17181909205),(1520,936835043887792261),(1521,16980582625),(1522,13208413752811003355174),(1523,11806425148020893155345),(1524,15348222542466727428166),(1525,100067638149161),(1526,103366241058973),(1527,314474553079800153585719427120),(1528,14093884498192760496183),(1529,16712007905),(1530,972895731307806868),(1531,3137893),(1532,113260906135695),(1533,140204444491991),(1534,1153060604975915181),(1535,14093884496544566927454),(1536,102763306749625409193877524),(1537,2150128559605231334346751075393563),(1538,314470926191642825358326612016),(1539,3137895),(1540,9408915964908889538722),(1541,3121509),(1542,8302007728900404797638),(1543,1040455223679320279),(1544,136351522422825),(1545,633901773896631326170330546338),(1546,314474552157359355011298205716),(1547,132506520920197),(1548,1026924081684324520),(1549,106389936675054052161806368),(1550,1144046262788087982),(1551,943345977527269471525785878569),(1552,314470321470415540720478142508),(1553,972894630118334624),(1554,16711999713),(1555,14093884498194169970750),(1556,972877037261029509),(1557,122407650373614628820762655),(1558,16712081633),(1559,1121524414547886164),(1560,108203399286036679835312198),(1561,9445872500154570481824),(1562,136904970150000),(1563,8486358058452854907048),(1564,118757994504325),(1565,389300641935232441916208542080817074249745),(1566,9408979020804116619421),(1567,1040432131183337631),(1568,299617157098853710880727294034),(1569,108206203191132585085124646),(1570,9445872513900143747292),(1571,972891882009985093),(1572,14130737436900499054677),(1573,2535588431865492539137347690135584),(1574,38386973837479377283317791),(1575,138552693170293),(1576,118211795779765),(1577,9445872513900143747260),(1578,8855473099851636269140),(1579,38388006855147505353941023),(1580,6896633338210444523070281029951570),(1581,38388006850629059836379167),(1582,972894631594852533),(1583,15680241429891399876688),(1584,124807187701924),(1585,2040039),(1586,124806717800596),(1587,14093884496544566927422),(1588,3166850113202627131669033295454382120826470417),(1589,117659959279749),(1590,1720444884831887391),(1591,136351723749462),(1592,115759333232568055993253919),(1593,1148555358832672879),(1594,9445818463007429894320),(1595,1135011021691650204),(1596,1148538315999994054),(1597,1031423832416747653),(1598,314470925933343354736590790688),(1599,314470925933311828438882189343),(1600,111225861386506744800010288),(1601,99515734925349),(1602,1135007172124975158),(1603,77380661380303427791585442),(1604,1135033560404377661),(1605,1153061709118423103),(1606,77380587570812985120686244),(1607,633902377769191254640641196191),(1608,963869838073380998),(1609,14093884498192089202719),(1610,14093884496545103724606),(1611,8855473082259450224692),(1612,139650191056927),(1613,8560262128336930668676),(1614,1085493418707820751),(1615,824258248953725061),(1616,8855464075059792781364),(1617,8855464076159304409142),(1618,9298240002412830990441),(1619,1540297599323136085),(1620,1080990362527146085),(1621,98966516506685),(1622,138553766912117),(1623,13208440776058035019846),(1624,7859263343234412232836),(1625,126035128849273411341033549),(1626,125356406153333),(1627,2048751176628746425861783922286597),(1628,77077913385045456571408520),(1629,100616589312040),(1630,100617394618420),(1631,9408924972110828724393),(1632,9408924972111030050985),(1633,128452648465125391567962148),(1634,103366241173637),(1635,564567155771003225575670390932),(1636,126035128867289459990429732),(1637,107600485893721058859302980),(1638,262474119257666047147430658054),(1639,123314603042287727034376258),(1640,1139540462862303411),(1641,111225344864159682825683021),(1642,1117018059497611305),(1643,1080994217999442092),(1644,21103847432788343848839105142306635796),(1645,77078171589914098054824056),(1646,1153060607593251003),(1647,118757994422408),(1648,999917878962176135),(1649,7969930302377627287687),(1650,8486358058452854882472),(1651,9445872513899875115196),(1652,1148536666665402575),(1653,8117540287063797440645),(1654,1144034165945630846),(1655,7674638256169058181253),(1656,1148557009912176828),(1657,940942028867007175288410374204),(1658,70126110225840184721842312),(1659,107599010140684363347304516),(1660,117109331067028),(1661,14020097521898996146236),(1662,940910600596194861120471334972),(1663,1032479775865302696979031826468),(1664,120960709206197),(1665,1711436585662906427),(1666,1116968032187777040),(1667,12544308438262711230531),(1668,127008492937429),(1669,1148557009375576286),(1670,9445881522747390484639),(1671,13134604256868827963428),(1672,1148557009375445182),(1673,1139542110049312935),(1674,9150242661430939549736),(1675,59490092511740755843565005894603890720),(1676,77380661380308928101482672),(1677,107598678076773038438522948),(1678,1720444884563615838),(1679,1071984270166999255),(1680,8892375587506359509128),(1681,99517749108869),(1682,1148557009174143198),(1683,108312969494662),(1684,1026940575633997924),(1685,631425591586668718407550746814),(1686,1153060607526084765),(1687,9408924972660920205478),(1688,14093884494345342009403),(1689,623989487689483388551901184148),(1690,309521886338924840862032855069),(1691,1044953874766004393),(1692,631425893486019173392600809631),(1693,70730204196258027511496836),(1694,8892375605650314944687),(1695,1148557009375109293),(1696,981902380337037398),(1697,519972560421519405021911862392804667146284),(1698,631425893486019173392735183010),(1699,139104932995241),(1700,136904701681775),(1701,8560329700476840444040),(1702,8892371093803612373128),(1703,1117025213370474616),(1704,1130528863346401448),(1705,9445872508951535780027),(1706,517285692445250616277695290870702271012946),(1707,9445746396616224669841),(1708,8412562074958963245224),(1709,1148557008368713906),(1710,5192923331761462141452026243301538),(1711,2576175539736011349473519827648544),(1712,77380661366798129219485894),(1713,1121517267924459677),(1714,1148557009912430780),(1715,5172640921855320734684142732902562),(1716,129204898668713),(1717,12617949347),(1718,138000857333908),(1719,9297978721614351212598),(1720,8458212976799737115084156371116100),(1721,959366236432547868),(1722,9445872508950931742893),(1723,67797767473017683897881850256382509088),(1724,7859209291242790887558),(1725,13614134027244725207072),(1726,2292179711696774801765023678332960),(1727,8560262142083711697029),(1728,14020088509751603462235),(1729,70126110225840184721735812),(1730,70126220951332925597876358),(1731,8560293671679284527240),(1732,8597182655677722960034),(1733,140754200355045),(1734,2352999702804366491168061698342932),(1735,77380661420845722727334094),(1736,77380661434357071231066212),(1737,5192923331759285186911614091829302),(1738,38825129559574344707721234465485113576522139844649),(1739,564565947730748943468252430468),(1740,20771479616327491572077834781940203566),(1741,14093884498194169970782),(1742,9445818456959444811989),(1743,9445881522748665798861),(1744,1148557009375060127),(1745,1144046262788169902),(1746,70730019575680607756501149),(1747,138546787041310),(1748,484610609670279557481964371596796982788100),(1749,140204713124056),(1750,42374031010737102727923642424743968927),(1751,1468220762757849127),(1752,1044935730206638215),(1753,1148550411634622662),(1754,119861130461395),(1755,17181909207),(1756,139100503318685),(1757,117112082825364),(1758,12987052816779059044381),(1759,103366241173661),(1760,118759403815045),(1761,9445746397715736682656),(1762,139104932864216),(1763,940945655644529074519124279397),(1764,990910679573217349),(1765,1080994217999343788),(1766,17181909233),(1767,77380144830940816776732848),(1768,17114800353),(1769,8560329682331811217544),(1770,17114800369),(1771,111225344855152483302244369),(1772,633902377769191259588846256290),(1773,1031448024491663570),(1774,950348591616041092),(1775,2454463750953809599534918059819040),(1776,309519165813126866775161995317),(1777,292183169190877665041144496160),(1778,1144031963700273247),(1779,9445881505702812721327),(1780,139104932995288),(1781,107598678099293235598630948),(1782,14093884491596093440062),(1783,14093884491596093464607),(1784,37783285731457754704044064),(1785,9445818456959444770976),(1786,990910679573217413),(1787,139652406214782),(1788,887312492832915590),(1789,66498779337639292866560134),(1790,17181909161),(1791,2097401),(1792,12987079838376353505309),(1793,9445881516150320775343),(1794,292183169117072673797705031709),(1795,1013430876733325493),(1796,1071984270166999247),(1797,1148545463832297679),(1798,1031427680908943508),(1799,9445881521099398504670),(1800,136353804632183),(1801,125906229543045),(1802,9408965504507206680751),(1803,9445881516150522241214),(1804,14020088513050675216429),(1805,8449581677640984625285),(1806,70126147164355531113824388),(1807,1031443076219551892),(1808,9372081033455855206613),(1809,32519705027659348935003224510071125509804759826468),(1810,115758927359171785233547332),(1811,972894631594926228),(1812,9408879927867479834831),(1813,12986944728738600517663),(1814,9408979012007553851551),(1815,1544804499565822007),(1816,77380587633869427217891501),(1817,972894628238917765),(1818,119311306784854),(1819,1013427026294808736),(1820,13577312605488242360361),(1821,14093884496544902529079),(1822,14020088509751603462197),(1823,1058462469054013533),(1824,1044962122512277639),(1825,1121528813937500375),(1826,9335137996365948010660),(1827,77077839584536372819968158),(1828,1153058409979617496),(1829,16711852201),(1830,2039977),(1831,77682818935635852163195028),(1832,1157564206750924981),(1833,139102651064525),(1834,1139529467276443805),(1835,1153060607593439420),(1836,9482747966750479745108),(1837,16712015912),(1838,125908847075509),(1839,77380661380311127192035536),(1840,77380144857966262831538351),(1841,2039848),(1842,2039861),(1843,1117020812034900070),(1844,1044962122512498852),(1845,1071984270166909094),(1846,16711950505),(1847,16711950376),(1848,2040033),(1849,8486529194685113376822),(1850,1540340480276627543),(1851,8560329700476370673800),(1852,2393564521407059343750802237030431),(1853,8560329674634894049415),(1854,106389641527145573938094097),(1855,111225787599531549473415216),(1856,1843368),(1857,125906229469331),(1858,70126147096801536703266948),(1859,8892375602351109079176),(1860,7859209280796557885572),(1861,9408897924116127670359),(1862,16644923560),(1863,8412674664949647474820),(1864,16644923447),(1865,15772057721),(1866,117110270763172),(1867,126458200178887),(1868,104465887043750),(1869,1044934630695026821),(1870,9297996782198054027428),(1871,1044953325010206865),(1872,2535563670948496279326199804018734),(1873,15772074025),(1874,14020088509751603454037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4a753c309067d 0x121c2b04ea98c86 0x1c0438f4eab89ba 0x3abe26a8c209d5b) (w 0x21fc580883b1b29 0x36562c1887710fa 0x138c4e18d63119d 0x15726b1c4d109ba)) (q (w 0xcd46334eb18a3e 0x214444687cf0cee 0x210c58088471486 0xcd6380863f0c2e) (w 0x41e52c81070e85 0x253e5e485ff129d 0x2f224f2ce8113c9 0x6446644c35986a))) (q (q (w 0x1c0c12a882b15a6 0x1584207840b0e0a 0x26943018d7d148e 0x20da12ac6170d9e) (w 0xd4c21985911776 0x170c06e846f08d2 0x134427188cf1c7e 0x337c3ec46038d9e)) (q (w 0x233c03480f51872 0x5940b588ab11e6 0x9523ecc15902da 0x1ba42c185c30c06) (w 0x3a2c75146038c2e 0x1d5c50987d90c06 0x27cc61a894f04c6 0x179c4ff89d50be6)))) (q (q (q (w 0x180e5e48dff0de6 0x18fc37483731501 0x3dc4c243738a3e 0x31f463f831511e6) (w 0xdcc268873705ba 0x285c3b7851f0fb2 0x27546ff86f30c06 0x98c335860d0c26)) (q (w 0x27fc61a8559129e 0x331a1b9cbc90bce 0x362406d81750a12 0xbb4179896b119e) (w 0x22ac1848b9105ba 0x2e4c28a84110eaa 0x185c3ec8d6304aa 0x183c30987571426))) (q (q (w 0x170c1df83b51252 0x15644a7826303b2 0x17cc4f985e713fe 0xdcc6db849d1792) (w 0x2c7c4b54255986a 0xc2418a82c3130a 0x134439b82dd18fa 0x184c08388290ac2)) (q (w 0x1dbc0ec860d0412 0x1f642ac866b1b6e 0x27fc12a8a170c7e 0x2f244a78c350bce) (w 0x23ca083c373093a 0x285c083852501f2 0x4ba083c37304aa 0x13445c8425583b2))))) (q (q (q (q (w 0x3a3c16e8309174e 0x9544b58d59163e 0x82410182bd130a 0x253c61a826303b2) (w 0x2f242f989f30bce 0x12143ec84871386 0x1cb453a4209820e 0x1e444a482a70d86)) (q (w 0x9560718e5106c6 0x2f7c12a812f12d5 0x121c4e182091426 0x17cc4a781d90406) (w 0x41e08384851792 0x253c15e80ff1309 0x7644f2810713aa 0xc3c6984107929e))) (q (q (w 0x826131867c8407 0x15842b284d5199d 0x1c14172871e84ab 0xdce3808bfe85cb) (w 0x187438e83c70ce9 0x21ac40388651486 0xc6418787be876b 0x180e6188c66877f)) (q (w 0x2ffc306c6ab0b59 0x41c746460f8c7e 0x41c5078e931ad2 0x26140838e908c27) (w 0x151471641078c26 0x184e3ad86b08a8b 0xf3e1aa83cf08a5 0x182c0fc879510b9)))) (q (q (q (w 0x27e46c889fa8de7 0x208c275479593be 0x182437944eb8f8a 0x1f16382871e8de7) (w 0x2eca385c70b10b9 0x25ca3ecc6050c16 0x237c4b889630a8a 0x1dfc140482392b2)) (q (w 0x76e0ed8a4e8eff 0xe7a455c0f711d5 0x25f2467c5e30852 0xb8c3e248f39156) (w 0x235c6dc898c8f8b 0x261c07b88f491af 0x25260e885bc9253 0x22524a7c5e31a5d))) (q (q (w 0x19d24b5c17302f2 0xc721f7c3e507de 0x18d42d1431d8e12 0x1c241668740930b) (w 0x17643278baa859b 0x26960bb86f48e13 0x1ef618683170f79 0x270e3ad875913cd)) (q (w 0xad24d2c5011349 0x217a4eac18b0312 0x46c05849e581f6 0x27ce07d88028163) (w 0xa0c63d89ff81e2 0x283e4b889f91316 0x1672509c65d1a49 0x1bfc3a64a178bb2)))))) (q (q (q (q (q (w 0x285e2c28a16948f 0x252106c1070419 0x41c5884095820e 0xbee08382fa9503) (w 0x2d32588c107171d 0x41c5be4b1f820e 0x2b9e0838ae6969b 0x2d4a57ac10715e9)) (q (w 0x41c6474b53820e 0x295e0838a5696fb 0x425c7c1071971 0x41c00b4011820e) (w 0x6e083801a802f 0x35124c8c1071321 0x41c69c4bb3820e 0x30d60838d5c9863))) (q (q (w 0x36b2647c1071b49 0x41c6b34cb9820e 0x34ee0838d3a9a73 0x304a6a2c1071bb1) (w 0x41c5b24c13820e 0x9ce083827296cb 0x2e1a585c1071615 0x41c5294b87820e)) (q (w 0x41e083880094a7 0x159a13fc27f10b9 0x1e040b583ad078a 0x1dd6011810f0eea) (w 0x2792400c1d90aa9 0x1c1413f4d5981e2 0x8c08787ea84ff 0x358e00888609abb)))) (q (q (q (w 0x359e45e80f71165 0x35a66648c830e49 0xa8a6c4c7c314a5 0x25f4463828301b6) (w 0x5bc4704d9192c6 0x1f8c31b4da59b72 0x52c53e873707c2 0x10a420f863687c3)) (q (w 0x1c3454485790e62 0x3dc47d47e38eb6 0x6c4194dad931a 0x1f0c5a94dd98022) (w 0x1c345cd82a114a6 0x25f448c89ed0506 0x434088857a9c5b 0x2a246a281870546))) (q (q (w 0x200a71fc2830eb6 0x1c341f04e8b8036 0x5c42643e18602 0x1dea746c0110036) (w 0x11ec06280c106e2 0x32cc52084570fee 0x10d443288631522 0x32ce24486df0d96)) (q (w 0x34ba6b4ca431ad1 0x35a44324e8f8bca 0x3a1a6b4c6170de2 0x11ea748c06d0bfa) (w 0x1b44da8e9386da 0x24fc2bc4ea38962 0x3ace2fe84291d0e 0x20c41a189330fd5))))) (q (q (q (q (w 0xd0e36586f110da 0x1fae0d185f11295 0x358e00d80171ac5 0x3ad60c581870545) (w 0x17c40cf862b0b49 0x319416e88969d6f 0x380a44bc1a3054e 0x7ba701cb530656)) (q (w 0xcac1064eb9834a 0x3af652b8ae29d77 0x2df275fc28516d1 0x66c1ee86371b42) (w 0xa9c55187351d7e 0x3af43868e0d0542 0x17f474983a287bb 0x122436f843500da))) (q (q (w 0x10246d0c02506a6 0x114c4318a411002 0x1b7c37888651522 0x1dcc24486cb086a) (w 0x2aa749c5590dde 0x1fe402d8079085a 0x226413980ef01ea 0x9ce47f88dd1172)) (q (w 0x226603385fd1a41 0x229a47fc353113a 0x22661a983551132 0x3b060d080790071) (w 0x3ec4d98b1b00ce 0xafc6b388ff01ee 0x244c3cc80cb015a 0x1fac23d836d1132)))) (q (q (q (w 0x5640b5816d04e6 0x20041478e930ace 0x218c52080bf0a42 0xd4c683886d1062) (w 0x219454884530046 0x1b2c21a86df0de2 0x1bbc3b98aff0912 0xb1459942738ab2)) (q (w 0x9cc2908b571133 0x261c6b4834284e7 0x200428984091b42 0x8c4318a41017e) (w 0x1bc44328a9108a6 0x122436584350dbe 0x20ca47fc98b15fe 0x3bc07a80671d82))) (q (q (w 0x5ac0b68d67113a 0x2bfc05f88e111fe 0x2194548845306a6 0x1b2c21a86df0de2) (w 0x3043c048ff8912 0x148415f88fe9b43 0x23fe2aa85170a3a 0x225e4c5889712fd)) (q (w 0x252e0d185f71295 0x17f46a2819b1629 0x35a447a806d1612 0x3dc1498da711da) (w 0x155447f82a90506 0x2bfc05f85210a2a 0x9cc36f84890d96 0x9cc44c8b5704e7))))))) (q (q (q (q (q (q (w 0xafc4c642738a42 0x3792584c27311ff 0x11c41398e9381ee 0xb144b942739612) (w 0x35a475189869613 0x200449e897d112e 0x29045218aff017e 0x2a44229835310c6)) (q (w 0x10d436f86f110ca 0x9cc15f84890d96 0x3b0615f898a912f 0x177c7344897912e) (w 0x4400b8e8a9cd3 0x225e44b8b569d17 0x2b40d080fb0779 0xdc4659877b1b22))) (q (q (w 0x108420b89e10e8a 0x1b42fe83a3171e 0x341c154891913ce 0xa3c365845306a6) (w 0x219454884350912 0x32cc5004ec386da 0xe940bb85eb11a2 0x12c4036892f1d46)) (q (w 0x341c4318a410dbe 0x2194548845306a6 0x3b0c24486cb086a 0x9cc1b683ed0fee) (w 0x155422980231a0e 0x1bc44328a91086a 0x122457f80bf1ad2 0x11ec44b86cb0dbe)))) (q (q (q (w 0x1bc421a88631482 0xfb636586df0912 0xfb44f68ea31439 0x2fc13984351ad2) (w 0x1bc44318a4115fe 0x155436f84890d96 0x23b42978d5c87db 0x155414983ed01ee)) (q (w 0x21945488453017e 0x1b2c21a86df0de2 0xfb644b8aff0912 0x1c92659c177125d) (w 0x2fc1f683cb16c6 0x2a442298a4315fe 0x10d436f86f110ca 0x225c14184890d96))) (q (q (w 0x12f45b1872087db 0x2fc44b828307da 0x1bc44328a4315fe 0xfb624486cb0dbe) (w 0x5dc4b68cab164d 0x10d44b1892f1d46 0xb1424486df0d96 0x5dc65544bd804a)) (q (w 0x35741e58725125e 0x258c599852f0a52 0x2a4422983ed097a 0x290c4318a41086a) (w 0x122436586f110ca 0x9cc57f80bf0dbe 0xb1444b85551002 0xebc0e586648797))))) (q (q (q (q (w 0x21415a87610f86 0x8b457a8d4514a6 0x3c0d08039054e 0x5dc07889a91006) (w 0xa0c49780fb02f2 0x2fc57f422d80da 0x25541a9822d07db 0x1b44da422d9002)) (q (w 0x8b458944bd8962 0x122436f86cb086a 0xf2c4f58a230a2a 0x2352116c89704e6) (w 0x115c05f80c71966 0x1bc44b888651522 0xf2c4aa89eb045a 0x1b7c365843504e6))) (q (q (w 0x2d4a116c8010912 0x189c2d242738cae 0x3d441943cb8be2 0xc040568a2f112f) (w 0x238414788bd0196 0xdc451c89808197 0x1dd4204847b06da 0x32c0b580c10a26)) (q (w 0x218c520828f00da 0x8c1a9886d1062 0x2a4421a8aff08a6 0x122436586f110ca) (w 0x1e642aa82bf0dbe 0x43c11683551226 0x114c28b851d0a42 0x1b7c37888651522)))) (q (q (q (w 0x32e24486cb086a 0x261c45e816b0685 0x25fc70687eb0602 0x32c2aa82bf06a6) (w 0x2fc54884530046 0x145c3788aff10ca 0x1b7c36584350a3a 0x1b32065c22d0912)) (q (w 0x1f8c2b983a106da 0x2634258806d125e 0x1b7c36584351c5a 0x24ba1a1c3530912) (w 0xafc1a1457382e6 0x32c1168515017e 0x3a421a1c5890aaa 0xd0c57f46cd8962))) (q (q (w 0x1e6617c8b688687 0x1fdc29a811b0ef5 0xd0c58944bf897e 0x122436f86cb086a) (w 0x3afc19586b08687 0x3ad470682a316a6 0x1d6c1f6877b8346 0x263449e897d12fe)) (q (w 0x32c1a182bf1002 0x3622065c22d0a2a 0x2d4c74983438e1a 0x2fc1508b9b1d6a) (w 0xa0c28a847115fe 0x3ad43ad8ebc8fd7 0x2c8c1f682a91c5a 0xaa43f58555030a)))))) (q (q (q (q (q (w 0x32e11685150196 0x1cdc03e807f0c6d 0xcac70a407f8296 0x1d545df8eba87db) (w 0x2c4e0658b568fd7 0x46244cc5211131 0xbec39c4b2780ce 0x9c42fe8c7496c7)) (q (w 0x240c4b68af50c5e 0x270c400893b12c6 0x22644e186b1058a 0x145411680cb1626) (w 0x30ac140870a9387 0xf14312858b05c2 0x99c33d8677067e 0x5e445d889b0182))) (q (q (w 0x2bfc087815902ee 0x201c43781a710c6 0x2194548845310d6 0x10d436f89c30de2) (w 0x14a429784890d96 0x18f438d82a91046 0x2bd410783091a4a 0x22644b1875b0d62)) (q (w 0x32c4818515045a 0x24ec4b1892f1626 0x32c58988991002 0x2c241628aff017e) (w 0xafc6d240cb8196 0xa0615f88bc845b 0x383401243c5845a 0xf1418083e187c2)))) (q (q (q (w 0x3b041408521017e 0x137c26e84d11002 0x11c01343c58196 0xcac04d81570482) (w 0xe4588813b00f2 0x3c03081a1145e 0x5bc07780f51006 0x23e44aa88d501b6)) (q (w 0x36c11683e0808f 0x380c53e409b8602 0x26c140413b8eb2 0xf1422c8353008e) (w 0x134428a8801086a 0x2a4426f84dd0a42 0x1b2c06586f110ca 0x2d4a023c6df0912))) (q (q (w 0x36e46d3409b8686 0x137c02382a91ace 0x11e065852109ba 0x24ba116cc5f10d5) (w 0x200449e88bd01b6 0x11c47988e102e6 0x185411686f08503 0xf9c1f987311252)) (q (w 0x14d4386875b0276 0xa0427484e71316 0x1b2c47988e1120e 0x134428a84890dbe) (w 0x1d7c02380cb0972 0x255449789ea8277 0x4ee15f813a845b 0xa0613a85fd03e1))))) (q (q (q (q (w 0x11c1e2c2bf12f9 0xfce06d8cb287c3 0x12e6400893d117a 0x12e2294c1a31cd1) (w 0x32c1f084e9057e 0x1d6c3cc8aaa8973 0x32c26885151316 0x12e41f0813b029a)) (q (w 0x6846ac413b857e 0x1e1c17f809a87c3 0xf846c884e913d6 0x145440089471232) (w 0xa0c15480470196 0x370465d409b8276 0x200445c81770962 0x2bd45888ada8973))) (q (q (w 0xc941534535864e 0xad40898af50336 0xacc3aa43258506 0x72c4658a4f0c7a) (w 0x26a44648325036a 0x43445b86df0526 0x1b7c37888631602 0x37c07d801c8c4b)) (q (w 0xfcc312892f019e 0x122436584e90972 0x26c09d80cb0a2a 0x200471f89548973) (w 0x18f45798be48c4b 0x6d436f82b30306 0x10d419281cb140a 0x5dc4d484890d96)))) (q (q (q (w 0x43449a82a9141e 0x26c25c8e3f0c4a 0x4ec28a80cb09a2 0x8b6400822c8307) (w 0x8b406780df13e5 0x26c25c8e3f0306 0x134428a80470276 0x148459940478196)) (q (w 0x26e02382bf12b2 0x5dc400892f1275 0x26c4b184e91176 0x32f209dc0470196) (w 0x13a445d813b01b2 0x11c15f89590196 0x1d441938c128277 0x25c40c1c75b0e1a))) (q (q (w 0x256404d89630276 0x14540238903057e 0x11e16280cb09a2 0x26e13582710419) (w 0x8da065c1a30f0d 0x614591413b8b06 0x26344008957045b 0x11e0238b09008e)) (q (w 0xa9c35e81a300fd 0x11a03fc3010542 0x1ec409d4047857e 0x1d32004c00906b2) (w 0x4ee1c283fd07fe 0x1ac45d284030a9d 0xc962fe83a4846f 0xd66341865716c5)))))))) (q (q (q (q (q (q (q (w 0x2d4a25cc63d14d1 0x1e9c399869d0486 0x1a62312c62d0842 0xbe45a9809b0cae) (w 0x18b4398873307aa 0x66c3c3470b8e1a 0x6c00b801c8f33 0x11c43447a78022)) (q (w 0x7cc1138738808f 0x1d642fe82710c5e 0x208e2d983dc8f63 0xea402585eb0709) (w 0x22662a0856b0742 0x1844538e8310e1 0x1b3245bc05500ce 0x2cc4f248b986a6))) (q (q (w 0xa0c1f081850546 0x10a42fe869a87c3 0x241e4f9898a91f3 0xe941d085f71b95) (w 0x10c24abc06d0962 0x270e1d283a10bfa 0x10542b58665168d 0x2b6e1d283a10bd6)) (q (w 0x179432782710d29 0x2c2600b8dd895e7 0x2ae2589c6150b25 0x1fc0cd80830d7a) (w 0x28bc153814b0542 0x21342f58a9880ff 0x2d8e05988609573 0x832040c0810021)))) (q (q (q (w 0xd4455c42db85b6 0x5cc497897c9573 0x2c6a5f2c97d11c2 0x3dc0788c5f81f6) (w 0x14c428f8be5193e 0x7a25f2c555008e 0x7ba63acb53047e 0x317a65dc1cd0bbe)) (q (w 0x225c4704c5f81ee 0x2f9406780df18be 0x225e15f80470a62 0x308412e8215067d) (w 0x9762c187430c96 0xf3a325c89710d1 0x225e51e8a910b06 0x2f964cd8c1d0cdd))) (q (q (w 0x14c446f80f712b1 0xafc434864b008e 0xbec0a54047858a 0x218c52c8e3a8c97) (w 0x181c30586df0de2 0x308602384890d96 0x2b42c883570efd 0x28bc06587f513e2)) (q (w 0x13a438f88cd05ba 0x18240fc860b0c0a 0x2b64c189691346 0xdc44f8899b13f9) (w 0x7e623d8d0f06da 0x14c438fc0f711e1 0x1bc44318a590e7a 0x182c24486df0d96))))) (q (q (q (q (w 0x11c61089830c0e 0x72c2d689fc8eff 0x268e3048607036a 0x1fbc0e085ad06e9) (w 0x2b450841c18f6a 0x2bfc2688e3f01f6 0x278c0e086f3015e 0xca4478847b0a42)) (q (w 0x290458089a3056a 0x218c51e8a430d6e 0x1b2c21a86f110ca 0xeac30584890dbe) (w 0x2534304860703ee 0xa0c3bf8a151002 0x145402389691306 0x1ebc0cb81f8815b))) (q (q (w 0x451e8a410de6 0x2b44328863000a 0x1b7c36584350de2 0x20044a681f50912) (w 0xafc43480471306 0x233465989e28003 0x14290871e800b 0x20044a680bf018e)) (q (w 0x182c35b827d1306 0x437888650c12 0x10d436586df0912 0x1d6c2bc4005808e) (w 0x19d42988409142a 0x12c407b8a0911e2 0x145430386050d9a 0x23c419482b4815b)))) (q (q (q (w 0x2be28f8521142a 0xd4c05780ad13c5 0x1457f845909a2 0x2c044d187d91422) (w 0x9f44c18801129a 0x182430586b704f6 0x290c431886b100e 0x437888651522)) (q (w 0x10d436586df0912 0x60a000c869008e 0x2d6c48140058a02 0x4045744047830e) (w 0x30742dd40ad820a 0x4061a983a2815f 0x19ea082ca9f0071 0x88457a418390ae))) (q (q (w 0x23920e0c2b503d2 0x6144a041f5886a 0x7e6726800103ef 0x9f60008e4d12dd) (w 0x137c54941f983f2 0x31d21bac4351c02 0x2fdc6f643ab853a 0x18543b38a190b26)) (q (w 0x18262c187370e6a 0x182e38082f31695 0x139c1aa80750f3d 0x191c3228e228ceb) (w 0x55a379c6ab0e0e 0x2f6c56f4157849e 0x7bc0598d14849f 0xa4c0ec85f70052)))))) (q (q (q (q (q (w 0x32c5a981c30346 0x32e4988a1f13ee 0x2ffc39e8d4912cd 0x1c7e0cf8b9e8527) (w 0xa023bfca670f9d 0x2fc2b9428180d6 0x10d41f988d30c16 0x44c48c5711ee)) (q (w 0x3bc07a8ae88ae7 0x147c7178a348c17 0x99c68281f08f5f 0x27a23dac1d904a6) (w 0x11c470887af0ae6 0x15ce00081f91312 0x48a3ecc6530b75 0x7ca091c20d16fe))) (q (q (w 0x9a3f7c5fd04d6 0x1d4c01c82490486 0x28d4229851506a6 0x21dc43e8a411012) (w 0x28643b986170e4a 0xb74588832b0fde 0x1b430581a1145e 0x1c6c498843501b6)) (q (w 0x9e00089e909ba 0x200629081651bc5 0x10d4013886991ee 0x384400089e909ba) (w 0x7140f8402788e2 0xfcc013494d84d6 0x42b98a2103f2 0x5cc6e0860a804f)))) (q (q (q (w 0x44d1c55914de 0xdb46b88be893e3 0x10d436689b506a6 0x31644974a0980da) (w 0x21f4457880902f2 0x185c5c8872504ce 0x5745378a091432 0xbcc4f888f70626)) (q (w 0x446984e9086a 0x11c470889890ab2 0x2826000802703f2 0x1dd451c83711405) (w 0x114c1b680c106a6 0x2024418847b1802 0x21f444084091482 0xbcc39287e910ee))) (q (q (w 0x10d46f1851d1be2 0x36a23bac16b09d2 0x1ffc3908cb70d56 0x2bdc2b3883d1102) (w 0x35c4229882b1016 0x2846179816b09d2 0x2b4c1888257067d 0x20d441481a704fe)) (q (w 0x10242168567115e 0x16bc0dd8ad284af 0x205c521884705ce 0x280c1b6847b1026) (w 0x162c12b8cb90746 0x17f43d68a1106a6 0x188c3108a191226 0x14743ba86150c2e))))) (q (q (q (q (w 0x10d46f18df10a2a 0x5ac274893103b2 0x28244f4806d05e6 0x38442b98a2111a6) (w 0x2624013875f08e2 0x23da12bc00103f2 0x10d40b5825717aa 0x13a40fc84711c22)) (q (w 0x28244f4802711a6 0x68430540278002 0x268c4f44257854e 0x196434c45738002) (w 0x162e5a9872f04d6 0x18861808a2f0c15 0x288428a89311861 0x137c21a8de30a3e))) (q (q (w 0xcfa3bac62111a6 0x18640d38ad30616 0x159c5c988350c36 0x7ca185c41104ce) (w 0x182c0d08797073a 0x22bc04b82690152 0xb745a982330616 0x25e0368a191262)) (q (w 0x95c1cec0df0c15 0x8cc1854913812e 0x185439b82dd16a6 0x244c0b888af1582) (w 0x244e50c870d1262 0x8cc0b8830b115d 0x24c416e8b53012e 0x24c01740979432)))) (q (q (q (w 0x159c2048411115e 0x115c5748a911056 0x95c05f80cf01be 0x66c3f5402f886a) (w 0x19ec05f863d054e 0x20bc548880708ae 0x104413385671056 0x25c0178171115e)) (q (w 0x1dd450c806d1226 0x145c28e8a210e1a 0x10d46f185150a3e 0x234c0b584df1262) (w 0x242a017c0010c42 0x2b7446940938a92 0x280a04bc4d109be 0xbc2b942579bd6))) (q (q (w 0x11c470889890ebe 0x7c2017c001143e 0x1b42fe88f91a26 0x1d9c4988b5304d6) (w 0x14c46248c6c8617 0x2aac39a8a210dfe 0x1152185c7670616 0x115651a88131172)) (q (w 0x28841ee893f0d99 0x162c22a85150a62 0x13c427f890b0836 0x4498830b09a2) (w 0x300a185c7670b12 0x53c3a1825f07ea 0x1ea4447833f02a2 0x28d440d8819034e))))))) (q (q (q (q (q (q (w 0x15e222ac15d0a62 0x15ce4f4875b14de 0xcfc0bc8267115d 0x206c53781a71866) (w 0xf5c2b98515146a 0x1c343ad87311332 0x134427384551442 0x16242388e110ebe)) (q (w 0x28644f489890626 0x24c45a9823305ba 0x23dc18088d302ba 0x18643c188128c43) (w 0x14c422a8a3506aa 0x24bc03688988eeb 0x14545d880bf14de 0x26641ed83d70ae6))) (q (q (w 0x16242388e110e62 0x1e0e4f4875b0e1a 0x206c3f2c2670fc9 0xdb40bc847b115e) (w 0x29bc20a84070afa 0x197c2a087530496 0x1e0c27884ff1216 0x18843ba8a210eb6)) (q (w 0xc0411988d302ba 0x1d7c21a82dd16a6 0xc2c50c83131262 0x11c470888f713d2) (w 0x1152125c0011312 0xf3c56984eb05de 0x1aac25d86450c8e 0x223c636831d0e86)))) (q (q (q (w 0x204c40c8a91147a 0x2aac5108531146a 0x27a450f843509a2 0x63c37943cf8002) (w 0xa9c636831d0e86 0x206405f8a3d111e 0x14c451a8bb11026 0x15041008b688977)) (q (w 0x13c427f890b0c6e 0x28843ad8aab1546 0x38443af83cf0976 0xc4c50f858908e2) (w 0x28644f4898911ee 0x27a4185824b0002 0x23dc50f84711c22 0x1932125c001005e))) (q (q (w 0xc7c18e823b04ba 0xc4c3358a7d1442 0x213c469830102ca 0x5d403f425d8f8e) (w 0x1044457830101b6 0x2af41f5825d1432 0x20a444788d302a2 0x134c0d387a9147a)) (q (w 0x206426884df09b6 0x378c40d88131482 0x92c2908165146a 0x10d401788f70626) (w 0x11c470889890ebe 0x7e40138001143e 0x92412181e8804f 0xcac574875500c2))))) (q (q (q (q (w 0x9a40f4402f81ea 0x27dc0d188af116e 0x1fc0b08be680ff 0x1f2c18982ad036a) (w 0x234a03fc81b034e 0x44f484e907e6 0x7bc02684bc8497 0x257406f8ae900aa)) (q (w 0x1c6c0d185f107e6 0x268c47b425d9d06 0xc7e2fb859e8617 0x31941428307045e) (w 0xf3e38d81a30546 0x97c12c83d11805 0xcfc09b81350e4a 0x14bc0d387a11102))) (q (q (w 0x31645d8880f15ee 0xc4c0ae83cf017e 0xfcc46989a311ee 0x26243af843505ba) (w 0x38444fb825d1432 0x1854484425d88e2 0x2bdc17988810e4a 0x383406d8c5911a6)) (q (w 0x92c4fb843504ba 0x252a125c00113d2 0x15342a4890b06ba 0xa9c5888e83005e) (w 0x36c15186bd1262 0xf3c153402f8346 0x94c19f425d8346 0x17dc56981f30622)))) (q (q (q (w 0xb9c39283d10436 0x69c3d08881163a 0x2ba44078af700aa 0x97405f80df18b2) (w 0x5ac6f88de30a3a 0x3a0c01788d305e6 0x137440088f70346 0xbe3d78a21086a)) (q (w 0x92a10dc3530f09 0x38444c4875f005e 0x9c4fb81f908e2 0xc045f6402f8002) (w 0x27c422a88f68497 0x1af411988ad1432 0xa9c15182dd16a6 0x139c26883151262))) (q (q (w 0x27dc0d1824b11a6 0xf2c50c425d8002 0x223c22c8ded06a6 0x28d440988191522) (w 0x280c4d188f70a62 0x37c57480551976 0x68c21a825d017e 0x44fb8e83143e)) (q (w 0x17c42cf425d862a 0x1fc51a43118c4e 0x28644d188f70a62 0xb745a9827b0622) (w 0x24c415382a318ca 0xc2a03fc9f70346 0x2fc5d8830b8a62 0x450f825d00fe)))))) (q (q (q (q (q (w 0x13fc31987cc80ff 0x1dec2a085391216 0x9763ad81a30546 0x26440f483ab1bcd) (w 0x1cc45a98633038a 0x1d6c38681a31556 0xdec2fb83a6879f 0x13fc4858a6f082a)) (q (w 0x2ba402a83cf09e2 0x1fc510825d01be 0x384449889890ebe 0x3a0c2ac8a1f08e2) (w 0xc7a03fc00113ee 0xa9c632877b0e56 0x145428f8a210346 0x23dc1ce816b1bc6))) (q (q (w 0x92c46984df1c0a 0x68c2388e11086a 0x287c4fb807f13d2 0x2e7c106407f8002) (w 0x9c017807e84bb 0x99c5c8402783f2 0xf6c2db8692805f 0xdac02581ef070a)) (q (w 0x12f421485fd068e 0xbc50c87610d9a 0x24bc6358179115e 0xc4c2c4871b00da) (w 0x1f0203fc8f71312 0xc7e03684bd0bfa 0x2e44129804903d1 0x37c574831f1432)))) (q (q (q (w 0x2b34510807f019e 0x1124179831302ba 0x23dc036898908e2 0xfcc46984e91346) (w 0x397a03fc48713d2 0xdac025838507b6 0x12f421485fd068e 0xbc50c87610d9a)) (q (w 0x1c6c4978179115e 0x29e423f43cf8b12 0xd4c1b6851508b6 0x1d8436684bd1d66) (w 0xf4605f806d086a 0x21f4586883b04ad 0x185c5c8872504a6 0x33c57483d11432))) (q (q (w 0x5745668a21079e 0x11c422482f30626 0x16241f988d309d2 0x262403f818f0342) (w 0x23dc24284711c22 0x1fe24389e91346 0x1f445218bb70559 0x57419f87db0fba)) (q (w 0x6d412982f30626 0x68c2fb81ef03e6 0x3844274807f13ee 0xfcc469806d08e2) (w 0x121c4f489a311ee 0x1d6c5d2407f9312 0x280c63f82579442 0x7a42f5823f0486))))) (q (q (q (q (w 0x12450c826703de 0x5e464887ef115e 0x24bc15182dd16a6 0x1b44988471054e) (w 0x23dc1f988d302ba 0x94c5548a02855b 0x7140f781e90bd6 0xf3e49882dd16a6)) (q (w 0xf462c18e251bd9 0x334222ac5eb1cf5 0xf3c1e8829f0c2a 0xf4622a8a030a62) (w 0xdb441b8a4108fd 0xf6c30a89570b22 0x1f8c4cc87310a2a 0x2884386875b1512))) (q (q (w 0x10d4268844d07a2 0x234c0ae8589090a 0xc7c50c88f707e6 0x2ba422a8a030b06) (w 0x268c15680cf01be 0x4036848713d2 0xd5c1f887b287a3 0x116c383847f06aa)) (q (w 0x1adc5a180b102a2 0x223c13d87a91522 0xa7c44888891116 0x10d429883cf1bda) (w 0x280c2c1803b02ba 0x23c63440b188aa 0x19d43d1879d02a2 0x22bc3ed87dd0a2a)))) (q (q (q (w 0x90c134833f0ea6 0x7140f483ab04a6 0x24c416e8b530466 0x3afa1d5c0bf02ba) (w 0x2aac14f84ff1322 0x2c4510875b0756 0xc7c50c83d1017e 0xab406780df15d2)) (q (w 0x38443af84350626 0xfcc469806d08e2 0x121c4f489a311ee 0x403f8a1f1312) (w 0xff41d985568163 0x12f4214857906d6 0x11fa1d5c7670d9a 0x17ac5208d8306da))) (q (q (w 0x2aa419f8a030fb6 0xeac27f836a879f 0xebc6cb43ab8d9a 0x17ac128866107f6) (w 0x12c0228d8303ce 0xa14648820d0092 0x99c1e782dd0542 0x11c44978179115e)) (q (w 0x234c0ae806d1262 0x1cec0d0819b07e6 0x79e50c88f70a62 0x222437f82ab0d6d) (w 0x160c0908ded0c12 0x17ac1c08cf484a3 0x1adc2238a7a87a3 0x94444484f10556))))))))) (q (q (q (q (q (q (q (q (w 0x161c2c181211bda 0xa6c57483d11406 0x28640f380cf053a 0x1cec298832f0756) (w 0xc4c03684711c22 0x63c2c488f71312 0x1c2c1b542518342 0x31a214dc75b0d9a)) (q (w 0x37ac2ca861908a2 0x284c2688a030b06 0x121428a852f0fc6 0x1624000848713d2) (w 0x160c73342ab8466 0x4741b68e231b06 0x53c23f808f023e 0x1e7451e82ab02a2))) (q (q (w 0x1f6c3ee87a31482 0x2d4c1338233067e 0x5e441188af05ba 0x1b42428435125e) (w 0x23dc1f988d302ba 0x28643ad870d1346 0x121c4f485890536 0x23e00084491262)) (q (w 0x2aac55184ff0c6d 0x1d6c14d808f053a 0x66c0d082511442 0x11242c480b1031e) (w 0x11c4708875f086a 0x1fc50f8313090a 0x268c47b89891262 0x23e000848713d2)))) (q (q (q (w 0x31845c38b9f04f1 0x8f45748b53063e 0xab40f781f301be 0x27dc0d18e830bee) (w 0x1b403f8a1f011e 0x9c24389e91346 0x9e000893103f2 0x2d4c4718c6104b9)) (q (w 0x1fe0f781f3047a 0x23e0d1806d0bee 0x1b4450f89f71262 0x9e01380010daa) (w 0x2f62058c0ef1065 0x154401411d971a 0xa146df41f980c2 0xa9a128cb11041a))) (q (q (w 0xea212ec0db1622 0x360c1d783f706d6 0xa763768e0484f3 0x1fe0d18afb00fd) (w 0x211c4688caf1195 0x2d745bd881709be 0x393401342ab886a 0xf461088676804f)) (q (w 0x28e21f8c05908a9 0x22fc6d183af06d6 0x2c341c085bf0486 0x832226c059039a) (w 0xa8415382850336 0x16b225dcb1108ab 0x3662269c6430376 0x3bc43044db8c3a))))) (q (q (q (q (w 0x9e013827c89cf 0x19da13ec6ab1c45 0x1d521f4c67d07d2 0x106c2c544eb8cbe) (w 0x18402a83508b17 0x3a0c2f8807f0622 0xf5c2b945918346 0x15ce38687311332)) (q (w 0x1656314835d0b49 0x16de29c85411215 0x1a6a049c54d0125 0x9446a7865704d6) (w 0x17f469f89311a5a 0x7c4122875284a3 0xbe45a9809b0cae 0x22c3c043dd87ba))) (q (q (w 0xfac1aa87ff075a 0x544229855f023e 0x1ea45488829029e 0x206c4098a410626) (w 0x14540498a3511ee 0x2fc06080c507ba 0xaa43af86ed086a 0x25c498870b090e)) (q (w 0x17f403686d50e1a 0x23da045c16b1432 0x145429083dd073a 0x121c376808b1762) (w 0x1b5438680971262 0x28642fe806d13ee 0x13fc6b1408b91a6 0xadc4c4409389e2)))) (q (q (q (w 0x337c01a834c812f 0x5cc25e86cd0232 0x3062ac8a6f00da 0x30447b8c7118d9) (w 0x10d425e836d0096 0x288438082611262 0x25a060c0010ec2 0x5dc59a839d9282)) (q (w 0x2c0a1eec55914de 0x1b645c084e915ee 0x157c1ee88d28abf 0x421a80270c2e) (w 0x19f2304c0011432 0x17ac1d487b50812 0xa4442e46198396 0x186450185831bd6))) (q (q (w 0x1efa148c2b71312 0x30ac00485af037a 0xdc43d9400988e6 0x654004847f07de) (w 0x1aac3818705052e 0x26bc0ec82910d5e 0x280c5808a4105da 0xd4c15b89890c32)) (q (w 0x2e5c08d8617090a 0x186447b815d026a 0xd5415b898901ee 0x201c22d835306ae) (w 0x1e2c3d088091076 0x220c43b887d10fe 0x234c06384e91c7a 0x182424283dd00da)))))) (q (q (q (q (q (w 0x9c17686d9086a 0x260008a190c2e 0x450f89f70182 0xea41fb83848183) (w 0x6f61a9811b874a 0x2502060ce6d0181 0x1a2c2d24291982e 0x1940d2836503e6)) (q (w 0xa443b543ef8be2 0xa4600080c10e76 0x94c3d687bd067d 0x63c01081f30332) (w 0x69c3d08297026e 0x203c35a877d0c3e 0x2e04274855f02ba 0x17dc1ee88d3018e))) (q (q (w 0x10d407b88f700da 0xbb42c486d903b2 0x43b08a19004e 0x6941b285a48043) (w 0x8451041998bee 0x450f80c10522 0xd9408281988043 0x8404b4105834a)) (q (w 0x29ba010c0270002 0x15642fa86fb0002 0x46a010c0210182 0x3ec0d283651ba6) (w 0xa4603685f71282 0x11c424283dd812e 0x182623883dc8abf 0x2e82058c0f50161)))) (q (q (q (w 0x3bc40e4619890a 0x18642af461f81ea 0x9c00080c10042 0x20045c78b968043) (w 0x3dc4a088f700c2 0x13742438435012e 0x104e0b684128183 0x287c3b980c10ed9)) (q (w 0x401089e9004e 0x3063528b548043 0x25f22afc80102ca 0x14842af4619856e) (w 0x8672680208abf 0x2b02310c5211c55 0x12c1a6464d82da 0x1b6406383748cbf))) (q (q (w 0x1a6e15b80268d17 0xad235ac23d03ad 0x6940f446b79492 0x1c162ef8dd28de7) (w 0x2b4a395c4010741 0x23da3b5c4e509ae 0x287c21a80f711ca 0x401380970002)) (q (w 0x12f41a383848eeb 0x27dc0048b8f0bfa 0x287c2388a6f0522 0x3ec3ba8a2113d2) (w 0x1dd6000894100c2 0x10a425e8a810d99 0x9c3ba80968ef7 0x3dc04b47758002))))) (q (q (q (q (w 0x157c3c0c8f70efb 0x9c17686d9086a 0x157e0008a1f09ba 0x1e0e51d8a5b17e1) (w 0x242a2afc55f0ee9 0x63c6e947758a72 0x1e8e07b89888f3b 0xec28883b90709)) (q (w 0x14bc2bc84bf07b2 0x4d423f84710a2a 0x2e3c3d08a41172e 0x1d4038880f100a) (w 0x1e7c22d8a211312 0x31c2748acd056e 0xdb41a988d3115e 0x10a40ac817702f2))) (q (q (w 0x11243bd84bd0d9a 0x27a44d786d9086a 0x1c650f82ed00da 0x241ecc29113ed) (w 0x1a6c4c4800108e2 0x9c3be88f700e2 0x27a42428a1f0042 0x26000855f090e)) (q (w 0x1c637486ed1301 0x2600480211bf9 0x1eca010c18f052d 0x2a6223fc37106de) (w 0x1e7471144bf983a 0x1c1c32286470bd6 0xc743a18a030d56 0x28f44478ded18da)))) (q (q (q (w 0x1b944d788131032 0x28d4297c31b0a62 0x1b6407b88f70a62 0x2864372806d004e) (w 0x1d9c04b855f8002 0x1a6e00480270002 0x1d0c1f5823b1a85 0x20643d4888f02a2)) (q (w 0x200451a83c71036 0x146428f8435189a 0xba4372831b02ca 0x23dc1f5c003078f) (w 0x9c4f489af01ee 0x1cec3b8866b0002 0x401380970d36 0x1e76208867a8d37))) (q (q (w 0x2a0a304c4b10c11 0xe723cfc36d06a6 0xe7639d877107de 0x4021f7c0010c12) (w 0x134427b84531a9e 0x1a6c1f789f68203 0x192a1f7c001004e 0x5d4677826900f2)) (q (w 0x2af42048411115e 0x28d42688a411052 0x148449884351002 0x302452440d981b2) (w 0x192e57a82b50512 0x17ac0e58dd3033a 0x263c46980d9172e 0x3dc4a088f70a42))))))) (q (q (q (q (q (q (w 0x1a6e0368931086a 0x28840048027012e 0x17dc72047ad8002 0x1d643d68a188f5f) (w 0xfbc510875b13d2 0x23da1f7c0010012 0x29bc2bd47ad81ee 0x31c469850102ee)) (q (w 0x14541f78009004e 0x321a3d9c00113d2 0x14c40f78a210566 0x250447b8b17006e) (w 0x17f407b84290d9a 0x1ef628a893100da 0x400483ef0abe 0x57400288d28f83))) (q (q (w 0x1f0451080f711ee 0x145400089310012 0x115c2688c128f97 0x24c435883270e1a) (w 0x2bbc35982968f9b 0xacc0f446b38db2 0x1f440ce89408fa3 0x94c13388af00ce)) (q (w 0x1f3440781a7067e 0x2bd400288d305d6 0x1f0451086b10612 0x10d43de8a190f96) (w 0x24c400480270db2 0x44f4851507de 0x401380970f66 0x13c427f890a8f67)))) (q (q (q (w 0x13c41fd890a8f7b 0x29bc619857b0afa 0x13c448547c193d2 0x29bc619857b0a86) (w 0x288468680968f97 0x148447b80090a3e 0x9c000851507de 0x2fc49747b38f66)) (q (w 0x9c06388d302ee 0x157a3e8c00113d2 0x11644c483530d9a 0x28d44098a91056e) (w 0x421a82611442 0x34922afc0270db2 0x157c00483ef0f82 0x43d989e90fa2))) (q (q (w 0x1e9454887cc8f83 0x5e445786751876 0xbac0ae820f0f82 0x1ac4469830915ea) (w 0x9c36c8435000a 0x23dc1f78931135e 0x1f442af80090a8a 0x1600089e90f66)) (q (w 0x83e4f48a6f1865 0x2e5c2a2c5eb1ba5 0x29043598a35031e 0x116440788050f16) (w 0x226233ac6d9086a 0x234c175867506a6 0x29bc107806d02ee 0x142a085391216))))) (q (q (q (q (w 0xfbc004802708e2 0x1ecc4f487d10abe 0x401380970002 0x150c29d890a800b) (w 0xc29783c68a77 0x3dc4a088f700c2 0x401389af0db2 0x23dc20883ea878f)) (q (w 0x5d40b78565115e 0x1a2c46989af02b2 0x28d452088291442 0xf1c4c4452f84c2) (w 0x9845108a35056e 0x29a21e3c0270002 0x2d94501863d08fe 0x24c44d787b1171e))) (q (q (w 0x2bd425b823688ff 0x225c08087b108fe 0x204c40b8a91108e 0x1b6421a8471146a) (w 0x30c1f789310012 0x9c06388d30192 0x45c78a030bfa 0x28645c7813b172e)) (q (w 0x3dc4a080610d36 0x15641f7847101f6 0x9c1e380090e1a 0x1a6c50c40c38002) (w 0xe8a080cb8f0193 0x1ec409d8b6506b2 0x1a6c50c85fd171e 0x1c34498847101f6)))) (q (q (q (w 0x2a4422c835300da 0x28d45d8881309a2 0xd6600086d9086a 0x2e5c4a080610201) (w 0x375a080c00106b2 0x404013435984ce 0x30c00483c707de 0x137c0b58b748187)) (q (w 0x10d406188d316e2 0x404b80270002 0x1600287b3004e 0x30e32e832b1749) (w 0x2a8a080c65b168d 0xabc15986350382 0x14c451086b115ea 0x250447b8061034a))) (q (q (w 0x1454498898901ee 0xfbc01389f7056e 0xf1e0008009000a 0x11fe4f481730f95) (w 0x157e45686b90621 0x405f8a6f0231 0x1ace18d8dec8ceb 0x288457a85b70d61)) (q (w 0x286431986350d66 0x13441a9855f191a 0x24c421a8bb108b2 0x206444788131522) (w 0x5dc4694633946a 0x280c31980c70cea 0x1840d28705172e 0x1b6407b894111ee)))))) (q (q (q (q (q (w 0x18ce000898913d2 0x14ea33ac2671551 0x5cc537847f041e 0xadc319447f93d2) (w 0x27dc1f78027078e 0x14ee0008009000a 0x1172098c1330261 0x21cc1068ccf0466)) (q (w 0x1bfc3888a190c6a 0x26bc39a8ac90e72 0xb7c03b81339262 0xc6c28c82dd05d2) (w 0x1e8c47b81650006 0x2401384350dca 0x14ec00289f707de 0x1bca03bc001078e))) (q (q (w 0x70c4a0824300c2 0x24c418182fb16ca 0x13dc57a82368c67 0x18cc55187350c6a) (w 0x8de49880f70e1a 0x23dc11b898f11a5 0x262403b8a2101ee 0x24013843508e2)) (q (w 0x400289f707de 0xadc1e3853b0ab2 0x5b45c24005804e 0x104413381830013) (w 0x60e5f189e080ef 0x8de0c383111259 0x2eea1e3cc631195 0x17cc4bf43ef8dca)))) (q (q (q (w 0x1d3c20186b089ef 0x19442df453b8e1a 0x9ec43c86a88c67 0x6be11381ae84f7) (w 0x9f2354c4c31215 0x1d0c3a086470c8a 0x6b42d0427d863a 0x1134574431d86ca)) (q (w 0x1bce06f80cf089b 0x1c164a385d513bd 0x7c23d1c2c70049 0x1ece0e587b180da) (w 0x2bea3e0c1a51935 0x19742dd47cb80da 0x25942ea893a8f9b 0x25b42eb893a8fa3))) (q (q (w 0xd940d28e688fc7 0x1ffe1b68d828fd7 0x183e5808a590c1d 0x1d609b807518d1) (w 0x27ba057c0af0b79 0x18ca407c9f50b96 0xb4415a463386f2 0x2bca169c09b05a6)) (q (w 0x41c3e648178c5e 0xd745af47cd841a 0x1ce4317820c9047 0x1cd435c87111a7a) (w 0x211e3288e08905f 0x2d92427c5f91739 0xc0e17d83030cae 0x24a32cc6590d25))))) (q (q (q (q (w 0x24e0b986f50a86 0x2bd432a86a90ea1 0x1cd4317862d16ca 0x1d6438689311546) (w 0x19fe33f8b648a87 0x1aa6012884f1821 0x3aea317c62f0cfd 0x17645b9467f8646)) (q (w 0x25bc161895290bb 0x19963328ba490e7 0x21e60978ab50df1 0x225e0ba8c391979) (w 0x226c4148e011176 0x325c2e1807707de 0x25646318ab50df6 0x258c4b9851f057a))) (q (q (w 0x24ec43c87650eae 0x1aa421a812f12da 0x21e61eb89988d53 0xc12332c53b0cc9) (w 0x21e4398489985a2 0x22b651f820890f3 0xe8245bc6411d51 0x242c20f83a90b62)) (q (w 0x1ac429d8ba50a72 0x1dd42bd45b18eb6 0x22bc2808d568d63 0x5740b08a6f11a6) (w 0x21ca280c9e902b2 0x133422347758d52 0x125c60740bd817a 0x21ce141804e899b)))) (q (q (q (w 0x2c245cc2831c25 0x17bc2ca40b181ee 0x18ce2f186328b2b 0x64a145c75b0515) (w 0x1d9c52f41938b92 0x1e36363878c91c7 0x8da484c7671349 0x178c4234237831a)) (q (w 0x244e2e58c80908f 0xcd2111c6e30445 0x1b8c52543358b8a 0x48e588812292af) (w 0x2f624aec6d31c79 0x1d64385498f8d9e 0x134e37584d28e17 0x41225dceb50975))) (q (q (w 0x12c43bd410580ca 0x11566b584548ef7 0x18ba181c7590605 0x594626462f8d12) (w 0x27c63688aec934b 0xdd21a2c3451999 0xa0c75f4375890e 0xd0e0fe83429413)) (q (w 0x183a26dc60509b5 0x181c45b46058dc6 0x22de36f8c408c1f 0x162a21cc4390dad) (w 0x1bb4400458b8ece 0x24e25880928daf 0x35a2508c5cd1b29 0x12c41d54a138d92)))))))) (q (q (q (q (q (q (w 0x28564da8ada8757 0x18da51cc30115a9 0xf6c1cd8399129a 0x35ac142820d08d2) (w 0x37ec005822b0362 0x1cdc361846d0b36 0xa9c28382a10d7a 0x12921cdc30101d2)) (q (w 0x8141a144a58eca 0x10e624384388687 0x284a049c7670125 0x1d6c50a459b8ba2) (w 0x285615e898c9427 0x137c6c685211b59 0x27ec36a88d702d6 0x2f8c4f682a9086a))) (q (q (w 0x44402348d79356 0x2bd431a8d64808f 0x33940238d3914ae 0xa3c3ab8dab1022) (w 0x1aa446b80478506 0x10d46c6481198c6 0xc8e1918c3491af 0x2f1451fc4b51b55)) (q (w 0x1b541ba48119022 0x36e41ba83c69497 0xaaa1e3c9ef0daa 0x156c1a9840917ae) (w 0x115c22c8e3900d2 0x1dc40288511126 0xdd4468863f07de 0xaae28f84350daa)))) (q (q (q (w 0x23241f788291c01 0x12d437d85c30556 0x10d41e38db9109e 0x2792155c9ab0a3e) (w 0xa0c5cc82a1019e 0x23ac0ae8c7e878f 0xf1c22cc2dd01ee 0x98c1e3cdb9118e)) (q (w 0x29bc6f48dc513ce 0x1aa463182ab0306 0x2e5444e42ab9022 0x213c4c3863f00ee) (w 0x17241ba88bd01b6 0x156e25a851f0daa 0x12d42ad84f70df5 0x25f227bcc631302))) (q (q (w 0x13de27b855b80a2 0x27844f78a4b1195 0x292e0b78b1a93cb 0x1aa415582bd09ed) (w 0x1bea155c0251022 0x393415544f794de 0x2046036807e8557 0x258a52fc5310d65)) (q (w 0x121c4a38a798586 0x231a53dc2ab1d02 0x279a22ccdb908b2 0x213c6d589ed078e) (w 0x25f21e3cc6313c2 0x12141e38a7d857a 0x121c42789e704c6 0x3a041e3c487128e))))) (q (q (q (q (w 0x13da53dc2ab14f6 0xaac2438a7b0bfe 0xaac3be896e8557 0x26bc33583ea89ef) (w 0x24aa53dca21141a 0x280c4d380cd0a5e 0x28643b885c50e72 0x234c16e84d114f6)) (q (w 0x59434580031b1a 0x25bc36c843513d2 0x28842988a0d000a 0xaac2c484f711ee) (w 0x1e7c366452f8eea 0x234a345c435097a 0x69c3d4833f0262 0x24bc40d815902ee))) (q (q (w 0x25040198bb108f2 0x280c0e58dd30f6a 0x1b43458a190b8a 0x1b6421a89890a5e) (w 0x1dd400285c312de 0xc6c2988261141a 0xaac27b88f71442 0x13441ce81328263)) (q (w 0x336416e82df05d2 0x27a40b280030a32 0x14c413086d9141a 0x4c44fb87750636) (w 0x13dc47b8a21056e 0x27dc30482ab12de 0x1dd44b782b70262 0xc0c2a141318556)))) (q (q (q (w 0x137c5d841339262 0x2e3c5cb813311a6 0x14844b786d900da 0x262427b88f713d2) (w 0x32409887750556 0x25bc4f482b71312 0x32609882ab0eea 0x1b425e8b8f1d2d)) (q (w 0xb7e4c4828b8516 0x6cc174c0370b61 0x374c0f8821f15ea 0x16242e28a030396) (w 0x12c41ec85c31262 0xb7c50c898900da 0x1409880c9056e 0x2834238896f0eea))) (q (q (w 0x5ac6f140c98556 0x36e4098c8d309be 0x98406482df886a 0x27a41558a210a3e) (w 0xe9a181c2ab1312 0x1bcc501439d80ae 0xc0c0fb8e8087b3 0xc0e15580c91312)) (q (w 0xaa427bc21d12a5 0x1a2a28cc2ab0606 0xc2e1308a210616 0x2b5422a894d15d1) (w 0x36c297c301145e 0xc2c4f4837511a6 0x286428c85fd00da 0x1b541558a210192)))))) (q (q (w 0x107c20a80108617 0x28bc56a844c8b63 0x79c156444d8602 0x29bc4d1832f03cf) (w 0x1134469837513d2 0x170c2e28a030de6 0xc2c3358519000a 0x10d422485890daa)) (w 0xaa413080c9141a 0xaac5108303062a 0x617 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,572010483016966175),(2,74959636293042663672438869),(3,35394955179117357827672437754220576856),(4,12987016787982040104977),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,93093376058321316285399060),(18,1376296),(19,6235476935654773530676),(20,8560104494653659848837),(23,309519165702405850142901272593),(33,1044962122310688903),(35,77078356174456670255489192),(39,959366238378991749),(40,1843241),(41,8560262142083242008711),(47,7969952820925654245509),(56,126456051982423),(58,3166850113202627106908418604445470220431294481),(59,34156213156237184156237841),(63,9335097462316812542088),(64,981897979001675909),(69,1569466270613200356711064063673001869847236236449275355191),(70,47522051017481406482645614444041871364),(71,1139536611954204834),(73,9335137992514368430132),(74,4422080338314117699579800034803847),(75,136351656640565),(77,1085469776657326242),(78,12819169447),(80,547233272554991255436640575520),(86,1116993323573215352),(87,76775645027646455489609894),(88,10671390774),(90,7342691439533838475398),(94,117661972979867),(96,2535595865248236584062326535585824),(97,9445881522747994398879),(100,76471199458972170373996564),(101,74960153139682436136763492),(102,1116979029250982008),(108,23112760162756489027194615684220742823296916693023),(115,990910679572783237),(128,9445881522747994783951),(130,9298240002965606924421),(131,1040433780048076967),(135,67),(141,70126184012817578937352326),(142,63145550647122476797166260155119796292),(144,38387564200851427920691238),(145,77075699505508196780597405),(147,9224371956933029240979),(151,1376309),(152,41209232222371838039865789225311576146),(153,77078356169959117941874808),(157,77380661420840224095264902),(161,1035950524204638342),(163,544759509646406076895413289100),(171,594283460661206683532781674650),(190,118211795656837),(191,1121513419298078901),(192,1144052860529279200),(193,1139547610358268000),(194,100617462030469),(201,13134545706772720951337),(203,10773132750418941878276),(204,129757741392005),(211,3547457),(215,851279296895164548),(216,1026915284316102788),(217,1026919682631049348),(222,70126184012817574910804037),(224,5172482445580949881309593787973768),(233,819750800968704134),(234,1035923583082487942),(235,1035927981531652230),(237,7261394825205866787613916289900581),(239,8892344050210917433480),(243,852710346684626034541375974181471967610296022580385187301580945899582),(246,8560068465856640852101),(250,4686035993059998212127),(251,1116993325049913464),(252,1135000024628928636),(253,1769972931565568044),(257,1720444884563640379),(260,13577312604388730732585),(262,102266259734690),(263,77380587624842982482444384),(265,114861087508177387602190381),(266,107598678058756990325727277),(269,126037785274990669888921660),(270,16644489257),(273,38388006967746293205024816),(276,125355601207437),(278,9371770247693405765686),(282,130857387729111),(283,1139536611148849264),(293,139100368961693),(295,314474553264177512983009214495),(296,5192928284428571933623577461629048),(298,67797767502730360792979215978949263392),(299,76473708747666274361786488),(302,815247201072857245),(304,139654620700759),(313,77078356138432821441503394),(316,70126110225840185325715588),(317,14094136722313894936627),(318,2341919588871502902098812046483449289775921500833964130335),(319,1022576255735541137062188507191),(320,132502493905041),(325,77078356138425126537846953),(328,74961850397787947344928888),(329,63475687685751986537701672966152765492),(330,16710836277),(333,42374274412029933330687130872793284740),(334,240188176162233725025578639389),(341,9335173963580785205268),(342,42041865961407397902344896998515081303),(348,136351656091689),(357,16712081624),(358,14093884494344268259387),(359,118757994430599),(361,72844754325297319917174946),(365,619027450555899340452879679642),(367,344406965103988185451600572922796092088405),(370,14020088509751603191861),(371,14020088509750529450013),(372,347130056125333508710933995841988297007224),(381,1139514621251829917),(385,628950008942678747236016766996),(389,628950008942737294581062869012),(392,9335137994716478775460),(398,1044961022799421573),(399,1085491216597155975),(401,42540468506039465743199196474737180831),(402,8892303529912321777800),(407,139650796011678),(408,140204444491992),(410,13245334270803194994789),(411,4686035998007800537158),(416,1040424433796546693),(417,9408979010355669123247),(418,32040297760945562395926534),(419,77078319244940828349309135),(420,117110136520868),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,13577312604388730871825),(431,972890232742617221),(437,1026937276964839556),(441,14093884498193834369118),(442,38387674854286575228133396),(450,1035945575865442438),(452,66498779337645340180627590),(461,139102516584605),(462,1044953874766020743),(469,42208120912556818846583179231943180420),(470,15053020595190753755202),(472,923326993851793540),(474,933444573054567718107344601165),(475,932334193106534532),(477,262460819745340580137078677510),(478,986377388634980484),(479,1819524075560099884),(480,119860593524899),(481,136903760986196),(482,123157517115488),(483,626472923775630018684465635413),(485,9335137994714465509540),(487,835852151289568623819156845508893188807084039235939612414366731075616),(488,111225344864161882049978405),(492,345768095727895589242071890130005790752870),(494,74961850397787946405003317),(495,20771581045703950444968155034079952928),(496,1008906933993021536),(500,13577312604388730724400),(501,21103766325433756496080509084331581471),(502,9408965504507206557855),(503,15237582613719718486098),(504,127004935749767),(505,123707206213789),(514,2393581855892524282402704458301478),(521,101553901355195060925857825),(535,115465033918161135642280023),(540,35062427847049946270531604),(547,981902380739747986),(550,2832539047179649350811331723818181707424833656),(554,846776247426293908),(556,344402977541700258522499888145362418589744),(558,1842030525603495980),(571,1540282755513507910),(574,9408812373322977894598),(575,9445872512795128299616),(588,139104932864215),(594,139104932864213),(599,140754200338657),(604,108207678930658481849278534),(605,815247201408360596),(606,132506252263593),(607,5152326322788259321894618845790377),(608,7637744759774295195784),(614,127008694296791),(617,108203030288100962167349295),(621,309519165997544756919495245870),(627,810735353094766644),(629,9408965499558397722799),(630,7859209280796557983878),(635,136351657033848),(640,77380587624796248942583839),(646,1135030266232471708),(649,2454463750953809599533818548191264),(653,106389051204313617334009887),(659,2576128491667288936085707345477676),(660,1040457421158785193),(663,42041866001036893406421527534674968696),(666,631407152995754114171500994708),(667,1139534415481462938),(669,1153061709319626942),(673,77078356169959118277632120),(674,1040432130579267720),(680,1144037465621446814),(682,1376377),(685,100062001020969),(687,76473450452716847795347620),(697,42540468506038861243562556742018465888),(699,981901280825409620),(707,15436906723),(709,5132046384833039917103665514881186),(712,1139543212245295273),(714,132506520756388),(717,3671482606295977325805707260035160),(728,123709689569413),(729,9335178524913900683425),(731,9408956494009484279928),(752,136905372786901),(756,1139534415213011125),(769,63477898215840277688793395428265082942),(770,124826276857169123925016614),(773,136350113235064),(774,108203399286036679835312166),(775,279808000370424893023302664236),(776,1044953874766020741),(777,1148557008301703358),(780,123157516910645),(783,139648648118398),(784,12986944727638820446239),(786,633901773896662857965731487906),(791,77078356138431724882682018),(792,633898146676441616215547707565),(793,132506654990502),(795,1080994217999302828),(796,1135039063399170220),(797,9335178533710866424028),(805,77077581330114941900079266),(806,34156139369260889183813649),(812,77380144848956864553672879),(815,109412279795844),(816,1144046262788341966),(817,1144046262788341934),(818,77380661434356521609183406),(819,1144046262788145326),(820,1144045712428351662),(823,1071983720276615337),(825,16711868585),(826,314470925933343354736590716945),(831,1148522919883980959),(845,2843689419777758409020694553019018254828085301),(851,37783396443447944108728380),(852,626472922152257967014523101269),(856,42540468493652508789322154934195716216),(857,14093884491596093440031),(858,1035927981732978822),(859,8781695141205641715878),(870,132506252247209),(875,29319845722928921511911455),(890,1153054010859290784),(898,8412724196295184293984),(900,1148550411634647238),(901,77078356138414129206861986),(907,1017933926403367090),(908,1144052860663316666),(911,9335097462319832473769),(915,9482765988852080984242),(917,7969930302377627345032),(929,1720444884026638398),(930,1008926177124515936),(931,9482775003198496850098),(932,42706621913894438075605797736637579396),(943,1491011),(949,2535563671855448907461402672087084),(954,76471199675162544740950101),(955,106389936675054051691593757),(956,1751958533056086060),(957,1153054010858872992),(958,136350113136693),(959,13614260143428863828028),(960,136347495342110),(961,314474553190431071833931874359),(962,126035128795223068785541180),(963,103366375415972),(964,99515802632276),(965,3547445),(966,14020097521899533074524),(967,116010624778388),(968,1049447026616762533),(969,9998612718994336612418),(970,77380144812869787780415584),(971,972877036052947077),(972,846777347407716521),(973,792726454156722215),(974,111225344864159682556985361),(976,3547421),(977,11275280437),(979,981897982155915292),(980,3547423),(982,136351723749406),(983,127008962322567),(984,127555161366694),(985,1044962119425327273),(987,9335097462319832539309),(988,12987070831177568550941),(989,8154433770812364849288),(990,9335169517714511872120),(991,1819512527466643500),(992,574473397201407076567587504264),(993,131403921899695),(994,1711436585663037499),(995,14942340130748496445506),(996,3416373),(997,15570641059),(998,631419546256495266526410383522),(999,14020088513050473963580),(1000,8412526037911579992116),(1001,9482639885313399488648),(1002,990912328840544404),(1003,126035018123768025208995866),(1004,8892375605650314879142),(1007,1071983716921057446),(1009,8855247895680609230900),(1010,15975389308679251820561),(1011,3252551),(1012,2535588435190149223542019976560672),(1013,127008962322565),(1015,1085463728806461576),(1016,3318097),(1017,125908511531156),(1018,80273342496875),(1019,14610298737421724516418),(1020,756685010740740136),(1021,1026900988382969956),(1022,954843394345042004),(1023,70126110225840180560953415),(1024,35666890761361410375696415),(1025,1134987379439861884),(1027,3481969),(1028,3449173),(1030,2576175541550174941234547688718396),(1031,8855473108647326589028),(1032,1139538264442970281),(1034,1724912746170286112),(1035,77380661434357071431966889),(1036,3514711),(1038,1143994578694602878),(1039,1080944183911415920),(1040,8707908163811694452869),(1041,1139538264443338957),(1042,881448370989392170525762625604),(1043,963850593599782998),(1047,5192923329041046992433677113680034),(1048,3514721),(1049,819735405523927094),(1052,11806488197315359408159),(1053,3449189),(1054,3481957),(1056,38388006967746293205008422),(1058,3449191),(1059,132506655146191),(1060,2576175540340474259280834415018016),(1061,14462751817976295047214),(1062,1035908187637710950),(1063,16980582641),(1066,2393604140929220610521119093817382),(1067,3023201),(1068,9298019300196190748820),(1070,1085497268072390820),(1071,1008886589873487968),(1072,810728206269186100),(1075,2535600813381616266739538607964192),(1076,5030428807030156902245804433662034),(1080,657604719426961424),(1081,959367338091946117),(1082,37783101318059662709923844),(1084,77380587633869427754893521),(1085,631425893485978637699567075476),(1090,13208413748962578186278),(1091,9335065928322052685958),(1099,7969817697540918878260),(1100,860291444757594268),(1103,1085493419378909320),(1109,123157584019486),(1110,13171484234767120597033),(1114,1148557009375518910),(1115,36574286156395327020261458),(1116,125906363785349),(1119,1144046262788145329),(1120,8412530547011919970441),(1127,8892371098751481725124),(1131,2352999702804366491169161411297300),(1132,933445177517486532621052477519),(1137,9335137996365679403184),(1138,4686035993059998187551),(1145,123151745204254),(1148,9445818464106471358633),(1150,9445746396616225054880),(1151,139650191573113),(1152,9445818456959310536864),(1154,1085494517078286505),(1155,1134987379305578550),(1156,139104395993245),(1157,1117012568181407864),(1158,103915929854108),(1159,1085494515534733448),(1161,111225861422538290866479152),(1163,972894629648466067),(1165,104466155495590),(1167,9445881516150992003248),(1169,1044962122310951047),(1170,1085495068646211720),(1171,108314177585284),(1172,131948911968286),(1175,123706400833684),(1177,106389641527145573804253216),(1179,63477573954799910680975157320468930647),(1183,125359158239381),(1184,136351723847800),(1188,8560329705973257527431),(1189,1031432078955454612),(1191,1148550411634393254),(1192,8412530547011919970436),(1195,14093884498193834369086),(1198,1711436585126035509),(1205,123705862897680),(1210,2040049),(1211,77380144857964065217847501),(1218,9335083949869669654692),(1223,14020088513050473963612),(1224,1148541615004549255),(1225,314474552895283167754157989920),(1226,9445872513899875238061),(1228,77380587633869427754893516),(1229,1040457421293019305),(1230,633901773527669425848832401556),(1231,2576175540340953888138649257287712),(1232,2576175538829464527169595507990557),(1233,1117016414794014840),(1234,4685909892270431797279),(1235,1040456870329131143),(1236,1148555905836744852),(1237,2040037),(1238,1031423831812767891),(1240,2454458795566616722231602266636319),(1241,86871083065377),(1242,8892344072204706979976),(1243,8265145769249180598430),(1244,125358553636981),(1249,4543794603582152332798906405617800),(1258,12752183459),(1266,4665518777203400185496686568316948),(1272,126035128817741066922393660),(1273,1135007721210282108),(1279,138550747103356),(1284,77380661434346622716108958),(1285,1080983771162443888),(1287,9297825614070897098804),(1288,7727890247903576009709022910128169),(1289,42374274372412224299899876765852770440),(1290,139650191573033),(1291,1085497268072390852),(1298,8892375604550803300525),(1299,8265105215405815439414),(1300,8855473083358559150134),(1301,1008923978503233625),(1302,626473226892776360600414953525),(1304,14093884498194169839678),(1305,14093884498192558907423),(1306,12618104422856315822165),(1307,1720444882952806462),(1308,139100368904339),(1309,14020097521899197399100),(1310,3416421),(1311,17114833145),(1312,3383639),(1313,3416445),(1314,3121505),(1315,1153061708313116795),(1316,1071984270166614182),(1317,5940558737149315285022),(1318,1153061708313116883),(1319,108203214782563847118823462),(1320,1130524467246309524),(1321,77078245444448234050519202),(1322,1153061709319864540),(1323,77380661434328480908484770),(1324,3383679),(1325,3137917),(1326,38388006981251043833643039),(1327,14093884491596093382687),(1328,1121527164670107874),(1329,13245334269153927553118),(1330,1130522268021465221),(1331,3121521),(1332,108203214782563847118823494),(1333,977380083239649332),(1334,14563606612),(1335,14563606624),(1336,119309091897396),(1337,14130750960895399886936),(1338,990910679573217461),(1339,117111210303650),(1340,123157382692905),(1342,123157516910633),(1343,1589822351414583366),(1346,1148557009375502556),(1347,1148557009912398040),(1349,14563410004),(1350,16712081621),(1351,140204444623064),(1352,3416405),(1354,1062975421309026473),(1355,2393564522011669832017055712854048),(1356,8560329705973257527465),(1357,1044962122311327910),(1358,14130642861308592652320),(1360,1139529467276443853),(1361,1153061709319864508),(1362,119309226115126),(1363,1720444885033271351),(1364,314470925933343354736590848032),(1365,1148557008301686972),(1366,8412724170455587283040),(1367,16711983320),(1368,139104932995285),(1369,81919253839900),(1371,990910679573176468),(1372,59848580340443732211957862),(1373,125908847091925),(1374,12986944725439730024479),(1375,2535588436701712375976671587041316),(1377,819737051435286580),(1378,16711876777),(1379,1116974629257904180),(1381,1143996227424780340),(1382,4686035992510107738141),(1383,13171484234767120597040),(1384,1080945831702069300),(1385,262470492037476332793191841836),(1387,117110606307475),(1388,968383332164452484),(1391,1720444885033213983),(1392,9335025395928627650708),(1393,103366375415956),(1394,1044953874564694152),(1395,105015844151461),(1396,1116972980930379896),(1397,14563606614),(1400,972894631258988691),(1402,1148522920622260386),(1403,3514709),(1404,75566202636138020875944082),(1406,3449209),(1408,3383655),(1410,14093884494344268505150),(1411,9408852908469007302810),(1412,981897982156128310),(1413,123709689569415),(1415,77380144857964063808397509),(1416,851279847053607069),(1417,107603142224867673034735652),(1418,8892375573760652378248),(1419,77380587593332631719485609),(1420,1148544910854865071),(1421,711649014467035166),(1422,703187724824897537175839735820),(1423,76171182117838041390874820),(1424,15369674899),(1425,139646836129846),(1426,38388007003775639376035900),(1427,972870438983205009),(1428,66498890031610684440100996),(1429,1017935026519163058),(1430,972894631258988692),(1431,963849490866249769),(1432,103065538353158300222816316),(1433,100617393963038),(1435,100617394241588),(1436,116559507521589),(1437,106390084249006641569767455),(1438,1044961022799683748),(1439,9335065929974743187604),(1440,16712007893),(1441,3449175),(1442,3137879),(1443,1153061709319880926),(1444,8560329700476370092167),(1446,633901471333153050184327495884),(1447,76171182140357687318487176),(1448,38388007003775639510253630),(1449,1139514621721690274),(1450,2535603292888472296343975930331168),(1451,12215287929),(1452,63145550647122476797166260155119534116),(1453,100617461989524),(1456,1441255788768526368),(1457,810729855536627764),(1458,77380661434355418943291554),(1459,2576168112700238546999185020272672),(1461,1126024165750956215),(1462,9408924968811891458255),(1463,1139534965237235890),(1467,8855464076159572877366),(1468,9445818464106941382829),(1470,77380661294708645384437919),(1471,1148555905367113890),(1473,14020088513050675388461),(1476,120960574849172),(1477,309521886043754414385807376404),(1479,9408924972107942928520),(1480,309519165702405850142901403680),(1483,136354877857879),(1484,103366375415941),(1485,99517749108884),(1489,1148548761561579679),(1490,1153061709319880894),(1491,14765695109),(1492,6715317457704702353462),(1493,1071984270167023814),(1494,8560320698775009263749),(1495,136904768676053),(1496,292188911588520834529724375060),(1497,77078356138423475190014114),(1498,9408965508355497320607),(1500,29319919509905216216023072),(1501,15237542081323072151634),(1502,1126024165952250003),(1503,1148548761762881695),(1504,140754200436965),(1505,7969952822021810364549),(1506,139650191917182),(1507,117659959361622),(1508,2040040),(1509,14093884498192559169598),(1510,117659019165749),(1511,16712007895),(1512,7674566190327676371077),(1513,12618036868861905264725),(1518,53199193175658590463164552),(1519,17181909205),(1520,936835043887792261),(1521,16980582625),(1522,76775645023141753464930473),(1523,11806425148020893155345),(1525,100067638149161),(1527,314474553079800153585719427120),(1528,14093884498192760496183),(1529,16712007905),(1530,972895731307806868),(1532,113260906135695),(1533,140204444491991),(1534,1153060604975915181),(1535,14093884496544566927454),(1537,2150128559605231334346751075393563),(1538,314470926191642825358326612016),(1539,3137895),(1541,3121509),(1542,8302007728900404797638),(1545,77380587633858430155210914),(1546,314474552157359355011298205716),(1547,132506520920197),(1548,1026924081684324520),(1549,106389936675054052161806368),(1551,943345977527269471525785878569),(1553,972894630118334624),(1554,16711999713),(1555,14093884498194169970750),(1556,972877037261029509),(1558,16712081633),(1559,1121524414547886164),(1563,8486358058452854907048),(1564,118757994504325),(1566,9408979020804116619421),(1567,1040432131183337631),(1569,108206203191132585085124646),(1570,9445872513900143747292),(1571,972891882009985093),(1573,2535588431865492539137347690135584),(1575,138552693170293),(1576,118211795779765),(1577,9445872513900143747260),(1578,8855473099851636269140),(1581,38388006850629059836379167),(1582,972894631594852533),(1584,124807187701924),(1585,2040039),(1586,124806717800596),(1587,14093884496544566927422),(1589,117659959279749),(1591,136351723749462),(1593,1148555358832672879),(1595,1135011021691650204),(1596,1148538315999994054),(1597,1031423832416747653),(1598,314470925933343354736590790688),(1599,314470925933311828438882189343),(1601,99515734925349),(1602,1135007172124975158),(1603,77380661380303427791585442),(1604,1135033560404377661),(1605,1153061709118423103),(1607,7859128224801036189853),(1608,963869838073380998),(1609,14093884498192089202719),(1610,14093884496545103724606),(1611,8855473082259450224692),(1612,139650191056927),(1613,8560262128336930668676),(1614,1085493418707820751),(1615,824258248953725061),(1616,8855464075059792781364),(1617,8855464076159304409142),(1618,9298240002412830990441),(1619,1540297599323136085),(1620,1080990362527146085),(1621,98966516506685),(1622,138553766912117),(1623,13208440776058035019846),(1624,7859263343234412232836),(1625,123706400809108),(1626,125356406153333),(1630,100617394618420),(1631,9408924972110828724393),(1632,9408924972111030050985),(1633,128452648465125391567962148),(1634,103366241173637),(1635,564567155771003225575670390932),(1636,126035128867289459990429732),(1637,107600485893721058859302980),(1639,123314603042287727034376258),(1640,1139540462862303411),(1641,111225344864159682825683021),(1642,1117018059497611305),(1643,1080994217999442092),(1645,77078171589914098054824056),(1646,1153060607593251003),(1647,118757994422408),(1648,999917878962176135),(1649,7969930302377627287687),(1650,8486358058452854882472),(1651,9445872513899875115196),(1652,1148536666665402575),(1653,8117540287063797440645),(1654,1144034165945630846),(1656,1148557009912176828),(1657,940942028867007175288410374204),(1658,70126110225840184721842312),(1659,107599010140684363347304516),(1660,117109331067028),(1661,14020097521898996146236),(1662,940910600596194861120471334972),(1663,1032479775865302696979031826468),(1664,120960709206197),(1665,1711436585662906427),(1668,127008492937429),(1669,1148557009375576286),(1671,13134604256868827963428),(1672,1148557009375445182),(1673,1139542110049312935),(1675,59490092511740755843565005894603890720),(1676,77380661380308928101482672),(1677,107598678076773038438522948),(1678,1720444884563615838),(1679,1071984270166999255),(1680,8892375587506359509128),(1681,99517749108869),(1682,1148557009174143198),(1683,108312969494662),(1684,1026940575633997924),(1685,631425591586668718407550746814),(1687,9408924972660920205478),(1688,14093884494345342009403),(1689,623989487689483388551901184148),(1690,309521886338924840862032855069),(1691,1044953874766004393),(1692,631425893781140035533712720034),(1693,8043748802220791185540),(1695,1148557009375109293),(1696,981902380337037398),(1699,139104932995241),(1701,8560329700476840444040),(1702,8892371093803612373128),(1703,1117025213370474616),(1704,1130528863346401448),(1705,9445872508951535780027),(1706,517285692445250616277695290870702271012946),(1709,1148557008368713906),(1711,2576175539736011349473519827648544),(1712,77380661366798129219485894),(1713,981897982156111924),(1714,1148557009912430780),(1715,85765531090972),(1718,138000857333908),(1719,9297978721614351212598),(1721,959366236432547868),(1722,9445872508950931742893),(1723,67797767473017683897881850256382509088),(1724,7859209291242790887558),(1725,13614134027244725207072),(1726,2292179711696774801765023678332960),(1727,8560262142083711697029),(1728,14020088509751603462235),(1729,70126110225840184721735812),(1730,70126220951332925597876358),(1731,8560293671679284527240),(1733,140754200355045),(1734,2352999702804366491168061698342932),(1735,77380661420845722727334094),(1737,5192923331759285186911614091829302),(1741,14093884498194169970782),(1742,9445818456959444811989),(1743,9445881522748665798861),(1744,123615801299341883471872004),(1747,138546787041310),(1749,140204713124056),(1751,1468220762757849127),(1752,1044935730206638215),(1753,1148550411634622662),(1754,119861130461395),(1755,17181909207),(1756,139100503318685),(1757,117112082825364),(1758,12987052816779059044381),(1759,103366241173661),(1760,118759403815045),(1761,9445746397715736682656),(1763,940945655644529074519124279397),(1764,990910679573217349),(1766,17181909233),(1767,77380144830940816776732848),(1768,17114800353),(1769,8560329682331811217544),(1770,17114800369),(1771,111225344855152483302244369),(1773,1031448024491663570),(1774,950348591616041092),(1775,2454463750953809599534918059819040),(1776,309519165813126866775161995317),(1777,292183169190877665041144496160),(1778,1144031963700273247),(1780,139104932995288),(1781,107598678099293235598630948),(1782,14093884491596093440062),(1783,14093884491596093464607),(1785,9445818456959444770976),(1786,990910679573217413),(1787,139652406214782),(1788,887312492832915590),(1791,2097401),(1792,12987079838376353505309),(1795,1013430876733325493),(1797,1148545463832297679),(1799,9445881521099398504670),(1800,136353804632183),(1803,9445881516150522241214),(1804,14020088513050675216429),(1805,8449581677640984625285),(1806,70126147164355531113824388),(1807,1031443076219551892),(1808,9372081033455855206613),(1811,972894631594926228),(1812,9408879927867479834831),(1816,77380587633869427217891501),(1817,972894628238917765),(1818,119311306784854),(1819,1013427026294808736),(1825,1121528813937500375),(1826,9335137996365948010660),(1827,77077839584536372819968158),(1828,1153058409979617496),(1829,16711852201),(1830,2039977),(1831,77682818935635852163195028),(1832,1157564206750924981),(1833,139102651064525),(1834,1139529467276443805),(1835,1153060607593439420),(1836,9482747966750479745108),(1837,16712015912),(1838,125908847075509),(1840,77380144857966262831538351),(1841,2039848),(1842,2039861),(1845,1071984270166909094),(1846,16711950505),(1847,16711950376),(1848,2040033),(1849,8486529194685113376822),(1850,1540340480276627543),(1851,8560329700476370673800),(1852,2393564521407059343750802237030431),(1854,106389641527145573938094097),(1855,111225787599531549473415216),(1856,1843368),(1857,125906229469331),(1858,70126147096801536703266948),(1859,8892375602351109079176),(1860,7859209280796557885572),(1861,1135026966690889852),(1862,1035947774888738918),(1863,9408924972108949561510),(1866,117110270763172),(1867,126458200178887),(1868,104465887043750),(1869,1044934630695026821),(1870,9297996782198054027428),(1871,1044953325010206865),(1872,2535563670948496279326199804018734),(1874,14020088509751603454037),(1875,1441256888145936416),(1877,106390084249006641502658592),(1878,14020097521899197530172),(1879,21104030009139818081447655068085469228),(1880,106390158035981836896362576),(1882,12148039828),(1883,1085493417432424617),(1884,8560320667435773526149),(1886,77380661434325182239228052),(1888,138550679928953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c4fb808f09ed 0xc0c15480c91262 0x9cc5b243038556 0x34fc3ac89310a86) (w 0x30c19188b484e7 0x2a8a061c7590e1a 0x2d4c3cc430b99ce 0x72c15a832715ea)) (q (w 0xa0c06585c51406 0xd12065c9310e36 0x11ec4998ae90076 0x290441580cf01be) (w 0x20145488b5308aa 0x404485403b87da 0x171427884ff1406 0x24c404789f70ae6))) (q (q (w 0x4064f4875b0cd6 0x14844fb86d51b19 0x37c63d816b09be 0x3dc4a088d311ee) (w 0x8744f482831b72 0xaac21a89531d02 0x31ac14d43238192 0x22c4f4847f0537)) (q (w 0x9cc4c482510b22 0x11242388a190eb2 0x1f32139c931141a 0x36fc0cd86c1050a) (w 0xea193c3010496 0x115c47b85150a3a 0x137c21c86d71bc6 0x3844386843502d6)))) (q (q (q (w 0xc9c46986d508e2 0x23c4fb85c51406 0x170c13980cb1312 0xc0c1918a0d000a) (w 0xee15589310192 0xc9e39883db0751 0x2ec448584d1083e 0x40428a85410a72)) (q (w 0xec4f48a6f0eb6 0x1b404789f70daa 0x11c413980cb1c22 0xc0c38680c91262) (w 0x283419180050b86 0x23f4358403b8556 0x1ef42a08dc28193 0x27a43ad820f0192))) (q (q (w 0x121c74089e88193 0x1e6a107c2ab0076 0x280c63f812104a6 0xcc139c2eb0a8a) (w 0x3b418d850111a6 0x3ec08c8cdf019a 0x2864298896f00da 0x112404b89e90ef6)) (q (w 0x25bc510820f090a 0xec243847f11ee 0x1c4457c43038556 0xe14158820d0772) (w 0x15140f787ef0b0e 0x2c5c01b800d0016 0x26d421486cd0756 0x82158c06d0bfa))))) (q (q (q (q (w 0x374c52c87c904f6 0x1f6c3ee85eb0396 0x99c63f833f1406 0x26241588a190043) (w 0x22bc175831b056e 0x5640bb817911a6 0x11fc47b85310606 0x1214498844908e2)) (q (w 0x83c036848713d2 0x25bc36c8a210076 0x9ca13dc5890556 0x3b4469803302ba) (w 0x3ec08c8cdf019a 0xc6c298896f00da 0x82066c0f711ee 0x5e446988af05d6))) (q (q (w 0xc6c066815902ee 0x1b407b88f70a62 0x1d9c50c809712de 0x27a4242844904f6) (w 0x2884107803b090e 0x86155896f0db2 0x83c01083dd13ed 0x25bc238803b090a)) (q (w 0x31ac1d540218556 0x98421a81e6819b 0x33447b832f0636 0x1124242808f1346) (w 0x121c4f4802108e2 0x288410789310076 0x17141ec40ed8556 0x11c40668a1901da)))) (q (q (q (w 0x121c4f489a30892 0xec498808f13ee 0x83c14780270b86 0x7dc01082ab141a) (w 0x8610782ab0042 0x87c4a08af505d1 0x17ac0e58dd303e2 0x356a076c06d1262)) (q (w 0x13c43a88db5055e 0x1d6c3868aab0b66 0x11c407684490b0e 0x3244b782b71312) (w 0x121c4f4820f0042 0x79e155803b090a 0xacc1578d270381 0x79c48686651426))) (q (q (w 0x1b4006800b0276 0x24c414580ed0e1a 0x5dc15b898908e2 0x84064896f0eb6) (w 0x121424389e9041e 0x26244a082ab0076 0xa44155896f056e 0x11c44b782b71312)) (q (w 0xaac01d8485041e 0x706047829a81db 0x15a42b583271215 0x286408085410a72) (w 0x7dc01385c30382 0x32423f80ed051e 0x1b4010870d0eb6 0x121424389e9041e)))))) (q (q (q (q (q (w 0xaac50689310076 0x281a010c44908e2 0x290423c8bd30dca 0x11c46f285651052) (w 0x98c22c403b886a 0x251c4f6818313ce 0xe141d084090076 0x1b140ac84470772)) (q (w 0x3dc3c887290232 0xa8446080fb01e2 0x1aa41418b5b1736 0x8405f844908e2) (w 0x318c2c38de90df6 0xee25a86f91356 0x20dc4558a5914bd 0x60c4f389630326))) (q (q (w 0xf1c4a389ed13be 0x37a401d848708a2 0x12d401089ab18c6 0x5d45d48de28077) (w 0x2274034811902b2 0x261c2e6863f00ee 0x1c421a893d1302 0xaf401240718a3e)) (q (w 0x2fc5e2807100ef 0x1c64278c63096a 0x840388a7d128d 0x18644b140718076) (w 0xec0388487078e 0x1c624387748077 0x874243851f05bd 0x27a4510826100e2)))) (q (q (q (w 0x306201dc03b12a6 0x28fc01d407185f2 0x73c5cb88008193 0x83426f8af5056a) (w 0x23dc03888d31736 0x10d407b8db90506 0x121c3ba8021017e 0xcac27540719262)) (q (w 0x1c410e40ed8a9a 0x1c606489530076 0x142c11f84c30ea5 0x189c2f786250d2a) (w 0x2d4c32b8c3d188a 0x4063ac870d18a6 0x8740c1c8b91281 0x1dd4064895300e2))) (q (q (w 0x34e453e4071890e 0x1c44f489471232 0x11a064c03b0eea 0x32453e87571b16) (w 0x1c44f489470eea 0xf1c53c403b8076 0x1c44f489470076 0x11e726803b9d02)) (q (w 0x1fc1b280590695 0x25a038c94b135a 0x8406388d30266 0xfac3c0407f808e) (w 0x26bc335807f1442 0x11c4b789e9141a 0xec34d89e880ff 0x25bc04b80471432))))) (q (q (q (q (w 0x36447b40c9808e 0xadc4c480f71282 0x1fc50c80c904c2 0x844b780c711a6) (w 0x1fe02389e90076 0x3af44c482510115 0x1c433589e90eb2 0x24c450680050b86)) (q (w 0x2fc01d807f008e 0x70c0f8408b8042 0x2b8c17c8b530136 0x1b429781308193) (w 0x22c51082610a3e 0x170c01080bf086a 0x27a4506803b000a 0xa82045c07f008e))) (q (q (w 0x11340e3865d0fbe 0x24c403884bb0602 0x98428f8de281b3 0x137c0b584351442) (w 0x4ce5a984548263 0x23dc6f1851507da 0x32c4c48e11053a 0x5ac26f81310e1a)) (q (w 0x171450180d911a6 0x22c50c807113ee 0x10d4224847100fe 0x170c4988021017e) (w 0x27a4506803b000a 0x32cc4694071808e 0x2fc01d8071018e 0x1fe023896f0042)))) (q (q (q (w 0x324045c1c10199 0x164449889a300da 0x2fc22484710197 0x283401d80050b86) (w 0x84023807f00e2 0xa840d38b60819b 0xc4c23d8c911036 0x2624708836d0096)) (q (w 0x22bc4a08d8304ce 0xab40ac81790342 0x24bc036808f11ee 0x33450c89a314de) (w 0x170c038855900fe 0x10d42248471000a 0x283401d8021017e 0xf3a038c0471262))) (q (q (w 0x95c21a84490a62 0x41c0f88ae70486 0xa8416e82f916a6 0xe1413383131922) (w 0x28644c48e110096 0x32c4a082791b06 0xab42e181a10336 0x31c4b78027011e)) (q (w 0x5cc46988af11ee 0x24bc0ac817702f2 0x121424389e900da 0x11c506893100e2) (w 0x11c401080bf0076 0x175447640218892 0x195c349403b91ba 0x404629842916a6))))))) (q (q (q (q (q (q (w 0x11e313870d0eb2 0x82038c3810699 0x205c57a407f8aaa 0x1f32065c759116a) (w 0x25ca066c09b0c62 0x2d5c16289030196 0x40625882b081b3 0x32e065818d197d)) (q (w 0x36603f80d90041 0x41e4fd85c7140d 0x4c64b285c712cd 0x406c8193858a) (w 0x2ab44f040d98042 0x79e0b9877a8383 0xad20fbc51f1775 0x26c0a4828905b2))) (q (q (w 0x6cc019803105f6 0x374c48781f1043e 0x306c03688bb09a2 0x7dc0b288290eee) (w 0x240c4b188df0a3e 0x42e186df086a 0x3645ab80f70396 0xb14010848900fe)) (q (w 0xb14010409b8042 0x24e04d80930293 0x402107c2c512c9 0x112423881491206) (w 0x1d9c06c873b00fe 0x845ab80930136 0x24e01080010326 0x2d5a04dc06d1629)))) (q (q (q (w 0x5240cc80d9997a 0x1fc04986270042 0x406154822c8127 0x132c74640cb8196) (w 0x2ecc3858b650806 0x52669f87591242 0x2d9420184cb1a51 0x171c48e8bb30e16)) (q (w 0x356c3ac8d3f0292 0xa0c0658587020e 0x243c06d84ba845b 0x364c0b28d8c84a3) (w 0x1b2c15f897d11c2 0x8424484350186 0x1c343ac8e0f0a2a 0x6342dd40c38126))) (q (q (w 0x193c06182578312 0x24c11685c311fe 0x30e010800100fe 0x1fc049822d11fd) (w 0x243a139c0210002 0x1fc13cc13300da 0x193c12b80bf0126 0x42e180c304e6)) (q (w 0xafc73940c38042 0x411680c304af 0x30e049807f0042 0x12c0c280f10699) (w 0x18f42dd85bf031a 0x11e440c888f0e86 0x170c36f84350a3e 0xc2401084890002))))) (q (q (q (q (w 0x1fc14181cb056a 0x24c03f80c307c2 0x22f40368250845b 0xf143658375057e) (w 0x84061809300fe 0x3ad413c422d845a 0x8b405f809300fe 0x27942e388c8845b)) (q (w 0x70436583751b72 0x322128c0210002 0x94405f8eb500da 0x30c049807f0b86) (w 0x95c0108001045a 0x16440108001045a 0x356a061c09300fe 0xa0c2c381070292))) (q (q (w 0x1c6c3ca85c70196 0x24c03f80210002 0x32e06187670ab2 0x5265a98cdd0419) (w 0x8b648e85c71241 0x1cec0c280f70755 0x1fc22484710196 0x16ea065c0c30126)) (q (w 0x6240c689390c9e 0x9ce2e187ca84a3 0x9cc3b381e70115 0x422484710196) (w 0x30c049807f0042 0x6c00883508117 0x1ae4629858b002e 0x157c18884f109fe)))) (q (q (q (w 0x1d9c04581a3046e 0x1fc33580930186 0x24e654880e8117 0x22c061c2c51941) (w 0x2ae2065c0210002 0x61407880fb069a 0x169c03f82730196 0x84000808b0126)) (q (w 0x32c15f8ca28197 0x32e010808b0002 0xad436082890f99 0x24720c2c1cb15ea) (w 0x2f9213dc92d0ba2 0x22fc3d84289849a 0xa2e1628903030a 0xa464b685cb12cd))) (q (q (w 0x72c38f83ff0515 0x170c2c2899b0cde 0x32c04580210002 0xb14148428b80fe) (w 0x8404580010516 0x139a045c02116ae 0x170c408428b81ea 0x32c04580210002)) (q (w 0x1c3c4cc402180fe 0x35421f8ae080ff 0x32e019846e8117 0x356386899514a9) (w 0xa6e2c285dd1679 0xaae27985031215 0xea211fc23f0419 0xb144af42ad883e)))))) (q (q (q (q (q (w 0x16140d28bac855f 0x18f473a85be8563 0x147c0fb86ad0e7a 0x16ea0fbca591482) (w 0xd3454c42d9897e 0x81416c42df86a2 0x19ba102c1cb031a 0xbbc3df42898512)) (q (w 0x1aec31d42d985c2 0xad2174c62d1542 0x18f418485c10d82 0x11dc2178a3706da) (w 0xbee5208a5908f2 0x7da181c5e71681 0x153a0fbc6e50396 0x27a2188c3af0766))) (q (q (w 0xfec00b4323858a 0x2d5c04b432787a6 0x20bc16987b2865f 0x1d9c27d85e50396) (w 0x1d9c27d86f485a7 0x13cc21e8466868b 0xf0421e86c486eb 0xcb21d5c18b031a)) (q (w 0x11ba1e3c1fd0402 0x1c3452a899907b6 0xf4e29c8e0e879f 0x3a221ecc2c512c5) (w 0x2c1a1eec87b1322 0x358c182843d05aa 0x5dc6cf8aab01aa 0xaec27d8973068a)))) (q (q (q (w 0xb4c6d883848577 0xd6c0d983dd131a 0x12f43668ba7162e 0x129c21485fd1b3a) (w 0xaee27d84710576 0x195c676843d1c0d 0x9ac2fe88f911c6 0xb4e27d8d750292)) (q (w 0x11a4068831f0699 0x2e9c2ab81b3087a 0x6ce2518173097a 0x13ec6ce83fd0979) (w 0xfae2558aa087bb 0x13ec25380e3079d 0xf3c086857e87db 0x13ec3868879094e))) (q (q (w 0x10be1e0834e8807 0x4f444c890d0cc9 0x4f627d8aab01aa 0xe720a4cd750291) (w 0x1a41d4439d8956 0x1ab41f744398956 0x12ac23343ef97fe 0xdbc534444d86c2)) (q (w 0x37423744558c82 0x11de1b08b8888b3 0x33e447080e10161 0x11fe0ac88bd02be) (w 0x2ca2064c0e30191 0x12ac5d384bf81f6 0x24b44c3896d0997 0x13ae493846e89cf))))) (q (q (q (q (w 0x12ac03685f70751 0x1a8c23c44f786c2 0xb1406c45018dbe 0x10cc45b40d9974e) (w 0x140425580d914ea 0x25fa06cc48b1482 0x1b2465a891d0996 0x1b7c06c88630de2)) (q (w 0x1bc206cc2bf0916 0x20b45208afd0a02 0x3642688c1b1052 0x2ee206cc48b0dbe) (w 0x17dc20483a506da 0x12ac03684f706c2 0x3662aa848b01b2 0x3ec00e815f1635))) (q (q (w 0x38406e80b108fe 0x12ac0368cf919be 0x155406c82bf02b2 0x236c071813281b3) (w 0xa0c1a1415f91be 0x57e47088df02be 0x208a1a1c4191ced 0x1b0c027447f8d7e)) (q (w 0x3dc1b1895918ba 0xb140af84ab0162 0x36429085150aaa 0x3dc4c6404f857e) (w 0x147c15f804f1bca 0xf2a027c47101b2 0x1bc206cc1a306c2 0x29641f7415f8d92)))) (q (q (q (w 0xfbe2fb8b3c8797 0xe921e5c3cb10c5 0x1b4590836100e2 0x61c038c2b10956) (w 0xafc4bf429b8536 0x171c2aa80d90997 0x9e206ccb57009e 0xafc4c080e30f96)) (q (w 0x2d5c02785c30aaa 0x3bc1a640d981b2 0x9a42df817b0702 0x71c74d81f10486) (w 0x1b467c839b0266 0xd84294413381c6 0x36415f8a291946 0x366027855516ae))) (q (q (w 0xe1400b847f07d5 0x13dc1ba83a507ee 0x90e1b084ab00da 0x167213cc5c30126) (w 0x16141588237124e 0x64c02742378c4e 0x170c2aa806d0192 0x326027822d01b2)) (q (w 0x90a0c9c011069d 0x32402785c308e2 0x3dc0bd40c98aaa 0x3845d38cf90a0e) (w 0x9cc4d3828105be 0x13c2e1855901e2 0x155406c80c90396 0x9cc07d82de845b)))))))) (q (q (q (q (q (q (q (w 0x8b443985c301e2 0x155406c80c9009e 0x155433580c9046e 0x32606c804f0b86) (w 0x13c2aa847104f1 0x4cc06140d98192 0x3642e185550ab2 0xa6c064804f04f6)) (q (w 0x155402785c301b2 0xe741bd8556809f 0x5cc443887b087a 0x10a425180e31c0e) (w 0x1d9c27d8d9d1202 0x32625584588187 0x36625184fb05d1 0x4ce07184a71339))) (q (q (w 0xfb443c813d0afd 0x13ec386875b079e 0x25f41f083d8827b 0x8b62aa82bf009e) (w 0x8de1d081b51885 0xaea13cc1731c6d 0xb4a13dc76707ba 0x9ee13d876707ba)) (q (w 0x24e43868d9f0755 0xa063b383dd04f6 0xaee6ce81430979 0xdec00a80c30365) (w 0x367425e82bb162e 0x1d9c27d85fd0852 0x155423880c3868a 0x8b42aa82810e76)))) (q (q (q (w 0xb1408089728503 0x1554253813d131a 0x40614082bf045a 0x4f6470827916ad) (w 0x1b0c1a98ccb0691 0x2d5c0998e071ca2 0x13aa099c6c909f6 0x2e9c65e80e31d6a)) (q (w 0x222451e813304f3 0x13ec16284e714be 0x237a099c583094e 0x2e9c07b88db097e) (w 0x13ec09982c5027a 0x38c1074133894e 0x24742538ba709d6 0x40427d813312fe))) (q (q (w 0x8b42aa82bf0502 0x30c4c882ba8203 0x24c3b380d91b3a 0x11c411684fb0202) (w 0x108400840c38aaa 0x17dc12140d9882e 0x1b7c1e586f08203 0x30c23881008267)) (q (w 0x1d6c20140c38aaa 0x13ac15f89808203 0x2e9c162896701c6 0x278425384fb1242) (w 0x8b2027c04f0186 0x17ac64d40c39d02 0x94413d413d80da 0x8b4027873b0202))))) (q (q (q (q (w 0x1cd410583048203 0x155c58b870f0366 0x242421484bd07fa 0x1d9c1a28d9d03ce) (w 0x17ac49141b389f6 0x81409e41e78d7e 0xcbc4ac413d8bd6 0x2e9c08081b3027a)) (q (w 0x129c06182bf0bd6 0x13ec02786ef08e2 0x72c74c4101845a 0x79c75a8886827b) (w 0x30c07184a3167e 0x30e116804f0202 0x4060d683690b45 0x13c2ee829b0aa9))) (q (q (w 0x22b46f5404f8186 0x1eb44c440c38b92 0x288418a831b0367 0x816582827c83cf) (w 0x9741348bdd03d1 0x5d400780790342 0x125c241420f80ce 0x3fc4c1422d8a7e)) (q (w 0x18bc31b424393a6 0x359467885970456 0x94637b8a570f0e 0x9ee21d848f0905) (w 0x3a0213ec4a11b55 0x19445d542818bfa 0xb4e308834a8577 0x158a174c5e70b71)))) (q (q (q (w 0x174c33b432f8a46 0x1340e943458c2e 0x4a20e9c5bb0b72 0x54c05b82d50272) (w 0x376c43c41298e6a 0x4e6278870f0852 0x15ec38781290a6d 0x10f409c412989e2)) (q (w 0x21e20a9c9c70273 0x1c3c2788429095e 0xbe4162896085ab 0x23c74043698042) (w 0x38c41b48305011f 0x4a448a873510f2 0x15ec38783b302ee 0x13c42bc84290042))) (q (q (w 0x4a416a89d8860b 0xc1401084f10af2 0x54c04782ae8253 0x24443878879095e) (w 0x13c42bc84290272 0x844b0408f8252 0x843fe412992be 0xddc2414139809e)) (q (w 0xabe1ff869882a7 0x54a16ac6db13b9 0x233a0a9c53d092e 0x282c746834b1a76) (w 0x125c00b801b0022 0x35040108576860b 0x120c35f85c086d3 0x1c8c35087248757)))))) (q (q (q (q (q (w 0xf3e29f86128797 0x28f442281db0b25 0x18fc5f788891116 0x185c367858306e6) (w 0x12143788a6c83b7 0x11ac262850e87b3 0x1a444d43dd88de 0xfae3618e2687c3)) (q (w 0x25e21f6c4d50759 0x334a201c97b0042 0x2acc1504459881e 0x11fe14782dd05e6) (w 0x250c36786171421 0x17cc72689bf19fa 0x1b9461289c118aa 0x27146e889cb17e6))) (q (q (w 0x2f8c4e4847f185a 0x3fc4dd44a18506 0x2282250c4a1095f 0x91c2048411014e) (w 0x270461b81d50186 0x26fc36786170bce 0x22e4018802b1286 0x3c415a87fd03ca)) (q (w 0x1d5c57a89c51392 0x12844de89110eba 0x3ec5cd86f90df6 0x79614182a3031e) (w 0x270225fc66b185d 0x271463e84e798c6 0x250c0ac831b097e 0x239c3fe81a11852)))) (q (q (q (w 0x272c28f80f701e2 0xa8407d82dd03ca 0x12844de82830546 0x1e220f2c6fb095e) (w 0x29b20f2c1e501f6 0x257a0f2c1e50dde 0xa0f2c1e51672 0xbb400144a185d6)) (q (w 0x79672681e4895f 0x7bc6d8806105bd 0x26f225fc0f10396 0x46a280c021009e) (w 0xd8403883a50096 0x16f2038c06d0bee 0x24541be8189031a 0xe7c02482d28a17))) (q (q (w 0xb4e1be80f3093e 0x14664b0804f0251 0x3a72291c5ed1c39 0x82c0c3818b03fe) (w 0x3fc15e883283ff 0x3c00c8e4d0ff2 0x843c4420b802a 0x540c582a303fe)) (q (w 0x7fe1058915030e 0x24c40ff8e6510c1 0x7fe00c800f002a 0x20ca105c62710b9) (w 0x209c294c0ff057e 0xb141a489028a5f 0x1ff40c5c1870316 0x14fc69245378002))))) (q (q (q (q (w 0x150e2f585548a7b 0x642a185370a15 0x155229bc015001e 0x248429b85c30f96) (w 0x11bc26883ca8a6f 0x9cc00089108a87 0x62e0ff85550316 0x9ce1a9858f0a85)) (q (w 0x640ff818b0a5d 0x76a0c5c015001e 0x1a9c22b452f8b92 0x16b46d785aa8a87) (w 0x153626a8d808a8b 0x330a2a7c2dd0795 0x13f4237455f8d56 0x1c043bf86768acb))) (q (q (w 0x15ce30b85c50c7e 0xf022a1c6cb0a85 0x1c822bdc4f909de 0x3fc41944d789ae) (w 0x1be414187488aff 0x162e15b857e8b13 0x21841a7849d0b11 0x14a4485834d0b16)) (q (w 0x62c1d883bd076e 0xaf472687f88b13 0x14a448585891066 0x62c1de83b1076e) (w 0x163e28d8d768b13 0x2ba22c8c2831ab5 0x39c44854597858a 0x3fc2a98833057e)))) (q (q (q (w 0xedc1d8858901f2 0x120a2a9c18b077a 0xd3c1a68589893e 0x199a2a9c5530316) (w 0x16ae2de85b90492 0x34a22d6c49308d5 0x19ac2e185d1163e 0x17062f98b1e8b67)) (q (w 0x115c5c5855f1015 0x1044132867c8abf 0xe9403584308c13 0x17fc2cb406b873e) (w 0xd341a5806d074a 0x12ac0c582c30ff2 0x2ba42d980048b2f 0x35041a587f506a2))) (q (q (w 0xef42a983690ffa 0x12d40c583b70762 0x12142cb82c30ff2 0x184e03683a4800b) (w 0xd341a580010b86 0xedc1de85531a82 0xb0c3fc818b0762 0x165e00285970ffa)) (q (w 0x165c48585ff0c25 0xd2c16187f9000a 0xec41db83bd069a 0x39b403540058316) (w 0x17fc1a6834b0cd6 0x12d40c583b1076e 0x138c6b9846c80d7 0x12ac3fe446d89a2))))))) (q (q (q (q (q (q (w 0x142d987f5004e 0x350409c83510696 0xef40358ae90aa6 0x31740c583b1076e) (w 0x4e42d980270ffa 0x1fd41a8806b15d2 0x154c6a0834f0696 0x62c1d883b7077a)) (q (w 0x3172035c00510c2 0x43fe834f0696 0x1ff400288610956 0xedc2a98d410002) (w 0x165e0c583bd0762 0x16ce03582bd0ff1 0xba42f387470ded 0x12a45c587fc85d3))) (q (q (w 0x1a41d045ff890a 0xd6410488710812 0x1c646e887450ff2 0x19ac1a585c11aa2) (w 0x218414186c500d6 0xec41db83bd000a 0xd440c5834d069e 0x17fc21a87fc80d3)) (q (w 0x2d6c05f80690952 0xba44268deb031e 0x20ec4038d510e32 0x1bfc4c7887d10fe) (w 0x16cc41982830d8a 0x17043fd86170d9e 0xd4433585971216 0x35041a7834d0696)))) (q (q (q (w 0xec41db83bd0aa6 0x1ac00288610316 0x12a423340698e36 0x1ac02887f885d3) (w 0xba43fe84dd0e8a 0xef4034834f09a2 0x62c1a583b1076e 0x11b4251874485d3)) (q (w 0x2ba400087fd08ce 0xd2c03484d105d2 0xef42a98d41069e 0x21840c583b1076e) (w 0x1c9c37c4069800a 0x5fc48542e98506 0x1a4401813906d2 0x154c6a0834f0696))) (q (q (w 0x62c1d883b7077a 0x16aa034c00510c2 0x21342e08d850b22 0x174c2e6890b1a52) (w 0x1fe403485c30bae 0x19ac002886100d6 0xd341a583bd06a2 0x62c1a783b1076e)) (q (w 0x1a62538564800b 0x1c4c38a80cd0b71 0x383c32785e50d72 0x1b4450f406b8ec2) (w 0x1d6c04740cd8042 0x4e6070846a811f 0x11b607880fb104d 0xa8c0d080f1104d))))) (q (q (q (q (w 0x25ec16289610506 0x209a2a9c555057e 0x25842a980cf01be 0xafc4bd80fb058a) (w 0x159607182a08aa7 0x1bc22cbc4870c41 0x1ca415045b38baa 0x154420345c18d7a)) (q (w 0x198c6fb861f008a 0xe541c584f3002e 0x1cdc6fc83eb18c6 0x7f417f822b1736) (w 0x2d047278791006e 0x392c5ef85c10ec6 0x1dba1c5c4ad094a 0x29d42fc83958aea))) (q (q (w 0x308c2b286c30df6 0x101e5ef838b095a 0x30a42ba82cb0edd 0x2f7c1c584ad12a2) (w 0xb3a14cc4070532 0x1bec40e85ed072a 0x2d021cac4ad087e 0x6b41ca817f0f22)) (q (w 0x89c5ef838b0532 0x1e4437d4299880e 0x101c113829908de 0x272c5658e4b095a) (w 0x13842b3429992e6 0xaee1c182ba8717 0x32a14cc2991441 0x393451040cb806e)))) (q (q (q (w 0x1abc3e74395825e 0x154621d85ac880f 0x4214cc3950531 0x30321cac50509ea) (w 0x5ac28943838706 0x2cc05b81448b5b 0x4ae264812a816f 0xafc4b981a11645)) (q (w 0xa6614c8555058a 0xa5a264c7691c91 0x20f43c5887f080e 0x185c3698deb107e) (w 0x13943078854852f 0x1c9417286a50e06 0x160c30b86d30f9e 0xdf446742e58b8a))) (q (q (w 0x4e61b18138880f 0x1a2272c4f508d1 0x107c5a7406981ba 0x17061b281990752) (w 0x175621f80d708d1 0x27aa2ffc49d1bd1 0x32c2309cdab0662 0xb3c08c8469005a)) (q (w 0xb60bb84fd00d2 0x143a30cc7611a31 0x357a287c3af0772 0xddc008461f8a3e) (w 0xf546b143779a76 0x11a2261c4c307f2 0x112426884e31566 0x109c20e8d628c4b)))))) (q (q (q (q (q (w 0x28cc52d898e8c5f 0x179c4b346318e02 0x24ec2fc896d03b6 0x257c094802712e2) (w 0x170c372847112d2 0x18de322876a83b7 0x18ee07e80f310c1 0x143a320c335195d)) (q (w 0x226c1c2840117c2 0x258c20484110742 0x2f82322c0630016 0x194603184190e56) (w 0x63c01c813f0231 0x99433e88531992 0x171428786511136 0x134430b8e710e36))) (q (q (w 0xe143dd413f80c6 0x18c322813f1ac6 0x1c6c4b38e710016 0x9940b18d7c827f) (w 0xf546b184191136 0xfc29083a10812 0xa2c00288df0096 0x12b4268845f027e)) (q (w 0xc0c4b385c512c2 0x10fc30b8e7112c6 0x249c5f5413f887a 0x24ec09f846f174e) (w 0x4fe25689031c9a 0x32ac0ba83e10231 0x21fc1ac83cb1136 0x346c51e883d10a6)))) (q (q (q (w 0x4fc235862506a6 0xc0c4b385c5095a 0x185c73889630d9e 0xa2e601814e827f) (w 0x25c222fc3150241 0x11243778a6b1b56 0x194607c88de8c8b 0x25c4322827d0251)) (q (w 0x198e339893a8c8b 0xaf4332c0ff12b1 0x25c422481290cdf 0x25c422481290cc6) (w 0x198e18d8b328253 0x32bc1b6805f1979 0x226c6f6888b108a 0x198c60284090822))) (q (q (w 0x256437d85f312ca 0x147c3778a6b057a 0xc0c4b3863f0b9a 0x257c4b884a512c6) (w 0x25cc49d82630252 0x19bc4b046458c8a 0x24ec558896d0c8a 0x1916094895f12e2)) (q (w 0x4a43228e4b12bd 0x191615e893a8253 0x198e20d84251ac5 0x186c48982111bd5) (w 0xa4c4b242118d92 0x20a45218a59131e 0xa4e09487011056 0x19be26e86d111ad))))) (q (q (q (q (w 0x373a345c49d151d 0x205451846938842 0x1a6624589628d2b 0xe7a314c629142d) (w 0x1a6e684837d0986 0xe94032805916c5 0x66434681f280b3 0x358c59083bd034a)) (q (w 0x327448184210722 0xd843f9805906fe 0xa442e7893b09ee 0xd8455d869b12ce) (w 0x1b46a640598b86 0x130c5d3863a8723 0x4c43e88d090722 0x16624880591942))) (q (q (w 0x257a1c8c2c91275 0x126c25389610002 0x10ec24a84828d1b 0x1a9e07f8b568d37) (w 0x19944b046a98a32 0x1f8a332c6df0dc2 0x662357c99b0e12 0x3adc65e8a530d06)) (q (w 0x259c14885cf1276 0xe341c989030d5e 0x1f440e58d2e8333 0xe340cc8ca10262) (w 0x1b45c741998b86 0xe3665081310fa2 0x61416f81ed0861 0x7b666081cb01e2)))) (q (q (q (w 0x2ed446f89b31cf1 0x7b43f1842d0c9e 0x240c357836d0702 0x258c2e184c309a2) (w 0x46a0f6c3d5071a 0x1b465e800b06ca 0x7b44b385cf1276 0x258421a8199071a)) (q (w 0x12342e184c301fe 0x28d20ccc66512c6 0x147c2ae88291482 0x6644b98b3703db) (w 0x258c24684d10812 0xee42638b570cca 0x257c35483d50a12 0xe4e15f89588333))) (q (q (w 0x1b45ab85c11935 0x240c21487e31942 0x1aa40cc856f0b86 0x10542668d628333) (w 0x13bc20a8d628b83 0x1abe0cc866587aa 0x32841b08585163d 0x34427646b18b86)) (q (w 0x29c4036846b1386 0x10f41dc84491206 0x464077817a89db 0x118c1cb84650696) (w 0xa6c4d3890306c6 0x1abc358842d09ea 0xf5435485c30332 0x170c14d89a709da))))))))) (q (q (q (q (q (q (q (q (w 0x1aa41ea86b1085a 0xa6e2aa81990d5e 0x173c49d8a7100e1 0x240c14d89670262) (w 0x1660cc80590892 0x358c20b86b10521 0x1aa41ea819900b2 0x122c0b6851280b3)) (q (w 0x105420c89631136 0xf5426884091ac6 0x16435489710d8e 0x130c68489610dbe) (w 0x22ec24585ac8333 0x66427784f512c6 0x102468489610dbe 0x16436384c309a2))) (q (q (w 0x16220ccc6a912e2 0x17041be8509098a 0x6644af800112c2 0x16435483d50986) (w 0xa6e07f83928333 0x118e245839792c2 0x1196231866512c5 0x257c1cbc001072d)) (q (w 0x1d52232c05908ca 0x293423e415782ae 0x144e21d848289db 0x1b1c26889b11665) (w 0xfec523458992e2 0x13bc6558d630e42 0x130c268857109fa 0x2584000895f07aa)))) (q (q (q (w 0x1bc44328a430536 0x25c4363846500b2 0x6644b386dd0d52 0x16b42c489628b5b) (w 0x1194354840916ae 0x162602c829b12c2 0x149a2d6c4ef0cc5 0x2ffc30e867b04b6)) (q (w 0x25b464b82e71136 0x13bc2d688bb0c5e 0x864758896309fa 0x296441888070f1a) (w 0x218c436886b1486 0x1c0459286f110ca 0x44af858912e6 0x1b74232829b12c2))) (q (q (w 0x1b1c02c819912ce 0x25a44ad86a912e2 0x25ba02cc4d10812 0x1be20ccc0590df2) (w 0x25bc4b1856f0ae2 0xfdc276421980b2 0x179c6c7425b87f6 0x130c37b874d0d0a)) (q (w 0x131c1dc805912de 0x7ec26d884a8537 0x8ec681871d1c32 0x1d0c34f86e307ea) (w 0x290c52c81511462 0x20d441588290f52 0x1c04292831b0ac6 0x1bdc0ed89648477))))) (q (q (q (q (w 0xa4c4b68bdf1782 0x237a0edc6e50a3e 0x25a44ad80f90476 0x158a149c4b70252) (w 0xa4c4b0851f03b6 0xa4e07c896083b7 0x1b940f642e7890e 0x257c17380f912c2)) (q (w 0x59445d88df09ea 0xa6c4b981db02d6 0x25bc10c84d10812 0x124c28941db80b2) (w 0x112453581988537 0x1c6c1ea81db0a12 0x25bc09482190ab2 0x185c104419980b2))) (q (q (w 0x1a3c2f9896d12ca 0x25bc09484090b86 0x25920edc19900b2 0x1a3c4b689ab027e) (w 0x143c28480dd1682 0x4a438d83d50772 0x11c40cc82190ab2 0x76a09fc05912de)) (q (w 0xf2c49d887f100e 0x14346558b411c96 0x26ac4b28617112e 0x13444b68431096a) (w 0x8642ac871b07aa 0x76e02c896f0252 0x1b944af848703d9 0x1d7434789731682)))) (q (q (q (w 0x10244ac813f03b6 0x1644b7821909a2 0x3934322413f8332 0x4fe09f805912de) (w 0xee41fb829b0a11 0x59432841db87aa 0x82609f829283db 0x14340ba8c390c75)) (q (w 0x4a42ac871b175e 0x1d74218896f093a 0x82446f823b12e6 0x7b424e8483071e) (w 0x76c6b184b7098a 0x15640cc813f12c2 0x25bc094871b0432 0x134426183d500b2))) (q (q (w 0x166204896912b6 0x2b3a064c0c91175 0x1b3c30b8d1b04ce 0x376c21589651136) (w 0x128c6e480590812 0x180a09fc5cb00b2 0x66631f8b0114b2 0x34da0edcb310a85)) (q (w 0x1aa44b741ed8bfa 0x25ba104c71b0252 0x9242de42198aaa 0x199c1be85850bba) (w 0x18c6ee423b8cc2 0xa4e1b183a08493 0x342a14dc5fd0aa9 0xaea173c6550a96)))))) (q (q (q (q (q (w 0x19475c42bb8bb2 0xe3e0708bc280cb 0x3844b783630aa1 0x25c21fac6a70c76) (w 0x13e46b144318412 0x8e41668ea088cb 0x8e638087411b36 0x2d623380b5099d)) (q (w 0x363a166c6c71d59 0x1d646cf44938e26 0x304c1268b46896f 0x130e3ac870d0ea2) (w 0x21a232c4ef08c9 0x131605380a902ea 0x131e51e8a4319e5 0xd1c5b6889f0a21))) (q (q (w 0xe9c1c283af0772 0x301c65744cf8852 0x3c43fe44db8d66 0x88411f44ed81f6) (w 0x98416a422185a2 0x9860b58d34847f 0x12143678a3507b1 0xb564458b4315fa)) (q (w 0x29b421a84dd1aa9 0x1b3c38082d50b8e 0x2a44372851f090a 0x153216ac8891486) (w 0xe044a443d98d9e 0x14462228b2a8a1b 0x6a42cf822f053d 0x111622287168a27)))) (q (q (q (w 0x1b1416b80b315c5 0x2ee14185850176 0x16140e785130419 0xb5e05d80190506) (w 0x6a42cf822f0549 0x8bc3e1820c845f 0x2ec16b85bb0166 0x2ee14185850032)) (q (w 0x16f42d581d1076d 0x2ec2c2831d0cbe 0x207419b885e85af 0x144e3fe88271006) (w 0x16f2007c00f002a 0xc7432f85130092 0x3e05d800f0b0a 0x167200ac5850a19))) (q (q (w 0xb5c00a86270696 0x2ec2c2818b063a 0x2ba2007c00f05af 0x74418e87f90592) (w 0x3c1b685bd1336 0xd32007c0bb0b0a 0x6240e88513863a 0x2ec2c285bb0b72)) (q (w 0x2f45a982da8a87 0x356c386865d15ea 0xa0c2c287b705ae 0x143469340bd8a86) (w 0xecc31c8b1f0b3e 0x16145bf86c5088e 0x193c05e80bb0506 0x14341a540bd8a86))))) (q (q (q (q (w 0x6a411785a1006a 0x8be05d82830b0a 0x1a0437b8e81001d 0xedc1a585ab0b3a) (w 0x161400a82df069a 0x8bc05e85430176 0x144a007c585063a 0x3c0e785bd0096)) (q (w 0x3e0c580bb0b0a 0x562d08bad0695 0x16e40e8834d035a 0x62c05d85850b76) (w 0x1440f40bd801e 0x143400a81ad000b 0x3c0c580bb0b0a 0x1a0c255839e802b))) (q (q (w 0xc741b0834d0b3a 0x62c05e80150a1a 0x3fc05d8585001e 0x562208b6e801f) (w 0x155205dc0e50071 0x1cda05ec00f0bbe 0x39400241cf8a06 0x176c0c140d381a6)) (q (w 0x2612007c0bd001e 0x58447540bd8352 0x2bd448d40e5914a 0x746346896e8353) (w 0x257c4b7800112c1 0x271c01089d8845f 0x34407083b685af 0x142f183a485b7)))) (q (q (q (w 0xea216fc34d0696 0x7fa18ec35b0842 0x1b2c06641ff8a6e 0x8fe377823e819b) (w 0x11b2158c5df0561 0x14e4047442181fe 0x11062f78692811f 0x96a203c497080d)) (q (w 0x39c40e8425b8a96 0x11b63688ea483a3 0x94222ac6e908a9 0x17440af42518eae) (w 0x144e36485b282bf 0xc12023c5ef008d 0x62416943058782 0xb4e243866e8313))) (q (q (w 0x1c20ccc6e30331 0x56c03a40718956 0x56e37282fa80eb 0x8e217dc6d10abd) (w 0x343c10242399a3a 0x294120809e840b 0x12c41d340a58156 0xff41fc806d0483)) (q (w 0xf0674080010b86 0x1b42e187c10719 0x840fa89708a6f 0x107c1ae83a883eb) (w 0x25cc29c838d1ac6 0x170c24488df03ea 0xf0407b84b100da 0xe360008e81058a))))))) (q (q (q (q (q (q (w 0x35fa2a1c06d1935 0x14e42a18011083e 0x24a2a1c4b100da 0x15b42b58669169a) (w 0x3a6c6e081c30396 0x326c2588e810b86 0x12c4740806d0b86 0x68c6d883bc8a9b)) (q (w 0xecc2a68e831172 0x3dc1c685430aae 0x3a040c583c10b86 0xe3623880010042) (w 0x12c40b98dc10161 0x11d43c288128a87 0x2b941d4836d06a6 0x263429c8b09083e))) (q (q (w 0x13a42a188e114ba 0x25641f98c85117a 0x1b4258838d1316 0x1bbc06680210dbe) (w 0x3a042e18489086a 0x145416282bf0002 0x1fac16f40cd8782 0xc7c514438d8f5e)) (q (w 0x7cc11e838d03ae 0x170c74181a303de 0x75e2588e8100da 0x75c651806b1ce5) (w 0x22f44708acd131a 0x262c4ac83f30a86 0x3340c582c5057e 0x1ae00080211d02)))) (q (q (q (w 0x3a6c01b8e871941 0x170c25f81cb1936 0x23b2066c4b100da 0x27e20ebc8ef0b8e) (w 0x133a18fca050b8e 0xc7c127810701f6 0xfcc25e836d03ae 0x1b7c06681310126)) (q (w 0xb142e18489086a 0x3dc258806d0316 0x40108e8100d6 0x36c41a6413188e2) (w 0x93e45c8e830346 0xe361488c171979 0x93c6d884bd0009 0x93e45c8e830346))) (q (q (w 0x25cc1c68537097d 0x4c412788df03ea 0x1224258806b01ee 0x3a040c582c50b86) (w 0x2d14653406b8002 0x286a098c5311926 0x28120fac9550bae 0x2e415a424f8b96)) (q (w 0x72c144850d069a 0x2e60c585851336 0x18a2127c24f1435 0x8f40e9428986ba) (w 0xf4a0e9c6970b76 0x321a1c6c7610e26 0x62c57a43c195ea 0xfce5878b4c87a7))))) (q (q (q (q (w 0x16ea23ac9050975 0x12ee35c8b7f047a 0xc1225ec0110009 0x101c15d84cd06ba) (w 0x31da15dc66b0b4e 0x844df430583fa 0x378a203c9cf06bb 0x133e26e8487086a)) (q (w 0x1682286c701131d 0x2a6a29bc5dd06ca 0x33822a1c5850bba 0xe1c0e9454d8a7e) (w 0x21742c285b90346 0x390a0e9c5d9142e 0x13c4e043878bda 0x14846ef45518042))) (q (q (w 0x1b7c245841102c6 0x804103827682c7 0x9de2fc8e42840f 0x2c9a2abce6d12a9) (w 0x1442ab455f82f2 0x15ae27e80e68aaf 0x15b621e84ef1bb5 0x287a2b7c0ff1d81)) (q (w 0x2e22b8c55700d6 0xafc4c581cb00ca 0x170c652824f03ea 0x11d2032ca1f0002) (w 0x25c474d80db0cbe 0x20a470082c511aa 0x24d40fb81cb01e2 0x287c00085c3090e)))) (q (q (q (w 0x288c2aa857113d6 0x36c440140b9943e 0x25c445c8e830346 0xc7c2e78955058a) (w 0x42e180b9140a 0x19450f8ec1143e 0x2e615f8a1e80cb 0x44408d41f59316)) (q (w 0x2c0198035097e 0x170c49a81f913e6 0x423881f501e2 0x26c1274033943e) (w 0xd62e18935097e 0xd601a819d13fd 0x28142e382c5141d 0x2e44c58035030a))) (q (q (w 0x287c00085c3126a 0x287c2aa803300ca 0xd615e89548067 0x196389812502ad) (w 0x26e37683710809 0x241a092c9750065 0x12d40ba80f11872 0x20a455e84111162)) (q (w 0x28d426f8a4111aa 0x369c29081651bc6 0x27ac24384350dd2 0xcc0928a1b0ae2) (w 0x2812092c0351316 0x2f2401981250bce 0xce0198e4d0066 0x327c092c0f1120d)))))) (q (q (q (q (q (w 0xcc72589c882af 0x55e0ab898a83eb 0x7de0fa8a1f057e 0x30a20fcc5e30709) (w 0x262a127c38f0d86 0xb3c4014125824a 0xc7e25589171b82 0x200a1c7c37d1d3d)) (q (w 0x381a202c0fd01e6 0x27aa23ac43d09de 0x155c05c45719d02 0x7dc4ed80ff1316) (w 0x2e607189eb0ae2 0xc7a2b8c0e319f1 0x287a18fc57101c6 0x29c10385e10aaa))) (q (q (w 0xf74672809f07aa 0x5ec42c8305060e 0x8a406581410a1e 0x33141a48b9b1a4e) (w 0xa0c07880fb1172 0x38c4c58157024a 0xc7c08980b90ab2 0x31441b18404813f)) (q (w 0x255415e809e8173 0x27e15f809e824b 0x287c05c81f513b5 0xd204fc125013e) (w 0x262a01ac0e303ee 0xd604f803501ee 0x27c01a80f913b5 0x1a1c68f40358956)))) (q (q (q (w 0xcc2b789da813f 0x19cc50f80351392 0xd44e4803313b6 0x3fc15e898a8173) (w 0xd44e4803313b6 0xe9a01ac0b912aa 0xb6c08c40b986f6 0x63c55f412581f6)) (q (w 0x185c15082a305ba 0x25bc5358a8e82af 0xeb4667838a83eb 0x7de12a851d0a2e) (w 0xafc48184eb12b1 0x13442718ba71566 0x81e104897112be 0x7d60fa806d0721))) (q (q (w 0x1a62104c0dd0231 0x95649d85131d02 0x28f431182150599 0x1b3474042159486) (w 0x358c035895f06b6 0x14fc29c854112c2 0xb364b18e7112de 0x7d64af81f5113d)) (q (w 0x185c4b284f71d01 0x492183c9630796 0x11942aa8b5700da 0x7441cb895f1206) (w 0x4964b18e7112de 0x263a18fc7611b39 0x18f426e834514ce 0x179c1818a6112be))))) (q (q (q (q (w 0x76474089630252 0x259c2c086ab04c6 0x183c52743038b06 0x6440ee83550d4a) (w 0x346c1ec898f1a06 0x28f45218cff1602 0x1b3c2e9885310a2 0x2cda1c5c4dd0c2e)) (q (w 0xe841b685af0dd2 0x37ac68d81dd06a6 0x21dc43e8b011076 0xf8444b8cab0796) (w 0x19f46eb84091136 0x174c4ad84dd0716 0x258c09486170d9e 0xaf44ac82631d02))) (q (q (w 0x12d463189670606 0x311c68d438b83b2 0x21f460f883b06da 0x22ec65584e30796) (w 0x102444d83e1112e 0x1b3c2e9867d1bae 0x3a044b181290c2e 0x12d415e895904c6)) (q (w 0x257c1fa89610dd2 0x318c4b381d90716 0x7dc2398d7c8723 0x2b4c22e833d081e) (w 0x3220fbcd030796 0x190c0fb84d109c6 0x7741a98a4f0b5e 0x346c1ec84550322)))) (q (q (q (w 0x290c58088311bd6 0x214c428885b147a 0xfd44b086e90722 0x256c4b4838b12be) (w 0x4a430b86cf0ba6 0x7641318e8112c6 0x32663189670606 0x324094c2c912dd)) (q (w 0x14e1c080528193 0x25b42f980c912c9 0x7761b3846e8193 0x2d9a0fbc3ff1699) (w 0xc0e18d81650a4a 0x1422064c5f90191 0x24ea1b3c3af0772 0x32437d438b958a))) (q (q (w 0x29fc31040c98716 0x16a44cf438b8a42 0xcde374851f066e 0x3220cec19d0681) (w 0x4a609480c9896a 0x147c49b83091795 0x218c5208a59166e 0x72c36d86c70de2)) (q (w 0x118c4b981291276 0xd0621880c912de 0x28f452182130119 0x224444486950f52) (w 0x2b7c18d88bb1956 0x14c444d815902ee 0x237c4b2855f0232 0x7c03082b101c2)))))))) (q (q (q (q (q (q (w 0x8bc4b88cbd01ee 0x74407f89610a32 0x256c4b4834112c6 0x3244b789730db6) (w 0x81a00fc1291276 0x4c4231830314e2 0x1c04066831b12c6 0x14640d288df12e2)) (q (w 0x3fc65e80f712c2 0x3244b789730db6 0x240c00f85c3097e 0x32f200fc1291276) (w 0x240c2f58185033a 0x86200fc1cb003e 0x200200fc01f0192 0xcc21a896309ba))) (q (q (w 0x258428c806b0912 0x7c4b386dd01fe 0x23659980c912de 0xd8c4b281ed04a9) (w 0x222c57e84291c3e 0x32f446f80e115be 0x259c36e80f7094e 0x14644b88961003e)) (q (w 0x25bc046895f07ea 0x4144b240cd8192 0x155452188071b8e 0x38452f8889111a) (w 0x325c07b8cbd11be 0x259c066896d0522 0x25c43808961003e 0x2344af83f50a32)))) (q (q (q (w 0xc0a066c0c912de 0x29c446f80e709a2 0x98407b8cbd1176 0x3344b184630a3e) (w 0x14644b886c70e02 0x259c36e83f512c2 0x257c064896f003e 0xdb41c540cd811a)) (q (w 0x18c26880590742 0x237c5388363174e 0x258423180f7197a 0x25bc046895f07ea) (w 0xd1a082c9630192 0x7d418f84650536 0x4a6064896f12be 0xc244b284b90ea5))) (q (q (w 0x99c2aa833f09ee 0x5e40d38b011136 0x220c43b81590aea 0x13f46558307024a) (w 0x3244b786dd09a2 0x2e9c65e41858ab2 0x39fa0cec08d12be 0x13dc3a989650c7a)) (q (w 0x99c19f85550612 0x21fc44d81a7100e 0x5642ba81791106 0x15046558125060e) (w 0x674268846509fa 0x259c4b68291027e 0x15640668973003e 0xfd428c8971020a))))) (q (q (q (q (w 0x3244b7808d12be 0x4941668128824b 0x3244b783f50a32 0x3344b9808d12be) (w 0x25ca066c1050ab2 0x32ac2b48a5d030a 0x15ac08c84d100b2 0x32f446f80e1174e)) (q (w 0x259c481824901ee 0x25c43638961087e 0x129c066843b0a32 0xa444b6808d12be) (w 0x496064896f003e 0x2e9c1b180590741 0xdb41248cbd00b3 0x33421f8903024a))) (q (q (w 0x496046895f094e 0x3244b780610aa9 0x29740948972827f 0x1642688cab0286) (w 0x237c09f8ba70ad6 0x49407b8cbd01f6 0x1b1c4b0801f094e 0x33421d851912e2)) (q (w 0x3244b7808d12be 0xf2438e401f820a 0xe4a02cc4e10aba 0x7e064896f003e) (w 0x2892046c3b90925 0x2722064c5850bb2 0x13c1ae40cd89be 0x4962a58cda820b)))) (q (q (q (w 0x7a094c4f903b9 0x44c127413f9352 0x3bc0024143822e 0x27220cec0f5030b) (w 0x2320e8c9db0066 0x137422b41dd8a8e 0x7d6380880c83db 0x10d428f86e51bc5)) (q (w 0x1ab45b3420789ba 0x2712109c51f1bc6 0x2b6210cc04f0042 0x49e3898547024e) (w 0x38c117c4f9156d 0x3f4002424f8962 0xa466e0825581e6 0x286a14dcdf917e9))) (q (q (w 0x40c00242b18432 0x1b744e842cd8212 0x1ac46143078dbe 0x1ac2bb431f918a) (w 0x178c28543419a82 0x8be251822e86bb 0xe464e8806b1381 0xd3a1c9c5251461)) (q (w 0xe5e23485d50196 0xee626e84e31185 0xf264de81c10001 0x27321f0c55113a1) (w 0x4144e743f58a02 0x10162708eae820b 0x27aa218c4450035 0x844e644458aae)))))) (q (q (q (q (w 0xbc6178845c88af 0x121c28f86e51469 0x28f45218b5888c7 0x512232c6170d9e) (w 0x1b3c4df44738256 0x98445e44898da2 0xd1613183448927 0x1b4421a848703d9)) (q (w 0x4720f6c0210066 0x185c3678a3d1486 0x12e652283ca823b 0xe942df8327074d) (w 0x21dc5208462864f 0x1e0c19e84ce88c7 0x137436886ed0a3e 0x115e22b89bc897f))) (q (q (w 0x143214dc29b003d 0x1392231c4dd08c6 0x9cc23244e5887a 0x9ce5218617098e) (w 0x7a021c0431691 0x1e5c0c242a18542 0xf2a0c2c17101ea 0x185c5218cff1906)) (q (w 0x16c430844c789ba 0x1054585819289fb 0x442174193883e 0xfc0248326885f) (w 0x3ac065878e864f 0x5c25e40cb99d6 0x5c21744bd8036 0x13cc28184bc885f)))) (q (q (q (w 0xa3614684308a03 0x33ea20fc41f0979 0x142e1b9843194b6 0x378228cc2671071) (w 0x2e22a8c5830b8a 0x114a05cc4bd1616 0x157e21a848709ba 0x39a08dc3630235)) (q (w 0x89441045698a0e 0x13cc05a84688ad7 0x10ec0a940b58e1e 0x1fe1d9807e8adf) (w 0x1fa2b8c5c519ed 0xffc5a3407f89e6 0x2cb223ec54b08fa 0x331400f457781ba))) (q (q (w 0x11ae35d846a8b03 0x164a2c4c5e31cd5 0x7a1e8c61b07a2 0x39843a740e981d2) (w 0x55c00f459d8cae 0x36e06d801e82af 0x16a6207861d0fd1 0x2a5a143c287003d)) (w 0x16644a845ab9896 0x11bc065878f0df6 0x2d522ccc4690d86 0x26ac70309aa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,572010483016966175),(2,131951194325124),(3,35394955179117357827672437754220576856),(4,12987016787982040104977),(7,127008962437301),(8,119860593524869),(10,1139534965237276850),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1474612),(16,16979255381),(18,1376296),(19,6235476935654773530676),(20,8560104494653659848837),(22,8302007727797671534740),(23,309519165702405850142901272593),(25,138546787311701),(26,16912916604),(29,8412471989218493407262),(33,8560329705974465691783),(35,77078356138427325426868386),(39,139102516093015),(40,1843241),(41,8560329700476370165895),(44,7708187196958725059795520710180941),(47,7969952820925654245509),(50,5172608729671458909241187981582493),(52,123709353918621),(53,123703179010133),(56,1031441976707588258),(58,386578382959305066761281567924922548912145),(59,1376311),(63,9445872508401713111253),(64,981897979001675909),(69,1139529467276009619),(70,9445881515601102094555),(71,1148557008301678808),(73,1080990369707925609),(74,4422080338314117699579800034803847),(75,136351656640565),(77,2109625644049796111800782263992327),(78,12819169447),(79,72846340961487382174638257),(80,547233272554991255436640575520),(82,515045321926098099812703469702),(86,1116993323573215352),(87,76775645027646455489609894),(88,10671390774),(90,5131999341297973902823682334802054),(91,846764701413171340),(92,594281344856536917092724703367),(93,59244043621148172366184581),(94,9335083949869669720237),(96,2535595865248236584062326535585824),(97,287236245253572983264370827300),(100,1085494519158710445),(101,990910679572979845),(102,9298113844446847803421),(105,1080963426908545158),(106,1153061709319733421),(108,132505782591621),(109,10537312308),(114,1008893187614048289),(115,990910679572783237),(116,117108525670452),(118,1148555357825917087),(128,8707894651364685815941),(130,1139536064412590180),(131,9371981942711529709673),(135,67),(141,574473699433001616000639090821),(142,126035128889807458127282244),(144,38387564200851427920691238),(145,77075699505508196780597405),(146,9408956492909435781240),(147,631415919036265032420110344324),(148,8302007727800557142149),(149,995397782834733202),(151,1376309),(152,38388007003766293057224735),(153,2576165636216287407283723330846807),(156,118761551708293),(157,77380661420840224095264902),(158,1040435979809628329),(159,1148555904158957620),(161,117110136184965),(163,544759509646406076895413289100),(164,77380587593326032837787810),(169,123709488251087),(171,3610635377484837824569632715669556),(173,1022608294668062850242652602455),(175,13872496543863264813144),(177,299616552525263439123412410385),(190,118211795656837),(191,1121513419298078901),(192,1144052860529279200),(193,1117018613951668344),(194,1080982669972725905),(196,1044962121573073063),(197,163),(201,8302016733900568805522),(203,10773132750418941878276),(204,124826276857169123924820030),(206,16107430020),(211,3547457),(212,9408681751339047633058),(215,851279296895164548),(216,1026915284316102788),(217,136347495350302),(222,70126184012817574910804037),(224,8486529217774857560160),(231,9335178530960543686844),(232,138552828133500),(233,72846562344937014544482485),(234,1035923583082487942),(235,8486529181490973843486),(237,309521583664725558138837106708),(238,9445881515601102069975),(239,8892344050210917433480),(242,136903426236500),(243,139654620708927),(246,1531277205459083284),(250,314474553264303625318252920892),(251,5192920853160968408155732638793927),(252,8892380099902751432838),(253,1769972931565568044),(255,1335398),(257,1720444884563640379),(258,34897321296803696484846055595743661010020081106975),(259,38388006895680451890552864),(260,972894628239089800),(261,1139543212379906212),(262,102266259734690),(263,815244451823886469),(264,911231467998003576728762228781),(265,314472436869247951234753085472),(266,8458079279276121550873565743300653),(268,1139542655241158743),(269,126037785274990669888921660),(270,16644489257),(272,105016045478050),(273,38388006967746293205024816),(276,125355601207437),(278,1148541614467727558),(279,123709353992340),(282,130857387729111),(283,59487334326891673942961324787898310754),(284,63473212974270073294717581424648011837),(285,9372026984762030350542),(287,139652339015799),(288,1044958822568345736),(289,7181353014),(292,116009349562505),(293,139100368961693),(295,123709353992373),(296,9408979025199076122786),(298,16107888772),(299,1035953270835585129),(301,9445881502405955821775),(302,815247201072857245),(304,37783433390982036238041117),(313,8458299659200478544801664596746300),(315,136905372737751),(316,990910679572996148),(317,1013431976379195590),(318,140204713124055),(319,1022576255735541137062188507191),(320,16175145185),(323,12013690932),(324,132506655170765),(325,3189150858733464753756798055739965689267740701),(326,1017926779175133331),(328,1080982672254607520),(329,7969952820925654171781),(330,16710836277),(331,309519165776233357734404456468),(332,139649050722388),(333,65289927318511755197464628),(334,240188176162233725025578639389),(336,103366039601204),(341,9335169515514951745656),(342,8560302678878405034120),(343,77380144848943670346965168),(344,1080932088410931287),(348,136351656091689),(349,1085494519159070935),(357,16712081624),(358,131955825238148),(359,118757994430599),(361,37782510954693660795731988),(362,948327659004351385512732008535),(363,1139547059529613432),(364,1819512527667970077),(365,959380530956247174),(367,69823435805848090476331140),(370,4237311747681713644864211030480935110752698406),(371,1148557009375387855),(372,626472923849597165360798687413),(376,15089999660526044921902),(381,20771378191898561837429411250211946516),(385,38387896309796549945917471),(386,138551150108828),(387,126458199482487),(389,9445881522749269713084),(392,1008928926440464542),(398,8892375597403105501320),(399,8301998720048258031644),(401,136354475016245),(402,8892303529912321777800),(403,8560329701576419098759),(407,106389051208812818512216095),(408,140204444491992),(410,13245334270803194994789),(411,2576175536411686719970773903777824),(416,68010121097625910757654649),(417,8560329700476303057032),(418,13577366650333441073193),(419,77078319244940828349309135),(420,117110136520868),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,13577312604388730871825),(430,132506654629974),(431,972890232742617221),(435,1135030266232471759),(436,9335034403677772824780),(437,1026937276964839556),(441,14093884498193834369118),(442,1139531116745236676),(443,981902929958592674),(449,8523409190731657134287),(450,1035945575865442438),(451,1121528813736173783),(452,66498779337645340180627590),(453,3579082729849721765919),(454,1148550411634614491),(455,1044962121573073041),(456,8486515701484524347494),(457,115457101809206639527968799),(458,995412629462950021),(459,544758907138954728584453980294),(461,139102516584605),(462,1044952225498579079),(469,71939609662750368669941926),(470,15053020595190753755202),(472,923326993851793540),(474,933444573054567718107344601165),(475,932334193106534532),(476,954848891298914397),(477,262460819745340580137078677510),(478,986377388634980484),(479,1819524075560099884),(480,77380661380303427321823394),(481,136903760986196),(482,123157517115488),(483,105015575683230),(484,69521647352061661985636439),(485,1711436585126035516),(487,1148557008301646014),(488,7464808182514804135206361469042733),(489,140200551833772),(492,14020088505353087230043),(494,623989487615682896509439017108),(495,20771581045703950444968155034079952928),(496,1139537163924217958),(500,13577312604388730724400),(501,972894631259168916),(502,1010196854899879905402200621122),(503,1031448573777354916),(504,127004935749767),(505,633901471333153050184327495877),(506,1139533865389334624),(513,1139528367697477686),(514,2576175538225075449395465035399212),(515,1139536064413335652),(521,101553901355195060925857825),(527,1080987620258488526),(528,12282003542),(535,981900731069595794),(536,14130777986341253455932),(540,1044952225498562705),(544,1153054011127603376),(546,138555176222816),(547,981902380739747986),(550,125908847075538),(554,108203030288100962368938063),(555,1139533865390080096),(556,111225344864159682825822285),(558,1842030525603495980),(559,38387564200851427920633894),(561,38388006967745193425166421),(562,126035128889807458127020068),(565,1130522268021588116),(566,1711436585126027349),(569,4482878044082744748514611005898892),(570,123709756711093),(571,125908847075476),(574,77380661434343326463181007),(575,815249397478228029),(580,125358553669749),(585,3691784822940294446786204498853942),(588,139104932864215),(592,572010482547023901),(594,139104932864213),(599,572025878662783007),(603,1148557009375371469),(604,1589839395187032124),(605,631425288912419899384035377314),(606,131956026753228),(607,4686035998007800537143),(608,7637744759774295195784),(609,9408979020803647176866),(610,515044718053547153251739172996),(611,8458212983751835395169163397570645),(612,1121528813736173784),(613,125356540371044),(614,127008694296791),(615,37783285731459403904360480),(617,108203030288100962167349295),(618,309520072249205631669158510624),(619,114852565098911131306205244),(621,38387564200851427920756767),(626,986407079945412756),(627,136903425572948),(629,66498890031611783951843460),(630,116560514547796),(635,125908377272489),(638,8560302679978654875781),(640,1139542661952872654),(645,38388006967746293205286972),(646,14020097521898996146268),(647,1135030266232430748),(648,1017935026518900883),(649,13872496543862459400233),(652,96718751551104801592041489),(653,106389051204313617334009887),(657,616566985794377865346520776836),(659,2576128491667288936085707345477676),(660,968354193227153529),(663,314474553264290111771061764137),(666,631407152995754114171500994708),(667,1040457423171911813),(669,1153061709319626942),(670,1148557009174143191),(673,127008962699430),(674,7261909810680282510471119617310798),(678,9408852906269715611783),(679,1711471770639106140),(680,37783101291044113199169589),(681,14362288214),(682,1376377),(683,138555177050236),(685,100062001020969),(687,102763306875732796166021188),(690,117110606307506),(692,1139529467276009605),(693,8560320682279919001733),(694,125909182669013),(695,123709488275663),(696,13134644792563942072388),(697,38388006967746293205008432),(699,118761551667357),(701,1013431426489106595),(703,968354193227153462),(704,103366039478324),(707,15436906723),(708,1085498367583903910),(709,968354193227153461),(711,555399311138960866491448108291436992266271),(712,9408979012556504359093),(714,132506520756388),(715,12986944727638753320991),(716,75263749811297727976636564),(717,3671482606295977325805707260035160),(718,77380661420846272885686447),(724,2535588436701306498060306243616800),(725,170160791926406762045179126039183645704224),(731,9408956494009484279928),(746,990910679572979859),(756,1139534415213011125),(767,139104932995287),(770,124826276857169123925016614),(772,111225344855152483302187025),(773,136350113235064),(774,108203399286036679835312166),(776,1044953874766020741),(777,1148554808673665120),(780,77077913376038260135559344),(783,2576175539736011340464121482543136),(784,12986944727638820446239),(786,65289853517990023437983796),(792,314474553079768622890031177759),(793,132506654990502),(795,172884213875458018691234231915361341915180),(796,1135039063399170220),(800,4686036006804967432262),(805,77077581330114941900079266),(806,34156139369260889183813649),(812,77380144848956864553672879),(815,109412279795844),(825,16711868585),(826,314470925933343354736590716945),(831,1148522919883980959),(837,140204444623063),(842,314474553264204520835401515040),(845,122060220833990),(857,14093884491596093440031),(858,1035927981732978822),(859,8781695141205641715878),(875,29319845722928921511911455),(898,8412724196295184293984),(930,1008926177124515936),(943,1491011),(949,2535563671855448907461402672087084),(956,1751958533056086060),(958,136350113136693),(960,136347495342110),(961,314474553190431071833931874359),(963,103366375415972),(964,99515802632276),(967,116010624778388),(969,9998612718994336612418),(971,972877036052947077),(974,111225344864159682556985361),(976,3547421),(977,11275280437),(979,981897982155915292),(980,3547423),(982,136351723749406),(988,12987070831177568550941),(994,1711436585663037499),(995,14942340130748496445506),(1001,9482639885313399488648),(1002,990912328840544404),(1003,126035018123768025208995866),(1004,8892375605650314879142),(1010,15975389308679251820561),(1011,3252551),(1012,2535588435190149223542019976560672),(1016,3318097),(1019,14610298737421724516418),(1021,1026900988382969956),(1022,954843394345042004),(1023,70126110225840180560953415),(1024,35666890761361410375696415),(1025,1134987379439861884),(1027,3481969),(1028,3449173),(1038,1143994578694602878),(1041,1139538264443338957),(1042,881448370989392170525762625604),(1043,963850593599782998),(1048,3514721),(1053,3449189),(1056,38388006967746293205008422),(1058,3449191),(1059,132506655146191),(1060,2576175540340474259280834415018016),(1062,1035908187637710950),(1067,3023201),(1068,9298019300196190748820),(1071,1008886589873487968),(1075,2535600813381616266739538607964192),(1076,5030428807030156902245804433662034),(1080,657604719426961424),(1082,37783101318059662709923844),(1090,13208413748962578186278),(1091,9335065928322052685958),(1109,123157584019486),(1114,1148557009375518910),(1115,36574286156395327020261458),(1116,125906363785349),(1132,933445177517486532621052477519),(1138,4686035993059998187551),(1145,123151745204254),(1151,139650191573113),(1157,1117012568181407864),(1167,9445881516150992003248),(1170,1085495068646211720),(1171,108314177585284),(1172,131948911968286),(1177,106389641527145573804253216),(1183,125359158239381),(1184,136351723847800),(1191,1148550411634393254),(1195,14093884498193834369086),(1198,1711436585126035509),(1205,123705862897680),(1210,2040049),(1211,77380144857964065217847501),(1225,314474552895283167754157989920),(1228,77380587633869427754893516),(1230,633901773527669425848832401556),(1231,2576175540340953888138649257287712),(1232,2576175538829464527169595507990557),(1234,4685909892270431797279),(1237,2040037),(1241,86871083065377),(1243,8265145769249180598430),(1244,125358553636981),(1258,12752183459),(1272,126035128817741066922393660),(1284,77380661434346622716108958),(1290,139650191573033),(1299,8265105215405815439414),(1300,8855473083358559150134),(1301,1008923978503233625),(1302,626473226892776360600414953525),(1304,14093884498194169839678),(1308,139100368904339),(1309,14020097521899197399100),(1310,3416421),(1312,3383639),(1313,3416445),(1316,1071984270166614182),(1317,5940558737149315285022),(1320,1130524467246309524),(1321,77078245444448234050519202),(1324,3383679),(1325,3137917),(1326,38388006981251043833643039),(1329,13245334269153927553118),(1330,1130522268021465221),(1332,108203214782563847118823494),(1334,14563606612),(1335,14563606624),(1337,14130750960895399886936),(1338,990910679573217461),(1339,117111210303650),(1342,123157516910633),(1346,1148557009375502556),(1347,1148557009912398040),(1349,14563410004),(1350,16712081621),(1351,140204444623064),(1352,3416405),(1354,1062975421309026473),(1355,2393564522011669832017055712854048),(1358,14130642861308592652320),(1362,119309226115126),(1363,1720444885033271351),(1364,314470925933343354736590848032),(1367,16711983320),(1368,139104932995285),(1369,81919253839900),(1377,819737051435286580),(1379,1116974629257904180),(1382,4686035992510107738141),(1384,1080945831702069300),(1385,262470492037476332793191841836),(1387,117110606307475),(1388,968383332164452484),(1391,1720444885033213983),(1394,1044953874564694152),(1396,1116972980930379896),(1397,14563606614),(1400,972894631258988691),(1402,1148522920622260386),(1403,3514709),(1408,3383655),(1413,123709689569415),(1416,851279847053607069),(1417,107603142224867673034735652),(1420,1148544910854865071),(1421,711649014467035166),(1422,703187724824897537175839735820),(1424,15369674899),(1428,66498890031610684440100996),(1430,972894631258988692),(1431,963849490866249769),(1437,106390084249006641569767455),(1440,16712007893),(1448,38388007003775639510253630),(1449,1139514621721690274),(1453,100617461989524),(1461,1126024165750956215),(1467,8855464076159572877366),(1468,9445818464106941382829),(1470,77380661294708645384437919),(1471,1148555905367113890),(1473,14020088513050675388461),(1480,309519165702405850142901403680),(1483,136354877857879),(1484,103366375415941),(1485,99517749108884),(1489,1148548761561579679),(1490,1153061709319880894),(1491,14765695109),(1492,6715317457704702353462),(1502,1126024165952250003),(1503,1148548761762881695),(1507,117659959361622),(1508,2040040),(1510,117659019165749),(1511,16712007895),(1512,7674566190327676371077),(1518,53199193175658590463164552),(1519,17181909205),(1523,11806425148020893155345),(1527,314474553079800153585719427120),(1528,14093884498192760496183),(1529,16712007905),(1532,113260906135695),(1533,140204444491991),(1534,1153060604975915181),(1535,14093884496544566927454),(1537,2150128559605231334346751075393563),(1538,314470926191642825358326612016),(1541,3121509),(1546,314474552157359355011298205716),(1547,132506520920197),(1549,106389936675054052161806368),(1555,14093884498194169970750),(1556,972877037261029509),(1558,16712081633),(1563,8486358058452854907048),(1564,118757994504325),(1567,1040432131183337631),(1575,138552693170293),(1576,118211795779765),(1581,38388006850629059836379167),(1582,972894631594852533),(1584,124807187701924),(1585,2040039),(1586,124806717800596),(1587,14093884496544566927422),(1589,117659959279749),(1591,136351723749462),(1593,1148555358832672879),(1596,1148538315999994054),(1598,314470925933343354736590790688),(1599,314470925933311828438882189343),(1602,1135007172124975158),(1604,1135033560404377661),(1605,1153061709118423103),(1607,7859128224801036189853),(1608,963869838073380998),(1609,14093884498192089202719),(1610,14093884496545103724606),(1612,139650191056927),(1613,8560262128336930668676),(1615,824258248953725061),(1617,8855464076159304409142),(1622,138553766912117),(1623,13208440776058035019846),(1631,9408924972110828724393),(1635,564567155771003225575670390932),(1640,1139540462862303411),(1642,1117018059497611305),(1643,1080994217999442092),(1647,118757994422408),(1648,999917878962176135),(1649,7969930302377627287687),(1650,8486358058452854882472),(1652,1148536666665402575),(1658,70126110225840184721842312),(1661,14020097521898996146236),(1664,120960709206197),(1668,127008492937429),(1672,1148557009375445182),(1673,1139542110049312935),(1675,59490092511740755843565005894603890720),(1680,8892375587506359509128),(1681,99517749108869),(1683,108312969494662),(1685,631425591586668718407550746814),(1687,9408924972660920205478),(1688,14093884494345342009403),(1689,623989487689483388551901184148),(1699,139104932995241),(1701,8560329700476840444040),(1702,8892371093803612373128),(1703,1117025213370474616),(1705,9445872508951535780027),(1712,77380661366798129219485894),(1715,85765531090972),(1718,138000857333908),(1719,9297978721614351212598),(1724,7859209291242790887558),(1725,13614134027244725207072),(1726,2292179711696774801765023678332960),(1729,70126110225840184721735812),(1731,8560293671679284527240),(1741,14093884498194169970782),(1744,123615801299341883471872004),(1749,140204713124056),(1753,1148550411634622662),(1755,17181909207),(1756,139100503318685),(1757,117112082825364),(1758,12987052816779059044381),(1760,118759403815045),(1766,17181909233),(1770,17114800369),(1771,111225344855152483302244369),(1777,292183169190877665041144496160),(1778,1144031963700273247),(1780,139104932995288),(1781,107598678099293235598630948),(1782,14093884491596093440062),(1783,14093884491596093464607),(1785,9445818456959444770976),(1786,990910679573217413),(1788,887312492832915590),(1791,2097401),(1795,1013430876733325493),(1797,1148545463832297679),(1799,9445881521099398504670),(1800,136353804632183),(1803,9445881516150522241214),(1805,8449581677640984625285),(1808,9372081033455855206613),(1811,972894631594926228),(1812,9408879927867479834831),(1817,972894628238917765),(1818,119311306784854),(1826,9335137996365948010660),(1827,77077839584536372819968158),(1829,16711852201),(1830,2039977),(1832,1157564206750924981),(1833,139102651064525),(1834,1139529467276443805),(1835,1153060607593439420),(1836,9482747966750479745108),(1837,16712015912),(1838,125908847075509),(1841,2039848),(1847,16711950376),(1848,2040033),(1849,8486529194685113376822),(1851,8560329700476370673800),(1852,2393564521407059343750802237030431),(1854,106389641527145573938094097),(1856,1843368),(1858,70126147096801536703266948),(1859,8892375602351109079176),(1861,1135026966690889852),(1863,9408924972108949561510),(1866,117110270763172),(1867,126458200178887),(1875,1441256888145936416),(1877,106390084249006641502658592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753261 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a22d6cb99003d 0x3a2a094c4a701c2 0x7a2d7c7a705e6 0x66c00f42fd85fa) (w 0xa7e14f801e8337 0x7a151c2a3003d 0xa9400f40e381c6 0xa9e153801e854b)) (q (w 0x7a067c0cf003d 0x37c00f40d781ae 0x3ae075801e81bf 0x7a0d0c1a1003d) (w 0xa1400f42838506 0xbde17b801e850b 0x7a17cc2f9003d 0x6b400f41a38346))) (q (q (w 0x16c6532801e835b 0x7a180c301003d 0x29d400f42ff85fe 0x16ee3c3801e8b67) (w 0x7a2decb11003d 0x317400f45c196b6 0x176e628801e8baf 0x7a2efcbfd003d)) (q (w 0x216400f45e19736 0x180e5a9801e8bcf 0x7a307cc29003d 0x319400f461b98c2) (w 0x188e64f801e8c3b 0x7a314cb29003d 0x344c00f462f9922 0x1916647801e8c77)))) (q (q (q (w 0x7a328ccc7003d 0x397400f46559b82 0x198e728801e8cc3 0x7a332cdf9003d) (w 0x17a400f46679c0e 0x19a63c4801e8bd3 0x7a014c029003d 0xd2400f4007800e)) (q (w 0x19be691801e8693 0x7a340c28f1d09 0x340400f417d82fa 0xe261c4801e8d07) (w 0x7a342c797003d 0x22e400f46879af2 0x1a4e6dc801e8d1b 0x7a2cdc59b003d))) (q (q (w 0x48c00f46979412 0x14d629a801e8247 0x7a12ec25d003d 0xe6c00f424b8496) (w 0x1a6651c801e8737 0x7a0c1c183003d 0x4f400f4047808e 0x406080801e827b)) (q (w 0x7a0a4c149003d 0x11fc00f420f841e 0x946128801e88ff 0x7a291c28f0a45) (w 0x175400f45658aca 0x5fe0bf801e8bab 0x7a0d7c28f035d 0xba400f428f95ae))))) (q (q (q (q (w 0x16462c8801e85d3 0x7a05dc0bb003d 0x2f400f40d381a6 0x3e007801e817b) (w 0x7a23ac475003d 0xd400f41d383a6 0x1a7e6b6801e806b 0x7a353c78f003d)) (q (w 0xa4400f46a99d2a 0x50e0a1801e8523 0x7a1cbc397003d 0x32400f424f849e) (w 0x6160c2801e8193 0x7a263c4c7003d 0x166400f40cb8196 0x139e27389c6803f))) (q (q (w 0x76a29bc5850a6d 0x29cc6cd41db89d2 0x8447345998db6 0xa1436246af809e) (w 0x105420f46b18e2a 0x2b4c1aa811c882b 0x185c521846d0ed6 0x107e29a813c823b)) (q (w 0xa92236c4971a95 0x23217bc28505ee 0x15f46f98415099a 0x129c016408d8a7e) (w 0x15f6352860c805b 0xbc2302c51f0c09 0x2743aa42f185c6 0x382c32d85eb0756)))) (q (q (q (w 0xdf424186bf0d76 0xeae27085a8813b 0x16a617986d10e41 0x183621d849119d1) (w 0x1afc07081af0b45 0x9820d7c46708de 0x27da351c6a30d5a 0x3f41a544cb8996)) (q (w 0x2e9c068818b08ce 0x125c234843b092e 0x15bc00d44678876 0x1a9623384f909de) (w 0x13bc21d81530979 0xe7a356c46709f2 0x441a6834b0502 0x10a42b780170af6))) (q (q (w 0x13bc27c86a50d5a 0xdda140c49708ce 0x1d321cfc4f109fe 0xca233c7130a8e) (w 0x8ec11a40338042 0x15ee0bc86848adf 0x52a18fc31f11a5 0x10c44ab447388e6)) (q (w 0x1a9673889d88863 0x3012356ce4d13b1 0x173431f841104ca 0x1ab415e89448d73) (w 0x27645758de88d9b 0x2f342d684208da7 0x149418d8c7d05ba 0x318c4e886ad128a)))))) (q (q (q (q (q (w 0x275c35289cd13b2 0x1b344bd86d30de7 0x2f3412846d382b2 0x277448a807712f6) (w 0x276c36986ad13b2 0x1bd63568bcc8da7 0x1dc4bd868d0841 0xa0c5e340778d5a)) (q (w 0x1dc4e786cf02ae 0x38d4071801f09a2 0x27643568c6313a2 0xa0c0868156803f) (w 0x318c4e886cd12f6 0x7c4dd84dd0da2 0x273436989d90dea 0x26ac4ec401f8d4a))) (q (q (w 0x1be200fc01f139e 0x7c4eb875d022a 0x2cec1e1401f93b2 0x29c5974077890a) (w 0x22416e82290d2a 0x44c0a885ad0b82 0x1a3c3488421021a 0x1dc37c86fb0bda)) (q (w 0x224444787a91062 0x1ab44a2831b1462 0x1b8c0a68de502b2 0x7c4ee8c6313a2) (w 0x1bd436986a5139a 0x27740ac86f313b2 0x7e3568bc7003e 0x23a436680f712f5)))) (q (q (q (w 0x10845e3401f803e 0x7c3568aeb0caa 0x36c150401f8dea 0x1cbc31c40778602) (w 0xf0e2a9801e8227 0x4622f6c2870541 0x55408c468f81b6 0x8c401c469198d6)) (q (w 0x1a420d5c1ab0b46 0x4ba118c75514a6 0x44c15244f789ee 0x6ac27b81ad0202) (w 0xdec16d834d08ee 0xe8435f86c3075e 0x92425583a90bde 0x3a5c1b08b210316))) (q (q (w 0xe841d485dd0876 0x62c12484ab06c2 0xf5c31c41019642 0x393454a819f1a9e) (w 0x10f435f836107de 0x42089c12f0202 0x1e8c089419f87ee 0xf5c1fb842e8227)) (q (w 0xd842fb8a95074a 0x92421e86bf0956 0x6b60808b210316 0xe943408823033d) (w 0x6bc0e7419f8d7e 0x1aec217850107ae 0x6bc39b41cf887a 0xd3c07d82b8835f))))) (q (q (q (q (w 0x147c6bd867a854b 0x8c451042db8c7e 0x99415281ab05b6 0x280c45788d302d2) (w 0x7c4a989e91432 0x134435f843b058a 0x1aec0d7850708c2 0x5a413282da8357)) (q (w 0x286450188af11a6 0x6be00f895313d2 0x262407b8def11ed 0x6e652c86050372) (w 0x6e45108a530571 0x22bc132867d10a2 0x254c4f48a191406 0x185431a87a3003e))) (q (q (w 0xfec20c83f90356 0x17cc2f785dd039e 0xd84089819f0b86 0x92421d86bb0956) (w 0x62c08081930812 0x44e0d68b21087a 0x6bc5108a530439 0x254c26880bd0a0e)) (q (w 0x1d3416d8a20817b 0x102405e877302da 0x280c4f4801f09a2 0x254c50c88af04ca) (w 0xe942e185dd0aaa 0xfec20c83f707f2 0xf544d5842f082e 0x64c0d681130cc2)))) (q (q (q (w 0x10f421d82490202 0xd840c586bb0d7e 0x12f205ec4ab1642 0x15b427c8b0b19c6) (w 0x1402b844d06c2 0x12ac05e81391642 0x17dc02583a48203 0x4e4590800500ae)) (q (w 0x12e1b080bd0956 0x2f4255812f0bad 0x148a025c04b06c2 0x2ba41a883a500da) (w 0x175c590818b069a 0x12ac05e813906c2 0x4ba089c04b0bde 0x15c1d2837f00e2))) (q (q (w 0x2f42f785d70226 0x12c0c583610956 0x2f416285d68097 0x12e02583610956) (w 0x1c621f843d085d 0x180a05ec0590471 0x385a089c72d0cb2 0x2a74359412f8ec2)) (q (w 0x67e20a85788327 0x16a201ec03d0775 0x1fb42a241ab89d2 0x34c439f81fb0d56) (w 0x2b3401941ad8dc6 0x6e625f8032835f 0x96412f82e30239 0x142c22a811d9112))))))) (q (q (q (q (q (q (w 0xcd431f8d9b17de 0x73e01986170dd2 0x14fc3ad808f033d 0xafc4ec408f892e) (w 0x7ee3ad899c833f 0x32ba118c4a5080d 0x335c39a423994c6 0x296c56f42658e66)) (q (w 0xc6429342a599f6 0x255c1b983b50406 0x2e0c4318a590c7e 0xae638088651486) (w 0x2c0452c857d18cd 0x1c0c26b42e38c7e 0xd862688a5c866b 0x23521b9cd6f12f1))) (q (q (w 0x25e2066c3b9019a 0x844ee43b59752 0x5a42b343b99396 0x1ac4bd41698822) (w 0x8b21ddc97d12f2 0x1bbc00f422d86fa 0xfbe6a3802487af 0xe821fcc55313b1)) (q (w 0x7cc012440781b2 0x113636082a0885f 0xa8a0d1c1a30049 0x12230c0cf050e) (w 0x17b216fc2df06ba 0x1a14457435d819e 0x3cc07e8ae888ef 0x3160628da0897f)))) (q (q (q (w 0xa8226bc55f0065 0xac00244f78d7a 0xf2a27cc2cf0232 0x19540ce45239816) (w 0x15602a8024833b 0xb225cc4b90ac5 0x138c1e5402d81ba 0x7bc012452785ea)) (q (w 0x11c407982de83df 0xd3419242df893e 0xdda192c0050696 0xdfc21d8e53016a) (w 0x14fe63189d0816b 0x275415a81c30b79 0x3dc47745558506 0x1e402d80a28abf))) (q (q (w 0x3ec07882471636 0x2bd42aa8c37056a 0x36c15085e10b7a 0xaa407b8d67112a) (w 0x5940b6818b0506 0x11ca051c15902d6 0x80417e807d016e 0x9c07f88c480fb)) (q (w 0x23a2100c8c3119a 0x23c4473802701fe 0x9742e1820102ba 0x9bc0cd81f30692) (w 0x9e033828303fa 0x7ce459820f1635 0xedc13a8bf903bd 0x77e033800510be))))) (q (q (q (q (w 0x77c100c0df0c45 0x9c57a82b501e2 0x3dc051818b0506 0x58458d402781f6) (w 0x3dc10080f110e2 0x23da013c02701f6 0x77e47488e700d6 0x1724473800111ed)) (q (w 0x1a1447684a70966 0x3c44748b1b0d1a 0x157c44a80ff01f6 0x5640b3815d11d6) (w 0x9c01280f70146 0x3dc74088ea8403 0x91e23b8ae8841f 0x74493806909d9))) (q (q (w 0x2282034c0f101f6 0x46403486850286 0x1a1441342fd9566 0x91c17e806b1146) (w 0x3c407d80ff0662 0xcc60138e8085fb 0x30dc15a8bdd19c9 0x1e403e805b15ea)) (q (w 0x231c452885f01b6 0xa0c07d80f10662 0x83c0b080f70316 0x56405180270402) (w 0xca409e8e80804f 0xa43114079804e 0x3a3c2f2818d0cbe 0xfc2014c1cb197e)))) (q (q (q (w 0x14d457a80d30336 0x3a0409e80290316 0x8a41534029804e 0xa0c58c85bd016e) (w 0x64059841f001e 0x6601381590052 0x58418f84a705f9 0x9c631815902ba)) (q (w 0x129c34240298032 0x59c035889511ce 0x359c47b88e91636 0x7fc014407d82b2) (w 0x6407d80f100fa 0x9c2d38c630552 0x4aa00cc0ff00f2 0x26dc0a28d2b0642))) (q (q (w 0x13dc32883670452 0x107c2de864504ba 0x3c434980db1632 0x56414180f703fe) (w 0x9c00785a718c6 0x22ca013c01901fe 0x231a014c16b02ca 0x3dc01488f302ba)) (q (w 0x6601380190552 0x33c00e815d1635 0x1ac474402781be 0x5740ef402991ce) (w 0x129c259849b063e 0x59c02d889480f3 0x224a03ec8b31636 0x5740b0801d00b6)))))) (q (q (q (q (q (w 0xb3c08c80f100fa 0x3ec013401d82b2 0x228200ec079003a 0x9e45188af00d6) (w 0x7203cc2f31829 0x584123401d81ee 0x1203ec15911ee 0x28e1418c2d0c1e)) (q (w 0x1a6210806b00d1 0x50c01381610051 0x28c03e806900b6 0x3fc07d80f1022e) (w 0x74096818b02b2 0x12c408c402781ee 0x7406d8159004e 0x239421a89bc803b))) (q (q (w 0x27b43498445095a 0x5740b288c713d2 0x9e242801d0032 0x3dc01384b511ed) (w 0x2c6a013c0ff003e 0x392014c85f02ca 0x2d4401a405b9366 0xfd4298831b0e0a)) (q (w 0x5944f689cd0c46 0x1a3406f80ff0032 0x16c3428027090a 0x3dc07d80f10052) (w 0x1a034c159003a 0x239c21986a91a4e 0xd401d8001116e 0x379435786c903e6)))) (q (q (q (w 0x23ac47488ed02d6 0x1214013806911f6 0xa4346805b0d0a 0x3fc07b80fb01e2) (w 0x7400c81590506 0x66386830a800f 0x764bd804f0805 0x9e2a3854b0979)) (q (w 0xa6036849f0649 0x942ff82c115d1 0x62c1a5403b800a 0x1a6339802480b7) (w 0x242a03ece4b0049 0x162c413804f1562 0xec41de83b7000a 0x2ba2051c8030316))) (q (q (w 0x176c0bf8827009e 0xd3c401805b0146 0xec2bf40a38316 0xef405183690052) (w 0x200c0c583b70762 0xee2fe80248053 0x1152051c4290829 0x152c04e40b38b8a)) (q (w 0x2de2558138813b 0xcd2046c4970119 0x3aac01940d38da2 0x11e025804681cb) (w 0xca08bc6e30a5d 0x127c148412b85a6 0x4e60c38396825b 0x166209ec4630065))))) (q (q (q (q (w 0x318c69541458d8e 0x61e63181e682ff 0xca0c6c2ed08fd 0x1b2410a41318262) (w 0x26e0df809a83bf 0xcda0b0c1610a31 0x152403241e7890e 0x7ce103803280cb)) (q (w 0x44a0ffc6e50425 0x172c09941138e5e 0x55e36781568267 0x92100c5fb0049) (w 0x9c4012420784de 0x66e0cd8024841f 0x92109c5f50049 0x17dc01242158be2))) (q (q (w 0x91e2f280248453 0x92137c5eb0049 0x784012427184ea 0x9ae135802483c3) (w 0x92134c2690049 0x1b4012406780ce 0x186030802480db 0x9202ec05d0049)) (q (w 0x70c01241a18342 0x7160e280248387 0x920e3c1c70049 0x72c01241cd839a) (w 0x6960d280248397 0x920f1c1e30049 0x7ac01241c98392 0x7a60f4802483d7)))) (q (q (q (w 0x752012c1f10049 0x7640d841d583b2 0x7660ec86008363 0x2cea0f8c6e30571) (w 0x68c2d042758a2a 0x127c03683a48523 0xec0338d208573 0x16c01d82b88583)) (q (w 0xe92169c34d000a 0x1bda17ec06d0076 0x9d458d430b8402 0x127c07c84831062) (w 0x4378882710da 0x1b741a780290d8e 0xd441a68db3109a 0x1fea13ac48d000a))) (q (q (w 0x170c2e385cf0522 0x36cc426805b04ea 0xb140028351069a 0x175c16382fc84eb) (w 0x1413a87fd0956 0x9d61a6834f00b6 0x36ea17ec2830ac9 0xb14071818b069e)) (q (w 0xc0c525432580b6 0x207411f814b0e02 0xb4c16082750106 0x16bc06d82a70336) (w 0xd3402d800505ba 0xef41d88509076e 0x1234014871b0316 0x20e19287fd10be)))))))) (q (q (q (q (q (q (q (w 0x2074413816d0c3d 0xb0413a82d310e2 0xa4363805b000a 0x1ff4246818b069a) (w 0x854148405b864a 0x217c041805a8297 0x16c169834080b7 0xedc1de83b1064a)) (q (w 0x14a41a0405b8316 0x1ff402d84dd10be 0xef41d88029064a 0xb14164818b076e) (w 0xa425a8ae88053 0x20e179878280b7 0x16c01486fb15d1 0x140148ae90bf2))) (q (q (w 0x62c1a685b88053 0x20741a880050c9e 0x92002c005048e 0x1b40f7405b80da) (w 0x8fe214846c82db 0x1ec103805d0155 0x283463189fc80bb 0x83c135820c8157)) (q (w 0xa46205832e84eb 0x2e00584ab0235 0x46e036803b074d 0x337c160c0fb0051) (w 0x56e0e5815a85a7 0xc9616980550051 0xa2194c4ef0979 0x8ec1fd80430c22)))) (q (q (q (w 0xdf411a85dd0b0a 0x39e1ca80e68087 0x3a459684e50e89 0x31e427a8126846b) (w 0x8d2093c60d01ce 0x3c40144235858a 0xa2197c0fb0477 0x18a2198c0f501de)) (q (w 0xdec1b186650282 0xec08d83a90232 0xcd620b80dd00da 0x6c409c81410c1d) (w 0xbf4141822701f6 0xcd415f897d0d52 0x8d406e804b1232 0x13e2113c485058a))) (q (q (w 0x3ec07881390282 0xf1406e86a905fa 0x4e624282c5044e 0x28ac113c0ff0789) (w 0x84c5e741398272 0xcd607f8a7c846b 0xcde09c89e900d2 0x277a1a5ce5b0df5)) (q (w 0x102411b434d955e 0x18c15a82379086 0x2bd423280c31a4e 0x63c078802905ba) (w 0x170407d82a10bc2 0x185c15e897d0506 0x1bec4f385c31cb6 0x121448c80db151e))))) (q (q (q (q (w 0x160c19b89cd0dd2 0x4e44f48c6313c2 0x113c2a843518d9e 0x7240de436788a2) (w 0xadc41d897d0ae2 0x6d412982e510fa 0x63c0ca81ef085e 0x2d044de8367052e)) (q (w 0x265c161806d1cb6 0xbb463189e1090a 0x6546ea89e6832b 0x4e44f4833706a2) (w 0x4e44f48485069a 0x3745968998832b 0x1d5c55885070be6 0x111454384570e1a))) (q (q (w 0x4e44f48485032a 0x10fc1604139866e 0xc140ea82b4832b 0xa0c17e80fb0bce) (w 0x1d5c15e897d037b 0x7560718c630df2 0x27a20dec0e30379 0xb0c0ea82978592)) (q (w 0x27a20eac139090a 0x28ac6318227844e 0xb060ea8c6313d2 0x4d2172c2bd11e5) (w 0xb94182c15d1806 0xd5422881910c86 0x15c42c9834507d2 0x21fc3d0883b100e)))) (q (q (q (w 0x185c1e5888310fa 0x98c55789df0b06 0x170c36884e905e6 0x2a3c37d861313ce) (w 0xb044f082c913d2 0x278c4cb81d5137a 0x4e609c88c7090a 0x7561c081cd0b7d)) (q (w 0x2464160c00b1935 0x68435442e580da 0x3c442f82c5066f 0xd1615f897d01f6) (w 0x4e41a2807d13d1 0x12141a58226868b 0x43415342278272 0x28ac1a589e8869b))) (q (q (w 0x4e42428345044e 0x28ac19b80288273 0xb2407f80f101f6 0xb4a113c3c5058a) (w 0xa544f443459c66 0x6841534295844e 0x29dc331435181be 0x1be43b780ff08ae)) (q (w 0x4e433584851232 0x25f415e834a86cf 0x89c4f4848506ce 0xb2c4f34295852a) (w 0x121411389e9052a 0xa5615f89e8844f 0x15c03180f110bd 0x18e030811880af)))))) (q (q (q (q (q (w 0xb2e21786b503dd 0x398a1a5c20f085d 0x8dc0614367857a 0x63c01b8465056a) (w 0x19bc15182dd15ea 0x185c14180df0b5a 0x36ac4f586cf0586 0x27842c184b51232)) (q (w 0xdb414940c398c6 0x73c26d8409137a 0x18fc298831b180a 0x217c47580c313da) (w 0x25f407d80f101ee 0x1ba44f1899706ce 0x170c25a8c6313c2 0x279c13185f313be))) (q (q (w 0x30e7318bc90bf2 0x398c061805714f9 0xb92061c29700af 0x169c4de8a8b0076) (w 0x265c0f889e70002 0x278c11386df0de2 0x27a41fa89eb0d8e 0xf14061847100ae)) (q (w 0xa52061c05713d2 0x89c03c41cf80ae 0x15c4f483f513d6 0x170203cc43508e2) (w 0x2fc06381f18346 0x70402589bd00f2 0x173c0e7897d0b4e 0x1e602b89e90186)))) (q (q (q (w 0x7c211bc2c501b5 0x1e44638237058a 0x7042e781cf12fa 0x15c4f485a70186) (w 0x4c419b89bc80f3 0x3dc184885f11d6 0xa0c07d82b501e2 0x27840e5805713d2)) (q (w 0x15c4f482c500f2 0x154030823a8187 0x277c163800e8263 0x22aa007c2270a26) (w 0x3c4318a5915be 0x27ac03c89e10186 0x27a436f847107ea 0x15c4f483c500ae))) (q (q (w 0xafc07d897c801f 0x27a406f80cf0052 0x91c012407980ae 0x15c19140c38396) (w 0xec06182c0819f 0x44de8a8b00da 0x15c4f484711232 0x10bc0d2823a846f)) (q (w 0x72c0e481c100da 0x4c4012423b8b86 0x27a411b85c30476 0x16341e5413180ae) (w 0x27a409883c4846f 0x1a341e4413180ae 0x3c401482c5066e 0x73c4be81cb0392))))) (q (q (q (q (w 0xf1211dc05713d2 0x27a400789ed0352 0x246413a823b00ae 0x27a41648131041e) (w 0x17041e2400f80ae 0x1e402b89e90346 0x27a416489df019e 0x63c232407980ae)) (q (w 0xb1414186a9031a 0x26f443281cf12fa 0x1e42e880010de2 0x27ac363800f13ce) (w 0x15c4f483f50dbe 0x7aa007c471044e 0xaba02bc2b50442 0xf542ce407987ee))) (q (q (w 0x18b400c87310c06 0x193c0ea40198e1a 0x66c21740cf8076 0x1060e28041041a) (w 0x4c612381c70fb1 0xcb41e382d104c9 0x92470d8028839f 0xa20eac44301fa)) (q (w 0x4600880170036 0x73a00bc4ff09e2 0x93438680ff03aa 0x14f400b847d04b6) (w 0x23c1cf849702aa 0x5e04683cf0316 0x854315820f0d39 0x23607e80288037)))) (q (q (q (w 0x3fc165408f982e 0x1b41bf8e871a4e 0x10a424b803b0236 0x17644bb415581e6) (w 0x18645bc84ba839f 0x389c19441d58c9e 0x7aa107c68708d2 0x106c00840418082)) (q (w 0x8ee030802883d7 0x8ac217424d80aa 0x66c2dd4225844a 0xa0c30783248457) (w 0x9960d082a284b7 0x2732115c2ff0455 0x44bd4293801e 0x66c12e429792f2))) (q (q (w 0x444086825a855f 0x10ba088c1f101e2 0xbdc13580410476 0x118410a80db04ba) (w 0xafc4bc40418346 0x3f411d811883e3 0x8ee24d80db02ee 0x1e72091c2af0245)) (q (w 0x123409c425b84ce 0x5e3ad80168273 0x5dc0368c3905a5 0x7840d442af8962) (w 0xd04220859504ea 0xf4c1e0812f0a72 0x6e21487610036 0xd340f7823d0c05))))))) (q (q (q (q (q (q (w 0x1b411481a3085e 0x1a641a8808c8353 0xb6475341e18602 0x18f432186710eaa) (w 0x1f1c3fb87e70a8a 0x22740b888e10a36 0x36f40b485670a2a 0x345c0f088bd076a)) (q (w 0x24cc0d4897f0b06 0x43c096897d02b2 0x19ac000824301fe 0x218c580886f034e) (w 0x1b2c378886d1062 0x70c30141698e1a 0xf4c16682b50b02 0x5a20d4c2830456))) (q (q (w 0xb1401a818b058a 0xf2c011887482d3 0x22f44f880d303b6 0x104444e8175190a) (w 0xdcc2b0856707ce 0x20c44328a4312fa 0x3fc0ac871b10da 0x8e3358139025a)) (q (w 0x1b2c37882c502d2 0x8c50240d38272 0x1bc406989810352 0x62c09c86cb058a) (w 0x3fc4c040238cd6 0x8e01186dd01a7 0xa20b4c0ff130d 0x3f407982cb0342)))) (q (q (q (w 0x66c1a541a980da 0x78607f81a883b7 0x8c16281690076 0xd544124023857e) (w 0x401185528457 0x25fc11481a88047 0x13a41e541a981fe 0x3fc11ecc85117a)) (q (w 0x185c160c0f30476 0x290c15f80350352 0x6a636586f110ca 0x4440d180fd0595) (w 0x1d2163c06d0452 0x201c2b883e908a2 0x21fc18b87a11076 0xb04017888310fa))) (q (q (w 0x25fc5bb84e904ce 0x238464288bd113a 0x5e416380ff1302 0x4b407c823b02b2) (w 0xd4087866b01e6 0xafc0d480010486 0xb14011866b002e 0x1b7437080d280eb)) (q (w 0x5540b4407580ea 0x8e0118075057e 0x154a03ac1770d1d 0x782011c0010046) (w 0x55616280230b86 0x24c15f81111451 0x273a049c023058a 0x62c02041a98b8e))))) (q (q (q (q (w 0x10ba0f0c2570083 0x68412e823b84d6 0x1b407d80f10052 0x170c16281e10316) (w 0x6a20f0c0930046 0x62c01083e1008e 0x7bc02482ca808f 0x95c2e181a300da)) (q (w 0x154c21a88008353 0x33418380f703ae 0x11c0d481110382 0x8c162809303c2) (w 0xeea023c13902aa 0x273c00d8093857e 0xe442e585c713ae 0x554023855900d6))) (q (q (w 0x7c400dc0230316 0x12c403680748047 0x12c40b9819c808f 0x4460d084ec819b) (w 0x556159822103d1 0x1360f7804d0595 0x44407d86690545 0x6c16280230506)) (q (w 0x8e2a380108037 0x1b415c836505bd 0x150c0e6837d04de 0x6760d285368223) (w 0x31e404e8ae50979 0xdf4137806d093e 0x9410f864a813b 0x72c137806d02da)))) (q (q (q (w 0x110c193834e8353 0x13341be822d09fa 0x31e406c41c1892e 0x1b424f818905be) (w 0x193c2c480cf048e 0x9d4061418986fa 0xad40788321049a 0x193c12381cb1492)) (q (w 0x70613781c083af 0x420f0c09d0035 0xb9c3ac801908ce 0x6c0c481e0843f) (w 0x886142829e83c3 0x8b602a80610009 0x16e40e385bd0899 0x936123864f1a5e))) (q (q (w 0x91c13581c70049 0x784019855284af 0x18e4036822484eb 0x68c2cf85a107b6) (w 0x896137871b0b0a 0xafc1128ca3052d 0x6c0c582750352 0x12112c1e1058a)) (q (w 0x4c4705820d051a 0x3240d182890a6e 0x33c123873b0b0a 0xdb473c88e0800b) (w 0xf2c1268123067a 0x7b42c680bf047a 0x1c6c5488a4309ae 0x22f2098c43509ba)))))) (q (q (q (q (q (w 0x2efc09185150f72 0x8f626e859711c2 0x83411e81311055 0x1b2c03681db04ae) (w 0x144bf82470c9e 0x6a4708829712f6 0xb1400d818b0dde 0x9d411281e10272)) (q (w 0x160f08293057e 0x154c0c5801b0382 0x6a2002c00500d6 0x140f8801b0316) (w 0x126c2bd8254800b 0x4c6240835e8037 0x1d32002c2c90009 0x1af4142817f1c8e))) (q (q (w 0xb9c00c80228273 0xe3a011c7591a22 0x73c00841a9885a 0x73e3278761071a) (w 0x38c39680fd0535 0x1a6a0f0c4950d06 0x62c7298027016a 0xb142ed4027892a)) (q (w 0x77425e80b586b6 0x1bbc30680270ee6 0x13cc0084225800a 0x12dc17384c3047b) (w 0xb341418264849b 0x14140822484cb 0x8a40d2842e844b 0x14046fa427580c2)))) (q (q (q (w 0x10ec24a82551c52 0x4e40d083488513 0xa243b980f904aa 0x1416282250dde) (w 0xa407582648273 0x83a081c1090206 0x123c2a6827b0706 0x40c09c818b0876)) (q (w 0x40e0028225058a 0x49c56c8af106ed 0x62c306849101ce 0xa1c2888d3281cf) (w 0x2b6434380e70712 0x5f467084830b0e 0x93421d84910096 0x1408182c50316))) (q (q (w 0x1414080051a12 0x38401440e78592 0x12540718e2681c3 0x2d400841038876) (w 0x14073854b0a8e 0xec036831c816b 0x262413e898c81cf 0x49e0348a188213)) (q (w 0x49209cc0ff012d 0x83e0c584c3096e 0xd62112c2130ded 0x42126c8af10a6) (w 0xa212ac41d084e 0x30e407e826599be 0x5de0bb827b80da 0x9f650d84dd1389))))) (q (q (q (q (w 0xa2650284dd1381 0x18da146ce5b0df9 0x18425f429b8c8e 0x141427a8010853f) (w 0xb9c155820e8573 0x16942b58638841f 0x83213ac22904ea 0x62c5bf420d8316)) (q (w 0xb1e0c586028583 0x326a166c18b16f9 0x62c44342d18316 0xb660c5864485a7) (w 0x294a16fc18b0711 0x62c12e42e58316 0xbde0c584ea84bb 0x9420a4c18b0291))) (q (q (w 0x62c33f42518316 0x9260c58248860f 0xb218ec18b0975 0x62c089402d8316) (w 0x75e0c581d68227 0x48a00cc18b0031 0x62c0aa41238316 0x7560c581d482ab)) (q (w 0x70202bc18b00ad 0x62c10f41c18316 0x8e0c58022843f 0x14940c5c0f911ed) (w 0x59429281928643 0x80e101803c8327 0x25e2191c2ed0971 0x1a409c41e583ca)))) (q (q (q (w 0x14b411c41398586 0x42a11cc70106de 0x2502029c05319be 0x12ac1044325974e) (w 0xc9e06083de8413 0x39c038837b0739 0x382194c4ab0076 0x15a417b40d181a2)) (q (w 0x29b4070c50701ba 0x7cc50f88d3138e 0x23dc0b284af0942 0x288409c89d90efa) (w 0xe720f9c2b71312 0x12843d642f78d12 0xcb615b89891442 0x28b41bd8d4f05ed))) (q (q (w 0x29440388ae90ee2 0x22c2b48e5709ca 0x287c16e85071caa 0x37447b84af0006) (w 0xcb446980f70aee 0x7cc2428487138e 0x276451082b71312 0x2a5a001c5590272)) (q (w 0x22e0b584e30d46 0x3542c38b6b0419 0xaac0388657150a 0x1c3445a853b174a) (w 0x1e0206ac4b70eb2 0x37609c89d90a42 0xb94103807b014d 0x17c1ff840107fa))))))))) (q (q (q (q (q (q (q (q (w 0xc9415584191282 0x1ee386806d0956 0x3dc03d80e102f5 0x1ee03684ab068a) (w 0x143c21c826f0709 0x3ec5d3836300be 0x20c42b184091282 0x5ec27185271102)) (q (w 0x3dc06e813911a6 0x1b4255834502b2 0x25c03d8a1f0c2e 0x27dc50c85590006) (w 0x134419140a78096 0x22bc4a08411174e 0x287c30b80a702ea 0x1b41a2815900f6))) (q (q (w 0x286404b80030ab2 0x12c4fb84ab01ba 0x594193407b8586 0xbb426e84870db2) (w 0x1ec4e387ad0066 0x25c09c89d901ba 0xec005894080f7 0x25c09c806d03ae)) (q (w 0x10e2053c07b0006 0xd8c02f850f03f2 0x17e21684ab174e 0x21a2053c2c3014d) (w 0xc0eb8b9701ee 0x121c21a807b012e 0x29c4e3803309ba 0xe161813913b2)))) (q (q (q (w 0x287c03dc4fb0649 0xba053c8f7054a 0x13442ba846b1916 0x4a45d383630b6e) (w 0x1ec50f8941021a 0xbac45780a71442 0xd144fb815902f2 0x4e44ec810101ee)) (q (w 0x234c03684b11432 0x25c00189e9055e 0x694156827480f7 0x1ada053c22906ca) (w 0x280c2e1863d0396 0x103405983e90cf2 0x1cc18483171806 0x28344d78267005e))) (q (q (w 0x2f42039c61702ba 0xe840bc80a50802 0xd4c03988af0856 0x4d422d806f079a) (w 0x2c044048807026e 0x21dc43e887f0f42 0x27dc30b895d1106 0x5744a080fb014e)) (q (w 0x13a417a80f711ee 0x1b6421a8033018e 0x234c03d89c705ae 0x2864258806d055e) (w 0xc4f4813913b2 0x4bc1c2406f812e 0x6bc0e582b31442 0xd8c01b89c703de))))) (q (q (q (q (w 0x234c47b894101f6 0xabc07b8e870236 0x12c4214806d0076 0x4e44ec809700de) (w 0x27a4028800313d2 0x13ec16b40038006 0x1ce25a828c80df 0x1ca03dc4190021)) (q (w 0x214c6eb40738eca 0x29628b84d4812f 0xc2a063c2bd03c9 0x104c2ae40dd8ed2) (w 0xb0c731800281c3 0xf845024003858a 0x25ec05a898c8203 0x273405a89ec821b))) (q (q (w 0x4be21281ea8253 0x8f200ec01d1315 0x28c23641358a06 0x1ee211807a826f) (w 0x272a09cc0050771 0x13841f641a5800a 0x10c221815283af 0x383a021c4970ade)) (q (w 0x1b411f415383aa 0x9bc09b41d5848e 0x127c13d413780da 0x4de266813683d7) (w 0x73c20d854102a5 0x7846db41538ec2 0xbe46a941cf8006 0x35c15141f38006)))) (q (q (q (w 0x7ba06bc003050e 0xb2a01fc1c9007e 0x4320e4c02900c2 0x884106410d857e) (w 0x7bc2ef81c5058e 0x7160018055085e 0xd440f781c7058d 0x71401481c900c2)) (q (w 0x7ba0e2c00308c2 0x8a403681c90092 0xc0d184610222 0x7e610e83c30223) (w 0x186c02a823b058d 0x8541058e450392 0x81e00181a308c2 0x147c15f87010925))) (q (q (w 0x313c47f820b8916 0x140208207006a 0xb2400181f90096 0x12c01981f0840f) (w 0x9740e381ee8443 0x82c114806d1452 0x88415f86c7052e 0xc0d184710096)) (q (w 0xb24025800511fe 0x722103c1f9040e 0x734014422181ea 0x1b40f78221033a) (w 0xc0d184610452 0x121c21a86d711ee 0x271c4c4803309ba 0x7e4103821d0096)))))) (q (q (q (q (q (w 0x1a14014419d9356 0xc06d8175059e 0x7e601983d6839b 0x271a103c4b30991) (w 0x26f41038221857e 0x8ee0ce804b138a 0xa8211ec0030545 0xc153423f8006)) (q (w 0x3a600180e884eb 0x3aa06fc00301bd 0xc14340eb8006 0x65e001819684f7) (w 0xa12141c0030505 0xc2d842858006 0xa360018300850f 0x16ca14bc00305fd))) (q (q (w 0xc56142a18006 0xa9e0018ac68547 0x16ea156c00315a1 0xc2eb42b38006) (w 0xb0e00185e0856f 0xb1a162c0030bcd 0xc30742c78006 0xb96001861a859f)) (q (w 0x18ba175c0030c39 0xc09f42ed8006 0xbd6001863a827f 0x195216cc00305b1) (w 0xc33142f78006 0xbfe001866485f3 0xb7a0bec00302f9 0xc34642df8006)))) (q (q (q (w 0xc2e00186928603 0x1a5a191c0030b35 0xc12e43258006 0x92e001824a84bb) (w 0x5220c1c0030305 0xc12841498006 0xcb6001839a84a3 0x175219ec0030ac9)) (q (w 0xc31243418006 0xa3e001828e868b 0x1642174c00305d1 0xc05d43498006) (w 0x74e00181d28177 0xd20abc00302ad 0xc34f40358006 0xd3600186a68697))) (q (q (w 0x4b21a7c0030d51 0xc0a1412d8006 0x93e001824e8287 0x17a2064c0030191) (w 0xc26343558006 0xd96001847486bf 0x199a1b3c0030cd1 0xc0c243698006)) (q (w 0x36e00180da830b 0x32a071c00301c5 0xc2bd40cb8006 0xe0600186b086ef) (w 0x44a03bc00300ed 0xc0d141138006 0xd76001835c8347 0x6821c1c0030899))))) (q (q (q (q (w 0xc00341a18006 0x9e60018278800f 0x11820cdc0030335 0xc02043898006) (w 0x6600180188083 0xd4217ec00305f9 0xc02343518006 0x1d60018074808f)) (q (w 0x76a091c0030245 0xc0de41db8006 0x33600180cc837b 0xcda0a5c0030295) (w 0xc01143378006 0x87e001821e8047 0x78200dc0030035 0xc08141e18006))) (q (q (w 0x8a407e81c88007 0x2862081c1a30712 0x8d414a438f857e 0x9021cac2930723) (w 0x15402683950852 0x169c0ce83890392 0x89210ac2150346 0xaf410a42258ed2)) (q (w 0x84e1098bf2842b 0x8540ce89e7071e 0xe5617b83308483 0x8544f380510481) (w 0x318c14a4215833a 0x90610a819d13c2 0x3240e986530419 0x32415f8a028193)))) (q (q (q (w 0x1d9c1e181f3070e 0x32601a80330c4e 0x74e1c382bb1405 0x202422984850729) (w 0x28ec47b887d02e6 0xd4c27481af05e6 0x12c020814b063e 0x28842c284350da2)) (q (w 0x14410385d902a6 0x8ec06481d3003e 0x90410382151406 0x318c1c74041857e) (w 0x10610a80411402 0x261c0d18389011d 0x144020819d12fa 0x23e020819d12fa))) (q (q (w 0xeec4c4855b0449 0x25f44c3804b011e 0xe42020c19d0082 0x67414982bd033a) (w 0x10e0218102811f 0x23c39d80410cd6 0x52e142820c8193 0x32604780510191)) (q (w 0x1f5a0a9c445143d 0x14ac26c8437023e 0x84c4e341d38e0e 0x33447b41f38096) (w 0x7440fc82d6840f 0x89629f89d8842b 0x81c02381af063d 0x12c15f81f30477))))))) (q (q (q (q (q (q (w 0x84c3358051033e 0x324047804100a2 0x3260d289c6811f 0x19ac02580050085) (w 0x27a2021c3c30082 0x70408141298252 0x4a41e180431442 0x144ee4043833a)) (q (w 0x1ac4f6410393b2 0xa7c03a41a5800a 0x23c02140758936 0x7bc02480288087) (w 0x29bc114806d014e 0x6744f480410cd6 0x2f9a020c1a30712 0x8402040a782ce))) (q (q (w 0x6740648043034a 0xa4a010c08f0096 0x840ce82350426 0x10600781288043) (w 0x442010c2bd0041 0x674010897d00a2 0x66410182e28087 0x25f2047ca590c7e)) (q (w 0x10c1dd89890426 0x144010819d0096 0x860ce802112fa 0xa2021c48d044d) (w 0x840d183010712 0x12c114803e8097 0xfe16480210346 0x82025c2c9138d)))) (q (q (q (w 0x29640d640218306 0xfc01041119602 0x74409c82148043 0x864d58020807f) (w 0x4e636d86e71311 0x59e39d8c990725 0x6a20c1c8470021 0x7c44e341998bc6)) (q (w 0x6841b18038833b 0x5bc0b88331010a 0xec073839503b6 0xe607184ab00da) (w 0x3ac042c1a10479 0x3cc0be80288347 0x6760ce81a581fa 0x3fc0ce819f12f5))) (q (q (w 0x2c4c668419d87f2 0x92c03b828d031e 0xd435584d1076a 0x14940b38c950ac2) (w 0x25fc39d81651932 0x218c52c8865147a 0x84378886d1062 0x59e07c88e080ef)) (q (w 0x1b2c224807780ee 0x68412e817a833f 0x33d408c825701f2 0xdf424f806d1b06) (w 0x67c2e18e730332 0x112410e82bf130e 0x840ce80430272 0x328c03b4199878a))))) (q (q (q (q (w 0x66433582bf12fa 0x1b2c02181390892 0x3532021c021033a 0x72421782eb013e) (w 0x3cc25f80df0342 0x127c036803b01fa 0x27e0b2818a80ef 0xd207ec351097d)) (q (w 0x99c12582dd0d2a 0x149445781a106a2 0x286447b8175097e 0x27c03b80f903d6) (w 0x27a44c483150272 0x280a0ccc21d0086 0x7a413781b50242 0x8403689f7038a))) (q (q (w 0x67c0d084be833f 0xd407e82c704d2 0x26240a6863102f6 0x1cec3b88a1913ee) (w 0x62c0108077025a 0x27a41908989062a 0x66446984df043a 0x3fc0ce804313d2)) (q (w 0x68413a404387f2 0xa2075c02901d6 0xa3c07540fd8342 0x10c03483d681d7) (w 0x5a40c5c2bd029b 0x10c24e86fb0bf2 0x5d435c889c82d3 0x4b44c085250636)))) (q (q (q (w 0x318c07c80ff11c2 0x534021818b0cd6 0x3fc4bf418b82d2 0x840a682bd0333) (w 0x6dc0e98ad2833b 0xf9420782ef05c2 0x64c55481211112 0x149418d8def09b6)) (q (w 0x98c45e83b511c2 0x3fc0ac824301f2 0x4b40e781e5033a 0x19ac39d8db70ede) (w 0x5a415e810f0316 0xaf40698043029a 0x34e021814d18c6 0x7c06983350299))) (q (q (w 0x27da021c0430dde 0x53601080d3857e 0x10f40858d4f0651 0x11c424282a10682) (w 0x1c41bd802882d3 0x2e9c08d82a10682 0x10240c5c4ab01ce 0xaa42688169134a)) (q (w 0x2520c9c04311ee 0x44c0bd80eb04e2 0x13cc0ed8119082e 0xec03680e7026a) (w 0x64c0ff848502d2 0x234c0b580e30552 0x10c0278315065a 0xd401982210072)))))) (q (q (q (q (q (w 0x7dc00840958086 0x39c6a783a70227 0x1394010803b00da 0x138c04140e781c6) (w 0xb54073808391a6 0x1c6c0218bf1057e 0xafc0dc89c70d9e 0x1cec04a871b0eda)) (q (w 0x2561c78043029a 0xb1c10682850679 0x64e123825703b6 0x2540278a0300da) (w 0xcc01a82210086 0x86450c419d8086 0x6760218035033a 0x95c0ed814b05b1))) (q (q (w 0x29b4073414b848e 0x10c15f80830892 0x20e39d871b0eda 0x20c15f81b909cd) (w 0x674367838f0086 0x13b2041c095029a 0x3ec1b3823d0342 0x11c400e804f0506)) (q (w 0xcba04ac0350066 0x6764c480e7866e 0x10c0198095138e 0xec02d40958106) (w 0x67e0e1826b00b7 0x25fc0d4c28305b2 0x38460d41ad8042 0x1641df84050fe2)))) (q (q (q (w 0x192452181df1062 0x2194436830f0c0e 0x160c3788b51028a 0x1c0428f86e50b8e) (w 0x202cc6c70916 0x6b44df40e183ce 0x25fc464800701c2 0x984087805913ea)) (q (w 0x1c0424586c70a3e 0x39c4bf40598042 0x1b40a540e18042 0xad20a2c1a91302) (w 0x232c14181cb058a 0x39c4c341a9917a 0x1c6c07181a9028a 0x122c363851f04c2))) (q (q (w 0x68405841458e02 0xc0c12b88e104ba 0x1b944c0837300da 0x2c624587010e36) (w 0xa2442483330c3d 0x122c38d851f0dca 0x6840b641a98d8e 0x91c41480e509da)) (q (w 0x1c0d4815b0396 0x82a0b6c48b0a3e 0x2c6363816d0162 0x56c00388291835) (w 0x2c4500898704fa 0x122c38d851f028a 0x133c4e3405980b2 0x1c28f86e501ce))))) (q (q (q (q (w 0x10c04a80591312 0x20e03e80598106 0x20c0e883ef1389 0x10c238805903f2) (w 0x6041008bc88107 0x1cec02c80830e36 0x10f41ad818280b3 0x20e150846f0d7e)) (q (w 0x1cbc0bd826d00f1 0xbe420380f7026a 0x121423782cf06ea 0xbf4163830b0506) (w 0x1e61a7802b006e 0x25605b80a1174d 0xd3c16181b100f2 0xaf44c48283000e))) (q (q (w 0xd40278a19054e 0xcc02c851f0dca 0xcc02580210086 0x32a025c04300b2) (w 0x6c403ccc390282 0xa0c17e834f0586 0x112415382bd1312 0x1e0c0d940a18042)) (q (w 0x234c27182f314ba 0x122c4fb86cf0142 0x2860108043090a 0x1f5407b8115028d) (w 0xdc01884d108de 0x6340d8861f001a 0xa0c003834f0586 0x98446982bd1312)))) (q (q (q (w 0xb244fb86cf054e 0x1c04021851f0142 0x12c02c80210892 0x6e418181b2801b) (w 0xb244e384dd090e 0x3438080430dca 0x2342006c0590096 0xb0c0d840319562)) (q (w 0x11a4361834d0097 0x1cb4050c021174e 0x32e6ff82fd0163 0x38c15e8ab1130e) (w 0x6541744115890a 0x25455882bd130e 0x161c28f86e50142 0x840b584a918c6))) (q (q (w 0x454071832d0062 0x3402c8043006a 0x1662fc81808063 0x1c6c006873b1682) (w 0x39646e640318062 0x25623881f9138a 0x1c6c39d80591791 0x10c0068031012a)) (q (w 0xc600e8988801b 0x1e4a02cc2b11431 0x5440a78091023e 0x96c457818511ee) (w 0x211440380b308b2 0x2244445888d0f52 0x4846f681bf0376 0x19ac28f85c50c7e)))))))) (q (q (q (q (q (q (q (w 0x283418a82a90ebe 0xd6c25e409182d6 0x5ec03d83430872 0x9bc0e281a10c16) (w 0x1b408c80911406 0x534154803314da 0x19ac3b8807f01c6 0xcb4469873b001a)) (q (w 0x840218035009e 0x10c0198221057a 0x1fc073803080ff 0x27e2048c04308e2) (w 0x25601089f7020a 0x2a059c15b0201 0x19ac23885a703b2 0x1a8410241018042))) (q (q (w 0x1f7452c8a3d0e82 0x30fc19f88f70fb6 0xac0808a03030e 0xb74163818f0362) (w 0xbf41a7804f0586 0x1cec087803501c6 0x254141851f0dca 0x98c66a800708e2)) (q (w 0xc400680910042 0xae021847100fe 0xb2423881330165 0x122c4dc815f10c6) (w 0xc404a802b138e 0x1b94238803300fe 0x8400680430a3e 0x143436183448057)))) (q (q (q (w 0x22240fa8a43031a 0x1b942428aa7062a 0x185c36784490a3e 0x1540ba82088063) (w 0xb7400480eb115e 0x223c0fa88d31062 0xafc553831504c2 0x53436786170062)) (q (w 0x10c380851f0dca 0x672004c02b001a 0xf6405e40318916 0x290c52c883119f6) (w 0x2194431886d11b2 0x147c372815f0ba2 0x185c367810f0e02 0x384018819d00ab))) (q (q (w 0x24015800d0086 0x27da018c2bd0013 0x7d203fc0210592 0x280c1418187031a) (w 0x246224873b1312 0x185c048848b00a9 0x1b9403f86cf022e 0x10c00480310a3e)) (q (w 0x532004c02b001a 0x271a018c221027a 0x1fe23884871456 0x271c4c480071325) (w 0x267c33689928123 0x26fc4bf80070002 0xc428f86e513ee 0x15404840b38042))))) (q (q (q (q (w 0xc403f80b30c2e 0x10c28f802b0012 0xaf403e4009801a 0x38c058402b8012) (w 0x25fc17e8bdf095a 0x1ea414540318042 0x48444882ef036e 0x238418d8def18fe)) (q (w 0x103c208889d030a 0x134409a82db07c6 0x22f4131816b0142 0x38c06589831302) (w 0x19ac1968c630a3e 0x1f4018810f0ba6 0x1124377803514da 0x2400680430056))) (q (q (w 0x19ac38d8e208057 0x34004802b0e76 0x6843ff8cae8057 0x6d444581ef108a) (w 0x117c6f68a6d00da 0x396c4df851f062a 0x2437781f909ce 0xac0218471001a)) (q (w 0x240fc81e50042 0x31c015804308e2 0x24021847103f2 0x1c6c0c0402b8056) (w 0x19ac39d80090056 0x3c0214009801a 0x12644fb40098012 0x8400489cf057e)))) (q (q (q (w 0x844fc89cf0332 0x11c41188094801b 0x8400489f9001a 0x13407980fc801b) (w 0x46c01d806d06fe 0x34a015c49b0852 0x273c4fa800904ee 0x844e781990042)) (q (w 0x46403083308063 0x134452e88ec8087 0x9e407b82f3009b 0xafc016897f1192) (w 0x26fc00686c7094e 0x84018800900d6 0x3461689f6801b 0x36010800913ea))) (q (q (w 0x3fc015c1d50055 0x15606882d28063 0x1f6028849b02ed 0xc600480510061) (w 0x240188c2d07f1 0x3fc15f89868063 0x275c093803113ae 0xc600480510062)) (q (w 0x5cc25380e30085 0x1bc214818a8087 0x25653783948123 0xbcc11f80e911a5) (w 0x5cc1ca40b185ba 0x12c11e40b3894e 0x13c037404b8042 0x10a423880350316)))))) (q (q (q (q (q (w 0x93c089811a80df 0x14401d842906ca 0x62a05ec0210946 0x10a4071806d0fa6) (w 0x1c6c05ec0bd0946 0x252037c05100de 0x6bc47b809582e6 0x11c18f8093138e)) (q (w 0x144238855900de 0x14406e80310012 0x68c05640cb8012 0x1bc01840d18506) (w 0x24fc11f40d38012 0xd43b38149058e 0x22144e040e18042 0x211402d80c3036a))) (q (q (w 0x2b7c62d888b04a6 0xc4006806b11ce 0x10a408d836d000e 0x12c4028806d01ee) (w 0x23da02dc0cb0012 0xbcc02d89c7035e 0x3dc743819f01c2 0xabc258806d063e)) (q (w 0x14401884710076 0x34c06582830012 0x16e004805101ba 0xd8447a40c3871e) (w 0xa0c0598279031a 0x16425380c3130e 0x1ac4e2800d0d92 0x16c01880091432)))) (q (q (q (w 0x347388008801b 0x8415e897e801b 0xd741a8808c8063 0x201c108405b80a2) (w 0x1f743f0808f147a 0xb1c19f82330fb6 0x2274133805b05ba 0x4b409b81791302)) (q (w 0x343358ca312fe 0x3e415f88e10636 0x574010800900a2 0xafc12188bd11c2) (w 0x442046c03501f2 0x14cc51e880707a2 0x8cc3ed87dd0fc2 0x17142c18be70cea))) (q (q (w 0x22bc16e82c70c7e 0x4dc0bc805b1406 0x2834006866b025a 0x1b5402880f911ee) (w 0x27dc0048355138e 0x37c031405b8042 0x57402d4063897e 0x262446988f7062a)) (q (w 0x1f409c8035011a 0x227202dc00901f2 0x220c0d380a70036 0x32144708cfb0636) (w 0x34335897f117a 0x8438d800901f2 0x22bc3f288828037 0xbcc0ae817919f6))))) (q (q (q (q (w 0x27dc46988f700c6 0x16c00d82bf062a 0x3403e849b01f2 0x3fc010800900a2) (w 0x296c0d5401b8786 0x27bc4df831512ae 0x1c04006897f1192 0xcec218405b8042)) (q (w 0x6a03ec00d0446 0x2402883c300d2 0x14343e2829a8037 0x29645218c271706) (w 0x1b3c38087db0fba 0x15ca034c00d0c2e 0xccc006807d0672 0x1eac0cb407d80fa))) (q (q (w 0x6840aa408d8ef2 0xd9c0428028811f 0xa0c02880fb01e2 0x1ac23882bf003a) (w 0xa9200ec01b0012 0x10c01688e1190a 0x342ac809312fe 0x7438d801b08e2)) (q (w 0x8415f800900a2 0x63402682788053 0x1ac4df84a70086 0x14400e86c70036) (w 0x8401482830012 0x23bc0e582b4809b 0xb40c682c5054a 0x1ac00680e30086)))) (q (q (q (w 0x24028871b0036 0x13403e80290506 0xb741524085803a 0x3dc27688e706a2) (w 0x34014804d010a 0x14400e801b00d6 0x19c054401d8012 0x229c044817904aa)) (q (w 0x316c0b0815104a6 0x23b4179853102ba 0xb41b280431192 0x22443d481a70036) (w 0x24252855712ae 0x744fb8c6313de 0xc4010800d062a 0x280a014c02112fe))) (q (q (w 0x5e413788af0cea 0xcf427c80b905ba 0x92402a853102ba 0xd0447b86c3069a) (w 0x129c0218369045e 0x234c18a82a706ca 0x19ac252832d1312 0x112400e801b001a)) (q (w 0xa2018c00909f6 0x1564018815300fa 0x23ba026c01d0012 0xb40218c89054a) (w 0x54c00d800d18c6 0x15600e80090ab2 0x234c0ae89a11311 0x34021802d11ee))))))) (q (q (q (w 0xc40a980290036 0x10e00e80090ab2 0xa4021804d00a9 0xa600480510062) (w 0xcc0a98073138d 0x7400d80090ab2 0x10e02380088063 0x19ac004823b138d)) (q (w 0x7400d8471001a 0x3d4132404d8052 0x12cc4b5806706ee 0x6bc05388ef1152) (w 0x27044658c8900d2 0x2418a807d0156 0x74006801b0dca 0x15663180310e36))) (q (w 0xc64187825f0079 0x190421885731082 0x1544c18981190a 0x134631804300b6) (w 0x1d7c00680310e36 0xa600480510052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,14430150861),(2,17114497145),(3,1499169),(4,1835135),(5,8560325195777566638213),(6,1040496),(7,15033172055),(8,14631420108),(10,1139534965237276850),(11,1148557009308360919),(12,1153061709319905485),(13,1040470),(14,1040505),(15,14362280022),(16,229),(17,1148557009375387838),(18,1044931881714384936),(19,1148557009308278997),(20,1491071),(21,1085491219684311080),(22,15101239453),(23,309519165702405850142901272593),(25,8322211925),(26,2064508),(28,132505446637608),(29,16175145000),(31,963886876946563157),(32,136354475262048),(35,15100780584),(37,97866468065321),(39,139102516093015),(40,1843241),(41,38552297649235786027377275747335020680),(43,70124671231164953828556840),(44,1117024657305632855),(46,7674624745369370665000),(47,5111763974926898564362482442354821),(48,9195003944),(49,9150557956287688015912),(50,631421964071209484638166966429),(54,1122344),(55,1117025213840269399),(56,117112150016204),(58,9150598488684133023784),(59,9150670546279848673320),(60,972894630185246853),(61,14631444625),(63,9150593983431211425879),(64,981897979001675909),(65,8892371096002702778516),(69,309520676712115437334411395101),(70,32038674249289998237212676),(71,7047507517101063577640),(72,626472622171562597213990223912),(74,123705729417312),(75,125732454690528033398718481),(77,257522661627172376928806428679),(78,1148549861878718504),(79,1117010913141727265),(80,990910679572709417),(81,15101280465),(82,309520072249192119220941848608),(83,11806425148020893130769),(86,1116993323573215352),(87,76775645027646455489609894),(88,9150544425145491980349),(90,17114521721),(91,14295908485),(93,7231862353554092130437),(94,1135039612349751336),(96,2535595865248236584062326535585824),(98,15089819494548569759750),(99,136903425425449),(100,136353669955668),(102,16107970719),(103,1148550411633877032),(104,9150544427896552751144),(106,631425893744305110674727952504),(107,14295531667),(108,132505782591621),(109,1286293),(111,1220741),(113,1745045),(114,12986944728738264948768),(115,14295687208),(116,14295474325),(117,117110605922344),(118,1148555357825917087),(129,1117010369560166486),(131,9371981942711529709673),(132,9335020875280932601910),(134,100064014835798),(141,1085486271412355112),(142,521333357602486625273169214227205371437105),(145,1148513573162688552),(146,9408956492909435781240),(148,1117015861346697302),(149,3579091736499086163988),(150,16107888800),(151,132506252427473),(152,8228220752605230538885),(154,139103053717710),(157,77380661420840224095264902),(159,140204578144404),(161,14295310469),(165,8892371092150452027432),(169,138546787582048),(170,7047507517102942650408),(171,53802659772108899043024988),(177,299616552525263439123412410385),(179,118209714241566),(180,41210956474804871413378467663490768936),(190,14430150789),(191,77078319285472674971369662),(196,1148550411634532392),(197,1085488470771236904),(201,9335137995815117717544),(205,11611185192),(208,11074052136),(209,117109934825512),(210,1761493),(222,9298194958174179786793),(227,127005338427432),(228,70126183859667700460601384),(229,127005875298344),(230,118757793087633),(235,123315045764145496264917058),(236,9150666052579048063017),(237,1085495065156059176),(238,9445881515601102069975),(240,141304224473301),(241,91820295004200),(244,792724804889280552),(246,1531277205459083284),(252,136903559970901),(253,631425893449098665299034153108),(259,1117024664083693598),(260,117108727062664),(262,12483674284),(263,77078356169959120089817208),(269,126037785274990669888921660),(270,16644489257),(271,1148557009375576279),(274,117655798071382),(277,881448370989392170525762691149),(278,1040411787466358824),(279,123709353992340),(283,114852565022341691370676284),(284,38388006967746293205229647),(286,11946721428),(291,132506789404712),(292,14161166473),(294,1030041071399455283038194040929),(295,15101239501),(296,140204713124023),(299,1085494515534463016),(308,97318524297256),(311,15638257704),(312,132503030603816),(313,8458299659200478544801664596746300),(314,12617810068),(316,120960776315063),(317,1466515),(319,1022576255735541137062188507191),(320,15101255893),(321,1499315),(322,1532083),(323,138003206545541),(324,9298194957618987671645),(326,16980091037),(328,106389641527147772424486943),(329,15034138720),(331,16980091053),(332,139649050722388),(334,240188176162233725025578639389),(336,120960776315090),(337,100065558036534),(338,38388006967745192753856543),(339,136349442048084),(341,9335169515514951745656),(342,131951395471444),(345,12617965732),(347,118761551708356),(348,121510330744989),(352,140204578291884),(353,11946795156),(354,1135012121404473492),(355,16980091054),(357,70126183859667699789512744),(358,9445881505701738938527),(359,118759202488453),(360,1044953873087791236),(363,1139547059529613432),(367,990909030104359046),(370,15235252388),(371,1148557009375387855),(374,117659757953158),(376,1842040974185308206),(378,139104261480615),(379,14496825477),(380,141304224456900),(381,20771378191898561837429411250211946516),(382,14295728311),(383,108314513014918),(386,3166850113202627131669033295454389267786342420),(387,140200551743647),(392,1008928926440464542),(398,77078282337941882249027756),(399,9150598488138068492316),(401,366468035024979071254777266264),(402,9445881522747390451870),(403,2535588431865492539137347958571040),(406,16980287645),(407,1499268),(414,14295728306),(417,8560329700476303057032),(419,77078319244940828349309135),(420,1148557008368713911),(421,16845668500),(422,14161313940),(423,14295687332),(424,12617556008),(428,13577312604388730871825),(431,1032486727631527872911997935701),(434,15101288661),(437,1026937276964839556),(441,9298113876332685008950),(448,140202900865211),(449,15235252372),(450,1035945575865442438),(453,3579082729849721765919),(454,1148550411634614491),(458,14496825503),(469,309520072839514951176740634656),(470,15053020595190753755202),(485,1711436585126035516),(489,140200551833772),(494,623989487615682896509439017108),(500,13577312604388730724400),(501,972894631259168916),(505,633901471333153050184327495877),(515,72845824385083929458180229),(528,12282003542),(547,981902380739747986),(558,1842030525603495980),(580,125358553669749),(607,136353871331448),(608,7637744759774295195784),(610,515044718053547153251739172996),(613,136354744156260),(617,108203030288100962167349295),(626,986407079945412756),(627,116556286443604),(645,38388006967746293205286972),(646,14020097521898996146268),(647,1135030266232430748),(657,1607853793696514108),(679,1711471770639106140),(696,13134644792563942072388),(699,118761551667357),(707,15436906723),(711,555399311138960866491448108291436992266271),(725,170160791926406762045179126039183645704224),(772,111225344855152483302187025),(773,136350113235064),(784,12986944727638820446239),(793,132506654990502),(806,34156139369260889183813649),(837,140204444623063),(849,4612122919274195607581),(875,29319845722928921511911455),(943,1491011),(976,3547421),(1012,2535588435190149223542019976560672),(1024,35666890761361410375696415),(1027,3481969),(1028,3449173),(1048,3514721),(1053,3449189),(1067,3023201),(1075,2535600813381616266739538607964192),(1151,139650191573113),(1167,9445881516150992003248),(1170,1085495068646211720),(1172,131948911968286),(1184,136351723847800),(1191,1148550411634393254),(1210,2040049),(1243,8265145769249180598430),(1272,126035128817741066922393660),(1290,139650191573033),(1299,8265105215405815439414),(1310,3416421),(1312,3383639),(1313,3416445),(1332,108203214782563847118823494),(1334,14563606612),(1335,14563606624),(1350,16712081621),(1351,140204444623064),(1362,119309226115126),(1397,14563606614),(1403,3514709),(1408,3383655),(1420,1148544910854865071),(1422,703187724824897537175839735820),(1430,972894631258988692),(1440,16712007893),(1467,8855464076159572877366),(1480,309519165702405850142901403680),(1483,136354877857879),(1489,1148548761561579679),(1491,14765695109),(1502,1126024165952250003),(1523,11806425148020893155345),(1527,314474553079800153585719427120),(1533,140204444491991),(1535,14093884496544566927454),(1537,2150128559605231334346751075393563),(1567,1040432131183337631),(1585,2040039),(1589,117659959279749),(1591,136351723749462),(1593,1148555358832672879),(1602,1135007172124975158),(1604,1135033560404377661),(1609,14093884498192089202719),(1617,8855464076159304409142),(1622,138553766912117),(1642,1117018059497611305),(1647,118757994422408),(1683,108312969494662),(1703,1117025213370474616),(1712,77380661366798129219485894),(1726,2292179711696774801765023678332960),(1731,8560293671679284527240),(1749,140204713124056),(1753,1148550411634622662),(1770,17114800369),(1777,292183169190877665041144496160),(1781,107598678099293235598630948),(1800,136353804632183),(1841,2039848),(1847,16711950376),(1851,8560329700476370673800),(1854,106389641527145573938094097),(1859,8892375602351109079176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753261 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xa400484a704f1 0x54c01989c709f6 0x6c00e80090ab2 0xa9406888f68063) (w 0x27dc00d800d0162 0xa41418031003a 0x4745f7403d8042 0x2834298850b17fe)) (q (w 0x8e430b8701135e 0x27dc2e280310036 0x81c010800d003a 0x271c006866b0012) (w 0xc7a021c01d007a 0x290c28684e9008e 0x11c40048c931112 0x3401889f70036))) (q (q (w 0xad4184803d138e 0x10c50182830396 0x6e0108029003a 0x2bc0d0805705c9) (w 0x6c47b8c3f015a 0x10c50181cb04de 0x74006866b0e76 0x2402880290506)) (q (w 0x347378008801b 0x822004c00900a2 0x84265400d80da 0x76004810c8037) (w 0x7c50c820f1441 0xa6004810d0012 0x10b448f82ab0315 0x12ac08c817b04e2)))) (q (q (q (w 0xcb43ac803b00da 0x1641538a210122 0xd40148471009e 0xc92014c0090892) (w 0x1c3409286c503c2 0x7c510843b0006 0x242d38587003a 0x9a426040038042)) (q (w 0xa841068087026a 0x1b0c14283eb0336 0x3ac19e8275008a 0x1c2018c06d065a) (w 0xaac150846f06b6 0x131201ec449054e 0xf41d784190132 0xc4163829704d2))) (q (q (w 0x1b408c817b18d6 0x1124153847114da 0xc61968003009e 0x288401884a703f5) (w 0x19ac001804f054e 0x8422480350052 0xd3405b40038012 0x3e400f40298342)) (q (w 0xa43054031803a 0x13c014c449054e 0xe01a80030062 0xc06480330219) (w 0xc9400a40318012 0xb9c00c874b0022 0x5610f80230eb2 0x9143aa81310249))))) (q (q (q (q (w 0x5ec13481e905ea 0xd440d082c7051a 0x1b4510870d097e 0x4b400b8aeb0012) (w 0x161c00a80091442 0x240108a210b4e 0xfc019803101f2 0x2401a80030192)) (q (w 0x560be84be8007 0x36c0ba835f0499 0x85c04640178c2e 0x112c228827f163a) (w 0x2e443388a688033 0x23dc1d0831306da 0x5c403d80190fd2 0xd641a98357115e))) (q (q (w 0x201c26985711bd6 0x21fc3d08b011076 0xf2c441887710fa 0x160c00b88d305e6) (w 0x26243758a0d0d9e 0xc30b84dd00da 0x1dcc0ee85c50036 0x5406480771432)) (q (w 0x169c575809f00c6 0x2884001871b0036 0x242ac801d13b2 0x2864274802e802b) (w 0xbcc140802b0192 0x23dc0ae89890626 0x2403a88d301f2 0x126c0318179115e)))) (q (q (q (w 0x744ec80150252 0x56004801b0006 0xbfa00bc5230ae1 0x46c1d4814106f6) (w 0x139400884170316 0x12ac2bb800d00da 0x227200cc03b01d2 0x5d44c38b7706b2)) (q (w 0x201c010800d0032 0x10451386f110d6 0x11c400186cf005a 0x406485a7172e) (w 0xafc00a801b0b8e 0xe4470400d8012 0x219c011c9870a42 0x122c0b584e30646))) (q (q (w 0xae2e380010546 0x29c33b830918e5 0x1f74429889d04ce 0x4413981790a82) (w 0x93c4c38b770232 0x129c4c6806f00da 0x104004802106ca 0x22f4642813f0056)) (q (w 0xafc4c682a3001a 0x169c5cb80030e36 0x6c2e380010192 0x2ea006c009002a) (w 0xe6407680650102 0x6840e4834b0076 0xe54195860b01de 0x36c0b7812301ea)))))) (q (q (q (q (q (w 0xae004806d1442 0x3d430581a10595 0x14741b7808a805b 0xe602e82cc8063) (w 0x2c040eb84d305e1 0x214c4288d7d04e6 0xd64133841107c6 0x286400885c50c2e)) (q (w 0x22bc00c84e50aee 0x5640ba807f0a42 0xac08c804111ee 0x1d7c2d380db008e) (w 0x54001801b0b06 0x1b42428989141a 0xe12021c009001a 0x143c012811b0092))) (q (q (w 0x5a401d8271085a 0x38c08c817b08e2 0x126014848500da 0xa442b1840f1805) (w 0x1363d2882b029e 0x97c02685c504e5 0x12450c8b9104b2 0x169c2ac84e30a42)) (q (w 0x5438d801b0ebe 0x10c46982f3141a 0x38c08c81590006 0x23dc189806d090a) (w 0x12600689890052 0x171413987dd17cd 0x5e450c88af00ab 0xc4c0248041017a)))) (q (q (q (w 0xa408c88f702b2 0x262438d801b01c6 0x234c179806d090a 0x24001800d0086) (w 0x83422383808093 0xdac00986570766 0x3a1c1c28c6b07e6 0xec08d834703b6)) (q (w 0x1b42c387610852 0x11408540138042 0x5e421580a919be 0xbc5c888af04a6) (w 0xc4c0ae80131432 0x2624510871b11ee 0x32427482f300da 0x104009c0950012))) (q (q (w 0x234c02480c9090e 0xc00d85a70086 0x1214006801508e2 0x215c1ac40438012) (w 0x22bc2e286171cfa 0x6c00c81751432 0x38c08c8043002a 0xa447b84ab00da)) (q (w 0xa7200cc003001a 0x6446984e30d46 0x262400a80030a42 0x3401488f70086) (w 0x22bc17980548033 0x2f40bc88d31432 0xc4c00c8041008e 0x12ac08c88f702b2))))) (q (q (q (q (w 0x1c6c00d80e30052 0x3403689890006 0x8dc4f840198012 0x26c23d88131486) (w 0x137421a858306e2 0x1b401d802c808b 0x202406281ec805b 0xeac1e583ad10fa)) (q (w 0x1140168a190c2e 0xbcc018816b014a 0x1b5c47b802b11a6 0xc367875f09ba) (w 0x28342d38b970036 0x10d4021800d1312 0x2400a80190192 0x11c00988d28057))) (q (q (w 0x64015804114de 0x11c4001801b0b4e 0xe004800d002a 0x3614181a30841) (w 0x2400680ff0205 0x140838000801b 0x169c00680e70192 0x600480210006)) (q (w 0xa0c0d080df0479 0x600180011282 0xb7a001c00911fd 0x78c4a786330572) (w 0x33c116843f01ae 0x2272006c0090296 0x328c02088e102c6 0x11c0b78175130e)))) (q (q (q (w 0x4640278cad001a 0x112455282a300da 0x4e0108009000a 0x138c1918023064d) (w 0x25fc0278cad0916 0x2a94036811902b2 0x5601084490546 0x6600880a31ced)) (q (w 0x54020824f06ca 0x1b400988bd190a 0xafc4c08aa504de 0x2d470884490002) (w 0x1400e804f006a 0x280a001c0090006 0x276451080010312 0x27450140138012))) (q (q (w 0x4c51089d90002 0x5fa009c0090006 0x143c4db82ed058a 0x33c041813f0326) (w 0xa4006806d0956 0x280c00480e31442 0x4c2ac84710002 0x361c6b0400d8006)) (q (w 0x1dcc008865b06f2 0x461968b2d09ca 0x290c12f82590099 0xbcc27183cb1722) (w 0xd0c01e8a1f0c2e 0x59400888d302f6 0x23dc08c83130a42 0xa4137806d0956))))))) (q (q (q (q (q (q (w 0x28844fb8a0d0ebe 0x15640008a031312 0x3450c80e30026 0x3601080090006) (w 0xdb4415821b0745 0x14546a785ab01ca 0x5fc5d1816b05e6 0x48c160830711a6)) (q (w 0x1bb4036825703b6 0x23dc4fb86d505ae 0x11c401f84dd0dae 0x10d44c4855900fe) (w 0x91c009800d09ce 0x28840008a030c9e 0x4601080090006 0xcac012831d0e9d))) (q (q (w 0x560fe865d038e 0x5c428a80390c15 0x104452088af08f2 0xf2c3f488770812) (w 0x48c469816b05e6 0x28643b98617002a 0x23dc137806d0022 0x1b5421a84dd0dae)) (q (w 0x139c01f82d700fe 0x450189f7001a 0x262437684711442 0x2400980030ab2) (w 0x8bc00c400d8042 0x129c071826f00da 0x27a40008a0306ca 0x2492008c003001a)))) (q (q (q (w 0xe3409783f300da 0x280c123864f0ec2 0x400689e91442 0x4c238801105ae) (w 0x5600480210006 0x22bc0bc842b00a5 0x13a4179815d005e 0x11c066831311a6)) (q (w 0x9bc03682070962 0x27a4501898913ee 0x44273803f001a 0x286400984710002) (w 0x840048003002a 0x281c07380048007 0x23c1a8400d8012 0x72c15a832f00c2))) (q (q (w 0xc0008283001a 0x1840aa8350801b 0x28841e9819b065e 0xa0c50181cb056a) (w 0x24000800d0006 0x153c15940019cc6 0xbec57b818f1102 0x17140ab80bf03da)) (q (w 0xe30b84350506 0x37ac16e818f04e9 0x3630b8a3d04e6 0x28741a78a8d0439) (w 0x400489cb0532 0x4e10e80008023 0x240648dd51389 0x6615e8000802b))))) (q (q (q (q (w 0x1bbc5368a8f130e 0x4ea00dc0110026 0xea42da805f05f2 0x50406c840702f6) (w 0xbdc5d38287087a 0x275c15a84ab016e 0x3ec07f814307a6 0xd3c02582c3006e)) (q (w 0xa0c07180f705fa 0x12ac03c401d8002 0x9616480008047 0xb3c011805f02f5) (w 0x945368a1901aa 0x12c16180fb07a6 0xa0c07180f705fa 0x5400d801d08e2))) (q (q (w 0x12a00ec0010022 0xa617e81bd0046 0x29b437d85f9055a 0x7463186ef04a2) (w 0x4400a801b0506 0x4600080510002 0x5600080091429 0x244e58299069d)) (q (w 0xd4c64280168037 0x9ec44e82b7039a 0x214c0ab86090d86 0x185c050800d09a2) (w 0x26042e180e30d9e 0x318c5a0897f006a 0xa4c10e82bd1b56 0x440128a6d034a)))) (q (q (q (w 0x360108001002a 0x174c2e68c6313dd 0x56010800119aa 0x2ef4124800b05a1) (w 0x1c34013834903b2 0x4010858704a2 0xa0c07180288017 0x2e335800b0002)) (q (w 0xb1c1ee831102fd 0x349c011828707a6 0x69402582c31632 0x3dc07882fd01f6) (w 0x29b400580e3069e 0x34141801b004a 0x322005c0010022 0x24000800b018e))) (q (q (w 0x1124005c00100a2 0x41648a20801b 0x31bc00940118012 0x5e0068011000a) (w 0xb745cb83831b65 0xe2c1938de306da 0x121c00289f70daa 0x2fc01984dd086a)) (q (w 0x8400585210256 0x1407b88f7001a 0x5c009800d000e 0x34008800513d2) (w 0x20ac05f835e8037 0x23dc29086210256 0x1c00289f701ee 0x5401984dd090e)))))) (q (q (q (q (w 0x286400680210016 0x27a400b80130036 0x1440068011000a 0x3fc4c640058002) (w 0x12008c0090032 0x2272009c0110d16 0x36c0ba835f012e 0x2c4bf8617002a)) (q (w 0x11442c740178042 0xc3418b845d060a 0xfa40c881670016 0x20c42b8822b1bd6) (w 0x22043d0883b100e 0xf2c441887d10fe 0x5c45e8c851722 0x160c30b812d02b2))) (q (q (w 0xdcc36a801504c6 0x25f44c38981006a 0xaf4084898312fe 0x143778c630ebe) (w 0x2c00080090026 0x2fec07f800d0042 0x12004c0050022 0x12d41ca401192ea)) (q (w 0x3dc40088ec8027 0x7c21a848712fe 0x240fc84dd0dde 0x5e010800b000a) (w 0x7c21a84871001 0x240fc84dd0dde 0x24a200dc00b000a 0x7c24388e10006)))) (q (q (q (w 0x240fc84dd0dde 0x2272001c00b000a 0x13744c38b770c9a 0x5c407b800b0042) (w 0x172400d80030026 0x3c24386e9002e 0x240fc86ef003e 0x400c8011000a)) (q (w 0x30400d40038016 0x7344778c890a42 0x122425a80f101ee 0x19344548981000e) (w 0x89424389ef0c2e 0xa2450080150dde 0x318c00481f90e36 0x84005800d000a))) (w 0x318c00c800313c2 0x40288011000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h28 h32 h64 h75 h76 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1062 85),Z4150,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1997 101),Z2695⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,Z1256,(R u75 Z2214 75),Z2887⟩,⟨⟨(R u75 Z550 75),Z3983,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1545,Z2371,(R u57 Z3106 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4058,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u100 Z1801 100),Z2488,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1104 85),Z4166,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u100 Z2049 100),Z2770⟩,⟨⟨Z353,Z3907,Z353,Z353⟩,(R (R Z1337 u92 92) u122 122),(R u76 Z2259 76),(R u57 Z2915 57)⟩,⟨⟨(R Z643 u5 5),Z4004,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1592,Z2389,(R Z3181 u64 64)⟩,⟨⟨Z923,Z4090,Z923,Z923⟩,(R u100 Z1866 100),(R Z2591 u122 122),Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3784,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u121 Z2102 121),Z2812⟩,⟨⟨Z466,Z3948,Z466,Z466⟩,(R u28 Z1403 28),Z2299,(R u121 Z2943 121)⟩,⟨⟨Z713,Z4021,Z713,Z713⟩,Z1659,Z2416,(R Z3234 u64 64)⟩,⟨⟨Z957,Z4117,Z957,Z957⟩,(R u101 (R Z1904 u69 69) 101),(R Z2646 u123 123),Z3525⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3854,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 Z1199 32),Z2150,Z2853⟩,⟨⟨(R u76 Z500 76),Z3965,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u32 Z1503 32),Z2343,(R u57 Z3003 57)⟩,⟨⟨(R u32 Z785 32),Z4040,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u100 Z1752 100),(R Z2458 u64 64),Z3298⟩,⟨⟨Z1016,Z4134,Z1016,Z1016⟩,(R u101 Z1941 101),Z2678,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3710,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1068 85),Z4154,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z2011,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,(R u121 Z1274 121),Z2226,Z2896⟩,⟨⟨(R u75 Z558 75),Z3989,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1553,Z2376,(R u57 Z3118 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4062,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u100 Z1846 100),Z2541,Z3337⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R u100 Z2054 100),Z2791⟩,⟨⟨Z404,Z3911,Z404,Z404⟩,Z1341,(R u100 Z2263 100),(R u57 Z2922 57)⟩,⟨⟨(R Z665 u69 69),Z4008,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1598,Z2395,Z3188⟩,⟨⟨Z927,Z4094,Z927,Z927⟩,(R u100 Z1870 100),Z2600,Z3467⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3816,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1168 85),Z2117,Z2823⟩,⟨⟨Z479,Z3953,Z479,Z479⟩,(R u32 (R u28 Z1412 28) 32),(R u101 Z2311 101),(R u57 Z2948 57)⟩,⟨⟨Z722,Z4026,Z722,Z722⟩,(R u37 (R u1 Z1678 1) 37),Z2424,Z3240⟩,⟨⟨Z970,Z4122,Z970,Z970⟩,(R u37 Z1908 37),Z2651,Z3564⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3861,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1214,(R Z2166 u122 122),Z2858⟩,⟨⟨Z504,Z3971,Z504,Z504⟩,(R u32 Z1511 32),Z2348,(R u57 Z3013 57)⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,Z1758,Z2465,Z3307⟩,⟨⟨(R Z1036 u92 92),Z4138,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1961 37),Z2682,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1077 21),Z4158,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z2031,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3886,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 Z1290 28),(R u100 Z2251 100),Z2903⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z3996,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,(R u32 Z1558 32),Z2380,(R u121 Z3138 121)⟩,⟨⟨Z896,Z4082,Z896,Z896⟩,(R u100 Z1851 100),Z2562,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),Z2061,Z2795⟩,⟨⟨(R Z429 u11 11),Z3916,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u75 Z1381 75),(R u100 (R u76 Z2267 76) 100),(R u57 Z2926 57)⟩,⟨⟨Z681,Z4012,Z681,Z681⟩,(R Z1604 u96 96),Z2401,(R Z3205 u122 122)⟩,⟨⟨Z932,Z4098,Z932,Z932⟩,(R u101 Z1890 101),Z2626,Z3500⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3826,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1180,Z2132,Z2838⟩,⟨⟨(R u76 Z489 76),Z3957,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1475 85),Z2329,(R u57 Z2952 57)⟩,⟨⟨(R Z749 u11 11),Z4030,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u101 (R u65 Z1704 65) 101),Z2431,(R Z3260 u123 123)⟩,⟨⟨Z982,Z4126,Z982,Z982⟩,(R u37 Z1915 37),Z2658,Z3572⟩⟩,⟨⟨⟨Z258,Z3866,Z258,Z258⟩,Z1221,Z2170,Z2869⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3975,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u32 Z1515 32),Z2358,(R Z3073 u64 64)⟩,⟨⟨(R u76 Z808 76),Z4048,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1785,Z2475,(R Z3315 u96 96)⟩,⟨⟨(R Z1040 u92 92),Z4142,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1971 37),Z2686,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1085 21),Z4162,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u100 Z2044 100),Z2765⟩,⟨⟨Z336,Z3900,Z336,Z336⟩,Z1319,Z2255,Z2909⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4000,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R u32 Z1562 32),Z2385,Z3155⟩,⟨⟨Z906,Z4086,Z906,Z906⟩,(R u100 Z1858 100),Z2583,Z3415⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z2803⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3943,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u28 Z1396 28),(R u37 Z2278 37),(R u121 Z2939 121)⟩,⟨⟨Z700,Z4016,Z700,Z700⟩,(R u32 (R u28 Z1611 28) 32),Z2411,(R Z3210 u122 122)⟩,⟨⟨Z945,Z4102,Z945,Z945⟩,(R u101 Z1895 101),(R Z2641 u123 123),Z3517⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3830,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u32 Z1191 32),Z2141,Z2842⟩,⟨⟨(R u76 Z496 76),Z3961,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1487 85),Z2336,(R u57 Z2956 57)⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,(R Z1735 u36 36),Z2435,Z3292⟩,⟨⟨Z989,Z4130,Z989,Z989⟩,(R u101 Z1936 101),Z2674,Z3613⟩⟩,⟨⟨⟨Z284,Z3874,Z284,Z284⟩,(R Z1232 u96 96),(R Z2193 u11 11),(R Z2883 u64 64)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3979,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,Z1533,Z2366,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z821 76),Z4054,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u100 Z1797 100),Z2482,Z3319⟩,⟨⟨(R u21 Z1057 21),Z4146,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u101 Z1986 101),(R u100 Z2690 100),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1064 85),Z4151,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1998 101),Z2700⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1265 121),(R Z2217 u123 123),Z2888⟩,⟨⟨(R u75 Z554 75),Z3984,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1546,Z2372,(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4059,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1808,(R u57 Z2490 57),Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1105 85),Z4167,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u100 Z2050 100),Z2771⟩,⟨⟨Z400,Z3908,Z400,Z400⟩,(R (R Z1338 u92 92) u122 122),(R u100 Z2260 100),(R u57 Z2917 57)⟩,⟨⟨Z647,Z4005,Z647,Z647⟩,Z1595,Z2391,(R Z3182 u64 64)⟩,⟨⟨Z924,Z4091,Z924,Z924⟩,(R u100 Z1867 100),(R Z2592 u122 122),Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3786,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z2813⟩,⟨⟨Z469,Z3950,Z469,Z469⟩,(R u32 (R u28 Z1405 28) 32),(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨Z715,Z4023,Z715,Z715⟩,(R u37 (R u1 Z1666 1) 37),Z2417,(R Z3235 u64 64)⟩,⟨⟨Z967,Z4119,Z967,Z967⟩,Z1905,Z2647,Z3528⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3858,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u32 Z1200 32),Z2154,Z2854⟩,⟨⟨(R u76 Z501 76),Z3967,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u32 Z1504 32),Z2345,(R u57 Z3010 57)⟩,⟨⟨Z786,Z4041,Z786,Z786⟩,(R u100 Z1753 100),(R Z2459 u64 64),Z3301⟩,⟨⟨Z1018,Z4135,Z1018,Z1018⟩,Z1958,(R u100 Z2679 100),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1069 85),Z4155,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z2019,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,(R u121 Z1277 121),Z2229,Z2900⟩,⟨⟨(R u75 Z564 75),Z3990,(R u75 Z564 75),(R u75 Z564 75)⟩,(R u32 Z1554 32),Z2377,Z3129⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4063,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1847 100),Z2547,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u100 Z2055 100),Z2792⟩,⟨⟨Z405,Z3913,Z405,Z405⟩,(R u28 Z1343 28),(R u100 (R u76 Z2264 76) 100),(R u57 Z2923 57)⟩,⟨⟨(R Z670 u69 69),Z4009,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1599,Z2398,Z3199⟩,⟨⟨Z928,Z4095,Z928,Z928⟩,(R u37 Z1880 37),Z2615,Z3488⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3820,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1169 85),Z2119,Z2824⟩,⟨⟨(R Z480 u12 12),Z3954,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u28 (R Z1418 u12 12) 28),(R u101 Z2313 101),(R u57 Z2949 57)⟩,⟨⟨Z723,Z4027,Z723,Z723⟩,(R u101 (R u65 Z1692 65) 101),Z2425,Z3257⟩,⟨⟨Z971,Z4123,Z971,Z971⟩,(R u37 Z1911 37),Z2652,Z3566⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3862,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1215,(R Z2167 u122 122),Z2859⟩,⟨⟨Z505,Z3972,Z505,Z505⟩,(R u32 Z1512 32),Z2353,(R u57 Z3014 57)⟩,⟨⟨(R u32 Z793 32),Z4045,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1763,Z2470,(R Z3312 u96 96)⟩,⟨⟨(R Z1037 u92 92),Z4139,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1962 37),(R u100 Z2683 100),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1078 21),Z4159,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R Z2034 u36 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z331,Z3896,Z331,Z331⟩,Z1296,Z2252,Z2906⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z3997,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R u32 Z1559 32),Z2381,(R u121 Z3143 121)⟩,⟨⟨Z898,Z4083,Z898,Z898⟩,(R u100 Z1855 100),Z2563,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2064,Z2796⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3940,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u75 Z1384 75),(R u76 Z2268 76),(R u57 Z2927 57)⟩,⟨⟨Z687,Z4013,Z687,Z687⟩,(R u32 (R u28 Z1607 28) 32),Z2402,(R Z3206 u122 122)⟩,⟨⟨Z934,Z4099,Z934,Z934⟩,(R u101 Z1891 101),Z2627,Z3501⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3827,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1182,Z2138,Z2839⟩,⟨⟨Z491,Z3958,Z491,Z491⟩,(R u85 Z1478 85),Z2330,(R u57 Z2953 57)⟩,⟨⟨(R u75 Z751 75),Z4031,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1712,Z2432,(R Z3262 u123 123)⟩,⟨⟨Z983,Z4127,Z983,Z983⟩,(R u101 Z1932 101),Z2660,Z3579⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,Z1224,Z2175,Z2875⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3976,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u32 Z1516 32),Z2361,Z3095⟩,⟨⟨(R u76 Z810 76),Z4049,(R u76 Z810 76),(R u76 Z810 76)⟩,(R Z1787 u36 36),Z2476,(R Z3316 u96 96)⟩,⟨⟨(R Z1041 u92 92),Z4143,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1972 37),(R u100 Z2687 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1086 21),Z4163,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z2045,Z2766⟩,⟨⟨Z346,Z3901,Z346,Z346⟩,Z1322,(R u76 Z2256 76),Z2910⟩,⟨⟨Z619,Z4001,Z619,Z619⟩,(R u32 Z1563 32),Z2386,Z3158⟩,⟨⟨Z920,Z4087,Z920,Z920⟩,(R u100 Z1859 100),Z2586,Z3449⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,(R u21 Z1145 21),(R u121 Z2093 121),Z2804⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3944,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u28 Z1398 28),(R u37 Z2284 37),(R u121 Z2940 121)⟩,⟨⟨Z705,Z4017,Z705,Z705⟩,(R u32 (R u28 Z1617 28) 32),Z2412,Z3211⟩,⟨⟨Z954,Z4114,Z954,Z954⟩,(R u101 Z1896 101),(R Z2642 u123 123),Z3519⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3831,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1192,Z2142,Z2849⟩,⟨⟨(R u76 Z497 76),Z3962,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1496,Z2340,(R u57 Z3000 57)⟩,⟨⟨Z779,Z4036,Z779,Z779⟩,(R u100 Z1749 100),Z2450,Z3293⟩,⟨⟨Z990,Z4131,Z990,Z990⟩,(R u101 Z1937 101),Z2675,Z3614⟩⟩,⟨⟨⟨Z285,Z3875,Z285,Z285⟩,Z1235,(R Z2194 u11 11),(R Z2884 u64 64)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z3980,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1536,Z2367,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z827 u96 96),Z4055,(R Z827 u96 96),(R Z827 u96 96)⟩,(R u100 Z1798 100),Z2484,Z3321⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4147,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1987 101),Z2691,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1065 85),Z4152,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z2000 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1268 121),Z2223,Z2891⟩,⟨⟨(R u75 Z555 75),Z3985,(R u75 Z555 75),(R u75 Z555 75)⟩,(R Z1547 u96 96),Z2373,(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4060,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1817,(R u121 Z2516 121),Z3331⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),Z2051,Z2778⟩,⟨⟨Z401,Z3909,Z401,Z401⟩,(R Z1339 u122 122),Z2261,(R u57 Z2919 57)⟩,⟨⟨Z648,Z4006,Z648,Z648⟩,Z1596,Z2392,(R Z3184 u64 64)⟩,⟨⟨Z925,Z4092,Z925,Z925⟩,(R u100 Z1868 100),(R Z2593 u122 122),Z3462⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3787,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1166 85),(R u121 Z2109 121),Z2814⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,(R u32 (R u28 Z1407 28) 32),(R u101 Z2307 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z718,Z4024,Z718,Z718⟩,(R u37 (R u1 Z1672 1) 37),Z2418,(R Z3236 u64 64)⟩,⟨⟨Z968,Z4120,Z968,Z968⟩,(R u37 Z1906 37),Z2648,Z3559⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3859,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1201,Z2161,Z2855⟩,⟨⟨Z502,Z3968,Z502,Z502⟩,Z1507,Z2346,(R u57 Z3011 57)⟩,⟨⟨(R u32 Z787 32),Z4042,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u100 Z1754 100),(R Z2460 u64 64),Z3302⟩,⟨⟨Z1019,Z4136,Z1019,Z1019⟩,(R u37 Z1959 37),Z2680,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4156,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z2021,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,(R u121 Z1280 121),Z2235,Z2901⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z3991,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,(R u32 Z1556 32),Z2378,(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4064,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u100 Z1849 100),Z2553,Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u100 Z2056 100),Z2793⟩,⟨⟨Z406,Z3914,Z406,Z406⟩,(R Z1367 u11 11),(R u76 Z2265 76),(R u57 Z2924 57)⟩,⟨⟨Z671,Z4010,Z671,Z671⟩,(R Z1600 u96 96),Z2399,Z3200⟩,⟨⟨Z929,Z4096,Z929,Z929⟩,(R u37 (R Z1888 u5 5) 37),Z2616,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2128,Z2829⟩,⟨⟨(R u76 Z486 76),Z3955,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1449 21),(R u101 Z2320 101),(R u57 Z2950 57)⟩,⟨⟨Z724,Z4028,Z724,Z724⟩,(R u101 (R u65 Z1698 65) 101),Z2428,(R Z3258 u123 123)⟩,⟨⟨Z972,Z4124,Z972,Z972⟩,(R u37 Z1912 37),Z2654,Z3569⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3863,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1218,(R Z2168 u122 122),Z2860⟩,⟨⟨Z510,Z3973,Z510,Z510⟩,(R u32 Z1513 32),Z2354,(R u57 Z3015 57)⟩,⟨⟨(R u32 Z797 32),Z4046,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1765,Z2471,(R Z3313 u96 96)⟩,⟨⟨Z1038,Z4140,Z1038,Z1038⟩,(R u37 Z1969 37),Z2684,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1081 21),Z4160,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u100 Z2042 100),Z2753⟩,⟨⟨Z333,Z3897,Z333,Z333⟩,(R u28 Z1302 28),(R u76 Z2253 76),Z2907⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z3998,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,(R u32 Z1560 32),Z2382,(R u121 Z3144 121)⟩,⟨⟨Z901,Z4084,Z901,Z901⟩,(R u100 Z1856 100),Z2565,Z3408⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u57 Z2067 57),Z2797⟩,⟨⟨(R u65 Z437 65),Z3941,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1389 u92 92) u123 123),(R u100 (R u76 Z2269 76) 100),(R u57 Z2928 57)⟩,⟨⟨Z694,Z4014,Z694,Z694⟩,(R u32 Z1608 32),Z2406,(R Z3207 u122 122)⟩,⟨⟨Z936,Z4100,Z936,Z936⟩,(R u101 Z1892 101),Z2630,Z3503⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3828,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1189,Z2139,Z2840⟩,⟨⟨Z492,Z3959,Z492,Z492⟩,(R u85 Z1481 85),Z2332,(R u57 Z2954 57)⟩,⟨⟨(R u75 Z756 75),Z4032,(R u75 Z756 75),(R u75 Z756 75)⟩,Z1729,Z2433,(R Z3263 u123 123)⟩,⟨⟨Z985,Z4128,Z985,Z985⟩,(R u101 Z1933 101),Z2662,Z3587⟩⟩,⟨⟨⟨Z262,Z3871,Z262,Z262⟩,Z1227,Z2191,(R Z2880 u64 64)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z3977,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,Z1519,Z2362,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u76 Z814 76),Z4051,(R u76 Z814 76),(R u76 Z814 76)⟩,(R Z1788 u36 36),Z2477,Z3317⟩,⟨⟨(R u21 Z1048 21),Z4144,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u37 Z1974 37),Z2688,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3735,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1102,Z4164,Z1102,Z1102⟩,Z2046,Z2767⟩,⟨⟨(R Z349 u69 69),Z3902,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1331,(R u100 Z2257 100),Z2911⟩,⟨⟨Z621,Z4002,Z621,Z621⟩,Z1569,Z2387,(R Z3179 u64 64)⟩,⟨⟨Z921,Z4088,Z921,Z921⟩,(R u100 Z1861 100),(R Z2588 u122 122),Z3452⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z2806⟩,⟨⟨(R u65 Z450 65),Z3945,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u28 Z1399 28) 32),(R u37 Z2290 37),(R u121 Z2941 121)⟩,⟨⟨Z709,Z4018,Z709,Z709⟩,(R u32 (R u28 Z1618 28) 32),Z2413,(R Z3232 u64 64)⟩,⟨⟨Z955,Z4115,Z955,Z955⟩,(R u101 Z1898 101),(R Z2644 u123 123),Z3521⟩⟩,⟨⟨⟨Z179,Z3833,Z179,Z179⟩,(R u32 Z1196 32),Z2143,Z2850⟩,⟨⟨(R u76 Z498 76),Z3963,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1500,Z2341,(R u57 Z3001 57)⟩,⟨⟨(R u32 Z780 32),Z4037,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u100 Z1750 100),(R Z2456 u64 64),Z3295⟩,⟨⟨(R u28 Z991 28),Z4132,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u101 Z1939 101),(R u100 Z2676 100),Z3615⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,(R u57 Z1239 57),(R Z2195 u11 11),(R Z2885 u64 64)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z3981,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,Z1543,Z2368,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z830,Z4056,Z830,Z830⟩,(R u100 Z1799 100),Z2486,Z3322⟩,⟨⟨(R u85 Z1060 85),Z4148,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1995 101),(R u100 Z2692 100),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1066 85),Z4153,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z2009,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),Z2224,Z2895⟩,⟨⟨(R u75 Z557 75),Z3986,(R u75 Z557 75),(R u75 Z557 75)⟩,(R Z1550 u96 96),Z2374,(R u57 Z3117 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4061,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u100 Z1845 100),Z2537,Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z2052,Z2790⟩,⟨⟨Z402,Z3910,Z402,Z402⟩,(R (R Z1340 u92 92) u122 122),(R u76 Z2262 76),(R u57 Z2921 57)⟩,⟨⟨Z651,Z4007,Z651,Z651⟩,Z1597,Z2394,Z3187⟩,⟨⟨Z926,Z4093,Z926,Z926⟩,(R u100 Z1869 100),Z2594,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),Z2112,Z2815⟩,⟨⟨Z478,Z3952,Z478,Z478⟩,(R u28 Z1409 28),(R u101 Z2310 101),(R u57 Z2947 57)⟩,⟨⟨Z719,Z4025,Z719,Z719⟩,(R u37 (R u1 Z1677 1) 37),Z2420,Z3239⟩,⟨⟨Z969,Z4121,Z969,Z969⟩,(R u37 Z1907 37),Z2649,Z3560⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3860,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1202 32),(R Z2164 u122 122),Z2856⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,Z1510,Z2347,(R u57 Z3012 57)⟩,⟨⟨(R u32 Z791 32),Z4043,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1756,(R Z2461 u64 64),Z3304⟩,⟨⟨Z1028,Z4137,Z1028,Z1028⟩,(R u37 Z1960 37),(R u100 Z2681 100),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z4157,Z1076,Z1076⟩,Z2025,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,Z1288,Z2250,Z2902⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3992,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,(R u32 Z1557 32),Z2379,(R u121 Z3137 121)⟩,⟨⟨Z883,Z4081,Z883,Z883⟩,(R u100 Z1850 100),Z2560,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),Z2057,Z2794⟩,⟨⟨(R u1 Z414 1),Z3915,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u75 Z1379 75),(R u100 Z2266 100),(R u57 Z2925 57)⟩,⟨⟨Z678,Z4011,Z678,Z678⟩,(R Z1602 u96 96),Z2400,Z3204⟩,⟨⟨Z930,Z4097,Z930,Z930⟩,(R u101 Z1889 101),Z2618,Z3493⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3824,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1171 85),Z2130,Z2837⟩,⟨⟨(R u76 Z488 76),Z3956,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1470,Z2325,(R u57 Z2951 57)⟩,⟨⟨(R Z747 u11 11),Z4029,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u101 (R u65 Z1703 65) 101),Z2430,(R Z3259 u123 123)⟩,⟨⟨Z980,Z4125,Z980,Z980⟩,(R u37 Z1913 37),Z2656,Z3570⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,Z1220,(R Z2169 u122 122),Z2866⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3974,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R u32 Z1514 32),Z2356,Z3052⟩,⟨⟨(R u76 Z804 76),Z4047,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1782,Z2472,(R Z3314 u96 96)⟩,⟨⟨(R Z1039 u92 92),Z4141,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u37 Z1970 37),(R u100 Z2685 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1082 21),Z4161,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u100 Z2043 100),Z2764⟩,⟨⟨Z334,Z3899,Z334,Z334⟩,Z1313,(R u100 Z2254 100),Z2908⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z3999,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,(R u32 Z1561 32),Z2383,(R u121 Z3150 121)⟩,⟨⟨Z904,Z4085,Z904,Z904⟩,(R u100 Z1857 100),Z2580,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u57 Z2070 57),Z2802⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3942,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u32 (R u28 Z1395 28) 32),Z2276,(R u57 Z2929 57)⟩,⟨⟨Z697,Z4015,Z697,Z697⟩,(R u32 Z1609 32),Z2409,(R Z3209 u122 122)⟩,⟨⟨Z943,Z4101,Z943,Z943⟩,(R u101 Z1894 101),Z2639,Z3515⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3829,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u32 Z1190 32),Z2140,Z2841⟩,⟨⟨Z495,Z3960,Z495,Z495⟩,(R u85 Z1482 85),Z2335,(R u57 Z2955 57)⟩,⟨⟨Z774,Z4033,Z774,Z774⟩,Z1732,Z2434,Z3291⟩,⟨⟨Z988,Z4129,Z988,Z988⟩,(R u101 Z1934 101),Z2665,Z3596⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3873,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1230 u96 96),(R Z2192 u11 11),(R Z2881 u64 64)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3978,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,Z1532,Z2365,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u76 Z816 76),Z4052,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u100 Z1796 100),Z2481,Z3318⟩,⟨⟨(R u21 Z1052 21),Z4145,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u101 Z1985 101),(R u100 Z2689 100),Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R u85 Z1103 85),Z4165,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u100 Z2048 100),Z2768⟩,⟨⟨(R Z352 u69 69),Z3905,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R u100 (R u76 Z2258 76) 100),(R u57 Z2914 57)⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,Z1572,Z2388,(R Z3180 u64 64)⟩,⟨⟨Z922,Z4089,Z922,Z922⟩,(R u100 Z1865 100),(R Z2589 u122 122),Z3454⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3783,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z2811⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u32 (R u28 Z1401 28) 32),(R u37 Z2291 37),(R u121 Z2942 121)⟩,⟨⟨Z712,Z4020,Z712,Z712⟩,(R (R u32 Z1630 32) u64 64),Z2414,(R Z3233 u64 64)⟩,⟨⟨Z956,Z4116,Z956,Z956⟩,(R u101 Z1901 101),(R Z2645 u123 123),Z3524⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3835,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u32 Z1197 32),Z2148,Z2852⟩,⟨⟨(R u76 Z499 76),Z3964,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u32 Z1501 32),Z2342,(R u57 Z3002 57)⟩,⟨⟨Z781,Z4039,Z781,Z781⟩,(R u100 Z1751 100),Z2457,Z3296⟩,⟨⟨Z1012,Z4133,Z1012,Z1012⟩,(R u101 Z1940 101),Z2677,Z3616⟩⟩,⟨⟨⟨Z288,Z3877,Z288,Z288⟩,(R u57 Z1248 57),(R Z2196 u11 11),Z2886⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3982,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,Z1544,Z2369,Z3105⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4057,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u100 Z1800 100),Z2487,Z3325⟩,⟨⟨(R u85 Z1061 85),Z4149,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1996 101),(R u100 Z2693 100),Z3689⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
