import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2751865 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3825655861) (lf 57731139051561) (lf 13087719478)) (node (lf 117108525670547) (lf 55531042054213) (lf 2072827) (lf 117108525670547)) (node (lf 319523) (lf 16040714439) (lf 3359031) (lf 319523)) (node (lf 15906349229) (lf 51132995575837) (lf 83572547584016) (lf 15906349229))) (node (node (lf 11074117765) (lf 136901614280873) (lf 1941739) (lf 16644595832)) (node (lf 47830433718279) (lf 56629748359175) (lf 15973728446) (lf 47830433718279)) (node (lf 125905692598437) (lf 5704933395) (lf 3457353) (lf 125905692598437)) (node (lf 62125695688745) (lf 14967038159) (lf 126454038577176) (lf 62125695688745))) (node (node (lf 40133852209157) (lf 139100906021045) (lf 16040714415) (lf 15301640288)) (node (lf 10330428900450345582600) (lf 12101532526851584983048) (lf 3514795) (lf 10330428900450345582600)) (node (lf 100617059377319) (lf 14832803989) (lf 3473751) (lf 100617059377319)) (node (lf 12550824083) (lf 107598678076773038304034852) (lf 138548935098396) (lf 12550824083))) (node (node (lf 14161191059) (lf 860289795624386718) (lf 2056419) (lf 16644923512)) (node (lf 8191210140627843072142) (lf 5436448837) (lf 3309863) (lf 8191210140627843072142)) (node (lf 128104447402149) (lf 16711852185) (lf 3457383) (lf 128104447402149)) (node (lf 34638307581975) (lf 128108608413863) (lf 1335408) (lf 34638307581975)))) (node (node (node (lf 1597573) (lf 31339772715033) (lf 128108608659625) (lf 125356540198966)) (node (lf 99516339626117) (lf 97926681079912863791333380) (lf 2056379) (lf 99516339626117)) (node (lf 1466531) (lf 53331750412361) (lf 3522871) (lf 1466531)) (node (lf 7449468967) (lf 139103053766813) (lf 138548129792016) (lf 7449468967))) (node (node (lf 2617434119) (lf 1531963) (lf 1941613) (lf 126457259802696)) (node (lf 47832446984199) (lf 98531217821735768159698950) (lf 991345) (lf 47832446984199)) (node (lf 125906229436549) (lf 14698602707) (lf 3244363) (lf 125906229436549)) (node (lf 7583703081) (lf 53332690051105) (lf 136349643374616) (lf 7583703081))) (node (node (lf 40134926082057) (lf 139100905971869) (lf 111225344864161882050265136) (lf 917600)) (node (lf 10268876937) (lf 13490512069) (lf 3244303) (lf 10268876937)) (node (lf 127004935774343) (lf 12617996332616565440534) (lf 3211615) (lf 127004935774343)) (node (lf 93089501971846011145191444) (lf 130307766132901) (lf 125354929586206) (lf 93089501971846011145191444))) (node (node (lf 29138736029715) (lf 499745) (lf 1859763) (lf 16912449648)) (node (lf 53328528793625) (lf 15906513101) (lf 3457321) (lf 53328528793625)) (node (lf 10994736881380318609442) (lf 6376104027) (lf 3244397) (lf 10994736881380318609442)) (node (lf 93696104703966975552176150) (lf 1071984270166999206) (lf 117659019165736) (lf 93696104703966975552176150)))) (node (node (node (lf 1597587) (lf 3825541145) (lf 136904835899593) (lf 136351656640566)) (node (lf 1237015) (lf 125907840311429) (lf 139105000063196) (lf 1237015)) (node (lf 55528357437477) (lf 62128917192777) (lf 3522881) (lf 55528357437477)) (node (lf 16040468655) (lf 995415378645057692) (lf 98966247473176) (lf 16040468655))) (node (node (lf 13355901063) (lf 12819325107) (lf 139104127393965) (lf 14227865684)) (node (lf 100615985488007) (lf 127008023109831) (lf 3187075) (lf 100615985488007)) (node (lf 30239724216359) (lf 51132995510293) (lf 3375445) (lf 30239724216359)) (node (lf 3557187603) (lf 15504023779) (lf 98966515908636) (lf 3557187603))) (node (node (lf 82209907429036952849072136) (lf 4228341815) (lf 958515) (lf 15301697636)) (node (lf 1286173) (lf 1695949) (lf 3408153) (lf 1286173)) (node (lf 8486285992611741450374) (lf 14967038163) (lf 3514795) (lf 8486285992611741450374)) (node (lf 93091568025198314593222676) (lf 1044961022799544484) (lf 12215148598) (lf 93091568025198314593222676))) (node (node (lf 46731190542357) (lf 680003) (lf 7852564533) (lf 46731190542357)) (node (lf 6509830173) (lf 15906480269) (lf 3244331) (lf 6509830173)) (node (lf 1532079) (lf 14698569883) (lf 3482023) (lf 1532079)) (node (lf 105015777091751) (lf 62129454243941) (lf 100067638165556) (lf 105015777091751)))) (node (node (node (lf 2483101701) (lf 101717107875993) (lf 893035) (lf 15301640259)) (node (lf 17044108140551) (lf 47834058006599) (lf 16846282943) (lf 17044108140551)) (node (lf 55528894341157) (lf 114912791199944) (lf 3293511) (lf 55528894341157)) (node (lf 12819226767) (lf 53332690001951) (lf 116558433779736) (lf 12819226767))) (node (node (lf 22541666164743) (lf 4094074909) (lf 62129856897071) (lf 125358687682646)) (node (lf 1253401) (lf 7896134315035445444742) (lf 3326211) (lf 1253401)) (node (lf 56627600613383) (lf 12544308434414017740820) (lf 3539285) (lf 56627600613383)) (node (lf 12550840499) (lf 107598678076773038304280644) (lf 117658213859356) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 12819325087) (lf 811091) (lf 15435915366)) (node (lf 86441664369572614550765582) (lf 1794255) (lf 3522841) (lf 86441664369572614550765582)) (node (lf 89464347826477860678582308) (lf 16711868629) (lf 3506533) (lf 89464347826477860678582308)) (node (lf 828761849185206420) (lf 108203214782563847118798918) (lf 15302156388) (lf 828761849185206420))) (node (node (lf 46732801187861) (lf 1728707) (lf 7986667575) (lf 46732801187861)) (node (lf 6509830161) (lf 7449747535) (lf 3391797) (lf 6509830161)) (node (lf 15906250925) (lf 53332555767885) (lf 3449251) (lf 15906250925)) (node (lf 828762948696850582) (lf 62129454243881) (lf 126455917625396) (lf 828762948696850582))))) (node (node (node (node (lf 1106053) (lf 31339772813337) (lf 62129453998121) (lf 109963377180726)) (node (lf 117110136283283) (lf 46734143692805) (lf 16980599003) (lf 117110136283283)) (node (lf 811043) (lf 16040845519) (lf 3408183) (lf 811043)) (node (lf 15906218125) (lf 68725718556701) (lf 9664462864) (lf 15906218125))) (node (node (lf 11074183301) (lf 136901614280857) (lf 1958123) (lf 16912449603)) (node (lf 47832447000599) (lf 56630687948871) (lf 137454927200446) (lf 47832447000599)) (node (lf 99517145063557) (lf 5839151123) (lf 3490121) (lf 99517145063557)) (node (lf 7583703087) (lf 14967038111) (lf 10201423896) (lf 7583703087))) (node (node (lf 22541666230281) (lf 139100906021021) (lf 1076488969238724782) (lf 15435874400)) (node (lf 10268893333) (lf 12101532530700077023240) (lf 3547567) (lf 10268893333)) (node (lf 127005338443943) (lf 990909030104334484) (lf 3490135) (lf 127005338443943)) (node (lf 6863008549520194945170) (lf 130307766132963) (lf 92369580261406) (lf 6863008549520194945170))) (node (node (lf 14161207443) (lf 4228358177) (lf 2056403) (lf 16912449643)) (node (lf 18144022470681) (lf 7315529805) (lf 3375401) (lf 18144022470681)) (node (lf 8560081976655523119240) (lf 16711753881) (lf 3506535) (lf 8560081976655523119240)) (node (lf 93694038668630720082395158) (lf 127008828350631) (lf 16644333688) (lf 93694038668630720082395158)))) (node (node (node (lf 1335431) (lf 3825639465) (lf 136904835915977) (lf 126456051843126)) (node (lf 117108525670533) (lf 125907840344261) (lf 16846119099) (lf 117108525670533)) (node (lf 1859747) (lf 62127843434569) (lf 3244349) (lf 1859747)) (node (lf 7449600047) (lf 139103053717709) (lf 85772107743256) (lf 7449600047))) (node (node (lf 4764917767) (lf 8254906427) (lf 110016824881924623630434348) (lf 13422649416)) (node (lf 100615582834835) (lf 127007486189767) (lf 991329) (lf 100615582834835)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 3260747) (lf 6641602578041397330052)) (node (lf 1466419) (lf 6510338129) (lf 138548666662936) (lf 1466419))) (node (node (lf 9887797121271134789636) (lf 139100905906333) (lf 974965) (lf 16643981408)) (node (lf 12416458905) (lf 8560226109437932765320) (lf 3490065) (lf 12416458905)) (node (lf 127005875364007) (lf 12618104422856248672278) (lf 3318163) (lf 127005875364007)) (node (lf 93091568025198314593337380) (lf 130307497435301) (lf 10604118046) (lf 93091568025198314593337380))) (node (node (lf 46730922074131) (lf 11806195463340117327904) (lf 1728691) (lf 46730922074131)) (node (lf 6509830175) (lf 14832738501) (lf 3506473) (lf 6509830175)) (node (lf 1433773) (lf 6376087635) (lf 3342701) (lf 1433773)) (node (lf 93696104730989123407757334) (lf 1044962122311188646) (lf 11275075624) (lf 93696104730989123407757334)))) (node (node (node (lf 873787397950718084) (lf 101717107974313) (lf 136904835899561) (lf 138550679928886)) (node (lf 17044108140563) (lf 125908377182341) (lf 139105000063164) (lf 17044108140563)) (node (lf 29139809902597) (lf 53331750363153) (lf 3547567) (lf 29139809902597)) (node (lf 12819226791) (lf 1826911) (lf 100065759117336) (lf 12819226791))) (node (node (lf 13356032135) (lf 9224227824150620029082) (lf 1067481769849749676) (lf 14227996756)) (node (lf 118208171532423) (lf 118211393151111) (lf 3227907) (lf 118208171532423)) (node (lf 56628003282983) (lf 12544308438262509879364) (lf 3391829) (lf 56628003282983)) (node (lf 3959873587) (lf 8634112179769926238370) (lf 100066027552796) (lf 3959873587))) (node (node (lf 82209907429036952849055752) (lf 4228309039) (lf 974947) (lf 15772450916)) (node (lf 51129237069845) (lf 1679555) (lf 3424537) (lf 51129237069845)) (node (lf 1384489) (lf 14967038151) (lf 3375461) (lf 1384489)) (node (lf 103916265447589) (lf 1062977070777794724) (lf 1597603) (lf 103916265447589))) (node (node (lf 29138736029701) (lf 811075) (lf 7852433461) (lf 29138736029701)) (node (lf 2214797329) (lf 1695823) (lf 3309867) (lf 2214797329)) (node (lf 1532067) (lf 1810525) (lf 3359091) (lf 1532067)) (node (lf 100617327796375) (lf 57731273498697) (lf 117659824472116) (lf 100617327796375)))) (node (node (node (lf 2483200005) (lf 136901614297257) (lf 909419) (lf 15302418532)) (node (lf 30238650343447) (lf 56630151028807) (lf 16779165918) (lf 30238650343447)) (node (lf 55528894275589) (lf 1728595) (lf 3342663) (lf 55528894275589)) (node (lf 16040583343) (lf 12913153249393756454942) (lf 117657945423896) (lf 16040583343))) (node (node (lf 40133852209159) (lf 8389107765) (lf 16040911055) (lf 15772336214)) (node (lf 10330428900450345598996) (lf 1646665) (lf 3350935) (lf 10330428900450345598996)) (node (lf 56628540203047) (lf 12544308438262509764628) (lf 3359063) (lf 56628540203047)) (node (lf 12148170899) (lf 107598678076773038304280612) (lf 10469769244) (lf 12148170899))) (node (node (lf 1543675923) (lf 12819292335) (lf 811059) (lf 15435956326)) (node (lf 122606352326807) (lf 1794243) (lf 3440927) (lf 122606352326807)) (node (lf 89464347826474012186542088) (lf 16711868617) (lf 3539301) (lf 89464347826474012186542088)) (node (lf 846776247694688404) (lf 108203214782563847118798886) (lf 15436374118) (lf 846776247694688404))) (node (node (lf 46732801122309) (lf 1859779) (lf 2039929) (lf 46732801122309)) (node (lf 88521357631633) (lf 6375989319) (lf 3473717) (lf 88521357631633)) (node (lf 12684992677) (lf 68725987057749) (lf 3219847) (lf 12684992677)) (node (lf 855785096552431766) (lf 57731273269289) (lf 12080472116) (lf 855785096552431766))))) (node (node (node (node (lf 1204357) (lf 3825655849) (lf 108807751488355205487591464) (lf 117659958689846)) (node (lf 99516339658901) (lf 55531042086981) (lf 16980598971) (lf 99516339658901)) (node (lf 1351843) (lf 16040714383) (lf 3473719) (lf 1351843)) (node (lf 1433647) (lf 105181121531399715726917660) (lf 125353990062096) (lf 1433647))) (node (node (lf 13221666949) (lf 136901614182553) (lf 1925347) (lf 13422559304)) (node (lf 47832446984211) (lf 56630687883271) (lf 1024113) (lf 47832446984211)) (node (lf 125905424130181) (lf 14698586323) (lf 3539273) (lf 125905424130181)) (node (lf 3288703017) (lf 14966972575) (lf 15771828248) (lf 3288703017))) (node (node (lf 40133852274697) (lf 103915996946589) (lf 7584211053) (lf 876640)) (node (lf 12416393367) (lf 12101532530700077006856) (lf 3383707) (lf 12416393367)) (node (lf 100616656707719) (lf 1761367) (lf 3539287) (lf 100616656707719)) (node (lf 1482805) (lf 130307497681093) (lf 100066161770526) (lf 1482805))) (node (node (lf 14161240211) (lf 516145) (lf 2056371) (lf 16913358972)) (node (lf 2214846493) (lf 6241755205) (lf 3408169) (lf 2214846493)) (node (lf 385069) (lf 117661972889752) (lf 3539303) (lf 385069)) (node (lf 93696104730989123407855654) (lf 131407143297191) (lf 16912449571) (lf 93696104730989123407855654)))) (node (node (node (lf 1597575) (lf 3825639449) (lf 136904835915945) (lf 12214689846)) (node (lf 117110136348821) (lf 125908377215173) (lf 2072701) (lf 117110136348821)) (node (lf 1351717) (lf 53331750395977) (lf 3440961) (lf 1351717)) (node (lf 11879702695) (lf 139103053717661) (lf 86871619387416) (lf 11879702695))) (node (node (lf 4765048839) (lf 12819341499) (lf 139104127590605) (lf 13422690376)) (node (lf 100615985504407) (lf 127008023060679) (lf 925793) (lf 100615985504407)) (node (lf 8412490009117514285188) (lf 8043744303020015894674) (lf 3293515) (lf 8412490009117514285188)) (node (lf 3691421747) (lf 12986944728738600452128) (lf 86871887822876) (lf 3691421747))) (node (node (lf 9961593105863934074886) (lf 851282596235411612) (lf 958563) (lf 16912449632)) (node (lf 6789122479188201341064) (lf 647245) (lf 3178773) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 12618104419007622332438) (lf 3375457) (lf 127005875298439)) (node (lf 93091568025198314593337364) (lf 1062977070778040516) (lf 138549069316126) (lf 93091568025198314593337364))) (node (node (lf 46732801122323) (lf 565315) (lf 137454121795762) (lf 46732801122323)) (node (lf 2214830105) (lf 15906480325) (lf 3522857) (lf 2214830105)) (node (lf 1417379) (lf 14967087323) (lf 3285391) (lf 1417379)) (node (lf 93696104730988573316399126) (lf 1071984270166769830) (lf 11275206696) (lf 93696104730988573316399126)))) (node (node (node (lf 1089541) (lf 101717107974297) (lf 136904835670185) (lf 786499)) (node (lf 30238247673875) (lf 7822338331541218279556) (lf 139104999932092) (lf 30238247673875)) (node (lf 55528894308389) (lf 62127843385361) (lf 3178821) (lf 55528894308389)) (node (lf 11745419407) (lf 53332690034775) (lf 13087473688) (lf 11745419407))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 1135037413930401964) (lf 138552693194836)) (node (lf 7895918115861830975622) (lf 127008023044231) (lf 3252619) (lf 7895918115861830975622)) (node (lf 30239321546759) (lf 12544200348022960848916) (lf 3473749) (lf 30239321546759)) (node (lf 3691405331) (lf 1876069) (lf 109961632350236) (lf 3691405331))) (node (node (lf 7674638247921714299016) (lf 4228309023) (lf 974931) (lf 15301738596)) (node (lf 8117288054694580748428) (lf 1794253) (lf 3473689) (lf 8117288054694580748428)) (node (lf 26940786663461) (lf 14967038103) (lf 3391845) (lf 26940786663461)) (node (lf 846777897163571364) (lf 1892455) (lf 786467) (lf 846777897163571364))) (node (node (lf 46730922074117) (lf 1614019) (lf 7986798679) (lf 46730922074117)) (node (lf 53328528744465) (lf 5436465223) (lf 3326251) (lf 53328528744465)) (node (lf 1053944579064430754) (lf 53332555817045) (lf 3391859) (lf 1053944579064430754)) (node (lf 855785096552530086) (lf 57731273498665) (lf 12080382004) (lf 855785096552530086)))) (node (node (node (lf 4630683653) (lf 136901614297241) (lf 876643) (lf 917571)) (node (lf 47830836387863) (lf 56630687899719) (lf 16779165886) (lf 47830836387863)) (node (lf 88255274378863047984037892) (lf 5839167571) (lf 3375433) (lf 88255274378863047984037892)) (node (lf 16040452239) (lf 14967070935) (lf 10201333784) (lf 16040452239))) (node (node (lf 40134925950983) (lf 95509714816837451367415836) (lf 16040911023) (lf 14362214486)) (node (lf 10330428896601853558792) (lf 44535120453701) (lf 3416479) (lf 10330428896601853558792)) (node (lf 56628540137479) (lf 14832804051) (lf 3408215) (lf 56628540137479)) (node (lf 12550856883) (lf 107598678058756990325784612) (lf 125354795368476) (lf 12550856883))) (node (node (lf 10134659219) (lf 12819292319) (lf 679987) (lf 917611)) (node (lf 122606218076311) (lf 1053962173398220994) (lf 3490079) (lf 122606218076311)) (node (lf 89464347826477860678582280) (lf 16711868569) (lf 3359079) (lf 89464347826477860678582280)) (node (lf 846777897163456660) (lf 108203214755541699262988326) (lf 1925283) (lf 846777897163456660))) (node (node (lf 83417800140907063963435012) (lf 1613893) (lf 16712007864) (lf 83417800140907063963435012)) (node (lf 88521290514576) (lf 16040730831) (lf 3506485) (lf 88521290514576)) (node (lf 11611185293) (lf 53332555767837) (lf 3416479) (lf 11611185293)) (node (lf 855784546461073558) (lf 62129454227529) (lf 12080513076) (lf 855784546461073558))))) (node (node (node (node (lf 1335429) (lf 3825655833) (lf 136904835916005) (lf 12214599734)) (node (lf 99516071190661) (lf 55531042021381) (lf 2056411) (lf 99516071190661)) (node (lf 1368227) (lf 1712209) (lf 3506487) (lf 1368227)) (node (lf 4228243495) (lf 139103053766869) (lf 9664593936) (lf 4228243495))) (node (node (lf 13221798021) (lf 833265998702641304) (lf 2056427) (lf 125357748158536)) (node (lf 47832447049751) (lf 98531217785703672605851654) (lf 1024097) (lf 47832447049751)) (node (lf 125906229502117) (lf 14295916691) (lf 3195211) (lf 125906229502117)) (node (lf 62125695672361) (lf 1004422578034032798) (lf 10201464856) (lf 62125695672361))) (node (node (lf 40134926016521) (lf 139100905971885) (lf 62129856946257) (lf 1925216)) (node (lf 10805780629) (lf 114912455614661) (lf 3244301) (lf 10805780629)) (node (lf 127005875314855) (lf 12618104422856248672326) (lf 3277149) (lf 127005875314855)) (node (lf 29140480991253) (lf 130307766132933) (lf 10603986974) (lf 29140480991253))) (node (node (lf 1220629) (lf 516129) (lf 1859795) (lf 16643981424)) (node (lf 2214846489) (lf 7315628109) (lf 3424553) (lf 2214846489)) (node (lf 483375) (lf 1794139) (lf 3211625) (lf 483375)) (node (lf 93696104730989123407855638) (lf 1071984270166999238) (lf 100066832859176) (lf 93696104730989123407855638)))) (node (node (node (lf 1335443) (lf 31339638497305) (lf 128108608430249) (lf 12214730806)) (node (lf 7822122132367603810436) (lf 125907571875973) (lf 139105067180221) (lf 7822122132367603810436)) (node (lf 29140078370853) (lf 62127843418185) (lf 3506497) (lf 29140078370853)) (node (lf 12819243183) (lf 139103053652125) (lf 10939990040) (lf 12819243183))) (node (node (lf 11208417415) (lf 12685107379) (lf 139104127590573) (lf 138551887888456)) (node (lf 100615582834823) (lf 127007083520135) (lf 3162371) (lf 100615582834823)) (node (lf 1368103) (lf 1744981) (lf 3342667) (lf 1368103)) (node (lf 3959857203) (lf 6913040483) (lf 10940022812) (lf 3959857203))) (node (node (lf 9961593105864873598982) (lf 1564735) (lf 958547) (lf 126459138850916)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 3375385) (lf 102815008792731)) (node (lf 6715398561535624495238) (lf 12618104422856248573974) (lf 3473761) (lf 6715398561535624495238)) (node (lf 93091568007182266614972436) (lf 1062977070778040484) (lf 12080930868) (lf 93091568007182266614972436))) (node (node (lf 29139004497941) (lf 581699) (lf 7852564565) (lf 29139004497941)) (node (lf 53328528777241) (lf 15906611405) (lf 3195179) (lf 53328528777241)) (node (lf 1532077) (lf 14832853203) (lf 3457393) (lf 1532077)) (node (lf 101717107957911) (lf 1908841) (lf 138549740404776) (lf 101717107957911)))) (node (node (node (lf 1409359877) (lf 136901614297269) (lf 1049465172316979368) (lf 1597536)) (node (lf 47830433718291) (lf 1630279) (lf 139104060407996) (lf 47830433718291)) (node (lf 55528088969221) (lf 114912724066449) (lf 3211591) (lf 55528088969221)) (node (lf 16040452263) (lf 53332690001999) (lf 109961363914776) (lf 16040452263))) (node (node (lf 1122313) (lf 4094074925) (lf 1957999) (lf 14362083414)) (node (lf 7896026205551422750854) (lf 8486466157489772093634) (lf 3293443) (lf 7896026205551422750854)) (node (lf 56628540153895) (lf 12544308438262509879316) (lf 3490133) (lf 56628540153895)) (node (lf 12282405043) (lf 57731139018789) (lf 116558702215196) (lf 12282405043))) (node (node (lf 7674638256168252850312) (lf 12819325111) (lf 974899) (lf 138553766936676)) (node (lf 86441664369572614550798358) (lf 1695939) (lf 3490073) (lf 86441664369572614550798358)) (node (lf 57727112241161) (lf 999917328870719638) (lf 3457381) (lf 57727112241161)) (node (lf 846777897163571348) (lf 57731273252903) (lf 1335392) (lf 846777897163571348))) (node (node (lf 46732801155093) (lf 1630403) (lf 7986798647) (lf 46732801155093)) (node (lf 6509830169) (lf 6376005711) (lf 3375413) (lf 6509830169)) (node (lf 7315267629) (lf 51133398294557) (lf 3252619) (lf 7315267629)) (node (lf 855785096552530070) (lf 62129454243913) (lf 125356405981236) (lf 855785096552530070)))) (node (node (node (lf 11074084997) (lf 101716973658265) (lf 1007723) (lf 1597552)) (node (lf 30238247673863) (lf 47833655336967) (lf 16779034814) (lf 30238247673863)) (node (lf 99517413531813) (lf 6107603027) (lf 3408201) (lf 99517413531813)) (node (lf 3288719401) (lf 14967070879) (lf 125354526933016) (lf 3288719401))) (node (node (lf 22541666164741) (lf 103916399665309) (lf 131407143362735) (lf 138552827412566)) (node (lf 10330428900450345598984) (lf 12101532530700077023300) (lf 3482023) (lf 10330428900450345598984)) (node (lf 88858040197222780681601030) (lf 117112149942421) (lf 3424599) (lf 88858040197222780681601030)) (node (lf 12282388627) (lf 107598678076771388835266596) (lf 10469900316) (lf 12282388627))) (node (node (lf 12013707411) (lf 12819226783) (lf 111830139851395718072385586) (lf 1925232)) (node (lf 8191210140627843104918) (lf 1679437) (lf 3227941) (lf 8191210140627843104918)) (node (lf 89464347826477860678565896) (lf 16711852233) (lf 3408231) (lf 89464347826477860678565896)) (node (lf 1499191) (lf 108203214782563847118569510) (lf 917539) (lf 1499191))) (node (node (lf 99516339626131) (lf 46734412161093) (lf 2056315) (lf 99516339626131)) (node (lf 303139) (lf 14966972615) (lf 3522869) (lf 303139)) (node (lf 15906218149) (lf 68725987057693) (lf 3383707) (lf 15906218149)) (node (lf 1515577) (lf 62129454227497) (lf 138550545711156) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a335c29d068d 0x7da336c2a3072e 0xc741a5466f836e 0x19ce2be85548ce3) (w 0xd261a784550691 0x2fc26784c50a76 0xd2233ac399069f 0x1dc0e646778732)) (q (w 0x14ea33cc1ad08e6 0x19f628e867b8afe 0x141c1ee845b03d1 0x150c25f84c10ac2) (w 0xfec09b83490a82 0x140225fc479053a 0x1a06267867f8afe 0x1dc0d680bb03ce))) (q (q (w 0xe401f80008d07 0x1a1e05180ba8d0b 0xd2a344c67b099d 0x79a345c45708ba) (w 0x1242346c0a7035a 0xc7419b468f8902 0x19de04e86768d23 0x1892349c3af07b1)) (q (w 0x167434ac64b06c6 0x14ec2bf85308d2f 0x1a6e24084948d33 0x117a34ec6990671) (w 0x15022b9c4c50ae6 0x7ea34fc5610ae2 0x9740fb46a184ba 0x1a962be85328d47)))) (q (q (q (w 0x165c2cf84110b51 0x13e0b2804e8b53 0x7920b2c4810925 0x11440e446a78a02) (w 0x119424941c983a2 0x1aa60dd81d683a3 0xcd619a844f0675 0x13d219dc2350929)) (q (w 0xef227ac1690976 0x92424a46ab88b6 0x1abe2be84f88d5b 0x18862f186210025) (w 0x14dc358c55109f9 0xce435ac1cf0d67 0x155c2b885348d6f 0x1aee1de83390d73))) (q (q (w 0x5d235ec24903ad 0x154429b425784ae 0x1b06110847c8d7f 0x1572361c429092d) (w 0xe2416e455d8afe 0x1b1e22e83388d8b 0x1af2279c4f302d1 0x15f427246bd836e)) (q (w 0x15e428646c989f2 0x122c23644e789ce 0x1b2e22e81cc8917 0x562366c0eb0b19) (w 0x120424d46cf821a 0x1b4e25385ab0da3 0x13c436ac5770965 0x5fc21a46d78002))))) (q (q (q (q (w 0x5d236cc3cd07a2 0x14a236dc241048e 0x1b5616780010daa 0x1b4a36ec1b703b1) (w 0xd7c1ac82b905fe 0x1b4e1f2803304ee 0x1b7e299857d0a3d 0x6b40f246e1857e)) (q (w 0x5d2372c2010dc7 0x1b12373c2430496 0x4541de46c5871e 0x12e625d84b88dd3) (w 0x155419984590771 0x147c25dc4bd0a66 0x1bae0de846c8aab 0x141c376c5510a85))) (q (q (w 0x1aa603f86a88ddf 0x1bc61ff811502b1 0x1af2379c1bd02e9 0x120c23646bd8112) (w 0xdf403c83368deb 0x10c40ba46f788e6 0x1254241848505ba 0x1b1636286e7092e)) (q (w 0x150c26085070dc9 0x1b961278479068e 0xc7437282210b21 0x64c2cd8593029e) (w 0x12741a981f10726 0xa5c240847d0936 0x166e019812f020e 0x16642cd84a70b55)))) (q (q (q (w 0x16661f283e10da6 0x166e18e8479068d 0x12822d5c3530935 0x1bbc1a446d386a6) (w 0x1a3623c868c8dcb 0x5d237cc35f0c65 0x1bbc0f444898912 0x28c0d683490df7)) (q (w 0x19d604e86748dfb 0x13ac291c5510a45 0x136626184d88dff 0x1c0610682070be1) (w 0x16c2381c2810665 0x12cc00045b180e2 0x13143534705896a 0x73c22e83368d4f))) (q (q (w 0xb02383c4f90a66 0x33c06f47098802 0x37e02180be819f 0x1c22245c3290915) (w 0x6dc0ea47098092 0x13b626184ec8e17 0x1422386c52502ba 0x50c0ba45098986)) (q (w 0x80c0d681ce8e1f 0x130c27f471180ee 0x13fe36b81688987 0x1c1a36bc2170db9) (w 0xf4236ec077041e 0x1b7419a810d04fa 0x5a236ec0770a66 0x100432a471389e2)))))) (q (q (q (q (q (w 0x14a629482ce8e2b 0x8fe122823f02e9 0xafa122c5710add 0x16aa2b7c28107fa) (w 0x1c5e1f285ab8902 0x1c5c38cc4ad0cd1 0x13e42be84d08e2f 0x1c5e25387168e37)) (q (w 0x73a378c1a90de1 0x11cc27c85330d8e 0x1c7e33984e48e3b 0x75a390c02303ad) (w 0x1dc0e7417b82f6 0x1b142df472388e6 0x14862b885208e4b 0x1c2a2d8c0770b61))) (q (q (w 0xc6402c4727842e 0xc6621783ce80b3 0x2394c6a509a1 0x184a395c4b1095e) (w 0x14cc19b472d840e 0x1344237872f897a 0x3bc1e880c10cae 0xd942e082c906fa)) (q (w 0x1b5c3938067047e 0xf8c1f081070296 0xc74332832f0b32 0x2fa11fc7170c7e) (w 0x14ec26284cf01ee 0x1cc623c80a3069a 0x166414b823f0c26 0x8fe38b863f063a)))) (q (q (q (w 0x44432b82c907a1 0x12cc25a84f102d2 0x7a40d981b50d0a 0xd342a184c10a0e) (w 0x53c23c80a3030a 0x4bc08382970c26 0x188c2f286630066 0x124317810d063a)) (q (w 0x85c23e47338bde 0xf8c1f087330e6b 0xf84086823f0d82 0x8fe38b863f0b32) (w 0x19a436c83ff0cad 0x694163831702b2 0x13c407d816900ae 0x12cc03884b50b82))) (q (q (w 0x2ec2e6862f0b12 0x10c3428195031a 0x3dc12982550092 0x11f411085ef029e) (w 0x7ac0f481b3036a 0x130426784e30a0e 0xd3429d8543098a 0xa5c30984790146)) (q (w 0xf84019812f020e 0x1794332866307c6 0x10e01b831d0c46 0x1cc202bc3e10e69) (w 0x8fc02b86130086 0x18fc18e8599052e 0x19ec27b40438e2e 0x11e40518711069a))))) (q (q (q (q (w 0x13a202bc473063a 0x8fe26a818d8ae2 0xa5c1a383930941 0x1bc433442c787ca) (w 0x12bc25885150512 0xfc04b83790002 0xce418bc0490072 0x14dc06080bb066e)) (q (w 0x12f426084d109ca 0x115c39184f909fa 0x11cc18e86230bca 0x2ea257c0f700ee) (w 0x1c1c38e80c1062e 0x131425e84cf09c6 0x12bc163853b0a7a 0x51c0f885ef01ee))) (q (q (w 0x4bc14b80570c26 0x11cc18e86230bca 0x93c250405780ee 0x28c37e86830726) (w 0x17bc0a3861308f2 0xb241e88657022a 0xf84097829706ca 0xcbc2cc83e307ca)) (q (w 0x10c2ff87170c7e 0x1a241a642c7821a 0xc7423c80a30d0e 0x15c07b82c68593) (w 0x1c5c31f80430bfe 0x10e1f0847d0b32 0x17ba02bc1470e59 0x166402180570422)))) (q (q (q (w 0x15e37d834c8087 0x1222163c4c30e45 0x1ca405d4317884e 0x27c05f4427866e) (w 0x81c10885e68913 0x10e2538042895f 0x12c61f081ff08f9 0x18e2259c0e90ce9)) (q (w 0x11cc36e8707022a 0x15e426944b580ee 0x9540f544bd8a1a 0x120424e44c188f2) (w 0x18f4051860e89a7 0x13a638b8599095a 0x13a4278c1f109a5 0xf84021847d07ca))) (q (q (w 0x13442be84b489d3 0x16c42dc80bb06fa 0x85c2f486c50be6 0x11f408381470296) (w 0x115c0f144b58c76 0x7ae12781e383d6 0x4bc25a84d30c0a 0x13e61c986d0896b)) (q (w 0x14ec27484b50692 0xf9414b82770a02 0xd9415584b107c6 0xcbc38b83e10086) (w 0x183a1f1c59901ee 0x11f427884b5895a 0x13a61f0804307ca 0x134c03881930e49))))))) (q (q (q (q (q (q (w 0x12b431e865f0d0e 0xf8c26284cf09d2 0xf94083827701ee 0xd9415585990962) (w 0x10e19787170086 0x16fa1f1c1810499 0xbfc36844b180de 0x9dc37c84e98572)) (q (w 0xf9401984ad068a 0x16ac31e40438086 0x10e02183e5095a 0xf42278c4790df9) (w 0x129c38c450d8526 0x7a2021c0430b13 0x732262c4c50a02 0x112c2ccc4d70d62))) (q (q (w 0xc9c0df846c8b73 0x179625685fc837f 0x10c1f0847d0446 0x15442ac83c08bcf) (w 0x8741f0847c8bd3 0x15fc27145ef8086 0x1c5c27445018a02 0xd8c1f2803304ee)) (q (w 0x11e402b44e98086 0x38405385cc80af 0x64c18e82ff00ae 0x18fc31a82b9032a) (w 0xd8c06580c5029e 0x7fc112835d06c2 0x13a430981ad08fa 0x9dc14b8107025e)))) (q (q (q (w 0x179c02183e10066 0xd8c15c40438bde 0x7b4377834c832b 0x129c02141ed88f2) (w 0x128417f81948087 0x53a0cac2770da6 0x64c23e821d044a 0x6560198107032a)) (q (w 0x193417fc4a50c91 0x64c2e6c4d309d3 0xce0198107029e 0x13a22f3c4a50c99) (w 0x129431e45ef8902 0x18dc27885f48be7 0x126c1c9859d0c0e 0x7fc14b812f0bde))) (q (q (w 0xf9402180330d82 0x16ac274403387c2 0xce02183e50066 0xf9401981f10b99) (w 0x6541f0847d0086 0xf3a019c3e507c2 0xf861e8819585da 0xa040ae86ff0581)) (q (w 0x114c1dc43e58092 0x16ae2bf855289e3 0x73c2e6c45b0775 0x57411f80c08bdf) (w 0x5722ffc0490806 0x184e20186058092 0x2d6007800b0169 0x16ca311c45907b1))))) (q (q (q (q (w 0xc5416145b380e2 0x18ee36f82c48c5f 0x18fe0db87210e4d 0x198e3388699066d) (w 0x752332c46f0671 0x19d60b781b9025a 0xb02342c57d0abd 0xec41f4467d8cfa)) (q (w 0x15442b183dc8d63 0xd340f6854308b6 0x1ae41dc41ed88ea 0x158e21484928a87) (w 0x14ca2b0c5710ac1 0x17a429b45338d0a 0x155e2b885568a6f 0x75a2b8c08503b9))) (q (q (w 0xdcc033849508ca 0xf022f4c3330672 0x75c08684650ac6 0xa74316456383ba) (w 0x16ac29d46858c7a 0xa74140834d077a 0xc5416245ab875e 0x12e625c80008d8b)) (q (w 0x172a369c0470589 0x95a36ec60f014e 0x34c06b425784b6 0x14c426d83390666) (w 0x14ec29f857f0af2 0x11bc18e82810696 0x12740cb81f481a7 0x7e206bc48104b6)))) (q (q (q (w 0x64e0db866f0326 0x91c12080d702e9 0x14ee1d783da89b7 0x2da0bdc17b03b1) (w 0x1442001c0050006 0x95c33740b78a26 0xa741d783dc8a23 0x34e07280d28a27)) (q (w 0x136a072c4750a25 0xc7433144db836e 0x14de29b83328a27 0x127a29fc2110b21) (w 0x15e618b817504b2 0x414010817d0259 0x5f608481c28043 0xada0e1c4230885))) (q (q (w 0x9ec1d942b784ee 0xae613b82b884f7 0xa5213cc2790659 0x41c0a7429584ea) (w 0x5460838150829f 0x10d2196c4210865 0x41409643b38842 0x4ae082812a825b)) (q (w 0x4fa210c4190855 0x9b4144413f8202 0xaa613782a88513 0x472153c26f054d) (w 0x80c33c411d81fe 0x10ae23987108847 0x392219c2170c7d 0x11d433540e587e6)))))) (q (q (q (q (q (w 0x110e23a866c886b 0x19d2260c0a70981 0x80c341417382e6 0xf9620083e48aff) (w 0x22d5c4750b55 0x13bc0b44001896e 0x12de29382ce82d3 0xb3a277c52b059d)) (q (w 0x14bc16745278a5a 0x15f42ba845e859f 0x132e2a884ca88bf 0x137226bc55109ad) (w 0x15ec0b444dd8aa2 0x12de2bd84b682d3 0x13ba26fc57709bd 0x152c28c44ef8ada))) (q (q (w 0x62a580008a33 0x4a293c54b0a4d 0x9d400942d785ae 0x9de13b801284eb) (w 0x4a169c2d30025 0x186c00942db85b6 0x14b630f80128a57 0x4a297c6010025)) (q (w 0x185c009454b8b2a 0x4600882dc8027 0xb722a8c5d305b9 0x3416e40098012) (w 0xb762ee8550801b 0x14aa13dc10b04f5 0x1784296452b8bb2 0x14be2e8852e8a5b)))) (q (q (q (w 0x4a2a5c58f0a95 0xfcc2d540138bae 0x15b608a85ee8aa3 0x15d608a86ab0395) (w 0x15de0d881af09fd 0x15ee0e481cd0226 0x7640bd801f0259 0x1abc3398574803f)) (q (w 0x44310417b88e2 0x15d63308009001a 0x15f612a80a703cd 0x12522cac50903cd) (w 0x174e19685ab8302 0x9822eec25703ed 0x1204368849f0336 0xc8c14f87048bdf))) (q (q (w 0x762191c34b0692 0x1242300c1b70246 0x8c0ea45d38ba6 0x1b52011c1730372) (w 0xcd20b9c321063e 0x1ca419a461780e2 0x1c430fc0c10c37 0x5fc196462186fa)) (q (w 0x732330c38f0c7f 0x198e35786a50d8e 0x4ce099813909fd 0x75a335c481093d) (w 0x1c12011c1b90046 0x4dc29d466d812a 0x2fc0f0815c8a77 0x45c0d984fe8ceb))))) (q (q (q (q (w 0xb3a27fc15b03ca 0x136433a467986ea 0x27c25c467589da 0x30405f807500d6) (w 0x1aae0da81e68d07 0xdd419946c7812a 0x1b7e1d1866a8dab 0x15d2378c42902c9)) (q (w 0x11540f34575873a 0x1a9433f833708ba 0x26c05d84d1099e 0x1bf608681da8df3) (w 0x125237fc4850929 0xa0416242ef85de 0x4d40f447078092 0x19b604f866c8e23))) (q (q (w 0x19aa0bbc1770841 0x10741dd471784ba 0x40407f815a8e33 0x1c7601583dc8203) (w 0x1c8601f80750181 0x127a014c0290e39 0x120412e871d8746 0xb8e17181768e47)) (q (w 0x1252392c3af0771 0x172a396c1db08ca 0x5dc1e047318746 0x1cde21484908e67) (w 0x12416147398902 0x1c6620c87188587 0x122239dc02704e9 0x3429540398072)))) (q (q (q (w 0x1cea244c0090022 0x10741dc452b820a 0x694279473b8832 0x12ac333473d833e) (w 0x11dc29d473f895a 0xef438f815a8a77 0x1b1a3a0c3af026e 0x4b438546c78d02)) (q (w 0x4b235ec6bd0492 0x10ce10b870b0866 0x13540c6826502b9 0x1d1623083e88e87) (w 0x78a2b2c5090ac9 0x2fa340c0bf0d02 0x1b1e33687050d8e 0xc34293831f0da9))) (q (q (w 0x574383873d0612 0x1354352818d0a42 0xa04200846f09a2 0xaa418487068a4f) (w 0xf9433a87410a4a 0x146c38982650222 0xe439086830cda 0x1c1a132c527017e)) (q (w 0x19cc29083b905c6 0x6cc0f285030a0a 0x45c36385690e26 0x11bc1d784770e82) (w 0x1a0404f82810802 0x6cc35384e285c7 0x444171871302ba 0x10043a081170d8e)))))))) (q (q (q (q (q (q (q (w 0x1a0404f846f0502 0x139c13541b388ee 0x59c0cf823d02ba 0x444363850b0366) (w 0x11bc23b8741022e 0x1a0404f82810802 0x40438f83bc82cf 0x57a07fc0ff0206)) (q (w 0x14640b4873d0222 0xb0418482a90a2e 0x13540c685210e0e 0x3fc12881e1017e) (w 0x4dc23784010502 0x1a02080c1350262 0x19cc39d41038136 0xdd42aa87088223))) (q (q (w 0x15ac16782a902ee 0x1004140846f0a36 0x40e12a81028263 0x3fc128825304c9) (w 0x5a623782810802 0x6940bb84f109fd 0x1424276867302ba 0xc2438385250a3e)) (q (w 0xa0420080ff059a 0x153c1d6417788de 0x4c42908379061a 0xa0415483e50e12) (w 0x67c38641318a36 0x4c418481770e0e 0x27c04a84010ad6 0x6340ad41318d02)))) (q (q (q (w 0x1a0c25c84d5022e 0x1a0404a809f0262 0x1884253816902ce 0x11bc140840101fe) (w 0x5560aa87328263 0x9ac08682350e59 0xeb41b9815502be 0x2dc27686730a9e)) (q (w 0x1c1c292851f0a42 0x11bc25382cd0612 0xeb20aac4010502 0x1b520adc379061a) (w 0x153c0ad82cf02e6 0x1c2428f85210d4a 0x146c2b581550552 0x304390868300ce))) (q (q (w 0x11bc140840101fe 0x4c40808135026e 0x12b431640ff838a 0x1c52098c0490203) (w 0x8fc05f41558806 0x12b4319415b82ba 0x1af40bf870a82cf 0x197c33484db02ca)) (q (w 0x16fc25382170bc2 0x195430782810c42 0x5a6256873f02a6 0x5a40bbc35902cd) (w 0x5a639f81310202 0x125421483730975 0x1c1a0cfc48102ca 0x134428f80ff0756))))) (q (q (q (q (w 0x125421483730976 0x19a4240824902ca 0x11bc31085bf094e 0x19741ac86330502) (w 0x55439f86550c3a 0x5a40808131095a 0x4c61ac863281ff 0x7520b4c0710df1)) (q (w 0x5a20d2c109020a 0x3dc07f416986fa 0x67e237819e81ff 0x197c008800d0a59) (w 0xf9c0cb814e8367 0x109413d414f87d6 0x1cfc1ad80fe83c3 0x8f60cd81c281ff))) (q (q (w 0x59211fc66b0da2 0x12b431e426585de 0x85c26d843284f7 0x3fe07f827a8553) (w 0xaa4249817f0e4d 0xaa610b848109b6 0x79a166c36f08d9 0xcca171c09b04aa)) (q (w 0x362177c5590d7e 0x79206cc09b04aa 0x4ee23b82530276 0x4336813d03d1) (w 0xf620f2c4f30e26 0x79217cc2f905ea 0xcc1f441e588ee 0x70c24e403387ce)))) (q (q (q (w 0x1cac28a828887cb 0x109625685ec8513 0xa0429b44338bd6 0xf9c02183e88977) (w 0x139e23787028087 0x13c620383b10799 0x13fe24084db0929 0x542285c2810c2d)) (q (w 0xec4021402f805e 0x101c23e4043880e 0xd2434f83d882a3 0x145e16883908a2b) (w 0xce228cc2810d75 0x119424f45278a86 0x14de022862e8a5b 0xeea2a7c2810669))) (q (q (w 0x3522aac3af07e2 0xcda06ac0db01ba 0xd3206dc36906d6 0xec423640dd8146) (w 0xdae30d80ba86d3 0x2ea2b5c06f0175 0x11f230bc20701ee 0xdf419a461b87de)) (q (w 0x1acc0e6462180e2 0x12840ce80e08c5f 0x130c19d842281c3 0x10ec15583e68677) (w 0x19b603c81cc8943 0xd0a33ac17f0255 0x16542a246838796 0x1a9e25686148b2b)))))) (q (q (q (q (q (w 0x9ce139826d0dd1 0x75a35ec4c30ab5 0x13940af46c78446 0x1ba6176832c8dab) (w 0x11f237cc29507a1 0x8f424f47038826 0xacc1ab470b8936 0x18be31783388567)) (q (w 0x9ca386c2d90e15 0x1a9c30e427388e2 0xf4e08683d28d4f 0x119c1e886750799) (w 0x97429686a288cf 0xee41b987368a5b 0x1c560e3845e8ceb 0x134a38fc67b068d))) (q (q (w 0x9740fe4733886e 0x1cf610981d68e6f 0x18e631c84750c9d 0x7a23a0c0770d0d) (w 0x9c09547478d16 0xf740c4813e804f 0x3dc366418987b2 0x114422581e68d9b)) (q (w 0x1b403d84b88897 0x120412f871c8e93 0x34008854a8e3b 0x134a2a5c5a50012) (w 0x1a2c0f345a584ae 0x19ec33f80a308f2 0x60411681748e97 0x17f23a6c4950922)))) (q (q (q (w 0x178436d86e70962 0xe3431944b18cbe 0x1d3e03780770b7e 0x6ce32f80090365) (w 0x732071c0e30ad5 0x1c4408e456b8aee 0x1c4c00084df0152 0xc140e1411d89e6)) (q (w 0x1bb4338419d833a 0x1a3405383058a0e 0xc742a844df88f2 0xc1e183805489e7) (w 0x21e10980870c01 0x1b422a8c14b0d61 0xf6a2bbc393086e 0xc62300c5050ac2))) (q (q (w 0x12b42ef46b1824e 0xbb414a45d58baa 0xfa418082b88bbf 0xa3614683428e23) (w 0x15f23a8c21b08f9 0x82401c457d88f2 0xb8e10382e28073 0x99206cc0e701b1)) (q (w 0x11e406e42658902 0x1d06101874081bb 0x1c1a331c4730cc5 0x85c27f47078802) (w 0x15b6238856c89ff 0x14ea3a3c4790e8d 0x11bc279453b87ea 0x1d2433c833289e7))))) (q (q (q (q (w 0xc34184803d02e6 0x175403d82bf0582 0xdd41bc82ce861b 0x1cb4231868286eb) (w 0x9241c68495092e 0x1ba41a14379811a 0x1cb424b846302fe 0xe3404682490d5a)) (q (w 0x19e638a8338811b 0x722144c5d50511 0xdcc11a83370d66 0x1ab2341c4910926) (w 0x392241c4830712 0x19ec3a345338a66 0x1d241ba46e98cfe 0x175423984e70672))) (q (q (w 0x73c35e83bc8e2b 0x1a24338472d88e2 0xa741ec46898176 0x190c29d85ea87b3) (w 0xebc1ec47478c0e 0x122632984888e93 0xe6a329c48108d9 0xd321cdc4b70a92)) (q (w 0x7a22a4c475053a 0x1f23a9c0a5036a 0x1f62ea872b099a 0x128a266c43d07d9) (w 0x2a403e472b887a 0x1cf23aac0a3014a 0x146c153473d836e 0x174c2178490854f)))) (q (q (q (w 0x1d5e07380be8a37 0x17542bd4759813a 0x4ce2ea81328af7 0x12e20b9c5d502e5) (w 0x175438244b98baa 0x62ea80008e0b 0x1c4a27ac5d509e9 0x175419147138baa)) (q (w 0x7962ea81e48647 0x4722b5c5d50ad5 0x82c219411d8baa 0x4270813e8bab) (w 0x146202dc05b0052 0x28c344413f875e 0x1d6e038851988f2 0x44004800d0025))) (q (q (w 0x12e4167475d8c8e 0xe3c1c4854a8ebf 0xc2414c82be8ec3 0x7a422d83da8ec7) (w 0x1c3a3b2c5090aba 0x274344470f820e 0x5c4126468981ce 0xad41f5476782d6)) (q (w 0x50437941498292 0x86c379c1fb03ee 0x1dae12b84a28ed3 0x19b623982390cd9) (w 0x3fa3afc27f0ebd 0x28c0f3476d8412 0x1dbe0d684790406 0x1b8a3b8c0a703d9))))))) (q (q (q (q (q (q (w 0x116c1ec46e3826e 0x7d401781f687b3 0x7d634f8434805f 0x6b40af86c90395) (w 0xa9a34fc471022a 0x9c1e642a78972 0xe042944027879e 0x1b26382807d06ee)) (q (w 0x181232fc4ad0cbd 0x1dc33146058422 0x197c3234773841a 0x45423881ca8c8f) (w 0x1dd611a81cc8cbf 0x1dde03b82810cc5 0x2f23bcc13307b9 0xa1c1de40bd80d6))) (q (q (w 0x1241624117822e 0xb601684b8858b 0x1dee053868b0af9 0x62c1ed477d8732) (w 0x117437b4187830e 0x151c1c2418b8cda 0x12a4324438589de 0x4640e443db8956)) (q (w 0x5341f544a9846e 0x107c20e85728957 0x43c11b81c8883b 0x69c0d0871289df) (w 0xe241c781b28343 0x181c38b85c6834f 0x15ce38b85ca8a8f 0x1c4e14f803d0581)))) (q (q (q (w 0x4a3bfc13707bd 0x11841e64013815e 0x118621e86d0815f 0x4aa355c0a50d55) (w 0x191c0ba412b885e 0x1b9e32386e682eb 0x95a36cc6470db1 0x191c36d42578c8e)) (q (w 0x15e632385788db7 0x144226dc64709b5 0x191c2ee45118c8e 0x2632380088bbb) (w 0x42006c6470019 0x191c15440118c8e 0x13fe32384fe8553 0x16923a6c6470e99))) (q (q (w 0x191c3b445a58c8e 0x1dae323876a8ed3 0x1bca387c6470e1d 0x2ac00946478c8e) (w 0x2c605881fa8157 0x14be00480110a5d 0xafa379c43b0da1 0x152217bc2fb05ee)) (q (w 0x1a3430347818d32 0x14b6056852c8d1b 0x5d23c1c3af0775 0x136c39e478584be) (w 0x1e1e0dc85ee8e7b 0xd32014c0290311 0x29c26086ab005a 0xb61cd82cf04aa))))) (q (q (q (q (w 0x6262ce80770be9 0x762167c29f0699 0xef21a6c109020a 0x97c070439b875e) (w 0x169c03b85fc81c3 0x162c03c85908983 0x97c39545b18b62 0xb3e05482ce8d57)) (q (w 0x1442395c3890eb9 0x175c08f81230156 0x41c05a81f88157 0x38e04e80e2816b) (w 0xe9a370c6e10671 0x1e2633584d30606 0xf92323c2570c8d 0x14b42328147074a))) (q (q (w 0xf9612e86a30d42 0x17422d9c5b30b25 0x1a8e084810703f2 0x1444055824703a9) (w 0x91e10f85d7036e 0x14461cf83a50eb9 0x21c0ec805d0025 0x87c0db80ab048e)) (q (w 0x21e1cf875c8027 0x2c2055c00d0a5d 0x8cc0ba40b1828a 0x87e141875e828b) (w 0x91e14e867d068d 0x178a297c17f02e9 0x173e08285cf0dae 0x178e206871107d5)))) (q (q (q (w 0x19f62dd80710b39 0x11f2172c2e50709 0x30c1b246d7881a 0x1d7e20987348e23) (w 0x1cd439e84150e21 0x1c463af86570bb2 0x1b6c39a81610e4d 0x7e438181070cae)) (q (w 0x5860db87110326 0x1aea090c1210631 0x7540eb810d00ce 0x1aac21e87448327) (w 0x1a1a0fcc143081e 0xc6618e83390e52 0x139a207c0ed084d 0x15c232bc31d0f02))) (q (q (w 0x10bc0ba45718492 0x1c46052821e8d57 0x154a394c43d0065 0x1c2c1dc83930e3e) (w 0x174c24882d10852 0x11bc18e83730e3f 0xafc1ca87108e8b 0xa7421a84430a92)) (q (w 0x110e18e8479059e 0x11bc2b186b90bd1 0xbdc00b86c88bd3 0x1afc2cd82c109ce) (w 0x154c2ac867b0a46 0x13cc1de80a50152 0xc741d7829d027e 0x592054c28108de)))))) (q (q (q (q (q (w 0xef217bc265065a 0x149a177c46f05de 0x3b418c432d88de 0xb2293c071040e) (w 0xa8c1bb867f0cf6 0x14641648427099e 0xc7410380ed0d0e 0x177a016c0a308f2)) (q (w 0xa8e1e883cf004a 0x7740dc811f02e9 0xb9c196437783ae 0x150c19942e7850a) (w 0x139c3b183748a87 0x150425c86a50a42 0x10d412380190a7a 0x2a623c831d0152))) (q (q (w 0x91e23786750665 0xc742738699059d 0x177e22084a2859f 0x167430380130c99) (w 0xf6c325401385fe 0xebc14081928ceb 0x19a432d862d09b6 0x1d220c9c46f036e)) (q (w 0xd92222c55d088a 0x2e439a8687882a 0x1b0234cc32f068a 0x1a6430346b98826) (w 0x199a009c0130cea 0x17840c94667895a 0xd1419784ad02c2 0x1b5c39a8415094e)))) (q (q (q (w 0x12d439f831d0442 0xeac22140138026 0x64e333867482c3 0x111429843ab87b6) (w 0x1c7c1b984e70a86 0x11bc1d78281053a 0x190c32086250902 0x19243608413082a)) (q (w 0x110e11086d7063a 0x13a2222c6870d81 0xeac00984790886 0x5822a1c5890887) (w 0x14d4054867b0a42 0x139c16780a50a62 0xa041d787450cae 0x18b434286550902))) (q (q (w 0xc741a284ad0cb6 0x1ae405c86a708f2 0x150c11086d706c6 0x111400983ab0886) (w 0x4e1a2832f0756 0x14242b083d903cd 0x11e42a485450a82 0x17f425685f4814b)) (q (w 0x93c21b80a48153 0x2a2052c66b0da2 0x1a9433c40138026 0xc742a484f30a7a) (w 0x5861d7828108e6 0x117c19c81c70779 0x71e23986a50ce6 0xb3e20684150c51))))) (q (q (q (q (w 0x19b21dec71b0175 0x80437b83d98d66 0x1a7421a4443835a 0x1b82222c31d0502) (w 0xc741408311053a 0xe6412a84de8623 0x11cc31744df8402 0x33e12c80ce89cf)) (q (w 0x864323816b07c9 0xf9607380ba8433 0xb2a279c3930d15 0xdcc39742cb852e) (w 0x104c3a845438a06 0x11d423c860a8bfb 0x195e10d86d68c5f 0x19e607382550afd))) (q (q (w 0xbfa34cc3990b95 0x89423e469d894e 0x1b262c4864c8d67 0xe6434446e18d3a) (w 0x1c46206865a8d13 0x1c7e2cf83630c4d 0x29c1cc83050af9 0x16562ca8670860b)) (q (w 0x1d1621e825f09a5 0x5d43afc42f02c9 0x38607080cf0dce 0x10bc1c482570f11) (w 0x12423c0c165092a 0x2be216828b015e 0x108a145c2fb05c9 0x165413185450986)))) (q (q (q (w 0x83403b85190ce2 0x98e05181ad08f2 0x3b4336871b0e81 0x108a172c1ad041a) (w 0x94c35784f5046e 0x109c268837504a2 0x3dc30b83970afe 0xdf40778426846f)) (q (w 0x94e397850281df 0xccc17dc30f0709 0xc3e298851d057e 0xe1611286d70c85) (w 0x195227ac6570b41 0x89436b451d8bfa 0x169c1b1862c8ce3 0x16841b186288e5f))) (q (q (w 0xe1427a85928e83 0x1a94339824689eb 0x15240b0853d08fe 0xebc1408475063a) (w 0x71c23f824682c3 0x16a0e3c6a50ce6 0x157c07286930872 0xa041d78161038e)) (q (w 0x1ec14e8475063a 0x181c2fe864080b7 0x1a9c0a9805b01cb 0x1a4a123c64909ea) (w 0x147c2af856f088e 0xa041d7832d038e 0x192412380e5065b 0xc7427a8475053a))))))))) (q (q (q (q (q (q (q (q (w 0x1c443a8860e848f 0x181c32b86428873 0x157c270802888ff 0x71c04b80a10002) (w 0xa041d781610236 0x1dc239831d027e 0xf92000c29d08ea 0x40724029813a)) (q (w 0x54c123847f0d4e 0x637083ab0026 0x1d44072c4ad0e21 0x164c338860a827f) (w 0x2e41b2413f827e 0xd14197813f07cb 0x1a6421a413f8576 0x2442f0853d0432))) (q (q (w 0xebc0b0805b038e 0x11d40a9831d0502 0x866256851c82c3 0xe4c1cc852d0b95) (w 0x8640b084450622 0xd14197821b06ca 0x58609f82bb08e6 0x183c304805b0659)) (q (w 0x5842c982250e06 0x11d40a9831d0d4e 0xf9402dc13f053a 0xd1419782bb0002) (w 0x637083ab0026 0xf6c39784ad0d2d 0x1d42000c0010756 0xd14197813f8d0e)))) (q (q (q (w 0x86630381618172 0x2ae1cf83a50155 0x10e2188c6e70929 0x12d410c432d895a) (w 0x61d5800102c2 0x16720b0c1c50311 0x15dc3a44219870a 0x71c29e855f0b36)) (q (w 0x11e418e83af0502 0x1c0c3204385853a 0xe142ce83e5844a 0x8661ed82190d2e) (w 0xd9411280e508f9 0x1bca072c32f0576 0x12543b08439874a 0x11162c687450dce))) (q (q (w 0xeac00080e50431 0x3961a280130dc2 0x163c222c4450b15 0xb3c3a0847d044a) (w 0xc74221848101ca 0x1b841d58219060a 0x40d6820108f2 0x12b432a40e58026)) (q (w 0xd941128703059f 0x86415d80e5070a 0xeac00986e10002 0x402072c32f068a) (w 0xe942bc447f86c6 0x13d625685a689c3 0x124c3b0842f09c1 0x163c24086e7092a))))) (q (q (q (q (w 0x152c3b080ae89c3 0x97c335839f074a 0x11fc27a44e189c2 0x1b8410c80e50a3b) (w 0x39600980010756 0x11e4239831d046d 0x98c03b86a70402 0xa2c06e42198146)) (q (w 0x1bb419c833701b6 0x1dbc28185070d4a 0xe4c10c866b049e 0x39403b826305ca) (w 0x11cc18e80010d4e 0x6370848d0026 0x36e1d78281038d 0xd2c1b9833b0a89))) (q (q (w 0x1dc239831d0a26 0xea412940e588f2 0x127c127857f0ede 0xc7424080e50726) (w 0x39623c807708e6 0x71e3b785430e99 0x1ada11bc6fb0695 0x94e23981150502)) (q (w 0xa2e32181510c81 0x1b1219dc6b5066d 0xc4c3694047808e 0x1274181866a8627) (w 0xa042f443038902 0x1b1c1e481d08753 0xb6402c41d183ba 0xe4406381790306)))) (q (q (q (w 0x99424a83a905ee 0x1204111832f02ca 0xb641b6870a80b3 0x12540e880850722) (w 0x101c240822304ca 0xe4c0fa877e810b 0x120424e866b086e 0x682063c29d08ea)) (q (w 0x3d406f41a18e0a 0x3d6107843281bf 0xa04129845b0d75 0x87a0fac473022a) (w 0x114411b425384da 0xc7405181370a26 0x150e05180e48a5b 0x14d426185570ad9))) (q (q (w 0x65c0fd456d8a72 0x15fe20583648adf 0x15e22cdc4c30391 0x19ac12f86db0ebe) (w 0x1a1e0cb81c28ce3 0xf42349c287054d 0xf42095c3cd0256 0xfa2147c28f0252)) (q (w 0x18040f443cd887a 0x14c2226c451089a 0x113419b85390eca 0x180638d81c8889b) (w 0xf3234cc40103e9 0x12521e6c1750e1e 0xfd43c146b58712 0x10a4363c5570d6f)))))) (q (q (q (q (q (w 0x4540e4868309f6 0x1b8624086d388e6 0x472379c0ed0b75 0x1b8c09d875304a2) (w 0x14e408781130a12 0x11cc18e83370676 0x43e09b81ad0416 0x47623e821d06c9)) (q (w 0x116c0d881af0ef1 0x12ea128c1cd0277 0x12ee2008473022a 0x183237dc2590f09) (w 0x1c4c0e58715035a 0x147c26186bf0ec6 0xf040bd855b0ab2 0xc7420081150502))) (q (q (w 0x72a1e0c4730d4e 0xdd426182ef08b6 0x1c4c38a84b90a72 0x5ec20c851f0ec6) (w 0x100408a82810782 0x1ec23986a7063a 0xc7420081f500da 0x10a41b984ba80f7)) (q (w 0x7d62408165092a 0x6cc24483ff0ad9 0xbbe37886d10876 0x19ec18e83470726) (w 0xbcc34943758a62 0x116c0d881b3077e 0x4542b6833b07fe 0x11cc19b85350aae)))) (q (q (q (w 0x12b432043bf84de 0x10a41df83c18caa 0xe4c289802b02ca 0xcdc1ba83d505de) (w 0x1302015c473063a 0x1a5c23f82ef895a 0x4541e0437580ee 0x14e411a84c30392)) (q (w 0xc741ba83370056 0xffc32d402b88e6 0x59421483bb0d6e 0x155c08a833b08b6) (w 0xefe23983370a6a 0x18242e483a50e2d 0x150c34483bf0912 0x1c7a20cc31d0baa))) (q (q (w 0x175418e8419077e 0x10641df86408833 0x15ea20cc31d0baa 0xfe41ee8185054a) (w 0x195432781330dce 0x6bc32885d90c32 0x44c08a845b0362 0x106411a81c9039a)) (q (w 0x14c4261855d09de 0x11cc18e83370a72 0x12b432d41138baa 0x1a5c03b851c8267) (w 0xac08981af80ee 0x17541b98389071e 0x169421e86e68057 0x45430485d90227))))) (q (q (q (q (w 0x92c0e681c9035a 0x1d142e542a5846a 0x178439786e70d12 0x171a20cc69b095a) (w 0x1a5c37380290e8a 0x13f426b84190bae 0x1754239869b054a 0x8d42cd42a58056)) (q (w 0x11cc19b83bf0a72 0x1b4c09943bf822a 0x190a20cc5d50902 0x1a6c11a84190dc2) (w 0xf0425cc5d5063a 0xae0d7802b054a 0xaac23e81f107d9 0x1224205843b0606))) (q (q (w 0xcec08a86270c12 0x11cc1b98389071e 0xaae21e85a4854b 0x92c2f081130c1d) (w 0xfb639c83ba8677 0x13ec2ab833b07fe 0x11cc08a869b039e 0x44e12581128913)) (q (w 0x17643048481092a 0x1062152c2a50912 0x12041b98495046a 0xa9431c8643077e) (w 0x115c2ea831d068a 0x6bc23a847908a6 0x10a42b6402b8056 0x8e42df83ff02ca)))) (q (q (q (w 0x130c08a81c9046a 0x16fa0d7c3c10a72 0xd1a152c6490dee 0x174c1c982e90596) (w 0xa424085470922 0x1a5c2dd840b05ca 0x57c01b84ad0c4a 0x13f433d818d09ae)) (q (w 0x8d40e484f709f6 0xdcc08a869b07fe 0x11cc19c827d066e 0xc740d782a50352) (w 0x190437b85bc8597 0x13ec2ab83ec85d3 0xb2c11a84530392 0xba408a869b07fe))) (q (q (w 0x6bc19b8373054a 0xac2ea8473063a 0xba41b984b8854b 0x11cc18e81af066e) (w 0x6be01582a50baa 0x1e42d883630b69 0x134a015c02b035e 0xac21941af8386)) (q (w 0xe4c1cc85728057 0xbac1e98682854b 0x2be23980af085a 0x1c5c1cf83a50365) (w 0xdcc19d84948597 0x3bc213865b0b7e 0x172c344809d08ea 0x3dc2a180af0596))))))) (q (q (q (q (q (q (w 0xd8c32485a7044e 0x18b4208848108fa 0xb2e2ea8473063a 0x134a174c4850d55) (w 0x1a8420383a50d0e 0x2b408e871704ba 0x12b416540ad843a 0xefe28887168597)) (q (w 0x19aa1e0c41108f9 0x8d412b81cd09e6 0x19ec1b984950a36 0x134426784270d5e) (w 0x171c014809d01ce 0x89c05783bf0bae 0xc7420883c10902 0x189405c85d508e6))) (q (q (w 0xa601582cb0d2e 0x1242015c4810f01 0xa2165c42d071e 0x3dc28c402986ea) (w 0xf0601485e486eb 0x17d21e9c6ef0695 0xd92014c0290782 0x6ca1e0c2bb068a)) (q (w 0x16fc16580e1073e 0x183c26f84430b96 0x47406580c50876 0xcbc203804308fa) (w 0x178415d831d068a 0x8d412840c58902 0xce41b98283092a 0x1a942b084ef0d22)))) (q (q (q (w 0x151429e85410986 0x11d41fd829d086a 0x12041e080c50cb6 0xcbc32a865d0c3a) (w 0x12b418e869908e6 0x77c03d40cb8baa 0x19540fa82350676 0x1b8a03dc31d018a)) (q (w 0xfec23a80c7049e 0xf7c09c821e818b 0xc243c4843706ce 0x92c1d6825b0b4a) (w 0x172c01580eb0dce 0xcc4062860f015a 0x15842a68655061a 0x142435280db0a42))) (q (q (w 0x151429e85410cf6 0x11d41fd829d086a 0x13042df807b0cb6 0xd1419785e10cba) (w 0x1e423982bb063a 0x1b9a03dc6a700da 0x12b403d40c58e8a 0x195203dc5d50196)) (q (w 0x92c0fa8165085e 0x97c22185790b7e 0xa942e5866b0c1e 0xe641c9831d0bc2) (w 0x125203dc07b095a 0x1ec21240c5818a 0x1902065c64900f7 0x119a070c31d0d32))))) (q (q (q (q (w 0x4240038369052a 0x1ad43ae40eb880e 0x120416580eb0dce 0xec4019843d0876) (w 0xaf422440eb880e 0x91427883470852 0x13dc27d827d0cf6 0x11e40d6866d09ce)) (q (w 0x4742dd86070472 0xaec18e8345065e 0xcc21b80eb080e 0xcbc07084070762) (w 0x6a420185d50576 0x171c127868c81c3 0x1d1428184d30b4a 0x1b9c125817b087a))) (q (q (w 0x175c14081f5046a 0x1e42dd831d0c82 0x5ec07585ba82f7 0xaec19780e100f2) (w 0x32c201807b0baa 0x19040bd869881c3 0xf64348417b863a 0x1d343038373035a)) (q (w 0xcbc2eb85bb023a 0x175423982bb068a 0x1b4421e866b0902 0x101c19782bb01d6) (w 0x47403c85ba823b 0x3841c9817b01d6 0xaec19780cb0806 0x125a065c07b0baa)))) (q (q (q (w 0x386373849505d2 0x15ec01e813902b9 0x38424a8185046a 0x1a94277869106e6) (w 0x151429e84ed0986 0x95c303403d88e6 0xdcc0b2810f085e 0x19ac0cd874d0dce)) (q (w 0xf41a383930da2 0x19143218475053a 0x120432086150bae 0x100c0d4831d0d32) (w 0x4ea01ec5d50c92 0x1584277866d0506 0x14f42a084c30cc6 0x1d32075c2390a8a))) (q (q (w 0x66c16882d90722 0xe4c368866b0e16 0x11d414e80eb068e 0x19142dd86430806) (w 0xcbc32486150bae 0x6ba075c481063a 0x12f4135410f8606 0x8b4126411d8182)) (q (w 0x175401e80ea8277 0x96c373802a807b 0x93c3718607015a 0x87c187402b8bae) (w 0x4e421484490616 0xd9c1c483df0922 0xc0c269875d086e 0x91432082cb0056)))))) (q (q (q (q (q (w 0x19ec28480db0ac2 0xcbc2a2853d0a82 0xaec246831d068a 0x100c322848108e6) (w 0xa7423a86490352 0x171c05386068057 0x1904217857904ae 0x110437381f502ca)) (q (w 0xe4c368866b0e16 0x190c01584350a92 0x120418e81890bae 0x1754353806d00f2) (w 0xf403c85bb007a 0x1ec2f5807b0196 0xf614a812a8057 0xa6014802b0151))) (q (q (w 0x199a015c43d0aa1 0x1b6014864b0052 0x196032837104f1 0x1e60de86eb0466) (w 0x1f203dc27102e5 0x11d43a4407d8d4e 0x32e1368288815b 0x1dfa06dc26f054d)) (q (w 0x11bc08b40eb88ee 0x2d608480b4822f 0xdda023c403008d 0x6dc3c3412b834a) (w 0x5ce109873c8273 0x14520bdc09b0cf1 0x11bc35d41af88ea 0x84e23c823683eb)))) (q (q (q (w 0x138210fc4790b29 0x92435442338822 0x2361bc808c846f 0xc12056c3f30159) (w 0x102c23e424588f2 0x69415442518c5a 0x85c0a882170492 0x1a8c061808e834b)) (q (w 0xaa400780070b9e 0x85c0ef81c5065e 0x101c39a408f834a 0x23e014808f04db) (w 0x109a137c373084d 0x192405180f708de 0xdcc307872f0caa 0x7fc240831d0d5a))) (q (q (w 0x28c23780ee84e3 0x1cbc32a86490b7e 0x9c40ff831d0c1e 0x13e428940ef84a2) (w 0x11e4051846f0876 0x181c320859d0eba 0x1ab41328373095a 0x88c24082490906)) (q (w 0x28c237840e84a3 0x181c32085bb0b3a 0xc7424a8373095a 0x1d1436d42718902) (w 0x1b6c1c984608507 0x16742eb80ed0eb6 0x9c425686070b76 0x9460ff822304a2))))) (q (q (q (q (w 0x15c40b2817f05ed 0x12b431242718492 0x3bc128847d0816 0x6e416681b281df) (w 0x1b6c0ba8265092a 0x53a128c4810bc2 0x2416e814f84ee 0x120c165800d0022)) (q (w 0x8c40ba42898762 0xdbc33583690212 0x99424a839106da 0xec4019843d0902) (w 0x175c36d42a5880e 0x1ac419782a5095a 0x101c1d88033087a 0x10ec21e82510512))) (q (q (w 0xec435884810066 0x9ba077c0ef080e 0xd92128c74d0896 0x9be15d8345065e) (w 0x17a402cc0c900b1 0x172c2c387450db6 0x19ec290877d0626 0x14e429885350a12)) (q (w 0xa0423782050672 0x195430785e10c92 0x9bc111815504e2 0x181a064c2bb063a) (w 0xa043324289895a 0xaec02c8562854b 0x11bc140822304e2 0x171c1c9877a80b3)))) (q (q (q (w 0x90436d87450bde 0x155c023858300b2 0x14d4284867b0a42 0xa0415285390a62) (w 0x81425686410bae 0x324201826f0512 0x88c1b24047863a 0xcbc023840708fa)) (q (w 0x10cc07782bb068a 0x2d2023c029011e 0x77c2e786a30186 0x136c3af825680b3) (w 0xbc12e80590552 0x6dc10b81c501ae 0x11c0148345005f 0x23e25a860680b3))) (q (q (w 0x19fc127819b04a1 0xe4c26786d10cd6 0x176c1ba80f70c2e 0x28c240831d0c86) (w 0x19ac33f81ea816b 0xdd430b8393099e 0x15dc22640c38146 0x4dc051831d0a5a)) (q (w 0x149c143802c8193 0xdcc17386ad0b76 0x11bc1d783f50192 0x30c3228481063a) (w 0xfe4324402d826e 0x32609b80c30192 0xe4c077c6710bdd 0x9042dd80ed0a32)))))))) (q (q (q (q (q (q (q (w 0x3241b984950d5a 0x30c2eb802d0c82 0x18bc35380b5026e 0x23c0ff802d8902) (w 0x152c36d8264816b 0x3261d2839f04be 0x163421b86d109a6 0x19ec2ae877d0a76)) (q (w 0x163c29c85310a12 0xdf4356858a83d7 0x7ac19b425186e6 0x1204128831d08de) (w 0x2d427a869683d7 0xb6102802c816b 0x168434b81eb0b51 0x11f40478205005a))) (q (q (w 0x11c02c8433016a 0x11fc34a40b58052 0xb404740b5816a 0x9460998642805b) (w 0x16342cf80c90ce1 0x32610281eb0b1e 0x7ae18e85330549 0x172a12ec4ad0bc1)) (q (w 0x1b6c12f8287895a 0x11f420b808504ba 0x7b405380c90446 0xc7419780c7049e) (w 0x4dc1fd829d0576 0x9543b840c984a2 0x10dc2b080ea83db 0x10d4269854101d7)))) (q (q (q (w 0x19c436d839304be 0x11f42eb85c7010a 0x19040f6859d0446 0xa741fd81eb0192) (w 0x23c0168251026e 0x2d4219831d065e 0xa6014804700b2 0x196a016c57f0e69)) (q (w 0x181a023c40307f6 0x11f41ea821b065a 0xfc43074059881a 0x21610d860d0002) (w 0x594373870d0721 0x97c3a68579085e 0x182405780ab0cd6 0x120420a85c5010a))) (q (q (w 0x164c303860b0d12 0x17c431785d10c06 0xcbc0ff82250436 0x180a042c059063a) (w 0x2ae23e813f082a 0xfc4057c62b0001 0x1cbc38f83630e82 0x2ac05ac7030172)) (q (w 0xd141978059010a 0x17ec25b40858052 0x10141db85670856 0x2055c2850d4e) (w 0x11bc18c80ab0cba 0xe541cb83d502a6 0x134435780f706ea 0x17da055c0a30c2e))))) (q (q (q (q (w 0x862064c0a301ca 0x12b405540e5883a 0x2ae04280290192 0x1b9c3a682650e55) (w 0x1b4433581f90876 0x12042dd83930b8e 0x175c172826302f6 0x30a064c4790bea)) (q (w 0xec414b83eb025e 0x32407b80ab0592 0x2141a2832f06ca 0xa4206822503fe) (w 0x120412284448157 0x163c2ce81ad0886 0x21418e80ab0b22 0x2ae014822503fe))) (q (q (w 0xc740d6847301c9 0xf5c00940c988f2 0x3242fd85f90186 0x3dc30b82c9099e) (w 0x97c0e340c38146 0xe4c2e3866b049e 0x11cc131817b0902 0xc7406185f50bae)) (q (w 0xfc42cf40c388f2 0x162c2c682330b4e 0x6b42218001048a 0x165c2d1859d0b42) (w 0x89405580c30b22 0x214014831d03fe 0xfbc20a80ae810b 0x2ac042847c8157)))) (q (q (q (w 0x2ac36040858052 0x2160148085015f 0x30e1f7873b0001 0x9ba064c6510001) (w 0x39601480850d66 0xa9429a85570186 0xa418e828108de 0x104c0644085810a)) (q (w 0xa404280e507de 0x21636384fa8053 0xa432580290ccd 0x30e23281fc8053) (w 0x14ba064c56507b9 0x136c0ea81650046 0x133a06bc21501ae 0x6dc06b40e5898a))) (q (q (w 0x3c407b858a81af 0x55c1dd80ca827f 0x76c0f182e1021a 0xe405f8333075a) (w 0x6ac228845b0a12 0x133c298854d0aa6 0xd2c3a5821f0a8a 0x16ba065c479063a)) (q (w 0x12d2086c58f00e2 0x92417b816d0552 0x16cc08682a882af 0x67c36a410d82ae) (w 0x6c00b81a907fe 0x1d542cf85a7003a 0x5e35382050146 0x1284004800d029d)))))) (q (q (q (q (q (w 0x14ec2c2400d8816 0x37401b80db00aa 0x1ac01c80bf01be 0x81418e807501ee) (w 0x168429d859e8037 0x10dc0ce82fd0036 0x1c2c2b084d70dda 0xe5c28285070da2)) (q (w 0x93c10f81e70726 0x120415d800d021e 0x36102847903be 0xd9200dc4ad0365) (w 0x11a40dd8017001a 0x5e40c181db0356 0xbdc0b5816d02fe 0x924241816504ca))) (q (q (w 0x19c197834501a2 0x16fa006c10d038a 0x5e27a8071095a 0x694017400d801a) (w 0xba00ec345096a 0x742d9402d805a 0x172a00ec06d0052 0x32c1c983990ce2)) (q (w 0x6cc2f08303049e 0xdcc1658483040a 0x59421484810d5a 0x15605180f70492) (w 0x12b402a82bb06c9 0x19c197807500d6 0x7400b84f5068a 0xcbc1a2800d005a)))) (q (q (q (w 0x8a006c06d0052 0xa0c1d440178482 0xd3418e86550dba 0x5940bf81dc803b) (w 0x8e1a686db02ea 0x19c08084ad0039 0xeb200ec47d07de 0x3c41be80fd060e)) (q (w 0x54001807d019a 0x78c010812d026a 0x14242a681d9003e 0x151433d81ab036a) (w 0x63c0cc834b043e 0x12741c9801d049e 0x5ac3a2843d0bde 0x23c23c82050046))) (q (q (w 0x35c00b8271082e 0x714240831d068a 0x19c1a6847d0172 0x4ca001c22306c6) (w 0x1b7200ac31d018e 0x12fc099401d895a 0x40400a825f003a 0x3bc1c984b5040a)) (q (w 0x101c12086db09b6 0xfbc1b1800303a2 0x34111847d069a 0x1094036802900ce) (w 0x1ab433081648007 0x199a006c2490902 0x97c2ef40038006 0x1b3c0ed4015874a))))) (q (q (q (q (w 0x84c37481ab09c6 0x10dc21d8746803b 0xe9428286d10ac2 0x6ac130824f03ce) (w 0x76c0b5816f0606 0x3413282f70eba 0x19f405182490906 0x11e432080670b3a)) (q (w 0x362eb82a90c0e 0xe4c12780a701a5 0x1d14368849d0b8e 0x8c2dd8417087a) (w 0x5c13883630d2a 0x814006822308fa 0x1904154860708f2 0x175c240802900ce))) (q (q (w 0x1b4001864b0bd6 0x5e136802e801b 0xec4203843b0065 0x5640dc86fc803f) (w 0x14141c9818d01de 0x4dc1fc81e3003a 0xc0c127801f0c86 0x92424182cb0eba)) (q (w 0xc742ce867d0146 0x8142eb848100ce 0x7632481a90c0e 0x97c2a080eb0939) (w 0x7b41c985c7086a 0x90436d829d01de 0xfbc0e881370d2a 0x74111847d0516)))) (q (q (q (w 0x341da80170c0e 0x19c18e834500da 0x17ac2eb84810052 0x9aa001c0030c96) (w 0x3626b82350a1e 0x1d9c087822d04c1 0xa41778188803b 0xfbc02d82468043)) (q (w 0x2e436b847d016a 0x2ac23e4023844a 0x19641c286508053 0x11f438183ef0002) (w 0x89401480230dae 0x4a011c0030042 0x89401185fb0c36 0x2bc009c0030042))) (q (q (w 0x1b0400940218006 0x4442af40238006 0x1944056846f0502 0xfbc000841b0cb2) (w 0x1ae436b80210046 0x600180130442 0x64a001c6db0255 0x5d2000c3db0002)) (q (w 0x73a009c6db0dfe 0x860d88097077a 0x12a40e4811b0ad5 0x1204062402388e2) (w 0x175429f84328053 0x12042d5868e805b 0xa61c68028805f 0x1d74227877504c9))))))) (q (q (q (q (q (w 0xc0c1c9839f0696 0x15f412785c70cd6 0x1abc33f867b0ede 0x28c23c84d1099e) (w 0xe341884033835a 0xec14f834e80ab 0x18b41ff862680b7 0x100c162406b82aa)) (q (w 0xbc155805480db 0xa203ac481071a 0xb8a03ec5bb0bae 0xb541d340978a12) (w 0x2c2f140ab85a2 0x10f411380550e1e 0xec4203804308fa 0x1254121802f06be))) (q (q (w 0x17ba005c481071a 0x6f41f140ad8156 0x30c0fe84950922 0x2d62e6865e815f) (w 0x732061c11903c9 0x19ec1a5868b089e 0x2ec26884cf0d5e 0x29c372857c818b)) (q (w 0x11b2053c1ad0402 0x42408582dd064a 0x8bc040817c818f 0x101c2368343003a) (w 0x89c23e83c3078e 0x7624084950d1e 0x1d9c0de8369021d 0x1a12040c481049a)))) (q (q (q (w 0xdc25980cb895a 0xb6c0f78035006f 0xa4c1e281bf0ca6 0x11d406280670686) (w 0x125411a8325068a 0x13d4074809d0902 0x1cfc1c3868f06c2 0xa341e382b708fa)) (q (w 0x3a406280670686 0x8d41928345013a 0xd8427a8481092a 0x11d439f83870d1e) (w 0x1540ce81970266 0x7407a80810226 0xc941c984d3050e 0x12540178303018e))) (q (q (w 0x2ac2e9836109ea 0x1e241c384810cd6 0x58a01ac73f068a 0x19c1a183cb006e) (w 0x4cc0cb8191018a 0x134c1a2810f0c5e 0x8d4347866b0726 0x3a404e8481092a)) (q (w 0x1cfc209835f0bfa 0xda4117824c806f 0x17f438080370016 0x12541b084f5006a) (w 0xe1c192802f0ba6 0xd1433587890156 0xd639f82870902 0xcea01bc3610e7d))))) (q (q (q (q (w 0x17bc38581df095a 0x8b424082d10156 0x11e41e9876e818f 0xe6400e84b50636) (w 0xdc27a809d049e 0x4ec06385d3050e 0x1cfc01a802f092a 0x95a00ec481068a)) (q (w 0xd4017801d04ba 0x33625684b0803b 0x31405d84570b71 0x34e11a80cd018b) (w 0x16fc3a782390189 0x741c680d7895a 0x3a404e839901ea 0x76143803709ea))) (q (q (w 0x141c37680cb0691 0x12d4005876f0266 0x31c2e985fd06be 0xd1401784950276) (w 0xd412783990902 0xa1c01b84f5013a 0x35a005c01d0e7e 0x834074809d0732)) (q (w 0xe34143803709ea 0x5f2005c5e50016 0x76236834300be 0x1d3201ac0f701a5) (w 0x18b202fc48104be 0x12401f81590342 0x1c6413980c1025e 0x6342ab84d7015e)))) (q (q (q (w 0x13ec27e806b096a 0xd7c04880a30142 0xd411480210392 0x1d9c12680f7019a) (w 0x120424a8235005e 0xb3c08a84710726 0x19ac1cf801b085a 0x1a3c12e805f0606)) (q (w 0x1cda010c73f0016 0x19c0d584b501aa 0x15740e481cb0a76 0x1adc2ad85530986) (w 0xa402a8133032e 0x13d407a81150042 0x8d4214803708e2 0x134c21b8481092a))) (w 0x6c21682cf05e2 0x17c181866b073e 0x2c212868f04ba 0x43)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,76471347307691621823561876),(4,119860593524869),(5,9335011866984313528407),(6,10367921383842959982624),(8,119860593524883),(9,9335043392732535292066),(10,137452846440607),(11,626472923960246086461776265336),(13,119860593524833),(14,5071162016309453935514758474547380),(15,136904701681871),(16,626464158657604939402248380469),(17,51177428023221085609393486704859578374),(19,71335183677961894102401192),(20,9335092949919816999069),(21,1044962122512392367),(22,98967322034233),(23,16980345005),(25,5699983525303427448000021482643476),(26,42040669172945508237110744549100298262),(28,10330424401798990340103),(30,42041541452770861791971978035911262340),(33,1121527164602982497),(35,126450884223017),(39,9961593105315117785094),(42,9335178518313542369437),(43,215426352397754669868924583958),(44,136904701190198),(45,232759024215704963800176443399),(47,1139531664822911135),(50,117661972979867),(54,99136086532888357612363801),(58,9335092949921226309789),(60,619038331847659695132846284983),(61,32039670540121858879045636),(62,9335092949919615156252),(64,5132016669737481465221546643914908),(66,93393799696300595745202212),(67,1004415980292792416),(70,139102516584605),(71,1490998),(75,15975411822828426879001),(82,42041338319152636372733992582257238038),(83,3468379737511575330847),(84,1474612),(85,122609909473438),(86,9335016384329715990686),(88,7010591510957722427527),(90,484613268126281031740829471401933483089956),(91,3547457),(94,84627943571731897357852680),(97,1900373798700106474921923302502815453519495981161594896388),(98,1906761922446046244282941273456660),(100,93998336375069806460190758),(103,8191196629828961018006),(106,67405731727066671241920652),(108,10551960978765486694414),(112,9335083946569658286237),(113,84628017358723585962909721),(114,84931392511760914035556374),(119,76473007699312438347735202),(122,92362802372633),(127,68915449876284992429301785),(128,13422567496),(129,16926990787607296603267080),(135,139103657509038),(139,107598235323386772274356229),(142,153522700824932900156559491080),(144,9335097462319832473769),(152,136903626981460),(153,15435874401),(156,1139532763663589534),(157,860291444757594268),(159,85772108308513),(162,619027450555899340452879679642),(164,8560329705974398263431),(168,136904701681848),(170,125351372595241),(173,2109509262572796326225276819390472),(176,684599925623136277),(178,16980476092),(179,14227873876),(180,19275773543081381464138050571740618777),(185,9334876759545986957460),(186,102266259734690),(187,136903626858580),(189,4353814437603907461145),(190,837769598330101906),(195,108203214755541699262930991),(197,102770058298488781791469597),(201,2031736),(202,8560320698774472663204),(211,1139532215585316976),(215,272378244514564324466885181462),(223,1126024165952250003),(225,131407076245678),(228,11363464596172608667668),(240,15436906723),(241,11437260579666835849238),(250,257522057164249056065618214932),(283,1139511872942481555),(286,131407076245695),(287,139103657771214),(297,262470492295739760873408970758),(299,105015642783906),(302,1335393),(306,16980222140),(314,887298196832829572),(315,896305396087570564),(316,981902380739747986),(317,14362091606),(323,10603995166),(325,1121497469130932320),(327,8560320698774204096645),(330,954875284611965060),(337,70126147164364328548991125),(338,12544240880419607224340),(340,76473745596095335159365794),(345,8191322758109539254407),(348,963883583378350214),(353,99135754491495030974652441),(355,130869356172006858332340249),(357,1139548160047816861),(359,15301640289),(361,923326993851793540),(363,932334193106534532),(365,986377388634980484),(369,11437512780695877181465),(379,139103523274924),(380,108203214755541699263078479),(381,168798831488399070400004514319924462108700),(383,1024096),(385,16980238526),(395,138000387637410),(401,8052963399303364416785811996065796),(410,1531274456545656852),(423,232759024105024499357919133704),(436,1126026915805282482),(437,227806659411186194648897077268),(461,107598678058758090038738980),(469,248),(473,138554371571884),(479,1139522868192993376),(486,70126220951326327857029282),(493,121),(496,1044961022799618212),(498,1121489226216276064),(528,13429788193594314162220),(529,11363577188362450542617),(530,11275083816),(537,1376296),(540,139103724757151),(559,126035018231867610875183154),(577,139102919237789),(581,1017933926738911410),(592,1044962122311262409),(597,8560329705973257527431),(599,100066832883737),(602,12214607926),(607,255044061059611542803102113814),(609,3547445),(613,3514641),(614,1044962120431952038),(619,3514649),(620,3547417),(621,9334903782793958301858),(622,3514655),(628,2064480),(632,1121526065091354820),(634,10201341976),(636,16980492383),(639,9335174018562809831586),(640,2548009),(644,3547447),(645,102762421323924269040902169),(646,8560320698775009263749),(651,995415378645082268),(656,3481929),(657,3514697),(660,14610298737421724516418),(661,108312969494662),(667,99136086640974748803342353),(669,13208364209366676987945),(679,12544240884268099248148),(680,8781695141208258961583),(682,107598678099293235598630948),(683,3481957),(686,3383655),(695,8818399452329718177942),(698,9150589481488167305336),(700,999894786331918495),(708,2064481),(716,84931318742799567664070676),(745,1139548159980830924),(746,11274756149),(750,6789226075725002719382),(754,12080390196),(755,16912359520),(759,1139532763999158430),(761,14362320982),(766,136904567087273),(767,2292093041385106970130536821104660),(768,10367340416192292880404),(770,89464347903039054343880729),(777,732894658104826098746225115161),(779,10330613560679451508756),(783,227806659411186194648897060872),(784,12544222866020157857817),(785,108203214782563847118676038),(797,12581147876616525348872),(799,130307430383781),(803,6789226072426266509462),(809,139103389237426),(811,136904701305001),(817,126033652947595385855451156),(821,16980361406),(823,855785096552554646),(825,3416421),(826,2031712),(827,12618009843414641926169),(830,702645111196655637),(832,153521491862174761383691993096),(839,16980476124),(845,16980345020),(846,125),(847,2109620680803662948188856632287240),(850,3416405),(851,67),(854,1139548159443640477),(855,3416373),(856,9335097462319832539309),(862,2924853),(863,3514709),(864,136904768397481),(865,139102986403949),(866,99136086640974748669059080),(868,2064508),(869,93091568128783305247465492),(870,86871619936289),(872,16980492510),(875,136904701313193),(876,9298203974172413624516),(877,1139514621721690274),(879,139102650876063),(882,1400671166997774358),(883,1139514621251829917),(885,1126024165750956215),(886,3514711),(889,85768349687833),(890,1139534965237235890),(892,574473397570472581674774593668),(893,105014904504479),(896,100067638190105),(897,136904567095465),(898,1787965337157812228),(899,99135643833552435346219033),(900,99135643779503741924089881),(901,137454390329550),(907,139103120580767),(910,139102650753183),(912,84627943571740694122012677),(913,139102650818719),(914,107598678076773038438522948),(915,1121499673590669476),(916,1121523866068074671),(917,9335047910078071152736),(918,2109620692288900960889202582781972),(920,122609975820318),(921,16980099183),(922,136904768413877),(927,2031713),(929,84930876034452596711538696),(930,139103724495007),(933,124825059254943575884357657),(934,9335178522162974015650),(935,9335047858390890127381),(939,10330428899900589785096),(940,10330568525233336295432),(942,119860593524832),(947,103915929854108),(948,75262642858011976906588310),(949,9224444015624163000482),(950,68915449876284992362192921),(951,11437373172956055117849),(953,15384967400829514850329),(955,1032472521277227706945060118553),(964,1139530566855016606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2751865,get4 s2751865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2751865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7fc25a80a30069 0x1d9c08786d70cae 0xd633583930bca 0x8ac03480730185) (w 0x1dbc0e681cb083e 0x14f428484c308be 0x28c18d834b0a8a 0x12d4380801d035a)) (q (w 0x11d42f284710d4e 0x22c169401d875e 0x191c05881bf01aa 0x7840c2801d0436) (w 0xa412180550266 0x841b084f5006a 0xbb421682f1059e 0xc0c1c9839f0036))) (q (q (w 0x125411a805f0cd6 0x974240802f0d1e 0x7639f800b0bca 0x135c05d84ad0e9d) (w 0x1c043b780a30a0e 0x12d41b084f501ee 0xe941818717049e 0x741c3838b0036)) (q (w 0x2e39f800b0bca 0x8e403786010181 0x7a422c80c8803b 0x1174052402180ae) (w 0x12fc1fd80210726 0x8614e8479026e 0x1a02014c0170551 0xd610480bf0e86)))) (q (q (q (w 0x28c010835f0201 0x13d421284af0e7e 0xde0ef873f06c2 0xa1c12783990e95) (w 0x6a01fc4390606 0x174a02ac3870716 0x10f42f780430156 0x125400982410e8a)) (q (w 0x133c01f8055005e 0xd7c0808049017e 0xdc21282090266 0x12041a281df0146) (w 0xd8427a80f704ba 0x12d201bc00b0e7e 0xd1412e80370052 0xa6005873f08f6))) (q (q (w 0xde0d7805f0e65 0x28c3858393074e 0x174c25a82d105aa 0xebc12e834509fe) (w 0xfe2408133059e 0xa1c33b80970a89 0x11b412f84b50356 0xcf418181730006)) (q (w 0x120401f80550682 0x78414e847504ba 0x1b5c09982cf07e6 0xa4110835f0202) (w 0x2c39f836109ea 0x1cfc01482210e06 0x1af40e4400b8016 0xe1c1c5875c8053))))) (q (q (q (q (w 0x1560058674807f 0x1b4202bc4810ba5 0x4c21e87450156 0x84321869f0bea) (w 0xd842ce80490146 0x19042eb8345040a 0x6a41328235005e 0x2d2033c6490bd6)) (q (w 0x57c27286af0ce6 0xb40248471022a 0xd8427f859d0bea 0x17ac0d480670c0e) (w 0x10a432486410bae 0xb613282350d1e 0x1c2c1c980370155 0xd141ea83af053a))) (q (q (w 0x2ea01bc48105a2 0x81c076806f0066 0x90c05640338146 0x17d2033c5bb00fa) (w 0x1b5c03382210066 0x77c05180370c86 0x19e13285d7068a 0x1da43218091006d)) (q (w 0x19c30382570cae 0xbc01683610b3a 0x18942eb805500ae 0x72016c00b0c82) (w 0x760768211022a 0x133c21d84f90e95 0x28c01080bf0c86 0x742fa82a90c0e)))) (q (q (q (w 0x175c2f582110092 0x1b9200ec0ed0c82 0x6ac09c81e70726 0xc14e846d002a) (w 0xd0419e864303c2 0x81c2fa82210dae 0x175c23c80a30066 0xc0c127801d0902)) (q (w 0xe01f838d0b76 0x8e4037859901c5 0x17d40d58471041a 0xcf40f081730ca6) (w 0xefc32b85c70682 0x167400e80030c0e 0x16ec181824f06c2 0xb41c6838b007e))) (q (q (w 0x18942eb80550c82 0x8414540038016 0x17ac0ef80a3044e 0xa74321401d8b3a) (w 0x39c040834f00ea 0x171c1c98325013a 0x95c1df866b0f12 0x1254248802f085a)) (q (w 0xb624085d7068a 0x8e4076824f0239 0xfc2dd830300de 0x74303802d071a) (w 0x17541b0859d0092 0x17ac0d483b50bea 0x10f4009401d8c92 0x7c1f486b1007e)))))) (q (q (q (q (q (w 0x4bc32184070762 0x12405180350042 0x167430384af01da 0x2341b080170b76) (w 0x11ec1a285eb003a 0xc00586250bae 0x21c335401380aa 0x12042eb805f002a)) (q (w 0x114264804c802f 0x1cc3ac80d90646 0x135c26e86ed0532 0x141c053805b018a) (w 0x17bc07382e30726 0x61411a80170b8e 0xb2c070849502e2 0x6b401985bb071a))) (q (q (w 0x17d40ff84790146 0x1b0438186070b3a 0x4c20985fd07ca 0x189400183b50902) (w 0x2c2eb861500aa 0x1922001c05506be 0x4e001800b07fa 0x5e2f584030c91)) (q (w 0xfdc32183b10e51 0x175c1c680e10c92 0x1b042fa401d87de 0x167400e85bb0066) (w 0x5c2fe860706c2 0x15400580130c82 0x1892001c00307de 0x154005800306be)))) (q (q (q (w 0x18b41fc86288007 0x59c318400b808e 0xe00080030027 0x3fa00bc3010385) (w 0x12b4322401d8422 0x11740fa40218cba 0x45420082810e5a 0x9941e4863e805b)) (q (w 0x1cd426d872702ca 0xce3658336805f 0x1d3201ac0770175 0x1c9201bc6d10336) (w 0x101c1e8403f8502 0xb422c82a4808b 0x41c08583ea808f 0xbe414d82be809b))) (q (q (w 0x42c08283e080ab 0x11e03b804680af 0xee202dc25d0bad 0x6c3ae405f8d86) (w 0xb6c16982d700cf 0x39405f406980b6 0x17a035c03b027a 0x1dcc19c823508b2)) (q (w 0x17e23986a50ce6 0x112037c30b05f5 0xa8416040458762 0x27c09a80e480e7) (w 0xe622a845d0072 0x1d6020803b0e09 0x1f6150829b04a5 0x20623581f306ad))))) (q (q (q (q (w 0x21e1d884090291 0x127a045c4870e15 0x48201bc481006e 0x1c12046c3b10812) (w 0x12aa049c0930132 0x95c03c4097855e 0x15440cd81fc8133 0x8b404c409d8296)) (q (w 0x3c0db83b103fa 0xcac193846302de 0x7c40eb409980c6 0xeca050c1b7045a) (w 0x74c1e883cf05da 0xec403c866f0482 0xcac193846302de 0x28404c406380c6))) (q (q (w 0x11b2031c06100c6 0xec40db8063062e 0x18e0b78171001e 0x11b425084870021) (w 0x76c04180610546 0xf441e782ed0302 0xec40a58175024e 0x46031800f036e)) (q (w 0x1840fe849908d9 0x441f481b700ba 0x6040ed40118762 0x5d202ec127079e) (w 0x18c008805d0056 0x3e0db83b1001e 0x76c1d9824102e9 0xf3c151829100ba)))) (q (q (q (w 0x9dc094828f07a2 0xf9c2a88107029a 0x3c0db83b107d2 0x19436d81448023) (w 0x194c240843d04ae 0x440db83b10d62 0x14ac04b829480c3 0xecc36c83cf0252)) (q (w 0xc5c236827905aa 0x18400781b70762 0xa8c04b827480c3 0x49c02e83d1004a) (w 0x18e00781b70762 0xa3c15c406180c2 0x2741f5803104ee 0xec4030814b087e))) (q (q (w 0x16c008800f036e 0xf4428682748023 0x53413b812900c3 0x3c1d883e907ce) (w 0x1a2032c01100b6 0x18603080798252 0x49c02e833f07a1 0x7f424c825708da)) (q (w 0x1840a683eb0062 0x16c00781b70762 0x182008c0650022 0xc602d83b1001e) (w 0xeca02ec2b50955 0xa440ed83cf0482 0xec413a80250a56 0x9403c83d0804b))))))) (q (q (q (q (q (q (w 0x1340a5806302ea 0xc400781b707d6 0x961d8801100ba 0xca4236848f0765) (w 0xa8c14881db0012 0x9dc09483d1079e 0xc400781b700c6 0xac415683b100ba)) (q (w 0x1be2004c011004a 0x24003810500ae 0x1740188025055a 0x1bd2003c3b10022) (w 0x101c1d540098652 0x2240344007800e 0x11bc01f400f80fe 0x9610780468023))) (q (q (w 0x1aa018c2090071 0x1dc02f4039813e 0x1ec03a8072807f 0xc7c19080550a52) (w 0x14040f1404788aa 0x116c163404d8c26 0x454012802d0a72 0xc84129402580ee)) (q (w 0xb619a8337063e 0xc417a811700f5 0xa94383870908b2 0xe0435286730a42) (w 0x30430f84d109aa 0x124140840101da 0x15618f806e8063 0x15e0a980f50049)))) (q (q (q (w 0x1760ba83170dd5 0x18d202fc2d90115 0xe842ba406186fa 0x17e1ce805e80c7) (w 0x1961bd837f0b6d 0x22035c0030c6d 0x69c070406f82fa 0x1abc352818b0b7e)) (q (w 0x12403b80c109a2 0x7c015862d0c66 0x13d41ad835901ee 0x2a4203863d0bda) (w 0x16c25681ff0cae 0x1c0a8821d0006 0x127a039c08f0b12 0x17418b825706a2))) (q (q (w 0x5fc20383b10056 0xae02d84f1008a 0x136433182690181 0x12403b85250a3e) (w 0x8ec02a405d8bd6 0x1a943318339066a 0x17fc30980ed09ca 0xb0414b83eb025e)) (q (w 0x124201805d00da 0x18940d4847300ee 0x17ac324859d0c62 0xec41ad83590c2a) (w 0xac13e85d5080e 0x1c054835d0042 0x13a2003c08f00e6 0x1cc003806b00e6))))) (q (q (q (q (w 0x1332003c08f0cae 0xaa42c4402b8286 0x192202ac64900b6 0x129c324405d8b12) (w 0x176001805c80db 0x169a039c0030b11 0x18b402b807586ba 0x17b432a813106b6)) (q (w 0x16404780550152 0x15602e863d000e 0x176316835b0c79 0x2a203cc4ad00a9) (w 0xc364401d803a 0x179c02d82a880f7 0x15c1ae859c80ff 0x431b835b0c4a))) (q (q (w 0x17ac32084a50c9a 0x179a03fc07f0152 0x129402a40838006 0xc1ac86368113) (w 0x1fc31880890c9a 0x1e40038055011e 0xd6c312400780b2 0x16611086d680ab)) (q (w 0x1403740798152 0xd4c01586e6800b 0x10342408037092a 0x24118866a8057) (w 0x7041b44009873a 0x4274406f890a 0xd8431b863100ff 0x129c044c59d06ba)))) (q (q (q (w 0x1160ca80448117 0x1ea047c4ad0111 0x9ec044407b8116 0x169a03dc35d00f6) (w 0x1922044c07b011e 0xc2041c6370106 0xe8c2e3403180e2 0x23e04d87568117)) (q (w 0x11620383b10089 0x25e21d83a10da1 0x19041d8800901dd 0x1d7424185bb0062) (w 0x1b4421e86db04ca 0x16c31880a903be 0x19140448007040e 0x193404b835b0c4a))) (q (q (w 0x23a018c649094a 0x99412a80e7001a 0xe741d1875d0b8e 0x81c0d480490062) (w 0xd6c3128089000e 0x1924252864d012e 0x2a402c86370bd6 0x20a006c63100fe)) (q (w 0x1cc006c00d06b2 0x122a018c00d04f6 0x9940ba801b0372 0x10f42c486db0d62) (w 0x101c1d8805b003e 0xc41a2876d0086 0x3400380a90112 0x3603c800d084a)))))) (q (q (q (q (q (w 0x6e00184ad00b9 0x6e00d805500d5 0x18da002c0050079 0xe001803184f6) (w 0xf61c4838f00cd 0x101c1d8808d0799 0x14033404380b6 0x13c4175868e800b)) (q (w 0x77c0218005085a 0xaec00681c5000e 0xec400183590036 0x240334005880e) (w 0x340e28027085a 0x9e0b784070762 0xc00283b10011 0x9d4195806e8013))) (q (q (w 0x10b402284f1024a 0x9c043800900ce 0x7c02d8003000a 0x125439585ba800b) (w 0x120411a823904ca 0x5ec04580368013 0xa9419a845506e6 0x2421184fd0d7e)) (q (w 0x6c00386410502 0xc04b805b000a 0x26006808900ee 0xe8c2e1802b0b59) (w 0x18842a78373006e 0x13f430b86bf0136 0xc3bb842309a2 0x94004807700b6)))) (q (q (q (w 0x224003800d0406 0x16fa003c01b0502 0x8e424a84ad007a 0x25c2408007046a) (w 0xb3c004800d0006 0xd6400980050012 0x1e2c480058006 0x1934002858905fd)) (q (w 0x1932002c007000a 0x8840544007895a 0x3608f80a88013 0x2a2009c1d50151) (w 0x774054401b842e 0x9609180a8803f 0x2a2013c2490151 0x7143b3402b8d5a))) (q (q (w 0x11607780a88087 0x4ea02cc2370151 0xbc054405d838a 0x3e00780a8805f) (w 0x1b22035c76d0151 0x1a9401940018002 0x1b9a019c4730d5e 0x1244249803d002a)) (q (w 0x155c1cd40158902 0xbe00d802e80df 0x17c11f8517006d 0xe040234073800a) (w 0x30428582a50082 0x13642ae85230d7e 0xfcc2ad85530ab2 0x1060388281075e))))) (q (q (q (q (w 0x120408780430929 0xfcc03785348087 0x11e237854f0502 0x1702008c3f30021) (w 0x126a030c06500c2 0x1672032c4810746 0x1be36685c701ce 0x1c609f86f30b39)) (q (w 0x1e62c080f70b05 0x1fe07980f90b39 0x19e1ce83a100cd 0xdac2688373007d) (w 0xa041068077006a 0x1fc03c403581ee 0x1e6002810e807f 0xe2022c02f0089))) (q (q (w 0x824026403988ee 0x5602d8014809b 0x10ca006c00d0865 0x1054219407f8826) (w 0x22610d8432810f 0x10ca012c0250865 0x51c219408b8282 0x260048432811b)) (q (w 0x1902047c153082d 0x21c03f86250022 0x1fe03f847c810f 0x6f40fd808b02e9) (w 0x1daa045c5dd04ae 0x25e0b5825b0ade 0x7dc25180170101 0xaca00bc09703f6)))) (q (q (q (w 0xd742c940818166 0x10c403140978c22 0x23403c8497002e 0x22c0b5848103f6) (w 0x16c045824b00b6 0x172c0bd8074802f 0x196c23b80370746 0x5a031c05b000a)) (q (w 0x183c12d808906aa 0xdc34d80630dce 0x16c1b9873f095a 0x18e0bb873e802f) (w 0xe8c01b4017802e 0x10c402e408d80b6 0xdc34d80670086 0x10e02d80050d1e))) (q (q (w 0x162439f801706e6 0xdc1658066802f 0x4ca02ec05b0902 0x1d204cc73f000a) (w 0x18204ec077095a 0x2140e440618086 0x10a411a8655022a 0x19a4347869b00ba)) (q (w 0x11cc1058373095a 0x18c1978061013a 0x1cfc253801706e6 0xd6431840178132) (w 0x1552031c01700c3 0x8d432081150052 0x1a3c34d805d0852 0x1924002864308e6)))))))) (q (q (q (q (q (q (w 0x1674106816106e6 0x17623b817a8053 0x181c04483550115 0x2340c085c700ba) (w 0xa434780370d36 0x1432183730b3a 0x5c031835d00b6 0x172c02e860e8053)) (q (w 0xa427440378b4e 0x10c3264029802e 0x1841b985bb0706 0x192a014c029002e) (w 0x11f200bc029002e 0xc7c03e4029811e 0x16c37340438642 0x18e02d857880c3))) (q (q (w 0x11203ec05b0e99 0x16c017404580b6 0x21602d86fa805f 0x22a039c05b00e5) (w 0x18ec19a405b80b6 0x157431183368117 0xaf426884cf0d4a 0xb0a046c61f0182)) (q (w 0x1a9429083370086 0x12404584d109aa 0x19542ab80108087 0xb4214842f0a6a) (w 0x8f403982f3002a 0x1b7c03283a3010a 0x77c0d68039006e 0x1974002865b08e6)))) (q (q (q (w 0xb7c0308390805b 0x108403c807d02ca 0x15a4008816b0852 0x244049855700b6) (w 0x187c29a80190232 0xa042a78047006a 0x1fc2e583ef0caa 0x183c044872308fa)) (q (w 0x12042468167005a 0x1432d80f700be 0x5c256820d0c3a 0x662c4819306b2) (w 0xd6400c807702cd 0x6608084f50326 0x214039842f0029 0x1742e386df0746))) (q (q (w 0x18c403f80890c0e 0x9aa016c0050c86 0xec01181a3030e 0x2dc1d783f70c3e) (w 0x73422b85310aba 0xa0419a85390986 0x1c8c037820d08e6 0x59411a84230c0e)) (q (w 0x130c2ab80110852 0xa0419a85390a6a 0x18542ce802d0c82 0x192400286430c8a) (w 0x179c1ac863102c2 0x5c00c86250c92 0x23402140198326 0x19c36884370042))))) (q (q (q (q (w 0xcdc11a845504ca 0x30426886a50066 0x1dc2398049041e 0x59c09980f70043) (w 0xd6427a80050016 0x18a011c1010b12 0x1c741d18015085e 0x179c010807100de)) (q (w 0x190c32480570c82 0x8c2ce86250c62 0x5c1ac80190016 0x64c1ae8193000a) (w 0x2e001819306b6 0x2c27440158b12 0x129c041400b802a 0x2e1ed800a802b))) (q (q (w 0xeaa00bc0030d91 0x2403f401986b2 0x96402240218016 0x5e00c80168047) (w 0x5a016c4f50b39 0x5a00cc0190be6 0x5600c8345002a 0x1d401840198c66)) (q (w 0x129c39f80190002 0x41ad80308033 0xce25380150c66 0x172c36f83a30045) (w 0x8402481370206 0x1432d80f7040e 0xc433480330c5a 0x2c00a86330002)))) (q (q (q (w 0x1cfc00c860f094e 0x40184019895a 0x4e00580128003 0x9a00fc00b003d) (w 0x2c01540238016 0xae0058044804f 0xba018c00b00b1 0x2c00e402f8016)) (q (w 0xce005806a803b 0x3a00dc00b0035 0x2c004400f8016 0x9600580248013) (w 0x1922005c00b0019 0x25405e400d8032 0xde00c8674806b 0xd7401b40218042))) (q (q (w 0x95402680548073 0x190c09b800d0352 0x26c0108037000a 0xee00c80390b3a) (w 0x12a021c35b006d 0x9fc26384c9009e 0x1b1438280530536 0x1c8418a853700a2)) (q (w 0x6a41fc803f0b06 0x179a01fc59d0092 0xfc07d80cf0056 0x3443538091013e) (w 0x171c1d185230996 0x13ac26b80350076 0x190c09b83f90c0a 0x340d48037000a)))))) (q (q (q (q (q (w 0x18c402186250092 0xe42ce8209002a 0x56a015c0210032 0x124015804d04ce) (w 0xfe409b80430c4a 0x82401b80050c86 0x640d480390b3a 0x179a010c021001a)) (q (w 0xdc006802100e6 0xec2e383a3002a 0xc2f340158032 0x181c00680150032) (w 0xbc33440038032 0x3603683ab0006 0x3401784a5000e 0x7a001c0030756))) (q (q (w 0x1e0078069004a 0xeaa006c25502d1 0x1ec1d5400f86ba 0x5c0b34015805a) (w 0x129c00bc0170c62 0x20200bc01705fe 0x19c2f7801308d6 0x1c01e816f0016)) (q (w 0xc401382f704ca 0xeac24080090046 0x3439840078006 0x11bc00385bf00e6) (w 0x3dc19786550cd2 0x81c1d580170002 0x12d42568003002a 0xdcc1b5400b894e)))) (q (q (q (w 0x171c214809b0d1e 0x1cc02083a3010e 0xa0403885bb0cfa 0x191423e8007040e) (w 0x189430386430c82 0x14000864d06b6 0x2e435383ab0012 0x2c00b832f002a)) (q (w 0x1e00582ff0006 0xeac003802f0b11 0x193425286490013 0xeac0038009005e) (w 0x18940198596800f 0x2600180070c06 0xc303801d0b25 0x7427a400b800e))) (q (q (w 0xeac1ad8008801b 0x1c1a004c345001e 0x148c008853b088e 0x138c27586730aba) (w 0x12409b815d09ca 0x19242ce86430352 0x5c00381550c82 0x2c004800d0006)) (q (w 0xd141d58005001e 0x25a004c0070006 0x11ec0048211040a 0xa2004c0070756) (w 0x1c001800506b6 0xe1d580090036 0x5c001869d0001 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h64 h108 h112 h120 h122 h123 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751865 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1395 32),Z2663,Z4052⟩,⟨Z492,Z1726,(R u127 (R u121 Z3132 121) 127),Z492⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),Z3572,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2347,Z3895,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1435,(R u101 (R u85 Z2736 85) 101),Z4098⟩,⟨Z521,Z1775,(R (R u127 (R Z3262 u123 123) 127) u128 128),Z521⟩,⟨Z922,(R u57 Z2074 57),Z3656,Z922⟩,⟨Z1189,(R u127 Z2425 127),Z3933,Z1189⟩⟩,⟨⟨Z156,Z1533,(R u127 Z2852 127),(R Z4133 u112 112)⟩,⟨(R Z591 u44 44),(R Z1842 u44 44),Z3337,(R Z591 u44 44)⟩,⟨Z967,(R u108 Z2156 108),Z3721,Z967⟩,⟨(R u121 Z1280 121),Z2567,Z3959,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1600 u96 96),(R u121 Z2939 121),Z4157⟩,⟨Z775,(R u37 Z1906 37),Z3505,Z775⟩,⟨Z1019,(R u108 Z2265 108),Z3789,Z1019⟩,⟨Z1358,Z2630,(R Z4010 u120 120),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1402,Z2677,Z4057⟩,⟨Z502,Z1735,(R u127 (R u121 Z3144 121) 127),Z502⟩,⟨(R u85 (R u65 Z873 65) 85),Z2016,Z3579,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1142 21),Z2365,Z3916,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1447,Z2753,Z4107⟩,⟨Z532,Z1791,(R u64 (R u32 Z3282 32) 64),Z532⟩,⟨Z929,(R u121 Z2102 121),Z3665,Z929⟩,⟨(R u32 Z1200 32),Z2439,Z3937,(R u32 Z1200 32)⟩⟩,⟨⟨Z161,Z1545,Z2882,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u108 Z606 108),(R u108 Z1846 108),Z3385,(R u108 Z606 108)⟩,⟨Z972,(R Z2192 u44 44),Z3752,Z972⟩,⟨Z1309,Z2580,Z3973,Z1309⟩⟩,⟨⟨Z462,(R u64 (R u32 Z1622 32) 64),(R u121 Z2943 121),(R Z4163 u120 120)⟩,⟨Z784,(R u101 Z1934 101),Z3512,Z784⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2278 37),Z3813,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1365,(R Z2642 u123 123),Z4024,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1411 32),Z2687,Z4062⟩,⟨Z512,Z1757,(R (R Z3205 u122 122) u128 128),Z512⟩,⟨Z896,Z2028,Z3619,Z896⟩,⟨(R u85 Z1159 85),(R Z2377 u112 112),Z3923,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1484 85),Z2799,(R Z4115 u112 112)⟩,⟨Z555,Z1808,Z3318,Z555⟩,⟨Z941,Z2135,Z3707,Z941⟩,⟨(R u57 Z1245 57),(R u121 Z2516 121),Z3944,(R u57 Z1245 57)⟩⟩,⟨⟨Z378,(R u32 Z1554 32),(R u57 Z2918 57),Z4142⟩,⟨Z671,(R u101 Z1889 101),Z3433,Z671⟩,⟨Z985,(R u108 Z2197 108),Z3763,Z985⟩,⟨Z1314,(R Z2591 u122 122),Z3986,Z1314⟩⟩,⟨⟨Z472,(R u37 (R u1 Z1677 1) 37),(R u57 Z2955 57),Z472⟩,⟨(R u32 Z793 32),(R u101 Z1941 101),Z3521,(R u32 Z793 32)⟩,⟨(R u85 Z1066 85),(R u101 Z2320 101),Z3830,(R u85 Z1066 85)⟩,⟨Z1372,Z2648,Z4034,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1428,(R u37 (R u21 Z2710 21) 37),Z4087⟩,⟨Z517,Z1770,(R u127 Z3252 127),Z517⟩,⟨Z901,(R (R Z2058 u112 112) u120 120),Z3649,Z901⟩,⟨(R u85 Z1169 85),Z2389,Z3929,(R u85 Z1169 85)⟩⟩,⟨⟨Z149,(R u32 Z1512 32),Z2813,Z4125⟩,⟨Z565,Z1813,Z3327,Z565⟩,⟨Z946,(R Z2141 u44 44),Z3715,Z946⟩,⟨(R u121 Z1268 121),Z2562,Z3951,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,(R u127 Z1595 127),(R u57 Z2926 57),Z4148⟩,⟨Z749,(R u101 Z1895 101),Z3439,Z749⟩,⟨Z1011,(R u108 Z2252 108),Z3782,Z1011⟩,⟨(R Z1338 u122 122),Z2615,Z4002,(R Z1338 u122 122)⟩⟩,⟨⟨Z478,(R u101 (R u65 Z1703 65) 101),(R u57 Z3015 57),Z478⟩,⟨(R u32 Z797 32),(R u37 Z1961 37),Z3564,(R u32 Z797 32)⟩,⟨(R u85 Z1106 85),Z2340,Z3861,(R u85 Z1106 85)⟩,⟨(R Z1391 u123 123),Z2654,Z4043,(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1397,Z2666,Z4053⟩,⟨Z495,Z1727,(R u121 Z3137 121),Z495⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1998 101),Z3574,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1112 85),Z2348,(R Z3909 u112 112),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1436,(R u101 (R u85 Z2742 85) 101),Z4099⟩,⟨Z522,Z1782,(R u127 (R Z3263 u123 123) 127),Z522⟩,⟨Z923,(R u57 Z2080 57),Z3658,Z923⟩,⟨(R u32 Z1191 32),(R u127 Z2427 127),Z3934,(R u32 Z1191 32)⟩⟩,⟨⟨Z158,Z1536,(R Z2855 u120 120),(R Z4134 u112 112)⟩,⟨(R u108 Z595 108),(R Z1843 u44 44),Z3339,(R u108 Z595 108)⟩,⟨Z969,(R Z2168 u122 122),Z3722,Z969⟩,⟨Z1282,Z2568,Z3963,Z1282⟩⟩,⟨⟨(R u65 Z447 65),(R u32 Z1609 32),(R u121 Z2940 121),Z4158⟩,⟨Z778,(R u37 Z1908 37),Z3508,Z778⟩,⟨Z1038,(R u108 Z2269 108),Z3791,Z1038⟩,⟨Z1362,Z2636,Z4012,Z1362⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1405 32),Z2681,Z4058⟩,⟨Z503,Z1750,(R u121 Z3150 121),Z503⟩,⟨(R u85 (R u65 Z875 65) 85),Z2017,Z3601,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1144 21),Z2372,Z3918,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1462 21),Z2777,Z4108⟩,⟨Z541,Z1797,(R u64 (R u32 Z3283 32) 64),Z541⟩,⟨Z930,(R u121 Z2106 121),Z3666,Z930⟩,⟨Z1235,(R u64 Z2443 64),Z3938,Z1235⟩⟩,⟨⟨(R Z272 u5 5),Z1546,(R u57 Z2914 57),(R Z4138 u112 112)⟩,⟨(R u108 Z610 108),Z1867,Z3397,(R u108 Z610 108)⟩,⟨Z980,(R Z2193 u44 44),Z3756,Z980⟩,⟨Z1310,Z2586,(R Z3977 u120 120),Z1310⟩⟩,⟨⟨Z463,(R u32 Z1627 32),(R u121 Z2944 121),Z463⟩,⟨(R u32 Z787 32),(R u101 Z1936 101),Z3514,(R u32 Z787 32)⟩,⟨(R u85 Z1060 85),(R u37 Z2287 37),Z3817,(R u85 Z1060 85)⟩,⟨Z1366,(R Z2644 u123 123),(R Z4025 u112 112),Z1366⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1422,Z2688,Z4063⟩,⟨Z513,Z1758,(R (R Z3206 u122 122) u128 128),Z513⟩,⟨Z897,Z2029,Z3620,Z897⟩,⟨(R u85 Z1166 85),Z2382,Z3924,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1496,(R Z2802 u120 120),(R Z4120 u120 120)⟩,⟨Z556,Z1809,Z3321,Z556⟩,⟨Z943,(R Z2138 u44 44),Z3708,Z943⟩,⟨(R u57 Z1248 57),Z2537,Z3945,(R u57 Z1248 57)⟩⟩,⟨⟨Z379,(R u32 Z1558 32),(R u57 Z2920 57),Z4143⟩,⟨Z678,(R u101 Z1890 101),Z3434,Z678⟩,⟨Z989,(R u108 Z2201 108),Z3775,Z989⟩,⟨Z1325,(R Z2593 u122 122),Z3992,Z1325⟩⟩,⟨⟨Z473,(R u37 (R u1 Z1678 1) 37),(R u57 Z2956 57),Z473⟩,⟨(R u32 Z794 32),Z1958,Z3524,(R u32 Z794 32)⟩,⟨(R u85 Z1069 85),Z2329,Z3833,(R u85 Z1069 85)⟩,⟨Z1381,Z2650,Z4040,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1429,(R u37 (R u21 Z2716 21) 37),Z4088⟩,⟨Z518,Z1771,(R (R u127 (R Z3258 u123 123) 127) u128 128),Z518⟩,⟨Z903,Z2064,Z3651,Z903⟩,⟨(R u85 Z1170 85),(R Z2406 u63 63),Z3930,(R u85 Z1170 85)⟩⟩,⟨⟨Z150,(R u32 Z1513 32),(R u127 Z2849 127),Z4128⟩,⟨(R Z588 u44 44),Z1818,Z3328,(R Z588 u44 44)⟩,⟨Z954,(R Z2143 u44 44),Z3716,Z954⟩,⟨(R u121 Z1271 121),Z2563,(R Z3952 u112 112),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u127 Z1597 127),(R u57 Z2927 57),(R Z4150 u120 120)⟩,⟨Z757,(R u101 Z1898 101),Z3463,Z757⟩,⟨Z1013,(R u108 Z2257 108),Z3783,Z1013⟩,⟨(R Z1339 u122 122),Z2616,Z4004,(R Z1339 u122 122)⟩⟩,⟨⟨Z479,(R u101 (R u65 Z1704 65) 101),Z3052,Z479⟩,⟨Z805,(R u37 Z1969 37),Z3568,Z805⟩,⟨(R u85 Z1107 85),Z2341,Z3868,(R u85 Z1107 85)⟩,⟨(R Z1392 u123 123),Z2657,Z4044,(R Z1392 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1399 32),Z2672,Z4055⟩,⟨Z497,Z1729,(R u121 Z3138 121),Z497⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3577,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1129,Z2353,Z3910,Z1129⟩⟩,⟨⟨(R u65 Z70 65),Z1440,(R u101 (R u85 Z2745 85) 101),(R Z4105 u112 112)⟩,⟨Z528,Z1785,(R u64 (R u32 Z3279 32) 64),Z528⟩,⟨Z925,(R u121 Z2096 121),Z3660,Z925⟩,⟨(R u32 Z1193 32),(R u127 Z2428 127),Z3935,(R u32 Z1193 32)⟩⟩,⟨⟨Z159,Z1543,(R u64 Z2861 64),(R Z4135 u112 112)⟩,⟨(R u108 Z601 108),(R Z1844 u44 44),Z3341,(R u108 Z601 108)⟩,⟨Z970,Z2170,Z3724,Z970⟩,⟨Z1288,Z2573,Z3965,Z1288⟩⟩,⟨⟨(R u65 Z450 65),(R u64 (R u32 Z1615 32) 64),(R u121 Z2941 121),Z4159⟩,⟨(R u32 Z780 32),(R u37 Z1910 37),Z3509,(R u32 Z780 32)⟩,⟨(R u21 Z1044 21),(R (R u108 Z2271 108) u112 112),Z3792,(R u21 Z1044 21)⟩,⟨Z1363,Z2639,Z4013,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1406 32),Z2682,Z4059⟩,⟨Z504,Z1752,Z3158,Z504⟩,⟨Z883,Z2022,Z3616,Z883⟩,⟨(R u85 Z1156 85),Z2374,Z3919,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),Z2796,(R Z4110 u120 120)⟩,⟨Z544,Z1799,(R u64 (R u32 Z3284 32) 64),Z544⟩,⟨Z932,Z2112,Z3668,Z932⟩,⟨(R u57 Z1239 57),(R Z2457 u44 44),Z3940,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z323 u5 5),(R Z1547 u96 96),(R u57 Z2916 57),(R Z4139 u112 112)⟩,⟨Z612,(R u37 Z1873 37),Z3412,Z612⟩,⟨Z982,(R Z2194 u44 44),Z3758,Z982⟩,⟨Z1311,(R Z2588 u122 122),Z3979,Z1311⟩⟩,⟨⟨Z469,(R u37 (R u1 Z1666 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z469⟩,⟨(R u32 Z789 32),(R u101 Z1937 101),Z3515,(R u32 Z789 32)⟩,⟨(R u85 Z1061 85),(R u101 Z2304 101),Z3823,(R u85 Z1061 85)⟩,⟨Z1367,(R Z2645 u123 123),(R Z4030 u120 120),Z1367⟩⟩⟩,⟨⟨⟨Z35,Z1423,Z2693,(R Z4085 u112 112)⟩,⟨Z515,Z1760,(R (R Z3207 u122 122) u128 128),Z515⟩,⟨Z898,Z2030,Z3632,Z898⟩,⟨(R u85 Z1167 85),Z2383,Z3927,(R u85 Z1167 85)⟩⟩,⟨⟨Z139,Z1500,(R Z2803 u120 120),Z4122⟩,⟨Z560,Z1811,Z3322,Z560⟩,⟨Z944,(R Z2139 u44 44),Z3712,Z944⟩,⟨(R u57 Z1251 57),Z2541,Z3949,(R u57 Z1251 57)⟩⟩,⟨⟨Z402,(R u32 Z1559 32),(R u57 Z2921 57),(R Z4144 u120 120)⟩,⟨Z719,(R u101 Z1891 101),Z3436,Z719⟩,⟨Z990,(R u108 Z2203 108),Z3776,Z990⟩,⟨(R Z1336 u122 122),Z2594,(R Z3999 u112 112),(R Z1336 u122 122)⟩⟩,⟨⟨Z474,(R u101 (R u65 Z1692 65) 101),(R u57 Z3013 57),Z474⟩,⟨Z795,(R u37 Z1959 37),Z3525,Z795⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2330,Z3835,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1389 u123 123),Z2651,(R Z4041 u112 112),(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1430,(R u37 (R u21 Z2719 21) 37),(R Z4095 u120 120)⟩,⟨Z519,Z1773,(R (R u127 (R Z3259 u123 123) 127) u128 128),Z519⟩,⟨Z906,(R u57 Z2067 57),Z3652,Z906⟩,⟨(R u85 Z1171 85),(R u127 Z2420 127),(R Z3931 u112 112),(R u85 Z1171 85)⟩⟩,⟨⟨Z151,Z1525,(R u127 Z2850 127),(R Z4129 u120 120)⟩,⟨(R Z589 u44 44),Z1819,Z3331,(R Z589 u44 44)⟩,⟨Z956,(R u108 Z2144 108),Z3718,Z956⟩,⟨(R u121 Z1274 121),Z2565,Z3953,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 Z1598 127),(R u57 Z2928 57),(R Z4154 u120 120)⟩,⟨Z763,(R u101 (R Z1904 u69 69) 101),Z3465,Z763⟩,⟨Z1014,(R u108 Z2259 108),Z3784,Z1014⟩,⟨(R Z1340 u122 122),Z2618,Z4008,(R Z1340 u122 122)⟩⟩,⟨⟨Z480,Z1712,(R (R (R Z3100 u122 122) u123 123) u128 128),Z480⟩,⟨(R (R Z827 u96 96) u112 112),(R u101 Z1987 101),Z3569,(R (R Z827 u96 96) u112 112)⟩,⟨(R u85 Z1108 85),Z2342,Z3875,(R u85 Z1108 85)⟩,⟨(R Z1393 u123 123),Z2659,(R Z4046 u120 120),(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1400 32),Z2675,(R Z4056 u112 112)⟩,⟨Z499,Z1732,(R u127 (R u121 Z3143 121) 127),Z499⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3578,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1140 21),Z2361,(R Z3914 u120 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1441 u96 96),(R u101 (R u85 Z2746 85) 101),Z4106⟩,⟨Z531,Z1788,(R u64 (R u32 Z3280 32) 64),Z531⟩,⟨Z927,(R u121 Z2100 121),Z3663,Z927⟩,⟨Z1195,(R Z2430 u112 112),(R Z3936 u120 120),Z1195⟩⟩,⟨⟨Z160,Z1544,Z2862,(R Z4136 u112 112)⟩,⟨(R u108 Z604 108),Z1845,Z3375,(R u108 Z604 108)⟩,⟨Z971,(R Z2191 u44 44),Z3746,Z971⟩,⟨Z1296,Z2579,(R Z3972 u112 112),Z1296⟩⟩,⟨⟨Z459,(R u64 (R u32 Z1616 32) 64),(R u121 Z2942 121),(R Z4162 u120 120)⟩,⟨(R u32 Z783 32),(R u37 Z1913 37),Z3510,(R u32 Z783 32)⟩,⟨(R u21 Z1050 21),Z2276,Z3794,(R u21 Z1050 21)⟩,⟨Z1364,(R Z2641 u123 123),Z4018,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1408,Z2683,(R Z4061 u120 120)⟩,⟨Z507,Z1754,Z3193,Z507⟩,⟨Z894,Z2023,Z3618,Z894⟩,⟨(R u85 Z1157 85),Z2375,Z3921,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1478 85),Z2797,Z4112⟩,⟨Z546,Z1801,Z3317,Z546⟩,⟨Z936,Z2117,Z3670,Z936⟩,⟨(R u57 Z1242 57),(R u57 Z2490 57),Z3942,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z326 u5 5),Z1553,(R u57 Z2917 57),Z4141⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),Z3432,Z647⟩,⟨Z983,(R Z2195 u44 44),Z3761,Z983⟩,⟨Z1312,(R Z2589 u122 122),Z3984,Z1312⟩⟩,⟨⟨Z471,(R u37 (R u1 Z1672 1) 37),(R u57 Z2954 57),Z471⟩,⟨Z790,(R u101 Z1939 101),Z3519,Z790⟩,⟨(R u85 Z1062 85),(R u101 Z2307 101),Z3829,(R u85 Z1062 85)⟩,⟨Z1370,Z2647,Z4032,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1424,(R Z2696 u120 120),(R Z4086 u112 112)⟩,⟨Z516,Z1765,(R (R Z3210 u122 122) u128 128),Z516⟩,⟨Z899,Z2050,Z3644,Z899⟩,⟨(R u85 Z1168 85),Z2387,Z3928,(R u85 Z1168 85)⟩⟩,⟨⟨Z141,(R u32 Z1511 32),Z2806,(R Z4124 u112 112)⟩,⟨Z564,Z1812,Z3325,Z564⟩,⟨Z945,(R Z2140 u44 44),Z3713,Z945⟩,⟨(R u121 Z1265 121),Z2557,Z3950,(R u121 Z1265 121)⟩⟩,⟨⟨Z404,(R u127 Z1592 127),(R u57 Z2922 57),Z4146⟩,⟨Z747,(R u101 Z1894 101),Z3437,Z747⟩,⟨Z999,(R Z2222 u123 123),Z3780,Z999⟩,⟨(R Z1337 u122 122),Z2604,(R Z4000 u112 112),(R Z1337 u122 122)⟩⟩,⟨⟨Z475,(R u101 (R u65 Z1698 65) 101),(R u57 Z3014 57),Z475⟩,⟨(R u32 Z796 32),(R u37 Z1960 37),Z3563,(R u32 Z796 32)⟩,⟨(R u21 Z1080 21),Z2336,Z3854,(R u21 Z1080 21)⟩,⟨(R Z1390 u123 123),Z2653,Z4042,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1434,(R u37 (R u21 Z2720 21) 37),(R Z4096 u120 120)⟩,⟨Z520,Z1774,(R (R u127 (R Z3260 u123 123) 127) u128 128),Z520⟩,⟨Z920,(R u57 Z2070 57),Z3653,Z920⟩,⟨(R u32 Z1187 32),(R u127 Z2424 127),Z3932,(R u32 Z1187 32)⟩⟩,⟨⟨Z155,Z1532,Z2851,Z4131⟩,⟨(R Z590 u44 44),(R Z1839 u44 44),Z3335,(R Z590 u44 44)⟩,⟨Z957,Z2152,Z3719,Z957⟩,⟨(R u121 Z1277 121),Z2566,(R Z3957 u120 120),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z440 65),(R u127 Z1599 127),(R u57 Z2929 57),(R Z4155 u120 120)⟩,⟨Z773,Z1905,Z3491,Z773⟩,⟨Z1015,(R u108 Z2263 108),Z3786,Z1015⟩,⟨Z1341,Z2619,(R Z4009 u120 120),Z1341⟩⟩,⟨⟨Z491,Z1723,Z3105,Z491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),Z3570,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),Z2345,Z3881,(R u85 Z1109 85)⟩,⟨Z1394,Z2660,Z4048,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
