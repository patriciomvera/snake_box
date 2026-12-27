import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1753992 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695672337) (lf 1794139) (lf 8523833403)) (node (lf 9961593105864873598982) (lf 2105533) (lf 69825364418639) (lf 3211529)) (node (lf 1777813) (lf 647245) (lf 61029942616103) (lf 3228003)) (node (lf 123705863938193) (lf 132505178595473) (lf 69826572574799) (lf 123705863938193))) (node (node (lf 11074084997) (lf 507926) (lf 68725987057755) (lf 139105067180221)) (node (lf 114908697059465) (lf 125907840344261) (lf 122610245099679) (lf 3227941)) (node (lf 33537319477275) (lf 14027432133) (lf 7047274597) (lf 1179664)) (node (lf 1324114368627269638) (lf 5704933395) (lf 1144046262788145326) (lf 1324114368627269638))) (node (node (lf 10134560903) (lf 4094009373) (lf 123709890978005) (lf 69827176546398)) (node (lf 5704425491) (lf 56629748359175) (lf 436900847076114464) (lf 3277117)) (node (lf 34636831121435) (lf 7449862223) (lf 131957033566408) (lf 1867876)) (node (lf 12685025453) (lf 121510330671253) (lf 9445818464106941382832) (lf 12685025453))) (node (node (lf 13490004103) (lf 4228243487) (lf 9298167940976811344076) (lf 141304224686305)) (node (lf 2080563207) (lf 1035941177416278150) (lf 55531981545509) (lf 3244363)) (node (lf 1297054836638056464) (lf 62127843434569) (lf 132507057823949) (lf 1297054836638056464)) (node (lf 4228243471) (lf 8191327264458147414166) (lf 2056403) (lf 4228243471)))) (node (node (node (lf 1204357) (lf 132503030849681) (lf 6376087635) (lf 16980598971)) (node (lf 96217938927759) (lf 1613893) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 10404224882845128286226) (lf 1695949) (lf 61029808136231) (lf 3244397)) (node (lf 1843361) (lf 132506252353741) (lf 69826438094895) (lf 1843361))) (node (node (lf 13221601413) (lf 4094124059) (lf 68725718605853) (lf 139104127525053)) (node (lf 7674638256168252850316) (lf 125908377247941) (lf 140202699579551) (lf 3260711)) (node (lf 51129505521685) (lf 15906480325) (lf 7047274569) (lf 86871887822876)) (node (lf 1433773) (lf 14430150867) (lf 62129856946257) (lf 1433773))) (node (node (lf 13355835527) (lf 11658900734477227884572) (lf 121510733455517) (lf 9445881521099734106334)) (node (lf 5704425477) (lf 12027736546106405347334) (lf 123709890961617) (lf 3350935)) (node (lf 52231030431767) (lf 14966989007) (lf 62129722662957) (lf 2080894)) (node (lf 15906218149) (lf 9002984002601856041108) (lf 811091) (lf 15906218149))) (node (node (lf 13490069641) (lf 11732696719070832476190) (lf 1826911) (lf 1157564759124345056)) (node (lf 10256777031044682629126) (lf 360328107062231048) (lf 486445941139456068) (lf 3178833)) (node (lf 10805829789) (lf 62128917192781) (lf 132507057627309) (lf 10805829789)) (node (lf 12819243183) (lf 9076798001593970114710) (lf 9224480056518695862450) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 16174686353) (lf 16846135515) (lf 68727732019293)) (node (lf 113810124955783) (lf 46734143692805) (lf 123710025195679) (lf 3244315)) (node (lf 102815008792731) (lf 1679437) (lf 495453140528185382) (lf 3285391)) (node (lf 55528357404677) (lf 123709085524113) (lf 132507192058031) (lf 55528357404677))) (node (node (lf 1105927) (lf 12819341499) (lf 68725987057741) (lf 9445872513899808129212)) (node (lf 5570207763) (lf 1026932878649892996) (lf 9371954918371161194654) (lf 3195179)) (node (lf 121506572181645) (lf 15906480269) (lf 7584161865) (lf 109961766567966)) (node (lf 3288703013) (lf 14430134419) (lf 508966138500743216) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 12684992669) (lf 123709890928797) (lf 9445881518900173848766)) (node (lf 117108525670547) (lf 113812943986823) (lf 9445746397716005126304) (lf 3293509)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 68726792429645) (lf 131954818023496)) (node (lf 8707709976289488437388) (lf 52232641470487) (lf 2007267) (lf 8707709976289488437388))) (node (node (lf 112710479126669) (lf 17114325167) (lf 69825498701911) (lf 3227907)) (node (lf 14429708439) (lf 114912455614661) (lf 9003074085041039229124) (lf 3244381)) (node (lf 15100813471) (lf 62127843385361) (lf 139104127393965) (lf 15100813471)) (node (lf 11745419407) (lf 123709622509769) (lf 17114783975) (lf 11745419407)))) (node (node (node (lf 4630683653) (lf 294932) (lf 16846119067) (lf 68727664902236)) (node (lf 1187857) (lf 11953868503918762827780) (lf 140202833862863) (lf 3178785)) (node (lf 981886983818403986) (lf 6241755205) (lf 9076870068535266164902) (lf 3219847)) (node (lf 11544076420) (lf 8855446076609906966672) (lf 140203773452463) (lf 11544076420))) (node (node (lf 2617434119) (lf 1548349) (lf 68725718556701) (lf 69827243663455)) (node (lf 7748434236364146507923) (lf 56630151028807) (lf 1843297) (lf 3326251)) (node (lf 8117414157133615939724) (lf 7449747535) (lf 132506789388489) (lf 1638472)) (node (lf 3020201997) (lf 50583239802948) (lf 9445818464107210014928) (lf 3020201997))) (node (node (lf 1188959098322862084) (lf 1564735) (lf 139103053717709) (lf 17249067261)) (node (lf 117108525670533) (lf 127008023109831) (lf 194620404039779) (lf 3293511)) (node (lf 1318945) (lf 16040714383) (lf 13429734148748914294828) (lf 138554572243056)) (node (lf 7449485359) (lf 47834259308566) (lf 2023651) (lf 7449485359))) (node (node (lf 918828891648401540) (lf 1564861) (lf 69825498701855) (lf 3318163)) (node (lf 963857191810515078) (lf 7969930299079227113608) (lf 9003074083391570215076) (lf 3318163)) (node (lf 10805813393) (lf 132505178595529) (lf 1957999) (lf 10805813393)) (node (lf 16040452239) (lf 15101272277) (lf 8523849851) (lf 16040452239))))) (node (node (node (node (lf 155655) (lf 1369121227842879504) (lf 6376104027) (lf 13946306041455445753914)) (node (lf 87420906365063) (lf 2105521) (lf 52232641437727) (lf 3211535)) (node (lf 1777825) (lf 745549) (lf 57731273252903) (lf 3309923)) (node (lf 15100813469) (lf 123709085556937) (lf 69826572574767) (lf 15100813469))) (node (node (lf 13221568645) (lf 311318) (lf 53332555816989) (lf 141304224719037)) (node (lf 6493974569610265067656) (lf 125908377215173) (lf 140202699612319) (lf 3309861)) (node (lf 51129237069845) (lf 14832771277) (lf 57731273498697) (lf 109960827043856)) (node (lf 127005338427527) (lf 6107619411) (lf 1144045712428351662) (lf 127005338427527))) (node (node (lf 11208302727) (lf 8389107757) (lf 139103322218715) (lf 69827176546366)) (node (lf 1946329093) (lf 56630687948871) (lf 53332622934048) (lf 3326269)) (node (lf 34636831121431) (lf 7449731087) (lf 1941613) (lf 1884262)) (node (lf 11879686285) (lf 9003002018649834406084) (lf 9445818463007429755056) (lf 11879686285))) (node (node (lf 9731907717) (lf 8523341871) (lf 9298167940976811344028) (lf 17249050865)) (node (lf 47830836371463) (lf 1646665) (lf 59930430971973) (lf 3260747)) (node (lf 1297089471455674396) (lf 62128917192783) (lf 132507057823917) (lf 1297089471455674396)) (node (lf 7449600047) (lf 9076798002144061571222) (lf 2056371) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 8255168603) (lf 17114816731)) (node (lf 113810124972175) (lf 46734412161093) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 10404368998033204142098) (lf 1794253) (lf 495453140528414790) (lf 3309933)) (node (lf 15100813457) (lf 123709085556881) (lf 13503521126143398363182) (lf 15100813457))) (node (node (lf 11074183301) (lf 8254890043) (lf 53332555767885) (lf 9445872513900345131228)) (node (lf 7674638256168252850312) (lf 125907840311429) (lf 140202699514015) (lf 3309863)) (node (lf 51131384602653) (lf 13758931085) (lf 7584161893) (lf 1277980)) (node (lf 1532079) (lf 14698586323) (lf 508967238281003088) (lf 1532079))) (node (node (lf 11208417415) (lf 12685107357) (lf 139103053766813) (lf 9445881521099734106302)) (node (lf 10182981046450943836164) (lf 12027736550504854511622) (lf 9445746397716005191888) (lf 3178821)) (node (lf 3468132018089646800910) (lf 16040730831) (lf 68727060930637) (lf 123158724870216)) (node (lf 12684992653) (lf 9003002017000365523092) (lf 8188084306) (lf 12684992653))) (node (node (lf 1155085) (lf 12819325087) (lf 53332690034775) (lf 3162371)) (node (lf 10671546515) (lf 468414498119122952) (lf 486445941139456036) (lf 3211601)) (node (lf 123705863954589) (lf 53331750395921) (lf 139104127590605) (lf 123705863954589)) (node (lf 11879702671) (lf 123709622509781) (lf 16980549861) (lf 11879702671)))) (node (node (node (lf 2483101701) (lf 4093943829) (lf 14832853147) (lf 68727732019261)) (node (lf 783713206245908614) (lf 55531042086981) (lf 123710025162959) (lf 3277083)) (node (lf 120407194837147) (lf 5436448837) (lf 9076870068535266394310) (lf 3342703)) (node (lf 6778298373) (lf 8855446076609906966728) (lf 140203907735759) (lf 6778298373))) (node (node (lf 1543577607) (lf 12685107355) (lf 68725987057693) (lf 9335178535360133824700)) (node (lf 369309464572100627) (lf 1026937276964839556) (lf 9371954918371161129118) (lf 3244331)) (node (lf 6936696433977169445004) (lf 1695823) (lf 132506789404901) (lf 123155906297886)) (node (lf 4094042157) (lf 1744981) (lf 132507192107185) (lf 4094042157))) (node (node (lf 1122313) (lf 16980091053) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 10537312389) (lf 127008023060679) (lf 9445746397715736690848) (lf 3342661)) (node (lf 8191210140627843104910) (lf 13893165199) (lf 68726792429613) (lf 139651399532616)) (node (lf 1433647) (lf 52232641372183) (lf 2007251) (lf 1433647))) (node (node (lf 95118293049477) (lf 17114325151) (lf 53332690001951) (lf 3252619)) (node (lf 14429642887) (lf 114912455614601) (lf 9003074085041039229092) (lf 3277149)) (node (lf 10805829777) (lf 62128917192721) (lf 1080994217999302828) (lf 10805829777)) (node (lf 16040452263) (lf 15101272279) (lf 17114783959) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 4026826772) (lf 9224371956933029675162) (lf 68727664902204)) (node (lf 26940249612297) (lf 11953940561512800755716) (lf 123710025097375) (lf 3244321)) (node (lf 981886983952621714) (lf 7315497029) (lf 9076870067985174806694) (lf 3342715)) (node (lf 1368103) (lf 1728595) (lf 140203773255855) (lf 1368103))) (node (node (lf 4764917767) (lf 4094124061) (lf 68725718491165) (lf 69827243663423)) (node (lf 1220629) (lf 43435608825863) (lf 53332690051153) (lf 3211569)) (node (lf 8117414157133615890572) (lf 6375989319) (lf 131957033582820) (lf 1736788)) (node (lf 7315234853) (lf 50583239802900) (lf 9445818464107210014896) (lf 7315234853))) (node (node (lf 1188989884648439812) (lf 4228341791) (lf 121510330736797) (lf 141304358904033)) (node (lf 1237015) (lf 118211393151111) (lf 15504023779) (lf 3342663)) (node (lf 53328528793629) (lf 8781650092566125265038) (lf 13429788193594314162220) (lf 139654083887216)) (node (lf 4228243495) (lf 51682885550102) (lf 2023635) (lf 4228243495))) (node (node (lf 918828892453707908) (lf 1564849) (lf 69825364451415) (lf 3326211)) (node (lf 1777815) (lf 8560262138234951729288) (lf 9003074085041038983332) (lf 3342687)) (node (lf 1319069) (lf 114912858284177) (lf 69826572574823) (lf 1319069)) (node (lf 8781505959783715618958) (lf 14564368585) (lf 8389615707) (lf 8781505959783715618958))))) (node (node (node (node (lf 141838207991812) (lf 11879702673) (lf 6241869907) (lf 17114833147)) (node (lf 96216999387271) (lf 2105505) (lf 69825364418591) (lf 3244303)) (node (lf 1777801) (lf 745551) (lf 61029808365607) (lf 3342691)) (node (lf 1319057) (lf 132505178579145) (lf 69826438291535) (lf 1319057))) (node (node (lf 10000375941) (lf 4161060886) (lf 68725718605909) (lf 141304224653533)) (node (lf 7674566190327676371080) (lf 117111478853765) (lf 140202699579599) (lf 3211559)) (node (lf 51131384569883) (lf 15906513101) (lf 7584161895) (lf 126453501706256)) (node (lf 11678310534) (lf 5839151123) (lf 1974385) (lf 11678310534))) (node (node (lf 13355786375) (lf 8389107741) (lf 123709890977949) (lf 69827176415294)) (node (lf 46731190509573) (lf 56630687883271) (lf 53332622835744) (lf 3211583)) (node (lf 52229017165847) (lf 4058707078566841466894) (lf 68727060930661) (lf 1966192)) (node (lf 15906250925) (lf 8117540287063797563540) (lf 1007715) (lf 15906250925))) (node (node (lf 110510650499205) (lf 8523341855) (lf 9298167940976811278492) (lf 17249050849)) (node (lf 5838725143) (lf 44535120453701) (lf 57731139018789) (lf 3293515)) (node (lf 10805829789) (lf 53331750395977) (lf 139104396091597) (lf 10805829789)) (node (lf 4058562945784431820814) (lf 9076770979996205891734) (lf 1859795) (lf 4058562945784431820814)))) (node (node (node (lf 9798992004) (lf 16174686381) (lf 4501428942933745877018) (lf 17114816699)) (node (lf 113811198713999) (lf 55530505183301) (lf 123710025195735) (lf 3293463)) (node (lf 10404369013426501156891) (lf 1794255) (lf 495453140528414758) (lf 3342701)) (node (lf 1351717) (lf 132505178579089) (lf 140203907735783) (lf 1351717))) (node (node (lf 13221666949) (lf 4228341787) (lf 68725987057749) (lf 9445872513900345131196)) (node (lf 7674638256168252833928) (lf 125908377182341) (lf 9371954918371161194702) (lf 3326247)) (node (lf 103914386186381) (lf 15906611405) (lf 62129454227529) (lf 109961632350236)) (node (lf 12483674284) (lf 14295916691) (lf 508967238281003056) (lf 12483674284))) (node (node (lf 13355901063) (lf 16980091067) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 10537312403) (lf 118211393167559) (lf 8302034753247350751392) (lf 3227973)) (node (lf 7010483411371519295630) (lf 14027448463) (lf 68727060930605) (lf 125357748158536)) (node (lf 15906349229) (lf 9003002018649834291348) (lf 2023669) (lf 15906349229))) (node (node (lf 86321394720901) (lf 17114325179) (lf 69825498701915) (lf 3187075)) (node (lf 14429642899) (lf 468418346611163144) (lf 468429893160960036) (lf 3162451)) (node (lf 10805829777) (lf 62128917192777) (lf 139104127590573) (lf 10805829777)) (node (lf 16040468655) (lf 119311441764553) (lf 16980549845) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 491556) (lf 14967070931) (lf 68727731888189)) (node (lf 927837190414786694) (lf 46734412128261) (lf 140202833862871) (lf 3293467)) (node (lf 120407060603027) (lf 6241787981) (lf 9076870068535266394278) (lf 3252619)) (node (lf 1315106069726666756) (lf 8265082710607389065360) (lf 140203907735727) (lf 1315106069726666756))) (node (node (lf 2617319431) (lf 12819325083) (lf 68725718556749) (lf 9445872510601273245884)) (node (lf 10403094675) (lf 1630279) (lf 9371954918370892693662) (lf 3260715)) (node (lf 8117288054694580748428) (lf 5436465223) (lf 128108608659657) (lf 126454441230366)) (node (lf 7315267629) (lf 51132995624981) (lf 132507192074417) (lf 7315267629))) (node (node (lf 40133315338247) (lf 16980091037) (lf 123709890863261) (lf 141304359002353)) (node (lf 14295474325) (lf 118210990497927) (lf 9445746396616225063072) (lf 3211591)) (node (lf 8191210140627843072142) (lf 16040845519) (lf 68726792233005) (lf 126458870415456)) (node (lf 3288719399) (lf 51682885648454) (lf 2007219) (lf 3288719399))) (node (node (lf 112710479093893) (lf 140200551866527) (lf 69825498701903) (lf 3260675)) (node (lf 118208171532435) (lf 128107668906121) (lf 8707908163813707907236) (lf 3342685)) (node (lf 123705863954577) (lf 101553901283135817486237712) (lf 1135039063399170220) (lf 123705863954577)) (node (lf 12819226767) (lf 14564384969) (lf 16577781975) (lf 12819226767)))) (node (node (node (lf 9463472261) (lf 4228177943) (lf 1810525) (lf 68727664771132)) (node (lf 2951695233922430500872) (lf 11953940565911115702276) (lf 140202833862815) (lf 3326241)) (node (lf 1286173) (lf 7315628109) (lf 1908841) (lf 85771570872336)) (node (lf 6912598055) (lf 5839167571) (lf 1144046262788341966) (lf 6912598055))) (node (node (lf 4765048839) (lf 8389107771) (lf 105181121531399715726917660) (lf 69827243532351)) (node (lf 1946329107) (lf 56630687899719) (lf 53332689952801) (lf 3326257)) (node (lf 1302559) (lf 7449731143) (lf 128108541542600) (lf 1753174)) (node (lf 4094009357) (lf 46734747664404) (lf 8892402629997261095088) (lf 4094009357))) (node (node (lf 9731907719) (lf 8523341883) (lf 139103053717661) (lf 17249067249)) (node (lf 2080563219) (lf 127008023044231) (lf 1876069) (lf 3162443)) (node (lf 53328528793617) (lf 1712209) (lf 13429788191944442740780) (lf 139654889193596)) (node (lf 3154436111) (lf 122610110881991) (lf 2023603) (lf 3154436111))) (node (node (lf 1171471) (lf 2105535) (lf 52232909938719) (lf 3350935)) (node (lf 1319061) (lf 8560262142083443769480) (lf 1892455) (lf 3162467)) (node (lf 15100813469) (lf 132506252353743) (lf 62129856897103) (lf 15100813469)) (node (lf 1450033) (lf 15101272265) (lf 8389615675) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 16174686383) (lf 8255152219) (lf 16980599003)) (node (lf 113809185431687) (lf 1153025970829394080) (lf 69825364353055) (lf 3178773)) (node (lf 972865490509791368) (lf 181425459019852) (lf 56631493189671) (lf 3178861)) (node (lf 15100813457) (lf 114912724066449) (lf 69826438291503) (lf 15100813457))) (node (node (lf 11074117765) (lf 4228358203) (lf 51133398294557) (lf 141304224653501)) (node (lf 7674638247921714299016) (lf 125907571875973) (lf 122609976598687) (lf 3227943)) (node (lf 33537319477269) (lf 14832738501) (lf 62129454243913) (lf 131951059927056)) (node (lf 163831125229612) (lf 12470404365078758055954) (lf 62129856946281) (lf 163831125229612))) (node (node (lf 10134610055) (lf 68723570745373) (lf 139103053766869) (lf 69826371108926)) (node (lf 5704491029) (lf 12027664488512367419398) (lf 53332488618016) (lf 3277119)) (node (lf 52231030448159) (lf 14027448519) (lf 62129722662989) (lf 2064508)) (node (lf 12684992677) (lf 9003002018649834406036) (lf 1007699) (lf 12684992677))) (node (node (lf 13490004101) (lf 69823216607263) (lf 9298167940976408625308) (lf 17248952545)) (node (lf 5838659591) (lf 468418346611163204) (lf 59930162274341) (lf 3342667)) (node (lf 88521357631633) (lf 62127843418185) (lf 139104396091565) (lf 88521357631633)) (node (lf 11879702695) (lf 9076798002144061472918) (lf 1859763) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 14967087323) (lf 2072701)) (node (lf 96217938911367) (lf 55531042054213) (lf 140202833862875) (lf 3326231)) (node (lf 87421711769747) (lf 14631420108) (lf 468430992672604198) (lf 3211631)) (node (lf 6778363941) (lf 132506252353737) (lf 132507192058063) (lf 6778363941))) (node (node (lf 13221798021) (lf 549473243426676762) (lf 53332555767837) (lf 9445872513900345000124)) (node (lf 1812111379) (lf 954875284611965060) (lf 8265145767599913156766) (lf 3162411)) (node (lf 121508719730843) (lf 14832738445) (lf 7047258185) (lf 1294366)) (node (lf 1417261) (lf 14698602707) (lf 508967238012370992) (lf 1417261))) (node (node (lf 13356032135) (lf 139100906021021) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 14295408787) (lf 127007486189767) (lf 9445746397716005191840) (lf 3260741)) (node (lf 8191075032088930599054) (lf 14966972615) (lf 62129722466349) (lf 126457259802696)) (node (lf 15906218125) (lf 1761367) (lf 2056437) (lf 15906218125))) (node (node (lf 95118293082253) (lf 12819226783) (lf 53332690001999) (lf 3195139)) (node (lf 10671546503) (lf 468418346611146760) (lf 486445941139210276) (lf 3178845)) (node (lf 1319071) (lf 53331750363153) (lf 130307497500845) (lf 1319071)) (node (lf 12819226791) (lf 14564384981) (lf 16443547861) (lf 12819226791)))) (node (node (node (lf 2483200005) (lf 491540) (lf 14967070875) (lf 68726792364093)) (node (lf 927837191354310790) (lf 55531042021381) (lf 123710025162911) (lf 3326235)) (node (lf 120409073901723) (lf 7315529805) (lf 9076843046387410583718) (lf 3187075)) (node (lf 125905692565637) (lf 8855378520966094717072) (lf 132507191861423) (lf 125905692565637))) (node (node (lf 4764803079) (lf 9224227824150620029082) (lf 51132995575837) (lf 2089087)) (node (lf 10403111059) (lf 47834058006599) (lf 9371950412022486253726) (lf 3309867)) (node (lf 8117414157133615939732) (lf 6376005711) (lf 132506789404873) (lf 131951999451166)) (node (lf 4094009381) (lf 51132995510293) (lf 141303419363537) (lf 4094009381))) (node (node (lf 40133315338245) (lf 139100905906333) (lf 139103322218653) (lf 141304359002337)) (node (lf 14295408773) (lf 127007083520135) (lf 6913040483) (lf 3227975)) (node (lf 8191210140077751713934) (lf 14966972559) (lf 13429788193594314358860) (lf 139653412798566)) (node (lf 4228259887) (lf 51682885648406) (lf 2056439) (lf 4228259887))) (node (node (lf 112711552966797) (lf 140200551768223) (lf 53332689936415) (lf 3293443)) (node (lf 118208171532423) (lf 8560262142083443769540) (lf 9003056068993060733092) (lf 3211615)) (node (lf 15100813471) (lf 123709085573321) (lf 1135037413527748780) (lf 15100813471)) (node (lf 16040583343) (lf 123709622493385) (lf 2056315) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 507942) (lf 53332555817045) (lf 68726725247036)) (node (lf 2951695242168969052172) (lf 117111747322053) (lf 140202699612375) (lf 3178789)) (node (lf 18143888236565) (lf 6241755149) (lf 62129454243941) (lf 86871082516496)) (node (lf 6912532487) (lf 6107603027) (lf 1080995317645164718) (lf 6912532487))) (node (node (lf 9597689991) (lf 68723570860061) (lf 105181121517887267174711324) (lf 69826438225983)) (node (lf 46731190509587) (lf 47833655336967) (lf 53332622934096) (lf 3178813)) (node (lf 18144022454295) (lf 5302181903) (lf 131957033582792) (lf 1835104)) (node (lf 7315365933) (lf 50583239688212) (lf 9445818464107209818288) (lf 7315365933))) (node (node (lf 110510650499207) (lf 69823216705567) (lf 139103053652125) (lf 17249067233)) (node (lf 5838659603) (lf 963883583378350214) (lf 59930162520101) (lf 3195211)) (node (lf 53328528777233) (lf 53331750412361) (lf 139104396091621) (lf 53328528777233)) (node (lf 7449468967) (lf 9076798002144061571270) (lf 2056419) (lf 7449468967))) (node (node (lf 43433863667727) (lf 1548465) (lf 69825364451359) (lf 3178761)) (node (lf 1220745) (lf 8560262142083443753096) (lf 61029942616135) (lf 3195235)) (node (lf 10805813393) (lf 123709085573265) (lf 62129856897071) (lf 10805813393)) (node (lf 62125695688721) (lf 1008925627905638600) (lf 8523833435) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf523afc2bd07a9 0x19123b0c2c308de 0x1d9613287638bf2 0xee23b3c39d07ad) (w 0x6b23b4c6190b8e 0x1912136c26d04e2 0x197c26a476b8b8e 0x18d42e786308edb)) (q (w 0x17cc25283de8c63 0x1dbe15e83da8c6b 0x13ea3b8c4790ec9 0x25227ac4f50ba2) (w 0x15ec32144fb83f2 0x176c2f086488ee7 0x157c01682b08eeb 0x181c31583c3078e))) (q (q (w 0x46a3bbc3ab0bda 0x46e09a813b0466 0x8ce24d8491061d 0xf161e685d30789) (w 0x17b431585e1078d 0x1de60728220879b 0x1dee2f686050c55 0xf8a3bec39d0775)) (q (w 0x1e06078877f8be6 0x1e0e07580ef0019 0xf861f085db07cd 0x1aa21f3c493059a) (w 0x175c31546a98e22 0x9ac13781ac8f0b 0x1e2626b850a8f0f 0x1e2e30286590c5d)))) (q (q (q (w 0x1cca3c6c7190dbd 0x532399c18902de 0xfe439f478f84e6 0x197c26747918e76) (w 0x1e5629285ae8f27 0x13b2028c2d500a1 0xb4c1f247978b92 0x1e6e24b83e28f33)) (q (w 0x1e761ea85c70c81 0xf0a3c7c16f0f1d 0x1814316479f853e 0x1e8e16a83e08f43) (w 0x77410f47a5892a 0xa7c1e241dd83c2 0x1ea60b2814e8f4f 0x18c23d5c38f09a9))) (q (q (w 0x19e434647ad8abe 0x1adc37c86e48cf3 0x6b2346c1a7060e 0x1ebe12682530b2a) (w 0xcfe19f83430f39 0x1ae21a1c5ed0c5d 0x55235cc1a70cfa 0x18240d6479d84e6)) (q (w 0x1e0625487808f63 0xbf23d9c165020d 0x1a3a3dac2fb0642 0x1594318468f8cfa) (w 0xe741de47b788be 0x1eee24687a28f73 0xf823dec17d020d 0x17fc32247bf892e))))) (q (q (q (q (w 0x1ade35b81a68f83 0x1e760bb849d0f39 0x323e1c76b07ad 0x10cc30e47c581da) (w 0x1f2622d87a68f8f 0x12b23e5c069020d 0xa8c27b4417882e 0x1f361228214895b)) (q (w 0x162c183878d0e1d 0x1f4630286488f9f 0x15d23e9c7150ce1 0x72627884f70392) (w 0xc1c00287d30dc1 0x1f5638a86e08fa7 0xf523ebc5c509d5 0x112c20d47d988e2))) (q (q (w 0x95c0d647db8226 0x19f433d424f849e 0x19ee2e484e884af 0x2bc084467d8772) (w 0x4262fc8618815f 0x10bc3eec0c70775 0x1f861ce83d48fbf 0xc3a3f1c36d098d)) (q (w 0x17042dd83470ad2 0x17040e285b88fcb 0x1fa62dc85770fcf 0x13123f5c60d0359) (w 0xa3c1dc47ed86e6 0x19cc33880048fdf 0x170419285768ce3 0x4440a846738b76)))) (q (q (q (w 0x1fce18d86188fe3 0x69a3fac5430c31 0x171c30c46b38d66 0x171427447f78776) (w 0x1b8637083068ff3 0x182c25181130835 0x1ff6036813a8ff7 0x123ffc42b0771)) (q (w 0x542335c66d0cd6 0x10bc261466d821e 0x200e089830e9003 0x1f62402c6050c95) (w 0x43c09b4807873a 0x202e03780a89013 0x1d22406c0bb0795 0x292407c73d08e2))) (q (q (w 0x11741e3481180c6 0x205608981369027 0x91440bc0c7042d 0x206e2a286189033) (w 0x20762a682430c35 0x1e36183878d0ded 0xf52408c06d1021 0xd4c401481f8b8e)) (q (w 0x8ce119815502a2 0xf22410c4970999 0xc942dd48238752 0x15ec32048258b82) (w 0x20a621c83ba904f 0xbe417d838f0a75 0x124c1ef482b87e2 0xebc24683de905b)))))) (q (q (q (q (q (w 0x20c60c1813a905f 0x92e12582510359 0x20ce2c285870d19 0x1d9241ac5c90a1d) (w 0x62c2684837890a 0x20ee2e2850a9073 0x20f6229838309a9 0x190241fc2e50771)) (q (w 0x125c26948418bf2 0xdf424984d29087 0xe2422a84d4908b 0x123422284ce908f) (w 0x212e2a2861a9093 0x1872426c37105dd 0x20d41ec484f8bf2 0x214e088823690a3))) (q (q (w 0x69242ac111026d 0x18b242bc1ef0096 0x11428b48598abe 0x217619284d490b7) (w 0xf8212bc2570009 0x150c2df485f891a 0x218e26b850c90c3 0x1dfa432c2d705f9)) (q (w 0x1c07c4867892a 0x15ec2d640f98012 0x150c2fb863290d3 0x21b63f5864a90d7) (w 0x6b2437c44f078d 0x20a2438c253049a 0x136c2894829818e 0x21d62fc864290e7)))) (q (q (q (w 0x194432685950fd5 0xc1c3ea86cc90ef 0x177c27c47d58536 0x194243dc62b10f3) (w 0x13ea327c64f0bae 0xfc41f344fb86b2 0x19461f887a487cf 0x2042256c5ef0959)) (q (w 0x17ac43d47a582f2 0x8ce0b582329023 0x1219fc481067d 0x19bc00246778cee) (w 0x1633a80048cdf 0x69a33ac6af034d 0x1ad40d346af8d62 0x1ac636e8306834f))) (q (q (w 0xc1a35ac6df060d 0x1b9418346dd8dc6 0xc1e37383068dbf 0x13621d3c6ed074d) (w 0x1c1426c46e38e02 0x1b9e37f84d88dcb 0x1362376c70309b1 0x1c6c30144d98dfa)) (q (w 0x19d638b86748c07 0xe9a358c7170d61 0x1c5c26c43a78e2e 0x19be38c866e89b3) (w 0x1ad2357c7190d5d 0x1c6437346b58e32 0x1a8638a86a08dcf 0x1b32353c7150d4d))))) (q (q (q (q (w 0x1c5436b46cd8e2a 0x1b8e38a86e28daf 0x12367c7110d9d 0x1c440d340058e22) (w 0x1b7638886dc834f 0x1b4234ac6f90d29 0x1be436c46d18df2 0x19de37c86768db3)) (q (w 0x1a5a36fc6f90dbd 0x1b2435646978d92 0x1b0e36486c28d5b 0x1af234ec6c90d39) (w 0xc2c3bb46bd8d92 0x15841c485b88d93 0x1bf60e6862e8df3 0xca42f086ff8ae6))) (q (q (w 0xf342f683c7078a 0x9943bc43cd889e 0x33c06b800c8e03 0x120c23e86de8e07) (w 0x1bfe37f862a8e0b 0x1f4a388c2890795 0xbba38ac3a1073e 0x7143d8471786da)) (q (w 0x193238cc6310c5e 0x8140d6471b8c0a 0x11b43e047778416 0xd8c1b483068f63) (w 0x21f62a385aa90f7 0x1f6a43fc5e107c9 0x1f6e30384a1075e 0x220636f870b0ab9)))) (q (q (q (w 0x130a441c41f0771 0x17cc38d488588da 0x18b41968572910f 0x222e04580a89113) (w 0x19642548273110d 0x22162118884911b 0x191a447c32b00f5 0x18d2448c26508f2)) (q (w 0x11643cf4893859a 0x16ac4358640912b 0x225e06d83e290d7 0x19603680650159) (w 0xa1a44cc6590e35 0x15ec285489b84e6 0xda4263489d89ae 0x228612f8644913f))) (q (q (w 0x1e8a451c3410b55 0x151427447a381ee 0x9a40d386c6914b 0x2ec1e348a7844e) (w 0xcac01482b09153 0x22b61f683c69157 0x1872457c4a707c1 0x190a458c23f0bfa)) (q (w 0x191a459c1d703b2 0x1e8245ac1d703b2 0x1c1c2ad48b78cb2 0x75410f48b98d62) (w 0x197444d48bb83ae 0xdd435886e89137 0x17d416983de8dd3 0xa6412b86d2917b))))))) (q (q (q (q (q (q (w 0x19543e842998032 0x75c0ea8224917f 0x8960d9861e83af 0x23062a882930cf9) (w 0x143a461c1731135 0xd04285450f8076 0x143e01c850e918b 0x1b82463c4d709d1)) (q (w 0xc0c1ba48c986be 0x2c41d34375860a 0x22b21d3c3b5080a 0x198c3ad48ad8752) (w 0x19743ae475b8cb2 0x144a3acc75b0eb2 0x137c2e5475b85a6 0x1fe430d46118c22))) (q (q (w 0x232e1af82ec8ebb 0x892466c02f0019 0xfb43cc4225836a 0x163428c48cf8752) (w 0xc5c33e48d18be6 0x180432148d38626 0xf24193846491ab 0x235e2b387a088cb)) (q (w 0x236618983170ed1 0x5a443b820d050d 0x156246dc65d04e6 0x6fc46ec6df0e16) (w 0x2386389858a91bf 0x144a471c5fb0c39 0xb4c2c683e90bca 0x177c32948e58a6e)))) (q (q (q (w 0x2344472851310ae 0x215e16985f50b1a 0xee2468c29f05f1 0x9b443b48e5873e) (w 0x9b443648e78cba 0x21b632e820d040e 0x215a474c4d709d9 0x163441248578a6e)) (q (w 0x19742c6886d0a6e 0xfb41d488bc904b 0x23ae304862c917b 0x23b623a846d0dbd) (w 0x23be23a846d0dc1 0x6b2441c39f1105 0xc3a478c20d040e 0xc4c27448f3859a))) (q (q (w 0x1ed415982fa91eb 0x144c0f981a48f6b 0xd2417e48f78a2e 0xbf401182f691f3) (w 0x23ee15982f68047 0x3247ec04105f1 0xacc17c48ff8762 0x159422c877a9203)) (q (w 0x241604480a89207 0x138c1dc49078412 0x231615c88c49213 0xa36146855109d1) (w 0xb1a158c3290561 0x1b44385490b807a 0x6fc00c85590536 0xa4c3b446d18776))))) (q (q (q (q (w 0x67c111490d8aa2 0xce419a850a921f 0x2ac00e80a89223 0x245624f83de9227) (w 0x118e233830b08c5 0x1ea233c0690e71 0x245e05480ab003a 0x126c48cc37709a5)) (q (w 0x53c0fa80949237 0xc34248809582a2 0xcbc098807a923b 0x29405581c3004a) (w 0x4c623483d4804b 0x18aa197c44f0789 0x43c006491f8abe 0x17c42c6886c9243))) (q (q (w 0xfcc078879a90db 0x10e021885a8f37 0x130a42dc5610b85 0x14ac3a249238866) (w 0x196440249258e82 0x24a61b684c4924f 0x32495c0890299 0x15ec323492d80c2)) (q (w 0x24c63b18746925f 0x1d0a499c0e50ecd 0xa6a49ac7390a52 0x1caa49bc66b0d96) (w 0x1804322493984aa 0x20d641a875e9277 0x3249ec5310e89 0x13ca49fc0cd01a6)))) (q (q (q (w 0xea41f2494189b6 0x25160bf87209287 0x251e12a845d0f15 0x19024a4c1fd0b59) (w 0xcfc1a2494b8b02 0x22924a6c581056e 0x1a8437048a589ae 0x253e1d483c28d43)) (q (w 0x4624a8c4790e5d 0x55e0ab815502d2 0x254e1fb82a30785 0xefa4aac38f0b85) (w 0xe3c2694957851e 0xa5614a83be92b3 0x102620184090775 0x256e1e1802d078d))) (q (q (w 0x5524aec5950c9d 0x1fb24afc64f03f2 0xfc4265496182ba 0x16343244963871e) (w 0xfbc3c049658be2 0x1d408d47818752 0x124c1bb84cc8237 0x25a62fa83e492cf)) (q (w 0x1e624b5c2550c61 0xa8c1e447998bea 0x164c255864e92db 0x17b422e863292df) (w 0x23ee01188fa92e3 0x17ac30282530c59 0x17b443749738ada 0x4ec00e810690df)))))) (q (q (q (q (q (w 0xd3c1f2401d81a6 0x5b43e5497587c6 0xf1c19383c882db 0x119623283c692ef) (w 0x25e61ef804d07c5 0xf824bdc3290ae5 0xd542d042db85b6 0x25f628b85130346)) (q (w 0x25b24bfc0bb042d 0x17b444a496d8bde 0x26061d483ed112b 0x204e2f680d51025) (w 0x85a4c1c3a907de 0x17ac48f4985848a 0x217642e8630923f 0x261e3328189099d))) (q (q (w 0x13324c4c4970f45 0xa8417c498b8706 0xa8c1e2498d8706 0xf9c3dd830e931f) (w 0x23ae2af88ea8f77 0x1eea16dc0f305b5 0x18407982d5131a 0x26361d6896c8f77)) (q (w 0x21624c8c49b0999 0x17b44a348598bd6 0xd241a5864e928f 0xd3405080949327) (w 0xfe0a78107007e 0xc941e185e10c55 0x88204ac5ed0642 0x19c17c40a184ca)))) (q (q (q (w 0x17d41698518932b 0x12de0b884b6932f 0x1e624ccc3af12f1 0x36c110499b8762) (w 0x267e1bc85c0933b 0xde429c82a305ed 0xd2417c49a1859a 0x268e07983e100c2)) (q (w 0x130a4d2c061020d 0x16fa4d3c15b08e6 0x10b41dc49a99326 0x26b606d82229357) (w 0xf8a4a7c2a3129d 0x179427849af875e 0x2636067898c9363 0x18142af86550c55))) (q (q (w 0x17b41e149b38bd6 0x195c3bd49b5889e 0xc2c25949b7889e 0x8c19482b29373) (w 0xb7447f42b385ee 0x23fe2fa83e107c6 0xf620f6c1ed0b41 0x17c428949bb873a)) (q (w 0xc742018306937b 0x233e2fa88ce937f 0x14662c685f10a31 0x270612e82630d19) (w 0x18c24e1c02f0331 0x95a4e2c2550cc6 0x4624e3c0c10192 0xe0c1874235846a))))) (q (q (q (q (w 0x8c40d649c986ee 0x18bc31581cd1397 0x5c12b89be939b 0x85430e82170c36) (w 0x253e2f7894e939f 0x24562f983af1229 0x53a3d9c0ef0f65 0x9143e3414f846a)) (q (w 0x90c30e42358bf2 0x1e7e226879e8f8f 0x167a4e8c1bb0c3d 0x8524e9c1f906b2) (w 0xf624e8c24313a2 0x27560738223007a 0x1ba24ebc3350591 0xfb44b646e98626))) (q (q (w 0x17c440249d98752 0x136c3ad49db8b1a 0x277618d82e68eb7 0x277e32985e107d1) (w 0x19024f0c469104d 0x1df24f1c5f908e2 0xe7c2e549e5885a 0x267e2c9899e93cf)) (q (w 0x15ca3d5c3fd0f55 0x227a4f4c331039e 0xd2426a489f8856 0x27b62ff85ca93d7) (w 0x1e6a4cdc0ed1335 0xbc15749ef8736 0x1e661fa879893e3 0x1eda42ec45310b9)))) (q (q (q (w 0x17bc45547b784aa 0x27ce1e3813b078a 0x25ca4c4c3f11311 0x19544ed49738cb2) (w 0x253e1f6894e8cab 0x266a4c6c3fb1319 0x198c3db499b87ea 0x218e29088628f6f)) (q (w 0x254a461c2111185 0xc8c04a49538bde 0x259e1f88966812b 0x2682475c5eb11d5) (w 0x111c36449a187da 0x227628f889c8d93 0x1eea486c4351219 0x17c441247bb87ea))) (q (q (w 0x2536240894c904b 0x12c6258830d0969 0x234a25ac4351181 0x10d446c48c1862a) (w 0x23661b0894c91a7 0x253620f842b060d 0x18c44edc9e90275 0x95c37285ca93d3)) (q (w 0xf5c15f82bd01be 0xe74147829107aa 0x8624fac39d0772 0x195c3e849f78326) (w 0x27e619486308caf 0x187a4fdc227043d 0xaf428549fd8a8a 0xe6c38849ff89ae)))))))) (q (q (q (q (q (q (q (w 0x25aa388c3d505ce 0x1bdc2454a018cb2 0xaf41ec46f78d6a 0xc1c21283b89407) (w 0x88a502c257126e 0x1fcc1dc4a0781be 0x16643294a09886a 0x1f5e3eb884a9417)) (q (w 0x283638f815f0e51 0x28340ad815d0e39 0xdcc1b787508e3b 0x27ae4f584ce941b) (w 0x283e0ea81df0b5d 0x22024a5c5c71295 0x28462d585af036a 0x4dc0fa81cb1395))) (q (q (w 0x7d60a887a9026a 0x88410f803901d1 0x12c02783e09397 0x10402283e09427) (w 0xc6c2a4868c808b 0x20ba50ac4ed09d6 0x2402417c5f505a6 0x190202fc00700be)) (q (w 0xb22480c5ff08f6 0x15b43154a178db6 0xc542614a198dfe 0x1aac0d04a1b898a) (w 0x287e36e86f2943b 0x1ada3adc5350eb5 0x271c1834a218cee 0x65433b86a29447)))) (q (q (q (w 0x289e2408646944b 0x1f52514c36d0b5d 0x98c10f4a2b86da 0xc9c4fc4a2d833a) (w 0x28be3d7892693f3 0x181440285cd0c55 0x6241f984d49463 0x73c0e6813a9467)) (q (w 0x3cc0228106946b 0x284c0228050946f 0x5c512405181e6 0x87a509c215042e) (w 0x2704346887503be 0x90c11e8435084a 0x190419b85aa9473 0x84c2774a3b8b02))) (q (q (w 0x28f6147852f077a 0x28fe24082b707a9 0xaf415f89c70dc9 0x290e0c782149483) (w 0x1b823e5c3f50f95 0x1f4a522c46f08d6 0xfec1e24a478516 0x292e15280d71493)) (q (w 0x13ca526c1a50a35 0x13c24f8c4f113e2 0x862527c4f31386 0x14cc28a4a518176) (w 0x1454027851294a7 0x1b8436b82c894ab 0x1dce2fc877294af 0x1a3252cc3f507c5))))) (q (q (q (q (w 0x8f435b4a5b8a9a 0x297e15e82e694bb 0xf5a50bc257142d 0x17c44934a6181be) (w 0x134024815694c7 0x2d4006404d8016 0x1144268402d805a 0x55e10983be816b)) (q (w 0x29960db81bf09d5 0x1b6a533c06905f9 0xfd45334a6984ae 0x20d615e883494cf) (w 0x214616280e710a1 0x29ae2fd84250c31 0x186a2bfc57f0d19 0x63410d4a6d8bf2))) (q (q (w 0x29c623884be94df 0x151c3464a7386da 0x1241704a758a92 0x29e6015819894ef) (w 0x190253dc2810275 0x1c1a53ec4750b0a 0x17b44564a7f8cea 0x20861f88820915b)) (q (w 0x18ca1c8c3910999 0x100c30c4a8184aa 0x8f430d4a838bf6 0x6cc3464a858bfa) (w 0x2a262fc8826950f 0x131a545c1b50b55 0x8b40864a8d8856 0x2a3e35786a4845b)))) (q (q (q (w 0x152c30c83150b55 0x2a4e54781a09523 0x25fa54ac39d1411 0x1e409d497f8472) (w 0x199422b896a952f 0x2a6e0d882149533 0x209c54ec5c50a19 0x78c2d74a9f8af6)) (q (w 0x2a8e07386709543 0x1432428c19f10a1 0x1a2a552c1db03c6 0x1e5a002c9cb000a) (w 0x324338468b851e 0xd0419b85ae8f2f 0x234c2a585b0954f 0x2aae19e88409553))) (q (q (w 0x10f2556c48107aa 0x10f236ec6dd0de6 0x275c1ea4aaf860a 0x2ace2e286429563) (w 0x1902471c42511c5 0x186a55ac6330bee 0x7f41434ab78bfa 0x9240d386c09573)) (q (w 0x236c12888768d83 0x17e454a830690ef 0x1eaa46dc47b0902 0xadc3e94abb8cc2) (w 0xff40b64abd8522 0x109c21b87d2957f 0x14dc28c4437818a 0xcd419e85aa8a33)))))) (q (q (q (q (q (w 0x228630088a08fa7 0x191419e85ff060d 0x29044f64ac18c8e 0xe74147828b157a) (w 0x14e417b4a418182 0x191a561c3fd071e 0x97449d4ac58b06 0x90c13186b29277)) (q (w 0x89c3224ac78ec6 0x136c4de4ac98c02 0xa6a4dec5330b1a 0x1bcc35886cf056e) (w 0x10f618c843d0dde 0xaf4367c6df0dd9 0xb0c26c46ef856e 0x1bbc14d87d50d96))) (q (q (w 0xc6421e86150b96 0x136637685ca887b 0x1b2e21a84250dc1 0x1bce3a584570e59) (w 0x2aba396c23d0429 0xc6449b474b8602 0x180a557c3bb077a 0x202115c4070456)) (q (w 0xafc55e41e183c2 0x38c4e344078516 0xa2c203830707b2 0x2562071c0c1073a) (w 0x11f4071495987fa 0x5c439440e38906 0x2af603b813a8e53 0x1344303837d061d)))) (q (q (q (w 0x25643a686f3123e 0x5f439446f38cc2 0xc6c2d846f38de6 0x2ca394c87b060e) (w 0x1634529474d81be 0x1362529c5f109b6 0x10da26cc6390af6 0x14cc27840bf817e)) (q (w 0x2b2e06f8220886f 0x10da566c56d0331 0x17f42e5443789b6 0x2fe05f83bc959f) (w 0x12d4568c9d51445 0x11ac237839d0e8e 0xcdc4514ad38efa 0x228e2a28a830dee))) (q (q (w 0x228c39c89590e89 0x1cfc25a865f0fde 0x1ccc234839d0e8e 0xcdc17348a395a6) (w 0x27544e34ad38676 0x228e451874895ab 0x1d1c25a8ad10775 0x228c23e8483073a)) (q (w 0x131c44f8a2a88fb 0x227e2ca824a896b 0x8f40b081ff0d6d 0x16d427848a38d36) (w 0x1654125889b0b66 0x21dc32785cd0bb2 0x1ce22dac65d04e6 0x11cc071873f12b2))))) (q (q (q (q (w 0x11a432e85b50e5e 0x31c395817b0512 0x58402a82ec81c7 0x1f5434e89c7080e) (w 0x31c00c8aa90e52 0x228c509469d8182 0x8944ea86710cee 0x11ac25a84bd0d3a)) (q (w 0xee400c847308de 0xe741dd80c70182 0x1bb40ce8510896b 0x24dc30982e50b96) (w 0x7f455485af0b5a 0x19dc32782870af2 0x1de439744bd8472 0x12f4309c25904e6))) (q (q (w 0x19dc509823d0d6e 0x1cfc32f89d513a2 0x5ec0718745096a 0x6406380c10e56) (w 0x1d1c3a083bb0772 0x11f4234839d0e92 0xa4c1628a2288fb 0x15e41dc87430f12)) (q (w 0x9cc44c864f0be2 0x1964234839d0e5e 0x11f4235846f08e6 0xddc18742c58efa) (w 0x261c41e84d30886 0x6243f7873907fa 0x1964162839d0e7e 0x16aa162c46908fa)))) (q (q (q (w 0x1d14522887b0636 0x2754071867104ae 0xeec1dc80190182 0x1cbc139864f0af2) (w 0x11a432c839d0e82 0xb1423e846b08e6 0x95422b878a81c7 0x17ac1dd80c70e56)) (q (w 0x38c1ce87410e7e 0x38e3a4847d058a 0x552162c27712b9 0x53e0778091029e) (w 0x68223ec39d15a9 0x9dc4af44b58a0e 0x17c413b8a0a897b 0x1a762bc864e84ef))) (q (q (w 0x19c4565822d0e99 0x11f410c83bd0036 0x8b634b839d13aa 0x4dc03781110359) (w 0x1b82127c24f0276 0x25342158697845a 0x100c239842f08de 0x271c1de472981c6)) (q (w 0x1bdc24583190df6 0x8b4378448b8806 0x100c245874b0dea 0x1cfa116c39d13aa) (w 0xdc24546f18e52 0x122e56982ef05ce 0x185c2da85ab0e89 0xedc14782170e82))))))) (q (q (q (q (q (q (w 0x1cbc24583410512 0x10d420184690dee 0x280c1308a1c8917 0x3943bc87050446) (w 0xff41ae87390916 0x1cac32f84cf09a2 0xe744ea84b9083a 0x11a40718189086a)) (q (w 0x6c404e448b8de2 0x12d42e541b98372 0x19bc30186a5096b 0xef406480c108fa) (w 0xf64130825b0632 0x3943bc86dd0446 0x100c245822d0906 0x275437884b901c6))) (q (q (w 0x13840ca422d873a 0x19ac301869f0b96 0x494120874d04ae 0x85c1de801b0476) (w 0x8b406384390432 0x38c201839d13aa 0xd5425740e38e92 0xc3a092c71b100a)) (q (w 0x4443c7815106ae 0x9543db828711e2 0xdcc3a387590e8a 0x172c39581610bf6) (w 0x285c20084d70fbe 0xc4c17286e10536 0xf5426184bf066a 0x1a6c397816f04e6)))) (q (q (q (w 0x6412b86d30ce2 0x8b61ce83bb0772 0x15e42d985ad0e89 0x150c0fe85cd124e) (w 0x95450082870f16 0x10bc3a3872b0cb2 0x5bc116841d085a 0x37c073872f04e6)) (q (w 0x38c3b380db01ca 0x138411585ca845b 0x86410b89f704ae 0x43c0fa422b877a) (w 0xb962fd840c83eb 0xe7415b8407017d 0x138421e40bf884e 0x6c30a84250b96))) (q (q (w 0x20a41dd83bd07aa 0x1cfa203c219042e 0x11541874427845a 0x6b40e1813b087b) (w 0x92c0888113050e 0x12f40a8864f06b2 0x197c24e82730f3a 0x36c072872f0e56)) (q (w 0x62405d80e30ece 0x101a213c427018e 0x109c11680e3073a 0x6dc1158a24845b) (w 0x85c1dd83bd0036 0x27543b380df0432 0x38c1ce8427045a 0x76c0d040e38e92))))) (q (q (q (q (w 0x8b65038acb0457 0x88c31e82630969 0x1bbc2e544078442 0x7d607581f4884f) (w 0x2692241c1df0341 0x44175448b87fa 0x291a24ec291077a 0x1ab40d044b58522)) (q (w 0x13462c18642897b 0xe742fc8425084d 0x16d637289ec884f 0x109a301c1bb0429) (w 0x160c2d64427851e 0x32433886ca8c2b 0x1a7e1de83b90182 0x1a7a377c6a70dc1))) (q (q (w 0x28fc2fc8a95084e 0x28f45214427873a 0x1abc4df85cb0dca 0x1ab40ed863d04ba) (w 0x101c11182210d4a 0x12041ce83d3057a 0x1bc618a82e68d5b 0x37c12b84b5060e)) (q (w 0x275435683d9093a 0x38c240847b073a 0x172c28382c8893b 0x884355863d0db2) (w 0x12041e984070446 0x17e451c89ce880f 0x15240c784ee8d5b 0x172c2c586b30dca)))) (q (q (q (w 0x17fc480826304ba 0x1b7638986dd1582 0x120e10f84830c8d 0x27c37ac1b31535) (w 0x98c12e81e10d66 0xc7c17780590906 0x1a940b186dd062a 0x19bc342869b0cfe)) (q (w 0x32423e86710cd6 0xaf451f8701077a 0x1f8405f80e3084e 0x1d9c06f839d13aa) (w 0x12d412b85b4813f 0xaf404f8291051e 0xe744ea80e3147e 0x27e3b380df0fc2))) (q (q (w 0x19c435982631581 0x2b2400d81b704ae 0x210419e869e82c7 0x10ac20f869683c3) (w 0x28fc05f809f129a 0x38c380839d13aa 0x27e3b380df0fc2 0x86410b831902c5)) (q (w 0x6cc04e40bf877a 0x6e410a4163837a 0x1314359816102c6 0xcd419f826304ba) (w 0x1f84215894d1582 0x13642d541638d36 0x213c12e8ac68373 0x135c4f641bd8ec6)))))) (q (q (q (q (q (w 0xc4c4eb829b060e 0x1d1a18ac4bf066a 0xf644c380df0d5a 0x127439c840707fa) (w 0x11a41ce89d5083a 0x38c238873f0902 0x1bcc0dc8744863f 0xc4414983130636)) (q (w 0x19dc46d83070e8e 0x31c064847d096a 0xc7c1dc83bb0182 0x11c423d84810e7e) (w 0x1c041ce89d508d2 0x7400641b981c6 0x1cfc08783fd0916 0x16c12a8163026e))) (q (q (w 0x19ac0f0867f0e8e 0x11f41db872b0ce2 0x1ce405d80c70192 0x275420e809f017e) (w 0x37c06d87e1073a 0x1cbc0dc816f0ece 0x2a5a02dc0e30e02 0x115c41e801d146a)) (q (w 0xff455f8a990cca 0x1cfa04fc25502de 0x6f43a3809f062a 0x19c436986db0e72) (w 0x32423e8a410e56 0xee41dd80bb018e 0x1d9c06d80df00b6 0x275439781b90fc2)))) (q (q (q (w 0x16e0718701073a 0xbaa04fc8f1050d 0x11cc3b340bf80a6 0x165c2df40e381ca) (w 0x394242876682c7 0x6f625e894c8373 0x206a0f0c57b1075 0x12dc26543158ff2)) (q (w 0xc24185832509aa 0x144a18fc6ff0c56 0x22cc30a41ed83da 0xede01e8a16867f) (w 0x296a203c1b10b59 0x111421e44278a96 0x11f62e28a14887b 0x194a241c2b507a9))) (q (q (w 0xeda245c15513a6 0xf643b382230676 0x109434643b7873a 0x9d43f8449d886a) (w 0x12de55884be84eb 0x4d225ec38909a9 0x1a9c52241358226 0x165e0cf8a2089b3)) (q (w 0x864557801b0779 0x185604580aa8b6b 0xef233fc35d05cd 0x25cc1364685851e) (w 0x1a6e12a878a8d2f 0x181432583550e35 0x182444487188d3f 0xa1c3bb82050416))))) (q (q (q (q (w 0x6840c78a8e8d4f 0x1b4e221830e8d5b 0x1cba36ec56704d9 0x1b743d046f382ee) (w 0x163c2e046f78caa 0x9c312813a8df7 0x27e2013c4f709e2 0xbc4e182af04a6)) (q (w 0x157c29984f109e6 0xf5a382c4db0bd6 0x160423e471381b6 0x228432386450b06) (w 0xa9c069802688fb 0x2b3427b40278bd6 0x16ea394c5eb09e2 0x21b42c686550dba))) (q (q (w 0x12e02585168b77 0xeec25b89c70db5 0x174428944b7873a 0xa1c31785b30b9a) (w 0x131412c85f702b2 0xcf419a8a270c82 0x10ac20f863114ae 0xad401d84b7083a)) (q (w 0xe7423887d90ece 0x1cac22b873e8cab 0x81c38c841d0fba 0x159c4aa46dd873a) (w 0xa1c397873f0f0e 0x246c187474b8a3a 0x45c1fe87ab08a6 0x175411b872f0e7e)))) (q (q (q (w 0x9ec47886dd0c12 0x170a08bc1b90e96 0x23c4150830f06f2 0x45a11bc4f10c0e) (w 0x147432a81b90e66 0x1cfa08bc05b0e72 0x195628e85c1071e 0x1f7c32a859110e1)) (q (w 0xe7408b827f1272 0x7b208bc05b0e72 0x18bc14385cd0ba2 0x131412c85f702b2) (w 0xcf419a8a270c82 0x10ac20f8a570666 0xad401d84b7083a 0xe7423887d90ece))) (q (q (w 0x110c31741ed8c6e 0x20f448d830f0c0e 0x1cfc0dc83fd0e5e 0x1cca2c8c9250bd6) (w 0x14740f685910372 0x7b602d81170e72 0x1ee41448a6f09ed 0x8e412a872b018e)) (q (w 0x24942f584db03da 0x45e02d851d022e 0x216447585df046d 0x1d0a0f6c55f0bd6) (w 0x16ec3a44117822e 0x103c18742378a3a 0xcb434b871b0d3e 0x1d242f8878b0f42))))))))) (q (q (q (q (q (q (q (q (w 0x103e11b89250bd6 0x21c427bc59914c5 0x8dc49287490d2e 0x16c08b8743081e) (w 0x1d143828740822f 0xb8c298852f126a 0x45e02d83b3022e 0x2ec1508815061d)) (q (w 0x295c2da87290666 0x10ac20f80df004e 0x1cac39784b7083a 0x1f640dc89d50ece) (w 0xa1439f84710fbe 0x1ce4332851d073a 0x249426e86590e92 0x198c49284db0cc6))) (q (q (w 0x94c3138a4e804f 0x1d0c26d8027046f 0x16c28e89250bd6 0x198c49e81170cc6) (w 0x1d02013c05b022e 0x147439c874503da 0x198c3a2411780b6 0x1494290811703db)) (q (w 0x1caa08bc02700b6 0x954142c239102e 0x16a08bc1170543 0x9e01381170a52) (w 0x1e208bc5370b75 0x9b427b440f8eee 0x27a25bc87104a6 0x23ac47844f78f0e)))) (q (q (q (w 0x16661bc86fa8b23 0x6b22dac0db1375 0x20f436945bb8ace 0x195629989408c4f) (w 0x1b4e31585df149d 0x1b7631583250dfd 0x1ff22bec57d0afd 0xa4447457f81a6)) (q (w 0x1c161f8882e8df7 0x14238dc5f50eb5 0x1494434405187ea 0x1d2e23c89608e67) (w 0x27d20a7c00b029d 0x9cc43b474d8bf2 0xe001822c8eb3 0x27fa116c7151409))) (q (q (w 0xc340a745238a46 0x7d606681f4829f 0x16ea3acc65d0eb1 0x16ee31786310c12) (w 0xc7e3038443063d 0x27223adc11302a1 0x7bc529477d891e 0x1e7603181068f1f)) (q (w 0x1f763a085210e85 0x1d023f7c5250e89 0x1ce23f8c7390a5e 0xc8415747f9927a) (w 0x124426742f185e2 0xddc4c847fd8886 0x19540e38a4e905f 0x181c31541c789b6))))) (q (q (q (q (w 0x1ca4015832e8cab 0x14d415184ad07ee 0xdfc266402b89b6 0x111c22c830e9077) (w 0x21de22e896a90d3 0x1c62444c4b70f15 0x1dea38cc287040a 0x1bf62f686050dfa)) (q (w 0x223e24d808b02a9 0x228e2218453061d 0x12b626d85350959 0x22c0aa83490155) (w 0x7a60f481ac91b7 0x11ec1d185ff0819 0x8ec12086b6881b 0x2026068880891d7))) (q (q (w 0x22ec2c18a0f03c9 0x1afc33a826303ba 0x29cc494812b0492 0x11c4564853106da) (w 0x88c01e83da83bb 0x14c42d541e581ce 0x22ee1fb898e8d7f 0xf5a154c2a9061d)) (q (w 0x1a1c06549018746 0x852335c66b0197 0x2982343c66b002e 0x59c127491b874a) (w 0x131444288c8849f 0x20c05248859436 0xe5c04280a29193 0xac438827f0df6)))) (q (q (q (w 0xc7c3178a19136a 0x25418786070756 0x3433284d513d6 0x17b41e780ff01fa) (w 0x35c06783f9089e 0x27ac154402b81aa 0xcbc2278665079a 0x6241fc886f0756)) (q (w 0xd2c187402b8056 0xac39f40858642 0x3f61c4830e8057 0x1eac26a89eb0d92) (w 0x3fe33083f9089e 0xae015827f8312 0x13da197c6b911c1 0x18bc31886090ace))) (q (q (w 0xae015873e879b 0x27a227bc0270e76 0x25b2470c0d508ba 0x157c15185391362) (w 0xeac1e1493d8bda 0x1bda4a0c5ed088e 0x23d434646f7896e 0xb0c28383a30e82)) (q (w 0xf6c1eb819d0982 0x10743ee85430446 0x8ec3c58859116e 0x141e30282390482) (w 0x1ce40c7893d0e81 0x96c33b82bd0d6e 0x1de442883db033a 0x1f7247ac0e50446)))))) (q (q (q (q (q (w 0x30c47a8935127a 0x85c10a80bb017a 0x11cc0ad80e50a0e 0x1cac3a1872f0bda) (w 0x1ebc3274507928e 0xc3c43484a30f16 0x9cc4b789030bda 0x12ba283c5070f5f)) (q (w 0x193c22386291352 0x157c29981c6895f 0x11740b483cc838f 0x53c52646298bda) (w 0x175c2ef8349068e 0x9bc2b3862d0b7e 0x163c0b782870f0e 0x85c1cd88a8829f))) (q (q (w 0x48c0a5434987ae 0x85c0ad80e50982 0x85c0f2891b0cd6 0x28c007807d0e5e) (w 0x4041e586fb0562 0x264c1ca8185020a 0x26cc29e85c106ba 0x12bc51885db08d2)) (q (w 0x23c42ca8a2f0c9e 0x94c126887104da 0x12e401383cf0472 0x17b448183fb128e) (w 0x9b4081828680fb 0x1ce2081c8b70ace 0x48e07283db057a 0x52e392836f0e9d)))) (q (q (q (w 0x48c38f836f0e61 0x193c23484c10296 0x40c10885b30e3a 0x22dc20e856704da) (w 0x251c2f6807d0f16 0x1de203ec74507f6 0x2224223812504b2 0x1f42f886f70e6e)) (q (w 0x1f625c85ed079e 0x236c0a6841702a9 0x9b451741038112 0x17841e1412584a6) (w 0x13e453c83ca8297 0x21c44788162872b 0x123c4b24163849a 0x12be43885ba882f))) (q (q (w 0x22522d9c27312dd 0x6243b645bb87f6 0x181436e85c187f2 0xc3a316c44f0bda) (w 0xfe44c386fb891e 0x1c764db856b089e 0x135418f8095061d 0x113c2f683f90312)) (q (w 0xfe40c489ea863f 0x1b72392c44f0e3f 0x113c2f685c10e3a 0x15e449345c18c0a) (w 0xf2c14c85db0a46 0x85c42880bb017a 0x135c27485ed004e 0x148e1bb84ca8533))))) (q (q (q (q (w 0x1b76227871f063d 0x134a053c0a70e41 0x141a398c37d0936 0x1cfc3d7807d80fa) (w 0x141e2f686f70b4a 0x1dbc3af821d0ed5 0x1ce43a4880f106a 0x148439f86f7879e)) (q (w 0x1d24380872e8e6f 0xd941af83068e9f 0x47c094840d097e 0x5c12b8671110a) (w 0x79448d8217042a 0x57c1088720823f 0x107443484c3029e 0x1cac08f8239079a))) (q (q (w 0x18a23bcc16f0bda 0x203c3bc862984aa 0x1d0c1e787390e92 0x13dc3aa474f8e9e) (w 0x1d0428387370e9e 0x1ebc08b807c89ef 0x24b203ec5a50e92 0x45e1e38107075a)) (q (w 0x85c1a480bb01b6 0x17b452583cd0472 0x18521a4c16f07f6 0x57c390821100d2) (w 0x107443484c306f2 0x18a4395816f0692 0x1f423887010e5e 0x292c08b407d89ee)))) (q (q (q (w 0x292c3c1811787f6 0x99407287c28693 0x1f603e873e875b 0x1d221e6c5370b31) (w 0xaf433f44f78a0e 0xaa428e873902c6 0x1b4c3a182890546 0x181c12981c7072a)) (q (w 0x247c3d685df0bc2 0x1d0a0e3c55f0bda 0x1a40a7851d0dee 0xe0405581630b86) (w 0x1c8439782110116 0x130c0ac815f02b6 0x11c40e3841d10d2 0x21dc39584f70c6e))) (q (q (w 0x1f603e855f0bda 0x53e05481cb122d 0x1eb42ef8253149d 0x1cfa0b1c55f123e) (w 0x8240d6407d80fa 0x1cac14c8742838f 0x1d2412a826d1112 0x249411c85ed0e82)) (q (w 0x15cc19483110a86 0x1ddc48241cb839a 0x57c0ad87210e5e 0x95412688710e56) (w 0x5cc054420982b2 0x1ddc380872f0112 0x1fb412688710e42 0xcc419284710e8a))))))) (q (q (q (q (q (q (w 0x8240e581cd0ae6 0x7342b983250662 0x144c0d182de8397 0x1d0c2dd85410a2a) (w 0x1d14187882710e2 0x11c43208579079e 0x17842fb86070e92 0x1dec31585d70bbe)) (q (w 0x72e03e85ed0396 0x1ddc0468185122d 0x1fb4262872106ba 0x150428941cd8612) (w 0x23448b834706f6 0x5640af87210eee 0x21c43a1872b039a 0x1d14413887704a6))) (q (q (w 0x19042bc84710612 0x177c2eb874908e2 0x188430286090bee 0x72c2f683090dfe) (w 0x56c39741cb80fa 0x11a425581cd8986 0x826138859b0c9e 0x1c843bb808d122d)) (q (w 0x12fc0ac815f06ba 0x21c4104880f0986 0x21a4395824d04a6 0x116422e841d079e) (w 0x1cba0e5c1cb011b 0x5640ad828704e6 0x1c840b9888a8533 0x11cc1ae83730e5e)))) (q (q (q (w 0x73c14c84c3098e 0x10744348573038a 0x1e843c5872b065a 0x7163a285ed128e) (w 0x1caa0c2c1850e31 0x1fb40ac815f11c2 0x1d142f681850e42 0x18bc2fb864504b2)) (q (w 0x71440787490bda 0x9ec0554329879e 0x1cbc353808b00d2 0x57c0ad835d0e42) (w 0x12fc395873902b2 0x11744348a730986 0x1d244078329083a 0x17b41e78745038a))) (q (q (w 0xbe20e2c07d0396 0xfec034839b0906 0x203410b41cb8b76 0x9ee2f688050bb6) (w 0x6c41e580bb0435 0x16b418782030756 0x1af413d85790b36 0xdcc39c887b0546)) (q (w 0x130c26289290846 0x150c0e986970bda 0x284a0d8c77b0ad6 0x15e410a80bd080e) (w 0x11a4327821710a2 0x2343bd85430362 0x12dc39587430fde 0x1d2443882550d2e))))) (q (q (q (q (w 0x6c611c84dd0e8a 0x6c210dc3fb0785 0x53a0d8c1c500fa 0x15ac1a482090726) (w 0x85c3bd80bb0252 0x1cbc3bb8089011a 0x1cac0af815b0e42 0x1d2412a824d10e2)) (q (w 0x8e40e2807d0bda 0x19aa0d8c1b102b2 0x252414342099236 0x193c39781730af2) (w 0xdcc23484730e42 0x1a72126c4c70986 0x7f439785ad0956 0x1fbc126829902b6))) (q (q (w 0x21a434f85f10e86 0x1e2c3958543083a 0x1d2434b89470f42 0x1f40d885ed0e8a) (w 0x66440841b1838a 0x5cc0a789130ad6 0x814380872f0112 0x1ce41ae87210546)) (q (w 0x11c449484c50fda 0x23412a825310e2 0x1ce405d8348829f 0x1cbc08fc11f042e) (w 0x2340a7815902b6 0x17b43a282550e56 0x7140d8823908e2 0xe6c389408d80fa)))) (q (q (q (w 0x209c2e3875e829f 0x816151821a82e7 0x9640c28727141a 0x18bc2f085f70c8a) (w 0x17b426184c5083a 0x7140d8808d08e2 0x614391421b80fa 0x17b431785e1040a)) (q (w 0x18bc2fb864504b2 0x24a426187ed083a 0x11c40e285ed0436 0x2ae20c2c08d0362) (w 0x150c2b685b10f0e 0xdb4539841d0c62 0x52c31742058a62 0xe6c3ec414b8bda))) (q (q (w 0x9415a821b92da 0x1c84034808b05f2 0x21a425f835d06e6 0xa8c1fd814b083a) (w 0xeb439782050e72 0x1f43a2815908e2 0x61404681b1038a 0xbe4168830e804b)) (q (w 0x1a40e58941001a 0xa8c1fd898d1496 0x131439c841d06ba 0x1cfa046c9290986) (w 0x98c5624025804a 0x2ec4fb867711d6 0x9040ee87390692 0x246c397816f023e)))))) (q (q (q (q (q (w 0x1d243a0870103ca 0x2aa0a5c3cf101e 0x22c03481858506 0x5640ad87210e5e) (w 0x130c39c835d06e6 0x10744348a73097e 0x1d242f6860f0296 0x1d141e78659101e)) (q (w 0x52e25c80250cc6 0x204c1e583fb1155 0x276c09d89710bc2 0x11742f680d502f6) (w 0x198c0a5872b04aa 0x10fa0a5c4b9004a 0x53c08b41b1943e 0x6120a7c3fb078e))) (q (q (w 0x23439041858106 0x1964407814b0fda 0x943318745079e 0x292c394408d8972) (w 0x136c27886250546 0x19040f1858a838b 0xf5c01d8a568397 0x3541e2403b87aa)) (q (w 0x1d0c15181c483bb 0x71628e85ed0ff2 0x1d240ac85ed023d 0x12e40128659101e) (w 0x2340ad872f079e 0x29cc20e808d0256 0x196433187450e92 0x7ea08fc4b9004a)))) (q (q (q (w 0x1ddc00680890346 0x4dc088857f049e 0x15c04e408984aa 0x1acc33b80810402) (w 0x1b9c37186ed0d06 0x1c8448d825d0b96 0x50c39788090112 0x17fc3d883d704b2)) (q (w 0xdb446c84dd0746 0xf3c40781730e86 0x29cc20e813b00d6 0x198c3a286590e92) (w 0x56406a84b9004a 0x40c127406b84aa 0x3ec040c3ad0e5e 0xe6c3b5881304b2))) (q (q (w 0x22606a8749079e 0xf5c06d827d0101 0x14c04d87210112 0xc642d8871703fa) (w 0xafc03581b1063a 0x21ac38885790b06 0x47c395825501aa 0x29cc46c836d083a)) (q (w 0x198c3a4880f0e8a 0x9c1e7860f0cb2 0x52c25c80250bda 0x53a035c08d02b2) (w 0xc3a040c45d01aa 0x86a044c38706f6 0xbe40c282b50e06 0x1c8439780690112))))) (q (q (q (q (w 0xa8c0ac815f02b6 0x204395409d87f6 0x1d244078941013a 0x1ce432c82a307f6) (w 0x12e401285ed079e 0x2340a5806b02b2 0x198c3f781c480d7 0x52c03584b9004a)) (q (w 0x1ae1518a48804b 0x2060958129042d 0x2a8a046c687042d 0x354035409d81be) (w 0x3ee36c86aa80d7 0x40e39a83ad0ead 0x47e192832109e1 0x1f6331827f00f9))) (q (q (w 0x1cfa094c3fb03b9 0x18b436e412b804a 0x4ac03e83cf0287 0xa241cd89b48297) (w 0xd7423482e70ebe 0x6241fc84d5099e 0x1c720a7c2bd089e 0x150c32a41738e4a)) (q (w 0xd7404a85ab061e 0x62438f83f909aa 0x53c3a987510af6 0x5cc22787f90bda) (w 0xc3c3fe8102829f 0x133c26a8469012a 0x113c0c4871f07f2 0x1f40a5814f02e6)))) (q (q (q (w 0x40e09586650256 0x25020a5c1870999 0x1704187831f0546 0x19940c4871f107a) (w 0x1f41e783f7089e 0x1f608180250e7e 0x50a081c3ab0ff5 0xe1418741438cca)) (q (w 0x6041c8414f86f2 0x17742f388f6830b 0x145402782de8347 0x9fc0a141b18a26) (w 0x5ca0a1c12b079e 0x1f4012802b0cb2 0x11f2012c12b0286 0x104c230402b8f82))) (q (q (w 0x4ec09983230992 0x163c439407d815a 0x4ce2e983de8257 0x6920a1c49b1075) (w 0x5ce28a8513009e 0xb820e2c443130d 0x94c31841dd92f2 0xf7a100c56703f7)) (q (w 0x124c2914205859a 0x93614788c68437 0x81624983f10409 0x2462127c26709a1) (w 0x146a129c3f10926 0x9ee2fa83df0bca 0x195a13fc5e507bd 0xd1c18742998be6)))))))) (q (q (q (q (q (q (q (w 0x1d24050872e857b 0xaf41f080f101b6 0x110c0c4866509a6 0x167a18fc3f308a6) (w 0x9e41a585d311ae 0xa641ef826d04e2 0xc7c33285f3110e 0x62433284d3057a)) (q (w 0x9c6221845307e6 0x9c613884931145 0x36c13d819b0445 0xb6426983e10696) (w 0x199413888a30926 0xc3a138c3f30312 0x19944f582a110ba 0x6241f984cf091a))) (q (q (w 0x9e6138873b0cca 0x9e213dc38b061d 0x2541cb42798766 0x123413d873b01fe) (w 0x9c451984cf13d6 0xfcc0c4866504f2 0x3fe2e68784812b 0x4ca0e2c48d0389)) (q (w 0x36c05041338b9a 0x71441e830e8143 0x62404a825307e6 0x175c43f40958cca) (w 0xf9420a84b284e3 0x1604323427987c2 0x1124081427b88ea 0xa662938a5e8207)))) (q (q (q (w 0xa862a685451425 0x294a0c8c19109d5 0x172a027c9bd009e 0x109c35984050dc6) (w 0x209c49d858103c6 0x15342fc88410ec6 0x2b3c1e88220863f 0x13443b986e30d6e)) (q (w 0x100c4e086e10dbe 0xc742fc831f0902 0x11a43b1431f8a9a 0x1ae4386855c8653) (w 0xe061b4887c8693 0x109a1c3c24b0275 0x1aca1c8c5fd0bf6 0xfcc26943938dae))) (q (q (w 0xeb618c86f0872b 0x187a1e8c78d0911 0x1dba202c3c5083a 0x139c2024407843a) (w 0x11544c544058512 0x30406480048827 0xd4c1ac89de800b 0x1e5a20ac1550be6)) (q (w 0xb0433844238182 0x67c1608510887f 0x11761a9815488b3 0x51e25f8147098d) (w 0xe5223ec34705c1 0xf7a1cac65f092a 0x97446a448187de 0xa2c2a587688907))))) (q (q (q (q (w 0x12de22d81288913 0x13ae286890b0a15 0x210a27bc4510789 0x1104267417782ee) (w 0x14361f984ce8a0f 0x148e1f980f10f7d 0x1682244c4350911 0x157628b851303e6)) (q (w 0x1d722b5c42d097d 0xa3c34284ef0426 0x91c19f868c8adb 0x8fe21d8429047e) (w 0x91e15b86ef0341 0x25e2214c3f909ed 0x12344bc443b8926 0x15ce0c4879289ef))) (q (q (w 0x212a1ecc5c707b1 0x17e40848a3b047e 0x136448d423f8a8a 0x1a2c1dc40038006) (w 0x4ae16c812a89b3 0x5fc056834d0145 0xd3625089ae82ff 0x134c220844d0579)) (q (w 0xd541f042bd899e 0x12c47b458b86a2 0x116c224830e8097 0x17d416c882c8b1f) (w 0x12f622684bc8b33 0x130a0fac16503e9 0x354214459b82b6 0x10b446984c68853)))) (q (q (q (w 0x16ee07683e48b3f 0x46e18584550235 0x25a2e0c0d3020d 0x17fc41345e783f2) (w 0x1b5436b86b511de 0x3dc07a800c8c13 0x3c41f440f791fe 0x188630484ea8c2b)) (q (w 0x52643a81491081 0x16421c2c38510b5 0x4aa2c8c20710e2 0x158421b412b8bea) (w 0xd642f344378552 0x12061d484808bcf 0xb7a312c65d12c9 0xf7a027c9bd009e))) (q (q (w 0x57426342df87ea 0xd1c3ba86348c53 0x162453f462b8696 0x29d22c4c8b90ab6) (w 0x6ec2c4827b0b06 0x243a0ddc4e909da 0x198c2c8427b8a1e 0x162600c87d48a1f)) (q (w 0x5b22c8c4790b35 0xad4285416d81e2 0x166e1cd85c907be 0x136c29a81f30a2d) (w 0x16742d085f505a6 0x145e03082f883e7 0x22fa2cec3091371 0x18b62c984a50be6)))))) (q (q (q (q (q (w 0x4aa32ac28b0ffd 0x72c322412b8a66 0x190419e82e68397 0xb2a19ec47506be) (w 0xb2e17382ef006e 0x195e23a835f097d 0x19fe3b6877d0ae5 0x16f42e1865d0b45)) (q (w 0x1a0e2f988e68b47 0x55216ec2dd12d1 0xdbc314468784fa 0x1a5e06a87bc8d17) (w 0x12f234ec1b709dd 0xb420d46a78cce 0x112409a402d8786 0x27340fb87d0826b))) (q (q (w 0x13320fbc6050c9a 0xcac15741818302 0x19ec34246ab8052 0xa8233dc28f0a8a) (w 0x187430f85c504f6 0x9142928217017a 0x8c40e081e88d7b 0x1cec013873c8383)) (q (w 0x8c640c872a83d3 0x19f2369c73b0e8e 0x109417246d7851e 0x113418742e5873e) (w 0xd411146d98882 0xb2407d822a8dbb 0x7ee2b881fa81f7 0x8ae110822b0445)))) (q (q (q (w 0xeb4084831713b9 0xeb60f188408593 0x1fbc3a145718ec6 0x16ce32e85b28ddb) (w 0x223a2bfc1790afd 0xfdc3cf417582ea 0xe560c483948ddf 0x13da10dc3f10435)) (q (w 0x14e41c244f7875e 0x16ee1d885ba870b 0x1a5a315c4a50c55 0x198c257469787f2) (w 0x10562558414895f 0x3ea004c0090235 0x198c0b140fb807a 0x58e31182368237))) (q (q (w 0x8fa11bc28f09b1 0x7ac04b423f8a56 0x1d2204bc0ad014a 0x1cbc47b85f10372) (w 0x249426d851d01d6 0x16d2075c05b0dda 0x4c426641b9856a 0x10f40dc810705e6)) (q (w 0xb3c16b800d019a 0x1bb40c483fd056a 0x1d1c1ce88290e56 0x1cba0f5c05b004e) (w 0x2e43a4810f106e 0x68c47b85db0be2 0x147400580cd01d6 0x1cac376892509b6))))) (q (q (q (q (w 0x9c3a3839d1052 0x2ec3d940eb80b6 0x1d2441b87b90e5e 0xa244e484450cfe) (w 0x3403082fb05fa 0xff428e81eb01d6 0xe74414872b0312 0x3ae02d80270e8e)) (q (w 0xa9c08381b905f5 0x1cac075806701a6 0x9c49287471052 0xff402d851d073a) (w 0xa2456140eb8312 0x199c0c489588347 0xee42c483ba8373 0x29ac36888e483d7))) (q (q (w 0xe74181842511c6 0x14540f38172859f 0x182c20b42f38b7a 0xad40d143038cb6) (w 0x11a420e83d50772 0x199c0c481b90f56 0x16a0d1c0eb073a 0x23920dcc1a30fba)) (q (w 0x109453582cf09c6 0x242408442cf80b6 0x133420e83d583d6 0x11a4242872f02e2) (w 0x17e45568a950076 0xb8c1ce805b059e 0x13f4075838f0b4a 0x132a01dc3fd0372)))) (q (q (q (w 0xacc19682b50262 0x163432d87e90b72 0xff43a3803b0e92 0x14741ce80270766) (w 0x68c075838f00b6 0xdf407e403b8372 0x14742c683030fce 0x16a075c9350cb6)) (q (w 0x19ca07ec03b126a 0x3f42c6804f10da 0x147401383cf0932 0x16c01d80eb0cb6) (w 0x1fc43c787ea809f 0x196c2c689650c9e 0x16c075804f126a 0xec02d87f90076))) (q (q (w 0x3ae36785ca809f 0x3ac212847b0e99 0x2a542fc839d0e72 0x1d1c1ce8aad0bf2) (w 0x137427e80270076 0x16c3f8804f0e92 0x16c01d89350076 0x90c3018a6c809f)) (q (w 0x4c6216861c81fb 0x206a0d1c3651519 0xce419741b98bf2 0x12fc41981e30b52) (w 0x882159c7631082 0x21e442c432d844e 0x105e2f586630abe 0x10962f9849512f1))))))) (q (q (q (q (q (q (w 0x2aaa1dbc503076d 0xcdc420447b8676 0x3b405c44858672 0x23cc16a800d022a) (w 0x1d1c012873a8997 0x16260b2875a89b3 0x4ca283c4910a0d 0x19c2e041dd83ba)) (q (w 0xbdc19388fa8b6b 0x44c222841a85ef 0xeac2208952864f 0x5b61fa816c8b73) (w 0x140c07d86550005 0x37c5038acb1376 0x19322dec05b073a 0x1b722e0c60b0946))) (q (q (w 0xe8425a45db8066 0x188e1df83bb073e 0xfcc07683b110cd 0x19ce16882fc8763) (w 0xefc342831d0e29 0x1a3c4e5431d851e 0xe7c1d083071382 0x73c19885768cff)) (q (w 0xcc62388570839f 0x232a2b8c3730c51 0x83c0e34577856e 0x7762e981dc838f) (w 0x1182107c32509e9 0x29aa314c309061a 0x1a3e38683070ab2 0x1862367c0d30f39)))) (q (q (q (w 0x1b4621884bf062e 0xa6a04fc663013d 0xe844e5429b8032 0x180412e822e8dbb) (w 0x5b605d816c845f 0xbac1b280110e29 0x11b421346f185ce 0x101e20388348def)) (q (w 0x95c1d28a030005 0x14bc14e4003813a 0xafc2ed82ec853b 0x9cc20a452f8006) (w 0x11440c0441581e2 0x3c422e82e08303 0x29da22ec3f3146e 0xce44e0435386a6))) (q (q (w 0x85c3b586410482 0xefc2e3839f0626 0x10bc25f80c70fbe 0xce624785728627) (w 0xc3a18cc3190fe5 0x205221dc4f70876 0x24ac12544f78892 0x2702096c167025a)) (q (w 0x209a0b3c76b1296 0x10b41dd41e183c2 0x5841b585588ae7 0x1ae433a870d0d32) (w 0xc9e248832682c3 0x3f43b186d11381 0x1144267436b8bf2 0x5c10444918306))))) (q (q (q (q (w 0x24da104c215042e 0xc6c00d84e70062 0x1fdc1df800d0742 0x33406982190ae6) (w 0x32066c42d0176 0xfd44cd82d30a2e 0x88c0ed859681a7 0x24b408345178442)) (q (w 0x127c4d745978b6a 0x107430e46998be6 0x11343d346ff905e 0x1c46376805a8e1b) (w 0x19a414381c3081d 0x3404881550956 0xd5c0a6440f8612 0x914536435782a2))) (q (q (w 0x19a61fb870c8957 0x1b44159814105c9 0x11e43b18ac90986 0x10b408481bf0bf2) (w 0x1c36542868c8567 0x81c478824b10a9 0x23cc1f4420782d2 0x7e00f800c8e27)) (q (w 0x1d6a2bac575149d 0xaac18744a38946 0x1c660af89228557 0x54a38ec5450fad) (w 0x27943a3415382d6 0x11ac480471f804e 0xc562a283148e47 0x1c9607382bf07b5)))) (q (q (q (w 0x1c3207bc4a901ed 0xe4002470d903a 0x15b2002c221043e 0x151418a867b076a) (w 0x3cc006456d8a5a 0x271c36586228cf7 0x1b2e2e586e50dc6 0x55400386cf09f5)) (q (w 0x23fa07bc0f101ee 0x3b447f44fb8cf6 0x3c445744fb89f6 0x1d74202871c8d9f) (w 0x10c43244058a8a 0x1ce4147873a8dcb 0xb5c02182fa851f 0x2940e1807a8087))) (q (q (w 0xe6c2cc407b8156 0x70e02583e0814b 0xb5e16c804b0b15 0x6e20e1c27f0385) (w 0x117c187427f885a 0xe2c37d458b8896 0x62e0c584d5099e 0xe2e12186030c35)) (q (w 0x180e18789c90ce5 0x1cea30dc39d1355 0x1ae20e842d00d6 0xe0c339c48d061d) (w 0x94c1f884d5099e 0xd0e434834284a7 0xc3a37dc49f061d 0x1bcc28386a70e62)))))) (q (q (q (q (q (w 0x18ac21e45078e5e 0x10bc49c86308d4f 0x147c452471d883a 0x284228fc7410512) (w 0xdb432b84bf08da 0x18d41a887d08e4f 0x25ea1a8c5f3094a 0xf0c092849f0552)) (q (w 0xd0c3bd81f70dfa 0x17cc1d4835110d2 0x181401285ed0e7a 0x12a40e641258cb2) (w 0x1d1c219846903ef 0x96411043438e92 0x18162e783518c9a 0x11941e3841106a1))) (q (q (w 0x25e408e84b90e06 0xea41f180db0c0a 0x1d021a8c1250be6 0x13ec41182ad13fa) (w 0x91435e87430e06 0x25e409287470866 0x19743a285f30752 0x9144fe460586a2)) (q (w 0x1d1430285ef0e82 0x10cc1a183510cba 0xd0e3a481250e8e 0x19c450985510dc1) (w 0x17ec05e80c313aa 0x187410b861f0b8e 0x12fa05ec24513a2 0x1d1405e836308de)))) (q (q (q (w 0x30e09287470866 0x2f430e85c70ec1 0x1d0c1a8c433048a 0x1d1c061865d12ca) (w 0x182c23245fb824a 0x10cc4d344658bc2 0x2ec23285fa8c0b 0x2614092811d0972)) (q (w 0x30a232c1250e8e 0x17342e7864d0cba 0x1814397827308ca 0x207a061c1250e8e) (w 0x91405e861d066a 0x30c2348465897e 0x1d1c21983430e7a 0x1d1a061c749024a))) (q (q (w 0x17ee01383439032 0x9641cd88970441 0x200423488990fbe 0x1c52302c15b0be6) (w 0x20943a1891104f6 0x13042e484e5051e 0x8640c987df077e 0xc4439d80c7085e)) (q (w 0x2234302872e84f7 0x17ec39e88190e8e 0x30e3a480c30e76 0x1cf40f483510e8d) (w 0x1d0c1d9893507ea 0x16c0fb873c86a3 0x7de234842f06a2 0xc3c3a0815b04f5))))) (q (q (q (q (w 0x129424f89bd0e5e 0x11a41d983dd0952 0x9cc2e0427b83ee 0x20941e6872f061e) (w 0x9ec39e83ff1266 0x19740fb85f110da 0x7de23483b30972 0x1fbc07380c5142d)) (q (w 0x1d9c38f87e11236 0x1cbc254873d00b6 0x12fc0ad836d06c6 0x11a40fb87451002) (w 0x7a41a141f7885e 0x22341a1427b8766 0x1f8c39c435184f6 0x1d021e6c42f07ea))) (q (q (w 0x1b4c063897312ae 0x1a0c21783b3023a 0x1cbc0ad83cd0e8a 0x7de0fb827b06a2) (w 0x9ec0fb83f50e71 0x9ee219846483ef 0x10cc13d846f0179 0xfbc0fb873d09b2)) (q (w 0x1d2406181f70e76 0x5e4105880a817b 0x15c41ac834b0e42 0x12943a2826d0fa2) (w 0x112c187862d0d3e 0x17cc32c841d08be 0x251c0f4888d0e5e 0x36c52c87388187)))) (q (q (q (w 0x9642d5822106da 0x19643e888990af2 0x251414341798be6 0x16b42d581fd06e6) (w 0x7ec13689270af2 0x5e4252849f061e 0x251c0f485f30a56 0x196431885430ba6)) (q (w 0x1a6c2f5874104aa 0x1bec47341798186 0x1d1431685670aca 0x1964061863102f2) (w 0x251c0f485f304aa 0x1c84216868a8187 0xfd4037873b0e72 0xf8c080813b07de))) (q (q (w 0x96411080db02f6 0x1d1c1d7860b0c9a 0x1d64397865d0186 0x1a0c39582510be6) (w 0x5ec528813a80df 0x94403b81d1031a 0x1d14341820d0ad2 0x5fc023809282f3)) (q (w 0xbd41ad85bf039e 0x23cc38983790a72 0x17cc3ac899f1126 0x1dd4341820d0352) (w 0x14f2023c65d0b26 0xb643f285bf0ac6 0x26741f44093868e 0x193c12c80470126)))))))))) (w 0x5e418785930eea 0x17cc32e80c300de 0x1d14341820d0e56 0x8f))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1012754941602098022066648301572),(2,387356301359038485),(4,68009641239055924328562821),(14,66498889919009148548333701),(15,81923415285894),(17,8560262142083443769477),(18,16980287575),(19,16979255381),(21,314470925970268385673721708575),(22,41543324325933788479261859339272626310),(29,123708547719253),(31,549710667148427718203127546004),(33,609136625549358438072846942343),(34,999917878961578119),(35,77077212345711459966918684),(37,9076843046387410583703),(38,67103426665348848495616135),(39,15100207189),(40,999917328266281095),(45,6980034645),(47,4624924243810295344893577338691719),(50,62871559003799854209179781),(53,8449514095604128292957),(61,515044717463179285298995593348),(62,343040685466027991641699281211697637982344),(64,6241394717),(66,131406270963909),(68,119860794826897),(70,378335355927150598),(74,16980386007),(75,515045321926098099812703469702),(78,218258896773124),(79,9335137973273452036256),(80,10134478879),(82,8523409190731657109587),(83,7674638246272312606736),(87,10404224882845128286229),(90,77379554490085665703985309),(94,8456511517),(95,617050328453922884),(97,140204712370273),(101,14315051718961883398148),(102,5792948744215264403528),(105,8523364150336397279364),(113,53332153114655),(117,36876001084446672840933452),(123,42373990433534867700836290588839239837),(124,117658348609669),(125,3763487111394867273767),(126,8523849773),(127,1153060609405583580),(129,1148538315798208669),(132,69827377856604),(139,73752592523262044146942100),(141,9335151512112833798364),(143,9003056068993060839629),(145,900776556631875615),(146,140204712853717),(148,990909029500354717),(149,1085494519158989007),(150,57430950017113410491261069),(152,563017030140862524),(153,1103503968993730758),(154,66196547657539709675143308),(161,68010194893606652984156305),(163,436899746759041055),(164,572025879535018007),(165,8302034753247350751377),(167,132505782591689),(169,68010268563462969030295694),(171,414377899526168613),(176,152464613140504146326036421367249462607900),(177,9482765992151152869565),(179,38387564160312983222321196),(182,968384431474745365),(185,9076870068535266394286),(186,8301967182756440096913),(187,9445746394417134698655),(192,68010268680586249578455185),(194,68010268698602296885616785),(197,77380661308244735987138705),(200,3984965149814423920645),(209,436895898267099168),(211,220455974060076),(216,609138438975003871660595593416),(220,572025879736918108),(221,1416266118605835417173393651683960584711684154),(222,252569087896820477399251869702),(224,12819341489),(225,74357498236003469686923462),(226,1139534415481471191),(227,132503634845841),(228,623995533130310267332200071364),(229,110621398517234025747955790),(230,711622073747472413),(235,3288719382),(238,609140554521360683072675758280),(240,4685981958661636603974),(242,6308945927),(244,16980295892),(245,247615816471723975772100722760),(246,17249050736),(249,76775645059170552631640265),(250,999920074226901139),(256,1153060609002799277),(258,9076811512392852299977),(259,8892321532763476041876),(260,3468379745208492064774),(263,8560320689428623818916),(269,9445746396616157946057),(274,68725651152941),(277,161635054567430),(278,2535548814156867580247910194921476),(279,69823015378970),(280,10470006869),(281,68009604521225754697244822),(282,69827377766429),(283,3837377681477190885412),(287,572025879736918045),(291,2069028635076482562211298423398406),(293,12685000861),(294,3984965150914137202761),(295,572024230469034015),(297,9445746396616157896864),(299,224851335888900),(312,1130522268155822230),(314,77077212197062438848536726),(315,9408965504507206557855),(316,5152341173534668555024111376777366),(317,563003286044205085),(319,4686036006804833181781),(322,12684853333),(326,4612154448320548937801),(327,116561655144517),(330,414377900129812485),(332,4169428079254102941764),(333,11953940561512800755733),(334,97926865583384597197529092),(336,4612194985112691163142),(340,1031444175731146949),(341,1031444175261311109),(344,1067478469435760772),(345,4686035998007666122783),(350,77379554490087315307290784),(354,9445881516150320652447),(356,4686036001855420047430),(357,807168341448901064183173947460),(359,4612190471619271630920),(363,609138741206458775318023561423),(365,999917878962151559),(366,8523368657784918950023),(367,9076798001593970139334),(370,563001636575420442),(376,954878033323925636),(377,609139345890752032814803992784),(379,574473095154568256077478568134),(385,1148550411634614491),(387,224306412503116),(393,572010485298929693),(394,4612194982366664163396),(396,68727664648261),(398,269901457077455982749745725444),(399,38388006967749591673053271),(403,9224385467181551575197),(404,122604070346814),(406,4094124054),(407,33854018585804027250196524),(408,572025878663061551),(412,1148541614803345624),(414,38387896246746154290192452),(415,4686022496006420889647),(417,16912130077),(420,37480722248663321169739820),(422,9076784491345179041942),(425,126457260597391),(427,7637807818416556556438),(437,4686035998008270340174),(442,12396716470724299653136),(448,4169459613798752854093),(450,9445818459157327061168),(451,8117351106738832703628),(453,8389607469),(456,4612240023311276949550),(457,179774043832364),(458,140202833797328),(467,1751951388109856789),(470,572025878461538351),(472,140202833797267),(475,2129868435642591368416793467174916),(482,990910679573102740),(488,29017724957496355706208286),(490,21104029994281212805728709009453187144),(492,67625804152854),(496,999917878962077846),(499,1013428127551529110),(514,534854477731978015660810477628),(515,3837386689776091471935),(516,52232909922324),(518,572007736318550042),(519,23021327182312943026160164732412179501508145029252),(521,68010268680581851062206621),(522,1148536116372308127),(523,9335137994714465665188),(529,218258762539014),(530,9408852906269715611783),(531,37783101318059662709833774),(532,123709353918621),(539,604187585475324561788092661965),(541,74357239914028594649202823),(542,123709890871453),(543,14647178705423942434820),(556,495453140528209927),(558,38219868970687517556936919761961607316),(561,1135030266232471708),(563,9731907656),(573,69827377619015),(574,1035942826683719814),(576,1108007568553976006),(577,8523726907),(578,69827377635407),(580,563012081533165641),(581,42374213577184149730500987348122329238),(584,9445746397715736731805),(590,37782363340203724858834988),(593,77077101530108795473338518),(597,69827377856541),(598,1040457422299799716),(599,1139544862318362798),(600,1144037465621446814),(602,27203967239142594794635270),(603,959379434062250141),(606,77380144799408472895103136),(613,4361238061264242288642028727337092),(616,572024230469156911),(620,8322211924),(629,807170154911494033511581073480),(634,1062977070777794724),(635,66196547783641049131622548),(637,1040453574210543748),(643,9445818456959042101278),(646,9445746397716005183648),(647,139104396026033),(651,3800290512153287475204),(652,9408924972109151125670),(655,1026929025325342823),(657,123709488152735),(663,8296488483720376165520507023204356),(686,628947897750361596845895565510),(693,563003286044188752),(694,4612194980716322824260),(696,508960090381082641),(697,563003285440184340),(698,623995533130310267332200071340),(699,3837359664329499680776),(702,34156250045217882449068076),(703,990895282651799685),(708,8191340761509711290518),(709,139103053660317),(711,121510330744989),(712,572010485164269597),(715,65289410570969868783485074),(716,8523409190731657134287),(717,609133602681357481412095959123),(718,1144037465621373086),(719,563003285440143392),(721,596758434119235748101247860910),(729,140203907473567),(730,7969898751339095310469),(732,1031448024424554697),(733,1108004270018969747),(734,436896998315638803),(749,73735),(755,131402243891334),(769,574472188349523076264823423111),(772,98834371735454046510235724),(776,4612176966318350286885),(777,17114325079),(778,9076798001593970114719),(781,563003285574426692),(784,172882219972599780439410026393037781434440),(785,3394583758416736583686),(786,1148555360108077278),(787,633901772974235573491680747680),(788,1135030266232471759),(789,9445881502405955821775),(808,9408852905719019782279),(810,436895898602676297),(811,572010485164662857),(820,1013427027905683604),(821,3099179116718851145732),(822,67102393472023290916814995),(823,216055242866692),(824,218254266122244),(825,1013432526134952140),(826,213858904293420),(827,222652312633348),(828,3318039),(829,118207634620548),(830,3984965149814021595204),(831,314462765019928638537383378974),(833,1148550411030552748),(834,454910297112125460),(835,9482626340975587541134),(838,3320765255823988736044),(839,1010196855121254340687550840876),(842,3318043),(843,1013427024684040328),(844,1148538315999994006),(846,3984965149812410785837),(848,161084493905996),(851,633902377437145380806872146077),(852,3285287),(853,116561655931021),(854,30831334903710003056910342),(855,216057927548972),(856,213861052039244),(857,217707194990636),(858,216060075294796),(859,222105241501740),(860,224854020571180),(862,563012082741248029),(863,508967238280806473),(864,4575067281746162974748),(865,3350845),(868,77380587593325485431103688),(869,2535603288657342567619321200713734),(870,3252549),(871,972895730905170079),(872,563017030140936269),(875,3984965149814021595209),(876,123709890928846),(878,10256777061285279285278),(879,222657145061452),(880,217709342736460),(881,218259904036963),(882,609136625549358438073316745351),(883,216060880781411),(884,33853243727977340213960720),(886,16108011625),(887,9003024534998502449353),(888,17281931549410355327073141714204139526),(889,15100813342),(890,401453),(891,2576175538829759720132764454305838),(892,77380144857964065217847501),(895,4564077013487924606504938935107644),(896,8523538463),(897,14295408774),(898,1040455223679312073),(902,309521886228293913815982637102),(904,131956831084629),(906,3136320334185749331972),(907,4169432588350818648072),(908,563003286043729937),(909,1071983720276877513),(910,9445872506193897562197),(911,53332153114644),(913,53332421566486),(914,51682885574663),(915,21104009731684090465389031597428801609),(918,8389091364),(921,572019282331623472),(933,572019281592836113),(940,9408947495606255083677),(943,463922444504809545),(945,69827377741886),(946,69827377741855),(947,51682885672982),(949,69825297276990),(950,9408852908468805959840),(952,69827377766431),(953,572025879736934462),(955,12483698833),(959,9408839395470833500310),(960,140202162692255),(961,10671546500),(963,12819202207),(964,495453140528439366),(968,14563410004),(970,508967237945262128),(972,1040449725517078678),(973,1108009217821393055),(977,8191327264457543114887),(978,936835043887792261),(980,8191070527389791600782),(982,9445872508951536042172),(984,69825498669118),(986,574473094970082794893887996036),(987,139104395829405),(989,1031448024156020871),(994,118207634522244),(995,68727664771117),(996,7969952819276588228756),(997,7933005263191206428817),(998,8388902941),(999,33854018585810625662386222),(1001,508966138500735047),(1005,1139531116677685405),(1006,15436906601),(1007,53332018872349),(1008,51682885673030),(1016,15302459497),(1018,130300517498972),(1020,16107765865),(1025,927853684095951003),(1027,572010484829167686),(1031,139652338819167),(1034,66499000599473590939918484),(1035,5704744989),(1036,8389304349),(1037,563017031214735452),(1038,68727664943149),(1040,68010194889103605864071327),(1041,9002984003701568995476),(1043,572024230469492830),(1044,68725181661213),(1045,569521335144996177919946031240),(1047,68010194893606655735627935),(1048,8302025728451950051468),(1049,38387490413869084560539692),(1051,69827377684511),(1052,9445746397716005126289),(1055,3394583760616297144391),(1056,69827377872990),(1058,77380144799408473029337248),(1059,77380144799408472357863581),(1060,77379554476576516559077533),(1061,563017031214735420),(1062,4169432575156343152648),(1063,69827377725500),(1065,75564874335441879278280861),(1067,9408924972110560551113),(1071,8302021240249378193558),(1072,9445818464105330507885),(1073,60480052568102),(1076,139103053717710),(1079,9335065929974743187604),(1082,69827377872958),(1085,1837530776884428881),(1088,37480722248671019093557292),(1089,53332421550148),(1096,69826371133471),(1097,9408812373322977894601),(1101,9408924948467973095583),(1102,572019281996062790),(1103,1148550412171190429),(1104,69825297080351),(1107,4648863266889523363870),(1110,9335043411426850447508),(1111,7969961827575153287318),(1112,68725651234845),(1113,69827176046639),(1114,69825296998447),(1116,37480832969667857997201452),(1117,8449622216635707891860),(1118,1040453574143418569),(1120,468429892288651341),(1121,1148550408748392593),(1122,3837386691975651647561),(1124,62870046294216368882516103),(1126,108312969494662),(1127,1040449725718405270),(1128,65289853509026811628535944),(1129,68725181653069),(1130,69826370846779),(1132,572019280922140745),(1134,33853944789827131569438764),(1135,33853944789827131569438781),(1140,468430992873914404),(1142,1824027674583752780),(1143,1783495277937418316),(1144,16174760113),(1145,981902929958609095),(1147,9076843046387410583686),(1148,70125925758396699048984712),(1150,65289669010057028514799751),(1155,72845455265533977341075596),(1158,68726255427661),(1162,1148538315999994054),(1165,6308945939),(1166,557139212270719285252192338054),(1167,9445872513900143747292),(1168,716158662817661060),(1170,16107995241),(1172,508960090515644448),(1175,572019281996005438),(1176,138546988695614),(1178,15436677225),(1181,8523595835),(1183,10537312390),(1185,9076770979996407218326),(1190,1837521980522930254),(1191,1031445275377049801),(1192,86869942214751),(1195,454914145604149268),(1197,9003002018649834406021),(1201,77380144799411771899830473),(1203,8302025743298712903840),(1206,8449581680390569533588),(1210,9076770979996205965462),(1211,9002984002601856114836),(1212,9076798002144061571207),(1214,5152341178370962201361577613508743),(1215,1548437),(1216,1139528917520589001),(1217,139102651064477),(1218,8388845588),(1220,1013428127148531847),(1225,1153061706366836926),(1226,7969930299079227113605),(1227,8781695141207319584934),(1228,9076798003793396162695),(1229,127008023060627),(1230,1237054),(1232,8892362086054467592393),(1233,65289927291497307614773383),(1238,1237030),(1239,9076798003793396162710),(1245,47834460635158),(1247,1837528577726980174),(1248,4685878361574743728172),(1250,1139543212715376797),(1251,224855832305670),(1252,123709689569481),(1256,8389361709),(1260,1031442526463664276),(1264,1004372544080191591),(1265,572025879535558743),(1267,67076786708565),(1269,9445746396616225054880),(1271,1108009217820975187),(1272,604186074354943536047022768328),(1273,4462664967283387205360403575185556),(1275,6778159109),(1277,4094124070),(1284,563017029335531597),(1287,508963937866604583),(1288,2515298598550983041090666382344268),(1291,30830486416546749686530052),(1297,3320796782122099712006),(1300,4169459613798484222000),(1302,8523669551),(1305,1153045214430683344),(1307,8191327264454791561351),(1309,4686022496006420889679),(1311,572004986935435337),(1314,1783478785128718412),(1317,120960574890117),(1322,9076870068535266394247),(1323,30830929165428868883472390),(1326,1819522973028433964),(1330,468429893160902701),(1331,8560257638483816398993),(1332,179771359150084),(1333,68726725238869),(1334,69827377856572),(1336,572010485164728400),(1337,4685981954812607651913),(1338,34156176249234388490338350),(1341,9482617333776198566028),(1342,572024229798355023),(1344,9335178535360133824669),(1345,68726725271643),(1347,27203708975711765798461486),(1348,572025879736934494),(1349,4169459613797343174701),(1352,4612235519711716900941),(1353,3763397025106856566790),(1354,563017029469773901),(1356,139104060448925),(1358,554003234286264358),(1359,4685981958661636603942),(1360,4169432579004298559535),(1362,468430992672546863),(1363,508963938873499696),(1369,69826371149886),(1370,626471413061253009550160543838),(1371,68726724984891),(1373,9335137992517053128864),(1374,66498484090646673965162644),(1380,69825297096763),(1383,68726054076475),(1385,468426593351049284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1753992,get4 s1753992 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1753992 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c23083ef0c55 0x1fd2037c4b90646 0x24e32485bf0bee 0x11dc1af82b90689) (w 0x271c359868f00fe 0x137410c872d0846 0x74439d853d031a 0x1dc22d84590b86)) (q (w 0x1d0c49a83110ad2 0x15e42c9858d061e 0x1d1c39c806f0126 0x10740d787450be6) (w 0x51c0a2822080ff 0xe4a0a2c4c7097e 0xcd438a84eb159e 0xa5c0cf819d028a))) (q (q (w 0x135c47488630f12 0x1cec3a087dd031a 0x1dc22d838503a2 0x164c18783110ad2) (w 0x197406187470af2 0x10741068251035e 0x24a0a3c74305c6 0x10742f9874700de)) (q (w 0x30c03f8857028e 0x1d64397865d079e 0x1a0c10682510be6 0x267434c406f8e8a) (w 0x1bc41dc407f87ea 0xfa425a8623056a 0x51406d80dd06be 0x1ce449a822108b2)))) (q (q (q (w 0x9643a1857900fe 0x1cec32686250c92 0x10041d784490822 0x1cbc023841d00de) (w 0x19742f9872b0eb2 0x288c31140478e8a 0x2b4034873906be 0x1c84172821100e2)) (q (w 0x12fc0ae813f06ba 0x5ec188842d0986 0x1fc4175406f81c2 0xa2415480530e72) (w 0xf1408387c9056a 0x116c1f780d51286 0x5ec187806f0e76 0x227c325406f81b6))) (q (q (w 0x25dc3e485cf13e6 0x116c1f783a901aa 0x1fe0bd865d0be6 0x1c4056835f08cd) (w 0x1c8417286df0422 0x5740a0835d0d6e 0x10b426184bf13a2 0x96c130807f0e76)) (q (w 0x5ec037822104b2 0xc442f980c30e8e 0x129424f872f061e 0x1d1402384690952) (w 0x3d433640478e56 0x229a037c2730952 0x864390800503fe 0x4040c6807d042a))))) (q (q (q (q (w 0x7f42a181d1020a 0x1fe41b68a290b56 0xfd40d780770e72 0x7e407b824b035a) (w 0xf3c329848b0af2 0x9d402385a50be6 0x3c42c4830f02aa 0x5ec20a84a904e6)) (q (w 0x30c39787810e76 0x1de3a480bd0e56 0x6b400281d3114d 0x13e40c681970432) (w 0x1d042a1800d0556 0x206c30c804d037e 0x17842fb83e90262 0x10b403b85cf0bbe))) (q (q (w 0x1bc39d858904ea 0x1e04254841501e2 0x30c3a3872f04e6 0x1d2402385f3079e) (w 0x13605e872b02f6 0x1be39c836d0289 0x25c03280710995 0x3344498a3707be)) (q (w 0xb8c1fa808900d2 0x15c4390877700de 0x17cc0618747085a 0x182c2f0813d02f6) (w 0x1ba032c5e30c1a 0xf1c4798077883a 0xfbc06a848112ee 0x178430580650e76)))) (q (q (q (w 0x292a032c5f30b9e 0xea41f788930b1e 0xa2403b83c480fb 0x1ce43fc836d05ce) (w 0xad4076800d00fa 0x3542408a370efe 0x16942f983ef0752 0xa0c2f380a280ef)) (q (w 0x964036864d0ca6 0x36c0768221001a 0x1a40668a370f96 0x17cc03782e307ea) (w 0x15c43908065027a 0x5ec03b873b085a 0x165a032c0c30e8e 0x25c00580f3019a))) (q (q (w 0x1ce403883f500d2 0x15c41ae836d0e42 0x4f40bd842d097e 0x8e4202874080db) (w 0x25dc4f987f90bde 0xea406a845b0f92 0xc3c036873b07de 0x19423484a5093e)) (q (w 0x11c2d2817b009a 0x2f439580c30e8e 0x48c12340478e92 0x1f4c346404d8e72) (w 0x24942a2840514ca 0x3541fd896d0e82 0xe2c34640658b4a 0x1d1428c87430586)))))) (q (q (q (q (q (w 0x984368804d00ca 0x172415a819b04b6 0x88c11085c70736 0x7941eb872307b6) (w 0x38c23980e50e76 0x4a2026c0c30e8e 0x40c2d9830f053e 0x194150874480cb)) (q (w 0xcb455b861d083a 0x1aa4161822a80db 0x9a436286c70d6a 0x76c2e386d100da) (w 0x88c1eb873b007a 0x1cbc3b3872307b6 0x11c39e891b009a 0x2f439580c30e8e))) (q (q (w 0x43c1ab406d8e92 0x16d4030830f001a 0x3541fd81070f92 0x8b42908a1680df) (w 0x12fc00c88d3066a 0x16c30d871f0fc2 0x128c037873b085a 0x246c17180db01ce)) (q (w 0x1dc036822080ef 0x5a413980c30e8e 0x11c39e804d0e5e 0x1b605e872b0e92) (w 0x2a5430c84e303d5 0xedc1114077873a 0x1c7c2de89bb0032 0x1d1203ec05b0c36)))) (q (q (q (w 0x89418785ad0b66 0x1abc18884310aaa 0x140c28486c50d6a 0x88c0ed80fb04d2) (w 0x40c11085fd07b2 0x11bc235807d0e76 0x30c3a382e300da 0x11c39e804d0e5e)) (q (w 0x1fe05e872b0e92 0x6fc45381db0445 0x2a82049c61d0c32 0x1ac3a0409783ae) (w 0x25c134832d1096 0x28c03287448147 0x10c425d86b50d8a 0x1343978093083a))) (q (q (w 0x11ac03e873b0442 0x1cf4171806d08de 0x1cac0618747008e 0x28e03f8749017a) (w 0x1074032806b1249 0x13439780c30e8e 0x1cec03f80a30126 0x30c3a3822100fa)) (q (w 0x2f43958749009a 0x1cf4036846f05c6 0x1cc2074065808e 0x92c0d6813b0b66) (w 0xc440e98461061e 0x2744e88a450d66 0x1dc05d80190bfa 0x10b402d861b0e3e))))) (q (q (q (q (w 0x9d4087806f0e76 0x19406d84a302a2 0x1b4234846f08d6 0x30c3a384b905c6) (w 0x134397816904e6 0x1cac3a480470e7a 0x13841464019817a 0x291435189d1032a)) (q (w 0x19ac04e86770432 0xf4c17382ed002a 0x5602d80e701be 0x187c2d88225114d) (w 0x88404b80930722 0x1d143fc836d002a 0x1d2402680c30e8e 0x6439c80bd0e56))) (q (q (w 0x56023873d08de 0x92c42988f11135 0x1d6416285d70bba 0x9cc23480150cba) (w 0x1cf4026872f02d2 0x2f43958749008e 0x187c2ca8860802b 0x230c10882390496)) (q (w 0xdbc3a287210cba 0x5425f835d06da 0x13439780c30e8e 0x2f439580470e7a) (w 0x5600c87390e92 0x81a032c2390411 0x5a4032889b01aa 0x1c9439d804d0e5e)))) (q (q (q (w 0x229c10f40658e56 0x16c42be81d91526 0x185c11e82430b56 0x1d143fc836d011a) (w 0x13448d872500ca 0x6439c80470e7a 0x10b42188421083a 0x1cac0618747002a)) (q (w 0xba2032c749017a 0x176c15f852f053a 0xc3a000c6cd0002 0x24412581ad157a) (w 0x1e0c0aa8275011e 0x4001800f001a 0x291418380d503ea 0x194234846f0976))) (q (q (w 0x10b4218873b0206 0x1ce400a841d0842 0x1cbc13981690032 0x1d1c023873d009a) (w 0x1d2405e872b0186 0x13c1f9873c8003 0x134c05a873b0007 0x1cfc0c187490cbe)) (q (w 0x13c3c8400f8002 0x125421e873d0eda 0x60c3a4800f0932 0x1cea007c0010e7e) (w 0x1cf4190804f0852 0x123c24c8495061e 0x56000873f0e92 0x197c1d987910921))))))) (q (q (q (q (q (q (w 0x54000873f0e92 0xc39f4019801e 0x1a9c26740038002 0x1cec027873d0006) (w 0x197c00780150032 0x439f81830e92 0x41ca873e8007 0x126436c400f8e92)) (q (w 0xfe400ac4d309aa 0x3c39e804f0e76 0x1d24000873f0cbe 0xc3c2218342801f) (w 0x197c26483230c56 0x1cf400780030e56 0x1d24000873f009e 0x13c39e84950a1a))) (q (q (w 0x1d24000873f0cbe 0x11e00087908033 0x16e4187404d8032 0x1fe4492838306ee) (w 0xc3c36c833880cb 0x1cfc3a4838306ee 0x1b64267406b8002 0x2612036c4950c56)) (q (w 0xc841e280738176 0x1cac36c818b072e 0x4943a3865f0006 0x439f85a50e92) (w 0x6439d804d00d6 0x184c4c94003801e 0x134036873d0006 0x197c00780190e76)))) (q (q (q (w 0x6243a480010e7e 0x11a001c0010e7e 0x123c267400f8766 0x541be86d9061e) (w 0x3c0c48015897a 0x1d24000873f0cbe 0x2452007c0030e8a 0xc3c181899908fa)) (q (w 0x6241ca88450712 0x1cf424a85f307e6 0x197c007873b009e 0x1d143a480010e7e) (w 0x13c39d400f8006 0xe5400a873d0033 0x1d2432f818907fa 0xc3a2800f071e))) (q (q (w 0x141a000c0010e7e 0x1cec1fb8003906e 0x439e803b09b2 0x11a4498400f8cce) (w 0x99426984d50c4e 0xe3c1f881770e5e 0x624000800f0cce 0x540c48844802b)) (q (w 0x3e333800f07e2 0x1e0c1ed82b50045 0x57c390401581b6 0x554037808b0e56) (w 0x5641fd830d002a 0x1c8c27f87ce8077 0x10cc395404787b6 0x4380873c809b))))) (q (q (q (q (w 0x1bc02684c280d7 0x1ac397816f0076 0x1b4412c804701b6 0x17e44f183310ec6) (w 0xc342d2873b09b2 0x203c28e83790666 0x1cfc000873d0c6e 0xb3c1ea403b801e)) (q (w 0x11e21685f9152a 0x136013839d0e8e 0x1694171873d0076 0xccc000800f0e7e) (w 0xf8401187c48077 0xec1fa82cd05b6 0x1d1a01dc51d06f2 0x130c20e842d0236))) (q (q (w 0x1f742e689a10e76 0x184006899b0b76 0x1c8401182fd02ba 0x3c39f8a6707ea) (w 0xd3c234851d06f2 0x1ae01d84a70e5e 0x1bc39087190e55 0xbf400a825900d2)) (q (w 0x1cec26c83fb0ec6 0x12c4026816f0002 0x11a41a7806b0e7a 0xb8c31b851d0076) (w 0x4007873f0b4a 0x561bc8333061a 0xee21682b3109d 0x12fc1dc815d0dd1)))) (q (q (q (w 0x6443a0404d8986 0x1a34035c2570a86 0x10ac4a6871d123e 0x374070804d083a) (w 0x77c2fb85c50442 0x87c32287b10ed6 0x1d1c0f682651122 0x1cbc23c88a10076)) (q (w 0x1cf416683f50d9e 0x1cfc2d282e300b6 0x541998001001e 0x18bc4bf88ac802b) (w 0x17dc0f685ed0e7a 0x1d8c322874709b2 0x99439d80010b4a 0x3c39f8479083a))) (q (q (w 0x284083406d8002 0x1cac39080d500d2 0x130c0ac815b02ba 0x11e439d83fb00da) (w 0x1a6000800f0e7e 0xb34367406d802a 0x135c1d185ca80ef 0x1b442a9832f0d1a)) (q (w 0xcc44f185f90212 0x58203ec84f1592 0xcc4564807d046a 0x4240df8a710986) (w 0x1e0c037407d909e 0x10742198a4b0e56 0x13643b1825900fa 0x5bc03b873d101e)))))) (q (q (q (q (q (w 0x1cec1fd806d0e5e 0x1cfc2d28637002a 0xccc1868001001e 0x233c4cd867a802b) (w 0xcc454a87ce80db 0x11ec27f85f9059e 0x1d9c40387470292 0x11e439e81e900b6)) (q (w 0x1d0a03ec0010766 0x15e428e8501132e 0x14dc4cb407f8336 0x247c0358832811b) (w 0x1074215894d0e3a 0x2343a18585009a 0x66c01c80dd00fe 0x15e42fb85c50442))) (q (q (w 0x19143d8876b043e 0x1d1c0f682651122 0x1a4450807d0076 0x1cfc2d282e308f2) (w 0xc3a026c001001e 0x1cac2b280698fb6 0x16940f6842f0e3a 0x1ac00283ba80d7)) (q (w 0x543b1876b0e8e 0x3c39f804d0e5e 0x1a203ec3cf0002 0xc4c39540698f6e) (w 0x23e000806900ff 0xb942b98121015d 0x1adc3468695073e 0x1b442618ac9037e)))) (q (q (q (w 0x1d1c21681090262 0x5403e863b011e 0x3c39f804d0e5e 0x1f600085870b0a) (w 0x11b4047c23d1065 0x42431c8131037e 0x542048c001085a 0xc441878113133a)) (q (w 0x431f84690122 0xfd401f409182d2 0x44c29c80bb0b46 0xc641878741077e) (w 0x150c00a8311121a 0x3c39f842d0212 0x13439781690002 0x23c4110867f01b6))) (q (q (w 0x54048826b04de 0x13f41e7804d0e5e 0x172c31f84690b0a 0x4c42168109037e) (w 0x1cfc03e86390a0a 0x1b7201fc001001e 0x1cac45886b70cf2 0x4c40df85cb007e)) (q (w 0xf3c026842d0212 0x18fc007873f0b0e 0x1414000807d0c72 0x19bc0628294807f) (w 0xe8436e86890d6a 0x1a4395819f0b96 0x141401f874700d6 0xf3c026872f002a))))) (q (q (q (q (w 0x3c39f846d0b0a 0x403e86390c7e 0x403e863f043e 0x88c06d8798807f) (w 0xb4c29b85130bca 0x1d0c046819b0bea 0x1f7a01fc579007e 0x1ae07887990736)) (q (w 0x105c4e082930e81 0xa240c681b70472 0x86410b8a7d0c86 0x1d1c2e3839f077e) (w 0x1d0c11a87df018e 0x4026872f00d6 0x3c39f842f007e 0x24840a8406b8e56))) (q (q (w 0xfd407885b50f46 0x210443a846904b2 0x1ac0b480690e8e 0x1343978015007e) (w 0x11ec023403f8002 0x16c403839d0e8e 0xecc01f873d03d2 0x3c39f85a505c6)) (q (w 0x2b24346403f8002 0x1cf440783310da2 0x186430e81bf0c6e 0x1d8a023c0010bf2) (w 0x23c27540699382 0x22f43a187dd09ae 0x137436a806908d2 0x169417188dd0d6a)))) (q (q (q (w 0x1cec1e781bf0002 0x1c0c4ec4069807e 0x154423487410f46 0x11c1f680690da2) (w 0xfc39d804d0e5e 0x3c39f86190c3a 0x1caa023c0010bf2 0x1bac1ba815f096e)) (q (w 0x2b240f1829f0d5e 0xc3c42084c3097e 0xb8c200846d0f62 0xfc39d80150b4a) (w 0x1cfc30c861d037e 0x1a600085f9001e 0x11c2428475097d 0x4007873f00d2))) (q (q (w 0x44c05c800c808f 0xc3c2e985d500c2 0x1e0c14f8117020e 0xfec525812901aa) (w 0x4d4128807880d3 0x1ae185816909ee 0x10cc395816900d1 0x3c39f8047083a)) (q (w 0x1cec026872f002a 0x1e8c016400f807e 0x22b418786070942 0x1cf41d483ed1302) (w 0x1d1c26c88690bda 0x8d4000402d8e76 0xfc007802c808f 0x3e00a804d0e5e)))))))) (q (q (q (q (q (q (q (w 0x1a400ac7710e5d 0x5ec000830f0892 0x1361fd80d50f92 0x295a03cc7710001) (w 0x36c39183db03ca 0x1d8c368825900de 0x1dc39e880f1512 0xc3419980790e5e)) (q (w 0xb8c31b817b009a 0x42fc800f0e8a 0x1af43a1404d87f6 0x3c3a280f1119e) (w 0x1cf4407827a80df 0x10cc000863700de 0x400a804d0e56 0x43b98742802b))) (q (q (w 0x104468404d8e8a 0x166446789c9061e 0x1cbc132804d0e0a 0x3c000898905aa) (w 0xea400a873f07ee 0x3408a830e80df 0x1cac5258967026e 0x29b4255841d0472)) (q (w 0x27643a085450212 0x1bc0c487030cd2 0x1cfc00787450002 0xc9c395406f802a) (w 0x15142e7872f0956 0xeac3a083c7106e 0x436c830f1176 0x1cf41fb800f0e8a)))) (q (q (q (w 0x1cfc381866900de 0x1bfc397407d802a 0x42fc8837048a 0x1cf400a873f07ee) (w 0x1144417408d80de 0x23441b872b0e5e 0x1cf41fb800100fa 0x5439f818900de)) (q (w 0x20dc417872e80fb 0xa8c3a08315083a 0x180c17c851d0512 0xc24186837705a2) (w 0xfdc000800f0e8a 0x1cfc0c4806f0e7a 0x23603e8061002a 0x3bc3958073020d))) (q (q (w 0x1b6441b872f00d2 0x62403e8061011a 0x5439f83f70002 0x66200ac06f0e7a) (w 0x13c40e480210ade 0xa8c25684db05fe 0x249437680650bde 0xc3a032c3f70a3a)) (q (w 0x113c332821b038a 0x136439e898107da 0x1a600a87470766 0x136439e87031159) (w 0x1be00a83b30e8e 0xac49785830d59 0xc41328891043e 0x1cbc23c88a100de))))) (q (q (q (q (w 0x1d04034873f005a 0x5426c873d129e 0x400787450766 0xb6c29d88f88057) (w 0xb341f6806d00c2 0x5426c873d001e 0xac381802d8766 0x17b44a7895b115a)) (q (w 0x1cf41f683a90e8e 0xae1d9801509b2 0x994036892f0e85 0xf2439782a508f2) (w 0x3c3a2870300ee 0xfb41d485ed0002 0x1cfc1d984d90e7a 0x1d1c015886900d2))) (q (q (w 0xb344d14069802a 0x1a4003802d0546 0xfb43a3802b10d2 0xecc00a84d90e7a) (w 0x17d426d804a8057 0x249437688cf05a6 0x136439e802b0a3a 0x5600783b3002a)) (q (w 0xb4c28e83f50385 0x1c6c0f983550bea 0x18dc00789250dda 0x107c4e0402b8002) (w 0x19042c085a9097e 0x15242a380010c8a 0x17fc31d81ba805b 0x1d4006404b8c02)))) (q (q (q (w 0xc43978803021e 0x1adc199867704ca 0x191c2d788b50d1a 0x30409d81370096) (w 0x85c27381930176 0x17fc2a48547042a 0x1f7c39582550c02 0x10743a3802d0b8e)) (q (w 0x14ac2628159097e 0x22d42d7404b8002 0x152402586c10b06 0xb42e387df0c02) (w 0x1cba025c0010a56 0x924133821702da 0x29d439086c30c8e 0xdcc43d85a90e72))) (q (q (w 0x1f7c025836d06c6 0xb42e385ff0c02 0xecc0f485490002 0x25439f402d8e8e) (w 0xecc0f4802d0097 0x204395402d8e8e 0xdb449484bf1306 0x1cf439c80950e7e)) (q (w 0xb439d84d9002a 0x2aca016c5450e8e 0x5542bd850b04b2 0x17d415a83530e86) (w 0x1cbc07883e307c2 0x16943fc846908f2 0x20425f40698002 0x1ce41b680691252)))))) (q (q (q (q (q (w 0x1a61f783a9002a 0x5640b789511251 0x44c1872b00d2 0x1fc2034c0150e72) (w 0x7aa036c9350256 0x1cf2037c42d1522 0x42202dc73b00b6 0x10b4164813111be)) (q (w 0x1ce23a846d0bf2 0x12ec35a870f0395 0x1943fc407586be 0x11a4437893080cb) (w 0x36c16e83e30e06 0x1e6c39782650442 0x1f61f783a90bea 0x99402686671089))) (q (q (w 0x1363a380010312 0x148c22e827d0579 0x124c026872f02e2 0x1361f783a910de) (w 0x11a424a87650e91 0x148c1e3872f0266 0x1d1c02682e10db2 0xfbc1d4870310de)) (q (w 0x173419481dc8103 0x1b643a483c704ca 0xfcc040804d084a 0x1caa026c72f0752) (w 0x2ec040c0d5130a 0x23cc457404d809a 0xe1a046c34d061e 0x7040a6408f80e2)))) (q (q (q (w 0x1040e381110272 0x3404188c90152 0x241c04780d901a2 0x17bc21b404180e2) (w 0x160c45985ae80e3 0x23e33182008107 0x2461d380b10195 0x24e27a818d0f99)) (q (w 0x28ec535833f0e19 0xf4204bc5f90a8a 0x97c1e8409d8682 0x22cc54340a3893a) (w 0x28ec2d68a83044e 0x2a44420887514da 0x265406940a98bf2 0x23f44a140ad85a6))) (q (q (w 0x33c00640af85aa 0x1bbc2e680af1496 0xfc41c1829f0cd2 0x217c18740af8752) (w 0x2c616a83f107ce 0x292c067800d01e6 0xa9400640b5815e 0xf1c2e6843b078a)) (q (w 0xfc405783a9016a 0x26bc05b841a8173 0x81405c830f091a 0x2d41e385cd0b9e) (w 0x2be1d483f1015e 0x110418780ed07cd 0x7a05ac0af089a 0x7e1e082f9008a))))) (q (q (q (q (w 0x7c1e482a50cf5 0x23cc1f384930266 0xea41f8830f1392 0x2d4057844d0882) (w 0x110c22988f2803f 0x2be16b855c808b 0x19fa013c0270e8d 0x2d61dd83bf0636)) (q (w 0x195c25f80830ded 0x14c4427823d0212 0x87a05bc5f906da 0x1ea05cc1df03c6) (w 0xc3a05ec30906fe 0x9c26c40c38756 0xfe43338002818b 0x1cfa001c0c50002))) (q (q (w 0x1cac0008003046a 0x1c41874003818a 0x1c649a87f100da 0x17d41a986870579) (w 0x1e6c24b80f10a46 0xfac1d4801f02e2 0x33604a87468197 0x7e065801f009a)) (q (w 0x7e00f807d0001 0xf1c1e285ef0a3d 0x174043807a809b 0x1c0c0c380d501ae) (w 0x134a02ec37f0612 0x61c1bf849b0506 0x2f4055801f01f2 0x61c02e837f020e)))) (q (q (q (w 0x1ee41b800080bb 0x1f606287830e5e 0x134a03dc07b0189 0x1cbc24d817504fa) (w 0x174031807d00f6 0x61c1bf801f0e7a 0x1cf403d872e80bb 0x17600f805d0116)) (q (w 0x126439788370e91 0x17422881810286 0x7c39e80c5030e 0xc39e405d86fe) (w 0xc7c5364063803e 0x1d1411f8245109e 0x314395800100c6 0x2a4a031c01f0e7a))) (q (q (w 0x88c40e822104ba 0x14c02a869701b6 0x10a41448299109a 0xdc404183710bf2) (w 0x17e44f586670e8a 0x5400081830e72 0x1c8400f873d018a 0x156031845100ba)) (q (w 0x60c3fc866713d5 0x17602a8451002a 0x7c39e802500c9 0x15402e8003004b) (w 0x141a001c01f0e7a 0x1cf400086670e02 0x2040624055803e 0x17605d801f0e7a))))))) (q (q (q (q (q (q (w 0x15140d885790151 0x17442f787410a82 0x1341e387430b9a 0x13639e80c50e8a) (w 0x8fc11c88310e55 0xaa41958741080a 0xf1402683ab0186 0x943a280030db2)) (q (w 0x7c39e80c500aa 0xfe402e8001002a 0x7e01b82568007 0x9622d838d0081) (w 0xdaa020c6370001 0x1cfc1e7880f11b2 0x101a026c749018a 0x1ada02ac7cf0a52))) (q (q (w 0xcc02b86771276 0xab403540338aee 0x1fc42f783cb0552 0xe941ed838b0066) (w 0xccc51f82b70736 0x1074210804d00aa 0x5439c836f14e2 0xcc44f180d50132)) (q (w 0x1d242fc86d10ec6 0xc39f83cf101e 0x36c0964033818a 0xc3c1ed84f7026a) (w 0x59406a8333056e 0xcba02bc0150e72 0x1d7c3e3861d0452 0x1541d18421081a)))) (q (q (q (w 0x5943a2802500ae 0x17e4368833113c6 0xc39f876304b2 0x9600a8739018a) (w 0x9453984210099 0x1d2406280150e72 0xc39f83cf101e 0x1cac02080330e42)) (q (w 0x9403c872e804b 0x11c001873f018a 0x96001873f018a 0x1ec2019c0710ff1) (w 0x237433a88ed075a 0x156432b87070e16 0x24430840478c2e 0x1d041d982150326))) (q (q (w 0xea420e83c70bde 0x1cf41f7872b01aa 0x8d45368217004a 0x136001873f0002) (w 0x8e400a817b13e5 0xfbc1d4841d009a 0x1cac06a80250e7a 0xc39f8001046a)) (q (w 0xbac1448822809b 0x41c15a85cd00a6 0x1cbc07886cf12ea 0x1d1418780710ee2) (w 0x27cc05b845b0892 0x8e400a817b0e72 0xfbc06a804d0c3a 0x17e4012873d0752))))) (q (q (q (q (w 0x1cfc00082350e56 0xcc39e404d8006 0x260c39e4033804a 0x1560268747004a) (w 0x181c36481630c65 0xcc2af84db088e 0x14743f887f9126a 0xfbc02687470bda)) (q (w 0x532019c0250e7a 0x12cc024816f0f0e 0x3cc4bc83e512ea 0x3fc48f82b08093) (w 0x33c08c80490bae 0xf0c4ad81ab0e06 0xea404784af078e 0x1b2409280550bda))) (q (q (w 0x1a43a283ef03da 0x9439e80030e7e 0x732024c04d0e8e 0x2fa02bc469094e) (w 0x5bc3678107056a 0xa242c8872f01e2 0x15c16d87031046 0x4024841d10d2)) (q (w 0x15439583ef0066 0x1cf4001873f0e72 0x1343a385ed004a 0x18241634003802a) (w 0x16ac3e9836d06d2 0x1caa00ac5250af6 0x150c31982550fbe 0xf404a873f002a)))) (q (q (q (w 0x209c0f085f70b8e 0xc39d8525153e 0x9c3a385eb0e7a 0x56001873b1512) (w 0x133c42283890ce5 0x199c0c483f31466 0x13f449a805b004b 0x1cec00a8745007e)) (q (w 0x271403f40338006 0x1d14001873b0abe 0x89c0df8046807b 0x4c421681090da2) (w 0x1d1a024c5f90ec6 0xf639f8049007a 0x1d1401f87390066 0x1374001873b002a))) (q (q (w 0xfd4078808c802b 0x5600a80008067 0xc3a026c5f90199 0x1634181865b0df2) (w 0x13c39e812b0a66 0x1cf202ac0030e76 0xc39d804f004a 0x1cec39c84dd007a)) (q (w 0xf600085a50006 0x1caa02bc36d0ad5 0xe6c1408829003a 0x1e6c07884fb099e) (w 0x6243b2872f092e 0x15c39f83f30002 0x1d143fc805b0bea 0xc39d8739007a)))))) (q (q (q (q (q (w 0x3aa00ec0150e86 0x18cc55a85f70b02 0x2e437a868c80af 0x150c2d585b10b02) (w 0x1cac20f825500ae 0xdb432a87df097e 0x404a893b0e7e 0x15e001873b00b6)) (q (w 0x59c10c81b7042d 0xdb425f842b076a 0x25402b873f073e 0x1fe402d84dd0002) (w 0x1cec39c803d0e8a 0x1d1c2f580150006 0x25f4028401d803a 0xb4c0f9835911ee))) (q (q (w 0x136c0f485f50e36 0xc39d803f0a6a 0x210201ec0010c6e 0x1d1c000871b0af2) (w 0x169c3204051807a 0x13c39f842d0212 0x17e4028873d00b6 0x43a2803d0e8e)) (q (w 0xf6001873b007e 0xfc44e486e511ed 0x17d429a84db0e0a 0x2c47b405185a6) (w 0x83c1cc400b8bea 0x2241a5814f0042 0x86153802305f6 0x3402180850dc9)))) (q (q (q (w 0x14d426d800b0042 0x144169871b0bea 0x1d0c01e801c8017 0xebc16f4015802a) (w 0x7616985f508d2 0x5400e83f50015 0x5644d681548017 0x7c44fd868d0b3e)) (q (w 0x4c40df81d304de 0x421681090bf2 0x5cc0cd80030e76 0x1caa00ec4db0a2a) (w 0x2ec093830f102a 0x1d140ac83bf0256 0x109c188859f0516 0x21d424182631382))) (q (q (w 0x8e40df801d0af2 0x11d4084872f0262 0x423c85f908da 0x542348747085a) (w 0x1cec00587390bea 0xc444f8401d8006 0xdb435f8a110a86 0x11b423a87450ff2)) (q (w 0x5426e80010236 0x17ac30780030e72 0x155c2988a288043 0x1ac44408707036a) (w 0x13cc01782af0622 0x8e26e854309e2 0x82021c36d0d7d 0x7400584db0af2))))) (q (q (q (q (w 0x10bc06383be8043 0x23340fa872b00a3 0x11a427884f30512 0x1cbc26d8a550bd6) (w 0x84000801508f2 0xc39d85f5003a 0x10c31f821e80af 0x15c2a1855f0e8a)) (q (w 0x8428a819b0002 0x17d426d8015003a 0x27200ec00b0e72 0x1d1c16480a914d6) (w 0x1cfc1e78015012a 0x1ce43a287f90a86 0x86001873b0016 0x1d2413b85e10f35))) (q (q (w 0x54234813d0042 0x87a010c73f0bea 0x84397800104ca 0x295400e819b034a) (w 0x136c28982b50a2a 0x99439740218bea 0x15e2f1821f064e 0x121c13287cf10e9)) (q (w 0x1740a9872e80bb 0x7c402b85e90832 0x1cac0d281d303de 0x10041d78439086a) (w 0x1d1c3a4830f0212 0x16942af80550ac2 0x5423485430042 0x1cfc001873b09fa)))) (q (q (q (w 0x144c16c8a55003a 0x17d426d85150336 0xdc402980a68043 0x1d143fc82e705d6) (w 0x69417981e703e2 0xad428a8a550e72 0x1aac01782f10a26 0x8427884f30512)) (q (w 0x136c28980030016 0x55439740218bea 0x87c06d82650306 0x7c432987490446) (w 0x206439581a503de 0x842e785eb0e8e 0x11a452a85150336 0x1cec2fa84db002a))) (q (q (w 0x8600e873f0006 0x17d4132879b0e5d 0x21d42e9801d0e7e 0x17ac3a380210af2) (w 0x6a42ba402f8002 0xd2c08f85b70b42 0xfcc0be84cd099e 0x206439580010c6e)) (q (w 0x136c00a84690c1e 0x7439f80030e76 0x1cfc066802f0042 0x279c35a401d803a) (w 0xe40d086a50dce 0x13441a0821f0442 0x137424485f910ea 0x14cc3a284fd002a))))))))) (q (q (q (q (q (q (q (w 0x1cec0058739003a 0x188a010c0010006 0xdb423a8a0f037a 0x12c10f8479000a) (w 0x1d1c110821f0072 0x13f41e780150042 0x7428e85330e8a 0xc39d800b0e72)) (q (w 0x27bc2e540218002 0x1d1c07e86b30dc6 0x18f4132872f012a 0x97413180150bea) (w 0x13f426e80010042 0xa2c36a82ca805f 0x109c0da8a110d5e 0x11b423a80431452))) (q (q (w 0x974017873f06da 0x4010863f04c6 0x7428e85330e8a 0x1cec27e800b0e72) (w 0xf3c00a84dd0006 0x26c16080588017 0xefc38b82e70022 0x10ac14581a30d02)) (q (w 0x109c0da8a110d5e 0x11b423a80431452 0x149c001873b06da 0x52a00ec7430af6) (w 0x199441c402187e6 0xdc40108720805f 0x6d43ca802186ba 0xe8421f40438af6)))) (q (q (q (w 0xee417782e70022 0x26fc1458367077e 0x10c35986b90692 0x1cec2938469084e) (w 0xbc39040438006 0x16ac3a3835d06e2 0x149c23480430152 0x82017c73f0af6)) (q (w 0x108a010c01508d2 0x16ac0da86b308b2 0xbc20480210b5e 0x7439f857b0a4e) (w 0x2c3a184dd002a 0x2ca00ec0030e76 0x24c10e810d0846 0x1acc1a486710d26))) (q (q (w 0xd43218543034e 0x17142e485ab036a 0x144417682890522 0x121c4628361154e) (w 0xc04182833b15a6 0xc39d853f003a 0x1694171801509ba 0x2c3a1857b0a4e)) (q (w 0x1d0c2bd88d4803b 0x283c54e402f84ba 0x149c1b680358106 0xd2021c7430af6) (w 0x149c01080358af6 0x74021873f0e86 0x12ba00ec00b005e 0x98c43a87470bd6))))) (q (q (q (q (w 0x161c0e9801d0e8a 0xb9a010c00b0e86 0x1eb2017c28b06ca 0x1cec0f689c5050a) (w 0x743a2855f0006 0x7401287448087 0x4433b8a5c804b 0xd9450482ef0742)) (q (w 0x6fc31188dd0516 0x4c403981090582 0x14a42368475085a 0x9439f40118bf2) (w 0x8402187470022 0x1374001873b003a 0x460058743002a 0xc3c40180f11239))) (q (q (w 0x1cbc4c4816b0826 0xfc40c28333090e 0x4439c801508d2 0xf4412780a2803b) (w 0x2a43b9854d003a 0x1cac00787450af6 0x10d420184390e7e 0x1ce41e78015085a)) (q (w 0x1d0c001873b0022 0x1caa00ec5f90016 0x272407886bd0b12 0x96423486f31042) (w 0xc1a010c72f0e7e 0x23b4010847f090e 0x89c13186b70d72 0x6fc2bd8a910ee6)))) (q (q (q (w 0x8608485f90c3a 0x84012c00f0e89 0x4439c8015003a 0x13aa00ec00b0e86) (w 0x190c35785c50daa 0x75454e402191aa 0xdcc02540439166 0x89c35786bb0406)) (q (w 0x6cc19b80430042 0x1d1c1e787330b56 0x17241dc40218af6 0x1b544df831b09d6) (w 0x12e35786b90692 0x1cfc029c6f31041 0x16ac101835d06e6 0x1abc02586bb0e66))) (q (q (w 0x15ec39787390906 0x12e1e780030e76 0xcdc2d584830691 0x12e2bd804b0602) (w 0x15619b8a8b154d 0xeea029c0530e5d 0x1b342e483b90536 0x15ec25d88ef0c42)) (q (w 0x15c029873e80af 0x153c0da879506ba 0x15ec02a8739079e 0x15a02cc0030e76) (w 0xd74029873f06d2 0xf3c02a80590b56 0x15ec001873b0e72 0x102c131864280a7)))))) (q (q (q (q (q (w 0xcdc39983171102 0x14c02580350086 0x19844b140358af6 0x137401a80248087) (w 0x1ce40058743002a 0x190a01ac01d0022 0x1d142bd804d04ca 0xd423c873f0086)) (q (w 0x54234801d0e8e 0x4439c800b0e86 0x400887390056 0x1cfc23880008017) (w 0x2c39e8015009e 0x1cea005c0030e76 0x1cf2008c0030462 0xc39d804f012a))) (q (q (w 0x7600880158e8e 0x6541cf828b0d41 0x294365401b8036 0x108c3598a2d0e86) (w 0x2c20e84dd0c46 0x17e419980030e76 0x87c01c8220806b 0x148c07882328073)) (q (w 0xe412c82650e5e 0x6fc1f9823d006a 0x13c30e873d0212 0x1d1c18780010bf2) (w 0x7422b8455088a 0x2c20e80030e76 0x964002401d8e72 0x3c423083bf0b12)))) (q (q (q (w 0x11c440783110516 0x1cbc024804708d2 0xec05b81bf047a 0x431b884f0212) (w 0x1cec39c841d09ba 0x183c001800b08c6 0x1852002c01d0e7e 0xbc2ec85e5056a)) (q (w 0x15ec35f87270046 0x9c39e87430a7e 0x11b423487470bd6 0x1425f84790e5e) (w 0xdb4005841d09ba 0x16943fc80410e92 0x1cec39c801d0e7e 0x32453440238006))) (q (q (w 0x1c5c16583a1006e 0xa2c32a802f077e 0x66c10f403586da 0x1c9c2bc863f0a36) (w 0x136c16c85f5006a 0x12fc3fc802309fa 0x107426e85a506da 0x1cf439c801d0e7e)) (q (w 0x1d24001873b004e 0x117c18783330082 0x143a3800b0896 0xd621186228047) (w 0xc3c19988ef0072 0x143a3844b08be 0x1ce4005841d097e 0x7439f80030e76))))) (q (q (q (q (w 0x87a01cc0410e92 0x18fc01c802f0a12 0x1cfc036841d097e 0x1043a48739003a) (w 0x8c3a2812b0e86 0x2c225845f061e 0x14013873d0e8e 0x1ea201cc0030e76)) (q (w 0x1e94078800d021e 0x1cbc01a808b0062 0x1cec234847911de 0xd941ae83330006) (w 0x16fa018c36f0e42 0xe41ae81ed0a1e 0x8c3a2855f0af2 0x142a01ac0050e8e))) (q (q (w 0x19042e285c7107e 0xc6001873b0062 0xeec160842311dd 0x17142e3850b0caa) (w 0x4bc088809e8073 0x117c18780f106ae 0x1cbc26381590896 0x96420e84bf08f2)) (q (w 0xc425f80390c86 0x1cfc20e806d006a 0x4ac3a18739003a 0x117c18780230e8a) (w 0x1cf43a3800b0896 0xc39d8005004e 0x6a002c0410e92 0x6dc3ef83bf0cae)))) (q (q (q (w 0x1cac0638219042e 0x2c20e84dd000a 0x1cec39c801d0e7e 0x1602087490006) (w 0x15ec2e389e10b35 0xcc448872e8037 0x6c3ef872b08be 0xfc3a2800b0af6)) (q (w 0xac001873b0002 0x2ba00dc00507ea 0x136c29a871b05a6 0x14001873b007e) (w 0x1d0a00ec0010c6e 0x141fa801d0036 0x11d405a80208037 0x31c40b83130482))) (q (q (w 0x1cbc03b858b0e56 0x17d43a1857b1122 0x107430783f50036 0xfc3a282e30016) (w 0xac001873b0002 0x1ba00dc0050e7a 0x29f4310846d0b92 0x1c6c3a1857b1512)) (q (w 0x17e408481f30a96 0xac00d87470c52 0x2c20e84dd0e7a 0xfc3a284b905c6) (w 0x1cec0008637000a 0xf4388401b8006 0xfc000801b08e2 0x6e00280030e76))))))) (q (q (q (q (q (q (w 0x6c39f80030031 0x1cfc21e800a8033 0xa9c4ca401d8036 0xddc1f380ed001a) (w 0x110c022830f0043 0x1eec1f8800b08a6 0x6439e801b0e7e 0x443a34023800a)) (q (w 0x23cc01040118046 0x4422a8445003a 0x6439e83f10f76 0x2c002801b0e7e) (w 0xa2418a8024800b 0x1474006806705f2 0x124c16d82f701da 0xc3c479837707ce))) (q (q (w 0x115c22a84450e8e 0x143a08003083a 0xa453d400b87ea 0x1c14415401184a6) (w 0x1d0444e80008033 0x4400c82b5000a 0x13343a1838f0e8a 0x24187848d0e0a)) (q (w 0x3c4076800d00ce 0x2c4b383f5000a 0x92004c93f02fa 0x143a082b5113a) (w 0x2aec3a240118e86 0x9943b18747125e 0x148c1f0872f08d2 0xec43a187490022)))) (q (q (q (w 0x242da800d1336 0x26005817d07ea 0x1d1404b86650e8d 0x1d2428e8311001e) (w 0x18432887b50162 0x2400382d501e6 0x1cec0be800b04a6 0xfd400287410006)) (q (w 0x9e41bd805e800f 0x3427d80f30b3a 0x1d2c39082550afe 0xb4c2fa83f5027a) (w 0x1cfc00287451336 0x2631b8003000e 0xa2405683251501 0x174c1cd80bb077a))) (q (q (w 0xcc3cc82710b2e 0xfd4004872f01e2 0x1cec4cd82d30bea 0x9fc3a340098006) (w 0x143a287410012 0xc39d80070e7e 0x1f4a004c00f0002 0xe043108475005a)) (q (w 0x3c3a2857b113a 0x1d0426b82e3079e 0x1400487dd0e86 0x5ec00080070e7e) (w 0x24fc05087ca8013 0x12fc390835d00be 0x1dc39784790e96 0x1d1c2c5845f059a))))) (q (q (q (q (w 0xc3a280010372 0x1cfc1fa80050e82 0x5ec004841d000e 0x144924007801e) (w 0x253400f82e68013 0x25439f836d0e2e 0x5c2b680c10e8e 0x17142e48a3b0d0a)) (q (w 0xa3c27486d709de 0x1ce429680030e76 0x2e00380050e82 0x11d447784230639) (w 0x1cec26f8013005a 0x143a085470006 0x171419e86e0801b 0x3410c84ed0846))) (q (q (w 0x1c5c01b88830a8e 0x14b4147836d05ce 0x1cec39c80050e82 0x1d1c54c873f0006) (w 0x1c00585430a8a 0x27da005c0050e82 0x2c000400d8192 0x460ab82368017)) (q (w 0x1d1c216884f0fe2 0x1ce40028741051e 0x1a72009c0030e76 0x171419e4017837e) (w 0x6627784ed1172 0x172419e88b909d1 0x6410983bd0b8e 0x183c00b80110856)))) (q (q (q (w 0x1d416540119106 0x93427486d50b8a 0x5e21588b90d6a 0xaec2ad84230e11) (w 0xd7c2e282e709d2 0x5e2158017067a 0xb2c074822f0a2d 0x1a4436d86890216)) (q (w 0x11e421189c70cde 0xbc17784bf006e 0x19f432b88b91182 0x30410a818f002e) (w 0x220c1e7800d042e 0xc39d80050e82 0xa3c08e87f10022 0x1ce400580050e82))) (q (q (w 0x4c30780030e76 0x1e00380410e92 0xc3a006c0050fe1 0x199c4248845108e) (w 0x1cfc0c1800b0e8a 0x1c39f83f3000e 0x1fc40078924800f 0xc002800700b6)) (q (w 0xfc006805a800f 0x2e1e780030e76 0xf3c005800900b5 0x206400a400b8006) (w 0xc39d80070e56 0x1ce40638956801b 0x3439f842f007e 0x143a080030e76)))))) (q (q (q (w 0x1cfa006c0070e56 0xc39d809500a2 0x8fc3a3800b0e7a 0x1d1400080050e82) (w 0x3e003872b001a 0x1a343a18aa509a1 0xe6c1cf8a3b0f32 0x90427084e70b8e)) (q (w 0x85c10c87df0476 0x164439780f1018e 0x1cf404a873f085e 0x2411f87470016) (w 0x1cac00687450002 0xa3c39d8293000e 0x143a08003001e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h59 h64 h76 h92 h96 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3981 u20 20) u84 84)
  have u81 := (R (R Z3982 u20 20) u84 84)
  have u26 := (R (R (R Z4017 u20 20) u84 84) u90 90)
  have u27 := (R (R (R Z4018 u20 20) u84 84) u91 91)
  have u33 := (R (R Z4020 u20 20) u84 84)
  have u97 := (R (R Z4021 u20 20) u84 84)
  have u53 := (R (R Z4028 u20 20) u84 84)
  have u117 := (R (R Z4029 u20 20) u84 84)
  have u60 := (R (R (R Z4031 u20 20) u84 84) u124 124)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1753992 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1198,Z2276,(R u57 Z3118 57)⟩,⟨(R Z326 u5 5),(R u96 (R u92 Z1645 92) 96),Z2399,Z3352⟩,⟨(R u92 (R u76 Z607 76) 92),(R u37 Z1873 37),Z2601,Z3769⟩,⟨Z818,Z2047,Z2814,Z818⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2332,Z3193⟩,⟨Z386,Z1750,Z2421,Z3491⟩,⟨Z674,(R u101 Z1932 101),(R u60 Z2649 60),(R (R Z3900 u20 20) u84 84)⟩,⟨(R (R Z959 u17 17) u20 20),(R u57 Z2074 57),(R Z2856 u117 117),(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z116 65),(R u26 Z1517 26),Z2356,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u26 Z469 26),Z1775,(R (R Z2457 u44 44) u176 176),Z3602⟩,⟨Z727,(R u37 Z1972 37),(R (R Z2699 u84 84) u124 124),(R (R Z4026 u20 20) u84 84)⟩,⟨(R u85 Z1104 85),Z2161,Z2910,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u27 Z1570 27),Z2376,Z3304⟩,⟨(R u27 Z529 27),(R Z1814 u97 97),Z2551,Z3665⟩,⟨(R (R Z798 u12 12) u32 32),Z2017,Z2791,(R (R Z798 u12 12) u32 32)⟩,⟨(R u21 Z1143 21),Z2218,(R u121 Z2940 121),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1218,(R u37 Z2287 37),(R u121 Z3138 121)⟩,⟨Z334,Z1712,Z2404,Z3424⟩,⟨(R Z639 u5 5),(R u101 Z1889 101),Z2613,Z3813⟩,⟨(R u96 (R u76 Z822 76) 96),Z2051,Z2826,(R u96 (R u76 Z822 76) 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1455 21),Z2339,Z3204⟩,⟨Z403,Z1755,Z2427,Z3503⟩,⟨Z684,(R u101 Z1937 101),(R u60 Z2655 60),Z3940⟩,⟨(R u85 Z1060 85),(R u121 Z2093 121),Z2862,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1524 u32 32),Z2362,Z3258⟩,⟨(R u26 Z479 26),(R Z1788 u33 33),Z2472,Z3613⟩,⟨Z743,(R u101 Z1986 101),Z2766,(R (R Z4033 u20 20) u84 84)⟩,⟨(R u85 Z1109 85),Z2167,(R u57 Z2926 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1577 u32 32),Z2382,(R Z3311 u124 124)⟩,⟨(R Z534 u12 12),(R (R Z1840 u44 44) u164 164),(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨(R u96 Z806 96),Z2025,Z2795,(R u96 Z806 96)⟩,⟨(R u85 Z1157 85),Z2222,(R u121 Z2945 121),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1228 96),(R u101 Z2310 101),Z3166⟩,⟨Z344,Z1727,Z2412,Z3445⟩,⟨Z647,Z1905,(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨Z902,Z2055,Z2839,Z902⟩⟩,⟨⟨Z88,(R u85 Z1475 85),Z2343,Z3208⟩,⟨(R u1 Z415 1),(R Z1761 u97 97),Z2431,Z3519⟩,⟨Z715,(R u101 Z1941 101),(R u60 Z2664 60),Z3969⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R (R Z2885 u64 64) u184 184),(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R u96 Z1540 96),Z2368,Z3262⟩,⟨Z492,Z1798,Z2485,Z3639⟩,⟨Z773,(R u101 Z1996 101),Z2770,Z4110⟩,⟨Z1128,Z2183,(R u121 Z2932 121),Z1128⟩⟩,⟨⟨Z288,(R u96 Z1588 96),Z2388,Z3321⟩,⟨(R u76 Z545 76),Z1845,Z2588,Z3745⟩,⟨(R u76 Z810 76),Z2030,Z2799,(R u76 Z810 76)⟩,⟨(R u85 Z1167 85),Z2254,(R u121 Z3036 121),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R u101 Z2322 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z353,(R Z1734 u33 33),Z2416,Z3469⟩,⟨(R Z669 u69 69),(R u37 Z1910 37),Z2645,Z3868⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z2061,Z2850,(R (R (R Z930 u81 81) u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,Z2348,Z3225⟩,⟨Z455,Z1771,Z2435,Z3525⟩,⟨Z721,(R u37 Z1961 37),Z2685,(R (R Z4022 u20 20) u84 84)⟩,⟨(R u21 Z1082 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2906,(R u21 Z1082 21)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1553,Z2372,(R u96 Z3294 96)⟩,⟨Z503,Z1808,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3649⟩,⟨Z777,(R u101 Z2000 101),(R Z2776 u53 53),Z4163⟩,⟨(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2936 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 (R u92 Z1633 92) 96),Z2392,Z3326⟩,⟨(R Z564 u91 91),Z1866,Z2592,Z3756⟩,⟨(R u76 Z814 76),Z2043,Z2806,(R u76 Z814 76)⟩,⟨(R u85 Z1171 85),(R u76 Z2262 76),(R u57 Z3106 57),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1203 u20 20) u32 32),(R u37 Z2278 37),(R Z3129 u53 53)⟩,⟨Z331,(R u96 (R u92 Z1650 92) 96),Z2400,Z3384⟩,⟨(R u92 (R u76 Z610 76) 92),(R u37 Z1875 37),Z2604,Z3773⟩,⟨(R u96 Z819 96),Z2048,Z2815,(R u96 Z819 96)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2333,Z3197⟩,⟨Z400,Z1752,Z2424,Z3495⟩,⟨Z678,(R u101 Z1933 101),Z2650,Z3906⟩,⟨Z981,(R u57 Z2076 57),(R Z2858 u117 117),Z981⟩⟩,⟨⟨(R u65 Z117 65),(R u26 Z1518 26),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u26 Z476 26),Z1782,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨Z730,(R u37 Z1974 37),Z2753,(R (R Z4027 u20 20) u84 84)⟩,⟨(R u85 Z1105 85),Z2164,Z2911,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u27 Z1571 27),Z2378,(R u96 Z3305 96)⟩,⟨Z530,Z1818,Z2553,Z3666⟩,⟨(R (R Z800 u12 12) u32 32),Z2019,Z2792,(R (R Z800 u12 12) u32 32)⟩,⟨(R u21 Z1144 21),Z2219,(R u121 Z2941 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1222 96),(R u37 Z2290 37),(R u121 Z3143 121)⟩,⟨Z335,Z1723,Z2406,Z3427⟩,⟨(R Z640 u5 5),(R u101 Z1891 101),(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨(R u96 Z823 96),Z2052,(R Z2829 u53 53),(R u96 Z823 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),Z2340,Z3205⟩,⟨Z404,Z1757,Z2428,Z3505⟩,⟨Z687,(R u101 Z1938 101),(R u60 Z2658 60),(R (R Z3943 u20 20) u84 84)⟩,⟨(R u85 Z1066 85),(R u121 Z2096 121),(R (R Z2880 u64 64) u184 184),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1529 96),Z2365,Z3259⟩,⟨(R Z481 u12 12),(R Z1791 u33 33),Z2482,Z3632⟩,⟨(R Z746 u143 143),(R u101 Z1987 101),Z2767,Z4105⟩,⟨(R u85 Z1110 85),Z2168,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R u85 Z1110 85)⟩⟩,⟨⟨Z247,(R u96 Z1582 96),Z2383,Z3317⟩,⟨(R u76 Z539 76),(R (R Z1842 u44 44) u164 164),(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨Z807,Z2026,Z2796,Z807⟩,⟨(R u85 Z1158 85),Z2250,(R u121 Z2977 121),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u26 Z1305 26),(R u101 Z2311 101),Z3167⟩,⟨(R Z347 u69 69),Z1729,Z2413,Z3446⟩,⟨Z648,(R u37 Z1906 37),Z2641,Z3825⟩,⟨(R u26 Z903 26),Z2058,Z2840,(R u26 Z903 26)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1481 85),Z2345,Z3209⟩,⟨(R (R Z429 u25 25) u137 137),(R Z1763 u97 97),Z2432,Z3521⟩,⟨Z718,Z1958,Z2674,Z3972⟩,⟨(R u21 Z1078 21),Z2117,Z2889,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R u96 Z1541 96),Z2369,Z3263⟩,⟨(R u76 Z496 76),Z1799,Z2486,Z3641⟩,⟨Z774,(R u101 Z1997 101),Z2771,Z4113⟩,⟨Z1129,Z2188,(R u121 Z2933 121),Z1129⟩⟩,⟨⟨Z290,(R u96 Z1589 96),Z2389,Z3322⟩,⟨(R u76 Z547 76),Z1851,Z2589,Z3746⟩,⟨(R u96 Z811 96),Z2031,(R Z2802 u117 117),(R u96 Z811 96)⟩,⟨(R u85 Z1168 85),(R u76 Z2256 76),(R u121 Z3037 121),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2325,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z370,(R Z1735 u33 33),Z2417,Z3471⟩,⟨(R Z670 u69 69),(R u37 Z1911 37),Z2646,Z3872⟩,⟨Z936,Z2064,Z2852,Z936⟩⟩,⟨⟨(R u1 Z103 1),(R u26 Z1506 26),Z2349,Z3226⟩,⟨Z459,Z1772,Z2437,Z3546⟩,⟨Z723,(R u37 Z1969 37),(R (R Z2695 u84 84) u124 124),(R (R Z4023 u20 20) u84 84)⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2907,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u27 Z1565 27),Z2373,Z3298⟩,⟨Z512,Z1809,(R u121 Z2516 121),Z3651⟩,⟨Z781,Z2009,(R Z2777 u53 53),Z4164⟩,⟨(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2937 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 (R u92 Z1637 92) 96),Z2394,Z3327⟩,⟨(R u92 (R u76 Z601 76) 92),Z1868,Z2593,Z3757⟩,⟨(R u96 (R u76 Z815 76) 96),Z2044,Z2811,(R u96 (R u76 Z815 76) 96)⟩,⟨Z1180,(R u76 Z2264 76),(R u57 Z3111 57),Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1216 96),(R u37 Z2281 37),(R u121 Z3132 121)⟩,⟨Z332,(R u96 (R u92 Z1651 92) 96),Z2401,Z3385⟩,⟨(R u92 (R u76 Z611 76) 92),(R u37 Z1879 37),Z2607,Z3774⟩,⟨(R u96 (R u76 Z820 76) 96),Z2049,Z2823,(R u96 (R u76 Z820 76) 96)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2335,Z3198⟩,⟨Z401,Z1753,Z2425,Z3500⟩,⟨Z681,(R u101 Z1934 101),(R u60 Z2652 60),Z3911⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R u57 Z2080 57),Z2859,(R (R (R Z983 u81 81) u84 84) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u26 Z1519 26),Z2359,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z477,Z1785,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩,⟨Z731,(R Z1983 u167 167),Z2764,(R (R Z4030 u20 20) u84 84)⟩,⟨(R u85 Z1106 85),Z2165,(R u57 Z2923 57),(R u85 Z1106 85)⟩⟩,⟨⟨Z180,(R u27 Z1572 27),Z2379,(R u96 Z3306 96)⟩,⟨(R u27 Z531 27),Z1819,Z2557,Z3668⟩,⟨(R u76 Z804 76),Z2022,Z2793,(R u76 Z804 76)⟩,⟨(R Z1154 u151 151),Z2220,(R u121 Z2942 121),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 Z1223 96),(R Z2299 u173 173),(R u121 Z3144 121)⟩,⟨Z336,Z1724,Z2409,Z3428⟩,⟨(R Z642 u5 5),(R u101 Z1895 101),(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨Z883,Z2053,Z2837,Z883⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),Z2341,Z3206⟩,⟨Z405,Z1758,Z2429,Z3506⟩,⟨Z705,(R u101 Z1939 101),Z2659,Z3949⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2100 121),(R (R Z2881 u64 64) u184 184),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1530 96),Z2366,Z3260⟩,⟨(R u76 Z486 76),Z1796,Z2483,Z3635⟩,⟨Z771,(R u101 Z1988 101),Z2768,Z4106⟩,⟨(R u85 Z1111 85),Z2169,(R u121 Z2930 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z284,(R u96 Z1583 96),Z2385,Z3318⟩,⟨(R u76 Z542 76),(R (R Z1843 u44 44) u164 164),(R (R Z2565 u58 58) u178 178),Z3697⟩,⟨(R u76 Z808 76),Z2028,Z2797,(R u76 Z808 76)⟩,⟨(R u85 Z1159 85),Z2251,(R u121 Z2978 121),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3168⟩,⟨(R Z349 u69 69),Z1730,Z2414,Z3447⟩,⟨Z651,(R u37 Z1907 37),Z2642,Z3854⟩,⟨(R (R Z906 u17 17) u20 20),Z2059,Z2841,(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1487 85),Z2346,Z3210⟩,⟨(R u65 Z437 65),Z1765,Z2433,Z3522⟩,⟨Z719,(R u37 Z1959 37),Z2676,Z3974⟩,⟨(R u21 Z1080 21),Z2124,Z2892,(R u21 Z1080 21)⟩⟩,⟨⟨Z148,(R u96 Z1542 96),Z2370,Z3292⟩,⟨(R u76 Z498 76),Z1800,Z2487,Z3644⟩,⟨Z775,(R u101 Z1998 101),Z2773,Z4134⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2934 121),(R u21 Z1130 21)⟩⟩,⟨⟨Z291,Z1595,Z2390,Z3323⟩,⟨Z551,Z1864,Z2590,Z3749⟩,⟨Z812,Z2034,(R Z2803 u117 117),Z812⟩,⟨(R u85 Z1169 85),(R u76 Z2258 76),(R u121 Z3039 121),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u27 Z1358 27),Z2329,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z376 u136 136),(R Z1737 u33 33),Z2418,Z3475⟩,⟨Z671,(R u37 Z1913 37),Z2647,Z3896⟩,⟨(R u27 Z954 27),(R u57 Z2067 57),(R Z2853 u117 117),(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z104 1),(R u26 Z1507 26),Z2353,Z3227⟩,⟨(R u26 Z465 26),Z1773,Z2444,Z3551⟩,⟨Z724,(R u37 Z1970 37),(R (R Z2697 u84 84) u124 124),(R (R Z4024 u20 20) u84 84)⟩,⟨(R u21 Z1084 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2908,(R u21 Z1084 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u27 Z1566 27),Z2374,(R u96 Z3299 96)⟩,⟨(R u27 Z524 27),Z1811,Z2541,Z3661⟩,⟨Z786,Z2011,(R Z2778 u53 53),Z4167⟩,⟨(R u21 Z1141 21),Z2201,(R u121 Z2938 121),(R u21 Z1141 21)⟩⟩,⟨⟨Z300,(R u96 (R u92 Z1639 92) 96),Z2395,Z3328⟩,⟨(R u92 (R u76 Z603 76) 92),Z1869,Z2594,Z3765⟩,⟨(R u76 Z816 76),Z2045,Z2812,(R u76 Z816 76)⟩,⟨Z1182,(R u76 Z2267 76),(R u57 Z3112 57),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1217 96),(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨Z333,(R u96 Z1656 96),Z2402,Z3412⟩,⟨(R u76 Z613 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2610,Z3810⟩,⟨(R u76 Z821 76),Z2050,Z2824,(R u76 Z821 76)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1449 21),Z2336,Z3199⟩,⟨Z402,Z1754,Z2426,Z3501⟩,⟨Z683,(R u101 Z1936 101),Z2653,Z3914⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2086 u33 33),Z2860,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z125 65),Z1520,Z2361,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u26 Z478 26),(R Z1787 u33 33),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3610⟩,⟨Z734,(R u101 Z1985 101),Z2765,(R (R Z4032 u20 20) u84 84)⟩,⟨(R u85 Z1107 85),Z2166,(R u57 Z2924 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1573,Z2381,(R u96 Z3310 96)⟩,⟨(R u27 Z532 27),(R (R Z1839 u44 44) u164 164),Z2560,Z3670⟩,⟨Z805,Z2023,Z2794,Z805⟩,⟨(R u85 Z1156 85),Z2221,(R u121 Z2943 121),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,Z1224,(R u101 Z2304 101),Z3158⟩,⟨Z343,Z1726,Z2411,Z3430⟩,⟨Z645,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨(R u26 Z901 26),Z2054,Z2838,(R u26 Z901 26)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1470 u25 25) u157 157),Z2342,Z3207⟩,⟨(R u1 Z411 1),(R Z1760 u97 97),Z2430,Z3517⟩,⟨Z707,(R u101 Z1940 101),(R u60 Z2661 60),(R (R Z3963 u20 20) u84 84)⟩,⟨Z1076,(R u121 Z2102 121),(R (R Z2884 u64 64) u184 184),Z1076⟩⟩,⟨⟨(R u65 Z130 65),Z1536,Z2367,Z3261⟩,⟨(R u76 Z489 76),Z1797,Z2484,Z3637⟩,⟨Z772,(R u101 Z1995 101),Z2769,Z4107⟩,⟨(R u85 Z1112 85),Z2170,(R u121 Z2931 121),(R u85 Z1112 85)⟩⟩,⟨⟨Z287,(R u96 Z1587 96),Z2387,Z3319⟩,⟨(R u76 Z543 76),(R (R Z1844 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3742⟩,⟨(R u96 (R u76 Z809 76) 96),Z2029,Z2798,(R u96 (R u76 Z809 76) 96)⟩,⟨(R u85 Z1166 85),(R u76 Z2253 76),(R u121 Z2980 121),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3178⟩,⟨(R Z352 u69 69),Z1732,Z2415,Z3449⟩,⟨Z660,(R u37 Z1908 37),Z2644,Z3866⟩,⟨Z928,Z2060,Z2842,Z928⟩⟩,⟨⟨(R u1 Z92 1),Z1496,Z2347,Z3211⟩,⟨(R u65 Z443 65),Z1770,Z2434,Z3524⟩,⟨Z720,(R u37 Z1960 37),Z2679,Z3977⟩,⟨(R u21 Z1081 21),Z2135,Z2893,(R u21 Z1081 21)⟩⟩,⟨⟨Z154,Z1546,Z2371,Z3293⟩,⟨(R u76 Z500 76),Z1801,(R u57 Z2490 57),Z3645⟩,⟨Z776,(R u101 Z1999 101),(R Z2774 u53 53),Z4153⟩,⟨(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2935 121),(R u21 Z1131 21)⟩⟩,⟨⟨Z293,Z1599,Z2391,Z3325⟩,⟨Z556,Z1865,Z2591,Z3752⟩,⟨(R u96 Z813 96),Z2042,(R Z2804 u117 117),(R u96 Z813 96)⟩,⟨(R u85 Z1170 85),Z2260,Z3105,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2330,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z377 u136 136),Z1749,Z2420,Z3488⟩,⟨Z672,(R u37 Z1914 37),Z2648,Z3897⟩,⟨(R u27 Z956 27),(R u57 Z2070 57),(R Z2855 u117 117),(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z115 65),Z1510,Z2354,Z3231⟩,⟨Z466,Z1774,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨Z725,(R u37 Z1971 37),(R (R Z2698 u84 84) u124 124),(R (R Z4025 u20 20) u84 84)⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2909,(R u21 Z1085 21)⟩⟩,⟨⟨Z174,Z1569,Z2375,(R u96 Z3300 96)⟩,⟨(R u27 Z528 27),(R Z1813 u97 97),Z2548,Z3663⟩,⟨Z792,Z2016,Z2790,Z792⟩,⟨(R u21 Z1142 21),Z2217,(R u121 Z2939 121),(R u21 Z1142 21)⟩⟩,⟨⟨Z320,(R u96 (R u92 Z1643 92) 96),Z2398,Z3351⟩,⟨(R u92 (R u76 Z605 76) 92),Z1870,Z2600,Z3767⟩,⟨(R u96 Z817 96),Z2046,Z2813,(R u96 Z817 96)⟩,⟨Z1192,(R Z2270 u124 124),(R u57 Z3117 57),Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
