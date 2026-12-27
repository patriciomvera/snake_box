import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 30239321546759) (lf 15772057652) (lf 30239321546759) (lf 30239321546759)) (lf 8412670172895966150788) (lf 123709958095056)) (node (node (lf 110512261111941) (lf 3227975) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611185293) (lf 15033262176) (lf 11611185293) (lf 11611185293)) (lf 6241787981) (lf 128108608659657)) (node (node (lf 46732801122309) (lf 3342703) (lf 46732801122309) (lf 46732801122309)) (lf 99517816152213) (lf 8043744303020015894674) (lf 1007715)) (node (node (lf 85837127663781805736280084) (lf 109961766567966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980091053) (lf 1810525) (lf 68727731888189))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118210990497927) (lf 107598678058756990325784612)) (node (node (lf 918828892453707908) (lf 3342673) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91277957943850287122137102) (lf 1925232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1695823) (lf 909419)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 105015642742935) (lf 990909030104334484) (lf 1728691)) (node (node (lf 86440483642843358226989070) (lf 1335363) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1564855) (lf 121510733455517) (lf 1126035162746568894))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 1597552) (lf 128104984289417) (lf 128104984289417)) (lf 99135754527523827993837576) (lf 108203214782563297027211302)) (node (node (lf 82209907429028706310520840) (lf 3178845) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62125695672361) (lf 16040714383) (lf 110016824881924623630434348)) (node (node (lf 118209782145171) (lf 109960827043856) (lf 118209782145171) (lf 118209782145171)) (lf 8254906427) (lf 122609976533143) (lf 7986798679)) (node (node (lf 303139) (lf 1925283) (lf 303139) (lf 303139)) (lf 1540272) (lf 9298167940976408625308) (lf 3391749))) (node (node (node (lf 13355901063) (lf 3244349) (lf 13355901063) (lf 13355901063)) (node (lf 1925295) (lf 125358553464916) (lf 1925295) (lf 1925295)) (lf 745551) (lf 62129454243913)) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 92484965266054652776169490) (lf 941365585509941392) (lf 1076488969238724782)) (node (node (lf 10404369013426501148690) (lf 117658213859356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570810925) (lf 66526963769417) (lf 2040054)) (node (node (lf 88255274378863047984037892) (lf 126455112319016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042086981) (lf 15101321375) (lf 3522835)))) (node (node (node (node (lf 155655) (lf 3178785) (lf 155655) (lf 155655)) (node (lf 56628540137479) (lf 12214362166) (lf 56628540137479) (lf 56628540137479)) (lf 56630687899719) (lf 15101296848)) (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 138553498501216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7315628109) (lf 128108608430249)) (node (node (lf 14295408787) (lf 3506545) (lf 14295408787) (lf 14295408787)) (lf 99517749035156) (lf 102762974726248130400632900) (lf 811059)) (node (node (lf 121506572230805) (lf 10604077086) (lf 121506572230805) (lf 121506572230805)) (lf 139100905971869) (lf 53332555767885) (lf 139105067180221))) (node (node (node (lf 4630618117) (lf 3424553) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 14228676692) (lf 22542605918217) (lf 22542605918217)) (lf 127008023044231) (lf 130307497435301)) (node (node (lf 25840603750407) (lf 3473749) (lf 25840603750407) (lf 25840603750407)) (node (lf 16040468655) (lf 16913358972) (lf 16040468655) (lf 16040468655)) (lf 7449731143) (lf 1958123)) (node (node (lf 47832447049751) (lf 3342715) (lf 47832447049751) (lf 47832447049751)) (lf 1107986125593821334) (lf 48934106587207) (lf 8121131093)) (node (node (lf 122608365592731) (lf 14227767331) (lf 122608365592731) (lf 122608365592731)) (lf 105015911309471) (lf 123709890928797) (lf 8121098337))) (node (node (node (lf 1543577607) (lf 3375413) (lf 1543577607) (lf 1543577607)) (node (lf 1044931881915957384) (lf 16913031292) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 128107132035271) (lf 9076870068535266394310)) (node (node (lf 97316511015049) (lf 3277151) (lf 97316511015049) (lf 97316511015049)) (lf 11879702673) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 10134659209) (lf 136349106503696) (lf 10134659209) (lf 10134659209)) (lf 12819341499) (lf 1108003719927611542) (lf 16712130791)) (node (node (lf 1351843) (lf 16644333688) (lf 1351843) (lf 1351843)) (lf 680003) (lf 53332690001951) (lf 3547567))) (node (node (node (lf 40133315338245) (lf 3244351) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288703013) (lf 14227996756) (lf 3288703013) (lf 3288703013)) (lf 1695949) (lf 57731273269289)) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 5839167571) (lf 7584210993)) (node (node (lf 837756402579759250) (lf 10469859356) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658900734477227884572) (lf 8255152219) (lf 8389615707)) (node (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 117111747322053) (lf 122609976598687) (lf 3293461)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 117659958689846) (lf 96218610196615) (lf 96218610196615)) (lf 56630151012359) (lf 15504023779)) (node (node (lf 24740957888517) (lf 3162443) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288719375) (lf 136354743648356) (lf 3288719375) (lf 3288719375)) (lf 14027432077) (lf 136904835670185)) (node (node (lf 14295474325) (lf 3539315) (lf 14295474325) (lf 14295474325)) (lf 30239992635415) (lf 102762974726246480931749908) (lf 2023651)) (node (node (lf 990895282651873428) (lf 138549069316126) (lf 990895282651873428) (lf 990895282651873428)) (lf 34638576148511) (lf 68725718556749) (lf 139104060407996))) (node (node (node (lf 78582687194285503361908741) (lf 3195179) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 89464347790445215167578120) (lf 15033983072) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1646665) (lf 1062975421309026468)) (node (node (lf 113811198713999) (lf 3408215) (lf 113811198713999) (lf 113811198713999)) (lf 12819226767) (lf 100949364644900102929432590) (lf 68727060930661)) (node (node (lf 12282159251) (lf 3441021) (lf 12282159251) (lf 12282159251)) (lf 66524279136309) (lf 103367511432038939215151174) (lf 8389566517)) (node (node (lf 999903581552459918) (lf 15033172003) (lf 999903581552459918) (lf 999903581552459918)) (lf 12819292319) (lf 139103053717709) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 483375) (lf 125357748158536) (lf 483375) (lf 483375)) (lf 1044949476249747652) (lf 9076870068535266164902)) (node (node (lf 936845489248256136) (lf 3408225) (lf 936845489248256136) (lf 936845489248256136)) (lf 797232803100295312) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 10067542152) (lf 10940022812) (lf 10067542152) (lf 10067542152)) (lf 12819325083) (lf 48934106603593) (lf 2023639)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 123710025195735) (lf 3211535))) (node (node (node (lf 9731907719) (lf 3547567) (lf 9731907719) (lf 9731907719)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 1695939) (lf 66527500738633)) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 29140480991253) (lf 5839151123) (lf 111225344864161882050265136)) (node (node (lf 981886983952621714) (lf 138548935098396) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980091067) (lf 104576584825608357357961242) (lf 2072827)) (node (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (lf 117111478853765) (lf 1843297) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 12214689846) (lf 127004935774343) (lf 127004935774343)) (lf 118211393167559) (lf 55531981545509)) (node (node (lf 112709673787525) (lf 3293515) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 15435956326) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 117108525670533) (lf 3449251) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730989123407855638) (lf 121510330671253) (lf 2056403)) (node (node (lf 52229017165847) (lf 12080930868) (lf 52229017165847) (lf 52229017165847)) (lf 12819325087) (lf 123709890978005) (lf 137455464202430))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 15436636262) (lf 92919941079177) (lf 92919941079177)) (lf 40136939708425) (lf 108203214782563847118798918)) (node (node (lf 927837191354310790) (lf 3178841) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 14027448463) (lf 68727060930605)) (node (node (lf 14429708439) (lf 85771570872336) (lf 14429708439) (lf 14429708439)) (lf 4228358203) (lf 103367511432038939215052822) (lf 2023543)) (node (node (lf 53328528793617) (lf 15435874339) (lf 53328528793617) (lf 53328528793617)) (lf 12752224432) (lf 8265136760400524181660) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 1433773) (lf 136352864600136) (lf 1433773) (lf 1433773)) (lf 1044949476249731208) (lf 66527500755045)) (node (node (lf 3422724115) (lf 3162467) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 123709085556937) (lf 16040911055)) (node (node (lf 32437673631771) (lf 10469531676) (lf 32437673631771) (lf 32437673631771)) (lf 33539064504349) (lf 66526426882121) (lf 16577650871)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 55530505183301) (lf 15101321431) (lf 3522833))) (node (node (node (lf 9731907717) (lf 3293509) (lf 9731907717) (lf 9731907717)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 1925339) (lf 66528037642281)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (lf 93091568025198314593337364) (lf 14295916691) (lf 958515)) (node (node (lf 33537319477269) (lf 98966650126366) (lf 33537319477269) (lf 33537319477269)) (lf 12685058221) (lf 14967070875) (lf 2056379)) (node (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840311429) (lf 6510321697) (lf 3375389))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 12080513076) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 15101313244)) (node (node (lf 11342585993) (lf 3260743) (lf 11342585993) (lf 11342585993)) (node (lf 15906218149) (lf 15772418144) (lf 15906218149) (lf 15906218149)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 10182836931262867980292) (lf 3408241) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996881045) (lf 1744981) (lf 1007699)) (node (node (lf 85837127663781805736280076) (lf 116558836432926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16980091037) (lf 53332555817045) (lf 8389369917))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 13422362691) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127007083520135) (lf 107598678076773038304034852)) (node (node (lf 17043571204103) (lf 3375445) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702695) (lf 16643981419) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 876643)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 120960574849172) (lf 1126035161941164210)) (node (node (lf 86441664369572614550798358) (lf 1597603) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819226783) (lf 139103053766813) (lf 8389599345))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 16643981379) (lf 792726454291169416) (lf 792726454291169416)) (lf 99135754527527676485877768) (lf 131407277777063)) (node (node (lf 82209907429036952849072140) (lf 3277149) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695639569) (lf 1712209) (lf 110016824868412175078228012)) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (lf 3959840795) (lf 1108007568553951430) (lf 7986798647)) (node (node (lf 319523) (lf 917539) (lf 319523) (lf 319523)) (lf 1597507) (lf 1826911) (lf 3416479))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (node (lf 1532067) (lf 126458065109076) (lf 1532067) (lf 1532067)) (lf 745539) (lf 62129454243881)) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 1008921229322158224) (lf 7584211053)) (node (node (lf 102815008792731) (lf 123155772080156) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 12691792317210438565960) (lf 16712122600)) (node (node (lf 88255274414894044026257412) (lf 11275165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042021381) (lf 14967070935) (lf 3178773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 13087719478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47833655336967) (lf 1859683)) (node (node (lf 15944059559941) (lf 3457353) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 126459138850916) (lf 1433647) (lf 1433647)) (lf 14027432133) (lf 136904835899593)) (node (node (lf 117110136283283) (lf 3539313) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 102762089264516544363790356) (lf 679987)) (node (node (lf 121506572181645) (lf 15771877406) (lf 121506572181645) (lf 121506572181645)) (lf 139100905906333) (lf 68725987057749) (lf 139105000063196))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 14362001475) (lf 26940786647049) (lf 26940786647049)) (lf 7896134315035445444742) (lf 1062977070778040516)) (node (node (lf 9961593105864873598982) (lf 3490133) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12819226791) (lf 16643981424) (lf 12819226791) (lf 12819226791)) (lf 5302181903) (lf 1925347)) (node (node (lf 47832446984199) (lf 3375485) (lf 47832446984199) (lf 47832446984199)) (lf 1107989974220062870) (lf 52232775721031) (lf 8121131061)) (node (node (lf 855771350710796430) (lf 14228414548) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819325111) (lf 139103322218701) (lf 211114554949728))) (node (node (node (lf 4764803079) (lf 3391797) (lf 4764803079) (lf 4764803079)) (node (lf 1044931881915941000) (lf 116561655005256) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 114912455614601) (lf 9076870068535266394278)) (node (node (lf 792713258540826760) (lf 3318163) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686313) (lf 62127843385361) (lf 1067481769849749676)) (node (node (lf 10067542152) (lf 138548129792016) (lf 10067542152) (lf 10067542152)) (lf 12685107379) (lf 1108007568553853078) (lf 16712130775)) (node (node (lf 1368227) (lf 16912449571) (lf 1368227) (lf 1368227)) (lf 811075) (lf 52232909938719) (lf 3383707))) (node (node (node (lf 40134925950981) (lf 3277119) (lf 40134925950981) (lf 40134925950981)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 1679555) (lf 66528037642341)) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 6107603027) (lf 7584194665)) (node (node (lf 981871590655615122) (lf 15771861020) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658900734476825231388) (lf 6376087635) (lf 8389615675)) (node (node (lf 99517145063557) (lf 138549740404776) (lf 99517145063557) (lf 99517145063557)) (lf 125907840344261) (lf 14967038111) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 123157516910646) (lf 127005338443943) (lf 127005338443943)) (lf 56630687883271) (lf 8634112179769926238370)) (node (node (lf 42333143932933) (lf 3195211) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 14832738501) (lf 1117020816129425608)) (node (node (lf 12147925125) (lf 3252619) (lf 12147925125) (lf 12147925125)) (lf 34638307581975) (lf 102762974726248130400518164) (lf 2023635)) (node (node (lf 990895282651873420) (lf 11274616867) (lf 990895282651873420) (lf 990895282651873420)) (lf 34638307647519) (lf 51132995575837) (lf 16846282943))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 15301640259) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 96217938911367) (lf 3473751) (lf 96217938911367) (lf 96217938911367)) (lf 16040583343) (lf 14027448519) (lf 62129722662989)) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (lf 66524279136297) (lf 103366625961301253300994070) (lf 7852564565)) (node (node (lf 999903581552427150) (lf 15033720928) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819226783) (lf 121510330736797) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 483363) (lf 126457259802696) (lf 483363) (lf 483363)) (lf 936859236700815496) (lf 9076870067985174806694)) (node (node (lf 936845489248239752) (lf 3490145) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 1228936) (lf 92369446043676) (lf 1228936) (lf 1228936)) (lf 16845889723) (lf 66526426882133) (lf 2023607)) (node (node (lf 29140078370853) (lf 11274838056) (lf 29140078370853) (lf 29140078370853)) (lf 1859779) (lf 15101321435) (lf 3244303))) (node (node (node (lf 11342520455) (lf 3178821) (lf 11342520455) (lf 11342520455)) (node (lf 4094009357) (lf 126458199326806) (lf 4094009357) (lf 4094009357)) (lf 1794255) (lf 66527500738601)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 6107586579) (lf 1007733)) (node (node (lf 1286173) (lf 10603487262) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 14967087323) (lf 16980599003)) (node (node (lf 125906229436549) (lf 109963242962996) (lf 125906229436549) (lf 125906229436549)) (lf 125907571875973) (lf 6510338141) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 15772074038) (lf 127005875364007) (lf 127005875364007)) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243471) (lf 136354877866086) (lf 4228243471) (lf 4228243471)) (lf 14832738445) (lf 1117020816129196200)) (node (node (lf 117110136283269) (lf 3473785) (lf 117110136283269) (lf 117110136283269)) (lf 93696104703966975552176150) (lf 120960574963908) (lf 2056371)) (node (node (lf 34636696870935) (lf 12214255651) (lf 34636696870935) (lf 34636696870935)) (lf 1564859) (lf 139103322218715) (lf 137455464071358))) (node (node (node (lf 11074117765) (lf 3522863) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 1925187) (lf 97318121808009) (lf 97318121808009)) (lf 57729259986953) (lf 108203214782563847118798886)) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 14966972615) (lf 68726792429645)) (node (node (lf 12282159239) (lf 86871082516496) (lf 12282159239) (lf 12282159239)) (lf 4094124083) (lf 103367511432038389123694614) (lf 8121147495)) (node (node (lf 53328528777233) (lf 15436374118) (lf 53328528777233) (lf 53328528777233)) (lf 1556668) (lf 9298167940976811344028) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 1532077) (lf 138551887888456) (lf 1532077) (lf 1532077)) (lf 647245) (lf 57731273498697)) (node (node (lf 1812127763) (lf 3195235) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 114912724066449) (lf 16040911023)) (node (node (lf 50029859676187) (lf 13087506460) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860085) (lf 53332287332425) (lf 2039929)) (node (node (lf 55528088969221) (lf 117659019165736) (lf 55528088969221) (lf 55528088969221)) (lf 55531042054213) (lf 123710025162911) (lf 3358995))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686285) (lf 138552827412566) (lf 11879686285) (lf 11879686285)) (lf 1053962173398220994) (lf 62129453998121)) (node (node (lf 29139004465157) (lf 3342701) (lf 29139004465157) (lf 29139004465157)) (lf 93091568007182266614972436) (lf 14698602707) (lf 1007735)) (node (node (lf 51131384602653) (lf 100066161770526) (lf 51131384602653) (lf 51131384602653)) (lf 12685058205) (lf 14698569883) (lf 2072701)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 125908377182341) (lf 6510288929) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 286725) (lf 286725)) (node (lf 56627600613383) (lf 136351522422836) (lf 56627600613383) (lf 56627600613383)) (lf 47834058006599) (lf 123709958095056)) (node (node (lf 13490069641) (lf 3342663) (lf 13490069641) (lf 13490069641)) (node (lf 15906349229) (lf 15033303136) (lf 15906349229) (lf 15906349229)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 10537312403) (lf 3457393) (lf 10537312403) (lf 10537312403)) (lf 103366241173668) (lf 48933972369477) (lf 1007667)) (node (node (lf 85837127663781805736230924) (lf 117658348077086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996946589) (lf 68725718605909) (lf 68726792364093))) (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 13423370312) (lf 1384489) (lf 1384489)) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 25840603766799) (lf 3391829) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819243183) (lf 16644923512) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 1007723)) (node (node (lf 30238650327047) (lf 3277179) (lf 30238650327047) (lf 30238650327047)) (lf 1107989974220161190) (lf 1761367) (lf 8389599349)) (node (node (lf 86441664369572614550798350) (lf 13422362659) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1564847) (lf 123709890928845) (lf 8389599329))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 16644595832) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 99135754527527676485861384) (lf 128108608413863)) (node (node (lf 82209907429036952849072136) (lf 3342685) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11216124826914795126800) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 118208171532423) (lf 123154966773776) (lf 118208171532423) (lf 118208171532423)) (lf 8254873627) (lf 999917328870719638) (lf 7986667575)) (node (node (lf 417827) (lf 1335408) (lf 417827) (lf 417827)) (lf 565315) (lf 53332690034775) (lf 3482023))) (node (node (node (lf 1122313) (lf 3326269) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430754) (lf 14227955796) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 876635) (lf 66527500755017)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 1008921229187940496) (lf 62129856946225)) (node (node (lf 120407194837147) (lf 125354795368476) (lf 120407194837147) (lf 120407194837147)) (lf 68723570745373) (lf 1794139) (lf 2040040)) (node (node (lf 99517413531813) (lf 15771959336) (lf 99517413531813) (lf 99517413531813)) (lf 97926090784102505085681668) (lf 14967070879) (lf 3227925)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 109963377180726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56629748359175) (lf 6913040483)) (node (node (lf 24740957921293) (lf 3490121) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 15301697636) (lf 3288719399) (lf 3288719399)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 10537312389) (lf 3359091) (lf 10537312389) (lf 10537312389)) (lf 103366241058964) (lf 102762974726248130400632852) (lf 111830139851395718072385586)) (node (node (lf 846763051944411276) (lf 10604118046) (lf 846763051944411276) (lf 846763051944411276)) (lf 9298010295745849426076) (lf 53332555767837) (lf 139105000063164))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 89462576903014139050622984) (lf 14362894422) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8486430125394151096454) (lf 1062977070778040484)) (node (node (lf 113809185431687) (lf 3539285) (lf 113809185431687) (lf 113809185431687)) (node (lf 11745419407) (lf 16912449648) (lf 11745419407) (lf 11745419407)) (lf 7449862223) (lf 2056427)) (node (node (lf 10256632915856606773254) (lf 3391869) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 9076653868811560468630) (lf 48934106488855) (lf 8389566565)) (node (node (lf 999886538786652302) (lf 14362001443) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819325087) (lf 123709890863261) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3473717) (lf 2617434119) (lf 2617434119)) (node (lf 385069) (lf 117661166649416) (lf 385069) (lf 385069)) (lf 128106595147913) (lf 8781695141208057757862)) (node (node (lf 936828446616682632) (lf 3342687) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879686289) (lf 62128917192721) (lf 1135037413930401964)) (node (node (lf 10067542152) (lf 86871887822876) (lf 10067542152) (lf 10067542152)) (lf 12685107355) (lf 9076798001593970114710) (lf 16712130743)) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (lf 1614019) (lf 52232641437727) (lf 3178761))) (node (node (node (lf 40134926016521) (lf 3326271) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 1794253) (lf 62129454227529)) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 5704933395) (lf 7584194641)) (node (node (lf 981886983952629915) (lf 10469900316) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107381) (lf 8255168603) (lf 8255135803)) (node (node (lf 125906229469349) (lf 100067638165556) (lf 125906229469349) (lf 125906229469349)) (lf 112713432342661) (lf 14966972575) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 125356540198966) (lf 100616656707719) (lf 100616656707719)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 9887797121271134789636) (lf 3244363) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4228243495) (lf 15435915366) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 1117020816129425576)) (node (node (lf 14295408773) (lf 3375481) (lf 14295408773) (lf 14295408773)) (lf 93694038668630720082395158) (lf 121510330785941) (lf 2023603)) (node (node (lf 990895282651824268) (lf 11275624488) (lf 990895282651824268) (lf 990895282651824268)) (lf 1432179320012783646) (lf 68725718556701) (lf 16040845503))) (node (node (node (lf 11074084997) (lf 3260715) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 15302418532) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 48933166964805) (lf 1892455)) (node (node (lf 113810124955783) (lf 3490135) (lf 113810124955783) (lf 113810124955783)) (lf 16040452239) (lf 14966989007) (lf 62129722662957)) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (lf 66524279119913) (lf 103367511432038939215151126) (lf 7852564533)) (node (node (lf 18144022470673) (lf 15301640227) (lf 18144022470673) (lf 18144022470673)) (lf 12819341489) (lf 139103053717661) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 876603) (lf 15772221512) (lf 876603) (lf 876603)) (lf 1044945627757707400) (lf 1908841)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 123709085573321) (lf 13503521126143666798638)) (node (node (lf 1212552) (lf 98966515908636) (lf 1212552) (lf 1212552)) (lf 9224227824150620029082) (lf 53332287348809) (lf 16577781975)) (node (node (lf 55528357437477) (lf 13087604776) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 123710025195679) (lf 3440913))) (node (node (node (lf 13490004103) (lf 3227973) (lf 13490004103) (lf 13490004103)) (node (lf 7315365933) (lf 15772336214) (lf 7315365933) (lf 7315365933)) (lf 1925327) (lf 57731139051561)) (node (node (lf 29139004465171) (lf 3539303) (lf 29139004465171) (lf 29139004465171)) (lf 93089501971846011145191444) (lf 14430150867) (lf 958563)) (node (node (lf 33537051025429) (lf 10940039198) (lf 33537051025429) (lf 33537051025429)) (lf 139100906021045) (lf 16846135515) (lf 16980598971)) (node (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 6510338137) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 12214730806) (lf 127005875298439) (lf 127005875298439)) (lf 113812943986823) (lf 107598678076773038304280644)) (node (node (lf 112710479093893) (lf 3490127) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 138553901154406) (lf 7449600047) (lf 7449600047)) (lf 15906480269) (lf 1117020815994978472)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730989123407757334) (lf 120960574963860) (lf 1859795)) (node (node (lf 52231030431771) (lf 12215148598) (lf 52231030431771) (lf 52231030431771)) (lf 12819292335) (lf 123709890977949) (lf 137454927200446))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 1925315) (lf 128104984289445) (lf 128104984289445)) (lf 99135754527527676485877828) (lf 108203214755541699262988326)) (node (node (lf 26940249612297) (lf 3391835) (lf 26940249612297) (lf 26940249612297)) (lf 62125695688745) (lf 16040714439) (lf 68726792429613)) (node (node (lf 14429642887) (lf 10939924496) (lf 14429642887) (lf 14429642887)) (lf 8254890043) (lf 122609976631495) (lf 8121147479)) (node (node (lf 1297089471455674396) (lf 1925155) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12752224432) (lf 9298167940976811278492) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 1433763) (lf 117661971955796) (lf 1433763) (lf 1433763)) (lf 745549) (lf 57731273498665)) (node (node (lf 3422740499) (lf 3228003) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 123709085556881) (lf 131407143362735)) (node (node (lf 10404368998033204142098) (lf 109961632350236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860061) (lf 66526963769429) (lf 113643491687329514818043960)) (node (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (lf 46734143692805) (lf 15101321423) (lf 3473683))) (node (node (node (lf 11342520453) (lf 3162439) (lf 11342520453) (lf 11342520453)) (node (lf 15906250925) (lf 125359358771296) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 66527500509225)) (node (node (lf 46731190509573) (lf 3211631) (lf 46731190509573) (lf 46731190509573)) (lf 93091568025196665124454420) (lf 14430134419) (lf 974931)) (node (node (lf 33537050976269) (lf 10603749406) (lf 33537050976269) (lf 33537050976269)) (lf 16980091061) (lf 16846119067) (lf 8389615709)) (node (node (lf 30239724216359) (lf 126455917625396) (lf 30239724216359) (lf 30239724216359)) (lf 7822338331541218279556) (lf 106389051217826615441096736) (lf 3440925))))) (node (node (node (node (node (lf 548869) (lf 3522847) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 138550545711156) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 15101313232)) (node (node (lf 13490266249) (lf 3375433) (lf 13490266249) (lf 13490266249)) (node (lf 15906218125) (lf 136354475212896) (lf 15906218125) (lf 15906218125)) (lf 5167947789) (lf 136904835915945)) (node (node (lf 12147925139) (lf 3482023) (lf 12147925139) (lf 12147925139)) (lf 103366241173652) (lf 51132995510293) (lf 811091)) (node (node (lf 103914386186389) (lf 123155906297886) (lf 103914386186389) (lf 103914386186389)) (lf 139100905971885) (lf 51133398294557) (lf 114852565098911132447113276))) (node (node (node (lf 1409392645) (lf 3408169) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 14227767363) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151111) (lf 128108474179749)) (node (node (lf 43432789811215) (lf 3424597) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702671) (lf 16912449643) (lf 11879702671) (lf 11879702671)) (lf 6375989319) (lf 1941739)) (node (node (lf 47830836371463) (lf 3309947) (lf 47830836371463) (lf 47830836371463)) (lf 1107989974220161174) (lf 52232775721043) (lf 8121131109)) (node (node (lf 86441664369572614550765582) (lf 13423108168) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1564831) (lf 139103322218709) (lf 8389533793))) (node (node (node (lf 1105927) (lf 3309875) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 16912449603) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 82209907429036952849055752) (lf 3211615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702697) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 9664593936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124558541550665754) (lf 1108007568553951382) (lf 2040055)) (node (node (lf 811043) (lf 16643981347) (lf 811043) (lf 811043)) (lf 581699) (lf 53332690001999) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 3211583) (lf 40134925950983) (lf 40134925950983)) (node (lf 1417261) (lf 15772319828) (lf 1417261) (lf 1417261)) (lf 12175328519692063703106) (lf 66527500754985)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 1728595) (lf 7584211025)) (node (node (lf 120407060603027) (lf 126454307012636) (lf 120407060603027) (lf 120407060603027)) (lf 11658900734477227950124) (lf 6376104027) (lf 2056315)) (node (node (lf 95119098552453) (lf 11275206696) (lf 95119098552453) (lf 95119098552453)) (lf 97926681079912863791333380) (lf 14967038159) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 42333143965709) (lf 3539273) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259887) (lf 15301738596) (lf 4228259887) (lf 4228259887)) (lf 15906513101) (lf 128108474212521)) (node (node (lf 12147990677) (lf 3391859) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 102762974708232082422267924) (lf 2056439)) (node (node (lf 990878240020267148) (lf 136350046027806) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 68725987057693) (lf 139104999932092))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 15033172035) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 96217938927759) (lf 3359063) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 6375989263) (lf 1941613)) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (lf 31339772813353) (lf 52232641372183) (lf 8389566549)) (node (node (lf 999903581552459926) (lf 14362632278) (lf 999903581552459926) (lf 999903581552459926)) (lf 12819292335) (lf 139103322218653) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3506485) (lf 4764917767) (lf 4764917767)) (node (lf 483373) (lf 123158724870216) (lf 483373) (lf 483373)) (lf 128107132035269) (lf 9076843046387410583718)) (node (node (lf 936845489248256140) (lf 3375457) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879653521) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 1228948) (lf 10469269532) (lf 1228948) (lf 1228948)) (lf 16845873339) (lf 53332287348821) (lf 2023655)) (node (node (lf 1859747) (lf 98967321215016) (lf 1859747) (lf 1859747)) (lf 1630403) (lf 12913153249393756454942) (lf 3178765))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094009381) (lf 123159664394326) (lf 4094009381) (lf 4094009381)) (lf 1925325) (lf 62129454227497)) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 6107619411) (lf 7584194609)) (node (node (lf 981886983818403986) (lf 136349911810076) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107357) (lf 8255135771) (lf 13946297033705294348346)) (node (node (lf 125905424130181) (lf 12080144436) (lf 125905424130181) (lf 125905424130181)) (lf 125908377215173) (lf 8265145767599913156766) (lf 3293463)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154436111) (lf 15772467302) (lf 3154436111) (lf 3154436111)) (lf 13758931085) (lf 1049465172316979368)) (node (node (lf 14295670933) (lf 3408249) (lf 14295670933) (lf 14295670933)) (lf 93696104730989123407855654) (lf 117112149942421) (lf 2056419)) (node (node (lf 1302559) (lf 12080021539) (lf 1302559) (lf 1302559)) (lf 12819325111) (lf 105181121531399715726917660) (lf 137455464202462))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 15435874371) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 57729259987013) (lf 61029808136231)) (node (node (lf 927837190414786694) (lf 3539287) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 16040730831) (lf 68727060930637)) (node (node (lf 12282224791) (lf 3342721) (lf 12282224791) (lf 12282224791)) (lf 1531963) (lf 103367511405016791359471638) (lf 7852433461)) (node (node (lf 53328528793629) (lf 15302156388) (lf 53328528793629) (lf 53328528793629)) (lf 12752224432) (lf 139103053652125) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318609442) (lf 13422690376) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1044949476249747592) (lf 62129454243941)) (node (node (lf 1543675923) (lf 3539297) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 123709085573265) (lf 13503516619794991923246)) (node (node (lf 17044376608787) (lf 100066027552796) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 66526963769431) (lf 16577781943)) (node (node (lf 29139809902597) (lf 109962437656616) (lf 29139809902597) (lf 29139809902597)) (lf 46734412161093) (lf 123710025162959) (lf 3457297))) (node (node (node (lf 110512261111943) (lf 3260741) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686309) (lf 14362214486) (lf 11879686309) (lf 11879686309)) (lf 1794243) (lf 66528037642313)) (node (node (lf 46731190509587) (lf 3178861) (lf 46731190509587) (lf 46731190509587)) (lf 93091568025198314593337380) (lf 14698586323) (lf 958547)) (node (node (lf 51131384569883) (lf 92369580261406) (lf 51131384569883) (lf 51131384569883)) (lf 139100906021021) (lf 14832853147) (lf 2056411)) (node (node (lf 8412490009117514285188) (lf 117659824472116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111747289221) (lf 6510338081) (lf 3293467)))) (node (node (node (node (lf 873787397950718084) (lf 3260711) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 136351656640566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 107598678076773038304280612)) (node (node (lf 774704907479523460) (lf 3178833) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468943) (lf 917611) (lf 7449468943) (lf 7449468943)) (lf 8707854109071898083468) (lf 893035)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 93696104730988573316399126) (lf 117112082825364) (lf 1859763)) (node (node (lf 52228882882575) (lf 1597475) (lf 52228882882575) (lf 52228882882575)) (lf 12819292319) (lf 139103053766869) (lf 135255903944894))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 917571) (lf 128104447385737) (lf 128104447385737)) (lf 99135754491495030974873608) (lf 108203214782563847118569510)) (node (node (lf 44533509398537) (lf 3440987) (lf 44533509398537) (lf 44533509398537)) (lf 26941055115281) (lf 16040845519) (lf 110016382146554406048989228)) (node (node (lf 14429905047) (lf 13087408144) (lf 14429905047) (lf 14429905047)) (lf 4228341787) (lf 122609976631447) (lf 8121147447)) (node (node (lf 1335331) (lf 1335403) (lf 1335331) (lf 1335331)) (lf 1556656) (lf 9298154428528259072156) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3178813) (lf 11208417415) (lf 11208417415)) (node (lf 1532079) (lf 123159530176596) (lf 1532079) (lf 1532079)) (lf 876621) (lf 66528037642343)) (node (node (lf 3422773267) (lf 3309923) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 123709085524113) (lf 16040714415)) (node (node (lf 10404369013426366930962) (lf 116558702215196) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538661785629) (lf 66526426865737) (lf 16712122600)) (node (node (lf 55528894275589) (lf 125355600674856) (lf 55528894275589) (lf 55528894275589)) (lf 55530236715013) (lf 123710025097375) (lf 3490067))) (node (node (node (lf 13490004101) (lf 3211591) (lf 13490004101) (lf 13490004101)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 136904835916005)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593222676) (lf 14698569875) (lf 974899)) (node (node (lf 85837127537679366701088780) (lf 13087522846) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12684992669) (lf 9224371956933029675162) (lf 8389615677)) (node (node (lf 56628003282983) (lf 12080472116) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 123710025212113) (lf 3490077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14c23b7c6a50edd 0x14c2558c4090aaa 0x297a559c40f0b8e 0x29ba55aca5d0aae) (w 0x2ad655a855d0aa6 0x2ade0388079003d 0xc8e19187150655 0x14d2195c2e3064d)) (q (w 0xe941324ab989d2 0x1fc00f4abb8736 0x24bc4724abd80ea 0x14e437e8532957f) (w 0x14e61bd83068a67 0x1bf63a885e70a85 0x221c560c935115d 0x18f4384831a9587))) (q (q (w 0x1f143e388f110b2 0x80c29988b3116a 0x1f163a284090cd2 0x24b2562c93510a5) (w 0xad405b492d925e 0x1c4c38c8796958f 0x6541a681709593 0x1c2c29a418f831e)) (q (w 0x174c23d4acb8dfe 0x1c6428e4acd8bba 0xb5418c4acf8f16 0x1e2a569c12915a3) (w 0x15442864ad58ee2 0x1d442a34ad789d2 0x7a56dc13915b3 0x7a56ec1070226)))) (q (q (q (w 0x14da56fc12f026a 0x1d142a88ae18252 0x1c4c2a54ae389d2 0x175c20c85458a8a) (w 0x46c1f8851e8a97 0x207e47f881e95cb 0x1e2a573c37d0f19 0xe8c1324ae98e1e)) (q (w 0x183431c43998732 0x1fee49787fa95d7 0x1472576c7710f1d 0x1a443b24aef822e) (w 0x22bc49a88a295e3 0x2bd63a3876095e7 0x143a57bc37d15d9 0x1ca42a9853115e6))) (q (q (w 0x24343864af989d2 0x1784301490d8f96 0x2bf648388b295f7 0x2b144244aff91e2) (w 0x2c0e1d883229603 0xc9a582c7070c41 0x2292583c7530762 0x1a3c3154b09925e)) (q (w 0x2c3619882fa9617 0x582469c8d511a5 0x15222b7c56f068a 0x24644534b0f883e) (w 0x2c461f4851a914f 0x1512589c7710f19 0x1cf457c4b158842 0x1fae3f5812c95f3))))) (q (q (q (q (w 0x99258bc715060d 0xfa42914b198596 0x214e429831687d3 0xbd2586c2d51619) (w 0x29aa17ac2ff0df2 0x1fba17fca05022e 0x45c0a847bb8f76 0x1f1e3e387fe8fdf)) (q (w 0x1ffe501811714d1 0x119c41b88cb1131 0x1d2c3b04b1b84ae 0x2c7e3a68760963b) (w 0x7a590cabb077d 0x108400f4b238216 0x2c9e1be878e964b 0x142e28586f70a25))) (q (q (w 0x260c289c3a7077d 0x95c3df88389653 0x2cae27a851c9073 0xc8a596c753064d) (w 0x6ca597c39f042a 0x2aec1dc4b31874e 0xeea599c37d03ca 0x1c243104b358742)) (q (w 0x2ce61c4878e966f 0x2b6a59dc77504c9 0x122c22b4adb8bd6 0x9dc1324b3d88aa) (w 0x2d06497884a967f 0x2d0e4e48a45003d 0x2d1645588d5109d 0x2d262878b4785f6)))) (q (q (q (w 0x2d2e47389071151 0xc1a5a6c6210a1e 0x83c1914b4f8712 0xeae1d5826496a3) (w 0x2d22455c8d51155 0x1d1c3af4b538e6e 0x2c961e78b2496ab 0x2d5e0e481cb048d)) (q (w 0x245a5acc6af0f21 0x174458a4b5b9612 0x2d7613e8264962b 0x238c5afc93511d9) (w 0x1c4c390832896c3 0x2d965b0863c96c7 0x95a5b3c7530651 0x169c5764837906e))) (q (q (w 0x2dae2f0860696d3 0x9225b6c5770c05 0x2ce25b7c6890432 0xacc3704b398b5e) (w 0x2b343bb87970f36 0x2dc626a84d908f6 0x59e27f81670afd 0x7a598c5e11661)) (q (w 0x21525b9c13d0266 0xb5442583190f86 0x1cfc3958b0d0662 0x2dde087815496eb) (w 0x25fe4ba897f003d 0x2de609c813d0266 0x26bc5168adf1309 0x1d64194498596f2)))))) (q (q (q (q (q (w 0x2de60e581cd133a 0x7a5a7c2e3169d 0xf025bdc13b0262 0x46c5914b7d8706) (w 0xfa62d983e88237 0x212e425892f104d 0x18ba591c10d02a9 0x1c2c17c4b7f87de)) (q (w 0x2e0e3b887969703 0x20cc5c2c9130f65 0xa0c3664b878016 0x92a5c4c62b0c5e) (w 0x2e2e366827d0506 0x2e361ba838704c9 0x2e160058b851129 0xb5417b4b8f88ce))) (q (q (w 0x2e4e48988949723 0x18aa5cac2e30611 0xd5c1834b978d8a 0x2e6e16a83169733) (w 0xdde1bb838b04c9 0x1ef21c5c1d90c41 0x1c1c30e47bd8f7e 0x1f0c45288e50a12)) (q (w 0xea413f82648f7f 0xb8c1958309060e 0x1f0e17487228753 0x216445ac8d51169) (w 0x2e760ec822e91cb 0xba41324b9f8cde 0x163407f850c9743 0xe5c1dd4ba38e6e)))) (q (q (q (w 0x13a43a28530974b 0x2b4e3a28ad2974f 0xc6a5d4c77904c9 0x23544464bab91ca) (w 0xefc1bf8398911b 0xf6c2844bad8782 0x229e4538930975f 0x1ed63da87b30015)) (q (w 0x27ea3e5c7cb10a5 0xc12429c9f307b6 0x1f244164bb185c6 0x216e3e4885a905b) (w 0x9925d9c2e7003d 0x1f244284bb58426 0x21465c382568f93 0x119a419c83304ad))) (q (q (w 0xdb41324b87912a 0xe141b98264976f 0xe16483890486e7 0x2ee61ed866d0879) (w 0xc1a5ddcabf1111 0x241c4454bbd84fe 0x131c2668940977f 0x2f06363862c9283)) (q (w 0x1eb63d787ad0015 0x14da3d7c9071055 0xe843cc4bc39756 0x2ea63568ba8978b) (w 0xc525e3c7710f31 0xe3c18ac31d0dfe 0x1bfe1fd862e863b 0x2f260ec86750465))))) (q (q (q (q (w 0x148a3f8c9210fe1 0x1e40664bcb87f6 0x2f3e49a8824979b 0x2f0a5e8c5b50a39) (w 0x3cc0a74bc38e8a 0x2f56079850c97a7 0x5525ebc4f50a8d 0xde45db4bd9810e)) (q (w 0x2f6e58082f8976f 0x2f7631784950c59 0x8ba5efc4b30c01 0x13d428f4be1905a) (w 0x2f9649a88e297c7 0x2f9e17d87090c3d 0x7da156c2ad0171 0x1c1c31c4be984ee))) (q (q (w 0xb245db4beb8a6e 0x2b5a5f6c3bf0776 0x18941824bef8b2a 0x1d8438787150f1a) (w 0x1b1c55d4bf18eca 0x1dc41be878d0776 0xf041668aba97e7 0x1c7c3184bf58776)) (q (w 0x2aec0f8827d060a 0xc125fbc3bb0782 0x9f43c6871b04ee 0x2fee265844297f3) (w 0x2c6a5fec5950a19 0x11525ffc15902b6 0x1b6c1324c018d2a 0x301613c82d09807)))) (q (q (q (w 0x301e1df83bb0552 0xeec13c836f04c9 0x17442a14c09877e 0x13f42a44c0b89f6) (w 0x143a606c7590282 0x2c1639983db160a 0x303e1e082770619 0x22ba608c4f91685)) (q (w 0x30561188c13979e 0x305e55c8af30a19 0x30661be8aa9176d 0x306e1b7837f04c9) (w 0x143a60ec5e10f35 0x7dc1824c1f8e66 0x14da610c25b05ca 0xca2445c88b15fa))) (q (q (w 0x304257ec06100c6 0xfbc184851f03e6 0x18f208dc9c90236 0x18443254c118e0e) (w 0x309615582209847 0x3092613c05702a5 0x1524194832715fa 0x2bcc29b4c25827e)) (q (w 0x10242a88ad71853 0xc22615c4e90e82 0x30b60898155006a 0xefc1e0839d1835) (w 0x30c63718786985f 0x16ac619c4d90c11 0x30de0ad8570986b 0x1872453c8a70f0d))))))) (q (q (q (q (q (q (w 0x1abc3c64b4b9696 0x22ec49a87f89873 0x13bc0ad8c370302 0x23c648388f08ff3) (w 0x30945bcc13f16f1 0x30ee2eb8606984b 0x180a61ec5ad0c11 0x23b261fc5d10b3a)) (q (w 0x2945ff48ed979e 0x28c0528850979f 0x68c0d3815902ae 0x100c3294c41836a) (w 0x1e6432183249887 0x2d1428846438742 0x311e3a48760988b 0x53a473c90711cd))) (q (q (w 0x1d8a624c1530066 0x2ada625c7490cfe 0x2ade0a9814f020e 0xe64626c2a3077d) (w 0xe62627c379176e 0x31461dd83c1059a 0xe6416480af056d 0x31441bc8bb7189e)) (q (w 0x2edc16683c0815f 0xade5f683a51576 0x1b2c627c27d0781 0x314e3c6878f0932) (w 0x245262acc110a6d 0x31662998c579582 0x316e3a983a10649 0x317601980350619)))) (q (q (q (w 0x286c62fc7530655 0xa8c5db8aa50666 0x31345db4c61877e 0x17c56e8a3d18c7) (w 0x2dea630c3bb18c2 0x31345db8a3d185a 0x318a632c14f05c6 0x31961998c651436)) (q (w 0x31846328aa518c5 0x15c10f4c618776 0x318e183814b05c6 0x8946318c2715b9) (w 0xaac5528bb7148a 0xc8402f821e98c7 0x1e8c50e43218556 0x2fcc3b88c5298cb))) (q (q (w 0x286c5db8c651442 0x1e345544c538556 0x29dc2048a5698cf 0xccc1d08c5298d3) (w 0x894630832118c6 0x22be5f288ae98a7 0x2f9655283331435 0xf0459fc2a5167d)) (q (w 0x3186183830d05ca 0x303a631c0590c9d 0xdf45104c0f86f2 0x31b608b851e98d7) (w 0x332637c2e318b5 0x28402d82d109ae 0x9f40a48add08f6 0x31842d5859b054a))))) (q (q (q (q (w 0x1e3c3c683c10776 0xb4202dc37d1672 0x9941a9805b156e 0xf0408982a517f2) (w 0x16e1be83bb18c2 0x2aba59cca0b1442 0x2ce41998a4500b6 0x16e57a8be5044a)) (q (w 0x2ce61838c5d1765 0xdec0878b7700aa 0x194c38b87989767 0x2cf42004c718e9e) (w 0x30ac52c4c019802 0x31c454d86951802 0x2edc55d83bf0552 0x31ce3978a4506f2))) (q (q (w 0x2c16e815701c1 0x119c44a89130f66 0xf8c1f08c410b9a 0x22a440187dd0a22) (w 0x16fc4828565120e 0x180c26184d90de2 0x13a436787950c0e 0x1a546004795871e)) (q (w 0x200e38f83048fbb 0x1e543ee874f0ca5 0x1f763a7864e8f2b 0x296434e8c2b1536) (w 0x24143378794920b 0x9dc55586b11006 0xeec1e08abb04ce 0x1dec1128a9118e6)))) (q (q (q (w 0x271c5218a451546 0x25244b785950e5e 0x2b343034795856e 0x2dc2600c3eb089e) (w 0x2dc622986310e22 0x2b3431687170f39 0x2dc65b883eb1802 0x1364639c4990c11)) (q (w 0xaa46388b710d9a 0x2edc1818abb077e 0x200c316430386f2 0x2aec60081f104fa) (w 0xc0c1dd83c117ee 0x2fdc1ea84448607 0x19545558bb70996 0x194c32788890db6))) (q (q (w 0x22943a78611125e 0x154456b806d1536 0x1e541818a591856 0x29143bd82b71292) (w 0x25bc2ca872f01e6 0x2aec36d8c708607 0x29e23cac379176e 0x17c030898f0606)) (q (w 0x2b7456f8b73008e 0x47c089811705fe 0xbbc0a98b7702aa 0xc32181ca1f148a) (w 0x132c2224b7197d2 0x2bd45f2830296ef 0x2fa638f83088607 0x2aec3cf82a9077d)))))) (q (q (q (q (q (w 0x31b25fbc7510bb2 0xde45fb4c0189ea 0x15d40b74c75976e 0x178430181b10f3a) (w 0xe641df82a9054e 0x1540078c75028e 0x2edc1bc836d06f6 0x31de154879898eb)) (q (w 0x31ee55d8c79877e 0x7c0fb82e70611 0x2914112837918ea 0x2dc263ac0550292) (w 0x89463a83c118ba 0x123c3044b718292 0x18c4366849918eb 0x2fa601a803717d2))) (q (q (w 0x2e123dec7bd0015 0x31c2338181004e 0x1bb4207841317fe 0x1e1c61b853b0d72) (w 0x1f543fe88bf1166 0x20ac48c89071262 0x2a6c10182311052 0x182424c862b0d02)) (q (w 0x2b3423e84d907d6 0x1e643cf87670b86 0x271c5218a451546 0x2ffa013c1b50e8a) (w 0x6d40c08185011a 0x119c3b48c368fab 0x2c3d98913112a 0x103c20987d501fa)))) (q (q (q (w 0x1ff445f88b30a76 0x20a44158919120e 0x2b34101847d0462 0x1d3c3ce8a9b0b86) (w 0x290c5228aa30e1e 0x13a42ca8745138e 0x1e6438b80268463 0x1cbc2ca84e90462)) (q (w 0x18443a7864a804f 0x9c32a86631536 0x2aec14583bf0552 0x21408d894914d6) (w 0x222013c065148a 0x7445558027056e 0x29e406a82e70612 0x2b7c5b9801f131e))) (q (q (w 0x25bc1ab8bb717d2 0x314c5d98b39181e 0x47c0a4805516e2 0x29143bd8be5044a) (w 0x9e1818af5143e 0x30aa08dc5d10a89 0x1e5453c8a9b0252 0x5261bc8bb717ee)) (q (w 0x2412118c5d90a89 0x200c1188a790252 0xeec1e08abb04ee 0x894598898f0292) (w 0x29644b785950e5e 0x7c413e86308293 0xeec1e082a505a2 0x102454d86110f2a))))) (q (q (q (q (w 0x2224222844307aa 0x2b5c2a888a5125e 0x19ec265823114f2 0x14c52c81491556) (w 0x1cbc2ca805700b2 0x2b744a4896f157a 0x3cc087810705fe 0x894013814f156e)) (q (w 0x287c5228be505de 0x9e181806515ea 0xeea029c06d0889 0x8c61ab8149871e) (w 0x16c013833318c9 0xe746268324804f 0x2bd46298c6e80b7 0x19cc5474027804e))) (q (q (w 0x87419442b78cf2 0xae41d083be8607 0x2bd45524795804e 0xf041bc83bf1576) (w 0x26323d9c0270572 0x31aa3feca1d0252 0xccc15c83c118ca 0x9e01387950f66)) (q (w 0xc223cac3af0755 0xabc19247b383e6 0xcac15583289053 0x2256132882b85c6) (w 0xcaa452c60d0c75 0x2ef418448bf8eae 0x24662ec8ad8920b 0x24c6007800d028d)))) (q (q (q (w 0x2fc414185ab0d95 0xc14387878d0f1e 0xc8a55bc7610e2a 0x1e541954abd8546) (w 0x2b66306863c95af 0xab45e64add8812 0x1e6c56685dd0132 0x2b5a04cc753064a)) (q (w 0x1d0456e42ad8ea6 0x2b76141879095af 0x7da56fc3a118bd 0x2ce6184851f07de) (w 0x2dc64a582c31559 0x2dce4a182c314d1 0x2ae25c2c399077d 0x13a45fe4bb38aa2))) (q (q (w 0x2de25dec7250aa6 0x73462d4b79861e 0x2bd44e44bcd8396 0x2f344ce833317cb) (w 0x169c28e4027804e 0x2fa63a98bc6979b 0x9941ce83bf0552 0xcd4500838106e2)) (q (w 0xaa45d44bf1804e 0x281c3d18a0297ef 0xcd40138bf117ff 0x30de2e1860297e3) (w 0x31361c0837104c9 0x2ff25f8cbf11669 0xe32629c73701fe 0x2f1a62fc25904be)))))))) (q (q (q (q (q (q (q (w 0x1e62632cc4d0552 0x16c1548c6b8e36 0x2b32637c3a1077e 0xba404c879b09ba) (w 0x31bc1328ba905a2 0xe841dd83bf04f2 0x4ec09b8aa5044a 0x2665f88a4516f6)) (q (w 0x31bc1dd8c05077d 0x2af41df4a458742 0xba41c64abd873a 0x13a460b4acd84f2) (w 0x306c6268acc96f7 0xe841dd83bf064e 0x2fc40138aa5157a 0x102454d40998132))) (q (q (w 0x2663a98098959b 0x5545f8c0370a3d 0x305e04780c6980b 0x201a637c4090a61) (w 0x2c7c04c480790e2 0x281419989ec8133 0xcd41978a1e98fb 0x2bd463ecc7d18ff)) (q (w 0x30da04cc0270132 0x2c7c4ce4c818b02 0x266419a832f1392 0x11ea013c0270132) (w 0x1c5c3bb86531472 0x21d204cc7970d5a 0x2e4e1f384671726 0xc2448286290d95)))) (q (q (q (w 0x148c5678721092a 0x18a608b85a715de 0x169c31486a7159d 0x19e452b4629822e) (w 0x4dc5834c838cfa 0x4a45104b0785c6 0x1c5c3184c859322 0xeb43cd4c878f16)) (q (w 0x1e32644cba904ca 0xc1c630871b0d4e 0x1e7a630c37d0776 0x1e3a3cec79d0e1e) (w 0x2a4a3cfcbf91676 0x51a645ca5b07b6 0x7da646c2e305ce 0x2b1a647c03b0502))) (q (q (w 0x72c1904ac78982 0x323e0e48c8e8643 0x10ba176c1cd05d9 0x1aa4370442f879e) (w 0x10b61e7842c8dc3 0x10aa309c3d30c25 0xf44280442b879e 0x10061e684008a03)) (q (w 0xffa1fec3cd07f9 0x72c10f43ff879a 0x88e0e58222843f 0x1b2a110c1cb0441) (w 0x1a9c36646cb8d4e 0x7de0e481f68d9b 0x7e20fac1c903e9 0x72459f41f98392))))) (q (q (q (q (w 0x14e60878538967f 0x1b02361c69f0d85 0x1a7c35f46c18d3e 0x8360e1820c8d7f) (w 0xb82105c1c30415 0xf141f342e1838a 0x10561e3841487cf 0x1b5220bc3c7082d)) (q (w 0xf141f246d58d42 0x1b5e35086d687cb 0x782307c6a30c1d 0x7040f141e18382) (w 0x2c363958b0c83c7 0x2dba0a1c143165d 0x196c56b4b2f80ee 0x2ac63a08ab095af))) (q (q (w 0x2ff2559c7411565 0xe1c5fc4b6f8e5e 0x2e2e3538b8a870f 0x1fe25fcc2631841) (w 0x1d4c32147f98b96 0x2cce0e48b328c87 0x30921d4c82b0751 0x1ee40054bfd861e)) (q (w 0x1ec63d8800a8f73 0xc2005c7b70015 0x1f6c07040318f82 0x1f063ef80e08f6f) (w 0x95a070c7e101c1 0x20c412b47db905e 0x95e41a82568fbf 0xb82150c83b0541)))) (q (q (q (w 0x211417047e19086 0xb8642382e0905f 0x119a1a3c85d068d 0x224c23348319122) (w 0x20ee44b8466906b 0x119a421c89908cd 0x227425844679136 0x211645d85708963)) (q (w 0x183a2b8c8bd0ae1 0x2384307484791ba 0x224646d860e90bb 0x183a449c8df0c1d) (w 0x243c386460f91b2 0x1c36488870c912f 0x1dba44cc9250edd 0x249c3b7489b9252))) (q (q (w 0x1ede49a87b68edf 0x21121a3c935068d 0x24bc0184845926a 0x15c649785708063) (w 0x1f5a44bc92f112d 0x235440247d7920e 0x1f0646a87c0900b 0x2002258c8d50961)) (q (w 0x21c43ec480190e2 0x38643880e08fb3 0x2062150c8710541 0x248443e48199242) (w 0x1f6e49087da90e3 0x183a418c9211061 0x248c407460f9242 0x1ec649187b0901f)))))) (q (q (q (q (q (w 0x20d23efc9230fbd 0x248c44848359246 0x1f9648987e490fb 0x2072408c9131021) (w 0x244c43a481d9226 0x2206489888090eb 0x211a3f0c9130fc1 0x23fc40948479226)) (q (w 0x21de47f88769027 0x2a441c8ff1105 0x23fc12b400b91fe 0x20ee47f883a84af) (w 0x1fda3f4c8cb0fd1 0x232c43c47f79196 0x1ee646587b890f3 0x21b2421c8cb1085))) (q (q (w 0x21bc40b486d90de 0x208e4378822902f 0x7a432c86f10c9 0x11c400f486f947a) (w 0xf461e8801e88e3 0x7a1e6c3cd003d 0xf0c00f4891933e 0xf3e1e7801e8787)) (q (w 0x7a1e9c3d3003d 0x11dc00f446b88d6 0x22764ea801e88ef 0x7a45dca35003d) (w 0x28a400f48bd944a 0x2356524801e9197 0x7a46cca41003d 0x282c00f48db945a)))) (q (q (q (w 0x237e51c801e91bb 0x7a470ca31003d 0x24fc00f48ff93e2 0x7e4ad801e920f) (w 0x11ea00ec01d08f5 0x4c23d490f9346 0x6600c847a8027 0x21ba23dc9c1121d)) (q (w 0x73c309486f9382 0x22460df88908c27 0xf4a1e1c9a10785 0x71c42e43d3839e) (w 0x224e0e3889290bb 0x21f2307c1c70c1d 0x71c423487d838e 0x22764ca889c908f))) (q (q (w 0x22f245dc9b71175 0x26ac46548bd934e 0x23564e688d49197 0x236a46cc9c511b1) (w 0x267446e48db935e 0x237e4dd88de91bb 0x23fa470c9b311c1 0x24f448348ff9332)) (q (w 0x7e4a8801e920f 0x2ff2487c3b518c9 0x7645f349118eb2 0x24860ec86229227) (w 0x248e0ec8b3705ed 0xc24482803503ed 0x2d0455f8922924b 0x745a149238e6a))))) (q (q (q (q (w 0x249e55280130032 0x24a609d81311685 0x85c497c7570c9d 0x24f642d8318926b) (w 0x24fe2e985dd0031 0x1b2c4adc2850f1d 0x148c24a8719133f 0x268e2d38acf0a3a)) (q (w 0x292a4e0c7951659 0x29824eac5530ab2 0x2c6a4f8c7290e4e 0x188434f826d090a) (w 0x102c3da4a0b8c3e 0x289629a853309e2 0x28a62e685cb1085 0x27ee501866b13f5))) (q (q (w 0x285650a866b1439 0x28b6335867714a1 0x28c6549866b1559 0x28d639e85531571) (w 0x28e632c866b1531 0xf324cfc99f0f15 0x28f62918aef09f2 0x290628d8495133d)) (q (w 0x29262d38ad50ee2 0x1ede16c81570f6d 0x29c0d18bcf034d 0x2f6c56941a7834e) (w 0x4c447f4a5185aa 0x9e45fb4acf8276 0xefa59bc79d15df 0x243e626890f074a)))) (q (q (q (w 0xeec16482cd0755 0xe741df4bcf8782 0x2f9e1ea852097b7 0xc12487c90f0775) (w 0x2fe41728bf7807e 0xe1c152826517f3 0x2ff663083c10776 0x652610c87307c9)) (q (w 0x2e3a612c30d191e 0x1b2a5c7c4ed09d6 0x1e3c18284990506 0x319638787150f1a) (w 0x1e443c7827d1675 0x7fc10288509677 0x324e3b8879a9923 0x7da5fec37d17f9))) (q (q (w 0xc14183803f0506 0x32563c8878f0e36 0x2fe61728bf9060d 0x325e16682c904c9) (w 0x152206dc0db02b9 0x80c452415d8e32 0x1b3c2e187969933 0x70c0e0822e9937)) (q (w 0x2a9464b8948993b 0xb7418c4c9f9392 0x19e43378a909943 0x32963a88c929947) (w 0x2c4a653c58116b1 0xf2c519861d0d5e 0xe9c4bd4ca9878a 0x178c493497b8742))))))) (q (q (q (q (q (q (w 0x2f1c65284bf1957 0x1c2c18c4cad8ea2 0x32c63ba878e995f 0x17ae2f583a71949) (w 0x28213bc27703ed 0x80c31e4497892e 0x32d620e84529967 0x32b465bc4990f1d)) (q (w 0x1bf2656c7711626 0x167c4934cb98832 0x1dc4589878f0932 0x32f62d88b109977) (w 0x64a65fc2010635 0x1ac430e419382e2 0xf141e58a33148e 0xe5412b886a9983))) (q (q (w 0xf1428442578672 0x23dc360486b8792 0x20f2661c69f1062 0x188a41ec2c50fb6) (w 0x9b43604cc5805a 0xf943de887a998f 0xc1a664c3c5005a 0xec46494ccb85c6)) (q (w 0x3336351861e8763 0xc52667c7090c79 0x8ca668c28f051a 0x1efa669c1c30382) (w 0x18f235dc6bb07c2 0xa3445247bf809e 0xdf418542938526 0x187c473891a99ab)))) (q (q (q (w 0x1c9c39d860d0eba 0xdf41bd897099af 0x336e1be8cca99b3 0xc5a3dfc04d0f7d) (w 0xd041ca4cdd871e 0x3386306861c99bf 0x32a2662c1db1989 0x2ec2654ca4706fa)) (q (w 0x12243114ce386fa 0x1c6c3c74ce58906 0x23ea673c37d0616 0x20e634f8cc71072) (w 0x2b62674caf7154d 0x1a7c6664ad98e76 0x33ae02183cc999b 0x2472676c02b0465))) (q (q (w 0x273460c4cef911a 0x7246754c1986fa 0x147c24985bc99d7 0x1d74478891a99e3) (w 0x2fe65fc826499e7 0x236a67ac01d079d 0x29d400e80130032 0x42c4828b3899ef)) (q (w 0x142259ccae505ce 0x2e345fc4cf989d6 0x33ee3a18c9897f3 0x197464c84a90c79) (w 0x326610187430c1a 0x147428f849307fd 0x33fe007810b19fb 0x2092680c85b11e9))))) (q (q (q (q (w 0x12f43d047cb8f96 0x2fb41598bb69a07 0xc12057cc51015e 0xc22628c1cd0392) (w 0xdec6284d058e36 0x108467a4d0792a2 0x1d0c6594cf58832 0x7400c88d89a13)) (q (w 0x100422a4d0b9542 0xabc10f4d0d967a 0x184a10fc64f0c92 0xdc22846138d56) (w 0x1004228403788ae 0x42e085851e8d57 0x1b825fbcbf7060d 0x32945c18d0f8566))) (q (q (w 0x32de65b8b129a23 0x1ec1f684db08a5 0x136e1ab8c3880f7 0x289a61cc4fd07a1) (w 0x10f45114d1390d6 0x18f268ac3c7078a 0x150a208c4110412 0x1d0c2084d178bc6)) (q (w 0x34663948b7a8823 0x18425d85410855 0x170423685ba9a37 0x17061f781f68b77) (w 0x177c68ec4d50c0d 0x6b415880b69a3f 0x136400e85d5035e 0xae41df41ad89aa)))) (q (q (q (w 0x126c0c580a08563 0x334068827b0072 0xa941c382d08073 0x3032050c37d0782) (w 0x44c0aa40d1883e 0x1e8c4f3418b80fe 0x303e6078aba981b 0x222606cc0d13d5)) (q (w 0x53c0a9811d002a 0x1d4c4874d219892 0x27944ca890f8742 0x2b426b80389a47) (w 0x2274050801900e2 0xdf408381130776 0x166c4ca89e518c2 0x2bd44f440398b56))) (q (q (w 0x274401c89cf0662 0xa943cf40399a46 0x273c1be83bb0782 0xe457a89e90662) (w 0x348c4e8899513ca 0x2863ab83028073 0x1442056cc470d2d 0x53a181c8e91156)) (q (w 0x2af460448e9827e 0x1e8c4f44abd8742 0x279c01c89eb15ea 0x302602c842c8073) (w 0x279a631c05718c5 0x15c0a84d238cee 0x19ac4f34d258652 0x191c1104d2793be)))))) (q (q (q (q (q (w 0x552323c063055e 0x1ea44f34d2980f2 0x4fc5b185489a57 0xdfc63d8c1a96c7) (w 0x32606483be98f7 0x10b2696c07507a1 0x4d40a94d2f8976 0x34ac4f44d3180e2)) (q (w 0x4a451a4d3395ea 0xe469989dc9a6b 0x10c31381f69a6f 0x53c02a81548087) (w 0x2ac464d86388c4f 0xfc42e04c9b8812 0x1eb443983e68b83 0x7de48281f69a73))) (q (q (w 0x324a69dc3830775 0x30445584d3d8ea6 0x34fe1d383ba9823 0x18aa5d7c733175d) (w 0xacc4144d418c22 0x350e27a85489053 0x148a6a2c7411571 0x31ac62d4d478b82)) (q (w 0x882635c21b0db6 0x16d45764d4980be 0xaa460d45b58706 0x2eb41d383bb0f3a) (w 0x35363a38c929a97 0x1e743cd88291751 0x24140214d4f8f2a 0x354e1f7851a9aa3)))) (q (q (q (w 0x2faa6a3cd470611 0x1e725f5cac116be 0xa0c44a4d558552 0x1e3c3c8870f0eea) (w 0xf6c28548959762 0x195c30f4d578ab6 0x15ac2864d598c1a 0x71418b456b8ace)) (q (w 0xd4459f4d5b8386 0x24526aec3c10776 0x10428e4d5f958a 0x15e43014d618a36) (w 0x180c5174d638aee 0xc1c1738cea9acb 0x3941e14d67861a 0x35ae5a282f89ad3))) (q (q (w 0x1cac2ae80ff1746 0x35be3d48a3e9adb 0x35c63ce82b50365 0x35926b4c1151ad1) (w 0x15dc57a8a431ade 0xfc42914d658af2 0xf1c57041198232 0x106c3244ae18792)) (q (w 0xc326b9c74f0db2 0x13d456d4d7583da 0x35de2eb8bde95b7 0x5ac009809d031d) (w 0x4a04eca3b0786 0x176c2a5860109b2 0x1354300418f8272 0x43404e4d798bae))))) (q (q (q (q (w 0x28ec1e1818f02d6 0x19f44e9418f9af2 0xf1c032807d0882 0x17743ce4d7b878a) (w 0x2b84579886a9afb 0x21ae394873f0aa6 0x28ac579c5d90c0d 0x2dae5b5897d10d6)) (q (w 0x35fe00e80130785 0xd346c0c3510775 0x3940c48d8382de 0x35766ae830c9b0b) (w 0x28fa6c3c5d71a39 0x16bc6c4ca470f46 0x21ac4be4d839b06 0x3ac0a7486b9456))) (q (q (w 0x363607f82f89b17 0x360e6c28d8b1b05 0x360c6c2cd6f145d 0xd341bd816e9b07) (w 0x359c3908c6c9b1f 0x35a46c78d91860e 0x360a6c5cd691b16 0x19f42204d839aca)) (q (w 0x15226c7c3c5078e 0xa0c0fa4d938eaa 0x365e1c187909b2b 0x5526ccc11f029d) (w 0x21c0a84d9b80ca 0xf0c03f81549b3b 0x288c2af8d7a9b3f 0x55407583c31b3e)))) (q (q (q (w 0x1d545874d7b829e 0xf2c1e38cb2961f 0x367e1c1878e9967 0x63c6bc8c330039) (w 0x15742af8a2f1446 0x63e6c18d651476 0x175c2ed80eb0139 0x35bc5178603029e)) (q (w 0xf240c7850f01e6 0x2766c18d65078a 0x63e6c18d691655 0x434624813902d5) (w 0x2efc6bd80e50786 0x63c513809d1152 0x12d46bf409d9aca 0x182430185230916))) (q (q (w 0x63e6b48d851476 0x14c44598bbf1af5 0xf241e386030b86 0x3cc57c4d698aa6) (w 0xf1c3018d690b86 0x63c5138d85078a 0x1cfc6b2809d1456 0x362204ecd831412)) (q (w 0x27ba0c7c9a118c2 0x1ca43958a271b16 0x147a04ecd65013a 0x17843ce4d6587de) (w 0xde01b86aa9ad3 0x1b1c3b883810f19 0x24f649e88b68d57 0xe2a6bdc685146d))))))))) (q (q (q (q (q (q (q (q (w 0x23aa1c5c3cb078a 0x135c3034d8397c2 0x36863e488ea9b17 0x368e2a384bb0a91) (w 0xeec1e082a516b9 0x14da5aeca3b1342 0x36961e483c70e8a 0x2d726d3c74b0a8d)) (q (w 0x311417c4b5d9b02 0xf141e4873701fe 0x1474249851e988b 0x33c6678851c9b03) (w 0x1bf26d4c07d02a9 0x19a46594dab884a 0x3cc0a84dad8e86 0x28cc3968cc09b5f))) (q (q (w 0x36ce57a8a429b63 0x1694291409d813a 0x33045b08cb29b6b 0x150c03085469b6f) (w 0x36ee24a86ca9b73 0x15126dec13d0a89 0x5ac00c8145084e 0x51600a85af0b56)) (q (w 0x109e3a584f51b71 0x18ba6dfc80510b1 0x17c2a44dc187fa 0x2ade1be8ab69b87) (w 0xd446e2c1350365 0x343c3cd40b5816a 0x1cb46db4d0f8f2e 0x1a445198a3f13a6)))) (q (q (q (w 0x36de52386550d16 0x32f26e3c0730491 0x15f40b74dc989ea 0x4445e8457d8eea) (w 0xd8c17c4bd189ea 0x373603a81529b97 0x290a6e7c7190f1d 0x1d726b7caf51ade)) (q (w 0x45c6304dd18cfa 0x375621184549ba7 0xe8c05985791b89 0xd34626816f02d2) (w 0x28ec4d085a70f1e 0x542be8d6f145e 0x2d400c43a3813a 0x180c2bb85ab02de))) (q (q (w 0x170c5608ae112fa 0xf1c2878af91146 0x1cfc1e283c91476 0x2d63948553002a) (w 0x3fc4f7837d1ab9 0x256451d80b501e6 0x290c04e83a3144e 0x35bc5178a0915ea)) (q (w 0x184410c87dc816b 0x28dc4e98a330846 0x197c33c866b1446 0x5be3ae86550cee) (w 0x16bc1c18b5d0f21 0x2d66b78a2f016a 0xe8e2bc85db02d5 0x68e0d18dbf0631))))) (q (q (q (q (w 0xd342becc750f21 0xe8c0b880190b5e 0x28ec2bc85db0bae 0x5143014579802a) (w 0x28ac2bc8b6d1476 0x35bc517809d016a 0x51616a82f8816b 0xe8c08885a90a39)) (q (w 0x363a1d1c4f50a8a 0x15e633e875d19de 0x157c51583a3144d 0x274c19985790ab2) (w 0x19402c805500e6 0x54a1d1c73f002a 0x15645158579827a 0x28aa2edc7250746))) (q (q (w 0x2be608f813d1b4a 0x256416a83311b95 0x289c08b811113de 0x22c43e48b090a1e) (w 0x55457c80f3116e 0xf241d185db02a6 0xeea1d1c725078a 0xc640b4838f069a)) (q (w 0x540a9811f026a 0xd8c17c8849158a 0x27bc4ac82d50662 0x1cfc07981170222) (w 0xe8c51180750e4a 0x180c26c893e82d3 0x5ac2d485db8c12 0x5a40a681351ac6)))) (q (q (q (w 0x288c03a80151476 0x135400c41698746 0x176c2c085ad16d6 0xe8c5118a3b1ac6) (w 0x21aa0b5c169144e 0x16540a9813d026a 0x5a4513816b12b2 0x5a61d18a2300ea)) (q (w 0x5ae26c83eb08a5 0x28bc05a8169148d 0x27457a8a431ade 0xfbc291409d9412) (w 0x13f407840b5822e 0x3c6099810705ce 0x5a62a58b150031 0x1cfc1998cf31965))) (q (q (w 0xccc339875c8747 0x19ce00c8d7e8bb7 0xe8e51b83a313a5 0x914155c2ab077d) (w 0x176e39f85da90d7 0x114a339ca3b0ce5 0x5ac0b448b189b2 0x5ae03a813d0842)) (q (w 0x1954340868f0745 0x143c57c8dae8747 0x245c48a8b091582 0x91a58ac3c50792) (w 0xe40f6815300be 0xe8c58a816f0666 0x1d439f87290aa6 0xe651d816b1456)))))) (q (q (q (q (q (w 0xfbc33984d51969 0x289c05a85990b4a 0x1b3201cc0750072 0x7cc0228631050e) (w 0x31b438e84f907a2 0x16941f781170b4e 0x1e8c523416f816a 0xe8c2a98a2a962b)) (q (w 0x135422984590832 0x166c6734b5d8e52 0xf0c08981f31b12 0xe8c2a98a2b01e2) (w 0x2d743398729013a 0x28fc01c816f144e 0x15fa1d1ca091342 0x18bc6c487170b36))) (q (q (w 0x13ec2e883c303e6 0x2d74339809d01e2 0x28fc01c816f144e 0x2dae1d18a091342) (w 0xb9c27f874f0e45 0x2e240f987730786 0x2dac21786110c5e 0x28ec33983a308aa)) (q (w 0xe40b78a2716ba 0xe8e50489a1147e 0x12743d18c87148d 0x44c0f980450936) (w 0x1a0421780f10786 0xe8c26c845308b2 0x5bc513809d16ba 0x26845048a3f0072)))) (q (q (q (w 0x53408f8da4808b 0x19e43ae89151582 0xc240f689d30666 0xb9c0788a2b0aa6) (w 0x1141f983c3020e 0x26840b78a270e52 0x28fc01c873f013a 0x154c3ae40459412)) (q (w 0x13e46b2414d8e52 0x25f40d6860082df 0x2b842c085c3023e 0x2b046898ba71b4a) (w 0x53448b89151612 0x5bc51387290aa6 0x19e408380f11456 0x1fc4e983c30666))) (q (q (w 0xe40228087010a 0x1cfc04e8a3b078e 0x18ba01cca3f1412 0x268c52340458c22) (w 0xe408b8a3f0f46 0x4f45748548835b 0x100424984950842 0xe8e01c81ad0082)) (q (w 0x1041d181070785 0x108445881688747 0x41c1e18075027a 0xe8c0b4ca3b0226) (w 0x22a44738ca88747 0xf141e485530a1e 0x13fe51987270cd6 0x180624a84930f15))))) (q (q (q (q (w 0x5a41d184010e32 0x44c3bd84ff1456 0x28fc0d68a2701e6 0x165418141698072) (w 0x25640b48a471982 0xf141e480f3021e 0xe4519866b0e4e 0x63c0d68a27147e)) (q (w 0x157c08b8a268073 0x6b6032815282d3 0x2efc1e18af90882 0x22a408981071582) (w 0x289c394850f1146 0x63c0798169022e 0x28fc01c8a230cee 0x28241e283c9078e))) (q (q (w 0x78440988988073 0x118c003866b0cf2 0x9bc3bf8a3f000f 0x2c3417c875d067a) (w 0x2c243e4890d122e 0x3cc28788ad1146 0x1cfc1e583c50792 0x27bc395833105aa)) (q (w 0x35ac2874169944e 0x2c520c7c3c50792 0x5a404e81910706 0x5a651f8a090072) (w 0x28fc0b485af1629 0x2c34003875c82d3 0xd7c3e4890d122e 0x228c584836306b2)))) (q (q (q (w 0x3fc287818f115a 0x1cfc1e583c50792 0x1e395833105aa 0x28fc003816912b1) (w 0xe44f78a09144e 0x174c3bb857e800f 0x63e2ee860682d3 0x12dc3ce43038ce6)) (q (w 0x13dc0b443a3896a 0x182424783a30ce6 0x2b5457682851576 0x28fc3d18a470b4e) (w 0xf0e04e8a3b1342 0x169c58a4007800e 0x16642d2830288c7 0x13fe1b18c448607))) (q (q (w 0x16ac2d68a4712b2 0x30ec33948b18b02 0x28ac4588d890b36 0xb541818a270aa6) (w 0x135451143038662 0x166c51386730abe 0x19ca458c48d0b4e 0x288c4ac84d50b3a)) (q (w 0x12342c0855f09fe 0x28fa27fc8b1148e 0xc0c27f8a2708c6 0x1e2a181c33105aa) (w 0x122c247851b0e32 0x27427d816888c7 0x282401c89ef0606 0xf0c51385531456))))))) (q (q (q (q (q (q (w 0x35e4339409d800e 0xe44f78303013a 0x28ac2af8a231412 0x1c1e18a270aa6) (w 0x13fe03f8452813b 0x157c5118c330139 0x1c18183c3144e 0x1e504803913de)) (q (w 0x36ca01cc7431965 0xa143664007800e 0xc0e27d8db8813b 0x291a1e1cdb71af5) (w 0x2c7451546739b62 0x131c458cd150aaa 0x19540038a2f0862 0xe451b4959977e))) (q (q (w 0x288c348868513a6 0x195450488f112b2 0xe2e39a838a92b3 0x1d844bec37d18c9) (w 0x23bc55f838b13de 0x28cc3a180390786 0x1a1434589d3146e 0xe632a8a090d22)) (q (w 0x22c2056c225015a 0x28dc6d688f3111a 0x195450480ad0cfe 0x28bc01c8a23098e) (w 0x1dc464d40ad800e 0x1d1c55f8b5f0ce6 0x155468a8889110e 0x28dc3a18b1d1456)))) (q (q (q (w 0x2b44e986870d1a 0x22cc01c8a23098e 0xf2c1e4865512b2 0x1d940038a2f1412) (w 0x2b627e8b0e8073 0x1a6201cc039147d 0x12d4229438b844a 0xf0e09e854500ea)) (q (w 0xe452180071b09 0xe60878190800f 0x151a1e4c1171655 0x3654315467389f6) (w 0x1162342c71d0c5e 0x243c523469989aa 0x1c51d89a10f46 0x4240b748b1947e))) (q (q (w 0x256609d8dcc82df 0x290a4d1c13b1a49 0x245c3ae48b19162 0x27be1d0832293a7) (w 0x22c64588b1f000d 0x2b52504c5a70a35 0x85c1944a238b4e 0x28ce08b83089457)) (q (w 0x1d6402b805916c5 0x28ee3ac8bd6946f 0x291e0f681070611 0x274a570c08702a5) (w 0x2f1a4e9c335157e 0x17643cb4ae98d9e 0xa0614081f495f3 0x232a587cacb0635))))) (q (q (q (q (w 0x299c00c8013003a 0x151c2148c38962b 0x232a2a3c7550a8a 0xc125aec105021a) (w 0x2dae0f68b6385ca 0xc9258cc2c71631 0x1642174b6d8eae 0x30e62288459097a)) (q (w 0x100602085190801 0x119a61dc74f0c91 0x1f0a622c4890ace 0x184449a47c38eae) (w 0x3e408087bc9937 0x135426c80189953 0x199433b8a989967 0x2fa63ca8be89983))) (q (q (w 0x992673cacb0631 0x1e3c3c582850692 0x2a840098d0a9a27 0x1d4427d8d169a17) (w 0x326e3418c9a9a2b 0x782588c5a51621 0x1ee4408812b197e 0x1b8268bc8371066)) (q (w 0x16a15ac2b50982 0xeec60d8c7b0e36 0x14da63dc7530742 0x216c560831b00a2) (w 0x3496095891f122a 0x2eca6b7c4a3082d 0x2b4c0948859116a 0x2bfc29948b58e8a)))) (q (q (q (w 0x26944dc840915ae 0x2bfe0e186910d0e 0x22443d9c1130f65 0x35ee171813b0262) (w 0x70c3a084090c79 0x4fc2a44d7f838e 0x36261ed86209b0b 0x1a526bdcd7b15bd)) (q (w 0x26f40df8bb70436 0x35ec1718c5b163e 0x2edc59a4d7b966a 0x6fc62d8d7b041e) (w 0x22426bdc2e3137a 0x2eda6c7c13b0262 0x1f41868247041e 0x6fc6c7811303d6))) (q (q (w 0xc320f5cd7b137a 0x20ac4de81bf176e 0xeaa6cac75303d6 0x26f40df8d9503ca) (w 0x1d4c0f5832b1056 0x41c089889083cb 0xca410a81e50657 0x796171875303d6)) (q (w 0x1e720f5c2e300b5 0x1d4c0f543ab8b86 0x36562e1853483d7 0xc92611c21b1845) (w 0x36963ab821b073a 0x264c6d6c6791385 0x224406882209b5f 0x4fc03f80750652)))))) (q (q (q (q (q (w 0x1d640f581e505c6 0x44c57e8d0c81a3 0x4fc0a8832b022e 0x3443ac8d7b05c6) (w 0x26a42ae89b09b63 0x544195811702d6 0x2c7c4e389bd027e 0x53a068c0d11b62)) (q (w 0x157c4d4813f022e 0x2c7c4e380d1134a 0x1fc34c801281a3 0x1c4c27c89a31122) (w 0x17042cc85a518da 0x45c51989051a8e 0x15644d889a9134a 0x3444d685570aa6))) (q (q (w 0x2c7c4e382e3137a 0x2eda068c1e51af6 0x5ae0f589bd037e 0xab20f2c7a31385) (w 0x24343b3878d0506 0x13a42c0850d1146 0x363c4d488950e52 0xc145fb80f3022e)) (q (w 0x7140f289cb060e 0xb8c0e389bd037e 0x271c39e816b01a2 0x1ea44e140d1963e) (w 0x271a0f5c9c702d7 0x170658f82ad83ca 0xcac34cca3702a5 0x17044e58cdb027e)))) (q (q (q (w 0xb42068c0d1135a 0x4f40a9807300e2 0xeec1958387054a 0x6fc1be8c610782) (w 0x215c478863a8b83 0x268e4de8ab6912b 0xc6c669811f0359 0x53448f885b105a)) (q (w 0x264c31483331352 0x26b43a281c50386 0x271c068899b0b82 0x2d8c58c45c19346) (w 0x6fc1be83c1047a 0x18a632a85c1137a 0x28de2d586cb0f19 0x2c643cf835316d6))) (q (q (w 0xf041dd8387058e 0x26f40df85c106fa 0x2e341958d668b83 0x1e7e33589c28657) (w 0x2ade2e089a3138e 0x18bc10982190655 0x26e40438611048e 0x270c33b865f134a)) (q (w 0x6fc55b89b503da 0x18a44d189c7137a 0x271c2e08daf0b82 0x7444842139346) (w 0xc7a10cc0130032 0x23d46a6885b071e 0x2bfc4dc85c315ae 0x70c3a3875f0d0e))))) (q (q (q (q (w 0x1a1c4dc432b838a 0x170639c87430ebe 0x110c4d480650fdd 0x47c479888d1772) (w 0xcac56b8409098e 0x26d44dc89c30aaa 0x1a443468687134a 0x84c4d881c30caa)) (q (w 0x266c2e08b1d135a 0x2f02195c76501a2 0xe1c1cc45c183e2 0x26f40df83c10776) (w 0xaa45fc462986fa 0x1dc43a3879917e6 0x6fc1c783b9070e 0xcae195837d137a))) (q (q (w 0x1a1e3458c650ec1 0x26946bf8c471371 0xc7c42b88f10d0e 0x18a44b981290656) (w 0x7140e1874506fa 0x1d9432a80d11336 0xcae58e89ac81a3 0x1d3c5e340d181a2)) (q (w 0x26c406881ea8c53 0x1b3c1d540d18426 0x84e24a83fc83d7 0x1e6a1d5c3791575) (w 0x1e8c4e546878e9e 0x34657a89c701a2 0x2ce239cc11717b1 0xdb45b5475f89f2)))) (q (q (q (w 0x34606889c28fdf 0xab2448c2b90781 0x12f421542ad95ea 0x1d724d1c9350c96) (w 0x26d62a989a58662 0x19dc1f388771131 0x1612980051386 0x94e4cd838f1ab5)) (q (w 0xae407f8b7d129d 0x20b43e48c9d05f6 0xcd46d6814d123e 0x71415689cb0382) (w 0x26e606889970e6e 0x6fc5be8ba51631 0x356c4cd8ab7937a 0x3fc4a78aff8462))) (q (q (w 0x1f2417b82fb06ae 0x7040e2814d123e 0x265c39b82ad1396 0x6fc4874b1f81a2) (w 0xcc44cd8b39937a 0x2dae068899716c7 0xe0c55b82530775 0x15a43cf800484a7)) (q (w 0x3fc286850f0906 0x265c39b8253129e 0x2c7c4e58b6b01a2 0x272c4dc899316d6) (w 0x24345628553055a 0x265c39b81c7038a 0x253a002c4e901a2 0x16042d7850d01fe)))))))) (q (q (q (q (q (q (q (w 0x71e06889970e6e 0x94e24e82870d95 0x2c62002c005138d 0x264c5be83bb06a2) (w 0x26c40e381911b5a 0x3cc4de81bf02d6 0x1d7407f8357129e 0x24545b582fb05ee)) (q (w 0x7040e280051092 0x1cdc27482ad1396 0x271c2a980d1132e 0x36b457f8992800b) (w 0x1d7407f8357129e 0x7040e282fb05ee 0x2dac06889970e6e 0x2c2442d87c9122e))) (q (q (w 0x271c2a98005115a 0x1657a82ad1396 0x8620dfc3570775 0x180c23185df0baa) (w 0x71e4de85a70c12 0x71c0b5c16b1361 0x70c18d812912e6 0x272c00289a9038a)) (q (w 0x70e57a89c7055a 0x5ac2d38dcf1799 0x2c3417b80f306ae 0x7140e188551682) (w 0x272c00289a90382 0x2bd44e3872b055a 0x1822002c0d1132e 0x272a0b5c603096a)))) (q (q (q (w 0x144cd82ad1672 0x7063ab8c22800b 0x1d4c0e1c3a1178d 0x271c5b18004838b) (w 0x265c15689cb15ea 0x2bd44e3400581a2 0xcac002c0050e7a 0x71e4de821881a3)) (q (w 0x2b210cc357194d 0x1ea44e340ad8266 0x12dc0e3428781a2 0x1e5c303859b0b56) (w 0x1d443b885d90c06 0x144d682871362 0x16ac2be40059386 0x79400289ca838f))) (q (q (w 0x224a002c0d1138e 0xf2c42340d18796 0xa1e1e5885c83cb 0x21f2156c3cb0c1d) (w 0x124c200432b8796 0x100627a8da686a3 0x53224ec65915b1 0x1c9c2ed414d8e7a)) (q (w 0x118e24684628afb 0x311201cc37b0071 0x3d43db45db8d3e 0x183e39a89208bbf) (w 0x1d7a3cfc65919ad 0x1dc465b475f8036 0x211e08b8a3c8f6f 0x344235dc72f0d75))))) (q (q (q (q (w 0x1cf468c485d8ea2 0x21ae163886a90fb 0x2faa449c75718d5 0x1d1469249218e82) (w 0x244e39a8912929f 0x2c3a4b9c7531a9d 0x11a427149938e8a 0x1c4432844e389ca)) (q (w 0xb9c52344e58c9a 0x194632e8cfa8c9b 0x1aea4cbc4f919fd 0x154c43e46bb8b22) (w 0x224e1d7889290fb 0x266e22a80411a19 0x26a62c1858908cd 0x18340ec87350c41))) (q (q (w 0x1cec32c89d3135b 0x2ebc10c860e9363 0x245c5848abf1246 0x26e633883350eba) (w 0x94e3c882530329 0xce406b87bf10a1 0x8bc17d82f7051e 0x20b43e48b9b0636)) (q (w 0x80c3a182d510b6 0x9ac17b4851800a 0x20b43e48851045e 0x8ba428c20305aa) (w 0x1974149829d0f96 0x1f2e32882030e86 0xb43df80d70f71 0x2b1417d86210636)))) (q (q (q (w 0x209c4128b41157e 0xc3c00382d50e6a 0x19740ec87430c1a 0xbea3dfc0050406) (w 0xb543e488510046 0x1c32428c30f000e 0x1ee41f2876909da 0x10e424286e5198e)) (q (w 0x188430f8a0b004a 0x8bc025885111d6 0x21e447b87bf0466 0x1c39a88370fb6) (w 0x197431e8c99061e 0x1f2c30687430406 0x194435081d905aa 0x13cc38647bf800a))) (q (q (w 0x2e3c38644f38eda 0x330c43a876b07ca 0xf960028485170e 0x1c343d684eb1841) (w 0x1efc1f2876d09e6 0x10e424286e504da 0x214447586210c3e 0x326418780070e6a)) (q (w 0x12c11786510d42 0x80c32e863d0466 0xf96002860d0e86 0x34e2279c1df05f5) (w 0x12543c846e5800a 0x31b46a88a328e1b 0x45c3b087130e2a 0x2b1456089928f7f)))))) (q (q (q (q (q (w 0xbec6d086208f97 0x1d4c1d848518e6a 0xce419d83168763 0x249403983d090eb) (w 0x26f60e48721006a 0x270e39e87411535 0x18344e3c4090c71 0x1a1e3b886869397)) (q (w 0x274e3b887530e45 0xe0c505c5af04a5 0x28845838990947b 0x8541234a47940e) (w 0x357c18c4ab780e6 0x54006811c95b3 0x20d446385ce95ff 0x1d042048536960f))) (q (q (w 0xf64359861c961f 0xc6a1ecc7070dee 0x161428446b39a02 0x1ef43728b1f88ce) (w 0xb7418d4b39800a 0xa6436b4b638246 0x1eb43f1810296d7 0x12942214b8f800a)) (q (w 0x78a5d2c405174e 0xafc2694ba784d2 0x44c69444d38582 0x4cc083814e9773) (w 0x28d462b814c9783 0x45c0fb8a32946b 0x2f3608b8da883ef 0x11dc1e685bd0a41)))) (q (q (q (w 0x1ea45564beb88d6 0x30863d48aa097f3 0x295a611c7a7155d 0x28b65168a8f0ce2) (w 0x2faa5fcc7a517f1 0x26f60e48117137a 0x311639e873f1421 0x311450f874514f1)) (q (w 0x846108824298af 0x2a12635c64d132d 0x2f641ff4c6d8f46 0xc1c3908d810a3e) (w 0x2aaa64ec1171aea 0x8fc0aa4ca78f4e 0x371c4de423f822e 0xdec1be8bcd0492))) (q (q (w 0x8ec0aa49bd83da 0x26f404389968477 0x45c11d81ed0492 0x8ec11c81548477) (w 0x2f3464e8117047e 0x2c6410882648473 0x33c45f5847900e6 0xc240e6872105ce)) (q (w 0xdf41b6837b0472 0x2f3408b8c9d06f2 0x24ec0dd894c8423 0x6dc0dc89388473) (w 0x1aa460142398472 0x293211dc74f0ca6 0x295a11fc5570ac2 0x2e3a173c4cd0992))))) (q (q (q (q (w 0x1812266c1230256 0x307249cc4d50bba 0x174c67b493b874e 0x29345378603186a) (w 0x26f610b8c5a932f 0x16602a80590a89 0x2f363aa841f1815 0x4a5f5c885082d)) (q (w 0x3102601c4dd09ae 0x143ea4c1d800a 0x31060028c908fab 0x2a3d6c0050f59) (w 0x143d8400b800a 0x1ef600287bc8f63 0x1ee23dac0050f69 0x1441b47b9800a))) (q (q (w 0x69e00281a6906f 0x1f6a419c0051065 0x143ef47db800a 0x28960028a248fbf) (w 0x20f258dc0051635 0x14664483d800a 0x20e600288389923 0x32a212bc00504ad)) (q (w 0x1468b4c9d800a 0x4140868b42800b 0x1ee4410820a9953 0x330e3dc8836996f) (w 0x1b02664c0830485 0x18344d6861f090a 0x1f32669c1d90e6a 0x1ee440a47cd8f5a)))) (q (q (q (w 0x6447041e183c2 0x335e541801d0026 0xf0267dc7bd08cd 0xcd46e84cff9836) (w 0xc6c384863a9a1b 0x2454688c85b16be 0x124c3864d17923e 0x34660ec82fa8e1b)) (q (w 0x9124d2c73f1349 0x2ed2692c249006a 0x4fc1934bb58396 0x28ea694c7210e26) (w 0x25c0654a3b827e 0xa1a065c079192e 0x34e6204840b193a 0x2e3a3f5c7b10fd5))) (q (q (w 0x17145c34d4781ae 0x83c5d04d4f8b8e 0x29725d0c3231382 0x27564ea8a4d0abe) (w 0x28aa6a8c3d719f5 0x4542914a2b8eae 0x7ec6214d5b87e2 0x35ee3d18aa09887)) (q (w 0x1ab455087a318cd 0x319e55283b50d4e 0x35fe35386ad0f19 0x2a826bdcd7b1549) (w 0x2a8252aca550cee 0x189c6c84d818cf2 0x220420b4d8f822e 0x2f8448f4d91970e))))))) (q (q (q (q (q (q (w 0x262a5f0c57d0666 0x2bd4633498b9a6a 0x54c071815498cf 0x36b61018b9a9b4f) (w 0x2a826d7c7a919ad 0x2b9c5004db18cbe 0x1ab4392872b1552 0x262c50d47258d4e)) (q (w 0x1d4c2e185e114ea 0x1ab43cc879d0ea2 0x1ae458d498b8d52 0x2b9e34587648d73) (w 0x1e626d9c709138d 0x80c11a4db78e8e 0x35241934dbf8666 0x4fc1914d49864a))) (q (q (w 0x360e6c1861e9b8b 0x9845548c191afd 0x7de57281f684c3 0x1fc6bfc11502a9) (w 0x299c2d38dae9b8f 0x11e423a846f01fe 0x262c2d38a6688df 0x1ea44248a831582)) (q (w 0xb544b5846f05f2 0x1e3450d83570706 0x1a9c5e38ad50ea6 0x319c6db8aa51542) (w 0x35ea237c6ad0d52 0x1ab43548c671b6e 0x286c198846e88eb 0x2f1c50087250ea6)))) (q (q (q (w 0x2a9423a8aa904c2 0x319c35486ad1b6e 0x11d6204843c88df 0x8dc23cc84b05ed) (w 0x1c9639a81d905aa 0x14d24c5c7bd17d5 0x9c69b4aa18246 0x319e084814e97d7)) (q (w 0x542613c05f184d 0xf3a6e8c1330212 0x1e2a6ebc04101ca 0x28226ecc6a70d5a) (w 0x14bc18a4ddb89ea 0x9d430f4ddd893a 0x1d4457c4ddf84de 0x21ba57cc6a90d5a))) (q (q (w 0x75c11b486f807e 0x30462048c109bc3 0x3152037c7cd00dd 0xc5a3e6c4130256) (w 0x315642d8b5f199e 0x370a667c7150609 0x2d7c608406380c6 0x1b4c58d4c119582)) (q (w 0x2e7447688a49b87 0x18745dd843c91db 0x378e088814e9777 0xbda580cb0105ed) (w 0x2c026f2c1d90e6a 0x2f126f3c1d90e6a 0x1aa635486ad0ea6 0x110a356c35705f1))))) (q (q (q (q (w 0xb5c17b4bc599de 0xf6c2c28cf899df 0x76c1f186209bd3 0x814209849c9bd7) (w 0x20cc10087b4840b 0x264e10189929bdb 0x1e426ecc5a71bb1 0x143417c858106ae)) (q (w 0x82c3ef881a9bdf 0x37c61ab830c8417 0x37ba6f9c5af1b2d 0x247c48b87c91612) (w 0x1a9c4da84e90aa6 0xb5457a8aa50e56 0x35ee57a8d7a9bdf 0x3fc6f7426184c2))) (q (q (w 0x37cc6ec896b14ce 0x2a94198873d0d4e 0x35ec55446a795ea 0x28043548a1b0d4e) (w 0x29d2130ca8304c2 0x986541826115f2 0x98457a8d811549 0x2bd46d88aa48d4f)) (q (w 0x21bc12546a984c2 0x21c5ec8b2f1b4e 0x2a5c130865508de 0x295435389e50d52) (w 0x9861308af5154a 0x542237c7010c75 0x89c17b46a7822a 0x308413046a99736)))) (q (q (q (w 0x90a130caf5154a 0x14411a486f83a2 0x351a4b5c4170096 0x1cf451a8531009e) (w 0x2454560855309d2 0x8da4f2c8b1029a 0xec20edc02303b6 0x129c29b4a018bc2)) (q (w 0x295637285089437 0x119c1f3856719f1 0xd0c4224a6790f6 0x954417890c908b) (w 0x12a436a4a758d4a 0x1e7c11388a5093a 0xa4c47d8901198e 0x21ec1f38b1e8527))) (q (q (w 0x2a0e2b4890c893b 0x20ee41d88c30b2d 0x165a54bc74f1705 0x1a8c53a4aa588c2) (w 0x2aa646485ce94eb 0x22142338de9082d 0x142258fc7bd15f3 0x30862338b2f87c2)) (q (w 0x19445b186a119f5 0x21141704cf98406 0x2b7c4ab48458e0a 0x137c6598ac69af7) (w 0x6bc302879d02ca 0x360613085e11662 0x8cc11b828d0419 0x376602882329b63)))))) (q (q (q (q (q (w 0x32526f4c7a3153d 0xe9c3434def86fa 0x78c12782e08d0f 0x37d60fd864e9be7) (w 0x78c11a824d0419 0xf02126cdb1174e 0x1dbc4864df786fa 0x206c40a824c8edf)) (q (w 0x8ca6fcc7b10f72 0x20541018dbf174e 0x28826fdc7b91316 0x2e9c11a4dfd95ee) (w 0xa741ca4dff8466 0x9421c86e49c03 0x281c50089f89c07 0x23fa702c9ed12f2))) (q (q (w 0x1ee41704e07803a 0x381e0098e069c13 0x41c4704e0b9966 0x1d446a4e0d843a) (w 0x62c0a78153020e 0x3832707cdef1916 0x332c3ab832917ee 0x47c7074e0d85c6)) (q (w 0x381a708c615146a 0x30d40b5893f0ba6 0x27e44298a070c06 0x381e13086151c22) (w 0x30926c0c3a71b01 0x2532612c10f06f6 0x35ec69a86030bc2 0x30944b14e11984a)))) (q (q (q (w 0x31ec46e4e119c22 0x11ec009801d0252 0x178449f85d312f2 0x24e4304860309b2) (w 0x38444fc885312aa 0x28d408f8e07177a 0x14342c089151582 0x245c584850f0c2a)) (q (w 0x1ca42a984e9029a 0x2074126485384c2 0x24e64188b87101a 0x37fa5a7c10f169d) (w 0x932703c90d0622 0xab4143880d1046 0x24342b489389047 0x24e66fc80dd1046))) (q (q (w 0xa1c40a85691c0d 0x1b9401782329c0f 0x384670184090406 0x384e1ee840519f5) (w 0x384c3de87b91c0d 0x384470184e907ba 0x381e241804f0246 0x27b270acadf1bf9)) (q (w 0x381270ace1513de 0x48470bca4715ee 0x2e9c40687ad1c33 0x22c411a8233005e) (w 0x38647014e1b809e 0x22c470a81fb1c36 0x13c2418581023e 0x37dc28989909c2b))))) (q (q (q (q (w 0x27e457d89789c33 0xbc11b82b91c32 0x48c7038e030dca 0x22c43948e151a6a) (w 0x120c2c0891f105a 0x24545608531009e 0x13a439e8553029a 0xdec6ae4e15946a)) (q (w 0x9846bd810f0072 0x2cb40e68abc8073 0xe44f689550742 0xeac1df403984c2) (w 0x1f721d5c2610782 0xeaa55ec6810c22 0x36044f94e1b9a0e 0x386c4fc895512f2))) (q (q (w 0x1b9401782370572 0xe469a81231c0e 0x20b408f88b10e52 0x13c2418581123e) (w 0x53448a8ac10a62 0x28d4274873d0aa6 0x380c09180389b03 0x22c470a8bbd1b02)) (q (w 0x143c2418581023e 0x1ca448b8b090a1a 0x24545608531009e 0x13a439e8553029a) (w 0x2cfa429c853146a 0x37dc18283bb0eea 0x2dbc553837d164e 0x2434169853912d2)))) (q (q (q (w 0x214c35286a313fe 0x245c584850d0b02 0x154c0a689150e52 0x214e13084e90e7a) (w 0x7fe20781ff1635 0x24e26c0c33d1219 0xf7420284391c0e 0x120c56084e91562)) (q (w 0x2af454c4939809e 0x25c255eca8f14ae 0x325666c8c95184a 0x280a703c3a1064d) (w 0x160430a87a9192a 0x14e270ac58d0b16 0x35ee6bd8dfd05c6 0xbc448c891046d))) (q (q (w 0x35ec0918e030dca 0x20b408f88b119b2 0x13c2418581123e 0x53448a8ac10a62) (w 0x28d4274873d0aa6 0x367a70dc58d0b16 0x281c4aa8d9f8ee2 0x385449c8e1b1c3b)) (q (w 0x20b451a88b10e52 0x24545608531123e 0x13a439e8553029a 0x24e62c6858b0b02) (w 0x7446668e030465 0x37450c830b0622 0x2d3c087838905a6 0x27fc5538969121a)))))))))) (q (q (q (q (w 0x163449c86a50d46 0x120c02788530b16 0x2b04286850f0a62 0x24544168b09157e) (w 0x53451a891f122e 0x154c274873d0e52 0x2bdc54443899162 0x258c2c0859510a7)) (q (w 0x2b7a49cc2e30a72 0x24e443e8b4f823e 0x2ff249cc9f91426 0x288270ac26118a2) (w 0xdf470a4e1b95be 0x388610e864e9c3f 0x41c711c13b003d 0x332c6bd853917ee))) (q (q (w 0x160466c8dfd05c6 0xccc49c858d0b16 0x9926bdc389004e 0xca41cb839d0396) (w 0x3872193c261064e 0x16042c5858d1af6 0xe2401383331272 0x280c56f8a1c9af7)) (q (w 0x35ec43e87a9023e 0xe2401383331272 0x161c2c98cfa8713 0x8c676493981fa) (w 0x8c015823699db 0x1a94351890c9af7 0x3cc6cc8a349c3b 0x119a713c3891c4b)))) (q (q (q (w 0x31446304e2987ae 0xaec4194e2b86fa 0x38b6032814a8577 0x9ac17a4e2f846e) (w 0x9b411b4e3183a6 0x248c13a83689c67 0x37e271acabf0c46 0x366271bc02d07b6)) (q (w 0x9d43604d9981e6 0x38e60ec891305ea 0x142430782191245 0x10e42048db08433) (w 0x38f6061806e9c77 0x22c41358273046e 0x7ec0d682349c7f 0xe7c1db83230572))) (w 0x1cfca211322 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1900382778440186671201445867715959339278727740152667586564),(3,1491011),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(19,15099961385),(24,126033025614159698469126149),(27,70126110207823587592184006),(28,990874385017896988),(33,1049447026616762533),(34,1044962122512498852),(41,812120101089506725772176728081),(44,122060220211335),(45,135252212596911),(49,1108003719927357575),(55,21763099804354644795244548),(61,923348437818286213),(76,609138438605956388100018323558),(78,138554371571901),(80,1040432131183132807),(86,127008023060627),(87,1053941829479948433),(90,1031445275242733749),(100,104463336595593),(101,70729023415463032382406789),(104,222108194734179),(109,10404368998033204142103),(112,130869245464505973024653331),(120,118209647952019),(133,959382182505652371),(140,990909029500035205),(141,1013430327111630998),(161,100616656642183),(162,93091568025198314727579668),(164,1540159),(166,13872496536164938457144),(174,1130538760830238870),(179,9224371956933029240979),(180,1013430877135978650),(181,15101296847),(183,125908377215123),(197,13490364549),(199,15101198543),(201,544759510679549846363074347148),(209,19608019637851744244579809760379093014),(211,3189150858733424164177580376726053472253952017),(214,1228809),(223,1556541),(224,8781695141208258961583),(225,139104731644087),(226,16980492471),(227,139103322087612),(237,732891939054749633958316777477),(240,247607956756593339174915981316),(241,10773348927599370608644),(242,218259904036963),(245,12751593567),(250,810742502202318980),(251,68916630976875698041798824),(252,1026919682631049348),(255,144296839210555928168030771995941166981159),(258,108203325431501441642864647),(261,262474118076930293647676858374),(262,10847144912193109417990),(264,123159597981865),(265,1067469673342738564),(268,312068967779598778019535041868429639402205318488694825),(271,609136625549358428175966994566),(272,1035923583082487942),(273,1035927981531652230),(280,516157),(284,711654512695975969),(285,69823804902881143901438114),(287,963880279541031001),(294,27041058897632974585024688894688022616954728660996),(297,9335079442970970398868),(299,3910993503941141299230),(304,235),(315,1026918033095172228),(320,810740302977540228),(323,224307217989731),(329,305334548513822493536744948480543340992277428457316393),(336,130870278536229392593764366),(341,11812593831),(342,213861857525859),(344,1556529),(346,16040902799),(347,125352446599209),(349,119687567112827634096349201),(368,14905230450026009223186),(371,109957673000977),(374,837769598330101906),(378,11363464596172608667668),(383,1116974629257904180),(385,1108007568822427783),(394,11437260579666835849238),(398,11437841544018766643222),(400,105014636109975),(401,104465886920854),(403,1107986125593870486),(405,216060880781411),(419,124826092160020613624643610),(424,125359158239381),(441,8633927506343123763357),(443,9335106447525364908189),(450,3481969),(451,139100369068205),(452,3407744426338527382975780057587732),(453,9150634525732254580777),(460,1053947327709200543),(463,49186547476772801583187163324984139806),(465,14027448510),(468,609137228241178122638452768916),(469,12148146338),(472,139103120580767),(481,7933032307332180639879),(484,120960709206197),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,107598567378292547061915721),(498,487333532955966191557898434356806246760452),(499,11953940561512800755716),(500,959379434061930644),(510,954875284611965060),(511,1026932878649892996),(512,1121518367436087446),(520,108202698242201285713911815),(522,12027664488512367419398),(523,12027736546106405347334),(531,1121518367436087431),(533,963883583378350214),(534,1035941177416278150),(535,1035945575865442438),(561,139102516814029),(563,15053020595190753755202),(565,923326993851793540),(567,108203399286036679835312166),(568,932334193106534532),(570,812120101642945084477869203524),(571,986377388634980484),(572,89767022021258084362895396),(573,119860593524899),(587,887303695062114436),(590,305332904335624061228803439924465373075512479265079300),(600,129661352860747545828704270),(614,215421516141055859897210675204),(617,831924723608170158329017245737),(621,139104999022653),(625,123159329702032),(626,1071984270166769830),(633,762606126775057607192802918405),(639,936859236700815493),(640,981902380739747986),(645,12544200349672429617172),(649,1441951),(665,12617996333166656798742),(668,12148162717),(674,122060220711062),(675,8523395679379461947524),(677,1013428127551529110),(693,102762974739760578751537172),(695,1270082716897075218),(696,126035018123768025208995866),(700,14429520007),(702,13872496534515737878569),(730,16980287645),(733,1135030266232471708),(736,9335097462319832539309),(749,15053034108739421585474),(751,124824616379946375282081811),(757,16980304031),(768,139104999809221),(775,107598382910851808959569961),(777,15436906723),(787,1212551),(788,139104194715838),(801,1126028015450906802),(803,131404995559591),(806,125906229469331),(808,13208364209366676987945),(825,1108007568822427798),(834,70126147096801536703266948),(835,139103724880031),(844,118209782136967),(851,117108055801989),(852,3457034753256759033989256753841620892648874025),(853,16980418733),(854,93094261502034655320621076),(857,108505445994246182942326806),(860,20771479616327491572077834781940203566),(861,126035128849273411341033549),(863,13429734148748914294828),(864,13429788193594314162220),(865,13429788191944442740780),(869,130307430383788),(870,138554371571884),(874,1648379043718479918),(875,1648378493358686254),(880,131407076245678),(882,247610980104290664207699984388),(894,118211594543302),(895,8560320698775009263749),(902,139101979844796),(914,2109620680803662948188856632287240),(924,117111478722729),(943,959377233696587923),(951,68629589682920954548049281259753914418),(970,1053947328447479970),(974,15973728446),(975,36573991003988746660413476),(982,1751936540138848260),(983,3481897),(984,1769950938648330244),(985,125906229543045),(986,1787965337157812228),(987,16980222140),(988,1823994134176776196),(989,3318039),(990,1842008532686258180),(991,1121524414615560360),(992,129660319644891343849947155),(993,9224412492627606724791),(994,2089320948503085798942478038278166),(995,3514653),(996,3547445),(997,1022566885453503851782761398294),(998,59489889687644719326815724926044258311),(1002,3166850113202627131669033295454382120826470417),(1003,3481873),(1004,3547409),(1005,1751958533056086060),(1006,1044962122311188646),(1007,1769972931565568044),(1008,14646976032994075500562),(1010,3252501),(1012,3318037),(1013,19949268407121976427069444),(1015,125906632220841),(1016,3186971),(1019,3318043),(1020,2474681780119004701627357191184404),(1021,3416349),(1022,819742001116930071),(1023,81921133150260),(1024,3547421),(1025,124807187701924),(1026,3514655),(1027,3547423),(1031,3219749),(1032,3252517),(1033,3285285),(1035,3350821),(1036,3186983),(1038,3252519),(1039,3285287),(1041,3300651863796856767695184347217052782416674820),(1044,1108016912255041711),(1045,1107986125795221654),(1046,3547433),(1047,14757656497436332810258),(1048,14352044320389790793794),(1049,1783483730447679532),(1050,14499618272979467206722),(1051,1819512527466643500),(1052,307042983687456031321362907180),(1053,2515281263158786803703400460992540),(1054,33853833920188962826453008),(1057,14942340130748496445506),(1058,68629589608636693250689688603432738834),(1059,8117526758669507674244),(1061,2531625),(1064,2109620692288900960889202582781972),(1065,1008927274957766752),(1069,3547447),(1070,1139537164461859022),(1074,3350845),(1077,127555094257828),(1078,3350847),(1079,792726454290939941),(1080,3187015),(1082,93696104726487173115076646),(1083,3285317),(1084,3318085),(1086,36573474445607390108893204),(1088,3252551),(1089,3285319),(1093,99438502491269246541676566),(1094,3514697),(1096,89467447095659424043532296),(1097,15503646895),(1098,93998336402091954316001318),(1099,126035018231867610875183154),(1100,1801508028924248122),(1101,1837536825943212090),(1102,756685010740740136),(1106,108203214782563847118823462),(1107,103065538357668497993728060),(1109,3514709),(1111,2924887),(1112,67),(1114,1906761930002459846718472539512863),(1117,1026900988382969956),(1118,900800198816596040),(1119,1040435979809628310),(1125,954843394345042004),(1129,3514721),(1130,1134987379439861884),(1132,80273342496880),(1133,963850593599782998),(1134,819735405523927094),(1135,1035908187637710950),(1136,1008886589873487968),(1138,2810167),(1139,3481957),(1140,14429905044),(1142,19608344260406572546786495825784938534),(1144,3481959),(1151,810728206269186100),(1154,99517749108884),(1155,657604719426961424),(1158,124826092412252981700476978),(1159,139103925887138),(1160,8486470663287281696936),(1161,7221300422609028972431230869250068),(1164,123709488251030),(1168,1022571721747150195846537592854),(1169,1032473428561865710277509947433),(1170,8412530547011919970441),(1171,1117012568181407864),(1172,1116993323036344440),(1174,3416445),(1175,8560329705973257527462),(1176,963870386419851397),(1178,8560329705973257527465),(1180,2150165700526935801809428260470790),(1181,137455464095903),(1182,103669742742809814099181590),(1183,1053966022829768839),(1184,900799097895395409),(1191,933433389199311043900706537479),(1196,13490380935),(1197,1139548160584810669),(1205,54172044679000361373051270024059551785),(1209,8634076126230607134882),(1213,12818235422),(1214,139104798671029),(1215,711649014467035166),(1218,83021986971678),(1221,252563344724350999821138575364),(1225,56830784621826346681037256820187799574),(1227,76472675621901303900979272),(1229,70126110207819738898407560),(1231,1139548159980830924),(1233,40878466961410820634091620507504132230),(1234,113643491678315717419524149),(1236,123314344747336099095494722),(1238,107598235332395619655786537),(1240,299616552156315041901262053417),(1242,7626485628130126933109549048455221),(1244,2821208983888179509052604793894511934878162985),(1246,127005875388585),(1248,8633900483095957880982),(1249,136354877857879),(1251,886400735498763035597200875593),(1253,886400735498763035597402202185),(1257,1139534964633034930),(1258,963886881912594521),(1266,20106683039604657009821004865397235716),(1271,12282282134),(1272,125358553636981),(1277,1026919679208005684),(1280,139103321907359),(1284,1139534415078768836),(1285,9335079445719749468308),(1290,1026920778719633462),(1293,846786653688156478197937594390),(1297,139104060448981),(1298,65969876167093161339265914265216925700),(1300,122407650373614628820762655),(1301,1040432131183288470),(1302,125357748330601),(1304,1135032458745421929),(1305,117110136520868),(1306,36573843389496063554945046),(1307,76473782489606575007170732),(1308,126451958227045),(1309,122060220833975),(1310,1139536065151082644),(1312,76473782530140620854042834),(1314,135252212514960),(1315,1134975279442591774),(1316,1139536065151541458),(1320,2352974934330993490893130210467860),(1322,31058203372631436463359943398578107975207581958148),(1331,37272083036530407170863817060828954498457099845636),(1338,8377625554007159994497039079997458),(1345,1022574140041488767624826994738),(1355,139104194715870),(1360,846786653651262990050518294547),(1362,105181121531399714988720156),(1364,14757827656764711616542),(1368,103366958043230825345597513),(1369,103366958043227526810714191),(1370,1008923978503233625),(1371,1044935730206638215),(1372,103367511432038939215175702),(1373,128655679652002),(1374,7305658312306623021128),(1375,3416421),(1376,3383639),(1377,2810185),(1378,3383607),(1379,131401304367238),(1380,15973728467),(1381,12617996333166656643094),(1382,9150620954450769551431),(1383,824257697989820468),(1384,93696104730989123407880214),(1385,93694961032856553415680031),(1386,16980476124),(1387,13208332683068834390054),(1388,113945612209534162084184086),(1389,14430150815),(1390,1139531664621674661),(1391,12282405014),(1392,13490266262),(1393,103366367693365725098336287),(1394,959382182841196677),(1395,16711983305),(1396,139104731250799),(1397,108203214782563847118823494),(1398,16980345020),(1399,1130534910794539170),(1400,16711753897),(1401,15101255888),(1402,249),(1403,16980345013),(1404,305332904335624061228844036931020502881422935216111622),(1405,15101296799),(1406,1107994922022486151),(1407,954862087519248519),(1408,93998262389909286474367012),(1409,100616455315606),(1410,7221379649562506678158902086107156),(1411,262472306053458110236139733022),(1412,3416405),(1413,8707894651363880632489),(1414,11363739315200122454036),(1415,103366958002694580072947734),(1416,1013427028241260745),(1417,16980476092),(1418,981901280825409620),(1419,135802303979668),(1420,1053944579265732770),(1421,262470492037476332793191841836),(1422,2040023),(1423,2084287482279466974150674265009126922931715168237604880388),(1424,128654673019042),(1425,10537205893),(1426,7933005284632488460420),(1427,139104999932085),(1428,116560044392478),(1429,120960709206164),(1430,104465887019158),(1431,841834289289484093616735010893),(1432,123705729663118),(1433,9335106443127452672165),(1434,1540279),(1435,9261265428585760825506),(1436,2084287482279466971426255273293812275740530572418982395908),(1437,76473192157747075364536482),(1438,1044947826982305928),(1439,1053947328648847525),(1440,3416373),(1441,1116972980930379896),(1442,2793781),(1443,103065206019002957306298388),(1444,19275591001400993670928681107156402196),(1445,103065206253218178899132484),(1446,19275915559573569796066474858350149652),(1447,12282404887),(1448,855784546259771542),(1449,1785062519713513823478733091405844),(1450,2040040),(1451,127554691555464),(1452,139102986403949),(1453,3088725),(1454,954849442665644116),(1455,3383655),(1456,2941285),(1457,93696104843579114092019731),(1458,107900983300638041969311782),(1459,100617260679318),(1460,139103322153148),(1461,1648378493358686247),(1462,1040435979809603750),(1463,102763306749625409193877524),(1464,1134986279256465449),(1465,954842291477291049),(1466,36572293687334791498874900),(1467,812122821762932697843544236040),(1468,14429905059),(1469,2393611563733162676467502080507924),(1470,16979984541),(1471,8560320698775009566884),(1472,93091568128783305247465492),(1473,139104731644126),(1474,1053939081371992223),(1475,14610298737421724516418),(1476,76170960756909156876255428),(1477,9298226493818341236872),(1478,9335106447525834768546),(1479,19949194611137382822494212),(1480,93091568025198314727579684),(1481,2150183033198643116711202311913476),(1482,100617461989524),(1483,9335097462319832735940),(1484,99517748903997),(1485,93696104730989123407880230),(1486,732891939054749636707565772838),(1487,732894659137843769623208861734),(1488,70729171034457117501440150),(1489,102762273731957281459183645),(1490,56831149707673279064043743775665086472),(1491,10773348927599706152964),(1492,138000387637410),(1493,103669742715787666243502102),(1494,1053939080700879005),(1495,102762421323925919114084425),(1496,103366375415972),(1497,103367511432038389325045782),(1498,8634116660276118233255),(1499,1053946228801650850),(1500,12147892357),(1501,19275996696640531701773554442528407620),(1502,102763306898245296610058260),(1503,3481929),(1504,14429888659),(1505,1785067471473744751977227037753366),(1506,113945095817806883876028424),(1507,139104731644094),(1508,732891031327367257607480066056),(1509,1031445275242299525),(1510,1040455223679312073),(1511,1053945679179956369),(1512,139102651064477),(1513,1228821),(1514,102764192319445585512538194),(1515,1108007568553975958),(1516,13490266260),(1517,12282364079),(1518,1044961022799618212),(1519,1013431976714690759),(1520,2454429084098647300345526502080548),(1521,118211795779732),(1522,1335416),(1523,990909030103941189),(1524,9335124486663490076834),(1525,15100870713),(1526,1053946778557366417),(1527,841837009925958029095454613524),(1528,959382179284066437),(1529,1139539363954598050),(1530,128655478243473),(1531,103366241173637),(1532,16912425057),(1533,812122821762932697843678453768),(1534,9335106468966311461026),(1535,138550545686580),(1536,118211795779765),(1537,8634089656273022886021),(1538,117112082432133),(1539,131404391579792),(1540,1035941177416278153),(1541,1108009218089869510),(1542,138549740380200),(1543,1053947328313180308),(1544,8376927351593283010995480424947750),(1545,2810153),(1546,103669226170917107970375688),(1547,673463562728653939856134774792),(1548,103915996954748),(1549,1053946228331790493),(1550,389300641935207681905832873525591345864708),(1551,102762421305909871135719444),(1552,4549814823795215721574560501564762505005875266),(1553,1135043453593198689),(1554,1026941673467609245),(1555,1368199),(1556,103065279950113134065795094),(1557,287233222348656069942127542292),(1558,12148162693),(1559,1053942929931124893),(1560,940872213290279999756806357052),(1561,123709823754441),(1562,139103322087625),(1563,15101296735),(1564,72241878047169870420320452),(1565,1071984270166999238),(1566,123709018448029),(1567,123709756727453),(1568,2150190453584585897409895756611588),(1569,9076870067985173766183),(1570,117659958976631),(1571,2040039),(1572,1228933),(1573,16711999717),(1574,1139539361270186146),(1575,15906341037),(1576,12617949347),(1577,102763306749625409194074141),(1578,71952842199210164903807937833893027878),(1579,136353804632183),(1580,13909268418326325411862),(1581,12282380454),(1582,103366240837765),(1583,1135011022027219100),(1584,139100368945300),(1585,9076843046387410083975),(1586,1139546510713127093),(1587,14295416979),(1588,963880278937100359),(1589,959376683940782227),(1590,123153691910240),(1591,846786653983331405525146026057),(1592,1071983718196297894),(1593,130307229089997),(1594,130307229188301),(1595,1126035159524974767),(1596,137455463809199),(1597,128655142699165),(1598,1116992775226073129),(1599,1116992766971650089),(1600,15100272733),(1601,109959283810345),(1602,9297978755151536250903),(1603,9335115476717939490980),(1604,74357571982420976646504607),(1605,9298185943824139460677),(1606,7896021713497137275014),(1607,125355601207437),(1608,25390246441303524251942918),(1609,139104731513022),(1610,8412706189046654664732),(1611,1053944579265675409),(1612,13208332683068297371689),(1613,1040457421293019305),(1614,15089819494550180372486),(1615,1116994974048518160),(1616,93696104730989123407626259),(1617,1117018059497611305),(1618,139103120842942),(1619,136347831435361),(1620,1116979029250982008),(1621,9150589481488167305336),(1622,9335169512214873211000),(1623,93696104825568014184669206),(1624,139102986404027),(1625,8634089656273023344775),(1626,7674777890300112208007),(1627,252559716987521837668862312452),(1628,118211594543305),(1629,9335169511116435325048),(1630,1139527817807634633),(1631,767558489734897463723628347399),(1632,126451958227017),(1633,262463237744553761983627837444),(1634,881448370804924729784841445381),(1635,13429788193594314162225),(1636,792726454291169425),(1637,103366375415956),(1638,13134604256868827963428),(1639,135802303979684),(1640,11437233557518913232918),(1641,60487094653075555714904357878188310569),(1642,1139510223473770644),(1643,1008926177124515936),(1644,103915996545052),(1645,139100503318676),(1646,93698798207825464135139366),(1647,1432212305697161246),(1648,107598678076773038438522948),(1649,139100503318692),(1650,107598678058756989990314020),(1651,56830784658964547859598668365763633174),(1652,120958426775659),(1653,108312969494662),(1654,89464347826474012186419205),(1655,93091568025199964062130212),(1656,76170591758968490734878868),(1657,108505556953967340825542712),(1658,579421832775745762476176982148),(1659,981902380337037398),(1660,2194765594839553207262495396354352888779693438820270784516),(1661,262470492037476332790507159556),(1662,8412674679794329354372),(1663,1053939081506209949),(1664,2941239),(1665,9224480044422792798398),(1666,138000857333908),(1667,12148039708),(1668,108202698242201285109932073),(1669,119860593524848),(1670,930967483902603376592316440617),(1671,1126035162209697998),(1672,71952842199211978329579463414175285270),(1673,76473782516625421978943650),(1674,14698602694),(1675,7646760607675248525644175455338518),(1676,762606126775057607192803090452),(1677,122608969900183),(1678,123709957988553),(1679,123708951306399),(1680,64080447947945132453707920),(1681,756671264898752552),(1682,1044931881915957381),(1683,1026913082138239016),(1684,118211661512887),(1685,92367097700392),(1686,7785431311700773118084),(1687,1035950523265114246),(1688,10671497351),(1689,11275083816),(1690,103367622112502831582208031),(1691,11274756136),(1692,2028486098790218399601680219283477),(1693,16980099229),(1694,139103120638135),(1695,1540255),(1696,1062977070912282820),(1697,1108003720128938134),(1698,103366958029716727928627222),(1699,19949194611138482535448580),(1700,74357424264358147099312296),(1701,1053964369468317853),(1702,139104932839614),(1703,119687567288493311217205314),(1704,17614096571487847391846150224063021060),(1705,1031445275242807497),(1706,122058542817455),(1707,102762421346446116274118676),(1708,107598678099293235598630948),(1709,120960574890117),(1710,1053945679045681300),(1711,3088695),(1712,120960574963845),(1713,15101288603),(1714,1031441426750709908),(1715,887312492832915590),(1716,130856984756383),(1717,103065206037019005284663316),(1718,2454411748102172688156673689665565),(1719,12027736547755672788998),(1720,999903582626242710),(1721,1044962122311262409),(1722,1031427680908943508),(1723,1013430876867518663),(1724,1013430876867518665),(1725,89464347826477860678443013),(1726,130856984895678),(1727,14295302277),(1728,1022574140041488761575499587634),(1729,19275996696640531701629421660118761508),(1730,1108003719927611575),(1731,123709488226505),(1732,881448370657337264749968695332),(1733,123709957988497),(1734,762606126184779812882075762717),(1735,14295728309),(1736,2150187984958800258232302042628102),(1737,1040449725517054102),(1738,103371385356380809277882390),(1739,139104060407965),(1740,188437),(1741,1212425),(1742,110512261218452),(1743,16980344989),(1744,2924853),(1745,1108003719927685270),(1746,127005875388591),(1747,1204360),(1748,11342610565),(1749,127008023134415),(1750,767558491468922935149192454185),(1751,8265123243004034752625),(1752,49187399129987718734583325122975825926),(1753,886400735498763035596462563379),(1754,1013427027905642644),(1755,137455665529022),(1756,1108007568553951367),(1757,130307430326444),(1758,122060220711047),(1759,732897077100375133605813624840),(1760,574473397570472581674774593668),(1761,18777597050402363529304283675741339692),(1762,118210252169382),(1763,14295834757),(1764,1139528917520589001),(1765,762608847411554062319732629524),(1766,13490110599),(1767,139102986592444),(1768,118211795378312),(1769,139102516584610),(1770,8560329692229227577479),(1771,7342691439533838475398),(1772,732891937947944985687117332487),(1773,1139534415213011140),(1774,487335859470047153388454588490772243734566),(1775,107598678058756990325727277),(1776,732891937394529156525574914053),(1777,14295474326),(1778,93091014622876103306788905),(1779,93997708987587075187818537),(1780,8389599339),(1781,881448370657337264749968433157),(1782,17613609726801645310645872814238875652),(1783,1139536064815734952),(1784,99516809379901),(1785,8194816467083355486296141260275716),(1786,9076843046387410583591),(1787,16980025520),(1788,27038940068223849971639433251896972408795800059908),(1789,14864918715068613578626907388470250913905259579565629279092740),(1790,990891985727356982),(1791,49187358565167906968323662714765377540),(1792,1432205708627492894),(1793,247610980067397176060280905734),(1794,6641386365669414961182),(1795,135252212596886),(1796,163425616602537183589726994436),(1797,4746640986166338136201148935602228),(1798,69823731070867204125933664),(1799,564567155512690251850559692869),(1800,221502997050040155056564727992885249834809685857943558),(1801,144294679154210597108698960016868626284550),(1802,1139536062668251304),(1803,8117125891566179090462),(1804,99517614489630),(1805,1135006621967024182),(1806,15237542093418975084594),(1807,139103523217576),(1808,74357498236005667501957255),(1809,6752210975542492561436),(1810,36573843389496063554945045),(1811,3407744426338527382975780326113321),(1812,1010191111911886874112713859138),(1813,16980025492),(1814,10067542025),(1815,732905843435885322303153971236),(1816,93089354384380423227908116),(1817,732893450322704615037775151112),(1818,38093910109477355052484940975734494027440762159132),(1819,1814552551742417823244232116143320305172311683000984207366),(1820,4059220239400861961971591082811895098812735508),(1821,3300910478727759944180449990833265700547887110),(1822,3033010249321970167507165673436066461463396356),(1823,1814678264449886429630551963984624577059749229990474989572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c22c3c58706d1 0x8cc41981ff103a 0x2acc5588b9283ff 0x8d414c86f09c83) (w 0x20dc3d58299857a 0x161448686c305ae 0x384c21980d10ad2 0x74c70186e50812)) (q (w 0x13a439e872903b2 0xe1448f882d122a 0x120c19a814d1236 0x1ef449b88fb0f72) (w 0x5ec0bb81a49c87 0x20dc1b48297052a 0x38e46ef86ef173e 0xb5c3c186e51226))) (q (q (w 0xbec17a8e3b0e12 0x23ec430881b1c86 0x1ef43da87b10f72 0x201c41688b10fd6) (w 0x120c55f891f0f92 0x245c584850d0a1e 0x2b04298804f0e52 0x1cf42a9814d122a)) (q (w 0x5ee19a8a3509d2 0xd5c3c18aed073d 0xcd416c812105f2 0x161a1cfc581023e) (w 0xa343ed81ff10be 0x8dc16b87831c62 0x9417d82f50466 0x120c458817b03ae)))) (q (q (q (w 0x2b04298839f009e 0x1434287873d122a 0x13a42a989171612 0x53448f882d0f92) (w 0x5ee3948335146a 0x38743a982d31c0d 0x245439e817b1432 0xcd40a68a35023e)) (q (w 0x381a0bdc4e90e52 0x10141f3439f8ea6 0x2304461883110ee 0x3422c3c4830b2e) (w 0x1e0e20284091086 0x2e4c439840f0559 0x1e04486878307ce 0x1dba43bc4830b0e))) (q (q (w 0x1dbe20287831086 0x1bc20bdc17b0711 0x94422286d70456 0x165c44d84890902) (w 0x24343be85690f56 0x13a420284091a72 0x24dc48088c501fe 0x342461c2f10a0e)) (q (w 0x1df424e890d081e 0x255a24ec4e90b22 0xaf44194b9f8706 0x122436142bd8582) (w 0x16442c28b868583 0xaee15f82ba9c77 0x26fc50c8c7b12d1 0xa6441942bf84c2))))) (q (q (q (q (w 0x1da43b687ab0d86 0x34e41eb8b87121a 0x13a420284390866 0x1bc2361c2f103a6) (w 0x390e15e88330da6 0x39160bd83351c49 0xaec146806f0465 0x391e45887b51066)) (q (w 0x36c2677c35b19dd 0x10e471b4e4980de 0xd743c34e378812 0x38940bd4e4b8ed6) (w 0x39366368a889c4b 0x9c50989f919b6 0x5ec0798e451c4a 0x2a9622d8aa482f7))) (q (q (w 0xa5e14a82970349 0x8bc148828f0349 0xa46403882d052e 0x8ba14bce3d0469) (w 0x38964588c411c8e 0x248c4c587851549 0x2afc283860f135a 0x3274462810101fe)) (q (w 0xa5e45882968f0b 0xa7414f81b50349 0x310411a88a500de 0x20cc230815b1316) (w 0x2a0a14fc8b10f6a 0x7642418e1301a2 0x154c586850d0a1e 0x1cf427482d51c3a)))) (q (q (q (w 0x1112452c4090e52 0x20ca541cb9b0452 0x1b9271ec22f03fa 0x3916286850f0906) (w 0x295622d8aa514a9 0x7644614e4f9316 0x394619e889a9187 0x1d3c6fa4e538ad2)) (q (w 0x38d434e8a9d10ea 0x182c69c86151372 0x230c17b8e53121a 0x154c3ad85071c76) (w 0x1f2442d89171162 0xe1448e888d123e 0xb5470e84031236 0x13a4199814d122a))) (q (q (w 0x10c443087290e7a 0x1a7607f8409080a 0x7f4135833d1065 0x8cc11b82f7121a) (w 0x2ebc21c86c301a2 0x1024452869d0a12 0x247c3e4882d0aa6 0x246c1c289171612)) (q (w 0x53448a82d51c3a 0x1ca439e84e90666 0x24dc47d87b90f6a 0x391234ec8b10f7a) (w 0x1b0e3948b0d03b2 0xe3c1588e2d1b7d 0x1274552898b1b5a 0xb5470e882d10b6)))))) (q (q (q (q (q (w 0x1ee4394873d122a 0x3fc07987bd118a 0x245c584869d0d86 0xccc0a6891f0f92) (w 0x76427485531162 0x2ac1588296893b 0x38743d58e4304a2 0x1f4c3de89370e7a)) (q (w 0x22c43da880b037a 0xa7400247d3871e 0x1e1c380876b0c76 0x262c1018dad0fa6) (w 0x116c23f8485090e 0xbcc24e85090dca 0x4a408f81d903a6 0x24b43ec882d10b6))) (q (q (w 0x387448d838516be 0x1ca439e891505aa 0x2c2434e86c301fe 0x53448f87c9122e) (w 0x22c4091812b0666 0x8ba24ec4e90aa6 0x393a3e9c875057a 0x1ed43d587d30406)) (q (w 0x1f4e3de8937118a 0xd844868e2501a1 0x38743e9877f06b6 0x1f4e45887b905aa) (w 0xe9c4c882531299 0x16bc4a648c3877a 0x261a6dfc3a71322 0xef44618dbf074e)))) (q (q (q (w 0x243430b86f10572 0xd5c3d58369067a 0x391c71e48c38c2a 0x12ac71f88c306b6) (w 0x14244c58d6f0952 0xbdc3e9878507ca 0x3cc07f81bd093a 0x202c430869d0d86)) (q (w 0x1ef43da8885126e 0x4a409188b10aa6 0x1f24416885b0256 0x245c584891f0fb2) (w 0x387448d838516be 0xccc0a6891505aa 0x1276394873d09d2 0x1a7608081d71619))) (q (q (w 0x226c24083411505 0x231428385690b2e 0xa3c11a456981fe 0x1db400281fd1736) (w 0x142421c83d708ce 0xb5427481d30ad2 0x10e411b4569880a 0x394c1b4850904d6)) (q (w 0x13a42b482f7067a 0x14222b4c0ff05aa 0x15a471d87691c52 0xb5470e8d39121a) (w 0x15a6202886109d2 0x1b0e3de88c514a9 0x391a14dc29b0155 0x20ca135c26b10ea))))) (q (q (q (q (w 0x1a7424e4785851e 0xccc0a6891f0f92 0x27f43a7893a893b 0x27e23e9c9f912f2) (w 0x1b54328480b90a6 0x214e3de89011316 0xc5c52ac3411219 0x14c424e8e269507)) (q (w 0x154c0a689151582 0xccc51a84e90e7a 0x392c419417b82f6 0x8d40ea861b03fa) (w 0x27fa24ece2d046e 0xcfc0c14ce999d2 0xaec16d8875062e 0x37ec101806f017a))) (q (q (w 0x1b9422d84871316 0x22c43da83330a0e 0xcfe1b58346817b 0xd1e4b48d9f154d) (w 0xb643b78d8105f1 0xdae27487831c26 0xb543a78e071431 0x21d670e8a9505a6)) (q (w 0x26a464e836b0a1d 0x101427485830b12 0x36666cc850c9b03 0x22c439488751b02) (w 0x2c2448f87c9023e 0x154c298804f122e 0x2b045588a350e7a 0x13a419a814d122a)))) (q (q (q (w 0x380c6f048758f4a 0x39040684ab18dca 0xda419e8e1d121a 0x21ec43c81d310ca) (w 0xb641f382f905f6 0x28626c0cac10006 0x7ec14681ff16ce 0xbec11982d305ae)) (q (w 0x2ac40eb869d1c62 0x141c6c086e51c06 0x20b408f88b10e52 0x2c245d1891f0f92) (w 0x2b04298804f122e 0x1cf42a9814d122a 0x21d419a8a3509d2 0x8320ffc5890b06))) (q (q (w 0xbc40af822f0522 0x6920afc82d05ae 0x243444d83450682 0x1fac2fc880702be) (w 0x1ec440d87b50fe6 0x2af20afc8b101ae 0x2e6c16081fb0de2 0x243444d8341049e)) (q (w 0x12ac068815f05aa 0xcd455984a30952 0x23ec3dc840310b6 0x2b04298804f01ae) (w 0x39220afc8b10e7a 0x1ed416b82f10576 0xa4645887b11036 0xd141a085f90349))))))) (q (q (q (q (q (q (w 0x1fac148890d1136 0x22c406b87b901a2 0x394c1a086a8834b 0x69416a890d1136) (w 0x2acc255815f01a2 0x32743dc83471352 0x7fc28780d70202 0x22c439485810b06)) (q (w 0x1f24403882d10b6 0x2e8c48d8385123e 0x14c402789171612 0x154c0a689151582) (w 0xcd451a84e90e7a 0x366451a415f90ea 0x1ca427489171612 0x57c19a814d0aa6))) (q (q (w 0x2d9c50e415f82f6 0x5ec3d2815e834b 0x7fe5938a0282bf 0x34ea148c15f1c4d) (w 0x2872160ca4712f6 0xd1650182f199b6 0x4ec09881f311a9 0x2a4c5108e1b172a)) (q (w 0x1ea41a28347940e 0x3cc14883330f4a 0x57e0bd815f0712 0xb5c3da886106d1) (w 0x162c1f1827505b2 0x143c48982fb05ea 0x2e8c19a88b10a1a 0x1b02148c72903b2)))) (q (q (q (w 0x183c49182750f52 0x327447d85890a0e 0x28d402782911162 0x1cf448a8ac10a62) (w 0x154c48f87c91612 0x53448b8abf09d2 0xa4c6d84345866a 0xb4c0d24369846e)) (q (w 0x2e7413a81fb05ee 0x35bc05f879f19a6 0xda403781b90bfa 0x20b408f83350fd6) (w 0x23ec44281d90f92 0x22c402787b11036 0x168c2db8d0a817f 0x1284556896d04a6))) (q (q (w 0xf9417b898b06ae 0x2d7c30a80bf05aa 0x3cc5d1891d11a6 0x40407c88b1193a) (w 0x14c451a804f0522 0x1f2439e89151582 0x76455f891f105a 0xd1428483e1175e)) (q (w 0x53448b8b0902f6 0x154c39484e9066a 0x1e940bd87a902be 0x36c19f40bf82f6) (w 0x219410681290626 0x23dc47d87f11032 0xa340278cc71072 0x1c0430687a904da))))) (q (q (q (q (w 0x37ac66282330e12 0x2794011802b03b6 0x1ca42c185890b1a 0x2fc1c4815f02f6) (w 0x2afc48f882d146a 0x24545608531122e 0x13a439e8553029a 0x2346ef818281b7)) (q (w 0x56c486876d053e 0x13443068293108a 0x17f42518d6f08ce 0x2d7c3f58a75036e) (w 0x2284442800b0f72 0x696458804f0f7a 0x280c0dcc37d0619 0x8360e881db955a))) (q (q (w 0x9840ed81c91641 0xae414682c504ce 0x1bc10682370466 0x3cc6b785fd0376) (w 0x1ed442087bd110a 0xf8c4f288b1009e 0x36c5848baf0a12 0x24744698ac10a62)) (q (w 0x35c48f882d122e 0x2fc0a689150712 0x13a42a9817b02be 0x76e51a87290e7a) (w 0x280c106cc190619 0x214c5f0828b03a2 0x76c55982930406 0x201c41680f3034a)))) (q (q (q (w 0x2d7c55f891f1002 0x5ec5d7891d11a6 0xf8c3de89e507c2 0x245c58480db0a12) (w 0x14c4027815f0e52 0x154c0a689151582 0x35c45884e90e7a 0x1ea405f8389146a)) (q (w 0x13e0bd87a502f6 0x1ea450182f11559 0x2fc1c480f302f6 0x5ec3d2804f0666) (w 0x1d4c3ca8c92809f 0x1e2c4e28a1d0d8e 0xdaa05fc2610ee2 0x102c70940db8816))) (q (q (w 0x49c64e415f87ae 0xf5c0af84670a6e 0x172c0bdc0f909d2 0xec44c341a58b9a) (w 0x12c6ec41db9426 0x3274093853704db 0x13a42e685cb08ce 0x2afc584821884eb)) (q (w 0x28741d8898c8433 0x13a410c83e104ea 0x76466685c31162 0x154c39e8729157e) (w 0x2b0448f882d122e 0x86619a814d122a 0x14dc02680490465 0x2fc547426d84da)))))) (q (q (q (q (q (w 0x13a42868581155a 0x31ec4b640bf8b86 0xa3613089c5143a 0x23e205fc0bf01fe) (w 0xf8c16c8e390f6a 0x143428782fb19ca 0x864556429183b2 0x2b040ec826d0522)) (q (w 0x13c48a882d017e 0x245c5848abf0e7a 0xcd40a6891f0f92 0x1ca427485531162) (w 0x18c401d8280817f 0x8661d08c928077 0x49c29b42818ea6 0xb645c987bd01b6))) (q (q (w 0x13a417a82f903ae 0x2882148c4671582 0xa441ab8aed166a 0x120c2c088b10b9a) (w 0xb5c620863a8523 0x75c0e9870905b2 0x1b3c17a82f9142e 0x1e741ab87530e9e)) (q (w 0x22c44bd8aed1926 0x1c6c70342938b86 0x26443a981371276 0xa441498a211512) (w 0x2862148c58116be 0x9844df8aa7121e 0x143c2b582908527 0xa4614984e90a1a)))) (q (q (q (w 0x255c57685af1425 0x3fc2e18281173e 0x7340e58324853f 0x25c41d0875318f6) (w 0xa7c178c2611442 0x1ca43d4829101fe 0x245402785530e7a 0x245c584891f0f92)) (q (w 0xa4605f8335029a 0x1ef214fc0670885 0xbec1f185db05b2 0x764286850f1226) (w 0x17343f585368627 0xc4c1f182d9094e 0x22c4274850f05f6 0xb5c712431383b2))) (q (q (w 0x1e7c2b6890d0d6a 0x129c4c584670c1a 0xf8413a87eb0a6e 0x3e40808ccd07b6) (w 0x2c2455f8313193a 0x22c439487c9122e 0x245456081d904da 0xcd40a6891f105a)) (q (w 0x9d639e84e90aa6 0x33942b38d4f0b2d 0x1ed446282750a12 0x3fc08080f9193a) (w 0x764666826d0626 0x1cf439480bf0522 0x13c458855309d2 0x2c2448f87c9105a))))) (q (q (q (q (w 0x24545608917157e 0x1eb205fc335029a 0x161c46085370246 0x1f0213ac4830b2e) (w 0x18fc06842918246 0x119c0fe890d095a 0x1ef40028899114a 0xa4400587b91c8a)) (q (w 0x216c48e835902ee 0x245470e869d16be 0xbe42b5894f0e7a 0x1434287848305aa) (w 0x2c2427485530e52 0x1f2458681d3122e 0x5de19a814d123e 0x1ed406d81230a6d))) (q (q (w 0x9d42e38d4f1726 0x143c2b5848302ee 0x2b0448b8b090a1a 0x387448f87c90d3a) (w 0x253c394873d122a 0x13a42a9814d05aa 0x80c4c540db866a 0x14dc13ac31b02ef)) (q (w 0x13a409485cd034a 0x1b5216bc0f905aa 0x80c6d6863f053a 0x299c4868d3901a2) (w 0x2d7c230845d0ada 0x240427482d51c3a 0x24341a0889a8627 0x2d7c5cd863f050e)))) (q (q (q (w 0x3944486432585aa 0x80c114828705ee 0x12b43618443064a 0xb542e784a7094a) (w 0x1b3c3ce4325919a 0x36b431f838f067f 0x243469c80d10406 0x118422e856d14ce)) (q (w 0x3fc5af85c3064a 0xb5c07c87b9193a 0x2b0427482d51c3a 0x15a40bb43459162) (w 0xc9409485370636 0x3fc16a8ac109d2 0x2a9407c87b5193a 0x216c1a285090ace))) (q (q (w 0x223448b8b09105a 0x1ca439e8915123a 0x36c64e88c501fe 0x247c3e4869d009e) (w 0x154c0a682d5129e 0x22c405f833509d2 0x9d6297827482ef 0x2ab43fe86871531)) (q (w 0xbdc5cd82270de2 0x94419e83410dae 0xc3c143890d1136 0x1b52113c90105aa) (w 0x36b431f829d0f52 0x9d429b82270406 0x14241eb847f090a 0x171c2e28d4f1352)))))))) (q (q (q (q (q (q (q (w 0x32743da890102ee 0x170c45880db01f2 0x245c584885b009e 0x246c1c28b5f1582) (w 0x387448f87c90d3a 0x253c394873d122a 0x13a42a9814d05aa 0x230a06dc0bf066a)) (q (w 0x20240de885f1c7e 0x29fa0bbc8b10f5a 0x1d3c3c789670b5e 0x38ba113c7710f36) (w 0x1eac0bb84cf0586 0x13a40fe8b6b0156 0x2d7c16a81d907ca 0xf6c1f087b10fa2))) (q (q (w 0x2e72128c11f1162 0x14da135c1d904d6 0x2b04458827504a2 0x9ac49b89011142) (w 0x13a416a8e1d07b6 0x12bc256817684a3 0xf6c16b8251094a 0x13a416a8e1d1582)) (q (w 0x24dc07f80f303b2 0x5de45880f9193a 0x94667285670b2d 0x13a412881770a11) (w 0x327446280ff03b2 0x26a459741779162 0x1ed40bb85c71a9e 0x2c3417b80f9193a)))) (q (q (q (w 0x38744a780db03b2 0x1ca405f82d50d3a 0x22c42a984e90e7a 0x20b442d8915009e) (w 0x2c2448f87d90f92 0x246c1c28917157e 0x173a05fc335029a 0x20d43de88c70242)) (q (w 0x8a422140db88ce 0x21ec14383e70c7e 0x2474446891516be 0x1d4c1d0879a82ef) (w 0x9ae3d1828c84a3 0x245c584855318a6 0x2fc2748335029a 0xc96096853684eb))) (q (q (w 0xd1620580670881 0x129425687bd02ed 0x243429b80db0246 0x162c2c8878110ee) (w 0x143c586856b05f2 0x2c246298ac10a1a 0x247c3e4869d122e 0x1ca439e89151c3a)) (q (w 0x154c0a682d5129e 0x18fa06dc33509d2 0xa3c14b41778406 0x25400281fd1736) (w 0x1eb43e782d503a6 0x1e0417b40959162 0xa1c486876b012a 0x173421e81bd02ee))))) (q (q (q (q (w 0x129c25284af095a 0x162c28385911c76 0x2d7c3ec882d10b6 0x2c24629891d111a) (w 0x1cf448a8e1d122e 0x20243da8c9d0e52 0x253c06d80f90f5a 0x22c4274855305aa)) (q (w 0x53448f87c90d3a 0x1e8c1894095866a 0x3e43dc8b0910b6 0x327448f87c90d3a) (w 0xb542a9894f01b6 0x1ca439e84e9122a 0x6f619a814d122e 0xc4e46687a50b9d))) (q (q (w 0x1e8c3cd874f1531 0x8a400282a1071e 0x1cf417b81d30456 0x216c19a85c31162) (w 0x12b425782d50f92 0x2e6c147822e8453 0xbcc1b0883703fa 0x24343b3876b0452)) (q (w 0xf9c2218177050e 0x116c25384a5095a 0x142416b81bd0626 0x32743dc887b012a) (w 0x13c45880db01f2 0x2d7c560882d10b6 0x2c2405f891d111a 0x247c3e4869d122e)))) (q (q (q (w 0x1ca439e89151c3a 0x154c0a682d5129e 0x25613a833509d2 0x7f45ce828f1735) (w 0xd6c1b087b9106e 0x76458682f701f2 0x1a7470e894f012a 0x1f2405f827505aa)) (q (w 0x247c48a885b105a 0x1cf43948335029a 0x256458855309d2 0x14dc58784390499) (w 0xf9c3de80dd017f 0x316c6fe89ec81b7 0x8cc0fd8581037b 0x21cc06d802f004a))) (q (q (w 0x20c423388151042 0xb4c458873d1086 0x15ac48f882d1582 0x2c24286850f0906) (w 0x154c394814d122e 0x207c6d840db89d2 0x1fac3f6802f004a 0x14dc31c80dd025a)) (q (w 0x36c25384ad0b9a 0x2b0438488b10e7a 0x143c48f882d16be 0x13a40a689171612) (w 0x37ca06dc7290aa6 0x129414f412d902a 0x21e442183e7094e 0x24000826d025a)))))) (q (q (q (q (q (w 0x143c2b5848301b6 0x20b4584888d0a1a 0x53448f8917123a 0x154c274873d0e52) (w 0x27e206dcac11162 0x8a65448a1319c6 0x2382115c5f3009d 0xdf4706824d8276)) (q (w 0x29f453f89f90f66 0x2c3c1158a891426 0x2e4c3de80d501ba 0x13a42b3848308ce) (w 0x25402788b10aa6 0x25ca13ac02705a6 0x26cc4fc822903e2 0x8a61308a1314fa))) (q (q (w 0x5fa14fcd3d12ad 0xb842338343090e 0xd9a150c7bd0f72 0x121c139884310c6) (w 0xb7c06f817f0302 0xb044bd829f0542 0x17242e285f7148e 0x143445688010452)) (q (w 0x154c274872904ea 0x25402785c31162 0x60213ac02705a6 0x602150c3430676) (w 0xa8470480df037e 0x291c160897b053e 0x8a42e485f30bee 0x9d428788ad1002)))) (q (q (q (w 0x22c42a984e90e52 0xb4c04a804f0b86 0x8ac40540df804e 0x6fe01380950b02) (w 0x210c0b0809302fd 0xa7c15082e10fee 0x17dc52382c112f6 0x8a440085c90b8a)) (q (w 0xc0df850d115a 0x154c274872901be 0x25402785c31162 0x2a22049c02705a6) (w 0x170c2e385cd03b6 0x13c2e1822881bf 0xd9a0dfc027012a 0x5840bf818104e6))) (q (q (w 0xb843f087f710c2 0xb044bd829f0542 0x143445685f71002 0x17242e2822b148e) (w 0x37c0498009037e 0x13a439480db004e 0x25402785c30aa6 0x6fa049cac105a6)) (q (w 0x2454286814d0456 0xb4c14980931146 0x24e2a984e90e52 0x36e0ab81210f81) (w 0x205206fc271046d 0x110c6ff83e710f2 0x129429b8049009a 0x14da090c001094e))))) (q (q (q (q (w 0x102c0338dff009a 0x4844218b93102a 0x8644f641618002 0x5fe38d8715164e) (w 0x5fc50382e31441 0x9411981fb037a 0x173c06d87bd005e 0x20ec46385c31162)) (q (w 0x5842c0883508ce 0x143c2b5850d0906 0x247444689171612 0x2b0439480931c3a) (w 0x53448f882d122a 0x154c458804f012a 0x385a049c73d09d2 0x14342c080930b9a))) (q (q (w 0x1ca40a689171612 0x254027855309d2 0x284c17189f88127 0x2540498027037e) (w 0x5fe2f9850c8127 0x6f60a689171612 0x280c0dfc37d0775 0x172452387a912f6)) (q (w 0x24e04a804f0126 0x2e9c29b841312d5 0x24e41368345024e 0x205443f80f701fa) (w 0x13a442188351076 0x58467d41db8a0e 0x2fa10cc5cb0b9a 0x2fe06b88151042)))) (q (q (q (w 0x86451481611726 0x8a62e585cd005a 0x13a43f58e370a6d 0x27b2115c02d1162) (w 0x9d671582738502 0xa7e07985c3068e 0x58442180bf0455 0x22c4274802d07ae)) (q (w 0x2fe01688b11726 0x38245ca81d104d9 0x22c412a8e1d01b2 0x18aa12acac101e6) (w 0xa7c02742a18e2e 0x25e2049c093012a 0x17242e189ed0762 0xa7c4bd81be853f))) (q (q (w 0x6fe2e48a470b92 0x223410c82dd01b5 0xb0630189f8853f 0x1ca428685810b86) (w 0x245c58484e90aa6 0x105a16bc333029a 0x21fc00183dd1c22 0x58441d8835053e)) (q (w 0x4a42e6853719d2 0x2b0448f882d0e7a 0x15ac48e888d122a 0x143428784830b02) (w 0x2c2427485530e52 0xa7e199814d122e 0x2e343a786db1705 0x1dc43c789c51532))))))) (q (q (q (q (q (q (w 0x48c65042df84c2 0xbc012823285c3 0xb5a012cb630f7a 0x1ca4286858115ee) (w 0x245c58484e90aa6 0x306216bc333029a 0xe9c59883bb054e 0x129c29b811f1c32)) (q (w 0x2454560873d160e 0x281c5448991154e 0x120c14f82d705e7 0x1ca4286850f0ad6) (w 0x2c24458855309d2 0xa7e199814d122e 0xb5e016815f1315 0x27cc30384d51c15))) (q (q (w 0x166c4aa80f702be 0x27fc30185ab0b5e 0xe0c4aa431384c2 0x16040ed878f0b26) (w 0x27fc3b883130a12 0xc4e45884e913f2 0x36417083910edd 0x172c2e682191726)) (q (w 0xb456081290a6e 0x98460783ba8433 0xc1c38a8c928677 0x26cc355837d1576) (w 0xc4a1a1c26114fa 0x13a409485371c56 0x2454560891d111a 0x247c41689171612)))) (q (q (q (w 0x1cf42a98333029a 0x3cc2e685cb0e52 0x302189c5c3053e 0x2dc406a8dfb0146) (w 0x137c46a80651296 0x62c303862702aa 0x11fc1eb848714b6 0x170c394802d0432)) (q (w 0x247c3ec882d10b6 0x1734079891d111a 0x2b042a981290a6e 0x1cf4199814d122a) (w 0x3065038aa709d2 0x164c66c8d070675 0x2a24060850903b6 0x172c1898aa7140e))) (q (q (w 0x13a439e87290b9a 0x247c41688b10aa6 0x245456089171612 0xccc0a6891d111a) (w 0x37fa060c29f01e6 0x86610081db8096 0x4ac10081db0a6d 0x7d20edc80f0f62)) (q (w 0x80c20b43138d8e 0x21cc10c802510e2 0x119453383e7102e 0x33743ce434588ba) (w 0x5dc31e86cf0e12 0x1b6468543478406 0xd9e3a78b8306b7 0x16ac1b389bb18c1))))) (q (q (q (q (w 0xb7e50182df0686 0xb7c15e80df0de1 0xb6c0fe8b6b1066 0xa1c406890d1bfe) (w 0x10e43de87b50f5a 0x15b41a2840b0866 0x23f42e784650aca 0x22c427481db118e)) (q (w 0x27f206fcac10b86 0x324c113874f06fa 0x37c07b82e1071e 0x37e079802d0b86) (w 0x2d8c00583451551 0x37c1018413161e 0x2b0445884e90a5e 0x38b46ff40df805a))) (q (q (w 0x15b448682278622 0x231c143880d0b9e 0x4ac0ed87bd0f5a 0x14dc1a3811f01ae) (w 0x170c45884e901be 0x3cc0168b5f1582 0xb7e7168ba481bf 0x14dc08f80d70dca)) (q (w 0x37c22d84a70242 0x3cc56088b109d2 0x98455d40df805a 0x99613082648687) (w 0x2cca1b3c2610731 0x9841d4436984c2 0xe261308bac86d7 0xdca1bbc26106ed)))) (q (q (q (w 0x9845c4437384c2 0xea61308bb68733 0x2fca219c2611835 0x984617446184c2) (w 0x120e1308b3e88cb 0x2e12251c2610f29 0x98462644a984c2 0x12b61308b8c8957)) (q (w 0x2fb2267c2611911 0x9844e044d184c2 0x4e13080128ad3 0x2f3a2c1c26117f9) (w 0x9845fa458784c2 0x165e1308b3a8b13 0x622edc261192d 0x98400e401984c2))) (q (q (w 0x17de130893e803b 0x2ba2fcc261181d 0x98448740af84c2 0x1a761308cf48c73) (w 0x352a354c2611ab9 0x98463d46c184c2 0x1b5e1308d128d87 0x2c623b6c26117d1)) (q (w 0x984659479584c2 0x1ec61308c028f57 0x32a3e0c26119fd 0x9845da40cb84c2) (w 0x9861308ba08f9f 0x334415d82691079 0x8644b582db1022 0xb5c0af894f04da)))))) (q (q (q (q (q (w 0x216c27481db10fe 0x2454560891f105a 0x204415e47e1805a 0x253c10c896b05b6) (w 0x76c16b815f10fe 0x2b0448f882d09d2 0x1f4a10cc02d122a 0x14242c0877115ee)) (q (w 0xe1414f80c101be 0x20b448e888d1236 0x25448a891f10b6 0x245c584873d009e) (w 0x1dec0498333029a 0x154c39484e9044a 0x21b414c83948fa7 0x120446682db0046))) (q (q (w 0xc5418d8b8f0912 0x14bc49c8b070b9e 0xd1c5b187cd094e 0x33a40ff87d30406) (w 0x1dc428485810ace 0x1cf439484e901be 0x216c2e188b10aa6 0x245c584891f105a)) (q (w 0x223448a8b5f1582 0x53448d8385123a 0x24c14f80c10666 0x89402780950ef6) (w 0x7fe16d890c81bf 0xc4411781d119a9 0xb6c541429985a6 0xaec14c890c868f)))) (q (q (q (w 0x37fc03783471136 0x20343da87bd0ef6 0x8da14cc8b10f5a 0x60c0dd806f058a) (w 0x15bc127833d03c6 0x7f4188890d1136 0x1fd43de877b0532 0x22c43d6880d0016)) (q (w 0x14dc1eb84870f52 0x1ef416b828708ce 0x200442d8729171e 0x37c2e285c70b92) (w 0x20fc28380f3009e 0x2454560802d03b6 0xccc0a6891f105a 0x22c404a877b0126))) (q (q (w 0x1cf42748553044a 0x14dc10c87e08017 0x1cf4274800b0256 0x2b0445880950aa6) (w 0x24c199814d122a 0x37c2e285c70ef6 0x2a32005c225009e 0x2e00589bf08c2)) (q (w 0x60e4bc868713f9 0x21b40f1ccdf1219 0x86643f88850656 0xf5c3c18a550edd) (w 0x38740fe8219082e 0x3645b182e10a6e 0x60c00580090246 0x154c39e872909d2))))) (q (q (q (q (w 0x216c2e188b1012a 0x53448a8ac1123e 0x17243bd80930666 0x13c06f85c50b8e) (w 0xa7418b400b844a 0x5dc31e86d50e12 0xa6c14b42198406 0x86429780bd062a)) (q (w 0x121c03781bb0f52 0x2004233847f07ae 0x17142e385c90fb2 0x24045c7804f01be) (w 0x13a40ed87d1004a 0x1f343d6880d1bfe 0x154c48a8ac116be 0x22c439e885b16c6))) (q (q (w 0x20b40168203012a 0x24c199814d123e 0x5da05ec2250ef6 0x2f422f86a11c22) (w 0x2c1018b630f9a 0x216c45885530e7a 0x2d7c560891f105a 0x24c199814d122a)) (q (w 0x40a005c2250ef6 0x142205ecb6319da 0x13a400582198be6 0x245c58485530e52) (w 0x1dec0498333029a 0x5fc112804f01be 0x2c242a9872909d2 0x24c199814d122e)))) (q (q (q (w 0x89402780df0ef6 0x296c34083988017 0x18441ea847d07ae 0x3640f182e081bf) (w 0xb401287bd03fa 0x7940b0802590da 0x171c2e484671a9e 0x2a720bfcac10b8a)) (q (w 0x2c3d28a9301be 0x78e3d28aa681bf 0x1cf427480df02fd 0x22c404a804f0aa6) (w 0x20b442d8915044a 0x78c48e888d123e 0x37e394800b029a 0x37c0bfc7a50125))) (q (q (w 0xccc0bf40df844a 0x37e11280df02ff 0x53448b8b090431 0x37c3d280930666) (w 0x13c2a9872909d2 0x4c412640df844a 0x1ecc482832703c7 0x27e453f82e30eae)) (q (w 0x8660138a1314fa 0x40c35f8e4b105d 0xab43f488fb121a 0x205440b881304d2) (w 0x1346ff8235101a 0x2420580670a6e 0x2432033cac104da 0x21cc43c82ad025a))))))))) (q (q (q (q (q (q (q (w 0x24016806707ce 0x2fa033cac104da 0x1e8c03386a50ada 0x1cf439484e90242) (w 0x24c04a804f0aa6 0x24b448f882d044a 0x223448a8ac1122e 0x19e283814d123a)) (q (w 0x14dc48684391045 0x13a411580d701b2 0x2542a9873d0e52 0x2b0448f882d044a) (w 0x4b6016814d122a 0x36443982ad1219 0x15b40968b3907ce 0x1cf439484e9017e))) (q (q (w 0x22c404a804f0aa6 0x247c41682250126 0x245456089171612 0xb40a6891d111a) (w 0x35c3f540bf80ce 0x95450c412d9162 0x4b450d422b93fe 0x2b040278067017e)) (q (w 0x247c416802d0456 0x89404a814d122a 0x13a4394873d0aa6 0x1340248dfe80cf) (w 0x2e9c4b580bf8a6e 0x105c29b424d84da 0x220c126812d04ab 0x173c46388c9101e)))) (q (q (q (w 0x19c22d845d07ae 0x13c2a9873d09d2 0x247c4168225012a 0xb40a689151582) (w 0x5d40bc81a080cf 0x280c1d4830c8343 0x1f6c15e828b138a 0x9a43f481031c96)) (q (w 0x8d440688151022 0x14dc02580511bfe 0x24136812703a2 0x30a028c0f30432) (w 0x1ed4725806f0576 0x6640cf8d471bf2 0x9aa06bc8b101ae 0x35c29b82d701ee))) (q (q (w 0xf5c242848700a2 0x17342e5822908fe 0x141c016822b00ce 0x154c39e872909d2) (w 0x20b4049804f1162 0x245c496891f0fb2 0x247444689151582 0x3cc06f8219029a)) (q (w 0x2fa028c225012a 0x1f9c4188813094e 0x4081822b0fc6 0x656088b10012) (w 0x4b429b84a7160d 0xc92033cac11162 0x208441a87bb094e 0x8c0158db11036))))) (q (q (q (q (w 0x2b0445880670006 0x1d5c1b540038002 0x28644c48a95026e 0x86400189bf13fe) (w 0x1df4486400381e6 0x19e4588b8f01b2 0x19c011802b1b61 0xafc71d881d03ca)) (q (w 0x164400080030b9a 0x14428485950ace 0x245c48a882d1612 0x24c10c814d123e) (w 0x154c39e872909d2 0x89402788b1012a 0xd12000c0df01e6 0x4ac0b085370816))) (q (q (w 0x154c39e872909d2 0x8944588095009e 0x2c2448f882d10b6 0x223448a8ac1122e) (w 0xe199814d123a 0x20b404a811f044d 0x894199814d123e 0x1e1c1388e328057)) (q (w 0x37fc0fe883706ca 0xb6c01585371c06 0x119c406856d121a 0x1ef43d687b9050e) (w 0x24b402787290006 0x20b448a8ac1122e 0x254199814d123e 0x13a42a982251162)))) (q (q (q (w 0x47c16f402b8e7a 0x129c09085370dca 0x1cf427480f70056 0x13c45880950aa6) (w 0x247c41680f3044a 0x247444689151582 0x141c0008333029a 0x1e8c35f402b805a)) (q (w 0xe5412783390f0e 0xa1c0f2886d11f2 0x7f4583856d121a 0x2e3c06c8b6305c2) (w 0x133429b84a70006 0x1cf439484e90056 0x22c404a804f0aa6 0x247c42d80df044a))) (q (q (w 0x24545608917125a 0x141c0008333029a 0xd5c19d4003805a 0x26fc35289ff0f0e) (w 0x25439480030d3e 0x245c49680f3044a 0x141c0008333029a 0xeec36d8c188007)) (q (w 0x2a744c883a70f3a 0xc028ca070057 0x89402785c3012a 0x93401240038016) (w 0x2334407832b1106 0x2b042e788c71192 0x4bc46a402d805a 0x11741eb802c80cf)))))) (q (q (q (q (q (w 0x1ca4274800308b6 0x25402785530e7a 0x245406f82251162 0x53448f882d10b6) (w 0xea2001c0010666 0xb619d83bf0552 0x35e4e280bf8f3a 0x38743c382d31731)) (q (w 0x245434f86a513fe 0x35a06cc917125a 0x1f8406bc2e1071e 0x247c42d85c31162) (w 0x30406c85cb0b9a 0x1ca40798507009e 0x154c00181290a6e 0xccc0a689151582))) (q (q (w 0x37c274873d0002 0x30206cc225012a 0x13c06f80030f46 0xe11280950002) (w 0x25400180d91405 0x16440284003844a 0x159c2e188b1160e 0x2c1128095009e)) (q (w 0x2c24001850901be 0x4199814d122e 0x1462a9872909d2 0x1e8c50189c50755) (w 0x16542668d7b0572 0x247c41688b1012a 0x1ca448b8b090a12 0x14425385370006)))) (q (q (q (w 0x2b042a98225009e 0x4199814d122a 0x116c17984e90e7a 0x2c458809500a2) (w 0xc284856701be 0xccc0a689171612 0x154c39484e90002 0x35a028c225009e)) (q (w 0x1dac0ff40d781e6 0x35ec269844481b3 0x35c50140238046 0x20dc01181030f46) (w 0x8040fe8d9101b2 0x1f940f2889f017a 0x164471d8a291062 0x173406085370b2a))) (q (q (w 0x25439e80510252 0x216c06f85c31162 0x2454560891f105a 0x14242b3891d111a) (w 0x53448b8b090006 0x1ca427480010666 0x8e112804f0aa6 0xb4c2ca853912d1)) (q (w 0x8c4ff8e1d154e 0x245458480030a12 0x4199814d122e 0x154c39e872909d2) (w 0x60058225012a 0x8ba001c22502fd 0xc341db81d10572 0x6ec16180c28047))))) (q (q (q (q (w 0x121c055806f155a 0xa2c6ff847f07ae 0x1f44406850908ce 0x1eb449c87bd1832) (w 0x33b401181db171e 0x80c1d38b630f9a 0x24c5538a071322 0x2c245608b5f0f4a)) (q (w 0x245442d882d0fb2 0xc0a6891f122e 0x13a42e485c70b8a 0x13c2a9873d0e52) (w 0x2c11288b1012a 0x2b7a001c00101e6 0x284c17187b303c6 0x9c1998a7d13f2))) (q (q (w 0xe0018225012a 0x6ca005c12d0a6d 0x3522011c79d056a 0xb8c3a983a100b6) (w 0x280c02dca1d00a3 0x18d411280950f46 0x17e405f406f8002 0x37fa05ecd070157)) (q (w 0x33b43d6880d1b36 0x80c060cb630f9a 0x2542a9873d00de 0x407982251162) (w 0x2b0448f882d10b6 0xc0a6891516be 0x2b045af80c08007 0x247c48a885b105a)))) (q (q (q (w 0x24c1998203029a 0x1cf407980010006 0x89445880950aa6 0xe5f5814c8003) (w 0x255a037c7a518d9 0x43c08981071c46 0x2b3a05ec0bd0072 0x255401c86c30022)) (q (w 0x2ef42c080bd13da 0x53448b8b090a1a 0x1ca4274806f17d6 0x13c2e180950aa6) (w 0xb4201cc001044a 0x2bc1dd80b306f2 0x7c1d38b310a26 0x44c0838963129a))) (q (q (w 0x14dc08f814f021e 0x22c439e8b07094e 0x13c2b589151582 0x143468387a50b22) (w 0x89427485530e52 0x53448b8b09177a 0x2be00080390666 0x2bc4b486c11311)) (q (w 0x894683804f0b86 0x53448b8b09177a 0x2be00080390666 0xb74148819d05c1) (w 0x57c7088d908167 0x154c39e84e902c2 0x8944588095009e 0x2454560891f105a))))))) (q (q (q (q (q (q (w 0xccc0a6891d111a 0x25a408780aa817b 0x173429b80b3017a 0x1cf468380af0252) (w 0x247c42d891d0b86 0x15ac28789151582 0x16445de8225009e 0x53448b8b090a1a)) (q (w 0x154c39480390666 0x23fa057c00109d2 0x2bc16040b38026 0x245c584850d0b02) (w 0x1e9401c8333029a 0x2542a9872909d2 0x4112804f0b86 0xccc0de829e8073))) (q (q (w 0x1ca427480390126 0x89404a804f0aa6 0x316c46e40018002 0x14dc147896a8073) (w 0x2a410281270342 0x2c1c58d88810f6a 0xeea049c73d170e 0xd7404985cb12f6)) (q (w 0x2a6458835706ca 0x1e1c3b382511439 0x2e1c3da826d0c36 0x247c41688b10e7a) (w 0x245456086bb125a 0x53448b8b090a12 0x154c39484e917d6 0x13c2e18001150a)))) (q (q (q (w 0x2c7c00540af844a 0x16c30d863504da 0x2bc2e5856d0f0e 0x3dc458873d0152) (w 0x247c403882d01fa 0x2d7c56086bb125a 0x14245018baf122a 0x2fac0a689171612)) (q (w 0x2a142a9872909d2 0x13c00087a50f46 0x8d2005c225012a 0x134024897b0562) (w 0x129c2e68537025a 0x24544168ac10016 0x2a145f5814d123e 0x13a407e87a50f46))) (q (q (w 0x89402785530e7a 0xc542400b84d6 0x1e9458487a3122e 0x1ca4274800b0a1a) (w 0x9aa001c2250aa6 0x632001c0030b2a 0xdec1868c8f0d52 0xa005c615021e)) (q (w 0xce43c340039bd2 0x21b401283950c2e 0x364457c85cb0ada 0x2d8c17081fd0406) (w 0xccc458873d0012 0x247c416885b122a 0x2ebc28686bb125a 0x15f448b8b090a12))))) (q (q (q (q (w 0x1ca427480010006 0x89402784a70aa6 0x7543c28234804b 0x9b402582db062a) (w 0x2e3c3f2894f0402 0x133429b80250206 0x13a4286850907c6 0x22c404a873d0e52)) (q (w 0x20b442d8333044a 0x2b0448b8b09123e 0x154c001857d122a 0xe4458340258002) (w 0x30944b640499636 0x18542c087a31406 0x40128225012a 0x20cc0fe8be0804b))) (q (q (w 0x1af406c804d9c8e 0x20b448a83330c2e 0x22c43da857d123e 0x20b4199804c80b7) (w 0x22c43da857d123e 0x1c041b28786809b 0x16c725861f009a 0x20b4199873d04da)) (q (w 0x245c4968abf123e 0x1362be89151582 0xd5c02dc30d1405 0x2e1c2b687870f46) (w 0x186c0e880f3012a 0x1ed402786bb125a 0x3dc07e804d1162 0x2c245d7850916de)))) (q (q (q (w 0x942ca857d122e 0x13a43948553044a 0x1272054c0030002 0x1e1c3828317051e) (w 0x7f439485950666 0xa5c15e805a815f 0x2bc1ab817902fa 0x12942578537023e)) (q (w 0x20cc0fe80a9094e 0x13c45880950f6a 0x1f64416885b0666 0x7440798ac1123e) (w 0x245430c80d903aa 0x3f4026861b0e7a 0x8945d78b6f01ee 0x16542748b090a12))) (q (q (w 0x15f448b892d004a 0x1ca400085530006 0x24c2e5825680b7 0x1e1c11a87a519a2) (w 0xc5438284a70096 0x4ac4a782010a6e 0x186430d80d900b6 0x3dc07e804d03aa)) (q (w 0x16545b78baf0a12 0x1cf439484e9004a 0xccc11288b1009e 0x247c403882d10b6) (w 0x245c35d892d1612 0x15f448a8b5f1582 0x9600085530006 0x2dbc3c380f31be1)))))) (q (q (q (q (q (w 0x74400589690b2a 0x1a7c35289ff199a 0x25439484e9004a 0x24b455f8b09044a) (w 0x154c001857d122e 0x160c4fc40038002 0x9c0df8a891366 0x18541128095009e)) (q (w 0xbc2005c0030002 0x143407980f704ea 0x2c0a689171612 0x2542a9872909d2) (w 0xc112804f0b86 0x9b40e881b8804b 0x353c52387b504e6 0x1362e188b10b92))) (q (q (w 0x16e5238e2b1c09 0x83451088931539 0x9cc50340939c56 0x8140e880930153) (w 0x172c5c387b504da 0x170c458805b0b9a 0x94026c73d009a 0x25402783e307c2)) (q (w 0x20b40018001044a 0x24545af8ac1123e 0x245c584850d01e6 0x154c394800b029a) (w 0x245c584850909d2 0x1ca4274800b029a 0x33e412a400b8aa6 0x20da012c0090246)))) (q (q (q (w 0xc540ea896b051e 0x9b4102853705b6 0x1ed4095894f0402 0x353c4218881004a) (w 0xccc39e85c70b8a 0x2b0448f882d10b6 0x962be891516be 0x281a02dccd90775)) (q (w 0x172c02d80938306 0x80c1c784a71b22 0x2d8c17080f70a6e 0x1cf427480090246) (w 0xccc2e188b10aa6 0xd1c7008ddc8013 0x1cf430686510406 0xaa02dcb5f0666))) (q (q (w 0x13a402d80931c3e 0x18542e182250e52 0x15f448f885b122a 0x172c5c3402b8aa6) (w 0x22c4434802b0b9a 0x219c01540af87c2 0xa3c02487df0b96 0xc540ea84a712d6)) (q (w 0x9b4102853705b6 0x1ed4095894f0402 0xccc39e80af1102 0x940048b5f105a) (w 0x14241f088b107c6 0x245c584850d175e 0x245456084e90e52 0x154c2be891f10b6))))) (q (q (q (q (w 0x254001800b0002 0x9ca004c225009e 0x17242c68a47192a 0x2352005c5810b86) (w 0x4ec0988c8b0316 0x966fe8e0f1bde 0x3cc07b80fd0099 0x325401285930a1e)) (q (w 0x2c245608b5f0152 0x247c48b8915105a 0x13a44058beb029a 0x16042e185530e52) (w 0x185400180090016 0x89402780950002 0x16c64a80928017 0x171c2c689a910da))) (q (q (w 0x25439484e90b92 0xc30a85c31162 0x89402780090b02 0x15f448f885b122a) (w 0x2e00085530016 0x2c4058c37009d 0x25400180090b02 0x26fc2c14009844a)) (q (w 0x2544ff80010c2a 0xc0048aa7044a 0xe38b87968003 0x3062004c3a90775) (w 0x1e52005c3bb058e 0x55c070402586da 0xefc3bc87948057 0x1e94556404984a2)))) (q (w 0x13e4ca80aa809b 0x26344e283a7017d 0x38641d3800a80b7 0x16c005c7a31322) (w 0x5b809e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,135255903985886),(2,1900382778440186671201445867715959339278727740152667586564),(3,1491011),(4,104465752768674),(5,9297974257599021719582),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,1035949972837884054),(18,851279847254991010),(19,15099961385),(21,1072080858845255452864521863187),(22,1076464776694218900),(24,126033025614159698469126149),(27,70126110207823587592184006),(28,6567788568052086374454),(29,71335072983970160288530573),(33,1049447026616762533),(34,1044962122512498852),(36,999903583163195554),(38,138546586189921),(39,999898634354065448),(40,126456119599272),(41,812120101089506725772176728081),(44,122060220211335),(45,76170517805323269582422046),(49,1108003719927357575),(51,9297875168512487489660),(55,15033409657),(61,923348437818286213),(76,609138438605956388100018323558),(78,138554371571901),(80,1040432131183132807),(85,122057938714772),(86,127008023060627),(89,65894058146388948185825332),(90,1031445275242733749),(100,104463336595593),(101,6862968007225662095493),(104,222108194734179),(109,1062178850868924119162109984787),(120,118209647952019),(133,959382182505652371),(140,990909029500035205),(141,1013430327111630998),(161,100616656642183),(162,93091568025198314727579668),(164,1540159),(166,13872496536164938457144),(174,1130538760830238870),(175,2150158273491421285300415744196626),(179,9224371956933029240979),(180,1013430877135978650),(181,15101296847),(183,125908377215123),(187,886400735498763035595321565225),(189,255925562459827751795647079214808910571453469908262933),(197,13490364549),(199,15101198543),(201,544759510679549846363074347148),(209,19608019637851744244579809760379093014),(210,31240913386210273125364440671700057763868808830997),(211,3189150858733424164177580376726053472253952017),(214,1228809),(224,8781695141208258961583),(225,139104731644087),(226,16980492471),(227,139103322087612),(240,247607956756593339174915981316),(245,12751593567),(250,810742502202318980),(251,68916630976875698041798824),(252,1026919682631049348),(258,108203325431501441642864647),(261,262474118076930293647676858374),(262,815247201072742524),(264,123159597981865),(265,1067469673342738564),(271,609136625549358428175966994566),(272,1035923583082487942),(273,1035927981531652230),(280,516157),(284,711654512695975969),(285,69823804902881143901438114),(287,963880279541031001),(296,16779034807),(297,9335079442970970398868),(304,7010587001310781128854),(306,102266259734690),(309,68727597350940),(315,1026918033095172228),(320,16980361399),(326,7516635164),(329,8322375734),(336,1130533264413204676),(341,11812593831),(346,16040902799),(347,125352446599209),(350,14610330271413866733609),(371,109957673000977),(374,837769598330101906),(376,138546787041308),(378,11363464596172608667668),(383,1116974629257904180),(385,1108007568822427783),(393,76473302878739515617616004),(394,11437260579666835849238),(398,11437841544018766643222),(400,105014636109975),(401,104465886920854),(403,1107986125593870486),(415,14899724399),(417,12819202210),(424,125359158239381),(429,1076487319165960304),(435,105014904504479),(436,1139510223339593893),(441,851279847053607069),(443,1139514621251829917),(450,3481969),(451,139100369068205),(452,96767896182941),(453,9150634525732254580777),(460,9298203974172413624516),(463,12282380438),(465,14027448510),(468,103915996954786),(469,12148146338),(472,139103120580767),(481,7933032307332180639879),(484,120960709206197),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,107598567378292547061915721),(498,487333532955966191557898434356806246760452),(500,959379434061930644),(510,954875284611965060),(511,1026932878649892996),(512,1121518367436087446),(520,108202698242201285713911815),(522,12027664488512367419398),(531,1121518367436087431),(533,963883583378350214),(534,1035941177416278150),(535,1035945575865442438),(537,103915527094429),(560,139103590326434),(561,139102516814029),(562,100617126428829),(563,15053020595190753755202),(565,923326993851793540),(567,108203399286036679835312166),(568,932334193106534532),(570,812120101642945084477869203524),(571,986377388634980484),(572,89767022021258084362895396),(573,119860593524899),(577,105015844151461),(587,887303695062114436),(593,105015642783906),(596,96768567296159),(597,139100905914530),(598,1139514621721690274),(600,129661352860747545828704270),(615,9076797979051431313567),(616,104465752670353),(621,139104999022653),(625,123159329702032),(626,1071984270166769830),(633,762606126775057607192802918405),(639,936859236700815493),(640,981902380739747986),(645,12544200349672429617172),(649,1441951),(665,12617996333166656798742),(668,12148162717),(674,122060220711062),(675,8523395679379461947524),(677,1013428127551529110),(692,824256599887724694),(696,126035018123768025208995866),(700,14429520007),(702,13872496534515737878569),(705,1139536062198382754),(707,103366375260305),(708,12617793681),(715,9335043396581027332258),(730,16980287645),(733,1135030266232471708),(736,9335097462319832539309),(749,102266460979345),(751,124824616379946375282081811),(757,16980304031),(763,123710025072775),(764,105015508484244),(768,139104999809221),(775,107598382910851808959569961),(777,15436906723),(787,1212551),(788,139104194715838),(796,16980041890),(801,1126028015450906802),(803,131404995559591),(806,125906229469331),(808,13208364209366676987945),(825,1108007568822427798),(834,70126147096801536703266948),(844,118209782136967),(846,65894390187793823386845316),(851,117108055801989),(853,16980418733),(854,93094261502034655320621076),(857,108505445994246182942326806),(860,20771479616327491572077834781940203566),(861,126035128849273411341033549),(864,122056663621789),(865,12282249373),(869,130307430383788),(870,138554371571884),(875,9335178522162974015650),(880,131407076245678),(882,247610980104290664207699984388),(894,118211594543302),(895,8560320698775009263749),(902,139101979844796),(914,2109620680803662948188856632287240),(924,117111478722729),(943,959377233696587923),(950,1139541559890772130),(961,2150183035919168982243682177048642),(970,102266461036706),(974,15973728446),(975,36573991003988746660413476),(981,1013429776953188487),(983,3481897),(984,1013429776952729733),(985,125906229543045),(986,1787965337157812228),(987,16980222140),(988,1823994134176776196),(990,1842008532686258180),(991,1121524414615560360),(992,96768701513885),(993,9224412492627606724791),(994,2089320948503085798942478038278166),(995,3514653),(996,3547445),(997,1022566885453503851782761398294),(999,1040433780048076967),(1002,3166850113202627131669033295454382120826470417),(1003,3481873),(1004,3547409),(1006,1044962122311188646),(1015,125906632220841),(1020,2474681780119004701627357191184404),(1021,3416349),(1022,819742001116930071),(1023,81921133150260),(1024,3547421),(1025,124807187701924),(1026,3514655),(1027,3547423),(1029,1008927271132332084),(1038,3252519),(1044,1108016912255041711),(1045,1107986125795221654),(1046,3547433),(1051,1819512527466643500),(1057,14942340130748496445506),(1059,8117526758669507674244),(1061,2531625),(1064,2109620692288900960889202582781972),(1069,3547447),(1070,1139537164461859022),(1077,127555094257828),(1079,792726454290939941),(1080,3187015),(1083,169904271838609987593231077813380501655740694078097564099236036612),(1086,36573474445607390108893204),(1093,99438502491269246541676566),(1094,3514697),(1096,89467447095659424043532296),(1097,15503646895),(1098,93998336402091954316001318),(1099,126035018231867610875183154),(1102,756685010740740136),(1107,103065538357668497993728060),(1109,3514709),(1111,2924887),(1112,67),(1114,1906761930002459846718472539512863),(1117,1026900988382969956),(1118,900800198816596040),(1119,1040435979809628310),(1125,954843394345042004),(1130,1134987379439861884),(1132,80273342496880),(1133,963850593599782998),(1134,819735405523927094),(1135,1035908187637710950),(1136,1008886589873487968),(1138,2810167),(1139,3481957),(1140,14429905044),(1142,19608344260406572546786495825784938534),(1144,3481959),(1151,810728206269186100),(1154,99517749108884),(1155,657604719426961424),(1158,124826092412252981700476978),(1160,8486470663287281696936),(1164,123709488251030),(1168,1022571721747150195846537592854),(1170,8412530547011919970441),(1171,1117012568181407864),(1172,1116993323036344440),(1174,3416445),(1175,8560329705973257527462),(1176,963870386419851397),(1178,8560329705973257527465),(1181,137455464095903),(1182,103669742742809814099181590),(1184,900799097895395409),(1191,933433389199311043900706537479),(1196,13490380935),(1197,1139548160584810669),(1213,12818235422),(1214,139104798671029),(1215,711649014467035166),(1218,83021986971678),(1225,56830784621826346681037256820187799574),(1227,76472675621901303900979272),(1229,70126110207819738898407560),(1231,1139548159980830924),(1233,40878466961410820634091620507504132230),(1234,113643491678315717419524149),(1238,107598235332395619655786537),(1240,299616552156315041901262053417),(1242,7626485628130126933109549048455221),(1244,2821208983888179509052604793894511934878162985),(1246,127005875388585),(1249,136354877857879),(1251,886400735498763035597200875593),(1253,886400735498763035597402202185),(1257,1139534964633034930),(1258,963886881912594521),(1271,12282282134),(1272,125358553636981),(1277,1026919679208005684),(1280,139103321907359),(1284,1139534415078768836),(1285,9335079445719749468308),(1290,1026920778719633462),(1297,139104060448981),(1298,65969876167093161339265914265216925700),(1301,1040432131183288470),(1302,125357748330601),(1304,1135032458745421929),(1305,117110136520868),(1306,36573843389496063554945046),(1307,76473782489606575007170732),(1308,126451958227045),(1309,122060220833975),(1310,1139536065151082644),(1312,76473782530140620854042834),(1314,135252212514960),(1316,1139536065151541458),(1320,2352974934330993490893130210467860),(1355,139104194715870),(1360,846786653651262990050518294547),(1370,1008923978503233625),(1371,1044935730206638215),(1372,103367511432038939215175702),(1375,3416421),(1376,3383639),(1377,2810185),(1378,3383607),(1379,131401304367238),(1380,15973728467),(1381,12617996333166656643094),(1382,9150620954450769551431),(1384,93696104730989123407880214),(1385,93694961032856553415680031),(1386,16980476124),(1387,13208332683068834390054),(1388,113945612209534162084184086),(1389,14430150815),(1390,1139531664621674661),(1391,12282405014),(1392,13490266262),(1393,103366367693365725098336287),(1394,959382182841196677),(1395,16711983305),(1396,139104731250799),(1397,108203214782563847118823494),(1398,16980345020),(1399,1130534910794539170),(1400,16711753897),(1401,15101255888),(1402,249),(1403,16980345013),(1405,15101296799),(1406,1107994922022486151),(1407,954862087519248519),(1408,93998262389909286474367012),(1409,100616455315606),(1410,7221379649562506678158902086107156),(1412,3416405),(1413,8707894651363880632489),(1414,11363739315200122454036),(1415,103366958002694580072947734),(1416,1013427028241260745),(1417,16980476092),(1418,981901280825409620),(1419,135802303979668),(1421,262470492037476332793191841836),(1422,2040023),(1425,10537205893),(1426,7933005284632488460420),(1428,116560044392478),(1429,120960709206164),(1430,104465887019158),(1432,123705729663118),(1435,9261265428585760825506),(1438,1044947826982305928),(1440,3416373),(1441,1116972980930379896),(1442,2793781),(1443,103065206019002957306298388),(1444,19275591001400993670928681107156402196),(1445,103065206253218178899132484),(1446,19275915559573569796066474858350149652),(1447,12282404887),(1448,855784546259771542),(1449,1785062519713513823478733091405844),(1450,2040040),(1451,127554691555464),(1452,139102986403949),(1453,3088725),(1454,954849442665644116),(1455,3383655),(1456,2941285),(1457,93696104843579114092019731),(1458,107900983300638041969311782),(1459,100617260679318),(1460,139103322153148),(1462,1040435979809603750),(1463,102763306749625409193877524),(1464,1134986279256465449),(1465,954842291477291049),(1466,36572293687334791498874900),(1467,812122821762932697843544236040),(1468,14429905059),(1469,2393611563733162676467502080507924),(1470,16979984541),(1471,8560320698775009566884),(1472,93091568128783305247465492),(1473,139104731644126),(1475,14610298737421724516418),(1477,9298226493818341236872),(1480,93091568025198314727579684),(1482,100617461989524),(1483,9335097462319832735940),(1485,93696104730989123407880230),(1486,732891939054749636707565772838),(1487,1139514621787815964),(1489,102762273731957281459183645),(1492,138000387637410),(1493,103669742715787666243502102),(1495,102762421323925919114084425),(1496,103366375415972),(1497,103367511432038389325045782),(1500,12147892357),(1501,19275996696640531701773554442528407620),(1503,3481929),(1504,14429888659),(1505,1785067471473744751977227037753366),(1506,113945095817806883876028424),(1507,139104731644094),(1508,732891031327367257607480066056),(1509,1031445275242299525),(1510,1040455223679312073),(1512,139102651064477),(1513,1228821),(1514,102764192319445585512538194),(1515,1108007568553975958),(1516,13490266260),(1517,12282364079),(1518,1044961022799618212),(1519,1013431976714690759),(1521,118211795779732),(1522,1335416),(1523,990909030103941189),(1525,15100870713),(1527,841837009925958029095454613524),(1528,959382179284066437),(1531,103366241173637),(1532,16912425057),(1533,812122821762932697843678453768),(1535,138550545686580),(1536,118211795779765),(1538,117112082432133),(1539,131404391579792),(1540,1035941177416278153),(1541,1108009218089869510),(1542,138549740380200),(1544,8376927351593283010995480424947750),(1545,2810153),(1546,103669226170917107970375688),(1547,673463562728653939856134774792),(1548,103915996954748),(1550,389300641935207681905832873525591345864708),(1551,102762421305909871135719444),(1552,4549814823795215721574560501564762505005875266),(1553,1135043453593198689),(1555,1368199),(1556,103065279950113134065795094),(1557,287233222348656069942127542292),(1558,12148162693),(1560,940872213290279999756806357052),(1561,123709823754441),(1562,139103322087625),(1564,72241878047169870420320452),(1565,1071984270166999238),(1566,123709018448029),(1567,123709756727453),(1569,9076870067985173766183),(1570,117659958976631),(1571,2040039),(1572,1228933),(1573,16711999717),(1575,15906341037),(1576,12617949347),(1577,102763306749625409194074141),(1578,71952842199210164903807937833893027878),(1579,136353804632183),(1580,13909268418326325411862),(1581,12282380454),(1582,103366240837765),(1583,1135011022027219100),(1584,139100368945300),(1585,9076843046387410083975),(1586,1139546510713127093),(1587,14295416979),(1588,963880278937100359),(1589,959376683940782227),(1590,123153691910240),(1591,846786653983331405525146026057),(1592,1071983718196297894),(1593,130307229089997),(1594,130307229188301),(1595,1126035159524974767),(1596,137455463809199),(1598,1116992775226073129),(1599,1116992766971650089),(1600,15100272733),(1601,109959283810345),(1602,9297978755151536250903),(1603,9335115476717939490980),(1606,7896021713497137275014),(1608,25390246441303524251942918),(1609,139104731513022),(1612,13208332683068297371689),(1613,1040457421293019305),(1614,15089819494550180372486),(1615,1116994974048518160),(1617,1117018059497611305),(1618,139103120842942),(1619,136347831435361),(1620,1116979029250982008),(1621,9150589481488167305336),(1622,9335169512214873211000),(1623,93696104825568014184669206),(1624,139102986404027),(1626,7674777890300112208007),(1627,252559716987521837668862312452),(1628,118211594543305),(1629,9335169511116435325048),(1630,1139527817807634633),(1631,767558489734897463723628347399),(1632,126451958227017),(1633,262463237744553761983627837444),(1636,792726454291169425),(1637,103366375415956),(1639,135802303979684),(1643,1008926177124515936),(1645,139100503318676),(1648,107598678076773038438522948),(1651,56830784658964547859598668365763633174),(1653,108312969494662),(1654,89464347826474012186419205),(1655,93091900318794869966807076),(1656,76170591758968490734878868),(1657,108505556953967340825542712),(1659,981902380337037398),(1661,262470492037476332790507159556),(1662,8412674679794329354372),(1664,2941239),(1665,9224480044422792798398),(1666,138000857333908),(1667,12148039708),(1668,108202698242201285109932073),(1669,119860593524848),(1670,930967483902603376592316440617),(1671,1126035162209697998),(1672,71952842199211978329579463414175285270),(1674,14698602694),(1675,7646760607675248525644175455338518),(1676,762606126775057607192803090452),(1677,122608969900183),(1678,123709957988553),(1679,123708951306399),(1680,64080447947945132453707920),(1681,756671264898752552),(1682,1044931881915957381),(1683,1026913082138239016),(1684,118211661512887),(1685,92367097700392),(1686,7785431311700773118084),(1687,1035950523265114246),(1688,10671497351),(1689,11275083816),(1690,103367622112502831582208031),(1691,11274756136),(1692,2028486098790218399601680219283477),(1695,1540255),(1696,1062977070912282820),(1697,1108003720128938134),(1698,103366958029716727928627222),(1702,139104932839614),(1703,119687567288493311217205314),(1704,17614096571487847391846150224063021060),(1705,1031445275242807497),(1706,122058542817455),(1707,102762421346446116274118676),(1708,107598678099293235598630948),(1709,120960574890117),(1711,3088695),(1712,120960574963845),(1713,15101288603),(1714,1031441426750709908),(1715,887312492832915590),(1716,130856984756383),(1717,103065206037019005284663316),(1718,2454411748102172688156673689665565),(1720,999903582626242710),(1721,1044962122311262409),(1722,1031427680908943508),(1723,1013430876867518663),(1724,1013430876867518665),(1726,130856984895678),(1727,14295302277),(1729,19275996696640531701629421660118761508),(1730,1108003719927611575),(1731,123709488226505),(1732,881448370657337264749968695332),(1733,123709957988497),(1734,762606126184779812882075762717),(1735,14295728309),(1737,1040449725517054102),(1738,103371385356380809277882390),(1739,139104060407965),(1742,110512261218452),(1743,16980344989),(1744,2924853),(1745,1108003719927685270),(1746,127005875388591),(1747,1204360),(1748,11342610565),(1749,127008023134415),(1750,767558491468922935149192454185),(1751,8265123243004034752625),(1752,49187399129987718734583325122975825926),(1753,886400735498763035596462563379),(1754,1013427027905642644),(1755,137455665529022),(1756,1108007568553951367),(1757,130307430326444),(1758,122060220711047),(1760,574473397570472581674774593668),(1761,18777597050402363529304283675741339692),(1762,118210252169382),(1763,14295834757),(1764,1139528917520589001),(1765,762608847411554062319732629524),(1766,13490110599),(1767,139102986592444),(1768,118211795378312),(1769,139102516584610),(1770,8560329692229227577479),(1771,7342691439533838475398),(1773,1139534415213011140),(1777,14295474326),(1778,93091014622876103306788905),(1779,93997708987587075187818537),(1781,881448370657337264749968433157),(1782,17613609726801645310645872814238875652),(1787,16980025520),(1793,247610980067397176060280905734),(1802,1139536062668251304),(1806,15237542093418975084594),(1807,139103523217576),(1808,74357498236005667501957255),(1821,119688268305299409180672066),(1830,138553498476640),(1833,1837536825943236669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c28980250775 0x2c012c98d138a 0x2c2448b814d1a6e 0x13a402d80f30a1a) (w 0x170c00085530e52 0xb54198894e8017 0x3fc360896c80b7 0x24e501898d138a)) (q (w 0x273c07f86c112a5 0x296a04ac99512ee 0x2c245d787a317b2 0x26d417840a9922e) (w 0x2a43d18a0701fe 0x1ca427480950126 0x170c00085530e7a 0x133a04ac0f30016))) (q (q (w 0x26344e28a1d0ea6 0x25ec1df82c70596 0x1cf43948a03136a 0x2a6000814d1a6e) (w 0x4dc0a18ac71661 0x144c510879d059e 0x264454489b5074e 0x34dc05487a3140e)) (q (w 0x14345848917029a 0x13a40058bf9012a 0x42a9873d0e52 0x2c245ea400b8b86) (w 0x34dc0a68917009e 0x42a9872909d2 0x4400b88d4809f 0x2be1bc8342812b)))) (q (q (q (w 0xb2c1d483430775 0x271405ec3ab058e 0x1e8c4e680bc817f 0x2742027c04f017e) (w 0x254c64e86c300b6 0x1aec2868c5308ce 0x273c0a689171612 0x13a469b899513d6)) (q (w 0x22c400085530e52 0xf041bf83428183 0x245c4d240c3877e 0x2ebc14680d79612) (w 0x1ca45018a5701fe 0x35e06b8bae81b3 0x13a406c40df917a 0x3cc5ec87a30aa6))) (q (q (w 0x1261d0804881b3 0x280c4e289b5143a 0x245c070c73d0e52 0x3642868b090f46) (w 0x170c2a9872909d2 0xbc406b8a5a81b3 0x1ca407980ff17b2 0x1de4165838c81af)) (q (w 0x9440b983bf0776 0x26d451082f10742 0x35c2868b09122e 0x1ca427480d9140e) (w 0x13c06085530e7a 0x2c2e685cb0b86 0x7400c80b28017 0xf041658342809f))))) (q (q (q (q (w 0x460640b38776 0x35e1a1879a8183 0x3660e681c90611 0x2aa07ec7a31511) (w 0x2ae2e180f301b2 0x2c2456081a50a11 0x2f6448b891514ae 0x13a4501809301c2)) (q (w 0x170c2a9873d0e52 0x30405580f31162 0x3663d18a068127 0x1e8c4c886c112e1) (w 0x5ec28441038b86 0x245c48a8b091582 0xbc45ec89a514b6 0x40c2e685cb0f46))) (q (q (w 0x154c39e872909d2 0x24c06c80ff1162 0x2ae06080f30156 0x4400b87a311a9) (w 0x24c05580d98036 0x7b443583a88127 0x247c42d8ad28157 0x193404a80bc8207)) (q (w 0x25605f87a31526 0x25450387a301c1 0x5c0e58038817f 0xe600d81cd0022) (w 0x245c2e1809501c1 0x13a42a9850d1612 0x12451040958e52 0x26d401c80950f46)))) (q (q (q (w 0x245c2e1873d017e 0x154c394850d1612 0x2c060809309d2 0x25ec5cf83ba8017) (w 0x32745848c208093 0x24e4d2805b122e 0x3dc4e78d0718c1 0x353c23387b5193a)) (q (w 0x2bac1f183e10826 0x1d3c367850913c2 0x324c3ce8b0916be 0x5341d38917122a) (w 0x1ca42748d3712ee 0x170c00085530e7a 0x17142e385c91162 0xb943ca409581e6))) (q (q (w 0x3144186830706d2 0xdc43ca40bf86fa 0x25e4060c5130166 0x24c02440e19332) (w 0x25405f80e101fe 0x154c39484e901e6 0x2c3b882511162 0x17142e385c90b86)) (q (w 0x34dc01280a88093 0x2c243d48917029a 0x13a42e480490a1a 0x170c00085530e52) (w 0x4c00e889c8093 0x166c26a87ab0127 0x275c3018c350c0e 0x53448b8b09175e)))))) (q (q (q (q (q (w 0x154c2748d3713ba 0x1e541df40958002 0xe041b880f78686 0x2f6406f41218166) (w 0x4400b89990072 0x3cc05f81210036 0x314405940df8e52 0x2664090412d86fa)) (q (w 0x26d401c81208287 0x245c096814302c3 0x25406f850d1612 0x1cf439484e90092) (w 0x1262e1800b0aa6 0x9204ac0011a55 0xe0c69f40df8f52 0x4400b801f12fe))) (q (q (w 0x2a20bdc1210036 0x2e8c58487a9122e 0x25406f80e102f6 0x2c2a984e90b92) (w 0x16bc57640a98b86 0x3fc4a980df8706 0x1434079802d139e 0x245c1a18b090f3a)) (q (w 0x277c4ee814d0d56 0x1ca42748d37132a 0x7a070c0010aa6 0x4400b89b301be) (w 0x50c07f81210036 0x2c2448b816081bf 0x4b40a180df0a1a 0x13a402480a901c2)))) (q (q (q (w 0x170c2a9873d0e52 0x1dd451b400b8016 0xe1c3ca85970fde 0x1261be8df7058e) (w 0xf041dd83970f29 0x12ac3ca8bda8153 0x187a06fc0a906e2 0x1a0c02240e18c1a)) (q (w 0x5862058536808b 0x8a0bec60d0c41 0x133c132874f075a 0x5fe1d98d708047) (w 0x17cc00540238046 0x66635886228307 0x3da022c1ed0089 0x3de059836f06fe))) (q (q (w 0x676082810d11c1 0x67e005858b18d9 0x25c20d0c0390c71 0x26cc09041a582f6) (w 0x60c4ee8a890367 0x255a0c1c001033e 0x67e4ce89d101ee 0xefc62f82cb1751)) (q (w 0x6e61d080a904a2 0x2882093c12702c1 0x6e20b0c99d0242 0x160430141b9939a) (w 0x2e0c185c30016 0x1e741678017158d 0x2cc41d3851301ee 0x26f437041839302))))) (q (q (q (q (w 0x27445a78a348377 0x6f60008d37139e 0x6fe01c812117f1 0x10bc25d84bd0f2d) (w 0x28d40df8d3683ab 0x2f4c28641db8002 0x34dc0a689171612 0x42a9872909d2)) (q (w 0x2f1c25f85ee83c7 0x128c13041e59926 0x47c0df81e283ff 0x18e44f541db83b6) (w 0x6fc0f1c99513a2 0x6fe0ed858b0002 0x3cc5fc80bf0285 0x76e51a887d0662))) (q (q (w 0x280c4d28b5b1745 0x4a45fc802502f6 0x1ca427487a903b6 0x394c48640258aa6) (w 0x281a0edc7bd0c32 0x50a10cc9cd017a 0x2fe210cc21915ee 0xcc451a812902f6)) (q (w 0x16042c5858d0432 0x25400581bf004a 0xbe427981da804b 0x2f204ac50f05f6) (w 0x50c5ff41bf8072 0x6f40df81bd0287 0xe9c0bf8008837b 0x47c09489770bc2)))) (q (q (q (w 0x26544ee89cf146a 0x3562004c0011a6e 0x4b406c41bf8dc6 0x6f400480bd138a) (w 0x240a1800b004a 0x26012800b037a 0x7340e58b671339 0x50e3b48570825b)) (q (w 0x2a22015c2d90055 0xcc45098c6d0342 0xee20dec11f146a 0xb2c6368a890702) (w 0x27744d983a103fe 0x21da0edc1bd0002 0x1e042c2890d0c32 0x14342878531005e))) (q (q (w 0x86658682f918a6 0x2c245608a8901e6 0x2454090814f0f92 0xb544d2891f122e) (w 0x6f40ed8a130662 0x154c39e872909d2 0x26cc00089dd145e 0x6f600480250016)) (q (w 0x76e00480ff04d5 0x2dc0ca85ad0031 0xef413285db04f6 0x1304219816302ca) (w 0x2cc40bf81af0f3a 0x25dc4a985e1074e 0x17840c14163932a 0x225a0b2c95d1302))))))) (q (q (q (q (q (q (w 0x2ebc0af8d390ed2 0x5942028e3b0a12 0x2b0429881631b3a 0x24543da811f0252) (w 0x269402d8a35122e 0x13a40ed833105aa 0x42a9873d0e52 0x3e407988b10016)) (q (w 0x6f400480ff0202 0x5fe1758a2a82cb 0x2c2448b89b504d5 0x3fc39e872902ca) (w 0x68417841658012 0x273407b4183833e 0x4a40b181a502f6 0x60c1988a35023e))) (q (q (w 0x407980ff02ca 0x58e0de80090016 0x5961d082cb077d 0x34dc0968a1d03fe) (w 0x21f448b811f029a 0x314c2ca87a31612 0x42a984e904d6 0x5360b180090016)) (q (w 0x1f245848ac10431 0x269448f8917122a 0x13a40a6833105aa 0x2c2a9873d0e52) (w 0x58c4588009004a 0xba40dd8798804b 0x317c1c68ba90bba 0x2cc1d081650372)))) (q (q (q (w 0x5843a980390342 0x60c0b9800103c6 0x2540f0414d8002 0x1434287802f04de) (w 0x1f245848b0d05f2 0x247c48b89150246 0xb544d2805b146a 0x58c012814d0662)) (q (w 0x154c39e872909d2 0x24177800b0002 0x24a004c8b1037a 0xd54132400b8032) (w 0x1a3c3ca824a804b 0x3542017c1ed0fde 0x7e4122405b87ba 0x26fc05e40939a4a))) (q (q (w 0x244ff800113c6 0x11941638432812b 0x387448a414d8152 0x229a0b0c2d5134a) (w 0x58e629859506c6 0x1a7c07b89690526 0x1cf40b086a5137e 0x44f1809509d2)) (q (w 0x600487290aa6 0x260e48b951331 0x6c204ac68d16a9 0x4d45a14161856a) (w 0x16744934173825e 0x135c26e892682f7 0x67e2f289268307 0x266a0d2c6c704c9))))) (q (q (q (q (w 0x23520dcc6890846 0x18b20ddc07d00e6 0xdcc18641bd8426 0x31d43c541db821e) (w 0x10410941e1933e 0x18ea0f1c62f0c5a 0x1ae20ffc6d3040e 0x16b400e42138d6e)) (q (w 0x2d2c28442198b3a 0x44e480bc844f 0x8ae36c8a968453 0x249a0bdc5ad02f5) (w 0x67a126c5d30bba 0x15cc2dc419f8bda 0x35d440181e2849f 0x89e1ed822684ab))) (q (q (w 0xc62114caf50451 0x22cc42d88f11b66 0x95e3a28b0f116e 0x4130caf51409) (w 0xe3c367825684d3 0x95e3a38d4d1706 0x9ae2cd85ab009d 0x19a114c22904d1)) (q (w 0x12cc2174067826a 0x18ca09ac45508b2 0x7be34781ef07e6 0xf3a134c4d9124d) (w 0x1774370426d95fa 0xba41288799137a 0xe840b2838d1752 0x2a462f81658ea6)))) (q (q (q (w 0x2a64e482ef029a 0xd340a6c74f02c1 0xb2c3ca84cf0f3a 0x2cc28983a70bc2) (w 0xed45d4879a82c3 0x2ddc4a4426f8596 0x7ec12180650106 0x9bc1df838f063e)) (q (w 0x170c2e5874f02be 0x30ac0158b7b1536 0x5844c7812915c6 0x2b045df82fd03a2) (w 0x228c454885b0f92 0x3fc6298595115a 0x2cc4b78c5f06ae 0x287c62b82d501ee))) (q (q (w 0xbbc27485250152 0x2aac4e48a430e6e 0xae0008229155e 0x2aac01587a7150d) (w 0x51a015c001155e 0x2cc62f8aff02c2 0x2f640548da701ee 0x14942818a8715c2)) (q (w 0x296404389c905de 0x8a4555802b0f4e 0x24ea015c001155e 0x249c3bb8d63029a) (w 0x180c303848d0746 0x2a61d385e10f3a 0x51a0a6c5d3124d 0x2cc62f8aff02ca)))))) (q (q (q (q (q (w 0x2f646d380a901ee 0x2a1c52c808702a6 0x2724015854f0aa2 0xbbc00085250a06) (w 0x4c4194402b8452 0xae57a802a82bf 0x5860e481cb0489 0x2ae20b2c2091985)) (q (w 0x1c2417e426f927a 0x249a138c737169a 0x249a139c59b0b56 0x180c303859b096e) (w 0x9d65438a59186a 0x9c62878b4504e1 0x180c68f859b124d 0x2f0a13dca59186a))) (q (q (w 0x2962143c2090826 0x25ba145ca87186a 0xa3607980ff147a 0xa3e68f85d5124d) (w 0xa3a13dc27b150d 0x2a1c52c827b0516 0x2724090802a84f7 0xa843c5402b8002)) (q (w 0xf92147c6c507d6 0x2eac29a429196be 0xa1e09582868527 0x1cdc0ec83db1691) (w 0x29fc6258a7c852f 0x14d4640850c8533 0x21244278ac11156 0x22ac5d1429b89d2)))) (q (q (q (w 0xa7e25d8bde853b 0xa42150c06d16ed 0x187c47588e3105a 0xa4616a860d03b2) (w 0x1e6c156c6ab0685 0xd0c36d87988563 0xe0c4b389510956 0x31e215dc7710702)) (q (w 0x76413842bf8686 0x324a138c73707b6 0xb063b88799097e 0x2e8a162cc4f0d95) (w 0xb5e39b80ff168e 0xa5e14b87091699 0x36c411b881d0579 0xb7e36786f0857b))) (q (q (w 0x1cdc0ec83db052d 0x16e1e2805a852f 0x2c4c1dd827d0685 0x271a170c38316fa) (w 0xabc37042f18e82 0xa6e14d82fa85e7 0x2e0c1c785c304dd 0x249c54d86d90582)) (q (w 0xb5c4b785a30b6e 0x2bd427481d905aa 0x1cdc14d426f8002 0x12642b989268537) (w 0x1b6c2558b1315da 0xd0c64986290582 0x9ba17dc9c90d56 0x9f44c78d970252))))) (q (q (q (q (w 0xeec3a78343074e 0xb5c4b7838316fa 0x13a43a282d5065e 0x2bd40008a9b1392) (w 0x68450f426f83b2 0x401589e904de 0x160c502426f95ea 0x44e4802b04de)) (q (w 0x25ba137c61515ea 0x3fc3a782bb1416 0xb54094829b01e6 0x287a14dca9b0e8a) (w 0x263c14d82bb8c72 0x9c30a89c904f6 0xa6e0ec8001150e 0x281414d828d052d))) (q (q (w 0x9bc54380270b06 0x27a44e484e90c2a 0x9be57a80010056 0x2a44146c74f05f5) (w 0x2bd40008a9b04de 0x18ac189862e84df 0xa6e09089e8852f 0x9bc1468aab1946)) (q (w 0xa3657a8a9b1392 0xb5e548866d1555 0xc461f981f30c5d 0x34da189c05f0c9d) (w 0xadc6934325866a 0xcae64189d6856f 0xce64a9867912d9 0xcee5ab87950491)))) (q (q (q (w 0xcf64f086791531 0xd164ca86791389 0x7400983cd052d 0x324c16085730032) (w 0x2c4c24c8345055a 0xadc308874f15da 0x1b6c31442978caa 0xd1415684ab068f)) (q (w 0x29f214bc297056e 0x7921a2ca850cd6 0xab45768c930ae6 0x21c5ab43558e9e) (w 0xd96090835d934e 0xda65018679139d 0xa5c6288461056d 0xd9419e829706fa))) (q (q (w 0xa5e146826f0caa 0x279c1b5c9c50241 0xa5c33e867706e7 0xcea137c28d04de) (w 0x19e454f428d8f9e 0xa5c09089e2852f 0x2bd45518001137e 0x21c146426f84de)) (q (w 0x23c46f583e4851b 0x215442b8abf0f5e 0xb540ec860d0e66 0xa5c0a48dac852f) (w 0x1e720a4c741065e 0xa4c2e185c904ea 0xab41dd42758252 0x27a44e481491522)))))))) (q (q (q (q (q (q (q (w 0x1b820a4caa30056 0xb045e383878552 0x287c1d087530772 0x38520a4c6350292) (w 0xac0a48a0508c2 0x2aaa0a4c9c91546 0x272405943958cc6 0x9bc0a4839513d2)) (q (w 0xd944f3414995ea 0x199c32f80010caa 0x9bc0a483658002 0x213c14e827a872f) (w 0xb5413a82f9131e 0x1d042748203065e 0xd0c15d873701fe 0xd5c137802b13d2))) (q (q (w 0x25bc4e48aa30702 0xe5c1be8a050706 0xaac19d427595ea 0xe544f48795010e) (w 0x9d432a8a591392 0x2724255837104de 0x1f5213acaf5072e 0x9d2047c185011e)) (q (w 0x2aaa13ac26f06ca 0x9ee4f4802b0cc2 0x1b411a884b05f1 0xae464f820305aa) (w 0x18e41df8a1f18fa 0x19a41388a91055a 0x1cdc07f89c909d2 0xdf44b7827b140a)))) (q (q (q (w 0x5241ab83710706 0x2bd4551827504de 0x9c633280008293 0x52613782750292) (w 0x12ac1c08343068d 0x1bd444a831a84df 0x83c04942758df2 0x2a3c32f8a8a8127)) (q (w 0x9560f68254841f 0x2e5a13dc3310289 0x1dc0dc429d87d6 0x6e614b8dac80ef) (w 0x2f1a070c65d01c1 0x17b468542ab8dc2 0x69215dc3b10bca 0x16dc3c541a58eea))) (q (q (w 0x123c4cf43478d8a 0x1e3c0d2879086cb 0xb0415541a586ee 0xe563a08c6e8557) (w 0x1e421b2c3650f15 0xdde1bb82650d92 0x180a1cbc6d11b85 0x74c17b414d829a)) (q (w 0x3bc2bd85008757 0x1c60388b4281df 0x2d7201ec03d092d 0xb8c3d943ad8222) (w 0xece32e89ac8763 0x2d8a1dac66d07b1 0x1cac4d243b78e8a 0x9ee395827a87af))))) (q (q (q (q (w 0x272a1ecc7271361 0xf1437243e18e82 0xf9e3958d0c878b 0x380a209c7431b59) (w 0x1d0c0bb43c7878e 0x36e27880da82ef 0x6820ccc72d0331 0x1d0c0ff41a1861e)) (q (w 0xa8633d82a083ff 0x3042146c6890519 0x4406544178e82 0xf2e1e587828197) (w 0x84a0b1c73102c5 0xcbc14b42138d3e 0x9d63a18274852f 0x2d321cbc6a1072d))) (q (q (w 0x197447644458e66 0xa4632e829088b7 0xf92149c7450525 0x6d40d343e583b2) (w 0x117639389b8834f 0xf82002c7450009 0xcbc20943e18cb6 0x12e02583c68827)) (q (w 0xa5a1e3c6a30795 0x1cd414842978cba 0xf2e19783e48523 0x307a1f2c3db08b9) (w 0x1ac67d445d87b6 0x1ebc1e5406b898a 0x14b40bb445f96be 0x80c42a88ef0636)))) (q (q (q (w 0xb16162878c88ff 0x5da240cb410d59 0x228a244c3151a02 0x18f224bc8ad18aa) (w 0x1ac220449d9a02 0x114a035c67b087a 0x5321a8c15506a2 0x177468e414d82d6)) (q (w 0xa2c0a682730883 0x153c0a6ca8714b2 0x9ce57a81490aa2 0xa2e2a78551149d) (w 0x279a252caf5150d 0x2a12253c65f0cce 0xcaa257c9dd0cf2 0x2872195cc831a46))) (q (q (w 0x522260c9d10cf2 0x9920a4c2730aa6 0x26ea139c4ad1962 0x83a262c9b70cb2) (w 0x19ac4b6420f9472 0x174c68544cd92ca 0x134e0438a56899f 0x13ce52b865f14a5)) (q (w 0x141e2cf85b10015 0x2bb2296c3a10581 0x256c56a452f84de 0x13bc58d45378ee2) (w 0x159e10d82648a9f 0x15ae2cd85ab1629 0x15b62cf85b1124d 0x268a2b7c2a504c9)))))) (q (q (q (q (q (w 0x24d22b8c2170eae 0x146a1e9c3d3079e 0xd7c41b457b892a 0xed45c3435986b2) (w 0xd7e29a8a2509de 0x34621dac48b07fd 0x741e643ff8e6a 0xfec1fa847b0032)) (q (w 0x7640e9800489df 0x16187800705aa 0x74e234846d0bdd 0x5fa278c4f11541) (w 0x454470417f8262 0x4ac65f45838212 0x3d407d87b88b0b 0xb546f240f586b2))) (q (q (w 0x5d45a083fe86b3 0x31f456981a310aa 0x5d609482d505de 0x92a0d1cde715a5) (w 0x92e4f480870d12 0x92c63e81750345 0x315c50f898f05aa 0x9f4141838f074e)) (q (w 0x2a4436582c10a5a 0x25bc5898cbb0b62 0x16d4137852f05f6 0x14944e48a590e9e) (w 0x17d42fd85550aae 0x7920d1cc4705de 0x1d4c296424b8e26 0xa6e4e4829a84fb)))) (q (q (q (w 0x1ebc23f86e91739 0xb54331884d1682 0x1abc148447f8406 0xffc1ab80fb1626) (w 0x31f416a847f1bca 0x2a440d082ef143e 0x11fe2da896f1556 0x2d0c2c8c0751969)) (q (w 0xb043898d65022a 0x165e0b783ef0746 0x2d0c36284f70031 0x15b46ad8ad50a36) (w 0xab41f7816f0b2e 0x270c14d847f0b2f 0x155c4e48a591536 0x68e57a81a30aaa))) (q (q (w 0xd0a23fcabf01c1 0xc3458b82c10506 0x27241be8b131976 0x1c4c38a81f68b8b) (w 0x281417f85c483ef 0x68e0d185570292 0x68a2e2c7bf0ec9 0x167c4cf41a395ea)) (q (w 0xa041d081d303ca 0xdca0e9c7710ea6 0x165a1b9c29b0f52 0x5d458045979392) (w 0x170c4c781b715a6 0x2e0c1c783a705aa 0xb0462b8a1f18fa 0x9bc65d852d0db2))))) (q (q (q (q (w 0x272417785250e9e 0x76439a85b512de 0x116c3718d828b8f 0x116e30681d90e6a) (w 0x1bbc3288b611ab1 0x31f4101845b0dd2 0x2a6c4e181a1143e 0x1cd40ec85c71946)) (q (w 0xbbc55585971522 0xb64648459786e6 0x2c4c1ab82f705ea 0x1e7c10286af090a) (w 0x1f240a483d903b2 0x1d7448a8b5f123e 0x1cac39e83350cce 0x28743fe8992840b))) (q (q (w 0x167c27b851a85b3 0x17243a982d885eb 0x17c4292898d03ca 0xbde3628ad485b3) (w 0x8c2f68d0b0b62 0xb54101831b023e 0xbd416c81a1143a 0x2a3c15686ab07de)) (q (w 0x245442d8ac1040a 0x10c4333875d123e 0x271419a872b0e7a 0xb5456c857c840b) (w 0xe9c50e87fd151e 0xb04296838f055a 0x14bc2cf85b11a16 0x27141028a990e9e)))) (q (q (q (w 0x165c39e83350f52 0x91a102c1a306e6 0x146a16cc1d100ca 0xf542c082f50496) (w 0x2efc467843d0bfa 0x92e2f888b31582 0x116c47786ef08fd 0x287c63e820315ae)) (q (w 0x2a4439a81d90342 0x2a6c555867b05de 0xabc15543739386 0x1d4c3b68323087b) (w 0x14cc08f8129143e 0x263c2e481b70496 0x2aac26389c90a4a 0x2a6c20485b512de))) (q (q (w 0x67c2b682f68497 0x1acc0bb419f8bda 0x1e7401186cf023e 0x31f416a8203033e) (w 0x1aac12581a1143e 0x270c2048373055a 0x272417781a31536 0x2964555829b0cf6)) (q (w 0x171c548419f840a 0xa6c0cf874f05f6 0x74c09b8b02833f 0x2b5c0fd8203143a) (w 0x236209bc525151e 0x7ac20b41d38212 0x68450e820302ee 0x17c42048137055a))))))) (q (q (q (q (q (q (w 0xf9c48a8b5f138a 0x2b4c4c641378e7a 0x14b41c783a7143a 0x167c2d88d0b0582) (w 0x4dc54c874f0a5e 0xcac1f3891f10b6 0x295c1b589e7064a 0x67c39e87a9138a)) (q (w 0x248209bc1a3040a 0x80c3e5419f867e 0xffc07d83ca840b 0x215c5a087af11e2) (w 0x92e19782d510aa 0xf5a14dc1d90f3d 0x812081c3310206 0x80c20b42058252))) (q (q (w 0x4a462c83d685ef 0x1be437b829285f7 0x80c10289150eba 0x816199873d094e) (w 0x1b2c1d282830419 0x2a643a7835503ca 0x28743fe89e7040a 0x14943bd8cdb017e)) (q (w 0x280c1be89c50be2 0x45c3d4898d0b92 0x2bdc589859f0b62 0x4dc0d18a0306fa) (w 0x2b0467340bf8f52 0x1d7448f891510b6 0x185463242058e7a 0x47c011429386fa)))) (q (q (q (w 0x9d468b875c867f 0xccc101833f04eb 0x9943f789e7094e 0x2a641498a8f0d56) (w 0x1e743a786cf0dbe 0xaec2f682c1143a 0x2bdc2cf85b11a16 0x1cf41d38a03138a)) (q (w 0x2fc3d481370346 0x28144e48dd2817f 0x2fe57a8137017e 0xbb209bc32f1a6d) (w 0x68e391852101ce 0x20b43e48ced07fd 0x76414880e111d6 0x80c16a87350cba))) (q (q (w 0x38426d8de481c3 0x1bbc22d429185aa 0x1272149c20301c2 0xaee5e1831b0e0e) (w 0xaec2e1870b04ad 0x1d1410187c50cd2 0xa6c53f42578812 0x27e454389dd14fa)) (q (w 0xbb62ac8a4e8537 0x1d720bac17902e9 0x80c56b4179978a 0xd5608b8306867f) (w 0xdae2cf85b119ad 0xa6a1b9c3a51af9 0x2b5457b83250d5e 0x26cc3bd880b0a5e))))) (q (q (q (q (w 0x30e40e2429b950e 0x15640708a4f1426 0x277414d83250d2a 0xd9453e8a870a4a) (w 0x14bc53f877b1016 0x2b5424a86af1366 0x2f1a14dc771133e 0x3cc36785210e26)) (q (w 0x1f245af82f915d6 0xb541eb891f122a 0x10240498a130662 0x1cf452786930ab2) (w 0x2a1c53e8727068a 0xd0c2978a7f15ee 0x2bb425582c706ae 0x26cc06040939366))) (q (q (w 0x7943898cbc8183 0xd0c14d80930182 0x2b5429b846d092a 0x14943bd899f1016) (w 0x3792049c7711366 0x21545ba8b4102ea 0x170c4c38ad30252 0xb045c1838f074e)) (q (w 0xa4c53f874f0db2 0xccc39e81d905aa 0x306543827d1426 0x96414181170419) (w 0x27e41be8b130d96 0x16d44b1877b0182 0xdac2d88a7d068a 0x2fc5438a850126)))) (q (q (q (w 0x110c16c879e8127 0x2b5c37386e303f6 0x2fc0d940c187c2 0x24e05f809313ba) (w 0x3cc3688be700d5 0x161413d8177076e 0x1f2442d82d50406 0x223448a8b5f123e)) (q (w 0x1cac39e875d123a 0x1c1c178406b8812 0x7142e186cf072a 0x28bc0358a130502) (w 0x26cc2978a7f1502 0x2d7c5608aed06ae 0x1cac39e875d122a 0x293c1f782f480d7))) (q (q (w 0x13dc2b2806b02eb 0x1ac2ac817480d7 0x2b5419286c519ae 0x27743bd836b1016) (w 0x261c2f6802280d7 0x216c18d811f0252 0x26cc16a83d7123e 0x5d610183330e7a)) (q (w 0x5d44fc837d06a9 0x1d3c53f8715095e 0x9f450989dd0582 0x35942c8858282eb) (w 0x5d42ac8a4f07de 0x1ac16083a30e26 0x26cc1568a85095e 0x2a1c04981b30d56)))))) (q (q (q (q (q (w 0x1dc40f0406b817e 0x2822049c06b0b4e 0x11ec009801d07a2 0x180c2e985f709de) (w 0x24c51186c50b4e 0x169c0b5409380d6 0xdca035c09300d6 0x330427940938dbe)) (q (w 0x1ae57a806a817f 0x29a20bac47b07a1 0x52403581b38f52 0x23d43e4829083c3) (w 0x298c4fa833f026e 0x1d343a4897d141e 0x27645358a610e1e 0xb120f2c06b0292))) (q (q (w 0x26ac13787b70ee2 0x2d5434b814900d6 0x1ac52f81e114d6 0x1ac4d581210292) (w 0x1774115420d8292 0x1c1c6ca879a8457 0x764081861f071e 0x2bdc3c889f50d5e)) (q (w 0x260c094822b0ad6 0x298c3a7826f1276 0x52403589ab067e 0xa463b886710e7a) (w 0x49c29884390579 0x187c1328707066e 0x1e4435786c90c1e 0x764531826f0db6)))) (q (q (q (w 0x2c5436789f507c2 0x174c5e3898315ee 0xe84500856b0b86 0x283c3a9827d0502) (w 0x2b045af8a690522 0x245c48a882d157e 0x27645f5875d123e 0x1cf410689ab14ca)) (q (w 0x292c338852513aa 0x52453589f114c2 0x2234060412780d6 0xf5c48a891d16be) (w 0x298453486710662 0x306204806b0292 0x1260a489ab0091 0x27d431a86930181))) (q (q (w 0x49c29289d50092 0x1ac1068a6b1496 0x77c30f40c18292 0x14d4202870706be) (w 0xe3c3cd85c305f6 0x1e4409481030d5e 0x8ac49d856b1306 0x304531874f04de)) (q (w 0x245c48a8abf1582 0x289c02489f507ae 0x19c439e89ab14ca 0x27c40938a690ee2) (w 0x2984106852513aa 0x1ac0a48a6b1496 0x12406f8a0e8093 0x52403589ab024e))))) (q (q (q (q (w 0x8ac2b5852e8093 0x37e07982528183 0x292c3ad81e50ec1 0x12603581490092) (w 0x49e0a489ab0241 0x2ca2024c04900d6 0x1ac0a482570252 0x26ac31c8a0e83cb)) (q (w 0x27d2106c14900d6 0x79419783b906fa 0x1b841548a63041a 0x2d546db82c10cfe) (w 0x29ac3b88747055a 0x1244d589d903c2 0x1ac5258a5f0aaa 0x25453541e18292))) (q (q (w 0x5240358a5f0366 0x8a04ac1e10092 0x47c09489830bc2 0x7ac3e240239356) (w 0x2fac101802304ea 0x8e4ec867d0e7a 0x2c52060c9ab0181 0x15ac2e9878b0d8a)) (q (w 0x8c507827d0502 0x1aac15680c114c6 0x12452589ab0ee2 0x52453589d5012a) (w 0x8e57a806b0a4a 0x2c52024cc4714c5 0x49c01140958ba6 0x6cc52f402380d6)))) (q (q (q (w 0xa4a060c14900d6 0x29aa093c66f026e 0x1ac0a480c115ea 0x30d404a86028183) (w 0x30401184410ad6 0xbb2011c06b0292 0x8745b6406b8aae 0x3066288998812b)) (q (w 0x18c431986110d35 0x7860fd831c8367 0x11620e9c11503a5 0x7961f780870d1e) (w 0x7240e58cc9120d 0x83600d8011002e 0x283212bc68f16fd 0x25b213aca1d0cee))) (q (q (w 0xf42148c95d0cee 0x45434242938026 0xaf66578b0e8537 0x18dc3ce85c305f5) (w 0x177426742d98d9e 0x12b456e827285db 0x2a1c2aa8a5884e7 0x22c034803085eb)) (q (w 0xc60ef83df01f6 0x1112034c5d90a85 0x19d41ed88510e16 0x1fc35341df83b2) (w 0xc7627a854285f7 0x37b2192cb810a19 0xa6c28d433f83fa 0x35ac629429b8a46))))))))) (q (q (q (q (q (q (q (q (w 0x1b021aac72f01fe 0xf745a4435f8bc2 0x1c441cc436583ae 0xede2cd860286e7) (w 0xf2e0e681cf0e45 0xeda1eec3810f21 0x174c12843e18ba2 0x10e61ed8ce0882f)) (q (w 0x184432981cb0acd 0x11fe3ac8d8488b7 0x121667b81491629 0x127608e808902a9) (w 0x1d542a1871d0ca5 0x133e6af8b9a895f 0x12dc26dc7511705 0x4c279c5d70c0e))) (q (q (w 0x348409e8133093a 0x12762cd85af0b56 0x29ac11b872b08f1 0x29846438b1d03a2) (w 0x29a45b9867b0e4a 0x122c03682d506ae 0x27d450781c7091e 0x292c58a89d91286)) (q (w 0x5ac3048beb0342 0x180a0e3c6030ba2 0x127624e84798bb2 0xf3c1e887510a85) (w 0x1ec400c801d08f6 0x166c2d584d70bfe 0x2bcc23c8503093a 0x175c6c5849c8a43)))) (q (q (q (w 0x127629085a70ad6 0x7423d83cd1bb5 0x13743d88b150032 0x71c23184e08a5b) (w 0x180c0b585d10a5a 0x71e290849d0c12 0x387c1be80c108c1 0x11e20e3c1c705de)) (q (w 0x11ec09044618b56 0x13cc0e383e108c2 0x1a743a88068838f 0x6400e847b07a2) (w 0x361c1f08c350026 0x1c3c0ae4069838e 0x198423a415d8f16 0xca41748794838f))) (q (q (w 0x10e4457839487c3 0xeaa21cc4e90aa2 0x8c536436186c2 0x2ea41a586428757) (w 0xefc1dd827904ca 0xeaa1a5c3a11126 0x10cc1dd43ab8f4e 0x2adc03e83d288c3)) (q (w 0x5fe0bf8217048e 0xf4e0e581cf0c9d 0xf2a23ac02313ed 0x11ea1e5c77109ea) (w 0x11e63038603091a 0x12760e481cd1465 0x4fc51d8d2f0a91 0xf2a279c4f50eb2))))) (q (q (q (q (w 0x2dfc4d345218ea2 0x73c0e486550cca 0x6c32f88d88a5b 0x18fa298c0170022) (w 0x10363a18209081a 0x27322aac7a91389 0x3240d545658f4a 0x4740a983bb030e)) (q (w 0x4400d8503029e 0x17a405b40c985de 0x97400b81ab035e 0x2dc0c383ba816f) (w 0xe3c0a7811d0192 0x6c46d897505de 0x140c0088985002e 0x5e633281788357))) (q (q (w 0x5e40d7cb1d1391 0x10b46bb89b30992 0xeec0d485450806 0x22f431a8189030e) (w 0x140c08e801715c2 0x54c03280110036 0x5e41d380b682f3 0x25d446d87370e86)) (q (w 0x6c00b8907130a 0x26540a782ef0022 0x83205bc011130a 0x265405b80bb059e) (w 0x6ba05bc1ab0826 0x9043b141798662 0x1d744e4874b02a6 0x2b8445e89c50cc2)))) (q (q (q (w 0x61e00d80170022 0x58432a875d035d 0x199c3ae4161830e 0x24540b0889d035e) (w 0x1cdc0bc80b7158a 0x5c00d88db0e86 0x131205bc011130a 0x232a0b0c6350a5a)) (q (w 0x6c46d80b715b6 0x2de4ba80170022 0x3cc00fcdcb003d 0x4400d814f1bc6) (w 0x1e944d94179802e 0x273416a8178830f 0x1d7448f87c90046 0x7a0bcc74302c2))) (q (q (w 0x4400d80f3075a 0x5e45f2401f802e 0x6263958be482f3 0x5e40d4c33117c9) (w 0x7ac29941798312 0x2f6445e84091242 0x7c1c78203132a 0x1f2456083190636)) (q (w 0x273448f891510b6 0x2bd45a180230eba 0x1d0c00b80110036 0x6a40c4850305aa) (w 0x195405b8179023e 0x27145fd89068357 0xcec20482cf00ca 0x80c4ca835d048a)))))) (q (q (q (q (q (w 0x247442d888d0636 0x6c0b0875d123e 0x72c0e480170022 0x27220d7c74304c6) (w 0x6a40d581af0eca 0xb540c48179023e 0x2b9c4d34189816e 0x2f0c14b8409136e)) (q (w 0x13a416a87430636 0xe3c24b41a98406 0x1ed471d850d0192 0x54c079808906ca) (w 0x1d0c4df89a1029e 0xb541438149139a 0x1954091820309d2 0x22740d4811f0eca))) (q (q (w 0x25d40c489ab0e6e 0x5c00888bd0812 0x382064c0b70036 0x1a2c45d89c50d62) (w 0x6c44e87650192 0x5244e680170022 0x32605b81891356 0x386218869106b9)) (q (w 0x130c26386071365 0xf6c21c8bbb0b86 0x22ec4e2860d0d62 0x10243b286550d1a) (w 0x4400d80e1117a 0x3860a489cd002e 0x2dc07081370191 0x3260c489ab0e6e)))) (q (q (q (w 0x2722070c5310001 0x6244d580e10192 0x36744d340b7816e 0x7c4ca89210812) (w 0xe3c4e6820305b2 0x4a408180230636 0xb5418789af028e 0x1f2442d8915032e)) (q (w 0x232c0b0875d123e 0xcc400b801b0022 0x36200fc7430e56 0x6c46c87510796) (w 0x232c00f80170022 0x7e00b801b0022 0x4457a8b43016e 0x26ca05bc0170036))) (q (q (w 0x32606c80690f52 0x2d0c05b80e111b6 0x5c00d801115ea 0x148446540b7938a) (w 0x236c03489b30aba 0x5c008801b0046 0x4de259842c8247 0x10c42af88cb063a)) (q (w 0x58600b80110036 0x1b8423d85750f2d 0x5844d38d870313 0x17643018607091a) (w 0x18d40c3875104ba 0x11ea091c123139a 0x181c2cc85a509aa 0x169461941618c06))))) (q (q (q (q (w 0x17742e9847b0353 0x26cc4d3816182c2 0x3842ab85591196 0x4400d8123135e) (w 0xe45f280b7002e 0x345429c85be816f 0x181c301848d026e 0x72451980170bb2)) (q (w 0x26642188187039a 0x12340c44123939a 0x181c6c38603026f 0x269c2b289b30bb2) (w 0x18d412e87510246 0x28cc4d580e111b6 0x7340e480b71332 0x48e00b801b0022))) (q (q (w 0x3064cc837d0181 0x2dc060812317c9 0x2bd42aa8b42816f 0x48e00b80110036) (w 0x176430181370c0d 0x26ac07088db0ea2 0x18d412e89a702c2 0x48c4d980b70942)) (q (w 0x6c0088af51686 0x345423c4137802e 0x17840cf41618bb2 0x24544ba811f074e) (w 0x23fc1eb801f02f2 0x3842ac88cb1466 0x73401c8161135e 0x101c09189b30392)))) (q (q (q (w 0x4457a8b430cca 0x4dc218842d0036 0x18d400b80b70942 0x73c0e48bdc803f) (w 0x6c00f88de8073 0x2b4205bc0170022 0x117c42640e18662 0x148a091c2d51092)) (q (w 0x123430141378b52 0x5e62cc860282c3 0x2bd45a1802301b1 0x36600b801b0022) (w 0x2d0a0c3c29f0855 0x36446d8af50192 0x32600b801b0022 0x1c1c2c08b590c39))) (q (q (w 0x120c1e040d98a16 0x17646d741898776 0x32423b846b08e2 0x1d442a18af51686) (w 0x67e06483d1079e 0x1e741df8aef0775 0x1e8c57a89268357 0x67c67b802311aa)) (q (w 0x32423b846b08e2 0x7362eb8db8835f 0x2aba0e7c5d11b71 0x2aba0f5c1490e5e) (w 0x239418a420d8046 0x97633d8aaa8483 0x1c0c38086f3044d 0x98e08a851e844f))))))) (q (q (q (q (q (q (w 0xb8c56f805f18b5 0x4c409d88da80bf 0x1cc03e88da850f 0x342c00981ae852f) (w 0x13643d5801d053f 0xb661b18354859f 0xaea19dc2c90865 0xaee3a282030812)) (q (w 0xc9e19382e904c9 0xd5625e84bf0a89 0x4a189c313043d 0x21421aec5b30b42) (w 0x15dc0b843658c1a 0x42e27c810a82e3 0xd921d6c03f1b51 0x1744339436583b2))) (q (q (w 0x98e1f882628797 0x18341d9820316c9 0xf7c09144398cba 0x1d0c16a8de50872) (w 0x4de088813687bf 0x7bc22c84d91715 0x2ac12a41ef87e6 0x10e61be809c8157)) (q (w 0x152222fccf315d5 0x11cc2de446b8266 0x1064009447788d2 0x123402744798d3a) (w 0x36d2027c573096a 0x301c3cc447b87ea 0x12fe2468458892f 0xb02001c0030ca5)))) (q (q (q (w 0x1c2c5d744c5855a 0x148624684e08993 0xe1e3cc83870771 0x14b64998d111255) (w 0x181a16dc2db067d 0x12342df45318746 0x119419d85868aab 0x3454181842c8677)) (q (w 0x27cc33b8a028607 0x1e9426d8a0688cb 0x155e034847489b7 0x12dc2ab84db13f1) (w 0x280a027c475009e 0x9ac4fc84db8f52 0x1bf2027cbff009e 0x12dc259826b9592))) (q (q (w 0xc763a5831c8aaf 0x1312027c04f04c1 0x1d4415844c58ea2 0x159603a84528563) (w 0x159e29e860108a5 0x114c2b5c07f1a59 0x136e26d82608adb 0x13e303804f0c05)) (q (w 0x364a23ac47517fd 0x50419445758852 0x9220a0c75905d6 0x326c631806107c2) (w 0x2fc21f0c7570c22 0x38c1e7457d822a 0xc7618e84270802 0x100628d8dd70afd))))) (q (q (q (q (w 0x2e0a213c7771a1d 0x1dc43cd86d70566 0x358418e8b2a8b0b 0x2e045d1431d89ea) (w 0x2c2446b87c901fe 0x4e40a9458791a2 0xd2413c856e8b23 0x15242268c088adf)) (q (w 0xec24f444d9b46 0x10ac25d8d028077 0x1d5c2118e208977 0x18b41428bb08b2f) (w 0xacc19645af83e2 0xace3ab821b0382 0x22fa1a4c3491995 0x3a6074834901da))) (q (q (w 0xd4c66580e3117d 0x1d5c0748723069e 0x992074c2e30c22 0x6c308821b0b5e) (w 0x38c19440ed81d2 0xca63ab80ed05c6 0x7c431682850615 0xa144148264850b)) (q (w 0x3a4076864b0652 0xb8c30887570036 0x32606489c481d3 0xc2c366837504c9) (w 0x18b40f183f9050a 0xf3c0f983110c5e 0x19240e081cb043a 0xb8c30887570c96)))) (q (q (q (w 0x12b401240ed81d2 0x1dc436d84a301de 0xb8c30885c113a6 0x165c1fe402581da) (w 0xe6431681f319d6 0x1c8c280846d0d9a 0xb8c30887571752 0xf32012c02501d2)) (q (w 0x18bc02081e30b2e 0xb8c30881f1050a 0x9601280ef81d2 0x1841e783110855) (w 0x86c36e82b3125e 0x3a41718611004a 0xf32012c0c901da 0x7cc076c62f0dfe))) (q (q (w 0x192c324821d079e 0x9406480e90c22 0x6bc46c41c18eae 0xace07681f30397) (w 0x7c414285170c5d 0xcb43c984a30e46 0xacc10e892f00c2 0x32407482e30c22)) (q (w 0x960e08757004a 0x3a40768ceb1801 0x3b60648611004a 0x7063ab84291c41) (w 0xc2c31683750d99 0xf340208ceb07f2 0x67c46c42858c22 0x994142862f03e6)))))) (q (q (q (q (q (w 0x193c1e9821b01de 0x3b407482e30eae 0x67e30880250382 0x13ec39187890d99) (w 0x78c1fc830b0026 0xf3c0f9862f0c5a 0x3a4171875701de 0x107c30881c101da)) (q (w 0x3a6012819f084a 0x440e480391b81 0x3b40cf841f01d2 0x9630880250382) (w 0xb8c1d8815f04d9 0x1d5c01280c90c8a 0xe6414845a804b 0x332c482836d0752))) (q (q (w 0x9406482e30eae 0xea40f88bb081d3 0x4ec05040ed8946 0x25441480ec8143) (w 0x87432980c905c6 0x25601286110eae 0x1d5c45f882b01d9 0xde401c40ed8192)) (q (w 0x72c5fb836d0752 0x3a404a80ed01c6 0x9406482e30eae 0x29dc3d18a7a804b) (w 0x256277862a8073 0x29dc071c4e905b1 0x3a65348aad12da 0x3b610e806113dd)))) (q (q (q (w 0xcac4f4825d14b1 0x29ac0a48a7881df 0x16642d2800a82bf 0x9241748482833f) (w 0x5fc0438a2b0646 0xf720e0c2170d12 0x3241a141e38d92 0x16642d289268437)) (q (w 0x7ae39481ea843b 0xdaa12ec4a70679 0x1ac17a426d8b4e 0xa1e09f8286850b) (w 0x2d42159c5d3076d 0x96c06542e9873a 0xbd63a284f08197 0x105a0e4c1c904e5))) (q (q (w 0x13ec0e742738eee 0xc2e27e846a839f 0xdda188c5e70aad 0x1ccc6c443298b6e) (w 0xcb639883608657 0x9aa19ec13b0d31 0xcbc392426b8bce 0x49e11281268693)) (q (w 0x14b21a7c32f07bd 0x19741b243618e86 0x6e63a181b886cb 0xf9215dc6690575) (w 0x1d0c15e436b8abe 0x20604081ee857b 0x23a0f7c7190acd 0xcbc002408f836a))))) (q (q (q (q (w 0x33415380b8800b 0xcc450a42a781a6 0x62c1d689fb02fe 0x369c03b899b079e) (w 0x3240438bd9041e 0x5fe5168beb0caa 0x9d410b83e10ae1 0x2fc30884650662)) (q (w 0x5fc5f586550192 0x2fac32a80c90156 0x3dc08e437582fe 0x2040178da706ef) (w 0x5fc1ba808717b2 0x140c2928beb0192 0x5fe00086550292 0xdd6064850306ed))) (q (q (w 0x13342018c2918a5 0x43451889fb1336 0x55408f83750102 0x1cf404381531b4e) (w 0x154c27481490a06 0x313a040c0010caa 0x18cc26c86cd013a 0x524020803f08b2)) (q (w 0x1060aa80010caa 0x72c61380610fb9 0x19540a98da70082 0x20412e82b70c22) (w 0x1d3c10f40418002 0x184432a8131043f 0xdd6000825d056e 0xdde4f586791559)))) (q (q (q (w 0xb6416a839f0981 0x53c08280e70672 0x86419c40e786ee 0x112c16a82d90c12) (w 0x4c41ba84c10836 0x1fc03a81cb01ce 0x5fc2a984e90082 0x2041bb836904ba)) (q (w 0x87a020c0010292 0xe62040c655002a 0x111c225862b18e6 0x52421181cb1b4e) (w 0xadc12e86110caa 0x184404040e78002 0x415b825d004a 0x72c61387dc804b))) (q (q (w 0x97430880e7004a 0x960008655056e 0x369c10780770395 0x940438bd9005e) (w 0x428180410316 0xd340d840258192 0x326c07685708083 0x296a073c6110103)) (q (w 0xa4407482d90cee 0x19dc55640e98a06 0x3dc07440ed94b6 0x13a4022846505aa) (w 0x524064817f0aa6 0x28b405f80e704ea 0x149432a875b01de 0x1812074c001004a)))))))) (q (q (q (q (q (q (w 0x3a607484930916 0x21f407f80ab08c9 0x140c2ca87a30ffa 0x39c0a480ed0192) (w 0x1d6c0778a2d017e 0x14940008655004a 0x2ae07485e10b86 0x3a64c086771319)) (q (w 0x2ac0d8c0f70521 0x943ad80ef0192 0x78432540ab8002 0x9520f0c74f0f3a) (w 0x87e56984650752 0x342c3bb879b071e 0xbb40f086d90db6 0x34d445b885b0f46))) (q (q (w 0x5fc32a85030252 0x18443ad80ef0192 0x3b405f874f145a 0x2ac0008149004a) (w 0x1844292808083c3 0x1e743bb835a84bb 0x17843d183a71276 0x97413a81e101d2)) (q (w 0x28b43ad80ef0caa 0x9407680bf0e9e 0x78605580010292 0x2c2428485950361) (w 0x193c0fd831510aa 0x7ac5718403086e 0x32432a855309d2 0x1d3c516861101de)))) (q (q (q (w 0x1e8c52b875b017e 0x6c6000814901da 0x6c445b885b043d 0x96407487fd071e) (w 0x1ddc06b893b0f36 0x3240bf86550a06 0x2fc3a78a2d01de 0x1e8c3ad81e10b86)) (q (w 0x40a4802501da 0x90457140d7861e 0x100c0fd80e90ffa 0x30ec325838f074e) (w 0x35c68586d90f3a 0x18440bf8655061e 0x2ac05f874f145a 0x1e8c52b81e10b86))) (q (q (w 0x94000814901da 0x2ac04082748157 0x1d6c07786550a4a 0x405f8a2d0c22) (w 0x7b40de4081804a 0x2372022c611008a 0x2ae1e783d108fe 0x35e53e83b314fd)) (q (w 0x3a6099813d11c1 0x5fe394855f0eb9 0x2a3c4f381b91531 0x123430341b1943a) (w 0x1c1c19541bd8c06 0x2c2455f8b0483c3 0x2d4c384844483db 0x13dc2cc8d52843f))))) (q (q (q (q (w 0x2bd40408aae8483 0x9d65fc8a8884bb 0x235212ecaaf04ba 0xe7a148c113020e) (w 0xcae09882b785d6 0x972091c3e30245 0x6ec0aa425d95ea 0x1ce412e8a6d18d6)) (q (w 0x2aba0ddc25d14da 0x2c406743398b8a 0x9d42cc84ef09ae 0x211c08582c9007a) (w 0x249461688d50112 0x14944e68197191a 0x306431381bb029e 0x9745368d8f06f2))) (q (q (w 0x1c84616403d82aa 0x264403380b18afa 0x9745368155007a 0x189c46a403d829e) (w 0xce2067c75f0316 0x97453680cf007a 0x3d4586403d8376 0x33e198872b1722)) (q (w 0x3d609e813311a9 0x29ec64685390079 0x55405880f500ce 0xf608b814f0c4e) (w 0x16a033cb1d155d 0x142c28684eb09da 0x42e09e8dcc80b7 0x62c0858bc111a9)))) (q (q (q (w 0xf4536825d14f6 0x17e41d18520832f 0xa443018af31772 0x17644e6813d01ea) (w 0x65c12e8a7b04ea 0x155207ac03d14da 0x17643018af30a72 0x3d41e589190e42)) (q (w 0x97453d875104ea 0x29ec033803d14da 0xf601e8a6d04ba 0x148a033c75b04c1) (w 0x2ea43e140f587ee 0xcec522419784ca 0x136c4fc41bb81ee 0x13e2ec804e84c3))) (q (q (w 0x2812148c48b0a45 0x984027806708ea 0x19e2398426809f 0x5ac67b84630071) (w 0x169c01c42618c12 0x358c0b4403984c2 0xe40b4c59909ee 0x8fc4ea8a6f04c3)) (q (w 0x29bc3d48a76847f 0x1104242426184c2 0x29ec61a82c98566 0x98455a8a770f46) (w 0xacc67b423f847e 0x288c304816b091e 0x265a130c2c90b4e 0x10c413084690b56)))))) (q (q (q (q (q (w 0x1324538426194de 0x26bc1c782ad062e 0x33dc04984ab0776 0x2fac2c0859b0b56) (w 0x26bc09089db0406 0x9ea049c1a11422 0x25841ab82c981fe 0x2bdc0278d9f15da)) (q (w 0x216c3e48b090126 0x28440bf891f122e 0x4845f581a1188a 0x8fc1308a4d0cee) (w 0x29bc4d787a314f6 0xe2049ca770f52 0x29bc0498a5d0566 0x29dc3d487a314f6))) (q (q (w 0x29c41ed860e8073 0x1e44156804f0d5e 0x174c2cd8c9315ee 0x9bc5b48a5d0e9e) (w 0x14ba049c9af14e6 0x2afc04984850b56 0x276c5f5817f122e 0x297411581a1188a)) (q (w 0x26bc539826f16d2 0x293433b80390242 0x1e8c5378a7b04c2 0xe64d78a770f52) (w 0x3fc049c36304f5 0x8ae2e986028243 0xf5a11fc3a9009d 0xdf40274261899e)))) (q (q (q (w 0x73c0e680188567 0x73e3bb879a839b 0x179c65543398e9e 0x3d62d280f48677) (w 0xb6a1a6c13d0ae9 0xeac53442db85ba 0x4be09781ca85bb 0xd6e53d825d14d9)) (q (w 0xda61768d1d1a15 0xd921bac5e300cd 0x48e16a83ff0246 0x2c921bbc5870bf9) (w 0x59e3bb85e302ce 0x2aaa1bec5e31a15 0x72a1cccaf517f2 0xe76056841f0aca))) (q (q (w 0x38418d829502c9 0x59616a83310e7e 0x13d45eb8cb906f9 0x9aa14ac7511b92) (w 0x342c23c835586aa 0x178c339437d8192 0x21bc06743a98ea2 0x82426982cb0f92)) (q (w 0x6c44b6891f040e 0xca4111875d04c2 0xab41cd83a5041e 0x2a7c064838f0436) (w 0x1cac39f830f147e 0xa54534855d0662 0x2a6421083a906fa 0x8c53b8a57083e))))) (q (q (q (q (w 0x33e57a8aab0732 0x2a64547820f08bd 0x82401483c4840f 0x22ac32081850a16) (w 0x1c1c2768b5f0f8e 0xbe46b68849109e 0xd5c2c080ff036e 0xd1c589878b12da)) (q (w 0x1b3c10386150d8a 0x107c54c80cf178e 0xcc4395873f0806 0x26343b8875105aa) (w 0xa54534855d0bd6 0x29dc1d4837d08fa 0x2bd455583990046 0x123c0ae402994ae))) (q (q (w 0x7bc2a240cf891a 0x1524185856b019e 0x3241d4837d0052 0x8c53b8a570ea2) (w 0x1f2416440298732 0x365c48f835712da 0x1234247875d0f22 0x29a422986550aba)) (q (w 0x1cfc6e483ed167a 0x8c53b83310e56 0x16e407b81b0819f 0xe3c36c8a691472) (w 0x9ac27a8a8f133e 0x342c65c84c50582 0xc3c0648d15019e 0x29dc3a885f10662)))) (q (w 0x33e03f87710046 0x107c20c85411a1d 0x4f409981cb019e 0x29dc3a887710052) (w 0x2bd455583990046 0x2994ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9076870067984906371238),(2,421967749017621098016838501415330152333316),(3,1491011),(4,100616253898804),(5,981897982156013608),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1335399),(17,2072663),(18,1013420425197838421),(19,15099961385),(20,504456489411731509),(21,9150346227178059522133),(22,1076464776694218900),(23,8449514108801221148808),(24,126034243265919892595023877),(27,70126110207823587592184006),(28,14362288214),(29,4787215711312213236697871265726632),(30,16912916604),(32,8191210156572640796814),(33,1049447026616762533),(34,574474002144062851231320973444),(36,136903425572948),(37,3689691127350883926025),(38,138546586189921),(39,1474612),(40,126456119599272),(41,812120101089506725772176728081),(44,122060220211335),(45,56494542842844045061542538519756570630),(47,12282404999),(49,1108003719927357575),(51,135255367074011),(52,16980386007),(53,1008916275814670423),(55,15033409657),(56,9150242665829321703544),(59,69823878752916079658573959),(61,923348437818286213),(64,123703179010133),(71,386578382959305066761281567924922548912145),(73,93091900341310668878880788),(74,71335183677961896652873934),(76,609138438605956388100018323558),(78,138554371571901),(80,127005875388551),(84,136354542641272),(85,7932829615108083712054),(86,127008023060627),(87,105016045510818),(88,117110136184965),(89,12617851042),(90,1031445275242733749),(91,1884323),(94,12148088994),(95,126457259958377),(96,16979877940),(97,11812487325),(100,163),(101,95117487751301),(104,222108194734179),(107,881482829618542753614930550825),(108,3969995471398112142440643948776986443931746324),(109,129660504112334830194294803),(111,9335079442970970398741),(112,93696215663658443332821014),(113,309511609399492896150295822365),(115,70126220964852521781092521),(116,1008924524165496928),(118,1135017065582633065),(119,136352864993385),(120,118209647952019),(122,1013427027905249413),(126,1135030259520774240),(129,299612924825390811113144623135),(133,14430052487),(140,990909029500035205),(141,1013430327111630998),(144,93091900341327161687711773),(145,255046176605932330365764313108),(147,35667481106718509660282921),(150,10939973686),(151,87421308944516),(154,70126184003803232857030790),(155,123709353918621),(160,118209782268051),(161,126035128804232467466305562),(162,93091568025198314727579668),(164,16979255381),(166,1139547053220429896),(175,1139547059529613432),(176,123709958004941),(177,309521886043736398337828888605),(178,3456780220052196516919280683034774613589639172),(179,544759813907196506535418372228),(180,15101288661),(181,15101296847),(183,125908377215123),(184,995397782834733202),(185,1116980128896811128),(186,65894242622850078675615876),(187,108202919607636518030991401),(188,123709958086869),(189,9150598491985956544632),(190,107598678058758090038738980),(191,113643491687322916473086008),(193,9150598490336890331256),(195,8302025742748487311494),(196,12617990309),(197,13490364549),(199,15101198543),(201,544759510679549846363074347148),(203,69823804956922690296709282),(204,107599010140684363212816420),(206,1008892638194090080),(207,8302030245798761267240),(208,2072759),(209,41543364900656515875497789603230171316),(210,9335083946569658286237),(211,389300641935232441916208542080267184160785),(212,123709353992393),(213,138003609010338),(214,1228809),(215,80273342496881),(217,74962108710744078725480612),(220,2109625644956379683443027552411689),(221,135252212465821),(222,15101313229),(223,107598678099294884866072612),(224,8523301086195570983062),(225,139104731644087),(226,16980492471),(227,812122821726039217393512292420),(228,1139531664151920805),(229,9798992004),(230,9076811512392852275335),(231,135254830178494),(233,117107988676720),(234,9224480048821309071494),(237,815247201072857245),(239,2048766032816022954160487756275732),(240,107598235323379625314820132),(241,139102986543277),(242,1031441426616492201),(245,136347294294101),(246,1032473428561955796015093415956),(247,626465065425896260254897348744),(250,810742502202318980),(251,9113718510239037694120),(252,1026919682631049348),(255,108203030288100962167349295),(258,20106926453280817346578104861594148886),(261,262474118076930293647676858374),(262,136347764326487),(263,126459139006569),(264,123159597981865),(265,309519165997544756919495245870),(268,1013431426018943123),(269,1564844),(270,9150598491986426708088),(271,17282012686477014779928353361143037972),(272,1035923583082487942),(275,304565894498710824090293936201),(276,761165517469425716),(277,15101296859),(280,516157),(284,711654512695975969),(285,69823804902881143901438114),(287,103915527094324),(288,1031448024424554697),(293,93997782959210404992327709),(294,1117016417612955768),(295,8265145769249046364316),(296,16779034807),(297,9335079442970970398868),(298,70126147101307335890870441),(299,8449626716386238996644),(302,138546787311701),(304,2454463747326441687233791936340006),(305,117112082866309),(306,102266259734690),(308,74961702832839809687953528),(309,130856313807046),(310,1139532216055480416),(311,139103724609698),(312,544992185599828041),(313,15101288631),(314,138553498501241),(315,1026918033095172228),(317,11363739317949035880468),(318,16980238519),(320,16980361399),(322,1117015866312695895),(323,100615448461398),(325,1008916273667170389),(326,1040442027324833961),(327,9335097462319430082761),(328,990909030037299348),(329,65894242622850079749456006),(331,963863238788849750),(332,1121519459363487840),(333,70126147137343280272277672),(334,9335097462319832735945),(335,981897982155833478),(336,99136086568917154631327761),(339,62871743390167550533894278),(341,1139545961091547310),(342,139103590408354),(344,9335178527112857051298),(345,16980090932),(346,16040902799),(347,12282151059),(349,2089306092919866334079714331009046),(350,56830784621824533255351299632825557014),(351,1126035158518300834),(352,139104731390142),(354,1139548159980699836),(359,1013429776953229513),(363,1117018059967373385),(364,309511609325692409056575504413),(365,262463237633895815541051154436),(366,116554742816852),(367,111229993457179255739383856),(368,16979869853),(371,109957673000977),(372,100617059377302),(374,123710025072752),(376,108202919607636519910301769),(377,131407076245671),(378,12617996333166656675859),(379,8376892688969730191000593328693289),(381,117111478468741),(383,1116974629257904180),(385,74357424408493128867758280),(389,135254360244371),(392,14430118095),(393,609136625549358428175966994583),(394,11437260579666835849238),(398,9187478468785342161058),(400,105014636109975),(401,104465886920854),(402,56498437090246746967971531993240739860),(403,9076622338665963864214),(405,1499283),(406,93091900048575593386975273),(412,127008492970174),(413,1117015317564457080),(414,14429905031),(415,2150098843603716459575852614696964),(417,12819202210),(418,1026943868463816800),(419,1139548160047816861),(420,257522055762161382530610438152),(421,128108608282786),(422,127008023134343),(423,255046176163273525740431646761),(424,8412710707491904209032),(426,118211393142934),(428,93091014622876103441031209),(429,138552828133500),(430,995412629462950021),(431,123705931063453),(432,943343559232885840658659852310),(434,255046175978743030759926603796),(435,105014904504479),(436,1013429776617644144),(437,5131749246880417983070683349295145),(441,9298271529816292950212),(442,135255367049431),(443,1293575266693436616392332449103062412086738973),(450,3481969),(451,9224480048820772126908),(452,96767896182941),(453,9150634525732254580777),(458,103366958029716727928602697),(459,279808000370424893023302664236),(462,8523364150336397279364),(463,12282380438),(465,14027448510),(468,14698602646),(469,954825249919787092),(472,125906363785349),(474,1026935627428962436),(481,7933032307332180639879),(483,30226798351064124178899015),(484,120960709206197),(486,887298196832829572),(491,13872496536165005320245),(492,36573806527533662142373929),(499,113643491687314119574593577),(500,959379434061930644),(511,93091014604860055328464916),(512,41542878107970445532528149560772698246),(518,108202919607636518232317959),(520,108202698242201285713911815),(521,11437445230550093045801),(522,12027664488512367419398),(534,1035941177416278150),(535,1035945575865442438),(537,103915527094429),(540,130305819648181),(542,9335160518212442374311),(550,74357535124984168784773257),(558,102762421305909871135760404),(560,104465282908317),(563,15053020595190753755202),(567,108203399286036679835312166),(568,932334193106534532),(571,1135030266232430748),(572,8043748802220925706402),(573,1031448024021835924),(576,126037490086533300331364372),(580,18278994567678179608431527191204118550),(587,1126035159524901008),(590,14295670947),(594,15033368672),(596,96768567296159),(597,139100905914530),(599,8781690632659889864870),(600,129661352860747545828704270),(605,75566940487878873294815366),(607,8560284658432313163912),(610,1139536614236217506),(616,104465752670353),(625,123159329702032),(626,1071984270166769830),(631,1031444175731146949),(633,8486470664937690030214),(639,936859236700815493),(643,9335047913926496157736),(649,1441951),(663,139103724863650),(664,123709957988542),(665,12617996333166656798742),(667,16980345005),(668,12148162717),(674,122060220711062),(675,8523395679379461947524),(677,1013428127551529110),(679,2150150844642001512495154605703212),(692,824256599887724694),(693,950370033166598281),(694,63778511735538742046507154),(695,105016045478050),(700,14429520007),(701,1067474072261771469),(705,1008923424519667808),(706,1139545960554922146),(708,12617793681),(712,14429708424),(733,1135030266232471708),(738,136903493329064),(749,102266460979345),(751,124824616379946375282081811),(757,16980304031),(763,123710025072775),(775,107598382910851808959569961),(777,15436906723),(787,1212551),(803,131404995559591),(806,125906229469331),(853,16980418733),(865,12282249373),(870,138554371571884),(880,131407076245678),(894,118211594543302),(902,139101979844796),(924,117111478722729),(943,959377233696587923),(974,15973728446),(981,1013429776953188487),(983,3481897),(987,16980222140),(988,1823994134176776196),(990,1842008532686258180),(992,96768701513885),(995,3514653),(996,3547445),(997,1022566885453503851782761398294),(1003,3481873),(1004,3547409),(1020,2474681780119004701627357191184404),(1021,3416349),(1022,819742001116930071),(1023,81921133150260),(1024,3547421),(1026,3514655),(1027,3547423),(1046,3547433),(1051,1819512527466643500),(1057,14942340130748496445506),(1064,2109620692288900960889202582781972),(1069,3547447),(1070,1139537164461859022),(1080,3187015),(1093,99438502491269246541676566),(1094,3514697),(1096,89467447095659424043532296),(1097,15503646895),(1099,126035018231867610875183154),(1112,67),(1114,1906761930002459846718472539512863),(1134,819735405523927094),(1139,3481957),(1140,14429905044),(1144,3481959),(1158,124826092412252981700476978),(1160,8486470663287281696936),(1170,8412530547011919970441),(1171,1117012568181407864),(1172,1116993323036344440),(1174,3416445),(1176,963870386419851397),(1181,137455464095903),(1184,900799097895395409),(1196,13490380935),(1229,70126110207819738898407560),(1231,1139548159980830924),(1271,12282282134),(1302,125357748330601),(1312,76473782530140620854042834),(1314,135252212514960),(1316,1139536065151541458),(1320,2352974934330993490893130210467860),(1370,1008923978503233625),(1375,3416421),(1376,3383639),(1377,2810185),(1378,3383607),(1380,15973728467),(1381,12617996333166656643094),(1382,9150620954450769551431),(1385,93694961032856553415680031),(1386,16980476124),(1389,14430150815),(1391,12282405014),(1392,13490266262),(1394,959382182841196677),(1396,139104731250799),(1397,108203214782563847118823494),(1398,16980345020),(1400,16711753897),(1401,15101255888),(1402,249),(1403,16980345013),(1405,15101296799),(1407,954862087519248519),(1412,3416405),(1413,8707894651363880632489),(1414,11363739315200122454036),(1415,103366958002694580072947734),(1416,1013427028241260745),(1417,16980476092),(1422,2040023),(1425,10537205893),(1430,104465887019158),(1435,9261265428585760825506),(1438,1044947826982305928),(1440,3416373),(1441,1116972980930379896),(1450,2040040),(1455,3383655),(1463,102763306749625409193877524),(1464,1134986279256465449),(1466,36572293687334791498874900),(1467,812122821762932697843544236040),(1468,14429905059),(1469,2393611563733162676467502080507924),(1473,139104731644126),(1485,93696104730989123407880230),(1497,103367511432038389325045782),(1500,12147892357),(1503,3481929),(1504,14429888659),(1507,139104731644094),(1508,732891031327367257607480066056),(1509,1031445275242299525),(1510,1040455223679312073),(1512,139102651064477),(1516,13490266260),(1521,118211795779732),(1525,15100870713),(1527,841837009925958029095454613524),(1532,16912425057),(1536,118211795779765),(1538,117112082432133),(1541,1108009218089869510),(1545,2810153),(1546,103669226170917107970375688),(1547,673463562728653939856134774792),(1550,389300641935207681905832873525591345864708),(1553,1135043453593198689),(1555,1368199),(1557,287233222348656069942127542292),(1560,940872213290279999756806357052),(1566,123709018448029),(1567,123709756727453),(1569,9076870067985173766183),(1571,2040039),(1572,1228933),(1577,102763306749625409194074141),(1579,136353804632183),(1581,12282380454),(1582,103366240837765),(1583,1135011022027219100),(1587,14295416979),(1588,963880278937100359),(1590,123153691910240),(1592,1071983718196297894),(1595,1126035159524974767),(1599,1116992766971650089),(1601,109959283810345),(1602,9297978755151536250903),(1609,139104731513022),(1612,13208332683068297371689),(1615,1116994974048518160),(1618,139103120842942),(1619,136347831435361),(1620,1116979029250982008),(1622,9335169512214873211000),(1626,7674777890300112208007),(1627,252559716987521837668862312452),(1628,118211594543305),(1633,262463237744553761983627837444),(1639,135802303979684),(1643,1008926177124515936),(1655,93091900318794869966807076),(1656,76170591758968490734878868),(1662,8412674679794329354372),(1666,138000857333908),(1668,108202698242201285109932073),(1669,119860593524848),(1671,1126035162209697998),(1674,14698602694),(1677,122608969900183),(1678,123709957988553),(1684,118211661512887),(1688,10671497351),(1689,11275083816),(1696,1062977070912282820),(1697,1108003720128938134),(1698,103366958029716727928627222),(1705,1031445275242807497),(1706,122058542817455),(1707,102762421346446116274118676),(1708,107598678099293235598630948),(1709,120960574890117),(1711,3088695),(1712,120960574963845),(1714,1031441426750709908),(1715,887312492832915590),(1716,130856984756383),(1721,1044962122311262409),(1724,1013430876867518665),(1726,130856984895678),(1727,14295302277),(1731,123709488226505),(1734,762606126184779812882075762717),(1743,16980344989),(1744,2924853),(1745,1108003719927685270),(1746,127005875388591),(1747,1204360),(1749,127008023134415),(1757,130307430326444),(1758,122060220711047),(1762,118210252169382),(1763,14295834757),(1764,1139528917520589001),(1767,139102986592444),(1768,118211795378312),(1770,8560329692229227577479),(1777,14295474326),(1830,138553498476640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4426c83751a15 0x107c20c8a8515e6 0xbb40bc8368819f 0x29dc0128a690352) (w 0x29da067ca85019e 0x5a453480251a2a 0x2bcc26c836881ef 0x33c07b802514ee)) (q (w 0x6a41b4415d950a 0x3dc0ae8a69150a 0x2aac0148a85019e 0x72a014ca5715ea) (w 0x33e0c58bc10216 0x1ce43af86270395 0x29dc0128a690ffe 0xa4027818b019e))) (q (q (w 0x9657a8aab14ae 0x8c0128bf91509 0x9657a8aab14ee 0x13653b80230099) (w 0x295a07bcd6717c5 0x94014804f019e 0xa6043802e804b 0x27bc69486470a91)) (q (w 0x4fc3ac83a1178e 0x2aac5fc802314ee 0x2a140128a1d15ea 0x1b840e18bf8805f) (w 0xba43ac8a851b46 0x2aac064813f0382 0x33c390839e819f 0x2a14555804d027e)))) (q (q (q (w 0x287452b8af5005e 0x13f4488402f804a 0x31240e582eb015a 0x13609f810b15c2) (w 0x33e4ac81d3029d 0x33c6e381310395 0x13453b808114d2 0x9450e802f12b2)) (q (w 0x9657a8aab14ae 0x33e4b0808112bd 0x15602b80550645 0x4fc279806313dd) (w 0x162c2c7895e80af 0x576011803880c7 0x29ba019c03308e1 0x174c19c41b18046))) (q (q (w 0x1b64212826a8383 0x77c383821e8387 0x5c60b8818c83a7 0xf6c33a81d903a5) (w 0x74e3d38024831b 0x7641ff8da10331 0x4be097814e8333 0x4ae095840b0a65)) (q (w 0x1ac42ca822702c5 0xcfc5e441638cda 0x5541968cef00ca 0x3e4080882d0f92) (w 0x183c0cc88eb01e6 0x40609e81ca81f3 0xc3c00386b101f1 0x7641ed82d50e5e))))) (q (q (q (q (w 0xb6c18a40f98cea 0x66618780070632 0xa0efc6d91af9 0x151a001c6d90966) (w 0x3dc02742078202 0x81c099854681ef 0x162405784d0840f 0x826183804e815f)) (q (w 0x4be6988bb9025d 0x136426a87ab0525 0x4e0098174843f 0x16740bac019053d) (w 0x5d210cc5ad0432 0x179c5c14175803a 0xb9c4a342238db2 0x4e00c8012844f))) (q (q (w 0x9ae2d185b702e9 0xa4e2cf85b102e9 0x3240e1c1c30a5e 0x15fc07283cc852b) (w 0x972072c51b1ac2 0x19a14fc14917de 0x100428e42c98ea2 0x13a16dc7730b3e)) (q (w 0x1cdc1bb42e786f6 0xc1e2e2804e85d3 0x179c37e84bd1705 0x13bc6dd43198ea2) (w 0x161429b851b0bc6 0x13d418c850715aa 0x265401189db0ea2 0xda609c814e8653)))) (q (q (q (w 0xdde6998af313b9 0x181c30485dd033d 0xddc4ed808113b2 0x34cc4ee8af513d2) (w 0x2be057804e833f 0x166c1bbc7a313d5 0x67c24683110016 0x34cc4ee808113b6)) (q (w 0x17643018af513d2 0x2bd44f4808113b6 0xdda005cd3313ba 0x27a400589d90652) (w 0xf0a005c9e715ea 0xfbc14d419f8832 0x51639881448537 0xc0a087c10f009d))) (q (q (w 0x3d2181c4730bc6 0x1a0c12a40f5822a 0xc461888af284ab 0x13a182c305009d) (w 0xdb402743098612 0xdb61bc804e8653 0x13a08bc117009d 0xbbc08e430d861a)) (q (w 0x41e083804e823b 0x13a089c113009d 0xbbc1c642e385c6 0xc06180804e86ef) (w 0x13a172c2e5009d 0x7cc02741f183e2 0x7d617781f483e7 0x13a0fcc2ef03f1)))))) (q (q (q (q (q (w 0x3174027437995be 0xdf6600804e86f7 0x317a1c6c4d1009d 0x2494027439985de) (w 0xece3af804e875b 0x13a1dbcae5009d 0x2d402743c395ee 0xf166b3804e816b)) (q (w 0x13a078c0f1009d 0x193402743c98792 0x846108804e8797 0x2bfa1e7cbc1009d) (w 0x1ce402743d185de 0x62e0c5804e87a7 0x13a1eecccf009d 0xb402743b18762))) (q (q (w 0x146028804e805b 0x13a1efc539009d 0x76c02740bd817a 0x68e17781a283b7) (w 0x13a0fbc1f7009d 0x127402741c98392 0xf9621c804e87c3 0x13a02fc05f009d)) (q (w 0xbbc01d4045808a 0xf601e804e8077 0x13a1fbcd05009d 0xa402740b18162) (w 0x4be097804e8053 0x13a14dc2ef0535 0x124535404f84aa 0x95616a8d8c8093)))) (q (q (q (w 0x2912177c3d10c4d 0xe363a983a1071a 0xfe611a8c430885 0xff62ee83a10a61) (w 0xe41ffcaf514f1 0xb3e26a82ce8803 0x29420b6c57702d9 0x102e39780ff06c6)) (q (w 0x181c1678bcd0591 0x9a430442c98bb2 0x5ee6c3817b187e 0x11ba0e3cac3038d) (w 0x13fc1ce42698df6 0x123c3c8439d883e 0x9bc3c84417891a 0x1e8220dc9c9155e))) (q (q (w 0x1b6434484af0642 0x1c7438c85451ae6 0xc8620f87550a86 0xc4e308874f0625) (w 0x2f2a212c4f51971 0x1e8c54c4427822a 0x73460582db153a 0x26ec18e8a9b09ea)) (q (w 0x36f20e6cbcd0ba2 0x1c3c28e80e50842 0x2f342e889bb039a 0x2c446bc817509ea) (w 0x13d458840e589ea 0x152c08d8018839b 0x146c1e6813d0842 0x13d46ad8109003e))))) (q (q (q (q (w 0x13d428e81cd01ca 0x39620a8d088033 0x166400e81330a95 0xca00ec0190b4a) (w 0xce28c845300b2 0xcc28f83f10201 0xb3c23c854b0bae 0x166427a80c902ea)) (q (w 0x6600e80190b4a 0x2d7c18b87091a11 0x7648f891510b6 0xce034815d0091) (w 0x1d443bb85e30f2d 0xb54198831a8203 0x7360a4825c8237 0x7212ec7150611))) (q (q (w 0x25ba00ec2030e86 0x1e940e640cf819e 0x433b8081150a 0xc7665381cc8613) (w 0xb621f8c9c90d85 0xc9c5f5811f1596 0xefc1dd827901ce 0x1d5c1d0834b1126)) (q (w 0x149421883951536 0x314c4518ac11392 0xc7454384e90aa2 0x39e0e683f112de) (w 0x170c1d081ab04a1 0xe7a073c9c901ce 0x39c17183b11252 0x19b4015838c81cf)))) (q (q (q (w 0x2a444e48aa31556 0x25bc0b18aaa8057 0x2a4401589c90d86 0x15440e684e901ce) (w 0x52a015c309143e 0xadc5a140e79952 0x6520b1c33d027e 0x5c612d837f02e2)) (q (w 0x58e0b1813f1891 0x1cdc5a08b090649 0x287c0b18a78832b 0x66c5cd402b8056) (w 0x804092831a82c7 0xb540b1831a824b 0x11cc2df816a82c7 0x584579419b88d2))) (q (q (w 0xa1c1bc41618bb2 0xf2c14b81548357 0x31dc1dc4201822e 0x29e212dc34304ca) (w 0x8061008039060e 0x5f2143c25d0ec1 0x24c4624417d91ce 0x6261728188852f)) (q (w 0xeb401a868b0111 0x1d940aa8627050e 0x125a143c7610e2a 0x359215bc3f704ba) (w 0x13d40ea42d98222 0x114c20e87130e32 0x5bc2b584590d02 0x11da0eac0c907de))))))) (q (q (q (q (q (q (w 0x45c0a842e58046 0x13d40ea842f00c2 0xfbc22984590d02 0xc260b780c90ad6) (w 0x10bc030851502a1 0x114c22c868109ea 0x754064856b07de 0x1824544432582de)) (q (w 0x10c40128bf90f46 0x1e9c0d48a86864f 0x1b140128327155e 0x4c18483250076) (w 0x79422c868b03aa 0x13dc38e83ef0862 0xee0b780c90ad6 0x2a1a0eac48d0b79))) (q (q (w 0x1a2c55781e5994e 0xec10f81d50536 0xa6e064816f09ee 0x7a4184c48f0d99) (w 0x1c741f782571616 0x12d43cb42578076 0x4441f48013096e 0xec38c87130536)) (q (w 0x4e12b816f09ee 0x87c12bc06f04e9 0xec0b784f70192 0x8c1ff40138026) (w 0x4c27a815d04eb 0x8c1ef81d48027 0x87c00980b50402 0x1c8427b84f50076)))) (q (q (q (w 0x5d2009c16f0192 0x9042d287ab196a 0x72c03a8d5307de 0xee009826302de) (w 0x75205ac6811ba9 0x151422982930ae6 0x1d409e8421033e 0xe40118256833f)) (q (w 0x5bc0e5803b033e 0x4c16c8d5304c6 0x15cc03341d587de 0x12cc149817506e6) (w 0x72c03a80b50892 0x12341f7826302de 0x308a033c0131aa6 0x2d65558a870526))) (q (q (w 0x19c22a868b05ca 0x67c0ea83ff00ea 0x98c0b781cb0076 0xfbc00982d91aa6) (w 0x1a2c20e80b480cf 0x754033845908a6 0x5bc0e580750076 0x4c6a9826307de)) (q (w 0x19e3d3820c8027 0xc4a05ac24d0c0d 0x1a40ae416f8d02 0x67c0348274833f) (w 0x806362817483ab 0x22a2106c39115a5 0x355c1ed865b02fa 0x113c316417d8e66))))) (q (q (q (q (w 0x11b4270421f8c62 0x9ac127424188e6 0x95e158852f098a 0x9d623484730b71) (w 0x65607f8195122d 0xf3407484211a85 0x7dc1d983b70032 0xdf41f083d30026)) (q (w 0x301467e41f789ea 0x10040fb84f5022e 0xca40b680f083ef 0xf841e283cd05ce) (w 0x45c1b4837d0792 0x5b608b862681e3 0x5b407883fb03ed 0x552078c40106fa))) (q (q (w 0xafc11f41f78226 0xdec1fb825d06da 0x44c00881f7006a 0x7de6368a868023) (w 0x72a12ec2af0f31 0x31b401e429b879e 0x1004008829a857f 0x73e3a881ce8023)) (q (w 0xacc1e184991625 0x125424784528537 0xccc00e817e85b3 0x29f200ec6650e7e) (w 0x19c453f800b009e 0xf2027c6650cfa 0xacc15f42e58f46 0xafe58e8a870776)))) (q (q (q (w 0x12a059c0170165 0x117428782330b26 0xc1407981d100b6 0x157c3948a810412) (w 0x245c584891f105a 0xf7c4b1404b82fe 0x374169870b0096 0x247c42d8315062e)) (q (w 0x80c00e817f080e 0x11c059800b0666 0x1cfc1c7810b149e 0x1f0200ecb1d150e) (w 0x74403282370572 0x5c08781db0296 0x194448404b827a 0xf202dc13d0296))) (q (q (w 0x14345b785810392 0x9941a9872309ce 0x7b453e861103e2 0x74402d80f30602) (w 0x1d542af8729002e 0x12c4b189171612 0x293c0bf891f105a 0x12e58e8a870216)) (q (w 0x4f418287210a91 0xccc02584290eaa 0x13c00e8a7f0e7e 0x2c74543810b149e) (w 0x2a00eca5f057e 0xf0200ec01d0166 0x7615f801d054a 0x3400e81ab1425)))))) (q (q (q (q (q (w 0x7620080f10022 0xafc00e836d0685 0x5e00880170802 0x5c0a985d900b1) (w 0x462008011027a 0x250411340178f4a 0x45c0b680f6803b 0x93c15882c48097)) (q (w 0xf0c3b8829b05c2 0xf415980c10096 0x442f88401002e 0x4cc09e8b42802f) (w 0xacc653803c8097 0x5c2008b1d0022 0x1dc414d82c4809f 0x16655587a7007a))) (q (q (w 0x5c2008b1d194d 0xab4656405b8022 0x272402c805b007a 0x4400b804f163a) (w 0x19c54340118802 0x13e037803c802f 0x16618681890411 0x2a6a02dc0230079)) (q (w 0x8dc10186551a82 0x30c431d406f845a 0x80c18d87050e12 0x5bc2288a9b0caa) (w 0x2b045af853b0806 0x209c412892d158a 0xfac304849900de 0x93413b81d1059e)))) (q (q (q (w 0xefc15b85c30ba6 0xb0c1d2802d0f3a 0x252427481eb0b2a 0x33c3d18a1f14d6) (w 0xd5c008852518ae 0x2c159803d05ce 0x554042806517d6 0x8fc2188025023e)) (q (w 0x53c0e583b30192 0x2f64313818b00b2 0x2f640aa8085050e 0x51c00d80ae80df) (w 0x53c31380110a4a 0x1e8c534401b825e 0xf4060ca6b0167 0x37657a80590566))) (q (q (w 0x55405886270111 0x8dc6098bb28163 0x3bc0e882b90b86 0xadc03683bf0f3a) (w 0x8fc09483a5005a 0x263c52c8a1f1292 0x16406e80811392 0x2bd462b8beb0016)) (q (w 0x6c05880110a4a 0xaa46b4402d80de 0x272411f83670952 0xb4060836d0102) (w 0xacc01e801b0162 0x4457a806f00b2 0x6c06480bc8037 0x26cc3d289c88037))))) (q (q (q (q (w 0x164159803d017a 0xd4044402d8036 0x176c3138155056e 0xdb44e48343077e) (w 0xd601680590652 0xb401a80ef0001 0x74c527402d8022 0x287417b8a98806b)) (q (w 0x8e42fe87a7119e 0x762818063003a 0x1b41018c151a89 0x284c4a282990252) (w 0x17b401a801d130e 0x170c04f849f02ea 0x10c3bb86150c4a 0x1a5c3ce81d103e6))) (q (q (w 0xaa415b849709c6 0x16ec19482b90bb6 0xa2c17382b30a06 0x2d5432a8747188e) (w 0x2c1b68343047e 0xacc01e8011077e 0x311c05b83430036 0x8a402c836d005a)) (q (w 0x440168b550caa 0x5c1078000803b 0xdb40088029051a 0x940648af50652) (w 0x19e400b402d8862 0x400b40358022 0xb400580350087 0x4457a8431004a)))) (q (q (q (w 0x7600d8059003a 0xf452f87a714d1 0xacc027402d8566 0xc1c0f2801b00b2) (w 0xacc01e802d0422 0x6e02c801d0036 0x14200ec0671555 0x16411f8da5017a)) (q (w 0x2600d800905c6 0x2040ea80b30079 0x6e0088009022e 0x23a016caf505fd) (w 0x1b4c36883150462 0x24cc1b0885b1002 0x121c0468396806b 0x23c40c2851104d2))) (q (q (w 0x215442b87fb1612 0x1da43b5877f0636 0xf62ca872f0e0a 0x1c441ee83e5043d) (w 0x1a542fb87771a1e 0x114c22a84d9059e 0x144411783d503a2 0x215442b8b090f5e)) (q (w 0x23ca027cbeb0016 0x170c053840f0962 0x1e7437682130c76 0xaa43fc87871862) (w 0xeec1df8357047e 0xe3c1c983910e12 0xf402783150636 0x1d40a98061006a)))))))) (q (q (q (q (q (q (q (w 0x4a40da8c2b14b2 0x80c2ca82c3131e 0x33c55189490152 0x14944588af5143e) (w 0x6c3a0863501e6 0x17c0e6872f09d2 0x2bc0898107035e 0x2f4005866317d6)) (q (w 0x45c087819b003e 0xb400881490012 0x2aaa016c0090036 0x6e00d802d15ea) (w 0x198c00d80430021 0x1e8c17f402d95ea 0x16c0048af5005a 0x92016c00b0022))) (q (q (w 0xb601680358862 0x4201ec65f0001 0x2bc454840438452 0x4401e80430cae) (w 0xd400f802d0052 0xb61d58a5e803f 0x2408b8035003e 0x297a00fc01b0022)) (q (w 0x2408b801105ba 0x2fc00040358036 0x7c31a801114b2 0x329a00fcaf5006a) (w 0x73400f8af50cca 0x329a01ec011006a 0xd40e6803d0002 0x2a1a01ecaf50022)))) (q (q (q (w 0x2bd400f803d04e2 0x6e008801b006a 0x2c05f80451459 0x45c08984310cfa) (w 0x73200fc6550012 0x20401780110f46 0x2a00fc01f0022 0xa403b402f80e6)) (q (w 0x44c5a189c9022e 0x6c54d8009020e 0x266c0b781528053 0x1d4211802912b2) (w 0x44c5a18655022e 0x7c54d8009020e 0x11407740298036 0xa452c865505ae))) (q (q (w 0x45c089801f1536 0xc7200fc01b0012 0xa6008801f0002 0xb7a01ac2e30141) (w 0x18440d983f90d5e 0xf6c11b8a9103a2 0x132c150806d07aa 0x2bc55589490586)) (q (w 0xa45438beb0e9e 0x22a44168bbf070a 0x29642a8829f115a 0x2c0e6872f01e6) (w 0x43c4b789c90452 0x7c0008a9b0012 0x1822014c01b0022 0xf8c288403d86a2))))) (q (q (q (q (w 0x240c42d8b090332 0xd0c37882671216 0x26419c86cf071e 0x130c26c82cf0bee) (w 0x2a4416186b1007a 0x2bc08f816f1292 0x2fac61381530336 0x13a40a4811701e6)) (q (w 0x2724114800b0e5e 0x43c4b785951546 0xd462b8a1f039a 0xa421180750a4a) (w 0x2408381131686 0x7c0008a9b0e9e 0x400b801b0022 0x10c40128011003e))) (q (q (w 0xcc17240018052 0x6c00481170092 0x44000802c802f 0x400b8009022e) (w 0x2bd400480010ffe 0x1f1c0b181808003 0x34c25c80b88013 0x1e412c82cd0196)) (q (w 0x6e520878a802f 0x7e509834f14f9 0x15e446e8b790155 0x2b1400440299ba2) (w 0x2a004c849109e 0x15ec56a402d848e 0xea42f38cd704da 0xd659e8cd68067)))) (q (q (q (w 0x10e3068c9901c9 0x1234185856d0a91 0xfac0bb878b0806 0x2f1c66b86cf0d8a) (w 0x1dc43a883a90582 0x104c1c7812714fa 0x6c401189b30022 0x2a1447788550e7e)) (q (w 0x2ba2008ca4f023e 0xe3c384863b0ea2 0x6c400883150636 0x215410183330e7e) (w 0xb6c23c401191de 0x8e21084f51b92 0x11633086771535 0x1262f185e702e9))) (q (q (w 0xdd2027c73f01c1 0x1d3c11140518ea2 0x16e3a8830280b3 0xc8202fc32f06b1) (w 0x1cfc08d40618bce 0x19e3b882b080c7 0x952037c32f0245 0x12d400140738e6e)) (q (w 0x1de06482068007 0x6e2006c00d002d 0x1cfc1304017865e 0x27e20581cc8133) (w 0x3e2050c343039d 0x75c00240a7865e 0xc3c0968568800b 0x2be165800a8157)))))) (q (q (q (q (q (w 0x2a058c1e70015 0x1a0c00540b7858e 0x2f6347800a8173 0x2a060c6890015) (w 0x20c00540cb847a 0x21e043800a8107 0x2a03ec07d0015 0x7a400540cf842e)) (q (w 0x37610a800a81a7 0x2a070c2450015 0x92400540e58486 0x3be11282208017) (w 0xb42078c22503e9 0x89434d40f7844a 0x41e112869481f3 0x3c2044c2250111))) (q (q (w 0x3c6317862b0506 0x35fa087c0cf18b5 0x4ec0e5411380fa 0x319a08bcda702a6) (w 0x1540e5411b8262 0xbc0e54055822e 0x4140e54117822e 0x4fc4748c49067a)) (q (w 0x2c605880e48247 0x72a093c02f0af1 0xd7408c412d8212 0x34542d081668233) (w 0x335a08cc4250232 0x4664d98119084a 0x464097c1b11c99 0x18a088c11107d2)))) (q (q (q (w 0x35c10188eb10b6 0xebc07740d794fe 0x2b41758141165a 0x1fc04380750396) (w 0x94a03ac13f02a2 0xef413582a9034a 0x1fe1c18bc70582 0x1fc10d809b02e1)) (q (w 0x4cc07487a31512 0x2ad454287511366 0x2ad40a781390222 0x345401a409b8222) (w 0x26c085819c815b 0x122204dc111156a 0x4043cd86cf071e 0x284c33383330406))) (q (q (w 0x107c08f813f14fe 0xea42f187770806 0x3932080c7511a2a 0x297c0358a6f17a2) (w 0x129404d8a4f0abe 0x11e41aa8cd680d7 0x3a204dc3a91366 0x19c019826d084e)) (q (w 0xce27a89b3098a 0x13bc684860b01e1 0x3a44248da316be 0x33c407981150126) (w 0x13d402d80331512 0x2bd4543828514de 0x24e31a806b12c6 0x1d1c3a8828514dd))))) (q (q (q (q (w 0x3c4049801e81e3 0x7e18786690862 0x35c2c1803319e1 0x10d46a1811f027a) (w 0x13d4543801f0806 0x2bd41428a6f00b6 0x10c431a806b01e2 0x7c02b8a12803f)) (q (w 0x2bd41428a6f09ea 0x7e218863501e2 0x2a24576831904d9 0x15e27a835706c6) (w 0x2a14049c29501f9 0x15c00f8a7f01af 0x2bd4543828514de 0x7e03589630862))) (q (q (w 0x3c657a812f150d 0x40466b8dc91c99 0x2bd454380f1084a 0x10a00fc01f149e) (w 0x92c092884916be 0xa2021c2d500be 0x284c09f844d05f6 0x158c45c88710086)) (q (w 0x140c30a838b0862 0x149419a875b0caa 0xa653f873b09ea 0xa453e801301f1) (w 0x15c3a8875b003e 0x2b6c4c3806b12c6 0x4252812f01ae 0x7e62381f68027)))) (q (q (q (w 0x9bc38684170739 0x18466b801f1512 0x2ad42af8a4f0202 0x297c4d98c47150e) (w 0x12043db401f8026 0xb5419986670022 0x407f87291c9a 0x21545a081208023)) (q (w 0x47c26280631512 0x444d9809b19ae 0x407f806f14fa 0x29fc1018a4f0202) (w 0xf4412e80ee8023 0x27bc1cf80750e36 0x284c09f80010742 0x157c3a88a4f0022))) (q (q (w 0x297c0358963156a 0x46252801f0026 0x4e09d80dd13dd 0x297c6d180930859) (w 0x72c2af84fd0616 0x1f40178a4f01d2 0x2bd45438011010e 0x7e54280f10ea2)) (q (w 0x293c060841f0159 0x36ac06b8a5f0abe 0x3c457a8a870022 0x18401a4029803e) (w 0x157c52780c1083e 0xa427a84fb14be 0x3c457a8a870022 0x12dc3cb4029803e))))))) (q (q (q (q (q (q (w 0x115c04d8cd70a7e 0x13ec38c8751167a 0x106429e8d0e806b 0x1c643a880350087) (w 0x1c643a88042806b 0x2a1c3c580fc8087 0x343a02bc71915ea 0x17e38c87510a7e)) (q (w 0x15c2dd848d03dd 0x335c16c805f0a8a 0x10e02184fb150a 0x11a413a899f01f9) (w 0x1c6401a80bd0086 0xd65428af5150e 0x10e57a80fd150d 0x24345ba834102c9))) (q (q (w 0x141408f86b50bbe 0x239c42881511ab2 0x1834010803f158a 0x29f40fc8849109a) (w 0x2f419882d504f6 0x3940058a1303a2 0x2dc15783571b8a 0x86c1558bc7070e)) (q (w 0x1d443958a81145e 0x197c39d8591130e 0x32e4000896301fe 0x293c01a80430ee2) (w 0x2bd45438a5f0abe 0x2a1400f802914fe 0x2e035801101e2 0x2d7c47381bf15d5)))) (q (q (q (w 0x100c5868849109a 0xe8422981d11426 0x126c2468a7d0512 0x1aac36482ab0926) (w 0x96405781e30702 0x10c0288cd70016 0x157c52780351972 0x1ac4b18a5f01fe)) (q (w 0x1d44000872b0022 0x197c39d801f01e2 0x2a1c542802914fe 0x9b400d400b95ea) (w 0x13d43b883190066 0x3c4542800b01fa 0x54a005caf5150e 0x3cc0374011810e))) (q (q (w 0x3604b800c803f 0x72c057807d0161 0x1c7c39082eb032e 0xa60878013019e) (w 0x8ec32580c10975 0x97c36d871b0e3e 0x43c00980cf04b2 0xa61d0874f0052)) (q (w 0x14bc033857319ad 0x19dc3088a4f053a 0x6c402c8a85068a 0x19544d98c6d1512) (w 0xce542865f14fe 0x19c3db85e319ad 0xd64d9826f00b2 0xf5a01fcd150361))))) (q (q (q (q (w 0x284c08f804f1abe 0x3294128854d071e 0x6c43a887710016 0x15e3db8cd68087) (w 0x9bc02c841f007e 0x1e8c54481b11366 0x9ac129403f950a 0x17e07980ff12c6)) (q (w 0xf6c02f80d908b9 0x297a02fca7d0016 0x9bc02c805f052a 0x2c2455f80351366) (w 0x1c9c00583d7122e 0x284c0d8803514fa 0xfc52780010342 0x2a143d18a890066))) (q (q (w 0x2bb41708274806b 0xe0425e804309ea 0xb042f3821b1706 0x6c400087511366) (w 0xcc54287a31512 0xd40288057007f 0x2a143d18a890362 0x13d4136851c8087)) (q (w 0x258c07980ff14be 0x10c1ab838305f2 0xb541eb891f0f92 0x4395800b0662) (w 0x2a143d18a890362 0x3712005c03f0066 0x284c1d081c5087a 0x2a240d887510016)))) (q (q (q (w 0x2e01a8a850f46 0x392019c1fb0131 0x7841b5403583a2 0x1edc12b403f83b2) (w 0xf02021c26f0ee2 0x2afc01f8057815e 0x287439f83d7122e 0x178c13782810142)) (q (w 0x28b4547800100a2 0x744070403f8862 0x3fc15782a902fa 0x25b45e383d90b1a) (w 0xe0c1d28a990d26 0x5d43db84ab04de 0x1d6c54783db007e 0x43a885610862))) (q (q (w 0xf5c2c08194807f 0x1e2c4b683570662 0x1b141a387b7143a 0x2fc15781751b8a) (w 0x10c5e382ab0bc6 0x32401f82ad00ce 0x1dc401285610862 0x140c5fc815d0ea2)) (q (w 0xfe00587a90002 0x5c021c38100ad 0xe3c10d8a8f143a 0x131413e8a99017e) (w 0x401f80590582 0x1d4401284310192 0x2c3d48bf902ba 0x178c1008ad4807f)))))) (q (q (q (q (q (w 0x15e26280670526 0x1dc413e82930035 0x68a02fc05709ea 0x2b543c7849506e2) (w 0x18e3b883c3133e 0x18c035c3190525 0x184c02f84f50ea2 0xfc53480570386)) (q (w 0x1ea40648bf902ba 0xfe0cf800b8016 0xfc01287a314b5 0x1440b08174804b) (w 0xd6c04080b280bf 0x18e01f800b0072 0xc44031805f0015 0x99203ac00b00c6))) (q (q (w 0xef43bc86db015e 0x32040c79b0f3a 0x13840e080a1074e 0x2bcc0b0807702ea) (w 0x362ec80c90622 0x1d6005806300ea 0xaf202fc31100bd 0x6b41d1811f071e)) (q (w 0x130c2cc844302ea 0x10243038603037a 0x1784642853280ef 0x2b0444680770b86) (w 0x247c48a891d10b6 0x2884204833107ae 0x17c01c8559153a 0x14ca049c00b007e)))) (q (q (q (w 0x1dc2e185e10ffa 0x247442d8ac1111a 0xcc41eb891f122a 0x1e8c54c8a1d18d2) (w 0x17c01c85590126 0x2fc03a80250016 0x3d40ba40778002 0xe8419583fd00aa)) (q (w 0x2c03b805584e6 0x2c006807780ea 0x182407982908127 0x5d41ab85a505f2) (w 0x25e0ef81c10776 0xe3c1d38c85009d 0x25c04cc03f1442 0xb5448f885b0f92))) (q (q (w 0x3b451083d70662 0x1dc03a803f0016 0x9404980390ab2 0x244063409b8e56) (w 0x6d465b820b0876 0xbd409585330eba 0x13c106839312da 0x2b1456087d7122e)) (q (w 0xae44a381370f96 0x21345a087fd131a 0x137424585c31092 0x25c57d83bf0986) (w 0x1c31a86090c06 0xcc454f872b0ab2 0x5d42d28a1d05aa 0x1d400581df0382))))) (q (q (q (q (w 0xe43ad8c5700ee 0x26c3d180250126 0xfd404e83c0809f 0x1844069862f0c5a) (w 0x26340818655145a 0xe3c10d83a7015e 0x26c3d18a1d009e 0x156403b8075007e)) (q (w 0x401280930072 0x1b40028236809f 0x2dc44a5820d0726 0x32144c8820505ea) (w 0x182457d85c309ba 0x156439580270c06 0x169401f8a21154e 0x77c0e081750016))) (q (q (w 0x20b442d800b0132 0xf9c48a8ac1123e 0xe42ac875b18ae 0xe4c202854e807f) (w 0x8142998535041a 0x2bec2e187fd131a 0x156439580070c06 0x169423e8a1d153e)) (q (w 0xe3c01940078016 0x16640ba81df0006 0x1c17686030c0e 0x1e8c50e82d5065a) (w 0x216c3e48ac1007e 0x15641f3891f122a 0x1d6c049803918ae 0x1dc3a78075004a)))) (q (q (q (w 0x13c641800b004e 0x2c03a80550002 0xc4402d81748007 0xd8c039400782c2) (w 0x46c0898116804b 0xc16480628067 0x63c0ba40398016 0x2c01fc169059e)) (q (w 0x2c01c81a90006 0x6a401f40038006 0xbc03e81ca8017 0x1441a38174805f) (w 0xe60648771098a 0x131402887b702e9 0xfcc09a403f8192 0xcac009804d0396))) (q (q (w 0x1182026c0bd010e 0x10ba027c3bf016e 0x17c009803d0336 0x3243a981bb010e) (w 0x5d2009c273059e 0x21c68a8061167a 0x16e201ec41f0182 0x14bc3db85e304d6)) (q (w 0x164064826f00ce 0x144c59b808080b7 0x1d3c2f083a71276 0x55414b811c80bf) (w 0x12dc01b40639b4e 0x2e0c08384690832 0x1d44064806710ba 0x36164800c806f))))))))) (q (q (q (q (q (q (q (w 0x150a01fc05b007d 0x1d446e480490046 0x72a011c0c909ea 0xd340e54049822a) (w 0x5d2039c4f50212 0x1e6203ac4d709ba 0x2cb4191871b05e6 0x1ebc5df83f880ef)) (q (w 0x3584093812c80fb 0x20653584f50a3a 0x2042c68d9f12dd 0x2465438581155e) (w 0x2bc12d839b0775 0xe0c3a880c30ee2 0x2a42049c0c9155e 0x31fc16a836500ae))) (q (q (w 0x72c54d833d143e 0x3cc084807307aa 0x13d428e8d610a36 0x324557858114d6) (w 0x2abc2c08d9e812f 0x24404b858d12de 0x37c0c64091950e 0x2a1c3d38090812f)) (q (w 0x1cc00340919556 0x16545358019022a 0x14740488069155e 0x16042ca8a6b09ea) (w 0x660488069155e 0x25bc0bd80070121 0x24400680910032 0x324132401995ea)))) (q (q (q (w 0x1ce064836680d3 0x10ca048c0c90711 0x32425540998192 0x27606485888137) (w 0x9ba050c0c90475 0x32415640ad8192 0x2ce064835e8163 0x19a05fc0c90185)) (q (w 0x3242b740678192 0x30e06484c48183 0x15a014c0c90051 0x32402740578192) (w 0x33e0648460809f 0x17a03fc0c900fd 0x13d4035405f8192 0xefa040ca6b0102))) (q (q (w 0x2c402d82ab016e 0x2c604085030ea2 0x170c64980430435 0x17ac4c781b70bfa) (w 0x355c58488d10ea2 0x3fc2ad80b11522 0x131c4b780190102 0x10e5438aab14b2)) (q (w 0x13d402b806b0035 0xd5c174401b8ee2 0x2a44033803f0b86 0x156c015832f031a) (w 0x6dc00d8a6b01fe 0x6402185eb131e 0x2aac52c84c712de 0x2a1c5558c23150e))))) (q (q (q (q (w 0x374413181ca8037 0x21c53584f5024e 0xfac25f828e8087 0x15e05e80c302ea) (w 0x9d465c83811b9d 0x1d446498d0f0436 0xabc01a40678ee2 0x26c5e382fd016e)) (q (w 0x78c3c8821b06ae 0xfb416c8453091a 0x1cdc043804b0a82 0xd619d87510086) (w 0x1d4409f83a100ed 0x2342088cc280d7 0x614047815702b2 0x1e440ff83570302))) (q (q (w 0x25242468b5f0f8e 0xb642298849109e 0xd4010807b07da 0xb54008804b0a82) (w 0xcec2f3806b143e 0x2a4432b860d00ce 0xf454d805100ae 0x6dc021850301fe)) (q (w 0x640438591131e 0x2aac4b78a431546 0x29aa008c01b150e 0x2417c40218046) (w 0x1bc548803f06ae 0x31fc16a82030e86 0x179c0db806b143e 0x2a6c2f58037131e)))) (q (q (q (w 0x3fc39b85030032 0x2a1c00d80110042 0x123420d400992de 0x249c386839d091e) (w 0x107c03080ad1a2a 0x308c00d877b0012 0x29aa004ca871556 0x3400340118066)) (q (w 0x2600482c90012 0x66046808b067d 0x24a00dc0730775 0x41401740218f4e) (w 0x2c8a011c153029e 0x8c099804b005e 0x2a441c780168047 0x2a6c557803900fe))) (q (q (w 0x2200bc0090ea2 0x7c00b40238046 0x2f4401c8a6b1522 0x2a6c3318009155e) (w 0x48c50f87a71556 0x2a1c0118aab0012 0x5c0bd8007002f 0x8400440078012)) (q (w 0x25a00bcaab150e 0x16c02c8a9104d6 0x29ac0048007015a 0x2f44611401f9846) (w 0x245438aab0043 0x2aac00f8a868047 0x48c63f8a590046 0x29aa00bc0170012)))))) (q (q (q (q (q (w 0x2400b855b0042 0x5e5558a8714b2 0x3600b800d000d 0x94c6e7834d1951) (w 0xe0c030803f04d6 0x24006800717a2 0x1e5438aab1846 0x34003817b0011)) (q (w 0x244057801a800f 0x1e57a80068013 0x24400480b70131 0x2bc02083768013) (w 0x144c00483bb056a 0x29e2004c3a70f3a 0x12006c007003a 0xb0c11b823503fa))) (q (q (w 0x122002c67b00da 0x1e403840178212 0xbc61380e48037 0x25200ec109002e) (w 0x146c38e86310196 0x7413f821a803f 0x2200ec3bf0782 0x86a004c05f0bc2)) (q (w 0x8605f804f015e 0x1adc5bb83c71115 0x24b444b87870dd6 0x195427280448047) (w 0x222418f8b7703f6 0x56c0a1403590aa 0x71c58740378b96 0x1d9c3cb874f1536)))) (q (q (q (w 0x32da011c0370046 0xbc404580a3014a 0x2d7c18f80c7018a 0x223c443885b0fb2) (w 0x30c437586ef16ee 0x8c38187070f0e 0x4a45218035125a 0x22c3de4023836a)) (q (w 0x1f645af80c7081a 0x34421f888f110e 0x1adc4218467078e 0x1e1c61886eb0dde) (w 0x6d44968037112e 0x2e4566843e806b 0xc7c0fd80e10caa 0xe5a01cc8551112))) (q (q (w 0x2d7c17886e9182e 0x10fc44788870fb2 0x1d3c54d80450812 0x1d9c380876b0f2e) (w 0x2a8c5218037006a 0x201c4474035836a 0x1bac35b843f034e 0x1c0c29485270f0e)) (q (w 0x8c01c892d006a 0x128428f858107aa 0x180c26184b70966 0x249c06a84f91292) (w 0xbc041824d016a 0x11ec133816900ca 0xe3c10d827f02aa 0x290c1df83c1003a))))) (q (q (q (q (w 0x1cc416a8c571546 0x1c53c8a1f0252 0x2aac004898f06c6 0x3454381d5155e) (w 0x13bc00f40238c2a 0x1824115816b0612 0xe8c05a401f815e 0x86c00f821d0b4a)) (q (w 0x2a1c0ea8023015e 0xe4c0d3401f801a 0xbf43dc81dd106e 0x201c3e4803101b6) (w 0x1bc448589031212 0xcdc3498c710d9e 0x7e40348d1b005a 0x2dc05781530436))) (q (q (w 0xbc0238c270572 0x3cc0848017003a 0x9344a4852308fa 0x130c0c183b50b86) (w 0x290c304822b0c06 0x4a439882d51546 0x1c53c8009131e 0x1ac452c82d706c6)) (q (w 0x2a1c0ea8aaf1522 0x7200bcaab001a 0x2b2410d8cfd015e 0x177405a84b70746) (w 0x7c00b821d0b4a 0x1c52c8297143e 0x3454381d50012 0x6f42708606802f)))) (q (q (q (w 0x2dec6d385c30106 0x3fc2ca85511686 0x5c53582ef0336 0x1cc462b8a59052e) (w 0x2abc004898f0252 0x287c0068a8703aa 0x5e4b7800714f2 0x5c043800b00c5)) (q (w 0x2a1c0ea8009000e 0x932004c021001a 0x5e30186090916 0xaa008c0110011) (w 0x4452c8009061e 0x14dc49480aa8023 0x169c5248d5b0e42 0xcc004401d8076))) (q (q (w 0xa40268012803f 0x44004800d150e 0x26003801f02be 0x872008c4dd0c11) (w 0x180c303879d096e 0x462d280108027 0x7e21f852b1839 0x25bc2d48017026d)) (q (w 0x1ebc06d8004802f 0x21344278949158a 0x51400d83911092 0x424398836314a2) (w 0x2abc4c7896f01e6 0x2a46f18153029e 0x1c53c8aa303aa 0x2aac16a8009004e))))))) (q (q (q (q (q (w 0x296450f800d150e 0x1f442b8ad28037 0x9c0ef86d9071e 0x355406740218e9e) (w 0xe6c06081928047 0x90427084910046 0x8e10c80b30c0a 0x22cc06782a900f9)) (q (w 0x170c45a8bb3071e 0x1b426580210046 0x154433d80270176 0x8e3a781290572) (w 0x252464f836f0139 0x5404480e68053 0xa405d8023001e 0x4a415d8a9b0c22))) (q (q (w 0x315c05980bf131e 0x2aac55180a71522 0x29642a880e312de 0x287c16a8009004e) (w 0x29e400d8a6b039a 0x3e0068a87000e 0x1412680111291 0x2b143d780db0026)) (q (w 0x2134427838f0722 0x2a8c0a28a511092 0x24013800714f2 0x2abc1b1873105aa) (w 0x160068a8703aa 0x2efc402801f00a5 0x99c1ea885710b2 0xe3c10d851f15a6)))) (q (q (q (w 0x138425b80131592 0x2a4423d80b5049a 0x1b416184cb0692 0x29e45518a431292) (w 0x2433d8027000e 0x3cc0ea8aaf06c6 0x2a44c7800501f6 0x2964555800d150e)) (q (w 0x9340bc8074800b 0x5a008c011016a 0x345438011000a 0x2fc011898e800b) (w 0x315c086810502e6 0x2a6c30880e312de 0x9c16a85510576 0x29c548800714f2))) (q (q (w 0x3c08f800514d6 0x2abc5518a1f14b2 0x2aac0068a8703aa 0xa8c05040138012) (w 0x6441b7809906fe 0x8c00a80eb030e 0x4c0108219017e 0x252403682c30996)) (q (w 0x2a6c308867b18ae 0x2a8c0538a910576 0x38c4b780b3131e 0xb5400480270aa2) (w 0x14535800714f2 0x7545578a1f023e 0x2a1c0078a591556 0xa405f4013801a))))) (q (q (q (q (w 0x38c4b780130176 0x2abc0028a6b0aa2 0x9c0038a7903aa 0x29640068a870012) (w 0x3c08f8a1f05aa 0x2a1c02a8a6a800b 0x2962007c005001a 0x3c002830f0056)) (q (w 0x340548a86800b 0xc6c00c8184801f 0xe4456285df0f8e 0x9404f8849109e) (w 0x29ac27480ff0b2a 0x754557800b06c6 0x287c62b82d50252 0x1c53c8aa31486))) (q (q (w 0x345438009004e 0x57a005c1b5000a 0x3da009ca87003a 0xefc1dd839904f2) (w 0x263c00580130742 0x340038949001e 0x1e4b780050012 0xa9c066805d08a5)) (q (w 0x2d40cd849b0926 0x21426f80110c12 0x2a1c003814d001e 0x1e0028431001a) (w 0x263018d1d0431 0x2412684d91879 0x345438005000e 0x800315ea)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h76 h80 h92 h96 h108 h120 h122 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z944,Z4045,Z944,Z944⟩,Z1763,(R (R Z2483 u80 80) u108 108)⟩,⟨⟨Z183,Z3645,Z183,Z183⟩,⟨(R u85 Z1108 85),Z4135,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1907 37),Z2676⟩,⟨⟨Z479,Z3825,Z479,Z479⟩,Z1322,Z2112,(R u57 Z2923 57)⟩,⟨⟨Z694,Z3969,Z694,Z694⟩,(R u96 Z1541 96),Z2329,Z3168⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z985,Z4063,Z985,Z985⟩,Z1800,Z2565⟩,⟨⟨(R Z298 u69 69),Z3696,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1154,(R Z4155 u120 120),Z1154,Z1154⟩,Z1958,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z525,Z3866,Z525,Z525⟩,Z1384,(R Z2168 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z745,Z3991,Z745,Z745⟩,(R u127 (R u96 Z1586 96) 127),Z2362,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,(R Z4096 u120 120),Z1034,Z1034⟩,Z1842,Z2620⟩,⟨⟨Z376,Z3742,Z376,Z376⟩,Z1195,(R u101 Z2000 101),Z2777⟩,⟨⟨Z554,Z3906,Z554,Z554⟩,(R u21 Z1462 21),Z2214,(R u57 Z3013 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4008,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2381,Z3330⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3601,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1068 85),Z4116,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1879 37),Z2653⟩,⟨⟨Z429,Z3774,Z429,Z429⟩,Z1256,(R Z2060 u120 120),(R Z2855 u120 120)⟩,⟨⟨(R Z644 u5 5),Z3951,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1518,Z2240,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z906,Z4027,Z906,Z906⟩,Z1729,(R u127 Z2418 127),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z4051,Z956,Z956⟩,Z1773,(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨⟨Z190,Z3653,Z190,Z190⟩,⟨Z1128,Z4139,Z1128,Z1128⟩,(R u37 Z1913 37),Z2683⟩,⟨⟨(R u76 Z489 76),Z3831,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1338 u92 92) u122 122),Z2138,(R u57 Z2927 57)⟩,⟨⟨Z704,Z3975,Z704,Z704⟩,Z1545,Z2340,Z3193⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,Z4082,Z992,Z992⟩,Z1811,Z2586⟩,⟨⟨Z317,Z3712,Z317,Z317⟩,⟨(R u85 Z1159 85),Z4159,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u37 Z1970 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z531,Z3872,Z531,Z531⟩,(R Z1391 u92 92),Z2172,(R u57 Z2949 57)⟩,⟨⟨Z766,Z3995,Z766,Z766⟩,Z1591,Z2368,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1040 u92 92),Z4100,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1850,Z2641⟩,⟨⟨Z385,Z3754,Z385,Z385⟩,(R u96 Z1216 96),Z2029,Z2799⟩,⟨⟨(R u76 Z593 76),Z3915,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u85 Z1475 85),(R Z2220 u108 108),(R u121 Z3027 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4012,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2389,Z3339⟩⟩,⟨⟨⟨Z154,Z3609,Z154,Z154⟩,⟨(R u21 Z1077 21),(R Z4120 u120 120),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1889 101),Z2657⟩,⟨⟨(R u65 Z441 65),Z3782,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1274 121),(R u57 Z2067 57),(R u64 Z2868 64)⟩,⟨⟨(R Z665 u69 69),Z3955,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1524 u32 32),(R u37 Z2284 37),(R u57 Z3111 57)⟩,⟨⟨Z922,Z4031,Z922,Z922⟩,Z1749,Z2426,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z4055,Z968,Z968⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨Z264,Z3661,Z264,Z264⟩,⟨(R u21 Z1132 21),Z4145,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u101 Z1935 101),Z2693⟩,⟨⟨(R u76 Z498 76),Z3841,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1355,Z2142,(R u121 Z2936 121)⟩,⟨⟨(R Z720 u80 80),Z3979,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1565,Z2346,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z61,Z3519,Z61,Z61⟩,⟨Z1012,Z4086,Z1012,Z1012⟩,Z1818,(R Z2592 u122 122)⟩,⟨⟨Z336,Z3718,Z336,Z336⟩,(R u85 Z1169 85),Z1983,Z2764⟩,⟨⟨(R u76 Z541 76),Z3876,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1398,Z2191,(R u57 Z2953 57)⟩,⟨⟨(R Z774 u80 80),Z3999,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u127 Z1598 127),Z2372,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1050 21),Z4106,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R Z1865 u108 108),Z2645⟩,⟨⟨(R Z404 u80 80),Z3759,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1231 u120 120),Z2034,Z2812⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3942,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u85 Z1487 85),Z2225,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z883,Z4018,Z883,Z883⟩,(R u101 (R u65 Z1703 65) 101),Z2409,Z3384⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3620,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1083 21),Z4125,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1894 101),Z2661⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,Z1296,(R u57 Z2080 57),Z2882⟩,⟨⟨(R Z670 u69 69),Z3959,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1530 96),Z2299,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z927,Z4037,Z927,Z927⟩,Z1753,Z2435,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4059,Z972,Z972⟩,Z1796,Z2551⟩,⟨⟨Z286,Z3668,Z286,Z286⟩,⟨(R u21 Z1142 21),(R Z4150 u120 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1939 101),Z2697⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,Z1364,Z2161,(R u121 Z2940 121)⟩,⟨⟨Z731,Z3984,Z731,Z731⟩,(R u96 Z1582 96),Z2356,(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z4090,Z1018,Z1018⟩,Z1822,Z2615⟩,⟨⟨(R Z352 u69 69),Z3725,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,(R u101 Z1988 101),Z2768⟩,⟨⟨(R u76 Z545 76),Z3896,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u21 Z1449 21),Z2195,Z2999⟩,⟨⟨Z786,Z4003,Z786,Z786⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2377,Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1060 85),Z4111,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1870 u108 108),Z2649⟩,⟨⟨(R u1 Z414 1),Z3765,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),Z2048,(R u127 Z2849 127)⟩,⟨⟨Z621,Z3947,Z621,Z621⟩,Z1506,Z2231,(R u121 Z3041 121)⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,Z1724,(R u127 Z2414 127),Z3399⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3639,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1104 85),Z4130,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1901 101),Z2665⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,Z1311,(R u121 Z2100 121),(R u57 Z2918 57)⟩,⟨⟨Z683,Z3964,Z683,Z683⟩,(R u96 Z1537 96),(R u101 Z2317 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z934,Z4041,Z934,Z934⟩,Z1757,(R u64 Z2451 64),Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,(R Z4046 u120 120),Z945,Z945⟩,Z1765,(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨⟨(R u76 Z184 76),Z3647,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1109 85),Z4136,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1910 37),Z2677⟩,⟨⟨(R Z480 u12 12),Z3827,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1331,Z2117,(R u57 Z2924 57)⟩,⟨⟨Z695,Z3970,Z695,Z695⟩,(R u96 Z1542 96),Z2330,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,Z4079,Z988,Z988⟩,Z1801,Z2567⟩,⟨⟨Z305,Z3707,Z305,Z305⟩,⟨(R u85 Z1156 85),Z4156,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z528,Z3868,Z528,Z528⟩,(R Z1388 u92 92),(R (R Z2169 u108 108) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z747,Z3992,Z747,Z747⟩,(R u96 Z1587 96),Z2365,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),Z4097,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1843,Z2627⟩,⟨⟨Z377,Z3746,Z377,Z377⟩,Z1201,Z2011,Z2778⟩,⟨⟨Z555,Z3907,Z555,Z555⟩,(R u21 Z1464 21),(R Z2217 u108 108),(R u57 Z3014 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4009 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1659,Z2382,Z3331⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1069 85),Z4117,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1882 37),Z2654⟩,⟨⟨(R u65 Z434 65),Z3775,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R Z2062 u120 120),(R u64 Z2861 64)⟩,⟨⟨Z647,Z3952,Z647,Z647⟩,Z1519,(R Z2245 u12 12),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z908,Z4028,Z908,Z908⟩,Z1732,(R u127 Z2420 127),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z959,Z4052,Z959,Z959⟩,Z1774,Z2488⟩,⟨⟨Z258,Z3656,Z258,Z258⟩,⟨Z1129,Z4141,Z1129,Z1129⟩,(R u101 Z1932 101),Z2687⟩,⟨⟨Z495,Z3832,Z495,Z495⟩,(R Z1339 u122 122),Z2139,(R u57 Z2928 57)⟩,⟨⟨Z715,Z3976,Z715,Z715⟩,Z1546,Z2341,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,Z1813,(R Z2588 u122 122)⟩,⟨⟨(R Z326 u5 5),Z3713,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1166 85),(R Z4162 u120 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u37 Z1971 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,(R Z1392 u92 92),Z2175,(R u57 Z2950 57)⟩,⟨⟨(R Z771 u80 80),Z3996,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u127 Z1592 127),Z2369,(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u92 92),Z4103,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1851,Z2642⟩,⟨⟨(R Z400 u80 80),Z3756,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1219 96),Z2030,(R Z2802 u120 120)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3916,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u85 Z1478 85),(R Z2221 u108 108),(R u121 Z3028 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4013,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2395,Z3341⟩⟩,⟨⟨⟨Z157,Z3610,Z157,Z157⟩,⟨(R u21 Z1078 21),Z4121,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1890 101),Z2658⟩,⟨⟨(R u65 Z443 65),Z3783,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),(R u57 Z2070 57),(R u64 Z2870 64)⟩,⟨⟨(R Z666 u69 69),Z3956,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1526 u32 32),(R u37 Z2287 37),(R u57 Z3112 57)⟩,⟨⟨Z923,Z4032,Z923,Z923⟩,Z1750,(R u127 Z2427 127),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4056,Z969,Z969⟩,Z1785,Z2537⟩,⟨⟨Z265,Z3663,Z265,Z265⟩,⟨(R u21 Z1133 21),Z4146,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1936 101),(R Z2694 u120 120)⟩,⟨⟨(R u76 Z499 76),Z3854,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1358,Z2143,(R u121 Z2937 121)⟩,⟨⟨(R Z721 u80 80),Z3981,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1570,Z2347,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1013,Z4087,Z1013,Z1013⟩,Z1819,(R Z2593 u122 122)⟩,⟨⟨Z343,Z3721,Z343,Z343⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2765⟩,⟨⟨(R u76 Z542 76),Z3879,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1403,Z2192,(R u57 Z2954 57)⟩,⟨⟨(R Z775 u80 80),Z4000,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u127 Z1599 127),Z2373,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1053 21),Z4107,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R Z1866 u108 108),Z2646⟩,⟨⟨(R Z405 u80 80),Z3762,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1235,Z2035,Z2813⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z3943,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u85 Z1488 85),Z2226,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z894,Z4020,Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),(R u127 Z2411 127),Z3385⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3632,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u21 Z1084 21),Z4126,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u101 Z1895 101),Z2662⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,Z1305,(R u57 Z2083 57),(R u57 Z2915 57)⟩,⟨⟨Z671,Z3961,Z671,Z671⟩,Z1532,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z929,Z4038,Z929,Z929⟩,Z1754,(R u64 Z2438 64),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4060,Z980,Z980⟩,Z1797,Z2560⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨(R u21 Z1143 21),Z4151,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1940 101),(R Z2698 u120 120)⟩,⟨⟨Z505,Z3862,Z505,Z505⟩,Z1365,(R (R Z2164 u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z736,Z3985,Z736,Z736⟩,(R u127 (R u96 Z1583 96) 127),Z2358,(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z4092,Z1027,Z1027⟩,Z1828,Z2616⟩,⟨⟨Z353,Z3733,Z353,Z353⟩,Z1188,(R u101 Z1995 101),Z2770⟩,⟨⟨(R u76 Z546 76),Z3897,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1452 21),Z2196,(R u57 Z3001 57)⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2378,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1062 85),Z4112,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1873 37),Z2650⟩,⟨⟨(R u1 Z417 1),Z3767,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),Z2050,(R u127 Z2850 127)⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,Z1507,Z2234,Z3052⟩,⟨⟨Z899,Z4024,Z899,Z899⟩,Z1726,Z2415,Z3401⟩⟩,⟨⟨⟨Z180,Z3641,Z180,Z180⟩,⟨(R u85 Z1105 85),Z4131,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2666⟩,⟨⟨Z476,Z3817,Z476,Z476⟩,Z1312,(R u121 Z2102 121),(R u57 Z2919 57)⟩,⟨⟨Z687,Z3965,Z687,Z687⟩,(R u96 Z1538 96),(R u101 Z2320 101),Z3158⟩,⟨⟨Z936,Z4042,Z936,Z936⟩,Z1758,(R u64 Z2454 64),Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z946,Z4047,Z946,Z946⟩,Z1770,(R (R Z2485 u80 80) u128 128)⟩,⟨⟨(R u76 Z185 76),Z3651,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u85 Z1111 85),(R Z4137 u120 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1911 37),Z2681⟩,⟨⟨(R u76 Z486 76),Z3829,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1336 u92 92) u122 122),Z2119,(R u57 Z2925 57)⟩,⟨⟨Z697,Z3971,Z697,Z697⟩,Z1543,Z2335,Z3178⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z4080,Z989,Z989⟩,Z1808,Z2580⟩,⟨⟨Z308,Z3708,Z308,Z308⟩,⟨(R u85 Z1157 85),Z4157,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z529,Z3870,Z529,Z529⟩,(R Z1389 u92 92),Z2170,(R u57 Z2947 57)⟩,⟨⟨Z748,Z3993,Z748,Z748⟩,(R u127 (R u96 Z1588 96) 127),Z2366,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z87,Z3559,Z87,Z87⟩,⟨(R Z1037 u92 92),Z4098,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1844,Z2630⟩,⟨⟨Z378,Z3749,Z378,Z378⟩,(R Z1206 u32 32),Z2023,Z2796⟩,⟨⟨Z556,Z3909,Z556,Z556⟩,(R u21 Z1467 21),(R Z2218 u108 108),(R u57 Z3015 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4010 u120 120),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2383,Z3335⟩⟩,⟨⟨⟨Z141,Z3604,Z141,Z141⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4118,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1885 37),Z2655⟩,⟨⟨(R u65 Z437 65),Z3776,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R Z2063 u120 120),Z2863⟩,⟨⟨Z648,Z3953,Z648,Z648⟩,Z1520,Z2276,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z920,Z4029,Z920,Z920⟩,Z1734,(R u127 Z2424 127),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z4053,Z962,Z962⟩,Z1775,(R u57 Z2490 57)⟩,⟨⟨Z261,Z3658,Z261,Z261⟩,⟨(R u21 Z1130 21),Z4142,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1933 101),Z2688⟩,⟨⟨(R u76 Z496 76),Z3833,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1340 u92 92) u122 122),Z2140,(R u57 Z2929 57)⟩,⟨⟨(R Z718 u80 80),(R Z3977 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1551,Z2342,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1010,Z4084,Z1010,Z1010⟩,Z1814,(R Z2589 u122 122)⟩,⟨⟨Z333,Z3715,Z333,Z333⟩,⟨(R u85 Z1167 85),(R Z4163 u120 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u37 Z1972 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z533 u12 12),Z3874,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1393,Z2179,(R u57 Z2951 57)⟩,⟨⟨(R Z772 u80 80),Z3997,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u127 Z1595 127),Z2370,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3568,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1044 21),Z4104,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1854,Z2643⟩,⟨⟨(R Z401 u80 80),Z3757,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1222 96),Z2031,(R Z2803 u120 120)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3940,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u85 Z1481 85),Z2222,(R u121 Z3029 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4014,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2400,Z3351⟩⟩,⟨⟨⟨Z160,Z3612,Z160,Z160⟩,⟨(R u21 Z1080 21),Z4122,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1891 101),Z2659⟩,⟨⟨(R u65 Z447 65),Z3784,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u57 Z2074 57),(R u64 Z2873 64)⟩,⟨⟨(R Z668 u69 69),(R Z3957 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1527 96),(R u37 Z2290 37),(R u57 Z3124 57)⟩,⟨⟨Z924,Z4034,Z924,Z924⟩,Z1751,(R u127 Z2428 127),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z4057,Z970,Z970⟩,Z1787,Z2541⟩,⟨⟨(R Z272 u5 5),Z3665,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1140 21),Z4148,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1937 101),(R Z2695 u120 120)⟩,⟨⟨(R u76 Z500 76),Z3858,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1362,Z2150,(R u121 Z2938 121)⟩,⟨⟨(R Z723 u80 80),Z3982,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R Z1577 u32 32) u63 63),Z2348,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,Z4088,Z1014,Z1014⟩,Z1820,Z2594⟩,⟨⟨Z344,Z3722,Z344,Z344⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2766⟩,⟨⟨(R u76 Z543 76),Z3881,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1409,Z2193,(R u57 Z2955 57)⟩,⟨⟨Z779,Z4001,Z779,Z779⟩,(R u96 Z1634 96),Z2374,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1057 21),Z4109,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R Z1868 u108 108),Z2647⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,(R u57 Z1239 57),Z2042,(R Z2830 u63 63)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z3944,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1496,Z2228,(R u121 Z3039 121)⟩,⟨⟨Z896,Z4021,Z896,Z896⟩,Z1712,Z2412,Z3394⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3635,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u21 Z1085 21),Z4128,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1896 101),Z2663⟩,⟨⟨Z465,Z3792,Z465,Z465⟩,Z1309,(R u121 Z2093 121),(R u57 Z2916 57)⟩,⟨⟨Z677,Z3962,Z677,Z677⟩,Z1533,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z930,Z4039,Z930,Z930⟩,Z1755,(R u64 Z2441 64),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z4061 u120 120),Z982,Z982⟩,Z1798,Z2562⟩,⟨⟨Z291,Z3686,Z291,Z291⟩,⟨(R u21 Z1144 21),Z4152,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1941 101),(R Z2699 u120 120)⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,Z1366,(R (R Z2166 u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z740,Z3986,Z740,Z740⟩,(R u96 Z1584 96),Z2359,(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,Z4094,Z1028,Z1028⟩,Z1839,Z2618⟩,⟨⟨Z370,Z3735,Z370,Z370⟩,Z1189,(R u101 Z1996 101),Z2771⟩,⟨⟨(R u76 Z547 76),Z3899,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1456 21),Z2207,(R u57 Z3002 57)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4006,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2379,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1065 85),Z4114,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1875 37),Z2651⟩,⟨⟨(R u1 Z420 1),Z3769,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),Z2052,Z2851⟩,⟨⟨(R Z640 u5 5),Z3949,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1510,Z2235,Z3076⟩,⟨⟨Z901,Z4025,Z901,Z901⟩,Z1727,(R u127 Z2416 127),Z3407⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3642,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1106 85),Z4133,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1905,Z2667⟩,⟨⟨Z477,Z3820,Z477,Z477⟩,Z1313,(R u121 Z2106 121),(R u57 Z2921 57)⟩,⟨⟨Z688,Z3967,Z688,Z688⟩,(R u96 Z1539 96),(R u101 Z2322 101),(R u64 Z3161 64)⟩,⟨⟨Z941,Z4043,Z941,Z941⟩,Z1760,Z2457,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3467,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,Z4048,Z954,Z954⟩,Z1771,(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨⟨(R u76 Z187 76),Z3652,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u85 Z1112 85),Z4138,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1912 37),Z2682⟩,⟨⟨(R u76 Z488 76),Z3830,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1337 u92 92) u122 122),Z2135,(R u57 Z2926 57)⟩,⟨⟨Z703,Z3972,Z703,Z703⟩,Z1544,Z2336,Z3183⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3509,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z4081,Z990,Z990⟩,Z1809,Z2583⟩,⟨⟨Z309,Z3710,Z309,Z309⟩,⟨(R u85 Z1158 85),Z4158,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u37 Z1969 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z530,Z3871,Z530,Z530⟩,(R Z1390 u92 92),Z2171,(R u57 Z2948 57)⟩,⟨⟨Z749,Z3994,Z749,Z749⟩,(R u127 (R u96 Z1589 96) 127),Z2367,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z88,Z3560,Z88,Z88⟩,⟨(R Z1039 u92 92),Z4099,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1848,Z2639⟩,⟨⟨Z379,Z3752,Z379,Z379⟩,(R u96 Z1213 96),Z2028,Z2797⟩,⟨⟨Z564,(R Z3914 u120 120),Z564,Z564⟩,Z1470,(R Z2219 u108 108),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4011,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2387,Z3337⟩⟩,⟨⟨⟨Z151,Z3608,Z151,Z151⟩,⟨Z1076,Z4119,Z1076,Z1076⟩,(R u37 (R Z1888 u5 5) 37),Z2656⟩,⟨⟨(R u65 Z440 65),Z3780,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),Z2064,(R u64 Z2867 64)⟩,⟨⟨Z651,Z3954,Z651,Z651⟩,(R Z1522 u32 32),(R u37 Z2278 37),Z3105⟩,⟨⟨Z921,(R Z4030 u120 120),Z921,Z921⟩,Z1735,(R u127 Z2425 127),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4054,Z967,Z967⟩,Z1782,Z2511⟩,⟨⟨Z262,Z3660,Z262,Z262⟩,⟨(R u21 Z1131 21),(R Z4144 u120 120),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1934 101),Z2689⟩,⟨⟨(R u76 Z497 76),Z3835,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1341,Z2141,(R u121 Z2935 121)⟩,⟨⟨(R Z719 u80 80),Z3978,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1553,Z2345,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1011,Z4085,Z1011,Z1011⟩,Z1817,(R Z2591 u122 122)⟩,⟨⟨Z334,Z3716,Z334,Z334⟩,⟨(R u85 Z1168 85),Z4165,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1973 37),Z2753⟩,⟨⟨(R u76 Z539 76),Z3875,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1396,Z2188,(R u57 Z2952 57)⟩,⟨⟨(R Z773 u80 80),Z3998,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u127 Z1597 127),Z2371,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1046 21),Z4105,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1856,Z2644⟩,⟨⟨(R Z403 u80 80),Z3758,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1225 96),Z2033,Z2806⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z3941,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u85 Z1482 85),Z2224,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4017,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2406 u63 63),Z3372⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3613,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1081 21),Z4124,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1892 101),Z2660⟩,⟨⟨(R u65 Z450 65),Z3786,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u57 Z2076 57),(R u64 Z2874 64)⟩,⟨⟨(R Z669 u69 69),Z3958,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1529 96),(R u37 Z2296 37),(R Z3129 u63 63)⟩,⟨⟨Z925,Z4036,Z925,Z925⟩,Z1752,Z2430,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z4058,Z971,Z971⟩,Z1788,Z2547⟩,⟨⟨Z285,Z3666,Z285,Z285⟩,⟨(R u21 Z1141 21),Z4149,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u101 Z1938 101),(R Z2696 u120 120)⟩,⟨⟨(R u76 Z501 76),Z3859,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1363,Z2152,(R u121 Z2939 121)⟩,⟨⟨Z724,Z3983,Z724,Z724⟩,(R u96 Z1580 96),Z2353,(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,Z4089,Z1015,Z1015⟩,Z1821,Z2613⟩,⟨⟨(R Z349 u69 69),Z3724,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R u101 Z1987 101),Z2767⟩,⟨⟨(R u76 Z544 76),Z3892,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1447,Z2194,(R u57 Z2956 57)⟩,⟨⟨Z781,Z4002,Z781,Z781⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2375,Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4110 u120 120),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1869 u108 108),Z2648⟩,⟨⟨(R u1 Z408 1),Z3764,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),Z2046,(R Z2832 u63 63)⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,Z1500,Z2229,(R u121 Z3040 121)⟩,⟨⟨Z897,Z4022,Z897,Z897⟩,Z1723,Z2413,Z3395⟩⟩,⟨⟨⟨Z177,Z3637,Z177,Z177⟩,⟨(R u85 Z1103 85),(R Z4129 u120 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1898 101),Z2664⟩,⟨⟨Z466,Z3810,Z466,Z466⟩,Z1310,(R u121 Z2096 121),(R u57 Z2917 57)⟩,⟨⟨Z681,Z3963,Z681,Z681⟩,Z1536,(R u101 Z2311 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z932,Z4040,Z932,Z932⟩,Z1756,(R u64 Z2445 64),Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3503,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z983,Z4062,Z983,Z983⟩,Z1799,Z2563⟩,⟨⟨(R Z294 u69 69),Z3689,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u21 Z1145 21),(R Z4154 u120 120),(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z1957,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,Z1367,(R (R Z2167 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z742,Z3990,Z742,Z742⟩,(R u96 Z1585 96),Z2361,(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R Z4095 u120 120),Z1031,Z1031⟩,Z1841,Z2619⟩,⟨⟨Z372,Z3737,Z372,Z372⟩,Z1194,(R u101 Z1998 101),Z2776⟩,⟨⟨(R u76 Z548 76),Z3905,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1461 21),Z2209,(R u57 Z3003 57)⟩,⟨⟨Z830,Z4007,Z830,Z830⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2380,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1066 85),Z4115,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1876 37),Z2652⟩,⟨⟨(R u1 Z423 1),Z3773,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u57 Z1254 57),Z2055,(R u127 Z2852 127)⟩,⟨⟨(R Z643 u5 5),Z3950,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1517,Z2237,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z903,Z4026,Z903,Z903⟩,Z1728,Z2417,Z3408⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3644,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1107 85),Z4134,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1906 37),Z2675⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,Z1314,(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨⟨Z693,Z3968,Z693,Z693⟩,(R u96 Z1540 96),Z2325,(R u64 Z3162 64)⟩,⟨⟨Z943,Z4044,Z943,Z943⟩,Z1761,Z2463,Z3456⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
