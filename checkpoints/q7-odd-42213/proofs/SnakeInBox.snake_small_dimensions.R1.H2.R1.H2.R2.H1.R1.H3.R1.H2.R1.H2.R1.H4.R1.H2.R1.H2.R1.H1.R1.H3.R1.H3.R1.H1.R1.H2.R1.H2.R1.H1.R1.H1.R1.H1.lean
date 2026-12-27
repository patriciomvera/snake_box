import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 139652339056726) (lf 125355399856260) (lf 125355399856260)) (lf 1794253) (lf 1941613)) (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 12544200349672429731860) (lf 2056439)) (node (node (lf 1237015) (lf 426019) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 14967070875) (lf 8523817073)) (node (node (lf 34636696870935) (lf 1597494) (lf 34636696870935) (lf 34636696870935)) (lf 55530236715013) (lf 59930162520101) (lf 3457321))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035923583015338118) (lf 15435915366) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 87420906365063) (lf 123154966773776) (lf 87420906365063) (lf 87420906365063)) (lf 8781505959783715618958) (lf 12617996333166656897046) (lf 8121032793)) (node (node (lf 963857191810515078) (lf 15301640227) (lf 963857191810515078) (lf 963857191810515078)) (lf 12685107357) (lf 1826911) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8412634141899923931268) (lf 61029808365639) (lf 3391797))) (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318609442) (lf 139654083887216) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 53331750363153) (lf 1080995317913796782)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 1777753) (lf 8389615725)) (node (node (lf 10404369013426366930962) (lf 426024) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11732696719070832476190) (lf 140202833862871) (lf 3522833)) (node (node (lf 10805829777) (lf 16913031292) (lf 10805829777) (lf 10805829777)) (lf 127008023044231) (lf 57731273498665) (lf 3277119))) (node (node (node (lf 22541129293831) (lf 3252619) (lf 22541129293831) (lf 22541129293831)) (lf 4094009357) (lf 1728595) (lf 8892402629997261095088)) (node (node (lf 29139004465171) (lf 10603642910) (lf 29139004465171) (lf 29139004465171)) (lf 34638307680279) (lf 15101272279) (lf 8523833439)) (node (node (lf 51129505521685) (lf 442420) (lf 51129505521685) (lf 51129505521685)) (lf 1450145) (lf 6510321697) (lf 3211553)) (node (node (lf 811043) (lf 125358553464916) (lf 811043) (lf 811043)) (lf 114912455598217) (lf 132506789404901) (lf 3490121)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 15772418144) (lf 56628003282983) (lf 56628003282983)) (lf 128657491853506) (lf 68726792429613)) (node (node (lf 112710479126669) (lf 3211649) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 1098997070630109380) (lf 2056419)) (node (node (lf 30238650327047) (lf 548899) (lf 30238650327047) (lf 30238650327047)) (lf 16845856923) (lf 53332555817045) (lf 8389599329)) (node (node (lf 52231030431759) (lf 15033172022) (lf 52231030431759) (lf 52231030431759)) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 138553901154406) (lf 26940786647049) (lf 26940786647049)) (lf 6376005711) (lf 69826572574823)) (node (node (lf 95667176464518) (lf 131951059927056) (lf 95667176464518) (lf 95667176464518)) (lf 26941055115281) (lf 122610110882003) (lf 8389615707)) (node (node (lf 1777815) (lf 876579) (lf 1777815) (lf 1777815)) (lf 16980091053) (lf 69825498701911) (lf 3482023)) (node (node (lf 53328528793617) (lf 15033983072) (lf 53328528793617) (lf 53328528793617)) (lf 56630151028807) (lf 13208337187768711561254) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 101553901350691461298487312) (lf 7584210993)) (node (node (lf 3422724115) (lf 125354795368476) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 53332287348809) (lf 68727731888189)) (node (node (lf 102814874558611) (lf 13422362664) (lf 102814874558611) (lf 102814874558611)) (lf 12819226783) (lf 122610245099679) (lf 3277077)) (node (node (lf 15100813469) (lf 117661166649416) (lf 15100813469) (lf 15100813469)) (lf 44535120453701) (lf 66527500755017) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (lf 11879686285) (lf 6107619411) (lf 1007715)) (node (node (lf 46731190509573) (lf 116558836432926) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036711958) (lf 14564368585) (lf 69827243532351)) (node (node (lf 85837127663781805736280084) (lf 14227767348) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 581699) (lf 1013431976446263456) (lf 3195173)) (node (node (lf 1859747) (lf 131955623329876) (lf 1859747) (lf 1859747)) (lf 8560262138234951729288) (lf 131957033582820) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (lf 6241755205) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 9664004112) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 1098995421161226388) (lf 1859763)) (node (node (lf 10256632915856606773254) (lf 13422362659) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 68723570860085) (lf 53332555767885) (lf 1729451534465237088)) (node (node (lf 86441664369572614550798350) (lf 1925174) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 112713432342661) (lf 9003074085041039229124) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331913224) (lf 983147) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 5302181903) (lf 69826438291503)) (node (node (lf 44531361898505) (lf 86871887822876) (lf 44531361898505) (lf 44531361898505)) (lf 11879702673) (lf 122609976631495) (lf 8255135803)) (node (node (lf 1777801) (lf 16107044899) (lf 1777801) (lf 1777801)) (lf 34638576148511) (lf 52232909938719) (lf 3178761)) (node (node (lf 1297089471455674384) (lf 15436636262) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 56630687948871) (lf 8781695141208057757862) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 33538661834773) (lf 66526963769429) (lf 14020088513050138345532)) (node (node (lf 981871590655615122) (lf 15301640232) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551768223) (lf 1008928926708973726) (lf 3244315)) (node (node (lf 1319057) (lf 13422649416) (lf 1319057) (lf 1319057)) (lf 99135754527527676485877828) (lf 62129454227497) (lf 3342661))) (node (node (node (lf 13490004103) (lf 3277179) (lf 13490004103) (lf 13490004103)) (lf 15906218149) (lf 14698586323) (lf 811059)) (node (node (lf 10182981046450943836164) (lf 126454441230366) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228358203) (lf 6376104027) (lf 1148555360443678910)) (node (node (lf 6936696433977169445004) (lf 15435874356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1630403) (lf 123709555343520) (lf 3326245)) (node (node (lf 29139809902597) (lf 123159664394326) (lf 29139809902597) (lf 29139809902597)) (lf 745549) (lf 893035) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 131956697071716) (lf 127005338427527) (lf 127005338427527)) (lf 14027432133) (lf 139104396091565)) (node (node (lf 25840603766799) (lf 13087408144) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 48934106488855) (lf 16443547861)) (node (node (lf 10671546503) (lf 14362001443) (lf 10671546503) (lf 10671546503)) (lf 68723570810909) (lf 68725718556749) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 17046683702) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 125908377247941) (lf 9003074083391570215076) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 385059) (lf 17046683755) (lf 385059) (lf 385059)) (lf 53331750412361) (lf 140203907735783)) (node (node (lf 82209907429036952849072140) (lf 10469408796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16174686381) (lf 9076798002144061571222) (lf 16980598971)) (node (node (lf 32437673631771) (lf 16912449571) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672799) (lf 105785658228184424664121374) (lf 3260685)) (node (node (lf 10805829789) (lf 16107724912) (lf 10805829789) (lf 10805829789)) (lf 98531217821735768159698950) (lf 1908841) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 123709085524113) (lf 132507057856689)) (node (node (lf 12013756563) (lf 10603487262) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125460) (lf 123709622509781) (lf 139105000063164)) (node (node (lf 33537051025429) (lf 16107044904) (lf 33537051025429) (lf 33537051025429)) (lf 1564833) (lf 6510338141) (lf 3522845)) (node (node (lf 1335331) (lf 138551887888456) (lf 1335331) (lf 1335331)) (lf 114912455614661) (lf 66528037642313) (lf 3342663))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (lf 1433647) (lf 14698569875) (lf 2056437)) (node (node (lf 10537312389) (lf 138549069316126) (lf 10537312389) (lf 10537312389)) (lf 8254906427) (lf 6376087579) (lf 9408965512754617893054)) (node (node (lf 846764701413179532) (lf 983092) (lf 846764701413179532) (lf 846764701413179532)) (lf 46734412161093) (lf 15504023779) (lf 3309863)) (node (node (lf 55528894275589) (lf 15772336214) (lf 55528894275589) (lf 55528894275589)) (lf 745539) (lf 1941739) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 68727060930661)) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 12544182333624451366932) (lf 2023651)) (node (node (lf 30238650327059) (lf 1335348) (lf 30238650327059) (lf 30238650327059)) (lf 12685107355) (lf 14698569883) (lf 8523817057)) (node (node (lf 52231030431771) (lf 13422362678) (lf 52231030431771) (lf 52231030431771)) (lf 55531042086981) (lf 55531981545509) (lf 3506473))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 15772467302) (lf 26940786663461) (lf 26940786663461)) (lf 15906480269) (lf 9298240007368015970476)) (node (node (lf 96216999387271) (lf 125353990062096) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 12617969311018801217558) (lf 206716307046488)) (node (node (lf 1237141) (lf 15302156388) (lf 1237141) (lf 1237141)) (lf 16980091067) (lf 53332690034775) (lf 3350935)) (node (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (lf 8412670172895966150788) (lf 56631493189671) (lf 3473717))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 1433773) (lf 16912449656) (lf 1433773) (lf 1433773)) (lf 62127843385361) (lf 1974385)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 53332287348821) (lf 8389615709)) (node (node (lf 87421711769747) (lf 442408) (lf 87421711769747) (lf 87421711769747)) (lf 11732696719070564040734) (lf 123710025162911) (lf 3490067)) (node (node (lf 15100813471) (lf 17046683715) (lf 15100813471) (lf 15100813471)) (lf 963880284776317062) (lf 66528037642343) (lf 3326271))) (node (node (node (lf 40134925950983) (lf 3375481) (lf 40134925950983) (lf 40134925950983)) (lf 7315365933) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 46731190509587) (lf 10603749406) (lf 46731190509587) (lf 46731190509587)) (lf 30239992635415) (lf 14564384969) (lf 8523833407)) (node (node (lf 51131384602653) (lf 548916) (lf 51131384602653) (lf 51131384602653)) (lf 104466222547104) (lf 6510288929) (lf 3244321)) (node (node (lf 1351843) (lf 126458065109076) (lf 1351843) (lf 1351843)) (lf 8560262142083443769540) (lf 128108608659657) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 30239321546759) (lf 131956428636256) (lf 30239321546759) (lf 30239321546759)) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 95118293049477) (lf 3342721) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 972894631594852500) (lf 2056403)) (node (node (lf 47830836371463) (lf 1597475) (lf 47830836371463) (lf 47830836371463)) (lf 9224227824150620029082) (lf 53332555816989) (lf 8389533793)) (node (node (lf 86440483642843358226989070) (lf 15301640246) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 97926681115943859833552900) (lf 13134568226422340206628) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 139653412798566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7449747535) (lf 62129856897103)) (node (node (lf 95668115996815) (lf 9664659472) (lf 95668115996815) (lf 95668115996815)) (lf 62125695672361) (lf 122610110881991) (lf 8389615675)) (node (node (lf 14563942549) (lf 1925155) (lf 14563942549) (lf 14563942549)) (lf 16980091037) (lf 53332690001951) (lf 3514795)) (node (node (lf 53328528777233) (lf 15301640259) (lf 53328528777233) (lf 53328528777233)) (lf 56630687899719) (lf 13208364209916567142438) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 123709085556937) (lf 7584194609)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 66526963769431) (lf 8389501021)) (node (node (lf 120407060603027) (lf 14227767336) (lf 120407060603027) (lf 120407060603027)) (lf 17114325167) (lf 140202699612319) (lf 3211543)) (node (node (lf 10805813393) (lf 123158724870216) (lf 10805813393) (lf 10805813393)) (lf 48933166964805) (lf 66527500754985) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 5839151123) (lf 1007699)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (lf 1396146124410372118) (lf 15101272265) (lf 69826438225983)) (node (node (lf 85837127663781805736280076) (lf 14362001460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 680003) (lf 123709958062240) (lf 3227941)) (node (node (lf 1351717) (lf 14228062292) (lf 1351717) (lf 1351717)) (lf 8560262142083443769480) (lf 128108541542600) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 126459138850916) (lf 56628540137479) (lf 56628540137479)) (lf 7315497029) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 9664102416) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 1098997070629994644) (lf 9224480056518695862450)) (node (node (lf 10256777031044682629126) (lf 13423108168) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570860061) (lf 68725987057749) (lf 3162371)) (node (node (lf 86441664369572614550765582) (lf 16107044918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 125908377215173) (lf 9003074085041039229092) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 385069) (lf 1925240) (lf 385069) (lf 385069)) (lf 7449862223) (lf 110620845065368920025317422)) (node (node (lf 26940249612297) (lf 10469269532) (lf 26940249612297) (lf 26940249612297)) (lf 16174686383) (lf 122609976533143) (lf 114248139091603012690067514)) (node (node (lf 972865490509791368) (lf 16107462768) (lf 972865490509791368) (lf 972865490509791368)) (lf 69823216705591) (lf 69825364418639) (lf 3211529)) (node (node (lf 1297089471455658000) (lf 1925187) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 56630687883271) (lf 9076843046387410583718) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 123709085556881) (lf 132507192074417)) (node (node (lf 10403094675) (lf 10469965852) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 66526426865737) (lf 139105000128748)) (node (node (lf 981886983818403986) (lf 15435874344) (lf 981886983818403986) (lf 981886983818403986)) (lf 1144019321196232862) (lf 1144037465621479582) (lf 3277083)) (node (node (lf 15100813457) (lf 15772221512) (lf 15100813457) (lf 15100813457)) (lf 99135754527523827993837576) (lf 66527500738633) (lf 3162439))) (node (node (node (lf 9731907717) (lf 3309947) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 14295916691) (lf 679987)) (node (node (lf 10537312403) (lf 15771877406) (lf 10537312403) (lf 10537312403)) (lf 4094124083) (lf 8255152219) (lf 1148555360443547838)) (node (node (lf 720662262378037388) (lf 876596) (lf 720662262378037388) (lf 720662262378037388)) (lf 1728707) (lf 1859683) (lf 3162407)) (node (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (lf 876621) (lf 909419) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 15301804132) (lf 95668720124038) (lf 95668720124038)) (lf 15906513101) (lf 132507057627309)) (node (node (lf 25840603750407) (lf 109960827043856) (lf 25840603750407) (lf 25840603750407)) (lf 12819226767) (lf 47834326425623) (lf 17114783975)) (node (node (lf 14429708439) (lf 14362632278) (lf 14429708439) (lf 14429708439)) (lf 68723570745373) (lf 51132995575837) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 13422362691) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 117111747289221) (lf 9003074085041038983332) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 483375) (lf 17047576702) (lf 483375) (lf 483375)) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 82209907429036952849055752) (lf 10469425180) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16174686353) (lf 9076770979996205891734) (lf 17114816731)) (node (node (lf 50029859676187) (lf 16912769148) (lf 50029859676187) (lf 50029859676187)) (lf 69823216607263) (lf 123710025195735) (lf 3211535)) (node (node (lf 10805829777) (lf 983107) (lf 10805829777) (lf 10805829777)) (lf 127008023060679) (lf 62129454243941) (lf 3326269))) (node (node (node (lf 13356032135) (lf 3473779) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 132506252353681) (lf 132506789224625)) (node (node (lf 14161240211) (lf 10940039198) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 119311441764553) (lf 1139548161054703804)) (node (node (lf 51129237069845) (lf 983080) (lf 51129237069845) (lf 51129237069845)) (lf 1548465) (lf 6510338137) (lf 3490079)) (node (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (lf 114912455614601) (lf 66528037642281) (lf 3375433))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 1744981) (lf 2007267)) (node (node (lf 14295474325) (lf 139648580960286) (lf 14295474325) (lf 14295474325)) (lf 3959840795) (lf 104576584825608357357961242) (lf 8523849849)) (node (node (lf 1302559) (lf 16912449588) (lf 1302559) (lf 1302559)) (lf 55530505183301) (lf 8634112179769926238370) (lf 3326247)) (node (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 876635) (lf 1958123) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 1794243) (lf 62129722662957)) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (lf 3154436111) (lf 12544200348022960848916) (lf 2023635)) (node (node (lf 47830836371475) (lf 442403) (lf 47830836371475) (lf 47830836371475)) (lf 12819325083) (lf 16846119067) (lf 8523751521)) (node (node (lf 52228882882575) (lf 14227767350) (lf 52228882882575) (lf 52228882882575)) (lf 55531042021381) (lf 57731139018789) (lf 3522857))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 131956831289446) (lf 22542605918217) (lf 22542605918217)) (lf 1062963875027648652) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 126453501706256) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 12617996333166656798742) (lf 2056315)) (node (node (lf 1319063) (lf 15435874339) (lf 1319063) (lf 1319063)) (lf 139100906021021) (lf 53332690034719) (lf 3391749)) (node (node (lf 18144022470673) (lf 14362894422) (lf 18144022470673) (lf 18144022470673)) (lf 1630279) (lf 13208364209916567371846) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 1417379) (lf 17046683768) (lf 1417379) (lf 1417379)) (lf 101553310987325458780586000) (lf 7584211053)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 48934106603593) (lf 8389615677)) (node (node (lf 102815008792731) (lf 548904) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 140202833862815) (lf 3178773)) (node (node (lf 10805813393) (lf 17047249022) (lf 10805813393) (lf 10805813393)) (lf 1035937878814244998) (lf 62129454243913) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 3408249) (lf 22541129293829) (lf 22541129293829)) (lf 90673421238059478307602444) (lf 6107603027) (lf 1085498367650955440)) (node (node (lf 46732801122323) (lf 13087522846) (lf 46732801122323) (lf 46732801122323)) (lf 34638307581975) (lf 123709622493385) (lf 8523735103)) (node (node (lf 33537050976269) (lf 1597492) (lf 33537050976269) (lf 33537050976269)) (lf 1597507) (lf 106389051217826615441096736) (lf 3326241)) (node (node (lf 1368227) (lf 14227955796) (lf 1368227) (lf 1368227)) (lf 7969930299079227113608) (lf 132506789404873) (lf 3195211)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 15033368672) (lf 56628540153895) (lf 56628540153895)) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 112710479093893) (lf 85771570872336) (lf 112710479093893) (lf 112710479093893)) (lf 7449468943) (lf 1098997070630109332) (lf 2056371)) (node (node (lf 47832447049751) (lf 1335363) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 68725718605909) (lf 8121098337)) (node (node (lf 86441664234464075638292494) (lf 15435874358) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 117111747322053) (lf 13134550210374361710628) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 16107044971) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6375989319) (lf 62129856897071)) (node (node (lf 95668115988614) (lf 138548129792016) (lf 95668115988614) (lf 95668115988614)) (lf 62125695639569) (lf 135804653084887) (lf 8523833435)) (node (node (lf 1220745) (lf 1335403) (lf 1220745) (lf 1220745)) (lf 139100905906333) (lf 69825498701855) (lf 3547567)) (node (node (lf 1297054836638056464) (lf 15302418532) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 47833655336967) (lf 9076870068535266394310) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3244399) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 132505178579145) (lf 111225344864161882050265136)) (node (node (lf 3422740499) (lf 10469859356) (lf 3422740499) (lf 3422740499)) (lf 102266595197074) (lf 66526426882121) (lf 8389369917)) (node (node (lf 120409073885339) (lf 14362001448) (lf 120409073885339) (lf 120409073885339)) (lf 17114325151) (lf 140202699579551) (lf 3277079)) (node (node (lf 123705863938193) (lf 125357748158536) (lf 123705863938193) (lf 123705863938193)) (lf 40136939708425) (lf 57731273269289) (lf 3260741))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12684992677) (lf 6107586579) (lf 1007667)) (node (node (lf 46732801122309) (lf 123155906297886) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973036613654) (lf 1008925627905638600) (lf 14093884496544365527102)) (node (node (lf 85837127663781805736230924) (lf 15033172020) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 811075) (lf 123709957996704) (lf 3260709)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 8560262142083443753096) (lf 131957033582792) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 15301697636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5167947789) (lf 132507057823917)) (node (node (lf 1171471) (lf 9664118800) (lf 1171471) (lf 1171471)) (lf 16040468655) (lf 1761367) (lf 16980549861)) (node (node (lf 10671546515) (lf 14227767331) (lf 10671546515) (lf 10671546515)) (lf 33538661785629) (lf 53332555767837) (lf 3187075)) (node (node (lf 105014032031887) (lf 983094) (lf 105014032031887) (lf 105014032031887)) (lf 117111478853765) (lf 8707908163813707907236) (lf 3522863))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 483373) (lf 16912449643) (lf 483373) (lf 483373)) (lf 6375989263) (lf 110621361578709332567638062)) (node (node (lf 82209907356971112272592904) (lf 10940022812) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132503030849681) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 1269787) (lf 983075) (lf 1269787) (lf 1269787)) (lf 34638307647519) (lf 52232641437727) (lf 3178765)) (node (node (lf 10805829789) (lf 1597547) (lf 10805829789) (lf 10805829789)) (lf 98530627489893313900199942) (lf 9076870068535266164902) (lf 3178813))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 132505178579089) (lf 132507191877809)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 66526963769417) (lf 1139548161054703804)) (node (node (lf 981886983952621714) (lf 876584) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564861) (lf 1144036915530088606) (lf 3326235)) (node (node (lf 1843361) (lf 131954818023496) (lf 1843361) (lf 1843361)) (lf 99135754527527676485877768) (lf 66527500738601) (lf 3211591))) (node (node (node (lf 13490004101) (lf 3342715) (lf 13490004101) (lf 13490004101)) (lf 15906349229) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 14295408787) (lf 131951999451166) (lf 14295408787) (lf 14295408787)) (lf 8254890043) (lf 6376087635) (lf 1148555359906676926)) (node (node (lf 846764701413228692) (lf 1925172) (lf 846764701413228692) (lf 846764701413228692)) (lf 1859779) (lf 6913040483) (lf 3211559)) (node (node (lf 55528088969221) (lf 126458199326806) (lf 55528088969221) (lf 55528088969221)) (lf 745551) (lf 876643) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 138553766936676) (lf 126455515504802) (lf 126455515504802)) (lf 14027432077) (lf 139104127590605)) (node (node (lf 9961593105863934074886) (lf 116557896908816) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 52232641372183) (lf 17114783959)) (node (node (lf 14429642887) (lf 15033172003) (lf 14429642887) (lf 14429642887)) (lf 11658900734477227884572) (lf 68725718556701) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 13423370312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377182341) (lf 1892455) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (node (lf 483363) (lf 16107110512) (lf 483363) (lf 483363)) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 6493974569610265067656) (lf 10469531676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328720) (lf 9076798002144061472918) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 17046683683) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732696719070832541742) (lf 140202833862875) (lf 3244303)) (node (node (lf 1319071) (lf 1597560) (lf 1319071) (lf 1319071)) (lf 118210990497927) (lf 66527500755045) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 3506547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3020201997) (lf 1008921229187940496) (lf 1085498367919587536)) (node (node (lf 7748434236364146507923) (lf 10603528222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 14564384981) (lf 139104597409980)) (node (node (lf 51131384569883) (lf 16912449576) (lf 51131384569883) (lf 51131384569883)) (lf 1548449) (lf 6510338129) (lf 3522847)) (node (node (lf 319523) (lf 117661971955796) (lf 319523) (lf 319523)) (lf 128106595147913) (lf 62129453998121) (lf 3408201))) (node (node (node (lf 15944059559941) (lf 3539325) (lf 15944059559941) (lf 15944059559941)) (lf 4228259887) (lf 51132995510293) (lf 2007251)) (node (node (lf 14295408773) (lf 327715) (lf 14295408773) (lf 14295408773)) (lf 8254873627) (lf 14967070931) (lf 8523849841)) (node (node (lf 52229017165847) (lf 17046683700) (lf 52229017165847) (lf 52229017165847)) (lf 55531042054213) (lf 1876069) (lf 3375401)) (node (node (lf 88255274414894044026257412) (lf 14362280022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12175328519692063703106) (lf 1925347) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 548869) (lf 548869)) (node (lf 25841275035655) (lf 15033262176) (lf 25841275035655) (lf 25841275035655)) (lf 1925339) (lf 68726792429645)) (node (node (lf 95118293082253) (lf 3178881) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 12544200349672429617172) (lf 2023603)) (node (node (lf 47832446984211) (lf 1335350) (lf 47832446984211) (lf 47832446984211)) (lf 12550824091) (lf 1126021967331868826) (lf 8389599345)) (node (node (lf 52231030431767) (lf 14362001462) (lf 52231030431767) (lf 52231030431767)) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 15436021862) (lf 26940786663433) (lf 26940786663433)) (lf 5436465223) (lf 1957999)) (node (node (lf 96217938911367) (lf 15771762704) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688745) (lf 12617996332616565440534) (lf 8523849851)) (node (node (lf 1237129) (lf 15436374118) (lf 1237129) (lf 1237129)) (lf 12684992669) (lf 53332690001999) (lf 3416479)) (node (node (lf 53328528793629) (lf 15033172035) (lf 53328528793629) (lf 53328528793629)) (lf 47834058006599) (lf 13208364209916567371814) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3342701) (lf 4764852231) (lf 4764852231)) (node (lf 1532077) (lf 139654889193596) (lf 1532077) (lf 1532077)) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 66526426882133) (lf 68727732019261)) (node (node (lf 120407194837147) (lf 1597480) (lf 120407194837147) (lf 120407194837147)) (lf 17114325179) (lf 140202699612375) (lf 3227925)) (node (node (lf 1319069) (lf 116561655005256) (lf 1319069) (lf 1319069)) (lf 1646665) (lf 62129454243881) (lf 3547567))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 5704933395) (lf 1085497268139327664)) (node (node (lf 29139004465157) (lf 109961766567966) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036711974) (lf 15101272277) (lf 8523604031)) (node (node (lf 51129237020685) (lf 13422362676) (lf 51129237020685) (lf 51129237020685)) (lf 565315) (lf 123709958062288) (lf 3178789)) (node (node (lf 1466531) (lf 15772319828) (lf 1466531) (lf 1466531)) (lf 8560226109437932765320) (lf 132506789388489) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 56627600613383) (lf 138553498501216) (lf 56627600613383) (lf 56627600613383)) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 112711552966797) (lf 10939924496) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122137102) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 47832446984199) (lf 1597603) (lf 47832446984199) (lf 47832446984199)) (lf 33539064504349) (lf 51133398294557) (lf 1729451534465302640)) (node (node (lf 86441664369572614550798358) (lf 876598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907840344261) (lf 13134568226422339960868) (lf 3309867))) (node (node (node (lf 78582687194285503361908741) (lf 3391845) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331929608) (lf 16108052592) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7449731143) (lf 69826438291535)) (node (node (lf 1187857) (lf 139647641436176) (lf 1187857) (lf 1187857)) (lf 11216124826914795126800) (lf 122610110881943) (lf 8523833403)) (node (node (lf 1777813) (lf 1925283) (lf 1777813) (lf 1777813)) (lf 1564735) (lf 69825364451415) (lf 3383707)) (node (node (lf 1297089471455674396) (lf 15435874371) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 56629748359175) (lf 9076870068535266394278) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 114912724066449) (lf 132507192107217)) (node (node (lf 82814444134824463330082835) (lf 15771861020) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661834789) (lf 53332287332425) (lf 68726792364093)) (node (node (lf 837756402579759250) (lf 15033172008) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866527) (lf 1144037465621479638) (lf 3162395)) (node (node (lf 15100813469) (lf 126457259802696) (lf 15100813469) (lf 15100813469)) (lf 44535120453641) (lf 66528037642341) (lf 3293509))) (node (node (node (lf 9731907719) (lf 3219847) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 14430150867) (lf 811091)) (node (node (lf 10182836931262867980292) (lf 125354929586206) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1531963) (lf 1794139) (lf 1148555360443678942)) (node (node (lf 103914386186381) (lf 15301640244) (lf 103914386186381) (lf 103914386186381)) (lf 1614019) (lf 1013431976446263456) (lf 3309861)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 647245) (lf 131957033566408) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 15772450916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7315628109) (lf 139104396091597)) (node (node (lf 17043571204103) (lf 9664225296) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 48934106587159) (lf 16980549845)) (node (node (lf 14429642899) (lf 14228414548) (lf 14429642899) (lf 14429642899)) (lf 68723570810925) (lf 68725987057693) (lf 3195139)) (node (node (lf 122608365592731) (lf 16912449590) (lf 122608365592731) (lf 122608365592731)) (lf 125907571875973) (lf 9003056068993060733092) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 876589) (lf 16913358972) (lf 876589) (lf 876589)) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 82209907429028706310520840) (lf 10469310492) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879686289) (lf 8191327264458147414166) (lf 16980599003)) (node (node (lf 17044376608787) (lf 1335416) (lf 17044376608787) (lf 17044376608787)) (lf 69823216672815) (lf 69825364418591) (lf 3244301)) (node (node (lf 88521357631633) (lf 16107044931) (lf 88521357631633) (lf 88521357631633)) (lf 98531217785703672605851654) (lf 9076870067985174806694) (lf 3244349))) (node (node (node (lf 11208417415) (lf 3359091) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 132506252353737) (lf 132507057856721)) (node (node (lf 10403111059) (lf 139648446742556) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 12691792317210438565960) (lf 139105000128700)) (node (node (lf 1286173) (lf 1925160) (lf 1286173) (lf 1286173)) (lf 1564849) (lf 1843297) (lf 3490077)) (node (node (lf 15100813457) (lf 13422755912) (lf 15100813457) (lf 15100813457)) (lf 99135754527527676485861384) (lf 57731139051561) (lf 3227975))) (node (node (node (lf 13490069641) (lf 3375485) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 14430134419) (lf 2023669)) (node (node (lf 117108525670547) (lf 10604183582) (lf 117108525670547) (lf 117108525670547)) (lf 4228341787) (lf 8255168603) (lf 1148553160883421374)) (node (node (lf 846764701413228684) (lf 16107044916) (lf 846764701413228684) (lf 846764701413228684)) (lf 1613893) (lf 106993846205060452603936802) (lf 3227943)) (node (node (lf 55528894341157) (lf 14362173526) (lf 55528894341157) (lf 55528894341157)) (lf 876623) (lf 1007723) (lf 3473749)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 139653278580836) (lf 126455045701766) (lf 126455045701766)) (lf 15906480325) (lf 139104127590573)) (node (node (lf 9961593105864873598982) (lf 117657408552976) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040452239) (lf 12617996333166656897094) (lf 16577781975)) (node (node (lf 118208171532423) (lf 15033720928) (lf 118208171532423) (lf 118208171532423)) (lf 11658900734476825231388) (lf 105181121531399715726917660) (lf 3293443)) (node (node (lf 8191210140627843072142) (lf 14227767363) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7822338331541218279556) (lf 57731273252903) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (node (lf 876603) (lf 138554572243056) (lf 876603) (lf 876603)) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 10404369013426501156891) (lf 17046986878) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11732696719070832541726) (lf 123710025195679) (lf 3490065)) (node (node (lf 15100813471) (lf 16912449603) (lf 15100813471) (lf 15100813471)) (lf 127007083520135) (lf 57731273498697) (lf 3244351))) (node (node (node (lf 1122313) (lf 3539315) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 1080978823225868432) (lf 1085498367919587504)) (node (node (lf 1220629) (lf 10603626526) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 123709622509769) (lf 2089087)) (node (node (lf 33537319477269) (lf 17046683688) (lf 33537319477269) (lf 33537319477269)) (lf 12685025441) (lf 6510338081) (lf 3178785)) (node (node (lf 417827) (lf 123159530176596) (lf 417827) (lf 417827)) (lf 119311039013061) (lf 66527500509225) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (lf 3288719375) (lf 12544200349672429731908) (lf 2007219)) (node (node (lf 117108525670533) (lf 1335336) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 16846151899) (lf 8523849825)) (node (node (lf 52231030448159) (lf 548918) (lf 52231030448159) (lf 52231030448159)) (lf 46734143692805) (lf 59930162520133) (lf 3408169)) (node (node (lf 94569074278532) (lf 138552827412566) (lf 94569074278532) (lf 94569074278532)) (lf 1679555) (lf 2056427) (lf 3408215))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271a359c5f70d65 0x127a524c4d509a2 0x127a525c3ab0992 0x277a526c3b10a4e) (w 0x27c2527c9dd0996 0x293e52784d1098e 0x5c2528c4630941 0x942529c26d04de)) (q (w 0x20ba1a3c3470696 0x19e436c4a5590f6 0x22043fe46d98dba 0xbaa52bc7db0dbb) (w 0x20ec3d785a90ce2 0x200440187290e56 0xeac2e6820d094a 0x296644087a88e53))) (q (q (w 0x166a43cc87b10f1 0xb9a2cac5950cf6 0x7ec1208337040a 0x1c5438d87670f16) (w 0x166e00687130e32 0xe8252dc29f0151 0x12242468611007a 0x11c434b86b70da6)) (q (w 0x5e4181815494bb 0x19cc2504a5f82e6 0x124c33e848a94c3 0x1b4c345848c8917) (w 0xafc17444938d2e 0x1b4a532c10d14c7 0x12e2533c6970d6a 0x29ae08d8a698d3a)))) (q (q (q (w 0x8243fc88110fd 0x128a536c1150232 0x118c2628a6f821a 0x12dc34284bc94e3) (w 0x25ec308896e896f 0x18444f04a7392ee 0x1b4a53ac9e913da 0xd241284a778d02)) (q (w 0x15d42d24345868a 0x275c27489ea94f3 0x283427589d694f7 0x259c274896894fb) (w 0x2a0635a86d694ff 0x1ff63fe88810fe5 0x23b2541c86f0fc9 0x662542c1d5037a))) (q (q (w 0x139c4a74a87869a 0x1ff42414a899296 0x2a2e23184c7093e 0x215e39788570ce9) (w 0x2a360e185450ad5 0x2a3e4e584e913bd 0x2a3c27584e7138d 0x272c27189f0951f)) (q (w 0x138427589c89523 0xef402e4a919522 0x2a561a686f29527 0xb9c54bca590f3d) (w 0x2a6e337858c9533 0x207454ec87b0fe9 0x2a863088590953f 0x207a551c3bb0b65))))) (q (q (q (q (w 0xeec25d481f9042 0x2a9e2a184b8954b 0x1592543c1bd150d 0xe342444a9f953e) (w 0x276c2758a109553 0x239c27588ec9557 0x2abe35a86d4955b 0x1a742a683bd0979)) (q (w 0x2ac62de8a02897b 0x6623a5c74b0221 0xd1c4f74ab3836a 0x122a55ac91713ce) (w 0x6d40cd4ab7871a 0x2ae63d482e68337 0x231a55dc4570ae1 0xb6a55ec8c109d6))) (q (q (w 0x184436c4abf857e 0x19fc34686d49583 0x1cae39587568d1b 0x25a23abc69713d5) (w 0x20643f54ac38d2e 0x2b1612083fd0f1e 0xca42fd863d04a1 0xef40104ac78646)) (q (w 0x2b2e31e865e9593 0x1e42566c6970dad 0x2afa3c8c2410e46 0x3ec0994a999532) (w 0x2b4633e84ba959f 0x2b4e3d0887b10c9 0x67a54cc2bf1531 0x19c42c64ad5869a)))) (q (q (q (w 0x29ae2a68a6a95af 0x237256cc6970919 0x10641f54adb836a 0x21ec3d04add87d2) (w 0x24dc4de802095bf 0x2b8633e86d6937b 0x1e92571c6170db1 0xb6c572c7f91042)) (q (w 0x27f2574c48315cf 0x1fda575c9d709c6 0x1634241883110aa 0xb74339848495db) (w 0x1fe641087f895df 0x2b22578c1d512d9 0x7544f84ac986e2 0x7240da88ec95e7))) (q (q (w 0x2bde30086d895eb 0x12da57cc1c90265 0x220441b4afb8a86 0x16a457fc82d15fb) (w 0x2c0e35b85069603 0x2a023c7c78f0481 0x15142b74b058d2e 0x52c2834b07837e)) (q (w 0x151456a447988f2 0x1c9c3d54ad58386 0x2c2615f87a105d2 0x239646d88e50041) (w 0x2c2e08d811d022e 0x246c4d28a6d11d5 0x145c0b64a6d9616 0x2c2e26584a482db)))))) (q (q (q (q (q (w 0x1dfa586c0770265 0x153a3d0c7a110f6 0x1cb44024b0f8a02 0x165a588c7b1094e) (w 0x19cc16c4b138726 0xff4541884a962b 0x2c5e35a86ee9507 0x1e2c58cc8610e31)) (q (w 0x9c43114b1b801a 0x1f9a58ec5910b2e 0x2c661fe800d1632 0x1f9a58fc2bf05ad) (w 0x14a424f4b2190c2 0x1fd443d87dc9647 0x2c9e0a38506964b 0x942594c2bf05cd))) (q (q (w 0x1c82192c325065a 0x19bc2c4432d8e46 0x1c9c3fa882f08fe 0x1c8e41088028e43) (w 0x7cc11547278f5e 0x1202401c5d10feb 0x1632417c51501d6 0x127a595c1f30bae)) (q (w 0x9ac32e4b2d88c6 0xa4410d4b2f8cca 0x2cc635e82508523 0x1f82599c72705d5) (w 0xdf423f47e19042 0x1c6c38c800c966b 0x1c6e3978ab88e33 0x118c24087fd1645)))) (q (q (q (w 0xb6c33984808e5f 0x199420d86249573 0x5140ce46258cbe 0x259c1be896e966f) (w 0x262c1be89829673 0x1e1639687849677 0x1e9a3d8c72d0f61 0x2c6c120472d8e5a)) (q (w 0x2c6e21f83d08f4f 0xb9a3c5c78b0481 0x1f9c1fe4b3d8ce2 0x214e42a88528fcf) (w 0x2cfe35d854b164d 0x1f7a5a0ca550efd 0x36416647df90aa 0x2d0e041817881b3))) (q (q (w 0x325a2c32b1161 0x1e7a389c7150e26 0x21543c047158dba 0x2d1e59984a28f03) (w 0x1bc2598c5ff1661 0x7941484b498d6a 0x2d2e15f82ea8523 0x2d360f985d70459)) (q (w 0x122a3a7c86d0e9d 0x14543974b4f873a 0x22043be472f81d6 0x2d4e0a3817496a3) (w 0x8aa5aaca9705b1 0x11bc2474b578f0a 0x1ea4440882c96b3 0x2d6e338858a8f53))))) (q (q (q (q (w 0x106c32f4b5d85b6 0x19bc2d24b5f8cca 0x14742404b618946 0x2d9622b866296c7) (w 0x942043c08702f1 0x2c941eb4b678c7e 0x11d429d84b4964b 0x29443fe848096d3)) (q (w 0xc8419382508ffb 0x2dae2a286f28643 0x2b125b6c3770b31 0x16a2318c62f0c62) (w 0x14745774b6f8cde 0x15c2577c0eb0632 0x180436a4b718896 0x20ee42a883a96e7))) (q (q (w 0x118c59c84c50905 0x11442b84b75878e 0x2de629d856a96ef 0x1e9a41bcb51106d) (w 0x4e409b80970132 0x25e0d2818f0326 0x2663fb87a315dd 0x128a418c8551061)) (q (w 0x1b74431485596de 0xc2a5a8c4a515df 0xddc1f24b7b828a 0x2dfe0a2817496fb) (w 0x273a5c0c6fb1475 0x1b525c1c5df0b96 0xeac4ea4b858c22 0x1bec4f64b8793f6)))) (q (q (q (w 0x2e2e37d89d89713 0x265c5c6c6fb1331 0x2e4602985b2971f 0x290a5c9c6fd1489) (w 0xd1c5c646fd8dfa 0x16dc34486f0971b 0x1a6c2d94b958d36 0x2e6634f85b6972f)) (q (w 0x19925cdc41b0ae1 0x325cec5e708ae 0x1a6c2d7432d865a 0x2e862a084b6973f) (w 0x17845d1c69f0b65 0x1a41eb4ba58af2 0x176c2ea8a18974f 0x2eae3808a469753))) (q (q (w 0x28ec5d6c6fb146d 0x264c08688f4975f 0x2ece2ba85a69763 0x4825dac54114d1) (w 0x16a25dbc011001e 0x2eee1d58bb98aea 0x1bc25dec3ab07a5 0xab451f4bbf9662)) (q (w 0xab44f44bc1915a 0x17941f54bc3913a 0x13145284bc588ae 0x131c2318b62978f) (w 0x2f2e37d893a9793 0x15aa5e6c70712ed 0xc8c1284bcf8a42 0x1bec4bd4bd18652))))))) (q (q (q (q (q (q (w 0x2f560758b6297a7 0xf8a3fec4630ff9 0xeac24f4bd786ee 0x1d763e3875c97b3) (w 0x2cc25e2c3bf1789 0x2f6e37b86f30c7a 0x1f2a5eec32f0de5 0x2c861c483fd1642)) (q (w 0x2f7e2ef85db13a9 0x2f8647c810d132d 0x2f8e36986890b31 0x2cc4128834f0de5) (w 0x2eae3838baa97cb 0x1bd637a86810ded 0x1bde478810d1319 0x2f9e4ec837d1439))) (q (q (w 0x87210fc1e5043d 0x79c166421d83ca 0x19062fd8640859b 0x15ea1e2c3710789) (w 0xdc41e1457b86ea 0xe8e1b783a28787 0xe821cfc36f073d 0x79410d43a186de)) (q (w 0x8860f282208437 0x188a310c5f90c41 0x78c0ff46238bf2 0x8060f1820083ff) (w 0x183a06cc30701b1 0x17c430643078be2 0x182e2f8860a8c1b 0x85210bc1dd042d)))) (q (q (q (w 0x77c164421583ba 0xe2e1b3838a8593 0xed21c4c3670711 0xda41dc43b586d2) (w 0xede1b483b68773 0xe1a307c5f30c69 0x17cc31b438786ce 0x18ce2f986328c6b)) (q (w 0x7ea2bbc5f50aed 0x76c0fe41fb83b6 0x12f608f84bc83fb 0x2eea31bc6991625) (w 0x1a545f145bf8b7e 0x29762028a5c9627 0x2e32318c5f30c61 0x76c2cd4b8d9322))) (q (q (w 0x1c7e38f800c8b37 0x3238bc7170019 0x1c94017400d8e3a 0x33e3a180ce805f) (w 0x90238ec7870481 0x1e3412047258f12 0x9963c982648483 0xb22147c795051d)) (q (w 0x1e7416447438f36 0xbfe3d982fe8593 0xff23c3c7e307f9 0x1fa41fe47898fca) (w 0x1e4e3f583fc8f1b 0x13ea1fec7ed07f9 0x202c27d47959012 0x1e6e413857689f7))))) (q (q (q (q (w 0x15da3cec82b0aed 0x20942bb47b39052 0x1f8e42c86748aef 0x19d23f2c85f0ce9) (w 0x216c33a47e990ba 0x1fae43886b28ceb 0x1aca3f6c8750d65 0x220417f46b390e6)) (q (w 0x1e56440879485ff 0x13ea017c87b005d 0x21ec3f144fb90f6 0x1cfe410873e8fc7) (w 0x33a3adc8210eb5 0x1f1c3ac40cf9042 0x1d063e387408eb3 0xa3a132c7c704c9))) (q (q (w 0x21b43b9428f8f8e 0x1f1e43687d28ee7 0x1c723e9c86d1091 0x21b43c3471d90da) (w 0x15de43685768f0f 0x210a3b4c86f0ed1 0x21bc38b480990de 0x1c9643787248e2f)) (q (w 0x1d1a3c4c86f0f11 0x21843b5474790c2 0x1dde43087768ed7 0x1f5a3e5c8610f95) (w 0x21843cd47d790c2 0x1db6427876c8f37 0x1ce23e6c84f0f99 0x213c0064739909e)))) (q (q (q (w 0x9064278240801b 0x1f3a3c6c84f0f19 0x206438f47cf9032 0x1e4e40c87928e3f) (w 0x1dc23e1c7c50f85 0x1f143aa47718f8a 0x1dee3e2877a8eab 0x1d923ddc7c50f75)) (q (w 0xdcc01047658f8a 0xdbe1b7802086e7 0x823e2c90b0041 0xd94010480b936a) (w 0xdc61b8802086cb 0x821bac3750041 0x101401043ff87fe 0x20664a38020880b))) (q (q (w 0x82410c9ad0041 0x26840104825933a 0x20a64e08020904f 0x82415c9c50041) (w 0x269401048439372 0x213e4c080209093 0x8242cc9b10041 0x2594010485b9352)) (q (w 0x217e44c802090bb 0x1022010c8bf0041 0x243c204401f803e 0x5600a840890c3) (w 0x218200dc01b0811 0x7a42bd4409925e 0x3660f380d88af7 0x202a3e2c1d90f89)))))) (q (q (q (q (q (w 0x24341b2480b925a 0xdd60f4837486cb 0x1eca3cec1e10f39 0x7842bb47b383c2) (w 0x1e6e0f0879a8aef 0x208240cc8ff1031 0x244c41248219246 0x209e48b8826904b)) (q (w 0x20aa414c93b1051 0x24cc421482b927e 0x212648d88489087 0x2162427c907109d) (w 0x247c42d4859924e 0x2176481885c90b7 0x8242fc88f10bd 0x130c3974021916a))) (q (q (w 0x21862008a5c8e5f 0x2d72436c9071719 0x7cc2c7486f83e6 0x7cc56b82d690e3) (w 0x21d60388bc490e7 0x21ee2ef85d51399 0x220616182c10f4d 0x115c2f3839307d9)) (q (w 0x2b7c52a8872911f 0x6c00f89bc90e7 0xfb244cca33002a 0x22fe2f38457072e) (w 0x1972485c7b105d1 0x6a487c61308a2 0x9d436b49478a7a 0x1a2c4c0c62112cb)))) (q (q (q (w 0x1a5c246848b083e 0xce4532499d8926 0x131c26689c69343 0x9642098ac4934b) (w 0x26a62c5858d0be2 0x26b64b383ab12e1 0x26c629a85310f25 0x26d64f085d3138d)) (q (w 0x28924dcc4c714a1 0x1b4a4e0c5bd0b9e 0x122420f89819302 0x28742e989d8938b) (w 0xafc5aa8a6494bb 0x2d561bb849095af 0x2c625aec7c9070d 0x291258cc46708ca))) (q (q (w 0x83c3d34b8d8dfe 0x1ad43794bbb8412 0xadc1588250978b 0x32e065813c856f) (w 0x2eca5f1c68b0975 0x76c1154be9841a 0x11d45934beb83ba 0x228a593c6b70a92)) (q (w 0x22ea5f6c8ef0382 0xba244ac8950396 0x1e044334bef858e 0x176c2e88a1a97e3) (w 0x2fd634e8bc497e7 0xcfe19f823b0685 0xd0e4cc834d11c1 0x2fd2470c5471131))))) (q (q (q (q (w 0x24a5fbc54d069a 0x8342d440938842 0x2fee2a4889897f3 0x20aa5fec20b05d5) (w 0x2ffe51d80150036 0x2482600c34d06c5 0x300e0ed81e10b16 0xbc41a082410f81)) (q (w 0x301e06f848c980b 0x302621080390741 0x11fa605c69d0df1 0x2aba606c36b06ce) (w 0x30461a38c0f8c32 0x1832609c1b91801 0x30562f887871082 0x1e5a60bc3a507a9))) (q (q (w 0x163a3cbc2af0e3a 0xccc1734c198056 0x1a7c1dd84b49837 0x307e12c860c983b) (w 0x1f4260dc2c51835 0xd9c0158387065a 0x11bc26d84b89843 0x30962fa858a9847)) (q (w 0x309e13e827b05d9 0x8b2614c27d05cd 0x1c82615c1dd03b6 0x3002390c6070706) (w 0x12c2d441c18382 0xa0413d8bb2985b 0x162c4188866985f 0x30b2618c5750d46)))) (q (q (q (w 0x153447c4c2d8092 0xcbc1734c33948e 0x17941dd8ba2986b 0x2e8e52089db1456) (w 0x162261bc2f90681 0x7d460c4c398aea 0x104420b858e9833 0x307c3c888469877)) (q (w 0x105c2c44c3d8be2 0x310631c86f4987f 0x1794621c3bb0b59 0x15cc2c54c458c72) (w 0x3126304858e988f 0xdba612c5f11849 0x1b3c2c74c4b807e 0x313e014822c989b))) (q (q (w 0x5400f801b1041 0x11bc26d8aa498a3 0x31563f0886898a7 0x2a52625c1e31895) (w 0x2a5652388f91866 0x22be45782bb1481 0x315e2f885f50b11 0x3166351883b10cd)) (q (w 0xd8a62dc01f06e1 0xd340dc8bdb0572 0x5400d884898bb 0xf9262fc9f9003e) (w 0x13c44c844d071a 0x1a7425a84bb0a8e 0x12fa630c3bd08de 0x5643ca4c6388de)))))))) (q (q (q (q (q (q (q (w 0x319e232847e98cb 0x8ba634c34717b5 0x19a43684c6b906e 0x96412a82570b16) (w 0x2efa636c87914aa 0x2efe15c82b3068e 0x8b2637c38107a5 0x15d4106858d1682)) (q (w 0x31c635b88989683 0x17045f4842f0b51 0x2d7a639c20d0aea 0x18e45df85e50c72) (w 0x17941dd83ea98eb 0x31e6226889898ef 0x312a63dc6b90da9 0x1a242d74c7d8036))) (q (q (w 0x32063d8883e98ff 0x2ffa38dc71b0ef9 0x16a25ffca3b003e 0x17042ba820d18d6) (w 0xae4159825098d7 0x32161d284be9907 0x210a62dc3bd18b5 0x321e517801f0036)) (q (w 0x322656e83a307d1 0x16cc2d682990435 0x15ee2fe857a8533 0xfae1f5803507c5) (w 0x1902645c3a307c5 0xc345b94c8d853a 0x323e23b837296e7 0x1bc2648c08902f1)))) (q (q (q (w 0x185c5334c938c7a 0xad405280be992b 0x18f41a886f0817f 0xdec3038588856b) (w 0x3266606899e992f 0xbaa64dc41f0741 0x109c2d24c9d8426 0xf444cd4c9f8856)) (q (w 0x2262650c36906ce 0x151c25a4ca38832 0x18e42f285ac994b 0x311634e8c44994f) (w 0x2562654c0d702a9 0x148424f4cab8e0e 0x32be30886d2995b 0x2efa658c7f90909))) (q (q (w 0x2572659c69b0c72 0xdf41e94cb58df6 0x32e602983c4996f 0x2a9e270811b154d) (w 0x199a028c0511721 0x1c244ae4b918c26 0x25442e789589977 0x32fe0528198997b)) (q (w 0x26e2660c07106e5 0x17244a94cc3821a 0x1c244ad4cc59292 0x1c4c3e48388998f) (w 0x332e29086f29993 0x2562666cb6f1495 0x15e42c94ccf8bb2 0x334e23784ba99a3))))) (q (q (q (q (w 0x122266ac32b1501 0xe4c2444cd788de 0x2bf45b04cd989ca 0x1f6c1ea4b618dba) (w 0x337622b866699b7 0x121a66fc15d031d 0x162a670c4cf06fa 0x15ba2ddc5750b76)) (q (w 0x339626f8ce388ae 0x13d627884f50901 0x339e0ee81df05cd 0x33a64e186a7137d) (w 0x1232675ca5910c5 0x15aa676c489007a 0x144c6064cef83aa 0x33ce069836499e3))) (q (q (w 0x20bc572cae505b1 0x1bd267ac4d101d6 0x26dc1a58cf78c7a 0x33e6381870d1386) (w 0x33ee37a829f033d 0x2f42679c0fd19e5 0x1b5c4d9890d19f2 0x33f64df85010a0a)) (q (w 0x270c4db861918d1 0xc34381870d0db2 0x120c3fd872d05b2 0xd9c1b589b3121a) (w 0x33e41284cff89a2 0xd94045890d1366 0x52c0a6832b02f2 0x37c07588bd038e)))) (q (q (q (w 0x267c4b182bf19fe 0x26fc67e86770d2e 0x15aa0a6c7090a02 0x190267ec1d50982) (w 0x1a6c14f8a5b08b6 0x2b541a68b6b0dea 0x1b8408088e31386 0x215c59684a314e2)) (q (w 0xdb41b583690dba 0x34062ef894494e3 0x10dc53887db07a2 0x268c4cf899b0ada) (w 0x15ac27084e709d6 0x14141b38369057e 0x5344d38cfd03aa 0x258c4bf85011376))) (q (q (w 0x3fc1ca848a829b 0xda42ec8b1a94e3 0xe4c4cd4b1b86ce 0x26ac2e985889a07) (w 0xdb41b386010c22 0x341e269899a9a0b 0x266a684c45b0ad9 0xda45374d0b88ae)) (q (w 0x17542c64a6f86d6 0x1a6c31c86ee9a1b 0x172c4db89af1a1f 0x29aa688c6b50bb6) (w 0x1b4a689c46f09ba 0x23452f4d159a0a 0xd940a88015011b 0x6fc0a84d179366)))))) (q (q (q (q (q (w 0x112c00a4d198392 0x346e27085430ad2 0x346c0a880f91a2d 0x310a68ec9b306ca) (w 0x7c68b4c438d3e 0x348600f83649a3f 0xda402f8d0107a5 0x114468f4d2386ce)) (q (w 0x26cc2b585710a8a 0x349668086a29a3f 0x349e00f801506c9 0x26fa688cd111289) (w 0x34ae4d38d298e12 0x34b60e381bd02a1 0x177c6918c550d45 0x34b409980751336))) (q (q (w 0x177c1e94d2386ca 0x12ea697c36706d2 0x7cc6864d318d3e 0xa62686c36d06ce) (w 0x34ce34f83bb0af2 0x17544cd89af1356 0x25142dc85df0b96 0x34861ca8d209a6b)) (q (w 0x340a69bc27103fd 0x36c02f848f1a5e 0x1a640de8d230266 0x128c4d588e30202) (w 0x1b743f08d0d14de 0x2194431886914aa 0x258c679836b06d2 0x18e42d289ae9a07)))) (q (q (q (w 0x14841a686f50c4e 0x177c4e189b711c6 0x2c8c58d8a6f093e 0x13a44d389a31336) (w 0xdac1b484e709ba 0x218c57e86dd06da 0x34e626088690fc2 0x127c69dc5210ad9)) (q (w 0x1b741b489a309da 0x34f61b584c110c6 0x341469fc32b0db1 0x14544df89b7117a) (w 0x13844d38cf11636 0x1a444b81d11a7a 0x177c1e883d3086e 0x29541b38369078e))) (q (q (w 0x32644cf88690fc2 0x13044328a9d1a72 0x2c6e33b86d6912f 0x1ad41a68bc50656) (w 0x270c45e88e30a42 0x1454537849f137e 0x269c4d18cf11646 0x225c4cd84eb09c6)) (q (w 0xda469c899f1932 0x1b744328a9d06d6 0x225e4a284c110c6 0x2512681cd031289) (w 0x34f64d58d399a1a 0x268c237848d0d32 0x33cc4328a551a06 0x15046744d0392c6))))) (q (q (q (q (w 0x11bc2468cfd0d2e 0x133426a89a3134e 0x34f2674ccf31a06 0x1f8c674899b0726) (w 0x33cc2458963057e 0x219452a836d06d6 0x145464c4ce9912e 0x71c4d388bd09a2)) (q (w 0x345a64cc99f03aa 0x128a67ec0d70236 0x40467e89a3098e 0x22f267ec36b06d2) (w 0x348c47180eb0286 0xdac2638a6f0906 0x1a7c5524d0386ce 0xdb41b48bf8954b))) (q (q (w 0x35062a0856a9a2f 0x1a546a1c32b0dad 0x20bc4df88bd1a8b 0x35044d384d119e2) (w 0x341a678c6a506d6 0x11dc1b98d2300ea 0x1a9c4df86950d26 0x15e434f8cf11386)) (q (w 0x268c69a8d17135e 0x1a9467e81331a06 0xafc68687e31356 0x24344b180d9128a) (w 0x1b7452a836d06d6 0x267c44b886315fa 0x25fc0a68ce91932 0x54206cc865153a)))) (q (q (q (w 0x269c4d1899b1a36 0x134426384d301f2 0x37c069848306ca 0x33a44cf8c9901b2) (w 0xdac4d98865153a 0x3660a6897f06ce 0x266c68e8b71003d 0x130426884d3134e)) (q (w 0x1a8a64cc14d1366 0x326606c8c991a6a 0x26dc4d38d1f1385 0x26fc38387090df6) (w 0x1374237848d0d2e 0x3452674c14d19e6 0x26dc4d586950d6a 0x1c342e989bf1386))) (q (q (w 0x269c4cd87090e06 0x267a678c4e109c6 0x26fa64ccce91932 0x1344384899f15b2) (w 0x36c69a86a30982 0x75469689a701a6 0x2b6606c814d1932 0x33cc245838d1a41)) (q (w 0x131c266899f1336 0x32664d986a30982 0x15c424584191a4d 0x33a64d981d509ce) (w 0x185c181801f02a5 0x1a5c5338a8119aa 0x1c344df89c3136e 0x33a44d387090e06))))))) (q (q (q (q (q (q (w 0x26da674ccf31366 0x25142ed85df1a16 0x349a679c1d50ae2 0x34044cd4cfd88a2) (w 0x2a02679ccf309d6 0x33e467f8bd10cee 0x24341b48a8b0a42 0x270c4b183671366)) (q (w 0x33fe38489bf0e06 0xd1c4d78cb306c5 0x1b644d586190b7a 0x22f40e3832b1582) (w 0x258c15f8cff01d6 0x1c344df89c3136e 0x33cc4d387090e06 0x268c64c8ce9133e))) (q (q (w 0x26cc48680d915b2 0x123a06cc97f029a 0x151437a414d8726 0x32661a38b4895b3) (w 0x185c645c3eb1915 0x33a666e845709be 0x1ad4679c3290da9 0xcbc1744cff8d2a)) (q (w 0x33fe30f8cfe9a03 0x2012681c3030dad 0x2d5c41a490b9216 0xdac35288569a0f) (w 0xc40994d0b86da 0x20d2018c0f902f2 0xda42514d158e5a 0x6ec5864d1b86d6)))) (q (q (q (w 0x347e3cf82d89a3b 0x3644dd4d2190ae 0x348e2e68d1681b3 0xc1618483050de5) (w 0x15b2184c9b319f9 0x16425c4cfd839e 0x107c3104059896a 0x35063ad87ae9a6b)) (q (w 0x12ea6a3c6110b25 0x4640cf405780ae 0x1bbc64686f29a93 0x352e280856a991b) (w 0x2aa20a6c6990299 0x2aa623784db0d2e 0x141635c850502a5 0x1a5c6a6c0fb0919))) (q (q (w 0x354623784dd1a9f 0x2aa425b85010035 0xb626a9c11d077a 0x2b044d54d558632) (w 0x34346acc32b1aaf 0x14544a288bd12c6 0x26dc54e8a55181a 0x343638489bf0e1a)) (q (w 0x251445e85d51ab1 0x1c344db8c0d0a2a 0x266a606c709137e 0x19f468284bb077a) (w 0x47467886d70db2 0xafc67a88bc99e3 0x34164b1830d0656 0x30343fb883119e2))))) (q (q (q (q (w 0x1ad468688650d46 0x1c3438489b7137e 0x542606c69d06d6 0x14c2808d2d159e) (w 0x344c26e84bb14d2 0x1a74606899f08de 0x270a534c11d002e 0x29a65348acf8e06)) (q (w 0x251441c85cb1a2d 0xafc4e186a70fc6 0x2a944b1869d135e 0x354c23789bf0976) (w 0x13444cd899f077a 0x26cc53484c109aa 0x29a608e836d06d6 0x362570c68b15c1))) (q (q (w 0x29a64bf89bb14d2 0x31a2606c36b1a09 0x1ffc33b849f0a42 0x270c68686191502) (w 0xda43868703136e 0x132c1b589b3121a 0x34a46068cf18db2 0xd8a606c9bb1346)) (q (w 0x1bd45578d058ca2 0x33e41a6869717a2 0x1c244db89bf037a 0x2c8c29089c30e1a) (w 0xda443186dd093e 0x132c1b589b3121a 0x340c0a94d0d933e 0x1ad466a8d110a02)))) (q (q (q (w 0x1c244e189bf0d2e 0x5c68686a30e06 0x1232681c99f0996 0x177c3514d0d8a06) (w 0x53c1818a809a23 0x270c4df869719aa 0x302694c7030e12 0x340c69440c183a2)) (q (w 0x29a44d18c0d133e 0x25fc4dd80d9002e 0x14040e18d4894d3 0x54c0a78349014e) (w 0x1a5c36b830317a2 0x29a44d389b3121a 0x53e06c80170a0a 0x26dc606c695195d))) (q (q (w 0x32842e985d91356 0x15ac21b84eb1336 0x14843ef81d50ada 0xda42418a8b0fee) (w 0x5c282836706d6 0x3ac4b14505898e 0x53c4cf88bd0a0a 0x29a44d389bb01b2)) (q (w 0x1b74656856a829f 0xdac1b48863112e 0x1a8c2ed89448a0b 0x26dc2ea8d569517) (w 0x14143518a8b128a 0x25fc4dd84c70656 0x29a44d3814f0392 0x2a2e20f801a8a0b)))))) (q (q (q (q (q (w 0x1234245868b0da6 0x1a5c27380fb1a1a 0x3644d98505133e 0x53e53489a7029e) (w 0x542282c68b0dad 0xba2650c5010a86 0x1b620c7c18f1a82 0x6c1818b9b9736)) (q (w 0x14042a18d1902aa 0x33bc27080171366 0x3640a789a309c2 0xb620a7ca69134e) (w 0x19dc6a64155857e 0x11bc25b84bb1942 0x1a8c62a8d2e8607 0xc0c4cf4c558bbe))) (q (q (w 0x130426684d31346 0x14c027894518aa 0x348a027c01700be 0x251435386751076) (w 0xf044e182bf135e 0x11bc1818bb512c6 0x134c4d1899f023a 0xdb41b584c1099a)) (q (w 0xc6445e4303802e 0x267c15f82d901f6 0x4cc06f848312c6 0x268a33ac36706d6) (w 0x2ed6080811d1a36 0x1b745da88970ce9 0x2194431872d153a 0x7542ef86a310d6)))) (q (q (q (w 0x13e0278303128a 0x15c42b5844b128d 0x7544d986fb1386 0x26fc027899b09d6) (w 0x26ec53489a7029e 0x15b2027c97f01b2 0x130469240d98a8a 0x25fc44b84eb1336)) (q (w 0xc0e00d8308829f 0x238a184c1d50ae1 0x1a8a33aca6f037e 0x6c69348978baa) (w 0x29be3088c7a94d3 0x29a2181c9b30605 0xa4c3314a699366 0x22fe03a88be976b))) (q (q (w 0x188a62ac0df0265 0x1c1c4df462384ee 0x328626386a298f7 0x2c0a656c4730299) (w 0x107c3694d038a76 0x2e1634a8b849a1b 0x1db43f54d199a7a 0x173c2ed870103f6)) (q (w 0x26da003c3f9000e 0x1b144df80071a32 0x1a8c18682f504b6 0x219455f82d90d4a) (w 0x2a7439688571062 0x120c3fd87f30fee 0xdb41b3836b01be 0xfe64cf8963057e))))) (q (q (q (q (w 0x120c3fb88311a31 0x1db64cf836706d6 0x22f468cc1c902e9 0x342c3b64d1b81d6) (w 0xdac68d84830fe6 0x258c15f804f06ce 0x1db64bf83f9133e 0xdac68dcae50905)) (q (w 0xcac45e4d2386ce 0x1db41868d2301d6 0x267c4b1897f057e 0x15ac29e83028edb) (w 0x270c0ea8b770ae2 0x53c3b689bf0df6 0x349629d8a688edb 0x13c0ba832b18f5))) (q (q (w 0x1db44db897f07f2 0x2afc00386a287f3 0xc54396885710ca 0x1fcc54e8319061e) (w 0x3ac2418d230ff6 0xafc1b6836706d6 0x22f40e783f8800f 0x267c3b689b7000e)) (q (w 0x3352003c96312fe 0x1aec28343f98d2e 0x1c5416c476d8a7a 0xc3406f85710cea) (w 0x1b5c24684571346 0x1a5c43086b71a06 0x1db44e186fb137e 0xafc0a7804f08e2)))) (q (q (q (w 0x19d6003896312fe 0x29a438ac4510611 0x1db233ac14f0cea 0x106c5348c7b88e2) (w 0x26fc4e18a670612 0x19d44db87070e02 0x1e003814f009e 0xda40868b111341)) (q (w 0x2dc4534467586d6 0x266c0a781bf0a7e 0x2dc2588c007099a 0x14f45348d0383aa) (w 0x2c4447186751386 0x1c4b184cd1336 0x19d6290897f029e 0x12240ea84190ae1))) (q (q (w 0x29a437d89bf0d2e 0x11bc2a0853b1386 0x19d60a786751346 0x106c244868b0da5) (w 0x2c0a588c6970832 0x348e5888a6908e2 0x26dc2288c7b0605 0x26fc37d87071386)) (q (w 0x53c33a85671a46 0xce41744303809e 0x1f8c47181010f56 0x1a043528aa70972) (w 0x11d43b685071386 0xafc027836d06d6 0x268c4bf814f12c6 0x1c181899f098e))))))))) (q (q (q (q (q (q (q (q (w 0x131c4d18d2514d2 0x13e0038303133e 0x16d233ac07507c9 0x13a471c69f0776) (w 0x267c269899b1a06 0x1e0a780070606 0x162027c1bf0aa9 0x1c4dd414f88ea)) (q (w 0xc0e23b8aa4800f 0x11542aac0890185 0x26ec0038d2a9337 0x33c4582899e94d3) (w 0x269c38189c314d2 0x162263dc9bb000e 0x33c61b683670b7a 0x295467886111355))) (q (q (w 0x299c3ff89af0c02 0x1bc44cf849f0d36 0xd2c31e8cf50a42 0xcac5e888bd19f2) (w 0x258c15f8c7b061a 0x1c0c4db89c30d6a 0x24341b484cb0e1a 0x1c4d3836b1366)) (q (w 0xda6534897f1376 0x31ee4dd8a551a71 0x270a678c10105d5 0x26cc48687031932) (w 0x26ec5348007134e 0x32661b489a30d3e 0x186464c8639159d 0x26ec5348007134e)))) (q (q (q (w 0x1c38689a6959f 0x345c4a24c999376 0x26dc56789af0b7a 0x25fc63d88391932) (w 0x1a7464949459376 0x2f4419483470d6a 0x243438186d91386 0x26ec00389a71366)) (q (w 0x26be1b489a314d2 0x1b4c06f8d0b1a3d 0x1a5c26e846f091a 0xcac45e8cf5133e) (w 0x269c1b586d9061a 0xda44d18a69000e 0x25144dd897f057e 0x26ba1b4c9ab12c6))) (q (q (w 0x269c38689b70c22 0xda453489bb000e 0xda61c98cd6800f 0x164245ec4750971) (w 0x34dc2c849458d1e 0x19f434789638b2e 0x26ae07a8cac92ff 0x32ba4d7c8650d45)) (q (w 0x12224d9c6950d6a 0x29544d749b78d2e 0x2b3e3138b4894d3 0x7fa63dc5410ddd) (w 0x107c1d1426f84de 0x2f421d1c3e307d6 0x18445c2865f0566 0x32b653082ea9933))))) (q (q (q (q (w 0x6c00a801f104d 0xf046474caf93ce 0x323e34f84b70972 0x33e607980f9104d) (w 0xf0a685c69b0b59 0x345e2d785b10d3e 0x347e20b84f107f9 0x16d2629c69f18a5)) (q (w 0x2b12691c6390d36 0x7fa692c333066e 0x3b41964d27807e 0x112c00d4d2981ca) (w 0x17242ec8a249a57 0x34be53082e89a5b 0x9d469bc30104a1 0x321a69cc6d70da6))) (q (q (w 0xb62643ca2f002a 0x1a641b448819102 0x1a7423a8ca486d3 0x43c5fe81fa994b) (w 0x1e3c3c5871f0ed6 0x350614f86409a7b 0x1b74175804d0945 0x43c43588630f62)) (q (w 0x353621383b69a93 0x4343d78723178d 0xe942524d5394ca 0x7741d585a89aaf) (w 0x1bec49a4d5983c2 0x35761be858c9ab7 0x24f26afc1e103b6 0x18046014d618e06)))) (q (q (q (w 0x358e381891c9807 0x12826b2c5210de9 0x115c3304d678a42 0xeec5dc89248cc3) (w 0xa626b4c1dd074a 0x34cc4904d6b8d3e 0x172c2ea8911124a 0x34ce2dc88fd0bbe)) (q (w 0x1a8c6b6cceb05d5 0x1f126b7c1df03ba 0x546b8c01b003e 0x11bc26d814c9ae7) (w 0x35de34d8b489aeb 0x189c6b24d798c72 0x77c23187e29af7 0x1a6c3794d7d83c2))) (q (q (w 0x360638389309aff 0x1a8a6c1c6390c49 0x2a0c3074d8597e2 0xb7418c88b29507) (w 0x76c0ef80df01f6 0x181c1c342dd9202 0x76c002858d0b16 0x175449a4d8783c2)) (q (w 0x1f346c388fd1b13 0xc6416d80f10e92 0x76c005800503be 0xb5c56f8a551202) (w 0x2444274814d1242 0xb7448081db03be 0xd8a002c91515be 0x339c5f5832f0546)))))) (q (q (q (q (q (w 0x1a8c43587b10f0a 0x24d447e84cd0bbe 0xc644598905038e 0x76c00282d7061a) (w 0x24043f1846115be 0x23f2002c1df03c2 0x1b1416b400b8bbe 0x24040ed81df05bb)) (q (w 0x2c1a002cadf000a 0x24744888d8788ae 0x1c2426084cd127a 0x4ca6c5c6a30df6) (w 0x18540ff80fd0066 0x1a641c986370b22 0x249449084e90af2 0x177c2e585d51222))) (q (q (w 0x1c1c4988d8b0b72 0x23640de88fd126a 0x2414175810d0202 0x1eac48a81df03ba) (w 0x2412002c00510ca 0x13ac6c34d8b85d6 0x1bec384893d123a 0xbac08688d91b02)) (q (w 0x361e0ef81dd126a 0x127a005c00b1221 0xde43c683a71996 0x249423f869b0f82) (w 0x3564364893d0682 0xb5c35286a70d52 0x2a746be86dd15fa 0x21ac43288630e5a)))) (q (q (q (w 0x361c488800b0d46 0x339c175832f021a 0x77c0ee8935098e 0x242411e823903b6) (w 0x1423189011252 0x2b7c16e8d7c8017 0x76c0ef800b0f56 0x1648280051202)) (q (w 0x176c4908c0d1261 0xcbc673400b8baa 0x22cc0e38363120a 0xb6c151830d01d6) (w 0x1e143968beb05ae 0x76c0058ca110d6 0x1a9452c80051272 0x24040f081df10ae))) (q (q (w 0x13ac55d423988c6 0xb764888931047b 0x2bda11cc23911f9 0x9dc3104909861a) (w 0x24d255dc4231253 0x1ad400542398472 0x2e381893d11fa 0x23f42ed85df05b9)) (q (w 0x22cc0e3800b123a 0x218c16d86a301d6 0x76c0ef82390f3e 0x131c48080051272) (w 0x2e14490400b926a 0x23f42ed85d51262 0x77c16b86a3061a 0x1b5a11cc90103b6))))) (q (q (q (q (w 0x76c0ef82d7061a 0x1a2c24842dd9202 0x24441c9848a9997 0x1a8c06f84c1099a) (w 0x1e0456f8867157e 0x2c48a81db0efe 0x24f26acc901126a 0x1f942b586e30a8a)) (q (w 0x13042658497123a 0x2b7c39688650d46 0x6f41b1830d05ae 0x24d40f081db03be) (w 0x125e151832f1202 0x356424b8beb11f9 0xbac08688d919ce 0x35ca24bc1df03ba))) (q (q (w 0x15c42b58b110a7e 0x2f426acc92b09ce 0x32645c28d7d8c7a 0x1c3449e89310d6a) (w 0x326649581d90e06 0x356448e84970b72 0xbac08688d9037a 0x2c48a81df03ba)) (q (w 0x125e49a80051272 0x23f41518d8917d5 0x1cb416b830d06c6 0x24040ed81df0f0a) (w 0x35e449e4d87837a 0x16f43818931124a 0x361c43586a30b9e 0x247426584971242)))) (q (q (q (w 0x1449c81bd1ab2 0xcbc49a800b122a 0xbac08688d919ce 0x123224bc1df03ba) (w 0x141634b84e70a0a 0x16f41a38d791249 0x326455789210c32 0x1c342dc893d1262)) (q (w 0x247426586a30e06 0xb5c06f830d0a0a 0x296456f8863157e 0x7640ef84970f56) (w 0x245434b81db1256 0x24d400289390016 0x2a2c4db40059202 0x3d434586b70f8a))) (q (q (w 0x141436c86d701fa 0x139c34b892b061a 0x1600289048017 0x15c224bc6ad0fc5) (w 0x2a2e22b850589ca 0x72429d80311ae1 0x356600289191256 0x34cc6158bf1112d)) (q (w 0x4cc02f805311fa 0x24d400289190976 0x24146998d6e9ae3 0x24646b88101023a) (w 0x1b62699c935000a 0x2e6c11e81791252 0x1344269891d1222 0xc3445981c71a66))))))) (q (q (q (q (q (q (w 0xb6c16b80df01d6 0x240449a81db03be 0x1a54490867d0cee 0x35ca494c697122a) (w 0x174c6af4d339256 0x1a8c49a4d5f926a 0x24946228d609adf 0x35bc2e785bd1262)) (q (w 0x24d4002891909a2 0x35c60808d8a9adf 0x24640ef81dd154a 0x2f5a6b9c67d000a) (w 0x24942de858d1ad2 0x7840ed84571ae6 0x2f5e49a80051232 0xf8c29d844b1a65))) (q (q (w 0x16346b48377096a 0x24745eb89310b9e 0x21946af89111ade 0x2b7c52c8afd1062) (w 0x76c494879f0f46 0x24d4002891903c2 0x248433e867b0cee 0x2f5e34b89150d2a)) (q (w 0x35a61cb807507d1 0x6a181c1170605 0x1445528add08ea 0x35a418187c5023a) (w 0x24ac34f85790776 0x35c23e2c0051232 0x24d26b4c1df03ba 0x15046774d6f8e1a)))) (q (q (q (w 0x2474380893d1ae3 0x24d400289191ade 0x7245cd8d589ae7 0x1a0434588b30972) (w 0x2c48a82dd01d6 0xc3416d80051232 0x77c48081db05ae 0x361e6b989309ab3)) (q (w 0x177c49087c51221 0x35e23e2c9350baa 0x1c0c099893d06b2 0x3564116891d00be) (w 0x1eac3d68adf0f02 0xd6649a81db03ba 0x1dfc56f8d591ac5 0x6f4099805f1856))) (q (q (w 0x35e449e833911b2 0x24d41ac8ce7065e 0x23642308aa686b3 0x1b8c19c891d10ae) (w 0xcbc6bc893d0e06 0x37c16d8a990f3e 0x77c0ee87c506b2 0x2f5c48081e103b6)) (q (w 0x1a7c49a89051b0e 0xd6647e80051232 0x1b9449e869d1691 0xcbc57e85a70c4e) (w 0x77416d8a990f3e 0x24640f081db03be 0x2aba371c901000a 0x2f4469987c58c2e))))) (q (q (q (q (w 0x2d245fa863d0a8e 0x1448c892b03b2 0x2bf437285a69ac7 0x4cc02f8c2b0efa) (w 0x77419c88d9037a 0x236649a85cb03c2 0x236449e869d1ac5 0x37c0028919065e)) (q (w 0x1b8e49a85cb0dc6 0x189c64c8c030cbd 0x2fac2d3891d0546 0x29543c0883b1ab2) (w 0x2ca43d587ad15be 0x249447e85cb0dc6 0x7840ee890506b2 0x361c5eb8901126a))) (q (q (w 0x1a746088d6283bb 0x24ac0ec8703127a 0x78649a80051232 0x1adc4598ca91a31) (w 0x245416e80eb0d72 0xc340f0891d0016 0x2b7c16d82d701be 0x77408d8d690f56)) (q (w 0x76c0ef8bd71b0e 0x2e48080051232 0x295439688650471 0x1ad44908d5f106a) (w 0x24d4381893d1932 0x2454270891d0982 0x2c271891109ba 0xe7a005c0051232)))) (q (q (q (w 0x35bc48e41dd807e 0x1448c8d7309c2 0xb762718aa48473 0x1b5211cc2391261) (w 0xc343458b851806 0x35a416b89290972 0x21943d8872d14aa 0x24640ed81df10d6)) (q (w 0x2c2dc8901000a 0xca40f043598472 0x245449e869718d2 0xd6435184d10e06) (w 0x16e449a892b03b2 0x35821acc2390016 0x1448c83590d3a 0xd8a1acc91d126a))) (q (q (w 0x1a5453781c71906 0x3ac18689211166 0xb6c16b8d5f065e 0x1ec43968a5519ce) (w 0x77c351886b10ca 0x24d40ed892b03b2 0x8e400585b91202 0x244426e89150982)) (q (w 0x1448c835909c6 0x1b8e56f89ae86b3 0x76c0ef80eb05b6 0x24120edc901126a) (w 0x13842b541df86b2 0x1448c81df06b3 0x2b8a0efc1df03aa 0x18f45a448d98656)))))) (q (q (q (q (q (w 0x7641948bd1068e 0x246434e82391256 0x13440ed41d9800a 0x7640f08697122a) (w 0x151c69988d91166 0x1448c8703127a 0x8e400585b9126a 0x34ca005c93903be)) (q (w 0x2474270853b0e2a 0x24e411c81df0016 0x3022005c0051232 0x12340bc848b0d32) (w 0x76e6ad800a83b3 0x53c37786390789 0x114469986bb194a 0x7542708ce50ade))) (q (q (w 0x24d4384891d0a82 0x76c49e869d0016 0x2c6c080051232 0xdb43d94005926a) (w 0x76e1b6879a8017 0x15da0efc36d0f39 0x108c31141e186da 0xda626d83688473)) (q (w 0xc0a1b6c4e91355 0x1394447430389c6 0x15de27588748847 0x702311c5bd1771) (w 0x1a6466c41c18576 0x1e6e34a8a6e8e2b 0x347a3cec4eb117d 0x16f461847b38be2)))) (q (q (q (w 0x223e34d8c7490eb 0x2d02459c4db18c1 0x1a0c2da48bf8b82 0x17045f445b18b62) (w 0x223e201888e8b6b 0x3222390c5190e41 0x284a47ec3e9007a 0xff2480c5cb0baa)) (q (w 0x1632482c5090a22 0x31f2488c57503e6 0x2e0c6624915803e 0x16f453489109233) (w 0x21cc4848870923b 0x2194492ca551243 0x5e2494c5d30d46 0x24c636c892b9576))) (q (q (w 0xbc40638c2d0f4d 0x8ac16d82d704fa 0x1e143968b2905d6 0x1410682bf0f62) (w 0x8ac12b82d68f4f 0xafc3c2872d0f4e 0x1c6c11547a7841a 0x8342e08c2f0516)) (q (w 0x31c38f471b8b6a 0x1634175802b185a 0x2b7c52a8a5905b6 0x1c15f877f0efa) (w 0x8342e081f30aea 0x9416d4935800a 0x1c15f872d0f4e 0x1aa423387e48f4f))))) (q (q (q (q (w 0x191c60f871f070e 0x26a401383cd0826 0x1e9c41a858d0b16 0x24d4116822b008a) (w 0x1e3c38e87cf1082 0x17042d48c73000e 0xafc38d8575041a 0x142da85f303e6)) (q (w 0x1ac423687e48e37 0xe1c58c87e488db 0x1f9c60a87cb0d56 0x2d721c3c0050826) (w 0x11b43f2871308ca 0x96438d83870d62 0x162c1e684130c8e 0x1c3d388350b1a))) (q (q (w 0x8ac2da85f318e6 0x17042d4822d008a 0xe1e0028575041a 0xb6a236c1df10ad) (w 0x2c9423f464783f2 0x24d623184c506fa 0x1b6249cc0051991 0x1b74656493d883e)) (q (w 0x34a448249a994b2 0x26ae0028b350906 0x29a616d8d150b19 0xbce17882f305cd) (w 0xa0413e8b3d0b4d 0x2aee1d585a494df 0x2eac51f86fb1481 0x280c3818a1e964b)))) (q (q (q (w 0x2d0635a8d7e967b 0x24c25aeca1718a1 0x71c50e8bab8656 0x29025dcc6430e0e) (w 0x291a5ebc70d181a 0x45c4154be98e12 0x17544af4beb823a 0x30263868a409807)) (q (w 0x1e24608c8150a71 0x30ae1d584a2982b 0x12fa618cc8105d5 0x11fa628c69d08ea) (w 0xbaa630c3fd0a1a 0x18d263ac107058e 0x1d140774c7d850e 0xf5264cc0050e26))) (q (q (w 0x33161d38b2d0852 0x218a664c25503f9 0x2bbc6504cd99352 0x14ac5004aef9372) (w 0x14a447d4ce78a5a 0x28fa673cce711d6 0x1c345174d198e1a 0x34ce3858a429a3f)) (q (w 0x291a68cc7091a31 0x356e3848d598e06 0x28426afc1ab1155 0x1c1c5054d618df6) (w 0x35a63808a0a9ac7 0x28f26b7c6fb141d 0x17ec5b34d738e16 0x27225b3c69b0b6e)))))))) (q (q (q (q (q (q (q (w 0x217a6bfc4cb09aa 0x229c00d8015003e 0x41c0878c98914f 0x361e228856c9b03) (w 0x2daa6c4c4d9136d 0x14f462f4b6b869a 0x7542b58b711b17 0x36364e489f11522)) (q (w 0x34da6c7ca5510dd 0x5cc0ba829b04e6 0x2da20cdc19d0336 0xbb2139c69f0776) (w 0xeda14dc339021a 0x14cc5624b698fb2 0x5269bc0050a5e 0x187c3694d9188a6))) (q (q (w 0x1404b4d939302 0x18c60028630812f 0x1c4a5ddc0051775 0x140064713800a) (w 0x1c5e0028716801b 0xcb258cc0051631 0x1438c432d800a 0x1c7e002871e8e33)) (q (w 0x1e423c7c0050f1d 0x143c54791800a 0x1c76002871c8f17 0x902392c0050e49) (w 0x145624241800a 0x1e5e0028796958b 0x30f2610c0051841 0x146024c3d800a)))) (q (q (q (w 0x34960028d24980b 0x34a2440c0051101 0x1469e4d29800a 0x34f626e89fc800b) (w 0x365607980f91379 0x8526cbc39507d1 0x2740c847798ef2 0x162c209860c813b)) (q (w 0x36660f985751222 0x1dba6cdc7130e61 0x216a6cec1fb0e3e 0x282400f80150036) (w 0x185c226865c9b3f 0x368e19683fc9b43 0x2bf417586710b4d 0x369643588630f62))) (q (q (w 0x369e22b86110ccd 0x2d226d4c1f305b5 0x133424f4d7d9afa 0x2d2433b86d29b57) (w 0x13842b84dad8d6a 0x9d40bc4daf83aa 0x140c0a94db184ee 0x21405e40db81b6)) (q (w 0xd8a042c073056e 0x36aa135c27504d6 0x77a281c533074e 0x36ce1d583ad1a52) (w 0x2c323a5c7170e95 0x31c64c4b0d89c6 0x149c29187e69b6b 0x272426989dc9b6f))))) (q (q (q (q (w 0x134c4e949a5934a 0x36ee1bc8da29b73 0x2f2423f80e901c6 0xeb41d38463099a) (w 0x36fe274848a9b7b 0xc2a6e0c39501fa 0x2ae2348c6890d22 0x21ac432872d153a)) (q (w 0x17fc34a86d49573 0x150462f4dc38bf2 0x16440ee85929b8b 0x371e10185b683bb) (w 0x1b526e2cdc51475 0x37262fc85ff0d2e 0x16ba6e5c707146d 0x7cc1184dcd8bc2))) (q (q (w 0x16bc02d85ac9b9f 0x1f9c3eb83b69ba3 0x225c5ab886a9ba7 0x1a8c5f8822e96af) (w 0x37561068b2897e3 0x255a6ebc70d1b3d 0x17e436c4dd98b96 0xf5c0f58b6c9bb7)) (q (w 0x21a43c287e10462 0x17f42fc8d1110d6 0x28cc034844109aa 0x37761c989d316db) (w 0x9246efcd270b25 0x26426f0c5fd0bf2 0x1e141178de3841a 0x134c6f2c6a310d6)))) (q (q (q (w 0x37842f389d300d2 0x100c20388a712ae 0x36141184de193ce 0x7ac4e9806909a6) (w 0x37842c885990bce 0x255c2fe85f913ce 0x36162018407114e 0x133437d8dc50add)) (q (w 0x219c3518dc58982 0x2db41188a090f02 0x179c0f589d300d2 0xa8c2c885990cb6) (w 0xaec45385fd0bf2 0x2db65198403080e 0x371620384031b89 0x37946e2865b1bbd))) (q (q (w 0xe4c50489d300d2 0x28dc6c28b6d1bba 0xa8c1b0835b1b86 0x255c2fe85f90492) (w 0x100c20382bb114e 0x2e021b0ca331bb2 0x28dc2fd85ff0de2 0x28cc1b086770d2a)) (q (w 0x370c6e5436186ae 0x285c1b08a2f06b6 0x7cc4ba43619466 0x15c2201c2a316ae) (w 0x92415e81d108b2 0x75411e42bd849a 0x274c50482bd080f 0x100c26084cd0996)))))) (q (q (q (q (q (w 0x1a744fc8991041a 0x28cc4ab85c10de2 0xd842ff85fb06ae 0x100e106822e857b) (w 0x1c6a32dc7031475 0x375416b833304c6 0x2bf452c8adf057e 0x1dfc52a858b0efa)) (q (w 0x2db62e0857503e6 0x8aa5c0cd070b15 0x2db44c84d0796da 0x36146f1822a9b0b) (w 0x255c2e082a303e6 0x25d41b082bd1476 0x75e0eb8570857b 0xd8611887a105ad))) (q (q (w 0x1bc23d0c1f3057e 0xcb45b44d858d36 0x164c693859096d3 0x372e08384a09b8b) (w 0xd6c6c286d9175d 0xd5c2fc85fb0bfe 0xaf651982bd1446 0x34e01e80d306e1)) (q (w 0x17e42ff86970da5 0x2ebe2378d8886af 0x3626311849d05d9 0x376612d82630b15) (w 0x17ec2ff869d18f5 0x8340f98d0698f7 0xcb43ec4d078b82 0xdf44884ddd876a)))) (q (q (q (w 0x37860f882309bbf 0x1b2666c3ab1999 0x43c42a4d9b9b36 0x83466648558766) (w 0x1a7429089f91322 0x17ec2ff86f10dea 0x379608687289bc7 0x26e4240810118a9)) (q (w 0x46c25b49b988c6 0x12ec65c813298ab 0x274c2f38a169bcf 0x15e02d80569bd3) (w 0x333636e8afd1999 0x20de3fa88371765 0x8c26f5c1eb05bd 0x2a5c16b4ded83d6))) (q (q (w 0x37c60f982d69bdf 0x37ba6f9c0550789 0xc3416c4def83e6 0x37de16082d69beb) (w 0x37e61be850d18cd 0x16326fdcbbb0b51 0x188a6fec1f5070a 0xff2107c20f0766)) (q (w 0x11642b44dff8a66 0x1e2c10587188ad3 0x32b61068cac9c03 0x380e16c830d0db1) (w 0x17ec2ff869d0de1 0x4fe17b813e9c0b 0x122a703c09102f1 0x1cb47014035806a))))) (q (q (q (q (w 0x28cc2fc8ca110d6 0x115c6dc4e03857e 0x219451786a30cc6 0x17ec16c8adf0e02) (w 0xafc51982bd0bf2 0x19f45534db992ea 0xd8c36a83530cee 0x380c4fc8db9061a)) (q (w 0x264469f88cf01d6 0x9342ff835713ce 0x1b7c15e85f9049e 0x28245d681d512ea) (w 0x2994479424d9466 0x380a553c32f069a 0xd5c46789e701d6 0xbaa1abc5f91a7e))) (q (q (w 0x288c479820d021a 0x2a9c37a8d850a8a 0x264415f85fb0bfe 0x28bc5b289d2919f) (w 0x218c3518707099a 0x17e42fd88cf14b2 0xd5c51b8a33057a 0x28244ba89571322)) (q (w 0x27e21abc24d1476 0x93451d835718f6 0x19844e9424d9412 0x17ec2ed85df145e) (w 0x282451982bd0bf2 0x9364ab824d0b72 0x169a1abc65f145d 0x196c51946618cd2)))) (q (q (q (w 0x355c5b3465b849a 0x24bc124820305ca 0x93426585fd049e 0xba41068a231466) (w 0x14ac08689a914c2 0x1ec4519824d0996 0x92643186dd10d6 0x932127c10f0e31)) (q (w 0x37a22feca331a3e 0x288c16b8de303e6 0x30046c2865f061a 0x17ec2ff8aa7037a) (w 0x1ec415f82bd0bf2 0x2bf436e886b0e5a 0x255c12488f310c6 0x93426589750d46))) (q (q (w 0x17f432d89911466 0x17f633b86d48493 0x169a2ffc21310a9 0xb5a32dc2830516) (w 0x28ea36acb290446 0x93451987031c0a 0x134437182d6919f 0x372450b89e703e6)) (q (w 0xafc519824d1b86 0x233c51b899106aa 0x9244fc824d0e12 0x9264ab8a3312ea) (w 0x9343848ddb146d 0x9265198249061a 0x7cc2ba87a70459 0x1b8e1be8a9a849b))))))) (q (q (q (q (q (q (w 0xd5a467c0ed0e31 0xaf42fc85fb0bb6 0x255c51982490b72 0x114026822e8493) (w 0x12c6da42bd876e 0x131c2318aef093e 0x1c65088630dba 0x940fa823086af)) (q (w 0x17ee21684a28bf3 0x319a479c93908fd 0x1f441fe838909e2 0xbee17d8794925f) (w 0x255e1c18c3f08fd 0x17dc11f874310ad 0x188c217860e847f 0x307c43a82231766))) (q (q (w 0x1d0e617884710a2 0x25d63e8838918c1 0x147a4c8c4f310ad 0x2c5a3c6c78d1022) (w 0x147a4e9c6390d36 0x151468449e787ea 0x8fe2fa823e93f3 0xeda40bc8170a71)) (q (w 0x28263ec83fd1bf2 0x368a50bc38308fd 0x8342da8c750be6 0x19b417d82c89447) (w 0x11646958a5a8593 0x6742b686f5028e 0x9240e1854515aa 0x8c413d821685f7)))) (q (q (q (w 0x10b43c34a2f845a 0x28de026822c9467 0x16ca51dc34d1681 0x8cc10b4a5b8406) (w 0x28bc66481fd045e 0x1ace35988569537 0x1c7c3ba876f1535 0x33241164a9b8e2e)) (q (w 0x2da43b7820d0806 0x33241174aa78e3e 0xa2c1a04b41845a 0x9c1e6893896cb) (w 0x30fe143822e975b 0x90618e82410f71 0x2f6a3dcc01f10b9 0x28ba5edcc5d064e))) (q (q (w 0x1c9421987750b4a 0x8b4118827b158a 0x1ee600a87b88b4b 0x31762f2845707c5) (w 0x17944784c6189d6 0x8f422b81bf07c6 0x14f43dc4c6789d6 0x25dc380897d128e)) (q (w 0x13ac11e8cef16e2 0x15f44b68b3915e2 0xd3417d47b98492 0x2a743dc848285f7) (w 0x131c2318ca110ca 0x18442f3866698f7 0x215c1718b409a3f 0x355e0ef876f09e6))))) (q (q (q (q (w 0x8b26dcc5e31a45 0xeac1068939005a 0xe9c6d14dc3975a 0x13ac68e4dc986fe) (w 0xcb438f8d569a3b 0x2eb4231837f1b92 0x104402581071b86 0x376e38089769aaf)) (q (w 0x355c4b6896718ce 0x258466181071b86 0x10441bb886b0f0a 0x1b7424f804b074a) (w 0x118c2638ca110c6 0x13ac5464c6795de 0x25b44b3897d11be 0x319c4b08cc31aae))) (q (q (w 0x127c4358785000e 0x131c65088630dba 0x2e5a633caef08c6 0x259a5cbc5e30af2) (w 0x25f445c88df05f6 0x319c24142fb92da 0x32844328a9d0902 0x25cc63d8463098e)) (q (w 0xec41048ac498cf 0x355e17a885698f7 0x28644ea8b971449 0x27646dc8a28972f) (w 0x304c3288b489b73 0x258466188df069a 0x34fc19586d70cee 0x25f445c89770d6a)))) (q (q (q (w 0x1b74381870d12f6 0x14542898ca110c6 0x351635a8d449bc7 0x2a742408de318cd) (w 0x131c2318ca110ca 0x1c045608a0a98cf 0x143c28d8da29bc7 0x946274de981d2)) (q (w 0x940148230989f 0x23440df89f89c07 0x223646388b1111a 0x226e47389f91135) (w 0x17d62fb85f510ad 0x348a2fbc23d1135 0x1c04319489b8bca 0x27e61fa86ad0dda))) (q (q (w 0x1e2a702c37907f9 0xb944fc4e09854a 0xeac5a08dc9040a 0x21ac3c2837d06f2) (w 0x1dbc196885110fe 0x1b7424f804b0e3e 0x118c2638ca110c6 0x1bec51a4e0b95de)) (q (w 0x7b412b82de9c1b 0x8ec19989f89c1f 0x24e46e1859b1b92 0xcb40f981ed10a2) (w 0x1ec415f8107157e 0x21fc435872d0f0a 0x218c36e849f0096 0x1204241841115de)))))) (q (q (q (q (q (w 0x219454e8463098e 0x98c18e4e119942 0x384e52a858f10e6 0x37246d986ad10ad) (w 0x394231837d06f2 0xac1be8a9a9c2b 0x83421786329537 0xb1435782e70dda)) (q (w 0x26b270bc23b0666 0x16642ca85790bce 0x115c2f383e29c33 0xf347054e1b89d6) (w 0x328443186dd093e 0x2a9a705c463098e 0x13ac1f789b900be 0x1ee470589670712))) (q (q (w 0x11f4015832d0fa2 0x2a744358785000e 0x1b7424f804b10ca 0x118c2638ca110c6) (w 0x258457780c712e6 0x382e633896d15e2 0xe9c4b3823d1bb5 0x12c0038db51bd2)) (q (w 0x328443186dd093e 0x31c4b98463098e 0x6442e4db595de 0x36c40ba83450286) (w 0xa8c69f832b06c6 0x8c0748e031172 0x237c705847f1b6a 0x2bc406f89611986)))) (q (q (q (w 0x131c2318c6712da 0x219454e886b0f0a 0x92465088630dba 0xb7c131860c9b6b) (w 0x3842701c1f310de 0x384655f8e0b83e2 0xcec3768281187d 0x7b442b82c10f16)) (q (w 0x372451781df09e6 0x380c49c8bad0756 0x21ac39687850e02 0x120c208887f14aa) (w 0x1c644328a9d0902 0x1c5c3ba832d108e 0x218c36e849f0096 0x2bbc23184c71942))) (q (q (w 0x127c02580070e96 0x131c65088630dba 0x264a19dcaef08c6 0x1c0461fc98b1582) (w 0xb640f98e1d861a 0x1cb419d82c305b6 0x32844c786bf10d6 0xe1470e82de9c3f)) (q (w 0x21ac3968e1f03e2 0x2a7423184c70906 0x382a70ecca110ca 0x387415f8abf0bea) (w 0x1cb4431800708c6 0x2cea705cca110d6 0x2cee0ea813309d6 0x8c443a8701183d))))) (q (q (q (w 0xe0c59d805f145e 0x32844358785098e 0x7cc490857d108e 0x1afc650886514aa) (w 0x387619588ba9243 0x24840758701187e 0x39407687170eea 0x127c02580df1a52)) (q (w 0x131c65088630dba 0x2486577810108c6 0x30fe1e683ab145d 0x248600389211c15) (w 0x8c470fc0b91b35 0x986003825704c2 0xc7419986af0dd9 0x2da4217843104c2))) (q (q (w 0x1c38c87b71a9a 0x388e1be89289c43 0x7cc1c382d71c42 0xb5a712c2bf0d7e) (w 0x1e2c04f81ed04c2 0x2da46ea83370666 0x38541c483ef081a 0x1c6439e8d290fa2)) (w 0x17d400380e501da 0x713c463057e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,67),(5,222108194734179),(6,1805979735667294212),(10,128657491853445),(13,128657491853447),(15,128657491853459),(16,702641815212294172),(23,126033025614159698469126149),(24,7969840204543939494021),(26,972894627433619589),(39,9371959421970788565153),(40,9076843046387410083975),(43,9076770979996205637767),(44,9076798002144061571207),(66,579412159819473169523215024261),(67,6936754982421794029713),(70,539803820480350808250998997125),(73,887303695062114436),(75,389300641935207681905832873525591345864708),(76,128150748948012475185659933),(78,389327891109150983242244042177918917541894),(95,72845455265533977341075596),(96,936845489248256136),(101,10404368998033204142103),(103,129660319644891343849947155),(105,7342691439533838475398),(108,1148541613997555871),(109,116010960257179),(159,10404369016175280226331),(166,8449581680390569533588),(167,9076798003793396162695),(170,1387141674270367764),(182,703187724824897537175839735820),(199,232751467765222564116929134614),(205,4746633541599332956700443394883732),(224,1148550408748392593),(235,123709555343505),(236,534854480019712092008292262036),(237,218259904036963),(238,604186074354943536047022768328),(239,224307217989731),(240,213861857525859),(253,10773348923201055662084),(254,10773348927599370608644),(255,11544076420),(256,15302172804),(263,108203325431501441642864647),(266,10847144907794660253702),(267,10847144912193109417990),(269,11678310534),(270,15436464295),(271,15436406918),(272,126455515504774),(284,138554573168781),(286,132506252288160),(287,124836348752399673659392018),(288,37480611392548597035008028),(292,235),(294,589428548463732511108972005697780283940902),(295,119989097627488584571437060),(304,221518342828355277054510710555201892733420410266238980),(306,130870204740245898366582796),(309,130304879992992),(311,11074117764),(313,8523409192380991725769),(327,130870278536229392593764366),(328,11879637126),(332,9076843046387410583686),(333,11437553330685045162015),(346,9408965512754818834591),(347,1053944579265675409),(350,6612798422729536300421297610293289),(356,68629589608636693250689688603432738834),(358,12483715218),(366,1040449725517078678),(377,1396149423549374502),(381,45339367247440318994563100),(383,124826092160020613624643610),(385,127008023060627),(386,1148553159809392795),(387,13429788191944442740780),(388,15101264080),(400,1053946228331790493),(402,9335106447525364908189),(406,1842008532686258180),(413,95044010452833327367440366225324671171681441873543172),(415,1432213954964668446),(417,105011816611870),(418,1053947327709200543),(419,1148546560659128482),(427,2454429081982990357641964999057412),(428,123709958054048),(432,257509664014233394802250252296),(434,80273342496835),(436,125908511531209),(438,125908377215123),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(451,59488956659663841706005026728650768388),(452,11953940561512800755716),(453,11953940565911115702276),(463,954875284611965060),(464,1026932878649892996),(465,586853704731496090487578239174),(474,12027664488512367419398),(475,12027736546106405347334),(476,12027736550504854511622),(481,117661167575174),(482,126457260597382),(501,8560262142083443769477),(508,140204712829085),(510,15053020595190753755202),(511,923326993851793540),(513,89464348038150891925479432),(514,986377388634980484),(515,16175079625),(516,14631403683),(529,8892362091552025682056),(566,124836643967869845626306610),(572,1126021967331434643),(581,118761551593620),(585,1139540462594072724),(587,15385156568508619440178),(603,999917878962077846),(606,9408812373322373521543),(634,12544213862120780636180),(637,126035018123768025208995866),(641,103367843595028905834700873),(642,1013427028107010208),(682,62871706577752443885592712),(692,8302034751047320469649),(699,1085494518890438791),(701,15436906723),(714,1062977070777794724),(717,28318010464902690997973752619012672195767316824068),(722,147287522707013276751996913413756431298425727676533876182610935814),(728,1071984270166769830),(730,13208364209366676987945),(733,13134590746619634556964),(735,13208332683068834390054),(762,227056332455986),(763,77077913344474019812065296),(764,89464348029139843910115333),(765,103366662854789400720171030),(766,1139548161256030396),(767,886468435123296014099766763527),(773,13429734148748914294828),(774,13429788193594314162220),(775,13503584177088541343790),(784,1080994217999302828),(785,13208413748962578186278),(786,623994626362167588914137006252),(792,314470321470415540720478142508),(793,13503521126143398363182),(794,13503584176538181550126),(795,8560320698775009566884),(800,131957436235950),(803,11363649242107861958661),(813,13208337187768711503919),(816,13208422760010325221414),(826,7969930299079227113605),(838,139104060145843),(840,1022421581635739802),(857,8377635459945621024145679254503474),(874,6288309566936781686715703032684585),(876,16980476092),(878,3383639),(881,107598235323379625314820132),(890,140203706269886),(891,1035914782559625239),(894,138546988908657),(905,1751936540138848260),(906,1031448024021876937),(907,1769950938648330244),(908,1787965337157812228),(909,886396201694690895436865437737),(910,1751958533056086060),(911,1823994134176776196),(912,126035128849273411341033549),(913,3514711),(914,1769972931565568044),(915,2810167),(916,255044061096568090691153240086),(917,3514653),(918,3547445),(919,38386973832974677473402909),(924,3285261),(927,3514641),(928,3547409),(929,37272283756851479812272841955930672863664870400041),(931,3252501),(933,19949268407121976427069444),(935,3186971),(938,3350811),(939,139104663568468),(940,3547421),(941,3514655),(942,3547423),(946,3350817),(948,3219749),(949,3252517),(950,1148541614736162970),(952,3350821),(953,3186983),(955,3252519),(956,14905428604010761609222),(957,3350823),(960,3481897),(962,3547433),(963,14352044320389790793794),(964,14499618272979467206722),(965,1783483730447679532),(966,2515281263158786803703400460992540),(967,1819512527466643500),(968,1842030525603495980),(969,14942340130748496445506),(970,124826092304153396034289690),(971,33853833920188962826453008),(973,1139543212245352635),(974,1085493419378811013),(976,257522055762161382530610438152),(979,589428544610069734352581354115625377890313),(980,2924855),(984,3547447),(985,15053034108739421585474),(988,4464566982182338863156),(989,3350845),(993,3350847),(994,9408979022454189564092),(995,3187015),(997,3252549),(998,3285317),(999,3318085),(1001,3187055),(1003,3252551),(1007,3481929),(1008,3514697),(1009,1878068121400131634),(1010,1945622115810689074),(1011,14610298737421724516418),(1012,1927607717301207090),(1013,14757962780698666025018),(1014,15053110685878018850874),(1018,89464348029142593159110694),(1020,3514709),(1022,28413151358217949831938068),(1025,89464680070535919931039782),(1028,3219821),(1029,80273342496875),(1035,120897230973367289347948574),(1036,80273342496808),(1039,3514721),(1040,1026900988382969956),(1042,900800198816596040),(1043,954843394345042004),(1044,1134987379439861884),(1045,1143994578694602878),(1047,102762273731957281459183645),(1048,3481957),(1051,272378244514577812723161440294),(1053,3481959),(1057,1080944183911415920),(1060,963850593599782998),(1063,80273342496822),(1065,3481969),(1066,7261949420530040947505289327067143),(1067,1860053722890649650),(1068,1035908187637710950),(1069,1008886589873487968),(1070,80273342496820),(1071,657604719426961424),(1072,9335137989218249908424),(1078,860282095217352758),(1079,881506399244266231986032812052),(1080,107598382910851808959569961),(1081,126034354072493372836585513),(1082,4464598511229095051300),(1084,3416445),(1085,1026930674324283433),(1087,3383679),(1088,51177427936563469212387987540404125700),(1094,77074776889039544104747024),(1095,9408924972109419585698),(1098,88514310144016),(1099,1693419987123503145),(1100,14631403640),(1101,9408924972109151125670),(1107,119860458815504),(1111,1144011620587798544),(1113,77077913299467169254400120),(1118,9076798003793396162710),(1119,31133566403654604560826376),(1127,119989023840511190087385094),(1132,139104395829405),(1136,1148540514956050552),(1137,8781695141207319584934),(1138,711649014467035166),(1145,3791262811984881323492703803630424007685226500),(1150,574473094970082794893888102536),(1152,1035953266741813289),(1154,123314344747336099095494722),(1156,16979435581),(1157,1544768760739938326),(1159,8892402627798036652237),(1160,107598235332395619655786537),(1162,1053962173263945893),(1164,126457259958377),(1166,36573806527533662142373929),(1168,344403142437536808372669417888462703861801),(1170,126039851215756279643807785),(1172,626434233611084421424768000041),(1173,72544293960492768682025108),(1175,4549814822133559017529304168655800386340798468),(1176,76473413554704755757129876),(1178,257522056942897136030431387656),(1180,247610980104290664207699984388),(1182,139101979844796),(1186,9003074085041039106244),(1187,9408893443614701092999),(1195,7221379649562506723196548432937037),(1201,9003056068993060733060),(1202,1139548161054711981),(1210,37272083048780572380000269678155399866738029379588),(1215,1044961021792911492),(1216,9335178535360402325708),(1224,15237452008780970213426),(1229,72845344589573134576918664),(1230,9335133490566424862868),(1232,11437553330685045284895),(1234,963886881912594521),(1236,124825059259460919339827222),(1237,31058091870267404045425355146334599523536998932486),(1238,1035937871297044532),(1239,228706539602008),(1240,122407650373614628820762655),(1241,140204713058533),(1242,8412670170691841892436),(1243,1139529467276443844),(1244,465562774519061333251769410379472890945621),(1246,80273342496888),(1248,1080990362527146085),(1250,5132068673496845808522334888960210),(1257,1148557009375518942),(1267,105181121531399714988720156),(1276,7748786679091554344558235304312878),(1284,37272083048780572420597276233285205777193980411910),(1291,102762421323925919114084429),(1297,32704555890997843541900107150508521062232009785348),(1303,6004321182859828938078344638955526),(1305,117571947095157761389420610),(1307,89464347894028006462652423),(1309,1148557008704356511),(1316,954873080286290009),(1317,103366958043230825345597513),(1318,103366958043227526810714191),(1319,1008923978503233625),(1320,12617996333166656921622),(1321,6383316631413488566420),(1322,3416421),(1323,2810185),(1324,3383607),(1325,9076843046387410583591),(1326,9298185943824139755625),(1327,65892360838755939798630540),(1328,12617996333166656643094),(1329,1396149973036736534),(1330,11437373172956055117855),(1331,140204713017557),(1332,257522057164172478927826354196),(1333,1148536666665402527),(1334,83021986971678),(1335,886458763716739078921877053478),(1336,972894630990553221),(1337,1067421288924741684),(1338,8744711522236567945300),(1339,139104798802156),(1340,13208364209916567396422),(1341,119305065365576),(1342,119305065463880),(1343,119302649348148),(1344,140204713083068),(1345,2555860942180513008015369606545454),(1346,10805313566),(1347,1148505326489878670),(1348,119303454752808),(1349,1085491219550249120),(1350,140202833805471),(1351,119303454752840),(1352,119303454769224),(1353,64987179143083960426365063),(1354,76171551115762207072157726),(1355,2548021),(1356,2287643992259098345492),(1357,221502997038869363188993178239546867693645252847009798),(1358,3416405),(1359,103064505213886385210654752),(1360,76473561187228334476247236),(1361,74357498236005668642955430),(1362,8523368657784919367830),(1363,221502997016559089918075834167429225614762821153767428),(1364,1139528917520589001),(1365,1144033610820223048),(1366,977367987001032734),(1367,1148557009576886460),(1368,8412724170455587283040),(1369,7010478906672380297358),(1370,954868135906754644),(1371,972894631259349140),(1372,113944653095951862283403284),(1373,108202919607636519910301769),(1374,977366887489404956),(1375,1387138925356941332),(1376,139104396026044),(1377,139104663273524),(1378,262470492037476332793191841836),(1379,9408979020804787773602),(1380,7933005284632488460420),(1381,9408924974860010389679),(1382,139104999874748),(1383,1148557009710727279),(1384,9076901584935490994326),(1385,3088693),(1386,1148541610709139598),(1387,26296424243129542303277076),(1388,1148548761964232863),(1389,88521222455326),(1390,8560262140434176327816),(1391,3416373),(1392,16980271292),(1393,139104395829436),(1394,1535760461839351828),(1395,1535756613347213332),(1396,217903139613466041255649902612),(1397,119305065381960),(1398,2109620692289638961272484285153300),(1399,4464580491881843695638),(1400,10805313588),(1401,117658549485654),(1402,88521222914078),(1403,16980082797),(1404,8302007697010540576904),(1405,8302007728899599098006),(1406,3383655),(1407,2941285),(1408,13171443699621292458022),(1409,1139532766213980314),(1410,140204712829116),(1411,1148541614534819999),(1412,1391646373409366038),(1413,103367622126017478889357334),(1414,7933005263191206428817),(1415,1144037465621446811),(1416,1139529467276435661),(1417,1139540463466348708),(1418,1387154318989631508),(1419,1148557009711120606),(1420,262468981064678267941168398340),(1421,139105000153276),(1422,5111771407403575510474127448834244),(1423,1387141674270367780),(1424,2150183033198643116711202311913476),(1425,103367843486943064869191750),(1426,139654890127481),(1427,1139531116677685405),(1428,1396149973036736550),(1429,107598124629397786098835497),(1430,12617996333166656921670),(1431,1085498367650955437),(1432,1148555905367113890),(1433,1544764912113598486),(1434,102762421323925919114084425),(1435,67102393593621030745907350),(1436,1026930671908069428),(1437,564568665526176557875289694262),(1438,1144039664711049316),(1439,1148538315596882077),(1440,6004316231099598000573751083728900),(1441,6936696433976766767237),(1442,1139514620177006620),(1443,217903744076384856869003640854),(1444,1148557009711120574),(1445,1396146124611698710),(1446,89464237222577360865640456),(1447,1031443076219043973),(1448,13909268418326325411862),(1449,8080520668986331078804),(1450,1098995421160833093),(1451,299612925305010652931699294244),(1452,9002984003701568995476),(1453,13134568226422339821604),(1454,125358956970084),(1455,1085498367650930864),(1456,1022571721747150195846537592854),(1457,102763306749625409193877524),(1458,11732696745459447185438),(1459,631419243840446821342454792354),(1460,252563344724350999821138575364),(1461,1148555360443572383),(1462,89767428043307229095829545),(1463,13208337187767704928294),(1464,1013428677173125280),(1465,1139548161053663293),(1466,102767106774400993130348564),(1467,1085491219751608480),(1468,1013430327178879136),(1469,75564874335441879278280861),(1470,7969930299079226622021),(1471,6936818032816711508116),(1472,267426484283635801780595769380),(1473,1035937873579024425),(1474,1139548160853319868),(1475,8855401035659521876039),(1476,1135023662853726292),(1477,1135017065783959624),(1478,139646366318689),(1479,139654889152566),(1480,8892375604549595537584),(1481,139646366318705),(1482,9408911461310067622054),(1483,631421962890379130255658745928),(1484,8781690634858913120422),(1485,9335065929974206136480),(1486,8892402626148500578480),(1487,9408911461862038323366),(1488,9408852906269715513494),(1489,628941852198629024707126280264),(1490,8892371100950437871782),(1491,812120101089506725772176728081),(1492,1080989263015518249),(1493,9335133490562666307732),(1494,247610980067397176060280905734),(1495,1139534415213011140),(1496,1080950779504418839),(1497,13208364209916567396390),(1498,8892402629995650343087),(1499,117658348609669),(1500,8412422444125034258532),(1501,2150190453584585897409895756611588),(1502,812120101642945084477399400456),(1503,77078097884015242771832994),(1504,9298239956233342033961),(1505,8855391997672062066729),(1506,1148557009710989502),(1507,12617996332616766791702),(1508,102763306898245296610058260),(1509,138549404885113),(1510,131949784932404),(1511,123709554950239),(1512,1139539361270186146),(1513,138546988916788),(1514,102763306749625409194074141),(1515,76776124724056059007672417),(1516,103366958029716727928602697),(1517,631423777865780787002555490461),(1518,1148555360443547711),(1519,1080973869852729385),(1520,1134993975838171159),(1521,9261373529272213880982),(1522,631423777607526361175199858847),(1523,9298185943824139460677),(1524,1144052852273913953),(1525,1144032512986611838),(1526,1026909232437641232),(1527,1396149973036482579),(1528,36573843362453022361042952),(1529,125351909728297),(1530,1148557008100319422),(1531,140204712845471),(1532,108202698242201285109932073),(1533,1004420928095117432),(1534,11437229051169969717255),(1535,139652608131198),(1536,1148521270884958367),(1537,1143983582705688677),(1538,38085074311364760144543774),(1539,1098997070630109205),(1540,1144046255204147297),(1541,9408965508355497582782),(1542,139105000104165),(1543,9408979022454189424813),(1544,118479379334138030998536222),(1545,1148521270884950173),(1546,2555846082366163931527589801771038),(1547,99139259480963673854910472),(1548,107598382910851807147368453),(1549,1396185707433091110),(1550,8523395679932775022793),(1551,13429788193594314162225),(1552,25390246441303524251942918),(1553,9076798001594171465878),(1554,1603340298196131876),(1555,1396146124343336982),(1556,11437229051170506792998),(1557,103366958002694580072947734),(1558,13208337187768711176199),(1559,13208337187768912715823),(1560,1616822506151526422),(1561,9298163434072474353694),(1562,1396220891536703526),(1563,11732696752056516853790),(1564,13134568226422474448964),(1565,13134550210374026240036),(1566,307042983687456031321362907180),(1567,402943173672822258811090086770538495377414),(1568,1148550411634589886),(1569,8781695141208057897161),(1570,9408924972110828986569),(1571,13135104156977221902372),(1572,107599010100150315084259364),(1573,108312969494662),(1574,881451090740431394915691765796),(1575,10920940888539839766533),(1576,9408839397120100843670),(1577,1040449725718405270),(1578,999917878962077855),(1579,1603340298196131908),(1580,197370458210392),(1581,579421832775745762476176982148),(1582,72846304040972138493558980),(1583,119861130395734),(1584,8892371098750475092164),(1585,9076798001594171441302),(1586,8376937252090876889603288491859989),(1587,299612925046751752641841537044),(1588,77078097884013042943230114),(1589,31133566412661804285370376),(1590,126035128849273411609174061),(1591,812120101569158100485777981445),(1592,139105066909816),(1593,13208332683068297371689),(1594,1396163716931960851),(1595,72846304000439192561197192),(1596,1085487370991116408),(1597,144296839210555928168030771995941166981159),(1598,13503584176538181550119),(1599,9261373541367982907558),(1600,2941239),(1601,1085496165540438178),(1602,9076798001593969721415),(1603,131956026736752),(1604,574473094970082794893887996036),(1605,574473094970082798742581878982),(1606,9408965512754752176350),(1607,69823657410009289765077124),(1608,7564011834922329342097),(1609,9408965512754818957487),(1610,1148557009375371469),(1611,107599010100150317097787465),(1612,19949194611137382822494212),(1613,1067478469435760772),(1614,11437445226701466550279),(1615,13208337187768711651407),(1616,1693419987324821589),(1617,119860794794104),(1618,1148538315999994054),(1619,77078097884011393944461510),(1620,981886983952621719),(1621,131949784932392),(1622,6937351638406536460087555696959510),(1623,119860996178004),(1624,15827720793143261036564),(1625,9408924973760431661218),(1626,138546988916776),(1627,812120101569158107083049582600),(1628,126457260597385),(1629,138546586066984),(1630,1080989263015518248),(1631,57430433512784046031290513),(1632,7785431311700773118084),(1633,103367622112502831582208031),(1634,6937396204549960823247527316365320),(1635,8389402664),(1636,10773348927599706152964),(1637,1130537661184376980),(1638,1022569908321500267456127115302),(1639,1080930438069428264),(1640,9003074085041173471396),(1641,9076770979996407218326),(1642,140204713083037),(1643,1098997070764351684),(1644,113944726882929256767471638),(1645,124523196739434889154707464),(1646,8892393620598513279152),(1647,5801001907481576369783034735730710),(1648,102762421346446116274118676),(1649,8892344075504450085024),(1650,8892344075504382976160),(1651,1144031963700273247),(1652,42041724001885539835292774635983650992),(1653,3088695),(1654,1098997070630109317),(1655,15101313240),(1656,1396198901304148006),(1657,1139548161054703789),(1658,299610809094503501972048855069),(1659,1148550411030347951),(1660,954849442665644116),(1661,77077212210581484134981782),(1662,123709957996701),(1663,140204712960173),(1664,1396220891536703510),(1665,123709555318985),(1666,8892407134143825543328),(1667,38387195256937462955900969),(1668,1085491220153893009),(1669,9408911461862038323398),(1670,1139548161054449861),(1671,1148555360108077278),(1672,1693419986250965033),(1673,140202162692255),(1674,2924853),(1675,71939646596776409286623366),(1676,138554572218465),(1677,217903139613466045104142041108),(1678,8301940144115641647249),(1679,9335137994715271078064),(1680,36875853429412795251048468),(1681,9408924972660920205478),(1682,2576128490155799620174094440783916),(1683,13221855397),(1684,15089819494550180372486),(1685,8634089656273023344775),(1686,1080990362527146057),(1687,846844682090604492249562013718),(1688,8523368657784919343254),(1689,138546519089249),(1690,1080994217999245484),(1691,2576128491667288936085707345477676),(1692,76473782561669114834043042),(1693,123709018079327),(1694,119311306784854),(1695,16980476061),(1696,131957436235919),(1697,139105000128669),(1698,140204712960157),(1699,76473561187228334476247204),(1700,113944505517494023846510599),(1701,1013430327178428571),(1702,12027736547755672788998),(1703,1139529467276443805),(1704,139102651064477),(1705,232759024658503399257558917151),(1706,11363757328498918924308),(1707,15237452002731642806322),(1708,1144052852139696225),(1709,139654889152609),(1710,107598235323386772274618404),(1711,648584323548848157),(1712,1144037459044016224),(1713,1080987064260829280),(1714,140203706007647),(1715,12618577297518587691030),(1716,1080987064395047008),(1717,8560329705974398500998),(1718,1697887299444195350),(1719,1135030259923492960),(1720,140202833805527),(1721,131949784924257),(1722,1031442526463664276),(1723,1148557009174192318),(1724,1148557009375518910),(1725,140200484135007),(1726,631425893670518145924761886882),(1727,963880279541031001),(1728,215421516141055859897210675204),(1729,5172638443557390542735124527972524),(1730,1148555359906750654),(1731,1085491220154261664),(1732,59489240657964740403864085509127462950),(1733,9408852910117939150934),(1734,1148535559166804040),(1735,1032535084037082625523725967380),(1736,8634089656273022886021),(1737,9335178535360402129069),(1738,86321663099000),(1739,70125667490465569496432773),(1740,60487094653075555714904357878188310569),(1741,21763099804354644795244548),(1742,247607956756593339174915981316),(1743,123159933714528),(1744,9335137999664684048585),(1745,262470492037476332790507159556),(1746,113945317250806005604073494),(1747,76473450466229846036521136),(1748,11363649242107862130708),(1749,103367622112502831381028934),(1750,1148557009174233278),(1751,15101255888),(1752,1067448230181314708),(1753,2028486098790218399601680219283477),(1754,42039411532330553363296994818076868649),(1755,119687567288493311217205314),(1756,5172638443557205922136258994028616),(1757,17614096571487847391846150224063021060),(1758,3791296845040390002765814717956572204096831517),(1759,117111478845588),(1760,14295834757),(1761,27038940069584979865303311522569000223425096204294),(1762,9003074085041039229100),(1763,9076870067985174806567),(1764,144294679154210597108698960016868626284550),(1765,103366625961301253300871187),(1766,74357830308926942525276326),(1767,89464348029142593159110664),(1768,9076870068535266394247),(1769,2150187984958800258232302042628102),(1770,11437445230550093045801),(1771,1008926176989618289),(1772,13134550210374361653293),(1773,131949919150132),(1774,212949263467218831024366600196),(1775,881444743842984925567394422825),(1776,89464347812967061796225029),(1777,76473007708320733422624864),(1778,255044061096568090691153240095),(1779,4990042280206309504225031604060308),(1780,2150165700526935801809428260470790),(1781,1387199398966370324),(1782,10921215642752396894216),(1783,11474329710398611537961),(1784,11363649245956354228265),(1785,126457260597391),(1786,1387212592636117012),(1787,1387141674538803236),(1788,102763306808175503287689289),(1789,3991977687542609296293890848450006720660520964),(1790,107598235323386772274356229),(1791,1010197459362780703868869771330),(1792,17613609726801645310645872814238875652),(1793,495510283129988032467235239601061212004372),(1794,1010191111911886874112713859138),(1795,505136361888357663348114980996),(1796,119687567112827634096349201),(1797,42039411532330553289478492224187867156),(1798,138546988916843),(1799,11363433067126389547028),(1800,28135322780654267840272144803920242700582736175124),(1801,567643495045235174142753000943037985357852),(1802,37726427255218218923819748748294928732881879736326),(1803,63478060928205881326734536648646123561),(1804,4949504701725015985580203731116084),(1805,8892362091551220351172),(1806,139100904931356),(1807,3033010249321970167507165673436066461463396356),(1808,86400754954270022447250802704010691813079223092800932237992786196857626869764),(1809,626434233611084428022173311017),(1810,47499803083233769974941747792449960795898692523957498862559744544613937478206041312247812),(1811,11402729789550080222226711582726339132826497685977203781028743831500267526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166a70bc7011c2d 0xd8a714c2bf03da 0x188445183450576 0x1b5c34a892311de) (w 0x215c034840b0d4a 0x27e40ef8e210a3e 0x8c411582e5041a 0x1b64129823304ae)) (q (w 0x38a416b830d063a 0x3894713847f1c2e 0x330c15f81af0bea 0x21443b187b71242) (w 0x34a438c87d91026 0x382c07580ed01ca 0x1e143d8800703aa 0x2a7443587410e5a))) (q (q (w 0x12c43f8afd10ca 0x328443186dd093e 0x1afc5778463098e 0xcea451c2491b6a) (w 0x7cc1c282db0586 0x118c241886b0e5a 0x131c6508865153a 0x27e61868de29243)) (q (w 0x7c419d82c305b2 0x280c650886b0e5a 0xcee35f8a071242 0x280c19d89f905bd) (w 0x1afc435872d1242 0x1c7088ca1140e 0x281c650886b0e5a 0x24860f98e288677)))) (q (q (q (w 0x4cc71083c709d9 0x8c4115805f041a 0x248416b831d04ae 0x330c15f8e17035e) (w 0x71c3b187b71312 0x231c38c87d910a2 0x3ac07680e51a52 0x228c503833b01be)) (q (w 0x125423d86bf1b6a 0x1e143d88101000e 0x21fc43587410e5a 0x218c36e849f0096) (w 0x2bbc23184c71942 0x265a451cbd30677 0x143c18e49f98df6 0x378e35687e69b6b))) (q (q (w 0x3284435872d1c21 0x20a4050805c9c17 0x5d40bc81430106 0x8347108069115a) (w 0x8c4115805f0406 0x7540d7831d04ae 0x1bec50788f911aa 0x385c49082d7061a)) (q (w 0x1f6442887630f6e 0x3ac0768d290e32 0xafc0838e0b01be 0x228c70689f91986) (w 0x127c1d2804b0676 0x1cb43a086dd10fe 0x218c08087b10f0a 0x118c6508aef10d6))))) (q (q (q (q (w 0x28ba041c007098e 0x8b43c58c7b0eee 0x29345258b208677 0x24143dd831c8eef) (w 0x20e38180829147 0xa9c11782870c99 0x18e42bc8d0a850f 0xa1c38849f98bc2)) (q (w 0x215c18382c10f1e 0xf2400584f30a1a 0x2eb449c83ab1b92 0x218c23181f303da) (w 0x219c429886b0f0a 0x211c38f84111942 0x64263dc32d1116 0xa14141816302ba))) (q (q (w 0x192c401878f063a 0x24e44378e031bb2 0x30fc33882c10d9a 0x1dd463d82db05be) (w 0x1c5c38f88470f6e 0x1c3a5832d0e32 0x21ac396875d0f0a 0x1204241841114aa)) (q (w 0x127c0258865153a 0x131c65088630dba 0x266263dcaef08c6 0x262c34a86d70d6a) (w 0xc343668d0b932e 0xb0c16d82d903e6 0xcec3da8db49c17 0x1b34707827b0e3a)))) (q (q (q (w 0xb7c11682310582 0x31ec0f8802705b6 0x382c0258411000e 0x120c43186dd093e) (w 0x131c4328a9d0902 0x21ac3c2872d08c6 0x31ee4c78aef1942 0x1e1c3e683a70711)) (q (w 0x104428f880d1022 0xeac3c9800a8f9b 0xec40f04811874e 0x20441c48b210f92) (w 0x10443e686c910ae 0x20443c986b29b6b 0x31ec63346b3874e 0x13ac2b84c7b8106))) (q (q (w 0x22a44ea8a0b08b2 0x382e0e4823c9153 0x28a4691c5e11a45 0x18d4114864c9c1b) (w 0x105c207823b07ae 0x13cc388851f0fda 0xeac6d988570d86 0x204c0758463074e)) (q (w 0xb4c23e888b10a2 0x215c1d8800a9c23 0x118c28c86c312ea 0x2ee65dc88c89c2f) (w 0x1a5435a8e1d0dad 0x2ee44cc8e21932e 0x384470b8e258e22 0x3ac06f84c705a6)))))) (q (q (q (q (q (w 0x1f844328a9d10c6 0x3284433885310d2 0x222c07680e50e3e 0x1e2a714c0071a52) (w 0xc1a715c2ab054e 0x8cc3268e2d882e 0x38ac115821718fa 0x14343f34e2f8e22)) (q (w 0x355c16b4e318a32 0xf3c7188e2f0582 0xe9c1d58db3145e 0x2144423871908c6) (w 0x1c5c3ba8d291116 0x38221e7c0e501da 0x348c4c94e098552 0x38241158203131a))) (q (q (w 0xec45178d9b1316 0x389428c870712ea 0x3ac26384630582 0x1c641d28865153a) (w 0x1c5c3ba8d291116 0xf3c4cc80e501da 0x1cb443388531c52 0x3284431886b0f0a)) (q (w 0x2a024bac0df000e 0x2ee44cb8d238d2a 0xb5c70b830d0e22 0x38a41e7899912ea) (w 0x218c07580df098e 0x2a74435872d0f0a 0x3284433885310ca 0x222c07680e50e3e)))) (q (q (q (w 0x265a1e7c0071a52 0x1804367830d0db2 0xf3c0f9858f10e6 0x219452a847d131e) (w 0x232a1e7c04b1942 0x16640f48579064a 0x92434a8611170a 0x18442f3859492eb)) (q (w 0xc1c143878a9c4b 0x215c35486b10e22 0xf246d983790fce 0x7b423183a7079a) (w 0x2cec5014e2985a6 0xe9470d89889c5f 0xddc43186dd093e 0x118c4328a9d08fe))) (q (q (w 0x38bc4c18993098e 0x169c140822f00be 0x1aac334878b1776 0x1e1408087110da2) (w 0x1c6457e887910d6 0xfbc5b48413131e 0x219454e847f1272 0x127c0038aef0096)) (q (w 0x131c65088630dba 0x18b4326428188c6 0x2ee2717ce2b0f16 0x266414087071c42) (w 0x37c0f682d51c52 0x219c429886b0f0a 0x211c07680e50e32 0x1c0258d291116))))) (q (q (q (q (w 0x1b7424f83cf08fe 0x219454e8aef10c6 0x263c26384631942 0xc445dd4e3381d6) (w 0xfbc5b4898f0502 0x219454e847f1272 0x127c0038aef0096 0x131c65088630dba)) (q (w 0x99271ac71108c6 0x104c1158e35062e 0x1dd461f8939082a 0x12c43587850e2e) (w 0x2bbc43186dd093e 0x219454e847f000e 0x1c4426384631942 0x8b47048d9a84cb))) (q (q (w 0x1c641408e350622 0x1c5c3ba8c3f131e 0x219454e847f000e 0x1b7424f8aef0096) (w 0x1e1423184c710c6 0x9943888ca110d6 0xcf40d9809c8503 0x8d411982a90282)) (q (w 0x1d2c3ae82650502 0x1d8c3a8873d0f7e 0x24e41f883ef0e32 0x1e1438b8775187e) (w 0x1b7424f804b10d6 0x2a7423f8aef10c6 0x131c2318ca110ca 0x1c1c710409d800e)))) (q (q (q (w 0x38cc4cc898b013a 0x12c694888b01be 0xf3c00380e501da 0x2bbc43186dd093e) (w 0x3ac26384631942 0x17c59d8988813b 0x15f443587850462 0x11fc04e826583e6)) (q (w 0x4044328a9d079e 0x218c36e849f01be 0x2bbc23184c71942 0x8b2140c08318f6) (w 0x1e2c704827b1b36 0x37da154c0070e32 0x31b41548b3b8622 0x39407687110502))) (q (q (w 0x222c435872d0f0a 0x263c003804b1a52 0x11fc04e837d03e6 0x218c36e849f079e) (w 0x2a740418c7b15de 0x131c2318ca110ca 0x2a74132847e8503 0x131c2318ca110ca)) (q (w 0x31ec06f8aef0202 0x31b66cd8a2e84cb 0x99432582ad0b76 0x2740f9837d0502) (w 0x1c5c3ba83cf08fe 0x295436e849f0096 0x21944318785153a 0x3946508aef10d6))))))) (q (q (q (q (q (q (w 0x1c263846301da 0x2a6a04ecc7b0106 0x1b42132c3ab079a 0x2582140c6ab0626) (w 0x31844b8409d813a 0xddc4b689771672 0xf3e1f789e68627 0xa0e14182850321)) (q (w 0x8ac13f827d0321 0x9fe3ae87850506 0x8aa141ce1f045d 0x279e0038bbb0552) (w 0x21cc5b486cf079d 0x295423e88711222 0x34a440980ed01d6 0xa0e00382829537))) (q (q (w 0xa2c14681a50321 0x2eec1178bb31b36 0x1e2c1fa813b16d2 0x215a0d2c0070e32) (w 0x1dec10b4bb38d62 0x1dee1d383ab07fa 0x10446e4800b1321 0x2afc240848303e6)) (q (w 0x118c15f85f5098e 0x8941eb49918756 0x8143c54c619652 0x104449c4c7b8456) (w 0x23ca6fbc4810906 0x2da4479c3ef079e 0x38460f98e109c3f 0x13cc710c2f50fd9)))) (q (q (q (w 0xbcc34d8a5a9c67 0x384c2f78a471452 0x15cc6d9857d1252 0x384416b8e3310ae) (w 0x11f471887110c86 0x1ec44328007098e 0x21a43f0886b0e5a 0x17d41d2886710a6)) (q (w 0x118c6508863057e 0xe9c1e387b71116 0x1e2a494c0eb0756 0x215c102825705ea) (w 0x2c116823105ae 0x11fc59a83cd1c52 0x131c1d589911252 0x2a74435872d0f0a))) (q (q (w 0x17d4433885310ca 0x118c6508863057e 0x222c423871f0e32 0x37da494c007065a) (w 0x2ab252dcabf03e6 0x754099856d0a8a 0x283c5e88d22955b 0x38461248aad123e)) (q (w 0x284455581d50265 0x9e421b8e109557 0x384600380051c5e 0x2ab45078d45118d) (w 0x215c2d0864d086e 0x17c5558e1105f2 0x7cc15f85f50806 0x27622d0cdd503da))))) (q (q (q (q (w 0xd8c2758abd0656 0x23e2556c1d50266 0x4c42b58545168a 0x2af60ea8aad06c6) (w 0x231c0de832b06c5 0x235a5a2c8ed141e 0x2af41b18a470656 0x16841518b4503aa)) (q (w 0x2da46ea832f1c5a 0x385c38883cf1772 0x219c42987850f62 0x1c6443182bf0bea) (w 0x222c42388130e3e 0x296c07580df065a 0x1cb44328a9d1252 0x131c0038ca110d6))) (q (q (w 0x16860f681f308c6 0x15ac47d853f17fd 0x7545568131157a 0x27c14182a3168a) (w 0x4043888e2f0476 0x1cf4196888b0bea 0x1c38c8763035e 0xa2c0024aad865e)) (q (w 0x1b4433486ab0b4e 0x2da41068dd5155a 0x102c2068413082a 0x168423f893907de) (w 0x4040f981ed05aa 0x1d043c287b1021a 0x219c4298afd10f2 0x37c43182bf0bea)))) (q (q (q (w 0x2a744948a5b01d6 0x3284435872d10ca 0x131c0038107021e 0x38ac11545a188c6) (w 0x83470f4aad85e6 0x204c38c8711155a 0x2a556c32d1116 0xc4418b885713ce)) (q (w 0xafc2fa8aad0d8a 0x22c2362c0070e3e 0x235a556c8f91262 0x2ab41a68a471262) (w 0x19341518a8506c6 0x190c17a88570afe 0x15f41868711063a 0xc441548c7a957b))) (q (q (w 0x10bc2188261157a 0xe1c23f8b691a9a 0x168416b86c51536 0x296c06f80eb035e) (w 0x222c3b187b71252 0x131c19687190fb2 0x43c0868107000e 0x1d0439687850f62)) (q (w 0x2bf44328a9d10d6 0xafc2fa886710a6 0x16862318ca110c6 0x1b1607681f1157d) (w 0x1fb420782f918c1 0x204c23e84f30a3e 0x9f411744f381d6 0x1ac400282051652)))))) (q (q (q (q (q (w 0x11fc1e6837907fa 0xafc23181ed09e6 0xf3411844f3874e 0x38cc18e847f04ae) (w 0x118c27982d705ea 0x11fa279c0eb057e 0x13cc71886a91c0a 0xafc2fa8db310ae)) (q (w 0x13ce1d387b708c6 0x23ce196881311e5 0xaa2144c289013d 0x1e2a494c25705e6) (w 0x1b142d04a5b84fa 0x1686650886b0e5a 0x383434a86111c31 0x19343884a9b874a))) (q (q (w 0x37a423f83c9168b 0x8cc11b825f0c6a 0x131c23181fd1992 0x219c4298865153a) (w 0xcb444588511942 0x41c38f83a70ede 0x37a25dcc3ab021e 0xf34171847f0bea)) (q (w 0xff2630c2310456 0xb141bc88570d62 0x25cc6f4878b08fe 0x222c38c8711054e) (w 0xeac38f800b065a 0xd5c1d38bb918c2 0x127c04185a118ce 0x1e144328a9d0dba)))) (q (q (q (w 0x218c083810f10d6 0x1c04e8aef1942 0x1c4263dc463098e 0x2ee46308c7b0556) (w 0x219454e886b0f0a 0x20c2d08c6706ae 0x1c087832d1116 0x127c1d38aef020e)) (q (w 0x27465088630dba 0x36f2155c463098e 0xb8c2fa88570d52 0x147423f83cd1682) (w 0x21ac3c2800b0556 0x319c1ab8865153a 0x1c7c3b780830b42 0x2bbc0878007020e))) (q (q (w 0x218c36e849f0756 0x118c263809d1942 0x2cd462b8de88557 0x1c1d382ab06fa) (w 0x295454e810f020e 0x1684633835710ca 0x328443186dd093e 0x20c5778463098e)) (q (w 0xc1c5a242ab813a 0x2da46a683ef085e 0x1f640fe822b041a 0x1dbc196888b108e) (w 0xc1e08781070e3e 0x26e44b684eb1359 0x24e420682830346 0x1674106805f08fe))))) (q (q (q (q (w 0x2da4553809f1bd2 0x21ac3a08785021a 0x1b7424f8865153a 0x118c2638ca110c6) (w 0x41c38c873d06ae 0x1cf60038aef021e 0x1cf4213842f0c99 0x222c12f825d0e22)) (q (w 0x8cc083810f065a 0x1b7424f8307046e 0x1e14433885308c6 0x2bbc650886310d6) (w 0x215a11bc4c7000e 0x2da400583f50fda 0x8dc115820d05c6 0x21ac3c28307046a))) (q (q (w 0x1b7424f886710a6 0x118c2638ca110c6 0x1c083871f065a 0x1c4211bcaef021e) (w 0x1a6c5b54307855a 0x25b446f89710e7b 0x215c352897d1373 0x2d0410682e30016)) (q (w 0x43411b83071b36 0x1684633886b0f0a 0x328443186dd093e 0x222c0418463098e) (w 0x41c38f876f065a 0x274577810f000e 0x183c33042378556 0x7f412d82330da2)))) (q (q (q (w 0x8346cd8e090456 0x104c5b48aa70502 0x11fc49c83ef07e6 0x1e1411b87070a3a) (w 0x219443c8a9d10d6 0x1684633835715fa 0x328443186dd093e 0x1c640418463098e)) (q (w 0x1c7c3b7832d10a2 0x2bbc0878007020e 0x2eca11bc2ab013a 0x1c44316878b058a) (w 0x17cc4ab81ef07fa 0x8342da857516ae 0x222c38c8afd16d2 0x1e2a330c007065a))) (q (q (w 0xb1417082e3051e 0x276468e88ac85c3 0x2daa4abc10117c2 0x1b4c4be88df0cee) (w 0x215c352896d12ae 0x118c6cd82310b02 0x1e144318aef000e 0x180406f8ca110d6)) (q (w 0x59c0b080b88b03 0x127c2d087b882c3 0x20c57788630dba 0x32844328a9d08fe) (w 0x5842638463013a 0x193430282e10b02 0x109c21784310e22 0x1d04086866107ee)))))))) (q (q (q (q (q (q (q (w 0x219452a8a9d10d6 0x319c1ab886710a6 0x218c36e849f0b42 0x20c23184c71942) (w 0x43c196888b0e32 0x2745778107000e 0x16d20b0c2370556 0xcb44288b690c1e)) (q (w 0xb9c17c885682cf 0x25c435a873c85c3 0x25b44ab897d11be 0xc1c38886490b6a) (w 0x37c57e810d02c2 0x1b7424f85a118ce 0x118c2638ca110c6 0x43c196888b0106))) (q (q (w 0x2745778107000e 0x1b420b0c2370556 0x2d5c354858718ca 0x2bf45b4820d1446) (w 0xc4a183c6dd093e 0x1ec418383138762 0x127c1d2887910d6 0x43c08388630dba)) (q (w 0x1c842be800715de 0x2a741ab851d08fe 0x131c2318ca110ca 0x2da46178166860f) (w 0x2a142fb88a887ef 0xc1c18983f68b03 0x584383851d08fe 0x2a7415582370afa)))) (q (q (q (w 0xd5c1d28afd10ca 0x1b7424f85a118ce 0x118c2638ca110c6 0x2bbc08781070106) (w 0x5aa0b0c007013a 0xb1417982e705ee 0x8346cd80b31c12 0xfbc20a8b69154e)) (q (w 0x1c38c847d1272 0x25f406c88de846f 0x1684086896d150a 0x2bbc43186dd093e) (w 0x118c04e8ca10106 0x1f841eb8437098e 0x584012802b10d2 0x1b7424f85a118ce))) (q (q (w 0x218c5778083098e 0xbec231809d1942 0x584074810d0202 0x1b7424f85a118ce) (w 0x32840418aef10c6 0x2762638463013a 0x1aca06cc31f05fd 0x37243bd82c30476)) (q (w 0x1c4c7837908c6 0x41c2fa8dc882c3 0x1c2318161057e 0x264a0b0c3790096) (w 0xaae4c5899712ea 0x1ac43c58279040a 0x1c3438c88570d4a 0x12040638db305a6))))) (q (q (q (q (w 0x7b40b083fb0a12 0xf34117823103d6 0x1e14003837706fe 0x219454e882f10d6) (w 0x2bbc263849f0096 0x328443186dd1496 0x351451a416188c6 0xbde51c88cd142a)) (q (w 0x11fc2418d29120a 0x2a74417800702c2 0xe9c577804b10ca 0x328443186dd093e) (w 0xb620b0c463098e 0x372416186b31aae 0x263a17dc4631022 0x120a183c5f5057e))) (q (q (w 0x14444828d2905f6 0xc4e1d384630a12 0xabc35282790555 0x7b416981a910ae) (w 0x1dd4517874b03d6 0x1c06387170f32 0x6b43588e088557 0xaac15f810d10ae)) (q (w 0x1c642b287610e1a 0xf241bc8dc90e2e 0x3b46d98377079a 0xc4c240847f018e) (w 0x1e140038161060e 0x21a440f886b0e5a 0x12c4328a9d105e 0x292c57784c7093e)))) (q (q (q (w 0x118c65088630dba 0x2eb46f041618e12 0x1ddc00542ab9272 0xc7417a85f510ae) (w 0x1f443e781ed0f76 0xb0c1c482d905b6 0xcea001c6dd0006 0x8b4160827b131e)) (q (w 0x7c43628e0f05b6 0xc49c8bad0556 0x1cb43c2800708fa 0x219454e882f10d6) (w 0x218c36e849f0096 0x2bbc23184c71942 0xe288850902c2 0x504115827f042d))) (q (q (w 0x9fe3c282c105a6 0x1fb417e82f90321 0x15843ae827f10ae 0x1dd438c87510e96) (w 0x9fe00380c70e2e 0xaae4e6889b1425 0x2e5c1558c0d1b71 0x291c5eb8a1e8557)) (q (w 0x38b4101864d0556 0x1fb417c82351652 0x9fc15f88570d4a 0x109c21784310016) (w 0x1c7c1d287b1149a 0x127c02580c7108e 0x31b213fc0070dba 0x1c6416082d31c12)))))) (q (q (q (q (q (w 0xaae00387170eea 0xbf417c85610321 0x1d2c15588570fda 0x1c063871f0016) (w 0x38cc17c86d48557 0xaac15f88570fda 0x2934218827f0016 0x34a438f82f7120a)) (q (w 0xc24180c701da 0x1e143d880070a12 0x214c435872d0eba 0x219454e882f10ce) (w 0x218c36e849f0096 0x2bbc23184c71942 0xcac460400382c2 0x264c13fce25170a))) (q (q (w 0x215c3528be11316 0x8c42d181eb05a6 0x5ec0d48d9b045e 0x1e1443180070e96) (w 0x219454e882f10d6 0x12c23184c71942 0xaae38680ed018e 0xcac1b18b7f1905)) (q (w 0x248c50c88c911de 0x350c46842af8492 0xbde34a86b504fe 0xbdc4ed8e251481) (w 0x6c41442f7855e 0x1bd42a58015003e 0x179c2ca83e70c9e 0x2f844ec8a3f143a)))) (q (q (q (w 0xcbc0f582f7148e 0x8346ea805f0456 0x1ec4155810d0806 0xe94417886b0f0a) (w 0x2da4205837701be 0x15940d1870d07de 0x12c0768939081a 0x58443186dd093e)) (q (w 0x1c5778481018e 0x118c4328a9d08fe 0x3284434881f098e 0x924041809d0006) (w 0x264c70e8b848557 0x2f844cc898b0d6a 0x2a74417874b02f6 0x118c2638ca110ca))) (q (q (w 0x102217ec70d000e 0xad437982510a96 0xc9c2cb86770cf2 0x235450e83630bce) (w 0x291c5f089d9147e 0x8b42b981eb05ee 0xd0405985a705de 0x29bc0d6832f0c1e)) (q (w 0xbf4086820d1baa 0x1c340d182ab0546 0x102c2068b690aca 0x21443df876307de) (w 0x34a41bb87191272 0x11fc06f80c701da 0x1ec400380030902 0x207c57e886b0f0a))))) (q (q (q (q (w 0x219454e882f10d2 0x218c36e849f0096 0x2bbc23184c71942 0x924041809d02c2) (w 0x25da001c09d0e12 0x25f44b7897b1366 0x144c001870d0167 0x15920b0c083013a)) (q (w 0x1d2c49c81a7081a 0xac063800704ca 0x2a6c4bb42658096 0xcc0ff42ab92de) (w 0x37c15581330067 0x1e2c129897d0202 0x17d442b8dc90d62 0x80c10282e30346))) (q (q (w 0x13b40ef8b410aca 0x292c1e683c906f2 0x20c24a847b078e 0x1c6419683770aae) (w 0x1c063871f0ede 0xac1ab82650096 0x11fc43186dd093e 0x207c2318865153a)) (q (w 0x3284435878510d2 0xc633816115de 0x366a155c4c7013a 0x103455385650356) (w 0xad6003893907de 0xad438687090555 0xac025835704ca 0x1b7440f847f093e)))) (q (q (q (w 0x21a40638785153a 0x2bbc435886510c6 0x27426384631942 0xe0b0800318ce) (w 0xb0438c87b70639 0x144c1c282630586 0x120c43782db05be 0x7cc41780070902)) (q (w 0x98c386860c82c3 0x144423e887110e6 0x5840038d29108e 0x1b7424f8aef0096) (w 0x21ac3968a9d10c6 0x219452a8463098e 0x1d0c51742659942 0x5404842ab8462))) (q (q (w 0x38740e3817111b2 0x265c12488bb1326 0x8cc19e8191026a 0x36642778253046a) (w 0x109c6a680b107fa 0x366c05781a90aca 0x1d743c2874b0556 0x211c3ec81f3184a)) (q (w 0x1c5c3ba87190f7e 0x242058c0070096 0x2acc0b880a9001e 0xacc4938251028a) (w 0xd3460988d90572 0x92444d88f11196 0x64649888d08123 0x239c11ac34d1af1))))))) (q (q (q (q (q (q (w 0xbcc70442ab939e 0x24415542b596ae 0x23645a98bfe8123 0x64404888d711f6) (w 0x2f9c44d8a288123 0x80c0488a47147e 0x68c0d680af056a 0xb5c6a6830d0aca)) (q (w 0x2c415f810d070e 0x1ec4080857d0106 0x20bc434881f15fa 0x34a43ec80df074a) (w 0x39400387190ec6 0x2bbc025816101da 0x1cb443186dd093e 0x2954612886b0f0a))) (q (q (w 0x11fc1c18b3503e6 0x219454e809d04ca 0xc26384631942 0x274384809d0e1a) (w 0xb9406580d88123 0x1dcc3dd8217021a 0x30f442088470e9e 0x96413d804b183e)) (q (w 0x19c433485750e1a 0x17e46fe8c19045a 0x14541ab80250052 0xc04e85090a22) (w 0x1e14577809118ce 0x127c4328a5510d6 0x131c65088630dba 0x37640b540b188c6)))) (q (q (q (w 0x215c35881a500fe 0x15d43a182c90276 0x109c6a683fd088e 0x1d2c11f81a70aca) (w 0x1f64006871f15fa 0x1c025832d0fe2 0x25dc11a88de81b3 0x25f44bd813b92e2)) (q (w 0xe0c1ab80d9021a 0x2a7459a847f070a 0x207c36e849f0162 0x1d644328a5510d2) (w 0x31c43587850eba 0x244650886318ce 0x131c041809d0006 0x1f120b0caef08c6))) (q (q (w 0x19dc00c801b17a2 0xd345438b490152 0x9244bd897711be 0x19b43ca813512fa) (w 0x9e46cd82e7015e 0x100c27786270516 0x288c2da820d02ce 0x4340b08a4d0e86)) (q (w 0x1ec4080808301b2 0x21ac3ac875d0f0a 0x21a440f8afd14aa 0xd5c1c1809d166a) (w 0x2c423f8385065a 0x12c0018865153a 0x328443186dd093e 0x31c0038463098e))))) (q (q (q (q (w 0x1c340488c6715de 0xe04e8709013a 0x2c4a041c3ad05f5 0x1844560830d1bd6) (w 0xde41d68dc88123 0x128c0858d28813b 0x118c1bc809d07fa 0x13ac67140b181ca)) (q (w 0x14d429880b081b3 0x5860df88b08163 0x260c4c480d91c16 0x6460228a3682cf) (w 0xff4694810b0946 0x69623185350a62 0x1c1be838302ce 0x264c07581f30a42))) (q (q (w 0x29540f98c25124a 0x83c4e9898c82cf 0x24941c18db70e32 0x30944318afd0a42) (w 0x32844328a5503e6 0x1c26381671326 0x1b74435878510ca 0x3940768ca110c6)) (q (w 0x124021822c82cf 0x285a0c8c1910946 0x262a0d6c3fd1876 0xddc4cb89930122) (w 0x387456040918906 0x265c4c980eb1316 0x2112048c4630122 0xe141618e030e32)))) (q (q (q (w 0x120424182db1876 0x59c4cb421783e6 0x7cc0c882171332 0x218c3c280910dba) (w 0x219454e8a550006 0x1c650886b0e5a 0x6b20b3c463098e 0x34a40b3852f0a66)) (q (w 0x7cc6128191042e 0x1c26384630122 0x21ac39687850006 0x1b744328a55153a) (w 0x9ba048cca110c6 0x6b62cc8167806e 0xcb4041810b0945 0xb640f882c31642))) (q (q (w 0xff436e846305be 0x262c34a86d6842f 0xc3468542358d6a 0x10440038535042e) (w 0xb045dd85a6842f 0x7c40f686710586 0x189c16f82d9131a 0x2f1437a830d0d36)) (q (w 0x1c1a18999046a 0x2bf410b89970a42 0x118c240848309ea 0x387411a4217931e) (w 0x85c07589971332 0x1cb44318003098e 0x32844328a9d10d6 0x7b418a82de842f)))))) (q (q (q (q (q (w 0x2443808216846b 0x1ecc161832c842f 0x120c43782db070a 0x128a11fc1f30902) (w 0x10b4132c5350e96 0xb6c11f83850586 0x7cc00384630906 0x9be16089e6847f)) (q (w 0x21d427b88570c0a 0x10b45b483fd0aea 0xe0c0d2874b0946 0x3940768c2506fa) (w 0x2a7452a823f1a52 0x644003872d10ca 0x1e1443186dd03e6 0x118c2638ca110d6))) (q (q (w 0x13c46db851e8557 0x204c155847f1876 0x3b40728d290e32 0x30940c8823f01d6) (w 0x118c048821703e6 0x1e140018007098e 0x295454e886b0e5a 0x328443186dd10ca)) (q (w 0x128c08387128123 0x104428f87cd101a 0xaae08380ce842f 0x215c21985ab0015) (w 0x1fac4c883fd040a 0x37dc1968921000a 0x574155800d0e3e 0x2bf43d88869061e)))) (q (q (q (w 0x352443185f50d8a 0x104415f82d909ea 0x118c26384810906 0x2afc0f68865153a) (w 0xad6650886b0e5a 0x20c164c1070945 0x14a46db8b210e32 0x104415a82170a4e)) (q (w 0x2a74240848309ea 0x1cb436286dd10ca 0x352443185f510d6 0x118c2638ca1057e) (w 0xad61068b688107 0x2c425182ef85d6 0xafc231810d0a6a 0xa2c30742f781ca))) (q (q (w 0x2c1068dd50b56 0x13dc49788571b66 0x17d457e83f507e2 0xbee4288463057e) (w 0x77c42b82f90fd9 0xafc57e8b290b56 0xb5c710885685fb 0xbf4106822503be)) (q (w 0x10a421988f307aa 0x206c15f8539085a 0x287c34a859685fb 0x1bd452343078dea) (w 0xbcc16b81eb060e 0xcbc313862d0682 0x8346ea85ed0b56 0x36cc2b9800b0b3a))))) (q (q (q (q (w 0x24bc42b8643078e 0xfd41f884f705f6 0x3ac57e852105fa 0x343e0871f1a52) (w 0x17d417b837701ca 0xbce36e8463057e 0x166c19986af05fd 0xc1e15f81ed05aa)) (q (w 0x8346ea86eb0b55 0x8cc04f82608627 0x77c42b82f5063a 0xc1c16b82338626) (w 0x4f41fe8379081a 0xbcc713852f0a66 0x2bf436e82f7035e 0x3ac23182bf0bea))) (q (q (w 0x1c4c3da875f1a52 0x1c5c39d800d0ea6 0xad2179c00701ca 0x43425182eb09e6) (w 0xafc36e846305fa 0x39438c8d2901d6 0x834374846c856b 0x8ca17ec2eb05d2)) (q (w 0xb5c17e849d07a2 0x14dc0d7813d060e 0x147c1e7840f056a 0x1ec4179847f09e2) (w 0x219454e87410f0a 0x17d443487e115fa 0x34a440980eb10c6 0x1d4c38987b50ebe)))) (q (q (q (w 0x39438b873b001a 0x1cb436280030106 0x328415f8d4910d6 0x1c0488463098e) (w 0x8ce24e82ee827b 0x287c5f6834d055d 0x28ec51242b591de 0xad413f8bb11482)) (q (w 0xad631c8d8484ff 0x28fc5f08a29069a 0x2dc326827f148e 0x2ca40f582250446) (w 0xbe431a809f05ae 0x1a943f6823b05ea 0x214415f81df10ae 0xa2c386860e816f))) (q (q (w 0x2dc1068dd50b56 0x104c20a82330946 0x11fc1bb8379081a 0x14a42918db7120a) (w 0x1cec09e852b0a4e 0x34a438b871910a2 0x20c06f80eb01ca 0x1ec40018521000e)) (q (w 0x1b744328a9d0e82 0x1b14433885315fa 0x218c2fa886b0e5a 0x131c65082bf1a92) (w 0x2af2041c09108c6 0x1d7c0d787b504c2 0x2ab205bc0070e26 0x1bca09ec34d150a))))))))) (q (q (q (q (q (q (q (w 0x2c1a111c6b51636 0x283c5f38be109d6 0x17c555813d0446 0x10dc22282ad0462) (w 0x27c3888643016e 0x15f4231820518fa 0x2bf415f81f3070e 0xe0c38b873b061a)) (q (w 0x27e080800706fa 0x4f60f989290fe9 0x1c119809f0945 0x21443f886dd0a42) (w 0x17d41be813d1116 0x2da04fc463057e 0x27c21484350866 0x17d436e837d05ee))) (q (q (w 0x37c0f98463057e 0x394694888b01d6 0x13c428f409f800e 0x14bc6ff40b79876) (w 0x2dc23f8383013e 0x7cc23182bf0bea 0x1c694881301d6 0x36dc4828a16813f)) (q (w 0x34a438c809f0a4e 0x7cc55f82d701ca 0x1b142fa8d490106 0x131c2318091057e) (w 0x1ec44318003000e 0x21ac3a0872d0f0a 0x214c4328a55153a 0xff2041cca110ce)))) (q (q (q (w 0xcb44c78dc904ca 0x131c23182c31272 0x18c42d54091800e 0x205408282090a72) (w 0x1e24562832d03b6 0xf5204fc3fd0fce 0x77c1c485ab044a 0x1f844318afd0fa2)) (q (w 0x89414740b790d2 0x8242d5413d8452 0xf541c487c903c2 0x1f0c3c8833f027a) (w 0x10cc2998535016e 0x128c04f8429086a 0xc443648db510ae 0x17d416d82d903da))) (q (q (w 0x21a43f08afd0122 0x120428c851317aa 0x1b7454e848309ea 0x21ac396886510c6) (w 0x118c26380071942 0xa9c15284488123 0x1fbc10383d5045e 0x1e2456283ad00c6)) (q (w 0x17dc4c4413d9642 0x264c4cc888d038e 0xe243e58e2b1c12 0x10c02483d5045e) (w 0x10a429985350946 0xb044c7813d085a 0x81e0c881ed000e 0x16ac1c487cf0015))))) (q (q (q (q (w 0x10cc021804907aa 0x4f442b84a30852 0xb6418886c91b6a 0x6440f682070bea) (w 0x21a43f08afd0122 0x120428c851317aa 0x1b7454e848309ea 0x1e14396886510c6)) (q (w 0x131c0038ca110d6 0xcec2d2400b88c6 0xb0418b827b131e 0xb7c11682310ce2) (w 0x40f8802705b6 0x120c27a85190016 0x1cb43c280070902 0x131c4318afd10d6))) (q (q (w 0x118c6508865153a 0x1d2c61f84a28017 0x17c420981a51272 0xb44336847d0da2) (w 0xb4c0c887170eea 0x1c07280ed08c6 0x38c43a585fa8123 0x118c0c88719034a)) (q (w 0x146400380e501da 0x24423f898f027b 0x21e4435878505a6 0x2a7426388630dba) (w 0x2c2318ca110ca 0x36cc27b88568123 0x2c43a584a3013a 0x39407686dd000e)))) (q (q (q (w 0x1662103c4630bea 0x21b433b86830c2a 0x169c31386f50dde 0x8260038b691776) (w 0x3732111c1c701b1 0x8ce34d85790c72 0x1c1018bbb131a 0x260c44a80d88477)) (q (w 0x8ec1418e091312 0x824251817d030a 0x19a435589991326 0xb5436887070d4a) (w 0x1c6429081eb03da 0x2e20c2c98b000e 0x1b4251828502fa 0xaa451783b70456))) (q (q (w 0xc4418b878f13ce 0x1c7c29c818505ae 0x1c5c3ba87130e62 0x104c20a8709000e) (w 0xe241f783f1081a 0x1f6440d86fb040e 0x1e140038d290fa2 0x21e443587410e5a)) (q (w 0x131c5ea8afd0dba 0x3940768865153a 0x328443180910bea 0x2c23e837708c6) (w 0x19e41a186f280db 0x18044cc85990cee 0x13dc42b86d10ae6 0x2e629084630a62)))))) (q (q (q (q (q (w 0x2c843c480b11821 0x1a6c4c6417d81da 0x215c35283430de6 0xe244cc87c903c2) (w 0x10c02483d50b56 0x10a421985350946 0x1484003817d085a 0x1b742fa80ed15fa)) (q (w 0x88c4c1417d88c6 0x1c1c4c988bb1312 0x262c05c817d06f2 0x21a43f088790a42) (w 0xddc4328a9d17aa 0x64416a86fb03d6 0x131c43587850dba 0x218c048847d00da))) (q (q (w 0x20c00584631942 0x1b604187090006 0x10b429a81110945 0x34a400683fd0e9a) (w 0x394076800708c6 0xeb403183d28173 0x9f40d9818a8223 0x1aac5628141054a)) (q (w 0x11c11781db10ae 0x128c022804d0766 0x1d943aa86dd0216 0x5062fa800707fa) (w 0x20540a086fb0a71 0x1c2638e310f12 0x17d4435875d0f0a 0x144c2318ca110c6)))) (q (q (q (w 0x28120a0c51909e2 0x6bc31c80b50b02 0x1cdc3b186f50102 0x264c42b81db0686) (w 0x26642d587070d86 0x14d425180430092 0x10a421a84330a66 0x2e40888141085a)) (q (w 0x13c428c813d03da 0x17d4036847f0a26 0x2c07680e50122 0x1d043c280030a42) (w 0x218c57e86dd10d6 0x20c5ea88690fc2 0x32844328a9d098e 0x1824137400b88c6))) (q (q (w 0x2da42ba887510ae 0x2cd41fa84f70946 0x69409e80b90e96 0x64411f80ed01ca) (w 0x2c0f98721184a 0xc00384c708c6 0x2a74435872d0f0a 0x218c36e886514aa)) (q (w 0x2da005c0831942 0x41c2148433065a 0x36d442b84a3013e 0x14640f683110d92) (w 0x2afc27a82d90a26 0x2bf436e84810906 0x1b144328a9d17aa 0x218c2fa886b0e5a))))) (q (q (q (q (w 0x131c65082bf1a92 0x8342d5406d88c6 0x2ca413e82828123 0x7b40408005040a) (w 0x1c3898735057e 0x27c36482d6813f 0x2440ef88570d56 0x10cc29a83d1035e)) (q (w 0x38c42168429086a 0x1ec4289847d0a32 0x1f8457e87410f0a 0x219454e8bd510d2) (w 0x1c6469488630bea 0x1b407287130ebe 0x118c26382bf1a92 0x21ac39686c5000e))) (q (q (w 0x1c1c17d409f9942 0x39438f8a9d0f62 0x1bec435872d0d8a 0x131c6a4806d1a52) (w 0x21942318863057e 0x1c2429c40b79942 0xc840e040b99036 0x1bdc4938a25114a)) (q (w 0x924379869b1196 0x2a141908362827b 0x4f449f88d7115e 0x9e419782490e0e) (w 0x8a41128005051e 0x148400382d703da 0x149c15f872d0f62 0x8aa09ec433086a)))) (q (q (q (w 0x1e3c1028b2904fa 0x1aac09e82d5062e 0x1a40ef88570d4a 0xe2425183d50122) (w 0xfbc21684290866 0x11fc17b80b70172 0x1c7c3e886fb013e 0x1c03680e51a52)) (q (w 0x1b743c287b10006 0x2f5443487e115fa 0x1b144328a9d0106 0x218c2fa886b0e5a) (w 0x131c65082bf1a92 0x2ca2036c00b08c6 0x1e3c10287f504fa 0x39418883170e3e))) (q (q (w 0x1b40f98abf05ae 0xafc36285f51a92 0x1e1439680830016 0x328443588630f62) (w 0x2e00384c708c6 0x2c4b9406d92c2 0x4dc08280ce8107 0x2de12f8230813f)) (q (w 0x2d041c487cf0edd 0x128c021804907aa 0x2e6000842d0852 0x18c5a080490945) (w 0x1e4c590876f075a 0x1202000c0010172 0x219454e80498ab2 0xecc15e40cf9942))))))) (q (q (q (q (q (q (w 0x4440858cc90946 0x38c0748de90322 0x1e243c6876f0faa 0x41623e84630f26) (w 0x14c429a80011b45 0x5063448590827b 0x27a0bec0e31bd1 0x6163f0813d058e)) (q (w 0x25c44d686270121 0x2dac1a6869b0dea 0x1ba442b41a58d6a 0xb1c25182e91022) (w 0x14cc1fe832d020e 0x61446f81a512fa 0x13ac4b3837f042e 0x25b44b9800119de))) (q (q (w 0x1e143d88521000e 0x218c57e86dd10d6 0x104427a88690fc2 0x118c26384810906) (w 0x66508865153a 0x2fba0c2c5e10b21 0x9c11641b3820e 0x31d4196802d03c3)) (q (w 0x6000897a840f 0x25f44b8823312ed 0x2745b4420992de 0x941eb42178056) (w 0x259c071809c8447 0x33bc19584eb1172 0x22e2114c9730dae 0x41436b851b0656)))) (q (q (q (w 0x1a5435a822908fe 0x25b44b9896f12fa 0x434251800708c6 0x1b7443487e108c6) (w 0x1e144328a9d10c6 0x14c42638ca110d6 0x148400085370a6a 0x1145a0410592f6)) (q (w 0x128a11dc20b0453 0x1c5c087820b0452 0x187c0ff42298ed2 0x1f1c10683b6847f) (w 0x1dc43e4823b040e 0xfc41fd892f0712 0x19c461a86f484bf 0x83404885a90c4e))) (q (q (w 0x22840dd813284c3 0x19320ddc8ed09da 0x1e2c1048e2b016e 0xb14101820518fa) (w 0x77c3b388571682 0xf3419687190e26 0x13dc12f83ad0792 0x2054425853907f6)) (q (w 0x1b7400384630452 0x2f1434d8970816f 0x148405b81b3065e 0x205a05bc97d0056) (w 0x30ac63a800d04be 0x127405b820d0766 0xac36e800708c6 0x97412d816a816f))))) (q (q (q (q (w 0x4ec715822b03fa 0xb8c5a080690362 0x13e449c8857058a 0x14e41fd83f109ee) (w 0x1d8440a81df0ece 0x8a419687190e26 0x984063810f1b02 0x1c23180b70946)) (q (w 0x11f457e86dd0a42 0x237a05bc97d0056 0x1a40dd813b834a 0x24e41e38cc500be) (w 0x2e42518101018e 0x25f405b83ef085a 0x1c231849508f6 0x37c57e86dd0a42))) (q (q (w 0x15e40c240b78056 0x29cc4bb86950173 0xd1a0c2c96f12e2 0x92412841a58492) (w 0x6ee12483448363 0xc920fec2490c49 0x92458e42518492 0x996124832084bb)) (q (w 0x2f92137c24917a1 0x92400a42798492 0x9ee12482b6802b 0x7a00dc2490035) (w 0x9244a3401f8492 0xa161248bbe84ff 0x320a147c24918d1 0x92465942a58492)))) (q (q (q (w 0xade1248c5a854f 0x34aa169c2491a71 0x9246c842d58492 0x66e124819a85c7) (w 0x360a177c2491229 0x92404242f38492 0x9261248d7c810b 0x309c70482550f2d)) (q (w 0x8ec15e82c50ed6 0x85c04e8d490322 0x1ec423182290faa 0x218c36e886b0f0a) (w 0xddc0c242178056 0x1ad44dc41858e02 0xc005810512fa 0xd0211dc6bf00da))) (q (q (w 0xb1401287c3050e 0x326420b840f1036 0x305429c82ed05d6 0x2154216849d1bd2) (w 0x8ec106826118ea 0x11fc27889730166 0x131c231897d016e 0x1e143d88521000e)) (q (w 0x219454e886b0eb2 0x1f844318afd0dba 0x3284433885310d2 0x1afc0368001020a) (w 0x88a05bc0030016 0xb1442b4223881e 0x1e341118c988477 0x88e003811102fa)))))) (q (q (q (q (q (w 0x259c11186e70365 0x25b44b98cef09d6 0x1484263846308fe 0x219454e886b0f62) (w 0x465088690fc2 0x14bc35f800b00da 0x95600180b70a66 0x366c1138c1b1c11)) (q (w 0x952113c0070e32 0x2dc35f800b030a 0x95606c8976830b 0xff41bc89670e02) (w 0x81c4b6897315e2 0x2c3c28521000e 0xc05b85330a5e 0x83442a886b0f62))) (q (q (w 0x218c36e8afd030a 0xa1e263806d1942 0x313c64c897302f9 0x31d442a828708fe) (w 0x2dc2998185041a 0xc26384630002 0x1e143d880070016 0x1b744328a9d10d6)) (q (w 0x1b4650886315fa 0xb1417040b78d7e 0x25f451d8970830b 0x30dc42b428791be) (w 0x1484005828685c3 0xc05b85290a56 0x19c414582e685eb 0x83404885a90c1e)))) (q (q (q (w 0xbb4144828285ef 0x1c3417b849d046e 0xde420a8d9b0356 0x1d043ac83fd081a) (w 0x148c29485270a56 0x214464c8003016e 0x118c114873b040e 0x215438987671682)) (q (w 0x131c43186dd15fa 0x2c00387b118ea 0x21ac3c2802b041a 0x242144c06d1942) (w 0xa241f985f31b86 0xbd41068c7510aa 0x1e143d88007098e 0x218c57e86dd10d6))) (q (q (w 0x3ba144c06d1942 0x11fa17acc75189e 0x131c23182890ab2 0x2dc6508865153a) (w 0x131c23180490006 0x2dc6508865153a 0xb146ab40498006 0x32417081b2816f)) (q (w 0xac103832d040a 0x1c244bd40c98f86 0x128a144c0490016 0x57c0c542e1876e) (w 0x8cc493415f82b2 0x794491893f1266 0xbde68488928317 0x25dc17cc34d1881))))) (w 0x1c1c46f897d12e2 0x1bec00185210016 0xbee024800b12f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1382810916256480792869005062131247155337568276),(1,4464580491881843695657),(2,28317776298909169624835092882556359134184931999748),(3,67),(5,4464580488033418518569),(6,1805979735667294212),(10,14631403653),(13,14631403655),(15,14631403667),(16,702641815212294172),(23,126033025614159698469126149),(24,7969840204543939494021),(25,11544076425),(26,972894627433619589),(36,76469022671120475678744617),(39,9371959421970788565153),(40,9076843046387410083975),(43,9076770979996205637767),(44,9076798002144061571207),(54,4464580488033418526761),(65,4464594008178283946025),(66,56221433915200870424887429),(67,6936754982421794029713),(70,539803820480350808250998997125),(72,108202919607636518030991401),(73,887303695062114436),(75,389300641935207681905832873525591345864708),(76,128150748948012475185659933),(78,2150158273491421285300415744196626),(79,1062178850868924119162109984787),(88,3813571724458678552529372836044835211920531477),(89,567521730286616628),(91,15237452002731642806327),(92,9003096605238333579460),(95,72845455265533977341075596),(96,936845489248256136),(100,20742051528419028900425776648166261924071276582080288013852678),(101,10404368998033204142103),(103,2454429082889979883788160394215444),(105,7342691439533838475398),(108,1085491220154228896),(109,116010960257179),(130,1382810916256480792869005062131247155337568287),(136,812120101089538250969568321543),(157,3992180520592640358132239890336107779225624606),(158,1152672666259216955453633417316579719461814813797596051366758506971140),(159,10404369016175280226331),(160,9261364533069216522436),(166,8449581680390569533588),(167,9076798003793396162695),(170,1387141674270367764),(175,708120443072083948519915954190),(176,1013398437313626140),(179,1351821),(182,703187724824897537175839735820),(190,262471398990104467994314973190),(194,124833028297934009629335590),(197,734156016010969188),(199,232751467765222564116929134614),(200,6937316976387446558908281954533383),(205,549694344842077496786593955988),(210,140200551743650),(214,9003074083391570215053),(216,102266259734690),(217,1396163717401862163),(221,105014904504479),(224,1148550408748392593),(235,123709555343505),(236,534854480019712092008292262036),(237,218259904036963),(238,604186074354943536047022768328),(239,224307217989731),(240,89464347885020807342358533),(253,10773348923201055662084),(254,76171219038349435975631020),(255,11544076420),(256,15302172804),(259,556753465871342752221904209435695251767302),(260,6124886547604116897844),(263,108203325431501441642864647),(266,10847144907794660253702),(267,85264064297571157961912785248823091353729405835910967711741061923270511730706),(269,11678310534),(270,15436464295),(271,15436406918),(272,126455515504774),(273,134937601235116339180393601088762760205152914746162227402911162386),(275,421971238626510478211339006128324262019076),(276,294108756355324773103455601194147991292390027953324036),(281,1148550411634647206),(282,11363433064927097757716),(283,8559163104883130859761718496143755104088225674321967109845769573311234052),(284,138554573168781),(285,15237560097920202006583),(286,132506252288160),(287,1139541013221908612),(288,37480611392548597035008028),(292,77078356160951919157158050),(294,589428548463732511108972005697780283940902),(295,119989097627488584571437060),(296,1139514621251829917),(298,8302034742798231404596),(302,623995533130310267332200071364),(303,9387419851341079241685712256661839513980408728784729380847568702612512772),(304,7261870238008866770775881139281961),(306,103915527094429),(309,130304879992992),(311,139100905914530),(313,8523409192380991725769),(316,77078097798411661318832287),(317,102266460979345),(319,1148541615004549255),(320,14020088505352482938909),(321,221518342828355277054247029325927264733150741308424196),(322,9408947495607328972962),(323,9335052369690387447838),(324,36573843416523159011762217),(327,9408947495606255190178),(328,11879637126),(332,9076843046387410583686),(333,11437553330685045162015),(338,132503634845858),(339,1148550411634221218),(340,3300654586387531125167019565098061517612433412),(341,1062178850868946647605405974547),(343,5132014187811666807056805644189724),(346,1148555360108077246),(347,65894390187793823386845316),(350,6612798422729536300421297610293289),(356,103366404595866019574505491),(358,12483715218),(361,9335178535357113548962),(362,1013429776953188487),(366,1040449725517078678),(368,56831109137902311603547863432860712966),(369,1013429776952729733),(375,119860459249829),(377,631425591254555267487008948396),(378,421999322016010305014080302859259090272277),(379,8892344075500690767888),(380,1148550411634589855),(381,299612925341958205718076399646),(383,124826092160020613624643610),(385,127008023060627),(386,1148553159809392795),(388,15101264080),(393,59489240672820323180530519413730222121),(406,1842008532686258180),(428,123709958054048),(432,257509664014233394802250252296),(434,80273342496835),(436,125908511531209),(438,125908377215123),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(451,59488956659663841706005026728650768388),(453,11953940565911115702276),(463,954875284611965060),(464,1026932878649892996),(465,586853704731496090487578239174),(474,12027664488512367419398),(476,12027736550504854511622),(481,117661167575174),(482,126457260597382),(487,12839492374438441771036),(501,8560262142083443769477),(508,140204712829085),(510,15053020595190753755202),(511,923326993851793540),(513,89464348038150891925479432),(514,986377388634980484),(515,16175079625),(516,14631403683),(529,8892362091552025682056),(572,1126021967331434643),(581,118761551593620),(585,1139540462594072724),(587,15385156568508619440178),(603,999917878962077846),(606,9408812373322373521543),(634,12544213862120780636180),(637,126035018123768025208995866),(641,103367843595028905834700873),(642,1013427028107010208),(682,62871706577752443885592712),(692,8302034751047320469649),(699,1085494518890438791),(701,15436906723),(704,77077322539721718841458704),(714,1062977070777794724),(728,1071984270166769830),(730,13208364209366676987945),(733,13134590746619634556964),(735,13208332683068834390054),(766,1139548161256030396),(767,886468435123296014099766763527),(773,13429734148748914294828),(774,13429788193594314162220),(775,13503584177088541343790),(784,1080994217999302828),(785,13208413748962578186278),(793,13503521126143398363182),(795,8560320698775009566884),(800,131957436235950),(803,11363649242107861958661),(813,13208337187768711503919),(826,7969930299079227113605),(838,139104060145843),(840,1022421581635739802),(866,11363577185613537157125),(876,16980476092),(878,3383639),(881,107598235323379625314820132),(890,140203706269886),(891,1035914782559625239),(894,138546988908657),(905,1751936540138848260),(906,1031448024021876937),(907,1769950938648330244),(908,1787965337157812228),(909,886396201694690895436865437737),(910,1751958533056086060),(911,1823994134176776196),(912,126035128849273411341033549),(913,3514711),(914,1769972931565568044),(915,2810167),(916,255044061096568090691153240086),(917,3514653),(918,3547445),(919,38386973832974677473402909),(924,3285261),(927,3514641),(928,3547409),(931,3252501),(938,3350811),(939,139104663568468),(940,3547421),(941,3514655),(942,3547423),(950,1148541614736162970),(956,14905428604010761609222),(960,3481897),(962,3547433),(963,14352044320389790793794),(965,1783483730447679532),(966,2515281263158786803703400460992540),(967,1819512527466643500),(969,14942340130748496445506),(971,33853833920188962826453008),(973,1139543212245352635),(974,1085493419378811013),(976,257522055762161382530610438152),(979,589428544610069734352581354115625377890313),(980,2924855),(984,3547447),(993,3350847),(995,3187015),(1001,3187055),(1003,3252551),(1007,3481929),(1008,3514697),(1009,1878068121400131634),(1010,1945622115810689074),(1011,14610298737421724516418),(1012,1927607717301207090),(1014,15053110685878018850874),(1018,89464348029142593159110694),(1020,3514709),(1022,28413151358217949831938068),(1025,89464680070535919931039782),(1028,3219821),(1029,80273342496875),(1036,80273342496808),(1039,3514721),(1040,1026900988382969956),(1042,900800198816596040),(1043,954843394345042004),(1044,1134987379439861884),(1045,1143994578694602878),(1047,102762273731957281459183645),(1048,3481957),(1051,272378244514577812723161440294),(1053,3481959),(1057,1080944183911415920),(1060,963850593599782998),(1063,80273342496822),(1066,7261949420530040947505289327067143),(1067,1860053722890649650),(1068,1035908187637710950),(1069,1008886589873487968),(1070,80273342496820),(1071,657604719426961424),(1072,9335137989218249908424),(1079,881506399244266231986032812052),(1080,107598382910851808959569961),(1081,126034354072493372836585513),(1082,4464598511229095051300),(1084,3416445),(1085,1026930674324283433),(1087,3383679),(1088,51177427936563469212387987540404125700),(1095,9408924972109419585698),(1099,1693419987123503145),(1100,14631403640),(1101,9408924972109151125670),(1105,168797668231353642107220548741203415629852),(1107,119860458815504),(1113,77077913299467169254400120),(1118,9076798003793396162710),(1119,31133566403654604560826376),(1127,119989023840511190087385094),(1132,139104395829405),(1136,1148540514956050552),(1137,8781695141207319584934),(1138,711649014467035166),(1150,574473094970082794893888102536),(1152,1035953266741813289),(1154,123314344747336099095494722),(1156,16979435581),(1157,1544768760739938326),(1159,8892402627798036652237),(1160,107598235332395619655786537),(1164,126457259958377),(1166,36573806527533662142373929),(1168,3456788386828252150479121295447848218536230916),(1173,72544293960492768682025108),(1176,76473413554704755757129876),(1178,257522056942897136030431387656),(1180,247610980104290664207699984388),(1182,139101979844796),(1186,9003074085041039106244),(1201,9003056068993060733060),(1202,1139548161054711981),(1215,1044961021792911492),(1216,9335178535360402325708),(1229,72845344589573134576918664),(1230,9335133490566424862868),(1232,11437553330685045284895),(1234,963886881912594521),(1236,124825059259460919339827222),(1237,31058091870267404045425355146334599523536998932486),(1239,228706539602008),(1240,122407650373614628820762655),(1241,140204713058533),(1242,8412670170691841892436),(1243,1139529467276443844),(1246,80273342496888),(1248,1080990362527146085),(1250,5132068673496845808522334888960210),(1276,1148550411634647238),(1284,37272083048780572420597276233285205777193980411910),(1297,32704555890997843541900107150508521062232009785348),(1305,117571947095157761389420610),(1316,954873080286290009),(1318,103366958043227526810714191),(1319,1008923978503233625),(1320,12617996333166656921622),(1321,6383316631413488566420),(1322,3416421),(1323,2810185),(1324,3383607),(1325,14610298722576975142956),(1326,9298185943824139755625),(1327,65892360838755939798630540),(1328,12617996333166656643094),(1329,1396149973036736534),(1330,11437373172956055117855),(1331,140204713017557),(1332,257522057164172478927826354196),(1333,1148536666665402527),(1334,83021986971678),(1335,886458763716739078921877053478),(1336,972894630990553221),(1337,1067421288924741684),(1338,8744711522236567945300),(1339,139104798802156),(1340,13208364209916567396422),(1341,119305065365576),(1342,119305065463880),(1343,119302649348148),(1344,140204713083068),(1345,2555860942180513008015369606545454),(1346,10805313566),(1347,1148505326489878670),(1348,119303454752808),(1349,1085491219550249120),(1350,140202833805471),(1351,119303454752840),(1352,119303454769224),(1353,64987179143083960426365063),(1354,76171551115762207072157726),(1355,2548021),(1356,2287643992259098345492),(1358,3416405),(1359,103064505213886385210654752),(1360,76473561187228334476247236),(1361,74357498236005668642955430),(1362,8523368657784919367830),(1364,1139528917520589001),(1367,1148557009576886460),(1368,8412724170455587283040),(1370,954868135906754644),(1371,972894631259349140),(1372,113944653095951862283403284),(1373,108202919607636519910301769),(1375,1387138925356941332),(1376,139104396026044),(1377,139104663273524),(1378,262470492037476332793191841836),(1379,9408979020804787773602),(1380,7933005284632488460420),(1381,9408924974860010389679),(1382,139104999874748),(1383,1148557009710727279),(1384,9076901584935490994326),(1385,3088693),(1386,1148541610709139598),(1387,26296424243129542303277076),(1388,1148548761964232863),(1389,88521222455326),(1390,8560262140434176327816),(1391,3416373),(1392,16980271292),(1393,139104395829436),(1394,1535760461839351828),(1395,1535756613347213332),(1396,217903139613466041255649902612),(1397,119305065381960),(1398,2109620692289638961272484285153300),(1399,4464580491881843695638),(1400,10805313588),(1401,117658549485654),(1402,88521222914078),(1403,16980082797),(1404,8302007697010540576904),(1405,8302007728899599098006),(1406,3383655),(1407,2941285),(1408,13171443699621292458022),(1409,1139532766213980314),(1410,140204712829116),(1412,1391646373409366038),(1413,103367622126017478889357334),(1414,7933005263191206428817),(1415,1144037465621446811),(1416,1139529467276435661),(1417,1139540463466348708),(1418,1387154318989631508),(1419,1148557009711120606),(1420,262468981064678267941168398340),(1423,1387141674270367780),(1425,103367843486943064869191750),(1426,139654890127481),(1427,1139531116677685405),(1428,1396149973036736550),(1429,107598124629397786098835497),(1430,12617996333166656921670),(1431,1085498367650955437),(1432,1148555905367113890),(1433,1544764912113598486),(1434,102762421323925919114084425),(1435,67102393593621030745907350),(1436,1026930671908069428),(1437,1387177408666705956),(1438,1144039664711049316),(1439,1148538315596882077),(1441,6936696433976766767237),(1443,217903744076384856869003640854),(1444,1148557009711120574),(1445,1396146124611698710),(1446,89464237222577360865640456),(1447,1031443076219043973),(1448,13909268418326325411862),(1450,1098995421160833093),(1451,299612925305010652931699294244),(1452,9002984003701568995476),(1453,13134568226422339821604),(1454,125358956970084),(1455,1085498367650930864),(1456,1022571721747150195846537592854),(1457,102763306749625409193877524),(1458,11732696745459447185438),(1459,631419243840446821342454792354),(1461,1148555360443572383),(1462,89767428043307229095829545),(1463,13208337187767704928294),(1464,1013428677173125280),(1465,1139548161053663293),(1466,102767106774400993130348564),(1467,1085491219751608480),(1468,1013430327178879136),(1469,75564874335441879278280861),(1470,7969930299079226622021),(1471,6936818032816711508116),(1472,267426484283635801780595769380),(1473,1035937873579024425),(1474,1139548160853319868),(1475,8855401035659521876039),(1476,1135023662853726292),(1477,1135017065783959624),(1478,139646366318689),(1479,139654889152566),(1480,8892375604549595537584),(1481,139646366318705),(1482,9408911461310067622054),(1484,8781690634858913120422),(1485,9335065929974206136480),(1486,8892402626148500578480),(1487,9408911461862038323366),(1488,9408852906269715513494),(1489,628941852198629024707126280264),(1490,8892371100950437871782),(1491,812120101089506725772176728081),(1492,1080989263015518249),(1493,9335133490562666307732),(1495,1139534415213011140),(1496,1080950779504418839),(1498,8892402629995650343087),(1499,117658348609669),(1501,2150190453584585897409895756611588),(1502,812120101642945084477399400456),(1504,9298239956233342033961),(1505,8855391997672062066729),(1506,1148557009710989502),(1507,12617996332616766791702),(1508,102763306898245296610058260),(1509,138549404885113),(1510,131949784932404),(1511,123709554950239),(1513,138546988916788),(1514,102763306749625409194074141),(1516,103366958029716727928602697),(1517,631423777865780787002555490461),(1518,1148555360443547711),(1519,1080973869852729385),(1520,1134993975838171159),(1521,9261373529272213880982),(1523,9298185943824139460677),(1524,1144052852273913953),(1525,1144032512986611838),(1528,36573843362453022361042952),(1529,125351909728297),(1530,1148557008100319422),(1531,140204712845471),(1532,108202698242201285109932073),(1533,1004420928095117432),(1534,11437229051169969717255),(1535,139652608131198),(1536,1148521270884958367),(1537,1143983582705688677),(1538,38085074311364760144543774),(1539,1098997070630109205),(1540,1144046255204147297),(1541,9408965508355497582782),(1542,139105000104165),(1543,9408979022454189424813),(1545,1148521270884950173),(1546,2555846082366163931527589801771038),(1547,99139259480963673854910472),(1548,107598382910851807147368453),(1550,8523395679932775022793),(1551,13429788193594314162225),(1552,25390246441303524251942918),(1553,9076798001594171465878),(1554,1603340298196131876),(1555,1396146124343336982),(1556,11437229051170506792998),(1557,103366958002694580072947734),(1558,13208337187768711176199),(1559,13208337187768912715823),(1560,1616822506151526422),(1561,9298163434072474353694),(1564,13134568226422474448964),(1565,13134550210374026240036),(1566,307042983687456031321362907180),(1568,1148550411634589886),(1569,8781695141208057897161),(1570,9408924972110828986569),(1571,13135104156977221902372),(1572,107599010100150315084259364),(1573,108312969494662),(1574,881451090740431394915691765796),(1575,10920940888539839766533),(1576,9408839397120100843670),(1577,1040449725718405270),(1578,999917878962077855),(1580,197370458210392),(1582,72846304040972138493558980),(1583,119861130395734),(1585,9076798001594171441302),(1589,31133566412661804285370376),(1591,812120101569158100485777981445),(1592,139105066909816),(1593,13208332683068297371689),(1594,1396163716931960851),(1595,72846304000439192561197192),(1596,1085487370991116408),(1599,9261373541367982907558),(1600,2941239),(1602,9076798001593969721415),(1603,131956026736752),(1604,574473094970082794893887996036),(1605,574473094970082798742581878982),(1606,9408965512754752176350),(1607,69823657410009289765077124),(1608,7564011834922329342097),(1609,9408965512754818957487),(1610,1148557009375371469),(1611,107599010100150317097787465),(1612,19949194611137382822494212),(1613,1067478469435760772),(1614,11437445226701466550279),(1615,13208337187768711651407),(1616,1693419987324821589),(1617,119860794794104),(1618,1148538315999994054),(1619,77078097884011393944461510),(1620,981886983952621719),(1621,131949784932392),(1622,6937351638406536460087555696959510),(1623,119860996178004),(1624,15827720793143261036564),(1626,138546988916776),(1627,812120101569158107083049582600),(1628,126457260597385),(1629,138546586066984),(1630,1080989263015518248),(1631,57430433512784046031290513),(1632,7785431311700773118084),(1633,103367622112502831582208031),(1634,6937396204549960823247527316365320),(1635,8389402664),(1637,1130537661184376980),(1638,1022569908321500267456127115302),(1639,1080930438069428264),(1640,9003074085041173471396),(1641,9076770979996407218326),(1642,140204713083037),(1643,1098997070764351684),(1644,113944726882929256767471638),(1645,124523196739434889154707464),(1646,8892393620598513279152),(1647,5801001907481576369783034735730710),(1648,102762421346446116274118676),(1650,8892344075504382976160),(1651,1144031963700273247),(1652,42041724001885539835292774635983650992),(1653,3088695),(1654,1098997070630109317),(1655,15101313240),(1656,1396198901304148006),(1657,1139548161054703789),(1658,299610809094503501972048855069),(1659,1148550411030347951),(1660,954849442665644116),(1661,77077212210581484134981782),(1662,123709957996701),(1663,140204712960173),(1664,1396220891536703510),(1665,123709555318985),(1666,8892407134143825543328),(1667,38387195256937462955900969),(1668,1085491220153893009),(1670,1139548161054449861),(1671,1148555360108077278),(1672,1693419986250965033),(1673,140202162692255),(1674,2924853),(1675,71939646596776409286623366),(1676,138554572218465),(1677,217903139613466045104142041108),(1678,8301940144115641647249),(1679,9335137994715271078064),(1680,36875853429412795251048468),(1681,140204712960188),(1682,2576128490155799620174094440783916),(1683,13221855397),(1684,15089819494550180372486),(1686,1080990362527146057),(1687,846844682090604492249562013718),(1688,8523368657784919343254),(1689,138546519089249),(1690,1080994217999245484),(1691,2576128491667288936085707345477676),(1693,123709018079327),(1694,119311306784854),(1695,16980476061),(1696,131957436235919),(1697,139105000128669),(1699,76473561187228334476247204),(1700,113944505517494023846510599),(1701,1013430327178428571),(1703,1139529467276443805),(1704,139102651064477),(1705,232759024658503399257558917151),(1706,11363757328498918924308),(1708,1144052852139696225),(1709,139654889152609),(1710,107598235323386772274618404),(1711,648584323548848157),(1712,1144037459044016224),(1713,1080987064260829280),(1714,140203706007647),(1715,12618577297518587691030),(1716,1080987064395047008),(1717,8560329705974398500998),(1718,1697887299444195350),(1719,1135030259923492960),(1720,140202833805527),(1721,131949784924257),(1722,1031442526463664276),(1723,1148557009174192318),(1724,1148557009375518910),(1725,140200484135007),(1727,963880279541031001),(1728,215421516141055859897210675204),(1730,1148555359906750654),(1731,1085491220154261664),(1732,59489240657964740403864085509127462950),(1733,9408852910117939150934),(1734,1148535559166804040),(1735,1032535084037082625523725967380),(1737,9335178535360402129069),(1738,86321663099000),(1739,70125667490465569496432773),(1740,60487094653075555714904357878188310569),(1742,247607956756593339174915981316),(1743,123159933714528),(1744,9335137999664684048585),(1745,262470492037476332790507159556),(1746,113945317250806005604073494),(1747,76473450466229846036521136),(1748,11363649242107862130708),(1749,103367622112502831381028934),(1750,1148557009174233278),(1751,15101255888),(1752,1067448230181314708),(1754,2531761961262765412458834822233743725466952946314031366148),(1755,119687567288493311217205314),(1757,17614096571487847391846150224063021060),(1759,117111478845588),(1760,14295834757),(1762,9003074085041039229100),(1763,9076870067985174806567),(1765,103366625961301253300871187),(1767,89464348029142593159110664),(1768,9076870068535266394247),(1769,2150187984958800258232302042628102),(1770,11437445230550093045801),(1771,1008926176989618289),(1773,131949919150132),(1774,212949263467218831024366600196),(1775,881444743842984925567394422825),(1777,119688342168844044039979074),(1778,255044061096568090691153240095),(1779,4990042280206309504225031604060308),(1782,10921215642752396894216),(1783,11474329710398611537961),(1784,11363649245956354228265),(1785,126457260597391),(1786,1387212592636117012),(1787,462800636147486141472262206144633223823364),(1788,102763306808175503287689289),(1789,3991977687542609296293890848450006720660520964),(1790,107598235323386772274356229),(1792,17613609726801645310645872814238875652),(1795,505136361888357663348114980996),(1796,14610298719827592028177),(1797,132506252288157),(1801,567643495045235174142753000943037985357852),(1802,37726427255218218923819748748294928732881879736326),(1805,8892362091551220351172),(1809,626434233611084428022173311017),(1813,14610330271413866733609),(1816,119688268305299409180672066),(1817,15053110685878018875453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2417d87070209 0xbf6005806d0006 0x85c63a82030411 0x14c4251897305fa) (w 0xbec08685370a6a 0x2c00184c708c6 0x1b7443587b1000e 0x85e0368ca110c6)) (q (w 0x1c60a851912f5 0x2c0018bd309e2 0x85c23f82890092 0x118c6508865153a) (w 0x1c1c10442fb898e 0x360462782098406 0x1e14003800b0a3a 0x219454e847f10d6))) (q (q (w 0x10b425182170a66 0x1b74263800305f6 0x118c0368ca110c6 0xbee024800b12f6) (w 0xbd211dc6ab0475 0x147471887470412 0xbec29b8535020a 0x1ec414480070016)) (q (w 0x85c23f886b0f0a 0x1b46508865153a 0x25cc00184c708c6 0xa8c11541058016) (w 0x754463420983d6 0x14841304217838e 0xeac12f853884c3 0x20541448261085a)))) (q (q (q (w 0x11fc00186fb0452 0x1e146278c990a3a 0x2bf442a800b000e 0x83463a88630dba) (w 0x1b443587b1020a 0x118c6508865153a 0x8dc1414229898e 0x103420a817f0312)) (q (w 0x4f41768c2b0946 0x1d640018463021a 0x326443487e10e82 0x2c0038785189e) (w 0x218c36e8afd10aa 0x1ec41068c75098e 0x25f20bfcca110d6 0x1bec23f817f0452))) (q (q (w 0x21546278c990a3a 0x118c036820d18ea 0x414003800b098e 0x2a7443587850f62) (w 0x218c57e86dd10ca 0x25ec00589731942 0x6ca024c0490016 0x41616382ab0306)) (q (w 0x50c0bfc01510b9 0x67422980a1028e 0x1a4080889315aa 0x10b4662834d0946) (w 0x131c2318c1511be 0x1b740018521000e 0x328443487e110c6 0x2c4be897312da))))) (q (q (q (q (w 0x284082813c8143 0x15ac275896706fe 0x25cc57888b90ada 0x13d45e4851912da) (w 0x1b743f084810906 0x21a43d88785153a 0x3284435886510c6 0x131c231870900da)) (q (w 0xc29080070016 0x33c00040a18092 0x131c23180a100da 0x286024800b0006) (w 0x403640cf8df6 0x1240508529019e 0xaf2000c00b0006 0x42c0af84a304fa))) (q (q (w 0x1f5c38c809b041e 0x1263f38c15158a 0x26e59c8af104a9 0x32844328a9d08fe) (w 0x118c384870712da 0xc290800b098e 0x3282050c0010afa 0x33e2408a9d10ca)) (q (w 0x22e2082caf105ed 0x2e9c21b856d038e 0x128c2168dd3020a 0x131c2318009018e) (w 0xc2788521000e 0x1f8443186dd0a32 0x15d4383899310d2 0x295423e86cb0b12)))) (q (q (q (w 0x14744b68ca110ca 0x2c00080a10a26 0x10c05a85808217 0x14d404081af0946) (w 0x1d8c2168429086a 0x1d1c08887870e72 0x3bc64c87450e92 0x30642c781ef0216)) (q (w 0x1bec38386cb1332 0x1c263846308fa 0x1d0428c800309e2 0x1b744328a5510d6) (w 0x328443487e110c6 0x284289851d12da 0x26a040c00b0002 0x148404dc96d0e0e))) (q (q (w 0x20424180b58006 0x32844328a9d08c6 0x2c2be80a10a26 0x2c4b98001098e) (w 0x15fc17886d08103 0x14bc3e180c90682 0x374c504853109ee 0x31d40d98205041a)) (q (w 0x1ec443180070012 0x1c8443c886b0f0a 0x2a7423f8b350902 0x4040889710ca) (w 0xc21684c708c6 0x7bc52d822e8143 0x64402282c505da 0x32643a38d490416)))))) (q (q (q (q (q (w 0x360425180a101de 0x118c240847f070a 0x1e143d880070016 0x1b744328a9d10d6) (w 0x131c040889710c6 0xcc460a40a18002 0x3122064cd25158a 0x374c1be80c903de)) (q (w 0x128c102820d085a 0x240838c750366 0x21ac3d8800708c6 0x1b74432872114aa) (w 0x131c040889710c6 0xc27885130002 0x15f428980b48217 0x2d600080a10016))) (q (q (w 0x28452a86cb0b1d 0x444b8865016a 0x28cc3a2413d898e 0xa46c080ef0946) (w 0x42c05a8483027a 0xc23180a109e2 0x1c8454e80070016 0x225c43186dd10ca)) (q (w 0x28600084c70102 0xaa43c5820516ad 0x15fc304823b016b 0x225c435878510c6) (w 0x2d2077c0070e32 0x1c6444b886b0f0a 0xc6c36840b5800e 0xa042c580b50cd2)))) (q (q (q (w 0x21ac3c2819101de 0x1b74432887914aa 0x26a05ac89710c6 0x36dc2be85210016) (w 0x1c38c80030e42 0x11fc5b180e301d2 0x147444b8865153a 0x423184c70142)) (q (w 0x1242988c048137 0x1b441178709184e 0xbb4336842d008a 0x43c6a4820b0946) (w 0x161c11d86fb0136 0x3a405a81ef0b06 0x2d8c59a847f01c6 0xc23180a10a3a))) (q (q (w 0x1d743c287b1000e 0x1c8443c8a9d10d6 0x218c57e86dd10ca 0x42638081112e) (w 0xb82024c00b12e6 0x20600481071446 0x7bc15e827d0f1d 0x83c25182c505da)) (q (w 0x43c6a4820b0322 0x1e4c3eb80810e32 0x1ec429385231b6e 0x2bf436e886b0f0a) (w 0x25ea040c89710c6 0x14c4297809b850e 0x128c106842d1ba6 0x118c004810718ea))))) (q (q (q (q (w 0x262908007098e 0x8340c28b651b11 0x26c57e85750b6a 0x218c29084630137) (w 0x131c44b886b0f62 0x14d429887e68143 0xe0c00387bf0142 0x14c43de80a0816b)) (q (w 0xaf413e80c90e4a 0xb1417681ef085a 0x82c0c8820f0946 0x1f5c38c810f1a92) (w 0x2457e8785016a 0xe0c00383850102 0x219454e8b3508fe 0x1ec443186dd08c6))) (q (q (w 0x4263889710d6 0xc005804900da 0x7bc19b8d368103 0x82c0c882c505da) (w 0x1f9c38c810f1a92 0x24040852f0a66 0x2cd423f83850706 0x1ec43c28a9d0dba)) (q (w 0x225c435886510c6 0xc263846300da 0x12400080070016 0x24143e1809a8013) (w 0x118c29585270a52 0x12429080070016 0x1ec443180030012 0x131c036889710d6)))) (q (q (q (w 0x5f424140818002 0x5f45d588b88137 0x2dd429a810501be 0x4ec59c8111174e) (w 0x15b4275843712ce 0x7544bd897d19de 0x15f40018521000e 0x218c57e8865153a)) (q (w 0x1b444b88690fc2 0x2044b68001098e 0x28600580490012 0x31d43c682251875) (w 0xf5c5ba822302fa 0x10dc4b38b390222 0x25b4677856d09d6 0x1484003800b150a))) (q (q (w 0x2427880490afa 0x295454e886b0f62 0x225c43487e110ca 0x20400084c700da) (w 0xc05085330a6e 0x5400f884e8003 0x2600f88288007 0x5400f801b10b1)) (q (w 0x604180008017 0x32ea024c2bf1a91 0x3644ac406d8002 0x2a7459a87071292) (w 0x32844ae894f10ca 0x148400084c708c6 0xf42036c06d150a 0x34a2040c42d0852))))))) (q (q (q (q (q (q (w 0x1244a140838092 0x1c8424083fd1a52 0x25046508865153a 0x4263846312ba) (w 0x1b42988535000e 0x2bd40b088c680db 0x7c00d817e8143 0x19443298590816b)) (q (w 0x1a0c31e82651802 0xd345ed86f50cee 0x253c06c89488193 0x32446e852b0162) (w 0xddc47f80070a42 0x32ac07588b7038e 0x1b74240847f1282 0x32844328863153a))) (q (q (w 0x118c4af895d12a2 0x1b60368001098e 0x85a058c707141d 0x1c1c41440c981d6) (w 0x38e00e80130032 0x3a643587b114c9 0x740098019109d 0xff4694894081df)) (q (w 0x254c53c83830766 0x2bf434d862708fe 0x218c5e286f5153a 0x2374650834d10ca) (w 0x148400084c708c6 0x148c293852b000e 0x131c23180cf00da 0x5400f8818819f)))) (q (q (q (w 0x42e2758cee820b 0x219454e8b351292 0x131c231894f1942 0x33e29080cf0002) (w 0x22da088c70d12b1 0x12044a080eb19aa 0x328434a8865153a 0x4263846312a2)) (q (w 0x44af806d019e 0x33e1a88cf680db 0x20a09dc5750b15 0x22041c4c708c6) (w 0x852004c0150036 0xeb4251413d8b46 0x1bd46a0819e8287 0x9e40d8869b069e))) (q (q (w 0x5861a88cfa82bf 0x57a0bec6270de9 0x43c0a1415f82c2 0x60e56d88b68287) (w 0x163a0c4c55900d9 0x44a041918c06 0x3cc07c885a835f 0x856000894e83df)) (q (w 0x1c640d9813f0555 0x20c16d8483005a 0x131c2318049057e 0x21ac39687b110d2) (w 0x4fe3aa8865153a 0x104440d8d290905 0x88e2788c150a72 0xf3c409813f101d))))) (q (q (q (q (w 0x131c02484f10446 0x4fe4328a9d08c6 0x6260008189129d 0x88a114c0011285) (w 0x2041eb83d1008a 0x21a43f08865153a 0x88e27585688103 0x20423e86cd05b1)) (q (w 0x1de2040c86b0e5a 0x26c41758c2b066a 0x2524040810d14ca 0x15ac2b684eb086e) (w 0x118c02485570002 0x1b7443587b1057e 0x146426386a310c6 0x6bc114800703aa))) (q (q (w 0x2060c4852100da 0x1fb43ba813d10ad 0x3b407280830e2e 0xcd419884110906) (w 0x29943c682eb0946 0x20409f8535021a 0x155c03684f10002 0xafc23180490312)) (q (w 0x2a7443587b1000e 0x1a8c43186dd10ca 0x2060d784c70452 0x1d9c42b858303f5) (w 0xaac19687130fda 0xb4187815d062a 0x147455f82d90906 0x1cb454e808101d6)))) (q (q (q (w 0x21ac432886310d2 0x1a8c02482bf000e 0x131c23181af0452 0x1b603684f10002) (w 0x2f12040c67f16f5 0x6c05440838aa2 0x5143f38a8709de 0xabc15982a50706)) (q (w 0x23640e08363170a 0x20bc52688b70656 0x1ad46bc894112a6 0x1c24386895d12b2) (w 0x11fc06f802b0e32 0x1c26384630902 0x6f41a686dd11fe 0x1944088413d91ba))) (q (q (w 0xd8c54086771692 0x257445b832b1a7e 0x6f409e85130a2a 0x43c54e88dd069a) (w 0x218c080810d020e 0x46508aef10ca 0x215a09ec06d0452 0x191c19685831c66)) (q (w 0x4fe24182db05b2 0x5400f801b0041 0x62635484fa82bb 0x118c1d3809d0135) (w 0x36d204dc50f098e 0x1b2428688570b06 0x1204241849f005a 0x7ee55f82d917aa)))))) (q (q (q (q (q (w 0x5e210ac13d0429 0x5141b181b104d2 0xd340b0819d04ca 0x23fc46e88b70a8a) (w 0x8a45778101021a 0x75406f806d0002 0x85610a81af01d6 0x1cb454e86dd03f5)) (q (w 0x1a8c435886510c6 0x131c2318229057e 0x1c0d7813d00da 0x4fc6ce413d842a) (w 0x1204241802d04b6 0x1cb454e8abf05b2 0x21ac4328863020e 0xafc351804915de))) (q (q (w 0x118c10a813d0452 0x6bc0368001098e 0x6c082406d800e 0xe00d8002820b) (w 0x1b6036800112bd 0xdfc241802507a5 0x4fe1bf8dba827b 0x1f844328a9d0279)) (q (w 0x77c24b413d90d2 0x856380899283f7 0xdf409f832d03f5 0x36c470341fb86fe) (w 0x347469f8b710062 0x8de19581bd09d6 0xf44196840f07f9 0x21a43f0813f027a)))) (q (q (q (w 0xb42c18938827b 0xb624182db0822 0x256411dc23d129d 0xb407589490306) (w 0x1c0248001027a 0x1c044d08a9d0e5a 0x1f8c299852f0e06 0x6cc43284630dc2)) (q (w 0x1b437382e9093a 0x1a8c43587b1057e 0xb60d784c70452 0x23744ae8237129d) (w 0x37c0758949116e 0xb423f8481027e 0x1b9c0d982e90202 0xafc000852f0a66))) (q (q (w 0x2a7400384630092 0x21ac3d889a110ca 0x8a40d784c70d46 0xb603687030df6) (w 0x51409ec2a506c5 0x34fc30c81750376 0x25744ac88b70656 0x37c05088ff11ba)) (q (w 0xeac04d81fb0906 0x12415f80010a06 0x219454e800708c6 0x1bec43587b11342) (w 0x2cb403687030e02 0x131c35188630dba 0x6bc0168aef020e 0x6f411e409b8452))))) (q (q (q (q (w 0x23744ac894f1292 0x1ec44d080010136 0x1b4381870110d6 0x8a40d784c70d46) (w 0x253c70589488137 0x3ac70a88b712b2 0x2cb404d847f0902 0x1b743808703005a)) (q (w 0x1c4328863153a 0x8a415f86a30092 0x131c231806d035e 0x600089550002) (w 0xb608a81191379 0x15c2024c4531131 0x152c44c406d88b6 0x28630f81b08137))) (q (q (w 0x106c2b8804f0acd 0x13e4c086d30802 0x165208ac1471131 0x226208cc613071e) (w 0x18f40fe41838a7a 0x1be20d7c265064e 0x22620d9c19f1a82 0xeb46d141fb8896)) (q (w 0x19dc34185968453 0x9561a78b36846f 0x22ac4178441153d 0x68c0e381d111a6) (w 0x97e22686668347 0x2942130c5090139 0x4540ce42699216 0xa0e53e856a8503)))) (q (q (q (w 0xecc5a34287941a 0x29f45b842138426 0x2262144ca0d13ae 0x1c1451e42a98a7e) (w 0x28340df82828557 0xa0c14482a88507 0x337a0dfca0d037e 0x504369416382c6)) (q (w 0x50634a861d071e 0x77a141c25b0481 0xdfc1be82af865a 0xa15ecd1b1a42) (w 0x2bf41c342c58a96 0x29a43cf8385058f 0x7cc2ba8b6d05b6 0x7c449042e1857e))) (q (q (w 0xbde59984a085eb 0x8b41c38c81044d 0xafc0f98d0716da 0x43c1094227841a) (w 0x2bf4189849e8427 0x2ba217dca590dba 0x128217ec1f306fa 0x118c3cf86dd179e)) (q (w 0x1b7404e8b22860f 0x346c15e879f0d5a 0x120a15ec46305b2 0x1fe4591848104c2) (w 0x118c3cf87a50dba 0x1ec405b82f484c3 0x127a05bc7fb0fe6 0x1abc04e87e90e46)))))))) (q (q (q (q (q (q (q (w 0x1204241831d0a12 0x77c3da80b7105e 0x96c0f8832d0e26 0x43c15e826105b6) (w 0xafc17e8529020e 0xa0c16d41df88c6 0xcdc402872d05b2 0x9a452885150666)) (q (w 0x14a415f81df0ffa 0x7c415780b683bf 0x1fec39682d905b6 0xeb45a340b7857e) (w 0xe945a342618416 0xa0e2d785ad0406 0xccc3ff87b51c25 0x9841348a510e26))) (q (q (w 0x3b407582bf08c6 0xabe1be81f301ca 0xb1a15ec441174d 0x162c41a882d0f0a) (w 0xb1e15f857503e6 0x1bcc189ccff0349 0xc7632982848637 0xc7e0758ae7105d)) (q (w 0xbf4190c67115d9 0x4fa17ec1f306fa 0xce4134432586ce 0x20c4437433b8a6e) (w 0xcf63fd87f70e5a 0xcfe16f890910dd 0x6921a0c2f505b5 0x35e455783438c32)))) (q (q (q (w 0xd1e63886d6868b 0x234c195834f91b2 0x118c1abc31f06a3 0x25e40f98995057e) (w 0x28321c1c00112b6 0x275c1c18389880e 0x295c59643838002 0x3ac1a843b387a6)) (q (w 0x256c231838305fa 0x34121a8c00112f2 0x14a41348d3f065e 0x118c1418639148a) (w 0x2dec15242698656 0x18640dd838386c6 0x9a408688f71a7e 0xc7c469832b038e))) (q (q (w 0x25e415f893708c6 0x19fc33d8679132a 0xf0c14c43898712 0x13b4080813300a2) (w 0x125423d855704d2 0x71c06f8995057e 0x275c17e80eb11a6 0x44bc846312b6)) (q (w 0x12843278d3a80a3 0x45447b42698506 0x20b436e8269021a 0x34fc0ba860110e2) (w 0x71c46c8051141a 0x37c07588d30656 0xe244eb82fd06fa 0xafc23183510cf6))))) (q (q (q (q (w 0x256c4bc81f3132a 0x307c43840518002 0x10ec3c288310462 0x26ac49a87fb0fee) (w 0x211c1d983a7120a 0x43c0998d2900be 0x14a427682af0202 0x7cc24a847b0aae)) (q (w 0x275c17e80df06fa 0x456231800112b6 0x9a62908d5311ed 0xd8c2b6832f0376) (w 0x34fc32c86190cae 0x9a2141c32b126e 0x35e4687832f069a 0x283408a8a450d6a))) (q (q (w 0x3ac46981c70506 0x1442f289d705fa 0x1c35f84630c86 0x44ca897912b6) (w 0x23f41df89bc80a3 0x4b407c812f01e6 0x42be847b1262 0x24c208ac1c70656)) (q (w 0x275c17e826981be 0x234c19581c7022a 0x265415f8463063e 0x256c4bc81f30afa) (w 0xc1c16d42838002 0x234c08680eb055f 0x29f40df811511ee 0x7cc4ca82bf13ae)))) (q (q (q (w 0x28340ea895b12f2 0x234a08ac0010506 0xd4606f80eb1756 0x28340ea811505fa) (w 0x25e44ad84630506 0x17208ac57d0002 0x299410188f7032a 0x9ac0bb832f1652)) (q (w 0xf9420d862104ee 0xefc2418a5906ee 0xb6c4de833d0f3e 0x4bc09180f30c02) (w 0x1b6406f812d01f2 0x234c19581c71262 0xafc5138463063e 0x25e40f9857d132a))) (q (q (w 0xd4415741778002 0x6fc0ea88f7021a 0xf1c0bb8a0d14fa 0x289c02881150bde) (w 0x7cc2be8995057e 0x146000895b12f2 0xe3c6938c7119e5 0x1a5430885910b26)) (q (w 0xaac08ac5e30af2 0x289c0288a1b13ae 0x41c05b41778002 0x145439787fd0096) (w 0x2a0205bc0eb105e 0x6946bb863f04de 0x65634a893719fe 0x18442f088d903b9)))))) (q (q (q (q (q (w 0x234c15585790d2a 0x5dc1e381df01d6 0x1afc23d8195148a 0x25e44ad8a27000e) (w 0x40288a1b132a 0x2de23180b682ef 0x24f20eec10d0675 0xfc693839f0652)) (q (w 0x18442f085910b26 0x31c20efc5790d2a 0x34fc135c6d70c3a 0x1b6213bc6950656) (w 0x9ae50d869504d6 0xa0e17486e714a1 0x27409f85331659 0x12042878283020e))) (q (q (w 0x296436e87f90286 0x346c16c879f0f4a 0x234c075826b061a 0x23dc04ec1bf04ee) (w 0x5dc0ca8a4503ba 0x1c23180511436 0x26544bc82bf144e 0x350c46940518002)) (q (w 0x19dc231831f027f 0x265415f80510d02 0x44ad897903e6 0xbf4075813e8287) (w 0x256c2318143037e 0x77447b86810cee 0x289c028869b148a 0x44ca8979057e)))) (q (q (q (w 0xcac5c282aa827f 0x1c29480b711a6 0x1a6c522868112b6 0x26544bc8a2700a2) (w 0x274000813f1436 0x1c231813f1436 0x1a6c52281dd11ee 0x25e415f8a2700a2)) (q (w 0x234a028c001132a 0x2760d181c70a2a 0xd5a05bc2bf03b9 0x256c08a8a1b03e6) (w 0x275c2318995057e 0x19dc1c4413f944e 0x45450d81f3027e 0xaac4ad89d7144e))) (q (q (w 0x165a09fc0510b72 0x50e34a8591047e 0x23dc0bbc0b71329 0x197a09fc13f037e) (w 0xa9c31c8d790686 0x28f45f9895a8347 0x4fc52281950346 0x289c49b80510b72)) (q (w 0x286c0ef8a3c827f 0xf1c4ad85d70bba 0x289c028813f08f6 0x8f4501413f92f2) (w 0x8fc2ea823a847f 0x1adc1c782ee8477 0x2e1411fc5930b22 0x8ec34a85790c22))))) (q (q (q (q (w 0x8f448f423b8b72 0x2dc542823a84d7 0x8ec20389888477 0x25240ef887a8477) (w 0xa0c381823a8507 0x8ee23d8051027e 0xabe4a785d51405 0x199432f84570c22)) (q (w 0x9ac13742ef8b72 0xd6c38182ef0c76 0x4fc141823b06ba 0x351a11dc47b00a2) (w 0x23fc2ea89230d2a 0x9ae2dc81e303d2 0x1b5a177cba91979 0x2dc464382fd8d6e))) (q (q (w 0x41219dca0b09d6 0x253c2758b7105fa 0xbbc34a833b0bb6 0xcee5ef894885fb) (w 0x75454280b71311 0x8ec19d870305fa 0x234217ec051027e 0x37da19ec8b70bb6)) (q (w 0x43c08381430046 0x1e9418383770ff2 0x13ac15f82d91a36 0x15f42318a0b1326) (w 0xbbc2dc835d0e02 0x1c0c075830d0676 0x15e417e832b067a 0x144003823b05de)))) (q (q (q (w 0x1a2411f423b827e 0x8fe3088695170a 0xa9466e87031409 0x2894308823f0646) (w 0x16e44a989010bb6 0x14411d89cf124e 0x300c50f423b827e 0x9ac11f81a305fb)) (q (w 0x2902141c5b90506 0x62a183c95f0bb6 0xc1a1a1c8ff0bb6 0xa0c17786951502) (w 0x197c3088a1e8507 0x9bc4af863b0baa 0x16e413582a50346 0x18fc6bb43518646))) (q (q (w 0xd0c189826f06af 0xd4417783070afa 0x173c50142838506 0x11ec14143439416) (w 0x9bc1528aca8507 0x28943088b850646 0x249c2dc89010bb6 0xe2651589530d6a)) (q (w 0x4fc028823b0506 0x25042ea896e8477 0xa0c11f89668507 0x8ec09f80510b72) (w 0x25dc2ed89408767 0x4fc02883b3076f 0x18ec32f43b38476 0x9bc1e4c611054a))))))) (q (q (q (q (q (q (w 0xc8c4818283076e 0x4fc02885b90766 0x8ee11d89710476 0x257c11f85d5143d) (w 0xa0e2dc81a313b6 0x24644ac81df12a1 0xf1c2ef85d90ba6 0x4fc028847b0476)) (q (w 0x254c2ed8a2480a3 0x285411f8a2c827f 0x25542dc85d50bb6 0x1444e88a310002) (w 0x28541e48a2c8477 0x9bc4aa85d50bb6 0x2884496823b0646 0x14451880010b72))) (q (q (w 0x8ec2ef89548477 0x1460288a310002 0x84c62780e5044d 0x2db415f820d05c2) (w 0x256c2318979132a 0x8fc50d82279462 0x954152423b93ae 0x43447b8c010136)) (q (w 0xe1a12ac9370202 0x29543c0883b1bfa 0x7cc2ba87ab0f5a 0x236412a43b3857e) (w 0x6f40df831f11a6 0xecc175810d11ee 0x26540f982bf041a 0x286c4ad846312f2)))) (q (q (q (w 0x8ec52289d7047e 0x2abc33b86f08477 0x6f460086590ca6 0xbac197810d11ee) (w 0xecc10686b51baa 0x25e44ca8a45057e 0x179c50d895b044e 0x6fa113c9d70476)) (q (w 0x25e40bb88f70e0a 0x2bf40c2871a82ef 0x1fd45c0877d0c0a 0x23dc0de83630546) (w 0x3754175832f021a 0x118c2ba81f30766 0x26541068979057e 0x28340ea8286830b))) (q (q (w 0x43417b85210a56 0x1bd414a86408477 0x23dc0de809b06c6 0xc4c557861d0476) (w 0x29140c28a1b0d2a 0x265415f820d02ee 0x24dc2ce846312f2 0x5de1138a3d12b6)) (q (w 0x170451e823f1435 0x5dc4ad85b90b8e 0x25420bbc9d700a2 0x16e44a48959047e) (w 0x172c2e185bd0002 0x5de02881770002 0x20bc08681bf11ed 0x1e9452c87f905d6))))) (q (q (q (q (w 0x83415f82d90f3e 0x256c0758463132a 0xcac469830d00a2 0x253a113c17712f2) (w 0x25644a489511b4e 0x250c45b82bf19ea 0xcac186846306b6 0x170c2e585b902ee)) (q (w 0x14411380010b7a 0x89c00085cb1282 0xccc1a0417780a2 0x1ec44698dd501d6) (w 0x18a42d5883f04ee 0x2d1c08382131462 0x286c3cf82bf041a 0x265417d882d1bbe))) (q (q (w 0x84e2e684630756 0x286c1098ac11479 0x265417d882d1bbe 0x84e2e683ab08c6) (w 0x286c455806918d5 0x89e35a8b850382 0x28f40c28d231435 0xd341b182a3044e)) (q (w 0x2d1c08688f7037a 0x118c4ca820d057e 0x2720c2c5cd0756 0x6f450688f70a56) (w 0x291204ec46303aa 0x1c4ad8213030a 0x6164bc817700a2 0x127c522852102c1)))) (q (q (q (w 0x1e7c47b86dd05f6 0x2d1c16c8101021a 0x17344ca820d057e 0x27407583ab08c6) (w 0x9bc469895b12f2 0x1440c2830d0656 0x204ec93702ee 0x1440bb809d0b92)) (q (w 0x2762f281a280a3 0x9bc19481a506ad 0x6162f3823e82ef 0x280a109c4571a3d) (w 0x282c4e58227830a 0x176c13589328477 0x9560dd813c847f 0x7c00a801b1049))) (q (q (w 0x287c0c289da84d7 0x28642e18a1284ef 0x197c31d826e850f 0xd063cd82a4863f) (w 0x275a1abc6190361 0x23c44c43c98bca 0x23e0ba8179028e 0x4ea1e6c3b31ba9)) (q (w 0xf3e418813b8b82 0x37ea1f3c6b70db5 0xb0633882c30582 0xb821f8c5e119a1) (w 0x19045a442e18b82 0x28635c80a087e7 0x9aa1fac61d0da5 0x1a246e243f78a96)))))) (q (q (q (q (q (w 0x1c9c25043fb8da6 0x104620d8980881f 0x94436b80a10db1 0x104620886d28143) (w 0xb5a213c1830ad5 0x3e45a1442983da 0x7241448346885f 0x1bc4de4347941a)) (q (w 0x9860878260886b 0x33e2049c0390125 0x137c139444581f6 0x111e2a38c5084e7) (w 0x244208cc5e70231 0x74c11144498b82 0x88e34a83f483a7 0x30f21b5c36b1631))) (q (q (w 0xd9c49c425984b2 0x100e2e5840286cf 0x27a236c5d71bbd 0x1a54050409f88d6) (w 0x21600980848143 0x66a24bc21319d1 0x844537419b836a 0x13ce2e08d9889e3)) (q (w 0x2f6a27ac5c1106d 0x170416344f7869a 0xe1e0f98386858f 0xeca042c1d10109) (w 0xcac0d743b38b82 0x120e1be8482835f 0x10f621e80671b45 0x1b5c36c86b906ad)))) (q (q (q (w 0xf3c3d1425184a2 0xf3e1978dd486af 0x375227cc6b7009d 0x1e041c344fb952e) (w 0x1264048450395fa 0x8343d5883905d6 0x143656f8df48a13 0x20e417684990b51)) (q (w 0x3204048450f8f56 0x179c550451185da 0x147e22580148a37 0xf4a297cc810b51) (w 0x10f62ee83d1087a 0x672298c8470c19 0x11645be4533828e 0x25c455848500ee))) (q (q (w 0x1a541a388d302c6 0x7b40f883a51436 0x1c8c16d84a703e6 0x1ebc56f8a9d0eb6) (w 0x2b5c532830d0f56 0x265415f8339021a 0x13044dd8a3108c6 0x23dc29b895b13ae)) (q (w 0x13142618a0d037e 0x1de4bc8a4500a2 0x109a0b1c53d05a9 0x1dc0ea8a0d0512) (w 0x13142618a0d0982 0x130c028407780a2 0x189c2da41bf941a 0x109e03981328513))))) (q (q (q (q (w 0x14dc086840f0535 0x25bc07588c88537 0x15c422b8baa881f 0x130426281c913ae) (w 0x25e407588d300a2 0x11660df807701be 0x15c42b584510551 0x13141958346890b)) (q (w 0x25e407588d300a2 0x1a540df855700ee 0x7c0bf407788b2 0x25220bfc53d04fe) (w 0x16f44a941bf90f6 0x28121a3c90112a2 0x256222cc94f0b96 0x282a253c5c30b96))) (q (q (w 0x254229ac94f0bb6 0x6fe43d81bf0ba6 0x14e64af85cb1455 0xcee5ef8ccf0675) (w 0xe7a11fc23f11fd 0x264a1cfc3d90832 0x15aa2b0c9430bb6 0x131c028453f8a7e)) (q (w 0x9b46e2405180ee 0x25c203bc57907e2 0x28122b3c96f0b7a 0x16f449345699562) (w 0x16f44e7457f9246 0x172450945818ba6 0x2e7a2c0c581139a 0x7940f4893f0c72)))) (q (q (q (w 0x7c00a83748b07 0x270414345878036 0x1a2433d86d6850f 0x165e29e8c868b27) (w 0x166e4ea85c3139d 0x7cc56f8a55067d 0x168656f8d8e867f 0x2a022d1c6b71301)) (q (w 0xec24545a582ee 0x1ad44b28a668b9f 0x24cc2d245ed8d2e 0xd8a2f8cd790bdf) (w 0x94619582510566 0x1682234c4691589 0xe642cc45f38baa 0x6c22fac6970c3a))) (q (q (w 0x107c24442938526 0xc3c18a878e8bef 0x17ee20c83a08bf3 0x2c2a07bc0f71379) (w 0x185608782eb009a 0x102400d801f06dd 0x8a230fc39d0732 0x8a61eb83d506f6)) (q (w 0x7cc002c1ed0009 0x3c21bdc007057e 0x188600387130e8a 0x2ca2312c46b1b95) (w 0x216a19bc337040a 0x2f2316c0f501fa 0x43c5fe40a38146 0xdcc1b789b68c63))))))))) (q (q (q (q (q (q (q (q (w 0x6c00a801f0812 0x8f42b8886108a2 0x19060ea863589ce 0x18040f98b5b1be1) (w 0x193660686d31406 0x21cc328c0df16a9 0x122a329c697067e 0x186412a465781be)) (q (w 0x95636b86d90d72 0x196607080e70e3d 0x17e2330c147195d 0x19840ba45f98cb2) (w 0x37c2fc88c311b2 0xfc232cc30d13ca 0xafc6f846618d2a 0x56456f8da88cd3))) (q (q (w 0xafc532818f0f56 0xce44ad8159821a 0xc340c28a1b132a 0x6f447b81c711a6) (w 0x286c6f78a648cdb 0x265415f81150d57 0x23dc356c9950672 0x19b64ad81bd0cda)) (q (w 0x234c09a80fb02e9 0xce40868159031e 0x5661868995057e 0xc340ac825511ed) (w 0x16c20acc9370d2e 0x3d41ec836f0432 0x2264238848d0912 0xa9431d8da10cca)))) (q (q (q (w 0x23dc12a832304de 0x19b46e081590d5a 0xf244ad81151436 0x1c1449b8a3d13ae) (w 0x132426584c10d2e 0x2c1208ac55b0ac6 0x24dc52285b182ee 0x37c208ac1150996)) (q (w 0x286c30081f306ae 0xafc52289b314ce 0x2bfc38d4357932a 0xc3c0c28a1b09e6) (w 0x26541ab830d062a 0xfe446986430d7e 0x2224404895b148a 0xd5e32186bf0e1e))) (q (q (w 0x18440c2832907f5 0x1424372850e89e7 0x17042ba8df115be 0x13ca287c20d057e) (w 0xb1a279c5e70d2e 0x74430088ab00ca 0x170411681590db2 0xc345b6820d03e6)) (q (w 0x13cc50d89950a1e 0x156c2b1835712b6 0x132c51384c913ae 0x1a140414065822a) (w 0x142432487f48107 0x171c3d18adf0f02 0xb1a0acc20d057e 0xc340738aaf0c02))))) (q (q (q (q (w 0xafc0ac8df11b52 0x28f434b8a1b132a 0x6a0acc3f911a6 0x12244de861d08e2) (w 0xe4c1b68dc114ce 0x29144ad815906af 0x289c0328a3d0e0a 0x132c260869713ae)) (q (w 0x3752032c1150992 0x295409d41158f62 0x179c4a2814c82b3 0x53634b86110726) (w 0x19603284cb12f1 0x256a284c0e70c8d 0x1a5c1ab455b8222 0x158e49b85b086af))) (q (q (w 0x20b4401864b0275 0x83408689a90efa 0x19447b852b132a 0x158c51381f3147a) (w 0x19145c0466d9436 0x13d62ba81f309ea 0x192c2da8aff0b75 0x265410684f50c92)) (q (w 0x7cc2b18bf3144e 0x156c51e83571436 0xb7c1618c2086af 0x2abc18682d70587) (w 0x21d410786010826 0x1cb4028891d03e6 0x1a8c4318afd10d6 0x2ec4656420f8b96)))) (q (q (q (w 0x11c424444139326 0x14ac20945bb8d2e 0x191630e8a668827 0x28641c985bb190e) (w 0x19261e38697041e 0x1924356c5a51449 0x156c1ab870d1266 0x29121abc0650d2e)) (q (w 0x30222adca3d0e0a 0x12222adc55b0e06 0xf441bb85bb0106 0x155c34b88010fbe) (w 0x20e432581588107 0x265410685bf09ea 0x28f42ee8a1b03e6 0x4344ca4159944e))) (q (q (w 0x23dc2958083094a 0xeac51e843f092a 0x191404d4083944e 0x40461880908c8b) (w 0x191437a815f0c4e 0x6f44ca82bf041a 0x5641898cff0106 0x24dc0328a270756)) (q (w 0x275c51e895b0bba 0x156c2b1855b06ae 0x16fc10689928107 0x3d442146499432) (w 0x2446bd8ccc8d5f 0xc4c4c9820d0d63 0x2bf449983ab0c92 0xcec3568d1110c6)))))) (q (q (q (q (q (w 0x1c3449989d512b2 0x19434b83570106 0x8344d440838ab6 0x36a4073838686af) (w 0x1eb456f87811076 0x81a324c2bf0f56 0x191c53487a30f02 0x18c463a871701ce)) (q (w 0x7cc2e085750c92 0x286a323c20d057e 0x26544ad86471366 0xfe44698a271376) (w 0x1afc38788891116 0x191e36f80830c86 0x191c1a2c1770689 0x191e49b80830d2e))) (q (q (w 0x2194252859f0d45 0x1e7c56f86dd1352 0x83466c86a28b3f 0x2a02359c5cb0d5b) (w 0x5344a846c3861a 0x25543c7894903ee 0x844198871f0756 0x29942ff84a5041a)) (q (w 0x1ec436e8afd1352 0x1c351886b10c6 0x5341a341f7821a 0x38407381f71232) (w 0x1b0c0aa82d701be 0x1a5c295810d0b3e 0x1c6c47741f7857e 0xc3418a830f170a)))) (q (q (q (w 0x18f46b28ccc8423 0x2e140a6826f11ce 0x37c40aa88ef01be 0x2bf46ea832f0422) (w 0x21ac43187b10e5a 0x23742e5820d0d46 0x7de15f86b503ee 0x17e45c28da91425)) (q (w 0x12108ca21061a 0x37c40aa82d701ce 0x189410283310422 0x1b744d48a650c62) (w 0x21ac43187b10e5a 0x14ac4a983890d46 0x7dc51086f711e2 0x1c15f86b50dbe))) (q (q (w 0x43435988b6800b 0x1446588b10a56 0x8fc356400587f2 0x236c295810d11fe) (w 0x1bd2002c005124e 0x7de2a58a81158e 0xd3464a8697020a 0xfdc0a68b5c8423)) (q (w 0x5540b080df0a96 0x83c582830d04de 0x4043968c950d2e 0x1a8c43587b105d6) (w 0x53615f820d0b96 0x2bf40a683ab0d61 0x172c10686a310c6 0x7dc005414d869a))))) (q (q (q (q (w 0x325434b8211029a 0x16002834d037a 0xddc491891d11fd 0x102449385bb1366) (w 0x30e2002cc95000a 0x12244c5860106ee 0x219452a89b314ce 0x92434286970d46)) (q (w 0x21d20a6c329034a 0x83e30081f783e6 0x5345c28aaf1316 0x1a5c07789430b96) (w 0x16002898d0d6a 0x53613782c5019d 0x160c2db85e50785 0xb1600c81e503d2))) (q (q (w 0xe2634d8639068a 0xe24002459f8dbe 0x1a5c24a86df0c8e 0x2b5a002c08300ca) (w 0x1c8c2508461180e 0xe260868a650f5e 0x19244eb84f31435 0x286c32488d28c8f)) (q (w 0x275c23084f31a9e 0x8346ea87290536 0x23dc086833912b6 0x2914294808300ca) (w 0xbaa14dc005144e 0x83415f87290c8e 0x14040a944f392b6 0xdbc053819f0332)))) (q (q (q (w 0x1224676848d01ea 0x36c2a7819c814f 0x13cc08080a708e2 0x9bc46981bb037a) (w 0x125419583290646 0x14a449b85570d2e 0x6f412a454f948a 0x1a5c14d854f0c8f)) (q (w 0x1449b808300ca 0x1a5c1a7429b944e 0xa6e14d8994869f 0x14a434b83390711) (w 0x291447b8995061a 0x31e423880a68713 0x17946e08665005a 0x1da016c63b126e))) (q (q (w 0x8a203bc6110bc2 0x15941c083a70a16 0x1a422082bd07aa 0x36c0cc42298bae) (w 0x80c1758101014e 0x6ac11440a78542 0x29c05280db9156 0x1b743ef881f0c4a)) (q (w 0x1e7c3d187a514b2 0x275c03b8a1b1be2 0x6f44ca82bf005a 0x18ec1c481bb12b6) (w 0xc8c13788d3054a 0x1a5c186832b0652 0x14a449b8a311376 0x39c11a402d948a))))))) (q (q (q (q (q (q (w 0x18cc42587170e4a 0x11c33586ed051a 0x64c25284a10862 0x2b7c3ad8723110a) (w 0x1ebc3d881370272 0x434532818f0f56 0x2654023c2bf0672 0x29e46981a712b6)) (q (w 0x26ec32188f7069e 0x167452285291462 0xa6c0168647005a 0x20c0328697126e) (w 0x3a4351402d800a 0x64e086835681d3 0x14e435188631332 0x339c0328a2b12be))) (q (q (w 0x8a638188fb092a 0x1cb416f83770cad 0x21ac43281f310e6 0xd4403b86a3167a) (w 0x155c34b830d12be 0xa36114870300ca 0xcfa141c5df0505 0x1a2c59e848d01be)) (q (w 0x219434b86d71582 0x257c141c2830d46 0x1942ab8229051a 0x124a114c703127e) (w 0x37c406f8a1f0c22 0x1cb44cc82bf02aa 0x257c29c86a310d6 0xa36381830d00ca)))) (q (q (q (w 0xb5c14dc2bf1331 0x2cf443581f30e5a 0xa341a880770d46 0x257c2ab8697061a) (w 0x1fd2146c0650e06 0xcbc13b83630546 0x26641068dd5199a 0x218c3d88785037a)) (q (w 0x28ac29c86a310d6 0x257c2ab828312be 0x24fc114828d00ca 0xd0450f42778e06) (w 0xcbc24e83630c46 0xafc1068dd505d6 0x1ec457e81bd1332 0x14e4351886b10c6))) (q (q (w 0xa0c4af893f1456 0x8a44af828d04ee 0x155c0168703127e 0x16002808300ca) (w 0x26c067826f1609 0x13ca016cc95126e 0xb447b852b021a 0x1a5c1a28995144e)) (q (w 0xfe4469893700ca 0x29ec6f28994805b 0x8a64ad80510107 0x14ac0ca8083144d) (w 0x19402888f70cda 0x20e4ad802d000a 0x1914394810102c1 0x6f453d8159132a))))) (q (q (q (q (w 0xb4002806500a2 0x9bc513808312b6 0x4a40b0402d926e 0x9bc0168521037a) (w 0x2c140418937000a 0x56c0c6402d8ac6 0x1d740d3810d0aca 0x20e434881f10d6)) (q (w 0x23bc46e891d11e1 0x1cb4041815482b3 0x24744c5408390d6 0x18820adc98d1286) (w 0x55430a86250106 0x2540ac815b057e 0x24c64d80bd0046 0x4c4097849106ee))) (q (q (w 0x199421b845d03a2 0x1a1429089b30bd6 0x18f412486f51b5a 0xc8c13781a5054a) (w 0x155c028830d0652 0x21ac39687b107f2 0x246435188630dba 0x8e34b8c9509d2)) (q (w 0x12940c983ab1291 0x2a02041c6dd021a 0x2562011c6970046 0x1b7447a8a250826) (w 0x3bc2958082812b 0x254011892711b6 0x1a8c43588630f62 0x17ba011c4e91232)))) (q (q (q (w 0x1a5c24a80230b3e 0x20e1068ccc8047 0x14842a583f70016 0x2a04137814d019e) (w 0x1a5c48c86a310c6 0x2562748211192a 0x2a04491830d0ca5 0x1a8c23888651366)) (q (w 0x25447f823f0812 0x1ac204acc950d2e 0x1a8c106886315fa 0x129c4ea8b871326) (w 0x25451284e912b2 0xd342f8834d092a 0x1a5c016870d0046 0x1a8a011c00500ca))) (q (q (w 0x2142016c10d16a2 0x149c1e8860f040e 0x17fc666828b0aba 0xeac10680911baa) (w 0x19427489db1332 0x2bf436e89c30c86 0x21a43d887850fc2 0x14e4351886b10c6)) (q (w 0x140328a2b12be 0x25601187030ab6 0x1dc59e829b1be1 0x257c2ab8697061a) (w 0x194443840bd8e06 0x180459e868b0b42 0x2f436c8ac10dae 0x21ac432872d14aa)))))) (q (q (q (q (q (w 0x13a44ed85df1a22 0x257c03285570d2e 0x2542ad80050e06 0x14a411440958046) (w 0xcac05340bd91ee 0x14a451889bb0c86 0x14a40d38046814f 0x5e401c8c9a808f)) (q (w 0x3ec0e38ac10922 0x118402388d31a7e 0x29943d787230942 0x190c34b8339021a) (w 0x26542948a311376 0x23dc05e80a709d2 0x1242023ca4512b6 0x303434586b70c3e))) (q (q (w 0x33343cf8df11436 0xafc34b85cd041a 0x664587819e814f 0x207c31280db014a) (w 0x1e8c3d286dd0fbe 0x1dc50d8df10f3e 0x4a409780a7144e 0xca413788d30376)) (q (w 0x1a5c24a830d0656 0x14a451889bb0aae 0x14453d81bd148a 0x11c4ca82bf12b6) (w 0x1a5c0de8255126e 0x156c04a8047126e 0x1600280650046 0x25c446f8de51281)))) (q (q (q (w 0x14453f84950b3e 0x11e29588de8047 0x8e34b89610046 0x295443288971281) (w 0x15d430083770b12 0x2cc53384890ace 0x69412486851366 0x1afc194890312e2)) (q (w 0x218a04ac6970b3e 0x29cc4a088970326 0x25455786bf11be 0x167c4b884950d2e) (w 0x25840238697092a 0x1403289770046 0x144be870d0e06 0x1b7469740238e06))) (q (q (w 0x1a8c43588630f62 0x33a032c5d5008f 0x240c05a81b10a96 0x325454083290646) (w 0x369435140958d2e 0x25f404a8976814b 0x8c3868703000a 0x90c12383528047)) (q (w 0x140118978812b 0xca40d28248800b 0x124406a82cc8047 0x313c6d440a78d26) (w 0x4ec41a87850e5a 0xafc2e081f3058e 0x2dcc6f840b3841a 0x350a05ec2bf0166))))) (q (q (q (q (w 0x192c27a40db8d2e 0x14ba09dc20d0166 0x5365a382eb0cde 0x28120acc41f0915) (w 0x28344a78a0303ee 0x299c30084e712da 0x1a5c24a859f0982 0x56c2738a1082b7)) (q (w 0x2814059898882b7 0x6364b6894f1406 0x2a04300835d0c6a 0x12542cf869714ce) (w 0x21845ff41958d2e 0x7542b88a8b08a2 0x56e0ad81951422 0x284436c835d0c69))) (q (q (w 0x140ad86111366 0x194c345864c82b7 0x2954435872d0d2e 0xddc438419590ca) (w 0x1a2c30084910333 0x65418686d70db2 0x219452a833f01be 0x6642dd41958d2e)) (q (w 0x368432f8d9f0c02 0x281441885e50c76 0x9bc16b850f0f46 0x1448f830d06b6) (w 0x66615f84c103e6 0x1b6435b86171b3d 0x272c4c481990dae 0x1a5c0ca86a3099a)))) (q (q (q (w 0xafc4c44195800a 0x18c42fc419985ae 0x7de15f8337157e 0x662103c4cd1395) (w 0x269c3d8872d03ee 0xabc0ca41f7940e 0x25b4506894f1406 0x656320815b000a)) (q (w 0x6640f585f51b3d 0x1334351886b0e5a 0x1a2435b85e71396 0x25b43088c0d07f6) (w 0x1dc22c8329061a 0xf3c50241998d2e 0x7ac54283f106c6 0x1ec44c481f71342))) (q (q (w 0x13342ef86a310d6 0x1a5c0cc823b0682 0x253c48f857d0c86 0x28343088d3f118e) (w 0x56c0ca864112da 0x14f4687415b800a 0x66610685be832b 0x11a0fbc10d00c9)) (q (w 0x84608685370672 0x175c0fa83810b19 0x247c2d2818c8453 0x1a5c5088a670c02) (w 0x28340ad8a0b0e02 0x2d5421e418d800a 0x24463a80df0c56 0xafc106863102aa)))))))) (q (q (q (q (q (w 0x2bf4435872d0f62 0x1a8c43487e110c6 0x19bc55d423b8756 0x8ec4c4423f97b2) (w 0x16945028a07134e 0x1a5c540830d123e 0xe4c54785ba8477 0x13bc028823b1396)) (q (w 0xe4c4e5423b88e2 0x8ec26084cd0b76 0x25b4533861d1b3e 0x282c29a894f1422) (w 0x28345058701031a 0xc22002c15b000a 0x1ad4208818d89ce 0x8ee002815b0d2e))) (q (q (w 0x5400f8373136d 0x14f413f861f0812 0x299c30e84e719de 0x122211dc0050476) (w 0x2c44204801b06de 0x13e434580fd01ea 0x754027899d0ae2 0x56c24a869709ce)) (q (w 0x28a027c23b000a 0x9ec20280a380de 0xc8c137845f01ea 0x1c54676848d0126) (w 0x16ec36b80db1b26 0x321c12ac6b708e2 0x15c458886971266 0x2ffa13bc4e703aa)))) (q (q (q (w 0x9dc380893f04aa 0x139c0ea85711622 0x56c11d804f0d2e 0x34b42cd423b800a) (w 0xac4051836e84ab 0x33b4137809301ea 0x1b5c6c980db091a 0x226435b84710b76)) (q (w 0x7542b88b1108be 0x1449b869709ce 0x2262049c23b02b6 0x16ec34586d30c3a) (w 0x24c27287150726 0x8ec0028697009e 0x13e2048372800b 0x21ac39680bd1309))) (q (q (w 0x25a44a586b51a22 0x14424a859f13c6 0x6644c24093800a 0x261453288e88147) (w 0x278c6bc832f069a 0x218c3d88afd0146 0x24c5618d1110d6 0x24e00280511296)) (q (w 0x1c0c38689ef13d2 0x27ac2648051000a 0x144f089c713be 0x18c432c40a380a2) (w 0xcdc15f8abf05ae 0x70c028899f03e6 0x252c10888e912d2 0x1a8c435872d0f62))))) (q (q (w 0x24c4f785d30146 0x278424a89eb134a 0x26140028051138e 0x1bca049c00500a2) (w 0x162c197866f1ace 0x25a430081f301d2 0x2dac474810d0db2 0x6644f1869b02ee)) (q (w 0x174c0288005122e 0x1c044f789850d6a 0x1b7457e809313d2 0x1a8c432886314aa) (w 0x12544d280a31296 0x27ac4f089c70ba6 0x49c00500a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,14631403574),(2,16980287575),(3,67),(4,138553096503420),(5,126458468597862),(6,1805979735667294212),(10,14631403653),(13,14631403655),(15,14631403667),(16,702641815212294172),(17,9408979023553701060770),(22,299612925046756257342188609567),(23,126033025614159698469126149),(24,7969840204543939494021),(25,11544076425),(26,972894627433619589),(35,299612925046756257341651738646),(36,1013429776952729720),(39,8043730787818724704388),(40,16979255381),(43,9076770979996205637767),(44,9076798002144061571207),(50,2454421654342791547861161648398358),(54,1085491219751239825),(59,9335151512112766689469),(64,75566903486297736943493277),(65,8376892688969730191000593328693289),(66,837764648178663557),(67,6936754982421794029713),(70,539803820480350808250998997125),(71,56825896816000436807041144),(72,108202919607636518030991401),(73,139103523373143),(74,139650795937950),(75,389300641935207681905832873525591345864708),(76,128150748948012475185659933),(77,1148540514217484408),(78,9408979020804251000994),(79,129660504112334830194294803),(80,1139536611484385437),(82,299614738804488115303301300246),(83,619044377583625475741936287930),(88,1135030259520774240),(89,3984960646211910934569),(90,14631403572),(91,38386641791581349694840863),(92,9003096605238333579460),(94,6247608631151459093943436681060393),(95,72845455265533977341075596),(96,936845489248256136),(100,725132322269470741),(101,10404368998033204142103),(103,1148550411030225055),(105,7342691439533838475398),(108,1085491220154228896),(109,139104999874717),(113,138549404835953),(116,299612924825390811113144623135),(119,1335350),(123,7859020122464376094840),(130,14631403560),(133,15101313225),(136,131949516300328),(138,15975344272682642743337),(140,1085493418036633764),(157,34155991790806896419971113),(158,8892186430823780860064),(159,1080990362527146086),(160,1139538264443166921),(161,9335097462319832662148),(166,2109625641027444592700024500305942),(167,9076798003793396162695),(170,1387141674270367764),(172,1067471873238474900),(174,119860458913820),(175,631421963775849894883164938390),(176,9408839372927153725590),(177,9408852910117603582087),(179,1351821),(182,703187724824897537175839735820),(187,1148557008704086178),(190,140202632265839),(191,1148541615004549172),(193,1148541615004549240),(194,1139543212245459132),(196,126035128804232467466305562),(197,734156016010969188),(198,15101239504),(199,232751467765222564116929134614),(200,107599010140684363212816420),(201,1022569605757963434224976732191),(202,9408965510005369086171),(205,67101360449850463841599636),(209,9408979020804318355618),(210,140200551743650),(214,9003074083391570215053),(215,631422266376491896438263136413),(216,102266259734690),(217,42374213577184149730500987348122329238),(221,105014904504479),(223,125357748330601),(224,1148550408748392593),(233,123709957939345),(235,123709555343505),(236,534854480019712092008292262036),(237,218259904036963),(238,38386641791581349694816287),(239,9335137995816192082120),(240,89464347885020807342358533),(247,1008892638194090080),(251,2454421654342791547861161648398367),(253,1013429776953188472),(254,76171219038349435975631020),(255,11544076420),(256,15302172804),(259,8265042131474249883735),(260,10921269719486788083750),(263,71633319388158909175210025),(264,38387859353253059605487647),(265,9335137994716411928752),(266,131949919150134),(267,10805313564),(269,11678310534),(270,15436464295),(271,15436406918),(272,126455515504774),(273,139105000005837),(275,76473450430185653370912864),(276,13134536697924534214661),(281,1148550411634647206),(282,11363433064927097757716),(283,1112516666678870180),(284,138554573168781),(286,132506252288160),(287,7261949422343466637973225424478281),(288,37480611392548597035008028),(292,77078356160951919157158050),(294,589428548463732511108972005697780283940902),(295,119989097627488584571437060),(296,76473561187205240235229341),(298,1080990367828877417),(300,37480832969660160073408558),(302,623995533130310267332200071364),(303,8892393620597171101872),(304,217903744076398367667885776903),(306,103915527094429),(308,76473413554704755757129749),(309,119860459274312),(311,139100905914530),(313,1040455223679312073),(316,77078097798411661318832287),(320,549707039669992599514841792632),(322,9408947495607328972962),(323,1080990369707925609),(324,13208945173718607781929),(327,9408947495606255190178),(328,11879637126),(329,860289795288826018),(332,9076843046387410583686),(338,132503634845858),(339,1148550411634221218),(340,1013432525396369528),(341,131949919141985),(343,1026943868463816800),(346,1148555360108077246),(347,65894390187793823386845316),(350,812120101421584147895967621137),(352,487301963811353665401371977905545115148292),(353,51176981748314617029163975789754220550),(354,74357830308926941518127230),(356,103366404595866019574505491),(361,9335178535357113548962),(362,1013429776953188487),(366,1040449725517078678),(368,314467903544966805623409025044),(369,1013429776952729733),(375,131956697145449),(377,631425591254555267487008948396),(378,421971238626495623837783361260723659489286),(379,232759326963785807757710770198),(380,1148550411634589855),(381,562167573757449068208421846165829737422889),(382,1144039658134380649),(383,124826092160020613624643610),(385,127008023060627),(386,1148553159809392795),(387,1144046255204147305),(388,15101264080),(393,1148557008569884834),(397,77078356178969069063225506),(398,9408947495606993428642),(399,626470506366942365417469247650),(400,2109620689267213718252972486721556),(402,262470492295739760873408970758),(406,1842008532686258180),(411,11437553313092724973609),(413,131954818097257),(414,1080949680596918300),(416,9335137994713928704162),(417,8855464099249048592480),(418,9408979022454189777058),(419,126459139006569),(428,123709958054048),(432,257509664014233394802250252296),(434,80273342496835),(435,30225949719762040749342724),(436,125908511531209),(437,32039670540121858879045636),(438,125908377215123),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(445,421967749017621098016838501415330152333316),(449,5071199145442766368475719641850013),(451,7261835529744121302002566739337220),(453,11953940565911115702276),(463,954878033323925636),(464,1026932878649892996),(465,586853704731496090487578239174),(473,93997782959226897801060393),(474,12027664488512367419398),(475,131949516365876),(476,12027736550504854511622),(481,117661167575174),(482,126457260597382),(484,1085495618804056136),(486,257522661737839316826474324009),(499,1139544861982810300),(501,8560262142083443769477),(504,9003096605238333579428),(505,77078356160951372085706926),(506,1139548161054646477),(508,140204712829085),(510,15053020595190753755202),(511,923326993851793540),(513,89464975227449398050234376),(514,986377388634980484),(515,16175079625),(516,14631403683),(519,1026906483659022357),(529,8892362091552025682056),(531,7969714098256210960517),(532,11363464594523139973161),(535,846764701413154949),(538,657605269384102008),(546,86321663098964),(547,1148538315932745878),(548,13134545706772720951337),(556,1035951067718557792),(564,2150150844642001512495154605703212),(566,107598198429891477224464425),(572,1126021967331434643),(577,102762421305909871135760404),(578,8892344072202156761208),(581,118761551593620),(587,5132046386948807711423298992128176),(595,131949516365927),(603,999917878962077846),(606,9408812373322373521543),(632,108210298305266000844955695),(635,77078097884006441846825117),(637,11400551742402673942569),(641,8621046651157975999391358970568708),(642,1013427028107010208),(644,11363649242107862032389),(646,1878104952019501076),(648,2231322579062277784231813463719958),(653,76473561187226685007274180),(655,1013429776953188485),(664,15053101672080754704428),(665,67103463518288104782012566),(666,1080987063992262752),(668,1144040757646008425),(671,1013430327178428575),(682,62871706577752443885592712),(685,17047617633),(688,131949516365878),(692,8486529217774857560160),(699,1085494518890438791),(701,15436906723),(703,1035953269560516713),(704,1035953272043544681),(705,1085495069048594558),(707,15235498188),(713,16980402364),(714,1062977070777794724),(715,9408920465212465315952),(719,9408979022454189777110),(721,9335151511562809467084),(722,1148557009576845474),(728,1148557008704282786),(730,13208364209366676987945),(733,1139531116745236676),(743,972894630655074437),(758,140204712829101),(761,126034981293335217824931860),(763,9003078579843499704525),(764,262463237855265752723526688774),(765,1026935627428962436),(766,1139548161256030396),(767,886468435123296014099766763527),(773,13429734148748914294828),(774,13429788193594314162220),(775,13503584177088541343790),(783,125908712857797),(784,3099179116718851145732),(785,13208413748962578186278),(786,12617996333166656675859),(790,1008923424519667808),(792,11437373169107428777991),(793,13503521126143398363182),(794,1139543211977121952),(795,8560320698775009566884),(804,93997782959210404992327709),(813,13208337187768711503919),(816,9335137998565105508516),(820,11363649245956488470569),(826,7969930299079227113605),(838,139104060145843),(840,1022421581635739802),(853,37885431984442847977926585437865189407),(855,8855396504023824629872),(866,11363577185613537157125),(876,16980476092),(878,3383639),(881,107598235323379625314820132),(890,140203706269886),(894,138546988908657),(905,1751936540138848260),(907,1769950938648330244),(908,1787965337157812228),(909,886396201694690895436865437737),(910,1751958533056086060),(911,1823994134176776196),(913,3514711),(916,255044061096568090691153240086),(917,3514653),(918,3547445),(927,3514641),(939,139104663568468),(940,3547421),(941,3514655),(950,1148541614736162970),(960,3481897),(962,3547433),(965,1783483730447679532),(967,1819512527466643500),(971,33853833920188962826453008),(974,1085493419378811013),(976,257522055762161382530610438152),(979,589428544610069734352581354115625377890313),(980,2924855),(984,3547447),(995,3187015),(1001,3187055),(1007,3481929),(1008,3514697),(1010,1945622115810689074),(1011,14610298737421724516418),(1018,89464348029142593159110694),(1020,3514709),(1022,28413151358217949831938068),(1029,80273342496875),(1036,80273342496808),(1039,3514721),(1040,1026900988382969956),(1042,900800198816596040),(1043,954843394345042004),(1044,1134987379439861884),(1045,1143994578694602878),(1047,102762273731957281459183645),(1048,3481957),(1053,3481959),(1057,1080944183911415920),(1060,963850593599782998),(1063,80273342496822),(1067,1860053722890649650),(1068,1035908187637710950),(1069,1008886589873487968),(1070,80273342496820),(1071,657604719426961424),(1072,9335137989218249908424),(1080,107598382910851808959569961),(1081,126034354072493372836585513),(1087,3383679),(1088,51177427936563469212387987540404125700),(1095,9408924972109419585698),(1099,1693419987123503145),(1100,14631403640),(1101,9408924972109151125670),(1105,168797668231353642107220548741203415629852),(1107,119860458815504),(1113,77077913299467169254400120),(1118,9076798003793396162710),(1119,31133566403654604560826376),(1127,119989023840511190087385094),(1132,139104395829405),(1136,1148540514956050552),(1137,8781695141207319584934),(1138,711649014467035166),(1154,123314344747336099095494722),(1156,16979435581),(1159,8892402627798036652237),(1164,126457259958377),(1173,72544293960492768682025108),(1176,76473413554704755757129876),(1182,139101979844796),(1201,9003056068993060733060),(1215,1044961021792911492),(1216,9335178535360402325708),(1229,72845344589573134576918664),(1234,963886881912594521),(1236,124825059259460919339827222),(1239,228706539602008),(1241,140204713058533),(1242,8412670170691841892436),(1246,80273342496888),(1250,5132068673496845808522334888960210),(1276,1148550411634647238),(1316,954873080286290009),(1319,1008923978503233625),(1321,6383316631413488566420),(1322,3416421),(1324,3383607),(1326,9298185943824139755625),(1327,65892360838755939798630540),(1328,12617996333166656643094),(1329,1396149973036736534),(1330,11437373172956055117855),(1331,140204713017557),(1332,257522057164172478927826354196),(1333,1148536666665402527),(1334,83021986971678),(1336,972894630990553221),(1338,8744711522236567945300),(1339,139104798802156),(1340,13208364209916567396422),(1344,140204713083068),(1345,2555860942180513008015369606545454),(1346,10805313566),(1348,119303454752808),(1350,140202833805471),(1351,119303454752840),(1352,119303454769224),(1353,64987179143083960426365063),(1354,76171551115762207072157726),(1356,2287643992259098345492),(1358,3416405),(1361,74357498236005668642955430),(1362,8523368657784919367830),(1364,1139528917520589001),(1367,1148557009576886460),(1370,954868135906754644),(1371,972894631259349140),(1372,113944653095951862283403284),(1375,1387138925356941332),(1376,139104396026044),(1378,262470492037476332793191841836),(1380,7933005284632488460420),(1382,139104999874748),(1383,1148557009710727279),(1384,9076901584935490994326),(1385,3088693),(1387,26296424243129542303277076),(1388,1148548761964232863),(1390,8560262140434176327816),(1391,3416373),(1392,16980271292),(1393,139104395829436),(1394,1535760461839351828),(1396,217903139613466041255649902612),(1397,119305065381960),(1398,2109620692289638961272484285153300),(1400,10805313588),(1401,117658549485654),(1403,16980082797),(1404,8302007697010540576904),(1405,8302007728899599098006),(1406,3383655),(1408,13171443699621292458022),(1409,1139532766213980314),(1410,140204712829116),(1412,1391646373409366038),(1414,7933005263191206428817),(1416,1139529467276435661),(1417,1139540463466348708),(1418,1387154318989631508),(1419,1148557009711120606),(1423,1387141674270367780),(1426,139654890127481),(1427,1139531116677685405),(1428,1396149973036736550),(1429,107598124629397786098835497),(1431,1085498367650955437),(1432,1148555905367113890),(1434,102762421323925919114084425),(1437,1387177408666705956),(1438,1144039664711049316),(1439,1148538315596882077),(1444,1148557009711120574),(1445,1396146124611698710),(1446,89464237222577360865640456),(1447,1031443076219043973),(1450,1098995421160833093),(1452,9002984003701568995476),(1454,125358956970084),(1455,1085498367650930864),(1456,1022571721747150195846537592854),(1459,631419243840446821342454792354),(1461,1148555360443572383),(1462,89767428043307229095829545),(1463,13208337187767704928294),(1464,1013428677173125280),(1467,1085491219751608480),(1468,1013430327178879136),(1469,75564874335441879278280861),(1471,6936818032816711508116),(1473,1035937873579024425),(1474,1139548160853319868),(1475,8855401035659521876039),(1476,1135023662853726292),(1477,1135017065783959624),(1478,139646366318689),(1479,139654889152566),(1480,8892375604549595537584),(1481,139646366318705),(1482,9408911461310067622054),(1484,8781690634858913120422),(1485,9335065929974206136480),(1486,8892402626148500578480),(1488,9408852906269715513494),(1489,628941852198629024707126280264),(1490,8892371100950437871782),(1491,812120101089506725772176728081),(1495,1139534415213011140),(1496,1080950779504418839),(1498,8892402629995650343087),(1499,117658348609669),(1501,2150190453584585897409895756611588),(1502,812120101642945084477399400456),(1504,9298239956233342033961),(1505,8855391997672062066729),(1507,12617996332616766791702),(1509,138549404885113),(1510,131949784932404),(1511,123709554950239),(1513,138546988916788),(1514,102763306749625409194074141),(1516,103366958029716727928602697),(1518,1148555360443547711),(1519,1080973869852729385),(1520,1134993975838171159),(1521,9261373529272213880982),(1523,9298185943824139460677),(1524,1144052852273913953),(1525,1144032512986611838),(1528,36573843362453022361042952),(1529,125351909728297),(1530,1148557008100319422),(1531,140204712845471),(1532,108202698242201285109932073),(1533,1004420928095117432),(1535,139652608131198),(1536,1148521270884958367),(1538,38085074311364760144543774),(1541,9408965508355497582782),(1542,139105000104165),(1543,9408979022454189424813),(1545,1148521270884950173),(1547,99139259480963673854910472),(1548,107598382910851807147368453),(1550,8523395679932775022793),(1553,9076798001594171465878),(1554,1603340298196131876),(1556,11437229051170506792998),(1558,13208337187768711176199),(1559,13208337187768912715823),(1561,9298163434072474353694),(1564,13134568226422474448964),(1568,1148550411634589886),(1569,8781695141208057897161),(1570,9408924972110828986569),(1571,13135104156977221902372),(1573,108312969494662),(1574,881451090740431394915691765796),(1575,10920940888539839766533),(1577,1040449725718405270),(1578,999917878962077855),(1580,197370458210392),(1582,72846304040972138493558980),(1583,119861130395734),(1585,9076798001594171441302),(1591,812120101569158100485777981445),(1593,13208332683068297371689),(1595,72846304000439192561197192),(1596,1085487370991116408),(1599,9261373541367982907558),(1600,2941239),(1602,9076798001593969721415),(1603,131956026736752),(1604,574473094970082794893887996036),(1605,574473094970082798742581878982),(1606,9408965512754752176350),(1607,69823657410009289765077124),(1608,7564011834922329342097),(1609,9408965512754818957487),(1610,1148557009375371469),(1611,107599010100150317097787465),(1614,11437445226701466550279),(1615,13208337187768711651407),(1617,119860794794104),(1618,1148538315999994054),(1619,77078097884011393944461510),(1620,981886983952621719),(1623,119860996178004),(1624,15827720793143261036564),(1626,138546988916776),(1627,812120101569158107083049582600),(1628,126457260597385),(1629,138546586066984),(1631,57430433512784046031290513),(1632,7785431311700773118084),(1633,103367622112502831582208031),(1635,8389402664),(1637,1130537661184376980),(1638,1022569908321500267456127115302),(1641,9076770979996407218326),(1642,140204713083037),(1643,1098997070764351684),(1645,124523196739434889154707464),(1648,102762421346446116274118676),(1650,8892344075504382976160),(1653,3088695),(1654,1098997070630109317),(1655,15101313240),(1656,1396198901304148006),(1662,123709957996701),(1663,140204712960173),(1664,1396220891536703510),(1665,123709555318985),(1667,38387195256937462955900969),(1668,1085491220153893009),(1670,1139548161054449861),(1671,1148555360108077278),(1672,1693419986250965033),(1673,140202162692255),(1674,2924853),(1675,71939646596776409286623366),(1676,138554572218465),(1681,140204712960188),(1684,15089819494550180372486),(1688,8523368657784919343254),(1689,138546519089249),(1690,1080994217999245484),(1694,119311306784854),(1695,16980476061),(1701,1013430327178428571),(1704,139102651064477),(1705,232759024658503399257558917151),(1706,11363757328498918924308),(1708,1144052852139696225),(1709,139654889152609),(1710,107598235323386772274618404),(1711,648584323548848157),(1712,1144037459044016224),(1713,1080987064260829280),(1716,1080987064395047008),(1717,8560329705974398500998),(1718,1697887299444195350),(1719,1135030259923492960),(1720,140202833805527),(1721,131949784924257),(1722,1031442526463664276),(1724,1148557009375518910),(1725,140200484135007),(1727,963880279541031001),(1730,1148555359906750654),(1731,1085491220154261664),(1733,9408852910117939150934),(1734,1148535559166804040),(1738,86321663099000),(1739,70125667490465569496432773),(1743,123159933714528),(1748,11363649242107862130708),(1749,103367622112502831381028934),(1751,15101255888),(1752,1067448230181314708),(1759,117111478845588),(1760,14295834757),(1762,9003074085041039229100),(1763,9076870067985174806567),(1767,89464348029142593159110664),(1768,9076870068535266394247),(1770,11437445230550093045801),(1771,1008926176989618289),(1773,131949919150132),(1774,212949263467218831024366600196),(1777,119688342168844044039979074),(1779,4990042280206309504225031604060308),(1782,10921215642752396894216),(1784,11363649245956354228265),(1785,126457260597391),(1788,102763306808175503287689289),(1790,107598235323386772274356229),(1792,17613609726801645310645872814238875652),(1796,14610298719827592028177),(1797,132506252288157),(1805,8892362091551220351172),(1809,626434233611084428022173311017),(1813,14610330271413866733609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83443185211999 0x18f44c28d110dea 0x167c5c289e304de 0x27bc4f486b50626) (w 0x1254381870d0bbe 0x13240498695122e 0x27ac0288005138e 0x14400289df1296)) (q (w 0x2bf45b782fa8147 0xeac2ef8d1110c6 0x12544d28969041a 0x26cc4f7894b138e) (w 0x261400280510126 0x27ac04981df13c6 0x57a0adc051000a 0x40408688e90a8a))) (q (q (w 0x35ec3944199922e 0x8340ea8199014a 0x16920ccc94b0bbe 0x6644c241c3922e) (w 0x33fc18981c313c6 0x56c4f4870113de 0x24c34a89c7122e 0x1444f589a50146)) (q (w 0x32ba049c005092a 0x83412640a38a7a 0x2bf44b4815b8f0a 0x279444b886b10c6) (w 0x278c4a589e10baa 0x14448b8093013a 0x27bc4f48985000a 0x277c26587030e1a)))) (q (q (q (w 0x4ea04ec051000a 0x2744f5413b8ba2 0x92204ec00500a2 0x179c0c28dc50d06) (w 0x27a453a8cff0626 0x1afc381870d13de 0x1a542be89df122e 0x14400289ea8333)) (q (w 0x144049809d0332 0x101c049409d800a 0xacc1374199813a 0x33ba0e1c1850426) (w 0x2a3c0ea8b710146 0x1c044f78557078e 0x6644f4809d0126 0x1444f5800500a2))) (q (q (w 0x13ec05e4005800a 0x27626582068127 0x28e0f98c2502b5 0x2b0434483291b89) (w 0x375205ec611181a 0x6f41b1419999d6 0x13a42444207869a 0x83405242138726)) (q (w 0x37c41618872814b 0x3ec245423b83e6 0x9361c98dbe8493 0x93a13bc0fd0d5d) (w 0x11ac164424f820e 0x9c03587330e2e 0xeac2ff83d107aa 0x541b9406b800e))))) (q (q (q (q (w 0x28ac2e489da84f7 0x926274824884ff 0x2cfa141c0fd12fd 0x14c1f1428b88e2) (w 0x113400a405387da 0x2d8417285aa851b 0x174c489429b95fa 0x31c31042a19246)) (q (w 0x283426489d6818f 0x36a42fc8df08563 0x150426f84b48587 0x29a43398aec858f) (w 0xb260f985d706fa 0xb3623784d90969 0xdba17dc67d0969 0x2c54240433f87d6))) (q (q (w 0xd461028e00869f 0xa0e24582830911 0x86a040c6790101 0xd4e2d785ad00b6) (w 0xd5e340868716f5 0x23dc26280b712f1 0x2b945ea40b7932a 0xdfc574438981d6)) (q (w 0x17442c743cf83e2 0x19dc341825c87ef 0x79c0f4869287f7 0x186419486d883cf) (w 0x1046002891a8653 0xe8c24b835f0db1 0x31e41dd84df0ae2 0x175c51e8a2713ae)))) (q (q (q (w 0x16e450d8bf30b82 0x275c0a0889886bf 0x1a5405e8a3d0bba 0x5062dc895b06be) (w 0x77e19d81df1231 0x2c1b782b718b9 0x6c00f8015190e 0x1c044fd435f89be)) (q (w 0x17544f944139402 0x32ba218c94d13fa 0x2ca221ecc5f00a2 0x1a7458b445d99d6) (w 0x125e0f988be8927 0x278458981eb06c1 0x27a45e185dd0f42 0x106403482bf061a))) (q (q (w 0x26145cd84510836 0x32bc4a5889d12d2 0x15ac29d8daf138e 0x103a1b0c1d509c2) (w 0x37c420d84191626 0x3ac0f588b702ba 0x103e15f815505ae 0x9ac380845113a9)) (q (w 0x132635184d313b6 0x103e186832b081d 0x134c5d3837d16b9 0x9ac08288a70c22) (w 0x103c36c8b9b08be 0x21ac434872d0fc2 0x6fa207c4370992 0x5020efc40f03be)))))) (q (q (q (q (q (w 0x754270856b0a76 0x2c4c3c08dec8283 0x1e8416c8a1b0f46 0x28f446982ad01d6) (w 0x1064034830d0656 0x275c5cd84510836 0x5044ad88991156 0x14ec6d782bf03be)) (q (w 0x754270856b0a82 0x114410a414186c2 0x50400189951332 0x15ac2a0853b1b5e) (w 0x376a0a0c1d509c2 0x25f44bc80b508a2 0x15ac29d85410282 0x114c27081d51b5e))) (q (q (w 0x15ac29d8daf016a 0x2ffa0efc1d509c2 0x1242298c870e02 0x15040ef814100da) (w 0x7546d7856b0a76 0x2eba036c47b09c2 0x6c00f840906de 0x50622982e3195e)) (q (w 0xd8431a8b1108bd 0x36bc2b5853b0282 0x1b627081d500da 0x33ba0a0c67714ed) (w 0x19dc17d41df8a76 0x2dc43808898842b 0x75403684e103be 0x77c5b88bff190e)))) (q (q (q (w 0xb8e0ea806d09c2 0xb8c163c69d058d 0x7c2048373056e 0x77c5b880150036) (w 0xb8e0ea806d09c2 0x2d432483391651 0x150c5ae820d11ca 0x386c1af815d020a)) (q (w 0xb8c3218e0b01b2 0xadc1b782c717fe 0x7c00d800306e6 0x1b45b88409002a) (w 0xe0ea84e103be 0x1b4a036c68117c5 0x366036814115a2 0x140aec6ff1485))) (q (q (w 0x12ec27e8552858f 0x16c11942e3896e 0xc5c21442fb93f2 0xdc41b984b486bf) (w 0x103e2698cb686c3 0xeec0f281e90b65 0x2d2214c91b0d3e 0x15c19f44c98a8e)) (q (w 0x1a7c18184e307c6 0x144b5433f8776 0x247c001893a89e7 0x377227ac7030df6) (w 0xbb41738045019a 0x834278865b0806 0x2e62066c7850f62 0x1982278c1e903ca))))) (q (q (q (q (w 0x1a5c0f344f98c22 0x13842b741e788de 0x79e35a81e689f7 0x79a285c3a907a1) (w 0x18dc489450f8d3a 0x7a40f185b90b92 0xe3c30e85988a5f 0x14de34a81e903c6)) (q (w 0x2e122a7c5470811 0x18442cc45638d6a 0x159e0f481e30d2a 0x15fc48981191085) (w 0x4c00e85c90b86 0x162e2ce81e30032 0x22f422384e30789 0x153c34e80190812))) (q (q (w 0x167e07288ce8b37 0x24fa2d0c4670901 0x16ce2ce859b0e06 0x19bc232865b1589) (w 0x228a2dfc92d121a 0x16fc41784810a26 0x55416d82f104b6 0x1cb415f892d121a)) (q (w 0x2bf44328a9d10d6 0x24ca16dc6a310c6 0x24ea178c8d90e1a 0x22d417885bf8e12) (w 0x102c2c582db01d6 0x4c4248a6d0b66 0xf12178c019003a 0x67c25b80a903a6)))) (q (q (q (w 0x92c00c84e10a86 0x247c17889368153 0x6f42ce832f0152 0x6400e884911b6) (w 0x23fa054c01314da 0x2a605481d39baa 0x24dc178c5cb0d45 0x2a452c88631032)) (q (w 0x2a60098019003a 0x14be2ce852f0afd 0x7a40f185e70c6d 0x18a442183c50aff) (w 0x4c00e83a50122 0x12222c5c59d0032 0x17462a485b38c3e 0x1a6440c858b096e))) (q (q (w 0x344c49f84dd08de 0x7400989bd0a5e 0x28c47f458b8032 0x162c2f8c8210bdf) (w 0x21944318a5515fa 0x26f429786a310d6 0x209c00c801d0026 0x744248a6d0152)) (q (w 0x2a646d80190026 0x247a2c5cd550041 0x17bc43545f58e12 0x218c57e886514aa) (w 0x162a2f7c52f0d46 0x4c00e80df088a 0x2ef441244458032 0x122c126805f06ee))))))) (q (q (q (q (q (q (w 0x4c00e84e70266 0x248c22285f50032 0x21a439687e10bde 0x14bc49d86a310d6) (w 0x236c0de82bf000a 0x35b2126c93708f6 0x206429786a3041a 0x64009801d137a)) (q (w 0xafc12681010b17 0x172c47f424d8152 0x245c49b85ef8002 0x162a054c0a9049a) (w 0x209c15f891b021a 0x93600c801d0026 0x744898d750be1 0x295429780190026))) (q (q (w 0x15041e282cc8b17 0x167400c85f50d3a 0xf1c34e81e71276 0x21944318afd0b16) (w 0x111429786a310d6 0xafc34e81e71276 0x14bc351886b0e5a 0x740098827049a)) (q (w 0x13d449f41e78032 0x2a412681e7059b 0x6400e8013137a 0x1a741f980e283cf) (w 0x92c19783391056 0x17bc42480a90b3a 0x7400989bd03ce 0x1ec40e989330032)))) (q (q (q (w 0x24cc2e186a310d6 0x6400e8013137a 0x20ac08c859a8497 0x28c19c81011246) (w 0x295457e8dd505d6 0x21ac43288630f62 0x206410682f10b96 0xafc2ce81e30496)) (q (w 0x79c2f788490152 0x6400e8013137a 0x1a2c1e284be849b 0x24ea1f9c69d0de6) (w 0x24141fe88d90312 0x3b469488b506d6 0x247c20582db01d6 0x61c1f985410a9e))) (q (q (w 0x243408081090302 0x1a8c432859d125a 0x20ac19788250b92 0x4c00c801d0672) (w 0xbac10688fe8313 0x212405482bf0312 0x21ac3d881e70bde 0x93441285c90d46)) (q (w 0x6400e8013137a 0x1a8c43587b103a6 0x26f412688250b92 0x2a600c801d0026) (w 0x38c001870d123d 0x2a6054824a8313 0x1344413850f0599 0x144248003123e))))) (q (q (q (q (w 0x74e00c8013003a 0x13046b841e79796 0x740f3882b0bea 0x74c49d80190026) (w 0x14f45b884088497 0x1bec49f424d8ad6 0x247c48981d5049a 0x92c48d84cb099a)) (q (w 0x2a426081d31276 0x2a648180ef126e 0x1a8a077c5ef1235 0x13d442441e783ce) (w 0x4c00e80910762 0x218c57e862f0032 0x172c42780a903ce 0x7400989bd1032))) (q (q (w 0x14dc2df41e78032 0x138c5d0859b123e 0x16741d283b11092 0x40448981e71056) (w 0xafc43587b105d6 0x248c4de820d10ba 0x20644318afd18e6 0x7400c8013109e)) (q (w 0x3bc48b42cd8152 0x210c08c857f0b36 0x248c16685ab0c56 0x2bf41758c730202) (w 0x78c43588630f62 0x172c10680a90b3a 0x213c15f89bd1032 0x740f3882b10ba)))) (q (q (q (w 0x3be48980130032 0x93648f81d50499 0x13040e9893b0e12 0x172c48980ef0d46) (w 0x79c41589bd1032 0x3be0098019003a 0x26f4266824b1091 0x3bc00e80190026)) (q (w 0x1154309866283a7 0x212442f859b0576 0x210c1ea8dab00d2 0x18ac21584330cde) (w 0x16a408089230c4e 0x1f841758c730b56 0x21a43d886dd15fa 0x74c178886b10c6))) (q (q (w 0x79c41580ef0752 0x213c10685cb057e 0x2a44de881910ba 0x64009801d0b3a) (w 0x3be2a084fa8153 0x4c00e80a910b1 0x140c3d141d38032 0x38a0f3c2bf0f3e)) (q (w 0x7400989bd000a 0x6244de40e38032 0x7400980e31092 0x2bdc2c440e38032) (w 0x46c57d41898cde 0x1c044de424b89c2 0x20ac2a08dd6859b 0x38c20283ff059a)))))) (q (q (q (q (q (w 0x13846cf42db937a 0x26f416d84b50e1a 0x1014166882b0d3a 0x38c1b983ff06e2) (w 0x20a43838898859b 0xffc1668c5f000a 0x122a166c0e3080a 0x1452142db89ce)) (q (w 0xfce2ee8a3c8763 0x123a0ebc45b03ad 0x54166442b81fa 0xb5400f8433990e) (w 0xc641c444458896 0x2954371847e8713 0x8345a5445b953a 0xfe01f85ce897f))) (q (q (w 0x53227ac5491179 0x257a27dc20d0756 0x16ca281c9db0bbe 0x14be34c846f0a76) (w 0x33ba1b4c36913dd 0x1a8c26a8a110a5e 0x266455f8adf10ca 0x37c26e897d0a06)) (q (w 0x276c52281eb13de 0x1374246436986d2 0x1a641b4846f0a5f 0x1a5c5f4436993de) (w 0xda41004537891e 0xda426e803e86d3 0x1064331436993de 0x16262ba8a688a9f)))) (q (q (q (w 0x14ec0ea8b7717fd 0x13743848b251422 0xc441a8458b948e 0x276c1c980b88b37) (w 0x1a6429c85df060e 0x25f2183c95f05fa 0x14e60f580df05be 0x1e7421180711055)) (q (w 0x145f4442386da 0x29141b48a011422 0x133421189da8b7f 0x291c38386a31482) (w 0x5e446b4423800a 0x21ac3968b1f0632 0x9b418389990846 0x7ac10081ff04e2))) (q (q (w 0x59c0ea8005148e 0xfe2738a01007e 0xc1c29c8ad30845 0x7fc46b82710632) (w 0xfc01d80fb0402 0x1452385bf12fa 0x27bc52283691402 0x89467881328077)) (q (w 0x10341c5403f80be 0x8060f9858882cf 0x3172136c53b1179 0x134452242718776) (w 0xda61ca842a860f 0x179c31b868f0911 0x1a641c984c10076 0x2912206c30713de))))) (q (q (q (q (w 0x83458044238996 0x10ae2e085750892 0xb745f581271b2d 0x14e623783bb0bca) (w 0x308a29bc3950a6d 0x123c33b86970b16 0x1e9a2c4cbeb08de 0x22fc41a882d15fa)) (q (w 0x14dc2c483770892 0x11bc51c8a4505fa 0x14e4515857503e6 0xc1c4f784231402) (w 0xbf62068a1f0982 0x1e8c0f3878103c1 0x170406f8da90402 0x14e4515820d05fa))) (q (q (w 0x280418389ef0982 0x103450f81f30846 0x25f44af8999057e 0x10ac1c081e683c3) (w 0x291217ec2bf1be2 0x7860f089db09aa 0x7fa16dc0fb05b5 0x186c12f430794a6)) (q (w 0xe0662c8a7884bf 0xada206c1170975 0xe6424542b7802a 0x236200808c8847) (w 0x2fa215c0f90265 0x2ddc05a40bf88aa 0xe9412541df83be 0xebc1e9424b8122)))) (q (q (q (w 0x14e62a684f68a6f 0x16b42d7805b0521 0x1626680836280b7 0x162e1a586bb0de1) (w 0xd022dfc44d1721 0x3721a0c2b304de 0x13fc34940dd8596 0x123406880d50972)) (q (w 0x15e434f869908de 0x187c30980b881a3 0x32940a783c48173 0xb2e34c83a081ab) (w 0x122c246841907c2 0x13fe00184f287c3 0x170e4fc82fb0785 0x32722e7cbcd12f5))) (q (q (w 0x1a7418d45ef985a 0x17c603883e48637 0x19f42588d0d07c9 0x17fe03a8cc08beb) (w 0x25b230ac70312f1 0x1b6227fc61509fe 0x18a630b86158046 0xc140d886190c29)) (q (w 0xb4c33e869d1606 0x124c31e890317ea 0x2d2182c6b509e6 0x1a7448183050c52) (w 0x18a426440b589e6 0x13cc34e8903016a 0xee205ac4ff12fa 0x1161e883d7008a)))))))) (q (q (q (q (q (q (q (w 0x58e2b881630ad5 0x303a182c69d051d 0xee634e83050046 0x15aa1ebc3c11a61) (w 0x3f401a449395e2 0x132607d8af8806b 0x141a12dc25b0b1d 0x5d2069c48901a6)) (q (w 0x1aec64644ff84ca 0xb4c14e8b168a0f 0x1a5c14ec6b50de6 0x3ac58a882e85a7) (w 0x207454e88230e5a 0x18a669e848c8c2b 0x72400880f90119 0x18be06b81728c57))) (q (q (w 0x99e18082670525 0xa4e25d83dd1971 0x29a20d6c1ad0849 0x13e449943018cde) (w 0x24ec1eec1e301c6 0x18de37d89bc884b 0x24ca166c2cd1085 0x1af45b3464181c6)) (q (w 0x252c028894c8c8b 0x27ec38389fe8c8f 0x193623183888c97 0xcec4ad83f313ad) (w 0xfce22683ec8677 0x244c26a8d71123d 0x7a40548927188a 0x194626080e31266)))) (q (q (q (w 0x10dc42f82bb0181 0x103c1e8805f00d2 0xdf444b88690fc2 0xe9448988ff015a) (w 0x18e42788c450b72 0x2a4493818b0b06 0x64009801d0dbe 0xd2c071893303d2)) (q (w 0x160a060c651069a 0x7a607189330bca 0x84207c1c703b1 0x24ec06f830d0632) (w 0x143c26e8abf163e 0x21240f9872d08de 0x1a8c07488ff10d6 0x240c2c181e90b72))) (q (q (w 0x2ad405489270316 0x4c00e832f0dbe 0x236c07189330032 0x2a60d28907069a) (w 0x42dc858303a5 0x1b7c05480c11236 0x2a60d280e31266 0x1334265824d1049)) (q (w 0x2a426086511236 0x69400e80130032 0x174c2e4818a8153 0x159c32040c181c6) (w 0x62e2bf864081c7 0xac209fc4a7027d 0x14f467741e9813a 0x2161238084849b))))) (q (q (q (q (w 0x84a123c1c5085d 0x75407742138d32 0xac62f385be81df 0x9c2206c4770819) (w 0x139c264427189be 0xb161628640885f 0x23203bc69500ed 0x1a24322408d8022)) (q (w 0xe1e15f8386894f 0xcfa0afc64102bd 0xdf422d433f83ca 0x8062e0820088b7) (w 0x13ea141c6990505 0x134c71144c98b9a 0x28e2e080a289e3 0xf3a0adc5c102b5))) (q (q (w 0x1a2c2fa43cf81da 0x8ee56f823a89f7 0x143e4ec85c91451 0x159e4ae85db147d) (w 0x8e42b883d90b29 0x14406b830702e6 0xefc16682ef0b72 0x15c206bc001027e)) (q (w 0x3cc06b813307b6 0x75427583bf059a 0xafc1c4833d027e 0x1442b384630ac2) (w 0x35e00084c7076e 0x5c14c869b1649 0x4fc17785790b72 0x2c920b9c00100a2)))) (q (q (q (w 0x35c0b982cd02c6 0x35e02881d509d6 0xfec33c8b6b1649 0xfb4090844b04ba) (w 0x1d407c83970266 0xcf406b8011001e 0x159c2b082bf0712 0xbbc09f83b70af2)) (q (w 0x131c2318051092a 0x75427580010b72 0x541b889f881af 0x4865ff801f0036) (w 0x35a09fc6bb0329 0x6bc1b140d7880e 0x28742ea895c82c7 0x4842e98b5c82e7))) (q (q (w 0x4fc597845104d6 0x91436f85b90c72 0x30448941219232 0x35c48c80008183) (w 0x170c15381fc832b 0x14424a81950c72 0x48436f80c10b72 0x419d800101ae)) (q (w 0x177c4ae40c181ae 0x35c37d812193b2 0x4281800100a2 0x2812060c0c101ae) (w 0x8aa0caca030892 0x47442d41af9852 0x178c55141fd822e 0x1a8a11cc69f0af2)))))) (q (q (q (q (q (w 0x94534424589a6 0x2c7c11681e7004e 0x15d415f820d16da 0x150c2b5402583e6) (w 0x25641e68a24804f 0x257212ec9931432 0x59c1e94299800a 0x6d4299416787aa)) (q (w 0x3044ff41b58a96 0xbbe27384e113da 0x373a183c5d70f41 0x19bc658433b8bae) (w 0xe2603a842a867b 0x2ba21dbc83b070d 0x30452143218642 0x283c6ac8a42877f))) (q (q (w 0x346450743bf877e 0x86c2c5800887b3 0x18e434d893b111e 0x172c51482fb0466) (w 0x25742b381730242 0x4865218001077e 0x1bca0b9c38503cd 0x2afa1dfc6bb0a96)) (q (w 0x20a21edcb1f0bf2 0xc921fdc11d022e 0x121c240846508ce 0x11963378b348857) (w 0x15aa240cc970a32 0x25b20bfcb7702fe 0x19bc11444938926 0x15cc6e3822c898f)))) (q (q (q (w 0x7d62eb822903ea 0xfc2114c39b0915 0x19c63743f18d32 0x19c1d281f48a07) (w 0x13cc2e740678a06 0x109e07c842683eb 0x1c344bd80b512ed 0x2d64b689790e12)) (q (w 0x5fe05a84e702fd 0x25ac1acc54106b1 0x25e40bf89690182 0x13840ef417f816a) (w 0x25aa0efc0b509e6 0x139c27089690182 0x25f2279c0b512f2 0x2bc40bf81df17a6))) (q (q (w 0x5fe05a855712f2 0x7d20efc4190915 0x124a0fac97902fe 0x7d42a0855709e6) (w 0x4ca05ac0b512fa 0x1c0405a41f58236 0x2d64bc817f12ee 0x6ba0bfc70915e5)) (q (w 0x6be10287b10f0a 0x317c2288b110c95 0x21844ff44938ae2 0x280438086fb13f6) (w 0x124c2388d4b0eda 0x13046bf89a513e2 0x352c3b6841289e7 0x104e249840708e2))))) (q (q (q (q (w 0xddc4f980df0401 0x11c42dd89b3091a 0x27d415f8c5f0d2e 0x2d41a28987129a) (w 0x27fc4fd8697192a 0x1c0c384870d1402 0x130448d841313e2 0x8f4527441389e6)) (q (w 0x10f2281c4f30826 0x27fc5008b71049a 0x140c4fd87070e02 0x13042798413149e) (w 0x106c1268c5e8827 0x13ce53384e50ae2 0x552281c3c71b19 0x2314186851981d6))) (q (q (w 0x1a54299ccd51502 0x1cb405a813b13e6 0x25344c3824510d6 0x280428189c90bb2) (w 0x1c3438389ff0e02 0x934249454b93f6 0x152c249c9dd09ce 0x1c343808a0113e2)) (q (w 0xdf4438454b93f6 0x2d434a860113e6 0x219452a85a50db2 0x2c144ee894d048a) (w 0x91648d89f502ee 0x140c4e485d90a96 0x1c1c38089ff1402 0x2722281c9fb0e1a)))) (q (q (q (w 0x68c2dc85e5048a 0x27ca122c91b13ea 0x2954236854b9366 0x2d44ee82f110ca) (w 0x9144e48635129a 0x16d4066860e8ac3 0x2bf46fe8c730c46 0x21ac432886314aa)) (q (w 0x268c4a6820d05e2 0x70c4ee89f30aea 0x246c2b083c709e6 0x9144c386df0c86) (w 0x3342e5894c819b 0x1c4444387d3048a 0x1b7c28186430826 0x2d2066c6bf0aae))) (q (q (w 0x2d2122c37d10e2 0x277424880df0be6 0x26bc4e48a55048a 0x6946c286790d16) (w 0x2534300861b083e 0xa9c4478663037e 0x11444f9891b0c72 0x261c05180b4837f)) (q (w 0x21944318a5515fa 0x27cc4a682f110d6 0x104c28181bf13ea 0x31cc6178a82837f) (w 0x2bf41178c970b6a 0x2194431878514aa 0xbc4106806910d6 0x15d42de89c9129a))))))) (q (q (q (q (q (q (w 0x27d44c3889f08ae 0x14f409f8d090ada 0x27dc0df8c5f09de 0x140c32184131346) (w 0x27cc06689ff0dbe 0x91618c8154837f 0x2ae435144ef81d6 0x46410482b089e7)) (q (w 0x6d46c38c5e8413 0x1b1438c45618a8a 0xcd408181090f16 0x23142b088eb0662) (w 0xbac277835f0202 0x21ac3d8872d1baa 0x268c4fb82f1041a 0xf0a2b0c0b5057e))) (q (q (w 0xa9c4fc82fb173a 0x246c2b089f50c72 0x15e42f083528787 0xbc22b0c69b0c72) (w 0xd2c2b089f50332 0x253405a83c3065e 0x27fc0df8493130e 0x3362098503019a)) (q (w 0x69413786190db1 0x1a8a0ccc91b0696 0x28c2a541bf88ba 0x21944318a5515fa) (w 0x172c05a86a310d6 0x25344c38d7913ea 0x27c438489ff0332 0x28e2818413019a)))) (q (q (q (w 0x2314075863513b9 0x1dc0e18b82819b 0x21943518431129a 0xcac066815515be) (w 0x2b044c3891b061a 0x1a5c66580da80ef 0xdf470589c881b7 0x21c41bb80db13ba)) (q (w 0x37c0668d3f0c02 0x21943968a551b52 0x27cc218889710d6 0x261c15f894d00ee) (w 0x1bec4f889ff016a 0x140c0518a010e06 0x28e0ea80778826 0x1a8c06f84c10919))) (q (q (w 0x2954396886502aa 0x4ac24440cd906a 0x33461c83770922 0x8c2de8685130e) (w 0x2a0430089f5061a 0x246c34b8a67068a 0x26cc4f980b500ee 0x28c4f887031402)) (q (w 0x36e29980b4819b 0x4ae4fb815b1299 0x6940958d7913e9 0x19dc01186d90c32) (w 0x218c3968afd01b6 0x2d448d86a310d6 0x293c4ee89b313e6 0x16f40d189f481b7))))) (q (q (q (q (w 0x3344c380db0b72 0x280448d89b313e6 0x28e05189f10e06 0x2bca066c0eb19c1) (w 0x1dc05189fb0e1a 0x28c0bf89fe8147 0x13645bc407780ee 0x1a6c35d86f281b7)) (q (w 0x5fe28a89ec8257 0x6dc0b78cbf04c9 0x6661a4826482df 0x27b20dbc11d07ad) (w 0x141a0e1c9ff0242 0x5cc10043458a8e 0x15920b9c2bf1b52 0x19e41c143498c2a))) (q (q (w 0x6bc3f243838cfe 0x4346f88c050d8e 0x182407682eb03ce 0x2cc0b983b3079a) (w 0x7cc10685750b82 0x8821e1c2bf08c6 0x11e456443d7852e 0x321a209c6bb0a8e)) (q (w 0x346451e44318a8e 0xeec2f882cc88bb 0xb3223cc4e30606 0x12461c4813300e2) (w 0x1a7455484311845 0x1a742a388bc8863 0xc4c143825c8927 0x10c44f48641065e)))) (q (q (q (w 0x27ec4ea83bb0ab6 0x97651e845d000a 0x289450c82870701 0x9745a486270446) (w 0x1ad434e83a50776 0x321c21889e909a2 0x27ec271855b0926 0x275451e845d000a)) (q (w 0x36620d80d884bb 0x17fc06c84fb096d 0x321c12e84bb081a 0x1a7427186410926) (w 0x144fd89d50ab6 0x1cb428c40d988ba 0x21ac18688d104bb 0x106c35186d91a7e))) (q (q (w 0x27a41f285b909a2 0x27ec554839115ba 0x138c6528c87000a 0xa1e03a800513f6) (w 0xa1c1dd84b31919 0x36408e8117059a 0x27ec2ad869d0d6a 0x275451e845d000a)) (q (w 0x112c1a28c8681b3 0x2c9450580ef0d3a 0xa1e50580030776 0x33ba189c0051649) (w 0xc4c5b884318b2e 0x13ac0ea828713f6 0x1bec51f42879416 0x42c29d89fb000a)))))) (q (q (q (q (q (w 0xc4e275824d1482 0x2c94077844b190d 0xc4c06b89fb0006 0x1c413b40d79416) (w 0x112c1c683e50916 0xc4c06b89e9190e 0x36450584eb050e 0x264c05a89d5147a)) (q (w 0x17941dd83ea81af 0x97e15c825e81b3 0x9de50080c113dd 0x278a143c5e50851) (w 0x2dda189c9f50182 0x199a214c1d509ce 0x11762f086110682 0xacc152826516fd))) (q (q (w 0x145c46145038372 0x1405145338a26 0x152e00289f08147 0x15c2095c53d0255) (w 0x11946ae456788a6 0x1e8c4188513099e 0xc82232c7a50ff2 0x2caa164c2c90cde)) (q (w 0xb7c41887a5067a 0x7cc18c80eb0132 0x7cc16440998a3a 0x29a2164c37d0bae) (w 0xdca190c2bf03e6 0x1be099842700de 0x7cc6d48d150321 0x8a611480148323)))) (q (q (q (w 0xcf608783ad0949 0x38aa1d6c11d0599 0x2d343fa80630b3e 0x1cb41af8b3b06a2) (w 0x39407688350f0a 0x1c301819107ee 0x175c0f9837d057e 0xeb61d68c8e8323)) (q (w 0x1cb40d786310585 0x7cc15f80070f62 0x1c18b859a8587 0x323a16bc2d707ef) (w 0x1f721d6c3ad022e 0xfda213c2bd08b6 0x123228ec0e501da 0xdf44a5457f88e2))) (q (q (w 0x147c1f545839292 0x112c16a827a8a3f 0x13e00a804e84f7 0xb5600f801b0865) (w 0x2e52219c1cd0acd 0x6c027444b874a 0xc061808ae8809f 0xbaa2b3c6410b49)) (q (w 0xafc3d8872d05ae 0x15ac29e82d485af 0x1a7428344338866 0x1a5c069848c8a0f) (w 0x10042d140d38d6e 0xe140fc8a688b17 0x151c30f8d34870b 0xa742f684890046))))) (q (q (q (q (w 0x1a742378acd14ce 0x1ad40028697129a 0x256c65d829d91fe 0x1c24090459792be) (w 0x168e4ad80510b37 0x254c1a383a50701 0xee46878627042a 0x2e144a8895b162e)) (q (w 0x1a7447f80230d6a 0x327c2f7836a842b 0x16142c1888f12a6 0x20bc24385650cde) (w 0x2a7457e881f03f2 0x218c4348ab90f62 0x23fc4aa886b10ca 0xafc28a895b09a2))) (q (q (w 0x7e6205894b01d6 0x16e41c0c1a3068d 0x151c08281f90d46 0x2e144a882150a42) (w 0x2d438689590046 0x1ad45fb88dd034e 0x253434e8cc712ba 0x165c4a584d10b46)) (q (w 0x8564ad895f11fe 0xd1c25680230309 0x25740d186471232 0x16e4386870912b2) (w 0x11ec26088ff0d46 0x191c2cd41a392b6 0x246427183b9929a 0x199a2c1c95b08f6)))) (q (q (q (w 0x22445c282bb0bd6 0x110435a80230c2e 0x1c242b2895d086e 0x23740828949034e) (w 0x12b42a6854709c6 0x23fc2c18001129a 0x207c29085150982 0x12b64ad81a310d2)) (q (w 0x25440d381f90169 0x151c4fc88dd020a 0x148423d84ab0a9a 0xefa0fcc4ad0346) (w 0x223c46e8105069a 0x7e44a684ed1986 0x155c47f84ad0d36 0x218c36e852108f6))) (q (q (w 0x256c088895b0346 0x11ec1dc895a8223 0x254406680b48347 0x1454384895d19fe) (w 0x256c3868959060a 0x2a7408881a311fe 0x138c4a440cd90ca 0xe02066c1a3019a)) (q (w 0x16e4384895d19fe 0x256418280cd0d46 0x23fc08881a30e1a 0x2b32066c4c112b6) (w 0x25644ae86b50046 0x256c47f870d0e12 0x1c2414c41118d3a 0x252c4ad8111129a))))))))) (q (q (q (q (q (q (q (q (w 0x3364af8215019a 0x151c36c86190609 0x1c344ac8ae3020a 0x23fc1fc832b0c8e) (w 0xaec2aa411192b6 0x44465d41a38396 0x256c4af80cd116e 0x4461528c12819b)) (q (w 0x2572066c0cd1285 0xd644a641cb8e0e 0x3344a7895b0182 0x33454441f992be) (w 0x72a14cc1f9042b 0x7e44a58299053a 0x253c0ea895f12b6 0x19e466541cb819a))) (q (q (w 0x85623d821483f3 0x2ddc082853d0ad5 0x253c10a81d50533 0x72c4ac895f019a) (w 0x41409f80d4842b 0x1a7427080ef08a2 0x252c060894d0a82 0x3344a7895b042a)) (q (w 0x3be0e5895912be 0x257c0ea84eb0531 0x253c0e5895901de 0x179447140cd819a) (w 0x41608082dc81df 0x3320e5c7030199 0xe4c14142158df6 0xc65a428389d2)))) (q (q (q (w 0x144a6895b019a 0x3364ad821512ba 0x33606681cb129d 0x72e31e8bb50de1) (w 0x352066c0cd12b5 0x1a6405c40d58a8e 0x85618c80b48173 0x275a14cc11d18a5)) (q (w 0x2de4fe8a45016e 0x44c19883350f1d 0x36006871f0e9a 0x1652089c33305e9) (w 0xa7630986670832 0x339422282730a0d 0x15c217ac5410ade 0x7ee26f8b7903f6))) (q (q (w 0x11e21acc69d18c5 0x1b621c0c3bb0cea 0x5dc36c43b98836 0x3152222c9371486) (w 0x1ea417444798a9a 0x12ae0f982bf0b1a 0x2d3a07bca7101ed 0xed45fc44ad81fa)) (q (w 0xb9c3388bf889db 0x21ac43187b115fa 0x1aec2a386ee8a0f 0x89c50745558d3a) (w 0x14409042279396 0xb9c2f7800c80a3 0x486339846705d6 0x242233c20d0a0d))))) (q (q (q (q (w 0x119c57e832f02fa 0xb1c522417d90c6 0x141e2eb845a88cf 0xd3a2c1c32702f1) (w 0x2ca21a7cadf153a 0x42417541818302 0x60417545858416 0x313422d4181857e)) (q (w 0x16422c6c37d14aa 0x16461c786130bce 0x1c4271811d0265 0x3e407983fe8b2f) (w 0x166e03b89fc81e7 0x168e2f3828d07d9 0x99e5a482670cbd 0x36a4224802b070d))) (q (q (w 0x144fe402b857e 0x283a2ddc0a30b6b 0x13a468c87070612 0x28322dfc3c701ae) (w 0x173e274870b1a06 0x290a2ecc1551329 0x187406b85bf0b9e 0xfb42f3804f035a)) (q (w 0x13a41c98699078e 0x62c2ff84710d1e 0x35cc50641ad86da 0x9ec14185e71486) (w 0x62c1b68471035a 0xf643848d628727 0x6b413d82830bce 0xe4c1b684710316)))) (q (q (q (w 0x62c23785ba8317 0x6b66b18a0e8317 0x14a0c5c18b0425 0x283a029c01b089a) (w 0x13a109cd5b1ac2 0xec2027c47308e2 0x60c2b7427b8e16 0xa6e1d5829a8507)) (q (w 0x96a1b6c59f0855 0x167c422425b84c6 0x2b4c55f43938c1a 0x1a406643b18d46) (w 0xfb600180a287b3 0x10ae1f680030b69 0x2992238c61d05a9 0x163443945bb8662))) (q (q (w 0x14cc0bf88d48b7f 0x2614060898682ff 0x79c58f45339312 0x13602683d283cf) (w 0xf921e9c34f10c9 0x1bec41545cf851a 0x107c20d83e48bb7 0x16dc14f80aa8bc7)) (q (w 0x151c0a8405d80ba 0x32045fc41518a9a 0x45c08e89bc853f 0x133c1be8426822f) (w 0x175400044278bae 0x9da2f6c821104e 0x30405b45f18df6 0x17ce38389e8816f)))))) (q (q (q (q (q (w 0x272a05bc495016d 0x286a2fac9df0316 0x27e410945f98316 0x1836384885a8c07) (w 0x606395818102d1 0x212213c1f3084d 0xe1a042c243015a 0x2db441680ed15fa)) (q (w 0x36ba056c46d05c2 0x2714369438788a2 0x262417e8a0288db 0x18563378bf88c1f) (w 0x1e7c3d28a590301 0x367c2fb8a668303 0x9643fa45f78926 0xeac3018a0484b3))) (q (q (w 0x7cc50186bf074a 0x31040be8a048c07 0x6fc19781131422 0x1c4c3e48167044a) (w 0x127c2518521020e 0x1c0f881f30c06 0x218c36e85df140e 0x1ec431888690fc2)) (q (w 0xafc2668d1110d6 0x1324627824e893f 0x23b230cc007041a 0xd8c609832f01d2) (w 0x2814109891f054e 0x1e2c46381c70c32 0x2c7c59d83db061a 0x281c0038abf035e)))) (q (q (q (w 0x18c43c285df0d7e 0x21ac396835f0f62 0x186615f84cd1a22 0x6fc08985c31421) (w 0x2fe40b38a05044a 0x11ac38986030f92 0x7cc24f8a030cde 0x1f84318861903e2)) (q (w 0x218c43487b115fa 0x13340008d1110d6 0xafc5038007092a 0x367a089c5df078e) (w 0x8962f0816796be 0x23b410b81030b11 0x231c3a28c1301e2 0x2cec2c683190e3a))) (q (q (w 0xafc6d481f3140e 0x2a2078c669061a 0x283434e8b490652 0xd7c078446b8c72) (w 0x29543f08067035e 0x21a43d887850e5a 0xafc688886b10ca 0x19e0f98a0d0bbe)) (q (w 0x3c630d81df0cc5 0x123433c8d850152 0x367c23781b70c5a 0x283426084d313be) (w 0x18e448f82a70aaa 0x262403380b4893f 0x11ac50780cd0d36 0x127c15382251406))))) (q (q (q (q (w 0x15546cf888f1396 0x2d2033c91f0c72 0x283426685d301d2 0x27c41a688ed065e) (w 0x311a112c98900ce 0x334157835303e6 0x2d453187ab14aa 0x272c2f2865f0c02)) (q (w 0x1a6c31c857d044a 0x2834197891f054e 0xd34476810d0696 0x8964c4806713e2) (w 0xd2c11285611405 0x247c1538166844b 0x1a6c11286f10d76 0x4344d441678c72))) (q (q (w 0x262408980b4844b 0x272c2a58a0f019a 0x19c4f881670bca 0x9742fa4067941a) (w 0x940488a03107e 0x59e4c48a11019a 0x59c06680bd0c1d 0xcac46380b5061a)) (q (w 0x9bc31d8a050c4e 0x18ec22c83a5123e 0x33205ec91f04de 0x2b746cf416789e2) (w 0x179448f84fd0bfe 0x15d463984ec84bb 0x1f1c0118227055f 0x1c4450888870d3a)))) (q (q (q (w 0x190c05a8dd50672 0x1eac2a586bf123e 0xd4e00281091072 0x124c34a83f51b3d) (w 0x4ec5088a030d6a 0x152c05a8dd50672 0x2a441a98a0b0f56 0x2b3a1a9c0050202)) (q (w 0x19c450885a70d3a 0xbb4175832f0672 0x1eac106854b06a6 0x15246cf42ed9072) (w 0x2aa406982b686a7 0xd8a069c3bd08de 0xa406342b7834a 0x11ae2a382d4818f))) (q (q (w 0x754126853f0129 0x17946b5409589ce 0x13b60b38824893f 0x2084002884909c6) (w 0x1b418685fc89fb 0x3b408081e70976 0x2cc0b98b4b0c02 0x127c005820d0766)) (q (w 0x13f4427816704d6 0x144248375059a 0xffc202837306e2 0x2e066882103e6) (w 0x1a5c0f3c4dd0911 0x14424800b104e 0x146a005c36f06e6 0xa1c0e9426b8d2a))))))) (q (q (q (q (q (q (w 0x127e24a836f059a 0x15c41cf864f07e1 0x75434f8ba50b5e 0xdd416681d309c2) (w 0xfc61b781e51896 0xb341f885e103a5 0x17ec6d743f186de 0x6321f8c49f07e2)) (q (w 0x4fc0e9449f8832 0xb3424f836f0812 0x102431b882a8813 0x24da204c42b1052) (w 0x212420488270182 0x3321f8c36f07e2 0x24f418680b510e6 0x854010440986ee))) (q (q (w 0x10240e8882902f2 0xaf418680df10be 0x1f840668df11b52 0x21ac43288690e5a) (w 0xa8426a84210d46 0xafc4de88250742 0x74c05a884f050e 0x216c1b78377059a)) (q (w 0x20a210ac82107e2 0x216c4de80050e12 0x74a10ac21507e2 0x1c241b78215084a) (w 0x8564de83f110b6 0x1a5c208846f03cd 0xa864148215122e 0x74c4de828709d9)))) (q (q (q (w 0x8540718821016a 0x20a41508051059a 0x26f4414800b01c7 0x13541d84287816a) (w 0x50c41281eb0b72 0xa1c13586110b32 0x13744278b5901be 0x2d44de80051092)) (q (w 0xdd4166842b10b6 0x50e4148697042a 0x1a7401185630015 0x10f416687031056) (w 0xffc41484050286 0x10ac42d400b81c6 0x101444c88290016 0x38a005c0e307fe))) (q (q (w 0x1c0c16340e3803a 0xa1e2a08d8a8287 0xd4a13dc70d04f5 0x32405a42a18a86) (w 0xb1e34e83448193 0x117207fc0ff0451 0x13945b8422987ba 0xd4e34b858a868b)) (q (w 0x68a06ac69d01a9 0x13a41b441a388aa 0xbd626f82f486d3 0x324a1b7c4e11ae1) (w 0x1ad418d43dd8696 0xeb632083ac8637 0xe021f8c3970b45 0x3c042438189c6))))) (q (q (q (q (w 0x20e2e68082810b 0x10ca0b7c19902dd 0x3b41c24199839a 0xe1625484fa839b) (w 0x1ba012c5c10049 0x6e41c1406f838a 0x101634b85668707 0xdea204c69708d9)) (q (w 0x1c006437b83e2 0x104637d800a801b 0x2d2005c00b0169 0x1c2400544259696) (w 0x1bec34e882a8867 0x117637d800a887b 0x12d21c1c1bb0705 0x125434e828709c2))) (q (q (w 0x2c38489bc850f 0x1174143882a88db 0x216c1ff837306e2 0x2c7a143c9bd08da) (w 0x329a1b8c86b0e5a 0xdbc42443ff8d36 0x2c2ed800b0c1a 0x20840c5882488bb)) (q (w 0xb02236c5d50bbe 0xb7c16c823503e2 0x84247831901be 0x10cc42d82db09ce) (w 0xdcc1d5872d15fa 0x74c42c886b10c6 0x258c26685e10d46 0xd940c58699104a)))) (q (q (q (w 0xdd410a82cd1016 0x1174066846d0016 0x21ac161884e846b 0x11b440584cd0d46) (w 0x8d4410845d019a 0x8610a82db0042 0xb3401084071049 0x8d614b821a8043)) (q (w 0x2d400580210c19 0x345c32785708043 0x8e42f081d50b2a 0x13840f181e503a6) (w 0x216c0608849050e 0x85416688210866 0x78e010882706ea 0xdf468885bf10c9))) (q (q (w 0x74c138882509a6 0x209c10a82cd0016 0x212405a81f30baa 0x840f1857d0bda) (w 0x10442a0882a83a7 0x79421e836083cb 0x2d400584e103a6 0x78c2be85ed1092)) (q (w 0x10c00640218042 0x2c010860c8087 0x8619c8a628017 0x2e4de800b0199) (w 0x74e151833b0199 0x1dfc031804d0459 0x59405d404d8fba 0x24c452140bb8356)))))) (q (q (q (q (q (w 0x37c05d88d30e16 0xc3456f873f1b52 0xcec3d0877f0f06 0x1a415f8643055a) (w 0x2ee2eb857d0882 0xe8442b857d03b5 0x1e2c210803908c2 0xc34188817903b2)) (q (w 0xbc02f842e8073 0xb44167807b0202 0xc3401c817914c2 0xddc07d86dd09ce) (w 0x844c4402f85b6 0x19a406640218202 0xe62d68593061a 0x1b7c37682130c4e))) (q (q (w 0x5962f283bb0d3e 0x17941dd869f0071 0x193c13786d88073 0xe648f80390c76) (w 0x22140b286a7141e 0x1ec4290833915be 0x12d450189890f56 0xb8c23a83970042)) (q (w 0x36403a828d07d2 0x1a7c271817b0dbe 0x866b485e50776 0x7f416e825d191d) (w 0xeec1818d690042 0xb8a010c4e3123e 0x3320b2c1fd09c6 0x280c37d8a0f0126)))) (q (q (q (w 0x1b40108a050127 0xce433b84e303fa 0x1b7c0bd81651312 0xcac28c88c682cb) (w 0x84c37d8227061a 0x3346ea87ab15be 0x28141e386df0672 0x62c4ef857d0042)) (q (w 0xd4c16a41ab9312 0x335c4f841db9552 0x29c42098ca483c7 0x85648f8d9f03cb) (w 0x89e38380671415 0x8e618681c702e9 0x358c0e383dd09fd 0x52e35d891f0296))) (q (q (w 0x2624255850117b9 0x99408080cd02ea 0x28141ee81330aea 0x1c1c1138a0b038e) (w 0x280c1bb86bb123e 0x9240a5885b00e2 0x2d46cf857f0cee 0x2adc10a854b141e)) (q (w 0x52e538818b01f6 0x280c0a585d50199 0x1ec45a5414b8316 0x28140ca820d106a) (w 0x52e260814a832b 0xd8c14a80a11261 0x160a050c32b1692 0x284054808b8116))))) (q (q (q (q (w 0x247c0fe8707141e 0x293c50581c70d3a 0xcbc05042158296 0x29643838dd5141e) (w 0x281415684030efa 0x33402f83031142 0x247c0998491161a 0x71c10a8a0b0d3a)) (q (w 0x52c52780b51312 0x7fc2cc42158982 0x17a410e838f0486 0x99455780b08493) (w 0x282c48f82490432 0x1a7425d868f0cfa 0x124c00d8add0bc6 0x9261de8071023a))) (q (q (w 0x113c0ff82430155 0x178c1c783e50b32 0x113c1c280b084df 0x282c13785e900ba) (w 0x12ec347867d097a 0x12dc00d8add0d3a 0x1c454983bd0926 0x7bc07c8249023a)) (q (w 0x52c52784c1042a 0x3760a480dc83df 0x1bcc313832f0a21 0x26242e5820d0aaa) (w 0xe941dd8101140a 0x329424985470d76 0x1ec421241498d3a 0x15d41068bf9107e)))) (q (q (q (w 0x280c2b48a05074a 0xe441f880d90b9e 0x4040fe898900ea 0x280a06cc44d0292) (w 0x1e0441d82090c46 0x58a10ac20d0b96 0x3740ff82a5053a 0xe24149800b04be)) (q (w 0x1a7419781c70266 0x247c1de80f30776 0x375405a41638962 0x58e1dd8a0502c6) (w 0x11dc2ff82170265 0x1a740ab81630972 0x247c1de80f301b2 0x28141d282150f5a))) (q (q (w 0x68a079c9890776 0xf7405541638bfe 0xe440058a9302c6 0x12ec03685ff07ca) (w 0x3640798479081a 0x3340a48d9f089a 0x293c34e84c1123e 0x872079c1ef0296)) (q (w 0x1b412e869d07ba 0x1a7420684bb096e 0x87a06cc0cd01b2 0x36606c83bd0776) (w 0x8841eb863d1815 0x151c35d80570776 0x3646cf8475194a 0x293c34e81ef01e6)))))))) (q (q (q (q (q (q (w 0x35206cc4c10296 0x3ce4f88d9f00ce 0x1a7411381c71bcd 0x3fc0fe8d51141e) (w 0x3cc07d846f0802 0x6b2079c9df13e2 0x277c04e89f11aa2 0x134c07989cb09a6)) (q (w 0x36404e84c11396 0x12645fc40d9941a 0x83452c8afd05d6 0x17dc25681fc81e7) (w 0x258a07fc46f0d32 0x2bf430f8bf90ae6 0x37c07e82450f3e 0x35407f8a0f091a))) (q (q (w 0x13040f489f108de 0x1a642ce80d9118e 0x1a740f489f081ff 0xf1c07f860e8297) (w 0x1a6424640ff8b9a 0x40408e81950c5a 0x3fc1d283cb19a6 0x52c0f489f108de)) (q (w 0x262426083c70b3a 0xc645828a0e81ff 0x1014058414b861a 0x2814058c0671416) (w 0x231c506814b01fe 0x2c450640ff81b2 0x152c1138a0e82c7 0x19a4079879e832b)))) (q (q (q (w 0x3ce2e08575057e 0x62c50181ad9312 0x272c0b18a0513e2 0x231c507831901fe) (w 0x122a0b1c54b01b2 0x1c1c50580530c5a 0x367c554838d141e 0x272c50681630292)) (q (w 0xaba029c4c101fe 0x19242c2879f15fa 0x1f1c4c482bf0cd2 0x17ac1e384d7100e) (w 0x12542dc847b0afa 0x3542d940ff940a 0x280c0c5869902c7 0x52c237805301fe))) (q (q (w 0x23b426080d9118e 0x2812029c0b11a26 0xc645018227035a 0x152c04e8a0f0316) (w 0x364463805313e2 0x2832029c0b5141a 0xee41c0409d844e 0x283c0338177127a)) (q (w 0x272c0a48d9f013a 0x247c5068a4f09a6 0x27602989df0982 0x1a54176850d1501) (w 0x822058c2bf0b96 0x1c1c3d18a0b0f02 0x172c0588a0f09de 0x5cc501820d1396))))) (q (q (q (q (w 0x6ca058c0b501d6 0x1a2c33e868f0b22 0x29ac2a6811b069a 0x367c05888ed150a) (w 0x2d407581731406 0x28144e581490d3a 0x130452784d31312 0x14c4ef80d9118e)) (q (w 0xdf404c4053813a 0x3340298a0c8133 0x2761e28cd280a7 0x332058c39d16b1) (w 0x78a06cc6630512 0x13042e840ff871a 0x28320a4c69908de 0x52e0298a111ad2))) (q (q (w 0x130424686970425 0x277c316846f00a6 0x6b64e58a0d09a6 0x8b413180690f2d) (w 0x9468380b316da 0x67a0d9c20d03e6 0x280c0a484b71be6 0x375419783330366)) (q (w 0x14c5088a07066e 0x2d44c4814b0c86 0x6dc50285c9023a 0x134c4ef846f035a) (w 0x23b450689cb0982 0x50402c419f950a 0x84c0a4861100b3 0x1e0441d802b1406)))) (q (q (q (w 0x1eac3d68adf14aa 0x14c47680cd033e 0x281405a89890296 0x277c23781ad036e) (w 0x28344e584c109a6 0x154c23780588283 0x84c43080598c22 0x1e0441d802b1406)) (q (w 0x1eac3d68adf14aa 0x5ec19c80cd1baa 0x6b40db8a050282 0x272c26989df08de) (w 0x52c0298a110982 0x50650680b51312 0x19dc47680ff0541 0x28440c58cd302ca))) (q (q (w 0x283405a849500a6 0x5041de84b7001e 0x5ca07fc4c1023a 0x3342cb814981be) (w 0x28445018165150a 0x262450680b500a6 0x277c0a083bd001e 0x2b74150416581fe)) (q (w 0x28440d585e711da 0x52c50680b500a6 0x5041de84b700e2 0x28120cfc4c1023a) (w 0x67c64481650bca 0x3c03883bd01fe 0x3fe0a0814b0982 0xfac08d84f50519)))))) (q (q (q (q (w 0x1a7c2f288ed0016 0x130401083030776 0x283405a80531422 0x8607f81410296) (w 0x5964768a8503e9 0x59419c83cd0199 0xf44ef8a030ad2 0x1d41f48395072e)) (q (w 0x2d40298a110982 0x28140a08989141a 0x6ac049403d8042 0x52c0298a110672) (w 0x50450680b51312 0x7f40368021140a 0xf442d840d0cee 0x125a049c4c101fe))) (q (q (w 0xf8c02f8a0306ee 0xa842268add0b22 0x1a0c04988ed019a 0x216c25b840d0cee) (w 0x52c260803d03fa 0x3fc0a080b51312 0x277a01ec021140a 0x24e06f862d05c2)) (q (w 0x2a643d68c4f076d 0x24c0b283391baa 0x7cc5b6822d00be 0x3342f3820d1406) (w 0x14c50884c10b72 0x50405a89890296 0x67e0108a0501fe 0x3340d5c29f1ba9)))) (q (q (q (w 0x6b605a85bd0aea 0xe5c1cf80bd0cb9 0x9ac34a81850c22 0x172c0d585730426) (w 0x6b4501818b019a 0x2d44c4814b00a6 0x845028141141a 0x6b60cf803d074a)) (q (w 0x18441a080bd0cbd 0x247c1098695030a 0x14c0cf803d0296 0x59201eca0d0282) (w 0x2db4049822d00be 0x83401e8a0303e6 0x6b419c80cd0b96 0x262407f8021140a))) (q (q (w 0x2d40298a110982 0x152c1094021941a 0x860298a0d0042 0xf61c785e707e5) (w 0x283424a854b1add 0x284424a819480a7 0x1282029ca0d00a6 0x358a049c4a3085a)) (q (w 0x280c0c589cb0226 0x44ef89890056 0x21ac39687850b96 0x218c57e886514aa) (w 0x281401080b505e2 0x12542a58a0f00a6 0xc0cd141a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033172055),(1,16980386007),(2,2072663),(3,67),(4,138553096503420),(5,9798992004),(6,2150148362716445149295238034014212),(10,14631403653),(13,14631403655),(15,14631403667),(16,15033172057),(17,9408979023553701060770),(18,38387195256940211869229097),(19,1013428677843878047),(21,7261984144513478249273217291558953),(22,299612925046756257342188609567),(23,11513504806263680806011684487390551760689401854419022384019170053098668037),(24,7969840204543939494021),(25,11544076425),(26,118761551110277),(28,3434659166376719117822684830484639467765686325),(29,139649050722388),(30,8892362086603686486152),(31,6288081815591482384258859383693321),(33,2150148362716445149295238034038788),(34,54504960150234700260387877024921362500),(35,299612925046756257341651738646),(36,1013429776952729720),(38,1029997548003702126206439948295),(39,14295916748),(40,8322211925),(43,9076770979996205637767),(44,345768926515667935569204112117251683106951),(45,9076870068535266394289),(46,40878446666613352337753491002952319111),(50,2454421654342791547861161648398358),(51,1148550411634606176),(53,3992298951315386838975489700960858756692115472),(54,1130522268155822230),(55,534853873785721177942084698257),(59,14362288214),(64,9039760383413524357277),(65,1022569605868670920266206339113),(66,95118360191109),(67,6936754982421794029713),(69,779210707002622085),(70,7563885733033251340421),(71,56825896816000436807041144),(72,108202919607636518030991401),(73,12617969311018801291286),(74,1013430326977355949),(75,389300641935207681905832873525591345864708),(76,37782658488106155097006109),(77,1148540514217484408),(78,609136020532996767301737037958),(79,129660504112334830194294803),(80,5172640920948847559753723244945556),(81,16980295801),(82,299614738804488115303301324822),(83,619044377583625475741936287930),(84,140200551743609),(86,314467903544966815519147991081),(88,73752924578173869939130501),(89,3984960646211910934569),(90,52),(91,9371959409322377273429),(92,8892371100950639321293),(93,26586994084655733492965369702202548241),(95,72845344585069535083765900),(96,123703179010133),(99,3099219652964123844614),(100,88517129183253),(101,10404368998033204142103),(102,40),(103,1148550411030225055),(104,69823915677937673894011027),(105,626464763231352861892042875042),(106,9408875425917187055816),(107,16107044936),(108,886437914616764106512886702135),(109,1013430327111753888),(110,7748474770410060284051),(113,89619191332988),(116,299612924825390811113144623135),(119,8892402627247341117606),(120,596759037991773182212183531668),(121,255046176753645897292802596905),(123,65289853477475222467690616),(130,1040449725517078551),(133,15101313225),(136,77077913177855133291372701),(138,15975344272682642743337),(139,118207634505848),(140,1085493418036633764),(144,267915721892509537641663283216720743188479355545501700),(149,1148544913673773246),(157,4169428086949006450729),(158,8892186430823780860064),(159,1148550411634614491),(161,8523620439),(164,45036287264834416225460265),(166,2109625641027444592700024500305942),(167,9076798003793396162695),(168,9408843898516745183378),(170,1387141674270367764),(172,1067471873238474900),(173,1072164276793168497290850508841),(174,138546988908641),(175,77077876437481676487254166),(176,9408839372927153725590),(177,5172618633192031433203367678722248),(179,9334597492382987001909),(182,703187724824897537175839735820),(183,57127722438029772881797261),(185,31133566480215799031472148),(187,1148557008704086178),(190,933483866832999959601661534249),(191,1135023664799686749),(192,51343297467445340944379911182812946452),(193,1148541615004549240),(194,1139543212245459132),(196,107603732844937204910940228),(197,15369674953),(198,15101239504),(199,232751467765222564116929134614),(200,2535581006945598143872200264294441),(201,1022569605757963434224976732191),(204,9408920465211995168913),(205,67101360449850463841599636),(209,1085480220675416200),(210,140200551743650),(213,257522661627091298389806456873),(215,130870057143776410199203876),(216,102266259734690),(218,9408825870374541697174),(219,1040450275608510599),(221,105014904504479),(223,36573843362460719882084390),(224,1148550408748392593),(225,138552828133500),(229,77078245480487479987011759),(230,31435797993682744155455493),(233,10921269684300335718408),(235,132506252411025),(236,534854480019712092008292262036),(237,9335133490566357754057),(238,38386641791581349694816287),(239,972894631527817364),(240,1144046804959764569),(242,631415616694129672019758039197),(243,1098996520874295492),(244,123158724812887),(251,2454421654342791547861161648398367),(252,138003005079700),(253,1013428127148540024),(255,11544076420),(256,31133566403653505653219348),(259,140200350449823),(260,732933349487109038338541428774),(263,71633319388158909175210025),(264,38387859353253059605487647),(265,139654889996409),(269,11678310534),(270,15436464295),(273,139105000005837),(274,124825059259460919339827231),(275,9408879932259485818976),(276,1139543212379906256),(281,1148550411634647206),(282,12819161222),(283,1112516666678870180),(284,86321998757949),(285,69288118900976797830923147639467089926),(286,132506252288160),(287,7261949422343466637973225424478281),(288,37480611392548597035008028),(291,103364630290565),(293,7261659776110605797251718872227881),(294,140202833830104),(295,14647106643980540108804),(296,76473561187205240235229341),(298,1080990367828877417),(300,3300679088047927991582840743357456442296967206),(301,13134550210372348387373),(303,1085495067304075437),(304,217903744076398367667885776903),(306,103915527094429),(307,5172640920948884669455339540160674),(308,76473413554704755757129749),(309,9335137994716479037636),(310,9076811514592278274198),(313,1040455223679312073),(315,9371959417022582866041),(316,77078097798411661318832287),(317,7584096343),(319,9371981927318366920809),(320,549707039669992599514841792632),(321,77077323008157661598580856),(322,9408947495607328972962),(325,1148538315798208669),(326,1085487370991116421),(327,9408947495606255190178),(328,11879637126),(329,609136927743874817037295599753),(332,1040449725718405255),(333,8376907544552654404374836162322487),(334,8892375604549393973412),(336,1004420928095117408),(338,132503634845858),(339,1148550411634221218),(340,1013432525396369528),(341,131949919141985),(344,1085493418036633776),(346,1148555360108077246),(347,9408686251090384273568),(350,812120101421584147895967621137),(353,8782545833105299738314094001070109),(354,9076870067984369213566),(355,1148549861811642583),(356,30528623955072463600427028),(357,9039863975001919627396),(361,9408979023552426188962),(362,16107913420),(363,71947000835518941093781409164471451652),(365,123709353918621),(366,1040449725517078678),(368,314467903544966805623409025044),(369,628947897159993720095179522198),(375,1135030815719129209),(376,1693419987257720873),(377,631425591254555267487008948396),(378,1148541614467653792),(379,232759326963785807757710770198),(380,1148550411634589855),(381,1148550411634647175),(382,255046176163273525740431646761),(383,124826092160020613624643610),(384,2109620689267213655194331299217428),(385,127008023060627),(386,9408924967162288111778),(387,250085953045711798476992749576),(388,15101264080),(393,8486515701484524347494),(397,9408979014206577369250),(398,9408947495606993428642),(399,626470506366942365417469247650),(400,257522057164172480027539349524),(402,262470492295739760873408970758),(404,16980517037),(406,1842008532686258180),(411,11437553313092724973609),(414,103366625961301252696891399),(415,70126220901799928511668391),(416,1139543212245262498),(417,8855464099249048592480),(418,1013427027905683616),(419,126459139006569),(420,16118796223202414948826817560521736221),(423,126033911292098154500366356),(424,2150098843603716459575852614696964),(427,9113547359708362563741),(428,9408839394920943370390),(431,11363757328498919055401),(435,30225949719762040749342724),(436,1098995421161267333),(437,32039670540121858879045636),(438,540424893010434364458247192645979915853830),(439,17114603735),(440,1697890048558932004),(445,51509734987502575441508606129801043986),(448,8855477605105967636676),(449,74055598628810863773212829),(451,132506252402893),(452,7969898751339095310469),(453,11953940565911115702276),(457,20605305834438426059178568243730358278),(465,586853704731496090487578239174),(470,8855477608954795319428),(472,36573843362456871457030164),(473,93997782959226897801060393),(474,12027664488512367419398),(479,1148553159608090783),(481,20937876497287303352027812375535460393),(484,1085495618804056136),(486,257522661737839316826474324009),(487,217903139613488559253786796037),(489,113944653095951862753304596),(492,4899086345),(493,6247244621162348395399592877989894),(494,1148555360443703471),(496,65289853518036206349262980),(499,1139544861982810300),(502,16980385913),(504,72846230222470646263251077),(506,1139548161054646477),(507,2535563662182935433296210846433284),(508,140204712829085),(509,1135025313731870844),(510,15053020595190753755202),(511,9408924972110828871878),(514,1148557009308410069),(515,16175079625),(516,76473782543651419467718866),(519,65289853518031261231456404),(529,1031443076219510932),(531,250093207781356225953725227025),(532,132506252386509),(533,2072801),(535,1013427024684040328),(536,9408920465211995553904),(538,657605269384102008),(546,1148547662854717560),(547,1148538315932745878),(548,13134545706772720951337),(549,9408911461309530554439),(556,1035951067718557792),(557,1032473428561973812063675949092),(562,765084727047605651275338293284),(563,139646030585943),(564,2150150844642001512495154605703212),(565,1148549861341847756),(568,1139542663026745562),(576,7221379655909477970148592739524681),(577,102762421305909871135760404),(578,8892344072202156761208),(581,118761551593620),(584,594276508267553501820363112594),(585,1148538315999994006),(595,77078282306397989200248994),(607,11437445226701668032534),(611,13134536689678197006341),(612,255042247670882120309248696342),(631,11363757346091440709661),(632,76469022657601429519638569),(633,299612924972969279946697768980),(634,9076784491345179041942),(635,77078097884006441846825117),(636,1139543212379906212),(641,8892127869733161902228),(642,1013427028107010208),(643,1032472521535549691716440498212),(644,11363649242107862032389),(645,812120101642945080629511397444),(647,9298194951023394496617),(652,11363577188362450542621),(654,2535563669436711720926666868187157),(655,70125999554385140944257157),(663,1098996520874295444),(664,15053101672080754704428),(665,963886876610789430),(666,1080987063992262752),(667,812120101642945076780481970183),(668,77078097884002593556127901),(671,1013430327178428575),(677,139103255052384),(679,8892402629995449065648),(682,140203706245335),(685,17047617633),(689,1148557009375502524),(692,8486529217774857560160),(699,1085494518890438791),(701,15436906723),(703,1098998720098902164),(704,1035953272043544681),(706,11437229051169969790983),(707,15235498188),(712,9003096601389707141321),(713,16980402364),(715,968384431541878919),(717,1753174),(719,14647097636781151133702),(720,12544200349672429223955),(722,1148557009576845474),(728,1148557008704282786),(729,9003042552146193719506),(730,16980295800),(733,11437373171306787676191),(737,9408924972111030304968),(743,596752993362621062023832731781),(748,1387174659954745364),(753,8744729581171271843976),(759,886458763716739102561779728391),(760,9371959417022582857849),(761,1080980467191062612),(764,117111478222948),(765,1026935627428962436),(767,950370033166598281),(773,13429734148748914294828),(778,108202698242193038772723753),(784,3099179116718851145732),(786,12617996333166656675859),(788,9002970490149545115734),(789,1013422626704695429),(791,5903665251751614898316),(793,13503521126143398363182),(800,1966243),(804,93997782959210404992327709),(806,37782178881774034973245469),(820,11363649245956488470569),(838,139104060145843),(840,1022421581635739802),(853,37885431984442847977926585437865189407),(876,16980476092),(878,3383639),(890,140203706269886),(894,138546988908657),(905,1751936540138848260),(907,1769950938648330244),(908,1787965337157812228),(909,886396201694690895436865437737),(913,3514711),(917,3514653),(918,3547445),(939,139104663568468),(940,3547421),(941,3514655),(960,3481897),(962,3547433),(965,1783483730447679532),(971,33853833920188962826453008),(976,257522055762161382530610438152),(984,3547447),(1007,3481929),(1008,3514697),(1011,14610298737421724516418),(1018,89464348029142593159110694),(1020,3514709),(1022,28413151358217949831938068),(1039,3514721),(1047,102762273731957281459183645),(1053,3481959),(1067,1860053722890649650),(1072,9335137989218249908424),(1081,126034354072493372836585513),(1087,3383679),(1088,51177427936563469212387987540404125700),(1095,9408924972109419585698),(1099,1693419987123503145),(1100,14631403640),(1101,9408924972109151125670),(1113,77077913299467169254400120),(1119,31133566403654604560826376),(1132,139104395829405),(1136,1148540514956050552),(1154,123314344747336099095494722),(1156,16979435581),(1159,8892402627798036652237),(1164,126457259958377),(1173,72544293960492768682025108),(1176,76473413554704755757129876),(1182,139101979844796),(1216,9335178535360402325708),(1229,72845344589573134576918664),(1234,963886881912594521),(1236,124825059259460919339827222),(1242,8412670170691841892436),(1246,80273342496888),(1316,954873080286290009),(1322,3416421),(1324,3383607),(1326,9298185943824139755625),(1327,65892360838755939798630540),(1329,1396149973036736534),(1330,11437373172956055117855),(1331,140204713017557),(1340,13208364209916567396422),(1344,140204713083068),(1350,140202833805471),(1352,119303454769224),(1353,64987179143083960426365063),(1354,76171551115762207072157726),(1358,3416405),(1362,8523368657784919367830),(1364,1139528917520589001),(1371,972894631259349140),(1372,113944653095951862283403284),(1376,139104396026044),(1380,7933005284632488460420),(1387,26296424243129542303277076),(1388,1148548761964232863),(1391,3416373),(1392,16980271292),(1393,139104395829436),(1397,119305065381960),(1406,3383655),(1412,1391646373409366038),(1419,1148557009711120606),(1423,1387141674270367780),(1426,139654890127481),(1427,1139531116677685405),(1432,1148555905367113890),(1438,1144039664711049316),(1446,89464237222577360865640456),(1450,1098995421160833093),(1452,9002984003701568995476),(1455,1085498367650930864),(1467,1085491219751608480),(1468,1013430327178879136),(1473,1035937873579024425),(1474,1139548160853319868),(1475,8855401035659521876039),(1476,1135023662853726292),(1477,1135017065783959624),(1478,139646366318689),(1479,139654889152566),(1481,139646366318705),(1482,9408911461310067622054),(1489,628941852198629024707126280264),(1496,1080950779504418839),(1499,117658348609669),(1501,2150190453584585897409895756611588),(1504,9298239956233342033961),(1507,12617996332616766791702),(1511,123709554950239),(1516,103366958029716727928602697),(1519,1080973869852729385),(1520,1134993975838171159),(1523,9298185943824139460677),(1528,36573843362453022361042952),(1529,125351909728297),(1530,1148557008100319422),(1531,140204712845471),(1532,108202698242201285109932073),(1533,1004420928095117432),(1536,1148521270884958367),(1542,139105000104165),(1547,99139259480963673854910472),(1548,107598382910851807147368453),(1550,8523395679932775022793),(1561,9298163434072474353694),(1568,1148550411634589886),(1569,8781695141208057897161),(1570,9408924972110828986569),(1575,10920940888539839766533),(1577,1040449725718405270),(1595,72846304000439192561197192),(1596,1085487370991116408),(1599,9261373541367982907558),(1600,2941239),(1602,9076798001593969721415),(1605,574473094970082798742581878982),(1608,7564011834922329342097),(1610,1148557009375371469),(1617,119860794794104),(1618,1148538315999994054),(1620,981886983952621719),(1641,9076770979996407218326),(1642,140204713083037),(1645,124523196739434889154707464),(1654,1098997070630109317),(1655,15101313240),(1662,123709957996701),(1665,123709555318985),(1667,38387195256937462955900969),(1671,1148555360108077278),(1672,1693419986250965033),(1673,140202162692255),(1676,138554572218465),(1681,140204712960188),(1684,15089819494550180372486),(1689,138546519089249),(1694,119311306784854),(1695,16980476061),(1704,139102651064477),(1705,232759024658503399257558917151),(1711,648584323548848157),(1730,1148555359906750654),(1731,1085491220154261664),(1738,86321663099000),(1743,123159933714528),(1748,11363649242107862130708),(1751,15101255888),(1752,1067448230181314708),(1760,14295834757),(1768,9076870068535266394247),(1770,11437445230550093045801),(1777,119688342168844044039979074),(1779,4990042280206309504225031604060308),(1784,11363649245956354228265),(1788,102763306808175503287689289),(1796,14610298719827592028177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x367c30b82670db1 0x247c68786390a8e 0x1692029c6b50d36 0x14c1a180bd8d2a) (w 0x247c1138a0f0a96 0x172c06640538b72 0x44e029845881ff 0x84a000c00113e1)) (q (w 0x281450180530452 0x50606685cb0baa 0x14c109857904d5 0x172c2ea8a051406) (w 0x2c2401c4053819a 0x303405a83391406 0x307408082a111da 0x11d435b8a11154a))) (q (q (w 0x26242268d9f0a96 0x30342b4414b8426 0x367c10986b70296 0x50402983df089a) (w 0x177c06640538226 0x14e29a80531396 0x231a089c91f0179 0xf6c06f80c90142)) (q (w 0x3342c281f31b52 0x269c174832f066a 0x23b434e891f140e 0x152c0898a0317ee) (w 0x1ec43968105057e 0x2d401086a310d6 0x5dc2a58a810cfa 0x76c4ef8989123e)))) (q (q (q (w 0x28442a5811300a6 0x282c3838a0f0e02 0x32449888c6820b 0x120a064c0df01d6) (w 0x841be80c90312 0x10144ef40c99406 0x44c48f81770192 0x1a8c4328a9d14aa)) (q (w 0x4144e580b50042 0x283c3808a1100a6 0x332064ca0b0e0e 0x2a0434a8a030276) (w 0x283c0648a05016a 0x282c3808a110e0e 0x11bc34b852e8193 0x37c075810593be))) (q (q (w 0xc3419582d9118e 0x1a8c435872d0192 0x152c05a8021057e 0x14c5058707141e) (w 0xe41d140c99312 0x272c54883bb0bca 0x1b64300858f06fa 0x33401581f3140a)) (q (w 0x152c0028d5113be 0x2954435872d0f0a 0x280c4318afd10ca 0x14c4c486a31582) (w 0xae06480b50042 0x1fd411680610f2d 0xc3c1ed80e106a2 0x7cc6d481af062a))))) (q (q (q (q (w 0x1cb428487850cd2 0x231c0668039857e 0x21ac5608a030056 0x281c4d389890d46) (w 0x32432180530042 0x1a74011402b816a 0x146406f81048047 0x1a8c435872d02aa)) (q (w 0xc3405a854b0042 0xac4c4832b118e 0x12fc066402b80a6 0x41634e853880c3) (w 0x340f88c4f0761 0xafc1068dd506be 0x21ac39687850f62 0x42608181090d46))) (q (q (w 0x414089c8ed019a 0x2814010891f140e 0x44a0a0c49500ce 0x231c27789df1a26) (w 0x19c5028a070282 0x1a8c435872d092a 0x21ac3d880610042 0x19c50280210d46)) (q (w 0x45078989016a 0x324029802b0426 0x861e982f08003 0x38a015c0230ac5) (w 0x13ca029c0130032 0x7cc2ea80eb0a2a 0x1cb4334406189a2 0x3260118ae280cf)))) (q (q (q (w 0xca418240e380a6 0x38c00f81138a8e 0x1a8a071c0530016 0x298c52c8863068e) (w 0x5060808bf5065e 0x52e1c880750b9d 0x151c25984af002a 0x49409e41418282)) (q (w 0x236434681510616 0x185c5fa86b50046 0xcbc5fa8547002a 0x1a8c43587b105d2) (w 0x4402981410b02 0x2922008c101057e 0x12cc00a8c950296 0x362092c4c10a8e))) (q (q (w 0x278414683050572 0x325430b8a4913c6 0x278206cc4d1002a 0xe9406989e314f2) (w 0x20ec06c80d5194a 0xcbc3138a630f5a 0x130434e8bf5162e 0x44350812509a2)) (q (w 0x1dc38480530202 0x8c5404011800a 0x36634e84b90cfa 0x278c4e784f11425) (w 0x137427181bf041a 0x2fd419780d90982 0x3660298347019a 0x12c0f681030019)))))) (q (q (q (q (q (w 0xa8c04880a50456 0x1e1432e86670c4e 0x3754106886315fa 0x12e351886b0f62) (w 0x151c052c0c90029 0x14c015801101b2 0x1c24002807701c6 0x18445d40118002)) (q (w 0x325446c80cd130a 0x364089801481b3 0x14c01580111316 0x1c24002807701c6) (w 0x292008c0b50002 0x38c00886390aaa 0x1c24029800500ee 0x44c00d40118002))) (q (q (w 0x1403b80110192 0x46000870900a6 0x21ac4318afd02b5 0x8740388a928057) (w 0x83419781be80e3 0x71c066899706c6 0x2963848a2909a2 0x16e431c80c9816a)) (q (w 0x32206cc6670cc6 0x38e38480c98a1e 0xaf43f08869112d 0x287452e8be7019a) (w 0x276445680e305f6 0x134406c844d08aa 0x155400d40d98e12 0x44c31c80c88227)))) (q (q (q (w 0x4423d81c301b2 0x53c27180010e12 0x1a7406c801b0a8e 0x1c24008847b0386) (w 0x223c08940c98002 0x3fc05240d98c72 0x14c06c8a29016a 0x296384847b0386)) (q (w 0x186c0548b311b09 0x38c31c85550036 0x11ec0e18053014a 0xf0425340ff8e12) (w 0x90c1ee81138432 0x32405280ff01c6 0x11ec0e1869d00a6 0x29600087090022))) (q (q (w 0x1a45f8820d132d 0x32651485cb09a2 0x3244ec811d00e1 0xa9c15d88ad0156) (w 0x29415180cd0566 0x14c23d81c3020a 0x1c600880010e12 0x28a450e820f0cc5)) (q (w 0x364158844d019a 0x2962aa801b00a6 0x2ae309854f0b31 0x44c5af81ff0bd6) (w 0x19e4344801b014a 0xacc31e83dd0aaa 0x1c413280b5064e 0x1a74268800f00a6))))) (q (q (q (q (w 0x1c24008847b0386 0x18405a40718002 0xd4409040a5943a 0x20bc2d089970cde) (w 0x1ec454e8afd03e2 0x218c55c8315061e 0x3444010886b10ca 0xbec51480b501d6)) (q (w 0x276406685df014a 0x1442688a35137e 0x32646a847b02fe 0x1f542d483ef0769) (w 0x1c5c3378bbb06ce 0x7c441784870b42 0x218c55c8a9d15fa 0xbc418a830f10ca))) (q (q (w 0x172c26880eb0042 0x15f417d8a29016a 0x10451a89bf014a 0x32406683c700a2) (w 0x11ec038817f11aa 0x8600080110e12 0xd640a980550341 0x4141df811f0d7a)) (q (w 0x23e454a8c33069a 0x10634e801700a6 0x151c2cd84cb03ed 0xd3429088f90b0e) (w 0x265c3788d0f065e 0x18e46e88b5f0d12 0x287402982a70d36 0x2f84032405585f6)))) (q (q (q (w 0x1542032c32f132e 0x1946c28c410d76 0x287431c859b0a56 0x17944ec84d505f6) (w 0x15a038c17b00aa 0x79a02bc46f09ba 0x161c30d86630832 0x16dc5ca867b0152)) (q (w 0x11bc1e0855500ae 0xa9c34d863900e2 0xc34334405780a6 0x1cb4038c0b5040e) (w 0x23e44cb889710d6 0x17944ec84d500ae 0xbec1538a1d00aa 0x2d202ac9ed00a6))) (q (q (w 0x265c51a88970056 0x5f4290808280af 0xeac4cb86a310c6 0x15c50e818b13b2) (w 0x1042cd84cb014b 0x172c38489ed0e06 0xb44cb4041819a 0xeac29584d50b96)) (q (w 0x13740b1402d8b36 0x62c4ec802d08de 0x28a44f68a1d0d32 0x1354178402d80aa) (w 0x265c564802b13b2 0x2d426e811d0976 0x3c00b8a3500a6 0x3e4f6869d08de))))))) (q (q (q (q (q (q (w 0x3c2cd84cb00ad 0x1545148041005a 0x443848021019a 0x172c052400f8002) (w 0x148403240218996 0x9d43788d0f040e 0x24179865f0d76 0x62c44785e5143a)) (q (w 0x14c153869b0c72 0x14ac0328362805b 0x235447c830d038e 0xafc16180711be2) (w 0x1cb405a84cb146a 0x344450e886b132e 0xb44ec85c30bbe 0x14c0108a29054e))) (q (q (w 0x442cd84cb13da 0x22010c0010e12 0x14c31c888f0aaa 0xbc40158996805b) (w 0x28740168a29016a 0x27b451a89d90316 0x1ec408084be8083 0x13744358997013a)) (q (w 0x28a41e380b51a22 0x30cc17c40558d3a 0x37c207405791f2 0x19a46d488d5061a) (w 0x2405c8a1d0072 0xafc26e886b0e5a 0x28d44df80b50d46 0x18e42aa899708de)))) (q (q (q (w 0x1041e385df00aa 0x1e1412c404193da 0x6ac41f8331066a 0x241d2840b17f2) (w 0x15d434e84930976 0xfea02ac0b3041a 0x23e423780551b82 0xb451489971a26)) (q (w 0x2d44ec818b143a 0x10426084d50d42 0x1c2438689ed0042 0x8600780010022) (w 0x21cc12d85850725 0x29540f982c90b1e 0x219450e8be70f62 0x177c68885e110d6))) (q (q (w 0x244ec840b16be 0x26fc6c28689188a 0x155402982a7057e 0xb623d81c30c72) (w 0xcb42c784170a61 0x3941058a550a0e 0xb240df886501da 0x29744ec81f3112e)) (q (w 0x8cc0778a1d17ce 0x2a41a582530436 0x18e402b802d065e 0x70c4cb80b5137e) (w 0x1a4456402d88f6 0x198c0f58455045a 0xac430980ab13b2 0x1bc433c86890012))))) (q (q (q (q (w 0x1a7402982850aaa 0x19541e7804a8083 0x23e41b189d9063a 0x71c13282090c26) (w 0x111c46a8009020a 0x16ac33783a5105e 0x104313863d0b4e 0x287419784bf0202)) (q (w 0x1ec43c28a9d15fa 0x2194431802b037e 0x172c178820d10d6 0x265c15f802d1452) (w 0x134451a8053016a 0x11ec0e1869d00a2 0x1c2438687030042 0x2600780010022))) (q (q (w 0x332007c3710d45 0xc7c56040098012 0xe443540118c22 0x272010c5d5112e) (w 0x6f45c280590d02 0x13740c5886106ba 0x341bb8536805b 0xa40f6803f16b2)) (q (w 0x55400780df01c2 0x4040168363061a 0x1cb43f0832f097e 0x21ac43481bf0f62) (w 0x9fc4ed82f1041a 0xd0427c818b1456 0x354446b8021143e 0xec4f7869709ba)))) (q (q (q (w 0x266415f8a391386 0x146446b4021816a 0x2b04014c30d0656 0xb72016c0b50e5a) (w 0x80c0808ba30d1e 0x21ac3d881bf14c6 0xe64ed8a2b0d46 0xd8c148865501dd)) (q (w 0x165c01c8c8b065e 0x276c27185e50776 0x37c46c81c709e2 0xac6d488d71456) (w 0xa40168b3d00c2 0x28e4351886b0e5a 0x11ec05a8999057e 0x28c00280cd0042))) (q (q (w 0x14c00481e10426 0x4381870d0e12 0x287c1a08010800b 0x16e42e585d51456) (w 0x2410980cd000a 0x4381870900a6 0xd042f08010800b 0x28640b380b48013)) (q (w 0x151c1fa82d48023 0x14c00886950636 0x28c35a80d70e12 0x143818a411a32) (w 0x299a008c0010e1a 0x8618d854708e2 0x1b5c20f8323014d 0x1a5c35a898114ce)))))) (q (q (q (q (q (w 0x16c42bd846f0d3a 0x28c00889e90042 0x14c0028a411a32 0x4381870d0e12) (w 0x6c00f800a8003 0xfb40004005802a 0x562f0890e8023 0x4406b870713b1)) (q (w 0x70c06085f28037 0x7e008800100ee 0x7c014c36f0001 0xf52015c011164a) (w 0x15bc21b806b07b2 0xb61d581d509ce 0x14842a28be10949 0x1b7457e87e1005a))) (q (q (w 0xeac351886310d2 0x1dc2668a29132e 0x40088b2506de 0x15145d884a48073) (w 0x2bf43f0802d0a42 0x1a8c43188690dba 0x1c1c5128993170e 0xdbc03b84cd0072)) (q (w 0x6c0088b250002 0x2c92016c2550056 0xe6000801106de 0x12fc0be854517c1) (w 0x1ec451489970756 0x15145d8403b90d6 0x264c5c384bf02fa 0x1ec401d8707144a)))) (q (q (q (w 0x1dc2668d1110d6 0x6c0088b250072 0x2d4000802d04aa 0xd345f08a62805b) (w 0xee0088997065e 0xcd4034837b0461 0x18945e088ad0b76 0x114c5f088f9008e)) (q (w 0x33bc0c68a8d0a42 0x28d42668b2509ce 0xb540008011132e 0x44592803b0256) (w 0x21ac3c287b10002 0x133468888630dba 0xe9c234403b80ee 0x129425085bb066a))) (q (q (w 0x14845d888f5008e 0x2c942738cef151a 0x28b426680070022 0x10c4000840b1326) (w 0x264c15f835f09ce 0x1cb436e803b0e0e 0x344443588630f62 0x6c01c8077099a)) (q (w 0x44592802d0056 0x6e0668bdf0002 0x2d2015c12b05a9 0x73c6c3401b8036) (w 0x4342a288e8805b 0x271c1d584c902fa 0x14cc06086a3057e 0xa403b8313134a))))) (q (q (q (q (w 0x42ab80cd1706 0x9340024029816a 0xe627381d516ee 0xa600080290036) (w 0xfda01dc53d0ad9 0x1b744d48c190c4a 0x43400783b114aa 0x7cc43288630c02)) (q (w 0x1a8c33189e511d2 0x114406089b513c2 0x170c29982c5054a 0x1403b81c3134a) (w 0x2b6429085410d7a 0x1b7c2ab8c41056a 0x33434d8639027e 0x44000801b0052))) (q (q (w 0x114430d8662807f 0xfc05482b9000a 0xa431c8001027e 0x1201fc0b50036) (w 0xa401f813f0852 0x2a014c01b0002 0x4e00e80130032 0x427085f105dd)) (q (w 0x1bec0e140198022 0x76008800104ee 0xfe0088b8913dd 0xa40088b8b13b5) (w 0x75400c856a8083 0x3752023c0290002 0x28a44cb88f90672 0x42425f404b948e)))) (q (q (q (w 0x28e44cc8a2b11f6 0x21ac3d8804b0df6 0x11c2a180cd1a22 0x125448c80110002) (w 0xa401f84d3003a 0x2ddc00240478082 0x14e26c853b0097 0x2e3a02ac4e719dd)) (q (w 0x15400040578022 0x1b9411f4059808e 0x1865238a291baa 0x28ac1d5861517b1) (w 0x1b7457e80610df6 0x1a8c43588630f62 0x1040148011099a 0x75402940619232))) (q (q (w 0x4066806100ee 0x11c01480570036 0x11e05a80590a42 0x12e26c80db0095) (w 0x2de42f0829d0009 0x3c33481eb143a 0x6c0238363061a 0x21ac39685df0002)) (q (w 0x4402084d31a22 0x16c32a8dae80a7 0x74c50e85e10af2 0x14c15d88ad00d2) (w 0x15c3c280470d3e 0xfc2698d1110d6 0xbbc00e80cd0082 0x40ea801b0022)))))))) (q (q (q (q (q (q (q (w 0xe1c00240538052 0x298c080826d00b3 0x1a7c02b8053065e 0x344443587b1008e) (w 0x6c177801d019a 0x10401f84d30002 0x1201fc0290022 0x8444cb40538a7e)) (q (w 0x3342ef805311f2 0x12c5bb8077099a 0x4452382ef007e 0xa40ea80410036) (w 0x2de402c403f8002 0x7400c805783aa 0x6600080290036 0x3c1ed802f11ad))) (q (q (w 0xcd41bd83510cd6 0xcf4312835f0942 0x43407482250b76 0x21942ef8a39057e) (w 0x1b74435872d0f62 0x26642668d1110c6 0x1dc02988fb019a 0x1540258b770a42)) (q (w 0xfc37d801909ce 0x6c000800703aa 0x11c2ce80410052 0x8f400f400f816a) (w 0x66000800f05ea 0x265c383803901ad 0x3c00083c70022 0x25416a401b8032)))) (q (q (q (w 0x4ec514802b0152 0x35c0c58707143a 0x3c1e380110002 0x115c01d8004803f) (w 0x641a2801b003e 0x660078001019a 0x115c00e84df0ae1 0x3c0008011164a)) (q (w 0x2c9422b85050032 0x3c00880010032 0x605a800103aa 0x12007c1b50009) (w 0x4635a82c70446 0x1200cc0130179 0x6e5af86390aaa 0x76292836d0fcd))) (q (q (w 0x220200fc1c51921 0x1aa43f340298b3e 0xe6101844a805f 0x8d201dc0630649) (w 0xd7a01fc23305f6 0x540024041857e 0x12d200ac639027e 0x1a74554846b01a6)) (q (w 0x11e26d864108de 0x266a029c6990161 0x72c1324059838a 0x12340ec841f0cf2) (w 0x4c07d81c70916 0xf5202dc0fb03be 0x116a01dc3d10076 0x19f436d406183e6))))) (q (q (q (q (w 0x196062800a80c7 0x1a741698c9511c1 0x6dc005406b8026 0x2262038c46f01ea) (w 0x22cc0f280f7156e 0x226203bc01309b6 0x5cc50d40958172 0x19e0338834813b)) (q (w 0xca40dc81bb04a1 0x242401240a38026 0xe0c05140a58166 0x28e00983290656) (w 0xca446c88e10609 0x33542ad40a78026 0x8452240a98d2a 0xafc1008a1b0e0a))) (q (q (w 0x1c41bb8a27132a 0x18a4676848901be 0x27ac3ab846f1a7a 0x4c51e8a43092a) (w 0x234c0548a428157 0x283406680ab0a2a 0x181402188be8153 0x73425f80e508fa)) (q (w 0x5cc1e680b30766 0x12542ba8995057e 0xc02021c1f31462 0xdf44ca82bf04d2) (w 0xcac24a84c115d6 0x145446981c71486 0x2a450d8bf303e6 0x283451e80cd0156)))) (q (q (q (w 0x22ac06f801e8163 0x71c26780bb0592 0x178c03680628173 0xc0c1dd82dd0bfe) (w 0xeb45fd80b913ae 0xcac51e811b0062 0x14544698995038e 0x9a416440318026)) (q (w 0x71c19584cf00c7 0x283450d851511a6 0x1a7c09182e280db 0x1ae465440b98776) (w 0x24ac24886db07ce 0xcac66a80b902ea 0x24c205cc303038e 0x2e433e81b71b2a))) (q (q (w 0x2c4018806d13ae 0x286c5f98043144e 0x234c19581c70152 0x28f406680ab0a2a) (w 0x16ca018ca43141a 0x234c28a89eb1a7a 0x3034195868b0d6e 0x10e24a86951582)) (q (w 0x15d42e083211329 0x37c0388377144e 0x34f43148ced0912 0x12544f5875708de) (w 0x2a62808c8480db 0x10e444c83d108ea 0xba46948101120a 0x5d43d887e1009a)))))) (q (q (q (q (q (w 0x37c41a883314aa 0x175c1be82c90b1e 0x1c24a84c115d6 0x234c0e381f31462) (w 0x289c34f82bf0a2a 0x140444c40078166 0x6a445540ab8972 0x40408b818f048e)) (q (w 0x36540ba81350156 0x1a7c0038ae1036e 0x14b415f80b3144e 0x291447b89950672) (w 0x71c05380a30c02 0x234c19588d91a7e 0x10c50d806d0a2a 0x28345218031019a))) (q (q (w 0xc6506870b000f 0x2cc22486cf00cd 0x370408b8c528087 0x9941ee8b8c80cf) (w 0x10c513806703b2 0x286c4ad8031147a 0x19dc33c869906ee 0x71c314848b132a)) (q (w 0x234c2378d3d01f6 0x1c289851713d6 0x1e0098495141a 0x2e4a018c4e100ad) (w 0x10e0018a4306de 0x19e0188057947a 0x5c52f4007800e 0x5e315841d00f2)))) (q (q (q (w 0x692036c32b1581 0x4c0d840798026 0x2ae00982648147 0x223a058c01304f1) (w 0x4c14740b98026 0x2f600982a48177 0x66a060c013054d 0x4c27b40c58026)) (q (w 0x34e00981768193 0x17fa06bc0130635 0x4c1a040d98026 0x386009850281b7) (w 0x5ba037c01300dd 0x4c08840e38026 0x3b600982b681d3 0x412010c0130041))) (q (q (w 0x4c05040ef8026 0x8e00980228143 0x2832004c0130011 0x34400540138556) (w 0x123467680708017 0x34f4010840880e3 0x8635a849508de 0x348c290830d0691)) (q (w 0x133c1648a1b01ae 0x69c01089eb01d6 0x4c5228bf711ee 0x10fc469800712b6) (w 0x865068a3d13ae 0x34ca029c0fd00a5 0x865068a3d0042 0x11e4f580470ab5))))) (q (q (q (q (w 0x348c186818105b1 0xafc10681731436 0x69c0758007132a 0x29145068bf711ee) (w 0x11c51e8a270e0a 0x234c506802112b6 0x34615f8da8808f 0x24f41c0841b0889)) (q (w 0x29140698ca51132 0x1afc02383bb0026 0x28f4699802109c6 0x286a009c057141a) (w 0x226405284890732 0x4c3ab886112b6 0x34f42378a27132a 0x28340ae849513d6))) (q (q (w 0x16a41d4836a8043 0xdfc1bc866f0bde 0x1e943fc8487105e 0xd3c28c87ab1072) (w 0x11e26780eb057e 0xc3456083191485 0x8342e68a1b008e 0x1c010895b015a)) (q (w 0x275c00988d31462 0x865138995141a 0x123406f81810bb1 0x34f423780070d32) (w 0x1ac5218319092a 0x344c47b81a70026 0x334a02bc8d3141a 0x19241d284bf0202)))) (q (q (q (w 0x83402b8a1b05fa 0x1ac521831912b6 0x4c46984951a7a 0x1a744ca8a2713ae) (w 0x290a02bc021148a 0x11c18683190ac6 0x5cc10685cd1436 0x15c4f580eb12b6)) (q (w 0x1c5138021148a 0x275c00988d31462 0x1c2010c995141a 0x1d5c24a8d3d08de) (w 0xb2450d404793d6 0x11c07584cf0012 0x11e4eb801311a6 0x6dc04a80530015))) (q (q (w 0x2e23784951a7a 0x14e03f807d06a1 0x30c331812d02b1 0x2d3202bc1d108aa) (w 0x22aa029c06900a6 0x4dc09c805300ae 0x28c40b6816900f6 0x1cac3d187811376)) (q (w 0x69c18c86690f4a 0xad4078807880a7 0x14c06f848d0cf2 0x344c2aa88f7000a) (w 0x1bfc52286390182 0x11bc69e800b1436 0x4c4698007092a 0x6a002ca43141a))))))) (q (q (q (q (q (q (w 0x1784005c6390182 0x26437f8a1b148a 0x11c521800513d6 0x234c4ca802112b6) (w 0x1650689d70026 0xce4372824b11ed 0x1e7c52c8afd1baa 0x26544ad85cd0a32)) (q (w 0x27ac469831913ae 0x289c0ea80130096 0xc521836f148a 0x1384013401b800a) (w 0x2f3c376402183aa 0xb9c10185af0c4e 0x1a9c01088f70672 0x15e400a85e1148a))) (q (q (w 0x1e7c50d8a5910fe 0x1a7c4ad85190132 0x27ac4ca801b057e 0x754521804b0632) (w 0x234c00284e10006 0x142a001c9d70026 0x29450d40058872 0x564ca80030316)) (q (w 0x199c63c86b71819 0x286c2f380db0c22 0x544f580eb05c2 0x2914001801311a6) (w 0x5744ad8995144e 0x1c6a00aca45141a 0x161411d83311072 0xc6430386091baa)))) (q (q (q (w 0x290c05986490b82 0x344c0358a1b11ee 0x4c469847b0316 0x6e15f8003078e) (w 0xf2010c0230309 0x226412f81190066 0x296425f81010926 0x8452184ef0f3e)) (q (w 0x3ac0b98a1b0bce 0x544ca801b13d6 0x138c00988d312b6 0x31da00aca270006) (w 0x13d45528c7901b2 0xc0c34f84e30236 0x1a5c1b489bc8037 0x86181829908de))) (q (q (w 0x2964174810105c5 0x3ac50d80d10f3e 0x290c01089eb0012 0x265415f83390dfe) (w 0x23dc34f84e311a6 0x28341dd8a450036 0x4c001801512b6 0x1a3c63c833e8037)) (q (w 0x861ff889b194a 0x542f283bb0036 0x5600184e30026 0xc00a84070025) (w 0x4e2ad8a0c8007 0x28450d832f0799 0x1a745138a430022 0x27200ac003038e))))) (q (q (q (q (w 0x290c00a801101be 0xfe4699401b8e16 0x6c4f540238006 0x28344ad89950046) (w 0x275c5138a3d0b8a 0x2c9c44c401b8026 0x1b4521402391b2 0x9e05686ff1436)) (q (w 0x27aa019cd5102b9 0xc4ca8033004e 0x9e06689d7144e 0x238405d8327010d) (w 0x1a740e382bb00b2 0x72019c131025e 0x15941bc83af0752 0x1f7c40f82bd07aa))) (q (q (w 0x1eac3d687af153a 0x6a422080690b9a 0x1040f8800c803b 0x208c3c2872d045a) (w 0x16140c381030aca 0x6a400e8dd5097e 0x8342e680690882 0xcc455400d857e)) (q (w 0x130426e89eb001a 0x28c44dd8007092a 0x290c4ca80ef11ee 0x2ea00ec003014e) (w 0x238408b80478116 0x3ec237805b1bce 0x1ba025c69d038e 0x2262029cde708ee)))) (q (q (q (w 0x2ea02bc12d00b2 0x49c042805911c2 0xaec02b8053022e 0x27ac267800d1156) (w 0x290c00e80d50096 0x3bc47b8995014e 0x3340138a450d3a 0x26ec0038495038e)) (q (w 0x275c51380031462 0x52006ca0d0036 0x444f58a1b0292 0x171c0018a431aa2) (w 0x26543858a3d144e 0x2834009895b147a 0x95c19982408023 0x17041e6802504fa))) (q (q (w 0x27ac0368a1b1a0e 0x55c5188a431aa2 0x1bfc4ad8003132a 0x289c5228a0d0022) (w 0x5cc01e8a1a802b 0x138c4ca80df025a 0x97c31e80a28037 0x37414980bd16be)) (q (w 0x165c09989bd08ee 0x124c1c488990036 0x71c271895b144e 0x5403b89eb0d3a) (w 0x6e008800d0006 0x286c1f88547008d 0x12fc6ca80750766 0x6c080811d022e)))))) (q (q (q (q (q (w 0x5434e807713d6 0xc4ad81c7132a 0x4400684e3144e 0x7240fd400d80ce) (w 0x640318a1a8023 0xc0e3800d01a6 0x560098d3313d6 0x28f400ccd511a65)) (q (w 0x283200dc003141a 0x275c00d8a3d002a 0x644f5401592b6 0x275c0018015099e) (w 0xa00aca3d141a 0x3bc522815d0046 0x6600a8a0d0006 0x18cc21d8de30dd9))) (q (q (w 0x2a200dc84d008a 0x22641e8817515c2 0x1f64080801b0872 0x167c694833705d2) (w 0x1eac3ee888301be 0xdf403082c9009a 0xce429681f30bae 0x29142678a1b057e)) (q (w 0x29c4f58009132a 0x12546a8832b11b2 0x167451889bb000e 0x71c321800d0d3e) (w 0x155444c401b8006 0x137434f863900b6 0x3400ecb8d08de 0x23dc00d8a430006)))) (q (q (q (w 0x28344ad80150032 0x45c099402393ae 0x3b45a6808500be 0x22ac186851d0066) (w 0x119458f877f01be 0x7cc03082c9084e 0x2c2dc85e11436 0x265437f8a450182)) (q (w 0x28c4003802313d6 0x290c00181c7001a 0x5400c88f70036 0x1e4eb8a0d12b6) (w 0x1c267801d13d5 0x34001801b1486 0x544ad8a0d13ae 0x10c003c01911ee))) (q (q (w 0x1e0038031147a 0x24c457081b71b29 0x3419580131a46 0xc0e3800709c6) (w 0x2e5068a3d1a66 0x1c00580110005 0x164c3278c428017 0x23640048c8b1a7e)) (q (w 0xeec2718d510656 0x291437f8a430bca 0x1c006800b0006 0x138c0104003941a) (w 0x26f2004c5e50776 0xc13985770a3e 0xeec00585e50012 0x3400384e30606))))) (q (q (q (q (w 0x1bd431f80aa8007 0x262738422800f 0x290a005c02d0501 0x532006c0030b6a) (w 0x28f2008c2bf041a 0x4e00189fd04f6 0x56001846713f9 0x66001814313f9)) (q (w 0x6e03c8355010d 0x7650d818b13d5 0x148429482f91489 0x107c2fd86628043) (w 0xa2c44c81f90736 0xe4252402381f6 0x37c43cf86dd1352 0x170c31c834d1436))) (q (q (w 0x289c0108143148a 0x275c4ca82bf0992 0x155c00189fd03d2 0x80c197844a804b) (w 0x1b744d48a65094a 0x286c6f8879f14b2 0x132451385c30c72 0x275c00189fd057e)) (q (w 0x9447b852b08ce 0xc4fe81e9132a 0x444ca40258aae 0x7a44eb83ab0b9a) (w 0x462ab800313fa 0x11fc1df8377046d 0x4644f5889908c6 0x286c0f5818b0bce)))) (q (q (q (w 0x2b7c54e8669163e 0x27f44ca84bf0f56 0x1564013c34d0006 0x291447b8021144e) (w 0xc4fe85290a56 0x26c6204031804a 0x72019c34d0172 0x1e7c17b866908c6)) (q (w 0xc4fe8193041a 0x2cc2fc401d857e 0x9c28986cb13d6 0x27f40a18a45004a) (w 0xcc5138003132a 0x27f40a18a45004a 0xfc35540278006 0x226435d82b5065e))) (q (q (w 0xafc00e8a270172 0x23dc00189fd132a 0xc40a18a45004e 0x76012800313fa) (w 0x18e434d8c7f0569 0x80c19786ff148a 0x29641e482eb05d2 0x19a4079879f144e)) (q (w 0x286c1e38995057e 0x7426189eb0316 0x4c012800313fa 0x336a00ec00d12b6) (w 0x1a41d585cd0106 0x8c15a40258882 0x2ac31e834d0b86 0x162011c1bd1802))))))))) (q (q (q (q (q (q (q (w 0x9421188ab0262 0x14840118a270bd6 0x2ac31e80cf16be 0xa2c07088991802) (w 0x145c4f588d301f6 0x275c0de89950a26 0x9e2ab89fd03d2 0xcb40b5841507f9)) (q (w 0xf4401d8c4f018e 0x1d643f085d9163e 0x20fc41e87850e5a 0x189c2e6820d0122) (w 0x67437a8a27026a 0x8424e855d0abe 0x26ec29085230a4e 0x43c08381011462))) (q (q (w 0x50c522834d037a 0x27f44ca810d11ee 0x357c2b240218006 0x234c331843708aa) (w 0x27ac36880230c02 0x1cb4232881f10fa 0x7cc2eb86690f4a 0x310450d86a50136)) (q (w 0x18e406085c3056a 0xc4fe81e913ae 0x1b42011c34d0aae 0xe2c3058005005e) (w 0x13c5aa83d0800b 0x1a64002840b0876 0x286c51889bb08f6 0x3c07180be800b)))) (q (q (q (w 0x27ac07588d30156 0x1c643e48841000a 0x70406f8c4f0e26 0x1f6c45585d90082) (w 0xbf443b877d0f3e 0x17341068083004a 0x840118a270756 0x50c522834d004e)) (q (w 0x275c0f480130c86 0x256c08085571376 0x23dc0de810f020e 0x27f400e8995021a) (w 0x2fe2002c00d0006 0x1b0457e88570936 0x2cc2ba85c10f3e 0x5c2007c2bf0cd2))) (q (q (w 0x7fc01b814501f2 0x46412f80bd06b6 0x234c0da88990562 0x179c4f584c30c9a) (w 0x289c0078a1b0316 0x645228033069a 0x6f400680050026 0x265415f810d11ee)) (q (w 0x74080800313fa 0x8141bd400592b6 0x1a41568231045e 0xd5c064400f8bba) (w 0x14ac47b834d01d2 0x9451340198a42 0x30040e080c11156 0x12842638620803b))))) (q (q (q (q (w 0x1c8c0688625067a 0x1eac3d78adf14aa 0x286c19782e91aa6 0x289c06085c306c6) (w 0x7447b810d0022 0x3344ca82bf0032 0xc6446981c70026 0x275c0f48015001a)) (q (w 0xc342ab800313fa 0x147417b4011800a 0x320425f401d8ffa 0x38460040218e36) (w 0xbcc6d8865e8047 0x289c1e486390182 0x8c47b810d0042 0x27f40c580fb1436))) (q (q (w 0x71c4ca80cd078e 0x164450d40218006 0x289c05883c30136 0xd5c0a280810d22) (w 0xd3401982b90566 0x27f45188c0101d2 0x265406686df0006 0x43400e4023838e)) (q (w 0x130c289802311ee 0xafc01089eb08c6 0x540668019132a 0xc64188831711a6) (w 0x44009800d0d7e 0x27f45188005061a 0x1cc21a40058006 0x14fc6518570801b)))) (q (q (q (w 0x15c420c81828023 0x51c06240138ad6 0x283421586fc802b 0x291451e8019800a) (w 0x86229818c803b 0x3c51388ab0056 0x29643c0809f097e 0xcc43cf87a30f4a)) (q (w 0x28c456b85d9065e 0x23dc0868a3d057e 0x27f44ca84e7151a 0x10ac52183190006) (w 0x8e0028a0d12b6 0x11cc01083e10505 0x7542738073001a 0x2422f8282801b))) (q (q (w 0x2615687a11436 0x4cc02f800d1156 0x177418c802301be 0x290c0ea89d7147a) (w 0x139c00e895b0856 0x364ca8005141a 0x4e469801305b5 0x139c00e81d5001a)) (q (w 0x172006c005141a 0x200410187df182e 0x13142318bc705ee 0x8c2908cee8047) (w 0x177405780690886 0x289c34d8d95147a 0x2a3447b810d0992 0x6644554025898a)))))) (q (q (q (q (q (w 0x289c2bc8025004f 0x2a3447b810d0992 0x96262812d025e 0x5840af80ab011d) (w 0xd54003402f8a8a 0x33f422f841d02f2 0x3c0118064800f 0xcc440287b10f0a)) (q (w 0x60c6a98bc7011a 0x1a422180070a42 0x15e434d85dd015e 0x23dc08684c9144e) (w 0x234c0e48025005e 0x283415f801d0c9a 0x64450d84c5000a 0x144518899513ae))) (q (q (w 0xc4fe800d13d6 0x30a011c95b147a 0x124044801f06b6 0x22ac00d812b0056) (w 0x4342648a270046 0x286c012802f11ee 0x72451e8a310322 0x74028864d11a6)) (q (w 0x26540028a0d057e 0x275c00689eb098a 0x6e4ad800313fa 0x93418480170305) (w 0x289c0e480af000e 0xafc47b810d0992 0xc4fe8005141a 0x9c098895b13ae)))) (q (q (q (w 0x94017801b0262 0x28c40c88a1b003a 0x193446981c9147a 0xafc4ad89d7098a) (w 0x344f58051132a 0x14506800313fa 0x60c01088aa801b 0x1e0404f8055001e)) (q (w 0x1e8c3d2833114b2 0x28c40aa8ad70f3e 0xafc4ad800313fa 0x28342158a430632) (w 0x1a4004400f800a 0x7544ad85dd1156 0x37c2158a430632 0x139c54688f7001e))) (q (q (w 0x275c51e8005141a 0x840c18cee8013 0x24009400f89ce 0x28340ea84e7001e) (w 0x48c0064009800a 0x4e0948a8c801f 0x60c20e862f14bd 0x4a4003824d0ae2)) (q (w 0x289c007801303aa 0x131432688d30992 0xc4fe82bf12b6 0x2654080800913d6) (w 0x64522842b1486 0x283400689d7147a 0x4a40cc4007800a 0x131432688d3000e))))) (q (q (q (q (w 0x64522800913d6 0xc4fe842b1486 0xafc4eb8005141a 0x1e0068a3d132a) (w 0x10404b81d71155 0x1ebc0738adf0eb6 0xce45328ad70f56 0x148415488f7021a)) (q (w 0x2ddc52180550632 0x28c44dd81d50856 0x139c4ad800313fa 0x264698005141a) (w 0x13c1f0400d932a 0x3ec01a8b770ae2 0x139c00681c9085e 0x15fa006c005141a))) (q (q (w 0x4444c8bb70596 0xb6c0e484e716ee 0xc006800901f6 0x145068007132a) (w 0x2ddc0c180548013 0x1450684e703aa 0x260038009148a 0x3615480151131)) (q (w 0xd8c3c5830d0051 0xba4020832f0666 0x81440287b10e5a 0x118c15f82f70942) (w 0x454442400f80a2 0x189c2f086ed144e 0x256c30986630cce 0x460028a0d08a2)))) (q (q (q (w 0xbfc3fc8df90195 0x286c6f8879f0f4a 0x77435383330022 0x1484007824f0ea2) (w 0x193446981c9005a 0x26ec518826100a2 0x27f42628463079e 0x14506895b0006)) (q (w 0xa6c3be4013857e 0x16e42f0822f144e 0x198c33382e50c4e 0xc4fe86130022) (w 0x14506845112b6 0x441838a1a8023 0x1a435380131c12 0xb4290800f049e))) (q (q (w 0x14432688d30392 0xf3c4dd8a3104c2 0xc4fe84c508c6 0xafc0028a0d12b6) (w 0x8e40cb8362801f 0x34016800f061a 0x193446981c901c2 0x27f402882bf098a)) (q (w 0x3e0028a0d0006 0x3c00681a31155 0x19344698131025e 0xafc0028a0d098a) (w 0x3600189fd00a2 0x32007c1c90909 0x291405b800f0252 0x131432688d3000e))))))) (q (q (q (w 0xafc0028a0d13ae 0x244f58051132a 0x2a006c00313fa 0x1f9a005c545069a) (w 0x20d46fc80930902 0x167c16b87fb100a 0x7cc2eb82c901ca 0x132451385c31436)) (q (w 0x1440038a311376 0x275c2628261079e 0x27ac2318995057e 0x256c00189fd0012) (w 0x2c47b400f801a 0x1c0078101021a 0x131432688d30392 0x1444ca82bf13ae))) (q (w 0xc4fe800913d6 0xe0068005141a 0x740028a0d080e 0x42c6818182800f) (w 0x14506800309d6 0x5a8001000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  intro h58 h59 h64 h76 h92 h96 h103 h110
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z933 u84 84) u90 90),Z4132,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u101 Z1891 101),Z2753⟩,⟨⟨(R Z272 u5 5),Z3881,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1133 21),(R Z2140 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z512,(R Z3983 u90 90),Z512,Z512⟩,(R u85 Z1475 85),(R u101 Z2317 101),(R u64 Z3269 64)⟩,⟨⟨Z736,(R Z4052 u91 91),Z736,Z736⟩,Z1728,Z2548,Z3512⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z988 u91 91),Z4148,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u101 Z1938 101),Z2802⟩,⟨⟨Z331,Z3909,Z331,Z331⟩,Z1180,(R Z2193 u59 59),(R u64 Z3069 64)⟩,⟨⟨(R Z564 u91 91),Z4001,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1529 96),Z2382,Z3327⟩,⟨⟨Z776,Z4082,Z776,Z776⟩,Z1761,Z2606,Z3564⟩⟩,⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4164,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z2029,(R Z2855 u103 103)⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,(R u57 Z1242 57),Z2223,(R u64 Z3160 64)⟩,⟨⟨(R Z643 u5 5),(R (R Z4017 u84 84) u90 90),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1577 u32 32),Z2414,Z3399⟩,⟨⟨(R u96 Z811 96),Z4100,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1811,Z2651,Z3610⟩⟩,⟨⟨⟨Z147,Z3854,Z147,Z147⟩,(R u21 Z1084 21),Z2064,Z2908⟩,⟨⟨Z465,(R Z3965 u91 91),Z465,Z465⟩,Z1353,(R u76 Z2256 76),(R u64 Z3214 64)⟩,⟨⟨Z684,(R (R Z4034 u90 90) u91 91),Z684,Z684⟩,(R u96 (R u92 Z1649 92) 96),(R u64 Z2451 64),Z3470⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4116,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1857,Z2674,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,Z4136,Z943,Z943⟩,(R (R u101 (R Z1904 u69 69) 101) u103 103),Z2771⟩,⟨⟨Z288,Z3888,Z288,Z288⟩,(R u21 Z1143 21),(R Z2164 u110 110),(R u121 Z2939 121)⟩,⟨⟨Z529,Z3989,Z529,Z529⟩,(R u85 Z1493 85),Z2330,(R u64 Z3276 64)⟩,⟨⟨Z744,(R Z4056 u91 91),Z744,Z744⟩,Z1735,(R Z2562 u58 58),Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4152,Z1001,Z1001⟩,(R u37 Z1960 37),Z2811⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3914,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1194,Z2197,(R u57 Z3111 57)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4005,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u96 Z1541 96),Z2388,Z3335⟩,⟨⟨Z786,Z4086,Z786,Z786⟩,Z1771,(R Z2618 u59 59),Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),Z2035,(R u64 Z2868 64)⟩,⟨⟨(R u1 Z414 1),Z3953,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1256,Z2228,Z3168⟩,⟨⟨Z650,(R Z4022 u84 84),Z650,Z650⟩,(R u96 Z1587 96),Z2421,Z3417⟩,⟨⟨(R u76 Z816 76),Z4104,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1819,Z2655,Z3632⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,(R u85 Z1105 85),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z477,Z3970,Z477,Z477⟩,(R (R Z1364 u28 28) u59 59),(R u76 Z2264 76),Z3227⟩,⟨⟨Z694,(R Z4039 u90 90),Z694,Z694⟩,(R u37 (R u1 Z1672 1) 37),(R Z2483 u110 110),Z3489⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4120,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1868,(R (R Z2695 u84 84) u124 124),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4140,Z954,Z954⟩,(R u37 Z1910 37),Z2790⟩,⟨⟨(R Z296 u69 69),(R Z3900 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R Z2168 u110 110),(R u121 Z2943 121)⟩,⟨⟨(R Z533 u12 12),Z3993,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1507,Z2340,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z748,(R Z4060 u91 91),Z748,Z748⟩,Z1751,Z2588,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1015 u28 28),(R Z4156 u124 124),(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 Z1971 37),Z2824⟩,⟨⟨Z360,Z3940,Z360,Z360⟩,(R u96 Z1216 96),Z2207,(R u57 Z3124 57)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4009,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1565,Z2395,Z3351⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4090,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1782,Z2643,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2051,Z2889⟩,⟨⟨(R u65 Z434 65),Z3957,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1294,Z2235,(R Z3183 u58 58)⟩,⟨⟨(R Z666 u69 69),(R Z4026 u84 84),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1599,(R Z2430 u103 103),Z3445⟩,⟨⟨(R u96 (R u76 Z820 76) 96),Z4108,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,Z1839,Z2660,Z3641⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3870,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨(R Z481 u12 12),Z3974,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1449 21),(R u37 Z2278 37),(R Z3259 u128 128)⟩,⟨⟨Z718,(R Z4043 u90 90),Z718,Z718⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2487 u110 110) u128 128),Z3496⟩,⟨⟨Z897,Z4124,Z897,Z897⟩,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4144,Z981,Z981⟩,(R u101 Z1932 101),Z2794⟩,⟨⟨Z308,Z3905,Z308,Z308⟩,(R u85 Z1168 85),Z2179,(R u121 Z2980 121)⟩,⟨⟨(R u76 Z543 76),Z3997,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1519,Z2346,Z3321⟩,⟨⟨Z771,(R Z4064 u91 91),Z771,Z771⟩,Z1755,Z2592,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1049 21),Z4160,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z2016,Z2837⟩,⟨⟨Z377,(R Z3944 u90 90),Z377,Z377⟩,(R u96 Z1223 96),Z2219,(R u121 Z3138 121)⟩,⟨⟨Z621,Z4013,Z621,Z621⟩,Z1572,Z2406,Z3376⟩,⟨⟨(R u96 Z806 96),Z4096,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1791,Z2647,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),Z2055,Z2898⟩,⟨⟨(R u65 Z449 65),Z3961,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1311 u28 28) u58 58),Z2250,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z677,(R Z4030 u84 84),Z677,Z677⟩,(R u96 (R u92 Z1638 92) 96),(R u64 Z2438 64),Z3458⟩,⟨⟨Z830,Z4112,Z830,Z830⟩,Z1845,Z2664,Z3651⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1129,(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z496 76),Z3979,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u21 Z1462 21),(R u37 Z2291 37),Z3263⟩,⟨⟨(R Z723 u110 110),(R (R Z4047 u90 90) u124 124),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1723,(R u121 Z2516 121),Z3505⟩,⟨⟨Z903,Z4128,Z903,Z903⟩,(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z4133,Z936,Z936⟩,(R u101 Z1892 101),Z2764⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,(R u21 Z1140 21),(R Z2141 u58 58),(R u121 Z2936 121)⟩,⟨⟨Z524,(R Z3984 u90 90),Z524,Z524⟩,(R u85 Z1481 85),(R u101 Z2320 101),(R u64 Z3270 64)⟩,⟨⟨Z740,(R Z4053 u91 91),Z740,Z740⟩,Z1729,Z2551,Z3514⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z990,Z4149,Z990,Z990⟩,(R u101 Z1941 101),Z2803⟩,⟨⟨Z332,Z3910,Z332,Z332⟩,Z1182,(R Z2194 u59 59),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4002,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u96 Z1530 96),Z2383,Z3328⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,Z1763,Z2610,Z3568⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1060 85),(R Z4165 u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z2030,Z2859⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,(R u57 Z1245 57),Z2224,(R u64 Z3161 64)⟩,⟨⟨Z645,(R (R Z4018 u84 84) u91 91),Z645,Z645⟩,(R Z1578 u32 32),Z2415,Z3408⟩,⟨⟨(R u96 Z813 96),Z4101,(R u96 Z813 96),(R u96 Z813 96)⟩,(R Z1813 u103 103),Z2652,Z3612⟩⟩,⟨⟨⟨Z151,Z3858,Z151,Z151⟩,(R u21 Z1085 21),(R u57 Z2067 57),(R Z2909 u128 128)⟩,⟨⟨Z466,Z3967,Z466,Z466⟩,Z1355,(R u76 Z2258 76),(R u64 Z3215 64)⟩,⟨⟨Z687,(R Z4036 u90 90),Z687,Z687⟩,(R (R u96 Z1656 96) u128 128),(R u64 Z2454 64),Z3471⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4117,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1865,Z2676,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,Z4137,Z944,Z944⟩,Z1905,Z2776⟩,⟨⟨Z290,Z3892,Z290,Z290⟩,(R u21 Z1144 21),(R Z2165 u110 110),(R u121 Z2940 121)⟩,⟨⟨Z530,Z3990,Z530,Z530⟩,Z1496,Z2333,(R u64 Z3278 64)⟩,⟨⟨Z745,(R Z4057 u91 91),Z745,Z745⟩,Z1737,(R Z2563 u58 58),Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u28 28),Z4153,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u37 Z1961 37),Z2812⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z3915 u124 124),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1195,Z2201,(R u57 Z3112 57)⟩,⟨⟨(R u76 Z604 76),Z4006,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u96 Z1542 96),Z2389,Z3337⟩,⟨⟨Z792,Z4087,Z792,Z792⟩,Z1773,(R Z2619 u59 59),Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),Z2048,(R u64 Z2874 64)⟩,⟨⟨(R u1 Z417 1),Z3954,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1280 121),Z2229,(R u64 Z3172 64)⟩,⟨⟨Z651,(R Z4023 u84 84),Z651,Z651⟩,(R u96 Z1588 96),Z2424,Z3424⟩,⟨⟨(R u96 Z817 96),Z4105,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1820,Z2656,Z3635⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z478,Z3971,Z478,Z478⟩,(R (R Z1365 u28 28) u59 59),(R u76 Z2267 76),Z3231⟩,⟨⟨Z695,(R Z4040 u90 90),Z695,Z695⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2484 u110 110) u128 128),Z3491⟩,⟨⟨Z883,(R Z4121 u124 124),Z883,Z883⟩,Z1869,(R (R Z2697 u84 84) u124 124),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4141,Z956,Z956⟩,(R u37 Z1911 37),Z2791⟩,⟨⟨(R Z298 u69 69),(R Z3901 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R Z2169 u110 110),(R u121 Z2945 121)⟩,⟨⟨(R Z534 u12 12),Z3994,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1510,Z2341,Z3317⟩,⟨⟨Z749,(R Z4061 u91 91),Z749,Z749⟩,Z1752,Z2589,Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1044 21),(R Z4157 u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1972 37),Z2829⟩,⟨⟨Z370,Z3941,Z370,Z370⟩,(R u96 Z1217 96),Z2214,Z3129⟩,⟨⟨(R u76 Z613 76),Z4010,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1566,Z2399,Z3352⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4092,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1785,Z2644,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z2052,Z2892⟩,⟨⟨(R u65 Z437 65),(R Z3958 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,Z2237,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z669 u69 69),(R Z4027 u84 84),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1605 u91 91),(R Z2432 u103 103),Z3446⟩,⟨⟨(R u76 Z821 76),Z4109,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1842,Z2661,Z3642⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3871,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1110 85),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z486 76),Z3976,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1452 21),(R u37 Z2284 37),(R Z3260 u128 128)⟩,⟨⟨(R Z719 u110 110),(R Z4044 u90 90),(R Z719 u110 110),(R Z719 u110 110)⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3498⟩,⟨⟨Z898,Z4125,Z898,Z898⟩,(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4145 u124 124),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,(R u101 Z1934 101),Z2795⟩,⟨⟨Z317,Z3906,Z317,Z317⟩,(R u85 Z1169 85),Z2185,(R u121 Z3036 121)⟩,⟨⟨(R u76 Z545 76),Z3998,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1520,Z2347,Z3322⟩,⟨⟨Z772,Z4079,Z772,Z772⟩,Z1756,Z2593,Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1050 21),Z4161,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z2022,Z2839⟩,⟨⟨Z379,(R Z3945 u91 91),Z379,Z379⟩,(R u96 Z1228 96),Z2220,(R u121 Z3143 121)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,Z1573,Z2409,Z3384⟩,⟨⟨(R u76 Z808 76),(R Z4097 u124 124),(R u76 Z808 76),(R u76 Z808 76)⟩,Z1799,Z2648,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),Z2057,Z2904⟩,⟨⟨(R u65 Z450 65),Z3962,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1312 u28 28) u58 58),Z2251,(R Z3209 u110 110)⟩,⟨⟨Z678,(R (R Z4031 u84 84) u124 124),Z678,Z678⟩,(R u96 (R u92 Z1643 92) 96),(R u64 Z2441 64),Z3465⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4113,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1851,Z2665,Z3652⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,(R u21 Z1130 21),Z2117,(R u121 Z2932 121)⟩,⟨⟨(R u76 Z498 76),Z3980,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u21 Z1464 21),Z2299,(R u64 Z3265 64)⟩,⟨⟨Z724,(R Z4048 u90 90),Z724,Z724⟩,Z1724,Z2537,Z3506⟩,⟨⟨Z906,Z4129,Z906,Z906⟩,(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,Z4134,Z941,Z941⟩,(R u101 Z1898 101),Z2766⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,(R u21 Z1141 21),(R Z2142 u58 58),(R u121 Z2937 121)⟩,⟨⟨Z525,(R Z3985 u91 91),Z525,Z525⟩,(R u85 Z1487 85),(R u101 Z2322 101),(R u64 Z3272 64)⟩,⟨⟨Z742,(R Z4054 u91 91),Z742,Z742⟩,Z1732,Z2557,Z3515⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,Z4150,Z992,Z992⟩,(R Z1957 u110 110),Z2804⟩,⟨⟨Z334,Z3911,Z334,Z334⟩,Z1188,(R Z2195 u59 59),Z3105⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4003,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1536,Z2386,Z3330⟩,⟨⟨Z779,Z4084,Z779,Z779⟩,Z1765,(R Z2615 u59 59),Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1061 85),(R Z4166 u124 124),(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z2033,(R u64 Z2861 64)⟩,⟨⟨Z406,Z3951,Z406,Z406⟩,(R u57 Z1248 57),Z2225,(R u64 Z3162 64)⟩,⟨⟨Z647,(R Z4020 u84 84),Z647,Z647⟩,(R u96 Z1582 96),Z2418,Z3412⟩,⟨⟨(R u76 Z814 76),Z4102,(R u76 Z814 76),(R u76 Z814 76)⟩,(R Z1814 u103 103),Z2653,Z3613⟩⟩,⟨⟨⟨Z153,Z3859,Z153,Z153⟩,Z1102,(R u57 Z2070 57),(R Z2910 u128 128)⟩,⟨⟨Z469,Z3968,Z469,Z469⟩,Z1358,Z2260,(R u64 Z3220 64)⟩,⟨⟨Z688,(R Z4037 u90 90),Z688,Z688⟩,Z1659,Z2457,Z3475⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4118,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1866,Z2679,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,(R Z4138 u124 124),Z945,Z945⟩,(R u37 Z1906 37),Z2777⟩,⟨⟨Z291,Z3896,Z291,Z291⟩,(R u21 Z1145 21),(R Z2166 u110 110),(R u121 Z2941 121)⟩,⟨⟨Z531,Z3991,Z531,Z531⟩,Z1500,Z2335,(R u64 Z3281 64)⟩,⟨⟨Z746,(R Z4058 u91 91),Z746,Z746⟩,Z1749,(R Z2565 u58 58),Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u28 28),Z4154,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 Z1969 37),Z2813⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3916,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1201,Z2202,(R u57 Z3117 57)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4007,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1546,Z2392,Z3339⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4088,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1774,Z2641,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),Z2049,Z2882⟩,⟨⟨(R u1 Z420 1),Z3955,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1282 u90 90) u91 91),Z2231,(R u64 Z3174 64)⟩,⟨⟨Z654,(R Z4024 u84 84),Z654,Z654⟩,(R u96 Z1589 96),Z2427,Z3427⟩,⟨⟨Z818,Z4106,Z818,Z818⟩,Z1822,Z2657,Z3637⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1107 85),(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨⟨Z479,Z3972,Z479,Z479⟩,(R (R Z1366 u28 28) u59 59),(R Z2270 u124 124),(R Z3237 u59 59)⟩,⟨⟨Z697,(R Z4041 u90 90),Z697,Z697⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2485 u110 110) u128 128),Z3493⟩,⟨⟨Z894,Z4122,Z894,Z894⟩,Z1870,(R (R Z2698 u84 84) u124 124),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z4142,Z959,Z959⟩,(R u37 Z1912 37),Z2792⟩,⟨⟨Z300,(R Z3902 u91 91),Z300,Z300⟩,(R u85 Z1159 85),Z2170,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z539 76),Z3995,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1517,Z2342,Z3318⟩,⟨⟨Z764,(R (R Z4062 u91 91) u124 124),Z764,Z764⟩,Z1753,Z2590,Z3543⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1046 21),Z4158,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1973 37),Z2830⟩,⟨⟨Z375,Z3942,Z375,Z375⟩,Z1218,Z2217,(R u121 Z3132 121)⟩,⟨⟨Z618,(R Z4011 u124 124),Z618,Z618⟩,Z1570,Z2400,Z3372⟩,⟨⟨(R u76 Z804 76),Z4093,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1787,Z2645,Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),Z2053,Z2895⟩,⟨⟨(R u65 Z440 65),Z3959,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1305,Z2240,(R Z3206 u128 128)⟩,⟨⟨(R Z670 u69 69),(R Z4028 u84 84),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 (R u92 Z1633 92) 96),(R Z2434 u103 103),Z3449⟩,⟨⟨(R u96 (R u76 Z822 76) 96),Z4110,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,Z1843,Z2662,Z3644⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3872,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z489 76),Z3977,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1456 21),(R u37 Z2287 37),(R Z3261 u128 128)⟩,⟨⟨(R Z720 u110 110),(R Z4045 u90 90),(R Z720 u110 110),(R Z720 u110 110)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3500⟩,⟨⟨Z899,Z4126,Z899,Z899⟩,(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4146,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,(R u101 Z1935 101),Z2796⟩,⟨⟨(R Z323 u5 5),Z3907,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),Z2188,(R u121 Z3037 121)⟩,⟨⟨(R u76 Z547 76),Z3999,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1524 u32 32),Z2348,Z3323⟩,⟨⟨Z773,Z4080,Z773,Z773⟩,Z1758,Z2594,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1053 21),(R Z4162 u124 124),(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z2023,Z2841⟩,⟨⟨Z400,Z3947,Z400,Z400⟩,(R Z1231 u84 84),Z2221,(R u121 Z3144 121)⟩,⟨⟨(R Z640 u5 5),Z4015,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1575 u32 32),Z2411,Z3385⟩,⟨⟨(R u96 (R u76 Z809 76) 96),(R Z4098 u124 124),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,Z1800,Z2649,Z3608⟩⟩,⟨⟨⟨Z139,Z3840,Z139,Z139⟩,(R u21 Z1082 21),(R Z2059 u103 103),(R Z2906 u128 128)⟩,⟨⟨Z455,(R Z3963 u84 84),Z455,Z455⟩,(R Z1313 u58 58),(R u76 Z2253 76),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z681,(R Z4032 u84 84),Z681,Z681⟩,(R u96 (R u92 Z1644 92) 96),(R u64 Z2443 64),Z3467⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4114,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1854,Z2666,Z3653⟩⟩,⟨⟨⟨Z258,Z3879,Z258,Z258⟩,(R u21 Z1131 21),Z2135,(R u121 Z2933 121)⟩,⟨⟨(R u76 Z500 76),(R Z3981 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1467 21),(R u101 Z2313 101),(R u64 Z3266 64)⟩,⟨⟨Z731,(R Z4049 u90 90),Z731,Z731⟩,Z1726,Z2541,Z3508⟩,⟨⟨Z908,(R Z4130 u124 124),Z908,Z908⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z4135,Z942,Z942⟩,(R u101 Z1901 101),Z2770⟩,⟨⟨Z287,Z3887,Z287,Z287⟩,(R u21 Z1142 21),(R Z2143 u58 58),(R u121 Z2938 121)⟩,⟨⟨Z528,(R Z3986 u91 91),Z528,Z528⟩,(R u85 Z1490 85),(R Z2325 u110 110),(R u64 Z3275 64)⟩,⟨⟨Z743,(R Z4055 u91 91),Z743,Z743⟩,Z1734,Z2560,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,(R Z4151 u124 124),Z995,Z995⟩,(R u37 Z1959 37),Z2806⟩,⟨⟨Z343,Z3913,Z343,Z343⟩,Z1189,(R Z2196 u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4004,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u96 Z1540 96),Z2387,Z3331⟩,⟨⟨Z781,Z4085,Z781,Z781⟩,Z1770,(R Z2616 u59 59),Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1062 85),Z4167,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z2034,Z2863⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),Z2226,Z3167⟩,⟨⟨Z648,(R Z4021 u84 84),Z648,Z648⟩,(R u96 Z1583 96),Z2420,Z3415⟩,⟨⟨(R u96 (R u76 Z815 76) 96),Z4103,(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,Z1818,Z2654,Z3620⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,(R u85 Z1104 85),(R u57 Z2074 57),(R Z2911 u128 128)⟩,⟨⟨Z476,Z3969,Z476,Z476⟩,(R (R Z1363 u28 28) u59 59),(R u76 Z2262 76),(R u64 Z3221 64)⟩,⟨⟨Z689,(R Z4038 u90 90),Z689,Z689⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2482 u110 110) u128 128),Z3488⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4119,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1867,Z2685,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z946,Z4139,Z946,Z946⟩,(R u37 Z1907 37),Z2778⟩,⟨⟨Z293,Z3899,Z293,Z293⟩,Z1154,Z2167,(R u121 Z2942 121)⟩,⟨⟨Z532,Z3992,Z532,Z532⟩,Z1506,Z2336,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨Z747,(R Z4059 u91 91),Z747,Z747⟩,Z1750,(R Z2567 u58 58),Z3524⟩⟩,⟨⟨⟨Z61,Z3776,Z61,Z61⟩,⟨(R Z1014 u28 28),Z4155,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 Z1970 37),Z2823⟩,⟨⟨Z353,Z3917,Z353,Z353⟩,(R Z1206 u32 32),Z2203,(R u57 Z3118 57)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4008,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1553,Z2394,Z3341⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4089,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1775,Z2642,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),Z2050,Z2888⟩,⟨⟨Z429,Z3956,Z429,Z429⟩,Z1293,Z2234,Z3178⟩,⟨⟨(R Z665 u69 69),(R Z4025 u84 84),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1595,(R Z2429 u103 103),Z3441⟩,⟨⟨(R u96 Z819 96),Z4107,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1825,Z2658,Z3639⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3868,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨(R Z480 u12 12),Z3973,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1447,Z2276,(R Z3258 u128 128)⟩,⟨⟨Z705,(R Z4042 u90 90),Z705,Z705⟩,(R u101 (R u65 Z1692 65) 101),(R Z2486 u128 128),Z3495⟩,⟨⟨Z896,Z4123,Z896,Z896⟩,(R u37 Z1873 37),(R (R Z2699 u84 84) u124 124),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z4143,Z962,Z962⟩,(R u37 Z1913 37),Z2793⟩,⟨⟨Z305,Z3904,Z305,Z305⟩,(R u85 Z1166 85),Z2174,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z542 76),Z3996,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1518,Z2345,Z3319⟩,⟨⟨Z766,(R Z4063 u91 91),Z766,Z766⟩,Z1754,Z2591,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1048 21),Z4159,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z2011,Z2832⟩,⟨⟨Z376,(R Z3943 u84 84),Z376,Z376⟩,(R u96 Z1222 96),Z2218,(R u121 Z3137 121)⟩,⟨⟨Z619,(R Z4012 u124 124),Z619,Z619⟩,Z1571,Z2401,Z3375⟩,⟨⟨Z805,Z4095,Z805,Z805⟩,Z1788,Z2646,Z3601⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3833,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),Z2054,Z2897⟩,⟨⟨(R u65 Z443 65),Z3960,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2245 u12 12),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z671,(R Z4029 u84 84),Z671,Z671⟩,(R u96 (R u92 Z1637 92) 96),Z2435,Z3456⟩,⟨⟨(R u96 Z823 96),(R Z4111 u124 124),(R u96 Z823 96),(R u96 Z823 96)⟩,Z1844,Z2663,Z3645⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3873,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨⟨Z492,(R Z3978 u124 124),Z492,Z492⟩,(R u21 Z1461 21),(R u37 Z2290 37),(R Z3262 u128 128)⟩,⟨⟨(R Z721 u110 110),(R Z4046 u90 90),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1712,Z2511,Z3501⟩,⟨⟨Z901,Z4127,Z901,Z901⟩,(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4147,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u101 Z1937 101),Z2797⟩,⟨⟨(R Z326 u5 5),Z3908,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1171 85),(R Z2191 u59 59),(R u121 Z3039 121)⟩,⟨⟨Z556,Z4000,Z556,Z556⟩,(R Z1526 u32 32),Z2353,Z3325⟩,⟨⟨Z775,Z4081,Z775,Z775⟩,Z1760,Z2604,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1057 21),Z4163,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2028,Z2850⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,(R u57 Z1239 57),Z2222,Z3158⟩,⟨⟨(R Z642 u5 5),Z4016,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1576 u32 32),Z2412,Z3397⟩,⟨⟨(R u76 Z810 76),Z4099,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1801,Z2650,Z3609⟩⟩,⟨⟨⟨Z141,Z3841,Z141,Z141⟩,(R u21 Z1083 21),(R Z2060 u103 103),(R Z2907 u128 128)⟩,⟨⟨Z459,(R Z3964 u90 90),Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),Z2254,Z3211⟩,⟨⟨Z683,(R Z4033 u84 84),Z683,Z683⟩,(R u96 Z1646 96),(R u64 Z2445 64),Z3469⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4115,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1855,Z2667,Z3656⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,(R u21 Z1132 21),(R Z2138 u58 58),(R u121 Z2934 121)⟩,⟨⟨Z503,(R Z3982 u84 84),Z503,Z503⟩,Z1470,(R u101 Z2316 101),(R u64 Z3267 64)⟩,⟨⟨Z734,(R Z4051 u91 91),Z734,Z734⟩,Z1727,Z2547,Z3509⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4131,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3718⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
