import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2613472 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783057) (lf 745555) (lf 7986798679)) (node (lf 6493974569610265067656) (lf 864792845495992488) (lf 69825364451415) (lf 141304358772929)) (node (lf 105014032031895) (lf 140200686117051) (lf 66528037642343) (lf 3506497)) (node (lf 10920940892388331913224) (lf 128106595147913) (lf 131407143362735) (lf 3473791))) (node (node (lf 11074117765) (lf 3557187603) (lf 999917328870719638) (lf 17114833147)) (node (lf 3556941829) (lf 35738222026805) (lf 140202699579599) (lf 3252619)) (node (lf 10625612834976808796176) (lf 35738221944865) (lf 132506789404873) (lf 3318163)) (node (lf 1417261) (lf 7315628109) (lf 132507192107217) (lf 1966192))) (node (node (lf 11208351879) (lf 9002857885867424759972) (lf 14832853147) (lf 139104127525053)) (node (lf 118209782210711) (lf 103916399665309) (lf 1013431976714698912) (lf 3359007)) (node (lf 11611218085) (lf 9445602264933595545760) (lf 68727060930637) (lf 3342701)) (node (lf 1433647) (lf 14966989007) (lf 679987) (lf 131952670539816))) (node (node (lf 110512261177481) (lf 105015642742935) (lf 8389369885) (lf 141304358756543)) (node (lf 85837127663781805736230924) (lf 9298023808193998979228) (lf 1892455) (lf 3375413)) (node (lf 56628540137479) (lf 118211393167559) (lf 69826572574823) (lf 3473785)) (node (lf 12819226767) (lf 123709085573321) (lf 1024117) (lf 136352864600136)))) (node (node (node (lf 1204357) (lf 97318390276241) (lf 119861130453138) (lf 141303956185273)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 69825364353055) (lf 141304224686305)) (node (lf 8191075032088930599054) (lf 140200686117039) (lf 66527500754985) (lf 3293509)) (node (lf 128105521160359) (lf 1044949476249747592) (lf 1144046262788145326) (lf 105562780467216))) (node (node (lf 13221798021) (lf 12148170899) (lf 6510272585) (lf 17114816699)) (node (lf 98966516703378) (lf 35738221977645) (lf 9371954918371161129118) (lf 3326211)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 16712081641) (lf 3539297)) (node (lf 7315234853) (lf 14832738501) (lf 8892402629997261095088) (lf 100066027552796))) (node (node (lf 13356032135) (lf 9002857885867424645268) (lf 14698569883) (lf 9445872513899808129212)) (node (lf 10404224882845128286226) (lf 139101174472885) (lf 1153045214430625952) (lf 3309861)) (node (lf 99517413499013) (lf 1459208065542299652) (lf 16980517101) (lf 3408241)) (node (lf 3154436111) (lf 13893165199) (lf 2007251) (lf 117659958689846))) (node (node (lf 95117487743109) (lf 855785096552431766) (lf 139103322218701) (lf 1153061709118423230)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 108203214755541699262988326) (lf 3522869)) (node (lf 127005875314855) (lf 118210990497927) (lf 69826572574767) (lf 3219847)) (node (lf 1450033) (lf 123709085573265) (lf 2040053) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 132503030833297) (lf 1761367) (lf 136905574121656)) (node (lf 14161191059) (lf 12685107355) (lf 123710025162959) (lf 141303956250817)) (node (lf 8191210140077751713934) (lf 105015642808479) (lf 62129453998121) (lf 3162443)) (node (lf 8560081976655523119240) (lf 1794253) (lf 62129722695729) (lf 1376296))) (node (node (lf 2617434119) (lf 11363464594523139899412) (lf 8120967241) (lf 68726792364093)) (node (lf 30238650327047) (lf 68723839311901) (lf 6510321745) (lf 3383707)) (node (lf 123708011454609) (lf 106115691421857) (lf 16712016041) (lf 3424615)) (node (lf 11879686285) (lf 15906480269) (lf 1007733) (lf 138548935098396))) (node (node (lf 40134926016521) (lf 11437512784544503578646) (lf 6510321755) (lf 69827243532351)) (node (lf 120407194837147) (lf 103915996946589) (lf 15906709701) (lf 3457321)) (node (lf 810742502202318980) (lf 13758931077) (lf 139104396091565) (lf 3539313)) (node (lf 91277957943850287122137102) (lf 1712209) (lf 2056371) (lf 117660629778496))) (node (node (lf 112710479093893) (lf 136901614297269) (lf 1008927827197264028) (lf 141304359002353)) (node (lf 1302559) (lf 69823350956079) (lf 128108608413863) (lf 3473719)) (node (lf 127005338427527) (lf 127007486173319) (lf 140203907735783) (lf 3441021)) (node (lf 35737416605737) (lf 114912724066449) (lf 2007221) (lf 131956831289446)))) (node (node (node (lf 9463472261) (lf 8855301943827497320616) (lf 122060220809414) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 123710025097375) (lf 9482770506746634698944)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 16712016103) (lf 3342667)) (node (lf 1433773) (lf 6241787981) (lf 13577312605488510795824) (lf 1638472))) (node (node (lf 10134560903) (lf 11363716799950764670996) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (lf 118208171532435) (lf 68723570745373) (lf 123710025212065) (lf 3277083)) (node (lf 29139809902597) (lf 106115557171361) (lf 132506789159081) (lf 3260777)) (node (lf 15906218149) (lf 7449747535) (lf 1007715) (lf 109962437656616))) (node (node (lf 110512261111943) (lf 101717107957911) (lf 6510321693) (lf 14093884496544365527102)) (node (lf 981886983952629915) (lf 7084401006900703232156) (lf 1062977070576468132) (lf 3260715)) (node (lf 30239321546759) (lf 56630687948871) (lf 15906480301) (lf 3375481)) (node (lf 16040468655) (lf 62128917192781) (lf 1126034062429536434) (lf 138551351017536))) (node (node (lf 113810124972175) (lf 106115288703145) (lf 69825498701911) (lf 141304358969569)) (node (lf 86441664369572614550765582) (lf 69823216672815) (lf 1044962122311188646) (lf 3375425)) (node (lf 1035927981531652230) (lf 1646665) (lf 140203907735727) (lf 3359103)) (node (lf 62125695639569) (lf 123709085524113) (lf 8121147447) (lf 136355548954736))))) (node (node (node (node (lf 155653) (lf 132504104607919) (lf 14698602707) (lf 7986798647)) (node (lf 7674566190327676371080) (lf 1116994424628740264) (lf 69825364451359) (lf 141304224751857)) (node (lf 105014031999119) (lf 106115691372719) (lf 62129454243913) (lf 3522881)) (node (lf 92919941079177) (lf 1044949476249747652) (lf 140203773255855) (lf 3506559))) (node (node (lf 13221601413) (lf 3691405331) (lf 794711) (lf 16980599003)) (node (lf 99516339626131) (lf 68723839311931) (lf 122609976598687) (lf 3260675)) (node (lf 88521357631633) (lf 11806208975238779502624) (lf 136904835915977) (lf 3375457)) (node (lf 3288703013) (lf 14027432133) (lf 141303419363537) (lf 2031736))) (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 14967070931) (lf 9445872513900345131228)) (node (lf 118209782145159) (lf 139100906021045) (lf 1153045214564941984) (lf 3293473)) (node (lf 99517145063557) (lf 9445602264933327044768) (lf 68727060930605) (lf 3211631)) (node (lf 3288719399) (lf 16040730831) (lf 111830139851395718072385586) (lf 109963242962996))) (node (node (lf 756683911430455428) (lf 855785096552530086) (lf 139103322218715) (lf 140204578824383)) (node (lf 103914654638235) (lf 1564735) (lf 61029808136231) (lf 3391797)) (node (lf 10846928735012546469894) (lf 127007486189767) (lf 62129856897103) (lf 3506553)) (node (lf 16040583343) (lf 132505178595529) (lf 8389566517) (lf 138551887888456)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 679957) (lf 140754200461544)) (node (lf 1543675923) (lf 94905178124558541550665754) (lf 123710025195735) (lf 141304224686273)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 57731273269289) (lf 3293511)) (node (lf 101716168319113) (lf 1044949476249731208) (lf 1144045712428351662) (lf 131951059927056))) (node (node (lf 7231862348606289805445) (lf 12550856883) (lf 794697) (lf 16846119099)) (node (lf 98966516703364) (lf 35738221977629) (lf 1843297) (lf 3350935)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 16175145161) (lf 3342691)) (node (lf 7315365933) (lf 15906480325) (lf 9445818464107209818288) (lf 117658213859356))) (node (node (lf 1122313) (lf 1499191) (lf 16846119067) (lf 9335178535360133824700)) (node (lf 10404369013426366930962) (lf 106115557073053) (lf 1859683) (lf 3227943)) (node (lf 12148121765) (lf 13758963909) (lf 16175177933) (lf 3441009)) (node (lf 7449468967) (lf 16040845519) (lf 2007219) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 123709890863261) (lf 1153061708313116862)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 108203214782563847118569510) (lf 3359031)) (node (lf 127004935774343) (lf 127007083520135) (lf 69826438291535) (lf 3375485)) (node (lf 35737416622121) (lf 132505178595473) (lf 16712114357) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 132504104607913) (lf 6376054855) (lf 140754200363192)) (node (lf 10403111059) (lf 16845873339) (lf 140202833862871) (lf 141303956119745)) (node (lf 1318945) (lf 140200551833775) (lf 66527500509225) (lf 3195211)) (node (lf 8560118009301034107016) (lf 1794255) (lf 62129722499121) (lf 1474612))) (node (node (lf 4764917767) (lf 11363716799950764785700) (lf 1794139) (lf 14020088513050675347548)) (node (lf 47832447049751) (lf 33538661785629) (lf 6510321697) (lf 3211529)) (node (lf 864779649745649808) (lf 106115691389089) (lf 15638012073) (lf 3457383)) (node (lf 15906250925) (lf 8707854109071898083468) (lf 958515) (lf 139648446742556))) (node (node (lf 9740205138888510980100) (lf 11437512780695877238806) (lf 8389369947) (lf 14093884496544902529118)) (node (lf 120409073885339) (lf 139100905971885) (lf 15637979301) (lf 3522857)) (node (lf 1368103) (lf 112163609419908) (lf 132507057627309) (lf 3359091)) (node (lf 11879702695) (lf 62127843434569) (lf 1859795) (lf 123158187999296))) (node (node (lf 918828892453707908) (lf 106115288719529) (lf 1135028616763637916) (lf 141304359002337)) (node (lf 52229017165851) (lf 69823350956063) (lf 131407143297191) (lf 3522871)) (node (lf 127005875298439) (lf 127008023044231) (lf 132507192058063) (lf 3473789)) (node (lf 62126769446957) (lf 132506252353741) (lf 8523817079) (lf 136354877866086)))) (node (node (node (lf 10000343173) (lf 8855234388183685070992) (lf 122060220809366) (lf 8389615675)) (node (lf 1220629) (lf 16845856923) (lf 140202833862815) (lf 3187075)) (node (lf 35736342732817) (lf 9371810785588751483038) (lf 15638257865) (lf 3391829)) (node (lf 1532077) (lf 7315529805) (lf 13577312605488242360368) (lf 1753174))) (node (node (lf 11208302727) (lf 103916265447589) (lf 14967087323) (lf 14020088509751603462204)) (node (lf 118209782145171) (lf 106115557187765) (lf 123710025113761) (lf 3293467)) (node (lf 1315075283132653572) (lf 106115557105825) (lf 136904835670185) (lf 3309929)) (node (lf 15906349229) (lf 7449731143) (lf 1007699) (lf 117659019165736))) (node (node (lf 92918464454789) (lf 105015777091751) (lf 68725987057741) (lf 14093884494345342271550)) (node (lf 981886983818403986) (lf 9298023808194401697948) (lf 1099005867595432100) (lf 3309867)) (node (lf 56628540153895) (lf 56630687883271) (lf 139104127393965) (lf 3408249)) (node (lf 12819226791) (lf 53331750395921) (lf 8389599349) (lf 117661166649416))) (node (node (lf 113811198713999) (lf 136902151184565) (lf 69825498701903) (lf 141304358969537)) (node (lf 88521357615255) (lf 69823216672799) (lf 1071984270166769830) (lf 3408193)) (node (lf 1384489) (lf 99135754491495030974873608) (lf 132507191861423) (lf 3383707)) (node (lf 62126769446929) (lf 132505178546321) (lf 8523800679) (lf 138555109113976))))) (node (node (node (node (lf 141838207991812) (lf 132503030849681) (lf 14430134419) (lf 2039929)) (node (lf 7674638256168252850316) (lf 1116998273120780456) (lf 69825364418639) (lf 141304224751841)) (node (lf 122608365592727) (lf 106115691372703) (lf 62129454243881) (lf 3547567)) (node (lf 101716705222823) (lf 936859236700815496) (lf 1144046262788341966) (lf 3539327))) (node (node (lf 11074183301) (lf 12282405043) (lf 712777) (lf 16980598971)) (node (lf 99516339626117) (lf 68723570860085) (lf 140202699579551) (lf 3293443)) (node (lf 123705863954589) (lf 1441187619047702576) (lf 136904835915945) (lf 3490145)) (node (lf 4094042157) (lf 14832771277) (lf 9445818464107210014928) (lf 2064508))) (node (node (lf 11208417415) (lf 9002839869819446395028) (lf 16846151899) (lf 9445872513900345131196)) (node (lf 819742003734659206) (lf 139100906021021) (lf 9445746397716005126304) (lf 3178789)) (node (lf 12148088997) (lf 9445602263833815416992) (lf 1639371844329504812) (lf 3285391)) (node (lf 4228259887) (lf 14966972615) (lf 2056437) (lf 105565330604086))) (node (node (lf 900812293645844612) (lf 855785096552530070) (lf 123709890977949) (lf 1153061709118554334)) (node (lf 121506840682645) (lf 35738356244535) (lf 108203214782563847118798918) (lf 3424565)) (node (lf 100617059377319) (lf 113812943986823) (lf 62129856897071) (lf 3539321)) (node (lf 16040452239) (lf 114912858284177) (lf 958517) (lf 139651399532616)))) (node (node (node (lf 9798992004) (lf 106114751766673) (lf 761877) (lf 1153058410180968632)) (node (lf 1812111379) (lf 12819341499) (lf 140202833862875) (lf 141304224555201)) (node (lf 8191210140627843104910) (lf 140200551866551) (lf 66528037642313) (lf 3342663)) (node (lf 6789194545579406164104) (lf 181425459019852) (lf 1974385) (lf 1277980))) (node (node (lf 1543577607) (lf 12282388627) (lf 991329) (lf 1144052860663316666)) (node (lf 1237015) (lf 68723839311925) (lf 6510338141) (lf 3416479)) (node (lf 123705863938193) (lf 1441187618913386528) (lf 16175145129) (lf 3359079)) (node (lf 11879686309) (lf 13758931085) (lf 9445818464106941382832) (lf 126454307012636))) (node (node (lf 40134925950983) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (lf 87421711769747) (lf 139101174472877) (lf 23757373539) (lf 3375401)) (node (lf 11611185285) (lf 112713432342661) (lf 16175177901) (lf 3457393)) (node (lf 4228243471) (lf 16040714383) (lf 2056419) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 106115288719541) (lf 139103322218653) (lf 1148555359906676926)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 131407277777095) (lf 3408183)) (node (lf 100617059360903) (lf 127008023109831) (lf 69826438291503) (lf 3391869)) (node (lf 35737416622097) (lf 123709085556937) (lf 2072821) (lf 136353804124246)))) (node (node (node (lf 2483200005) (lf 132503030800529) (lf 118211661586583) (lf 2056315)) (node (lf 14161207443) (lf 12819325083) (lf 123710025162911) (lf 141303419248833)) (node (lf 35736342749213) (lf 140200551833759) (lf 13282196226605860044872) (lf 3244363)) (node (lf 385069) (lf 14631420108) (lf 13577312605488510992464) (lf 1490998))) (node (node (lf 4765048839) (lf 11363716799950764785684) (lf 6376104027) (lf 14020088513050675347516)) (node (lf 10256777031044682629126) (lf 68723570810925) (lf 53332555735073) (lf 3277079)) (node (lf 1351717) (lf 106115691323553) (lf 136905372803273) (lf 3506535)) (node (lf 12684992677) (lf 1695823) (lf 1007735) (lf 100066161770526))) (node (node (lf 92918464454791) (lf 11437512784544503480342) (lf 6510321741) (lf 14093884496544902529086)) (node (lf 837756402579759250) (lf 139100905971869) (lf 1099008067021586628) (lf 3162411)) (node (lf 30239724216359) (lf 1630279) (lf 16980484301) (lf 3424627)) (node (lf 12819243183) (lf 62128917192783) (lf 1859763) (lf 126456722931776))) (node (node (lf 87420906365063) (lf 136902151184567) (lf 1826911) (lf 141304359002305)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 1071984270166999238) (lf 3522875)) (node (lf 819750800968704134) (lf 963883583378350214) (lf 132507192058031) (lf 3506557)) (node (lf 35737416572945) (lf 123709085556881) (lf 8121147495) (lf 138553901154406)))) (node (node (node (lf 11074084997) (lf 3691421747) (lf 118211594469526) (lf 8523833435)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 140202699612375) (lf 3195139)) (node (lf 53330676293661) (lf 1581121) (lf 15638257833) (lf 3490133)) (node (lf 1532079) (lf 7315497029) (lf 13577312604388730732592) (lf 1835104))) (node (node (lf 13355786375) (lf 101716973625493) (lf 14832853203) (lf 139105067180221)) (node (lf 100615985488007) (lf 106115557187741) (lf 141302345490593) (lf 3326235)) (node (lf 99517413531813) (lf 106115288670369) (lf 9150666052579047833768) (lf 3178861)) (node (lf 15906218125) (lf 7449862223) (lf 1007667) (lf 123156577386536))) (node (node (lf 110510650499205) (lf 105015777091735) (lf 68725987057693) (lf 141304358985967)) (node (lf 981886983952621714) (lf 9298023808194401632412) (lf 1099008066618687652) (lf 3326251)) (node (lf 56627600613383) (lf 12027664488512367419398) (lf 1135039063399170220) (lf 3424633)) (node (lf 11745419407) (lf 62127843385361) (lf 991349) (lf 126457259802696))) (node (node (lf 927837190414786694) (lf 136901614280873) (lf 53332689936415) (lf 141304358904033)) (node (lf 105014166282391) (lf 69823216607263) (lf 1071983720075411622) (lf 3440961)) (node (lf 10920940892388331929636) (lf 114912455614661) (lf 140203773452495) (lf 3408255)) (node (lf 106114751783081) (lf 132506252353681) (lf 8523800663) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 106114751766697) (lf 14698569875) (lf 1693419988264583272)) (node (lf 7674638256168252850312) (lf 1116998273120764072) (lf 69825364418591) (lf 141304224751809)) (node (lf 122608365592719) (lf 140200686117047) (lf 66527500755017) (lf 3227973)) (node (lf 101716168335497) (lf 1044945627757707400) (lf 1080995317645164718) (lf 1179664))) (node (node (lf 13221666949) (lf 12550840499) (lf 991319) (lf 17114816731)) (node (lf 85771907383428) (lf 68723570860061) (lf 140202699514015) (lf 3318163)) (node (lf 123705863954577) (lf 1441187619047702560) (lf 128108608430249) (lf 3514795)) (node (lf 7315267629) (lf 15906513101) (lf 9445818464107210014896) (lf 2080894))) (node (node (lf 13355901063) (lf 9002857884217955877012) (lf 14967070875) (lf 9445872513900345000124)) (node (lf 963857191810515078) (lf 106115557138605) (lf 1153045214564843680) (lf 3260709)) (node (lf 11342749829) (lf 1613893) (lf 1639378441399271468) (lf 3375473)) (node (lf 7449485359) (lf 16040714439) (lf 2007267) (lf 109963377180726))) (node (node (lf 86321394720901) (lf 828762948696850582) (lf 139103053766813) (lf 1153061709118554302)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 108203214782563847118798886) (lf 3506485)) (node (lf 100616656707719) (lf 127008023060679) (lf 69826572574799) (lf 3187075)) (node (lf 8781505959783715618958) (lf 132506252353743) (lf 16980582645) (lf 123159664394326)))) (node (node (node (lf 1089541) (lf 132504104607917) (lf 12544308438262308438036) (lf 140754200461496)) (node (lf 10134659219) (lf 12685107379) (lf 123710025195679) (lf 141303956250849)) (node (lf 8191210140627843072142) (lf 140200551866527) (lf 66528037642281) (lf 3490121)) (node (lf 8560118009301034123428) (lf 1695949) (lf 62129856946225) (lf 1294366))) (node (node (lf 1543626759) (lf 1482805) (lf 991305) (lf 2072701)) (node (lf 30238650327059) (lf 68723839311917) (lf 53332690051105) (lf 3547567)) (node (lf 123708011454621) (lf 106115691421873) (lf 16712016073) (lf 3408231)) (node (lf 12685025453) (lf 15906611405) (lf 9445818463007429755056) (lf 131951865233436))) (node (node (lf 40134925950981) (lf 11437512784544503578662) (lf 1810525) (lf 2089087)) (node (lf 102815008792731) (lf 139101174472861) (lf 1892579) (lf 3424553)) (node (lf 12148056197) (lf 13490495621) (lf 139104396091597) (lf 3482023)) (node (lf 7449468943) (lf 8781650092566125265038) (lf 2056403) (lf 109964048269376))) (node (node (lf 95118293049477) (lf 101717107974313) (lf 139103053652125) (lf 141304359002361)) (node (lf 8117414157133615890572) (lf 35738356146207) (lf 131407277777063) (lf 3424567)) (node (lf 127005875364007) (lf 118211393151111) (lf 13503521126143398363182) (lf 3416479)) (node (lf 62126769446959) (lf 132505178579145) (lf 16980549813) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 7084346957107568115856) (lf 122609976533143) (lf 8523849851)) (node (lf 14161240211) (lf 16845889723) (lf 140202833862863) (lf 9482770506747171700928)) (node (lf 35736342749201) (lf 140200551768223) (lf 16175145191) (lf 3293515)) (node (lf 163831125229612) (lf 5436448837) (lf 13577312605488510992432) (lf 1572928))) (node (node (lf 9597689991) (lf 11363716796102272647188) (lf 6376087635) (lf 14020088513050675216444)) (node (lf 100615985488019) (lf 68723570810909) (lf 12986944728738600452128) (lf 3293463)) (node (lf 29140078370853) (lf 141300197744801) (lf 136905372803241) (lf 3539303)) (node (lf 11611185293) (lf 6376005711) (lf 974899) (lf 105563719991326))) (node (node (lf 110510650499207) (lf 101717107957927) (lf 8389402717) (lf 14093884496544902398014)) (node (lf 981871590655615122) (lf 139100905906333) (lf 1099008067021586596) (lf 3244331)) (node (lf 56628003282983) (lf 56629748359175) (lf 16980484269) (lf 3252619)) (node (lf 11879702671) (lf 62127843418185) (lf 1728691) (lf 131954281152576))) (node (node (lf 96217938927759) (lf 136901614297257) (lf 69825498701915) (lf 141304358969585)) (node (lf 86441664369572614550798350) (lf 69823216705567) (lf 1071984270166999206) (lf 3350935)) (node (lf 1035923583082487942) (lf 1035941177416278150) (lf 140203907735759) (lf 3539325)) (node (lf 62126769446953) (lf 132506252353737) (lf 8121147479) (lf 139653412798566)))) (node (node (node (lf 13221568645) (lf 3959857203) (lf 122060220711062) (lf 8523833403)) (node (lf 3557007381) (lf 1548349) (lf 122610245099679) (lf 3227907)) (node (lf 53330676293649) (lf 35738356260897) (lf 136905372803303) (lf 3391835)) (node (lf 12483674284) (lf 5167947789) (lf 141303419363565) (lf 1884262))) (node (node (lf 10134610055) (lf 6936804533563976614036) (lf 16846135515) (lf 141304224522429)) (node (lf 118208171532423) (lf 139101174472891) (lf 1153045214564942032) (lf 3522845)) (node (lf 95119098552453) (lf 9445602264933595545776) (lf 1941613) (lf 3309933)) (node (lf 8707709976289488437388) (lf 14027448519) (lf 811059) (lf 126455112319016))) (node (node (lf 110512261111941) (lf 101717107859607) (lf 8389369933) (lf 141304358887647)) (node (lf 1286173) (lf 9298010295745849426076) (lf 1099008067021340836) (lf 3457327)) (node (lf 56628540203047) (lf 12027736550504854511622) (lf 1957999) (lf 3449251)) (node (lf 16040452263) (lf 62128917192721) (lf 8121131061) (lf 131954818023496))) (node (node (lf 927837191354310790) (lf 136902151184553) (lf 69825498701855) (lf 141304358904001)) (node (lf 87421577519247) (lf 106115691405495) (lf 1908841) (lf 3473729)) (node (lf 10920940892388331929608) (lf 110514274869385) (lf 140203773452463) (lf 3441023)) (node (lf 132503030849705) (lf 8855378520966094717072) (lf 8523800631) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff621684270fcd 0x8fe11f85cb0491 0x926052814905a2 0x8fa3ffc22504c9) (w 0x195a0a1c0a50286 0x17fc17d88018c2e 0xc04184819e9007 0x19342e286488603)) (q (w 0x193625084188c93 0x200a402c77b0dd5 0x1dbc3b6480788fe 0x13642e384de9013) (w 0x137e2b0865489b3 0x372405c5cf0cc9 0x203607480ef0522 0xe52407c5bd04a1))) (q (q (w 0x94224cc499091e 0x18843214811843a 0x20563bd87789027 0x205e31b86570ed6) (w 0x20662488361083d 0x165431988090e91 0x179c33788128e93 0x1de43bd87589027)) (q (w 0x188433a86469037 0x207e3b786fa903b 0x191a389c7690e25 0x17bc40e48218c42) (w 0x1dec391481d8592 0x1d4c2e148238ef2 0x179c30547538d62 0x209e337860a904b)))) (q (q (q (w 0x166a372c75f0dc9 0x14ec30948298a02 0x20b618a82649057 0x1e8a38dc76f0e35) (w 0x1e5a417c7990a5e 0x20c63ca879104e6 0xd9c419c16909f1 0x20de1b384f8906b)) (q (w 0x1e6c3cc88350f21 0x1c9241cc7950f3e 0x207c37147258e4e 0x1e0c39284b69077) (w 0x1e4429388388f07 0x1e8a41cc79f0f32 0x20f63c8879704fe 0x106a41fc5e70c1d))) (q (q (w 0x9e43cb4841892a 0x188432242798f22 0x21161b4841e9087 0xbb432b4847894a) (w 0x212e24988449093 0x2082426c77b0df1 0x1774207484f8ce6 0x214e40286f890a3)) (q (w 0x67a42ac5350c25 0x7241274207840e 0x16cc11841c9839a 0x1dec3a341cd8472) (w 0x192211cc72d0463 0x1a9c35b48578a92 0x1b6c39087168d4f 0x99a35bc197071a))))) (q (q (q (q (w 0x17ac3e1485982ce 0x8a412147c38fc2 0x217629d861090b7 0x8fa42fc3690019) (w 0x1aac36e4861827a 0x172420e46dd832e 0x1b8c3b7875a90c7 0xb542f7864690cb)) (q (w 0x12dc411880290cf 0xe1c1d183889007 0x21a63b786e29047 0x1072435c54f0c91) (w 0x5a427d486d86d2 0x21c616a824290df 0x67a439c16504d1 0x21343bc4875861a))) (q (q (w 0x1c7243bc32b109b 0x115c3d2471d8e4e 0x21ee2eb841c90f3 0x1d7225ec4bd0c8d) (w 0x21fe37e887d8ebe 0x220e19588818c0e 0x195a442c77b0e59 0x15242d248878c3a)) (q (w 0x222e2eb82669113 0x12fa446c6230899 0x1b6c0cb488f88d2 0x8c611887788db7) (w 0x162a3bcc46d10cd 0x172c3214867878e 0x1ac439684e49123 0x17ec42684de8d63)))) (q (q (q (w 0x94435686ec8e5b 0x21c2449c21d0dc6 0xc9a438c2250bde 0x1b943b8489590a6) (w 0x225e3af87708dcb 0x73444cc6e50c6d 0x227621f85d89137 0xcb244fc3670f35)) (q (w 0x1e62450c1e90226 0x20143b548a38856 0xc9c2598636914b 0x1bac3bd86f90ed6) (w 0x185c17685ff049e 0x18dc452824e8967 0x1bae30b82ed0bfe 0xe8c452c3a709a9))) (q (q (w 0x1e4c1388794914f 0x22ae176824e9153 0x228a456c5e90c21 0x2254127489f913e) (w 0x1ee2457c5ff05da 0x207c3b648b18856 0x1bf2459c327103f 0x227a45ac6cf0ebe)) (q (w 0x178c259489f8846 0x18ac2ec44b3855a 0x22e608c878e916f 0x15bc1c687130e85) (w 0x1c4e31086648adf 0x1bbe3bf875f0ddd 0x1e1a3a1c657049e 0x1d5c34f48bb80a2)))))) (q (q (q (q (q (w 0x157245ec0050dae 0x22fe26a84db0372 0x15740d981b90325 0x230e169819e9183) (w 0x230a367c75f0d9d 0x1db431b48c38586 0x87411948c58d5a 0x23261128244918f)) (q (w 0x232e06884670899 0x1352455c5ff1155 0x87412748cd8aaa 0x23460368082919f) (w 0x67a469c5ff119d 0x1aa2162c2c505ae 0x8a404c42d78d56 0xc2c0da819e8d53))) (q (q (w 0x8943ff82450486 0x294051800c8d57 0x1e34112824311ab 0xab415887931152) (w 0x176246bc24b053e 0x1741c548d98456 0x216e051885a91b7 0x18ca46ec22b033d)) (q (w 0xbb446948df8c2e 0x1e4c45487fe91a7 0x188c2ec48a98f2a 0x238e30b863691c3) (w 0x182a472c2ff0681 0x22cc31b48e78bd2 0x23ae41d832691d3 0x6cc2d248ed846a)))) (q (q (q (w 0x6140ba48ef8b5a 0x18a40cf418583a6 0x23c640f86348c53 0x23ce15685e3065a) (w 0x1c3a47ac5430c69 0x1a7c002470f8e4e 0x17a426a469f8d42 0x76c0e9833e8d43)) (q (w 0x23de067810a8e4f 0x22da47cc5bd04a5 0x1cf42a248b78806 0x1a6e1c687110d36) (w 0x1b4a388c2250481 0x1abc37946d38d5e 0x1ba247dc24f0de7 0x22f40cb46e98d5e))) (q (q (w 0x23f629f8632917b 0x232247fc14b0e21 0x1b5c0cb48c984e2 0x24062df824e8daf) (w 0x67a38ac7150719 0xb040cf42bb8576 0x207c31d490385a2 0x1d363a7874c920b)) (q (w 0x1c0c2ce86af0ea1 0x241e0da82428d5f 0x1c42484c06b037d 0x9c43ff490b84e2) (w 0x243e2ab84d6921b 0x1b42488c5bd0cad 0x3441ca46d18e9e 0x2456115829c9227))))) (q (q (q (q (w 0x93248bc6210ccd 0x94a126c2550b6e 0x16cc4744255843a 0x22be30b88af05da) (w 0x21244ac895119d 0x16f431b48e980d6 0x1b8c3b68919846a 0x84404246ad8d5a)) (q (w 0x1db62de82348dc7 0x178c3ba86e71231 0x1dd617588ce8dcf 0x1762475c8eb0465) (w 0x18d214cc29b0532 0x1f248dc543056a 0x7d4196491d83ba 0xaee16382ba923f))) (q (q (w 0x912490c1b505b9 0x66c1704923829e 0x214c12642db85b6 0x13c447342e18656) (w 0x42c1e4891289e3 0x130224cc499021e 0xefc2604925892a 0x24a6369817c924f)) (q (w 0x1e9c33c889f0f39 0xbcc32b44f189e2 0x14bc309492b890e 0x24be2f5860e925b) (w 0xe12498c5610ca5 0x8c42cd493387f2 0x1dfa49ac6530463 0x1a3c30649378ebe)))) (q (q (q (w 0x66c18d49398a3e 0x133c27c493b8332 0x1c063493d8a32 0x1a4c30740c78012) (w 0x124420c493f8bd6 0x100c24584189283 0x2ec202841c9287 0x251e05d800c928b)) (q (w 0x252618384930cd1 0xaf615e82cb033d 0x99a4a5c12f0689 0x12fa4a6c0470092) (w 0xf1c2c4494f88e6 0x254e0db80ee92a3 0x25562b5856d0d6d 0x8e62cb823909c9))) (q (q (w 0x13da4abc5e90c1d 0x148c3084959899e 0x165c3af874a92b7 0x76c0bb474b8e62) (w 0x25762eb888b04ca 0xaf23a5c74b09cd 0x257e1a183450606 0x80c0cf82bd11c9)) (q (w 0x1392472c95f041e 0x118431b49618b72 0x11a41f684c892c7 0x259e29487de92cb) (w 0x24d249bc9370e61 0x1d3c39949358c2e 0x25a624a84c68e67 0x25ae1f38491098d))))))) (q (q (q (q (q (q (w 0x130a4b6c46b0991 0x22b24b7c48b08ca 0xa3449049718a32 0x98a490c2450486) (w 0x225c3ae497382de 0x16b244bc6370ebb 0x67a4bac3f70a56 0x33c14e497785fe)) (q (w 0x6c00e823e819f 0x2526340894892f3 0x1f72031c0630711 0x5d24bdc5130a12) (w 0x25f60ed8261008a 0x13e24bfc5490c89 0x158449a4981807a 0x26161d384c89307))) (q (q (w 0x107a16bc2d70009 0x6cc26e49878926 0x262e0b982669313 0x184a491c5f11245) (w 0x1dc087498d8a52 0xc6e146831a931f 0x21d24c8c52b0b5d 0x67416e48758626)) (q (w 0x264e0ef826285bb 0x265631083130cce 0x8943ff81db04cd 0xca4426865a932f) (w 0x265c0cf49998ac2 0x265c18d499b8c4a 0xdac1c4431b8ffe 0x241e4838244933b)))) (q (q (q (w 0x26624cfc4930835 0xb8c134499983ee 0x15842cb49a182a6 0x7dc0fa878a9347) (w 0x269614985d88f17 0xca4381c7050e05 0x185432543298f0a 0x1aac18d49a78a7e)) (q (w 0xc6e1128243132e 0x26a63c381f90f41 0x230a1e7c079079d 0x2024cac225132a) (w 0x29a4d5c03b0082 0x98a4d6c00b000e 0x1d7c39849af808a 0x26c61ee87868e63))) (q (q (w 0x26ce2a5834b09a9 0x26d616682bf033d 0x26de0cc819d05bd 0x1f5a4dcc4cf09e9) (w 0x24aa3c4c78903f2 0x17f417986170652 0x1f5e30b86548653 0x1ea2495c6171255)) (q (w 0x18a24ddc7cd0562 0x26f633586690af2 0x1fd63fa82b10f59 0x24ae49582f310ed) (w 0x190c4dfc5cd09b9 0x67c18786689383 0x10448e49c38c52 0x242e2f5890a923b))))) (q (q (q (q (w 0x2152464c5eb1191 0x2fc42348558d1e 0x243e2f6890e908f 0x195a4e2c5fb09bd) (w 0x17fc42449c78be6 0x27062f689c09093 0x1d0a24cc1250931 0x17ec4cc47438bfe)) (q (w 0x24ae2fe892a9333 0x12355c9970d55 0x1a7400246a58d4a 0x1635180048d3b) (w 0x65a351c6d5032d 0x1b7c0e841978db2 0xa2e37a828a83a3 0xe3236ac7170719))) (q (q (w 0x1c7c21c438d8e32 0x133639584cc8873 0x1b022e1c7550b85 0x1dbc21c46c18ef6) (w 0x7463a781d08873 0x1afa2e1c75f0b85 0x1c1414546bf8e0a 0x1a8e3b386a28517)) (q (w 0x1b2a34ec7690d39 0x1d5c38346cb8eae 0x1b1e3a286c68db3 0x1236fc7450e71) (w 0x1d140cb40058e8a 0x1aee39086ba832f 0x1c22361c7210d85 0x1c8438546f58e42)))) (q (q (q (w 0x1a9639086a48e0b 0x1af236ac7210da9 0x220419646bd8dee 0x1c1e17988828def) (w 0x1c26110821f1179 0x1c2e0e682350272 0x14ac1fb834f0715 0xcb435686fa8e2f)) (q (w 0x27c2f282ab08c2 0x123424b83948e33 0x181c43282348e3f 0x21d41324721843a) (w 0x1ce643f83268e57 0x181a3a2c2ab0ded 0x1d3e17987398e72 0x12fa3aac1fb1105))) (q (q (w 0x5a427b475787ce 0x1d7e29684cf0ae2 0xd04100820d12ed 0xc0c1a1420d868a) (w 0x8344da82010ecf 0x8364d582668403 0x9023b4c55f0ca9 0x57445e4241804a)) (q (w 0x1884334476f82ae 0x219623b88868ef7 0x22061ea83d90719 0x33a441c5cf0839) (w 0x7dc19640cf844e 0x127c20188ca910f 0x2e404c48bd8c46 0x28c0668229080a)))))) (q (q (q (q (q (w 0x1b5439f85469197 0x30418282648e7f 0x1c424bbc22504da 0x56c27449c984da) (w 0x27361b0864c9397 0x9924e7c5bd049d 0xbdc32b49d184da 0x211605f884493a7)) (q (w 0x18da436c0bf10d9 0xa9e15389d58c36 0x19524a3c0c3128d 0x210a4ebc1c5038e) (w 0x89414249d98cea 0x275a11fc23f048e 0x70e0e281c3139e 0x716112826d0485))) (q (q (w 0x1dea4e7c6710e25 0x19c43bd49db862a 0xcfc16389bc93bb 0x277e33f826d060e) (w 0x27524f0c5bf09d1 0xb240e249e38546 0xb8c12741c58bde 0x279e2b885ac93cb)) (q (w 0x9b42f782c90e21 0x27ae1b384f493d3 0x27424f6c5710a42 0xa400649d1844a) (w 0x27c62b884fa93df 0x9aa4f9c0ad083d 0x11d420f49f58182 0x27e605689f786aa)))) (q (q (q (w 0x1952177c2ef0655 0x15dc38949fb8c3e 0xb4c2a8884293fb 0x25f421049ff8bde) (w 0x5bc27b4a018cda 0x83c4de4a038aea 0x277e33f830713be 0x15c421085d309e9)) (q (w 0x5fa502c52106ce 0x19b2503c32b116a 0x13d44be8a098b9a 0xd9c2b889f1140a) (w 0x27fc43a866893e3 0xc9a4ffc6210ce2 0x16d432c4a058e06 0xcac42686598cb6))) (q (q (w 0x282e49b86588cb7 0x205412885bd1091 0xc044de4a0d900a 0x205432b4a0f8cfe) (w 0x27c629089f09423 0x2b4509c355083d 0x285e1b38388942b 0xbb4459c8b311c5)) (q (w 0x286e31286449433 0xc9a50ec3171379 0x11dc36a48f191e2 0x22d41914a1f88f6) (w 0x22d62ff86548647 0x20b2510c7850cb1 0x80c0cf4a238182 0x17441224a25841e))))) (q (q (q (q (w 0x28a61b08394944f 0x2124e5c6031395 0x20141284a2b840a 0x17fc5064a2d8df2) (w 0x28be1a6838a941b 0x24141964a3187e2 0xe22482c2af0a86 0xbb45064a3387ca)) (q (w 0x13d40ef8174941b 0x1745184a3589f2 0xe2400f83829463 0xb860ad82e0946f) (w 0x161a120c2410485 0x1dec3898a3983c6 0x28f6056824c9477 0x1cb41954a3f883e))) (q (q (w 0x10fc316472d8c2e 0xda4061841e9483 0x2916202800c9487 0x288a523c6170ca5) (w 0x1dc0424a23844a 0xbcc32d4a49840a 0x19dc3054a4b88fe 0x293e1e18588949b)) (q (w 0x93a0f6c1ed05dd 0xbbe30182e902be 0x294604380190109 0x1062529c16504c5) (w 0x13c427b4a55893a 0x29663278a5789ea 0xdda52dc2ad0c69 0x13b62768a5d878e)))) (q (q (q (w 0x1ca52fc09301b9 0x6604280870032 0x1d22039c3e1098d 0x1f23a4c5610c2e) (w 0x1f6085810903c2 0x183a085c685107d 0xd9c4a241e18cf2 0x12f625c84bc907f)) (q (w 0x166a530c6890c85 0xec4c04a638e9a 0x29962a585ae9303 0x231630b88c50ef9) (w 0x1240ef84f302ed 0x299e33a891689e7 0x29a62f386870c1d 0x1962535c52f1159))) (q (q (w 0xbcc23f8a6d8ac2 0x227e44f84f494df 0x1a82538c4cf09ad 0x202539c519099e) (w 0x264a53ac07703a6 0x5cc49e499383c6 0x8944d7890c94ef 0x29e60228176935f)) (q (w 0x29ee28c84cf113d 0x18a2498c5fb1261 0x21d433586691326 0x29fe052892294fb) (w 0x16ba540c1d302ed 0xadc40b4a8387ee 0x205e2f2861708c2 0x23fa100c1310401)))))))) (q (q (q (q (q (q (q (w 0xfdc26348ff85a2 0x17a426785d8950b 0x2a2634984c2950f 0x12fa545c52f0c15) (w 0x17b43234a8d87ee 0x2a461b184f4951f 0x15c43324a938afa 0x249e2488926952b)) (q (w 0x190a038c0711019 0x19aa406c5490bda 0x8d254bc577092e 0x6e40a84a99813e) (w 0x2a761b383869537 0x17b431082cd0c89 0x18843bc4a9f8aae 0x2a861f484c68ef3))) (q (q (w 0x1072551c5310c25 0x182a1e2c41b078a 0xdb43264aa58a46 0x28b65168326954f) (w 0x2932554c1f50655 0xa543344aab8bd2 0x185c424429b8536 0x2abe33c88e6955b)) (q (w 0x182a558c93709c9 0x14643054ab38a3e 0x2ade33c860a956b 0x106a55cc127098d) (w 0x107a55dc419008e 0xcaa1b7c0bf06de 0xe5255ec2eb0232 0x107420f83c10806)))) (q (q (q (w 0xec02283891046 0x2b0605f8420957f 0x135a561c68f0c15 0x17a455a4ac58a92) (w 0x11262248408956b 0x19a2563c1250985 0x8d2564c6651472 0x2aea565c21d0bc6)) (q (w 0x26143244acd8b9e 0x2b3e24a8844930b 0x1302568c21d0469 0xd2c1c24ad387da) (w 0x2b5e24984be95ab 0x181a50dc5491435 0x6f42ae4ad98eb2 0x2b7626784da95b7))) (q (q (w 0x25fa446c48b1119 0x189c226497f8bda 0xd9c27d4adf891a 0x23d615788f495c3) (w 0x2b8e23581250981 0x2b9610e82ed04a1 0x166a55cc49b1571 0x2b0a573c1fb07ba)) (q (w 0x100c55d4ae98a52 0x2bb6292861095d7 0x28d2577c1f70b35 0x288255fc93d157e) (w 0xd9c55f4a218de6 0x2bc62678abf8a46 0x25fa42bc2d510ad 0x16b2579c62105aa))))) (q (q (q (q (w 0x100c20d4af587c6 0x2be6310894895ef 0x174c26d8a9b09a9 0xfdc1c54a9b8b92) (w 0x1524338864295f7 0x12a257ec5ed0c42 0x17c412244a98722 0xac437b4aff844a)) (q (w 0x27f624b89fc9603 0xc9a581c1b702a1 0xc3c0674b05855a 0x106c1b98a44819f) (w 0x1b40744b07883e 0x7f41034b0988d6 0xe8421a838c840f 0x2c3601481509617))) (q (q (w 0xf3a419c4cf1065 0x28416b43cf87ca 0x100c44643e5813a 0xa5406d488d88c6) (w 0xf841f68394961f 0x6ec146819e9623 0x8d2589c6470c86 0x100c52a47098e12)) (q (w 0x2c5615a863694ab 0x1912419c51d1065 0x2c5e2e385cd059e 0x161a58cc1a90c75) (w 0x8ca58dc1e5079a 0x202443482b51632 0x24be138892e9633 0x1ce242cc0c310b1)))) (q (q (q (w 0x181a58ec2b1022a 0xc9a58fc6d10ec2 0x5bc4ac4b21822a 0x2226344888892b3) (w 0x91256cc80515b1 0x52c4874b238bae 0x2c9e26789ea964b 0x2bb2505ca0b09cd)) (q (w 0x1952594c5eb04fa 0x14c43084b2b8dde 0x2cbe1d58352965b 0x2cc633685cf0841) (w 0x1832599c4751261 0x11e4329460d8cf2 0x15dc57a44798c2e 0x5ac1b584f895eb))) (q (q (w 0x2cd60a3819282d7 0x296259bc50f0c0d 0x9dc3084b398ae2 0x2cf623686469677) (w 0xc9a59fc3c10991 0x147c59c4b4185e6 0x2a0c45084c88a3f 0x2ce6294860a9143)) (q (w 0x20d2456c5311159 0x11a44c24835899e 0xec61d88ada930b 0x2a7a4d7c271135d) (w 0x17c447f4a9f8cea 0x286e2f68a1a91ff 0x2c2256dc67115e5 0x147441a4af3825a)))))) (q (q (q (q (q (w 0x7b608b81ec906b 0x70a390c5f90e41 0x46452541c38bfe 0x80634682009497) (w 0x1d3a3a2c5df0e89 0x17cc383474f8be6 0x24160f989048e0f 0x2a605480090155)) (q (w 0x1c82055c5fd08f1 0x4f44f444798bbe 0x282e2fd8a0a8e43 0x2c2622884550719) (w 0x1e6242bc46d10ad 0x19cc38948bb9176 0x240648084e69687 0x10825a2c6210bb1))) (q (q (w 0x19742ec4b478806 0x12ce10e84b29693 0x108259fcb3f0985 0x11ac2624b4b8926) (w 0xc405a4b4d87e6 0x107a5a7c251049e 0x107a5a8c0450092 0x181a5a9c039007a)) (q (w 0x2e4583481b9036 0x19625aac009092a 0xd9c4a142318462 0x1874240865296af) (w 0x2d6e093810896b3 0x120624084850d6d 0xfd45aec3e90729 0x276e33989da96bf)))) (q (q (q (w 0x2442412c6831049 0x14c459d49118b6e 0x1b6636c83489677 0x16c4488811911d9) (w 0x2d86179847f0cae 0x1e8a5b1c42b0fc1 0xbc07b4b65885a 0xf94065802f81ea)) (q (w 0x2c9e28d8b2681ef 0x1f045b3c52f1049 0x20943d04b699162 0x2da4451853b16d7) (w 0x22c04680f496d3 0x3d609b8b68811b 0x71c09d851502fd 0x3e20cac1950ada))) (q (q (w 0x72c0e78195005a 0x1ae436386df032e 0x652016c02f0196 0x1cec35981cb00a6) (w 0x1a9434e86d70d92 0xf6c07a802d0d3e 0xb6302847f07b2 0xb41c686bd01ed)) (q (w 0x103404f84b70772 0x187c00a87a50856 0x196440088650cae 0x11fc08c86c1011a) (w 0x1c04367872505e6 0x46419386f90dfa 0x23ac5b28b6105e6 0x195c2d889110232))))) (q (q (q (q (w 0x13a2016c2f308fe 0x147427b402f86ae 0x2d8a029c4cf02d2 0x2363f687f3164e) (w 0x17cc0468a7b0f3d 0x157c01685fd0bf6 0xb623f82f30cb2 0xbcc0168a050f09)) (q (w 0x1a94364402d8232 0x1b2c0b1408d8276 0xfbc2d240cb8dae 0xb5c1c640f58a9e) (w 0x11bc233839481ef 0x58e15e894a81f3 0x1dec21d83cb0729 0x20741d7867514ce))) (q (q (w 0x65616485ef13b2 0x221412985bf09cd 0x72e213879a832f 0x2a7c18041cf8f46) (w 0x233a0cac19506af 0x57c2b682f91656 0x101405d841a871b 0x192431184708773)) (q (w 0x174444843db8c8a 0x1e844d887988a2b 0x17cc2fa87f68ceb 0x6f40dd80ee8d3b) (w 0x8d400a808c837b 0xedc2ca40158466 0x1d6440a85670ca6 0xb62046c7610e9a)))) (q (q (q (w 0x1c42359c199033a 0x59446e46b984de 0x1af613b826904ca 0x21a4230809f1231) (w 0x21d433646c19012 0x17941558a988d8f 0x109c21787da8d93 0x1b7e28b84f68d97)) (q (w 0x1c0610e8ad904a1 0x137a39dc15b119d 0x225c30344df8c2e 0x2c7c0c047ed8c2e) (w 0x1fde50984ea8fe7 0x1ada40ec3d1098d 0x29e413248658a86 0x9c1a9489184c6))) (q (q (w 0x135c58684d4912f 0x2054488824e91d7 0x24663b287590de6 0x209a445c88b0835) (w 0xaa436e48278bce 0x20ec192494b8542 0x15ac1f28b0a9077 0x8d431a88e302c2)) (q (w 0x202446786551092 0x1bec402881510d2 0xbb410e83250df2 0xab430b85e50bf6) (w 0x56c4f088aa87cb 0x22143b286f30bf6 0xb5c386456b8eb2 0x18ca16bc3bb06ba))))))) (q (q (q (q (q (q (w 0x1d0a1ddc61908a6 0x246430385b30b62 0x1241bb45b388ea 0x21262b286b68e87) (w 0x52455c6170c69 0x1cec11a82510116 0x234c47a8161043a 0x1bcc30b85e3055a)) (q (w 0x1df440487850dd2 0x22e2fd82ed09be 0x17ec26f884d0649 0x10e0218376909b) (w 0x16a239ec6a30e79 0x27ea467c3f70a56 0xfe426048f585ce 0x1b5c0ac869e9233))) (q (q (w 0x26c60fb832482b3 0x276630c84350c65 0x1ffa4f0c15b0499 0x69435b49fb84de) (w 0x284e30b8930940b 0x176c2f9881b1001 0x29e60f9832494cf 0x9cc1a14a9f855e)) (q (w 0x2c2e171832695b3 0x150431983990b29 0x1d843a6875b1012 0xbc417386da8733) (w 0x2b661828ad8961b 0x13624b0c9611389 0x13aa1bfc38106fe 0x16e4273438182a6)))) (q (q (q (w 0x2cae2b08931163f 0x165a780050d69 0x166a35ac0a10d3d 0x276a1dbc3bd076e) (w 0x19cc3bd49db8936 0x1040ee8176969f 0xb5459e4b61821e 0x11ac0774b3d8d12)) (q (w 0x27a401280a696c7 0x1a2442b4025838a 0x71630d8634814f 0x1e343d286730ef1) (w 0x1de63c9879d0f4e 0x215e29083f70705 0x7124c8c5491321 0x5cc27c41c58546))) (q (q (w 0xbfc181819e96d3 0x7325b7c26516db 0x274a5b8c1370552 0x15c44dc461f8c3e) (w 0x114c38a49d38a2e 0x1040bb4b7388be 0x2c0e0108b0296eb 0xace09b82b30399)) (q (w 0x1b7a5bbc5710ccd 0x19a236fc4cf0ae2 0x56c2754b79860e 0x2df62e684d496f7) (w 0x16725bfc51709a9 0x133c5bf4b8183ee 0x2e0e136879496ff 0x2e163ce81290f1d))))) (q (q (q (q (w 0x135a4efc9df0f29 0x2e1e29681410a9a 0x13625c4cb190029 0x2e2e29681410a9a) (w 0x81a5c6c2bf040d 0xd061a2834105fe 0xafc4da82070ecd 0xc5c0cf42bf8682)) (q (w 0x2e3e2ab88428ecf 0x8ca5c8c2ad0c75 0x147456e4b938b7a 0x540d183248a3b) (w 0xaa436d40158466 0x2e4c31b4add8542 0x1e3404f87929727 0x2e5e2af866a972b))) (q (q (w 0x218235cc1450d71 0x218618988751206 0x2e660ff820b033d 0x1ae25cdc6c50275) (w 0xc2c0cf46b98be2 0xb3c1a04b9d8622 0x2b625cfc273025e 0xf1c3324ad9971a)) (q (w 0x16bc0ec88c2971b 0x153c1f780f50c8a 0x6d432440f58bde 0x2e8e46a878c9743) (w 0x1d1221cc6190871 0x2b641a0474583f6 0x2e9614e819e95b3 0x2b625cfc68d173d)))) (q (q (q (w 0x195256cc68d0252 0x25440294ba78ad2 0x2b643cb48339066 0xf9c2624ad98f4a) (w 0x239634a88e4898b 0x23de5ce88f7033d 0x2e7e3d28b9f0f19 0xd044af81fd0579)) (q (w 0x2f405b800c8683 0x2ea64a884f692bf 0xae26c83b10055 0xd361f6834d0709) (w 0x8944838b6f0635 0x90c46189208637 0x208633788209243 0x33a2bac57509ed))) (q (q (w 0x67a067c19f0c52 0xea41a94bab8aae 0x2ebe21387a2975b 0x2ec629b868f0c25) (w 0x13da5d9c7030ea1 0x170c3b84bb58abe 0x135c0138b2e8b87 0x17ac42e477189b6)) (q (w 0x21962a0886490bb 0x2ebc212885d0f31 0x2ede2358394965f 0x2cbc3c94bb988ca) (w 0x160e2c1866c965f 0x109c597827d0f45 0x2eee1a988be965f 0x2b1a5dec1e30589)))))) (q (q (q (q (q (w 0x28744e14bbf88da 0x2cbe5978792943b 0x2d0a1a0c12f0681 0xd2c26c4bc18afa) (w 0x103431b4bc38a96 0x2c6c3364bc5846a 0xd3c26c4b1b821e 0x2e225e3c533028e)) (q (w 0x25340064b8990d2 0x117c22986b69793 0x151639e85449797 0x16ba39ec74d15cd) (w 0x9cc1a04ae787de 0x2b1e24d8ac68683 0x3da5e6c4610f19 0x166a07bc35b06b2))) (q (q (w 0x7ec195435987be 0x1abc1924bcf823e 0x11b4162884e8d5f 0x2f461798a6c909f) (w 0x15541a58b7d0c85 0x11a41ca4b7d8bda 0xf2c3bd4bd388c6 0x2242333c6210cce)) (q (w 0x1c2a5eac2630e4e 0x2e3c4e142b38566 0x1dee3bd83171186 0x270e1a7814f09b5) (w 0x2b1250dca1b1449 0x143c3d04ac58bda 0x51c28e4b8f8f22 0x2054595451d869e)))) (q (q (q (w 0x189448a4bd7910a 0x2ea65d484f8922b 0x23324c8c3f71321 0x15440cf48cd8696) (w 0x2a462b98a9097b3 0x135a2bdc57b0b49 0x192a5edc8eb035a 0x2552233c62308ce)) (q (w 0x195e32b865305ce 0x67a187c30f0ecd 0x1d9e2e686251406 0x43a4aac1131615) (w 0x145c5384a03973a 0x245e2c389169617 0x22404181d70431 0x2eae3128baa83af))) (q (q (w 0x2f762aa846f0c85 0x2f7e39d86ef14d9 0x19225f0c12d010d 0x2eae16286471756) (w 0xb6248bc667122d 0x156c32442d9851a 0x243a5f1c2c5033e 0x2b72487c5571742)) (q (w 0x15fc4ac4ba183de 0x21262b1884897cb 0x11bc1f8806d0765 0x8ca5f3c5550696) (w 0x25c2244be9826e 0x21a44888234812f 0xc9437c86fb102a 0x236404b829c8893))))) (q (q (q (q (w 0x1340bf49118456 0xbb441d8234809b 0x12745a3483b843a 0x2f0e2958bc2968f) (w 0x2d624fec67313f9 0x17cc5234b598bfa 0x237e2ed88de97d7 0x2a2a59ec5ef1679)) (q (w 0x17fc5724bed8bd2 0x270e2f889c295cb 0x2b424c8c6891321 0x14845484ad18bbe) (w 0x2f762f68bdc9523 0x2cda58ac5e31629 0x14044d14b378bb6 0x137e2fd84de97df))) (q (q (w 0x2dea39dc6030e75 0x178c48d4b7b8c06 0x33e48180ce9237 0x296a472c12f11c9) (w 0x178c5c84a5b8bc6 0xafe13982be9723 0x2c625d5c5ed1755 0x178c3604b198bc6)) (q (w 0xe362ff838c8d83 0x2f5a430c26f10c1 0x17ec5954bd78bf6 0x2f7e2ff8bde9657) (w 0x217232bc5fb0cad 0xadc360485d84fa 0x1dee24d877a8d83 0x282c3c285bf11f5)))) (q (q (q (w 0x1fc247dc56114da 0x2f62505c5110a16 0xb1432386490c4a 0x2bf65e98afc97b3) (w 0x20bc55b4bf193fa 0x108c3ce4bf38f4e 0x1a14545879897eb 0x2a2e21285e717ea)) (q (w 0x2fb25fbc2750215 0x1a143054bf98d0a 0x2ff62e8826a97f7 0x23da5ffc1ab0b2d) (w 0x5f24c7cb9d131e 0x2a2c3d14c018a0a 0x300e08e878c9517 0x5c61b581711279))) (q (q (w 0xc5e25383170b05 0x11c40ea843b0cd5 0x152429580f50b4e 0x230c2bc8adb101a) (w 0x3d6338862112fe 0x133c28c857d14b1 0x245c146831888e3 0x15a432d45838d66)) (q (w 0x15b451082ee8b4f 0x1a0c5594a2185da 0x301629d860a95b7 0x1e7a603c55b0729) (w 0x302e3c88c098a12 0xd4a18fc31f0ed9 0x16923b6c37d0746 0x25fc1fb88c30af2))))))))) (q (q (q (q (q (q (q (q (w 0x1524310867101ea 0x16962138a8a81eb 0x19c63c68ba310e1 0x2b92419c1e31065) (w 0x169c36d4a8b815a 0x2e8415082a9161a 0x3fc5af80828b4f 0x7540cf40ff81a2)) (q (w 0x14e41980529743 0x3fe033812501fd 0x9aa419c2ab0f19 0x87c11a4c0d8456) (w 0x7340d1832c981f 0x7cc41d41a38552 0x25941ca4c118552 0x30563428ab49827))) (q (q (w 0x20a3a2c7450f0d 0xf0c1ca4c1780ea 0x17b45854c198746 0x29362948a4c9617) (w 0x16aa1abc3570ccd 0x25fa333c551035e 0x123454a497f8b9a 0x30761f084be9837)) (q (w 0x60260fc2750c1d 0x1f72610c78b1176 0x282e50587df0a0a 0x1f043dc85030f7d) (w 0x125c5e047b99416 0x1f0624b84c68f7f 0x625e0c8ef10e9 0xcaa00cc199040a)))) (q (q (q (w 0x67a611c2f103d6 0x56c5eb4205840a 0x6603b8018984b 0x137426c84cf0a79) (w 0x30a62b08b58984f 0x30ae3cf85010f41 0x24c2010c02102a1 0xf41c14c2d8b72)) (q (w 0xcc4529403d8716 0x2c82529c5d7136a 0x2cc5064b218556 0xfbc1ca40b3890e) (w 0x4b448c4a0d87c6 0x30be0c5838a9233 0x5ae2e9852702d5 0x173c618c4930831))) (q (q (w 0x13e261ac9491867 0x2ad261bc3670a4e 0x1d743034c398cf2 0x13b442a85868ebb) (w 0x106455d8313078e 0x17142e486690cca 0x124c33c81e10c26 0xb8c23a865889db)) (q (w 0x209242ac2691116 0x15cc4dc4c3b8a52 0x30f62e484189373 0x307a544c12f1511) (w 0x17a460f4c3f8d26 0x7dc2828238983f 0x310e44084b69883 0x56223ec47d096d))))) (q (q (q (q (w 0x14fc52d415582aa 0x19542c78a5a82b3 0x1b8437488150eee 0x178c10e82351076) (w 0x135a622c5ff0c2e 0x5f427381350996 0x2cea368c6d10e66 0x1240ba4b3b8bd2)) (q (w 0x28ea623c4f709ea 0x38c06a4a3b8ce6 0x2a3c07d80930522 0x38e2d2879a81ab) (w 0x106a07dcc2b0c0d 0x100c44684c301aa 0x356231862301c6 0x1e62148cabb06ed))) (q (q (w 0x97c27b4a8f885e 0x312e155874e9893 0x352626c04904d5 0x31463468c4f8916) (w 0x314e2e48a530c8d 0x31462d28c510f35 0x98a5bcc48d16f1 0xcfc50d821b0e4e)) (q (w 0xb24346814b16da 0x9b410089e9044a 0x86e1b084188403 0xce62aa83390c91) (w 0x19244e082cd0041 0xfb41a585550766 0x124460e40218d1a 0x9405d8b6e859b)))) (q (q (q (w 0x9613982250e42 0x99404c82ff01b1 0xece11684050176 0x106c25c8c070c91) (w 0x21cc4da47219032 0x79a439c2730662 0x10641ca83c9078e 0xe520f3c4690972)) (q (w 0x106425f83bf074e 0x81c19d89148973 0x2c7c32a4915866a 0x172c25e888a9383) (w 0x21640b388730ba2 0x1a3415f82730186 0x12ec20b8384897b 0x63428a84b90052))) (q (q (w 0x21cc0b281e704c6 0x314419889b514a6 0x17c34682bf04e6 0x173c2348c5283cf) (w 0x98440c8721072a 0xcfc5b6813f031a 0x34547805f03ce 0xecc06b8915097a)) (q (w 0x37c15f80250152 0x42c3d18b9f15b2 0x3144346831d0c5e 0x962d2879b04e6) (w 0x35e26b81b711d5 0x3209fc4910435 0x290c1dc81b7946e 0x79e24883e106c2)))))) (q (q (q (q (q (w 0x2a3c10dcbf70f45 0x862348020857f 0x2df2039c49100e5 0x13fc0f3839508d2) (w 0x38c15f8c510d1a 0x9410080208663 0x14fc5f74021857e 0x743b084dd0e9a)) (q (w 0x1e844d483850c0e 0x146c295834f0f3e 0x17242e9800d0262 0x1cc0f38a430772) (w 0x12441f08361027e 0x1e442f98021072a 0x177415f83310f4e 0x940718af90436))) (q (q (w 0x13f2010cc510d1a 0x1062012c4190ba6 0xefc1ca42018ba6 0xafe2488aa08437) (w 0x11b43c98b9508f1 0xa7c01087a30f2a 0xe52198c6450592 0xece3468c4f027e)) (q (w 0x134427f852f0661 0x12445a983850712 0x345888395059a 0x28a41d985cf0b92) (w 0x2b52198c68d189e 0xece1b483ed0072 0x12e644188630c85 0x11a41b483b30aaa)))) (q (q (q (w 0xcc6198800d0d1a 0xcc619880070189 0xda631c85b10c75 0xece23d85670cb1) (w 0x12ee2be836d09e9 0x1b7a25ec493169d 0x2fa227ec9d30092 0x2ec04c4515856a)) (q (w 0x10622d8c405045a 0x1a3c55a46398bae 0x1b743a085468c77 0x190e50886f88a8f) (w 0xb2390c51909b5 0xc8c0c04741855a 0x2892191c1f500a2 0x22441a188638456))) (q (q (w 0x186c30c886490e7 0x245615683248c37 0x291a4e9c1f71099 0x56426c49e988ea) (w 0x73411a81350b7a 0x1a3c5594159855a 0x294e2a48b0a9423 0x185c2f9881b0ca9)) (q (w 0x124c5a14aa18bb6 0x2b4e2358ad295ab 0x87404e80a10009 0xf241e68b30800b) (w 0x27435a4ad9821e 0x1f41e481088d6b 0xefc1bb407d883e 0x292e2b08a4a95f3))))) (q (q (q (q (w 0x20ae349827f1055 0x2f7a585c12912d1 0x2adc4a84b3185f6 0x17a428c893d09ee) (w 0x2d3e1d284c29687 0x263a5bec3f91249 0x1584550498f8182 0x114c31b4b9f8a02)) (q (w 0x8741568a2c97d3 0x13d40ef8588945b 0x14146124bef89f2 0x1ccc3c28b2a97ef) (w 0x28d2603c6f10de6 0x17a445f45238a46 0x6d44a94c1d8a5e 0x26220dac1bd09ba))) (q (q (w 0x124455d41bd835a 0x26262458aba92a7 0x632495c1171255 0x35255dc26f02ce) (w 0x229445f4c258ce6 0x2faa628c383114b 0x2b1a5f5c3b70ace 0x15c60b4ac78cf2)) (q (w 0xda440f8886982f 0x247e08f891e98a7 0x2e4e43488091725 0x31560fa81170659) (w 0x9524dcc36d1371 0x1a4459c425582b6 0x2ce60fb8c008d23 0x2452600c49f15ed)))) (q (q (q (w 0x1a4c5514c5783ee 0x23745b74aa384fe 0x13d41e5841891bb 0xf1c1e5841e96df) (w 0x25061b6894098b3 0x316e047809301cd 0xda206ec44101b9 0xcb215cc2b90a86)) (q (w 0x263262ec2b10236 0x122c57b498d8d1e 0xf9c34784be98bf 0x17a4267872098c3) (w 0x215e1b388568e43 0x2f1c1c583ed1181 0x133c52b48c1869e 0x2aa608b8aa894af))) (q (q (w 0x2b9a4f3c67d13cd 0x11ac0384ae78aa6 0x79403f40718722 0x22ce17988b283cb) (w 0x131a5e3c1e3033d 0x21ec13540fd81fa 0x139c272815306aa 0x318e514841c90f7)) (q (w 0x17ec176815b11f5 0x2e400648fb8a0a 0x2fe58380bf18cb 0x2402583c1f70461) (w 0x147a398c6f30e62 0x2b22559cab30b8e 0x30f42e2836106ce 0x319e33c8493156e))))))) (q (q (q (q (q (q (w 0x2f1a396c2f30e59 0xa342d785ad0376 0xcfe431833e978f 0x1dfa431c5e91499) (w 0x17fc32a87850e62 0x227c2e386108e63 0x31a63498bec949b 0x13d427b80490309)) (q (w 0x6163498ab48093 0x2992635c951188d 0x3032532c52b07de 0x26d450d4c0d85fe) (w 0x2bac1bb4a1b8406 0x3042104aeb94aa 0x7961e681e498db 0x1932401c47f1005))) (q (q (w 0xf0c1df864d9016 0x22d617688b4877f 0x25824f0c2eb13c1 0x25862b08885102a) (w 0x31be2ed85f30fd9 0x31c6325859f0c8d 0x1392345c68b1435 0x77c27c4a1b86aa)) (q (w 0x16241b384cf0a36 0x203c45a45858b0a 0x2ae61fc8ab8901f 0xf3a51dc4931475) (w 0xe3c25443cf98b2 0x15dc25089ce8953 0x26e628b89b8939f 0x99a4c7c123131d)))) (q (q (q (w 0x2caa639c22d0176 0x22aa4d0ca6d1342 0x189c56448ab8bb6 0x2c4c0f187129657) (w 0x1d2a389c6210cd2 0xbb42b087310b72 0x78c2c4474b8c06 0x8c1d6835298eb)) (q (w 0x2c341d086d48047 0x195431a8637090a 0x20543bb8b59148e 0x185c2fe86e10dd2) (w 0xa340d78ba096b3 0x261c20280c4835f 0x305a5d0c4930832 0x54c5da43f187e2))) (q (q (w 0x27d25dac17f0b2e 0x107c2eb83550702 0x2da21c0c0c10836 0x101c44e436b86d6) (w 0x21d463a84f6913b 0x894488824304b6 0x90c12f86a8982f 0x78c13546a9844a)) (q (w 0x305a63bc16f12b2 0xa341ca83751366 0x133c27c826b078e 0x66c00585f1044a) (w 0x25404884050b9e 0x96c1214c17880e 0xe52146c225051a 0xd4c548c55d1522))))) (q (q (q (q (w 0x8ec26d84d70756 0x133c48887ff0586 0x173c0cd80090be2 0x24462038095080a) (w 0x24441468c1709ed 0xa362f884cf0122 0x2ec1ca89b306e9 0x13dc13583c712a2)) (q (w 0xa5c315800b09f2 0x89414685d90c52 0x66c0ce85f1099e 0x135c1d58a90833b) (w 0x1ffc11e877109b6 0xa5c0ce86a9011e 0xa6431282930c56 0x133c0cd828d0bb2))) (q (q (w 0x18b20cec5f1044a 0x1e8a146c3931526 0x18ae25f82998ffa 0x1a5c5f78b2706fa) (w 0x10fc22286270b12 0x1dc42ec828d072a 0x91c4e4890b0122 0x135c1d581bb0a9a)) (q (w 0x67c0a58b2509b6 0x17c411284cf02de 0x153463a428d833a 0x67c11e866309ae) (w 0x31dc13582670bb2 0x17c4112808f0122 0x13dc27c83c7033a 0x91a048c4cf051a)))) (q (q (q (w 0x17c40a584d70376 0x23343118394887f 0x22fc3b6862a8c47 0x18b45208391088a) (w 0xdd42ec86230d2e 0x9b413880bb012a 0x2f942ba899318ee 0xf1c048843f033e)) (q (w 0x67414684f909ee 0x89426780090016 0x1dc449140918be2 0x6762f8814f1386) (w 0x91c0cf84091349 0xdd43b8854d0726 0x1c0a789c309ae 0x2eb426a428d8be2))) (q (q (w 0x230c2a4876718e2 0x11c1b88c770b12 0xdac0b984f909ee 0x133c59285f1044a) (w 0x13e21b8c091001a 0x5bc4ac858106ea 0x270c3b882471186 0x133c1b88007029e)) (q (w 0x67a1b8c5f1044a 0x10fc123855d0586 0x136c26b877106a2 0x340a789c3051a) (w 0x13dc27a895902e6 0x2442f88225099e 0x25c4618ba4851b 0x2d14310857f10ea)))))) (q (q (q (q (q (w 0x8942678b2506e2 0xd4a1b8c28d0be2 0x135c0a789ef06d6 0x10241c8855d117e) (w 0x89426786290bb2 0x15c41b880910be2 0xdac0064623851a 0x10fc26d80270ee2)) (q (w 0x17c411284cf0296 0x168425f443f8122 0xe441a984d50b3e 0x17642048443087a) (w 0x9c41358299052e 0x13e44a6804712a2 0x894267836b02e6 0x3414680910be2))) (q (q (w 0x10fc311819f0122 0x110c21e84be852f 0x167c2d085d9072a 0xa642ae82930ae6) (w 0x1dc41388351048e 0x270c0ce84db09ae 0x133c0cf8297029e 0xdc414685f1044a)) (q (w 0x270c1ba419d887e 0x31dc27c8047001a 0x133c0ce816f0b02 0x6761468091044a) (w 0x1572146c37316d1 0x135c1ca82c30ae6 0x9c4f78351048e 0x9e2f884cf001a)))) (q (q (q (w 0x9c26d814f0019 0x5bc21f819f116e 0x17c411284f909ea 0x133c0ce828d0122) (w 0x15d431e855c804f 0x100c0cf85d902de 0xd441238395116e 0x53c26d84d70ee2)) (q (w 0x17c4112843f001a 0xd9c267828d0122 0x9e0ce802706da 0x2382048c42f0fbd) (w 0x2a3c3d1416f8806 0xa4e1fa8be0833b 0x9c28c851b0339 0x18b41c98588804f))) (q (q (w 0x1e840fb8596852f 0x52c4e442998f22 0xb0e2f88b6d0576 0x221a1b8c0c31315) (w 0x10bc3e74373853e 0x10fe3c58788887b 0x10e2221c679125d 0x15ba21cc40108a6)) (q (w 0x71c2c783bd086a 0x17cc19289c70caa 0x1d6440a87650e06 0x238c30b8a5b0742) (w 0x1d6c40485db055a 0x10d61f7838a838f 0x295a098c131057d 0x207c471456f8a32))))) (q (q (q (q (w 0x15ce17682b1064a 0x2aca2bac5e715b5 0x9ec49f45818cee 0x188e2468c248b43) (w 0x2622315c62716f1 0x49c5be463d8806 0x19de2f486908cc7 0xb0a1dfc4a1077d)) (q (w 0x17841dd42c38606 0x11be2378be28777 0x1452253c4a715b1 0x2403845158bc6) (w 0x1a461b68b6e80e3 0x1932354c1af178d 0x14ac07a464d8942 0x1d9e2678b4281eb))) (q (q (w 0x25823b6c5e31725 0x2fcc3d147718bf6 0x1dee2f7877a8f13 0xb6a3fec05f1181) (w 0xfdc4f342db8b06 0x22de2a68a828b07 0x23065ca81250f1d 0x233633e86271835)) (q (w 0x13da470c8751379 0x24462e6862903a6 0x2d5c497c34b0729 0xb7242bc8571372) (w 0x2db413142dd8332 0x2c032493f84da 0xd3c26d400b8012 0x146c41b494d8a36)))) (q (q (q (w 0x1b41f84837899e 0x20543b485a887e3 0x23c437c84ff0a7e 0x176c30b83270e72) (w 0x12545a789688ed3 0x25861fe8a2a92b3 0x16524c4c3f50729 0xfb41bb498b8a8e)) (q (w 0xe3c25f8acd0832 0x2e1c0cf49a58b9e 0x802115c5d50456 0xefc263420186ce) (w 0x272633c8bec9367 0xe9626183a5098d 0x23b2148c2911879 0x14dc5614a2b843a))) (q (q (w 0x13dc2af88b49483 0x1d2c29f86d094af 0x15840ad85ff03ee 0xdd45f746d18a0a) (w 0x268e28289a28e97 0x307400483910811 0x2a4629785d31536 0x113254dcad31451)) (q (w 0x1c9a068c0d108ca 0x1c5dd444d936e 0x133c5f78a35071e 0x2ace0fa8a068e4f) (w 0x289a56cc2710c21 0x17245914a278b8a 0x2c8e112826695b7 0x17e4303887f1551)))))))) (q (q (q (q (q (q (q (w 0xd941c4487f85d6 0x8ae2e5822a964b 0x214044803703c9 0x31725a1c06b0b56) (w 0x55c2734b4583f6 0x264c44845658aca 0x8161088204969f 0x2ba24b6c12512d9)) (q (w 0x17241484ae98bd2 0x178423085728523 0xd3c02f838a8ae7 0x28be02f8a2e96d3) (w 0x2362371c06b0dc5 0x21246cc19f0c52 0x17c59a4b6f80da 0xba617486a2966b))) (q (q (w 0x4e00980170fe5 0x14242b58a150499 0x1d9437982ed02b6 0x15ae01d8178802f) (w 0x17e417581170ea9 0x1fce1c98b2a8eab 0x2642021c3c90085 0x125c262468b8d16)) (q (w 0x27c15b8ad0898b 0xaee15d879295a3 0xe52164c2c90f25 0x19a24a9c63d12a6) (w 0x1a244474b2b8c4e 0x1adc0f7869a911f 0x2df6013879296f3 0x24b634982751259)))) (q (q (q (w 0x1e825c3c49d0fe5 0x1b9458a46778cee 0x2b3c00645158a2a 0x34624780d0962b) (w 0x15b40af81c303a1 0x2bda0afc2f90392 0x118444c41c3893a 0x7262ef8ad1056e)) (q (w 0x320e8c3650705 0x9b43c94365845a 0x123e29987fc8707 0x14e459a47fd84e6) (w 0x238244cc2730426 0x113446e48e18926 0x9a65b689d104d2 0x26dc16f828f1121))) (q (q (w 0xb7e19f8bd4851f 0xa3a19fc75d1155 0x16ac2908b4f044a 0x1a54010833b1506) (w 0xd9c51b444d87ee 0x162c2d6475d8a42 0xb3246ec3f703ce 0xb361c7839308e6)) (q (w 0x6ec2d589b78b16 0x845b68303065e 0x21ca197c3f70d2a 0x26da101c2030676) (w 0x842d5844d0332 0x80c34a834307ee 0x80e4728695065e 0x252433585d1169d))))) (q (q (q (q (w 0x2bfa197c3070926 0xa3c0a787170036 0x8416f82030376 0xfdc3ae832f11ca) (w 0x23720ddc6951132 0xbfc1818a250a56 0x226434a832f0376 0x13220ddc3f70eba)) (q (w 0x25bc4b58203976e 0x1fb2147c695025e 0x1e9c3c687a5056e 0x113c60582df8bbe) (w 0xa3c3c988990042 0xcee1fb875d0d3a 0x2a342458a650729 0x6ec34a826d0676))) (q (q (w 0x28dc27f82de8677 0x1324606844f082e 0xcf45128a81098e 0x2264003869d0676) (w 0x6ec13687930eba 0x1a541fb828f059a 0x83c53241bb8042 0x6ec31588e1072a)) (q (w 0x1a54010828f059a 0x17d43f441bb87ee 0x83c573428f8bee 0x6ee0dd81ca85bf) (w 0xcee263843b0991 0x18a0ddc1bb0f41 0xe52031c17309e6 0x79c4a3833d98be)))) (q (q (q (w 0x105e2458a8c8687 0x1e840e5852b0685 0x251c134443b8376 0x9cc29c834105be) (w 0x162a1a0c6950042 0x154c29085ab065e 0x9a40cc820f15ce 0xfdc34a802111ca)) (q (w 0x5445e14269871e 0x9b434a852b05be 0x9a64a3834104d2 0x72a136c4270fd1) (w 0x1e840dd843b04d2 0x6a40e641bb951e 0x1ada0d4c2b51156 0x1e72134c2f705fa))) (q (q (w 0x8ec07742b5885a 0xebc1d58721047a 0x16b2197c3b10aba 0x16dc4f440498092) (w 0x1ba43cd8233017e 0x238c3be87770156 0x1e3c15685e30eda 0x1e4c3d384570e82)) (q (w 0x135c0148135004e 0x2ad42cf86a1099e 0x157c2f4851f0f4a 0x2ae28c84cf113e) (w 0x133c1b3834f18a1 0x2a440a688d88467 0x17a41a7894d0466 0x2f9459d8027099e)))))) (q (q (q (q (q (w 0x24bc54842338a32 0x8b41dc8b49080e 0x17a44518233001a 0x133c44f865f004e) (w 0x12ac55a869908e2 0x2cec28c80ab063a 0x1e64214879a8157 0x133c055836b051a)) (q (w 0x101c54340ab8a32 0x25435e42338c4e 0x156443a88d902a2 0xe541a58a730e42) (w 0x17a42388be50466 0x8b40138519099e 0x8ce2ae88ea812b 0x38a1a0cbe511b1))) (q (q (w 0xd3c4a6801d153a 0x133c05585190bd2 0x3441f80e28853 0x14641b580ab0852) (w 0x97c62c40ab899e 0x1e5405588a28853 0x8b42028a868157 0x1464267828d13de)) (q (w 0x2ae05587968877 0x5441c780070e95 0x29cc39088bf0372 0x113628c84cf0bd2) (w 0x2ac279c27512e1 0x75c61040ab8f2a 0x23cc3bb81130da6 0x7dc30b85110c6a)))) (q (q (q (w 0x1e5c3d3879911ae 0x22fc1d38b03051a 0x1e943d085e3099e 0x6e40a8801d153a) (w 0x29cc29f8721026a 0x9c2f485190f26 0x313a28fc4f30f22 0xe543ce859f8d0a)) (q (w 0x16b61b68a730aaa 0x13c42eb841504d5 0x193c5f288d910ea 0x133c2f485ad0a3e) (w 0x29cc39081b90a32 0x197c12f841e89e3 0x13d427c8ab512e2 0x25c228fc4cf0a32))) (q (q (w 0x13d428f8bef0852 0x146426784f109f2 0x13c60cc82328853 0xe545a4816f12a2) (w 0x97c49e836d082a 0x17a455a897104b2 0x31240138519099e 0x133c4a3835112e2)) (q (w 0x1a6212cc4290a32 0xe520b7c16f18be 0x1a143ce441586a2 0x1764475819b0c5a) (w 0x341a984050756 0x25c412b816f082a 0x13cc2f4828d156a 0x27ac12c8429004e))))) (q (q (q (q (w 0x13d41b68a5909ee 0x25420b7c4cf0a32 0x10ec0cc88830cba 0x133c2f484d711d6) (w 0xa3655a80270a32 0x8cc5f7819912a1 0xeac3ce8685156e 0x5bc55a8c59051a)) (q (w 0x133c2f4842904b2 0x1e5405580270a32 0x235c0fb832882df 0x1e843c887a70f1e) (w 0x44c3cd82598f2e 0x4445dd8063010a 0x176420480970012 0x96c1c983cb079a))) (q (q (w 0x293c14b8a7704ae 0x6cc4a887670b12 0xec411981990336 0x133c2f486850f4a) (w 0x2ad4013851912e2 0x1f9c2d286988367 0x6ce1d581b2851b 0x1eec3d581f70e31)) (q (w 0x4b412c87d10fd6 0x18c08880850226 0xf342ec8bbb012e 0x95c12d838f0796) (w 0x1624527829714ee 0x6640cd89510ece 0x135c47580d70052 0x1a143d281b317b6)))) (q (q (q (w 0x2ad426785e9051a 0x1e4c279851912e2 0x19e43ce4063804e 0x13c2031cab500c6) (w 0x25414689510d0a 0xdd41a5834f001a 0x97c49e83c7008e 0x9c26785e900c6)) (q (w 0x25c455a851909e6 0xe2c1a0844c80c7 0x22fc1c883a70812 0x2428c84cf0bd2) (w 0x29cc0dc8151003a 0x1f9a042c721004e 0x1e3a04ac5a50d0a 0x1e443c389a91256))) (q (q (w 0x4940968797012f 0x111404c84c10152 0x22742038a870896 0xd8c1be800d072a) (w 0x133c2f4834b069e 0x10240048bba8133 0x8cc0cd862d0bb2 0x2641ba838f0726)) (q (w 0x95c14687a50f36 0x29642b7817304be 0x21403184f709ea 0x17a455a8971012a) (w 0x13cc0138519099e 0x9e2468b2a8013 0x1e54055816f0011 0x17a4508879c8013))))))) (q (q (q (q (q (q (w 0x1e5459d80ab0012 0x18e0b187a88013 0x1e5a042c3f50991 0xabc36e409584ea) (w 0x2ae24a8bbe8133 0x4b415f89890991 0x37606e80e681af 0x2282088c6e511c5)) (q (w 0x238c52d844f0a7e 0x21a437486fb0eee 0x58e156861707ee 0x2b620b7c33b0405) (w 0x168c52741738bd6 0x148c0ef803b0712 0x133c004824b127a 0x80e2f38bfa8367))) (q (q (w 0x2b2a119c28112e1 0x30641c44257855a 0x295a12cc38709f6 0x1bac3b58153102a) (w 0x1e6a12fc61711c6 0x9fc4b8428d8846 0x9f449c87a0852f 0x103412f43298bd6)) (q (w 0x58c2e382350677 0x1a3c50885810f4e 0x1e5c3d08799055a 0x1e4c10e85e10a4a) (w 0x1e6c21280090652 0xcea0b1c79d052e 0x8742f08525099e 0x1e4c3d382ad0012)))) (q (q (q (w 0xa5c1768c44852f 0x1e4c15680090f4e 0x2ca40b1879d1872 0xa5e41e897082c7) (w 0x58e0bd860502c6 0x58c194c0e30f49 0x16018800482c7 0x2b92018c28d02c5)) (q (w 0x11d405686590dde 0x58e1768419083a 0x14572433b8abe 0xb447187770de6) (w 0x17942ff82ed0966 0x141274341855a 0x464002c21d04a2 0xdd638186f3064e))) (q (q (w 0xe4629f85e914e1 0x13ea1d3ca7b0f39 0xcee00483670676 0x14945d88a4d0f39) (w 0x54c2e9833a8757 0x24259889f1146 0xc459487930a4a 0x23b4089896e8677)) (q (w 0x118420683950f1a 0x124348825f07e6 0x290434785c70b92 0x92c1d5833b0f3a) (w 0xbb42f2821d0a4a 0x2ca43c982ad0012 0x12601885750f4a 0x202411a840d11c5))))) (q (q (q (q (w 0x22d43c2877d0dd2 0xab430b80490abe 0x179410e85750f4a 0x1260048b290f26) (w 0x311445a840d1189 0xbb42f282ad0c2e 0x5ac28e800c8677 0x228c1b38163080a)) (q (w 0x1e942f382030f3a 0x1e4c29280090676 0xc402487a11652 0x149410183a682c7) (w 0x170a0b1c1630abe 0x102c12f88e30996 0xab430b8c45081a 0x1243d081630f4a))) (q (q (w 0x87429285ff05da 0x2459487930bca 0x208c0c384fa8093 0x295420c83950cbe) (w 0x2a9c3ce88a306ce 0x174c3058aed156e 0x1243d385250b8e 0x61c4b841638062)) (q (w 0x30dc52a83951046 0x58c25d88a306ce 0x149401880490f4e 0x58e557879c8063) (w 0x149402487a70062 0x5ec30282968063 0x6143ce40318062 0x8f45b18bba8093)))) (q (q (q (w 0x29cc26b8023029e 0x5ae28c84cf0bd2 0x5ac197819918d5 0x17a4004824b0e4e) (w 0x6ca0c2c519099e 0x241258c4712a2 0x61e55a8519099e 0x3ac1ca84470981)) (q (w 0xd8c5dc834b06fa 0xcbc46a8a3514e6 0x6140c3819902e2 0x133c01880090496) (w 0x5c64b8858d0a32 0x14441db88651769 0x2e9c3cc88bb0906 0x1b3c3a68abf155a))) (q (q (w 0x1bf437f879b102a 0xcac04b878f0df2 0x92c089812d024a 0x7dc2c68519099e) (w 0x1e3415180310f22 0x2417685ff0562 0x1e7432781710c2e 0x1e341568793053e)) (q (w 0x1243cb87a50562 0x33c2ac816a812f 0x2a9428c860d024a 0x1bfa0b5c5e90cf2) (w 0x1e9a0c2c7870e7a 0x1e7404b8187956e 0xe4204bc5190bd2 0xc8c35781b3826a)))))) (q (q (q (q (q (w 0x1e1c33a878f05d6 0x24089812d024a 0x1e6428881f70b1a 0x2ed211ec0310f22) (w 0x133c45d8c210366 0x14440fb858d0a32 0x1b3c01887910f32 0x6ce37f874d0dfa)) (q (w 0xe8c0c0804b03ad 0x53c0a5802306a6 0x14fc1c88a73026a 0x14440fb858d0a32) (w 0x1b3c01887910f32 0x6063cb81b30dfa 0xa6430b855f0add 0x20243a681810c6a))) (q (q (w 0x16342f086fb0dfe 0x1e443cc85110f2e 0x240c0b541818062 0x19e4013857f072a) (w 0x1e9c2b7878f08e2 0xc9417182ed05d6 0x7dc2c680090302 0x146411e80310f22)) (q (w 0x92c11987970f4a 0x61a013c0310012 0x24013878d0ae6 0x1e440fb85190bd2) (w 0x9e3cb87a50062 0x4941c8823b02e1 0x2cc404878f0c6a 0x26c43c686f90df6)))) (q (q (q (w 0x1e2417686170ae6 0x2bc414086790f36 0x9c1bc895b17da 0x92c30281f7012e) (w 0xc43c887970012 0x1243ce87a50bc2 0x1e82013c5190bd2 0x30543ce80270c76)) (q (w 0xd7c1bd40278f3a 0x25e2d287d08093 0x2ce1bc88a3004d 0x9e01384ab17e9) (w 0x92c0138af10f35 0x2405987990062 0x9e4c0899c8013 0x28da018c66f0e25))) (q (q (w 0x11412c40b39622 0x4b404240458072 0x25bc15f8394810b 0xffa0b5c12d010a) (w 0x3a648980e900ce 0x23b20b8c56710c9 0x4a44ac41818542 0x6ce1758a2c830f)) (q (w 0x130c59f848d0729 0x2fb43cc4085810a 0x3f462c41d78cf2 0x124c51d8ad5077e) (w 0x30f45c6829081fb 0xf0c4a742338b8a 0x1fcc5648665071e 0x8f655187ce8477))))) (q (q (q (q (w 0x1e4a12cc27d0f25 0x2cec3ca425f90ba 0xa5e41587968523 0x181414cc5e90f11) (w 0xc8e045879e857f 0x2414b825f057e 0x97e14887a10f4a 0x1e4c3e1827d1659)) (q (w 0x1f7414886050116 0x75c12f87e50012 0x97c11e87a10f4a 0x1a14602879883af) (w 0x17a452081d70bce 0x101405c841a83af 0x87417688ec847b 0xe545888b2484bf))) (q (q (w 0xd2c6178bc284fb 0x128c1e7429187de 0x56c59c42979452 0xb9617282e8857f) (w 0x255a13dc27b0f25 0x1a4c302831d107a 0x2424687f285d3 0x27342498ac8865f)) (q (w 0x307a19dc5c90b8a 0x19ec5f643538d26 0x1ef453588b086bf 0xc74302883d05d2) (w 0xdee2a68a0e86c7 0x19942d5861511f9 0x906120879286fb 0x1e4a1c8c52115c1)))) (q (q (q (w 0x2944032427984f2 0x14842c14065810e 0x1bcc40a880e8747 0x17fc17687650eb2) (w 0xeae2488c60874f 0x28721d8c3f3111d 0x178c35643cd894a 0xffe4868792879f)) (q (w 0x101e1c9849d15d5 0x202114c2290f25 0x26fa086c10d035e 0xb443c944098b8a) (w 0x5260a4879285a3 0x1e4a09ec13d0f25 0x9243c94245848a 0x102e3ff87928493))) (q (q (w 0x1e4a121c2430f25 0xb1c3c9427184e2 0x91e1238792858f 0x1e4a0a1c1430f25) (w 0x2943c944158be2 0x28e0518792814b 0x1e4a214c5eb0f25 0x9bc3c9443b8bde)) (q (w 0x896112879284df 0x1e4a113c2270f25 0x5143c942c18582 0x52e0a58792828b) (w 0xa1a0a7c14f0f25 0x8bc1414287845e 0xa0611782808507 0x1e4a0a8c22f02a1)))))))))) (q (q (q (q (q (q (w 0xb4c3c942d585aa 0x1116438879285a7 0x1e4a223c7110f25 0x1aac3c9444d9216) (w 0x12ce481879288e3 0x1e4a278c8c90f25 0x241c3c944f392f2 0x13de461879289eb)) (q (w 0x1e4a27cc9950f25 0x248c3c94519932e 0x147e46587928a3b 0x1e4a291c9d10f25) (w 0x8fc3c9452593fe 0x15be4bb8792847f 0x1e4a2bac9af0f25 0x23fc3c945819446))) (q (q (w 0x162653f87928b07 0x1e4a2d1caff0f25 0x8bc05440a7814e 0x6560ca87928153) (w 0x1e4a2d6c22f0d65 0x266c3c945c393f6 0x176659e87928b8f 0x1e4a18dc31b0f25)) (q (w 0x277c3c945eb9706 0x17c61178b948bdf 0x1e4a306cba30f25 0x24843c940cf819e) (w 0x18ae35c87928c2b 0x1e4a316c8610f25 0x1dec3c9463590b6 0x19764e187928c77)))) (q (q (q (w 0x1e4a16dc22f05b5 0x19c43c940f581ea 0xb6611782d88cbf 0x1e4a2d0c5a10f25) (w 0x110c3c946719576 0xb0e16187928887 0x1e4a117c22f1181 0x24fc3c9467591aa)) (q (w 0x1aae59187928d23 0x1e4a356ca270f25 0x5cc3c946af95b6 0x1ace10e8a9882e7) (w 0x9a6244848304d1 0x1d343ac881517d5 0xf7411844838ec2 0x275c50243dd83f6))) (q (q (w 0x2342cb89d90512 0x1d343ad8809067e 0x20545238aa10ec2 0x17cc30383990eb2) (w 0x312a046c6170bb6 0x280427d42898bbe 0x15f443785cd0ba6 0xdb61b684a10976)) (q (w 0x206227dc2b118a5 0x1ae625e8a3b04ba 0xd5c42182db09ed 0x2d4c13e838509a2) (w 0x3f462784931742 0x28ec1e383e1071e 0x78c339833b109e 0x1bea07ec4bd15aa))))) (q (q (q (q (w 0x91a0f1c887079e 0x264c2c3427d853e 0x89c160824685b7 0xe3e28f8b148583) (w 0x4b40e981dd010d 0x110406c43c78966 0x2c445ab87f281b3 0xf8624984c7150a)) (q (w 0x262220c5b5163d 0x25f433640998546 0x2a4c2be8527004a 0x10642e985cf083e) (w 0x13bc51b402586ce 0x2d444be800d0cda 0x106420285cf083e 0x13435244d186ce))) (q (q (w 0x56c457404d82aa 0xac42f0863682ab 0x23e04780c489df 0x254c0628c5f18c5) (w 0x181c1e7875a818b 0x1af640d8a6c8d4b 0x1c5c00e8bc30679 0x118c2348a288dd7)) (q (w 0xfdc34a8b0a8ddf 0x93c2df89ca8e23 0x1d943ac86f3110a 0x206420283308e43) (w 0x127433243319282 0x8a406246658c4e 0x16943d240c58bae 0x1c9e01087948b4b)))) (q (q (q (w 0x3541ca473d8f3a 0x1e9206ac07312ca 0x624517473d8e7a 0x175c135826502ee) (w 0x34588839506ce 0xee457b841f0836 0x30421e8acf1032 0x1f1404b87d3092a)) (q (w 0xbe43d2873d0f6e 0xb8c0e082f105fa 0x6262c28b26812f 0x7061b3852710dd) (w 0xbe61aa84e3147d 0xbf62f082b712c5 0x1c8221ec4931365 0x2dea271c15b0c06))) (q (q (w 0x138c44282e3172e 0x37407747218eb2 0xb2e0cd82cb01bb 0xd2c2a5852b09a9) (w 0x1cf62f388208a97 0x1d2e2958a0d0715 0x1bc439887330881 0xbb446985610e67)) (q (w 0x56c17687308ebb 0xd0408882348e63 0x44622b821d055a 0x231c172c2e51735) (w 0xd0605086e906ea 0x15841ef81f90461 0x212422047678a0a 0x1dee15688948edb)))))) (q (q (q (q (q (w 0x1cce0ad87330e75 0x4e42df85650e11 0x15960e68235026e 0x7461ca83e303a1) (w 0xf60e883ef0079 0x18ca023c0471899 0x15ec27b41d18bb6 0x1cfc2ce43e38c7e)) (q (w 0x148e4a385228af7 0x1ba40ae81570565 0x18dc397877709d6 0x178c2b08617079e) (w 0x19f454b415d856e 0x16763c18bd08567 0x1ba45ac87771235 0x12fa31fc5e30c2e))) (q (q (w 0xd406547099622 0x165c0d583248197 0x118427741ab83e6 0x124c58884d089df) (w 0x18f41bb44d196ae 0x269410d43779286 0x1e0e2e78419097e 0xdde004839306ed)) (q (w 0x91a1c9c2ab04bd 0x15dc3264789829e 0x26c12345779452 0x12f45de86488c9b) (w 0x1e4e236867315aa 0x1eae34482d50c91 0x16ec36486e505f9 0x1b9c38e840f0b82)))) (q (q (q (w 0x19cc31187088b83 0x11a443546238926 0x11a42be83948e13 0x15f63118ad501fa) (w 0xfdc4e7888f0729 0x1a342498c4f0afa 0x15f612587a701c6 0x1ede62780731825)) (q (w 0x75c43e80fb0f45 0x2f7c32c87910efe 0x3ee2b084e10bfe 0x1cca380cc2b0e01) (w 0x1e8c0eb83630a0a 0x1bbc20f80ad0e02 0x17fc07d8475097e 0xde43d0856109c2))) (q (q (w 0x2c44585878f05f6 0x17942be868d189e 0x1bbc4f940fb81c6 0x11d42de84bf04a2) (w 0x1bcc40a8a6d0caa 0x17fc30387650eb2 0x1e8c2ee8c2b0ac2 0x1e3c17d80fb0b42)) (q (w 0x15f43d08b111616 0x138434680e3189e 0x224c35940fb8d16 0x12e414f82c9015a) (w 0x11a42aa85dd0c92 0xd9c19887a3072a 0xbec07d879f0012 0x4bc3c68b850252))))) (q (q (w 0x92c0718c4f0f6e 0x15f42ff868d0956 0x4a6202813e81f7 0x13aa09fc0fb151d) (w 0x221412982c9942a 0x15840bf86cd100a 0xd5c3d089a90f4e 0x56c301849115d2)) (q (w 0x182c27f80090f3e 0x1a3409888bb0bce 0x1e8c085883d01f6 0x4fc10e831d01c6) (w 0x263 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,767558490841733636093177479189),(4,2040039),(5,109962438271113),(9,299617157098853695484477120517),(10,435612607289559417463491214731970219229190),(11,7647018130938571280943393435738153),(12,596749970605233053198351302801),(16,139103321989303),(17,13423386765),(18,9408879931166014693577),(19,8560329705973928763527),(21,623994323909180582197724250245),(22,4685909879624235917343),(23,886400735277397600362601693191),(24,9408979025203170099420),(30,8892375598501811748999),(33,126457260597391),(34,70126220915305778919956615),(35,896320791733747847),(36,446504633550722663928413208842008329781254),(38,551306617957315708254927436968549486313476),(41,9372026980361433440425),(49,5192853989889966067631084611747868),(50,515043509127709532470593568902),(56,68009641239055924328562821),(57,9445746393866841956512),(62,549710363109187388973622886534),(66,77380661308244732228640913),(69,38388006967746290789048373),(70,38388007003780588386484328),(71,819742003734683782),(72,131954818097264),(74,136901614297152),(75,4686031507602916499503),(76,1842040971433844782),(81,86321663205428),(82,86321663090740),(83,1139543211976663092),(84,10470203445),(85,9445872500154502996125),(89,8560302679977648242821),(95,1040453574142976132),(98,557138004968402315688916795444),(99,117658348609669),(101,21460573363691889757585447),(103,9408623198495705374772),(104,9224385467181551575197),(106,77380587521269540593410208),(107,77379554481081215698051217),(108,995397782834741403),(110,465521675725584822268471689356),(113,2072790),(116,326707630253518710233325391745822972084357),(122,1148557009375273012),(123,31133160660864922755940356),(124,139103053660317),(125,1139534414273323063),(126,631425893449107672498221686966),(127,557121078272726585324201902213),(133,139104932864184),(134,4503162921708420250694875018789000),(136,314474553190431068533920555061),(148,1013428127551529107),(152,9335065925025597415477),(158,95119098552372),(159,1139534413735862327),(161,6936804526965497307188),(162,11342749748),(164,95118829854772),(165,11611185204),(167,11074052148),(168,774711505958502453),(170,2576175535806817837663254319800352),(172,7708078290576763779688409084633108),(174,1416267480898560146354632967436311574815678484),(175,8620969961438410985317472563249199),(177,140204444549216),(181,9445746396616157536401),(183,9445746390018483814557),(184,314474553079813667132507897902),(185,136904768413748),(192,287221736446438968159098896404),(194,97021610195334457633349697),(195,9445746393866707673247),(196,9372026980363044241609),(202,140204712665140),(203,8377402724799867251619418779992086),(206,2031816),(209,96725429056282854917668884),(212,940927521831035346569444827156),(213,911220587149068666456068571181),(215,12819341489),(217,309520675531348156986387849238),(218,604183051597523993776805355668),(219,8560226109437932355718),(221,1013416031312355440),(222,1099002567047127213),(224,8781690628810659520681),(225,140202431144086),(226,14020088509751603241019),(227,933445177628180501811991920693),(228,4612235524106072006685),(229,1753209),(230,1387141674136010772),(231,2031830),(232,14020088513051010891868),(235,136904298537032),(240,1148554810553540792),(241,2535581002713029497046704324870164),(242,131402243891334),(243,8560302678328783478967),(246,1441187618040832017),(256,1040456323392266441),(257,139104932921569),(258,132503634845841),(259,106115355779241),(262,3732416506929978754610264835981447),(269,119860794851527),(274,12282388532),(275,12550823988),(276,12013690932),(277,1085468127524143273),(279,1013398430401413141),(280,314470926191642825358326612016),(281,77380661398322226495414472),(284,2393604140929220610521119093997616),(285,5192928284126414261219557172297884),(286,122060220391571),(287,614092011044941602134019964980),(288,9002857885867223064628),(289,9002857885867223187508),(290,9002839868169239298100),(291,9002857882567748780084),(292,828757449729155124),(294,1396149973036613654),(298,93696104915636158239940630),(299,11363757335096324431892),(300,136901614182452),(303,314471831225602389870454767636),(308,4685900878472496381983),(310,126458199482470),(311,101717107875892),(312,136901614297140),(316,101709120962600),(317,136902151184436),(318,9002812838873819226164),(320,864792845495894069),(321,1116994424628641845),(323,1116998273120665653),(324,314473343821745462803484106781),(325,130870721258093759498174490),(326,1753185),(327,126458199482487),(328,8892375591354986078377),(329,68009641311112967805321352),(331,539806844529100977525486698641),(332,1121520010730078280),(333,1153061707239088283),(339,14020088509750529450013),(345,1148550411231813822),(346,1835129),(348,14020088508101261893661),(349,106115557081140),(350,106115557081245),(351,89464680079549716725309476),(352,9002853371271070253108),(353,106115691372596),(354,139100905914525),(355,106115557072948),(356,7261652348468857451956025294110743),(357,477897147109524877472645136524),(358,77380550627777544346738844),(360,103915459944500),(361,139100905906228),(362,139100905775156),(363,33550864658584844682444804),(364,7084410015748688412725),(365,72544367756486159990448306),(366,1135012671898640540),(367,77380144830927622167339181),(368,255035295425001063863829135382),(370,19647369106213182938324996),(372,136904298733608),(375,11437445232199360462895),(380,767589927672524290240012599351),(382,1711436586065240093),(384,140200686117036),(391,140200551743647),(395,1148555357825917087),(397,76775792385399869672685620),(399,762608242948684792899551109140),(401,69517920663847979962523701),(404,1753212),(407,9445881520549575532763),(412,77380587498742195131195553),(413,633902378175100719845426782409),(414,1013428127484444822),(415,314474553374993101358751350844),(416,4828271968034840138655406103490564289481474069),(417,70125999540867744992256132),(422,8301958181607116439685),(425,136904298733751),(428,111225344864159682556985361),(431,140204444295361),(434,100617327526020),(436,1711436585126035516),(437,8560329705973458854023),(438,9408884439713444389047),(439,999917328669073543),(440,8523364137141049639047),(441,11806767449630455439392),(442,71946858836378164442870056519190618133),(443,1121520016971981000),(445,1148550412037243073),(446,517271738188302789741651394805917950050396),(447,1062960026334036105),(448,59487456038678643604649163526769541223),(449,106115288719412),(454,4686022490505305563183),(455,68010010358585532997468212),(456,8892402627247341117606),(457,314471831225579870771396976660),(460,933444573054567718107344601165),(465,9408924972110761762992),(466,1153045214564819104),(467,13909417049207180025878),(469,9187564039927376830671),(472,1139543211977195725),(473,14093884491595690663998),(475,13577312602189103489072),(476,122060220588179),(477,208915598770267),(479,1153061706769506511),(482,118211594543254),(483,557135888794662531743066685492),(486,9445881516149850865823),(487,15385147558008749203476),(493,633901773675279406684966453404),(494,2576145827361938025331563516379153),(496,9445881507353758081184),(497,5132046388157991812474359244103732),(498,38388006922689403123310640),(504,61964864567030738534408327),(511,1121500773102043188),(515,1148544363515273416),(516,138004548583588),(517,855785096552300596),(522,2007092),(523,77380144799410672321093833),(532,16712114228),(538,8892375591354986168456),(540,1878069770399211546),(541,16980549684),(542,9445881507353758130336),(543,1080969473349263401),(544,13208422760010325221414),(545,1148554809278128180),(546,9334881264244320534580),(547,9002857885867558862900),(548,2576153250165031468994611160416276),(550,1121499673590530100),(563,9335151509363181977757),(567,9445872489157440684189),(568,73751264222557657822822452),(572,4464580473187998277652),(574,106389051208812818512216095),(576,38386900045993434027507756),(577,933445177628180507861923258416),(583,76171182086297448017633413),(588,68009604521225754697244822),(595,77076954032733892203765910),(596,1144037465621373086),(601,103915527053364),(605,9408884439714182652111),(606,1148557008301646014),(610,77380661380305079072579744),(614,27381252195),(616,77077544409622790848970919),(620,129757942939812),(623,14093884498193834369086),(625,113945095885355379990126633),(630,77078208514932941027475639),(631,1711436586065338397),(632,1121496923536261172),(633,846777894210412596),(634,9002839868169843277876),(635,139100905914420),(636,77380661434328480975609908),(637,309519165960660268822827368477),(638,140203907670151),(650,37783433282871452972195881),(652,828762948495392820),(654,828760197904244788),(655,968361341596360756),(657,7932969250889076342836),(658,9408979020803646873652),(674,4132561606655657492524),(675,4575283464424686731308),(677,1099010815397830857),(690,3992252638021494115669297917526191455655329798),(693,1035927981531652233),(695,968380035038961716),(697,4686035980413466705949),(698,1121500773101920308),(699,633902378027427679816402960585),(701,61147003104702867231287880841762832428),(704,9408807852679107960884),(705,828762948361232436),(706,9372026984761090752713),(708,828760198508224564),(718,21103786600415720133422095515993243679),(719,1139547610023682263),(720,136904298733620),(721,828762947757178932),(722,1015895),(723,1000293939306747561356342763552),(726,864795044049289269),(728,968374535534575763),(729,552159645380695914853813379110),(736,2535588430353375912314643209756692),(737,855784545856962612),(739,76473819184913245789143092),(748,9335178533710127669300),(757,106115287662644),(759,9408924967160810750004),(760,10469416981),(774,81922609283100),(778,4949383369999090259622760438464564),(781,4612240023311276949550),(783,14093884494344268242975),(785,9408979012007419896009),(788,140204578291884),(789,103366375317556),(790,77076068480920418014887988),(794,9002857885865813893172),(796,122060220711091),(797,9445881522747591614516),(798,123709756727431),(799,6267579042081445970151137222295605),(801,11843381719552337100862),(804,1153060608667254972),(806,9002857882567747993621),(811,7748194942240954539450896461865004),(812,1720444884026638398),(813,38387453479834795660148768),(814,1044959371853865012),(815,9334881264242776244252),(817,8302025743298309906577),(818,1153061708313092311),(819,77380587593335930254500013),(824,55314850262481736611979316),(826,86321663098932),(827,16711688304),(840,7121267469051774681140),(845,4132561614353581309996),(846,139653412757623),(847,218254266122244),(848,1121526065158439108),(849,213858904293420),(850,2535600817613557656701536076996628),(851,3318039),(852,9445818460806795747517),(853,828762947891413044),(854,1130504672546816052),(855,950360687451996212),(856,124825944802264998271008838),(857,11363716799950899027997),(858,218256615055366),(859,3320765255823988736044),(860,5172640919135090053105432059650231),(861,3318043),(862,2576165636820861038088427181686846),(863,3547421),(864,229256563433501),(865,3318049),(867,9408965508355497320620),(868,1387144422915194909),(869,14362935417),(871,3449129),(872,8620628266413514715358334032470057),(873,3547433),(874,222657145061452),(875,217707194990636),(876,1787970838340345860),(877,222105241501740),(878,224854020571180),(879,140203907670182),(881,72845455256526777952116878),(882,3121461),(883,15790975927630359339028),(884,3547445),(885,72846082635001760146702469),(889,3547447),(890,3318085),(891,299617157098853693286259228704),(897,3547457),(898,3318087),(899,314473344264642967556124311583),(900,9445872508951267483836),(901,6247269378149671555080555692457990),(903,3514697),(904,8892344071655152689311),(905,9445881522748867199196),(906,217709342736460),(907,1085491218744410245),(908,4611978781543446609949),(909,3416405),(910,3514709),(911,140202833862860),(912,7647102322954005687761189808300073),(914,3514721),(915,139103321989174),(917,9408668240540568223894),(918,314474553079777614143414337567),(920,314473646274736963220765335593),(921,314470019275912664308439752745),(924,299617157098853693286393544736),(925,11437445230550093045801),(926,1148557009912299708),(927,4575283472122610548780),(928,4686035998006323879967),(929,1035941177416278183),(930,2920966600082828714277247717212189),(932,2576175539736601708340871393149008),(933,1085487370454204552),(934,3481969),(935,314473344264642967556929617951),(937,124826092412252981700476978),(938,299616552525263421529078882321),(939,9445818456959444811983),(942,314470925970277376929588224038),(943,1148550411634270377),(947,314470925933356883127793164305),(948,328066765209693651387457608235826188615712),(950,59485447827562119218148078881163542566),(951,31131979875570177766735876),(952,124826276857169123924820030),(954,93696104744499372399837215),(956,567521729212481564),(957,309520675531379683284700413984),(961,633901168695811224612172939479),(964,9002857882566674915380),(965,1080943079768596521),(969,9408979018055069393053),(981,76473450484242045186842676),(988,1080990367829262441),(991,1148557008704381135),(992,9445881507353288368288),(1003,14093884498194169970750),(1018,9298194926832661831741),(1019,7261652348470038079608838326902822),(1022,623994323650948699109195063429),(1024,14093884498194169839678),(1025,314474552489432272435614580767),(1026,3383607),(1027,14093884498192760234015),(1028,3416445),(1029,1153061708313116883),(1030,1153060609606951132),(1032,11437512784544503603222),(1033,1148557009912430812),(1034,3383679),(1035,38388006990259340922232861),(1036,1013428127551529110),(1038,1153045214564450385),(1039,3121473),(1042,139104932995304),(1043,140204713124072),(1044,111225640025578959729721392),(1046,9408668240540568117398),(1047,15637348424),(1048,101709120978984),(1049,85766269542453),(1050,1040449724912951465),(1051,127008023060646),(1052,8338387735762541396008),(1053,314471831225602389870454898708),(1054,101712879157288),(1056,1013428127752511638),(1057,9445881522748867313852),(1058,999917328266420359),(1059,1148536115969646727),(1060,34156250045217882449068076),(1061,9408852905719019782279),(1062,314474553079777614144354091056),(1064,12544330956260445290516),(1065,2629943),(1066,945851176566060885467527635054),(1067,1085494518890553545),(1068,7932928714643804070023),(1071,968384434159108228),(1073,17114800369),(1074,37783101318059662709833774),(1075,1144045712428294318),(1076,3416373),(1078,968389382095757447),(1082,140200551833772),(1083,1724914395571945504),(1084,16912228445),(1085,59487313999912299240833095701996822626),(1086,3449209),(1087,299616552193046382318341840913),(1088,1837530776884428881),(1090,3383655),(1091,11806425149670160670752),(1092,9335137999664684212432),(1093,8191322743814277611670),(1094,1139534415481462938),(1096,69520245219352135872135336),(1099,112163609419925),(1101,309521886338902304169849552916),(1105,1638497),(1106,76171329727821077353734340),(1107,1099005867595538637),(1108,1121500770886664244),(1110,16711614633),(1113,314474553190408538990575878175),(1115,77380144830938617283477677),(1116,86867928686625),(1117,109960826789897),(1118,1139531116677685405),(1123,11363716799950899028004),(1126,1148550411634614491),(1127,8892402629996791275696),(1128,62871706505693199774892168),(1129,11437553318590417379366),(1133,8560226109437798129797),(1135,14020097521899533074524),(1136,77380661380305078736838828),(1137,14020097521899197399100),(1139,17181909224),(1140,62870636653085369849487502),(1142,287221736446443471758726266900),(1143,9445818464106941382829),(1144,309521886338974364513270726688),(1146,14093884494345342033979),(1147,549700692219197856098387468438),(1148,11437535333328965910550),(1149,38387564200847577683779625),(1152,7261870196599025378302320429162534),(1154,37783212016539602115731488),(1156,71333560125763489279221905),(1159,9445872504003532390573),(1160,77078282337941882249027756),(1162,11806479192865823432752),(1163,77380661434356521609183406),(1164,8302034753246343700625),(1165,14020088513050473570349),(1166,113260906021007),(1167,11806353092076122742801),(1170,8302025743298779676831),(1171,8302025743298712887456),(1172,15975348768584749072420),(1174,1121520015763841207),(1176,14093884496544566927454),(1177,8301940165559205372040),(1178,2576175540341064627155384631164976),(1179,3137895),(1181,1144019871287582878),(1184,1040455223410835663),(1185,123709756727494),(1186,118210789040275),(1187,118209782145156),(1188,9408965501208202059959),(1189,1842007985816510510),(1194,1441256894924070972),(1198,69521019982603231002017926),(1199,100615985488004),(1200,72846082454832482526281868),(1203,1121524413742579784),(1204,9445746393866908729503),(1205,9445818456958974943392),(1206,9445746390018416697501),(1207,9445746396066401747101),(1209,8523251547150365376687),(1210,9445818464106471563440),(1213,1035937873579024425),(1214,105014636109975),(1215,1153060609002856636),(1217,2576175540341064600133237111128112),(1218,9445872500153832145056),(1219,1148541614467629206),(1221,61147003104704681136526135748672733228),(1222,136905372737720),(1223,67103315912816914783772817),(1224,1139543211977023664),(1228,2576145825245948775514051426197536),(1231,1148541614467727510),(1232,63477898356985088577031112086896042078),(1233,111225861386506744732450857),(1235,9335151500565008048237),(1236,131951059410985),(1237,6494006103054195196039),(1238,10470203527),(1240,11806425149670295044137),(1242,139101174472878),(1244,132506655056079),(1245,9297978754048064987190),(1246,9445881516150320775340),(1248,7748766872050815134043690043424806),(1250,14093884496544566927422),(1251,14093884496545103724606),(1252,140204444491977),(1253,108202698242201285109932073),(1255,1148557009375387855),(1257,314474553079777614144354091049),(1258,14020088509750529458235),(1261,1148557008301383839),(1262,1148557009375445182),(1264,93695551342177160307925014),(1265,14020088509750529499195),(1266,11437841578103627202598),(1267,77077913376038260135559344),(1270,9408924972110828986569),(1272,77077913371529712034717864),(1274,7932955736241568268447),(1275,118207567093831),(1276,118203875909655),(1278,1148557009375469775),(1281,67102135271650004401569934),(1283,257511175503540295367743766536),(1284,1148548762098712766),(1285,1080990367828746281),(1287,1148550411030372524),(1289,14093884498193834369118),(1291,8560329699926614810760),(1292,314474553190408538990576066592),(1293,108206203191135883687157858),(1295,1824027674583752780),(1296,38387195225417763256680495),(1300,981902929958609095),(1301,287221736446443472858439221268),(1304,1044947826981871749),(1305,8560221605838304977032),(1307,1044949476249747589),(1308,1080995317645164735),(1309,77078356133924276428005582),(1310,1396198901773951014),(1313,999917328266616967),(1314,118211661054084),(1316,72845455265533977341075596),(1317,38387564200849226951163935),(1320,7674638256168252850309),(1321,139104396042404),(1326,1076486768202145926),(1327,981886983952621719),(1328,76473782561672966145056988),(1329,15680241429891131244592),(1330,1153054009516957872),(1331,4686036011203080994878),(1332,139104932602040),(1333,16711753912),(1334,14093884491596093440062),(1335,115457101755155197662339103),(1338,52896666541324006669254792),(1340,11806425149670295044141),(1342,77380661294714143680905388),(1344,1035925232349929606),(1345,77380144848956865694474416),(1348,9187491980684071280797),(1349,11437661439067005837365),(1350,9445818456959444811977),(1351,1638521),(1354,9445881521099398504670),(1357,557140121105158536195325821085),(1359,11806479219254303899693),(1360,4686036011203483729982),(1364,11806208975237504294929),(1365,140204444623080),(1366,14093884498192558989367),(1368,115759001155155279460712518),(1369,257511175503508768520681955336),(1371,1148554810553598177),(1372,9445881507352818213009),(1374,11806353092075787255839),(1376,8191322758108935348359),(1377,1121530463808979169),(1378,1139543212446990500),(1379,9408960997608909955229),(1380,77380661420845722727334094),(1382,138003609215111),(1383,1013428127148531847),(1385,8302034745000006516893),(1386,1148557009174143191),(1387,9445881507354093740240),(1390,1819489987679658030),(1391,9408852908469007302810),(1393,8302034746649542385821),(1396,16712081633),(1399,111225344864159681416273961),(1401,8301958157414907936913),(1402,77380661380308926490812592),(1404,1035942826683719814),(1405,8892375602350102446216),(1406,1148557009375469774),(1408,2535600817613557656686691864543261),(1410,11806479192865823432736),(1411,2576145827361938025335411807076393),(1412,224306882388046),(1414,1819524072808636460),(1415,981889732597473426),(1416,123709689569481),(1417,77380587633871626241040558),(1419,9445872506202622533789),(1420,15385147558008279416877),(1421,5172633491494854327299237135769750),(1422,2535600817613557656686692804059165),(1424,11806208975238309601309),(1427,130857387614409),(1431,11342110772),(1432,314470925933343350887830331423),(1433,14094316844858177626215),(1435,13872514559911377379369),(1437,16711606441),(1440,11806488200064943783967),(1441,42540184510202357164846572338834284689),(1442,11806479219254303629329),(1443,1148538315932745878),(1445,9408852905719624155286),(1446,77380144799411770892746909),(1450,1040455223410417811),(1451,1040455223679312073),(1453,68010268423848631332905102),(1454,1013429776953213073),(1455,123709689569425),(1456,569519520464782982939780833430),(1458,2031713),(1459,139104932995273),(1460,1044949476249510021),(1461,139104932921456),(1462,106115691372716),(1463,62871706577752443885592718),(1464,11363487112520941248532),(1465,217711691669582),(1466,1035923583082487951),(1467,9445881521099398504638),(1468,269898132273188613892830797868),(1469,108202919607636518030991401),(1470,15503646772),(1471,1099010816069132484),(1472,111225344855152482161532969),(1474,106113677393950),(1475,9445881515601102069975),(1476,69288544868719092955821303787010801670),(1477,132504305901737),(1479,131952670613609),(1480,14020088505352482988085),(1484,132503634845865),(1486,105015642783903),(1487,4686036011203685048382),(1492,76775645027646455489609894),(1493,1153060607593136285),(1495,2031703),(1497,3023169),(1500,123709890871453),(1504,633902378027517761154866208951),(1505,132504910110884),(1506,940927521757234856727415267378),(1508,7342632904285098229892),(1509,4612104896077579534380),(1510,10470006877),(1511,11806425167262682431505),(1512,115457101755155197461012511),(1513,139103322218702),(1515,124826276857169123925016614),(1516,77380587606848379209236637),(1518,1153060609606656157),(1523,1139523419156750481),(1524,14020088513050675208252),(1526,17181909193),(1528,140204713058529),(1530,1835095),(1531,124826276857168573564903465),(1532,139104932864201),(1534,1130507972356915350),(1535,111225344864159680141066285),(1536,120410952949910),(1537,85768417058849),(1539,93998668456996079970009126),(1540,126451958226985),(1541,126455112474729),(1543,11363716799951167463444),(1544,314471832996512338944708681748),(1551,140754200043703),(1553,11806488200064071442464),(1555,614092012816045223586584395940),(1556,14093884491596093415511),(1557,131956831363177),(1558,14093884491596093481054),(1560,1148541614467727558),(1561,1148555908790018246),(1562,9408852905718818807991),(1565,16980582641),(1566,134705074331846),(1567,1121530462734917815),(1568,2393604140929220606014768808468521),(1569,1010265461698397453190494371872),(1575,1153060607929049303),(1577,309519165960660268824102510624),(1578,11806208974137992667153),(1579,96718677764131257546350633),(1580,131406069620886),(1581,6936696433976968110220),(1583,123709756727446),(1584,9187564039927511089359),(1585,8043748805519661932694),(1586,968361341193601156),(1587,77078208559972786263220425),(1588,136904298799297),(1590,8191322758108935544991),(1591,4686036011203080978492),(1593,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613472,get4 s2613472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc129cae90f45 0x1a3419c810a827f 0x61c1ca433188d2 0x1aca0c3c68d0b3e) (w 0x1cec3c686ed10d2 0x261417d829f059e 0xe543c787a70662 0x179451d879f107a)) (q (w 0x24085859f030e 0x4c4346831d0f46 0x38c07d8a8f027e 0x4c42d0819c8263) (w 0x36c5ad40fb81f6 0x21c032800b0072 0x13602686da80cb 0x5610e85df0029))) (q (q (w 0x191a06dc56107b9 0x4c631089170b5a 0x1e843d282ad110d 0xdfc4a2413f8f2e) (w 0x8943168262830f 0xcc65be8c2a859f 0x9aa19ccb7d0f3d 0xd5e061816d0622)) (q (w 0x10409a860d048d 0x12540a9810f02fa 0x1e3c06089f5024a 0x1e3411282e305e6) (w 0x268c4d389c486c7 0x7dc1b18b7d0f3e 0x1634198843b0f2e 0xb563c6846d05aa)))) (q (q (q (w 0x1e5c3b281f71251 0x10b43ce80210c0e 0x1aac0a985dd0bea 0x141421d8447026a) (w 0x205422089c486c7 0x318a1bfc561110a 0x3ac01183ad14be 0x17342e781b501de)) (q (w 0x119c324864b066e 0x2d92011c5570bda 0x843ce80eb8d0e 0x1bc4a383c4836b) (w 0x16ac3d043378b9e 0x1e7c1e083cb0ece 0x2f2406183710842 0x5040a68791001a))) (q (q (w 0xccc19a8787037e 0x16c419b82cb0256 0x843ce847f05c6 0x3e43c783070f4e) (w 0xc1417f80e30046 0x6d432285d10b9e 0x26d42f68b6d0aae 0x297c1e2412b8606)) (q (w 0x6d432285cf0256 0xbfc233802301f2 0x17b41828303136a 0x8e0718b6d0aae) (w 0x16c40a68acd0019 0xea406c84a909ba 0x191432483db0b9a 0x38c2ab85ed0042))))) (q (q (q (q (w 0x2db417f802301d6 0x843ce8303136a 0xad2011c305060e 0x225c0de40d98042) (w 0x1e8c13a8a6b068a 0x2eac23780e501b2 0x26d417f81b5162e 0x2db42ab85ed0606)) (q (w 0xb0c01180a90046 0x2a659b87908047 0x1e8c13a8a6b1145 0xeb419e40d9885a) (w 0x6fc0f384d9128e 0x81c0a08533091e 0x251c2ac833c81d7 0x14cc24780eb03ce))) (q (q (w 0x21f415e80a904e6 0x200440b877f0f1a 0x1e8449687a30be6 0x2c9c3cf40eb8f4a) (w 0x2a207cc55f0ac2 0x19543bf887d0ffa 0xee4521800d01f2 0x185c3d080eb08ea)) (q (w 0x24b43d185f30f4a 0x2a42c681ba8153 0x2a3c49687a30396 0x8c16180d90f3a) (w 0xbfc5b683070f4e 0x1e8a011c2e30606 0x3643ce802306a6 0x2a610289088047)))) (q (q (q (w 0x1e6a06cca9b083d 0x10b4213879d10ae 0x60c63940eb951e 0xa4401e8afb001a) (w 0xd0c62f834b1786 0x302c1fb8b69128e 0x10bc303879909fe 0x109c3cd85f30bb6)) (q (w 0x1e3c5548786807b 0x2da4060805d0f22 0x290c00686eb0e2e 0x14ac0f383f70772) (w 0x20544e38475151e 0xf43b287590e06 0x3ac30b84270f36 0xb8c15a803d8f42))) (q (q (w 0x2e3a075c0230f2e 0xce2029cc2b00a6 0x2a843038561038e 0x17cc075858d00a6) (w 0x1e5c2ed82e30c9e 0x13443ce40538046 0x2a3c2168835106e 0x14c3d384270f36)) (q (w 0x1e64249891881d7 0xed41e9879d1772 0x1e1c36e86b71102 0x165c2ca81fb03de) (w 0x18ac3c840f99092 0x2e445c0829f0257 0x3e422f839706d2 0x14f20c1c1c50776)))))) (q (q (q (q (q (w 0x9743ce86751096 0x22e412384d904de 0x10540a585830966 0x181448a832b044a) (w 0x181c3b287030b1a 0x1e6c3cb85db0bea 0x21d4075879f084e 0x14c3d383150626)) (q (w 0x6720dac2e30046 0x1e440a084d90a66 0x60c29f81b503ee 0x1d6c4048605068e) (w 0x17d430387610e9a 0x109c3cd87970bb6 0x21d40d080eb0f3e 0x60e01180530f4e))) (q (q (w 0x13920dac61917d1 0x16e422086b5006a 0x278c31b83cf0dae 0x2a3a01ac2ad1012) (w 0xd422781bd9232 0x22e43c3879d0926 0x1ce40fd81ef0b1e 0x1c0c3ad82ad122a)) (q (w 0x181c3ac88850eca 0x103a01ac5db0bea 0xa8c31888490802 0x26c3c889b115de) (w 0x160c259824704de 0xd411284150296 0x1c6c3b287030342 0x181c3b0874d0eb6)))) (q (q (q (w 0xd62a085db0bea 0x1e7433a884b0339 0x12cc45c824704ba 0x89420a814b0b06) (w 0xd42c989150656 0x181c3b287030c0a 0x1e6c3cb85db0bea 0x21d4075879f084e)) (q (w 0x14c3d383150626 0xd60c182e30046 0x10540a5864d10a1 0x2e442dd829f044a) (w 0x3e422f81d106d2 0x60c01a81c50776 0x1d343ad88090e36 0x176c2fa86070ec2))) (q (q (w 0x1e7c213879b0f2e 0x1e9c43a81a101d6 0x1e3201ac02300a6 0x1e7c2fa8035163a) (w 0x1e5c2ed82e301d6 0x1e9c18a878f0046 0x109c41c403580a6 0x1404615850d099e)) (q (w 0x92c2c680350a1e 0x1e644f681ca806b 0x133c3af87910a26 0x3e60c3800c81d7) (w 0x60e1a788590326 0x96c0c8805901f1 0x1e640e5834f0306 0x2e640a08b8b0a9a))))) (q (q (q (q (w 0x1e7c60585070456 0xc3418984ff01d6 0x1e8402987a710ea 0x176c58e40eb806a) (w 0x2aa4054878681f3 0x52c259862b0f22 0x19f45a140a98a9a 0x7a43ce878707fa)) (q (w 0xc9408988b9022e 0x153405482ad0e72 0x176c30387650e06 0x2a63c780f90f1a) (w 0x131424b844f06f9 0x22401b807f03ca 0xff433e806b11d2 0x45c0f4879d0f0e))) (q (q (w 0x1ce419281131172 0x1d6c40487650e06 0x3e43c685db0c0e 0xc3405440378f1e) (w 0x1e84075879f0bea 0xc541898875006a 0x1e5c17180530f4e 0x2265be807f8046)) (q (w 0x19841ca83ef11dd 0x27c41b6897d168e 0x14840e0839106ce 0x2aca054c57110ea) (w 0x54c0b4879100a2 0x279a028c1170dbe 0x1e1c10283fd0a2e 0x1e64218879d00a2)))) (q (q (q (w 0xdc2fb879b0152 0x3ac03f8089055a 0x21d43c780350f42 0x1e9c18a8313061a) (w 0x8c3cb82e300a6 0x15943b7802e806b 0x16fc10f82210272 0x142c11a81cd0b6e)) (q (w 0x974405841a805f 0x19e400484ed0926 0x97462c8a38806f 0xde00484ed006e) (w 0x1e843c389a906b1 0x115c22c87b080a3 0x1fe21387c880a7 0x1e42044c3671861))) (q (q (w 0x27c2e040a9828a 0x50617d8a6681d7 0xa720a2c1930f21 0x17441214183844e) (w 0x22b43c841878b8a 0x284c49b8b7a8327 0xbf20d0c5610a0a 0x14c43c841bf8c2e)) (q (w 0x71610089ec8383 0xcb417381f10db9 0x71e611894b064e 0x1d220e8c39b0a8d) (w 0x12ca0f8c54108b6 0x9bc112826302ca 0x19c00e8a748403 0x13c427a800d019e))))))) (q (q (q (q (q (q (w 0xffc131860d016e 0x89421482710aea 0x16240064207862a 0x89441680bd016e) (w 0x66403a8176844f 0xc54252898f021e 0xc54112826b0396 0x3040e5422b8f46)) (q (w 0x1e8c113826f0456 0x22e43c38c03040e 0x81e089811d023e 0x1e8a0f0c27103c1) (w 0x2242113c4270886 0x8ae112824105ba 0x1e7406082270f35 0x2d841354227840e))) (q (q (w 0x126c18a82270b86 0x81c3ce8113044a 0xa4c5ae83c6844f 0x5fc09a804b047e) (w 0x19f43d081f702fa 0x1b1c33585c50c4e 0x12e0a98791063a 0x125c1ca83f516dd)) (q (w 0x1d94369804b091a 0x17d42ed8c0b0c0e 0x1e8c0cc81df03ba 0x9ac4548a8102ee) (w 0x12e3cf82250496 0x5dc3d1827104cd 0x18340258313006a 0x832025c78d044a)))) (q (q (q (w 0x1e8c2268271035a 0x21d401a82d100d6 0x112c336417f844a 0x161c1ca871f01da) (w 0x8441f483f51772 0xec03589ab0106 0x23441ca40ed8082 0x21a0d6c2b307fa)) (q (w 0x6b410c829316ba 0x18a40cf818301a6 0x1040b684b301da 0x12c0bf826b0076) (w 0xee3c6831d044a 0x9c42ba858310e9 0x30c3cd84270f46 0x45c3c3803b0f1a))) (q (q (w 0x1e3c08a864f0ef2 0x44c103879d044e 0x1ac62d80dc8097 0x1b1a035c19b05a2) (w 0xfd41ca8627091a 0x20404181d907d2 0x34c1fe821881a7 0x2eba040c0810106)) (q (w 0x34e05d879b03c2 0x1e6c0698429175d 0x19c069c00d0176 0x34c3ce40818102) (w 0x25842ae8c2681a7 0x105431782470966 0x17400e801f09e2 0x204069806700e2))))) (q (q (q (q (w 0x7e035879d044a 0x189c314807b0729 0x1c424986c700f7 0x1c7c3634071818e) (w 0x340498af300f6 0x1ac00f81e500e2 0x44c01d804b0c1a 0x193c3bc879d063a)) (q (w 0x1e1c08a878d040e 0x7e113878f022e 0x67c00680930305 0x5940358143030e) (w 0x18b4167840b0402 0xee137878d0c1a 0x21d4104813d0ce1 0xec0b3805504c6))) (q (q (w 0x45c3c3801f04de 0x894113878f022a 0x1dc5ba401f8226 0x12e08a878e8077) (w 0x22e43ce40558f1a 0x1c6601879c80d7 0xc6a00fcb7d003d 0x1474006407b8852)) (q (w 0x102c05d80c30103 0x89422287a5006a 0x1e82049c4270f36 0x1e942e385d906c6) (w 0x1e4401a893b0966 0x21643cf840b0a32 0x24c30683710186 0x3c403584270f36)))) (q (q (q (w 0x37c00f831d044a 0x160c5ce40938f1e 0x13cc07f80e68177 0x2ec20540c780ce) (w 0x24e04981cb0182 0xffa069c11f0f39 0x1ac04987a30176 0x7453a82628177)) (q (w 0x9140338b9d0966 0x3421484f50486 0x37c11287a30c1a 0x1e1c05d80bd016e) (w 0x24c089806b01a6 0xfe45dc80e88177 0x29444b083e907ea 0x257c03b80a500ce))) (q (q (w 0x894188826303a6 0x257c05280c681bb 0x24ca063c0dd0966 0x1094308879909a6) (w 0x183406180390f36 0x113412186351792 0x89406f87a30852 0x37604980bb0966)) (q (w 0xa7c4e9898d0f41 0x183432f82430f4a 0x1e7c21480df044a 0x39e3c882f30012) (w 0x1e843dc8561160d 0x1e9c1e883fd07f2 0x21a074c7910f3e 0x1e6c24380e903aa)))))) (q (q (q (q (q (w 0xfc01c857501ba 0x2407380070186 0x1e3c3d382f30f46 0x7c04980bb018e) (w 0x24c3d18b3b0226 0x2dc3068080800f 0x1e1c08b878f017a 0x1e00380df044a)) (q (w 0x7dc1bf86cd02f9 0x4d44c687a10a0a 0x12cc0b3844d0f22 0x1464171860d02a6) (w 0xffc03d879f04ce 0x8943d187a70012 0x2ec04980df003e 0x10ec27a4007800e))) (q (q (w 0x89401a87a5135a 0xfe0038055173a 0xfc3d189ad00f5 0x1c02a80bd003e) (w 0x1c02a80bd0816 0x13dc0a58446807f 0x2e7401a87a50876 0x72c06085190816)) (q (w 0x257203dc00700aa 0x2406088411676 0x146459781768103 0x21e004822504ce) (w 0x24e3cd842503ad 0x40c034801b0219 0x2e7430a81050202 0x24c071822b05ba)))) (q (q (q (w 0x21c05b800d0482 0x46c3c380810f36 0x44c18e82250f1a 0x2401f807100aa) (w 0x1c03d87a30852 0x9ac01d810e800f 0x2c041403b8182 0x19408481b1161e)) (q (w 0xfa424a80791032 0xee5be803a8017 0x12541378113044a 0x1c13887a30396) (w 0x1e3408d878700e2 0x118c0058394807f 0x198c547400b88d2 0xfc5ce830b0016))) (q (q (w 0x1e1c060826f0226 0x1c40e5878d0236 0x2e00382710f46 0x2c3d280350075) (w 0x1e3424a811b0f0e 0x89403887a30396 0x1c138826f0226 0x11ac24c8c6c8017)) (q (w 0x1bc12380ef0b92 0x3425988f70292 0x43c02081dd0c1a 0x9ac28f80df092a) (w 0xad401dc0c1044a 0x1e8c0e58113006a 0xfe005800704e2 0x9c4020c2b50f45))))) (q (q (q (q (w 0x15443d54065800e 0x1d3416a406988da 0x1d643b086d3102a 0x2e3c3d086070eca) (w 0x19401d8b9d00d2 0x17cc01f87a50bba 0xc743d187a70396 0x1e44138801f0226)) (q (w 0x2c06f800704de 0xee089881c8017 0x1e8c1378b7d1815 0x1e9201fc00704e2) (w 0xbcc2c680a7007a 0x9c43d1878f0f4e 0x1ac02a801f000e 0xb543d2403d8016))) (q (q (w 0x1e7c01e87a109be 0x12c137879116fa 0x1d94369878f05e6 0x1d843a68759102a) (w 0xc740e585dd0c0e 0x1e9c2f9803f00d6 0x9c400587a3003e 0x6e42234007800e)) (q (w 0x12f443a84f91086 0xd72005c43b0ce6 0x14ac444401f87aa 0x1a24384403d87ee) (w 0x12742508394807f 0x1a60f7898a80cb 0x1e42037c67d15ad 0x19e4197407b8a72)))) (q (q (q (w 0x21e251836e8103 0x13b2049c0d30f0d 0x17e440840a78012 0x2ee09183f0816f) (w 0xc2012c4a10049 0x17840da40318bce 0x31e0048ac8817b 0x2382069c2250d21)) (q (w 0x179435940dd8cfa 0x3a61a7874a81cf 0xcfa076c6730c75 0x4b404240ef8be6) (w 0x3fe08a8288810b 0xf8a080c56902e1 0x17cc35e41038c82 0x4260d38b78820b))) (q (q (w 0x3aa086c60302bd 0x178c0ac40eb856e 0x47e2f98768822b 0x1e420a1c5370f21) (w 0x4f43c841498416 0x52e0fe8790827b 0x1e420acc2130f21 0x14b43c8415f8a76)) (q (w 0x5c6299879082db 0x1e420bec5270f21 0x9fc3c8417f84ee 0x61e13987908307) (w 0x1e420cdc2150f21 0x1843c841a783fe 0x16e02d879080c3 0x1e4202cc0590f21)))))))) (q (q (q (q (q (q (q (w 0x5943c841ad84de 0x5a60b4879082cb 0x1e420a3c1470f21 0x62c3c8405f80be) (w 0x59e0b387908317 0x1e420d8c2590f21 0x6343c8418f831e 0x6460c88790831b)) (q (w 0x5da0bac17b02e9 0x5ec0a8417782f6 0x6d60bd821682a3 0xa1a0dcc17b0509) (w 0x5ec14141d382f6 0x5ee0bd828083ab 0x5d20aec50502b9 0xc5c067417583b6))) (q (q (w 0x33e05282490d5a 0x67a0ebc0090f3d 0x4ea0edc149034e 0x1a8c05a86c50006) (w 0x2b7415082a90d4e 0x9440b08235046e 0x874301824f000a 0xe2f286e90de6)) (q (w 0x1b5c09a86b5046d 0xa840a981610322 0xbbc3ba81e903e6 0x1bcc3748abd064e) (w 0x180c08c85e50e06 0x11f205ac2eb043a 0xd3c015413b87aa 0x1b6436b41dd828e)))) (q (q (q (w 0x1d40bb41e196e2 0x16e450d841e80eb 0x41432a80ad08ea 0x1d9437982fb016e) (w 0x181c3ac8815110a 0x2de2b085f30bbe 0x6da082c2a914f1 0x133c2c283c3004e)) (q (w 0x9e1b38b270a36 0x28aa0dbc1db0b51 0x5ec53541e585d6 0x6ca0f9c24b03df) (w 0x177c35241b380d6 0x7f6155809f08c2 0x157c2df89e50cd9 0x20144428b7b1396))) (q (q (w 0x5120ffc15b0c06 0xc1c29142018336 0x57c0d88610840f 0x82e0c18a6a8413) (w 0x1fda106c27b14d5 0x268442a847502a6 0x8462b08885102a 0x10e20f8043021d)) (q (w 0x84e1a5852b0869 0x205453689f70ee1 0x85e0fb82e0842b 0x56c36886f10499) (w 0x10a4535852f0362 0x57c308421985da 0x8262148208844f 0x8ae0a981350321))))) (q (q (q (q (w 0x89a11fc69917d9 0x21dc32a422782fe 0x92610a86f88487 0x41e5ce81070dc5) (w 0x1cfa128c5610c7d 0x2a42d1425987ae 0x9761528c0e84b7 0x99e13181af031d)) (q (w 0x1f5a02dc05b0401 0x1d72100c2f10ada 0x34a137c50502b6 0x34e16382bb02ca) (w 0x9ce1ca849d06f5 0x240213bc5cd1589 0x22143b286f302b6 0x273c57e427b8eb2))) (q (q (w 0xa06248875684ff 0x162c33381b50b55 0x138c17c827a836b 0xa0e3b286f305f6) (w 0x2a4081897f1589 0xa40a8410382da 0x16ba0a8c90f0053 0x5260b6854d0292)) (q (w 0x279c142c8ef1221 0xd4420442878ae2 0xe520a6c559029a 0xa2615986690c4e) (w 0x157c056880b1695 0x1c8413d824d06aa 0x1d94379849302b6 0xfcc2a985aa84f7)))) (q (q (q (w 0x39e15b80e68523 0x1d2149c96b0729 0x174416d407580ee 0x61c4a4866b06ce) (w 0x1de2498307186a 0x124c50782df04e5 0x1ec0ac8af51506 0x9ce29588b6830f)) (q (w 0x2c6a14ec13d088d 0x1aaa15dc4a5062a 0x30e0d681670186 0x10ec0d682d30539) (w 0x2b3452e841882cf 0xa76334866b0b9e 0x5215ec1ad0b01 0x17d43ba82eb02c2))) (q (q (w 0x12f44aa843c802b 0x1e32161c6731476 0xb8c3c787931642 0x1e9425e89db0aa2) (w 0x27f45e942cb81ba 0x153c1ca42cf8e26 0x15445e9864885a3 0x2232169c67d139e)) (q (w 0x15e41ca819f052a 0x2b544e7803f05a6 0x2fc43e64295897a 0x15e414d831885a7) (w 0x100c232866515be 0x34214dc4930cfa 0x1c4a068c6270806 0x19f416742d597a6)))))) (q (q (q (q (q (w 0x1c9c3d242cf8926 0xb760fd835885b7 0x7741a7809b0229 0xee4006817100be) (w 0x20243ca87a51486 0xb7e4e78bd2822b 0xbe63ca814901b9 0x188c23688330585)) (q (w 0x2c6417280048587 0x274050840d002a 0xab410e8479118e 0x1ba416187a5022a) (w 0x1d943ad87030de6 0x1e7c61585f50c0e 0x5624984110bbe 0x27437d81611711))) (q (q (w 0x8740f28b050ef6 0x26f43ca878f05c6 0xab40a480dd079a 0x44c3cf87a50bea) (w 0x2a34263844f05be 0x177c00a83f70cfa 0x1e5c54782b50926 0x5c40ee40158396)) (q (w 0x9040b284f6822b 0x1cac43a894704c6 0x10ec11281ad02ce 0x2a6a0b0ca8f01fa) (w 0x2464096838908ca 0x7720b3c3f900c2 0x2b3c1c7867500be 0x59c3c387550f1e)))) (q (q (q (w 0x28220eec1710b1a 0x5c432e81e70b0e 0x6b413181650926 0xd41dc800d044a) (w 0x163424987950186 0x286c1c442df8f4a 0x15041fc80611092 0x2f41b487870b72)) (q (w 0x2d1427782a70572 0x7743c684610562 0x1d9438187a502e2 0x1d64442875b1012) (w 0xb7c3cf85dd0c0e 0x16340b08493151e 0x1e7a0eec015056a 0x91a0eec1dd0bea))) (q (q (w 0x15041b442a78966 0xae65b980bd0e2a 0x5820eec1dd0f2d 0x3d600a8a8f01ea) (w 0x1e841fb867d05f1 0x91c072878c82c3 0xb8c354878f01f2 0x2f0c4de83cd018a)) (q (w 0x1ec05484150292 0xf842498a8d07ee 0x92c3d287a10cfa 0x5407a81610bf2) (w 0xe52072c797151e 0x2a3423584650aee 0x320b0c4930cfa 0xee4099813d00b6))))) (q (q (q (q (w 0x30c15e80dd035a 0x774072405b8926 0x396213879b056a 0x18f40e1808f048d) (w 0x26f406284730d52 0x10540a48bc3079a 0x2a340b083f70152 0xf8402d84930cfa)) (q (w 0x54615867d02c2 0x3d454780e509fe 0x63200ac1cb056a 0x135202dc261035e) (w 0xebc2e683a902e2 0x4bc25f823b08e6 0x2e1c1f0833b1622 0x109c3cd80fd0926))) (q (q (w 0x5454782b50d02 0x30d41b08076811f 0x5454782b50d02 0x1f2a03bc1cb011e) (w 0x72a047c5f50bf2 0x19fc54782b5030e 0x3200ac01500ee 0x261c0598405008a)) (q (w 0x1165ab83670112 0x54547817d0f36 0xe5200ac2b5084e 0xa1c25d807787e6) (w 0x19f42498a950b9a 0x1efc16a40e5919a 0x3d624986730876 0x17402b83b90019)))) (q (q (q (w 0x2ff403a891c80af 0x30415d84a7021e 0x173c1aa81fe80eb 0x1d2087c41b083e) (w 0x77c0bb413d862a 0x526023866d04d6 0x9540c3c0ad021d 0x19cc21e8a3a831b)) (q (w 0xe141e48082835f 0xfe402b80671772 0x1e3c62a8787037a 0x44c3c68075069e) (w 0x4fc3608035055a 0x290c161800d0f4a 0x1e5454787970772 0x181c3b2875b0e06))) (q (q (w 0xad424985dd0bea 0x1e3202bc0150a1e 0xb6c1f086c1025e 0x181c340875b151e) (w 0x17743cf85f500ae 0x15e00a850f056a 0x1d64379818d0f3d 0x15c2fc86070eca)) (q (w 0x124c00a85dd0a1e 0x109c3cd87a1056a 0x11628d804480af 0x72c15a8057151e) (w 0x3442f8ac080af 0x1d607a81ae80cf 0x43a041c3551865 0x3e43d6815b147a))))))) (q (q (q (q (q (q (w 0x1e2207cc5f905d6 0xe520c6c29f082a 0x3620d7c3a5087a 0x63206cc4930386) (w 0x290c4a386f70cea 0x1e542fa8225000e 0x143c2ee81f70f3e 0x3643cb818d8926)) (q (w 0x15c54783e10d02 0xe520dec2b5002a 0x2a3c5698b57004a 0x6f615a8493037a) (w 0x17d400381f71601 0x1e543d287970f1a 0x1a040e1c50f0f3e 0x177454783e100ea))) (q (q (w 0x6f415a801500ae 0x202431b87a480eb 0x1bdc44385b50df6 0x7400d8247053e) (w 0xea41c28039001a 0x13040fb8055089e 0x101458883950f2e 0x1a0431c8987187a)) (q (w 0xd9c0448b57004a 0x1d407a8a8f07c2 0x15c2ee80f1037a 0xad424980150a1e) (w 0x776060878e837b 0x6c00e82450372 0xea41c28039001a 0x101458883950982)))) (q (q (q (w 0x1a0431c8987187a 0xd9c0448b57004a 0x6f403a8a8f07c2 0x124c02b80150c0a) (w 0x27843cb4075856a 0x181c3b286f30f3e 0x6f62ee850f0bf2 0xe3c09a80cf0729)) (q (w 0x1e3c3cb82bf01a2 0x2b40dc81bd0f3e 0xf8456980d90d02 0x124c02b8605151e) (w 0x181c3b286d30496 0xad428780750bf2 0x23e2067c5dd002a 0x56c08784ef015a))) (q (q (w 0x1e7c3c687970f4a 0x2a3c1f080fd0d02 0x1d641258493019e 0x1d6c40487650de6) (w 0x143c03a85f90c0e 0x33e2ee8015056a 0x3400d801d0d5d 0x13041d483850072)) (q (w 0x101458883950372 0x2d5c0128681083e 0x2a3c1f083670112 0x181403a824b019e) (w 0xad42498057002a 0x261c2e781488073 0x8940c68493133e 0x12ac06f8779006a))))) (q (q (q (q (w 0xa9a03ac7950c9e 0x19b41a6857f003a 0x9461e85cf072a 0x1d41b3808916ae) (w 0xd41dc8675001a 0x21fc3ca82251486 0x4b43bc878f0f0e 0x177432780df024a)) (q (w 0x12ac00a850f00ae 0xad454780390926 0x70c35c800a804b 0x5415a80570bba) (w 0x1e543cb8025151e 0x2e02b879516fa 0xac43d280f501f9 0x2c12585f90dee))) (q (q (w 0x1e5c0fb80250f1a 0xad428780570bba 0x2a3c01c8113002a 0x171416382408017) (w 0x8944a4820714fa 0x1a0424987950bd6 0x2b240418720804b 0x181c02284930f3e)) (q (w 0x65416680250bf2 0x5428780570bba 0x2c0978681151e 0x72c3d082b50072) (w 0x961ec85468017 0xa7201cc54b0729 0x15c42e685c50a96 0x19a431383950cd6)))) (q (q (q (w 0x116159867d0926 0x15e171800b056a 0x2ddc1d185210509 0x1d61fb867d0ae2) (w 0x1f6202bc0570395 0x2c2c687cd0376 0x173431380388107 0x394334897b0b8a)) (q (w 0xacc33e80150926 0x1f6a01cc4ff0016 0x144c01c826d00ea 0xe600580150a12) (w 0x22633e84931379 0x181c3658075051d 0xc1c3ec40758016 0x13f40ba40cf8f9a))) (q (q (w 0xb2c3e640d98dbe 0x3d6192829f052a 0x9fc3f181610f61 0x181c21785b70d92) (w 0x1bec37e886910fa 0x15c2ee800b01ea 0x14943d240f5856a 0x2c24980f505a6)) (q (w 0x3d6213879b056a 0x181c2db85b51789 0x1bf4434880910fa 0x177415683250df6) (w 0x124c33e828881fb 0xa4c068829a821f 0x1c4dd8b4d021e 0x1c0c19583250226)))))) (q (q (q (q (q (w 0xc74005867d0eca 0x1e7a068c4930c5e 0x124c33e866b0ae2 0x23c0e287c68293) (w 0x17d40a4803502eb 0x124c0688607085e 0x3d407e85dd0016 0x23ba068c057056a)) (q (w 0x21d41fb85710a42 0x181c03a86cb051e 0x1c19586fd10fa 0x3d407e80d100fe) (w 0x2c33e80570bba 0xf845474075856a 0xcac089800b0cfa 0x17e430387650e06))) (q (q (w 0x15c15a85dd00ea 0x20a03ac4270f36 0x33c249800b13ba 0x1e6a03fc00b04fe) (w 0xad4213800b008a 0x83c0ea8062808b 0x1e5c18383010612 0x54005867d0c0a)) (q (w 0x20e28b80e480c7 0x18e03f86c100c5 0x17d404783070fa9 0x124c2f7879680ff) (w 0xc1c0e287ce811f 0x1d6c303817500fe 0x114217808f00c6 0x1d43cd84930bba)))) (q (q (q (w 0x11615a84270016 0x1f541078a650339 0x224335810f0ae2 0x181c13d84930c0a) (w 0x17e4213879b0bba 0x18e005867d002a 0x18c3cf824b01b1 0x17e42ee860704f6)) (q (w 0x1e6c02b8045002a 0xad433e842700ea 0x17438b40458016 0x290c1dc800d0266) (w 0x5841f081bb062a 0x9b44bd87cb0926 0x19f400a85090b1a 0x11421380390016))) (q (q (w 0x2c445e04057856a 0x39446680d90fb6 0x144c27f80570ae2 0xe4005867d002a) (w 0x15e15a8045084e 0x3640228c090029 0x109c01c80570496 0x2c00a8045056a)) (q (w 0x11615289d48073 0xad4005827f0f49 0x2a3a02bc4270f36 0x7a43ca80dd04e6) (w 0xe400582b50cfa 0x1e3c55c878680c7 0x19f4547816101f2 0xe40fa80570016))))) (q (q (q (q (w 0x1d9437987590926 0xad403185f90c0e 0x2c04185dd002a 0x3943cf4057856a) (w 0x2c02b84ff0a12 0x560e58015056a 0x6743cb8273141d 0x19f401c81e90c0a)) (q (w 0x2c00a879b0926 0x642005c2b5084e 0x51200ac0a902da 0xe602f8171028e) (w 0x15e329831f0cb1 0x280a031c14709b1 0xfac03c86e30946 0x2c2203ac1230182))) (q (q (w 0x1e623d84af038e 0x19203fc21f0301 0xc4337862117ba 0x179c0bf86108107) (w 0x2ecc16e408982be 0x2243d1408f979e 0x1e3a067c42b0f32 0x1e9a068c031094a)) (q (w 0x1e640af80d9904e 0x1a206ec42b0f46 0x159c3c082310e9a 0x1fc2d386d50766) (w 0x12c42568c1104be 0x11442f2862f081a 0x8d2034c2ed08aa 0x1e1419086e906ea)))) (q (q (q (w 0x1e7c2b08a6d0462 0x17fc03484b5095e 0x243ca821d05da 0x3743d185e50822) (w 0x12034c7a1019e 0xbb4016832710a6 0x50c412402d8bfe 0x234c115823680ff)) (q (w 0x33e0f486f30dd2 0x1a6034807f0f45 0xb62f2802d04bd 0x1e1432d840d019d) (w 0x1adc50f83b30ace 0x115422885e515ba 0xa8415482ed043a 0x37627f8824819f))) (q (q (w 0x1e7a072c42b0fbd 0x1e6407ac0090a06 0x1a43d180dd01ca 0x43e030878681f3) (w 0x288432d80cf03f6 0xbb410e84ff095a 0x1e7c2088561005a 0x1e843d387950012)) (q (w 0x13fc07c8089104e 0x33e03487a301ba 0x288453680030f09 0x1e5410e82ed0f3e) (w 0x1e8407a87990112 0x46425780d10f4e 0x1e8c00480dd019e 0xe227841100d2))))))))) (q (q (q (q (q (q (q (q (w 0x1a65148a330729 0x204c018849d05a1 0x156c16c40cf939e 0x1cf433780650262) (w 0x179c00488130062 0x5fc5354031819e 0x154c43381b680cb 0xc441858b9d07de)) (q (w 0xf146008265072a 0x3042e485cb083a 0x50c004817f044e 0xe0018878819f) (w 0x15ea068c49f0729 0x1bfc434874d16e2 0x2bba06ec1f70df6 0x1bfc06e874d0ac6))) (q (q (w 0x75c3d140dd8a0a 0x2b1401486a081eb 0x14a42a4880d0b9a 0x3e65ec81990053) (w 0x22f45f382970729 0x20e04187a68263 0x21ea0a3c44f0f4a 0x221440a8079185a)) (q (w 0x23c3a380dd05c6 0x4c43c3805107be 0x1e3c3ca80c10f32 0x292c2b085050bf6) (w 0x1e94228845503ee 0x10340a3826f0856 0xc22c878d0f42 0x1e607a87a308ae)))) (q (q (q (w 0xa2047c15b11a5 0x1a0c07c40298d06 0x3763d2844f0bce 0x1e406e8c3b00a5) (w 0xe00184570f46 0xdda029c1c10405 0x1dc03cc68f082e 0xefc3c180c680ef)) (q (w 0x19e40408493097e 0x664014807e81bb 0xa62f3868317b2 0xbb44028a8b0429) (w 0x3e6001879c80ff 0x20bc3c782f301b5 0x36e10184ff0f0e 0x1d44323870306e5))) (q (q (w 0x44c1e88aef0f06 0x36a0a3c4c3097e 0x242b0814708ea 0x80c27f859f0bce) (w 0x1e84342816b0156 0x3e410181c10106 0x24227879f0052 0x8b408389f48053)) (q (w 0x29240bb800d0772 0xe540368a310176 0x30041fd80750246 0x1b629a80090182) (w 0xc9a03ac4a50279 0x182445340838c86 0x249c3a1821b1116 0x317c20f85d31622))))) (q (q (q (q (w 0x130c00480c11082 0x2ee2f484950982 0x1e2c3ca83e50f3d 0x5ec535837716be) (w 0x1304004831d0176 0x2b1c09287a7092a 0x1e3c17989d28177 0x2ec15681078f42)) (q (w 0x37205dc0090f3e 0x48e3d380dd8012 0x1e942278ae90176 0x1ed205dc0f90052) (w 0x17ec04182ed05e6 0x1e9c15686170f3e 0x25b426484750226 0x5fc1f9806f097e))) (q (q (w 0x1a3c03c8613072a 0x1be00481430756 0x1e5203cc08b0f29 0x22c0c9813d82fe) (w 0x1bc004879f0f42 0x5260bf81928287 0x2ec03781430245 0x113c01487a501f2)) (q (w 0x162c10282908053 0x16b40da8625033e 0x153c1f9803f14c2 0x179c00483ab072a) (w 0x1be2cf86850062 0x2be402383571625 0x107c58885cf0bae 0x125406084bf0836)))) (q (q (q (w 0x167c34285e70012 0xc7403787a0808f 0x11d44cc406f889e 0x158415582f3028e) (w 0x1bc3cf878d0f1e 0x167c34285e70012 0x11c02a820309fe 0x113c18e810b02f6)) (q (w 0x113c3d280310f4e 0x1da018c79d063a 0x124c06e84bf18c2 0x2f3401840478cf2) (w 0x1e7402987a48063 0x5243d4406f8062 0x1ecc57487af0116 0xc403784610f5a))) (q (q (w 0xc227879d008e 0x9a001c0290012 0x2492014c367128a 0xd3c031403187ee) (w 0xe00187a280c7 0xec462782810729 0x2fb4451406f8d12 0x1e7400187970d0e)) (q (w 0x1dc43c879c80ef 0x2ee0af861280ef 0x1e8a03bc0770f45 0xc3cb807705d2) (w 0x8407d879481bb 0x845e687a48043 0x17ec4c140f980ee 0x1e7c3d387a11352)))))) (q (q (q (q (q (w 0x11d41e88b111416 0x2a240b584c912de 0x843d280f9025e 0x1e8c02380090d26) (w 0x8603b80dd089e 0x136c29f84cb0471 0xe2c1aa801d09b2 0x1ac200ec34f146e)) (q (w 0x250c265874706aa 0xf4458888a50b36 0x17a4297834f003a 0xc0108796803b) (w 0xe03b87a315d2 0xcf2010c47f1661 0x17c08a40779032 0x46423f859c81bb))) (q (q (w 0x24d40f88a1e81f3 0x17ec2b081f907be 0x2bc34f41158a0a 0x207c62b41238162) (w 0x50e15682f311c6 0x22e20b0c1c111cd 0x29a203ac11300ea 0x80c3ce416b8306)) (q (w 0x5d63d188a30382 0x64c0bf80791079 0x1e94004879f0f4e 0x1e63d087a302ea) (w 0x5820b1c1c102c5 0x58c03c41758cf2 0xba03cc8a30f46 0x1cbc3bb81370dd2)))) (q (q (q (w 0x185c1e786371136 0x298c378402f8bc6 0x2d7c05689a904aa 0x12544b4804307a2) (w 0xb8c17d878f170a 0x1a4c60f87950e66 0x15843ce83771416 0x243cf85fb0f42)) (q (w 0x35c02a865a826f 0x36c3c78bd305e6 0x158423a84950922 0x1e8c34280090f3e) (w 0x49c0c2888681af 0x107c10d84c70226 0x16f412140db8182 0x1e3c02a82f311da))) (q (q (w 0x17c43c682ab01b6 0x35c0a3846d08d2 0xddc50585e70d0a 0x17942fd85610f3a) (w 0x1e5c137879503ee 0x1e7c03c88a3026e 0x35e3d087a30012 0x8bc24a82e30085)) (q (w 0xbc083884d03ba 0x35c3d282ad0286 0x1e5c13781f70f2a 0x1e743d385e5026e) (w 0x228c001879f0f42 0x1e643d1800900f2 0x10e451879c805f 0xdc0bd8333035d))))) (q (q (q (q (w 0x19e4119829d0c1e 0x10c00484070926 0xbe3d18079005e 0x1e5a01bc2490655) (w 0x1b94073407982d6 0x82c11f40d7837e 0x1a4c05d407980f2 0x1e603c87970306)) (q (w 0x17c43c68c030725 0x1845f3806881b7 0x16641ce86b680d3 0x1d340868005081e) (w 0x11ec40288150e36 0x1bec37f85bb0c3a 0xa84121865b0df2 0x7ec1ef8bcf0552))) (q (q (w 0x1a40498787005a 0x3c42f280db117a 0x180c10e80030822 0xbc0af82ed0ac2) (w 0x43c05a40058f46 0x29bc07c878507be 0xc002815f0f1e 0x3d43d3802f0f46)) (q (w 0x1e743d1802f00f2 0xbc03c831d047e 0x2243ca40058f46 0x2ea016c02f0f46) (w 0x140168699027a 0x1e8c0178079063a 0xb619187a6800b 0xb4032c0650f29)))) (q (q (q (w 0x1e400282030f4a 0xbc3d1815f0012 0x19ec05d40058f42 0xbc00287970306) (w 0x129411e402d8f46 0x13942c88abd0f1e 0x62c1c3835510be 0xd1c1a484d9001e)) (q (w 0x158c36d840f0dea 0x15042a185b90b76 0x11431b861b0a7e 0x1c743bb82ef1722) (w 0x1ba437d86ed0e5e 0xde412b83cf0dce 0xab42f18603043a 0x211c11e800c801f))) (q (q (w 0x4ec15c4045894a 0x24141a087290eee 0x48c45c82ad0bc6 0x374022878f0366) (w 0x29ac007809b0142 0x1e94633879d0822 0x1e7c301815f104e 0x14001802d0012)) (q (w 0xbc03287a3005e 0x2fb2002c7a10f46 0x1e8c3cb87a50d0e 0x22040f8400f805e) (w 0x7a016c477143e 0x1c8c12a84b70066 0xb45fb81a1180e 0x1c1408a80d70242))))))) (q (q (q (q (q (q (w 0xbd436d86dd0d86 0x185c3998515071a 0x141430180210ac2 0x10443cf87a702b6) (w 0x1e843d180090006 0x1410e802f06f2 0x5ea007c00f0bc6 0x1e745358bed0d26)) (q (w 0x143d1800f0496 0x9d4535400f805e 0x236a00fc7970f2a 0xd3c00e843f07f2) (w 0x7a00ec52f0a0a 0x3e01787a3001e 0x7ba00fc31d03e5 0x2ccc1c04021863a))) (q (q (w 0x15842fd8885102a 0x2bbc0128596805b 0x1be437087470346 0xb8c17382f1005a) (w 0x17ec28281f70486 0x71c62140258ac2 0x1cdc39a87030e4a 0x24a019c65110f6)) (q (w 0xca034c0710262 0x15842fd85b90c3a 0x7dc282803705c6 0x17c409880508067) (w 0xcc01680250e8e 0x774034803705c6 0x14142b08a4b0f1e 0x2fb434c862f03ae)))) (q (q (q (w 0x7dc18e80210956 0xbc00280030f42 0x863d3800f0f46 0x41c4208acf1489) (w 0x743d28947055a 0x15842fd831d17f2 0x1e743ca80090f3e 0xbc002800f003e)) (q (w 0x1e9c3d080210f46 0x761af8796801f 0x18dc05e876f0ed9 0x1504442880913c6) (w 0x1be437d809d0142 0x4fc0f1890518a6 0x1e942f182ad00ea 0x29ac5f6817b0cde))) (q (q (w 0x1e84004879f0a0a 0x1e7200ec01d063a 0x14007801d1392 0x163d1802f0006) (w 0x512007c5fb0421 0x1e7200ec18f0ad6 0x1e8c451801f95d2 0xe7c0f04021800a)) (q (w 0x97407580e10272 0x17c4601878d039a 0x33c48f878700da 0x1d043c781110f2a) (w 0x1afc37487030822 0x1dac40a82010eee 0x185c15685e30c6e 0x2d9c3d287a70bf6))))) (q (q (q (q (w 0x19dc3cb80090f3e 0xc00f858d06f2 0x2aac3d180050042 0x143d180210a6a) (w 0x25cc01c83648007 0xdac5d483030296 0x160b4817d099e 0x29aa00fc0030f35)) (q (w 0x108c00f4021812a 0x5243d140258f3a 0xce2128798805f 0x1e6a01cc48510c9) (w 0x1e640018051884a 0x1e8c5fc87a480db 0x1e9a038c06d004a 0x1e5406b80759392))) (q (q (w 0x1e8c03680210f46 0x1e9a010c071004a 0x57c2f48ab70116 0x943d181d70f2a) (w 0x1e84010807100da 0x104c02b4079805e 0x178c2b0825102ba 0x1df403a8601056e)) (q (w 0x27c23086c10e32 0x1b40fb801f03ae 0x9403c802100e2 0x7e3c687a10f46) (w 0x8602f80590019 0x1e5a02bc1490f91 0x1e8c036805f98d2 0x5d43f74075804a)))) (q (q (q (w 0x1e601287a30006 0x1fa403c808b00ad 0x1d43d180090006 0x19202bc03300e2) (w 0xde414c81d70116 0x1d401287a300ae 0x1f045dc405780e2 0x196096808516be)) (q (w 0x195c09c80f71561 0x7342df82210902 0x178c128823516e2 0x158428285fd0c2e) (w 0x7dc42682e705e2 0x120421c4079855a 0x3242a0872f00f2 0xd6c35d8c4109ca))) (q (q (w 0x16fc110870b161a 0x17f42f1823516e2 0xbc417985610a0a 0x9440fb884d05ce) (w 0xe44d14079855a 0x20543a68a131852 0x1e201cc76b0ee6 0xb9c01c88e3081a)) (q (w 0x178c0eb884d05e2 0x1e6c14c81f7055a 0x1d402b806d06f2 0x7c06f87a30006) (w 0x7e3d0802500e2 0x2fb2012c2771019 0x1e6400f87a30d1e 0xc3cd8bf5084a)))))) (q (q (q (q (q (w 0x7e0d28bfe8007 0x187c17b80f30515 0x20543b282a5043e 0x185c00185f30eb2) (w 0xb6c07d87a48073 0x1b6217800280af 0x542038c48b0729 0x15242f68b7f17a6)) (q (w 0x26e4267851714a6 0x215c54740758d12 0x55c04b89c080f3 0x21628485f50ada) (w 0x9a044c0b3017d 0x9a4498408b96aa 0xe6440488151236 0x2e7c303875b0eb2))) (q (q (w 0x17cc2ef85610a02 0x1e9a04ac6170006 0x2f0c03b40978016 0x226c3ca81350182) (w 0x1e342f88bcd0392 0x2c3d386170bbe 0x26e001806d0f32 0x28a420f8a3718c9)) (q (w 0x494571803108ca 0xfdc24a8acf0136 0x22ca04dc06d0f32 0x1e540dd879700aa) (w 0x177c3c68bcd0392 0x2763c786170006 0x21a440481a90d35 0xe84229840d0912)))) (q (q (q (w 0x23c445980830df6 0x185c2f985df1682 0x1c2041c2f30006 0x1840b382130922) (w 0x45c041407180f6 0x2743c780710f0e 0x1e643d0807b0136 0xc00587a700da)) (q (w 0x4bc039816e8107 0x20c3cb809f8d2a 0x2c3d3809b013a 0x1e841fb807b0006) (w 0x1e32041c06d0f32 0xab415b8797013e 0x1b43cc83f70106 0x10b400140838f42))) (q (q (w 0x1e6c041809d8f3a 0x2f4c0f387948107 0x12542f8806f1076 0x2c3d385df0156) (w 0x26440f486890006 0x352037c06d0f32 0x17c4099844908ea 0xbcc03687990bbe)) (q (w 0x2c3d387970f1e 0xfc1ca409f8006 0x313c23682c50502 0x1bc04f403f8d12) (w 0x66c01f878d0556 0x26443cb81e9034e 0x1e6403d80570d12 0x20c04e87a500da))))) (q (q (q (q (w 0x30aa01fc79b0f42 0x35c0fe87950052 0xc00587a70be6 0x1be03687990b1a) (w 0x198c61581130e89 0x11a41f68367124a 0x17cc0608077083e 0x1634001800b0f4e)) (q (w 0x1ee24a806d0f32 0x20e005808b1855 0x1e9402b807b0f2d 0x11e43ad87950d82) (w 0x177c2f880830c0e 0x1e9c2f9806d0f32 0x1e342c680030016 0x1ee01f879b013a))) (q (q (w 0xaac3cb80570569 0x1e34001807b056e 0x1e54418800480f7 0x25406b87970f3e) (w 0xc00587a700de 0x1e3c3c6803f0b1a 0x1b43cc879b00f6 0x7942678838800b)) (q (w 0x3fc61585010556 0x1402b879700aa 0xc00587a70bbe 0x1e3c3c6803f0b1a) (w 0xad403685f100f6 0x30403b40058006 0x2d5c1b3808880df 0x1f203bc49502fa)))) (q (q (q (w 0x3203dc0cd0172 0x5c40b3807b00c6 0x1e5c02b808d0a7e 0x177c303875900fe) (w 0x16340418acf0be6 0x494569806f0f2a 0x1e7c2b08495000a 0xfc036879900ee)) (q (w 0xc3cd800b0f4e 0x622031c003056a 0x285c01084051282 0x2c0be8b571622) (w 0x1e6401f858d0006 0x1e1a03bc79b00da 0x11d4065891903da 0x4145e8877106fe))) (q (q (w 0x1c0c40a82f311ea 0x1d943ac846d0f2e 0x2dc30387a500ae 0x1e7c6158561012a) (w 0x1b43cc85df00ee 0x1e6c00587a70be6 0x1401f858d0006 0xc15a80630f1e)) (q (w 0x142138002800b 0x114c2448108800b 0x299c07e80390742 0x1d3c30380ef18de) (w 0x1e7c3c7850905e6 0xab429588570136 0x1b43cc80050bbe 0xc00587a70be6)))))))) (q (q (q (q (q (w 0x79c0ec858a8073 0x26442958889007f 0x1e5c01c87a500ea 0x1e643d081bb07ee) (w 0xc005800500da 0xb404a878e8073 0x185c01a80290f3e 0x1d642c6806d0f32)) (q (w 0x142ef850f0c0e 0xc00587a70be6 0xbcc082854680c7 0x2bbc47a81dd0736) (w 0x1584042800f1346 0x74c0fb80290f3e 0x1d3403180570f2e 0x1d843818885102a))) (q (q (w 0x143c30387650eb2 0x177c30280390b1a 0x1b43cc879d000a 0xc00587a70be6) (w 0xbec388878e801f 0x1bcc047873b0f2e 0x1e7c28486070eca 0x1b43cc85df10ae)) (q (w 0x2c3d385f3000a 0x4a401340298006 0x27e45bd40278312 0x1e7c2b08bf704aa) (w 0x1d643798885004e 0x1e8428786070eca 0x17cc00787950052 0x1e642ef800b0f4e)))) (q (q (q (w 0x1e74001800500da 0xc21680030396 0xe9c05682148007 0x162b082ed0eb2) (w 0x3e00181b10325 0x2a4344816d0049 0x4740aa40258006 0x158439840298562)) (q (w 0x18e1cd85448073 0xa2036c8630f4d 0x44c503402988ba 0x1de402819680eb) (w 0x14240ad85b3002d 0x141401c401785da 0x13a416b84e68073 0x93c15f85bf0022))) (q (q (w 0x2bc40288850d9e 0x281c37c86fd0162 0x4641758abd05c2 0x14140ad860303ee) (w 0x1ee3c4800c8023 0x1f63d2852f16d5 0x1f43d28c3b01c9 0x8245b2407d96ca)) (q (w 0x18c319407f8006 0x1df438188091846 0x22e440388030f0a 0x185c22b85e10f1e) (w 0x342031c2af0546 0x19740068845010e 0x20e00184150a96 0x174c436860d00f5))))) (q (q (q (w 0x18c28f80830baa 0xc3c68415053e 0x1ee2e9841a80c7 0x2ab404180ad08ea) (w 0x1bcc40a851f049a 0x28643bb876b00d6 0xbb43c680630c6e 0x12ac03686170052)) (q (w 0x56c22b85e10a5e 0x19dc3cb80090f3e 0x1fc3ca828d0006 0x228c3d0807d16ca) (w 0x18e00182088053 0x14140fb80ad006d 0x29ac3cf81b10432 0xde00182ed0012))) (q (q (w 0x1b6176815b06fd 0x1e6c01480371145 0x36201bcb650b4a 0xdc451807d8a5e) (w 0x9f201bcb650f4a 0x14fc27d8c530c1a 0xd3c32e84d90baa 0x1e3c0228847029e)) (q (w 0x1a643cf81b10022 0x10542088bed14d6 0xc742c680090956 0xc29783790c5e) (w 0xa401b8457051a 0x8c8a316ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,53),(2,933471774069962972253716488247),(3,100609676443681),(4,2040039),(5,2089081),(7,2039848),(8,819708462857904160),(9,299617157098853695484477120517),(10,8892123368331013423144),(11,7647000773181431879658019607732265),(12,596749970605233053198351302801),(14,574473698252265859756737200168),(15,13577312605488242204717),(16,110510717607976),(17,12953575607),(18,1139543211977179176),(19,9372026980363715403977),(20,12214730849),(21,623994323909180582197724250245),(22,68625756470933596199128701562516209767),(23,12281905192),(24,72846082657524706085961887),(25,1638487),(26,105015642398841),(28,38387896287281848531738665),(29,1153045214563803169),(30,1139543212849635529),(31,5152323844792486752804529283457201),(32,2031840),(33,1835208),(35,1148554809278431447),(36,446504633550722663928413208842008329781254),(37,86865780940829),(38,402911603879095863382613444073036984762372),(40,1753161),(41,139104932864040),(42,86871888109601),(43,15101075580),(44,110510113611816),(45,472950223541218124266982146088),(47,136904298799168),(48,110510650499112),(49,16711753768),(50,9445881507353959047313),(51,67103316034430047641288836),(52,626465367657306100974190338081),(53,123155906043937),(54,1022576860013929463191790084137),(55,8302003219252859297951),(56,72846082634999008414801960),(57,9445746393866841956512),(58,398648127119558408026229882888),(59,1022574139820154865833218457622),(60,1085494518890553465),(61,124809469681814),(62,139104932667518),(64,1148554810285105371),(65,72846340938963335783899282),(67,118211392823431),(70,38388007003780588386484328),(72,131954818097264),(73,123154966519841),(75,1032313),(76,1842040971433844782),(81,86321663205428),(82,86321663090740),(83,9408960997608574615735),(84,11073388584),(97,968374534258720808),(98,557138004968402315688916795444),(99,77380661420850671200747726),(105,869298644212678696),(113,2072790),(116,1085487370453713029),(118,1148557008301187124),(125,139103321989175),(128,38388006967750691788636218),(129,633901773564531379452405776424),(133,139104932864184),(143,40047212550011432054132979680590397472),(149,103366374359080),(160,38388007003775639509983263),(164,16711606312),(166,138002468020357),(167,11074052148),(172,132504104607784),(176,17181909032),(178,100617059360808),(182,16175145000),(184,15638011944),(185,136904768413748),(187,1035923583015108649),(195,8377266582831490986025017424551959),(199,8560118009300832780328),(206,2031816),(213,911220587149068666456068571181),(214,101717106917416),(221,1013416031312355440),(229,1753209),(231,2031830),(232,4575283467173465800748),(235,2039910),(237,132503634845736),(238,118209782145054),(262,136902688120884),(267,279805581116707001826910928918),(268,5050817681592622859265009112219670),(274,12282388532),(276,12013690932),(285,5192928284126414261219557172297884),(286,122060220391571),(291,9002857882567748780084),(297,16175079544),(300,307043285918973998019769868332),(301,828762946682650664),(307,574461306762619314506298589224),(308,4685900878472496381983),(312,136901614297140),(316,101709120962600),(321,62644372528648775822812339073657937951),(326,1753185),(334,77380661330763833568460990),(346,1835129),(352,9002853371271070253108),(356,7261652348468857451956025294110743),(359,9408979022454189727959),(391,140200551743647),(404,1753212),(408,1080964524003893300),(449,106115288719412),(460,933444573054567718107344601165),(475,13577312602189103489072),(511,1121500773102043188),(522,2007092),(542,9445881507353758130336),(568,73751264222557657822822452),(577,933445177628180507861923258416),(614,27381252195),(620,129757942939812),(635,139100905914420),(652,828762948495392820),(655,968361341596360756),(677,1099010815397830857),(695,968380035038961716),(697,4686035980413466705949),(705,828762948361232436),(708,828760198508224564),(720,136904298733620),(722,1015895),(774,81922609283100),(826,86321663098932),(846,139653412757623),(853,828762947891413044),(873,3547433),(897,3547457),(899,314473344264642967556124311583),(903,3514697),(904,8892344071655152689311),(918,314474553079777614143414337567),(924,299617157098853693286393544736),(934,3481969),(935,314473344264642967556929617951),(937,124826092412252981700476978),(1018,9298194926832661831741),(1028,3416445),(1034,3383679),(1044,111225640025578959729721392),(1059,1148536115969646727),(1071,968384434159108228),(1090,3383655),(1091,11806425149670160670752),(1105,1638497),(1113,314474553190408538990575878175),(1117,109960826789897),(1127,8892402629996791275696),(1135,14020097521899533074524),(1146,14093884494345342033979),(1149,38387564200847577683779625),(1187,118209782145156),(1203,1121524413742579784),(1210,9445818464106471563440),(1224,1139543211977023664),(1233,111225861386506744732450857),(1238,10470203527),(1240,11806425149670295044137),(1252,140204444491977),(1292,314474553190408538990576066592),(1331,4686036011203080994878),(1333,16711753912),(1351,1638521),(1359,11806479219254303899693),(1360,4686036011203483729982),(1371,1148554810553598177),(1377,1121530463808979169),(1382,138003609215111),(1383,1013428127148531847),(1385,8302034745000006516893),(1396,16712081633),(1399,111225344864159681416273961),(1435,13872514559911377379369),(1458,2031713),(1470,15503646772),(1472,111225344855152482161532969),(1486,105015642783903),(1487,4686036011203685048382),(1495,2031703),(1500,123709890871453),(1505,132504910110884),(1509,4612104896077579534380),(1510,10470006877),(1513,139103322218702),(1515,124826276857169123925016614),(1526,17181909193),(1532,139104932864201),(1537,85768417058849),(1540,126451958226985),(1553,11806488200064071442464),(1557,131956831363177),(1567,1121530462734917815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1ac03480ad0431 0x16943cd807d0f3e 0xde00180090f4a 0x53c1a7805d0055) (w 0x1a64423800d0cea 0xc2978bed0a3e 0x1ac6018093051a 0x2d9425580370c5e)) (q (w 0x4418e80290b1a 0x21c56680c68023 0x444514029894a 0x228c001820c8023) (w 0x1e545b280110f2e 0x2f4c1f381028023 0x443ce8689004a 0xc1c140258006))) (q (q (w 0xde00182468057 0x1052022c0030451 0xc112405d8006 0x1ae001827880d3) (w 0x11c203ec00307fd 0xc27b407f8006 0x21e0018518810b 0x160a044c0030a3d)) (q (w 0xc2c4408b8006 0x24e001860c811f 0x168204ac00301d9 0xc5be409b8006) (w 0x27e00186aa813b 0x28a050c00302e5 0xc2b740a38006 0x2b600182708157)))) (q (q (q (w 0x312052c0030149 0xc16040af8006 0x2a600180a88163 0x1a059c0030661) (w 0xc0d640078006 0x2de001812a816b 0x30a05cc00304b5 0xc06940bb8006)) (q (w 0xe0018014817b 0x563d280250f41 0x177428480170c0d 0x1e5c3d180178c06) (w 0x1e74071805715d2 0x1e8400a87a50022 0x38c16787a6802b 0x1e94008805d0f3a))) (q (q (w 0xe2200ac7a1002a 0x24c051885f00b2 0x2ba012c0df014a 0x1162ea80450106) (w 0x84006846501d1 0x1e3c0448acf0062 0xa7c08f8113022e 0x2c40ed8045006e)) (q (w 0xfdc5e18787004a 0x2c3d380a900e2 0x1e7402e8ac30f46 0xa010c16d0022) (w 0x2b3c030801902f2 0x44c08d80550f0e 0xac42b98a1903d2 0x2f0c010878d179a))))) (q (q (q (q (w 0x13841768a8f07ee 0x2c3d380a90bc2 0x1e7402e8ac30f46 0xe00a816d0022) (w 0x740ef8975151d 0x1ac34a8159031e 0x2b0c3d180030f2e 0x5b405484e100ba)) (q (w 0x582001c0110f3a 0x1e6c21387a30d1e 0xe008879d0006 0x50200cc0110f39) (w 0x1424301828308ea 0x1e3c3888a8e803b 0x181c00587a7003a 0x1e8c28485e10c06))) (q (q (w 0x5c3cb879d15d2 0x2ba43d1800b0f4e 0xc008879d002a 0x1e6c21382528007) (w 0x1e84008879d0006 0x109c03c879a8007 0xc3cf80090f46 0x9c04840158032)) (q (w 0x1fe400584270fd6 0x6400a87f10012 0x9c0ce40038006 0xe0018794802b) (w 0x18740d583b704b1 0x1be43a38aef0b2e 0x1b42b088fb0072 0x5e28881f705da)))) (q (q (q (w 0x1e7c61580050c0d 0x17fc001858d0f2e 0x17743d2801901f6 0xc2c68015000b) (w 0x7630280190c9e 0x1e9400e80530f45 0x8f403340218032 0x136424a85d3069e)) (q (w 0xbec29f878f09ae 0xc02e8aa1011a 0x2a42c68c2b0032 0x1e7c2b0802102e2) (w 0x18c3d140218006 0x3c3d18a8f0042 0x193c001858d002a 0x1e8a00ac019001e))) (q (q (w 0xc00b879917f2 0x1e5c3d280150032 0x643d280fb0f3e 0x9c5474005800a) (w 0x2400e87a2802f 0x2b4c1ca4005800a 0x763ee87f500e6 0x1a5c00e80270f31)) (q (w 0x11d4001858d063a 0x13c0098048803b 0x88c00e804d0002 0x40421984370ea6) (w 0xec38684cd1702 0xcac15180990226 0x1c3c3a689b1153e 0x15a423a87030da6)))))) (q (q (q (q (q (w 0x1d643b187610906 0x2a8434b8a670eca 0x18142878b370bb6 0x10442ff864f0b1a) (w 0xbb418e862f0032 0x185c00a803903ee 0x1e7a000c003000a 0xc00286170072)) (q (w 0x9c3f04013802a 0xc2c680130012 0x600080190c9e 0xde400980090339) (w 0x2e7c3cf40018002 0x4e002800305f6 0x158424a82c900ed 0x17fc3cf878f02b6))) (q (q (w 0x2cdc3ac8013110a 0x5428785ff000a 0x193c00b80030032 0x16001858d0032) (w 0x143d1809b0f2d 0x72c000c0190002 0x1400787a2800b 0x1600287a28027)) (q (w 0xca430b803903ae 0x4e00080030026 0x4c00c805f0009 0x600080510f32) (w 0x4002c0970f45 0x1e9a007c00f0027 0x1d421e40018002 0x7dc0328bb91176)))) (q (q (q (w 0x85c0c386f8802b 0x1e3402581f70656 0xb8c3cf815b002a 0x1e5c2498009053a) (w 0x17455b84ff0136 0x163404080471392 0x4001800f0cf2 0x3200bc0130032)) (q (w 0xc3c11d8473029a 0x5c04a8029047a 0x1e5c171815b002a 0x272414e84ff0f3e) (w 0x2040238ab70926 0x163402e80010cf2 0x26c004800f0006 0xca001c0130032))) (q (q (w 0x1e6c000867917da 0xc00980110f3a 0x5b43d040018f2a 0x1e94042816504ce) (w 0x2dc05a80a900d2 0x22cc0ee40038002 0x1e8c002803504ca 0x2dc14f80b500d2)) (q (w 0x284004c001000e 0x1e84049816d08c2 0x405a80b90176 0xba001c0030bc2) (w 0xe00080030396 0x1a404780a30019 0x3600080b50172 0x405b80bd0f2d))))) (q (q (q (q (w 0x212001c003001f 0x1d3c3d281dd010e 0x2c2ee80b30f4e 0x163405b829f016a) (w 0xe00080070006 0x98c4a3801b00b5 0x1fec0428165010e 0x2dc05480690006)) (q (w 0xe00080b50172 0x2ec0068bcd0011 0x52400185e10002 0x5243d181cb0002) (w 0x742001c00f0002 0x23d441489a3003e 0x20543a688871846 0x1d943ac87610e06))) (q (q (w 0x1a7428281f7000e 0xc0058001013a 0x14ac01f40098ac2 0x404e803d1322) (w 0x1e8432787a5033a 0x1e7a006c0050082 0x177428786070012 0xc000809d0d3a)) (q (w 0x25c00687a30c9e 0x233c54740098f46 0x2f2c46f853f0f42 0x7ac2af83bd1012) (w 0x1d6c15782a303d2 0x1ce43838aa114ce 0x1a742f080070c0e 0xc0058001013a)))) (q (q (q (w 0x3022006c2f3056a 0x3e0008003013a 0x1bc24a807b0a95 0x340ee8a8f0f1e) (w 0x3c3d0800100ba 0xb43cf400d856a 0x1c1c3ac878f006a 0x340fb850f166e)) (q (w 0x27434e85e1000e 0x185c001800b0002 0x1e8c004800b0f4e 0x28421589668013) (w 0x26b2005c0010f3a 0x21c5ce81770116 0x30403f807d013e 0x2b4001809d00ba))) (q (q (w 0x29ac005400d8002 0x2e0008009015a 0x240058ae90f41 0x2b453580428017) (w 0x460048001001f 0x1c3cf872d0f4d 0x29c005809d03ee 0xc008810b0f4a)) (q (w 0x1e3c0048001015a 0x73c003c009001a 0x2b453580328013 0x2400080070f36) (w 0x1e5c0dd87a2800f 0x2600080070082 0xe642a1826917ad 0x185c046875902a6))))))) (q (q (w 0x17743038263173e 0x15c28285610bf6 0x1e3c3d180230056 0x2402087970f3e) (w 0xc000809d00d2 0x2ac3cb4003800e 0x2ebc3cd80050006 0x1e5a001c0070002)) (q (w 0x3c0014005800e 0xc02e8c3f0002 0x1000a 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h64 h76 h106 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2613472 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1216,(R u57 (R u42 Z2070 42) 57),(R u57 Z3013 57)⟩,⟨Z400,(R Z1441 u76 76),Z2394,Z3300⟩,⟨Z762,Z1583,Z2652,Z3618⟩,⟨(R Z1015 u28 28),Z1854,Z2851,Z3884⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),(R Z2222 u123 123),(R u121 Z3132 121)⟩,⟨(R u42 Z479 42),Z1501,Z2425,Z3322⟩,⟨(R Z798 u12 12),Z1620,Z2679,Z3756⟩,⟨Z1076,(R u37 Z1913 37),Z2888,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z126 65),Z1336,(R u101 Z2311 101),Z3204⟩,⟨Z557,Z1532,(R Z2483 u108 108),Z3460⟩,⟨(R u114 Z922 114),Z1655,Z2767,Z3817⟩,⟨Z1129,(R u101 Z1986 101),(R u57 Z2928 57),Z4030⟩⟩,⟨⟨Z186,Z1384,(R u42 Z2348 42),Z3247⟩,⟨Z697,Z1552,Z2594,Z3563⟩,⟨Z956,Z1796,Z2811,Z3862⟩,⟨(R u85 Z1169 85),Z2042,(R u57 (R u42 Z2952 42) 57),Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1220,(R (R Z2112 u97 97) u106 106),Z3096⟩,⟨Z405,(R u21 Z1449 21),Z2402,Z3304⟩,⟨Z772,Z1588,Z2656,Z3639⟩,⟨Z1024,(R Z1869 u108 108),(R Z2856 u117 117),Z3903⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R u44 Z2228 44),(R u121 Z3144 121)⟩,⟨(R (R Z508 u76 76) u106 106),Z1511,Z2432,Z3327⟩,⟨Z813,(R Z1630 u64 64),(R u114 Z2684 114),Z3764⟩,⟨(R u21 Z1083 21),(R u101 Z1936 101),Z2908,Z3945⟩⟩,⟨⟨(R u65 Z130 65),Z1340,(R u101 Z2320 101),Z3208⟩,⟨(R Z639 u5 5),Z1539,(R Z2487 u108 108),Z3495⟩,⟨Z926,(R (R Z1735 u33 33) u50 50),(R u114 Z2790 114),Z3827⟩,⟨(R u21 Z1141 21),(R u101 Z1997 101),(R u121 Z2933 121),Z4055⟩⟩,⟨⟨Z285,(R Z1392 u123 123),Z2369,(R Z3260 u123 123)⟩,⟨Z719,Z1558,Z2618,Z3570⟩,⟨Z971,Z1800,Z2815,Z3868⟩,⟨Z1182,Z2046,(R u121 (R u114 Z2974 114) 121),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1224,Z2170,(R (R Z3102 u108 108) u123 123)⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),Z2413,Z3308⟩,⟨Z776,Z1596,Z2666,Z3661⟩,⟨Z1038,(R u101 Z1891 101),Z2872,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1309 u28 28),(R u44 Z2240 44),Z3178⟩,⟨Z529,Z1516,(R u44 Z2446 44),Z3341⟩,⟨Z823,Z1635,(R u114 Z2688 114),Z3787⟩,⟨(R u85 Z1105 85),(R u101 Z1941 101),(R u57 Z2915 57),Z3959⟩⟩,⟨⟨Z160,(R Z1364 u28 28),(R u42 Z2330 42),Z3227⟩,⟨Z648,Z1543,(R u114 Z2579 114),Z3512⟩,⟨(R Z930 u81 81),(R u114 Z1757 114),Z2794,Z3832⟩,⟨Z1154,Z2011,(R u121 Z2941 121),Z4069⟩⟩,⟨⟨Z291,Z1424,(R Z2377 u106 106),Z3292⟩,⟨Z724,Z1562,Z2630,Z3577⟩,⟨Z981,Z1810,Z2837,Z3876⟩,⟨Z1193,Z2050,(R u121 (R u114 Z2981 114) 121),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1230,(R (R Z2217 u108 108) u123 123),(R u57 Z3111 57)⟩,⟨Z455,(R u85 Z1490 85),Z2417,Z3314⟩,⟨Z787,Z1600,(R u114 Z2675 114),Z3670⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),(R Z2883 u64 64),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1314 u28 28),Z2299,(R Z3182 u64 64)⟩,⟨Z551,Z1520,Z2465,Z3446⟩,⟨Z897,Z1644,Z2692,Z3797⟩,⟨(R u85 Z1109 85),(R u37 Z1961 37),(R u57 Z2923 57),Z4022⟩⟩,⟨⟨Z177,Z1370,(R u42 Z2342 42),(R Z3235 u64 64)⟩,⟨(R Z668 u69 69),Z1547,(R u114 Z2590 114),Z3522⟩,⟨Z944,Z1782,(R u114 Z2798 114),Z3858⟩,⟨(R u85 Z1159 85),Z2025,(R (R u121 Z2945 121) u123 123),Z4077⟩⟩,⟨⟨Z335,Z1431,Z2388,Z3296⟩,⟨Z749,Z1571,(R Z2644 u123 123),Z3614⟩,⟨(R Z988 u81 81),Z1818,Z2841,Z3880⟩,⟨Z1201,Z2055,(R u57 Z3003 57),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1217,(R u121 Z2102 121),(R u57 Z3014 57)⟩,⟨Z401,(R Z1444 u76 76),Z2398,Z3301⟩,⟨Z767,Z1584,Z2653,Z3619⟩,⟨Z1018,(R Z1865 u108 108),Z2852,Z3885⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1251 57),(R u44 (R u42 Z2224 42) 44),(R u121 Z3137 121)⟩,⟨Z491,Z1504,Z2426,Z3323⟩,⟨Z805,(R Z1627 u28 28),Z2681,Z3758⟩,⟨(R u21 Z1077 21),(R u101 Z1932 101),Z2893,(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z127 65),Z1337,(R u101 Z2313 101),Z3205⟩,⟨Z558,Z1533,(R Z2484 u108 108),Z3473⟩,⟨Z923,Z1657,Z2768,Z3820⟩,⟨(R u21 Z1130 21),(R u101 Z1987 101),(R u57 Z2929 57),Z4038⟩⟩,⟨⟨(R Z188 u76 76),(R Z1389 u123 123),Z2358,Z3252⟩,⟨Z700,Z1553,Z2613,Z3564⟩,⟨(R Z957 u17 17),Z1797,Z2812,Z3863⟩,⟨(R u85 Z1170 85),Z2043,(R u57 Z2953 57),Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,(R u44 (R u42 Z2121 42) 44),(R (R Z3099 u108 108) u123 123)⟩,⟨(R u1 Z408 1),Z1470,Z2409,Z3305⟩,⟨Z773,Z1591,Z2657,Z3649⟩,⟨Z1029,(R Z1870 u108 108),(R Z2858 u117 117),Z3914⟩⟩,⟨⟨Z87,(R u121 Z1274 121),(R u44 (R u42 Z2234 42) 44),(R u121 Z3150 121)⟩,⟨(R (R Z511 u76 76) u106 106),Z1512,Z2435,Z3328⟩,⟨Z817,(R (R Z1631 u28 28) u64 64),(R u114 Z2685 114),Z3774⟩,⟨(R u21 Z1085 21),(R u101 Z1937 101),Z2909,Z3951⟩⟩,⟨⟨Z141,Z1341,(R u101 Z2322 101),Z3209⟩,⟨(R Z643 u5 5),Z1540,Z2488,Z3501⟩,⟨(R u114 Z927 114),(R u114 Z1750 114),(R u114 Z2791 114),Z3828⟩,⟨(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z2934 121),Z4058⟩⟩,⟨⟨Z287,(R Z1393 u123 123),Z2370,(R Z3262 u123 123)⟩,⟨Z720,Z1559,Z2619,Z3572⟩,⟨Z972,Z1801,Z2823,Z3873⟩,⟨Z1187,Z2047,(R u121 Z2976 121),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1226,(R u44 Z2175 44),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2414,Z3309⟩,⟨Z777,Z1597,Z2667,Z3663⟩,⟨Z1041,(R u101 Z1895 101),Z2875,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1310 u28 28),Z2276,(R Z3179 u64 64)⟩,⟨Z531,Z1517,(R u44 Z2448 44),Z3352⟩,⟨(R Z824 u76 76),Z1638,(R u114 Z2689 114),Z3789⟩,⟨(R u85 Z1106 85),Z1957,(R u57 Z2918 57),Z3960⟩⟩,⟨⟨(R Z163 u12 12),(R Z1365 u28 28),(R u42 Z2335 42),(R Z3232 u64 64)⟩,⟨Z654,Z1544,(R u114 Z2583 114),Z3515⟩,⟨Z936,(R (R Z1760 u97 97) u106 106),Z2795,Z3833⟩,⟨(R u85 Z1156 85),Z2017,(R u121 Z2942 121),Z4070⟩⟩,⟨⟨(R Z298 u69 69),Z1425,(R Z2380 u106 106),Z3293⟩,⟨Z728,Z1563,Z2639,Z3579⟩,⟨Z982,Z1811,Z2838,Z3877⟩,⟨Z1197,Z2051,(R u57 Z3000 57),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1231,(R (R Z2219 u108 108) u123 123),(R u57 Z3112 57)⟩,⟨Z459,(R u85 Z1493 85),Z2418,Z3318⟩,⟨Z791,Z1603,(R u114 Z2676 114),Z3708⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),(R Z2884 u64 64),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z117 65),Z1325,(R u101 Z2304 101),(R Z3184 u64 64)⟩,⟨Z554,Z1527,Z2470,Z3447⟩,⟨(R (R Z906 u17 17) u50 50),Z1646,Z2693,Z3799⟩,⟨(R u85 Z1111 85),(R u37 Z1970 37),(R u57 Z2924 57),Z4024⟩⟩,⟨⟨Z179,Z1372,Z2343,(R Z3236 u64 64)⟩,⟨(R Z669 u69 69),Z1549,(R u114 Z2591 114),Z3524⟩,⟨Z945,Z1785,Z2799,Z3859⟩,⟨(R u85 Z1166 85),Z2026,(R u57 Z2947 57),Z4104⟩⟩,⟨⟨Z336,Z1433,Z2390,Z3297⟩,⟨Z751,Z1572,(R Z2645 u123 123),Z3615⟩,⟨Z989,Z1841,Z2842,Z3881⟩,⟨Z1202,Z2056,(R u57 Z3010 57),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1218,(R u121 Z2106 121),Z3052⟩,⟨Z403,(R Z1445 u76 76),Z2399,Z3302⟩,⟨Z769,Z1585,Z2654,Z3620⟩,⟨Z1020,(R Z1866 u108 108),(R Z2853 u117 117),Z3886⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R u44 (R u42 Z2225 42) 44),(R u121 Z3138 121)⟩,⟨Z502,Z1507,Z2427,Z3325⟩,⟨Z807,(R (R Z1628 u28 28) u64 64),Z2682,Z3762⟩,⟨(R u21 Z1078 21),(R u101 Z1933 101),Z2906,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z128 65),Z1338,(R u101 Z2316 101),Z3206⟩,⟨(R Z559 u76 76),Z1536,Z2485,Z3488⟩,⟨(R u114 Z924 114),Z1658,(R (R Z2776 u50 50) u53 53),Z3823⟩,⟨(R u21 Z1131 21),(R u101 Z1995 101),(R u121 Z2931 121),Z4050⟩⟩,⟨⟨(R Z191 u76 76),(R Z1390 u123 123),Z2359,(R Z3258 u123 123)⟩,⟨Z710,Z1554,Z2615,Z3566⟩,⟨Z967,Z1798,Z2813,Z3864⟩,⟨(R u85 Z1171 85),Z2044,(R u57 (R u42 Z2956 42) 57),Z4113⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1222,(R u44 (R u42 Z2130 42) 44),(R Z3100 u123 123)⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),Z2411,Z3306⟩,⟨Z774,Z1592,Z2664,Z3651⟩,⟨Z1036,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),(R u44 (R u42 Z2235 42) 44),(R Z3155 u117 117)⟩,⟨Z512,Z1513,(R u44 Z2436 44),Z3331⟩,⟨Z818,(R (R Z1632 u28 28) u64 64),(R u114 Z2686 114),Z3784⟩,⟨(R u85 Z1103 85),(R u101 Z1938 101),Z2910,Z3954⟩⟩,⟨⟨Z151,(R Z1362 u28 28),Z2325,Z3210⟩,⟨Z645,Z1541,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3508⟩,⟨(R u114 Z928 114),Z1751,(R u114 Z2792 114),Z3829⟩,⟨(R u21 Z1143 21),(R u101 Z2000 101),(R u121 Z2939 121),Z4063⟩⟩,⟨⟨Z288,Z1421,Z2371,(R Z3263 u123 123)⟩,⟨Z721,Z1560,Z2626,Z3574⟩,⟨Z979,Z1808,Z2824,Z3874⟩,⟨Z1190,Z2048,(R u121 (R u114 Z2977 114) 121),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1227,Z2211,Z3105⟩,⟨(R u65 Z447 65),(R u85 Z1487 85),Z2415,Z3310⟩,⟨Z780,Z1598,(R Z2668 u50 50),Z3665⟩,⟨(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2880 u64 64),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1311 u28 28),(R u37 Z2278 37),(R Z3180 u64 64)⟩,⟨(R Z534 u12 12),Z1518,Z2450,Z3427⟩,⟨Z883,Z1640,Z2690,Z3791⟩,⟨(R u85 Z1107 85),Z1958,(R u57 Z2919 57),Z3965⟩⟩,⟨⟨Z173,(R Z1366 u28 28),(R u42 Z2340 42),(R Z3233 u64 64)⟩,⟨(R Z665 u69 69),Z1545,(R u114 Z2588 114),Z3517⟩,⟨Z941,Z1765,(R u114 Z2796 114),Z3837⟩,⟨(R u85 Z1157 85),Z2019,(R u121 Z2943 121),Z4072⟩⟩,⟨⟨Z331,Z1427,Z2382,Z3294⟩,⟨Z747,Z1566,(R Z2641 u123 123),Z3596⟩,⟨(R Z983 u81 81),(R Z1813 u97 97),Z2839,Z3878⟩,⟨Z1199,Z2052,(R u57 Z3001 57),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1239 57),(R (R Z2220 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨(R u42 Z469 42),Z1496,Z2420,Z3319⟩,⟨Z793,Z1606,(R u114 Z2677 114),Z3713⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),(R Z2885 u64 64),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z118 65),Z1328,(R u101 Z2307 101),Z3193⟩,⟨Z555,Z1529,Z2471,Z3449⟩,⟨Z920,Z1649,Z2698,Z3810⟩,⟨(R u85 Z1112 85),(R u37 Z1972 37),(R u57 Z2925 57),Z4025⟩⟩,⟨⟨Z180,Z1373,Z2345,Z3239⟩,⟨(R Z670 u69 69),Z1550,(R u114 Z2592 114),Z3525⟩,⟨Z946,(R Z1787 u33 33),(R Z2803 u117 117),Z3860⟩,⟨(R u85 Z1167 85),Z2030,(R u57 (R u42 Z2949 42) 57),Z4107⟩⟩,⟨⟨(R Z349 u69 69),Z1435,Z2391,Z3298⟩,⟨Z756,Z1573,(R Z2646 u123 123),Z3616⟩,⟨(R Z1011 u28 28),Z1845,Z2849,Z3882⟩,⟨Z1213,Z2057,(R u57 Z3011 57),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1219,(R u121 Z2109 121),(R (R Z3074 u28 28) u64 64)⟩,⟨Z404,(R Z1446 u76 76),Z2401,Z3303⟩,⟨Z770,Z1586,Z2655,Z3635⟩,⟨Z1023,(R Z1868 u108 108),(R Z2855 u117 117),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),(R u44 (R u42 Z2226 42) 44),(R u121 Z3143 121)⟩,⟨(R (R Z507 u76 76) u106 106),Z1510,Z2428,Z3326⟩,⟨Z812,(R (R Z1629 u28 28) u64 64),Z2683,Z3763⟩,⟨(R u21 Z1080 21),(R u101 Z1934 101),Z2907,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z129 65),Z1339,(R u101 Z2317 101),Z3207⟩,⟨(R Z560 u76 76),Z1537,(R Z2486 u108 108),Z3493⟩,⟨(R u114 Z925 114),Z1712,(R (R Z2778 u50 50) u53 53),Z3826⟩,⟨(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z2932 121),Z4053⟩⟩,⟨⟨Z284,(R Z1391 u123 123),Z2365,(R Z3259 u123 123)⟩,⟨Z718,Z1557,Z2616,Z3569⟩,⟨Z970,Z1799,Z2814,Z3866⟩,⟨Z1180,Z2045,(R u121 Z2973 121),Z4124⟩⟩⟩,⟨⟨⟨Z35,Z1223,(R u42 Z2142 42),(R (R Z3101 u108 108) u123 123)⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),Z2412,Z3307⟩,⟨Z775,Z1595,Z2665,Z3658⟩,⟨Z1037,(R u101 Z1889 101),Z2863,(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z99 1),Z1288,(R u44 (R u42 Z2237 42) 44),Z3158⟩,⟨Z524,Z1515,Z2439,Z3339⟩,⟨Z819,Z1634,(R u114 Z2687 114),Z3786⟩,⟨(R u85 Z1104 85),(R u101 Z1939 101),Z2911,Z3957⟩⟩,⟨⟨Z157,(R Z1363 u28 28),Z2329,Z3211⟩,⟨Z647,Z1542,(R u121 (R u114 Z2516 114) 121),Z3510⟩,⟨(R u114 Z929 114),(R u114 Z1754 114),Z2793,Z3830⟩,⟨(R u21 Z1145 21),Z2009,(R u121 Z2940 121),Z4067⟩⟩,⟨⟨Z290,Z1422,Z2375,Z3291⟩,⟨Z723,Z1561,Z2627,Z3575⟩,⟨Z980,Z1809,(R Z2829 u53 53),Z3875⟩,⟨Z1191,Z2049,(R u121 Z2979 121),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1229,Z2214,(R u57 Z3106 57)⟩,⟨(R u65 Z450 65),(R u85 Z1488 85),Z2416,Z3312⟩,⟨Z785,Z1599,(R u114 Z2674 114),Z3668⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1906 37),(R Z2881 u64 64),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1312 u28 28),(R u37 Z2287 37),(R Z3181 u64 64)⟩,⟨Z550,Z1519,(R Z2459 u64 64),Z3428⟩,⟨Z894,Z1642,Z2691,Z3792⟩,⟨(R u85 Z1108 85),(R u37 Z1960 37),(R u57 Z2922 57),Z3966⟩⟩,⟨⟨Z174,Z1369,(R u42 Z2341 42),(R Z3234 u64 64)⟩,⟨(R Z666 u69 69),Z1546,(R u114 Z2589 114),Z3521⟩,⟨Z943,Z1775,(R u114 Z2797 114),Z3854⟩,⟨(R u85 Z1158 85),Z2023,(R u121 Z2944 121),Z4075⟩⟩,⟨⟨Z334,Z1429,Z2385,Z3295⟩,⟨Z748,Z1569,(R Z2642 u123 123),Z3613⟩,⟨(R Z985 u81 81),(R Z1814 u97 97),Z2840,Z3879⟩,⟨Z1200,Z2054,(R u57 Z3002 57),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1242 57),(R (R Z2221 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨(R u42 Z478 42),Z1500,Z2421,Z3321⟩,⟨Z797,Z1609,Z2678,Z3735⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1912 37),Z2887,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z125 65),Z1335,(R u101 Z2310 101),Z3200⟩,⟨Z556,Z1530,(R Z2482 u108 108),Z3458⟩,⟨Z921,Z1654,Z2753,Z3816⟩,⟨Z1128,(R u101 Z1985 101),(R u57 Z2927 57),Z4027⟩⟩,⟨⟨Z183,Z1375,(R u42 Z2346 42),Z3245⟩,⟨Z671,Z1551,(R u114 Z2593 114),Z3540⟩,⟨Z954,(R Z1791 u33 33),Z2806,Z3861⟩,⟨(R u85 Z1168 85),Z2031,(R u57 Z2950 57),Z4110⟩⟩,⟨⟨(R Z352 u69 69),Z1438,Z2392,Z3299⟩,⟨Z761,Z1580,Z2647,Z3617⟩,⟨(R Z1014 u28 28),Z1848,Z2850,Z3883⟩,⟨Z1215,Z2060,(R u57 Z3012 57),Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
